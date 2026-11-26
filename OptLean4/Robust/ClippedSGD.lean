module

public import OptLean4.Stochastic.SGDRates
import Mathlib.Tactic

/-! # Euclidean clipping under finite variance -/

@[expose] public section
namespace OptLean4
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial clipping to the ball of radius `lam`. -/
noncomputable def clipGrad (lam : ℝ) (v : E) : E :=
  if ‖v‖ ≤ lam then v else (lam / ‖v‖) • v

/-- Clipping at a nonnegative threshold produces a vector within that threshold. -/
theorem clipGrad_norm_le {lam : ℝ} (hlam : 0 ≤ lam) (v : E) : ‖clipGrad lam v‖ ≤ lam := by
  unfold clipGrad
  split_ifs with hv
  · exact hv
  · have hn : 0 < ‖v‖ := lt_of_le_of_lt hlam (lt_of_not_ge hv)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlam hn.le), div_mul_cancel₀ _ hn.ne']

/-- Outside the clipping ball, the removed norm is exactly the norm excess. -/
theorem clipGrad_residual_norm {lam : ℝ} (hlam : 0 ≤ lam) (v : E) (hv : lam < ‖v‖) :
    ‖clipGrad lam v - v‖ = ‖v‖ - lam := by
  have hn : 0 < ‖v‖ := hlam.trans_lt hv
  have ha : lam / ‖v‖ ≤ 1 := (div_le_one hn).mpr hv.le
  rw [clipGrad, ite_eq_right (not_le.mpr hv),
    show (lam / ‖v‖) • v - v = (lam / ‖v‖ - 1) • v by module,
    norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ha)]
  field_simp
  ring

/-- Zero-threshold clipping returns the zero vector. -/
@[simp] theorem clipGrad_zero (v : E) : clipGrad 0 v = 0 :=
  norm_eq_zero.mp (le_antisymm (clipGrad_norm_le (le_refl 0) v) (norm_nonneg _))

/-- If a comparator is inside the ball, clipping removes at most its distance from the sample. -/
theorem clipGrad_residual_le {lam : ℝ} (hlam : 0 ≤ lam) (v g : E) (hg : ‖g‖ ≤ lam) :
    ‖clipGrad lam v - v‖ ≤ ‖v - g‖ := by
  by_cases hv : ‖v‖ ≤ lam
  · simp only [clipGrad, ite_eq_left hv, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [clipGrad_residual_norm hlam v (lt_of_not_ge hv)]
    have hn : ‖v‖ ≤ ‖v - g‖ + ‖g‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - g) g
    linarith

/-- Clipping around a comparator in the ball inflates squared error by at most four. -/
theorem clipGrad_error_sq_le {lam : ℝ} (hlam : 0 ≤ lam) (v g : E) (hg : ‖g‖ ≤ lam) :
    ‖clipGrad lam v - g‖ ^ 2 ≤ 4 * ‖v - g‖ ^ 2 := by
  have hr := clipGrad_residual_le hlam v g hg
  have ht : ‖clipGrad lam v - g‖ ≤ ‖clipGrad lam v - v‖ + ‖v - g‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (clipGrad lam v - v) (v - g)
  have hn : ‖clipGrad lam v - g‖ ≤ 2 * ‖v - g‖ := by linarith
  have hs := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 2 * ‖v - g‖ by positivity)).mpr hn
  nlinarith

/-- A half-threshold comparator gives a quadratic pointwise bound on clipping bias. -/
theorem clipGrad_residual_quadratic {lam : ℝ} (hlam : 0 < lam) (v g : E) (hg : ‖g‖ ≤ lam / 2) :
    ‖clipGrad lam v - v‖ ≤ 4 * ‖v - g‖ ^ 2 / lam := by
  by_cases hv : ‖v‖ ≤ lam
  · simp only [clipGrad, ite_eq_left hv, sub_self, norm_zero]
    positivity
  · have hr := clipGrad_residual_le hlam.le v g (by linarith)
    have hn : ‖v‖ ≤ ‖v - g‖ + ‖g‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - g) g
    have hnoise : lam ≤ 2 * ‖v - g‖ := by linarith [lt_of_not_ge hv]
    have h1 := mul_le_mul_of_nonneg_right hr hlam.le
    have h2 := mul_le_mul_of_nonneg_left hnoise (norm_nonneg (v - g))
    apply (le_div_iff₀ hlam).mpr
    nlinarith [sq_nonneg ‖v - g‖]

variable {Ω : Type*} [MeasureSpace Ω]

/-- Radial clipping preserves almost-everywhere strong measurability. -/
theorem clipGrad_aestronglyMeasurable (lam : ℝ) {G : Ω → E} (hG : AEStronglyMeasurable G) :
    AEStronglyMeasurable (fun ω => clipGrad lam (G ω)) := by
  classical
  have hs := hG.norm.nullMeasurableSet_le (aestronglyMeasurable_const (b := lam))
  exact AEStronglyMeasurable.piecewise hs hG.restrict
    (((aestronglyMeasurable_const (b := lam)).div₀ hG.norm).smul hG).restrict

variable [IsProbabilityMeasure (volume : Measure Ω)]

/-- Bounded clipped samples are Bochner integrable. -/
theorem clipGrad_integrable {lam : ℝ} (hlam : 0 ≤ lam) {G : Ω → E} (hG : AEStronglyMeasurable G) :
    Integrable (fun ω => clipGrad lam (G ω)) := by
  apply (integrable_const lam).mono' (clipGrad_aestronglyMeasurable lam hG)
  exact Filter.Eventually.of_forall fun ω => clipGrad_norm_le hlam (G ω)

/-- Bounded clipped samples also have integrable squared norms. -/
theorem clipGrad_square_integrable {lam : ℝ} (hlam : 0 ≤ lam) {G : Ω → E} (hG : AEStronglyMeasurable G) :
    Integrable (fun ω => ‖clipGrad lam (G ω)‖ ^ 2) := by
  apply (integrable_const (lam ^ 2)).mono' ((clipGrad_aestronglyMeasurable lam hG).norm.pow 2)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hlam).mpr (clipGrad_norm_le hlam (G ω))

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- Finite-variance unbiased samples have the requested clipping bias and centered second-moment bounds. -/
theorem clipGrad_bias_variance_bound_of_pos {lam σ : ℝ} (hlam : 0 < lam) (G : Ω → E) (g : E)
    (hG : Integrable G) (hsq : Integrable (fun ω => ‖G ω - g‖ ^ 2))
    (hmean : (∫ ω, G ω) = g) (hvar : (∫ ω, ‖G ω - g‖ ^ 2) ≤ σ ^ 2) (hg : ‖g‖ ≤ lam / 2) :
    ‖(∫ ω, clipGrad lam (G ω)) - g‖ ≤ 4 * σ ^ 2 / lam ∧
      (∫ ω, ‖clipGrad lam (G ω) - g‖ ^ 2) ≤ 4 * σ ^ 2 := by
  have hc := clipGrad_integrable hlam.le hG.aestronglyMeasurable
  have hcs := clipGrad_square_integrable hlam.le hG.aestronglyMeasurable
  have hcv : Integrable (fun ω => ‖clipGrad lam (G ω) - g‖ ^ 2) := by
    simp_rw [norm_sub_sq_real]
    exact (hcs.sub ((hc.inner_const g).const_mul 2)).add (integrable_const _)
  constructor
  · rw [← hmean, ← integral_sub hc hG]
    calc
      _ ≤ ∫ ω, ‖clipGrad lam (G ω) - G ω‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, 4 * ‖G ω - g‖ ^ 2 / lam :=
        integral_mono (hc.sub hG).norm ((hsq.const_mul 4).div_const lam)
          (fun ω => clipGrad_residual_quadratic hlam (G ω) g hg)
      _ = 4 * (∫ ω, ‖G ω - g‖ ^ 2) / lam := by rw [integral_div, integral_const_mul]
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar (by norm_num)) hlam.le
  · have hi := integral_mono hcv (hsq.const_mul 4)
      (fun ω => clipGrad_error_sq_le hlam.le (G ω) g (by linarith))
    rw [integral_const_mul] at hi
    linarith

omit [CompleteSpace E] in
/-- Clipping bias and variance bounds, including the zero-threshold case forced to have zero mean. -/
theorem clipGrad_bias_variance_bound {lam σ : ℝ} (G : Ω → E) (g : E)
    (hG : Integrable G) (hsq : Integrable (fun ω => ‖G ω - g‖ ^ 2))
    (hmean : (∫ ω, G ω) = g) (hvar : (∫ ω, ‖G ω - g‖ ^ 2) ≤ σ ^ 2) (hg : ‖g‖ ≤ lam / 2) :
    ‖(∫ ω, clipGrad lam (G ω)) - g‖ ≤ 4 * σ ^ 2 / lam ∧
      (∫ ω, ‖clipGrad lam (G ω) - g‖ ^ 2) ≤ 4 * σ ^ 2 := by
  have hlam : 0 ≤ lam := by linarith [norm_nonneg g]
  rcases lt_or_eq_of_le hlam with hp | heq
  · exact clipGrad_bias_variance_bound_of_pos hp G g hG hsq hmean hvar hg
  · have hz : g = 0 := norm_eq_zero.mp (by rw [← heq] at hg; simpa using hg)
    rw [← heq, hz]
    simp [sq_nonneg]

/-- Smooth clipped SGD satisfies explicit expected descent with a clipping-bias penalty. -/
theorem clipped_sgd_one_step {f : E → ℝ} {g : E → E} {L α lam σ : ℝ}
    (h : HasLipschitzGradient f g L) (hα : 0 ≤ α) (hlam : 0 < lam) (x : E) (G : Ω → E)
    (hG : Integrable G) (hsq : Integrable (fun ω => ‖G ω - g x‖ ^ 2))
    (hmean : (∫ ω, G ω) = g x) (hvar : (∫ ω, ‖G ω - g x‖ ^ 2) ≤ σ ^ 2)
    (hg : ‖g x‖ ≤ lam / 2) :
    (∫ ω, f (x - α • clipGrad lam (G ω))) ≤ f x - α * ‖g x‖ ^ 2 +
      α * ‖g x‖ * (4 * σ ^ 2 / lam) + (L * α ^ 2 / 2) * lam ^ 2 := by
  have hc := clipGrad_integrable hlam.le hG.aestronglyMeasurable
  have hcs := clipGrad_square_integrable hlam.le hG.aestronglyMeasurable
  have hy : Integrable (fun ω => x - α • clipGrad lam (G ω)) :=
    (integrable_const x).sub (hc.smul α)
  have hys : Integrable (fun ω => ‖x - α • clipGrad lam (G ω)‖ ^ 2) := by
    simp_rw [norm_sub_sq_real]
    have ht : Integrable (fun ω => 2 * inner ℝ x (α • clipGrad lam (G ω))) :=
      ((hc.smul α).const_inner x).const_mul 2
    have hn : Integrable (fun ω => ‖α • clipGrad lam (G ω)‖ ^ 2) := by
      simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact hcs.const_mul _
    exact ((integrable_const _).sub ht).add hn
  have ho := smooth_objective_integrable h _ hy hys
  have ha : Integrable (fun ω => f x - α * inner ℝ (g x) (clipGrad lam (G ω))) :=
    (integrable_const _).sub ((hc.const_inner (g x)).const_mul α)
  have hb : Integrable (fun ω => (L * α ^ 2 / 2) * ‖clipGrad lam (G ω)‖ ^ 2) := hcs.const_mul _
  have hi := integral_mono ho (ha.add hb) (fun ω => direction_step_upper_bound h x (clipGrad lam (G ω)) α)
  simp only [Pi.add_apply] at hi
  rw [integral_add ha hb, integral_sub (integrable_const _)
    ((hc.const_inner (g x)).const_mul α), integral_const_mul, integral_const_mul, integral_inner hc] at hi
  simp only [integral_const, probReal_univ, one_smul] at hi
  have hraw := integral_mono hcs (integrable_const (lam ^ 2)) (fun ω =>
    (sq_le_sq₀ (norm_nonneg _) hlam.le).mpr (clipGrad_norm_le hlam.le (G ω)))
  simp only [integral_const, probReal_univ, one_smul] at hraw
  have hbias := (clipGrad_bias_variance_bound G (g x) hG hsq hmean hvar hg).1
  have hn := norm_inner_le_norm (𝕜 := ℝ) (g x) ((∫ ω, clipGrad lam (G ω)) - g x)
  rw [Real.norm_eq_abs] at hn
  have hlow := (abs_le.mp hn).1
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hlow
  have hprod := mul_le_mul_of_nonneg_left hbias (norm_nonneg (g x))
  have halign : ‖g x‖ ^ 2 - ‖g x‖ * (4 * σ ^ 2 / lam) ≤ inner ℝ (g x) (∫ ω, clipGrad lam (G ω)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left halign hα
  have hnoise := mul_le_mul_of_nonneg_left hraw (show 0 ≤ L * α ^ 2 / 2 by positivity [h.1])
  nlinarith

end OptLean4
