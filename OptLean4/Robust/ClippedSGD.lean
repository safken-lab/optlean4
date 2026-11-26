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

/-- Absorbing the clipping-bias pairing with Young's inequality yields a one-step descent
bound with a `‖g x‖²` decrease term and explicit bias and threshold-noise penalties. -/
theorem clipped_sgd_one_step_young {f : E → ℝ} {g : E → E} {L α lam σ : ℝ}
    (h : HasLipschitzGradient f g L) (hα : 0 ≤ α) (hlam : 0 < lam) (x : E) (G : Ω → E)
    (hG : Integrable G) (hsq : Integrable (fun ω => ‖G ω - g x‖ ^ 2))
    (hmean : (∫ ω, G ω) = g x) (hvar : (∫ ω, ‖G ω - g x‖ ^ 2) ≤ σ ^ 2)
    (hg : ‖g x‖ ≤ lam / 2) :
    (∫ ω, f (x - α • clipGrad lam (G ω))) ≤ f x - (α / 2) * ‖g x‖ ^ 2 +
      α * (8 * σ ^ 4 / lam ^ 2) + (L * α ^ 2 / 2) * lam ^ 2 := by
  have h1 := clipped_sgd_one_step h hα hlam x G hG hsq hmean hvar hg
  have hyoung : ‖g x‖ * (4 * σ ^ 2 / lam) ≤ ‖g x‖ ^ 2 / 2 + 8 * σ ^ 4 / lam ^ 2 := by
    have hsq0 : 0 ≤ (‖g x‖ - 4 * σ ^ 2 / lam) ^ 2 := sq_nonneg _
    have hexp : (‖g x‖ - 4 * σ ^ 2 / lam) ^ 2 =
        ‖g x‖ ^ 2 - 2 * (‖g x‖ * (4 * σ ^ 2 / lam)) + 2 * (8 * σ ^ 4 / lam ^ 2) := by ring
    linarith
  have hm := mul_le_mul_of_nonneg_left hyoung hα
  nlinarith

/-- A multi-step clipped-SGD trajectory with time-varying step sizes `γ`, clipping thresholds
`lam`, and fresh-sample finite-variance gradient oracles `O`. The structure records the actual
pathwise clipped update and a fresh-sample transition law for arbitrary integrable test
functions; no descent or convergence inequality is assumed. -/
structure ClippedSGDProcess {g : E → E} {σ : ℝ}
    (O : ℕ → StochasticGradientOracle Ω g σ) (γ lam : ℕ → ℝ)
    (Ξ : Type*) [MeasureSpace Ξ] [IsProbabilityMeasure (volume : Measure Ξ)] where
  /-- Deterministic initial iterate. -/
  initial : E
  /-- Random iterates along the trajectory. -/
  iterate : ℕ → Ξ → E
  /-- Sampled oracle noise at each step. -/
  noise : ℕ → Ξ → Ω
  /-- Every trajectory starts at `initial`. -/
  initial_eq : ∀ ξ, iterate 0 ξ = initial
  /-- Actual pathwise clipped-SGD update. -/
  step : ∀ k ξ, iterate (k + 1) ξ =
    iterate k ξ - γ k • clipGrad (lam k) ((O k).G (iterate k ξ) (noise k ξ))
  /-- Fresh-sample transition identity for integrable test functions. -/
  transition : ∀ (k : ℕ) (φ : E → ℝ),
    Integrable (fun ξ => φ (iterate (k + 1) ξ)) →
    Integrable (fun ξ =>
      ∫ ω, φ (iterate k ξ - γ k • clipGrad (lam k) ((O k).G (iterate k ξ) ω))) →
    (∫ ξ, φ (iterate (k + 1) ξ)) =
      ∫ ξ, ∫ ω, φ (iterate k ξ - γ k • clipGrad (lam k) ((O k).G (iterate k ξ) ω))

section MultiStep

variable {Ξ : Type*} [MeasureSpace Ξ] [IsProbabilityMeasure (volume : Measure Ξ)]

/-- Expected one-step smooth descent along a `ClippedSGDProcess` under finite-variance oracles
and the half-threshold gradient condition. -/
theorem clipped_sgd_expected_step {f : E → ℝ} {g : E → E} {L σ : ℝ}
    {O : ℕ → StochasticGradientOracle Ω g σ} {γ lam : ℕ → ℝ}
    (h : HasLipschitzGradient f g L) (P : ClippedSGDProcess O γ lam Ξ)
    (hγ : ∀ k, 0 ≤ γ k) (hlam : ∀ k, 0 < lam k)
    (hg : ∀ k ξ, ‖g (P.iterate k ξ)‖ ≤ lam k / 2)
    (hobj : ∀ k, Integrable (fun ξ => f (P.iterate k ξ)))
    (hgrad : ∀ k, Integrable (fun ξ => ‖g (P.iterate k ξ)‖ ^ 2))
    (hkernel : ∀ k, Integrable (fun ξ =>
      ∫ ω, f (P.iterate k ξ - γ k • clipGrad (lam k) ((O k).G (P.iterate k ξ) ω))))
    (k : ℕ) :
    (∫ ξ, f (P.iterate (k + 1) ξ)) ≤ (∫ ξ, f (P.iterate k ξ)) -
      (γ k / 2) * (∫ ξ, ‖g (P.iterate k ξ)‖ ^ 2) +
      γ k * (8 * σ ^ 4 / (lam k) ^ 2) + (L * (γ k) ^ 2 / 2) * (lam k) ^ 2 := by
  have ha : Integrable (fun ξ => f (P.iterate k ξ) - (γ k / 2) * ‖g (P.iterate k ξ)‖ ^ 2) :=
    (hobj k).sub ((hgrad k).const_mul (γ k / 2))
  have hc : Integrable (fun _ξ : Ξ =>
      γ k * (8 * σ ^ 4 / (lam k) ^ 2) + (L * (γ k) ^ 2 / 2) * (lam k) ^ 2) :=
    integrable_const _
  have hi := integral_mono (hkernel k) (ha.add hc) (fun ξ => by
    have hs := clipped_sgd_one_step_young h (hγ k) (hlam k) (P.iterate k ξ)
      ((O k).G (P.iterate k ξ)) ((O k).integrable _) ((O k).variance_integrable _)
      ((O k).unbiased _) ((O k).variance_bound _) (hg k ξ)
    simp only [Pi.add_apply]
    linarith)
  simp only [Pi.add_apply] at hi
  rw [integral_add ha hc, integral_sub (hobj k) ((hgrad k).const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hi
  rw [P.transition k f (hobj (k + 1)) (hkernel k)]
  linarith

/-- Telescoping multi-step descent for finite-variance clipped SGD across `T` steps.
This theorem uses the finite-variance (`p = 2`) clipping bias bound; it does not claim a
heavy-tailed `p < 2` convergence rate. -/
theorem clipped_sgd_multistep_descent {f : E → ℝ} {g : E → E} {L σ : ℝ}
    {O : ℕ → StochasticGradientOracle Ω g σ} {γ lam : ℕ → ℝ}
    (h : HasLipschitzGradient f g L) (P : ClippedSGDProcess O γ lam Ξ)
    (hγ : ∀ k, 0 ≤ γ k) (hlam : ∀ k, 0 < lam k)
    (hg : ∀ k ξ, ‖g (P.iterate k ξ)‖ ≤ lam k / 2)
    (hobj : ∀ k, Integrable (fun ξ => f (P.iterate k ξ)))
    (hgrad : ∀ k, Integrable (fun ξ => ‖g (P.iterate k ξ)‖ ^ 2))
    (hkernel : ∀ k, Integrable (fun ξ =>
      ∫ ω, f (P.iterate k ξ - γ k • clipGrad (lam k) ((O k).G (P.iterate k ξ) ω))))
    (T : ℕ) :
    (∑ k ∈ Finset.range T, γ k * (∫ ξ, ‖g (P.iterate k ξ)‖ ^ 2)) ≤
      2 * (f P.initial - (∫ ξ, f (P.iterate T ξ))) +
      ∑ k ∈ Finset.range T,
        (16 * γ k * σ ^ 4 / (lam k) ^ 2 + L * (γ k) ^ 2 * (lam k) ^ 2) := by
  have ht (N : ℕ) :
      (∑ k ∈ Finset.range N, γ k * (∫ ξ, ‖g (P.iterate k ξ)‖ ^ 2)) ≤
        2 * ((∫ ξ, f (P.iterate 0 ξ)) - (∫ ξ, f (P.iterate N ξ))) +
        ∑ k ∈ Finset.range N,
          (16 * γ k * σ ^ 4 / (lam k) ^ 2 + L * (γ k) ^ 2 * (lam k) ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hs := clipped_sgd_expected_step h P hγ hlam hg hobj hgrad hkernel N
      have halg : 2 * (γ N * (8 * σ ^ 4 / (lam N) ^ 2) + (L * (γ N) ^ 2 / 2) * (lam N) ^ 2) =
          16 * γ N * σ ^ 4 / (lam N) ^ 2 + L * (γ N) ^ 2 * (lam N) ^ 2 := by ring
      nlinarith
  have hT := ht T
  simp only [P.initial_eq, integral_const, probReal_univ, one_smul] at hT
  exact hT

/-- Weighted-average stationarity bound for finite-variance clipped SGD across `T > 0` steps,
exposing the initial objective gap, step sizes, clipping thresholds, and noise variance. -/
theorem clipped_sgd_stationarity_rate {f : E → ℝ} {g : E → E} {L σ f_star : ℝ}
    {O : ℕ → StochasticGradientOracle Ω g σ} {γ lam : ℕ → ℝ}
    (h : HasLipschitzGradient f g L) (P : ClippedSGDProcess O γ lam Ξ)
    (hγ : ∀ k, 0 < γ k) (hlam : ∀ k, 0 < lam k)
    (hg : ∀ k ξ, ‖g (P.iterate k ξ)‖ ≤ lam k / 2)
    (hlower : ∀ x, f_star ≤ f x)
    (hobj : ∀ k, Integrable (fun ξ => f (P.iterate k ξ)))
    (hgrad : ∀ k, Integrable (fun ξ => ‖g (P.iterate k ξ)‖ ^ 2))
    (hkernel : ∀ k, Integrable (fun ξ =>
      ∫ ω, f (P.iterate k ξ - γ k • clipGrad (lam k) ((O k).G (P.iterate k ξ) ω))))
    {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T, γ k * (∫ ξ, ‖g (P.iterate k ξ)‖ ^ 2)) /
        (∑ k ∈ Finset.range T, γ k) ≤
      (2 * (f P.initial - f_star) +
        ∑ k ∈ Finset.range T,
          (16 * γ k * σ ^ 4 / (lam k) ^ 2 + L * (γ k) ^ 2 * (lam k) ^ 2)) /
        (∑ k ∈ Finset.range T, γ k) := by
  have hp : 0 < ∑ k ∈ Finset.range T, γ k :=
    Finset.sum_pos (fun k _ => hγ k) (Finset.nonempty_range_iff.mpr hT.ne')
  have hlow := integral_mono (integrable_const f_star) (hobj T) (fun ξ => hlower (P.iterate T ξ))
  simp only [integral_const, probReal_univ, one_smul] at hlow
  have hsum := clipped_sgd_multistep_descent h P (fun k => (hγ k).le) hlam hg hobj hgrad hkernel T
  exact div_le_div_of_nonneg_right (by linarith) hp.le

end MultiStep

end OptLean4
