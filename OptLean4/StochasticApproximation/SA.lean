module

public import OptLean4.StochasticApproximation.RobbinsSiegmund
import Mathlib.Tactic

/-! # Robbins–Monro stochastic approximation with coercive drift -/

@[expose] public section
namespace OptLean4
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Coercivity toward a root and linear growth of a stochastic-approximation drift. -/
structure HasRootDrift (h : E → E) (z : E) (κ L : ℝ) : Prop where
  /-- Strictly positive coercivity. -/
  positive : 0 < κ
  /-- Nonnegative growth constant. -/
  growth_nonneg : 0 ≤ L
  /-- The drift points toward the reference root. -/
  coercive : ∀ x, κ * ‖x - z‖ ^ 2 ≤ inner ℝ (x - z) (h x)
  /-- The drift grows at most linearly with distance to the root. -/
  growth : ∀ x, ‖h x‖ ≤ L * ‖x - z‖

omit [CompleteSpace E] in
/-- The growth condition certifies that the reference point is an actual root. -/
theorem HasRootDrift.root {h : E → E} {z : E} {κ L : ℝ} (H : HasRootDrift h z κ L) :
    h z = 0 := by
  apply norm_eq_zero.mp
  have hh := H.growth z
  simpa using le_antisymm (by simpa using hh) (norm_nonneg (h z))

variable [MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}

/-- An actual Robbins–Monro recursion with adapted iterates and square-integrable martingale noise.
Moment assumptions concern individual times, not a convergence rate or a summable trajectory. -/
structure SAProcess (h : E → E) (z : E) (a : ℕ → ℝ) (σ : ℝ)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (μ : Measure Ω) where
  /-- Random iterates. -/
  X : ℕ → Ω → E
  /-- Additive noise in the drift observation. -/
  noise : ℕ → Ω → E
  /-- The stochastic-approximation update. -/
  step : ∀ n ω, X (n + 1) ω = X n ω - a n • (h (X n ω) + noise n ω)
  /-- Iterates are observable at the current time. -/
  adapted : StronglyAdapted ℱ X
  /-- Finite second moments about the reference root. -/
  distance_integrable : ∀ n, Integrable (fun ω => ‖X n ω - z‖ ^ 2) μ
  /-- Noise is Bochner integrable. -/
  noise_integrable : ∀ n, Integrable (noise n) μ
  /-- Finite noise second moments. -/
  noise_square_integrable : ∀ n, Integrable (fun ω => ‖noise n ω‖ ^ 2) μ
  /-- Conditional mean-zero noise. -/
  centered : ∀ n, μ[noise n | ℱ n] =ᵐ[μ] 0
  /-- Uniform conditional noise variance bound. -/
  variance : ∀ n, μ[fun ω => ‖noise n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ => σ ^ 2

variable [IsProbabilityMeasure μ]
variable {h : E → E} {z : E} {κ L σ : ℝ} {a : ℕ → ℝ}

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
/-- Linear growth propagates the initial second moment through the actual recursion. No
all-time moment assumption is needed when constructing a stochastic-approximation process. -/
theorem sa_distance_integrable (X noise : ℕ → Ω → E)
    (had : StronglyAdapted ℱ X)
    (hstep : ∀ n ω, X (n + 1) ω = X n ω - a n • (h (X n ω) + noise n ω))
    (hL : 0 ≤ L) (hgrowth : ∀ x, ‖h x‖ ≤ L * ‖x - z‖)
    (hinit : Integrable (fun ω => ‖X 0 ω - z‖ ^ 2) μ)
    (hnoise : ∀ n, Integrable (fun ω => ‖noise n ω‖ ^ 2) μ) (n : ℕ) :
    Integrable (fun ω => ‖X n ω - z‖ ^ 2) μ := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
    let K := 1 + |a n| * L
    have hK : 0 ≤ K := by dsimp [K]; positivity
    apply ((ih.const_mul (2 * K ^ 2)).add
      ((hnoise n).const_mul (2 * (a n) ^ 2))).mono'
      ((((had (n + 1)).mono (ℱ.le (n + 1))).sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
    filter_upwards [] with ω
    have he : X (n + 1) ω - z = (X n ω - z) - a n • (h (X n ω) + noise n ω) := by
      rw [hstep]; abel
    have hb : ‖X (n + 1) ω - z‖ ≤ K * ‖X n ω - z‖ + |a n| * ‖noise n ω‖ := by
      rw [he]
      have ht := norm_sub_le (X n ω - z) (a n • (h (X n ω) + noise n ω))
      rw [norm_smul, Real.norm_eq_abs] at ht
      have hu := mul_le_mul_of_nonneg_left
        ((norm_add_le (h (X n ω)) (noise n ω)).trans
          (add_le_add (hgrowth (X n ω)) (le_refl ‖noise n ω‖))) (abs_nonneg (a n))
      dsimp [K]
      nlinarith
    have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg
      (mul_nonneg hK (norm_nonneg _)) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))).mpr hb
    change ‖‖X (n + 1) ω - z‖ ^ 2‖ ≤
      2 * K ^ 2 * ‖X n ω - z‖ ^ 2 + 2 * (a n) ^ 2 * ‖noise n ω‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcross := sq_nonneg (K * ‖X n ω - z‖ - |a n| * ‖noise n ω‖)
    simp only [add_sq, sub_sq, mul_pow, sq_abs] at hs hcross
    nlinarith only [hs, hcross]

/-- Build the process from an initial second moment and the noise laws; all later distance
moments are proved from linear drift growth. -/
def SAProcess.of_initial_moments (H : HasRootDrift h z κ L) (X noise : ℕ → Ω → E)
    (had : StronglyAdapted ℱ X)
    (hstep : ∀ n ω, X (n + 1) ω = X n ω - a n • (h (X n ω) + noise n ω))
    (hinit : Integrable (fun ω => ‖X 0 ω - z‖ ^ 2) μ)
    (hni : ∀ n, Integrable (noise n) μ)
    (hns : ∀ n, Integrable (fun ω => ‖noise n ω‖ ^ 2) μ)
    (hcenter : ∀ n, μ[noise n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω => ‖noise n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ => σ ^ 2) :
    SAProcess h z a σ ℱ μ where
  X := X
  noise := noise
  step := hstep
  adapted := had
  distance_integrable := sa_distance_integrable X noise had hstep H.growth_nonneg H.growth hinit hns
  noise_integrable := hni
  noise_square_integrable := hns
  centered := hcenter
  variance := hvar

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
/-- The actual update and drift bounds give a pathwise squared-distance estimate. -/
theorem SAProcess.distance_step (P : SAProcess h z a σ ℱ μ)
    (H : HasRootDrift h z κ L) (ha : ∀ n, 0 ≤ a n) (n : ℕ) (ω : Ω) :
    ‖P.X (n + 1) ω - z‖ ^ 2 ≤
      (1 - 2 * κ * a n + 2 * L ^ 2 * (a n) ^ 2) * ‖P.X n ω - z‖ ^ 2 -
      (2 * a n) * inner ℝ (P.X n ω - z) (P.noise n ω) +
      (2 * (a n) ^ 2) * ‖P.noise n ω‖ ^ 2 := by
  rw [P.step, step_distance_sq, inner_add_right]
  have hg := H.growth (P.X n ω)
  have hg₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg H.growth_nonneg (norm_nonneg _))).mpr hg
  have hn := norm_add_le (h (P.X n ω)) (P.noise n ω)
  have hn₂ := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
  have hb : ‖h (P.X n ω) + P.noise n ω‖ ^ 2 ≤
      2 * L ^ 2 * ‖P.X n ω - z‖ ^ 2 + 2 * ‖P.noise n ω‖ ^ 2 := by
    nlinarith [sq_nonneg (‖h (P.X n ω)‖ - ‖P.noise n ω‖)]
  have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg (a n))
  have hd := mul_le_mul_of_nonneg_left (H.coercive (P.X n ω))
    (show 0 ≤ 2 * a n from mul_nonneg (by norm_num) (ha n))
  nlinarith

omit [IsProbabilityMeasure μ] in
/-- Conditional mean-zero noise eliminates the adapted distance/noise pairing. -/
theorem SAProcess.centered_pairing (P : SAProcess h z a σ ℱ μ) (n : ℕ) :
    Integrable (fun ω => inner ℝ (P.X n ω - z) (P.noise n ω)) μ ∧
      μ[fun ω => inner ℝ (P.X n ω - z) (P.noise n ω) | ℱ n] =ᵐ[μ] 0 := by
  have had : StronglyMeasurable[ℱ n] (fun ω => P.X n ω - z) :=
    (P.adapted n).sub stronglyMeasurable_const
  have hi : Integrable (fun ω => inner ℝ (P.X n ω - z) (P.noise n ω)) μ := by
    apply (((P.distance_integrable n).add (P.noise_square_integrable n)).div_const 2).mono'
      ((had.mono (ℱ.le n)).aestronglyMeasurable.inner (P.noise_integrable n).aestronglyMeasurable)
    filter_upwards [] with ω
    have hn := norm_inner_le_norm (𝕜 := ℝ) (P.X n ω - z) (P.noise n ω)
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖P.X n ω - z‖ - ‖P.noise n ω‖)]
  refine ⟨hi, ?_⟩
  have he := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ)
    had.aestronglyMeasurable hi (P.noise_integrable n)
  filter_upwards [he, P.centered n] with ω he hc
  convert! he using 1
  simp [hc]

/-- The Robbins–Siegmund recurrence is derived from the recursion and conditional noise moments. -/
theorem SAProcess.conditional_distance_step (P : SAProcess h z a σ ℱ μ)
    (H : HasRootDrift h z κ L) (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    μ[fun ω => ‖P.X (n + 1) ω - z‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω =>
      (1 + 2 * L ^ 2 * (a n) ^ 2) * ‖P.X n ω - z‖ ^ 2 +
      2 * σ ^ 2 * (a n) ^ 2 - (2 * κ * a n) * ‖P.X n ω - z‖ ^ 2 := by
  let V := fun ω => ‖P.X n ω - z‖ ^ 2
  let J := fun ω => inner ℝ (P.X n ω - z) (P.noise n ω)
  let N := fun ω => ‖P.noise n ω‖ ^ 2
  let C := 1 - 2 * κ * a n + 2 * L ^ 2 * (a n) ^ 2
  let R := C • V - (2 * a n) • J + (2 * (a n) ^ 2) • N
  have hVi : Integrable V μ := P.distance_integrable n
  have hJi : Integrable J μ := (P.centered_pairing n).1
  have hNi : Integrable N μ := P.noise_square_integrable n
  have hRi : Integrable R μ := ((hVi.smul C).sub (hJi.smul (2 * a n))).add
    (hNi.smul (2 * (a n) ^ 2))
  have hm := condExp_mono (m := ℱ n) (P.distance_integrable (n + 1)) hRi
    (Filter.Eventually.of_forall (P.distance_step H ha n))
  have he₁ := condExp_add (m := ℱ n) ((hVi.smul C).sub (hJi.smul (2 * a n)))
    (hNi.smul (2 * (a n) ^ 2))
  have he₂ := condExp_sub (m := ℱ n) (hVi.smul C) (hJi.smul (2 * a n))
  have hcv : μ[V | ℱ n] = V := condExp_of_stronglyMeasurable (ℱ.le n)
    (((P.adapted n).sub stronglyMeasurable_const).norm.pow 2) hVi
  filter_upwards [hm, he₁, he₂, condExp_smul (μ := μ) C V (ℱ n),
    condExp_smul (μ := μ) (2 * a n) J (ℱ n),
    condExp_smul (μ := μ) (2 * (a n) ^ 2) N (ℱ n),
    (P.centered_pairing n).2, P.variance n] with ω hm he₁ he₂ hc₁ hc₂ hc₃ hj hn
  change μ[fun ω => ‖P.X (n + 1) ω - z‖ ^ 2 | ℱ n] ω ≤ μ[R | ℱ n] ω at hm
  change μ[R | ℱ n] ω = _ at he₁
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he₁ he₂ hc₁ hc₂ hc₃
  rw [hcv] at hc₁
  have hj' : μ[J | ℱ n] ω = 0 := hj
  have hn' : μ[N | ℱ n] ω ≤ σ ^ 2 := hn
  have hmul := mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2 * (a n) ^ 2 by positivity)
  rw [he₁, he₂, hc₁, hc₂, hc₃, hj'] at hm
  dsimp [C, V] at hm
  nlinarith

/-- Robbins–Monro steps give almost-sure convergence of the actual iterates to the drift root. -/
theorem SAProcess.almost_sure_convergence (P : SAProcess h z a σ ℱ μ)
    (H : HasRootDrift h z κ L) (ha : ∀ n, 0 ≤ a n)
    (hdiv : ¬ Summable a) (hsq : Summable (fun n => (a n) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => P.X n ω) atTop (𝓝 z) := by
  let V := fun n ω => ‖P.X n ω - z‖ ^ 2
  have hVa : StronglyAdapted ℱ V := fun n =>
    ((P.adapted n).sub stronglyMeasurable_const).norm.pow 2
  have hκ : 0 < 2 * κ := mul_pos (by norm_num) H.positive
  have hc := robbins_siegmund (μ := μ) (ℱ := ℱ) (V := V)
    (β := fun n _ => 2 * L ^ 2 * (a n) ^ 2)
    (ξ := fun n _ => 2 * σ ^ 2 * (a n) ^ 2)
    (ζ := fun n ω => (2 * κ * a n) * V n ω)
    hVa (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const)
    (fun n => stronglyMeasurable_const.mul (hVa n))
    P.distance_integrable (fun _ => integrable_const _) (fun _ => integrable_const _)
    (fun n => (P.distance_integrable n).const_mul _)
    (fun _ _ => sq_nonneg _) (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun n ω => mul_nonneg (mul_nonneg hκ.le (ha n)) (sq_nonneg _))
    (P.conditional_distance_step H ha)
    (Filter.Eventually.of_forall (fun _ => hsq.mul_left (2 * L ^ 2)))
    (Filter.Eventually.of_forall (fun _ => hsq.mul_left (2 * σ ^ 2)))
  filter_upwards [hc.1, hc.2] with ω hv hs
  obtain ⟨c, hvc⟩ := hv
  have hs' : Summable (fun n => a n * V n ω) :=
    (summable_mul_left_iff (ne_of_gt hκ)).mp (by simpa only [mul_assoc] using hs)
  have hz := tendsto_zero_of_weighted_summable ha (fun n => sq_nonneg _) hdiv hvc hs'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn := (Real.continuous_sqrt.tendsto 0).comp hz
  simpa [Function.comp_def, V, Real.sqrt_sq_eq_abs] using hn

/-- Integrating the derived conditional estimate gives a deterministic mean-square recurrence. -/
theorem SAProcess.mean_square_step (P : SAProcess h z a σ ℱ μ)
    (H : HasRootDrift h z κ L) (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    (∫ ω, ‖P.X (n + 1) ω - z‖ ^ 2 ∂μ) ≤
      (1 + 2 * L ^ 2 * (a n) ^ 2) * (∫ ω, ‖P.X n ω - z‖ ^ 2 ∂μ) +
      2 * σ ^ 2 * (a n) ^ 2 - (2 * κ * a n) * (∫ ω, ‖P.X n ω - z‖ ^ 2 ∂μ) := by
  have hi := P.distance_integrable n
  have hleft := hi.const_mul (1 + 2 * L ^ 2 * (a n) ^ 2)
  have hnoise : Integrable (fun _ : Ω => 2 * σ ^ 2 * (a n) ^ 2) μ := integrable_const _
  have hdec := hi.const_mul (2 * κ * a n)
  have hm := integral_mono_ae integrable_condExp ((hleft.add hnoise).sub hdec)
    (P.conditional_distance_step H ha n)
  rw [integral_condExp (ℱ.le n)] at hm
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (hleft.add hnoise) hdec] at hm
  simp only [Pi.add_apply] at hm
  rw [integral_add hleft hnoise] at hm
  simpa only [integral_const_mul, integral_const, probReal_univ, one_smul] using hm

/-- Robbins–Monro steps also give mean-square convergence, using the integrated recurrence. -/
theorem SAProcess.mean_square_convergence (P : SAProcess h z a σ ℱ μ)
    (H : HasRootDrift h z κ L) (ha : ∀ n, 0 ≤ a n)
    (hdiv : ¬ Summable a) (hsq : Summable (fun n => (a n) ^ 2)) :
    Tendsto (fun n => ∫ ω, ‖P.X n ω - z‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let v := fun n => ∫ ω, ‖P.X n ω - z‖ ^ 2 ∂μ
  have hv (n : ℕ) : 0 ≤ v n := integral_nonneg (fun _ => sq_nonneg _)
  have hκ : 0 < 2 * κ := mul_pos (by norm_num) H.positive
  have hc := robbins_siegmund_deterministic (v := v)
    (β := fun n => 2 * L ^ 2 * (a n) ^ 2)
    (ξ := fun n => 2 * σ ^ 2 * (a n) ^ 2)
    (ζ := fun n => (2 * κ * a n) * v n)
    hv (fun _ => by positivity) (fun _ => by positivity)
    (fun n => mul_nonneg (mul_nonneg hκ.le (ha n)) (hv n))
    (P.mean_square_step H ha) (hsq.mul_left _) (hsq.mul_left _)
  obtain ⟨c, hc'⟩ := hc.1
  have hs : Summable (fun n => a n * v n) :=
    (summable_mul_left_iff (ne_of_gt hκ)).mp (by simpa only [mul_assoc] using hc.2)
  exact tendsto_zero_of_weighted_summable ha hv hdiv hc' hs

end OptLean4
