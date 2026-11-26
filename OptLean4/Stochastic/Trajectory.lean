module

public import OptLean4.Stochastic.SGD
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # Sampled trajectories and conditional first-order oracles

The recursive trajectory can use any measurable noise sequence, including an
i.i.d. sequence on a product probability space. `FilteredSGD` records the weaker
martingale-difference assumptions actually needed by the expectation proofs.
-/

@[expose] public section
namespace OptLean4
open MeasureTheory ProbabilityTheory

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- SGD driven by an explicit sequence of noise samples and varying deterministic steps. -/
def sgdTrajectory (G : E → Ξ → E) (α : ℕ → ℝ) (x₀ : E) (ξ : ℕ → Ω → Ξ) : ℕ → Ω → E
  | 0 => fun _ => x₀
  | k + 1 => fun ω => sgdTrajectory G α x₀ ξ k ω -
      α k • G (sgdTrajectory G α x₀ ξ k ω) (ξ k ω)

/-- The sampled trajectory starts at its specified deterministic initial point. -/
@[simp] theorem sgdTrajectory_zero (G : E → Ξ → E) (α : ℕ → ℝ) (x₀ : E)
    (ξ : ℕ → Ω → Ξ) (ω : Ω) : sgdTrajectory G α x₀ ξ 0 ω = x₀ := rfl

/-- The sampled trajectory satisfies the SGD update exactly, on every sample path. -/
theorem sgdTrajectory_succ (G : E → Ξ → E) (α : ℕ → ℝ) (x₀ : E)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    sgdTrajectory G α x₀ ξ (k + 1) ω = sgdTrajectory G α x₀ ξ k ω -
      α k • G (sgdTrajectory G α x₀ ξ k ω) (ξ k ω) := rfl

/-- Joint measurability of the oracle and measurable noise give measurable iterates. -/
theorem sgdTrajectory_measurable [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : E → Ξ → E) (hG : Measurable (Function.uncurry G)) (α : ℕ → ℝ) (x₀ : E)
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    Measurable (sgdTrajectory G α x₀ ξ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact ih.sub ((hG.comp (ih.prodMk (hξ k))).const_smul (α k))

/-- Integrable sampled directions give integrable finite-time iterates. -/
theorem sgdTrajectory_integrable [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (G : E → Ξ → E) (α : ℕ → ℝ) (x₀ : E) (ξ : ℕ → Ω → Ξ)
    (hD : ∀ k, Integrable (fun ω => G (sgdTrajectory G α x₀ ξ k ω) (ξ k ω))) (k : ℕ) :
    Integrable (sgdTrajectory G α x₀ ξ k) := by
  induction k with
  | zero => exact integrable_const _
  | succ k ih => exact ih.sub ((hD k).smul (α k))

variable [CompleteSpace E] [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- A filtered SGD trajectory with conditional unbiasedness and conditional bounded variance.
Moment assumptions ensure that every scalar and vector expectation used below is genuine. -/
structure FilteredSGD (g : E → E) (α : ℕ → ℝ) (σ : ℝ) where
  /-- Information available before the next stochastic update. -/
  filtration : Filtration ℕ (inferInstance : MeasurableSpace Ω)
  /-- Initial deterministic state. -/
  initial : E
  /-- Random iterates. -/
  X : ℕ → Ω → E
  /-- Sampled search directions. -/
  D : ℕ → Ω → E
  /-- Initialization on each trajectory. -/
  initial_eq : ∀ ω, X 0 ω = initial
  /-- Actual pathwise SGD recursion. -/
  step : ∀ k ω, X (k + 1) ω = X k ω - α k • D k ω
  /-- The current iterate is known before sampling the next direction. -/
  iterate_adapted : ∀ k, AEStronglyMeasurable[filtration k] (X k) volume
  /-- Finite second moment of each iterate. -/
  iterate_square_integrable : ∀ k, Integrable (fun ω => ‖X k ω‖ ^ 2)
  /-- The true gradient is known before sampling the direction. -/
  gradient_adapted : ∀ k, AEStronglyMeasurable[filtration k] (fun ω => g (X k ω)) volume
  /-- Bochner integrability of sampled directions. -/
  direction_integrable : ∀ k, Integrable (D k)
  /-- Finite raw second moment of sampled directions. -/
  direction_square_integrable : ∀ k, Integrable (fun ω => ‖D k ω‖ ^ 2)
  /-- Finite second moment of the true gradient along the trajectory. -/
  gradient_square_integrable : ∀ k, Integrable (fun ω => ‖g (X k ω)‖ ^ 2)
  /-- Integrability of the alignment observable. -/
  alignment_integrable : ∀ k, Integrable (fun ω => inner ℝ (g (X k ω)) (D k ω))
  /-- Conditional unbiasedness, expressed with Mathlib's Bochner conditional expectation. -/
  unbiased : ∀ k, volume[D k | filtration k] =ᵐ[volume] fun ω => g (X k ω)
  /-- Conditional centered variance bound. -/
  variance_bound : ∀ k,
    volume[fun ω => ‖D k ω - g (X k ω)‖ ^ 2 | filtration k] ≤ᵐ[volume] fun _ => σ ^ 2

/-- Every exact-gradient trajectory defines a filtered SGD process with zero noise.
This constructor witnesses compatibility of the moment, adaptedness, and conditional laws;
it does not assume any descent or convergence inequality. -/
noncomputable def FilteredSGD.ofDeterministic (g : E → E) (α : ℕ → ℝ)
    (x : ℕ → E) (hx : ∀ k, x (k + 1) = x k - α k • g (x k)) :
    FilteredSGD (Ω := Ω) g α 0 where
  filtration := Filtration.const ℕ inferInstance le_rfl
  initial := x 0
  X := fun k _ => x k
  D := fun k _ => g (x k)
  initial_eq := fun _ => rfl
  step := fun k _ => hx k
  iterate_adapted := fun _ => aestronglyMeasurable_const
  iterate_square_integrable := fun _ => integrable_const _
  gradient_adapted := fun _ => aestronglyMeasurable_const
  direction_integrable := fun _ => integrable_const _
  direction_square_integrable := fun _ => integrable_const _
  gradient_square_integrable := fun _ => integrable_const _
  alignment_integrable := fun _ => integrable_const _
  unbiased := fun _ => by simp [condExp_const]
  variance_bound := fun _ => by
    simp
    exact Filter.Eventually.of_forall (fun _ => le_rfl)

variable {g : E → E} {α : ℕ → ℝ} {σ : ℝ}

omit [CompleteSpace E] in
/-- The pathwise recursion and integrable directions imply integrable iterates. -/
theorem FilteredSGD.iterate_integrable (P : FilteredSGD (Ω := Ω) g α σ) (k : ℕ) :
    Integrable (P.X k) := by
  induction k with
  | zero =>
    rw [show P.X 0 = fun _ => P.initial from funext P.initial_eq]
    exact integrable_const _
  | succ k ih =>
    change Integrable (fun ω => P.X (k + 1) ω)
    simp_rw [P.step]
    exact ih.sub ((P.direction_integrable k).smul (α k))

/-- Conditional unbiasedness determines the expected alignment with the true gradient. -/
theorem FilteredSGD.expected_alignment (P : FilteredSGD (Ω := Ω) g α σ) (k : ℕ) :
    (∫ ω, inner ℝ (g (P.X k ω)) (P.D k ω)) = ∫ ω, ‖g (P.X k ω)‖ ^ 2 := by
  have hp := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ)
    (P.gradient_adapted k) (P.alignment_integrable k) (P.direction_integrable k)
  have heq : volume[fun ω => inner ℝ (g (P.X k ω)) (P.D k ω) | P.filtration k]
      =ᵐ[volume] fun ω => ‖g (P.X k ω)‖ ^ 2 := by
    filter_upwards [hp, P.unbiased k] with ω hω hu
    convert! hω using 1
    simp [hu]
    exact (real_inner_self_eq_norm_sq (g (P.X k ω))).symm
  rw [← integral_condExp (P.filtration.le k)]
  exact integral_congr_ae heq

/-- Conditional variance control implies the unconditional raw second-moment bound. -/
theorem FilteredSGD.second_moment_bound (P : FilteredSGD (Ω := Ω) g α σ) (k : ℕ) :
    (∫ ω, ‖P.D k ω‖ ^ 2) ≤ (∫ ω, ‖g (P.X k ω)‖ ^ 2) + σ ^ 2 := by
  have ht : Integrable (fun ω => 2 * inner ℝ (g (P.X k ω)) (P.D k ω)) :=
    (P.alignment_integrable k).const_mul 2
  have hs : Integrable (fun ω => ‖P.D k ω‖ ^ 2 - 2 * inner ℝ (g (P.X k ω)) (P.D k ω)) :=
    (P.direction_square_integrable k).sub ht
  have hv := integral_mono_ae (integrable_condExp (μ := volume))
    (integrable_const (σ ^ 2)) (P.variance_bound k)
  rw [integral_condExp (P.filtration.le k)] at hv
  simp only [integral_const, probReal_univ, one_smul] at hv
  simp_rw [norm_sub_sq_real, real_inner_comm (g (P.X k _))] at hv
  rw [integral_add hs (P.gradient_square_integrable k),
    integral_sub (P.direction_square_integrable k) ht, integral_const_mul,
    P.expected_alignment] at hv
  linarith

/-- The one-step smooth model and the tower property give full expected descent. -/
theorem iterated_expectation_descent {f : E → ℝ} {L : ℝ}
    (h : HasLipschitzGradient f g L) (P : FilteredSGD (Ω := Ω) g α σ)
    (hobj : ∀ k, Integrable (fun ω => f (P.X k ω))) (k : ℕ) :
    (∫ ω, f (P.X (k + 1) ω)) ≤ (∫ ω, f (P.X k ω)) -
      α k * (1 - L * α k / 2) * (∫ ω, ‖g (P.X k ω)‖ ^ 2) +
      (L * (α k) ^ 2 / 2) * σ ^ 2 := by
  have ht : Integrable (fun ω => α k * inner ℝ (g (P.X k ω)) (P.D k ω)) :=
    (P.alignment_integrable k).const_mul _
  have ha : Integrable (fun ω => f (P.X k ω) - α k * inner ℝ (g (P.X k ω)) (P.D k ω)) :=
    (hobj k).sub ht
  have hb : Integrable (fun ω => (L * (α k) ^ 2 / 2) * ‖P.D k ω‖ ^ 2) :=
    (P.direction_square_integrable k).const_mul _
  have hi := integral_mono (hobj (k + 1)) (ha.add hb) (fun ω => by
    simpa only [P.step, Pi.add_apply] using direction_step_upper_bound h (P.X k ω) (P.D k ω) (α k))
  simp only [Pi.add_apply] at hi
  rw [integral_add ha hb, integral_sub (hobj k) ht, integral_const_mul, integral_const_mul,
    P.expected_alignment] at hi
  have hm := mul_le_mul_of_nonneg_left (P.second_moment_bound k)
    (by positivity [h.1] : 0 ≤ L * (α k) ^ 2 / 2)
  nlinarith

section Minibatch
variable [MeasurableSpace E] [BorelSpace E]

/-- The arithmetic mean of finitely many sampled directions. -/
noncomputable def minibatchMean {b : ℕ} (Y : Fin b → Ω → E) (ω : Ω) : E :=
  (b : ℝ)⁻¹ • ∑ i, Y i ω

omit [CompleteSpace E] [IsProbabilityMeasure (volume : Measure Ω)]
  [MeasurableSpace E] [BorelSpace E] in
/-- Averaging integrable estimators with a common mean preserves unbiasedness. -/
theorem minibatch_unbiased {b : ℕ} (hb : 0 < b) (Y : Fin b → Ω → E) (v : E)
    (hY : ∀ i, Integrable (Y i)) (hmean : ∀ i, ∫ ω, Y i ω = v) :
    (∫ ω, minibatchMean Y ω) = v := by
  simp only [minibatchMean]
  rw [integral_smul, integral_finsetSum Finset.univ (fun i _ => hY i)]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb.ne'), one_smul]

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Independent centered Hilbert-space samples have additive second moments. -/
theorem independent_sum_second_moment {b : ℕ} (Y : Fin b → Ω → E)
    (hind : iIndepFun Y volume) (hY : ∀ i, Integrable (Y i))
    (hsq : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 2))
    (hmean : ∀ i, ∫ ω, Y i ω = 0) :
    (∫ ω, ‖∑ i, Y i ω‖ ^ 2) = ∑ i, ∫ ω, ‖Y i ω‖ ^ 2 := by
  have hinner (i j : Fin b) : Integrable (fun ω => inner ℝ (Y i ω) (Y j ω)) := by
    by_cases hij : i = j
    · subst j
      simpa only [real_inner_self_eq_norm_sq] using hsq i
    · exact (hind.indepFun hij).integrable_bilin (hY i) (hY j) (innerSL ℝ)
  have hrow (i : Fin b) : Integrable (fun ω => ∑ j, inner ℝ (Y i ω) (Y j ω)) :=
    integrable_finsetSum _ (fun j _ => hinner i j)
  have hcross (i j : Fin b) (hij : i ≠ j) :
      (∫ ω, inner ℝ (Y i ω) (Y j ω)) = 0 := by
    have hh := (hind.indepFun hij).integral_bilin (hY i) (hY j) (innerSL ℝ)
    rw [hmean i, hmean j] at hh
    exact hh.trans (by simp)
  calc
    (∫ ω, ‖∑ i, Y i ω‖ ^ 2) = ∑ i, ∑ j, ∫ ω, inner ℝ (Y i ω) (Y j ω) := by
      simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
      rw [integral_finsetSum Finset.univ (fun i _ => hrow i)]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hinner i j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [real_inner_self_eq_norm_sq]
      · intro j _ hji
        exact hcross i j hji.symm
      · simp

/-- A batch of `b` independent unbiased estimators has variance at most `σ² / b`. -/
theorem minibatch_variance_reduction {b : ℕ} (hb : 0 < b) (Y : Fin b → Ω → E) (v : E)
    (hind : iIndepFun Y volume) (hY : ∀ i, Integrable (Y i))
    (hsq : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 2))
    (hmean : ∀ i, ∫ ω, Y i ω = v)
    (hvar : ∀ i, (∫ ω, ‖Y i ω - v‖ ^ 2) ≤ σ ^ 2) :
    (∫ ω, minibatchMean Y ω) = v ∧
      (∫ ω, ‖minibatchMean Y ω - v‖ ^ 2) ≤ σ ^ 2 / b := by
  refine ⟨minibatch_unbiased hb Y v hY hmean, ?_⟩
  let Z := fun i ω => Y i ω - v
  have hZ (i : Fin b) : Integrable (Z i) := (hY i).sub (integrable_const _)
  have hZsq (i : Fin b) : Integrable (fun ω => ‖Z i ω‖ ^ 2) := by
    simp only [Z, norm_sub_sq_real]
    exact ((hsq i).sub (((hY i).inner_const v).const_mul 2)).add (integrable_const _)
  have hZmean (i : Fin b) : (∫ ω, Z i ω) = 0 := by
    simp only [Z, integral_sub (hY i) (integrable_const v), hmean,
      integral_const, probReal_univ, one_smul, sub_self]
  have hZind : iIndepFun Z volume := hind.comp (fun _ y => y - v) (fun _ => measurable_id.sub_const v)
  have hsum := independent_sum_second_moment Z hZind hZ hZsq hZmean
  have hbound : (∫ ω, ‖∑ i, Z i ω‖ ^ 2) ≤ (b : ℝ) * σ ^ 2 := by
    rw [hsum]
    calc
      _ ≤ ∑ _i : Fin b, σ ^ 2 := Finset.sum_le_sum fun i _ => hvar i
      _ = _ := by simp
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hcenter (ω : Ω) : minibatchMean Y ω - v = (b : ℝ)⁻¹ • ∑ i, Z i ω := by
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb0, one_smul]
    rfl
  simp_rw [hcenter, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul]
  calc
    _ ≤ (b : ℝ)⁻¹ ^ 2 * ((b : ℝ) * σ ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = _ := by field_simp

end Minibatch
end OptLean4
