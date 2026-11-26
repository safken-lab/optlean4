module

public import OptLean4.Oracle
public import OptLean4.Deterministic.GradDescent
import Mathlib.Tactic

/-! # Stochastic gradient descent

One-step results use actual Bochner expectations on a probability space.
The multi-step interface expresses fresh resampling through a transition law
for integrable test functions; it does not assume a convergence recurrence.
-/

@[expose] public section

namespace OptLean4

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {g : E → E} {L α μ f_star σ : ℝ}
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- Negation preserves the Lipschitz-gradient constant. -/
theorem HasLipschitzGradient.neg (h : HasLipschitzGradient f g L) :
    HasLipschitzGradient (fun x => -f x) (fun x => -g x) L := by
  refine ⟨h.1, ?_, ?_⟩
  · intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    convert! (h.2.1 x).hasFDerivAt.neg using 1
    simp
  · intro x y
    simpa only [neg_sub_neg, norm_sub_rev] using h.2.2 x y

/-- The smooth quadratic model applies to every search direction, including noisy ones. -/
theorem direction_step_upper_bound (h : HasLipschitzGradient f g L) (x v : E) (α : ℝ) :
    f (x - α • v) ≤ f x - α * inner ℝ (g x) v + (L * α ^ 2 / 2) * ‖v‖ ^ 2 := by
  have hd := descent_lemma h x (x - α • v)
  simp only [sub_sub_cancel_left, inner_neg_right, inner_smul_right,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hd
  nlinarith

/-- Smooth objectives of one-step samples are integrable by quadratic domination. -/
theorem sgd_objective_integrable (h : HasLipschitzGradient f g L)
    (O : StochasticGradientOracle Ω g σ) (x : E) (α : ℝ) :
    Integrable (fun ω => f (x - α • O.G x ω)) := by
  have ha : Integrable (fun ω => f x - α * inner ℝ (g x) (O.G x ω)) :=
    (integrable_const _).sub (((O.integrable x).const_inner (g x)).const_mul α)
  have hb : Integrable (fun ω => (L * α ^ 2 / 2) * ‖O.G x ω‖ ^ 2) :=
    (O.square_integrable x).const_mul _
  have hm : AEStronglyMeasurable (fun ω => f (x - α • O.G x ω)) :=
    h.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub ((O.integrable x).aestronglyMeasurable.const_smul α))
  apply (ha.abs.add hb).mono' hm
  filter_upwards [] with ω
  have hu := direction_step_upper_bound h x (O.G x ω) α
  have hl := direction_step_upper_bound h.neg x (O.G x ω) α
  simp only [inner_neg_left] at hl
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (f x - α * inner ℝ (g x) (O.G x ω))]
  · linarith [le_abs_self (f x - α * inner ℝ (g x) (O.G x ω))]

/-- Expected one-step SGD descent under unbiasedness and bounded variance. -/
theorem sgd_one_step_expectation (h : HasLipschitzGradient f g L)
    (O : StochasticGradientOracle Ω g σ) (x : E) (α : ℝ) :
    (∫ ω, f (x - α • O.G x ω)) ≤
      f x - α * (1 - L * α / 2) * ‖g x‖ ^ 2 + (L * α ^ 2 / 2) * σ ^ 2 := by
  have ha : Integrable (fun ω => f x - α * inner ℝ (g x) (O.G x ω)) :=
    (integrable_const _).sub (((O.integrable x).const_inner (g x)).const_mul α)
  have hb : Integrable (fun ω => (L * α ^ 2 / 2) * ‖O.G x ω‖ ^ 2) :=
    (O.square_integrable x).const_mul _
  have hi := integral_mono (sgd_objective_integrable h O x α) (ha.add hb)
    (fun ω => direction_step_upper_bound h x (O.G x ω) α)
  simp only [Pi.add_apply] at hi
  rw [integral_add ha hb, integral_sub (integrable_const _)
    (((O.integrable x).const_inner (g x)).const_mul α),
    integral_const_mul, integral_const_mul, integral_inner (O.integrable x), O.unbiased] at hi
  simp at hi
  have hc : 0 ≤ L * α ^ 2 / 2 := by positivity [h.1]
  have hm := mul_le_mul_of_nonneg_left (O.second_moment_bound x) hc
  nlinarith

/-- An admissible step simplifies expected descent to a gradient-square decrease plus noise. -/
theorem sgd_one_step_descent (h : HasLipschitzGradient f g L)
    (O : StochasticGradientOracle Ω g σ) (hL : 0 < L)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (x : E) :
    (∫ ω, f (x - α • O.G x ω)) ≤
      f x - (α / 2) * ‖g x‖ ^ 2 + (L * α ^ 2 / 2) * σ ^ 2 := by
  have hi := sgd_one_step_expectation h O x α
  have hαL' : L * α ≤ 1 := by
    have := (le_div_iff₀ hL).mp hαL
    nlinarith
  have hn := mul_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hαL')) (sq_nonneg ‖g x‖)
  nlinarith

/-- PL turns expected descent into a one-step affine contraction. -/
theorem sgd_pl_one_step (h : HasLipschitzGradient f g L)
    (hpl : SatisfiesPL f g f_star μ) (O : StochasticGradientOracle Ω g σ)
    (hL : 0 < L) (hα : 0 < α) (hαL : α ≤ 1 / L) (x : E) :
    (∫ ω, f (x - α • O.G x ω)) - f_star ≤
      (1 - μ * α) * (f x - f_star) + (L * α ^ 2 / 2) * σ ^ 2 := by
  have hd := sgd_one_step_descent h O hL hα hαL x
  have hp := mul_le_mul_of_nonneg_left (hpl.2 x) hα.le
  nlinarith

/-- A process whose marginal transitions use a fresh sample from the oracle.
The law is stated for every integrable real test function, independently of any
objective or convergence bound. `Ξ` carries trajectories and `Ω` carries fresh noise. -/
structure SGDProcess (O : StochasticGradientOracle Ω g σ) (α : ℝ)
    (Ξ : Type*) [MeasureSpace Ξ] [IsProbabilityMeasure (volume : Measure Ξ)] where
  /-- The deterministic initial point. -/
  initial : E
  /-- The random iterate at each time. -/
  iterate : ℕ → Ξ → E
  /-- Each iterate is strongly measurable up to null sets. -/
  measurable : ∀ k, AEStronglyMeasurable (iterate k)
  /-- Every trajectory starts at `initial`. -/
  initial_eq : ∀ ξ, iterate 0 ξ = initial
  /-- The fresh-sample transition identity for integrable observables. -/
  transition : ∀ (k : ℕ) (φ : E → ℝ),
    Integrable (fun ξ => φ (iterate (k + 1) ξ)) →
    Integrable (fun ξ => ∫ ω, φ (iterate k ξ - α • O.G (iterate k ξ) ω)) →
    (∫ ξ, φ (iterate (k + 1) ξ)) =
      ∫ ξ, ∫ ω, φ (iterate k ξ - α • O.G (iterate k ξ) ω)

variable {Ξ : Type*} [MeasureSpace Ξ] [IsProbabilityMeasure (volume : Measure Ξ)]

/-- Integrating the pointwise PL bound gives the process's affine expectation recurrence. -/
theorem sgd_pl_expected_step (h : HasLipschitzGradient f g L)
    (hpl : SatisfiesPL f g f_star μ) (O : StochasticGradientOracle Ω g σ)
    (hL : 0 < L) (hα : 0 < α) (hαL : α ≤ 1 / L) (P : SGDProcess O α Ξ)
    (hobj : ∀ k, Integrable (fun ξ => f (P.iterate k ξ)))
    (hkernel : ∀ k, Integrable
      (fun ξ => ∫ ω, f (P.iterate k ξ - α • O.G (P.iterate k ξ) ω))) (k : ℕ) :
    (∫ ξ, f (P.iterate (k + 1) ξ)) - f_star ≤
      (1 - μ * α) * ((∫ ξ, f (P.iterate k ξ)) - f_star) + (L * α ^ 2 / 2) * σ ^ 2 := by
  have ha : Integrable (fun ξ => (1 - μ * α) * f (P.iterate k ξ)) :=
    (hobj k).const_mul _
  have hb : Integrable (fun _ξ : Ξ => μ * α * f_star + (L * α ^ 2 / 2) * σ ^ 2) :=
    integrable_const _
  have hi := integral_mono (hkernel k) (ha.add hb) (fun ξ => by
    have hs := sgd_pl_one_step h hpl O hL hα hαL (P.iterate k ξ)
    dsimp only [Pi.add_apply]
    nlinarith)
  simp only [Pi.add_apply] at hi
  rw [integral_add ha hb, integral_const_mul] at hi
  simp at hi
  rw [P.transition k f (hobj (k + 1)) (hkernel k)]
  nlinarith

/-- Constant-step SGD converges geometrically up to the classical PL noise ball.
Objective and kernel integrability are explicit, and the process supplies the
fresh-sample law. The condition `μ * α ≤ 1` makes the contraction nonnegative. -/
theorem sgd_pl_constant_step_rate (h : HasLipschitzGradient f g L)
    (hpl : SatisfiesPL f g f_star μ) (O : StochasticGradientOracle Ω g σ)
    (hL : 0 < L) (hα : 0 < α) (hαL : α ≤ 1 / L) (hμα : μ * α ≤ 1)
    (P : SGDProcess O α Ξ)
    (hobj : ∀ k, Integrable (fun ξ => f (P.iterate k ξ)))
    (hkernel : ∀ k, Integrable
      (fun ξ => ∫ ω, f (P.iterate k ξ - α • O.G (P.iterate k ξ) ω))) (k : ℕ) :
    (∫ ξ, f (P.iterate k ξ) - f_star) ≤
      (1 - μ * α) ^ k * (f P.initial - f_star) + (L * α * σ ^ 2) / (2 * μ) := by
  have hμ := hpl.1
  have hnoise : (1 - (1 - μ * α)) * (L * α * σ ^ 2 / (2 * μ)) =
      (L * α ^ 2 / 2) * σ ^ 2 := by
    field_simp
    ring
  have hrec (n : ℕ) : (∫ ξ, f (P.iterate (n + 1) ξ)) - f_star ≤
      (1 - μ * α) * ((∫ ξ, f (P.iterate n ξ)) - f_star) +
        (1 - (1 - μ * α)) * (L * α * σ ^ 2 / (2 * μ)) := by
    rw [hnoise]
    exact sgd_pl_expected_step h hpl O hL hα hαL P hobj hkernel n
  have hb := affine_recurrence_noise_bound
    (u := fun n => (∫ ξ, f (P.iterate n ξ)) - f_star) (sub_nonneg.mpr hμα)
    (by positivity : 0 ≤ L * α * σ ^ 2 / (2 * μ)) hrec k
  have hinit : (∫ ξ, f (P.iterate 0 ξ)) = f P.initial := by simp [P.initial_eq]
  rw [hinit] at hb
  simpa only [integral_sub (hobj k) (integrable_const f_star), integral_const,
    probReal_univ, one_smul] using hb

/-- The PL noise-ball theorem applies to strongly convex objectives. -/
theorem sgd_strong_convex_constant_step_rate (h : HasLipschitzGradient f g L)
    (hsc : IsStrongConvexWithGrad f g μ) (hμ : 0 < μ)
    (O : StochasticGradientOracle Ω g σ) (hL : 0 < L)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (hμα : μ * α ≤ 1)
    (z : E) (P : SGDProcess O α Ξ)
    (hobj : ∀ k, Integrable (fun ξ => f (P.iterate k ξ)))
    (hkernel : ∀ k, Integrable
      (fun ξ => ∫ ω, f (P.iterate k ξ - α • O.G (P.iterate k ξ) ω))) (k : ℕ) :
    (∫ ξ, f (P.iterate k ξ) - f z) ≤
      (1 - μ * α) ^ k * (f P.initial - f z) + (L * α * σ ^ 2) / (2 * μ) :=
  sgd_pl_constant_step_rate h (hsc.satisfies_pl hμ z) O hL hα hαL hμα P hobj hkernel k

omit [CompleteSpace E] in
/-- The squared-distance identity underlying stochastic convex regret bounds. -/
theorem step_distance_sq (x z v : E) (α : ℝ) :
    ‖(x - α • v) - z‖ ^ 2 = ‖x - z‖ ^ 2 -
      (2 * α) * inner ℝ (x - z) v + α ^ 2 * ‖v‖ ^ 2 := by
  rw [show (x - α • v) - z = (x - z) - α • v by abel,
    norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

omit [CompleteSpace E] in
/-- One stochastic step has an integrable squared distance from any fixed reference point. -/
theorem sgd_distance_integrable (O : StochasticGradientOracle Ω g σ) (x z : E) (α : ℝ) :
    Integrable (fun ω => ‖(x - α • O.G x ω) - z‖ ^ 2) := by
  simp_rw [step_distance_sq]
  exact ((integrable_const _).sub
    (((O.integrable x).const_inner (x - z)).const_mul (2 * α))).add
      ((O.square_integrable x).const_mul (α ^ 2))

/-- The exact expected squared-distance identity for an unbiased oracle. -/
theorem sgd_distance_identity (O : StochasticGradientOracle Ω g σ) (x z : E) (α : ℝ) :
    (∫ ω, ‖(x - α • O.G x ω) - z‖ ^ 2) = ‖x - z‖ ^ 2 -
      (2 * α) * inner ℝ (x - z) (g x) + α ^ 2 * (∫ ω, ‖O.G x ω‖ ^ 2) := by
  have ht : Integrable (fun ω => (2 * α) * inner ℝ (x - z) (O.G x ω)) :=
    ((O.integrable x).const_inner (x - z)).const_mul _
  have ha : Integrable (fun ω => ‖x - z‖ ^ 2 - (2 * α) * inner ℝ (x - z) (O.G x ω)) :=
    (integrable_const _).sub ht
  have hb : Integrable (fun ω => α ^ 2 * ‖O.G x ω‖ ^ 2) :=
    (O.square_integrable x).const_mul _
  simp_rw [step_distance_sq]
  rw [integral_add ha hb, integral_sub (integrable_const _) ht,
    integral_const_mul, integral_const_mul, integral_inner (O.integrable x), O.unbiased]
  simp

/-- A bounded raw second moment gives the standard convex SGD distance estimate. -/
theorem sgd_convex_distance_step (hc : IsStrongConvexWithGrad f g 0)
    (O : StochasticGradientOracle Ω g σ) {M : ℝ}
    (hM : ∀ x, (∫ ω, ‖O.G x ω‖ ^ 2) ≤ M ^ 2) (hα : 0 < α) (x z : E) :
    2 * α * (f x - f z) ≤ ‖x - z‖ ^ 2 -
      (∫ ω, ‖(x - α • O.G x ω) - z‖ ^ 2) + α ^ 2 * M ^ 2 := by
  have hs := hc.2 x z
  simp only [zero_div, zero_mul, add_zero] at hs
  have hin : inner ℝ (x - z) (g x) = -inner ℝ (g x) (z - x) := by
    rw [← real_inner_comm (x - z) (g x), show x - z = -(z - x) by abel, inner_neg_right]
  rw [sgd_distance_identity O x z α, hin]
  have hm := mul_le_mul_of_nonneg_left (hM x) (sq_nonneg α)
  have hc' := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * α)
  nlinarith

/-- The fresh-sample law lifts the convex distance bound to random iterates. -/
theorem sgd_convex_expected_step (hc : IsStrongConvexWithGrad f g 0)
    (O : StochasticGradientOracle Ω g σ) {M : ℝ}
    (hM : ∀ x, (∫ ω, ‖O.G x ω‖ ^ 2) ≤ M ^ 2) (hα : 0 < α)
    (z : E) (P : SGDProcess O α Ξ)
    (hobj : ∀ k, Integrable (fun ξ => f (P.iterate k ξ)))
    (hdist : ∀ k, Integrable (fun ξ => ‖P.iterate k ξ - z‖ ^ 2))
    (hkernel : ∀ k, Integrable
      (fun ξ => ∫ ω, ‖(P.iterate k ξ - α • O.G (P.iterate k ξ) ω) - z‖ ^ 2)) (k : ℕ) :
    2 * α * ((∫ ξ, f (P.iterate k ξ)) - f z) ≤
      (∫ ξ, ‖P.iterate k ξ - z‖ ^ 2) -
        (∫ ξ, ‖P.iterate (k + 1) ξ - z‖ ^ 2) + α ^ 2 * M ^ 2 := by
  have hl : Integrable (fun ξ => 2 * α * (f (P.iterate k ξ) - f z)) :=
    ((hobj k).sub (integrable_const _)).const_mul _
  have hr : Integrable (fun ξ => ‖P.iterate k ξ - z‖ ^ 2 -
      (∫ ω, ‖(P.iterate k ξ - α • O.G (P.iterate k ξ) ω) - z‖ ^ 2)) :=
    (hdist k).sub (hkernel k)
  have hi := integral_mono hl (hr.add (integrable_const (α ^ 2 * M ^ 2)))
    (fun ξ => sgd_convex_distance_step hc O hM hα (P.iterate k ξ) z)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_sub (hobj k) (integrable_const _),
    integral_add hr (integrable_const _), integral_sub (hdist k) (hkernel k)] at hi
  simp only [integral_const, probReal_univ, one_smul] at hi
  rw [P.transition k (fun y => ‖y - z‖ ^ 2) (hdist (k + 1)) (hkernel k)]
  exact hi

/-- Convex SGD's average expected gap is bounded by a distance term plus a sampling term.
The assumption is a uniformly bounded raw second moment, as in the classical
convex SGD theorem. Taking the step proportional to `1 / √k` yields `O(1/√k)`. -/
theorem sgd_convex_average_rate (hc : IsStrongConvexWithGrad f g 0)
    (O : StochasticGradientOracle Ω g σ) {M : ℝ}
    (hM : ∀ x, (∫ ω, ‖O.G x ω‖ ^ 2) ≤ M ^ 2) (hα : 0 < α)
    (z : E) (P : SGDProcess O α Ξ)
    (hobj : ∀ k, Integrable (fun ξ => f (P.iterate k ξ)))
    (hdist : ∀ k, Integrable (fun ξ => ‖P.iterate k ξ - z‖ ^ 2))
    (hkernel : ∀ k, Integrable
      (fun ξ => ∫ ω, ‖(P.iterate k ξ - α • O.G (P.iterate k ξ) ω) - z‖ ^ 2))
    (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range k, ((∫ ξ, f (P.iterate i ξ)) - f z)) / k ≤
      ‖P.initial - z‖ ^ 2 / (2 * α * k) + α * M ^ 2 / 2 := by
  have hsum (n : ℕ) :
      2 * α * (∑ i ∈ Finset.range n, ((∫ ξ, f (P.iterate i ξ)) - f z)) ≤
        (∫ ξ, ‖P.iterate 0 ξ - z‖ ^ 2) - (∫ ξ, ‖P.iterate n ξ - z‖ ^ 2) +
          n * α ^ 2 * M ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := sgd_convex_expected_step hc O hM hα z P hobj hdist hkernel n
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      nlinarith
  have hb := hsum k
  have hn : 0 ≤ ∫ ξ, ‖P.iterate k ξ - z‖ ^ 2 :=
    integral_nonneg fun ξ => sq_nonneg _
  have hinit : (∫ ξ, ‖P.iterate 0 ξ - z‖ ^ 2) = ‖P.initial - z‖ ^ 2 := by
    simp [P.initial_eq]
  rw [hinit] at hb
  have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  apply (div_le_iff₀ hkp).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * α)).mp
  have heq : (2 * α) * ((‖P.initial - z‖ ^ 2 / (2 * α * k) + α * M ^ 2 / 2) * k) =
      ‖P.initial - z‖ ^ 2 + k * α ^ 2 * M ^ 2 := by
    field_simp
  rw [heq]
  nlinarith

end OptLean4
