module

public import OptLean4.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # First-order oracles

Stochastic samples live on an arbitrary probability space. Integrability of the
gradient and its squared norm is explicit, so unbiasedness refers to a genuine
Bochner expectation. Centered-square integrability is derived, not assumed.
-/

@[expose] public section

namespace OptLean4

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An exact first-order oracle certified by Mathlib's gradient predicate. -/
structure GradientOracle [CompleteSpace E] (f : E → ℝ) where
  /-- The direction returned at each query point. -/
  gradient : E → E
  /-- The direction is the objective's gradient. -/
  hasGradient : ∀ x, HasGradientAt f (gradient x) x

/-- An unbiased stochastic gradient with uniformly bounded variance. -/
structure StochasticGradientOracle (Ω : Type*) [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (g : E → E) (σ : ℝ) where
  /-- The gradient sample at a fixed query point. -/
  G : E → Ω → E
  /-- Samples are Bochner integrable, including the necessary measurability. -/
  integrable : ∀ x, Integrable (G x)
  /-- The squared norm has a finite expectation. -/
  square_integrable : ∀ x, Integrable (fun ω => ‖G x ω‖ ^ 2)
  /-- The sample expectation equals the specified exact gradient. -/
  unbiased : ∀ x, ∫ ω, G x ω = g x
  /-- Centered second moments are uniformly bounded. -/
  variance_bound : ∀ x, ∫ ω, ‖G x ω - g x‖ ^ 2 ≤ σ ^ 2

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
variable {g : E → E} {σ : ℝ}

/-- Finite second moments imply integrability of the centered squared norm. -/
theorem StochasticGradientOracle.variance_integrable (O : StochasticGradientOracle Ω g σ)
    (x : E) : Integrable (fun ω => ‖O.G x ω - g x‖ ^ 2) := by
  simp_rw [norm_sub_sq_real]
  exact ((O.square_integrable x).sub (((O.integrable x).inner_const (g x)).const_mul 2)).add
    (integrable_const _)

variable [CompleteSpace E]

/-- The second moment decomposes into squared mean plus variance. -/
theorem StochasticGradientOracle.second_moment_identity (O : StochasticGradientOracle Ω g σ)
    (x : E) : (∫ ω, ‖O.G x ω‖ ^ 2) = (∫ ω, ‖O.G x ω - g x‖ ^ 2) + ‖g x‖ ^ 2 := by
  have hi : Integrable (fun ω => inner ℝ (g x) (O.G x ω)) :=
    (O.integrable x).const_inner (g x)
  have ht : Integrable (fun ω => 2 * inner ℝ (g x) (O.G x ω)) := hi.const_mul 2
  have hs : Integrable (fun ω => ‖O.G x ω‖ ^ 2 - 2 * inner ℝ (g x) (O.G x ω)) :=
    (O.square_integrable x).sub ht
  have hv : (∫ ω, ‖O.G x ω - g x‖ ^ 2) = (∫ ω, ‖O.G x ω‖ ^ 2) - ‖g x‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, real_inner_comm (g x)]
    rw [integral_add hs (integrable_const _),
      integral_sub (O.square_integrable x) ht, integral_const_mul,
      integral_inner (O.integrable x), O.unbiased]
    simp
    ring
  linarith

/-- Unbiasedness and bounded variance control the uncentered second moment. -/
theorem StochasticGradientOracle.second_moment_bound (O : StochasticGradientOracle Ω g σ)
    (x : E) : (∫ ω, ‖O.G x ω‖ ^ 2) ≤ ‖g x‖ ^ 2 + σ ^ 2 := by
  rw [O.second_moment_identity]
  linarith [O.variance_bound x]

end OptLean4
