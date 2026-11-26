module

public import OptLean4.Oracle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Heavy-tailed moment primitives and generalized `(L₀, L₁)`-smoothness

This module defines bounded central `p`-th moments for `1 < p ≤ 2` using `Real.rpow`,
with explicit integrability of both the random vector and its centered `p`-th moment,
and formalizes the symmetric max-norm variant of generalized `(L₀, L₁)`-smoothness:

`‖g x - g y‖ ≤ (L₀ + L₁ * max ‖g x‖ ‖g y‖) * ‖x - y‖`.

Under the explicit locality condition `L₁ * ‖y - x‖ ≤ 1 / 2`, integrating the
directional derivative along the segment yields a local quadratic upper model
with local curvature `2 * (L₀ + L₁ * ‖g x‖)`.
-/

@[expose] public section

namespace OptLean4

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section HeavyTailed

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- A random vector with a genuine finite central `p`-th moment for `1 < p ≤ 2`.
Both integrability of `ξ` (so the Bochner expectation is genuine) and integrability
of `‖ξ - E[ξ]‖ ^ p` are explicit fields. -/
structure HasBoundedCentralMoment (ξ : Ω → E) (p σ : ℝ) : Prop where
  /-- Moment exponent strictly greater than one. -/
  one_lt_p : 1 < p
  /-- Moment exponent at most two. -/
  p_le_two : p ≤ 2
  /-- Nonnegative moment scale. -/
  scale_nonneg : 0 ≤ σ
  /-- Bochner integrability of the random vector. -/
  integrable : Integrable ξ
  /-- Integrability of the centered `p`-th moment. -/
  moment_integrable : Integrable (fun ω => ‖ξ ω - ∫ ω', ξ ω'‖ ^ p)
  /-- Centered `p`-th moment bound `E[‖ξ - E[ξ]‖ ^ p] ≤ σ ^ p`. -/
  moment_bound : (∫ ω, ‖ξ ω - ∫ ω', ξ ω'‖ ^ p) ≤ σ ^ p

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- A finite-variance random vector satisfies `HasBoundedCentralMoment` at `p = 2`. -/
theorem HasBoundedCentralMoment.of_variance {ξ : Ω → E} {σ : ℝ}
    (hσ : 0 ≤ σ) (hξ : Integrable ξ)
    (hsq : Integrable (fun ω => ‖ξ ω - ∫ ω', ξ ω'‖ ^ 2))
    (hvar : (∫ ω, ‖ξ ω - ∫ ω', ξ ω'‖ ^ 2) ≤ σ ^ 2) :
    HasBoundedCentralMoment ξ 2 σ where
  one_lt_p := by norm_num
  p_le_two := le_rfl
  scale_nonneg := hσ
  integrable := hξ
  moment_integrable := by simpa only [Real.rpow_two] using hsq
  moment_bound := by simpa only [Real.rpow_two] using hvar

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- At `p = 2`, `HasBoundedCentralMoment` recovers the centered variance bound. -/
theorem HasBoundedCentralMoment.variance_bound {ξ : Ω → E} {σ : ℝ}
    (h : HasBoundedCentralMoment ξ 2 σ) :
    Integrable (fun ω => ‖ξ ω - ∫ ω', ξ ω'‖ ^ 2) ∧
      (∫ ω, ‖ξ ω - ∫ ω', ξ ω'‖ ^ 2) ≤ σ ^ 2 := by
  refine ⟨?_, ?_⟩
  · simpa only [Real.rpow_two] using h.moment_integrable
  · simpa only [Real.rpow_two] using h.moment_bound

/-- Every `StochasticGradientOracle` with nonnegative scale `σ` satisfies
`HasBoundedCentralMoment` with `p = 2` at each query point. -/
theorem StochasticGradientOracle.hasBoundedCentralMoment {g : E → E} {σ : ℝ}
    (O : StochasticGradientOracle Ω g σ) (hσ : 0 ≤ σ) (x : E) :
    HasBoundedCentralMoment (O.G x) 2 σ := by
  apply HasBoundedCentralMoment.of_variance hσ (O.integrable x)
  · simpa only [O.unbiased x] using O.variance_integrable x
  · simpa only [O.unbiased x] using O.variance_bound x

/-- A deterministic constant random vector has zero central `p`-th moment for any `1 < p ≤ 2`. -/
theorem hasBoundedCentralMoment_const [CompleteSpace E] (c : E) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    HasBoundedCentralMoment (Ω := Ω) (fun _ => c) p 0 where
  one_lt_p := hp1
  p_le_two := hp2
  scale_nonneg := le_rfl
  integrable := integrable_const c
  moment_integrable := integrable_const _
  moment_bound := by
    have hp0 : p ≠ 0 := by linarith
    have hc : (∫ _ω : Ω, c) = c := by simp
    simp [hc, Real.zero_rpow hp0]

end HeavyTailed

section GeneralizedSmoothness

variable [CompleteSpace E]

/-- Generalized `(L₀, L₁)`-smoothness (symmetric max-norm gradient-Lipschitz variant):
`f` has gradient `g` everywhere and
`‖g x - g y‖ ≤ (L₀ + L₁ * max ‖g x‖ ‖g y‖) * ‖x - y‖`.
Setting `L₁ = 0` recovers standard `L₀`-Lipschitz gradient smoothness. -/
def HasGeneralizedSmoothness (f : E → ℝ) (g : E → E) (L₀ L₁ : ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ (∀ x, HasGradientAt f (g x) x) ∧
    ∀ x y, ‖g x - g y‖ ≤ (L₀ + L₁ * max ‖g x‖ ‖g y‖) * ‖x - y‖

/-- Standard `L`-Lipschitz gradient smoothness is the `L₁ = 0` specialization of
generalized `(L₀, L₁)`-smoothness. -/
theorem HasLipschitzGradient.hasGeneralizedSmoothness {f : E → ℝ} {g : E → E} {L : ℝ}
    (h : HasLipschitzGradient f g L) : HasGeneralizedSmoothness f g L 0 := by
  refine ⟨h.1, le_rfl, h.2.1, fun x y => ?_⟩
  simpa using h.2.2 x y

/-- A generalized `(L₀, L₁)`-smooth objective is continuous. -/
theorem HasGeneralizedSmoothness.continuous {f : E → ℝ} {g : E → E} {L₀ L₁ : ℝ}
    (h : HasGeneralizedSmoothness f g L₀ L₁) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.2.2.1 x).continuousAt

/-- Within the locality radius `L₁ * ‖z - x‖ ≤ 1 / 2`, the gradient variation from `x`
is linearly bounded by `2 * (L₀ + L₁ * ‖g x‖) * ‖z - x‖`. -/
theorem HasGeneralizedSmoothness.gradient_bound_local {f : E → ℝ} {g : E → E} {L₀ L₁ : ℝ}
    (h : HasGeneralizedSmoothness f g L₀ L₁) {x z : E} (hloc : L₁ * ‖z - x‖ ≤ 1 / 2) :
    ‖g z - g x‖ ≤ 2 * (L₀ + L₁ * ‖g x‖) * ‖z - x‖ := by
  have hlip := h.2.2.2 z x
  have htri : ‖g z‖ ≤ ‖g x‖ + ‖g z - g x‖ := by
    calc
      ‖g z‖ = ‖g x + (g z - g x)‖ := by congr 1; abel
      _ ≤ ‖g x‖ + ‖g z - g x‖ := norm_add_le _ _
  have hmax : max ‖g z‖ ‖g x‖ ≤ ‖g x‖ + ‖g z - g x‖ :=
    max_le htri (le_add_of_nonneg_right (norm_nonneg _))
  have hmul : L₁ * max ‖g z‖ ‖g x‖ ≤ L₁ * (‖g x‖ + ‖g z - g x‖) :=
    mul_le_mul_of_nonneg_left hmax h.2.1
  have hstep : ‖g z - g x‖ ≤ (L₀ + L₁ * (‖g x‖ + ‖g z - g x‖)) * ‖z - x‖ :=
    hlip.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hmul) (norm_nonneg _))
  have hhalf : (L₁ * ‖z - x‖) * ‖g z - g x‖ ≤ (1 / 2 : ℝ) * ‖g z - g x‖ :=
    mul_le_mul_of_nonneg_right hloc (norm_nonneg _)
  nlinarith

/-- Local descent lemma for generalized `(L₀, L₁)`-smooth objectives.
Under the explicit short-step condition `L₁ * ‖y - x‖ ≤ 1 / 2`, integrating the
directional derivative along `t ↦ x + t • (y - x)` gives the local quadratic upper model
`f y ≤ f x + ⟨g x, y - x⟩ + (L₀ + L₁ * ‖g x‖) * ‖y - x‖ ^ 2`. -/
theorem generalized_smooth_descent_lemma {f : E → ℝ} {g : E → E} {L₀ L₁ : ℝ}
    (h : HasGeneralizedSmoothness f g L₀ L₁) {x y : E} (hloc : L₁ * ‖y - x‖ ≤ 1 / 2) :
    f y ≤ f x + inner ℝ (g x) (y - x) + (L₀ + L₁ * ‖g x‖) * ‖y - x‖ ^ 2 := by
  let d := y - x
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => f (x + t • d))
      (inner ℝ (g (x + t • d)) d) t := by
    convert! (h.2.2.1 (x + t • d)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const d).const_add x) using 1
    simp
  have hc : Continuous (fun t : ℝ => f (x + t • d)) :=
    h.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hφ : Continuous (fun t : ℝ => inner ℝ (g x) d + (2 * (L₀ + L₁ * ‖g x‖) * ‖d‖ ^ 2) * t) := by
    fun_prop
  have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      inner ℝ (g (x + t • d)) d ≤
        inner ℝ (g x) d + (2 * (L₀ + L₁ * ‖g x‖) * ‖d‖ ^ 2) * t := by
    have hnorm : ‖(x + t • d) - x‖ = t * ‖d‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
    have hloct : L₁ * ‖(x + t • d) - x‖ ≤ 1 / 2 := by
      rw [hnorm]
      have ht1 : t * ‖d‖ ≤ ‖d‖ := by nlinarith [ht.2, norm_nonneg d]
      exact (mul_le_mul_of_nonneg_left ht1 h.2.1).trans hloc
    have hgl := h.gradient_bound_local hloct
    rw [hnorm] at hgl
    have hi := norm_inner_le_norm (𝕜 := ℝ) (g (x + t • d) - g x) d
    rw [Real.norm_eq_abs, inner_sub_left] at hi
    have hm := mul_le_mul_of_nonneg_right hgl (norm_nonneg d)
    have ha := le_abs_self (inner ℝ (g (x + t • d)) d - inner ℝ (g x) d)
    nlinarith
  have hint := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) hφ.integrableOn_Icc hbound
  have heval : (∫ t in (0 : ℝ)..1,
      inner ℝ (g x) d + (2 * (L₀ + L₁ * ‖g x‖) * ‖d‖ ^ 2) * t) =
      inner ℝ (g x) d + (L₀ + L₁ * ‖g x‖) * ‖d‖ ^ 2 := by
    have hlin : IntervalIntegrable (fun t : ℝ => (2 * (L₀ + L₁ * ‖g x‖) * ‖d‖ ^ 2) * t)
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const hlin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  rw [heval] at hint
  simpa [d, add_comm, add_left_comm, add_assoc] using (sub_le_iff_le_add.mp hint)

/-- Local upper bound along an arbitrary direction step `x - α • v` for a generalized
`(L₀, L₁)`-smooth objective, under the locality condition `L₁ * |α| * ‖v‖ ≤ 1 / 2`. -/
theorem generalized_smooth_step_upper_bound {f : E → ℝ} {g : E → E} {L₀ L₁ α : ℝ}
    (h : HasGeneralizedSmoothness f g L₀ L₁) (x v : E)
    (hloc : L₁ * |α| * ‖v‖ ≤ 1 / 2) :
    f (x - α • v) ≤ f x - α * inner ℝ (g x) v + (L₀ + L₁ * ‖g x‖) * α ^ 2 * ‖v‖ ^ 2 := by
  have hloc' : L₁ * ‖(x - α • v) - x‖ ≤ 1 / 2 := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
    linarith
  have hd := generalized_smooth_descent_lemma h hloc'
  simp only [sub_sub_cancel_left, inner_neg_right, inner_smul_right,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hd
  nlinarith

/-- One exact gradient step on a generalized `(L₀, L₁)`-smooth objective decreases the
objective by `(α / 2) * ‖g x‖ ^ 2` whenever the step is locally admissible. -/
theorem generalized_smooth_gd_one_step {f : E → ℝ} {g : E → E} {L₀ L₁ α : ℝ}
    (h : HasGeneralizedSmoothness f g L₀ L₁) (x : E) (hα : 0 ≤ α)
    (hloc : L₁ * α * ‖g x‖ ≤ 1 / 2) (hsmall : (L₀ + L₁ * ‖g x‖) * α ≤ 1 / 2) :
    f (x - α • g x) ≤ f x - (α / 2) * ‖g x‖ ^ 2 := by
  have hloc' : L₁ * |α| * ‖g x‖ ≤ 1 / 2 := by rwa [abs_of_nonneg hα]
  have hd := generalized_smooth_step_upper_bound h x (g x) hloc'
  rw [real_inner_self_eq_norm_sq] at hd
  have hm := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hα (sq_nonneg ‖g x‖))
  nlinarith

end GeneralizedSmoothness

end OptLean4
