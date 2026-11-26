module

public import OptLean4.Nonsmooth.Proximal
import Mathlib.Tactic

/-! # Set-valued monotone operators, resolvents, and operator splitting

This module formalizes set-valued monotone operators `A : E → Set E` on a real
inner product space:

1. Set-valued monotonicity (`IsSetMonotone`) and strong monotonicity (`IsSetStronglyMonotone`).
2. The resolvent relation `IsResolvent A γ u v` (`u ∈ v + γ • A v`), uniqueness,
   firm non-expansiveness, non-expansiveness, and zero-set fixed-point characterization.
3. The subdifferential operator `subdiffOp f` is monotone, and its resolvent coincides
   with `IsProxStep`.
4. Reflected resolvent (Cayley operator) non-expansiveness and one-step Douglas–Rachford
   fixed-point contraction/Fejér monotonicity.
-/

@[expose] public section

namespace OptLean4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set-valued operator `A : E → Set E` is monotone if
`⟨u₁ - u₂, x₁ - x₂⟩ ≥ 0` whenever `u₁ ∈ A x₁` and `u₂ ∈ A x₂`. -/
def IsSetMonotone (A : E → Set E) : Prop :=
  ∀ x₁ x₂ u₁ u₂, u₁ ∈ A x₁ → u₂ ∈ A x₂ → 0 ≤ inner ℝ (u₁ - u₂) (x₁ - x₂)

/-- A set-valued operator `A : E → Set E` is `μ`-strongly monotone if
`μ * ‖x₁ - x₂‖² ≤ ⟨u₁ - u₂, x₁ - x₂⟩` whenever `u₁ ∈ A x₁` and `u₂ ∈ A x₂`. -/
def IsSetStronglyMonotone (A : E → Set E) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ x₁ x₂ u₁ u₂, u₁ ∈ A x₁ → u₂ ∈ A x₂ →
    μ * ‖x₁ - x₂‖ ^ 2 ≤ inner ℝ (u₁ - u₂) (x₁ - x₂)

/-- Strongly monotone set-valued operators are monotone. -/
theorem IsSetStronglyMonotone.monotone {A : E → Set E} {μ : ℝ}
    (h : IsSetStronglyMonotone A μ) : IsSetMonotone A :=
  fun x₁ x₂ u₁ u₂ h₁ h₂ => (mul_nonneg h.1 (sq_nonneg _)).trans (h.2 x₁ x₂ u₁ u₂ h₁ h₂)

/-- The subdifferential operator `x ↦ {g | IsSubgradient f g x}` is always monotone. -/
theorem isSetMonotone_subdiff (f : E → ℝ) :
    IsSetMonotone (fun x => {g : E | IsSubgradient f g x}) := by
  intro x₁ x₂ u₁ u₂ h₁ h₂
  have s₁ := h₁ x₂
  have s₂ := h₂ x₁
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at s₁
  rw [inner_sub_left]
  linarith

/-- The resolvent relation `v ∈ J_{γA}(u)`, meaning `(1 / γ) • (u - v) ∈ A v`. -/
def IsResolvent (A : E → Set E) (γ : ℝ) (u v : E) : Prop :=
  (1 / γ) • (u - v) ∈ A v

/-- The proximal step `IsProxStep f γ u v` is literally the resolvent of the
subdifferential operator of `f`. -/
theorem isProxStep_iff_isResolvent_subdiff (f : E → ℝ) (γ : ℝ) (u v : E) :
    IsProxStep f γ u v ↔ IsResolvent (fun x => {g : E | IsSubgradient f g x}) γ u v :=
  Iff.rfl

/-- The resolvent of a monotone operator is firmly non-expansive:
`‖v₁ - v₂‖² ≤ ⟨u₁ - u₂, v₁ - v₂⟩`. -/
theorem IsResolvent.firmly_nonexpansive {A : E → Set E} {γ : ℝ}
    (hA : IsSetMonotone A) (hγ : 0 < γ) {u₁ u₂ v₁ v₂ : E}
    (h₁ : IsResolvent A γ u₁ v₁) (h₂ : IsResolvent A γ u₂ v₂) :
    ‖v₁ - v₂‖ ^ 2 ≤ inner ℝ (u₁ - u₂) (v₁ - v₂) := by
  have hm := hA v₁ v₂ _ _ h₁ h₂
  rw [← smul_sub, real_inner_smul_left,
    show (u₁ - v₁) - (u₂ - v₂) = (u₁ - u₂) - (v₁ - v₂) by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at hm
  have hmul := mul_le_mul_of_nonneg_left hm hγ.le
  have hcancel : γ * ((1 / γ) * (inner ℝ (u₁ - u₂) (v₁ - v₂) - ‖v₁ - v₂‖ ^ 2)) =
      inner ℝ (u₁ - u₂) (v₁ - v₂) - ‖v₁ - v₂‖ ^ 2 := by field_simp
  rw [mul_zero, hcancel] at hmul
  linarith

/-- The resolvent of a monotone operator is single-valued (unique). -/
theorem IsResolvent.unique {A : E → Set E} {γ : ℝ}
    (hA : IsSetMonotone A) (hγ : 0 < γ) {u v₁ v₂ : E}
    (h₁ : IsResolvent A γ u v₁) (h₂ : IsResolvent A γ u v₂) :
    v₁ = v₂ := by
  have hf := h₁.firmly_nonexpansive hA hγ h₂
  simp only [sub_self, inner_zero_left] at hf
  have h0 : ‖v₁ - v₂‖ = 0 := by nlinarith [sq_nonneg ‖v₁ - v₂‖, norm_nonneg (v₁ - v₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- The resolvent of a monotone operator is non-expansive. -/
theorem IsResolvent.nonexpansive {A : E → Set E} {γ : ℝ}
    (hA : IsSetMonotone A) (hγ : 0 < γ) {u₁ u₂ v₁ v₂ : E}
    (h₁ : IsResolvent A γ u₁ v₁) (h₂ : IsResolvent A γ u₂ v₂) :
    ‖v₁ - v₂‖ ≤ ‖u₁ - u₂‖ := by
  have hf := h₁.firmly_nonexpansive hA hγ h₂
  have hcs := real_inner_le_norm (u₁ - u₂) (v₁ - v₂)
  by_cases h0 : ‖v₁ - v₂‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖v₁ - v₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Fixed points of the resolvent `J_{γA}` are exactly the zeros of `A`:
`IsResolvent A γ x x ↔ 0 ∈ A x`. -/
theorem IsResolvent.fixed_point_iff_zero {A : E → Set E} {γ : ℝ} {x : E} :
    IsResolvent A γ x x ↔ (0 : E) ∈ A x := by
  simp [IsResolvent]

/-- The reflected resolvent (Cayley operator) `R = 2 J_{γA} - I` is non-expansive. -/
theorem reflected_resolvent_nonexpansive {A : E → Set E} {γ : ℝ}
    (hA : IsSetMonotone A) (hγ : 0 < γ) {u₁ u₂ v₁ v₂ : E}
    (h₁ : IsResolvent A γ u₁ v₁) (h₂ : IsResolvent A γ u₂ v₂) :
    ‖((2 : ℝ) • v₁ - u₁) - ((2 : ℝ) • v₂ - u₂)‖ ≤ ‖u₁ - u₂‖ := by
  have hf := h₁.firmly_nonexpansive hA hγ h₂
  have hsq : ‖((2 : ℝ) • v₁ - u₁) - ((2 : ℝ) • v₂ - u₂)‖ ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := by
    have heq : ((2 : ℝ) • v₁ - u₁) - ((2 : ℝ) • v₂ - u₂) =
        (2 : ℝ) • (v₁ - v₂) - (u₁ - u₂) := by module
    rw [heq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      real_inner_smul_left, real_inner_comm (u₁ - u₂) (v₁ - v₂)]
    nlinarith
  nlinarith [sq_nonneg (‖((2 : ℝ) • v₁ - u₁) - ((2 : ℝ) • v₂ - u₂)‖ - ‖u₁ - u₂‖),
    norm_nonneg (((2 : ℝ) • v₁ - u₁) - ((2 : ℝ) • v₂ - u₂)), norm_nonneg (u₁ - u₂)]

/-- One Douglas–Rachford splitting step `z⁺ = (1 / 2) • (z + R_B(R_A(z)))` is
firmly non-expansive, hence Fejér-monotone with respect to every fixed point `z_star`. -/
theorem douglas_rachford_fejer_step {A B : E → Set E} {γ : ℝ}
    (hA : IsSetMonotone A) (hB : IsSetMonotone B) (hγ : 0 < γ)
    {z x y z_star x_star y_star : E}
    (hx : IsResolvent A γ z x) (hy : IsResolvent B γ ((2 : ℝ) • x - z) y)
    (hx_star : IsResolvent A γ z_star x_star)
    (hy_star : IsResolvent B γ ((2 : ℝ) • x_star - z_star) y_star)
    (hfix : x_star = y_star) :
    ‖(z + (y - x)) - z_star‖ ^ 2 + ‖y - x‖ ^ 2 ≤ ‖z - z_star‖ ^ 2 := by
  let rA := (2 : ℝ) • x - z
  let rA_star := (2 : ℝ) • x_star - z_star
  let rB := (2 : ℝ) • y - rA
  let rB_star := (2 : ℝ) • y_star - rA_star
  have h1 := reflected_resolvent_nonexpansive hA hγ hx hx_star
  have h2 := reflected_resolvent_nonexpansive hB hγ hy hy_star
  have hcomp : ‖rB - rB_star‖ ≤ ‖z - z_star‖ := h2.trans h1
  have hsq : ‖rB - rB_star‖ ^ 2 ≤ ‖z - z_star‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hcomp
  have hrB_star : rB_star = z_star := by
    dsimp [rB_star, rA_star]
    rw [hfix]
    module
  have hmid : (z + (y - x)) - z_star = (1 / 2 : ℝ) • ((z - z_star) + (rB - rB_star)) := by
    rw [hrB_star]
    dsimp [rB, rA]
    module
  have hdiff : y - x = (1 / 2 : ℝ) • ((rB - rB_star) - (z - z_star)) := by
    rw [hrB_star]
    dsimp [rB, rA]
    module
  rw [hmid, hdiff, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow, mul_pow,
    norm_add_sq_real (z - z_star) (rB - rB_star),
    norm_sub_sq_real (rB - rB_star) (z - z_star),
    real_inner_comm (z - z_star) (rB - rB_star)]
  nlinarith

end OptLean4
