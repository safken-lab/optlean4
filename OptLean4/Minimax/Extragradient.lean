module

public import OptLean4.Stochastic.SGD
public import OptLean4.Adaptive.AdaGrad
import Mathlib.Tactic

/-! # Extragradient for monotone Lipschitz operators -/

@[expose] public section
namespace OptLean4
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity of an operator in a real inner product space. -/
def IsMonotoneOperator (F : E → E) : Prop :=
  ∀ x y, 0 ≤ inner ℝ (F x - F y) (x - y)

/-- A norm Lipschitz bound for an operator. -/
def IsLipschitzOperator (F : E → E) (L : ℝ) : Prop :=
  ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖

/-- The first, exploratory extragradient point. -/
def extragradientPredictor (F : E → E) (α : ℝ) (x : E) : E := x - α • F x

/-- Korpelevich's second evaluation updates from the original point. -/
def extragradientStep (F : E → E) (α : ℝ) (x : E) : E :=
  x - α • F (extragradientPredictor F α x)

/-- The exact two-direction squared-distance identity behind extragradient. -/
theorem extragradient_distance_identity (x z u v : E) (α : ℝ) :
    ‖x - α • v - z‖ ^ 2 = ‖x - z‖ ^ 2 - 2 * α * inner ℝ v (x - α • u - z) +
      α ^ 2 * ‖v - u‖ ^ 2 - ‖(x - α • u) - x‖ ^ 2 := by
  rw [step_distance_sq,
    show x - α • u - z = (x - z) - α • u by module,
    show (x - α • u) - x = -(α • u) by module,
    inner_sub_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_sub_sq_real v u, real_inner_comm v (x - z)]
  ring

/-- Lipschitz continuity controls the extragradient distance identity. -/
theorem extragradient_pairing_step {F : E → E} {L α : ℝ}
    (hL : IsLipschitzOperator F L) (x z : E) :
    2 * α * inner ℝ (F (extragradientPredictor F α x)) (extragradientPredictor F α x - z) ≤
      ‖x - z‖ ^ 2 - ‖extragradientStep F α x - z‖ ^ 2 -
        (1 - α ^ 2 * L ^ 2) * ‖extragradientPredictor F α x - x‖ ^ 2 := by
  have hi := extragradient_distance_identity x z (F x) (F (extragradientPredictor F α x)) α
  have hl := hL (extragradientPredictor F α x) x
  have hn : 0 ≤ L * ‖extragradientPredictor F α x - x‖ := (norm_nonneg _).trans hl
  have hs := (sq_le_sq₀ (norm_nonneg _) hn).mpr hl
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg α)
  change ‖extragradientStep F α x - z‖ ^ 2 = ‖x - z‖ ^ 2 -
    2 * α * inner ℝ (F (extragradientPredictor F α x)) (extragradientPredictor F α x - z) +
    α ^ 2 * ‖F (extragradientPredictor F α x) - F x‖ ^ 2 -
    ‖extragradientPredictor F α x - x‖ ^ 2 at hi
  nlinarith

/-- Extragradient decreases distance to a zero of a monotone Lipschitz operator. -/
theorem extragradient_one_step {F : E → E} {L α : ℝ}
    (hmono : IsMonotoneOperator F) (hL : IsLipschitzOperator F L) (hα : 0 ≤ α)
    (x x_star : E) (hzero : F x_star = 0) :
    ‖extragradientStep F α x - x_star‖ ^ 2 ≤ ‖x - x_star‖ ^ 2 -
      (1 - α ^ 2 * L ^ 2) * ‖extragradientPredictor F α x - x‖ ^ 2 := by
  have hi := extragradient_pairing_step (α := α) hL x x_star
  have hm := hmono (extragradientPredictor F α x) x_star
  rw [hzero, sub_zero] at hm
  have hp := mul_nonneg (show 0 ≤ 2 * α by positivity) hm
  linarith

/-- Under a stable step, extragradient pays for a comparator's monotone VI pairing. -/
theorem extragradient_vi_step {F : E → E} {L α : ℝ}
    (hmono : IsMonotoneOperator F) (hL : IsLipschitzOperator F L)
    (hLp : 0 < L) (hα : 0 < α) (hsmall : α < 1 / L) (x z : E) :
    2 * α * inner ℝ (F z) (extragradientPredictor F α x - z) ≤
      ‖x - z‖ ^ 2 - ‖extragradientStep F α x - z‖ ^ 2 := by
  have hi := extragradient_pairing_step (α := α) hL x z
  have hm := hmono (extragradientPredictor F α x) z
  rw [inner_sub_left] at hm
  have hpair := mul_nonneg (show 0 ≤ 2 * α by positivity) hm
  have haL : α * L < 1 := (lt_div_iff₀ hLp).mp hsmall
  have hcoef : 0 ≤ 1 - α ^ 2 * L ^ 2 := by nlinarith [mul_nonneg hα.le hLp.le]
  have hn := mul_nonneg hcoef (sq_nonneg ‖extragradientPredictor F α x - x‖)
  linarith

/-- The averaged exploratory iterates satisfy a pointwise inverse-time variational inequality bound. -/
theorem extragradient_ergodic_vi_rate {F : E → E} {L α : ℝ}
    (hmono : IsMonotoneOperator F) (hL : IsLipschitzOperator F L)
    (hLp : 0 < L) (hα : 0 < α) (hsmall : α < 1 / L)
    (x : ℕ → E) (hstep : ∀ k, x (k + 1) = extragradientStep F α (x k))
    {T : ℕ} (hT : 0 < T) (z : E) :
    inner ℝ (F z) (ergodicAverage (fun k => extragradientPredictor F α (x k)) T - z) ≤
      ‖x 0 - z‖ ^ 2 / (2 * α * T) := by
  have ht : ∀ t, 2 * α * (∑ k ∈ Finset.range t, inner ℝ (F z) (extragradientPredictor F α (x k) - z)) ≤
      ‖x 0 - z‖ ^ 2 - ‖x t - z‖ ^ 2 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, hstep t]
      have hh := extragradient_vi_step hmono hL hLp hα hsmall (x t) z
      linarith
  have hsum := ht T
  have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have heq : (T : ℝ) * inner ℝ (F z)
      (ergodicAverage (fun k => extragradientPredictor F α (x k)) T - z) =
      ∑ k ∈ Finset.range T, inner ℝ (F z) (extragradientPredictor F α (x k) - z) := by
    simp only [ergodicAverage, inner_sub_right, inner_smul_right, inner_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  apply (le_div_iff₀ (show 0 < 2 * α * T by positivity)).mpr
  rw [← heq] at hsum
  nlinarith [sq_nonneg ‖x T - z‖]

/-- The Minty variational gap over a specified test set. -/
noncomputable def variationalGap (F : E → E) (C : Set E) (y : E) : ℝ :=
  sSup ((fun z => inner ℝ (F z) (y - z)) '' C)

/-- On a bounded test set, the supremum VI gap has an explicit inverse-time bound. -/
theorem extragradient_bounded_gap_rate {F : E → E} {L α R : ℝ} {C : Set E}
    (hmono : IsMonotoneOperator F) (hL : IsLipschitzOperator F L)
    (hLp : 0 < L) (hα : 0 < α) (hsmall : α < 1 / L)
    (x : ℕ → E) (hstep : ∀ k, x (k + 1) = extragradientStep F α (x k))
    (hC : C.Nonempty) (hR : ∀ z ∈ C, ‖x 0 - z‖ ≤ R) {T : ℕ} (hT : 0 < T) :
    variationalGap F C (ergodicAverage (fun k => extragradientPredictor F α (x k)) T) ≤
      R ^ 2 / (2 * α * T) := by
  apply csSup_le (hC.image _)
  rintro _ ⟨z, hz, rfl⟩
  have hh := extragradient_ergodic_vi_rate hmono hL hLp hα hsmall x hstep hT z
  have hn : 0 ≤ R := (norm_nonneg _).trans (hR z hz)
  exact hh.trans (div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hn).mpr (hR z hz)) (by positivity))

end OptLean4
