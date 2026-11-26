module

public import OptLean4.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Gradient descent

The smoothness inequality is proved by integrating the directional derivative
along the segment joining the two points. Linear convergence uses the PL
inequality and an explicitly nonnegative contraction factor.
-/

@[expose] public section

namespace OptLean4

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {g : E → E} {L α μ f_star : ℝ}

/-- The descent lemma, obtained from FTC along `t ↦ x + t • (y - x)`. -/
theorem descent_lemma (h : HasLipschitzGradient f g L) (x y : E) :
    f y ≤ f x + inner ℝ (g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let d := y - x
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => f (x + t • d))
      (inner ℝ (g (x + t • d)) d) t := by
    convert! (h.2.1 (x + t • d)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const d).const_add x) using 1
    simp
  have hc : Continuous (fun t : ℝ => f (x + t • d)) :=
    h.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hφ : Continuous (fun t : ℝ => inner ℝ (g x) d + (L * ‖d‖ ^ 2) * t) := by
    fun_prop
  have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      inner ℝ (g (x + t • d)) d ≤ inner ℝ (g x) d + (L * ‖d‖ ^ 2) * t := by
    have hl := h.2.2 (x + t • d) x
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1.le] at hl
    have hi := norm_inner_le_norm (𝕜 := ℝ) (g (x + t • d) - g x) d
    rw [Real.norm_eq_abs, inner_sub_left] at hi
    have hm := mul_le_mul_of_nonneg_right hl (norm_nonneg d)
    have ha := le_abs_self (inner ℝ (g (x + t • d)) d - inner ℝ (g x) d)
    nlinarith
  have hint := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) hφ.integrableOn_Icc hbound
  have heval : (∫ t in (0 : ℝ)..1, inner ℝ (g x) d + (L * ‖d‖ ^ 2) * t) =
      inner ℝ (g x) d + (L / 2) * ‖d‖ ^ 2 := by
    have hlin : IntervalIntegrable (fun t : ℝ => (L * ‖d‖ ^ 2) * t)
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const hlin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  rw [heval] at hint
  simpa [d, add_comm, add_left_comm, add_assoc] using (sub_le_iff_le_add.mp hint)

/-- The smooth quadratic upper bound after an arbitrary gradient step. -/
theorem gd_step_upper_bound (h : HasLipschitzGradient f g L) (x : E) (α : ℝ) :
    f (x - α • g x) ≤ f x - α * (1 - L * α / 2) * ‖g x‖ ^ 2 := by
  have hd := descent_lemma h x (x - α • g x)
  simp only [sub_sub_cancel_left, inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hd
  nlinarith

/-- A positive step of at most `1 / L` decreases the objective by a gradient-square term. -/
theorem gd_one_step_descent (h : HasLipschitzGradient f g L) (hL : 0 < L)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (x : E) :
    f (x - α • g x) ≤ f x - (α / 2) * ‖g x‖ ^ 2 := by
  have hαL' : L * α ≤ 1 := by
    have := (le_div_iff₀ hL).mp hαL
    nlinarith
  have hd := gd_step_upper_bound h x α
  have hm := mul_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hαL')) (sq_nonneg ‖g x‖)
  nlinarith

/-- PL gives a one-step contraction whenever the step is admissible. -/
theorem gd_pl_one_step (h : HasLipschitzGradient f g L) (hpl : SatisfiesPL f g f_star μ)
    (hL : 0 < L) (hα : 0 < α) (hαL : α ≤ 1 / L) (x : E) :
    f (x - α • g x) - f_star ≤ (1 - μ * α) * (f x - f_star) := by
  have hd := gd_one_step_descent h hL hα hαL x
  have hp := mul_le_mul_of_nonneg_left (hpl.2 x) hα.le
  nlinarith

/-- Constant-step gradient descent converges geometrically under PL. -/
theorem gd_pl_rate (h : HasLipschitzGradient f g L) (hpl : SatisfiesPL f g f_star μ)
    (hL : 0 < L) (hα : 0 < α) (hαL : α ≤ 1 / L) (hμα : μ * α ≤ 1)
    (x : ℕ → E) (hstep : ∀ k, x (k + 1) = x k - α • g (x k)) (k : ℕ) :
    f (x k) - f_star ≤ (1 - μ * α) ^ k * (f (x 0) - f_star) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hstep]
    calc
      f (x k - α • g (x k)) - f_star ≤ (1 - μ * α) * (f (x k) - f_star) :=
        gd_pl_one_step h hpl hL hα hαL (x k)
      _ ≤ (1 - μ * α) * ((1 - μ * α) ^ k * (f (x 0) - f_star)) :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hμα)
      _ = _ := by rw [pow_succ]; ring

/-- With step `1 / L`, PL yields the factor `1 - μ / L`; `μ ≤ L` ensures its sign. -/
theorem gd_pl_linear_rate (h : HasLipschitzGradient f g L) (hpl : SatisfiesPL f g f_star μ)
    (hL : 0 < L) (hμL : μ ≤ L) (x : ℕ → E)
    (hstep : ∀ k, x (k + 1) = x k - (1 / L) • g (x k)) (k : ℕ) :
    f (x k) - f_star ≤ (1 - μ / L) ^ k * (f (x 0) - f_star) := by
  have hm : μ * (1 / L) ≤ 1 := by
    rw [mul_one_div, div_le_one hL]
    exact hμL
  simpa [div_eq_mul_inv] using gd_pl_rate h hpl hL (one_div_pos.mpr hL) le_rfl hm x hstep k

/-- Strong convexity specializes the PL linear rate to a reference point's objective value. -/
theorem gd_strong_convex_linear_rate (h : HasLipschitzGradient f g L)
    (hsc : IsStrongConvexWithGrad f g μ) (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (x_star : E) (x : ℕ → E)
    (hstep : ∀ k, x (k + 1) = x k - (1 / L) • g (x k)) (k : ℕ) :
    f (x k) - f x_star ≤ (1 - μ / L) ^ k * (f (x 0) - f x_star) :=
  gd_pl_linear_rate h (hsc.satisfies_pl hμ x_star) hL hμL x hstep k

/-- For a convex objective, one step pays for its objective gap with squared distance. -/
theorem gd_convex_distance_step (h : HasLipschitzGradient f g L)
    (hc : IsStrongConvexWithGrad f g 0) (hL : 0 < L)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (x z : E) :
    2 * α * (f (x - α • g x) - f z) ≤
      ‖x - z‖ ^ 2 - ‖(x - α • g x) - z‖ ^ 2 := by
  have hd := gd_one_step_descent h hL hα hαL x
  have hc' := hc.2 x z
  simp only [zero_div, zero_mul, add_zero] at hc'
  have hn : ‖(x - α • g x) - z‖ ^ 2 =
      ‖x - z‖ ^ 2 + 2 * α * inner ℝ (g x) (z - x) + α ^ 2 * ‖g x‖ ^ 2 := by
    rw [show (x - α • g x) - z = (x - z) - α • g x by abel,
      norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← real_inner_comm (x - z) (g x),
      show x - z = -(z - x) by abel, inner_neg_right]
    ring
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub hd hc') (by positivity : 0 ≤ 2 * α)
  nlinarith

/-- Telescoping the convex distance estimate controls the sum of objective gaps. -/
theorem gd_convex_sum_bound (h : HasLipschitzGradient f g L)
    (hc : IsStrongConvexWithGrad f g 0) (hL : 0 < L)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (z : E)
    (x : ℕ → E) (hstep : ∀ k, x (k + 1) = x k - α • g (x k)) (k : ℕ) :
    2 * α * (∑ i ∈ Finset.range k, (f (x (i + 1)) - f z)) ≤
      ‖x 0 - z‖ ^ 2 - ‖x k - z‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := gd_convex_distance_step h hc hL hα hαL (x k) z
    rw [← hstep k] at hs
    rw [Finset.sum_range_succ]
    linarith

/-- The last iterate of convex gradient descent has an `O(1/k)` objective gap. -/
theorem gd_convex_rate (h : HasLipschitzGradient f g L)
    (hc : IsStrongConvexWithGrad f g 0) (hL : 0 < L)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (z : E)
    (x : ℕ → E) (hstep : ∀ k, x (k + 1) = x k - α • g (x k))
    (k : ℕ) (hk : 0 < k) :
    f (x k) - f z ≤ ‖x 0 - z‖ ^ 2 / (2 * α * k) := by
  have hmono : Antitone (fun i => f (x i)) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [hstep i]
    have hs := gd_one_step_descent h hL hα hαL (x i)
    have hn : 0 ≤ (α / 2) * ‖g (x i)‖ ^ 2 := by positivity
    linarith
  have hsum : (k : ℝ) * (f (x k) - f z) ≤
      ∑ i ∈ Finset.range k, (f (x (i + 1)) - f z) := by
    calc
      (k : ℝ) * (f (x k) - f z) = ∑ _i ∈ Finset.range k, (f (x k) - f z) := by
        simp [mul_sub]
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        sub_le_sub_right (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) _
  have ht := gd_convex_sum_bound h hc hL hα hαL z x hstep k
  have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * α)
  apply (le_div_iff₀ (by positivity : 0 < 2 * α * (k : ℝ))).mpr
  nlinarith [sq_nonneg ‖x k - z‖]

end OptLean4
