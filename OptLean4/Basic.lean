module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First-order optimization assumptions

All objectives are defined on a complete real inner product space.
The first-order strong-convexity predicate intentionally records the supporting
quadratic inequality; smoothness separately identifies its vector field as a gradient.
-/

@[expose] public section

namespace OptLean4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A globally differentiable objective with an `L`-Lipschitz gradient. -/
def HasLipschitzGradient (f : E → ℝ) (g : E → E) (L : ℝ) : Prop :=
  0 ≤ L ∧ (∀ x, HasGradientAt f (g x) x) ∧
    ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖

/-- The global first-order supporting-quadratic inequality with curvature `μ`. -/
def IsStrongConvexWithGrad (f : E → ℝ) (g : E → E) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ x y, f x + inner ℝ (g x) (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y

/-- The Polyak–Łojasiewicz inequality relative to a reference objective value.
This predicate does not itself assert that `f_star` is a minimum. -/
def SatisfiesPL (f : E → ℝ) (g : E → E) (f_star μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x, μ * (f x - f_star) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2

/-- A positive constant step no larger than the reciprocal smoothness constant. -/
def IsAdmissibleStep (L α : ℝ) : Prop :=
  0 < L ∧ 0 < α ∧ α ≤ 1 / L

/-- One first-order update using the supplied direction field. -/
def gradientStep (g : E → E) (α : ℝ) (x : E) : E :=
  x - α • g x

/-- A smooth objective is continuous. -/
theorem HasLipschitzGradient.continuous {f : E → ℝ} {g : E → E} {L : ℝ}
    (h : HasLipschitzGradient f g L) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.2.1 x).continuousAt

omit [CompleteSpace E] in
/-- Strong convexity implies PL relative to the value at any reference point. -/
theorem IsStrongConvexWithGrad.satisfies_pl {f : E → ℝ} {g : E → E} {μ : ℝ}
    (h : IsStrongConvexWithGrad f g μ) (hμ : 0 < μ) (x_star : E) :
    SatisfiesPL f g (f x_star) μ := by
  refine ⟨hμ, fun x => ?_⟩
  have hsupport := h.2 x x_star
  have hi := norm_inner_le_norm (𝕜 := ℝ) (g x) (x_star - x)
  have hlo := neg_abs_le (inner ℝ (g x) (x_star - x))
  rw [Real.norm_eq_abs] at hi
  have hinner : -‖g x‖ * ‖x_star - x‖ ≤ inner ℝ (g x) (x_star - x) := by
    linarith
  have hinnerμ := mul_le_mul_of_nonneg_left hinner hμ.le
  have hmul := mul_le_mul_of_nonneg_left hsupport hμ.le
  nlinarith [sq_nonneg (‖g x‖ - μ * ‖x_star - x‖)]

omit [CompleteSpace E] in
/-- The supporting-quadratic condition implies Mathlib's native convexity predicate. -/
theorem IsStrongConvexWithGrad.convex_on {f : E → ℝ} {g : E → E} {μ : ℝ}
    (h : IsStrongConvexWithGrad f g μ) : ConvexOn ℝ Set.univ f := by
  have hs (x y : E) : f x + inner ℝ (g x) (y - x) ≤ f y := by
    have hn : 0 ≤ (μ / 2) * ‖y - x‖ ^ 2 := mul_nonneg (by positivity [h.1]) (sq_nonneg _)
    linarith [h.2 x y]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have hx := mul_le_mul_of_nonneg_left (hs z x) ha
  have hy := mul_le_mul_of_nonneg_left (hs z y) hb
  have hv : a • (x - z) + b • (y - z) = 0 := by
    have hb' : b = 1 - a := by linarith
    dsimp [z]
    rw [hb']
    module
  have hi : a * inner ℝ (g z) (x - z) + b * inner ℝ (g z) (y - z) = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hv, inner_zero_right]
  have hz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  change f z ≤ a * f x + b * f y
  nlinarith

omit [CompleteSpace E] in
/-- The first-order supporting-quadratic condition implies Mathlib's strong convexity. -/
theorem IsStrongConvexWithGrad.strong_convex_on {f : E → ℝ} {g : E → E} {μ : ℝ}
    (h : IsStrongConvexWithGrad f g μ) : StrongConvexOn Set.univ μ f := by
  rw [strongConvexOn_iff_convex]
  have hs : IsStrongConvexWithGrad (fun x => f x - μ / 2 * ‖x‖ ^ 2)
      (fun x => g x - μ • x) 0 := by
    refine ⟨le_rfl, fun x y => ?_⟩
    have hh := h.2 x y
    rw [norm_sub_sq_real] at hh
    simp only [inner_sub_right] at hh
    rw [← real_inner_comm y x] at hh
    simp only [zero_div, zero_mul, add_zero, inner_sub_left, real_inner_smul_left,
      inner_sub_right, real_inner_self_eq_norm_sq]
    nlinarith
  exact hs.convex_on

/-- A scalar affine recurrence has an exact geometric upper bound. -/
theorem affine_recurrence_bound {u : ℕ → ℝ} {q C : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ n, u (n + 1) ≤ q * u n + (1 - q) * C) (k : ℕ) :
    u k ≤ q ^ k * u 0 + (1 - q ^ k) * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := mul_le_mul_of_nonneg_left ih hq
    have hs := hstep k
    rw [pow_succ]
    nlinarith

/-- Dropping the nonnegative transient correction gives the usual noise-ball bound. -/
theorem affine_recurrence_noise_bound {u : ℕ → ℝ} {q C : ℝ} (hq : 0 ≤ q)
    (hC : 0 ≤ C) (hstep : ∀ n, u (n + 1) ≤ q * u n + (1 - q) * C) (k : ℕ) :
    u k ≤ q ^ k * u 0 + C := by
  have h := affine_recurrence_bound hq hstep k
  have hp := mul_nonneg (pow_nonneg hq k) hC
  nlinarith

end OptLean4
