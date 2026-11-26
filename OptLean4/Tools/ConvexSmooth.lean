module

public import OptLean4.Deterministic.GradDescent
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # First-order convexity and cocoercivity on real Hilbert spaces -/

@[expose] public section
namespace OptLean4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {g : E → E} {L μ f_star : ℝ}

/-- A differentiable convex function lies above its gradient's supporting hyperplane. -/
theorem convex_gradient_support (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (g x) x) (x y : E) :
    f x + inner ℝ (g x) (y - x) ≤ f y := by
  have hline : ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • (y - x))) := by
    simpa only [Set.preimage_univ, Function.comp_def, AffineMap.lineMap_apply_module', add_comm]
      using hc.comp_affineMap (AffineMap.lineMap x y)
  have hd : HasDerivAt (fun t : ℝ => f (x + t • (y - x))) (inner ℝ (g x) (y - x)) 0 := by
    convert! (hg (x + (0 : ℝ) • (y - x))).hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x) using 1
    simp
  have hs := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hd
  simp [slope] at hs
  linarith

/-- Native convexity and gradients supply the first-order convexity predicate. -/
theorem convex_with_gradient (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (g x) x) : IsStrongConvexWithGrad f g 0 := by
  refine ⟨le_rfl, fun x y => ?_⟩
  simpa only [zero_div, zero_mul, add_zero] using convex_gradient_support hc hg x y

/-- The gradient of a differentiable convex function is a monotone operator. -/
theorem convex_gradient_monotonicity (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (g x) x) (x y : E) :
    0 ≤ inner ℝ (g x - g y) (x - y) := by
  have hx := convex_gradient_support hc hg x y
  have hy := convex_gradient_support hc hg y x
  simp only [inner_sub_right] at hx hy
  simp only [inner_sub_left, inner_sub_right]
  linarith

/-- Subtracting a linear functional preserves the Lipschitz-gradient constant. -/
theorem HasLipschitzGradient.sub_inner (h : HasLipschitzGradient f g L) (v : E) :
    HasLipschitzGradient (fun z => f z - inner ℝ v z) (fun z => g z - v) L := by
  refine ⟨h.1, ?_, ?_⟩
  · intro z
    rw [hasGradientAt_iff_hasFDerivAt]
    convert! (h.2.1 z).hasFDerivAt.sub (InnerProductSpace.toDual ℝ E v).hasFDerivAt using 1
    simp
  · intro x y
    simpa only [sub_sub_sub_cancel_right] using h.2.2 x y

/-- The convex smooth interpolation inequality controls gradient differences by a Bregman gap. -/
theorem convex_smooth_gradient_gap (hc : ConvexOn ℝ Set.univ f)
    (h : HasLipschitzGradient f g L) (hL : 0 < L) (x y : E) :
    (1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ f x - f y - inner ℝ (g y) (x - y) := by
  let z := x - (1 / L) • (g x - g y)
  have hd := gd_one_step_descent (h.sub_inner (g y)) hL (one_div_pos.mpr hL) le_rfl x
  have hs := convex_gradient_support hc h.2.1 y z
  simp only [inner_sub_right] at hs ⊢
  change f z - inner ℝ (g y) z ≤ f x - inner ℝ (g y) x -
    (1 / L / 2) * ‖g x - g y‖ ^ 2 at hd
  have heq : 1 / L / 2 = 1 / (2 * L) := by ring
  rw [heq] at hd
  linarith

/-- Baillon–Haddad cocoercivity for a convex function with an `L`-Lipschitz gradient. -/
theorem cocoercivity (hc : ConvexOn ℝ Set.univ f)
    (h : HasLipschitzGradient f g L) (hL : 0 < L) (x y : E) :
    (1 / L) * ‖g x - g y‖ ^ 2 ≤ inner ℝ (g x - g y) (x - y) := by
  have hx := convex_smooth_gradient_gap hc h hL x y
  have hy := convex_smooth_gradient_gap hc h hL y x
  rw [norm_sub_rev (g y) (g x)] at hy
  simp only [inner_sub_left, inner_sub_right] at hx hy ⊢
  have heq : 1 / L = 2 * (1 / (2 * L)) := by ring
  rw [heq]
  linarith

omit [CompleteSpace E] in
/-- Strong convexity implies the PL gradient bound at an attained reference value.
An arbitrary lower bound is insufficient: the reference value must be attained
(or specified as the infimum with a separate approximation argument). -/
theorem strong_convex_grad_norm_bound (h : IsStrongConvexWithGrad f g μ) (hμ : 0 < μ)
    (hstar : ∃ z, f z = f_star) (x : E) :
    μ * (f x - f_star) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2 := by
  obtain ⟨z, rfl⟩ := hstar
  exact (h.satisfies_pl hμ z).2 x

end OptLean4
