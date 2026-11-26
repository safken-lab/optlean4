module

public import OptLean4.Tools.ConvexSmooth
import Mathlib.Tactic

/-! # Finite-valued Fenchel conjugates

Real-valued suprema require boundedness. The hypotheses below exclude the
extended-real value `+∞`; no conclusion relies on a totalized unbounded supremum.
-/

@[expose] public section
namespace OptLean4
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real-valued Fenchel conjugate, used only with explicit boundedness hypotheses. -/
noncomputable def fenchelConjugate (f : E → ℝ) (y : E) : ℝ :=
  sSup (Set.range (fun x => inner ℝ y x - f x))

/-- A global supporting subgradient of a real-valued objective. -/
def IsSubgradient (f : E → ℝ) (g x : E) : Prop :=
  ∀ z, f x + inner ℝ g (z - x) ≤ f z

/-- Fenchel–Young inequality whenever the conjugate is finite at the dual point. -/
theorem fenchel_young_inequality (f : E → ℝ) (x y : E)
    (hb : BddAbove (Set.range (fun z => inner ℝ y z - f z))) :
    inner ℝ y x ≤ f x + fenchelConjugate f y := by
  have h := le_csSup hb (Set.mem_range_self x)
  change inner ℝ y x - f x ≤ fenchelConjugate f y at h
  linarith

/-- A finite-valued conjugate is convex on the whole dual Hilbert space. -/
theorem fenchel_conjugate_convexOn (f : E → ℝ)
    (hb : ∀ y, BddAbove (Set.range (fun x => inner ℝ y x - f x))) :
    ConvexOn ℝ Set.univ (fenchelConjugate f) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b ha hb' hab
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  have hy := mul_le_mul_of_nonneg_left (fenchel_young_inequality f x y (hb y)) ha
  have hz := mul_le_mul_of_nonneg_left (fenchel_young_inequality f x z (hb z)) hb'
  simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
  have heq : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- Fenchel–Young equality is equivalent to the global subgradient inequality. -/
theorem fenchel_young_equality_iff_subgradient (f : E → ℝ) (g x : E)
    (hb : BddAbove (Set.range (fun z => inner ℝ g z - f z))) :
    fenchelConjugate f g = inner ℝ g x - f x ↔ IsSubgradient f g x := by
  constructor
  · intro heq z
    have h := fenchel_young_inequality f z g hb
    rw [heq] at h
    simp only [inner_sub_right]
    linarith
  · intro h
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨z, rfl⟩
      have hs := h z
      simp only [inner_sub_right] at hs
      linarith
    · exact le_csSup hb (Set.mem_range_self x)

variable [CompleteSpace E]

/-- The gradient of a differentiable convex objective is a subgradient. -/
theorem isSubgradient_of_convex_gradient {f : E → ℝ} {g : E → E}
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) (x : E) :
    IsSubgradient f (g x) x := convex_gradient_support hc hg x

end OptLean4
