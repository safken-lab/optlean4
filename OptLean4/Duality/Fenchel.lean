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

/-- A nontrivial finite-conjugate witness: the squared norm has conjugate one quarter of the
squared dual norm. Boundedness is proved, so the real-supremum hypotheses are inhabited. -/
theorem fenchel_conjugate_norm_sq (y : E) :
    BddAbove (Set.range (fun x : E => inner ℝ y x - ‖x‖ ^ 2)) ∧
      fenchelConjugate (fun x : E => ‖x‖ ^ 2) y = ‖y‖ ^ 2 / 4 := by
  have hu (x : E) : inner ℝ y x - ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 / 4 := by
    have hh := sq_nonneg ‖x - (1 / 2 : ℝ) • y‖
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
      real_inner_comm y x] at hh
    norm_num at hh
    nlinarith
  have hb : BddAbove (Set.range (fun x : E => inner ℝ y x - ‖x‖ ^ 2)) := by
    refine ⟨‖y‖ ^ 2 / 4, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hu x
  refine ⟨hb, le_antisymm ?_ ?_⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    exact hu x
  · have hh := le_csSup hb (Set.mem_range_self ((1 / 2 : ℝ) • y))
    change inner ℝ y ((1 / 2 : ℝ) • y) - ‖(1 / 2 : ℝ) • y‖ ^ 2 ≤
      fenchelConjugate (fun x : E => ‖x‖ ^ 2) y at hh
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs] at hh
    norm_num at hh
    nlinarith

variable [CompleteSpace E]

/-- The gradient of a differentiable convex objective is a subgradient. -/
theorem isSubgradient_of_convex_gradient {f : E → ℝ} {g : E → E}
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) (x : E) :
    IsSubgradient f (g x) x := convex_gradient_support hc hg x

section BiconjugateAndInfConv

omit [CompleteSpace E] in
/-- The real-valued Fenchel biconjugate `f**`. -/
noncomputable def fenchelBiconjugate (f : E → ℝ) (x : E) : ℝ :=
  fenchelConjugate (fenchelConjugate f) x

omit [CompleteSpace E] in
/-- The biconjugate always minorizes `f` whenever `f*` is finite everywhere. -/
theorem fenchel_biconjugate_le (f : E → ℝ)
    (hb : ∀ y, BddAbove (Set.range (fun z => inner ℝ y z - f z))) (x : E) :
    fenchelBiconjugate f x ≤ f x := by
  unfold fenchelBiconjugate fenchelConjugate
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨y, rfl⟩
  have hy := fenchel_young_inequality f x y (hb y)
  dsimp only
  change inner ℝ x y - fenchelConjugate f y ≤ f x
  rw [real_inner_comm x y] at hy
  linarith

omit [CompleteSpace E] in
/-- Pointwise Fenchel–Moreau equality at any point with a supporting subgradient. -/
theorem fenchel_moreau_at (f : E → ℝ) (x g : E)
    (hg : IsSubgradient f g x)
    (hb : ∀ y, BddAbove (Set.range (fun z => inner ℝ y z - f z)))
    (hbb : BddAbove (Set.range (fun y => inner ℝ x y - fenchelConjugate f y))) :
    fenchelBiconjugate f x = f x := by
  apply le_antisymm (fenchel_biconjugate_le f hb x)
  have heq := (fenchel_young_equality_iff_subgradient f g x (hb g)).mpr hg
  have hsup := le_csSup hbb (Set.mem_range_self g)
  change inner ℝ x g - fenchelConjugate f g ≤ fenchelBiconjugate f x at hsup
  rw [heq, real_inner_comm x g] at hsup
  linarith

omit [CompleteSpace E] in
/-- Global Fenchel–Moreau biconjugacy `f** = f` for any real-valued function having a
subgradient at every point with finite first and second conjugates. -/
theorem fenchel_moreau_biconjugacy (f : E → ℝ)
    (hsub : ∀ x, ∃ g, IsSubgradient f g x)
    (hb : ∀ y, BddAbove (Set.range (fun z => inner ℝ y z - f z)))
    (hbb : ∀ x, BddAbove (Set.range (fun y => inner ℝ x y - fenchelConjugate f y))) :
    fenchelBiconjugate f = f := by
  funext x
  obtain ⟨g, hg⟩ := hsub x
  exact fenchel_moreau_at f x g hg hb (hbb x)

/-- Differentiable convex functions with finite conjugates satisfy `f** = f`. -/
theorem fenchel_moreau_of_convex_gradient {f : E → ℝ} {grad : E → E}
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (grad x) x)
    (hb : ∀ y, BddAbove (Set.range (fun z => inner ℝ y z - f z)))
    (hbb : ∀ x, BddAbove (Set.range (fun y => inner ℝ x y - fenchelConjugate f y))) :
    fenchelBiconjugate f = f :=
  fenchel_moreau_biconjugacy f (fun x => ⟨grad x, isSubgradient_of_convex_gradient hc hg x⟩) hb hbb

omit [CompleteSpace E] in
/-- Real-valued infimal convolution `(f □ g)(x) = inf_u (f(u) + g(x - u))`. -/
noncomputable def infConv (f g : E → ℝ) (x : E) : ℝ :=
  sInf (Set.range (fun u => f u + g (x - u)))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Infimal convolution is bounded above by every splitting `u + (x - u) = x`. -/
theorem infConv_le (f g : E → ℝ) (x u : E)
    (hb : BddBelow (Set.range (fun w => f w + g (x - w)))) :
    infConv f g x ≤ f u + g (x - u) :=
  csInf_le hb (Set.mem_range_self u)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Infimal convolution is symmetric: `(f □ g)(x) = (g □ f)(x)`. -/
theorem infConv_comm (f g : E → ℝ) (x : E) :
    infConv f g x = infConv g f x := by
  unfold infConv
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨x - u, by rw [sub_sub_cancel, add_comm]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨x - v, by rw [sub_sub_cancel, add_comm]⟩

omit [CompleteSpace E] in
/-- The Fenchel conjugate of an infimal convolution is the sum of the conjugates:
`(f □ g)* = f* + g*`, under explicit real-valued boundedness hypotheses. -/
theorem fenchelConjugate_infConv (f g : E → ℝ) (y : E)
    (hconv : ∀ x, BddBelow (Set.range (fun u => f u + g (x - u))))
    (hf : BddAbove (Set.range (fun u => inner ℝ y u - f u)))
    (hg : BddAbove (Set.range (fun v => inner ℝ y v - g v)))
    (hfg : BddAbove (Set.range (fun x => inner ℝ y x - infConv f g x))) :
    fenchelConjugate (infConv f g) y = fenchelConjugate f y + fenchelConjugate g y := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    have hinf : inner ℝ y x - fenchelConjugate f y - fenchelConjugate g y ≤ infConv f g x := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨u, rfl⟩
      have h1 := fenchel_young_inequality f u y hf
      have h2 := fenchel_young_inequality g (x - u) y hg
      have hin : inner ℝ y u + inner ℝ y (x - u) = inner ℝ y x := by
        rw [← inner_add_right, add_sub_cancel]
      linarith
    linarith
  · have hbound (u v : E) :
        (inner ℝ y u - f u) + (inner ℝ y v - g v) ≤ fenchelConjugate (infConv f g) y := by
      have hle := infConv_le f g (u + v) u (hconv (u + v))
      rw [add_sub_cancel_left] at hle
      have hsup := le_csSup hfg (Set.mem_range_self (u + v))
      change inner ℝ y (u + v) - infConv f g (u + v) ≤ fenchelConjugate (infConv f g) y at hsup
      rw [inner_add_right] at hsup
      linarith
    have hstep1 (v : E) :
        fenchelConjugate f y ≤ fenchelConjugate (infConv f g) y - (inner ℝ y v - g v) := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨u, rfl⟩
      linarith [hbound u v]
    have hstep2 :
        fenchelConjugate g y ≤ fenchelConjugate (infConv f g) y - fenchelConjugate f y := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨v, rfl⟩
      linarith [hstep1 v]
    linarith

end BiconjugateAndInfConv

end OptLean4
