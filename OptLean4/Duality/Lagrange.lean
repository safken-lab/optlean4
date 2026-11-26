module

public import OptLean4.Duality.Fenchel
import Mathlib.Tactic

/-! # Lagrangian weak duality and KKT certificates

All dual infima are real-valued. Boundedness is explicit when comparing a dual
value with a primal value; convex KKT certificates supply their own lower bound.
-/

@[expose] public section
namespace OptLean4
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- The Lagrangian for finitely many inequality constraints `c i x ≤ 0`. -/
def lagrangian (f : E → ℝ) (c : Fin m → E → ℝ) (x : E) (lam : Fin m → ℝ) : ℝ :=
  f x + ∑ i, lam i * c i x

/-- The real-valued dual function, used with a lower-bounded Lagrangian. -/
noncomputable def dualFunc (f : E → ℝ) (c : Fin m → E → ℝ) (lam : Fin m → ℝ) : ℝ :=
  ⨅ x, lagrangian f c x lam

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Every finite dual value is a lower bound on every feasible primal objective. -/
theorem weak_duality (f : E → ℝ) (c : Fin m → E → ℝ) (x : E) (lam : Fin m → ℝ)
    (hx : ∀ i, c i x ≤ 0) (hlam : ∀ i, 0 ≤ lam i)
    (hb : BddBelow (Set.range (fun z => lagrangian f c z lam))) :
    dualFunc f c lam ≤ f x := by
  have hi : dualFunc f c lam ≤ lagrangian f c x lam := ciInf_le hb x
  have hs : (∑ i, lam i * c i x) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam i) (hx i)
  dsimp [lagrangian] at hi
  linarith

variable [CompleteSpace E]

/-- Classical differentiable KKT conditions, with stationarity of the actual Lagrangian. -/
structure KKTConditions (f : E → ℝ) (c : Fin m → E → ℝ) (x : E) (lam : Fin m → ℝ) : Prop where
  /-- Primal feasibility. -/
  primal_feasible : ∀ i, c i x ≤ 0
  /-- Dual feasibility. -/
  dual_feasible : ∀ i, 0 ≤ lam i
  /-- Zero gradient of the Lagrangian at the candidate point. -/
  stationary : HasGradientAt (fun z => lagrangian f c z lam) 0 x
  /-- Every multiplier is complementary to its constraint. -/
  complementary : ∀ i, lam i * c i x = 0

/-- A stationary point of a globally convex differentiable-at-that-point function minimizes it. -/
theorem convex_stationary_minimizes {f : E → ℝ} (hc : ConvexOn ℝ Set.univ f)
    {x : E} (hx : HasGradientAt f 0 x) (z : E) : f x ≤ f z := by
  have hline : ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • (z - x))) := by
    simpa only [Set.preimage_univ, Function.comp_def, AffineMap.lineMap_apply_module', add_comm]
      using hc.comp_affineMap (AffineMap.lineMap x z)
  have hd : HasDerivAt (fun t : ℝ => f (x + t • (z - x))) 0 0 := by
    have hx' : HasGradientAt f 0 (x + (0 : ℝ) • (z - x)) := by simpa using hx
    convert! hx'.hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x) using 1
    simp
  have hh := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hd
  simpa [slope, sub_nonneg] using hh

/-- Complementary slackness and Lagrangian minimization give exact zero duality gap. -/
theorem kkt_implies_zero_duality_gap {f : E → ℝ} {c : Fin m → E → ℝ}
    {x : E} {lam : Fin m → ℝ} (hk : KKTConditions f c x lam)
    (hmin : ∀ z, lagrangian f c x lam ≤ lagrangian f c z lam) :
    lagrangian f c x lam = f x ∧ dualFunc f c lam = f x := by
  have heq : lagrangian f c x lam = f x := by simp [lagrangian, hk.complementary]
  refine ⟨heq, le_antisymm ?_ ?_⟩
  · exact weak_duality f c x lam hk.primal_feasible hk.dual_feasible
      ⟨lagrangian f c x lam, by rintro _ ⟨z, rfl⟩; exact hmin z⟩
  · apply le_ciInf
    intro z
    rw [← heq]
    exact hmin z

/-- For a convex Lagrangian, KKT stationarity derives minimization and zero duality gap. -/
theorem convex_kkt_zero_duality_gap {f : E → ℝ} {c : Fin m → E → ℝ}
    {x : E} {lam : Fin m → ℝ} (hk : KKTConditions f c x lam)
    (hc : ConvexOn ℝ Set.univ (fun z => lagrangian f c z lam)) :
    lagrangian f c x lam = f x ∧ dualFunc f c lam = f x :=
  kkt_implies_zero_duality_gap hk (convex_stationary_minimizes hc hk.stationary)

/-- A primal-dual certificate, comparing only dual multipliers with finite dual infima. -/
structure PrimalDualOptimal (f : E → ℝ) (c : Fin m → E → ℝ)
    (x : E) (lam : Fin m → ℝ) : Prop where
  /-- The primal point satisfies all constraints. -/
  primal_feasible : ∀ i, c i x ≤ 0
  /-- The multipliers are nonnegative. -/
  dual_feasible : ∀ i, 0 ≤ lam i
  /-- The certified multiplier has a genuinely finite dual infimum. -/
  dual_bounded_below : BddBelow (Set.range (fun z => lagrangian f c z lam))
  /-- The primal point minimizes the objective on the feasible set. -/
  primal_minimal : ∀ z, (∀ i, c i z ≤ 0) → f x ≤ f z
  /-- The multiplier maximizes the finite-valued dual objective. -/
  dual_maximal : ∀ ν, (∀ i, 0 ≤ ν i) →
    BddBelow (Set.range (fun z => lagrangian f c z ν)) → dualFunc f c ν ≤ dualFunc f c lam
  /-- The two certified optimal values agree. -/
  zero_gap : dualFunc f c lam = f x

/-- Convex KKT conditions certify primal and finite-valued dual optimality. -/
theorem convex_kkt_primal_dual_optimal {f : E → ℝ} {c : Fin m → E → ℝ}
    {x : E} {lam : Fin m → ℝ} (hk : KKTConditions f c x lam)
    (hc : ConvexOn ℝ Set.univ (fun z => lagrangian f c z lam)) :
    PrimalDualOptimal f c x lam := by
  have hmin := convex_stationary_minimizes hc hk.stationary
  have hz := (convex_kkt_zero_duality_gap hk hc).2
  refine ⟨hk.primal_feasible, hk.dual_feasible,
    ⟨lagrangian f c x lam, by rintro _ ⟨w, rfl⟩; exact hmin w⟩, ?_, ?_, hz⟩
  · intro z hfeas
    rw [← hz]
    exact weak_duality f c z lam hfeas hk.dual_feasible
      ⟨lagrangian f c x lam, by rintro _ ⟨w, rfl⟩; exact hmin w⟩
  · intro ν hν hb
    rw [hz]
    exact weak_duality f c x ν hk.primal_feasible hν hb

end OptLean4
