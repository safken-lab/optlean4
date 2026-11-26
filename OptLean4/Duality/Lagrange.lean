module

public import OptLean4.Duality.Fenchel
public import Mathlib.Analysis.LocallyConvex.Separation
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

section SlaterStrongDuality

/-- Slater's strict feasibility condition for convex inequality constraints `c i x ≤ 0`. -/
def SatisfiesSlater (c : Fin m → E → ℝ) : Prop :=
  ∃ x_hat : E, ∀ i, c i x_hat < 0

omit [CompleteSpace E] in
/-- Slater's strong duality theorem (finite-dimensional inequality constraints on any real
inner product space): if `f` and each `c i` are convex, `p_star` is a lower bound on the
feasible primal values, and a strictly feasible Slater point exists, then there exists a
nonnegative dual multiplier `lam_star` with finite dual value `p_star ≤ dualFunc f c lam_star`. -/
theorem slater_dual_attainment {f : E → ℝ} {c : Fin m → E → ℝ} {p_star : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hc : ∀ i, ConvexOn ℝ Set.univ (c i))
    (hprimal : ∀ x, (∀ i, c i x ≤ 0) → p_star ≤ f x)
    (hslater : SatisfiesSlater c) :
    ∃ lam_star : Fin m → ℝ,
      (∀ i, 0 ≤ lam_star i) ∧
      (∀ x, p_star ≤ lagrangian f c x lam_star) ∧
      BddBelow (Set.range (fun x => lagrangian f c x lam_star)) ∧
      p_star ≤ dualFunc f c lam_star := by
  let S : Set (ℝ × (Fin m → ℝ)) :=
    {p | ∃ x : E, f x < p.1 ∧ ∀ i, c i x < p.2 i}
  have hS_conv : Convex ℝ S := by
    rintro ⟨t₁, u₁⟩ ⟨x₁, hf₁, hc₁⟩ ⟨t₂, u₂⟩ ⟨x₂, hf₂, hc₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, ?_, ?_⟩
    · have hfx := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
      simp only [smul_eq_mul] at hfx
      change f (a • x₁ + b • x₂) < a * t₁ + b * t₂
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simp only [zero_mul, one_mul, zero_add] at hfx ⊢
        exact hfx.trans_lt hf₂
      · have h1 : a * f x₁ < a * t₁ := mul_lt_mul_of_pos_left hf₁ ha_pos
        have h2 : b * f x₂ ≤ b * t₂ := mul_le_mul_of_nonneg_left hf₂.le hb
        linarith
    · intro i
      have hcx := (hc i).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
      simp only [smul_eq_mul] at hcx
      change c i (a • x₁ + b • x₂) < a * u₁ i + b * u₂ i
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simp only [zero_mul, one_mul, zero_add] at hcx ⊢
        exact hcx.trans_lt (hc₂ i)
      · have h1 : a * c i x₁ < a * u₁ i := mul_lt_mul_of_pos_left (hc₁ i) ha_pos
        have h2 : b * c i x₂ ≤ b * u₂ i := mul_le_mul_of_nonneg_left (hc₂ i).le hb
        linarith
  have hS_open : IsOpen S := by
    have heq : S = ⋃ x : E, ({p : ℝ × (Fin m → ℝ) | f x < p.1} ∩
        ⋂ i : Fin m, {p : ℝ × (Fin m → ℝ) | c i x < p.2 i}) := by
      ext ⟨t, u⟩
      simp [S]
    rw [heq]
    refine isOpen_iUnion fun x => (isOpen_lt continuous_const continuous_fst).inter ?_
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)
  have hnotmem : (p_star, (0 : Fin m → ℝ)) ∉ S := by
    rintro ⟨x, hfx, hcx⟩
    have hle := hprimal x (fun i => (hcx i).le)
    linarith
  obtain ⟨φ, hsep⟩ := geometric_hahn_banach_point_open hS_conv hS_open hnotmem
  let α : ℝ := φ (1, 0)
  let ν : Fin m → ℝ := fun i => φ (0, Pi.single i 1)
  have hφ_eval (t : ℝ) (u : Fin m → ℝ) : φ (t, u) = α * t + ∑ i, ν i * u i := by
    have hdecomp : (t, u) = t • ((1 : ℝ), (0 : Fin m → ℝ)) +
        ∑ i : Fin m, u i • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
      ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul]
    dsimp [α, ν]
    rw [mul_comm t]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨x_hat, hhat⟩ := hslater
  have hα_pos : 0 < α := by
    have hmem_hat : (f x_hat + 1, (0 : Fin m → ℝ)) ∈ S :=
      ⟨x_hat, by linarith, fun i => hhat i⟩
    have hlt := hsep _ hmem_hat
    rw [hφ_eval, hφ_eval] at hlt
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hlt
    have hα_nn : 0 ≤ α := by
      by_contra hneg
      push Not at hneg
      have h0 : 0 < -α := neg_pos.mpr hneg
      let M : ℝ := (|α * p_star| + |α * (f x_hat + 1)|) / (-α) + 1
      have hM : 0 < M := by
        dsimp [M]
        have h1 : 0 ≤ (|α * p_star| + |α * (f x_hat + 1)|) / (-α) := by positivity
        linarith
      have hmemM : (f x_hat + 1 + M, (0 : Fin m → ℝ)) ∈ S :=
        ⟨x_hat, by linarith, fun i => hhat i⟩
      have hltM := hsep _ hmemM
      rw [hφ_eval, hφ_eval] at hltM
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hltM
      have hcancel : α * M = -(|α * p_star| + |α * (f x_hat + 1)|) + α := by
        dsimp [M]
        have hne : α ≠ 0 := hneg.ne
        field_simp
      linarith [neg_abs_le (α * p_star), le_abs_self (α * (f x_hat + 1))]
    rcases eq_or_lt_of_le hα_nn with h0 | hpos
    · rw [← h0, zero_mul, zero_mul] at hlt
      exact absurd hlt (lt_irrefl 0)
    · exact hpos
  have hν_nn (i : Fin m) : 0 ≤ ν i := by
    by_contra hneg
    push Not at hneg
    let t₀ : ℝ := f x_hat + 1
    have h0 : 0 < -ν i := neg_pos.mpr hneg
    let M : ℝ := (|α * p_star| + |α * t₀|) / (-ν i) + 1
    have hM : 0 < M := by
      dsimp [M]
      have h1 : 0 ≤ (|α * p_star| + |α * t₀|) / (-ν i) := by positivity
      linarith
    have hmemM : (t₀, Pi.single (M := fun _ => ℝ) i M) ∈ S := by
      refine ⟨x_hat, by dsimp [t₀]; linarith, fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp only [Pi.single_eq_same]; linarith [hhat j]
      · simp only [Pi.single_eq_of_ne hji]; exact hhat j
    have hltM := hsep _ hmemM
    rw [hφ_eval, hφ_eval] at hltM
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hltM
    have hsum_single : (∑ j : Fin m, ν j * Pi.single (M := fun _ => ℝ) i M j) = ν i * M := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · simp
    rw [hsum_single] at hltM
    have hcancel : ν i * M = -(|α * p_star| + |α * t₀|) + ν i := by
      dsimp [M]
      have hne : ν i ≠ 0 := hneg.ne
      field_simp
    linarith [neg_abs_le (α * p_star), le_abs_self (α * t₀)]
  let lam_star : Fin m → ℝ := fun i => ν i / α
  have hlam_nn (i : Fin m) : 0 ≤ lam_star i := div_nonneg (hν_nn i) hα_pos.le
  have hlag (x : E) : p_star ≤ lagrangian f c x lam_star := by
    have hα_ineq : α * p_star ≤ α * f x + ∑ i, ν i * c i x := by
      by_contra hlt
      push Not at hlt
      set δ := α * p_star - (α * f x + ∑ i, ν i * c i x)
      have hδ : 0 < δ := sub_pos.mpr hlt
      let K : ℝ := α + ∑ i : Fin m, ν i
      have hK : 0 < K := add_pos_of_pos_of_nonneg hα_pos (Finset.sum_nonneg fun i _ => hν_nn i)
      let ε : ℝ := δ / (2 * K)
      have hε : 0 < ε := by positivity
      have hmemε : (f x + ε, fun i => c i x + ε) ∈ S :=
        ⟨x, by linarith, fun i => by linarith⟩
      have hsepε := hsep _ hmemε
      rw [hφ_eval, hφ_eval] at hsepε
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hsepε
      have hexp : α * (f x + ε) + ∑ i, ν i * (c i x + ε) =
          (α * f x + ∑ i, ν i * c i x) + K * ε := by
        dsimp [K]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      rw [hexp] at hsepε
      have hKε : K * ε = δ / 2 := by
        dsimp [ε]
        field_simp
      linarith
    have hdiv := div_le_div_of_nonneg_right hα_ineq hα_pos.le
    have hleft : α * p_star / α = p_star := mul_div_cancel_left₀ p_star hα_pos.ne'
    have hright : (α * f x + ∑ i, ν i * c i x) / α = lagrangian f c x lam_star := by
      unfold lagrangian
      dsimp [lam_star]
      rw [add_div, mul_div_cancel_left₀ (f x) hα_pos.ne', Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    linarith
  have hbdd : BddBelow (Set.range (fun x => lagrangian f c x lam_star)) :=
    ⟨p_star, by rintro _ ⟨x, rfl⟩; exact hlag x⟩
  exact ⟨lam_star, hlam_nn, hlag, hbdd, le_ciInf hlag⟩

omit [CompleteSpace E] in
/-- Strong Lagrangian duality under Slater's condition: at any primal minimizer `x_star`
of a convex inequality-constrained problem satisfying Slater's condition, there exists
a dual optimal multiplier `lam_star ≥ 0` achieving zero duality gap (`PrimalDualOptimal`),
complementary slackness (`lam_star i * c i x_star = 0`), and global Lagrangian minimization. -/
theorem slater_strong_duality {f : E → ℝ} {c : Fin m → E → ℝ} {x_star : E}
    (hf : ConvexOn ℝ Set.univ f) (hc : ∀ i, ConvexOn ℝ Set.univ (c i))
    (hfeas : ∀ i, c i x_star ≤ 0)
    (hmin : ∀ x, (∀ i, c i x ≤ 0) → f x_star ≤ f x)
    (hslater : SatisfiesSlater c) :
    ∃ lam_star : Fin m → ℝ,
      PrimalDualOptimal f c x_star lam_star ∧
      (∀ i, lam_star i * c i x_star = 0) ∧
      (∀ x, lagrangian f c x_star lam_star ≤ lagrangian f c x lam_star) := by
  obtain ⟨lam_star, hlam_nn, hlag, hbdd, hdual_ge⟩ :=
    slater_dual_attainment hf hc hmin hslater
  have hdual_le := weak_duality f c x_star lam_star hfeas hlam_nn hbdd
  have hgap : dualFunc f c lam_star = f x_star := le_antisymm hdual_le hdual_ge
  have hsum_nonpos : (∑ i, lam_star i * c i x_star) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (hfeas i)
  have hlag_at := hlag x_star
  dsimp [lagrangian] at hlag_at
  have hsum_zero : (∑ i, lam_star i * c i x_star) = 0 := by linarith
  have hcomp (i : Fin m) : lam_star i * c i x_star = 0 := by
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)), lam_star j * c j x_star ≤ 0 :=
      fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (hfeas j)
    have hge : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ -(lam_star j * c j x_star) :=
      fun j hj => neg_nonneg.mpr (hle j hj)
    have hsum_neg : (∑ j : Fin m, -(lam_star j * c j x_star)) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum_neg i (Finset.mem_univ i)
    linarith
  have hlag_eq : lagrangian f c x_star lam_star = f x_star := by
    simp [lagrangian, hcomp]
  refine ⟨lam_star, ?_, hcomp, fun x => hlag_eq ▸ hlag x⟩
  refine ⟨hfeas, hlam_nn, hbdd, hmin, ?_, hgap⟩
  intro ν hν hbddν
  rw [hgap]
  exact weak_duality f c x_star ν hfeas hν hbddν

/-- KKT necessity under Slater's condition: if `f` and `c i` are differentiable at a
primal minimizer `x_star` of a convex problem satisfying Slater's condition, then there
exists `lam_star` satisfying the full `KKTConditions`. -/
theorem slater_kkt_necessity {f : E → ℝ} {c : Fin m → E → ℝ} {x_star : E}
    {gradf : E} {gradc : Fin m → E}
    (hf : ConvexOn ℝ Set.univ f) (hc : ∀ i, ConvexOn ℝ Set.univ (c i))
    (hfeas : ∀ i, c i x_star ≤ 0)
    (hmin : ∀ x, (∀ i, c i x ≤ 0) → f x_star ≤ f x)
    (hslater : SatisfiesSlater c)
    (hdf : HasGradientAt f gradf x_star)
    (hdc : ∀ i, HasGradientAt (c i) (gradc i) x_star) :
    ∃ lam_star : Fin m → ℝ, KKTConditions f c x_star lam_star := by
  obtain ⟨lam_star, hopt, hcomp, hlag_min⟩ :=
    slater_strong_duality hf hc hfeas hmin hslater
  refine ⟨lam_star, hfeas, hopt.dual_feasible, ?_, hcomp⟩
  have hgradL : HasGradientAt (fun z => lagrangian f c z lam_star)
      (gradf + ∑ i, lam_star i • gradc i) x_star := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum := HasFDerivAt.sum (u := Finset.univ)
      (fun i _ => (hdc i).hasFDerivAt.const_mul (lam_star i))
    have hadd := hdf.hasFDerivAt.add hsum
    convert! hadd using 1
    · funext z; simp [lagrangian]
    · simp [map_add, map_sum, map_smul]
  have hzero : gradf + ∑ i, lam_star i • gradc i = 0 := by
    apply ext_inner_right ℝ
    intro v
    have hp : HasDerivAt (fun t : ℝ => x_star + t • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x_star
    have hgradL' : HasFDerivAt (fun z => lagrangian f c z lam_star)
        ((InnerProductSpace.toDual ℝ E) (gradf + ∑ i, lam_star i • gradc i))
        (x_star + (0 : ℝ) • v) := by
      simpa using hgradL.hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ => lagrangian f c (x_star + t • v) lam_star)
        (inner ℝ (gradf + ∑ i, lam_star i • gradc i) v) (0 : ℝ) := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hgradL'.comp_hasDerivAt (0 : ℝ) hp
    have hloc' : IsLocalMin (fun t : ℝ => lagrangian f c (x_star + t • v) lam_star) (0 : ℝ) :=
      Filter.Eventually.of_forall fun t => by simpa using hlag_min (x_star + t • v)
    simpa [inner_zero_left] using hloc'.hasDerivAt_eq_zero hd
  rwa [hzero] at hgradL

end SlaterStrongDuality

end OptLean4
