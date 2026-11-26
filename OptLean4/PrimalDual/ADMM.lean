module

public import OptLean4.PrimalDual.ChambollePock
import Mathlib.Tactic

/-! # Two-block convex ADMM

This module formalizes two-block Alternating Direction Method of Multipliers (ADMM)
for separable convex optimization with linear coupling `A x + B z = c`:

`min_{x, z} f(x) + g(z)  subject to  A x + B z = c`.

We define the augmented Lagrangian `augmentedLagrangian`, verify that the exact
first-order subgradient optimality conditions minimize each augmented-Lagrangian block,
prove the exact one-step Lyapunov-energy variational inequality, and derive the
ergodic `O(1 / T)` primal-dual gap rate `admm_ergodic_rate`.
-/

@[expose] public section

namespace OptLean4

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The augmented Lagrangian for `min f(x) + g(z)` subject to `A x + B z = c`. -/
noncomputable def augmentedLagrangian (f : E → ℝ) (g : F → ℝ)
    (A : E →L[ℝ] H) (B : F →L[ℝ] H) (c : H) (ρ : ℝ) (x : E) (z : F) (lam : H) : ℝ :=
  f x + g z + inner ℝ lam (A x + B z - c) + (ρ / 2) * ‖A x + B z - c‖ ^ 2

omit [CompleteSpace F] in
/-- The exact `x`-block subgradient condition implies global minimization of the
augmented Lagrangian in `x` (with `z` and `lam` fixed). -/
theorem admm_x_step_minimizes {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] H} {B : F →L[ℝ] H}
    {c lam : H} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E} {z : F}
    (hopt : IsSubgradient f (-A.adjoint (lam + ρ • (A x + B z - c))) x) (x' : E) :
    augmentedLagrangian f g A B c ρ x z lam ≤ augmentedLagrangian f g A B c ρ x' z lam := by
  have hs := hopt x'
  rw [inner_neg_left, A.adjoint_inner_left, inner_add_left, real_inner_smul_left] at hs
  have hdiff : A x' + B z - c = (A x + B z - c) + A (x' - x) := by
    rw [map_sub]; abel
  have hsq : ‖A x' + B z - c‖ ^ 2 =
      ‖A x + B z - c‖ ^ 2 + 2 * inner ℝ (A x + B z - c) (A (x' - x)) + ‖A (x' - x)‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real]
  have hlin : inner ℝ lam (A x' + B z - c) =
      inner ℝ lam (A x + B z - c) + inner ℝ lam (A (x' - x)) := by
    rw [hdiff, inner_add_right]
  have hnn : 0 ≤ (ρ / 2) * ‖A (x' - x)‖ ^ 2 := by positivity
  unfold augmentedLagrangian
  rw [hsq, hlin]
  linarith

omit [CompleteSpace E] in
/-- The exact `z`-block subgradient condition implies global minimization of the
augmented Lagrangian in `z` (with `x` and `lam` fixed). -/
theorem admm_z_step_minimizes {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] H} {B : F →L[ℝ] H}
    {c lam : H} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E} {z : F}
    (hopt : IsSubgradient g (-B.adjoint (lam + ρ • (A x + B z - c))) z) (z' : F) :
    augmentedLagrangian f g A B c ρ x z lam ≤ augmentedLagrangian f g A B c ρ x z' lam := by
  have hs := hopt z'
  rw [inner_neg_left, B.adjoint_inner_left, inner_add_left, real_inner_smul_left] at hs
  have hdiff : A x + B z' - c = (A x + B z - c) + B (z' - z) := by
    rw [map_sub]; abel
  have hsq : ‖A x + B z' - c‖ ^ 2 =
      ‖A x + B z - c‖ ^ 2 + 2 * inner ℝ (A x + B z - c) (B (z' - z)) + ‖B (z' - z)‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real]
  have hlin : inner ℝ lam (A x + B z' - c) =
      inner ℝ lam (A x + B z - c) + inner ℝ lam (B (z' - z)) := by
    rw [hdiff, inner_add_right]
  have hnn : 0 ≤ (ρ / 2) * ‖B (z' - z)‖ ^ 2 := by positivity
  unfold augmentedLagrangian
  rw [hsq, hlin]
  linarith

/-- Two-block ADMM trajectory with exact primal block optimality and dual ascent update. -/
structure ADMMProcess (f : E → ℝ) (g : F → ℝ)
    (A : E →L[ℝ] H) (B : F →L[ℝ] H) (c : H) (ρ : ℝ) where
  /-- First primal block iterates `x_k`. -/
  X : ℕ → E
  /-- Second primal block iterates `z_k`. -/
  Z : ℕ → F
  /-- Dual multiplier iterates `λ_k`. -/
  lam : ℕ → H
  /-- Exact `x`-block augmented-Lagrangian optimality. -/
  x_step : ∀ k, IsSubgradient f
    (-A.adjoint (lam k + ρ • (A (X (k + 1)) + B (Z k) - c))) (X (k + 1))
  /-- Exact `z`-block augmented-Lagrangian optimality. -/
  z_step : ∀ k, IsSubgradient g
    (-B.adjoint (lam k + ρ • (A (X (k + 1)) + B (Z (k + 1)) - c))) (Z (k + 1))
  /-- Exact dual ascent update `λ_{k+1} = λ_k + ρ • (A x_{k+1} + B z_{k+1} - c)`. -/
  dual_step : ∀ k, lam (k + 1) = lam k + ρ • (A (X (k + 1)) + B (Z (k + 1)) - c)

/-- The ADMM Lyapunov energy relative to a comparator `(z_star, lam_star)`. -/
noncomputable def admmEnergy (B : F →L[ℝ] H) (ρ : ℝ) (z z_star : F) (lam lam_star : H) : ℝ :=
  ‖lam - lam_star‖ ^ 2 / (2 * ρ) + (ρ / 2) * ‖B (z - z_star)‖ ^ 2

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] in
/-- The ADMM Lyapunov energy is nonnegative for `ρ > 0`. -/
theorem admmEnergy_nonneg (B : F →L[ℝ] H) {ρ : ℝ} (hρ : 0 < ρ)
    (z z_star : F) (lam lam_star : H) :
    0 ≤ admmEnergy B ρ z z_star lam lam_star := by
  unfold admmEnergy
  positivity

/-- The ADMM primal-dual Lagrangian gap relative to a feasible comparator `(x_star, z_star)`
and arbitrary dual multiplier `lam_star`. -/
noncomputable def admmGap (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] H) (B : F →L[ℝ] H)
    (c : H) (x_star : E) (z_star : F) (lam_star : H) (s : E × F) : ℝ :=
  f s.1 + g s.2 - (f x_star + g z_star) + inner ℝ lam_star (A s.1 + B s.2 - c)

/-- Exact one-step variational inequality for two-block ADMM. -/
theorem ADMMProcess.energy_step {f : E → ℝ} {g : F → ℝ}
    {A : E →L[ℝ] H} {B : F →L[ℝ] H} {c : H} {ρ : ℝ}
    (P : ADMMProcess f g A B c ρ) (hρ : 0 < ρ) (k : ℕ)
    (x_star : E) (z_star : F) (hfeas : A x_star + B z_star = c) (lam_star : H) :
    admmGap f g A B c x_star z_star lam_star (P.X (k + 1), P.Z (k + 1)) ≤
      admmEnergy B ρ (P.Z k) z_star (P.lam k) lam_star -
        admmEnergy B ρ (P.Z (k + 1)) z_star (P.lam (k + 1)) lam_star := by
  let r := A (P.X (k + 1)) + B (P.Z (k + 1)) - c
  let dz := B (P.Z k - P.Z (k + 1))
  have hdual : P.lam (k + 1) = P.lam k + ρ • r := P.dual_step k
  have htilde : P.lam k + ρ • (A (P.X (k + 1)) + B (P.Z k) - c) = P.lam (k + 1) + ρ • dz := by
    rw [hdual]
    dsimp [r, dz]
    rw [map_sub]
    module
  have hx := P.x_step k x_star
  rw [htilde, inner_neg_left, A.adjoint_inner_left, inner_add_left, real_inner_smul_left,
    show A (x_star - P.X (k + 1)) = -A (P.X (k + 1) - x_star) by rw [← map_neg, neg_sub],
    inner_neg_right, inner_neg_right] at hx
  have hz := P.z_step k z_star
  rw [← hdual, inner_neg_left, B.adjoint_inner_left,
    show B (z_star - P.Z (k + 1)) = -B (P.Z (k + 1) - z_star) by rw [← map_neg, neg_sub],
    inner_neg_right] at hz
  have hres : A (P.X (k + 1) - x_star) + B (P.Z (k + 1) - z_star) = r := by
    dsimp [r]
    rw [map_sub, map_sub]
    calc
      A (P.X (k + 1)) - A x_star + (B (P.Z (k + 1)) - B z_star) =
          A (P.X (k + 1)) + B (P.Z (k + 1)) - (A x_star + B z_star) := by abel
      _ = A (P.X (k + 1)) + B (P.Z (k + 1)) - c := by rw [hfeas]
  have hAx : A (P.X (k + 1) - x_star) = r - B (P.Z (k + 1) - z_star) := by
    rw [← hres]; abel
  have hsum : f (P.X (k + 1)) + g (P.Z (k + 1)) - (f x_star + g z_star) + inner ℝ lam_star r ≤
      -inner ℝ (P.lam (k + 1) - lam_star) r - ρ * inner ℝ dz r +
        ρ * inner ℝ dz (B (P.Z (k + 1) - z_star)) := by
    rw [hAx, inner_sub_right (P.lam (k + 1)) r (B (P.Z (k + 1) - z_star)),
      inner_sub_right dz r (B (P.Z (k + 1) - z_star))] at hx
    rw [inner_sub_left]
    linarith
  have hlam_id : -inner ℝ (P.lam (k + 1) - lam_star) r =
      (‖P.lam k - lam_star‖ ^ 2 - ‖P.lam (k + 1) - lam_star‖ ^ 2) / (2 * ρ) -
        (ρ / 2) * ‖r‖ ^ 2 := by
    have h1 : P.lam k - lam_star = (P.lam (k + 1) - lam_star) - ρ • r := by
      rw [hdual]; abel
    rw [h1, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      mul_pow]
    field_simp
    ring
  have hB_id : ρ * inner ℝ dz (B (P.Z (k + 1) - z_star)) =
      (ρ / 2) * (‖B (P.Z k - z_star)‖ ^ 2 - ‖B (P.Z (k + 1) - z_star)‖ ^ 2 - ‖dz‖ ^ 2) := by
    have h1 : B (P.Z k - z_star) = dz + B (P.Z (k + 1) - z_star) := by
      dsimp [dz]; rw [← map_add]; congr 1; abel
    rw [h1, norm_add_sq_real]
    ring
  have hcross : 0 ≤ (ρ / 2) * (‖r‖ ^ 2 + 2 * inner ℝ dz r + ‖dz‖ ^ 2) := by
    have h0 : 0 ≤ (ρ / 2) * ‖r + dz‖ ^ 2 := by positivity
    rw [norm_add_sq_real, real_inner_comm dz r] at h0
    exact h0
  unfold admmGap admmEnergy
  change f (P.X (k + 1)) + g (P.Z (k + 1)) - (f x_star + g z_star) + inner ℝ lam_star r ≤ _
  have hdiv : (‖P.lam k - lam_star‖ ^ 2 - ‖P.lam (k + 1) - lam_star‖ ^ 2) / (2 * ρ) =
      ‖P.lam k - lam_star‖ ^ 2 / (2 * ρ) - ‖P.lam (k + 1) - lam_star‖ ^ 2 / (2 * ρ) := by
    ring
  linarith

/-- Telescoping the ADMM energy inequality bounds the cumulative primal-dual gap. -/
theorem ADMMProcess.gap_sum {f : E → ℝ} {g : F → ℝ}
    {A : E →L[ℝ] H} {B : F →L[ℝ] H} {c : H} {ρ : ℝ}
    (P : ADMMProcess f g A B c ρ) (hρ : 0 < ρ) (T : ℕ)
    (x_star : E) (z_star : F) (hfeas : A x_star + B z_star = c) (lam_star : H) :
    (∑ k ∈ Finset.range T,
      admmGap f g A B c x_star z_star lam_star (P.X (k + 1), P.Z (k + 1))) ≤
      admmEnergy B ρ (P.Z 0) z_star (P.lam 0) lam_star := by
  have htel (N : ℕ) :
      (∑ k ∈ Finset.range N,
        admmGap f g A B c x_star z_star lam_star (P.X (k + 1), P.Z (k + 1))) ≤
        admmEnergy B ρ (P.Z 0) z_star (P.lam 0) lam_star -
          admmEnergy B ρ (P.Z N) z_star (P.lam N) lam_star := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [P.energy_step hρ N x_star z_star hfeas lam_star]
  have hnn := admmEnergy_nonneg B hρ (P.Z T) z_star (P.lam T) lam_star
  linarith [htel T]

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] in
/-- For fixed comparators, the ADMM gap is jointly convex in `(x, z)`. -/
theorem admmGap_convex {f : E → ℝ} {g : F → ℝ} (A : E →L[ℝ] H) (B : F →L[ℝ] H)
    (c : H) (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (x_star : E) (z_star : F) (lam_star : H) :
    ConvexOn ℝ Set.univ (admmGap f g A B c x_star z_star lam_star) := by
  refine ⟨convex_univ, ?_⟩
  intro s₁ _ s₂ _ a b ha hb hab
  have h1 := hf.2 (Set.mem_univ s₁.1) (Set.mem_univ s₂.1) ha hb hab
  have h2 := hg.2 (Set.mem_univ s₁.2) (Set.mem_univ s₂.2) ha hb hab
  have hconst : a * (f x_star + g z_star) + b * (f x_star + g z_star) = f x_star + g z_star := by
    rw [← add_mul, hab, one_mul]
  have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
  have haff : A (a • s₁.1 + b • s₂.1) + B (a • s₁.2 + b • s₂.2) - c =
      a • (A s₁.1 + B s₁.2 - c) + b • (A s₂.1 + B s₂.2 - c) := by
    calc
      A (a • s₁.1 + b • s₂.1) + B (a • s₁.2 + b • s₂.2) - c =
          a • (A s₁.1 + B s₁.2) + b • (A s₂.1 + B s₂.2) - (a • c + b • c) := by
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hc]
        module
      _ = a • (A s₁.1 + B s₁.2 - c) + b • (A s₂.1 + B s₂.2 - c) := by module
  change f (a • s₁.1 + b • s₂.1) + g (a • s₁.2 + b • s₂.2) - (f x_star + g z_star) +
      inner ℝ lam_star (A (a • s₁.1 + b • s₂.1) + B (a • s₁.2 + b • s₂.2) - c) ≤
      a * admmGap f g A B c x_star z_star lam_star s₁ +
      b * admmGap f g A B c x_star z_star lam_star s₂
  rw [haff, inner_add_right, inner_smul_right, inner_smul_right]
  simp only [admmGap, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Ergodic `O(1 / T)` convergence rate for two-block convex ADMM:
for every feasible comparator `(x_star, z_star)` and every dual vector `lam_star`,
the averaged iterates `(x̄_T, z̄_T)` satisfy
`f(x̄_T) + g(z̄_T) - (f(x_star) + g(z_star)) + ⟨lam_star, A x̄_T + B z̄_T - c⟩ ≤ E₀ / T`. -/
theorem admm_ergodic_rate {f : E → ℝ} {g : F → ℝ}
    {A : E →L[ℝ] H} {B : F →L[ℝ] H} {c : H} {ρ : ℝ}
    (P : ADMMProcess f g A B c ρ) (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (hρ : 0 < ρ) {T : ℕ} (hT : 0 < T)
    (x_star : E) (z_star : F) (hfeas : A x_star + B z_star = c) (lam_star : H) :
    admmGap f g A B c x_star z_star lam_star
        (ergodicAverage (fun k => (P.X (k + 1), P.Z (k + 1))) T) ≤
      admmEnergy B ρ (P.Z 0) z_star (P.lam 0) lam_star / T := by
  have hz : admmGap f g A B c x_star z_star lam_star (x_star, z_star) = 0 := by
    simp [admmGap, hfeas]
  have hsum := P.gap_sum hρ T x_star z_star hfeas lam_star
  have hr := convex_regret_to_rate (admmGap_convex A B c hf hg x_star z_star lam_star)
    (fun k => (P.X (k + 1), P.Z (k + 1))) (x_star, z_star) hT (by simpa [hz] using hsum)
  simpa [hz] using hr

end OptLean4
