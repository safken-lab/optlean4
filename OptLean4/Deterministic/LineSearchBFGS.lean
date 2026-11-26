module

public import OptLean4.Deterministic.GradDescent
import Mathlib.Tactic

/-! # Armijo line search and BFGS quasi-Newton updates

This module formalizes two classical pillars of deterministic smooth optimization:

1. **Armijo sufficient-decrease line search** (`SatisfiesArmijo`): every step
   `0 < α ≤ 2 (1 - c₁) / L` satisfies Armijo for `-∇f(x)` on an `L`-smooth objective
   (`armijo_exists_step`), and any Armijo gradient trajectory with steps bounded below
   by `α_min > 0` achieves `O(1 / T)` stationarity (`armijo_gd_convergence`).
2. **BFGS quasi-Newton updates** (`bfgsUpdate`) on a real Hilbert space: exact
   symmetry preservation (`bfgsUpdate_symmetric`), exact secant equation
   `B₊ s = y` (`bfgsUpdate_secant`), and positive-definiteness preservation under
   the curvature condition `⟨y, s⟩ > 0` (`bfgsUpdate_pos_def`).
-/

@[expose] public section

namespace OptLean4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section ArmijoLineSearch

/-- The Armijo sufficient-decrease condition at `x` along direction `d` with step `α`
and slope parameter `c₁`. -/
def SatisfiesArmijo (f : E → ℝ) (g : E → E) (x d : E) (α c₁ : ℝ) : Prop :=
  f (x + α • d) ≤ f x + c₁ * α * inner ℝ (g x) d

variable [CompleteSpace E]

/-- On an `L`-smooth objective (`L > 0`), every step `0 ≤ α ≤ 2 (1 - c₁) / L` satisfies
the Armijo condition for the steepest descent direction `-g x`. -/
theorem armijo_exists_step {f : E → ℝ} {g : E → E} {L α c₁ : ℝ}
    (h : HasLipschitzGradient f g L) (hL : 0 < L)
    (hα0 : 0 ≤ α) (hα : α ≤ 2 * (1 - c₁) / L) (x : E) :
    SatisfiesArmijo f g x (-g x) α c₁ := by
  unfold SatisfiesArmijo
  have hd := gd_step_upper_bound h x α
  have hLα : L * α ≤ 2 * (1 - c₁) := by
    have hh := (le_div_iff₀ hL).mp hα
    linarith
  have hcoef : (1 - c₁ - L * α / 2) * α * ‖g x‖ ^ 2 ≥ 0 := by
    have h1 : 0 ≤ 1 - c₁ - L * α / 2 := by linarith
    positivity
  rw [smul_neg, ← sub_eq_add_neg, inner_neg_right, real_inner_self_eq_norm_sq]
  nlinarith

omit [CompleteSpace E] in
/-- Any gradient trajectory using Armijo steps bounded below by `α_min > 0` on a
lower-bounded objective attains `O(1 / T)` average squared-gradient stationarity. -/
theorem armijo_gd_convergence {f : E → ℝ} {g : E → E} {c₁ α_min f_star : ℝ}
    (hc₁ : 0 < c₁) (hαmin : 0 < α_min) (hlower : ∀ x, f_star ≤ f x)
    (X : ℕ → E) (α : ℕ → ℝ) (hα : ∀ k, α_min ≤ α k)
    (hstep : ∀ k, X (k + 1) = X k - α k • g (X k))
    (harmijo : ∀ k, SatisfiesArmijo f g (X k) (-g (X k)) (α k) c₁)
    {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T, ‖g (X k)‖ ^ 2) / T ≤
      (f (X 0) - f_star) / (c₁ * α_min * T) := by
  have hdec (k : ℕ) : c₁ * α_min * ‖g (X k)‖ ^ 2 ≤ f (X k) - f (X (k + 1)) := by
    have ha := harmijo k
    unfold SatisfiesArmijo at ha
    rw [smul_neg, ← sub_eq_add_neg, ← hstep k, inner_neg_right, real_inner_self_eq_norm_sq] at ha
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα k) hc₁.le)
      (sq_nonneg ‖g (X k)‖)
    nlinarith
  have htel (N : ℕ) : c₁ * α_min * (∑ k ∈ Finset.range N, ‖g (X k)‖ ^ 2) ≤
      f (X 0) - f (X N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hdec N]
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTtel := htel T
  have hlow := hlower (X T)
  apply (div_le_iff₀ hTp).mpr
  apply (mul_le_mul_iff_right₀ (mul_pos hc₁ hαmin)).mp
  have hrhs : (c₁ * α_min) * ((f (X 0) - f_star) / (c₁ * α_min * T) * T) = f (X 0) - f_star := by
    field_simp
  rw [hrhs]
  linarith

end ArmijoLineSearch

section BFGS

/-- A bounded linear operator `B` is symmetric if `⟨u, B v⟩ = ⟨v, B u⟩` for all `u, v`. -/
def IsSymmetricOp (B : E →L[ℝ] E) : Prop :=
  ∀ u v, inner ℝ u (B v) = inner ℝ v (B u)

/-- A bounded linear operator `B` is positive definite if `⟨v, B v⟩ > 0` for all `v ≠ 0`. -/
def IsPosDefOp (B : E →L[ℝ] E) : Prop :=
  ∀ v, v ≠ 0 → 0 < inner ℝ v (B v)

/-- Positive definite operators are nonnegative on all vectors. -/
theorem IsPosDefOp.nonneg {B : E →L[ℝ] E} (hB : IsPosDefOp B) (v : E) :
    0 ≤ inner ℝ v (B v) := by
  by_cases hv : v = 0
  · rw [hv, map_zero, inner_zero_right]
  · exact (hB v hv).le

/-- The rank-two BFGS Hessian-approximation update in Hilbert space:
`B₊ v = B v - (⟨B s, v⟩ / ⟨s, B s⟩) • B s + (⟨y, v⟩ / ⟨y, s⟩) • y`. -/
noncomputable def bfgsUpdate (B : E →L[ℝ] E) (s y : E) : E →L[ℝ] E :=
  B - ((inner ℝ s (B s))⁻¹ • (innerSL ℝ (B s)).smulRight (B s)) +
    ((inner ℝ y s)⁻¹ • (innerSL ℝ y).smulRight y)

/-- Explicit action of `bfgsUpdate B s y` on a vector `v`. -/
theorem bfgsUpdate_apply (B : E →L[ℝ] E) (s y v : E) :
    bfgsUpdate B s y v =
      B v - ((inner ℝ s (B s))⁻¹ * inner ℝ (B s) v) • B s +
        ((inner ℝ y s)⁻¹ * inner ℝ y v) • y := by
  simp [bfgsUpdate, smul_smul]

/-- The BFGS update preserves symmetry. -/
theorem bfgsUpdate_symmetric {B : E →L[ℝ] E} (hsym : IsSymmetricOp B) (s y : E) :
    IsSymmetricOp (bfgsUpdate B s y) := by
  intro u v
  simp only [bfgsUpdate_apply, inner_add_right, inner_sub_right, inner_smul_right]
  rw [hsym u v, real_inner_comm (B s) v, real_inner_comm (B s) u,
    real_inner_comm y v, real_inner_comm y u]
  ring

/-- The BFGS update satisfies the exact secant equation `B₊ s = y` whenever
`⟨s, B s⟩ ≠ 0` and `⟨y, s⟩ ≠ 0`. -/
theorem bfgsUpdate_secant (B : E →L[ℝ] E) {s y : E}
    (hsBs : inner ℝ s (B s) ≠ 0) (hys : inner ℝ y s ≠ 0) :
    bfgsUpdate B s y s = y := by
  rw [bfgsUpdate_apply, real_inner_comm s (B s), inv_mul_cancel₀ hsBs, one_smul,
    inv_mul_cancel₀ hys, one_smul, sub_self, zero_add]

/-- The BFGS update preserves positive definiteness whenever `B` is symmetric positive
definite, `s ≠ 0`, and the curvature condition `⟨y, s⟩ > 0` holds. -/
theorem bfgsUpdate_pos_def {B : E →L[ℝ] E} (hsym : IsSymmetricOp B) (hpd : IsPosDefOp B)
    {s y : E} (hs : s ≠ 0) (hcurv : 0 < inner ℝ y s) :
    IsPosDefOp (bfgsUpdate B s y) := by
  have hsBs : 0 < inner ℝ s (B s) := hpd s hs
  intro v hv
  rw [bfgsUpdate_apply, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right]
  have hcs_B : 0 ≤ inner ℝ v (B v) - (inner ℝ s (B s))⁻¹ * inner ℝ (B s) v * inner ℝ v (B s) := by
    let t := (inner ℝ s (B s))⁻¹ * inner ℝ (B s) v
    have hnn := hpd.nonneg (v - t • s)
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, inner_smul_right] at hnn
    rw [hsym s v] at hnn
    have hsimp : t * (t * inner ℝ s (B s)) =
        (inner ℝ s (B s))⁻¹ * inner ℝ (B s) v * inner ℝ v (B s) := by
      dsimp [t]
      rw [real_inner_comm (B s) v]
      field_simp
    have hsimp2 : t * inner ℝ v (B s) =
        (inner ℝ s (B s))⁻¹ * inner ℝ (B s) v * inner ℝ v (B s) := by
      dsimp [t]
    nlinarith
  have hy_nn : 0 ≤ (inner ℝ y s)⁻¹ * inner ℝ y v * inner ℝ v y := by
    rw [real_inner_comm y v]
    have hsq : 0 ≤ inner ℝ y v * inner ℝ y v := mul_self_nonneg _
    exact mul_nonneg (inv_nonneg.mpr hcurv.le) hsq |> fun h => by
      have : (inner ℝ y s)⁻¹ * (inner ℝ y v * inner ℝ y v) =
          (inner ℝ y s)⁻¹ * inner ℝ y v * inner ℝ y v := by ring
      linarith
  by_contra hle
  push Not at hle
  have h1 : inner ℝ v (B v) - (inner ℝ s (B s))⁻¹ * inner ℝ (B s) v * inner ℝ v (B s) = 0 := by
    linarith
  have h2 : (inner ℝ y s)⁻¹ * inner ℝ y v * inner ℝ v y = 0 := by
    linarith
  have hyv0 : inner ℝ y v = 0 := by
    rw [real_inner_comm y v] at h2
    have hmul : (inner ℝ y s)⁻¹ * (inner ℝ y v) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hinv | hsq
    · exact absurd hinv (inv_ne_zero hcurv.ne')
    · exact sq_eq_zero_iff.mp hsq
  let t := (inner ℝ s (B s))⁻¹ * inner ℝ (B s) v
  have hzero : inner ℝ (v - t • s) (B (v - t • s)) = 0 := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, inner_smul_right]
    rw [hsym s v]
    have hsimp : t * (t * inner ℝ s (B s)) =
        (inner ℝ s (B s))⁻¹ * inner ℝ (B s) v * inner ℝ v (B s) := by
      dsimp [t]
      rw [real_inner_comm (B s) v]
      field_simp
    have hsimp2 : t * inner ℝ v (B s) =
        (inner ℝ s (B s))⁻¹ * inner ℝ (B s) v * inner ℝ v (B s) := by
      dsimp [t]
    linarith
  have hv_eq : v = t • s := by
    by_contra hne
    have hpos := hpd (v - t • s) (sub_ne_zero.mpr hne)
    linarith
  have ht0 : t ≠ 0 := by
    intro ht
    rw [ht, zero_smul] at hv_eq
    exact hv hv_eq
  rw [hv_eq, inner_smul_right] at hyv0
  rcases mul_eq_zero.mp hyv0 with ht | hys0
  · exact ht0 ht
  · exact hcurv.ne' hys0

end BFGS

section TrustRegion

/-- Quadratic trust-region model `m(s) = ⟨g, s⟩ + (1 / 2) ⟨s, B s⟩`. -/
noncomputable def trustRegionModel (g : E) (B : E →L[ℝ] E) (s : E) : ℝ :=
  inner ℝ g s + (1 / 2 : ℝ) * inner ℝ s (B s)

/-- The Cauchy-point step length scaling `τ ∈ [0, 1]` along `-g` inside the trust region
of radius `Δ`. -/
noncomputable def cauchyTau (g : E) (B : E →L[ℝ] E) (Δ : ℝ) : ℝ :=
  if inner ℝ g (B g) ≤ 0 then 1 else min 1 (‖g‖ ^ 3 / (Δ * inner ℝ g (B g)))

/-- The trust-region Cauchy point `s_C = -(τ * Δ / ‖g‖) • g` (or `0` when `g = 0`). -/
noncomputable def cauchyStep (g : E) (B : E →L[ℝ] E) (Δ : ℝ) : E := by
  classical
  exact if g = 0 then 0 else -((cauchyTau g B Δ * Δ / ‖g‖) • g)

/-- The Cauchy point lies inside the trust-region ball `‖s_C‖ ≤ Δ` whenever `0 ≤ Δ`. -/
theorem cauchyStep_norm_le (g : E) (B : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖cauchyStep g B Δ‖ ≤ Δ := by
  classical
  unfold cauchyStep
  split_ifs with hg
  · simp [hΔ]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have htau0 : 0 ≤ cauchyTau g B Δ := by
      unfold cauchyTau
      split_ifs with hcurv
      · norm_num
      · push Not at hcurv
        exact le_min (by norm_num) (by positivity)
    have htau1 : cauchyTau g B Δ ≤ 1 := by
      unfold cauchyTau
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    rw [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg htau0 hΔ) hgn.le),
      div_mul_cancel₀ _ hgn.ne']
    nlinarith

/-- Powell / Nocedal–Wright Cauchy-point decrease theorem:
for any trust-region radius `Δ > 0` and curvature bound `‖B‖ ≤ M` (`M > 0`),
`-m(s_C) ≥ (1 / 2) * ‖g‖ * min Δ (‖g‖ / M)`. -/
theorem trust_region_cauchy_decrease (g : E) (B : E →L[ℝ] E) {Δ M : ℝ}
    (hΔ : 0 < Δ) (hM : 0 < M) (hB : ‖B‖ ≤ M) :
    (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / M) ≤ -trustRegionModel g B (cauchyStep g B Δ) := by
  classical
  by_cases hg : g = 0
  · simp [hg, cauchyStep, trustRegionModel]
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hsc : cauchyStep g B Δ = -((cauchyTau g B Δ * Δ / ‖g‖) • g) := by
    simp [cauchyStep, hg]
  set t := cauchyTau g B Δ * Δ / ‖g‖
  have hm_eq : trustRegionModel g B (cauchyStep g B Δ) =
      -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * inner ℝ g (B g) := by
    rw [hsc, trustRegionModel, map_neg, map_smul, inner_neg_right, inner_smul_right,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [hm_eq]
  have hcurv_ub : inner ℝ g (B g) ≤ M * ‖g‖ ^ 2 := by
    have h1 := real_inner_le_norm g (B g)
    have h2 := B.le_opNorm g
    have h3 : ‖B g‖ ≤ M * ‖g‖ := h2.trans (mul_le_mul_of_nonneg_right hB hgn.le)
    have h4 := mul_le_mul_of_nonneg_left h3 hgn.le
    nlinarith
  by_cases hcurv : inner ℝ g (B g) ≤ 0
  · have htau : cauchyTau g B Δ = 1 := by simp [cauchyTau, hcurv]
    have ht_eq : t = Δ / ‖g‖ := by simp [t, htau]
    have ht_mul : t * ‖g‖ ^ 2 = Δ * ‖g‖ := by rw [ht_eq]; field_simp
    have hquad_nonpos : (1 / 2 : ℝ) * t ^ 2 * inner ℝ g (B g) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hcurv
    have hmin_le : min Δ (‖g‖ / M) ≤ Δ := min_le_left _ _
    have hbound := mul_le_mul_of_nonneg_left hmin_le (show 0 ≤ (1 / 2 : ℝ) * ‖g‖ by positivity)
    nlinarith
  · push Not at hcurv
    have htau : cauchyTau g B Δ = min 1 (‖g‖ ^ 3 / (Δ * inner ℝ g (B g))) := by
      simp [cauchyTau, not_le.mpr hcurv]
    rcases le_total 1 (‖g‖ ^ 3 / (Δ * inner ℝ g (B g))) with h1 | h2
    · have htau1 : cauchyTau g B Δ = 1 := by rw [htau, min_eq_left h1]
      have ht_eq : t = Δ / ‖g‖ := by simp [t, htau1]
      have hΔcurv : Δ * inner ℝ g (B g) ≤ ‖g‖ ^ 3 :=
        (one_le_div (mul_pos hΔ hcurv)).mp h1
      have hquad : (1 / 2 : ℝ) * t ^ 2 * inner ℝ g (B g) ≤ (1 / 2 : ℝ) * Δ * ‖g‖ := by
        rw [ht_eq]
        have hq : (1 / 2 : ℝ) * (Δ / ‖g‖) ^ 2 * inner ℝ g (B g) =
            (1 / 2 : ℝ) * (Δ / ‖g‖ ^ 2) * (Δ * inner ℝ g (B g)) := by ring
        rw [hq]
        have hm := mul_le_mul_of_nonneg_left hΔcurv (show 0 ≤ (1 / 2 : ℝ) * (Δ / ‖g‖ ^ 2) by positivity)
        have hcancel : (1 / 2 : ℝ) * (Δ / ‖g‖ ^ 2) * ‖g‖ ^ 3 = (1 / 2 : ℝ) * Δ * ‖g‖ := by
          field_simp
        linarith
      have ht_mul : t * ‖g‖ ^ 2 = Δ * ‖g‖ := by rw [ht_eq]; field_simp
      have hmin_le : min Δ (‖g‖ / M) ≤ Δ := min_le_left _ _
      have hbound := mul_le_mul_of_nonneg_left hmin_le (show 0 ≤ (1 / 2 : ℝ) * ‖g‖ by positivity)
      nlinarith
    · have htau2 : cauchyTau g B Δ = ‖g‖ ^ 3 / (Δ * inner ℝ g (B g)) := by rw [htau, min_eq_right h2]
      have ht_eq : t = ‖g‖ ^ 2 / inner ℝ g (B g) := by
        dsimp [t]; rw [htau2]; field_simp
      have hval : -(-t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * inner ℝ g (B g)) =
          (1 / 2 : ℝ) * ‖g‖ ^ 4 / inner ℝ g (B g) := by
        rw [ht_eq]; field_simp; ring
      rw [hval]
      have hdiv : (1 / 2 : ℝ) * ‖g‖ * (‖g‖ / M) ≤ (1 / 2 : ℝ) * ‖g‖ ^ 4 / inner ℝ g (B g) := by
        have hlhs : (1 / 2 : ℝ) * ‖g‖ * (‖g‖ / M) = (1 / 2 : ℝ) * ‖g‖ ^ 4 / (M * ‖g‖ ^ 2) := by
          field_simp
        rw [hlhs]
        exact div_le_div_of_nonneg_left (by positivity) hcurv hcurv_ub
      have hmin_le : min Δ (‖g‖ / M) ≤ ‖g‖ / M := min_le_right _ _
      have hbound := mul_le_mul_of_nonneg_left hmin_le (show 0 ≤ (1 / 2 : ℝ) * ‖g‖ by positivity)
      linarith

end TrustRegion

end OptLean4
