module

public import OptLean4.Deterministic.GradDescent
public import OptLean4.Tools.ConvexSmooth
public import OptLean4.Adaptive.AdaGrad
import Mathlib.Tactic

/-! # Euclidean projection, projected gradient descent, and constrained variational inequalities

This module formalizes constrained optimization and variational inequalities on a
convex set `K ⊆ E`:

1. Euclidean projection `IsProjection K x p` (`p ∈ K ∧ ∀ z ∈ K, ⟨x - p, z - p⟩ ≤ 0`),
   nearest-point minimization, uniqueness, firm non-expansiveness, and non-expansiveness.
2. Projected gradient descent (`projected_gd_step_bound`, `projected_gd_convex_rate`)
   achieving `O(1 / T)` on `L`-smooth convex objectives over `K`.
3. Constrained variational inequalities `IsVISolution K F x_star`, projection fixed-point
   characterization (`vi_iff_projection_fixed_point`), geometric convergence for strongly
   monotone Lipschitz operators (`projected_vi_strongly_monotone_rate`), and Korpelevich's
   projected extragradient `O(1 / T)` ergodic Minty VI rate (`projected_extragradient_vi_rate`).
-/

@[expose] public section

namespace OptLean4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Projection

/-- Exact Euclidean projection `p = Π_K(x)` via the variational inequality characterization. -/
def IsProjection (K : Set E) (x p : E) : Prop :=
  p ∈ K ∧ ∀ z ∈ K, inner ℝ (x - p) (z - p) ≤ 0

/-- The variational characterization implies nearest-point minimization on `K`. -/
theorem IsProjection.minimizes {K : Set E} {x p : E} (h : IsProjection K x p)
    {z : E} (hz : z ∈ K) : ‖x - p‖ ≤ ‖x - z‖ := by
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    have heq : x - z = (x - p) - (z - p) := by abel
    rw [heq, norm_sub_sq_real (x - p) (z - p)]
    have hi := h.2 z hz
    nlinarith [sq_nonneg ‖z - p‖]
  nlinarith [sq_nonneg (‖x - p‖ - ‖x - z‖), norm_nonneg (x - p), norm_nonneg (x - z)]

/-- Euclidean projection is firmly non-expansive: `‖p₁ - p₂‖² ≤ ⟨x₁ - x₂, p₁ - p₂⟩`. -/
theorem IsProjection.firmly_nonexpansive {K : Set E} {x₁ x₂ p₁ p₂ : E}
    (h₁ : IsProjection K x₁ p₁) (h₂ : IsProjection K x₂ p₂) :
    ‖p₁ - p₂‖ ^ 2 ≤ inner ℝ (x₁ - x₂) (p₁ - p₂) := by
  have i₁ := h₁.2 p₂ h₂.1
  have i₂ := h₂.2 p₁ h₁.1
  rw [show p₂ - p₁ = -(p₁ - p₂) by abel, inner_neg_right] at i₁
  have hid : inner ℝ (x₁ - p₁) (p₁ - p₂) - inner ℝ (x₂ - p₂) (p₁ - p₂) =
      inner ℝ (x₁ - x₂) (p₁ - p₂) - ‖p₁ - p₂‖ ^ 2 := by
    rw [← inner_sub_left, show (x₁ - p₁) - (x₂ - p₂) = (x₁ - x₂) - (p₁ - p₂) by abel,
      inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- Euclidean projection onto `K` is unique. -/
theorem IsProjection.unique {K : Set E} {x p₁ p₂ : E}
    (h₁ : IsProjection K x p₁) (h₂ : IsProjection K x p₂) : p₁ = p₂ := by
  have hf := h₁.firmly_nonexpansive h₂
  simp only [sub_self, inner_zero_left] at hf
  have h0 : ‖p₁ - p₂‖ = 0 := by nlinarith [sq_nonneg ‖p₁ - p₂‖, norm_nonneg (p₁ - p₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Euclidean projection is non-expansive: `‖p₁ - p₂‖ ≤ ‖x₁ - x₂‖`. -/
theorem IsProjection.nonexpansive {K : Set E} {x₁ x₂ p₁ p₂ : E}
    (h₁ : IsProjection K x₁ p₁) (h₂ : IsProjection K x₂ p₂) :
    ‖p₁ - p₂‖ ≤ ‖x₁ - x₂‖ := by
  have hf := h₁.firmly_nonexpansive h₂
  have hcs := real_inner_le_norm (x₁ - x₂) (p₁ - p₂)
  by_cases h0 : ‖p₁ - p₂‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖p₁ - p₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end Projection

section ProjectedGD

variable [CompleteSpace E]

/-- Fundamental one-step inequality for projected gradient descent on a convex set `K`:
`f(x⁺) - f(z) ≤ (L / 2) * (‖x - z‖² - ‖x⁺ - z‖²)`. -/
theorem projected_gd_step_bound {K : Set E} {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (h : HasLipschitzGradient f g L) (hL : 0 < L)
    {x x_next : E} (hproj : IsProjection K (x - (1 / L) • g x) x_next)
    {z : E} (hz : z ∈ K) :
    f x_next - f z ≤ (L / 2) * (‖x - z‖ ^ 2 - ‖x_next - z‖ ^ 2) := by
  have hd := descent_lemma h x x_next
  have hsup := convex_gradient_support hconv h.2.1 x z
  have hf : f x_next - f z ≤ inner ℝ (g x) (x_next - z) + (L / 2) * ‖x_next - x‖ ^ 2 := by
    have heq : inner ℝ (g x) (x_next - x) - inner ℝ (g x) (z - x) = inner ℝ (g x) (x_next - z) := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have hp := hproj.2 z hz
  rw [show x - (1 / L) • g x - x_next = (x - x_next) - (1 / L) • g x by abel,
    inner_sub_left, real_inner_smul_left,
    show z - x_next = -(x_next - z) by abel, inner_neg_right, inner_neg_right] at hp
  have hpm := mul_le_mul_of_nonneg_left hp hL.le
  have hcancel : L * (1 / L * inner ℝ (g x) (x_next - z)) = inner ℝ (g x) (x_next - z) := by
    field_simp
  have hproj_ineq : inner ℝ (g x) (x_next - z) ≤ L * inner ℝ (x - x_next) (x_next - z) := by
    nlinarith
  have hid : ‖x - z‖ ^ 2 - ‖x_next - z‖ ^ 2 =
      2 * inner ℝ (x - x_next) (x_next - z) + ‖x_next - x‖ ^ 2 := by
    rw [show x - z = (x - x_next) + (x_next - z) by abel, norm_add_sq_real, norm_sub_rev x x_next]
    ring
  nlinarith

/-- Projected gradient descent with step `1 / L` on a convex set `K` achieves an `O(1 / T)`
objective gap `f(X_T) - f(z) ≤ L ‖X_0 - z‖² / (2 T)` for every `z ∈ K`. -/
theorem projected_gd_convex_rate {K : Set E} {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (h : HasLipschitzGradient f g L) (hL : 0 < L)
    (X : ℕ → E) (hX0 : X 0 ∈ K)
    (hstep : ∀ k, IsProjection K (X k - (1 / L) • g (X k)) (X (k + 1)))
    {z : E} (hz : z ∈ K) {T : ℕ} (hT : 0 < T) :
    f (X T) - f z ≤ L * ‖X 0 - z‖ ^ 2 / (2 * T) := by
  have hmem (k : ℕ) : X k ∈ K := by
    cases k with
    | zero => exact hX0
    | succ k => exact (hstep k).1
  have hmono : Antitone (fun k => f (X k)) := by
    apply antitone_nat_of_succ_le
    intro k
    have hb := projected_gd_step_bound hconv h hL (hstep k) (hmem k)
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub] at hb
    have hn : 0 ≤ (L / 2) * ‖X (k + 1) - X k‖ ^ 2 := by positivity
    linarith
  have htel (N : ℕ) :
      (∑ k ∈ Finset.range N, (f (X (k + 1)) - f z)) ≤
        (L / 2) * (‖X 0 - z‖ ^ 2 - ‖X N - z‖ ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [projected_gd_step_bound hconv h hL (hstep N) hz]
  have hsum : (T : ℝ) * (f (X T) - f z) ≤ ∑ k ∈ Finset.range T, (f (X (k + 1)) - f z) := by
    calc
      (T : ℝ) * (f (X T) - f z) = ∑ _k ∈ Finset.range T, (f (X T) - f z) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun k hk =>
        sub_le_sub_right (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) _
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hnn : 0 ≤ (L / 2) * ‖X T - z‖ ^ 2 := by positivity
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * T)).mpr
  nlinarith [htel T]

end ProjectedGD

section VariationalInequalities

/-- A solution `x_star ∈ K` to the constrained variational inequality `VI(K, F)`:
`⟨F x_star, z - x_star⟩ ≥ 0` for all `z ∈ K`. -/
def IsVISolution (K : Set E) (F : E → E) (x_star : E) : Prop :=
  x_star ∈ K ∧ ∀ z ∈ K, 0 ≤ inner ℝ (F x_star) (z - x_star)

/-- Fixed-point characterization: for any `α > 0`, `x_star` solves `VI(K, F)` if and only
if `x_star = Π_K(x_star - α • F x_star)`. -/
theorem vi_iff_projection_fixed_point {K : Set E} {F : E → E} {α : ℝ}
    (hα : 0 < α) (x_star : E) :
    IsVISolution K F x_star ↔ IsProjection K (x_star - α • F x_star) x_star := by
  constructor
  · rintro ⟨hmem, hvi⟩
    refine ⟨hmem, fun z hz => ?_⟩
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]
    have hm := mul_nonneg hα.le (hvi z hz)
    linarith
  · rintro ⟨hmem, hproj⟩
    refine ⟨hmem, fun z hz => ?_⟩
    have hp := hproj z hz
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left] at hp
    have hnn : 0 ≤ α * inner ℝ (F x_star) (z - x_star) := by linarith
    exact nonneg_of_mul_nonneg_right hnn hα

/-- Strongly monotone Lipschitz variational inequalities converge geometrically under
projected forward steps `X_{k+1} = Π_K(X_k - α • F X_k)` for `0 < α ≤ μ / L²`. -/
theorem projected_vi_strongly_monotone_rate {K : Set E} {F : E → E} {μ L α : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hsmall : α ≤ μ / L ^ 2) (hαμ : α * μ ≤ 1)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, μ * ‖x - y‖ ^ 2 ≤ inner ℝ (F x - F y) (x - y))
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {x_star : E} (hsol : IsVISolution K F x_star)
    (X : ℕ → E) (hX0 : X 0 ∈ K)
    (hstep : ∀ k, IsProjection K (X k - α • F (X k)) (X (k + 1))) (k : ℕ) :
    ‖X k - x_star‖ ^ 2 ≤ (1 - α * μ) ^ k * ‖X 0 - x_star‖ ^ 2 := by
  have hmem (n : ℕ) : X n ∈ K := by
    cases n with
    | zero => exact hX0
    | succ n => exact (hstep n).1
  have hfix : IsProjection K (x_star - α • F x_star) x_star :=
    (vi_iff_projection_fixed_point hα x_star).mp hsol
  have hcontract (n : ℕ) : ‖X (n + 1) - x_star‖ ^ 2 ≤ (1 - α * μ) * ‖X n - x_star‖ ^ 2 := by
    have hne := (hstep n).nonexpansive hfix
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hne
    have hdiff : (X n - α • F (X n)) - (x_star - α • F x_star) =
        (X n - x_star) - α • (F (X n) - F x_star) := by module
    rw [hdiff, norm_sub_sq_real (X n - x_star) (α • (F (X n) - F x_star)),
      inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_pow] at hsq
    have hs := hstrong (X n) (hmem n) x_star hsol.1
    rw [real_inner_comm (X n - x_star) (F (X n) - F x_star)] at hs
    have hl := hlip (X n) (hmem n) x_star hsol.1
    have hlsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))).mpr hl
    rw [mul_pow] at hlsq
    have hαL : α * L ^ 2 ≤ μ := (le_div_iff₀ (sq_pos_of_pos hL)).mp hsmall
    have hterm : α ^ 2 * (L ^ 2 * ‖X n - x_star‖ ^ 2) ≤ α * μ * ‖X n - x_star‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hαL hα.le
      nlinarith [sq_nonneg ‖X n - x_star‖]
    have hlip' := mul_le_mul_of_nonneg_left hlsq (sq_nonneg α)
    have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * α by positivity)
    nlinarith
  have hrec := affine_recurrence_bound (u := fun n => ‖X n - x_star‖ ^ 2)
    (q := 1 - α * μ) (C := 0) (sub_nonneg.mpr hαμ)
    (fun n => by simpa using hcontract n) k
  simpa using hrec

/-- Projected Korpelevich extragradient one-step distance inequality on a convex set `K`:
for `y = Π_K(x - α • F x)` and `x⁺ = Π_K(x - α • F y)` with `0 < α ≤ 1 / L`,
`2 α ⟨F y, y - z⟩ ≤ ‖x - z‖² - ‖x⁺ - z‖²` for every `z ∈ K`. -/
theorem projected_extragradient_step {K : Set E} {F : E → E} {L α : ℝ}
    (hL : 0 ≤ L) (hα : 0 < α) (hαL : α * L ≤ 1)
    (hlip : ∀ u ∈ K, ∀ v ∈ K, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x y x_next : E} (hx : x ∈ K)
    (hy : IsProjection K (x - α • F x) y)
    (hnext : IsProjection K (x - α • F y) x_next)
    {z : E} (hz : z ∈ K) :
    2 * α * inner ℝ (F y) (y - z) ≤ ‖x - z‖ ^ 2 - ‖x_next - z‖ ^ 2 := by
  have h1 := hnext.2 z hz
  rw [show x - α • F y - x_next = (x - x_next) - α • F y by abel,
    inner_sub_left, real_inner_smul_left] at h1
  have h2 := hy.2 x_next hnext.1
  rw [show x - α • F x - y = (x - y) - α • F x by abel,
    inner_sub_left, real_inner_smul_left] at h2
  have hnorm1 : ‖x - z‖ ^ 2 - ‖x_next - z‖ ^ 2 =
      ‖x - x_next‖ ^ 2 + 2 * inner ℝ (x - x_next) (x_next - z) := by
    rw [show x - z = (x - x_next) + (x_next - z) by abel, norm_add_sq_real]
    ring
  have hnorm2 : ‖x - x_next‖ ^ 2 =
      ‖x - y‖ ^ 2 + ‖y - x_next‖ ^ 2 + 2 * inner ℝ (x - y) (y - x_next) := by
    rw [show x - x_next = (x - y) + (y - x_next) by abel, norm_add_sq_real]
    ring
  have hFy_split : inner ℝ (F y) (y - z) =
      inner ℝ (F y) (y - x_next) + inner ℝ (F y) (x_next - z) := by
    rw [← inner_add_right]; congr 1; abel
  have hFx_diff : inner ℝ (F y) (y - x_next) =
      inner ℝ (F x) (y - x_next) + inner ℝ (F y - F x) (y - x_next) := by
    rw [inner_sub_left]; ring
  have hcs : inner ℝ (F y - F x) (y - x_next) ≤ L * ‖y - x‖ * ‖y - x_next‖ := by
    have h0 := real_inner_le_norm (F y - F x) (y - x_next)
    have hl := hlip y hy.1 x hx
    exact h0.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have hyoung : 2 * α * (L * ‖y - x‖ * ‖y - x_next‖) ≤
      (α * L) ^ 2 * ‖x - y‖ ^ 2 + ‖y - x_next‖ ^ 2 := by
    rw [norm_sub_rev y x]
    nlinarith [sq_nonneg (α * L * ‖x - y‖ - ‖y - x_next‖)]
  have hαLsq : (α * L) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ α * L := mul_nonneg hα.le hL
    nlinarith
  have hdrop : (α * L) ^ 2 * ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖x - y‖]
  rw [show z - x_next = -(x_next - z) by abel, inner_neg_right, inner_neg_right] at h1
  rw [show x_next - y = -(y - x_next) by abel, inner_neg_right, inner_neg_right] at h2
  nlinarith

/-- Korpelevich's projected extragradient method on a convex set `K` achieves an `O(1 / T)`
ergodic Minty variational-inequality rate for monotone `L`-Lipschitz operators `F` with
`0 < α ≤ 1 / L`. -/
theorem projected_extragradient_vi_rate {K : Set E} {F : E → E} {L α : ℝ}
    (hL : 0 ≤ L) (hα : 0 < α) (hαL : α * L ≤ 1)
    (hmono : ∀ u ∈ K, ∀ v ∈ K, 0 ≤ inner ℝ (F u - F v) (u - v))
    (hlip : ∀ u ∈ K, ∀ v ∈ K, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (X Y : ℕ → E) (hX0 : X 0 ∈ K)
    (hY : ∀ k, IsProjection K (X k - α • F (X k)) (Y k))
    (hX : ∀ k, IsProjection K (X k - α • F (Y k)) (X (k + 1)))
    {z : E} (hz : z ∈ K) {T : ℕ} (hT : 0 < T) :
    inner ℝ (F z) (ergodicAverage Y T - z) ≤ ‖X 0 - z‖ ^ 2 / (2 * α * T) := by
  have hmem (k : ℕ) : X k ∈ K := by
    cases k with
    | zero => exact hX0
    | succ k => exact (hX k).1
  have htel (N : ℕ) :
      2 * α * (∑ k ∈ Finset.range N, inner ℝ (F z) (Y k - z)) ≤
        ‖X 0 - z‖ ^ 2 - ‖X N - z‖ ^ 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hs := projected_extragradient_step hL hα hαL hlip (hmem N) (hY N) (hX N) hz
      have hm := hmono (Y N) (hY N).1 z hz
      rw [inner_sub_left] at hm
      have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * α)
      linarith
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have havg : inner ℝ (F z) (ergodicAverage Y T - z) =
      (∑ k ∈ Finset.range T, inner ℝ (F z) (Y k - z)) / T := by
    unfold ergodicAverage
    rw [inner_sub_right, inner_smul_right, inner_sum]
    have hconst : (∑ _k ∈ Finset.range T, inner ℝ (F z) z) = (T : ℝ) * inner ℝ (F z) z := by simp
    simp only [inner_sub_right, Finset.sum_sub_distrib, hconst]
    field_simp
  rw [havg]
  have hTtel := htel T
  have hnn : 0 ≤ ‖X T - z‖ ^ 2 := sq_nonneg _
  apply (div_le_div_iff₀ hTp (by positivity : 0 < 2 * α * T)).mpr
  nlinarith

end VariationalInequalities

end OptLean4
