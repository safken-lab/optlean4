module

public import OptLean4.Duality.Fenchel
public import OptLean4.Tools.Recurrences
import Mathlib.Tactic

/-! # Online Convex Optimization and Follow-the-Regularized-Leader (FTRL)

This module formalizes online convex optimization on a convex feasible set `C ⊆ E`:

1. Cumulative online regret `onlineRegret`.
2. The general Be-the-Leader lemma (`be_the_leader_lemma`).
3. Follow-the-Regularized-Leader (`FTRLProcess`) with a `μ`-strongly convex
   regularizer `ψ` and step size `η > 0`, proving the stability bound
   `⟨g_t, X_t - X_{t+1}⟩ ≤ (η / μ) ‖g_t‖²`, the general regret bound
   `ftrl_regret_bound`, and the `O(√T)` regret rate `ftrl_sqrt_regret`.
-/

@[expose] public section

namespace OptLean4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cumulative online regret against a fixed comparator `z` over `T` rounds. -/
noncomputable def onlineRegret (f : ℕ → E → ℝ) (X : ℕ → E) (z : E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (f t (X t) - f t z)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The Be-the-Leader lemma: if `X t` minimizes the cumulative loss `h 0 + ∑_{s < t} h (s + 1)`
over `C` for every `t`, then playing one step ahead has cumulative regret bounded by
`h 0 z - h 0 (X 0)`. -/
theorem be_the_leader_lemma (C : Set E) (h : ℕ → E → ℝ) (X : ℕ → E)
    (hX : ∀ t, X t ∈ C)
    (hmin : ∀ t z, z ∈ C →
      h 0 (X t) + ∑ s ∈ Finset.range t, h (s + 1) (X t) ≤
        h 0 z + ∑ s ∈ Finset.range t, h (s + 1) z)
    (T : ℕ) {z : E} (hz : z ∈ C) :
    (∑ t ∈ Finset.range T, (h (t + 1) (X (t + 1)) - h (t + 1) z)) ≤ h 0 z - h 0 (X 0) := by
  have hsum : h 0 (X 0) + ∑ t ∈ Finset.range T, h (t + 1) (X (t + 1)) ≤
      h 0 (X T) + ∑ t ∈ Finset.range T, h (t + 1) (X T) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hm := hmin T (X (T + 1)) (hX (T + 1))
      linarith
  have hfinal := hmin T z hz
  have hsplit : (∑ t ∈ Finset.range T, (h (t + 1) (X (t + 1)) - h (t + 1) z)) =
      (∑ t ∈ Finset.range T, h (t + 1) (X (t + 1))) - ∑ t ∈ Finset.range T, h (t + 1) z :=
    Finset.sum_sub_distrib _ _
  rw [hsplit]
  linarith

/-- Follow-the-Regularized-Leader (FTRL) with `μ`-strongly convex regularizer `ψ`,
learning rate `η > 0`, and linearized convex losses `g_t`. -/
structure FTRLProcess (C : Set E) (ψ : E → ℝ) (g : ℕ → E) (η : ℝ) where
  /-- Iterates produced by FTRL. -/
  X : ℕ → E
  /-- Feasibility of every iterate. -/
  mem : ∀ t, X t ∈ C
  /-- Exact regularized-leader optimality at every round `t`:
  `X t ∈ argmin_{x ∈ C} ((1 / η) * ψ x + ∑ s < t, ⟨g s, x⟩)`. -/
  minimizes : ∀ t z, z ∈ C →
    (1 / η) * ψ (X t) + ∑ s ∈ Finset.range t, inner ℝ (g s) (X t) ≤
      (1 / η) * ψ z + ∑ s ∈ Finset.range t, inner ℝ (g s) z

/-- Strong-convexity optimality gap for a constrained minimizer of `(1 / η) ψ + ⟨w, ·⟩`:
if `x ∈ C` minimizes `H(z) = (1 / η) ψ(z) + ⟨w, z⟩` on convex `C` and `ψ` is `μ`-strongly
convex, then `H(x) + (μ / (2 η)) ‖z - x‖² ≤ H(z)` for all `z ∈ C`. -/
theorem ftrl_strong_convex_min {C : Set E} (hC : Convex ℝ C)
    {ψ : E → ℝ} {gradψ : E → E} {μ η : ℝ}
    (hsc : IsStrongConvexWithGrad ψ gradψ μ) (hη : 0 < η)
    {w x : E} (hx : x ∈ C)
    (hmin : ∀ z ∈ C, (1 / η) * ψ x + inner ℝ w x ≤ (1 / η) * ψ z + inner ℝ w z)
    {z : E} (hz : z ∈ C) :
    (1 / η) * ψ x + inner ℝ w x + (μ / (2 * η)) * ‖z - x‖ ^ 2 ≤
      (1 / η) * ψ z + inner ℝ w z := by
  have hsc' : StrongConvexOn Set.univ μ ψ := hsc.strong_convex_on
  have hstep (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      (μ / (2 * η)) * (1 - t) * ‖z - x‖ ^ 2 ≤
        ((1 / η) * ψ z + inner ℝ w z) - ((1 / η) * ψ x + inner ℝ w x) := by
    have hmem : (1 - t) • x + t • z ∈ C := hC hx hz (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    have hm := hmin _ hmem
    have hcomb := hsc'.2 (Set.mem_univ x) (Set.mem_univ z) (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    simp only [smul_eq_mul, norm_sub_rev x z] at hcomb
    have hcomb' := mul_le_mul_of_nonneg_left hcomb (one_div_nonneg.mpr hη.le)
    have hlin : inner ℝ w ((1 - t) • x + t • z) = (1 - t) * inner ℝ w x + t * inner ℝ w z := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [hlin] at hm
    have hdiff : t * ((μ / (2 * η)) * (1 - t) * ‖z - x‖ ^ 2) ≤
        t * (((1 / η) * ψ z + inner ℝ w z) - ((1 / η) * ψ x + inner ℝ w x)) := by
      have halg : (1 / η) * ((1 - t) * ψ x + t * ψ z - (1 - t) * t * (μ / 2 * ‖z - x‖ ^ 2)) =
          (1 - t) * ((1 / η) * ψ x) + t * ((1 / η) * ψ z) -
            t * ((μ / (2 * η)) * (1 - t) * ‖z - x‖ ^ 2) := by
        field_simp
      rw [halg] at hcomb'
      linarith
    exact le_of_mul_le_mul_left hdiff ht0
  by_contra hlt
  push Not at hlt
  set δ := ((1 / η) * ψ x + inner ℝ w x + (μ / (2 * η)) * ‖z - x‖ ^ 2) -
      ((1 / η) * ψ z + inner ℝ w z)
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hnorm_pos : 0 < (μ / (2 * η)) * ‖z - x‖ ^ 2 := by
    have h0 := hmin z hz
    linarith
  let t := min (1 / 2 : ℝ) (δ / (2 * ((μ / (2 * η)) * ‖z - x‖ ^ 2)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_le : t ≤ δ / (2 * ((μ / (2 * η)) * ‖z - x‖ ^ 2)) := min_le_right _ _
  have htmul : t * ((μ / (2 * η)) * ‖z - x‖ ^ 2) ≤ δ / 2 := by
    have h1 := mul_le_mul_of_nonneg_right ht_le hnorm_pos.le
    have h2 : δ / (2 * ((μ / (2 * η)) * ‖z - x‖ ^ 2)) * ((μ / (2 * η)) * ‖z - x‖ ^ 2) = δ / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnorm_pos.ne']
    linarith
  have hs := hstep t ht0 ht1
  nlinarith

/-- FTRL stability: each consecutive iterate pair satisfies
`⟨g t, X t - X (t + 1)⟩ ≤ (η / μ) * ‖g t‖²`. -/
theorem ftrl_stability {C : Set E} (hC : Convex ℝ C)
    {ψ : E → ℝ} {gradψ : E → E} {μ η : ℝ} {g : ℕ → E}
    (hsc : IsStrongConvexWithGrad ψ gradψ μ) (hμ : 0 < μ) (hη : 0 < η)
    (P : FTRLProcess C ψ g η) (t : ℕ) :
    inner ℝ (g t) (P.X t - P.X (t + 1)) ≤ (η / μ) * ‖g t‖ ^ 2 := by
  have hmin_t : ∀ z ∈ C, (1 / η) * ψ (P.X t) + inner ℝ (∑ s ∈ Finset.range t, g s) (P.X t) ≤
      (1 / η) * ψ z + inner ℝ (∑ s ∈ Finset.range t, g s) z := by
    intro z hz
    simpa only [sum_inner] using P.minimizes t z hz
  have hmin_t1 : ∀ z ∈ C,
      (1 / η) * ψ (P.X (t + 1)) + inner ℝ (∑ s ∈ Finset.range (t + 1), g s) (P.X (t + 1)) ≤
        (1 / η) * ψ z + inner ℝ (∑ s ∈ Finset.range (t + 1), g s) z := by
    intro z hz
    simpa only [sum_inner] using P.minimizes (t + 1) z hz
  have h1 := ftrl_strong_convex_min hC hsc hη (P.mem t) hmin_t (P.mem (t + 1))
  have h2 := ftrl_strong_convex_min hC hsc hη (P.mem (t + 1)) hmin_t1 (P.mem t)
  rw [Finset.sum_range_succ, inner_add_left, inner_add_left, norm_sub_rev (P.X t) (P.X (t + 1))] at h2
  have hcurv : (μ / η) * ‖P.X t - P.X (t + 1)‖ ^ 2 ≤ inner ℝ (g t) (P.X t - P.X (t + 1)) := by
    rw [inner_sub_right]
    have halg : (μ / (2 * η)) * ‖P.X (t + 1) - P.X t‖ ^ 2 +
        (μ / (2 * η)) * ‖P.X (t + 1) - P.X t‖ ^ 2 = (μ / η) * ‖P.X t - P.X (t + 1)‖ ^ 2 := by
      rw [norm_sub_rev (P.X (t + 1)) (P.X t)]; ring
    linarith
  have hcs := real_inner_le_norm (g t) (P.X t - P.X (t + 1))
  have hnorm : ‖P.X t - P.X (t + 1)‖ ≤ (η / μ) * ‖g t‖ := by
    by_cases h0 : ‖P.X t - P.X (t + 1)‖ = 0
    · rw [h0]; positivity
    · have hp : 0 < ‖P.X t - P.X (t + 1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h3 : (μ / η) * ‖P.X t - P.X (t + 1)‖ ≤ ‖g t‖ := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg hη.le hμ.le)
      have hcancel : (η / μ) * ((μ / η) * ‖P.X t - P.X (t + 1)‖) = ‖P.X t - P.X (t + 1)‖ := by
        field_simp
      linarith
  exact hcs.trans (by nlinarith [mul_le_mul_of_nonneg_left hnorm (norm_nonneg (g t))])

/-- General FTRL regret bound for convex online losses `f_t` with subgradients `g_t`:
`∑_{t < T} (f_t(X_t) - f_t(z)) ≤ (ψ(z) - ψ(X_0)) / η + (η / μ) ∑_{t < T} ‖g_t‖²`. -/
theorem ftrl_regret_bound {C : Set E} (hC : Convex ℝ C)
    {ψ : E → ℝ} {gradψ : E → E} {μ η : ℝ} {f : ℕ → E → ℝ} {g : ℕ → E}
    (hsc : IsStrongConvexWithGrad ψ gradψ μ) (hμ : 0 < μ) (hη : 0 < η)
    (P : FTRLProcess C ψ g η)
    (hsub : ∀ t, IsSubgradient (f t) (g t) (P.X t))
    (T : ℕ) {z : E} (hz : z ∈ C) :
    onlineRegret f P.X z T ≤
      (ψ z - ψ (P.X 0)) / η + (η / μ) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  let h : ℕ → E → ℝ := fun
    | 0 => fun x => (1 / η) * ψ x
    | t + 1 => fun x => inner ℝ (g t) x
  have hbtl := be_the_leader_lemma C h P.X P.mem (fun t w hw => P.minimizes t w hw) T hz
  have hlin (t : ℕ) : f t (P.X t) - f t z ≤
      inner ℝ (g t) (P.X t - P.X (t + 1)) + (inner ℝ (g t) (P.X (t + 1)) - inner ℝ (g t) z) := by
    have hs := hsub t z
    rw [inner_sub_right] at hs ⊢
    linarith
  have hsum_lin : onlineRegret f P.X z T ≤
      (∑ t ∈ Finset.range T, inner ℝ (g t) (P.X t - P.X (t + 1))) +
        ∑ t ∈ Finset.range T, (inner ℝ (g t) (P.X (t + 1)) - inner ℝ (g t) z) := by
    unfold onlineRegret
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => hlin t
  have hstab : (∑ t ∈ Finset.range T, inner ℝ (g t) (P.X t - P.X (t + 1))) ≤
      (η / μ) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => ftrl_stability hC hsc hμ hη P t
  have hpsi : (1 / η) * ψ z - (1 / η) * ψ (P.X 0) = (ψ z - ψ (P.X 0)) / η := by ring
  change (∑ t ∈ Finset.range T, (inner ℝ (g t) (P.X (t + 1)) - inner ℝ (g t) z)) ≤
    (1 / η) * ψ z - (1 / η) * ψ (P.X 0) at hbtl
  linarith

/-- Horizon-tuned `O(√T)` regret bound for FTRL with bounded subgradients `‖g_t‖ ≤ G`,
bounded regularizer range `ψ(z) - ψ(X_0) ≤ Dψ`, and `η = c / √T`. -/
theorem ftrl_sqrt_regret {C : Set E} (hC : Convex ℝ C)
    {ψ : E → ℝ} {gradψ : E → E} {μ c Dψ G : ℝ} {f : ℕ → E → ℝ} {g : ℕ → E}
    (hsc : IsStrongConvexWithGrad ψ gradψ μ) (hμ : 0 < μ) (hc : 0 < c)
    {T : ℕ} (hT : 0 < T)
    (P : FTRLProcess C ψ g (c / Real.sqrt T))
    (hsub : ∀ t, IsSubgradient (f t) (g t) (P.X t))
    (hG : ∀ t, ‖g t‖ ≤ G) (hG0 : 0 ≤ G)
    {z : E} (hz : z ∈ C) (hD : ψ z - ψ (P.X 0) ≤ Dψ) :
    onlineRegret f P.X z T ≤ (Dψ / c + c * G ^ 2 / μ) * Real.sqrt T := by
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTp
  have hη : 0 < c / Real.sqrt T := div_pos hc hs
  have hreg := ftrl_regret_bound hC hsc hμ hη P hsub T hz
  have h1 : (ψ z - ψ (P.X 0)) / (c / Real.sqrt T) ≤ (Dψ / c) * Real.sqrt T := by
    have heq : (ψ z - ψ (P.X 0)) / (c / Real.sqrt T) = ((ψ z - ψ (P.X 0)) / c) * Real.sqrt T := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD hc.le) hs.le
  have h2 : (∑ t ∈ Finset.range T, ‖g t‖ ^ 2) ≤ (T : ℝ) * G ^ 2 := by
    calc
      (∑ t ∈ Finset.range T, ‖g t‖ ^ 2) ≤ ∑ _t ∈ Finset.range T, G ^ 2 :=
        Finset.sum_le_sum fun t _ => (sq_le_sq₀ (norm_nonneg _) hG0).mpr (hG t)
      _ = (T : ℝ) * G ^ 2 := by simp
  have h3 : (c / Real.sqrt T / μ) * (∑ t ∈ Finset.range T, ‖g t‖ ^ 2) ≤
      (c * G ^ 2 / μ) * Real.sqrt T := by
    have hm := mul_le_mul_of_nonneg_left h2 (div_nonneg hη.le hμ.le)
    have heq : (c / Real.sqrt T / μ) * ((T : ℝ) * G ^ 2) = (c * G ^ 2 / μ) * Real.sqrt T := by
      have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTp.le
      field_simp
      nlinarith
    linarith
  linarith

end OptLean4
