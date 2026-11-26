module

public import OptLean4.Tools.Recurrences
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Paper-formalization bridge: step schedules and descent composition

This module provides reusable building blocks for formalizing optimization papers:

1. Standard step-size schedules (`constStep`, `invSqrtStep`, `invTimeStep`) with
   positivity, monotonicity, finite-sum bounds, and square-summability results.
2. Generic scalar descent-composition and telescoping helpers (`telescoping_descent_sum`,
   `telescoping_descent_weighted_rate`, `telescoping_descent_min_rate`,
   `telescoping_descent_const_step_rate`, `smooth_biased_descent_step`, and
   `coupled_lyapunov_contraction`).

These scalar composition lemmas intentionally take one-step scalar inequalities as inputs;
algorithm-specific theorems in the rest of `OptLean4` always derive those inequalities
from actual updates and analytic/probabilistic assumptions.
-/

@[expose] public section

namespace OptLean4

section StepSchedules

/-- Constant step-size schedule `t ↦ η`. -/
def constStep (η : ℝ) : ℕ → ℝ := fun _ => η

/-- Inverse-square-root step-size schedule `t ↦ c / √(t + 1)`. -/
noncomputable def invSqrtStep (c : ℝ) : ℕ → ℝ := fun t => c / Real.sqrt ((t : ℝ) + 1)

/-- Inverse-time step-size schedule `t ↦ c / (t + 1)`. -/
noncomputable def invTimeStep (c : ℝ) : ℕ → ℝ := fun t => c / ((t : ℝ) + 1)

/-- Positive constant steps are everywhere positive. -/
theorem constStep_pos {η : ℝ} (hη : 0 < η) (t : ℕ) : 0 < constStep η t := hη

/-- Exact sum of a constant step schedule over `T` steps. -/
theorem constStep_sum (η : ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, constStep η t) = (T : ℝ) * η := by
  simp [constStep]

/-- Exact sum of squared constant steps over `T` steps. -/
theorem constStep_sq_sum (η : ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, (constStep η t) ^ 2) = (T : ℝ) * η ^ 2 := by
  simp [constStep]

/-- Inverse-square-root steps are positive whenever `c > 0`. -/
theorem invSqrtStep_pos {c : ℝ} (hc : 0 < c) (t : ℕ) : 0 < invSqrtStep c t := by
  unfold invSqrtStep
  positivity

/-- Inverse-square-root steps are bounded above by `c` when `0 ≤ c`. -/
theorem invSqrtStep_le {c : ℝ} (hc : 0 ≤ c) (t : ℕ) : invSqrtStep c t ≤ c := by
  unfold invSqrtStep
  have h1 : (1 : ℝ) ≤ Real.sqrt ((t : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) t])
  exact div_le_self hc h1

/-- Inverse-square-root steps are antitone when `0 ≤ c`. -/
theorem invSqrtStep_antitone {c : ℝ} (hc : 0 ≤ c) : Antitone (invSqrtStep c) := by
  intro i j hij
  unfold invSqrtStep
  have hi : 0 < Real.sqrt ((i : ℝ) + 1) := by positivity
  have hle : Real.sqrt ((i : ℝ) + 1) ≤ Real.sqrt ((j : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1)
  exact div_le_div_of_nonneg_left hc hi hle

/-- Inverse-time steps are positive whenever `c > 0`. -/
theorem invTimeStep_pos {c : ℝ} (hc : 0 < c) (t : ℕ) : 0 < invTimeStep c t := by
  unfold invTimeStep
  positivity

/-- Inverse-time steps are bounded above by `c` when `0 ≤ c`. -/
theorem invTimeStep_le {c : ℝ} (hc : 0 ≤ c) (t : ℕ) : invTimeStep c t ≤ c := by
  unfold invTimeStep
  exact div_le_self hc (by linarith [Nat.cast_nonneg (α := ℝ) t])

/-- Inverse-time steps are antitone when `0 ≤ c`. -/
theorem invTimeStep_antitone {c : ℝ} (hc : 0 ≤ c) : Antitone (invTimeStep c) := by
  intro i j hij
  unfold invTimeStep
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hle : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
  exact div_le_div_of_nonneg_left hc hi hle

/-- The square of `invSqrtStep c t` equals `c * invTimeStep c t`. -/
theorem invSqrtStep_sq_eq (c : ℝ) (t : ℕ) :
    (invSqrtStep c t) ^ 2 = c * invTimeStep c t := by
  unfold invSqrtStep invTimeStep
  have ht : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
  rw [div_pow, Real.sq_sqrt ht]
  ring

/-- Lower bound on accumulated inverse-square-root steps:
`c * √T ≤ ∑_{t=0}^{T-1} c / √(t + 1)`. -/
theorem invSqrtStep_sum_lower {c : ℝ} (hc : 0 ≤ c) (T : ℕ) :
    c * Real.sqrt T ≤ ∑ t ∈ Finset.range T, invSqrtStep c t := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hterm (t : ℕ) (ht : t ∈ Finset.range T) :
        c / Real.sqrt T ≤ invSqrtStep c t := by
      unfold invSqrtStep
      have hlt : t + 1 ≤ T := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      have hle : Real.sqrt ((t : ℝ) + 1) ≤ Real.sqrt T :=
        Real.sqrt_le_sqrt (by exact_mod_cast hlt)
      exact div_le_div_of_nonneg_left hc (by positivity) hle
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have heq : (T : ℝ) * (c / Real.sqrt T) = c * Real.sqrt T := by
      have hs : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hTp).ne'
      have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTp.le
      field_simp
      nlinarith
    rwa [heq] at hsum

/-- Upper bound on accumulated inverse-square-root steps:
`∑_{t=0}^{T-1} c / √(t + 1) ≤ 2 * c * √T`. -/
theorem invSqrtStep_sum_upper {c : ℝ} (hc : 0 ≤ c) (T : ℕ) :
    (∑ t ∈ Finset.range T, invSqrtStep c t) ≤ 2 * c * Real.sqrt T := by
  have hunit : (∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1)) ≤ 2 * Real.sqrt T := by
    induction T with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hs1 : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
      have hstep : 1 / Real.sqrt ((n : ℝ) + 1) ≤
          2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt n := by
        rw [div_le_iff₀ hs1]
        have hsq1 : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
          Real.mul_self_sqrt (by positivity)
        have hprod : 2 * (Real.sqrt n * Real.sqrt ((n : ℝ) + 1)) ≤ 2 * (n : ℝ) + 1 := by
          have hnn : 0 ≤ Real.sqrt n * Real.sqrt ((n : ℝ) + 1) := by positivity
          have hsqp : (2 * (Real.sqrt n * Real.sqrt ((n : ℝ) + 1))) ^ 2 ≤
              (2 * (n : ℝ) + 1) ^ 2 := by
            have he : (2 * (Real.sqrt n * Real.sqrt ((n : ℝ) + 1))) ^ 2 =
                4 * (Real.sqrt n ^ 2 * Real.sqrt ((n : ℝ) + 1) ^ 2) := by ring
            rw [he, Real.sq_sqrt hn, Real.sq_sqrt (by positivity)]
            nlinarith
          nlinarith [sq_nonneg (2 * (Real.sqrt n * Real.sqrt ((n : ℝ) + 1)) - (2 * (n : ℝ) + 1))]
        nlinarith
      linarith
  have hfactor : (∑ t ∈ Finset.range T, invSqrtStep c t) =
      c * ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    unfold invSqrtStep
    ring
  rw [hfactor]
  have hm := mul_le_mul_of_nonneg_left hunit hc
  linarith

/-- Uniform finite-horizon bound on squared inverse-time steps:
`∑_{t=0}^{T-1} (c / (t + 1))² ≤ 2 * c²`. -/
theorem invTimeStep_sq_sum_le (c : ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, (invTimeStep c t) ^ 2) ≤ 2 * c ^ 2 := by
  have hunit (n : ℕ) :
      (∑ t ∈ Finset.range n, ((1 : ℝ) / ((t : ℝ) + 1)) ^ 2) ≤
        if n = 0 then 0 else 2 - 1 / (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · simp only [Nat.succ_ne_zero, ite_false, hn.ne'] at ih ⊢
        have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hdiff : ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
          have hlhs : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
            field_simp; ring
          rw [hlhs, div_pow, one_pow]
          exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hnp hn1) (by nlinarith)
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
  have hle2 : (∑ t ∈ Finset.range T, ((1 : ℝ) / ((t : ℝ) + 1)) ^ 2) ≤ 2 := by
    have hh := hunit T
    split_ifs at hh with h0
    · linarith
    · have hp : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
      linarith
  have hfactor : (∑ t ∈ Finset.range T, (invTimeStep c t) ^ 2) =
      c ^ 2 * ∑ t ∈ Finset.range T, ((1 : ℝ) / ((t : ℝ) + 1)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    unfold invTimeStep
    ring
  rw [hfactor]
  have hm := mul_le_mul_of_nonneg_left hle2 (sq_nonneg c)
  linarith

/-- Inverse-time steps are square-summable, matching the step-size condition in
Robbins–Monro stochastic approximation and decentralized consensus. -/
theorem invTimeStep_sq_summable (c : ℝ) :
    Summable (fun t => (invTimeStep c t) ^ 2) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hshift : Summable (fun t : ℕ => (((t + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
    (summable_nat_add_iff 1).mpr hbase
  have heq : (fun t : ℕ => (invTimeStep c t) ^ 2) =
      fun t : ℕ => c ^ 2 * (((t + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
    funext t
    unfold invTimeStep
    rw [Nat.cast_add, Nat.cast_one, div_pow, div_eq_mul_inv]
  rw [heq]
  exact hshift.mul_left (c ^ 2)

end StepSchedules

section DescentComposition

/-- Generic algebraic helper: absorb a linear bias pairing `α * g * B` into a quadratic
descent term `-α * g²` via Young's inequality. -/
theorem smooth_biased_descent_step {F F' g α B P : ℝ} (hα : 0 ≤ α)
    (hstep : F' ≤ F - α * g ^ 2 + α * g * B + P) :
    F' ≤ F - (α / 2) * g ^ 2 + (α / 2) * B ^ 2 + P := by
  have hyoung : g * B ≤ g ^ 2 / 2 + B ^ 2 / 2 := by nlinarith [sq_nonneg (g - B)]
  have hm := mul_le_mul_of_nonneg_left hyoung hα
  nlinarith

/-- Generic finite-horizon telescoping of a one-step scalar descent inequality
`F (k + 1) ≤ F k - c * α k * g k + e k`. -/
theorem telescoping_descent_sum {F α g e : ℕ → ℝ} {c : ℝ}
    (hstep : ∀ k, F (k + 1) ≤ F k - c * α k * g k + e k) (T : ℕ) :
    c * (∑ k ∈ Finset.range T, α k * g k) ≤
      F 0 - F T + ∑ k ∈ Finset.range T, e k := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    have hs := hstep T
    linarith

/-- Weighted-average stationarity bound obtained by telescoping a one-step scalar descent
inequality over `T > 0` steps with positive weights `α k` and lower bound `F_star ≤ F T`. -/
theorem telescoping_descent_weighted_rate {F α g e : ℕ → ℝ} {c F_star : ℝ} {T : ℕ}
    (hc : 0 < c) (hα : ∀ k, 0 < α k) (hlower : F_star ≤ F T)
    (hstep : ∀ k, F (k + 1) ≤ F k - c * α k * g k + e k) (hT : 0 < T) :
    (∑ k ∈ Finset.range T, α k * g k) / (∑ k ∈ Finset.range T, α k) ≤
      (F 0 - F_star + ∑ k ∈ Finset.range T, e k) / (c * ∑ k ∈ Finset.range T, α k) := by
  have hsumα : 0 < ∑ k ∈ Finset.range T, α k :=
    Finset.sum_pos (fun k _ => hα k) (Finset.nonempty_range_iff.mpr hT.ne')
  have htel := telescoping_descent_sum hstep T
  rw [div_le_div_iff₀ hsumα (mul_pos hc hsumα)]
  have hm := mul_le_mul_of_nonneg_right (show c * (∑ k ∈ Finset.range T, α k * g k) ≤
      F 0 - F_star + ∑ k ∈ Finset.range T, e k by linarith) hsumα.le
  nlinarith

/-- Minimum-iterate stationarity bound obtained from a telescoped scalar descent inequality. -/
theorem telescoping_descent_min_rate {F α g e : ℕ → ℝ} {c F_star : ℝ} {T : ℕ}
    (hc : 0 < c) (hα : ∀ k, 0 < α k) (hlower : F_star ≤ F T)
    (hstep : ∀ k, F (k + 1) ≤ F k - c * α k * g k + e k) (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') g ≤
      (F 0 - F_star + ∑ k ∈ Finset.range T, e k) / (c * ∑ k ∈ Finset.range T, α k) := by
  have hsumα : 0 < ∑ k ∈ Finset.range T, α k :=
    Finset.sum_pos (fun k _ => hα k) (Finset.nonempty_range_iff.mpr hT.ne')
  have hmin : (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') g *
      (∑ k ∈ Finset.range T, α k) ≤ ∑ k ∈ Finset.range T, α k * g k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le g hk) (hα k).le
  have hdiv : (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') g ≤
      (∑ k ∈ Finset.range T, α k * g k) / (∑ k ∈ Finset.range T, α k) :=
    (le_div_iff₀ hsumα).mpr hmin
  exact hdiv.trans (telescoping_descent_weighted_rate hc hα hlower hstep hT)

/-- Constant-step specialization of `telescoping_descent_weighted_rate` for a one-step bound
with linear bias `b₁ * η` and quadratic variance `b₂ * η²`. -/
theorem telescoping_descent_const_step_rate {F g : ℕ → ℝ} {c η b₁ b₂ F_star : ℝ} {T : ℕ}
    (hc : 0 < c) (hη : 0 < η) (hlower : F_star ≤ F T)
    (hstep : ∀ k, F (k + 1) ≤ F k - c * η * g k + (b₁ * η + b₂ * η ^ 2))
    (hT : 0 < T) :
    (∑ k ∈ Finset.range T, g k) / T ≤
      (F 0 - F_star) / (c * η * T) + b₁ / c + b₂ * η / c := by
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have htel := telescoping_descent_sum (α := constStep η)
    (e := fun _ => b₁ * η + b₂ * η ^ 2) hstep T
  simp only [constStep, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at htel
  apply (div_le_iff₀ hTp).mpr
  apply (mul_le_mul_iff_right₀ (mul_pos hc hη)).mp
  have hrhs : (c * η) * (((F 0 - F_star) / (c * η * T) + b₁ / c + b₂ * η / c) * T) =
      (F 0 - F_star) + T * (b₁ * η + b₂ * η ^ 2) := by
    field_simp
    ring
  rw [hrhs]
  nlinarith

/-- Composing a descent inequality `F (k + 1) ≤ F k - c₁ * g k + c₂ * u k + b₁` with a
contracting auxiliary error `u (k + 1) ≤ (1 - q) * u k + b₂` yields a one-step descent
inequality for the coupled Lyapunov potential `V k = F k + (c₂ / q) * u k`. -/
theorem coupled_lyapunov_contraction {F u g : ℕ → ℝ} {c₁ c₂ q b₁ b₂ : ℝ}
    (hq : 0 < q) (hc₂ : 0 ≤ c₂)
    (hF : ∀ k, F (k + 1) ≤ F k - c₁ * g k + c₂ * u k + b₁)
    (hu : ∀ k, u (k + 1) ≤ (1 - q) * u k + b₂) (k : ℕ) :
    F (k + 1) + (c₂ / q) * u (k + 1) ≤
      (F k + (c₂ / q) * u k) - c₁ * g k + (b₁ + (c₂ / q) * b₂) := by
  have hm := mul_le_mul_of_nonneg_left (hu k) (div_nonneg hc₂ hq.le)
  have hqeq : (c₂ / q) * ((1 - q) * u k + b₂) =
      (c₂ / q) * u k - c₂ * u k + (c₂ / q) * b₂ := by
    field_simp
  rw [hqeq] at hm
  linarith [hF k]

end DescentComposition

end OptLean4
