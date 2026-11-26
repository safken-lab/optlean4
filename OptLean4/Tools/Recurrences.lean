module

public import OptLean4.Basic
import Mathlib.Tactic

/-! # Scalar recurrences and weighted bounds -/

@[expose] public section
namespace OptLean4

/-- A nonnegative forcing term gives the usual geometric noise-floor bound. -/
theorem geom_series_bound {a : ℕ → ℝ} {b c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hb : 0 ≤ b) (hstep : ∀ k, a (k + 1) ≤ (1 - c) * a k + b) (k : ℕ) :
    a k ≤ (1 - c) ^ k * a 0 + b / c := by
  apply affine_recurrence_noise_bound (u := a) (sub_nonneg.mpr hc1) (div_nonneg hb hc.le)
  intro n
  rw [show (1 - (1 - c)) * (b / c) = b by field_simp; ring]
  exact hstep n

/-- An explicit constant for the inverse-time recurrence bound. -/
noncomputable def diminishingRateConstant (a₀ μ β γ C : ℝ) : ℝ :=
  max (γ * a₀) (β ^ 2 * C / (μ * β - 1))

/-- Chung's inverse-time bound, with the explicit maximum of the initial and noise constants. -/
theorem diminishing_step_rate {a : ℕ → ℝ} {μ β γ C : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hμβ : 1 < μ * β) (hγ : 0 < γ)
    (hsmall : β / γ ≤ 1 / μ) (hC : 0 ≤ C) (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, a (k + 1) ≤ (1 - μ * (β / (k + γ))) * a k +
      C * (β / (k + γ)) ^ 2) (k : ℕ) :
    a k ≤ diminishingRateConstant (a 0) μ β γ C / (k + γ) := by
  let M := diminishingRateConstant (a 0) μ β γ C
  have hM0 : γ * a 0 ≤ M := le_max_left _ _
  have hM1 : β ^ 2 * C / (μ * β - 1) ≤ M := le_max_right _ _
  have hM : β ^ 2 * C ≤ (μ * β - 1) * M := by
    have hh := (div_le_iff₀ (sub_pos.mpr hμβ)).mp hM1
    nlinarith
  have hβ2 : 0 ≤ β ^ 2 := (sq_pos_of_pos hβ).le
  have hMn : 0 ≤ M :=
    (div_nonneg (mul_nonneg hβ2 hC) (sub_pos.mpr hμβ).le).trans hM1
  have hγμ : μ * β ≤ γ := by
    have hh := (div_le_div_iff₀ hγ hμ).mp hsmall
    nlinarith
  change a k ≤ M / (k + γ)
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    have _hinit := ha 0
    exact (le_div_iff₀ hγ).mpr (by nlinarith)
  | succ k ih =>
    have ht : 0 < (k : ℝ) + γ := by positivity
    have ht1 : 0 < (k : ℝ) + γ + 1 := by positivity
    have hcoef : 0 ≤ 1 - μ * (β / (k + γ)) := by
      rw [sub_nonneg, ← mul_div_assoc, div_le_one ht]
      exact hγμ.trans (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    have hm := mul_le_mul_of_nonneg_left ih hcoef
    have hs := hstep k
    have hcompare : (1 - μ * (β / (k + γ))) * (M / (k + γ)) +
        C * (β / (k + γ)) ^ 2 ≤ M / (k + γ + 1) := by
      have hn := mul_le_mul_of_nonneg_right hM ht1.le
      field_simp
      nlinarith
    simp only [Nat.cast_add, Nat.cast_one]
    have heq : (k : ℝ) + 1 + γ = k + γ + 1 := by ring
    rw [heq]
    linarith

/-- A positive weighted sum bounds the minimum over a nonempty finite horizon. -/
theorem telescoping_weighted_avg {α δ : ℕ → ℝ} {Δ₀ C : ℝ} {T : ℕ}
    (hT : 0 < T) (hα : ∀ k, 0 < α k)
    (hsum : (∑ k ∈ Finset.range T, α k * δ k) ≤
      Δ₀ + C * ∑ k ∈ Finset.range T, (α k) ^ 2) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') δ ≤
      (Δ₀ + C * ∑ k ∈ Finset.range T, (α k) ^ 2) / (∑ k ∈ Finset.range T, α k) := by
  have hp : 0 < ∑ k ∈ Finset.range T, α k :=
    Finset.sum_pos (fun k _ => hα k) (Finset.nonempty_range_iff.mpr hT.ne')
  apply (le_div_iff₀ hp).mpr
  calc
    _ = ∑ k ∈ Finset.range T,
        α k * (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') δ := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ ∑ k ∈ Finset.range T, α k * δ k :=
      Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ hk) (hα k).le
    _ ≤ _ := hsum

end OptLean4
