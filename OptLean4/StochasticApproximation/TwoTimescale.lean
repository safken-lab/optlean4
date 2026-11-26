module

public import OptLean4.StochasticApproximation.RobbinsSiegmund
import Mathlib.Tactic

/-! # Two-timescale stochastic approximation

This module formalizes coupled two-timescale stochastic approximation recursions
on real Hilbert spaces `E` (slow iterate `X`) and `F` (fast iterate `Y`):

`X (n + 1) = X n - a n • (h (X n) (Y n) + ξ n)`
`Y (n + 1) = Y n - b n • (g (X n) (Y n) + ζ n)`

It provides the filtered process interface `TwoTimescaleSA`, the coupled Lyapunov
recurrence `two_timescale_lyapunov_step` under timescale separation `a n ≤ r * b n`,
and the coupled convergence theorem `two_timescale_coupled_convergence` proving
`u n → 0` and `v n → 0` via `robbins_siegmund_deterministic` and
`tendsto_zero_of_weighted_summable`.
-/

@[expose] public section

namespace OptLean4

open MeasureTheory Filter
open scoped Topology

variable {E F Ω : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- A coupled two-timescale stochastic approximation process with actual slow/fast updates,
adaptedness, finite second moments, conditional mean-zero noise, and bounded noise variances. -/
structure TwoTimescaleSA (h : E → F → E) (g : E → F → F) (a b : ℕ → ℝ)
    (σ_ξ σ_ζ : ℝ) where
  /-- Filtration carrying the history before step `n`. -/
  filtration : Filtration ℕ (inferInstance : MeasurableSpace Ω)
  /-- Slow iterates `X_n`. -/
  X : ℕ → Ω → E
  /-- Fast iterates `Y_n`. -/
  Y : ℕ → Ω → F
  /-- Slow-timescale martingale-difference noise `ξ_n`. -/
  ξ : ℕ → Ω → E
  /-- Fast-timescale martingale-difference noise `ζ_n`. -/
  ζ : ℕ → Ω → F
  /-- Actual slow update `X_{n+1} = X_n - a_n • (h(X_n, Y_n) + ξ_n)`. -/
  X_step : ∀ n ω, X (n + 1) ω = X n ω - a n • (h (X n ω) (Y n ω) + ξ n ω)
  /-- Actual fast update `Y_{n+1} = Y_n - b_n • (g(X_n, Y_n) + ζ_n)`. -/
  Y_step : ∀ n ω, Y (n + 1) ω = Y n ω - b n • (g (X n ω) (Y n ω) + ζ n ω)
  /-- Adaptedness of the slow iterates. -/
  X_adapted : ∀ n, AEStronglyMeasurable[filtration n] (X n) volume
  /-- Adaptedness of the fast iterates. -/
  Y_adapted : ∀ n, AEStronglyMeasurable[filtration n] (Y n) volume
  /-- Bochner integrability of slow noise. -/
  ξ_int : ∀ n, Integrable (ξ n)
  /-- Bochner integrability of fast noise. -/
  ζ_int : ∀ n, Integrable (ζ n)
  /-- Conditional mean-zero slow noise. -/
  ξ_mean : ∀ n, volume[ξ n | filtration n] =ᵐ[volume] 0
  /-- Conditional mean-zero fast noise. -/
  ζ_mean : ∀ n, volume[ζ n | filtration n] =ᵐ[volume] 0
  /-- Bounded second moment of slow noise. -/
  ξ_var : ∀ n, Integrable (fun ω => ‖ξ n ω‖ ^ 2) ∧ (∫ ω, ‖ξ n ω‖ ^ 2) ≤ σ_ξ ^ 2
  /-- Bounded second moment of fast noise. -/
  ζ_var : ∀ n, Integrable (fun ω => ‖ζ n ω‖ ^ 2) ∧ (∫ ω, ‖ζ n ω‖ ^ 2) ≤ σ_ζ ^ 2

/-- Coupled Lyapunov step for two-timescale SA:
combining slow error `u n` and fast tracking error `v n` into `V n = u n + w * v n`
yields a Robbins–Siegmund supermartingale recurrence under explicit timescale-separation
conditions `w * C_yx * a n ≤ (μ_x / 2) * a n` and `C_xy * a n ≤ w * (μ_y / 2) * b n`. -/
theorem two_timescale_lyapunov_step {u v a b : ℕ → ℝ}
    {μ_x μ_y C_xy C_yx C_x C_y σ_x σ_y w : ℝ}
    (hw : 0 < w) (hCx : 0 ≤ C_x) (hCy : 0 ≤ C_y)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (hrec_u : ∀ n, u (n + 1) ≤ (1 - μ_x * a n + C_x * (a n) ^ 2) * u n +
      C_xy * a n * v n + σ_x ^ 2 * (a n) ^ 2)
    (hrec_v : ∀ n, v (n + 1) ≤ (1 - μ_y * b n + C_y * (b n) ^ 2) * v n +
      C_yx * a n * u n + σ_y ^ 2 * (b n) ^ 2)
    (hsep1 : ∀ n, w * C_yx * a n ≤ (μ_x / 2) * a n)
    (hsep2 : ∀ n, C_xy * a n ≤ w * (μ_y / 2) * b n) (n : ℕ) :
    u (n + 1) + w * v (n + 1) ≤
      (1 + (C_x * (a n) ^ 2 + C_y * (b n) ^ 2)) * (u n + w * v n) +
        (σ_x ^ 2 * (a n) ^ 2 + w * σ_y ^ 2 * (b n) ^ 2) -
        ((μ_x / 2) * a n * u n + w * (μ_y / 2) * b n * v n) := by
  have hu1 := hrec_u n
  have hv1 := mul_le_mul_of_nonneg_left (hrec_v n) hw.le
  have hs1 := mul_le_mul_of_nonneg_right (hsep1 n) (hu n)
  have hs2 := mul_le_mul_of_nonneg_right (hsep2 n) (hv n)
  have hcross1 : 0 ≤ C_x * (a n) ^ 2 * (w * v n) :=
    mul_nonneg (mul_nonneg hCx (sq_nonneg _)) (mul_nonneg hw.le (hv n))
  have hcross2 : 0 ≤ C_y * (b n) ^ 2 * u n :=
    mul_nonneg (mul_nonneg hCy (sq_nonneg _)) (hu n)
  nlinarith

/-- Coupled convergence theorem for two-timescale SA:
under nonsummable slow steps `a`, square-summable `a` and `b`, and timescale separation
`a n ≤ r * b n` with `w * C_yx ≤ μ_x / 2` and `C_xy * r ≤ w * (μ_y / 2)`,
both `u n → 0` and `v n → 0`. -/
theorem two_timescale_coupled_convergence {u v a b : ℕ → ℝ}
    {μ_x μ_y C_xy C_yx C_x C_y σ_x σ_y w r : ℝ}
    (hμx : 0 < μ_x) (hμy : 0 < μ_y) (hw : 0 < w) (hr : 0 < r)
    (hCx : 0 ≤ C_x) (hCy : 0 ≤ C_y)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (ha_div : ¬ Summable a)
    (ha_sq : Summable (fun n => (a n) ^ 2))
    (hb_sq : Summable (fun n => (b n) ^ 2))
    (hscale : ∀ n, a n ≤ r * b n)
    (hsep1 : w * C_yx ≤ μ_x / 2)
    (hsep2 : C_xy * r ≤ w * (μ_y / 2))
    (hrec_u : ∀ n, u (n + 1) ≤ (1 - μ_x * a n + C_x * (a n) ^ 2) * u n +
      C_xy * a n * v n + σ_x ^ 2 * (a n) ^ 2)
    (hrec_v : ∀ n, v (n + 1) ≤ (1 - μ_y * b n + C_y * (b n) ^ 2) * v n +
      C_yx * a n * u n + σ_y ^ 2 * (b n) ^ 2) :
    Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  let V : ℕ → ℝ := fun n => u n + w * v n
  let β : ℕ → ℝ := fun n => C_x * (a n) ^ 2 + C_y * (b n) ^ 2
  let ξ : ℕ → ℝ := fun n => σ_x ^ 2 * (a n) ^ 2 + w * σ_y ^ 2 * (b n) ^ 2
  let ζ : ℕ → ℝ := fun n => (μ_x / 2) * a n * u n + w * (μ_y / 2) * b n * v n
  have hV_nn (n : ℕ) : 0 ≤ V n := add_nonneg (hu n) (mul_nonneg hw.le (hv n))
  have hβ_nn (n : ℕ) : 0 ≤ β n :=
    add_nonneg (mul_nonneg hCx (sq_nonneg _)) (mul_nonneg hCy (sq_nonneg _))
  have hξ_nn (n : ℕ) : 0 ≤ ξ n :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hw.le (sq_nonneg _)) (sq_nonneg _))
  have hζ_nn (n : ℕ) : 0 ≤ ζ n :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) (ha n)) (hu n))
      (mul_nonneg (mul_nonneg (mul_nonneg hw.le (by positivity)) (hb n)) (hv n))
  have hβ_sum : Summable β := (ha_sq.mul_left C_x).add (hb_sq.mul_left C_y)
  have hξ_sum : Summable ξ := (ha_sq.mul_left (σ_x ^ 2)).add (hb_sq.mul_left (w * σ_y ^ 2))
  have hstep (n : ℕ) : V (n + 1) ≤ (1 + β n) * V n + ξ n - ζ n := by
    apply two_timescale_lyapunov_step hw hCx hCy hu hv hrec_u hrec_v
    · intro k; exact mul_le_mul_of_nonneg_right hsep1 (ha k)
    · intro k
      by_cases hC : 0 ≤ C_xy
      · have hm := mul_le_mul_of_nonneg_left (hscale k) hC
        have h2 := mul_le_mul_of_nonneg_right hsep2 (hb k)
        linarith
      · push Not at hC
        have h1 : C_xy * a k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC.le (ha k)
        have h2 : 0 ≤ w * (μ_y / 2) * b k := by positivity [hb k]
        linarith
  obtain ⟨⟨L, hV_lim⟩, hζ_sum⟩ :=
    robbins_siegmund_deterministic hV_nn hβ_nn hξ_nn hζ_nn hstep hβ_sum hξ_sum
  let c : ℝ := min (μ_x / 2) (μ_y / (2 * r))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hweighted_le (n : ℕ) : c * (a n * V n) ≤ ζ n := by
    have h1 : c ≤ μ_x / 2 := min_le_left _ _
    have h2 : c ≤ μ_y / (2 * r) := min_le_right _ _
    have hu_term : c * (a n * u n) ≤ (μ_x / 2) * a n * u n := by
      have hm := mul_le_mul_of_nonneg_right h1 (mul_nonneg (ha n) (hu n))
      linarith
    have hv_term : c * (a n * (w * v n)) ≤ w * (μ_y / 2) * b n * v n := by
      have hcr : c * r ≤ μ_y / 2 := by
        have hm := mul_le_mul_of_nonneg_right h2 hr.le
        have hcancel : μ_y / (2 * r) * r = μ_y / 2 := by field_simp
        linarith
      have hca : c * a n ≤ (μ_y / 2) * b n := by
        have hm1 := mul_le_mul_of_nonneg_left (hscale n) hc.le
        have hm2 := mul_le_mul_of_nonneg_right hcr (hb n)
        linarith
      have hm := mul_le_mul_of_nonneg_right hca (mul_nonneg hw.le (hv n))
      linarith
    dsimp [V, ζ]
    linarith
  have haV_sum : Summable (fun n => a n * V n) := by
    have hcsum : Summable (fun n => c * (a n * V n)) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg hc.le (mul_nonneg (ha n) (hV_nn n)))
        hweighted_le hζ_sum
    exact (summable_mul_left_iff hc.ne').mp hcsum
  have hV_zero : Tendsto V atTop (𝓝 0) :=
    tendsto_zero_of_weighted_summable ha hV_nn ha_div hV_lim haV_sum
  have hu_zero : Tendsto u atTop (𝓝 0) :=
    squeeze_zero hu (fun n => by dsimp [V]; linarith [mul_nonneg hw.le (hv n)]) hV_zero
  have hv_zero : Tendsto v atTop (𝓝 0) := by
    have hwv : Tendsto (fun n => w * v n) atTop (𝓝 0) :=
      squeeze_zero (fun n => mul_nonneg hw.le (hv n))
        (fun n => by dsimp [V]; linarith [hu n]) hV_zero
    simpa [← mul_assoc, inv_mul_cancel₀ hw.ne'] using hwv.const_mul w⁻¹
  exact ⟨hu_zero, hv_zero⟩

end OptLean4
