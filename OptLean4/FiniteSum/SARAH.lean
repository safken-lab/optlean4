module

public import OptLean4.FiniteSum.Basic
public import OptLean4.Stochastic.SGD
import Mathlib.Tactic

/-! # SARAH / SPIDER recursive variance reduction for nonconvex finite-sum optimization

This module formalizes the SARAH recursive gradient estimator
`v_k = ∇f_{i_k}(x_k) - ∇f_{i_k}(x_{k-1}) + v_{k-1}` (initialized at `v_0 = ∇F(x_0)`):

1. Exact conditional mean (`sarah_conditional_mean`) and exact orthogonal variance
   decomposition (`sarah_variance_identity`, `sarah_variance_recursion`).
2. One-step smooth descent with gradient-estimator error (`sarah_smooth_descent_step`).
3. Certified `SARAHEpoch` process with actual recursive updates and a fresh uniform-index
   transition law, proving the nonconvex epoch stationarity bound
   `sarah_nonconvex_epoch_rate`:
   `(1 / m) ∑_{k < m} E[‖∇F(x_k)‖²] ≤ 2 (F(x_0) - f_star) / (η * m)`
   under `L * η + m * L² * η² ≤ 1`.
-/

@[expose] public section

namespace OptLean4

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}

/-- The SARAH recursive gradient estimator for component index `j`. -/
def sarahGrad (g : Fin n → E → E) (x x_prev v_prev : E) (j : Fin n) : E :=
  g j x - g j x_prev + v_prev

/-- Uniformly averaging the SARAH estimator over `j : Fin n` gives
`∇F(x) - ∇F(x_prev) + v_prev`. -/
theorem sarah_conditional_mean (P : FiniteSumProblem (E := E) n) (x x_prev v_prev : E) :
    finiteMean (sarahGrad P.gradient x x_prev v_prev) =
      P.gradF x - P.gradF x_prev + v_prev := by
  unfold sarahGrad
  rw [finiteMean_add, finiteMean_sub, finiteMean_const P.positive]
  rfl

/-- Exact orthogonal decomposition of the SARAH estimator's mean squared error. -/
theorem sarah_variance_identity (P : FiniteSumProblem (E := E) n) (x x_prev v_prev : E) :
    finiteMean (fun j => ‖sarahGrad P.gradient x x_prev v_prev j - P.gradF x‖ ^ 2) =
      ‖v_prev - P.gradF x_prev‖ ^ 2 +
        finiteMean (fun j =>
          ‖(P.gradient j x - P.gradient j x_prev) - (P.gradF x - P.gradF x_prev)‖ ^ 2) := by
  let e := v_prev - P.gradF x_prev
  let Δ : Fin n → E := fun j =>
    (P.gradient j x - P.gradient j x_prev) - (P.gradF x - P.gradF x_prev)
  have hΔmean : finiteMean Δ = 0 := by
    dsimp [Δ]
    rw [finiteMean_sub, finiteMean_sub, finiteMean_const P.positive]
    change (P.gradF x - P.gradF x_prev) - (P.gradF x - P.gradF x_prev) = 0
    abel
  have hsplit (j : Fin n) :
      sarahGrad P.gradient x x_prev v_prev j - P.gradF x = e + Δ j := by
    dsimp [sarahGrad, e, Δ]
    abel
  simp_rw [hsplit, norm_add_sq_real]
  rw [finiteMean_add, finiteMean_add, finiteMean_const P.positive, finiteMean_mul]
  have hcross : finiteMean (fun j => inner ℝ e (Δ j)) = 0 := by
    simp_rw [real_inner_comm (Δ _) e]
    rw [finiteMean_inner, hΔmean, inner_zero_left]
  rw [hcross, mul_zero, add_zero]

/-- Smoothness of component gradients bounds the SARAH variance increase by
`L² * ‖x - x_prev‖²`. -/
theorem sarah_variance_recursion (P : FiniteSumProblem (E := E) n) {L : ℝ}
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (x x_prev v_prev : E) :
    finiteMean (fun j => ‖sarahGrad P.gradient x x_prev v_prev j - P.gradF x‖ ^ 2) ≤
      ‖v_prev - P.gradF x_prev‖ ^ 2 + L ^ 2 * ‖x - x_prev‖ ^ 2 := by
  have hm := P.positive
  have hL : 0 ≤ L := (hcomp ⟨0, hm⟩).1
  rw [sarah_variance_identity]
  have hcent := finiteMean_centered_sq_le hm (fun j => P.gradient j x - P.gradient j x_prev)
  have hmean_eq : finiteMean (fun j => P.gradient j x - P.gradient j x_prev) =
      P.gradF x - P.gradF x_prev := by
    rw [finiteMean_sub]; rfl
  rw [hmean_eq] at hcent
  have hlip : finiteMean (fun j => ‖P.gradient j x - P.gradient j x_prev‖ ^ 2) ≤
      L ^ 2 * ‖x - x_prev‖ ^ 2 := by
    calc
      _ ≤ finiteMean (fun _ : Fin n => L ^ 2 * ‖x - x_prev‖ ^ 2) := finiteMean_mono fun j => by
        have hl := (hcomp j).2.2 x x_prev
        have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr hl
        simpa only [mul_pow] using hs
      _ = L ^ 2 * ‖x - x_prev‖ ^ 2 := finiteMean_const hm _
  linarith

/-- One smooth step `x - η • v` satisfies the exact gradient-error descent inequality. -/
theorem sarah_smooth_descent_step {f : E → ℝ} {g : E → E} {L η : ℝ}
    (h : HasLipschitzGradient f g L) (x v : E) :
    f (x - η • v) ≤ f x - (η / 2) * ‖g x‖ ^ 2 - (η / 2) * (1 - L * η) * ‖v‖ ^ 2 +
      (η / 2) * ‖v - g x‖ ^ 2 := by
  have hd := direction_step_upper_bound h x v η
  have hpol : inner ℝ (g x) v = (‖g x‖ ^ 2 + ‖v‖ ^ 2 - ‖v - g x‖ ^ 2) / 2 := by
    have hns := norm_sub_sq_real v (g x)
    rw [real_inner_comm (g x) v] at hns
    linarith
  rw [hpol] at hd
  nlinarith

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- A SARAH inner epoch starting from an exact full-gradient snapshot `v_0 = ∇F(x_0)`,
with actual recursive iterate/direction updates and a fresh uniform-index transition law. -/
structure SARAHEpoch (P : FiniteSumProblem (E := E) n) (η : ℝ) where
  /-- Deterministic starting point of the epoch. -/
  initial : E
  /-- Random iterates `X_k`. -/
  X : ℕ → Ω → E
  /-- Random SARAH gradient estimators `V_k`. -/
  V : ℕ → Ω → E
  /-- Sampled component indices `idx_k`. -/
  idx : ℕ → Ω → Fin n
  /-- Epoch starts at `initial`. -/
  X_zero : ∀ ω, X 0 ω = initial
  /-- Epoch initializes the estimator with the exact full gradient `∇F(initial)`. -/
  V_zero : ∀ ω, V 0 ω = P.gradF initial
  /-- Actual iterate update `X_{k+1} = X_k - η • V_k`. -/
  X_step : ∀ k ω, X (k + 1) ω = X k ω - η • V k ω
  /-- Actual recursive SARAH estimator update. -/
  V_step : ∀ k ω, V (k + 1) ω = sarahGrad P.gradient (X (k + 1) ω) (X k ω) (V k ω) (idx k ω)
  /-- Fresh uniform index sampling for arbitrary integrable test functions of `(X_{k+1}, V_{k+1})`. -/
  transition : ∀ k (φ : E → E → ℝ),
    Integrable (fun ω => φ (X (k + 1) ω) (V (k + 1) ω)) →
    Integrable (fun ω => finiteMean (fun j =>
      φ (X (k + 1) ω) (sarahGrad P.gradient (X (k + 1) ω) (X k ω) (V k ω) j))) →
    (∫ ω, φ (X (k + 1) ω) (V (k + 1) ω)) =
      ∫ ω, finiteMean (fun j =>
        φ (X (k + 1) ω) (sarahGrad P.gradient (X (k + 1) ω) (X k ω) (V k ω) j))

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Expected SARAH variance accumulation over `k` steps of an epoch. -/
theorem sarah_expected_variance_bound (P : FiniteSumProblem (E := E) n) {L η : ℝ}
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (Q : SARAHEpoch (Ω := Ω) P η)
    (herr : ∀ k, Integrable (fun ω => ‖Q.V k ω - P.gradF (Q.X k ω)‖ ^ 2))
    (hV : ∀ k, Integrable (fun ω => ‖Q.V k ω‖ ^ 2))
    (htrial : ∀ k, Integrable (fun ω => finiteMean (fun j =>
      ‖sarahGrad P.gradient (Q.X (k + 1) ω) (Q.X k ω) (Q.V k ω) j -
        P.gradF (Q.X (k + 1) ω)‖ ^ 2)))
    (k : ℕ) :
    (∫ ω, ‖Q.V k ω - P.gradF (Q.X k ω)‖ ^ 2) ≤
      L ^ 2 * η ^ 2 * ∑ j ∈ Finset.range k, ∫ ω, ‖Q.V j ω‖ ^ 2 := by
  induction k with
  | zero =>
    simp [Q.X_zero, Q.V_zero]
  | succ k ih =>
    have hstep : (∫ ω, ‖Q.V (k + 1) ω - P.gradF (Q.X (k + 1) ω)‖ ^ 2) ≤
        (∫ ω, ‖Q.V k ω - P.gradF (Q.X k ω)‖ ^ 2) + L ^ 2 * η ^ 2 * (∫ ω, ‖Q.V k ω‖ ^ 2) := by
      rw [Q.transition k (fun x v => ‖v - P.gradF x‖ ^ 2) (herr (k + 1)) (htrial k)]
      have hi := integral_mono (htrial k) ((herr k).add ((hV k).const_mul (L ^ 2 * η ^ 2)))
        (fun ω => by
          have hr := sarah_variance_recursion P hcomp (Q.X (k + 1) ω) (Q.X k ω) (Q.V k ω)
          have hdx : ‖Q.X (k + 1) ω - Q.X k ω‖ ^ 2 = η ^ 2 * ‖Q.V k ω‖ ^ 2 := by
            rw [Q.X_step k ω, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
              mul_pow, sq_abs]
          rw [hdx] at hr
          simp only [Pi.add_apply]
          linarith)
      simp only [Pi.add_apply] at hi
      rw [integral_add (herr k) ((hV k).const_mul _), integral_const_mul] at hi
      exact hi
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- Nonconvex finite-sum stationarity rate for a SARAH epoch of length `m > 0`:
under `0 < η` and `L * η + m * L² * η² ≤ 1`,
`(1 / m) ∑_{k < m} E[‖∇F(X_k)‖²] ≤ 2 * (F(X_0) - f_star) / (η * m)`. -/
theorem sarah_nonconvex_epoch_rate (P : FiniteSumProblem (E := E) n) {L η f_star : ℝ}
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hη : 0 < η) {m : ℕ} (hm : 0 < m)
    (hsmall : L * η + (m : ℝ) * L ^ 2 * η ^ 2 ≤ 1)
    (hlower : ∀ x, f_star ≤ P.F x)
    (Q : SARAHEpoch (Ω := Ω) P η)
    (hobj : ∀ k, Integrable (fun ω => P.F (Q.X k ω)))
    (hgrad : ∀ k, Integrable (fun ω => ‖P.gradF (Q.X k ω)‖ ^ 2))
    (hV : ∀ k, Integrable (fun ω => ‖Q.V k ω‖ ^ 2))
    (herr : ∀ k, Integrable (fun ω => ‖Q.V k ω - P.gradF (Q.X k ω)‖ ^ 2))
    (htrial : ∀ k, Integrable (fun ω => finiteMean (fun j =>
      ‖sarahGrad P.gradient (Q.X (k + 1) ω) (Q.X k ω) (Q.V k ω) j -
        P.gradF (Q.X (k + 1) ω)‖ ^ 2))) :
    (∑ k ∈ Finset.range m, ∫ ω, ‖P.gradF (Q.X k ω)‖ ^ 2) / m ≤
      2 * (P.F Q.initial - f_star) / (η * m) := by
  have hF := finite_sum_smooth P hcomp
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep (k : ℕ) :
      (∫ ω, P.F (Q.X (k + 1) ω)) ≤
        (∫ ω, P.F (Q.X k ω)) - (η / 2) * (∫ ω, ‖P.gradF (Q.X k ω)‖ ^ 2) -
          (η / 2) * (1 - L * η) * (∫ ω, ‖Q.V k ω‖ ^ 2) +
          (η / 2) * (∫ ω, ‖Q.V k ω - P.gradF (Q.X k ω)‖ ^ 2) := by
    have h1 : Integrable (fun ω => P.F (Q.X k ω) - (η / 2) * ‖P.gradF (Q.X k ω)‖ ^ 2) :=
      (hobj k).sub ((hgrad k).const_mul _)
    have h2 : Integrable (fun ω =>
        (P.F (Q.X k ω) - (η / 2) * ‖P.gradF (Q.X k ω)‖ ^ 2) -
          (η / 2) * (1 - L * η) * ‖Q.V k ω‖ ^ 2) :=
      h1.sub ((hV k).const_mul _)
    have h3 : Integrable (fun ω => (η / 2) * ‖Q.V k ω - P.gradF (Q.X k ω)‖ ^ 2) :=
      (herr k).const_mul _
    have hi := integral_mono (hobj (k + 1)) (h2.add h3) (fun ω => by
      simp only [Pi.add_apply, Q.X_step k ω]
      exact sarah_smooth_descent_step hF (Q.X k ω) (Q.V k ω))
    simp only [Pi.add_apply] at hi
    rw [integral_add h2 h3, integral_sub h1 ((hV k).const_mul _),
      integral_sub (hobj k) ((hgrad k).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hi
    exact hi
  have htel (N : ℕ) :
      (η / 2) * (∑ k ∈ Finset.range N, ∫ ω, ‖P.gradF (Q.X k ω)‖ ^ 2) +
          (η / 2) * (1 - L * η) * (∑ k ∈ Finset.range N, ∫ ω, ‖Q.V k ω‖ ^ 2) ≤
        (∫ ω, P.F (Q.X 0 ω)) - (∫ ω, P.F (Q.X N ω)) +
          (η / 2) * (∑ k ∈ Finset.range N, ∫ ω, ‖Q.V k ω - P.gradF (Q.X k ω)‖ ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hstep N]
  have herr_sum :
      (∑ k ∈ Finset.range m, ∫ ω, ‖Q.V k ω - P.gradF (Q.X k ω)‖ ^ 2) ≤
        (m : ℝ) * L ^ 2 * η ^ 2 * (∑ j ∈ Finset.range m, ∫ ω, ‖Q.V j ω‖ ^ 2) := by
    have h1 : (∑ k ∈ Finset.range m, ∫ ω, ‖Q.V k ω - P.gradF (Q.X k ω)‖ ^ 2) ≤
        ∑ k ∈ Finset.range m, (L ^ 2 * η ^ 2 * ∑ j ∈ Finset.range m, ∫ ω, ‖Q.V j ω‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hvb := sarah_expected_variance_bound P hcomp Q herr hV htrial k
      have hsub : Finset.range k ⊆ Finset.range m :=
        Finset.range_mono (Finset.mem_range.mp hk).le
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j => ∫ ω, ‖Q.V j ω‖ ^ 2) hsub
        (fun j _ _ => integral_nonneg fun _ => sq_nonneg _)
      exact hvb.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith
  have hTtel := htel m
  have hinit : (∫ ω, P.F (Q.X 0 ω)) = P.F Q.initial := by simp [Q.X_zero]
  have hlow := integral_mono (integrable_const f_star) (hobj m) (fun ω => hlower (Q.X m ω))
  simp only [integral_const, probReal_univ, one_smul] at hlow
  rw [hinit] at hTtel
  have hVnn : 0 ≤ ∑ j ∈ Finset.range m, ∫ ω, ‖Q.V j ω‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _
  have hdrop : 0 ≤ (η / 2) * (1 - L * η - (m : ℝ) * L ^ 2 * η ^ 2) *
      (∑ j ∈ Finset.range m, ∫ ω, ‖Q.V j ω‖ ^ 2) := by
    have h1 : 0 ≤ 1 - L * η - (m : ℝ) * L ^ 2 * η ^ 2 := by linarith
    positivity
  have herr_mul := mul_le_mul_of_nonneg_left herr_sum (by positivity : 0 ≤ η / 2)
  have hcomb : (η / 2) * (∑ k ∈ Finset.range m, ∫ ω, ‖P.gradF (Q.X k ω)‖ ^ 2) ≤
      P.F Q.initial - f_star := by
    nlinarith
  apply (div_le_iff₀ hmp).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < η / 2)).mp
  have hrhs : (η / 2) * (2 * (P.F Q.initial - f_star) / (η * m) * m) = P.F Q.initial - f_star := by
    field_simp
  rw [hrhs]
  exact hcomb

end OptLean4
