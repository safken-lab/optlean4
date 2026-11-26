module

public import OptLean4.StochasticApproximation.RobbinsSiegmund
import Mathlib.Tactic

/-! # Finite length from a concave Kurdyka–Łojasiewicz desingularizer

The trajectory must stay in the KL neighborhood and value band. Stationary iterates stop;
this is automatic for gradient steps and prevents arbitrary motion on a flat objective.
-/

@[expose] public section
namespace OptLean4
open Filter Set
open scoped Topology

/-- A concave KL desingularizer, differentiable with positive derivative away from zero. -/
structure KLDesingularizer (φ dφ : ℝ → ℝ) (η : ℝ) : Prop where
  /-- Positive width of the objective-value band. -/
  positive : 0 < η
  /-- Normalization at the critical value. -/
  zero : φ 0 = 0
  /-- Continuity includes the zero endpoint. -/
  continuous : ContinuousOn φ (Ico 0 η)
  /-- Monotonicity on the value band. -/
  monotone : MonotoneOn φ (Ico 0 η)
  /-- Concavity needed for the finite-length telescope. -/
  concave : ConcaveOn ℝ (Ico 0 η) φ
  /-- Actual derivative at positive objective gaps. -/
  derivative : ∀ r ∈ Ioo 0 η, HasDerivAt φ (dφ r) r
  /-- Strictly positive derivative at positive objective gaps. -/
  derivative_pos : ∀ r ∈ Ioo 0 η, 0 < dφ r

/-- Concavity bounds a value difference below by the derivative at its upper endpoint. -/
theorem KLDesingularizer.support {φ dφ : ℝ → ℝ} {η r s : ℝ}
    (H : KLDesingularizer φ dφ η) (hr : r ∈ Ioo 0 η)
    (hs : 0 ≤ s) (hsr : s ≤ r) : dφ r * (r - s) ≤ φ r - φ s := by
  rcases eq_or_lt_of_le hsr with he | he
  · subst s; simp
  · have hh := H.concave.le_slope_of_hasDerivAt ⟨hs, he.trans hr.2⟩
      ⟨hr.1.le, hr.2⟩ he (H.derivative r hr)
    rw [slope_def_field] at hh
    exact (le_div_iff₀ (sub_pos.mpr he)).mp hh

/-- Desingularized nonnegative objective gaps have nonnegative values. -/
theorem KLDesingularizer.nonneg {φ dφ : ℝ → ℝ} {η r : ℝ}
    (H : KLDesingularizer φ dφ η) (hr : r ∈ Ico 0 η) : 0 ≤ φ r := by
  simpa only [H.zero] using H.monotone ⟨le_rfl, H.positive⟩ hr hr.1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The smooth KL inequality in a neighborhood of a certified critical point. -/
structure HasKLInequality (f : E → ℝ) (grad : E → E) (xstar : E)
    (U : Set E) (φ dφ : ℝ → ℝ) (η : ℝ) : Prop where
  /-- A genuine neighborhood. -/
  open_set : IsOpen U
  /-- The reference critical point belongs to the neighborhood. -/
  contains : xstar ∈ U
  /-- The vector field is the actual gradient on the neighborhood. -/
  gradient : ∀ x ∈ U, HasGradientAt f (grad x) x
  /-- Criticality of the reference point. -/
  critical : grad xstar = 0
  /-- Concave desingularization data. -/
  desingularizer : KLDesingularizer φ dφ η
  /-- The KL lower bound at positive gaps. -/
  inequality : ∀ x ∈ U, 0 < f x - f xstar → f x - f xstar < η →
    1 ≤ dφ (f x - f xstar) * ‖grad x‖

/-- One descent step consumes enough desingularized objective value to pay for its length. -/
theorem kl_length_step {f : E → ℝ} {grad : E → E} {xstar x y : E}
    {U : Set E} {φ dφ : ℝ → ℝ} {η c : ℝ}
    (H : HasKLInequality f grad xstar U φ dφ η) (hc : 0 < c)
    (hx : x ∈ U) (hgap : f x - f xstar ∈ Ico 0 η)
    (hy : f xstar ≤ f y)
    (hdes : f y ≤ f x - c * ‖grad x‖ * ‖y - x‖)
    (hstop : grad x = 0 → y = x) :
    c * ‖y - x‖ ≤ φ (f x - f xstar) - φ (f y - f xstar) := by
  by_cases hp : 0 < f x - f xstar
  · have hs : f y - f xstar ≤ f x - f xstar := by
      have hn : 0 ≤ c * ‖grad x‖ * ‖y - x‖ := by positivity
      linarith
    have hd := H.desingularizer.support ⟨hp, hgap.2⟩ (sub_nonneg.mpr hy) hs
    have hdp := H.desingularizer.derivative_pos _ ⟨hp, hgap.2⟩
    have hk := mul_le_mul_of_nonneg_left (H.inequality x hx hp hgap.2)
      (show 0 ≤ c * ‖y - x‖ by positivity)
    have hm := mul_le_mul_of_nonneg_left hdes hdp.le
    nlinarith
  · have he : y = x := by
      by_cases hg : grad x = 0
      · exact hstop hg
      · have hgpos : 0 < ‖grad x‖ := norm_pos_iff.mpr hg
        have hcp : 0 < c * ‖grad x‖ := mul_pos hc hgpos
        have hn : ‖y - x‖ = 0 := by
          nlinarith [norm_nonneg (y - x)]
        exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    subst y
    simp

/-- KL descent in the certified neighborhood has finite path length and a convergent iterate
sequence. This theorem does not identify its limit with the reference critical point. -/
theorem kl_finite_length_and_convergence {f : E → ℝ} {grad : E → E} {xstar : E}
    {U : Set E} {φ dφ : ℝ → ℝ} {η c : ℝ}
    (H : HasKLInequality f grad xstar U φ dφ η) (hc : 0 < c) (X : ℕ → E)
    (hU : ∀ n, X n ∈ U) (hgap : ∀ n, f (X n) - f xstar ∈ Ico 0 η)
    (hdes : ∀ n, f (X (n + 1)) ≤ f (X n) - c * ‖grad (X n)‖ * ‖X (n + 1) - X n‖)
    (hstop : ∀ n, grad (X n) = 0 → X (n + 1) = X n) :
    Summable (fun n => ‖X (n + 1) - X n‖) ∧
      (∑' n, ‖X (n + 1) - X n‖) ≤ φ (f (X 0) - f xstar) / c ∧
      ∃ xlimit : E, Tendsto X atTop (𝓝 xlimit) := by
  have hstep (n : ℕ) := kl_length_step H hc (hU n) (hgap n)
    (by linarith [(hgap (n + 1)).1]) (hdes n) (hstop n)
  have ht (N : ℕ) : c * (∑ n ∈ Finset.range N, ‖X (n + 1) - X n‖) ≤
      φ (f (X 0) - f xstar) - φ (f (X N) - f xstar) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep N]
  have hb (N : ℕ) : (∑ n ∈ Finset.range N, ‖X (n + 1) - X n‖) ≤
      φ (f (X 0) - f xstar) / c := by
    apply (le_div_iff₀ hc).mpr
    have hn := H.desingularizer.nonneg (hgap N)
    nlinarith [ht N]
  have hs := summable_of_sum_range_le (fun n => norm_nonneg (X (n + 1) - X n)) hb
  refine ⟨hs, hs.tsum_le_of_sum_range_le hb, ?_⟩
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  simpa only [dist_eq_norm, norm_sub_rev] using hs

/-- Actual fixed-step smooth gradient descent has finite length and converges to a critical
point. Sufficient descent and stopping at stationary iterates are derived, not assumed.
The local KL neighborhood and value-band hypotheses remain explicit. -/
theorem kl_gradient_descent_convergence {f : E → ℝ} {grad : E → E} {xstar : E}
    {U : Set E} {φ dφ : ℝ → ℝ} {η L a : ℝ}
    (H : HasKLInequality f grad xstar U φ dφ η)
    (h : HasLipschitzGradient f grad L) (hL : 0 < L) (ha : 0 < a) (hsmall : a ≤ 1 / L)
    (X : ℕ → E) (hstep : ∀ n, X (n + 1) = X n - a • grad (X n))
    (hU : ∀ n, X n ∈ U) (hgap : ∀ n, f (X n) - f xstar ∈ Ico 0 η) :
    Summable (fun n => ‖X (n + 1) - X n‖) ∧
      (∑' n, ‖X (n + 1) - X n‖) ≤ 2 * φ (f (X 0) - f xstar) ∧
      ∃ xlimit : E, Tendsto X atTop (𝓝 xlimit) ∧ grad xlimit = 0 := by
  have hnorm (n : ℕ) : ‖X (n + 1) - X n‖ = a * ‖grad (X n)‖ := by
    rw [hstep, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hdes (n : ℕ) : f (X (n + 1)) ≤
      f (X n) - (1 / 2 : ℝ) * ‖grad (X n)‖ * ‖X (n + 1) - X n‖ := by
    rw [hnorm, hstep]
    have hh := gd_one_step_descent h hL ha hsmall (X n)
    nlinarith
  have hstop (n : ℕ) (hn : grad (X n) = 0) : X (n + 1) = X n := by
    rw [hstep, hn, smul_zero, sub_zero]
  obtain ⟨hs, hb, xl, hl⟩ := kl_finite_length_and_convergence H
    (by norm_num : (0 : ℝ) < 1 / 2) X hU hgap hdes hstop
  refine ⟨hs, by simpa [div_eq_mul_inv, mul_comm] using hb, xl, hl, ?_⟩
  have hglip : LipschitzWith ⟨L, h.1⟩ grad := lipschitzWith_iff_norm_sub_le.mpr h.2.2
  have hgzero : Tendsto (fun n => ‖grad (X n)‖) atTop (𝓝 0) := by
    have hz := hs.tendsto_atTop_zero.const_mul (1 / a)
    have he (n : ℕ) : (1 / a) * ‖X (n + 1) - X n‖ = ‖grad (X n)‖ := by
      rw [hnorm]
      field_simp
    simpa only [he, mul_zero] using hz
  have hgcont := (hglip.continuous.tendsto xl).comp hl
  exact norm_eq_zero.mp (tendsto_nhds_unique hgcont.norm hgzero)

end OptLean4
