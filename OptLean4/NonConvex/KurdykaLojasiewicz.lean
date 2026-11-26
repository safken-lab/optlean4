module

public import OptLean4.StochasticApproximation.RobbinsSiegmund
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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

section KLExponentHalf

/-- The concave power desingularizer `φ(r) = c * √r` (KL exponent `θ = 1 / 2`) satisfies
all `KLDesingularizer` fields on `[0, η)` for any `c > 0` and `η > 0`. -/
theorem kl_exponent_half_desingularizer {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    KLDesingularizer (fun r => c * Real.sqrt r) (fun r => c / (2 * Real.sqrt r)) η where
  positive := hη
  zero := by simp
  continuous := (continuous_const.mul Real.continuous_sqrt).continuousOn
  monotone := fun _ _ _ _ hle =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hc.le
  concave := by
    refine ⟨convex_Ico 0 η, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hsqrt : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
      have hnn : 0 ≤ a * Real.sqrt x + b * Real.sqrt y :=
        add_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb (Real.sqrt_nonneg _))
      have hsq : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤ a * x + b * y := by
        have h1 : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
            a ^ 2 * x + 2 * a * b * (Real.sqrt x * Real.sqrt y) + b ^ 2 * y := by
          rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hx.1, Real.sq_sqrt hy.1]
          ring
        have h2 : 2 * (Real.sqrt x * Real.sqrt y) ≤ x + y := by
          nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y),
            Real.sq_sqrt hx.1, Real.sq_sqrt hy.1]
        have h3 : a * b * (2 * (Real.sqrt x * Real.sqrt y)) ≤ a * b * (x + y) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hb)
        have h4 : a ^ 2 * x + a * b * (x + y) + b ^ 2 * y = (a + b) * (a * x + b * y) := by ring
        rw [h1]
        nlinarith [hab]
      exact (Real.le_sqrt hnn (add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1))).mpr hsq
    have hm := mul_le_mul_of_nonneg_left hsqrt hc.le
    linarith
  derivative := fun r hr => by
    have hpow := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hr.1.ne')).const_mul c
    have hfun : (fun x : ℝ => c * x ^ (1 / 2 : ℝ)) = fun x : ℝ => c * Real.sqrt x := by
      funext x; rw [Real.sqrt_eq_rpow]
    rw [hfun] at hpow
    convert hpow using 1
    have hinv : r ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt r)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hr.1.le,
        ← Real.sqrt_eq_rpow]
    rw [hinv]
    ring
  derivative_pos := fun r hr => by
    have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
    positivity

/-- The KL inequality with exponent `θ = 1 / 2` (`φ(r) = c * √r`) implies the local
Polyak–Łojasiewicz inequality `(4 / c²) * (f x - f xstar) ≤ ‖grad x‖²` on `U`. -/
theorem kl_half_implies_local_pl {f : E → ℝ} {grad : E → E} {xstar : E}
    {U : Set E} {c η : ℝ} (hc : 0 < c)
    (H : HasKLInequality f grad xstar U (fun r => c * Real.sqrt r)
      (fun r => c / (2 * Real.sqrt r)) η)
    {x : E} (hx : x ∈ U) (hgap : f x - f xstar ∈ Ico 0 η) :
    (4 / c ^ 2) * (f x - f xstar) ≤ ‖grad x‖ ^ 2 := by
  rcases eq_or_lt_of_le hgap.1 with h0 | hpos
  · rw [← h0, mul_zero]; exact sq_nonneg _
  · have hkl := H.inequality x hx hpos hgap.2
    have hs : 0 < Real.sqrt (f x - f xstar) := Real.sqrt_pos.mpr hpos
    have hmul : 2 * Real.sqrt (f x - f xstar) ≤ c * ‖grad x‖ := by
      have h1 := mul_le_mul_of_nonneg_right hkl (show 0 ≤ 2 * Real.sqrt (f x - f xstar) by positivity)
      have h2 : c / (2 * Real.sqrt (f x - f xstar)) * ‖grad x‖ *
          (2 * Real.sqrt (f x - f xstar)) = c * ‖grad x‖ := by field_simp
      linarith
    have hsq := (sq_le_sq₀ (by positivity) (mul_nonneg hc.le (norm_nonneg _))).mpr hmul
    rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le] at hsq
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hc)]
    nlinarith

/-- Under the KL inequality with exponent `θ = 1 / 2` (`φ(r) = c * √r`), fixed-step smooth
gradient descent converges geometrically (linearly) at rate `1 - 2 a / c²`. -/
theorem kl_half_gd_linear_rate {f : E → ℝ} {grad : E → E} {xstar : E}
    {U : Set E} {c η L a : ℝ} (hc : 0 < c)
    (H : HasKLInequality f grad xstar U (fun r => c * Real.sqrt r)
      (fun r => c / (2 * Real.sqrt r)) η)
    (h : HasLipschitzGradient f grad L) (hL : 0 < L) (ha : 0 < a) (hsmall : a ≤ 1 / L)
    (hnonneg : 2 * a / c ^ 2 ≤ 1)
    (X : ℕ → E) (hstep : ∀ n, X (n + 1) = X n - a • grad (X n))
    (hU : ∀ n, X n ∈ U) (hgap : ∀ n, f (X n) - f xstar ∈ Ico 0 η) (k : ℕ) :
    f (X k) - f xstar ≤ (1 - 2 * a / c ^ 2) ^ k * (f (X 0) - f xstar) := by
  have hrec (n : ℕ) :
      f (X (n + 1)) - f xstar ≤ (1 - 2 * a / c ^ 2) * (f (X n) - f xstar) := by
    rw [hstep n]
    have hd := gd_one_step_descent h hL ha hsmall (X n)
    have hpl := kl_half_implies_local_pl hc H (hU n) (hgap n)
    have hm := mul_le_mul_of_nonneg_left hpl (show 0 ≤ a / 2 by positivity)
    have halg : (a / 2) * ((4 / c ^ 2) * (f (X n) - f xstar)) =
        (2 * a / c ^ 2) * (f (X n) - f xstar) := by ring
    rw [halg] at hm
    nlinarith
  have hb := affine_recurrence_bound (u := fun n => f (X n) - f xstar)
    (q := 1 - 2 * a / c ^ 2) (C := 0) (sub_nonneg.mpr hnonneg)
    (fun n => by simpa using hrec n) k
  simpa using hb

end KLExponentHalf

end OptLean4
