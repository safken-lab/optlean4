module

public import OptLean4.Adaptive.AdaGrad
import Mathlib.Tactic

/-! # Projected AMSGrad with decaying momentum

The schedule and projection follow the convex paper variant. Nonnegative
regularization includes both the paper's zero-regularization case and practical
positive regularization. Only step-weighted effective sums are asserted.
-/

@[expose] public section
namespace OptLean4

/-- Parameters for the projected, inverse-square-root, geometrically decaying-momentum AMSGrad variant. -/
structure AMSGradParameters where
  /-- Initial first-moment weight. -/
  beta1 : ℝ
  /-- Second-moment weight. -/
  beta2 : ℝ
  /-- Geometric first-moment decay factor. -/
  decay : ℝ
  /-- Positive step scale. -/
  scale : ℝ
  /-- Nonnegative denominator regularization. -/
  epsilon : ℝ
  /-- Nonnegative first-moment weight. -/
  beta1_nonneg : 0 ≤ beta1
  /-- Nonnegative second-moment weight. -/
  beta2_nonneg : 0 ≤ beta2
  /-- Strict upper bound on the second-moment weight. -/
  beta2_lt_one : beta2 < 1
  /-- The paper's first/second moment compatibility condition. -/
  beta_ratio : beta1 < Real.sqrt beta2
  /-- Nonnegative momentum decay. -/
  decay_nonneg : 0 ≤ decay
  /-- Summable geometric momentum schedule. -/
  decay_lt_one : decay < 1
  /-- Positive step scale. -/
  scale_pos : 0 < scale
  /-- Denominator regularization may be zero. -/
  epsilon_nonneg : 0 ≤ epsilon

/-- The decaying first-moment coefficient at zero-based time `t`. -/
noncomputable def AMSGradParameters.beta (p : AMSGradParameters) (t : ℕ) : ℝ :=
  p.beta1 * p.decay ^ t

/-- The paper's inverse-square-root step schedule at zero-based time `t`. -/
noncomputable def AMSGradParameters.stepSize (p : AMSGradParameters) (t : ℕ) : ℝ :=
  p.scale / Real.sqrt ((t : ℝ) + 1)

/-- The compatibility condition implies the first-moment coefficient is less than one. -/
theorem AMSGradParameters.beta1_lt_one (p : AMSGradParameters) : p.beta1 < 1 := by
  have hs := Real.sq_sqrt p.beta2_nonneg
  have hn := Real.sqrt_nonneg p.beta2
  have hb := p.beta_ratio
  have hb2 := p.beta2_lt_one
  nlinarith

/-- Every scheduled first-moment coefficient is a convex-combination weight. -/
theorem AMSGradParameters.beta_bounds (p : AMSGradParameters) (t : ℕ) :
    0 ≤ p.beta t ∧ p.beta t < 1 := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ p.decay_nonneg p.decay_lt_one.le (n := t)) p.beta1_nonneg
  refine ⟨mul_nonneg p.beta1_nonneg (pow_nonneg p.decay_nonneg t), ?_⟩
  dsimp [beta]
  have hle : p.beta1 * p.decay ^ t ≤ p.beta1 := by simpa only [mul_one] using hh
  exact hle.trans_lt p.beta1_lt_one

/-- All inverse-square-root steps are positive. -/
theorem AMSGradParameters.stepSize_pos (p : AMSGradParameters) (t : ℕ) : 0 < p.stepSize t :=
  div_pos p.scale_pos (Real.sqrt_pos.mpr (by positivity))

/-- First-order characterization of projection in a nonnegative diagonal metric. -/
def IsDiagonalProjection {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin d → ℝ) (u y : EuclideanSpace ℝ (Fin d)) : Prop :=
  y ∈ C ∧ ∀ z ∈ C, 0 ≤ ∑ i, w i * (y i - u i) * (z i - y i)

/-- A diagonal metric projection cannot increase weighted distance to a feasible comparator. -/
theorem diagonal_projection_distance_le {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) {u y z : EuclideanSpace ℝ (Fin d)}
    (hp : IsDiagonalProjection C w u y) (hz : z ∈ C) :
    (∑ i, w i * (y i - z i) ^ 2) ≤ ∑ i, w i * (u i - z i) ^ 2 := by
  have hi := hp.2 z hz
  have hn : 0 ≤ ∑ i, w i * (u i - y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have heq : (∑ i, w i * (u i - z i) ^ 2) - (∑ i, w i * (y i - z i) ^ 2) =
      (∑ i, w i * (u i - y i) ^ 2) + 2 * ∑ i, w i * (y i - u i) * (z i - y i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

/-- The unprojected diagonal trial point used inside an AMSGrad step. -/
noncomputable def amsgradTrial {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (m w : Fin d → ℝ) (a : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => x i - a * m i / w i)

/-- Actual AMSGrad moment recursions followed by diagonal-metric projection. -/
structure AMSGradProcess (d : ℕ) (p : AMSGradParameters)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Feasible optimization iterates. -/
  X : ℕ → EuclideanSpace ℝ (Fin d)
  /-- First moments. -/
  m : ℕ → Fin d → ℝ
  /-- Exponential second moments. -/
  v : ℕ → Fin d → ℝ
  /-- Running maxima of second moments. -/
  vhat : ℕ → Fin d → ℝ
  /-- Feasibility of every iterate. -/
  feasible : ∀ t, X t ∈ C
  /-- Zero initial first moments. -/
  m_zero : ∀ i, m 0 i = 0
  /-- Zero initial second moments. -/
  v_zero : ∀ i, v 0 i = 0
  /-- Zero initial running maxima. -/
  vhat_zero : ∀ i, vhat 0 i = 0
  /-- Decaying first-moment recursion. -/
  m_step : ∀ t i, m (t + 1) i = p.beta t * m t i + (1 - p.beta t) * g t (X t) i
  /-- Second-moment recursion. -/
  v_step : ∀ t i, v (t + 1) i = p.beta2 * v t i + (1 - p.beta2) * (g t (X t) i) ^ 2
  /-- AMSGrad running-maximum recursion. -/
  vhat_step : ∀ t i, vhat (t + 1) i = max (vhat t i) (v (t + 1) i)
  /-- Projection of the actual diagonal trial point. -/
  step : ∀ t, IsDiagonalProjection C (fun i => Real.sqrt (vhat (t + 1) i + p.epsilon))
    (amsgradTrial (X t) (m (t + 1)) (fun i => Real.sqrt (vhat (t + 1) i + p.epsilon)) (p.stepSize t)) (X (t + 1))

variable {d : ℕ} {p : AMSGradParameters}
  {g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {C : Set (EuclideanSpace ℝ (Fin d))}

/-- Running second-moment maxima are nondecreasing. -/
theorem AMSGradProcess.vhat_mono_step (P : AMSGradProcess d p g C) (t : ℕ) (i : Fin d) :
    P.vhat t i ≤ P.vhat (t + 1) i := by rw [P.vhat_step]; exact le_max_left _ _

/-- Bounded coordinate gradients bound every first moment. -/
theorem AMSGradProcess.momentum_bound (P : AMSGradProcess d p g C) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ t i, |g t (P.X t) i| ≤ G) (t : ℕ) (i : Fin d) : |P.m t i| ≤ G := by
  induction t with
  | zero => simpa only [P.m_zero, abs_zero] using hG0
  | succ t ih =>
    have hb := p.beta_bounds t
    rw [P.m_step]
    calc
      _ ≤ |p.beta t * P.m t i| + |(1 - p.beta t) * g t (P.X t) i| := abs_add_le _ _
      _ = p.beta t * |P.m t i| + (1 - p.beta t) * |g t (P.X t) i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg (sub_nonneg.mpr hb.2.le)]
      _ ≤ p.beta t * G + (1 - p.beta t) * G :=
        add_le_add (mul_le_mul_of_nonneg_left ih hb.1)
          (mul_le_mul_of_nonneg_left (hG t i) (sub_nonneg.mpr hb.2.le))
      _ = G := by ring

/-- Exponential second moments stay between zero and the squared gradient bound. -/
theorem AMSGradProcess.variance_bounds (P : AMSGradProcess d p g C) {G : ℝ}
    (hG : ∀ t i, |g t (P.X t) i| ≤ G) (t : ℕ) (i : Fin d) : 0 ≤ P.v t i ∧ P.v t i ≤ G ^ 2 := by
  induction t with
  | zero => simp [P.v_zero, sq_nonneg]
  | succ t ih =>
    have hg2 : (g t (P.X t) i) ^ 2 ≤ G ^ 2 := by
      nlinarith [hG t i, sq_abs (g t (P.X t) i), abs_nonneg (g t (P.X t) i)]
    rw [P.v_step]
    constructor
    · exact add_nonneg (mul_nonneg p.beta2_nonneg ih.1)
        (mul_nonneg (sub_nonneg.mpr p.beta2_lt_one.le) (sq_nonneg _))
    · have h1 := mul_le_mul_of_nonneg_left ih.2 p.beta2_nonneg
      have h2 := mul_le_mul_of_nonneg_left hg2 (sub_nonneg.mpr p.beta2_lt_one.le)
      nlinarith

/-- The running maximum inherits the second-moment bounds. -/
theorem AMSGradProcess.max_variance_bounds (P : AMSGradProcess d p g C) {G : ℝ}
    (hG : ∀ t i, |g t (P.X t) i| ≤ G) (t : ℕ) (i : Fin d) : 0 ≤ P.vhat t i ∧ P.vhat t i ≤ G ^ 2 := by
  induction t with
  | zero => simp [P.vhat_zero, sq_nonneg]
  | succ t ih =>
    rw [P.vhat_step]
    exact ⟨ih.1.trans (le_max_left _ _), max_le ih.2 (P.variance_bounds hG (t + 1) i).2⟩

/-- The first-moment square is controlled by the maximum second moment, including zero-weight coordinates. -/
theorem AMSGradProcess.momentum_variance_bound (P : AMSGradProcess d p g C) {G : ℝ}
    (hG : ∀ t i, |g t (P.X t) i| ≤ G) (t : ℕ) (i : Fin d) :
    (1 - p.beta2) * (P.m t i) ^ 2 ≤ P.vhat t i := by
  induction t with
  | zero => simp [P.m_zero, P.vhat_zero]
  | succ t ih =>
    have hb := p.beta_bounds t
    have hc : (P.m (t + 1) i) ^ 2 ≤ p.beta t * (P.m t i) ^ 2 +
        (1 - p.beta t) * (g t (P.X t) i) ^ 2 := by
      rw [P.m_step]
      nlinarith [mul_nonneg (mul_nonneg hb.1 (sub_nonneg.mpr hb.2.le))
        (sq_nonneg (P.m t i - g t (P.X t) i))]
    have hm := ih.trans (P.vhat_mono_step t i)
    have hv : (1 - p.beta2) * (g t (P.X t) i) ^ 2 ≤ P.vhat (t + 1) i := by
      calc
        _ ≤ P.v (t + 1) i := by
          rw [P.v_step]
          exact le_add_of_nonneg_left (mul_nonneg p.beta2_nonneg (P.variance_bounds hG t i).1)
        _ ≤ _ := by rw [P.vhat_step]; exact le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr p.beta2_lt_one.le)
    have h2 := mul_le_mul_of_nonneg_left hm hb.1
    have h3 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hb.2.le)
    nlinarith

/-- The diagonal projection weight after `t` observations. -/
noncomputable def AMSGradProcess.weight (P : AMSGradProcess d p g C) (t : ℕ) (i : Fin d) : ℝ :=
  Real.sqrt (P.vhat t i + p.epsilon)

/-- The cumulative metric weight, including the inverse step size. -/
noncomputable def AMSGradProcess.metricWeight (P : AMSGradProcess d p g C) (t : ℕ) (i : Fin d) : ℝ :=
  P.weight t i * Real.sqrt t / p.scale

/-- Projection weights are nonnegative. -/
theorem AMSGradProcess.weight_nonneg (P : AMSGradProcess d p g C) (t : ℕ) (i : Fin d) :
    0 ≤ P.weight t i := Real.sqrt_nonneg _

/-- Projection weights are nondecreasing. -/
theorem AMSGradProcess.weight_mono (P : AMSGradProcess d p g C) (t : ℕ) (i : Fin d) :
    P.weight t i ≤ P.weight (t + 1) i :=
  Real.sqrt_le_sqrt (add_le_add (P.vhat_mono_step t i) le_rfl)

/-- Projection weights are bounded by the regularized gradient bound. -/
theorem AMSGradProcess.weight_bound (P : AMSGradProcess d p g C) {G : ℝ}
    (hG : ∀ t i, |g t (P.X t) i| ≤ G) (t : ℕ) (i : Fin d) :
    P.weight t i ≤ Real.sqrt (G ^ 2 + p.epsilon) :=
  Real.sqrt_le_sqrt (add_le_add (P.max_variance_bounds hG t i).2 le_rfl)

/-- Including the inverse-square-root schedule preserves metric monotonicity. -/
theorem AMSGradProcess.metricWeight_mono (P : AMSGradProcess d p g C) (t : ℕ) (i : Fin d) :
    P.metricWeight t i ≤ P.metricWeight (t + 1) i := by
  apply div_le_div_of_nonneg_right _ p.scale_pos.le
  exact mul_le_mul (P.weight_mono t i) (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ t))
    (Real.sqrt_nonneg _) (P.weight_nonneg _ _)

/-- The step scale cancels the cumulative inverse-step metric. -/
theorem AMSGradProcess.step_metric (P : AMSGradProcess d p g C) (t : ℕ) (i : Fin d) :
    p.stepSize t * P.metricWeight (t + 1) i = P.weight (t + 1) i := by
  have hs : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have ha := p.scale_pos
  dsimp [AMSGradParameters.stepSize, metricWeight]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp

/-- Zero metric coordinates also have zero momentum, so they cause no singular update term. -/
theorem AMSGradProcess.momentum_eq_zero_of_weight_eq_zero (P : AMSGradProcess d p g C) {G : ℝ}
    (hG : ∀ t i, |g t (P.X t) i| ≤ G) (t : ℕ) (i : Fin d) (hw : P.weight t i = 0) :
    P.m t i = 0 := by
  have hs := Real.sq_sqrt (add_nonneg (P.max_variance_bounds hG t i).1 p.epsilon_nonneg)
  change (P.weight t i) ^ 2 = _ at hs
  rw [hw, zero_pow (by decide : 2 ≠ 0)] at hs
  have hm := P.momentum_variance_bound hG t i
  have hb := p.beta2_lt_one
  have he := p.epsilon_nonneg
  have hm2 : (P.m t i) ^ 2 = 0 := by nlinarith [sq_nonneg (P.m t i)]
  exact sq_eq_zero_iff.mp hm2

/-- The moment-to-metric ratio is uniformly bounded without positive regularization. -/
theorem AMSGradProcess.effective_ratio_bound (P : AMSGradProcess d p g C) {G : ℝ}
    (hG : ∀ t i, |g t (P.X t) i| ≤ G) (t : ℕ) (i : Fin d) :
    (P.m t i) ^ 2 / P.weight t i ≤ Real.sqrt (G ^ 2 + p.epsilon) / (1 - p.beta2) := by
  have hb : 0 < 1 - p.beta2 := sub_pos.mpr p.beta2_lt_one
  by_cases hw : P.weight t i = 0
  · rw [hw, div_zero]
    positivity
  · have hwp : 0 < P.weight t i := lt_of_le_of_ne (P.weight_nonneg t i) (Ne.symm hw)
    have hs := Real.sq_sqrt (add_nonneg (P.max_variance_bounds hG t i).1 p.epsilon_nonneg)
    change (P.weight t i) ^ 2 = _ at hs
    have hm := P.momentum_variance_bound hG t i
    have hi : (P.m t i) ^ 2 / P.weight t i ≤ P.weight t i / (1 - p.beta2) := by
      apply (div_le_div_iff₀ hwp hb).mpr
      nlinarith [p.epsilon_nonneg]
    exact hi.trans (div_le_div_of_nonneg_right (P.weight_bound hG t i) hb.le)

/-- The step-weighted effective AMSGrad sum is at most an explicit multiple of `√T`. -/
theorem amsgrad_effective_step_sum_lemma (P : AMSGradProcess d p g C) {G : ℝ}
    (hG : ∀ t i, |g t (P.X t) i| ≤ G) (T : ℕ) (i : Fin d) :
    (∑ t ∈ Finset.range T, p.stepSize t * ((P.m (t + 1) i) ^ 2 / P.weight (t + 1) i)) ≤
      2 * p.scale * (Real.sqrt (G ^ 2 + p.epsilon) / (1 - p.beta2)) * Real.sqrt T := by
  let K := Real.sqrt (G ^ 2 + p.epsilon) / (1 - p.beta2)
  have hK : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr p.beta2_lt_one.le)
  have hs : (∑ t ∈ Finset.range T, p.stepSize t) =
      p.scale * (∑ t ∈ Finset.range T, 1 / Real.sqrt ((t : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    dsimp [AMSGradParameters.stepSize]
    ring
  calc
    _ ≤ ∑ t ∈ Finset.range T, p.stepSize t * K := Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (P.effective_ratio_bound hG (t + 1) i) (p.stepSize_pos t).le
    _ = K * p.scale * (∑ t ∈ Finset.range T, 1 / Real.sqrt ((t : ℝ) + 1)) := by
      rw [← Finset.sum_mul, hs]
      ring
    _ ≤ K * p.scale * (2 * Real.sqrt T) :=
      mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le T) (mul_nonneg hK p.scale_pos.le)
    _ = _ := by dsimp [K]; ring

/-- The total decaying momentum weight is bounded independently of the horizon. -/
theorem AMSGradParameters.beta_sum_le (p : AMSGradParameters) (T : ℕ) :
    (∑ t ∈ Finset.range T, p.beta t) ≤ p.beta1 / (1 - p.decay) := by
  have hp : 0 < 1 - p.decay := sub_pos.mpr p.decay_lt_one
  have heq : ∀ t, (∑ k ∈ Finset.range t, p.beta k) =
      p.beta1 * (1 - p.decay ^ t) / (1 - p.decay) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [beta]
      rw [pow_succ]
      field_simp
      ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ hp.le
  nlinarith [mul_nonneg p.beta1_nonneg (pow_nonneg p.decay_nonneg T)]

/-- The projected update pays for the momentum pairing with weighted distance progress. -/
theorem AMSGradProcess.momentum_distance_step (P : AMSGradProcess d p g C) {G : ℝ}
    (hG : ∀ t i, |g t (P.X t) i| ≤ G) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ C) (t : ℕ) :
    2 * (∑ i, P.m (t + 1) i * (P.X t i - z i)) ≤
      (∑ i, P.metricWeight (t + 1) i * ((P.X t i - z i) ^ 2 - (P.X (t + 1) i - z i) ^ 2)) +
        p.stepSize t * ∑ i, (P.m (t + 1) i) ^ 2 / P.weight (t + 1) i := by
  have hp := diagonal_projection_distance_le (fun i => P.weight_nonneg (t + 1) i) (P.step t) hz
  have heq : ∀ i, P.weight (t + 1) i *
      (amsgradTrial (P.X t) (P.m (t + 1)) (P.weight (t + 1)) (p.stepSize t) i - z i) ^ 2 =
      P.weight (t + 1) i * (P.X t i - z i) ^ 2 -
        (2 * p.stepSize t) * (P.m (t + 1) i * (P.X t i - z i)) +
        (p.stepSize t) ^ 2 * ((P.m (t + 1) i) ^ 2 / P.weight (t + 1) i) := by
    intro i
    change P.weight (t + 1) i * (P.X t i - p.stepSize t * P.m (t + 1) i / P.weight (t + 1) i - z i) ^ 2 = _
    by_cases hw : P.weight (t + 1) i = 0
    · rw [P.momentum_eq_zero_of_weight_eq_zero hG (t + 1) i hw, hw]
      ring
    · field_simp
      ring
  change (∑ i, P.weight (t + 1) i * (P.X (t + 1) i - z i) ^ 2) ≤
    ∑ i, P.weight (t + 1) i *
      (amsgradTrial (P.X t) (P.m (t + 1)) (P.weight (t + 1)) (p.stepSize t) i - z i) ^ 2 at hp
  simp_rw [heq] at hp
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hp
  have hw (r : Fin d → ℝ) : (∑ i, P.weight (t + 1) i * r i) =
      p.stepSize t * ∑ i, P.metricWeight (t + 1) i * r i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, P.step_metric]
  rw [hw, hw] at hp
  have hd : (∑ i, P.metricWeight (t + 1) i * ((P.X t i - z i) ^ 2 - (P.X (t + 1) i - z i) ^ 2)) =
      (∑ i, P.metricWeight (t + 1) i * (P.X t i - z i) ^ 2) -
        (∑ i, P.metricWeight (t + 1) i * (P.X (t + 1) i - z i) ^ 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hd]
  apply le_of_mul_le_mul_left (a := p.stepSize t) ?_ (p.stepSize_pos t)
  nlinarith

/-- An explicit leading constant for the projected AMSGrad regret bound. -/
noncomputable def amsgradRateConstant (p : AMSGradParameters) (d : ℕ) (D G : ℝ) : ℝ :=
  (d : ℝ) * (D ^ 2 * Real.sqrt (G ^ 2 + p.epsilon) / (2 * p.scale) +
    p.scale * Real.sqrt (G ^ 2 + p.epsilon) / (1 - p.beta2))

/-- Summed momentum pairings are controlled by the monotone metric and the weighted effective-step sum. -/
theorem AMSGradProcess.momentum_regret_bound (P : AMSGradProcess d p g C) {D G : ℝ}
    (hG : ∀ t i, |g t (P.X t) i| ≤ G) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ C)
    (hD : ∀ t i, |P.X t i - z i| ≤ D) (T : ℕ) :
    (∑ t ∈ Finset.range T, ∑ i, P.m (t + 1) i * (P.X t i - z i)) ≤
      amsgradRateConstant p d D G * Real.sqrt T := by
  have hcoord : ∀ i : Fin d,
      (∑ t ∈ Finset.range T, P.metricWeight (t + 1) i * ((P.X t i - z i) ^ 2 - (P.X (t + 1) i - z i) ^ 2)) ≤
        D ^ 2 * P.metricWeight T i := by
    intro i
    have hq : ∀ t, 0 ≤ P.metricWeight t i := fun t =>
      div_nonneg (mul_nonneg (P.weight_nonneg t i) (Real.sqrt_nonneg _)) p.scale_pos.le
    have hb : ∀ t, (P.X t i - z i) ^ 2 ≤ D ^ 2 := by
      intro t
      nlinarith [hD t i, sq_abs (P.X t i - z i), abs_nonneg (P.X t i - z i)]
    have ht := weighted_distance_telescope (fun t => P.metricWeight t i)
      (fun t => (P.X t i - z i) ^ 2) (D ^ 2) hq (fun t => P.metricWeight_mono t i) hb T
    nlinarith [mul_nonneg (hq T) (sq_nonneg (P.X T i - z i))]
  have hmetric : (∑ i, P.metricWeight T i) ≤
      (d : ℝ) * (Real.sqrt (G ^ 2 + p.epsilon) * Real.sqrt T / p.scale) := by
    have hi : ∀ i : Fin d, P.metricWeight T i ≤ Real.sqrt (G ^ 2 + p.epsilon) * Real.sqrt T / p.scale := by
      intro i
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (P.weight_bound hG T i) (Real.sqrt_nonneg _)) p.scale_pos.le
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  have hpotential : (∑ t ∈ Finset.range T, ∑ i, P.metricWeight (t + 1) i *
      ((P.X t i - z i) ^ 2 - (P.X (t + 1) i - z i) ^ 2)) ≤
      D ^ 2 * ((d : ℝ) * (Real.sqrt (G ^ 2 + p.epsilon) * Real.sqrt T / p.scale)) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i, D ^ 2 * P.metricWeight T i := Finset.sum_le_sum fun i _ => hcoord i
      _ = D ^ 2 * ∑ i, P.metricWeight T i := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmetric (sq_nonneg D)
  have hnoise : (∑ t ∈ Finset.range T, p.stepSize t * ∑ i, (P.m (t + 1) i) ^ 2 / P.weight (t + 1) i) ≤
      (d : ℝ) * (2 * p.scale * (Real.sqrt (G ^ 2 + p.epsilon) / (1 - p.beta2)) * Real.sqrt T) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => amsgrad_effective_step_sum_lemma P hG T i)
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ Finset.range T) => P.momentum_distance_step hG z hz t)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have heq : D ^ 2 * ((d : ℝ) * (Real.sqrt (G ^ 2 + p.epsilon) * Real.sqrt T / p.scale)) +
      (d : ℝ) * (2 * p.scale * (Real.sqrt (G ^ 2 + p.epsilon) / (1 - p.beta2)) * Real.sqrt T) =
        2 * (amsgradRateConstant p d D G * Real.sqrt T) := by
    dsimp [amsgradRateConstant]
    ring
  linarith

/-- Geometrically decaying momentum introduces a summable error in each comparator pairing. -/
theorem AMSGradProcess.gradient_momentum_pairing (P : AMSGradProcess d p g C) {D G : ℝ}
    (hG0 : 0 ≤ G) (hG : ∀ t i, |g t (P.X t) i| ≤ G)
    (z : EuclideanSpace ℝ (Fin d)) (hD : ∀ t i, |P.X t i - z i| ≤ D) (t : ℕ) (i : Fin d) :
    g t (P.X t) i * (P.X t i - z i) ≤ P.m (t + 1) i * (P.X t i - z i) + 2 * p.beta t * G * D := by
  have hb := p.beta_bounds t
  have hd : |g t (P.X t) i - P.m (t + 1) i| ≤ 2 * p.beta t * G := by
    rw [show g t (P.X t) i - P.m (t + 1) i = p.beta t * (g t (P.X t) i - P.m t i) by rw [P.m_step]; ring,
      abs_mul, abs_of_nonneg hb.1]
    calc
      _ ≤ p.beta t * (|g t (P.X t) i| + |P.m t i|) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (g t (P.X t) i) 0 (P.m t i)) hb.1
      _ ≤ p.beta t * (G + G) :=
        mul_le_mul_of_nonneg_left (add_le_add (hG t i) (P.momentum_bound hG0 hG t i)) hb.1
      _ = _ := by ring
  have hm := mul_le_mul hd (hD t i) (abs_nonneg (P.X t i - z i))
    (mul_nonneg (mul_nonneg (by norm_num) hb.1) hG0)
  have ha := le_abs_self ((g t (P.X t) i - P.m (t + 1) i) * (P.X t i - z i))
  rw [abs_mul] at ha
  nlinarith

/-- Online convex regret for time-varying losses under the paper schedules.
This bounded-gradient estimate is distinct from the paper's data-dependent Theorem 4 constant. -/
theorem amsgrad_online_regret (P : AMSGradProcess d p g C)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {D G : ℝ} (hD0 : 0 ≤ D) (hG0 : 0 ≤ G)
    (hc : ∀ t, ConvexOn ℝ Set.univ (f t)) (hg : ∀ t x, HasGradientAt (f t) (g t x) x)
    (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ C)
    (hD : ∀ t i, |P.X t i - z i| ≤ D) (hG : ∀ t i, |g t (P.X t) i| ≤ G)
    (T : ℕ) :
    (∑ t ∈ Finset.range T, (f t (P.X t) - f t z)) ≤
      amsgradRateConstant p d D G * Real.sqrt T +
        2 * d * G * D * p.beta1 / (1 - p.decay) := by
  have hsupport : ∀ t, f t (P.X t) - f t z ≤ ∑ i, g t (P.X t) i * (P.X t i - z i) := by
    intro t
    have hh := convex_gradient_support (hc t) (hg t) (P.X t) z
    rw [show z - P.X t = -(P.X t - z) by module, inner_neg_right] at hh
    have heq : inner ℝ (g t (P.X t)) (P.X t - z) = ∑ i, g t (P.X t) i * (P.X t i - z i) := by
      simp [PiLp.inner_apply, mul_comm]
    rw [heq] at hh
    linarith
  have hbias : ∀ t, (∑ i, g t (P.X t) i * (P.X t i - z i)) ≤
      (∑ i, P.m (t + 1) i * (P.X t i - z i)) + (2 * d * G * D) * p.beta t := by
    intro t
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => P.gradient_momentum_pairing hG0 hG z hD t i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    nlinarith
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ Finset.range T) => (hsupport t).trans (hbias t))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hm := P.momentum_regret_bound hG z hz hD T
  have hb := mul_le_mul_of_nonneg_left (p.beta_sum_le T) (show 0 ≤ 2 * d * G * D by positivity)
  have hregret : (∑ t ∈ Finset.range T, (f t (P.X t) - f t z)) ≤
      amsgradRateConstant p d D G * Real.sqrt T + 2 * d * G * D * p.beta1 / (1 - p.decay) := by
    have heq : (2 * d * G * D) * (p.beta1 / (1 - p.decay)) =
        2 * d * G * D * p.beta1 / (1 - p.decay) := by ring
    rw [heq] at hb
    linarith
  exact hregret

/-- Projected AMSGrad has an explicit inverse-square-root convex ergodic rate under the paper schedules.
The additional inverse-time term is the summable decaying-momentum error. -/
theorem amsgrad_convex_convergence (P : AMSGradProcess d p g C)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {D G : ℝ} (hD0 : 0 ≤ D) (hG0 : 0 ≤ G)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ t x, HasGradientAt f (g t x) x)
    (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ C)
    (hD : ∀ t i, |P.X t i - z i| ≤ D) (hG : ∀ t i, |g t (P.X t) i| ≤ G)
    {T : ℕ} (hT : 0 < T) :
    f (ergodicAverage P.X T) - f z ≤ amsgradRateConstant p d D G / Real.sqrt T +
      (2 * d * G * D * p.beta1 / (1 - p.decay)) / T := by
  have hregret := amsgrad_online_regret P hD0 hG0 (fun _ => hc) hg z hz hD hG T
  have hr := convex_regret_to_rate hc P.X z hT hregret
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr ht
  have hs2 := Real.sq_sqrt ht.le
  apply hr.trans_eq
  field_simp
  ring_nf
  rw [hs2]
  ring

/-- Convex feasibility is preserved by the arithmetic output average. -/
theorem AMSGradProcess.ergodicAverage_mem (P : AMSGradProcess d p g C)
    (hC : Convex ℝ C) {T : ℕ} (hT : 0 < T) : ergodicAverage P.X T ∈ C := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hh := hC.centerMass_mem (t := Finset.range T) (w := fun _ => (1 : ℝ)) (z := P.X)
    (fun _ _ => zero_le_one) (by simpa using ht) (fun t _ => P.feasible t)
  simpa [Finset.centerMass, ergodicAverage] using hh

end OptLean4
