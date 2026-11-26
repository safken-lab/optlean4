module

public import OptLean4.Adaptive.Momentum
public import OptLean4.Tools.ConvexSmooth
public import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-! # AdaGrad accumulators and coordinate regret -/

@[expose] public section
namespace OptLean4

/-- A regularized cumulative sum over the first `T` observations. -/
noncomputable def adagradAccum (a : ℕ → ℝ) (ε : ℝ) (T : ℕ) : ℝ :=
  ε + ∑ t ∈ Finset.range T, a t

/-- Accumulators add exactly the newly observed scalar. -/
theorem adagradAccum_succ (a : ℕ → ℝ) (ε : ℝ) (t : ℕ) :
    adagradAccum a ε (t + 1) = adagradAccum a ε t + a t := by
  simp only [adagradAccum, Finset.sum_range_succ]
  ring

/-- Positive regularization makes a nonnegative accumulator strictly positive. -/
theorem adagradAccum_pos {a : ℕ → ℝ} {ε : ℝ} (ha : ∀ t, 0 ≤ a t) (hε : 0 < ε) (T : ℕ) :
    0 < adagradAccum a ε T :=
  add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun t _ => ha t)

/-- The adaptive scalar sum telescopes through differences of square roots. -/
theorem adagrad_scalar_sum_telescope {a : ℕ → ℝ} {ε : ℝ}
    (ha : ∀ t, 0 ≤ a t) (hε : 0 < ε) (T : ℕ) :
    (∑ t ∈ Finset.range T, a t / Real.sqrt (adagradAccum a ε (t + 1))) ≤
      2 * (Real.sqrt (adagradAccum a ε T) - Real.sqrt ε) := by
  induction T with
  | zero => simp [adagradAccum]
  | succ t ih =>
    have hp := Real.sqrt_pos.mpr (adagradAccum_pos ha hε (t + 1))
    have hs := Real.sq_sqrt (adagradAccum_pos ha hε t).le
    have hs' := Real.sq_sqrt (adagradAccum_pos ha hε (t + 1)).le
    have heq := adagradAccum_succ a ε t
    have hstep : a t / Real.sqrt (adagradAccum a ε (t + 1)) ≤
        2 * (Real.sqrt (adagradAccum a ε (t + 1)) - Real.sqrt (adagradAccum a ε t)) := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [sq_nonneg (Real.sqrt (adagradAccum a ε (t + 1)) - Real.sqrt (adagradAccum a ε t))]
    rw [Finset.sum_range_succ]
    linarith

/-- AdaGrad's core scalar sum bound, with `S (T-1)` equal to the accumulator after `T` observations. -/
theorem adagrad_scalar_sum_lemma {a : ℕ → ℝ} {ε : ℝ}
    (ha : ∀ t, 0 ≤ a t) (hε : 0 < ε) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.range T, a t / Real.sqrt (adagradAccum a ε (t + 1))) ≤
      2 * Real.sqrt (adagradAccum a ε ((T - 1) + 1)) := by
  rw [Nat.sub_add_cancel hT]
  have hh := adagrad_scalar_sum_telescope ha hε T
  linarith [Real.sqrt_nonneg ε]

/-- The inverse-square-root step schedule has cumulative weight at most `2√T`. -/
theorem sum_inv_sqrt_succ_le (T : ℕ) :
    (∑ t ∈ Finset.range T, 1 / Real.sqrt ((t : ℝ) + 1)) ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ t ih =>
    have hp : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
    have hs' := Real.sq_sqrt (show 0 ≤ (t : ℝ) + 1 by positivity)
    have hstep : 1 / Real.sqrt ((t : ℝ) + 1) ≤
        2 * (Real.sqrt ((t : ℝ) + 1) - Real.sqrt t) := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [sq_nonneg (Real.sqrt ((t : ℝ) + 1) - Real.sqrt t)]
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

/-- Increasing nonnegative weights telescope squared-distance potentials bounded by `B`. -/
theorem weighted_distance_telescope (q r : ℕ → ℝ) (B : ℝ)
    (hq : ∀ t, 0 ≤ q t) (hmono : ∀ t, q t ≤ q (t + 1)) (hr : ∀ t, r t ≤ B) (T : ℕ) :
    (∑ t ∈ Finset.range T, q (t + 1) * (r t - r (t + 1))) ≤ B * q T - q T * r T := by
  induction T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    nlinarith [mul_nonneg (hq 0) (sub_nonneg.mpr (hr 0))]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hh := mul_le_mul_of_nonneg_left (hr t) (sub_nonneg.mpr (hmono t))
    nlinarith

/-- The exact coordinate AdaGrad recursion gives a regret bound in its cumulative gradient norm. -/
theorem adagrad_coordinate_regret {x g : ℕ → ℝ} {z D η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hD : ∀ t, (x t - z) ^ 2 ≤ D ^ 2)
    (hstep : ∀ t, x (t + 1) = x t - (η / Real.sqrt (adagradAccum (fun s => (g s) ^ 2) ε (t + 1))) * g t)
    (T : ℕ) :
    (∑ t ∈ Finset.range T, g t * (x t - z)) ≤
      (D ^ 2 / (2 * η) + η) * Real.sqrt (adagradAccum (fun t => (g t) ^ 2) ε T) := by
  let a := fun t => (g t) ^ 2
  let w := fun t => Real.sqrt (adagradAccum a ε t)
  have ha : ∀ t, 0 ≤ a t := fun t => sq_nonneg _
  have hw : ∀ t, 0 < w t := fun t => Real.sqrt_pos.mpr (adagradAccum_pos ha hε t)
  have hmono : ∀ t, w t ≤ w (t + 1) := by
    intro t
    apply Real.sqrt_le_sqrt
    rw [adagradAccum_succ]
    exact le_add_of_nonneg_right (ha t)
  have hd := weighted_distance_telescope w (fun t => (x t - z) ^ 2) (D ^ 2)
    (fun t => (hw t).le) hmono hD T
  have hdist : (∑ t ∈ Finset.range T, w (t + 1) * ((x t - z) ^ 2 - (x (t + 1) - z) ^ 2)) ≤ D ^ 2 * w T := by
    nlinarith [mul_nonneg (hw T).le (sq_nonneg (x T - z))]
  have hs := adagrad_scalar_sum_telescope ha hε T
  have hsum : (∑ t ∈ Finset.range T, (g t) ^ 2 / w (t + 1)) ≤ 2 * w T := by
    dsimp [a, w] at hs ⊢
    linarith [Real.sqrt_nonneg ε]
  have heq : ∀ t, g t * (x t - z) =
      (1 / (2 * η)) * (w (t + 1) * ((x t - z) ^ 2 - (x (t + 1) - z) ^ 2)) +
        (η / 2) * ((g t) ^ 2 / w (t + 1)) := by
    intro t
    have hwt := hw (t + 1)
    have hx : x (t + 1) = x t - (η / w (t + 1)) * g t := hstep t
    rw [hx]
    field_simp
    ring
  simp_rw [heq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ (1 / (2 * η)) * (D ^ 2 * w T) + (η / 2) * (2 * w T) :=
      add_le_add (mul_le_mul_of_nonneg_left hdist (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by dsimp [w, a]; ring

/-- The scalar projection variational inequality gives AdaGrad regret against a feasible comparator. -/
theorem adagrad_projected_coordinate_regret {x g : ℕ → ℝ} {z D η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hD : ∀ t, (x t - z) ^ 2 ≤ D ^ 2)
    (hstep : ∀ t, 0 ≤ (x (t + 1) - (x t - (η / Real.sqrt (adagradAccum (fun s => (g s) ^ 2) ε (t + 1))) * g t)) * (z - x (t + 1)))
    (T : ℕ) :
    (∑ t ∈ Finset.range T, g t * (x t - z)) ≤
      (D ^ 2 / (2 * η) + η) * Real.sqrt (adagradAccum (fun t => (g t) ^ 2) ε T) := by
  let a := fun t => (g t) ^ 2
  let w := fun t => Real.sqrt (adagradAccum a ε t)
  have ha : ∀ t, 0 ≤ a t := fun t => sq_nonneg _
  have hw : ∀ t, 0 < w t := fun t => Real.sqrt_pos.mpr (adagradAccum_pos ha hε t)
  have hmono : ∀ t, w t ≤ w (t + 1) := by
    intro t
    apply Real.sqrt_le_sqrt
    rw [adagradAccum_succ]
    exact le_add_of_nonneg_right (ha t)
  have hd := weighted_distance_telescope w (fun t => (x t - z) ^ 2) (D ^ 2)
    (fun t => (hw t).le) hmono hD T
  have hdist : (∑ t ∈ Finset.range T, w (t + 1) * ((x t - z) ^ 2 - (x (t + 1) - z) ^ 2)) ≤ D ^ 2 * w T := by
    nlinarith [mul_nonneg (hw T).le (sq_nonneg (x T - z))]
  have hs := adagrad_scalar_sum_telescope ha hε T
  have hsum : (∑ t ∈ Finset.range T, (g t) ^ 2 / w (t + 1)) ≤ 2 * w T := by
    dsimp [a, w] at hs ⊢
    linarith [Real.sqrt_nonneg ε]
  have heq : ∀ t, g t * (x t - z) ≤
      (1 / (2 * η)) * (w (t + 1) * ((x t - z) ^ 2 - (x (t + 1) - z) ^ 2)) +
        (η / 2) * ((g t) ^ 2 / w (t + 1)) := by
    intro t
    have hwt := hw (t + 1)
    have hx : 0 ≤ (x (t + 1) - (x t - (η / w (t + 1)) * g t)) * (z - x (t + 1)) := hstep t
    have hid : g t * (x t - z) =
        (1 / (2 * η)) * (w (t + 1) * ((x t - z) ^ 2 - (x t - (η / w (t + 1)) * g t - z) ^ 2)) +
          (η / 2) * ((g t) ^ 2 / w (t + 1)) := by field_simp; ring
    have hd : (x (t + 1) - z) ^ 2 ≤ (x t - (η / w (t + 1)) * g t - z) ^ 2 := by
      nlinarith [sq_nonneg (x (t + 1) - (x t - (η / w (t + 1)) * g t))]
    rw [hid]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hd _) hwt.le)
      (show 0 ≤ 1 / (2 * η) by positivity)) le_rfl
  have htotal := Finset.sum_le_sum (fun t (_ : t ∈ Finset.range T) => heq t)
  apply htotal.trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ (1 / (2 * η)) * (D ^ 2 * w T) + (η / 2) * (2 * w T) :=
      add_le_add (mul_le_mul_of_nonneg_left hdist (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by dsimp [w, a]; ring

section Averages
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The arithmetic average of the first `T` iterates. -/
noncomputable def ergodicAverage (X : ℕ → E) (T : ℕ) : E :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, X t

/-- Convexity turns a finite regret bound into an objective bound at the arithmetic average. -/
theorem convex_regret_to_rate {f : E → ℝ} (hc : ConvexOn ℝ Set.univ f)
    (X : ℕ → E) (z : E) {R : ℝ} {T : ℕ} (hT : 0 < T)
    (hregret : (∑ t ∈ Finset.range T, (f (X t) - f z)) ≤ R) :
    f (ergodicAverage X T) - f z ≤ R / T := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hj := hc.map_centerMass_le (t := Finset.range T) (w := fun _ => (1 : ℝ)) (p := X)
    (fun _ _ => zero_le_one) (by simpa using ht) (fun _ _ => Set.mem_univ _)
  have hj' : f (ergodicAverage X T) ≤ (∑ t ∈ Finset.range T, f (X t)) / T := by
    simpa [Finset.centerMass, ergodicAverage, div_eq_mul_inv, mul_comm] using hj
  have hm := (le_div_iff₀ ht).mp hj'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hregret
  apply (le_div_iff₀ ht).mpr
  nlinarith
end Averages

/-- Coordinate AdaGrad on a finite-dimensional Euclidean space, with exact accumulator and iterate updates. -/
structure AdaGradProcess (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η ε : ℝ) where
  /-- Optimization iterates. -/
  X : ℕ → EuclideanSpace ℝ (Fin d)
  /-- Coordinate sums of squared gradients. -/
  v : ℕ → Fin d → ℝ
  /-- Zero initial accumulator. -/
  v_zero : ∀ i, v 0 i = 0
  /-- Accumulation of the current squared gradient. -/
  v_step : ∀ t i, v (t + 1) i = v t i + (g (X t) i) ^ 2
  /-- The diagonal AdaGrad update. -/
  step : ∀ t i, X (t + 1) i = X t i - (η / Real.sqrt (v (t + 1) i + ε)) * g (X t) i

/-- AdaGrad's stored accumulator equals the sum of its past squared gradients. -/
theorem AdaGradProcess.accumulator_eq {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {η ε : ℝ}
    (P : AdaGradProcess d g η ε) (T : ℕ) (i : Fin d) :
    P.v T i = ∑ t ∈ Finset.range T, (g (P.X t) i) ^ 2 := by
  induction T with
  | zero => simp [P.v_zero]
  | succ t ih => rw [P.v_step, Finset.sum_range_succ, ih]

/-- Coordinate-bounded AdaGrad has an adaptive convex regret bound and an ergodic objective bound. -/
theorem adagrad_convex_regret_and_rate {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {η ε D : ℝ}
    (P : AdaGradProcess d g η ε) (hη : 0 < η) (hε : 0 < ε)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (z : EuclideanSpace ℝ (Fin d)) (hD : ∀ t i, |P.X t i - z i| ≤ D)
    {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, (f (P.X t) - f z)) ≤
        (D ^ 2 / (2 * η) + η) * ∑ i, Real.sqrt (P.v T i + ε) ∧
    f (ergodicAverage P.X T) - f z ≤
      ((D ^ 2 / (2 * η) + η) * ∑ i, Real.sqrt (P.v T i + ε)) / T := by
  have hcoord : ∀ i : Fin d, (∑ t ∈ Finset.range T, g (P.X t) i * (P.X t i - z i)) ≤
      (D ^ 2 / (2 * η) + η) * Real.sqrt (P.v T i + ε) := by
    intro i
    have hb : ∀ t, (P.X t i - z i) ^ 2 ≤ D ^ 2 := by
      intro t
      have hh := hD t i
      nlinarith [sq_abs (P.X t i - z i), abs_nonneg (P.X t i - z i)]
    have hs : ∀ t, P.X (t + 1) i = P.X t i -
        (η / Real.sqrt (adagradAccum (fun s => (g (P.X s) i) ^ 2) ε (t + 1))) * g (P.X t) i := by
      intro t
      simpa only [P.accumulator_eq, adagradAccum, add_comm] using P.step t i
    have hr := adagrad_coordinate_regret hη hε hb hs T
    simpa only [P.accumulator_eq, adagradAccum, add_comm] using hr
  have hsupport : ∀ t, f (P.X t) - f z ≤ ∑ i, g (P.X t) i * (P.X t i - z i) := by
    intro t
    have hh := convex_gradient_support hc hg (P.X t) z
    rw [show z - P.X t = -(P.X t - z) by module, inner_neg_right] at hh
    have heq : inner ℝ (g (P.X t)) (P.X t - z) = ∑ i, g (P.X t) i * (P.X t i - z i) := by
      simp [PiLp.inner_apply, mul_comm]
    rw [heq] at hh
    linarith
  have hr : (∑ t ∈ Finset.range T, (f (P.X t) - f z)) ≤
      (D ^ 2 / (2 * η) + η) * ∑ i, Real.sqrt (P.v T i + ε) := by
    calc
      _ ≤ ∑ t ∈ Finset.range T, ∑ i, g (P.X t) i * (P.X t i - z i) :=
        Finset.sum_le_sum fun t _ => hsupport t
      _ = ∑ i, ∑ t ∈ Finset.range T, g (P.X t) i * (P.X t i - z i) := Finset.sum_comm
      _ ≤ ∑ i, (D ^ 2 / (2 * η) + η) * Real.sqrt (P.v T i + ε) :=
        Finset.sum_le_sum fun i _ => hcoord i
      _ = _ := (Finset.mul_sum _ _ _).symm
  exact ⟨hr, convex_regret_to_rate hc P.X z hT hr⟩

/-- Bounded coordinate gradients make the AdaGrad ergodic bound explicitly of order `T⁻¹/²`. -/
theorem adagrad_bounded_gradient_rate {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {η ε D G : ℝ}
    (P : AdaGradProcess d g η ε) (hη : 0 < η) (hε : 0 < ε)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (z : EuclideanSpace ℝ (Fin d)) (hD : ∀ t i, |P.X t i - z i| ≤ D)
    (hG : ∀ t i, |g (P.X t) i| ≤ G) {T : ℕ} (hT : 0 < T) :
    f (ergodicAverage P.X T) - f z ≤
      ((D ^ 2 / (2 * η) + η) * d * Real.sqrt (ε + G ^ 2)) / Real.sqrt T := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have ht1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr ht
  have hs2 := Real.sq_sqrt ht.le
  have hv : ∀ i : Fin d, P.v T i ≤ (T : ℝ) * G ^ 2 := by
    intro i
    rw [P.accumulator_eq]
    calc
      _ ≤ ∑ _t ∈ Finset.range T, G ^ 2 := Finset.sum_le_sum fun t _ => by
        have hh := hG t i
        nlinarith [sq_abs (g (P.X t) i), abs_nonneg (g (P.X t) i)]
      _ = _ := by simp
  have hv' : ∀ i : Fin d, Real.sqrt (P.v T i + ε) ≤ Real.sqrt T * Real.sqrt (ε + G ^ 2) := by
    intro i
    rw [← Real.sqrt_mul ht.le]
    apply Real.sqrt_le_sqrt
    nlinarith [hv i, mul_nonneg (sub_nonneg.mpr ht1) hε.le]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hv' i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcoef : 0 ≤ D ^ 2 / (2 * η) + η := by positivity
  have hr := (adagrad_convex_regret_and_rate P hη hε hc hg z hD hT).2
  have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hcoef) ht.le
  apply hr.trans (hm.trans_eq ?_)
  field_simp
  rw [hs2]

/-- AdaGrad with coordinate projection onto a fixed box, characterized by projection optimality. -/
structure ProjectedAdaGradProcess (d : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η ε : ℝ) (lower upper : Fin d → ℝ) where
  /-- Optimization iterates. -/
  X : ℕ → EuclideanSpace ℝ (Fin d)
  /-- Accumulated coordinate squares. -/
  v : ℕ → Fin d → ℝ
  /-- Initial accumulator. -/
  v_zero : ∀ i, v 0 i = 0
  /-- Actual AdaGrad accumulator recursion. -/
  v_step : ∀ t i, v (t + 1) i = v t i + (g (X t) i) ^ 2
  /-- Projection keeps all iterates in the box. -/
  feasible : ∀ t i, lower i ≤ X t i ∧ X t i ≤ upper i
  /-- Scalar metric projection of the AdaGrad trial point onto each interval. -/
  step : ∀ t i z, lower i ≤ z → z ≤ upper i →
    0 ≤ (X (t + 1) i - (X t i - (η / Real.sqrt (v (t + 1) i + ε)) * g (X t) i)) *
      (z - X (t + 1) i)

/-- AdaGrad's stored accumulator equals the sum of its past squared gradients. -/
theorem ProjectedAdaGradProcess.accumulator_eq {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {η ε : ℝ} {lower upper : Fin d → ℝ}
    (P : ProjectedAdaGradProcess d g η ε lower upper) (T : ℕ) (i : Fin d) :
    P.v T i = ∑ t ∈ Finset.range T, (g (P.X t) i) ^ 2 := by
  induction T with
  | zero => simp [P.v_zero]
  | succ t ih => rw [P.v_step, Finset.sum_range_succ, ih]

/-- Coordinate-bounded AdaGrad has an adaptive convex regret bound and an ergodic objective bound. -/
theorem projected_adagrad_convex_regret_and_rate {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {η ε D : ℝ} {lower upper : Fin d → ℝ}
    (P : ProjectedAdaGradProcess d g η ε lower upper) (hη : 0 < η) (hε : 0 < ε)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (z : EuclideanSpace ℝ (Fin d)) (hz : ∀ i, lower i ≤ z i ∧ z i ≤ upper i)
    (hdiam : ∀ i, upper i - lower i ≤ D)
    {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, (f (P.X t) - f z)) ≤
        (D ^ 2 / (2 * η) + η) * ∑ i, Real.sqrt (P.v T i + ε) ∧
    f (ergodicAverage P.X T) - f z ≤
      ((D ^ 2 / (2 * η) + η) * ∑ i, Real.sqrt (P.v T i + ε)) / T := by
  have hcoord : ∀ i : Fin d, (∑ t ∈ Finset.range T, g (P.X t) i * (P.X t i - z i)) ≤
      (D ^ 2 / (2 * η) + η) * Real.sqrt (P.v T i + ε) := by
    intro i
    have hD : ∀ t, |P.X t i - z i| ≤ D := by
      intro t
      rw [abs_le]
      have hp := P.feasible t i
      have hzi := hz i
      have hd := hdiam i
      constructor <;> linarith
    have hb : ∀ t, (P.X t i - z i) ^ 2 ≤ D ^ 2 := by
      intro t
      have hh := hD t
      nlinarith [sq_abs (P.X t i - z i), abs_nonneg (P.X t i - z i)]
    have hs : ∀ t, 0 ≤ (P.X (t + 1) i - (P.X t i -
        (η / Real.sqrt (adagradAccum (fun s => (g (P.X s) i) ^ 2) ε (t + 1))) * g (P.X t) i)) * (z i - P.X (t + 1) i) := by
      intro t
      simpa only [P.accumulator_eq, adagradAccum, add_comm] using P.step t i (z i) (hz i).1 (hz i).2
    have hr := adagrad_projected_coordinate_regret hη hε hb hs T
    simpa only [P.accumulator_eq, adagradAccum, add_comm] using hr
  have hsupport : ∀ t, f (P.X t) - f z ≤ ∑ i, g (P.X t) i * (P.X t i - z i) := by
    intro t
    have hh := convex_gradient_support hc hg (P.X t) z
    rw [show z - P.X t = -(P.X t - z) by module, inner_neg_right] at hh
    have heq : inner ℝ (g (P.X t)) (P.X t - z) = ∑ i, g (P.X t) i * (P.X t i - z i) := by
      simp [PiLp.inner_apply, mul_comm]
    rw [heq] at hh
    linarith
  have hr : (∑ t ∈ Finset.range T, (f (P.X t) - f z)) ≤
      (D ^ 2 / (2 * η) + η) * ∑ i, Real.sqrt (P.v T i + ε) := by
    calc
      _ ≤ ∑ t ∈ Finset.range T, ∑ i, g (P.X t) i * (P.X t i - z i) :=
        Finset.sum_le_sum fun t _ => hsupport t
      _ = ∑ i, ∑ t ∈ Finset.range T, g (P.X t) i * (P.X t i - z i) := Finset.sum_comm
      _ ≤ ∑ i, (D ^ 2 / (2 * η) + η) * Real.sqrt (P.v T i + ε) :=
        Finset.sum_le_sum fun i _ => hcoord i
      _ = _ := (Finset.mul_sum _ _ _).symm
  exact ⟨hr, convex_regret_to_rate hc P.X z hT hr⟩

/-- Bounded coordinate gradients make the AdaGrad ergodic bound explicitly of order `T⁻¹/²`. -/
theorem projected_adagrad_bounded_gradient_rate {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {η ε D G : ℝ} {lower upper : Fin d → ℝ}
    (P : ProjectedAdaGradProcess d g η ε lower upper) (hη : 0 < η) (hε : 0 < ε)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (z : EuclideanSpace ℝ (Fin d)) (hz : ∀ i, lower i ≤ z i ∧ z i ≤ upper i)
    (hdiam : ∀ i, upper i - lower i ≤ D)
    (hG : ∀ t i, |g (P.X t) i| ≤ G) {T : ℕ} (hT : 0 < T) :
    f (ergodicAverage P.X T) - f z ≤
      ((D ^ 2 / (2 * η) + η) * d * Real.sqrt (ε + G ^ 2)) / Real.sqrt T := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have ht1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr ht
  have hs2 := Real.sq_sqrt ht.le
  have hv : ∀ i : Fin d, P.v T i ≤ (T : ℝ) * G ^ 2 := by
    intro i
    rw [P.accumulator_eq]
    calc
      _ ≤ ∑ _t ∈ Finset.range T, G ^ 2 := Finset.sum_le_sum fun t _ => by
        have hh := hG t i
        nlinarith [sq_abs (g (P.X t) i), abs_nonneg (g (P.X t) i)]
      _ = _ := by simp
  have hv' : ∀ i : Fin d, Real.sqrt (P.v T i + ε) ≤ Real.sqrt T * Real.sqrt (ε + G ^ 2) := by
    intro i
    rw [← Real.sqrt_mul ht.le]
    apply Real.sqrt_le_sqrt
    nlinarith [hv i, mul_nonneg (sub_nonneg.mpr ht1) hε.le]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hv' i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcoef : 0 ≤ D ^ 2 / (2 * η) + η := by positivity
  have hr := (projected_adagrad_convex_regret_and_rate P hη hε hc hg z hz hdiam hT).2
  have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hcoef) ht.le
  apply hr.trans (hm.trans_eq ?_)
  field_simp
  rw [hs2]

end OptLean4
