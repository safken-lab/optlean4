module

public import OptLean4.SecondOrder.SelfConcordant
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! # Cubic regularization with possibly indefinite Hessians -/

@[expose] public section
namespace OptLean4
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global Lipschitz continuity of the Hessian in operator norm. -/
def HasLipschitzHessian (hess : E → (E →L[ℝ] E)) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y, ‖hess x - hess y‖ ≤ L * ‖x - y‖

/-- Operator-norm Hessian regularity controls every bilinear pairing. -/
theorem HasLipschitzHessian.pairing {hess : E → (E →L[ℝ] E)} {L : ℝ}
    (h : HasLipschitzHessian hess L) (x y u v : E) :
    |inner ℝ u ((hess y - hess x) v)| ≤ ‖u‖ * (L * ‖y - x‖ * ‖v‖) := by
  apply (abs_real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg u)
  exact ((hess y - hess x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h.2 y x) (norm_nonneg v))

/-- The cubic model without the constant objective value. -/
noncomputable def cubicModel (g : E) (H : E →L[ℝ] E) (M : ℝ) (s : E) : ℝ :=
  inner ℝ g s + (1 / 2 : ℝ) * inner ℝ s (H s) + (M / 6) * ‖s‖ ^ 3

/-- An exact globally minimizing cubic-regularized step. -/
def IsCubicStep (g : E) (H : E →L[ℝ] E) (M : ℝ) (s : E) : Prop :=
  ∀ v, cubicModel g H M s ≤ cubicModel g H M v

/-- Global cubic-model minimization implies its true first-order stationarity equation. -/
theorem cubic_model_stationarity {g : E} {H : E →L[ℝ] E} {M : ℝ} {s : E}
    (hsym : ∀ u v, inner ℝ u (H v) = inner ℝ v (H u)) (hs : IsCubicStep g H M s) :
    g + H s + (M / 2 * ‖s‖) • s = 0 := by
  apply ext_inner_right ℝ
  intro v
  have hp : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s
  have hl := (hasDerivAt_const (0 : ℝ) g).inner ℝ hp
  have hq := hp.inner ℝ (H.hasFDerivAt.comp_hasDerivAt 0 hp)
  have hn := (hasFDerivAt_norm_rpow (s + (0 : ℝ) • v)
    (by norm_num : (1 : ℝ) < 3)).comp_hasDerivAt 0 hp
  have hn' : HasDerivAt (fun t : ℝ => ‖s + t • v‖ ^ 3) (3 * ‖s‖ * inner ℝ s v) 0 := by
    norm_num [Function.comp_def] at hn
    exact hn
  have hd : HasDerivAt (fun t : ℝ => cubicModel g H M (s + t • v))
      (inner ℝ g v + (1 / 2 : ℝ) * (inner ℝ s (H v) + inner ℝ v (H s)) +
        (M / 6) * (3 * ‖s‖ * inner ℝ s v)) 0 := by
    convert! (hl.add (hq.const_mul (1 / 2 : ℝ))).add (hn'.const_mul (M / 6)) using 1;
      simp
  have hm : IsLocalMin (fun t : ℝ => cubicModel g H M (s + t • v)) 0 :=
    Filter.Eventually.of_forall (fun t => by simpa using hs (s + t • v))
  have he := hm.hasDerivAt_eq_zero hd
  rw [hsym s v, ← real_inner_comm v (H s)] at he
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left]
  nlinarith only [he]

/-- Comparing a global model minimizer with its negative controls the linear term. -/
theorem cubic_model_linear_nonpos {g : E} {H : E →L[ℝ] E} {M : ℝ} {s : E}
    (hs : IsCubicStep g H M s) : inner ℝ g s ≤ 0 := by
  have hh := hs (-s)
  simp only [cubicModel, map_neg, inner_neg_right, inner_neg_left, neg_neg, norm_neg] at hh
  linarith

/-- A globally minimizing cubic model decreases by a cubic power of the step norm. -/
theorem cubic_model_decrease {g : E} {H : E →L[ℝ] E} {M : ℝ} {s : E}
    (hsym : ∀ u v, inner ℝ u (H v) = inner ℝ v (H u)) (hs : IsCubicStep g H M s) :
    cubicModel g H M s ≤ -(M / 12) * ‖s‖ ^ 3 := by
  have hh := congrArg (fun u => inner ℝ u s) (cubic_model_stationarity hsym hs)
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left] at hh
  rw [← real_inner_comm (H s) s] at hh
  have hl := cubic_model_linear_nonpos hs
  dsimp [cubicModel]
  nlinarith only [hh, hl]

variable [CompleteSpace E]

/-- Lipschitz Hessians imply the sharp cubic Taylor upper bound with coefficient `L / 6`. -/
theorem cubic_taylor_upper {f : E → ℝ} {grad : E → E} {hess : E → (E →L[ℝ] E)} {L : ℝ}
    (h : SecondDerivativeInfo f grad hess) (hL : HasLipschitzHessian hess L) (x s : E) :
    f (x + s) ≤ f x + inner ℝ (grad x) s + (1 / 2 : ℝ) * inner ℝ s (hess x s) +
      (L / 6) * ‖s‖ ^ 3 := by
  have hh := h.taylor_upper x s (a := inner ℝ s (hess x s)) (b := L * ‖s‖ ^ 3) (by
    intro t ht
    have hp := (le_abs_self _).trans (hL.pairing x (x + t • s) s s)
    simp only [sub_apply, inner_sub_right, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hp
    nlinarith only [hp])
  convert hh using 1; ring

/-- The gradient Taylor remainder is quadratic in the step norm. -/
theorem gradient_taylor_remainder {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} {L : ℝ}
    (h : SecondDerivativeInfo f grad hess) (hL : HasLipschitzHessian hess L) (x s : E) :
    ‖grad (x + s) - grad x - hess x s‖ ≤ (L / 2) * ‖s‖ ^ 2 := by
  let r := grad (x + s) - grad x - hess x s
  have hh := h.gradient_remainder_pairing x s r (B := L * ‖r‖ * ‖s‖ ^ 2) (by
    intro t ht
    have hp := (le_abs_self _).trans (hL.pairing x (x + t • s) r s)
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hp
    convert hp using 1; ring)
  change inner ℝ r r ≤ _ at hh
  rw [real_inner_self_eq_norm_sq] at hh
  by_cases hz : ‖r‖ = 0
  · change ‖r‖ ≤ _
    rw [hz]
    exact mul_nonneg (div_nonneg hL.1 (by norm_num)) (sq_nonneg _)
  have hp : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  change ‖r‖ ≤ _
  apply le_of_mul_le_mul_left (a := ‖r‖) ?_ hp
  nlinarith only [hh]

/-- Exact cubic regularization with parameter `L` decreases a nonconvex objective by `L‖s‖³/12`. -/
theorem cubic_newton_descent {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} {L : ℝ}
    (h : SecondDerivativeInfo f grad hess) (hL : HasLipschitzHessian hess L)
    (x s : E) (hs : IsCubicStep (grad x) (hess x) L s) :
    f (x + s) ≤ f x - (L / 12) * ‖s‖ ^ 3 := by
  have ht := cubic_taylor_upper h hL x s
  have hm := cubic_model_decrease (h.symmetric x) hs
  dsimp [cubicModel] at hm
  linarith

/-- Cubic-model stationarity and the Taylor remainder bound control the new gradient. -/
theorem cubic_newton_gradient_bound {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} {L : ℝ}
    (h : SecondDerivativeInfo f grad hess) (hL : HasLipschitzHessian hess L)
    (x s : E) (hs : IsCubicStep (grad x) (hess x) L s) :
    ‖grad (x + s)‖ ≤ L * ‖s‖ ^ 2 := by
  have he := cubic_model_stationarity (h.symmetric x) hs
  have hr := gradient_taylor_remainder h hL x s
  have hv : grad (x + s) = (grad (x + s) - grad x - hess x s) - (L / 2 * ‖s‖) • s := by
    linear_combination (norm := module) he
  have hn := norm_sub_le (grad (x + s) - grad x - hess x s) ((L / 2 * ‖s‖) • s)
  rw [← hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity [hL.1])] at hn
  nlinarith only [hr, hn]

/-- A denominator-free nonconvex stationarity bound equivalent to a gradient-to-the-three-halves
descent estimate with constant `1 / (12 * sqrt L)` when `L > 0`. -/
theorem cubic_newton_stationarity_descent_coarse {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} {L : ℝ}
    (h : SecondDerivativeInfo f grad hess) (hL : HasLipschitzHessian hess L) (hLp : 0 < L)
    (x s : E) (hs : IsCubicStep (grad x) (hess x) L s) :
    f (x + s) ≤ f x ∧ ‖grad (x + s)‖ ^ 3 ≤ 144 * L * (f x - f (x + s)) ^ 2 := by
  have hd := cubic_newton_descent h hL x s hs
  have hg := cubic_newton_gradient_bound h hL x s hs
  have hn : 0 ≤ (L / 12) * ‖s‖ ^ 3 := by positivity
  have hf : f (x + s) ≤ f x := by linarith
  refine ⟨hf, ?_⟩
  have hp := pow_le_pow_left₀ (norm_nonneg (grad (x + s))) hg 3
  have hsq : ((L / 12) * ‖s‖ ^ 3) ^ 2 ≤ (f x - f (x + s)) ^ 2 :=
    pow_le_pow_left₀ hn (by linarith) 2
  have hm := mul_le_mul_of_nonneg_left hsq hLp.le
  nlinarith only [hp, hm]

/-- An affine derivative bound integrated over an arbitrary ordered interval. -/
theorem scalar_derivative_affine_interval {p q : ℝ → ℝ} {a b s t : ℝ}
    (hd : ∀ r, HasDerivAt p (q r) r) (hst : s ≤ t)
    (hb : ∀ r ∈ Ioo s t, q r ≤ a + b * r) :
    p t ≤ p s + a * (t - s) + (b / 2) * (t ^ 2 - s ^ 2) := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr (fun r => (hd r).continuousAt)
  have hφ : Continuous (fun r : ℝ => a + b * r) := by fun_prop
  have hh := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst hc.continuousOn
    (fun r _ => (hd r).hasDerivWithinAt) hφ.integrableOn_Icc hb
  have hi : IntervalIntegrable (fun r : ℝ => b * r) MeasureTheory.volume s t :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id] at hh
  simp only [smul_eq_mul] at hh
  nlinarith only [hh]

/-- Exact integration of a scalar quadratic polynomial. -/
theorem integral_quadratic_polynomial (a b c s t : ℝ) :
    (∫ r in s..t, a + b * r + c * r ^ 2) =
      a * (t - s) + (b / 2) * (t ^ 2 - s ^ 2) + (c / 3) * (t ^ 3 - s ^ 3) := by
  have h₁ : IntervalIntegrable (fun r : ℝ => a + b * r) MeasureTheory.volume s t :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun r : ℝ => c * r ^ 2) MeasureTheory.volume s t :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have h₃ : IntervalIntegrable (fun r : ℝ => b * r) MeasureTheory.volume s t :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_add intervalIntegrable_const h₃,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  ring

/-- Coupling endpoint gradient and objective remainders improves on separate Taylor bounds. -/
theorem scalar_cubic_remainder_tradeoff {f p q : ℝ → ℝ} {a C : ℝ}
    (hf : ∀ t, HasDerivAt f (p t) t) (hp : ∀ t, HasDerivAt p (q t) t)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |q t - a| ≤ C * t) :
    f 1 ≤ f 0 + p 0 + a / 2 + (p 1 - p 0 - a) / 4 + 19 * C / 192 := by
  have hforward (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      p t ≤ p 0 + a * t + (C / 2) * t ^ 2 :=
    scalar_derivative_affine_upper hp ht.1.le (fun r hr => by
      have hh := (abs_le.mp (hb r ⟨hr.1, hr.2.trans ht.2⟩)).2
      linarith)
  have hbackward (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      p t ≤ (p 1 - a + C / 2) + a * t + (-C / 2) * t ^ 2 := by
    have hh := scalar_derivative_affine_interval (fun r => (hp r).neg) ht.2.le
      (a := -a) (b := C) (fun r hr => by
        have hq := (abs_le.mp (hb r ⟨ht.1.trans hr.1, hr.2⟩)).1
        linarith)
    norm_num at hh
    nlinarith only [hh]
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hc₁ : Continuous (fun t : ℝ => p 0 + a * t + (C / 2) * t ^ 2) := by fun_prop
  have hc₂ : Continuous (fun t : ℝ => (p 1 - a + C / 2) + a * t + (-C / 2) * t ^ 2) := by fun_prop
  have hh₁ := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (by norm_num : (0 : ℝ) ≤ 3 / 4) hc.continuousOn
    (fun t _ => (hf t).hasDerivWithinAt) hc₁.integrableOn_Icc
    (fun t ht => hforward t ⟨ht.1, by linarith [ht.2]⟩)
  have hh₂ := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (by norm_num : (3 / 4 : ℝ) ≤ 1) hc.continuousOn
    (fun t _ => (hf t).hasDerivWithinAt) hc₂.integrableOn_Icc
    (fun t ht => hbackward t ⟨by linarith [ht.1], ht.2⟩)
  rw [integral_quadratic_polynomial] at hh₁ hh₂
  norm_num at hh₁ hh₂
  linarith

/-- Lipschitz Hessians couple the cubic objective remainder to the endpoint gradient remainder. -/
theorem cubic_taylor_gradient_tradeoff {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} {L : ℝ}
    (h : SecondDerivativeInfo f grad hess) (hL : HasLipschitzHessian hess L) (x s : E) :
    f (x + s) ≤ f x + inner ℝ (grad x) s + (1 / 2 : ℝ) * inner ℝ s (hess x s) +
      inner ℝ s (grad (x + s) - grad x - hess x s) / 4 + (19 * L / 192) * ‖s‖ ^ 3 := by
  have hf (t : ℝ) : HasDerivAt (fun t : ℝ => f (x + t • s))
      (inner ℝ s (grad (x + t • s))) t := by
    convert! (h.gradient (x + t • s)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const s).const_add x) using 1
    simp [real_inner_comm]
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => inner ℝ s (grad (x + t • s)))
      (inner ℝ s (hess (x + t • s) s)) t := by
    have hd := (h.hessian (x + t • s)).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const s).const_add x)
    simpa using (hasDerivAt_const t s).inner ℝ hd
  have hh := scalar_cubic_remainder_tradeoff hf hp (a := inner ℝ s (hess x s))
    (C := L * ‖s‖ ^ 3) (by
      intro t ht
      have hv := hL.pairing x (x + t • s) s s
      simp only [sub_apply, inner_sub_right, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hv
      convert hv using 1; ring)
  simp only [one_smul, zero_smul, add_zero] at hh
  rw [real_inner_comm (grad x) s] at hh
  simp only [inner_sub_right]
  rw [real_inner_comm (grad x) s]
  nlinarith only [hh]

/-- Cubic Newton's requested three-halves descent coefficient, expressed without square roots:
`‖grad(x+s)‖³ ≤ 18 L (f(x)−f(x+s))²`, together with nonnegative objective decrease. -/
theorem cubic_newton_stationarity_descent {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} {L : ℝ}
    (h : SecondDerivativeInfo f grad hess) (hL : HasLipschitzHessian hess L) (hLp : 0 < L)
    (x s : E) (hs : IsCubicStep (grad x) (hess x) L s) :
    f (x + s) ≤ f x ∧ ‖grad (x + s)‖ ^ 3 ≤ 18 * L * (f x - f (x + s)) ^ 2 := by
  have hf := (cubic_newton_stationarity_descent_coarse h hL hLp x s hs).1
  refine ⟨hf, ?_⟩
  let r := grad (x + s) - grad x - hess x s
  let A := L * ‖s‖ ^ 2
  let B := ‖grad (x + s)‖
  let D := f x - f (x + s)
  have hD : 0 ≤ D := sub_nonneg.mpr hf
  have ht := cubic_taylor_gradient_tradeoff h hL x s
  have he := cubic_model_stationarity (h.symmetric x) hs
  have he' := congrArg (fun v => inner ℝ v s) he
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_zero_left] at he'
  rw [← real_inner_comm (hess x s) s] at he'
  have hl := cubic_model_linear_nonpos hs
  have hdec : 29 * L * ‖s‖ ^ 3 - 48 * inner ℝ s r ≤ 192 * D := by
    dsimp [r, D]
    nlinarith only [ht, he', hl]
  have hv : grad (x + s) = r - (L / 2 * ‖s‖) • s := by
    dsimp [r]
    linear_combination (norm := module) he
  have hr := gradient_taylor_remainder h hL x s
  have hrs : ‖r‖ ^ 2 ≤ ((L / 2) * ‖s‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hnorm : B ^ 2 ≤ (L ^ 2 / 2) * ‖s‖ ^ 4 - L * ‖s‖ * inner ℝ s r := by
    dsimp [B]
    rw [hv, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inner_smul_right, real_inner_comm s r]
    nlinarith only [hrs]
  have hdm := mul_le_mul_of_nonneg_left hdec (mul_nonneg hLp.le (norm_nonneg s))
  have htrade : 5 * A ^ 2 + 48 * B ^ 2 ≤ 192 * L * ‖s‖ * D := by
    dsimp [A]
    nlinarith only [hdm, hnorm]
  have hsq := pow_le_pow_left₀ (show 0 ≤ 5 * A ^ 2 + 48 * B ^ 2 by positivity) htrade 2
  have hsos : 2048 * A * B ^ 3 ≤ (5 * A ^ 2 + 48 * B ^ 2) ^ 2 := by
    nlinarith only [sq_nonneg ((64 / 3 : ℝ) * A * B - 48 * B ^ 2),
      sq_nonneg (A * B), sq_nonneg (A ^ 2)]
  by_cases hz : ‖s‖ = 0
  · have hg := cubic_newton_gradient_bound h hL x s hs
    rw [hz] at hg
    have hg0 : ‖grad (x + s)‖ = 0 := by nlinarith [norm_nonneg (grad (x + s))]
    rw [hg0, zero_pow (by decide : 3 ≠ 0)]
    positivity
  have hAp : 0 < A := mul_pos hLp (sq_pos_of_ne_zero hz)
  have heq : (192 * L * ‖s‖ * D) ^ 2 = 2048 * A * (18 * L * D ^ 2) := by
    dsimp [A]
    ring
  rw [heq] at hsq
  change B ^ 3 ≤ 18 * L * D ^ 2
  exact le_of_mul_le_mul_left (hsos.trans hsq) (by positivity : 0 < 2048 * A)

/-- The requested nonconvex cubic descent bound with coefficient `1 / (6 * sqrt (L / 2))`. -/
theorem cubic_newton_gradient_descent {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} {L : ℝ}
    (h : SecondDerivativeInfo f grad hess) (hL : HasLipschitzHessian hess L) (hLp : 0 < L)
    (x s : E) (hs : IsCubicStep (grad x) (hess x) L s) :
    f (x + s) ≤ f x - (1 / (6 * Real.sqrt (L / 2))) * ‖grad (x + s)‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨hf, hg⟩ := cubic_newton_stationarity_descent h hL hLp x s hs
  have hp : 0 < 6 * Real.sqrt (L / 2) := by positivity
  have he : (6 * Real.sqrt (L / 2)) ^ 2 = 18 * L := by
    nlinarith [Real.sq_sqrt (show 0 ≤ L / 2 by positivity)]
  have hn : 0 ≤ ‖grad (x + s)‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hpow : (‖grad (x + s)‖ ^ (3 / 2 : ℝ)) ^ 2 = ‖grad (x + s)‖ ^ 3 := by
    calc
      (‖grad (x + s)‖ ^ (3 / 2 : ℝ)) ^ 2 = (‖grad (x + s)‖ ^ (3 / 2 : ℝ)) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = ‖grad (x + s)‖ ^ ((3 / 2 : ℝ) * 2) := (Real.rpow_mul (norm_nonneg _) _ _).symm
      _ = ‖grad (x + s)‖ ^ 3 := by norm_num
  have hb : ‖grad (x + s)‖ ^ (3 / 2 : ℝ) ≤
      (6 * Real.sqrt (L / 2)) * (f x - f (x + s)) := by
    apply (sq_le_sq₀ hn (mul_nonneg hp.le (sub_nonneg.mpr hf))).mp
    rw [hpow, mul_pow, he]
    exact hg
  have hh := (div_le_iff₀ hp).mpr (by simpa [mul_comm] using hb)
  have hh' : (1 / (6 * Real.sqrt (L / 2))) * ‖grad (x + s)‖ ^ (3 / 2 : ℝ) ≤ f x - f (x + s) := by
    simpa [div_eq_mul_inv, mul_comm] using hh
  linarith

/-- Global `O(T^(-2/3))` stationarity rate for cubic-regularized Newton on a lower-bounded
objective: telescoping `cubic_newton_gradient_descent` over `T > 0` steps bounds the minimum
`‖grad (X (k + 1))‖^(3/2)` by `6 * √(L / 2) * (f (X 0) - f_star) / T`. -/
theorem cubic_newton_global_rate {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} {L f_star : ℝ}
    (h : SecondDerivativeInfo f grad hess) (hL : HasLipschitzHessian hess L) (hLp : 0 < L)
    (hlower : ∀ x, f_star ≤ f x)
    (X S : ℕ → E) (hstep : ∀ k, X (k + 1) = X k + S k)
    (hcubic : ∀ k, IsCubicStep (grad (X k)) (hess (X k)) L (S k))
    {T : ℕ} (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun k => ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ)) ≤
      6 * Real.sqrt (L / 2) * (f (X 0) - f_star) / T := by
  have hp : 0 < 6 * Real.sqrt (L / 2) := by positivity
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have htel (N : ℕ) :
      (1 / (6 * Real.sqrt (L / 2))) *
          (∑ k ∈ Finset.range N, ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ)) ≤
        f (X 0) - f (X N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hd := cubic_newton_gradient_descent h hL hLp (X N) (S N) (hcubic N)
      rw [← hstep N] at hd
      linarith
  have hmin : (T : ℝ) * (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun k => ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ)) ≤
      ∑ k ∈ Finset.range T, ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ) := by
    calc
      (T : ℝ) * (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun k => ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ)) =
          ∑ _k ∈ Finset.range T, (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun k => ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ)) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => Finset.inf'_le _ hk
  have hTtel := htel T
  have hlow := hlower (X T)
  have hmul := mul_le_mul_of_nonneg_left hmin (one_div_nonneg.mpr hp.le)
  have hcomb : (1 / (6 * Real.sqrt (L / 2))) * ((T : ℝ) *
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun k => ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ))) ≤ f (X 0) - f_star := by
    linarith
  apply (le_div_iff₀ hTp).mpr
  have hmul2 := mul_le_mul_of_nonneg_left hcomb hp.le
  have hcancel : (6 * Real.sqrt (L / 2)) * ((1 / (6 * Real.sqrt (L / 2))) *
      ((T : ℝ) * (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun k => ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ)))) =
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun k => ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ)) * T := by
    field_simp
  linarith

/-- Global `O(ε^(-3/2))` first-order iteration complexity for cubic-regularized Newton
(Nesterov–Polyak): after `T ≥ 6 * √(L / 2) * (f (X 0) - f_star) / ε^(3/2)` iterations,
at least one iterate `X (k + 1)` (`k < T`) has `‖grad (X (k + 1))‖ ≤ ε`. -/
theorem cubic_newton_complexity {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} {L f_star ε : ℝ}
    (h : SecondDerivativeInfo f grad hess) (hL : HasLipschitzHessian hess L) (hLp : 0 < L)
    (hε : 0 < ε) (hlower : ∀ x, f_star ≤ f x)
    (X S : ℕ → E) (hstep : ∀ k, X (k + 1) = X k + S k)
    (hcubic : ∀ k, IsCubicStep (grad (X k)) (hess (X k)) L (S k))
    {T : ℕ} (hT : 0 < T)
    (hbudget : 6 * Real.sqrt (L / 2) * (f (X 0) - f_star) / ε ^ (3 / 2 : ℝ) ≤ T) :
    ∃ k < T, ‖grad (X (k + 1))‖ ≤ ε := by
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hεp : 0 < ε ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
  have hrate := cubic_newton_global_rate h hL hLp hlower X S hstep hcubic hT
  have hle_eps : 6 * Real.sqrt (L / 2) * (f (X 0) - f_star) / T ≤ ε ^ (3 / 2 : ℝ) := by
    rw [div_le_iff₀ hTp]
    have h1 := (div_le_iff₀ hεp).mp hbudget
    linarith
  have hinf_le : (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
      (fun k => ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ)) ≤ ε ^ (3 / 2 : ℝ) :=
    hrate.trans hle_eps
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_iff.mpr hT.ne') (fun k => ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ))
  refine ⟨k, Finset.mem_range.mp hk_mem, ?_⟩
  rw [hk_eq] at hinf_le
  by_contra hgt
  push Not at hgt
  have hpow : ε ^ (3 / 2 : ℝ) < ‖grad (X (k + 1))‖ ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow hε.le hgt (by norm_num : (0 : ℝ) < 3 / 2)
  linarith

end OptLean4
