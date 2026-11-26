module

public import OptLean4.Deterministic.GradDescent
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! # Hessians and self-concordant Newton geometry

The self-concordance interface uses local Hessian comparison estimates. These are
analytic regularity assumptions, not assumptions about optimization trajectories.
-/

@[expose] public section
namespace OptLean4
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Actual first and second derivatives with a symmetric, possibly indefinite Hessian. -/
structure SecondDerivativeInfo (f : E → ℝ) (grad : E → E)
    (hess : E → (E →L[ℝ] E)) : Prop where
  /-- The proposed gradient is the actual gradient. -/
  gradient : ∀ x, HasGradientAt f (grad x) x
  /-- The proposed Hessian differentiates the gradient. -/
  hessian : ∀ x, HasFDerivAt grad (hess x) x
  /-- Hessian symmetry in the ambient inner product. -/
  symmetric : ∀ x u v, inner ℝ u (hess x v) = inner ℝ v (hess x u)

/-- Second derivative information for convex local Hessian geometry. -/
structure HessianInfo (f : E → ℝ) (grad : E → E)
    (hess : E → (E →L[ℝ] E)) : Prop extends SecondDerivativeInfo f grad hess where
  /-- The Hessian quadratic form is positive semidefinite. -/
  positive : ∀ x v, 0 ≤ inner ℝ v (hess x v)

/-- The Hessian quadratic form at the base point. -/
noncomputable def localNormSq (hess : E → (E →L[ℝ] E)) (x v : E) : ℝ :=
  inner ℝ v (hess x v)

/-- The local Hessian seminorm; positive definiteness is not implicit. -/
noncomputable def localNorm (hess : E → (E →L[ℝ] E)) (x v : E) : ℝ :=
  Real.sqrt (localNormSq hess x v)

/-- The square of the local seminorm recovers the nonnegative Hessian form. -/
theorem localNorm_sq {f : E → ℝ} {grad : E → E} {hess : E → (E →L[ℝ] E)}
    (h : HessianInfo f grad hess) (x v : E) :
    localNorm hess x v ^ 2 = localNormSq hess x v := Real.sq_sqrt (h.positive x v)

omit [CompleteSpace E] in
/-- Local Hessian seminorms are nonnegative. -/
theorem localNorm_nonneg (hess : E → (E →L[ℝ] E)) (x v : E) :
    0 ≤ localNorm hess x v := Real.sqrt_nonneg _

omit [CompleteSpace E] in
/-- The local quadratic form is homogeneous of degree two. -/
theorem localNormSq_smul (hess : E → (E →L[ℝ] E)) (x v : E) (a : ℝ) :
    localNormSq hess x (a • v) = a ^ 2 * localNormSq hess x v := by
  simp only [localNormSq, map_smul, real_inner_smul_left, inner_smul_right]
  ring

omit [CompleteSpace E] in
/-- The local seminorm is absolutely homogeneous. -/
theorem localNorm_smul (hess : E → (E →L[ℝ] E)) (x v : E) (a : ℝ) :
    localNorm hess x (a • v) = |a| * localNorm hess x v := by
  rw [localNorm, localNormSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  rfl

/-- Self-concordant local Hessian comparisons, stated directly in quadratic and bilinear forms.
The segment variation bound is a convenient consequence of the usual relative Hessian estimate.
This interface does not claim a formal equivalence with a third-derivative definition. -/
structure IsSelfConcordant (f : E → ℝ) (grad : E → E)
    (hess : E → (E →L[ℝ] E)) : Prop extends HessianInfo f grad hess where
  /-- Lower Hessian comparison throughout the unit local ball. -/
  lower : ∀ x s, localNorm hess x s < 1 → ∀ v,
    (1 - localNorm hess x s) ^ 2 * localNormSq hess x v ≤ localNormSq hess (x + s) v
  /-- Uniform upper Hessian comparison along each local segment. -/
  upper : ∀ x s, localNorm hess x s < 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ v,
    localNormSq hess (x + t • s) v ≤
      localNormSq hess x v / (1 - localNorm hess x s) ^ 2
  /-- Bilinear Hessian variation along a local segment. -/
  variation : ∀ x s, localNorm hess x s < 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v,
    |inner ℝ u ((hess (x + t • s) - hess x) v)| ≤
      (2 * t * localNorm hess x s / (1 - localNorm hess x s) ^ 2) *
        localNorm hess x u * localNorm hess x v

/-- An upper bound on a scalar derivative integrates to a linear-plus-quadratic bound. -/
theorem scalar_derivative_affine_upper {p q : ℝ → ℝ} {a b t : ℝ}
    (hd : ∀ r, HasDerivAt p (q r) r) (ht : 0 ≤ t)
    (hb : ∀ r ∈ Ioo (0 : ℝ) t, q r ≤ a + b * r) :
    p t ≤ p 0 + a * t + (b / 2) * t ^ 2 := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr (fun r => (hd r).continuousAt)
  have hφ : Continuous (fun r : ℝ => a + b * r) := by fun_prop
  have hh := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht hc.continuousOn
    (fun r _ => (hd r).hasDerivWithinAt) hφ.integrableOn_Icc hb
  have he : (∫ r in (0 : ℝ)..t, a + b * r) = a * t + (b / 2) * t ^ 2 := by
    have hi : IntervalIntegrable (fun r : ℝ => b * r) MeasureTheory.volume 0 t :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, smul_eq_mul, zero_pow (by decide : 2 ≠ 0)]
    ring
  rw [he] at hh
  linarith

/-- A scalar second derivative bounded by an affine function gives a cubic Taylor upper bound. -/
theorem scalar_second_derivative_upper {f p q : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t, HasDerivAt f (p t) t) (hp : ∀ t, HasDerivAt p (q t) t)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, q t ≤ a + b * t) :
    f 1 ≤ f 0 + p 0 + a / 2 + b / 6 := by
  have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      p t ≤ p 0 + a * t + (b / 2) * t ^ 2 :=
    scalar_derivative_affine_upper hp ht.1.le (fun r hr => hb r ⟨hr.1, hr.2.trans ht.2⟩)
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hφ : Continuous (fun t : ℝ => p 0 + a * t + (b / 2) * t ^ 2) := by fun_prop
  have hh := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn
    (fun t _ => (hf t).hasDerivWithinAt) hφ.integrableOn_Icc hbound
  have he : (∫ t in (0 : ℝ)..1, p 0 + a * t + (b / 2) * t ^ 2) = p 0 + a / 2 + b / 6 := by
    have hi₁ : IntervalIntegrable (fun t : ℝ => p 0 + a * t) MeasureTheory.volume 0 1 :=
      (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hi₂ : IntervalIntegrable (fun t : ℝ => (b / 2) * t ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
    have hi₃ : IntervalIntegrable (fun t : ℝ => a * t) MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi₁ hi₂,
      intervalIntegral.integral_add intervalIntegrable_const hi₃,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
    ring
  rw [he] at hh
  linarith

/-- Integrating the actual Hessian along a segment proves the corresponding Taylor upper bound. -/
theorem SecondDerivativeInfo.taylor_upper {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : SecondDerivativeInfo f grad hess) (x s : E) {a b : ℝ}
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, inner ℝ s (hess (x + t • s) s) ≤ a + b * t) :
    f (x + s) ≤ f x + inner ℝ (grad x) s + a / 2 + b / 6 := by
  have hf (t : ℝ) : HasDerivAt (fun t : ℝ => f (x + t • s))
      (inner ℝ (grad (x + t • s)) s) t := by
    convert! (h.gradient (x + t • s)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const s).const_add x) using 1
    simp
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => inner ℝ (grad (x + t • s)) s)
      (inner ℝ s (hess (x + t • s) s)) t := by
    have hd := (h.hessian (x + t • s)).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const s).const_add x)
    simpa [real_inner_comm s] using hd.inner ℝ (hasDerivAt_const t s)
  simpa using scalar_second_derivative_upper hf hp hb

/-- Local self-concordant Hessian bounds imply a local quadratic upper model. -/
theorem IsSelfConcordant.local_upper {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : IsSelfConcordant f grad hess) (x s : E)
    (hs : localNorm hess x s < 1) :
    f (x + s) ≤ f x + inner ℝ (grad x) s +
      localNormSq hess x s / (2 * (1 - localNorm hess x s) ^ 2) := by
  have hh := h.toSecondDerivativeInfo.taylor_upper x s (b := 0)
    (fun t ht => by simpa [localNormSq] using h.upper x s hs t ⟨ht.1.le, ht.2.le⟩ s)
  simpa [localNormSq, div_div, mul_comm] using hh

/-- Integrating Hessian variation bounds a scalar pairing of the gradient Taylor remainder. -/
theorem SecondDerivativeInfo.gradient_remainder_pairing {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : SecondDerivativeInfo f grad hess)
    (x s v : E) {B : ℝ}
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, inner ℝ v ((hess (x + t • s) - hess x) s) ≤ B * t) :
    inner ℝ v (grad (x + s) - grad x - hess x s) ≤ B / 2 := by
  have hd (t : ℝ) : HasDerivAt
      (fun t : ℝ => inner ℝ v (grad (x + t • s) - grad x - t • hess x s))
      (inner ℝ v ((hess (x + t • s) - hess x) s)) t := by
    have hg := (h.hessian (x + t • s)).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const s).const_add x)
    simpa using (hasDerivAt_const t v).inner ℝ
      ((hg.sub_const (grad x)).sub ((hasDerivAt_id t).smul_const (hess x s)))
  have hh := scalar_derivative_affine_upper hd (by norm_num : (0 : ℝ) ≤ 1)
    (a := 0) (b := B) (by simpa using hb)
  simpa using hh

/-- A Newton direction solves the actual Hessian equation. Existence is not implicit. -/
def IsNewtonDirection (grad : E → E) (hess : E → (E →L[ℝ] E)) (x d : E) : Prop :=
  hess x d = -grad x

omit [CompleteSpace E] in
/-- A conservative damped Newton update that stays strictly inside the local unit ball. -/
noncomputable def dampedNewtonStep (hess : E → (E →L[ℝ] E)) (x d : E) : E :=
  x + (1 / (1 + 2 * localNorm hess x d)) • d

/-- Newton's equation identifies the directional decrease with the squared decrement. -/
theorem newton_direction_pairing {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : HessianInfo f grad hess) {x d : E}
    (hd : IsNewtonDirection grad hess x d) :
    inner ℝ (grad x) d = -(localNorm hess x d ^ 2) := by
  rw [localNorm_sq h, localNormSq, hd, inner_neg_right, neg_neg, real_inner_comm]

/-- Conservative damping gives an explicit positive decrease in the squared Newton decrement. -/
theorem damped_newton_descent {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : IsSelfConcordant f grad hess) {x d : E}
    (hd : IsNewtonDirection grad hess x d) :
    f (dampedNewtonStep hess x d) ≤
      f x - localNorm hess x d ^ 2 / (2 * (1 + 2 * localNorm hess x d)) := by
  let δ := localNorm hess x d
  have hδ : 0 ≤ δ := localNorm_nonneg _ _ _
  have hp : 0 < 1 + 2 * δ := by positivity
  have hp' : 0 < 1 + δ := by positivity
  have hα : 0 < 1 / (1 + 2 * δ) := one_div_pos.mpr hp
  have hr : localNorm hess x ((1 / (1 + 2 * δ)) • d) = δ / (1 + 2 * δ) := by
    rw [localNorm_smul, abs_of_pos hα]
    dsimp [δ]
    ring
  have hrs : localNorm hess x ((1 / (1 + 2 * δ)) • d) < 1 := by
    rw [hr]
    apply (div_lt_one hp).mpr
    linarith
  have hh := h.local_upper x ((1 / (1 + 2 * δ)) • d) hrs
  rw [inner_smul_right, newton_direction_pairing h.toHessianInfo hd,
    localNormSq_smul, ← localNorm_sq h.toHessianInfo, hr] at hh
  have he : (1 / (1 + 2 * δ)) ^ 2 * δ ^ 2 /
      (2 * (1 - δ / (1 + 2 * δ)) ^ 2) = δ ^ 2 / (2 * (1 + δ) ^ 2) := by
    have hsimp : 1 - δ / (1 + 2 * δ) = (1 + δ) / (1 + 2 * δ) := by
      field_simp
      ring
    rw [hsimp, div_pow]
    field_simp
  change f (dampedNewtonStep hess x d) ≤ _ at hh
  change f (dampedNewtonStep hess x d) ≤ f x - δ ^ 2 / (2 * (1 + 2 * δ))
  change f (dampedNewtonStep hess x d) ≤ f x + (1 / (1 + 2 * δ)) * (-δ ^ 2) +
    (1 / (1 + 2 * δ)) ^ 2 * δ ^ 2 / (2 * (1 - δ / (1 + 2 * δ)) ^ 2) at hh
  rw [he] at hh
  have hb : δ ^ 2 / (2 * (1 + δ) ^ 2) ≤ δ ^ 2 / (2 * (1 + 2 * δ)) :=
    div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by nlinarith [sq_nonneg δ])
  have hi : (1 / (1 + 2 * δ)) * δ ^ 2 = 2 * (δ ^ 2 / (2 * (1 + 2 * δ))) := by
    field_simp
  nlinarith only [hh, hb, hi]

/-- Self-concordant Hessian variation bounds the gradient remainder in the local dual pairing. -/
theorem IsSelfConcordant.gradient_remainder {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : IsSelfConcordant f grad hess) (x s v : E)
    (hs : localNorm hess x s < 1) :
    inner ℝ v (grad (x + s) - grad x - hess x s) ≤
      localNorm hess x v * localNorm hess x s ^ 2 / (1 - localNorm hess x s) ^ 2 := by
  have hh := h.toSecondDerivativeInfo.gradient_remainder_pairing x s v
    (B := 2 * localNorm hess x v * localNorm hess x s ^ 2 /
      (1 - localNorm hess x s) ^ 2) (by
      intro t ht
      have hv := (le_abs_self _).trans (h.variation x s hs t ⟨ht.1.le, ht.2.le⟩ v s)
      convert hv using 1; ring)
  convert hh using 1; ring

/-- A full Newton step has a quadratic decrement estimate inside the unit local ball.
The cubic denominator is a conservative consequence of the segment variation bound. -/
theorem newton_decrement_quadratic {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : IsSelfConcordant f grad hess) {x d d' : E}
    (hd : IsNewtonDirection grad hess x d) (hd' : IsNewtonDirection grad hess (x + d) d')
    (hs : localNorm hess x d < 1) :
    localNorm hess (x + d) d' ≤ localNorm hess x d ^ 2 / (1 - localNorm hess x d) ^ 3 := by
  let δ := localNorm hess x d
  let ε := localNorm hess (x + d) d'
  let u := localNorm hess x d'
  have hδ : 0 ≤ δ := localNorm_nonneg _ _ _
  have hε : 0 ≤ ε := localNorm_nonneg _ _ _
  have hu : 0 ≤ u := localNorm_nonneg _ _ _
  have hp : 0 < 1 - δ := sub_pos.mpr hs
  have hn : localNorm hess x (-d') = u := by
    simpa using localNorm_smul hess x d' (-1)
  have hr := h.gradient_remainder x d (-d') hs
  rw [hd, sub_neg_eq_add, sub_add_cancel, inner_neg_left] at hr
  have he : -inner ℝ d' (grad (x + d)) = ε ^ 2 := by
    dsimp [ε]
    rw [localNorm_sq h.toHessianInfo, localNormSq, hd', inner_neg_right]
  rw [he, hn] at hr
  have hl := h.lower x d hs d'
  rw [← localNorm_sq h.toHessianInfo, ← localNorm_sq h.toHessianInfo] at hl
  have hlu : (1 - δ) * u ≤ ε := by
    apply (sq_le_sq₀ (mul_nonneg hp.le hu) hε).mp
    simpa [mul_pow, δ, u, ε] using hl
  have hb : 0 ≤ δ ^ 2 / (1 - δ) ^ 2 := by positivity
  have hr' : ε ^ 2 ≤ u * (δ ^ 2 / (1 - δ) ^ 2) := by simpa [δ, div_eq_mul_inv, mul_assoc] using hr
  have h₁ := mul_le_mul_of_nonneg_left hr' hp.le
  have h₂ := mul_le_mul_of_nonneg_right hlu hb
  by_cases hz : ε = 0
  · change ε ≤ _
    rw [hz]
    positivity
  have hεp : 0 < ε := lt_of_le_of_ne hε (Ne.symm hz)
  have hc : (1 - δ) * ε ≤ δ ^ 2 / (1 - δ) ^ 2 := by
    apply le_of_mul_le_mul_right (a := ε) ?_ hεp
    nlinarith only [h₁, h₂]
  change ε ≤ δ ^ 2 / (1 - δ) ^ 3
  have hh : ε ≤ (δ ^ 2 / (1 - δ) ^ 2) / (1 - δ) :=
    (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hc)
  simpa [div_div, pow_succ] using hh

/-- In a quarter-unit local ball, a full Newton step reduces the decrement quadratically. -/
theorem newton_decrement_quarter_ball {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : IsSelfConcordant f grad hess) {x d d' : E}
    (hd : IsNewtonDirection grad hess x d) (hd' : IsNewtonDirection grad hess (x + d) d')
    (hs : localNorm hess x d ≤ 1 / 4) :
    localNorm hess (x + d) d' ≤ 3 * localNorm hess x d ^ 2 := by
  have hδ := localNorm_nonneg hess x d
  have hp : 0 < 1 - localNorm hess x d := by linarith
  have hh := newton_decrement_quadratic h hd hd' (by linarith)
  apply hh.trans
  apply (div_le_iff₀ (pow_pos hp 3)).mpr
  have hb : (3 / 4 : ℝ) ^ 3 ≤ (1 - localNorm hess x d) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hm := mul_le_mul_of_nonneg_right hb (sq_nonneg (localNorm hess x d))
  nlinarith [sq_nonneg (localNorm hess x d)]

/-- Constant positive-semidefinite Hessians satisfy the local comparison interface. -/
theorem isSelfConcordant_of_constant_hessian {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : HessianInfo f grad hess)
    (hc : ∀ x y, hess x = hess y) : IsSelfConcordant f grad hess := by
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x s hs v
    have hr := localNorm_nonneg hess x s
    have hq : (1 - localNorm hess x s) ^ 2 ≤ 1 := by nlinarith
    have hn : 0 ≤ localNormSq hess x v := h.positive x v
    have he : localNormSq hess (x + s) v = localNormSq hess x v := by
      simp only [localNormSq, hc (x + s) x]
    rw [he]
    simpa using mul_le_mul_of_nonneg_right hq hn
  · intro x s hs t _ v
    have hr := localNorm_nonneg hess x s
    have hp : 0 < (1 - localNorm hess x s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs)
    have hq : (1 - localNorm hess x s) ^ 2 ≤ 1 := by nlinarith
    have hn : 0 ≤ localNormSq hess x v := h.positive x v
    have he : localNormSq hess (x + t • s) v = localNormSq hess x v := by
      simp only [localNormSq, hc (x + t • s) x]
    rw [he]
    apply (le_div_iff₀ hp).mpr
    simpa using mul_le_mul_of_nonneg_left hq hn
  · intro x s hs t ht u v
    rw [hc (x + t • s) x, sub_self]
    simp only [zero_apply, inner_zero_right, abs_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) ht.1) (localNorm_nonneg _ _ _)) (sq_nonneg _))
      (localNorm_nonneg _ _ _)) (localNorm_nonneg _ _ _)

/-- Repeated full Newton updates stay in the quarter-unit ball; their decrements converge to zero
and satisfy the quadratic estimate at every iteration. -/
theorem newton_local_convergence {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : IsSelfConcordant f grad hess)
    (X D : ℕ → E) (hd : ∀ k, IsNewtonDirection grad hess (X k) (D k))
    (hx : ∀ k, X (k + 1) = X k + D k) (h₀ : localNorm hess (X 0) (D 0) ≤ 1 / 4) :
    (∀ k, localNorm hess (X k) (D k) ≤ (3 / 4 : ℝ) ^ k * localNorm hess (X 0) (D 0)) ∧
    (∀ k, localNorm hess (X (k + 1)) (D (k + 1)) ≤ 3 * localNorm hess (X k) (D k) ^ 2) ∧
    Filter.Tendsto (fun k => localNorm hess (X k) (D k)) Filter.atTop (nhds 0) := by
  let δ := fun k => localNorm hess (X k) (D k)
  have hp (k : ℕ) : 0 ≤ δ k := localNorm_nonneg _ _ _
  have hstep (k : ℕ) (hk : δ k ≤ 1 / 4) : δ (k + 1) ≤ 3 * δ k ^ 2 := by
    have hn : IsNewtonDirection grad hess (X k + D k) (D (k + 1)) := by
      rw [← hx k]
      exact hd (k + 1)
    simpa only [δ, hx k] using newton_decrement_quarter_ball h (hd k) hn hk
  have hb : ∀ k, δ k ≤ (3 / 4 : ℝ) ^ k * δ 0 ∧ δ k ≤ 1 / 4 := by
    intro k
    induction k with
    | zero => simpa using h₀
    | succ k ih =>
      have hh := hstep k ih.2
      have hq : δ (k + 1) ≤ (3 / 4) * δ k := by
        have hn := mul_nonneg (hp k) (sub_nonneg.mpr ih.2)
        nlinarith only [hh, hn]
      refine ⟨?_, ?_⟩
      · calc
          δ (k + 1) ≤ (3 / 4) * δ k := hq
          _ ≤ (3 / 4) * ((3 / 4 : ℝ) ^ k * δ 0) :=
            mul_le_mul_of_nonneg_left ih.1 (by norm_num)
          _ = (3 / 4 : ℝ) ^ (k + 1) * δ 0 := by rw [pow_succ]; ring
      · linarith [ih.2]
  refine ⟨fun k => (hb k).1, fun k => hstep k (hb k).2, ?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).mul_const (δ 0)
  exact squeeze_zero hp (fun k => (hb k).1) (by simpa using ht)

/-- Integrating a rational Hessian bound gives the corresponding first-derivative bound. -/
theorem scalar_derivative_rational_upper {p q : ℝ → ℝ} {r : ℝ}
    (hd : ∀ t, HasDerivAt p (q t) t) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ≤ r ^ 2 / (1 - r * t) ^ 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    p t ≤ p 0 + r ^ 2 * t / (1 - r * t) := by
  let F := fun u => p 0 + r ^ 2 * u / (1 - r * u) - p u
  have hden (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < 1 - r * u := by
    have hh := mul_le_mul_of_nonneg_left hu.2 hr
    nlinarith
  have hF (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (r ^ 2 / (1 - r * u) ^ 2 - q u) u := by
    have hh := (((hasDerivAt_id u).const_mul (r ^ 2)).div
      ((hasDerivAt_const u 1).sub ((hasDerivAt_id u).const_mul r)) (ne_of_gt (hden u hu)))
    convert! (hh.const_add (p 0)).sub (hd u) using 1
    simp only [Pi.sub_apply, id_eq]
    ring
  have hm : MonotoneOn F (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun u hu => (hF u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hF u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => sub_nonneg.mpr (hq u (interior_subset hu)))
  have hh := hm (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) ht ht.1
  simp only [F, mul_zero, sub_zero, zero_div, add_zero, sub_self] at hh
  linarith

/-- Using the Hessian bound at each intermediate radius improves the local quadratic model
from a squared denominator to a single denominator. -/
theorem IsSelfConcordant.local_upper_standard {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : IsSelfConcordant f grad hess) (x s : E)
    (hs : localNorm hess x s < 1) :
    f (x + s) ≤ f x + inner ℝ (grad x) s +
      localNorm hess x s ^ 2 / (2 * (1 - localNorm hess x s)) := by
  let r := localNorm hess x s
  have hr : 0 ≤ r := localNorm_nonneg _ _ _
  have hf (t : ℝ) : HasDerivAt (fun t : ℝ => f (x + t • s))
      (inner ℝ (grad (x + t • s)) s) t := by
    convert! (h.gradient (x + t • s)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const s).const_add x) using 1
    simp
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => inner ℝ (grad (x + t • s)) s)
      (inner ℝ s (hess (x + t • s) s)) t := by
    have hd := (h.hessian (x + t • s)).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const s).const_add x)
    simpa [real_inner_comm s] using hd.inner ℝ (hasDerivAt_const t s)
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      inner ℝ s (hess (x + t • s) s) ≤ r ^ 2 / (1 - r * t) ^ 2 := by
    have he : localNorm hess x (t • s) = t * r := by
      rw [localNorm_smul, abs_of_nonneg ht.1]
    have htr : localNorm hess x (t • s) < 1 := by
      rw [he]
      have hh := mul_le_mul_of_nonneg_right ht.2 hr
      change r < 1 at hs
      nlinarith
    have hh := h.upper x (t • s) htr 1 (by constructor <;> norm_num) s
    have heq : localNormSq hess x s = r ^ 2 := (localNorm_sq h.toHessianInfo x s).symm
    rw [he, heq] at hh
    simpa only [one_smul, localNormSq, r, mul_comm] using hh
  have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      inner ℝ (grad (x + t • s)) s ≤ inner ℝ (grad x) s + (r ^ 2 / (1 - r)) * t := by
    have hh := scalar_derivative_rational_upper hp hr hs hq ⟨ht.1.le, ht.2.le⟩
    have hden : 1 - r ≤ 1 - r * t := by nlinarith [mul_nonneg hr (sub_nonneg.mpr ht.2.le)]
    have hi := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg r) ht.1.le)
      (sub_pos.mpr hs) hden
    simp only [zero_smul, add_zero] at hh
    have he : r ^ 2 * t / (1 - r) = (r ^ 2 / (1 - r)) * t := by ring
    rw [he] at hi
    linarith
  have hh := scalar_derivative_affine_upper hf (by norm_num : (0 : ℝ) ≤ 1) hbound
  simpa [r, div_div, mul_comm] using hh

omit [CompleteSpace E] in
/-- The standard self-concordant Newton damping `1 / (1 + δ)`. -/
noncomputable def standardDampedNewtonStep (hess : E → (E →L[ℝ] E)) (x d : E) : E :=
  x + (1 / (1 + localNorm hess x d)) • d

/-- Standard Newton damping decreases the objective by at least `δ² / (2(1+δ))`.
The logarithmic sharp paper bound is stronger; this estimate uses the same update. -/
theorem standard_damped_newton_descent {f : E → ℝ} {grad : E → E}
    {hess : E → (E →L[ℝ] E)} (h : IsSelfConcordant f grad hess) {x d : E}
    (hd : IsNewtonDirection grad hess x d) :
    f (standardDampedNewtonStep hess x d) ≤
      f x - localNorm hess x d ^ 2 / (2 * (1 + localNorm hess x d)) := by
  let δ := localNorm hess x d
  have hδ : 0 ≤ δ := localNorm_nonneg _ _ _
  have hp : 0 < 1 + δ := by positivity
  have hr : localNorm hess x ((1 / (1 + δ)) • d) = δ / (1 + δ) := by
    rw [localNorm_smul, abs_of_pos (one_div_pos.mpr hp)]
    change (1 / (1 + δ)) * δ = δ / (1 + δ)
    ring
  have hs : localNorm hess x ((1 / (1 + δ)) • d) < 1 := by
    rw [hr]
    exact (div_lt_one hp).mpr (by linarith)
  have hh := h.local_upper_standard x ((1 / (1 + δ)) • d) hs
  rw [inner_smul_right, newton_direction_pairing h.toHessianInfo hd, hr] at hh
  have he : 1 - δ / (1 + δ) = 1 / (1 + δ) := by field_simp; ring
  have hq : (δ / (1 + δ)) ^ 2 / (2 * (1 - δ / (1 + δ))) = δ ^ 2 / (2 * (1 + δ)) := by
    rw [he]
    field_simp
  change f (standardDampedNewtonStep hess x d) ≤
    f x + (1 / (1 + δ)) * (-δ ^ 2) + (δ / (1 + δ)) ^ 2 / (2 * (1 - δ / (1 + δ))) at hh
  rw [hq] at hh
  have hi : (1 / (1 + δ)) * δ ^ 2 = 2 * (δ ^ 2 / (2 * (1 + δ))) := by field_simp
  change f (standardDampedNewtonStep hess x d) ≤ f x - δ ^ 2 / (2 * (1 + δ))
  nlinarith only [hh, hi]

end OptLean4
