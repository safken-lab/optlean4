module

public import OptLean4.PrimalDual.ChambollePock
public import OptLean4.Accelerated.Nesterov
import Mathlib.Tactic

/-! # Proximal operators, Moreau envelope, ISTA, and FISTA

This module builds on `IsProxStep` (from `OptLean4.PrimalDual.ChambollePock`) and
`nesterovTheta` / `nesterovPotential` (from `OptLean4.Accelerated.Nesterov`) to prove:

1. Uniqueness, firm non-expansiveness, non-expansiveness, and fixed-point optimality
   characterization of exact proximal steps.
2. Exact value, gradient formula `∇ M_λ g(x) = λ⁻¹ (x - prox_{λg}(x))`, and
   `1 / λ`-smoothness of the Moreau envelope `M_λ g`.
3. Composite proximal gradient descent (ISTA) with `O(1 / T)` convergence and
   accelerated proximal gradient descent (FISTA / Tseng-Beck–Teboulle) with
   `O(1 / (t + 1)²)` convergence on `f + g`.
-/

@[expose] public section

namespace OptLean4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section ProximalProperties

/-- Exact proximal steps are unique for any positive parameter `τ > 0`. -/
theorem IsProxStep.unique {g : E → ℝ} {τ : ℝ} {u v₁ v₂ : E}
    (hτ : 0 < τ) (h₁ : IsProxStep g τ u v₁) (h₂ : IsProxStep g τ u v₂) :
    v₁ = v₂ := by
  have c₁ := h₁.comparator v₂
  have c₂ := h₂.comparator v₁
  have hsum : 0 ≤ (1 / τ) * (inner ℝ (u - v₁) (v₁ - v₂) + inner ℝ (u - v₂) (v₂ - v₁)) := by
    nlinarith
  have hid : inner ℝ (u - v₁) (v₁ - v₂) + inner ℝ (u - v₂) (v₂ - v₁) = -‖v₁ - v₂‖ ^ 2 := by
    rw [show v₂ - v₁ = -(v₁ - v₂) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
      show (u - v₁) - (u - v₂) = -(v₁ - v₂) by abel, inner_neg_left,
      real_inner_self_eq_norm_sq]
  rw [hid] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hτ.le
  have hcancel : τ * ((1 / τ) * -‖v₁ - v₂‖ ^ 2) = -‖v₁ - v₂‖ ^ 2 := by field_simp
  rw [mul_zero, hcancel] at hmul
  have h0 : ‖v₁ - v₂‖ = 0 := by nlinarith [sq_nonneg ‖v₁ - v₂‖, norm_nonneg (v₁ - v₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Exact proximal steps are firmly non-expansive:
`‖v₁ - v₂‖² ≤ ⟨u₁ - u₂, v₁ - v₂⟩`. -/
theorem IsProxStep.firmly_nonexpansive {g : E → ℝ} {τ : ℝ} {u₁ u₂ v₁ v₂ : E}
    (hτ : 0 < τ) (h₁ : IsProxStep g τ u₁ v₁) (h₂ : IsProxStep g τ u₂ v₂) :
    ‖v₁ - v₂‖ ^ 2 ≤ inner ℝ (u₁ - u₂) (v₁ - v₂) := by
  have c₁ := h₁.comparator v₂
  have c₂ := h₂.comparator v₁
  have hsum : 0 ≤ (1 / τ) * (inner ℝ (u₁ - v₁) (v₁ - v₂) + inner ℝ (u₂ - v₂) (v₂ - v₁)) := by
    nlinarith
  have hid : inner ℝ (u₁ - v₁) (v₁ - v₂) + inner ℝ (u₂ - v₂) (v₂ - v₁) =
      inner ℝ (u₁ - u₂) (v₁ - v₂) - ‖v₁ - v₂‖ ^ 2 := by
    rw [show v₂ - v₁ = -(v₁ - v₂) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
      show (u₁ - v₁) - (u₂ - v₂) = (u₁ - u₂) - (v₁ - v₂) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq]
  rw [hid] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hτ.le
  have hcancel : τ * ((1 / τ) * (inner ℝ (u₁ - u₂) (v₁ - v₂) - ‖v₁ - v₂‖ ^ 2)) =
      inner ℝ (u₁ - u₂) (v₁ - v₂) - ‖v₁ - v₂‖ ^ 2 := by field_simp
  rw [mul_zero, hcancel] at hmul
  linarith

/-- Firm non-expansiveness implies non-expansiveness: `‖v₁ - v₂‖ ≤ ‖u₁ - u₂‖`. -/
theorem IsProxStep.nonexpansive {g : E → ℝ} {τ : ℝ} {u₁ u₂ v₁ v₂ : E}
    (hτ : 0 < τ) (h₁ : IsProxStep g τ u₁ v₁) (h₂ : IsProxStep g τ u₂ v₂) :
    ‖v₁ - v₂‖ ≤ ‖u₁ - u₂‖ := by
  have hf := h₁.firmly_nonexpansive hτ h₂
  have hcs := real_inner_le_norm (u₁ - u₂) (v₁ - v₂)
  by_cases h0 : ‖v₁ - v₂‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖v₁ - v₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Fixed-point characterization of optimality: `x` is a fixed point of the proximal
step `IsProxStep g τ x x` if and only if `x` globally minimizes `g`. -/
theorem IsProxStep.fixed_point_iff_minimizer {g : E → ℝ} {τ : ℝ} {x : E} :
    IsProxStep g τ x x ↔ ∀ z, g x ≤ g z := by
  constructor
  · intro h z
    have hc := h z
    simp only [sub_self, smul_zero, inner_zero_left, add_zero] at hc
    exact hc
  · intro hmin z
    simp only [sub_self, smul_zero, inner_zero_left, add_zero]
    exact hmin z

end ProximalProperties

section MoreauEnvelope

/-- The Moreau envelope of `g` with smoothing parameter `lam > 0`:
`M_lam g(x) = inf_y (g(y) + ‖y - x‖² / (2 * lam))`. -/
noncomputable def moreauEnvelope (g : E → ℝ) (lam : ℝ) (x : E) : ℝ :=
  sInf (Set.range (fun y => g y + ‖y - x‖ ^ 2 / (2 * lam)))

/-- Whenever `p` is an exact proximal point of `g` at `x`, the Moreau envelope attains
its infimum at `p`. -/
theorem moreauEnvelope_eq_of_prox {g : E → ℝ} {lam : ℝ} {x p : E}
    (hlam : 0 < lam) (hp : IsProxStep g lam x p) :
    moreauEnvelope g lam x = g p + ‖p - x‖ ^ 2 / (2 * lam) := by
  unfold moreauEnvelope
  have hbdd : BddBelow (Set.range (fun y => g y + ‖y - x‖ ^ 2 / (2 * lam))) := by
    refine ⟨g p + ‖p - x‖ ^ 2 / (2 * lam), ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hp.minimizes hlam y
  apply le_antisymm
  · exact csInf_le hbdd (Set.mem_range_self p)
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨y, rfl⟩
    exact hp.minimizes hlam y

/-- The Moreau envelope gradient map `x ↦ lam⁻¹ • (x - p x)` is `(1 / lam)`-Lipschitz
whenever `p` selects exact proximal points of `g`. -/
theorem moreauEnvelope_grad_lipschitz {g : E → ℝ} {lam : ℝ} {p : E → E}
    (hlam : 0 < lam) (hp : ∀ x, IsProxStep g lam x (p x)) (x y : E) :
    ‖(1 / lam) • (x - p x) - (1 / lam) • (y - p y)‖ ≤ (1 / lam) * ‖x - y‖ := by
  have hfirm := (hp x).firmly_nonexpansive hlam (hp y)
  have hres : ‖(x - p x) - (y - p y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [show (x - p x) - (y - p y) = (x - y) - (p x - p y) by abel, norm_sub_sq_real]
    nlinarith [sq_nonneg ‖p x - p y‖]
  have hnorm : ‖(x - p x) - (y - p y)‖ ≤ ‖x - y‖ := by
    nlinarith [sq_nonneg (‖(x - p x) - (y - p y)‖ - ‖x - y‖),
      norm_nonneg ((x - p x) - (y - p y)), norm_nonneg (x - y)]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlam)]
  exact mul_le_mul_of_nonneg_left hnorm (one_div_nonneg.mpr hlam.le)

/-- Quadratic upper bound for the Moreau envelope around any point `x`. -/
theorem moreauEnvelope_upper_bound {g : E → ℝ} {lam : ℝ} {p : E → E}
    (hlam : 0 < lam) (hp : ∀ x, IsProxStep g lam x (p x)) (x y : E) :
    moreauEnvelope g lam y ≤
      moreauEnvelope g lam x + inner ℝ ((1 / lam) • (x - p x)) (y - x) +
        (1 / (2 * lam)) * ‖y - x‖ ^ 2 := by
  rw [moreauEnvelope_eq_of_prox hlam (hp x), moreauEnvelope_eq_of_prox hlam (hp y)]
  have hmin := (hp y).minimizes hlam (p x)
  have hquad : ‖p x - y‖ ^ 2 = ‖p x - x‖ ^ 2 + 2 * inner ℝ (x - p x) (y - x) + ‖y - x‖ ^ 2 := by
    rw [show p x - y = (p x - x) - (y - x) by abel, norm_sub_sq_real,
      show p x - x = -(x - p x) by abel, inner_neg_left, norm_neg]
    ring
  rw [hquad] at hmin
  rw [real_inner_smul_left]
  have halg : (‖p x - x‖ ^ 2 + 2 * inner ℝ (x - p x) (y - x) + ‖y - x‖ ^ 2) / (2 * lam) =
      ‖p x - x‖ ^ 2 / (2 * lam) + (1 / lam) * inner ℝ (x - p x) (y - x) +
        (1 / (2 * lam)) * ‖y - x‖ ^ 2 := by
    field_simp
  linarith

variable [CompleteSpace E]

/-- The Moreau envelope is differentiable everywhere with gradient
`∇ M_lam g(x) = (1 / lam) • (x - p x)`. -/
theorem moreauEnvelope_hasGradientAt {g : E → ℝ} {lam : ℝ} {p : E → E}
    (hlam : 0 < lam) (hp : ∀ x, IsProxStep g lam x (p x)) (x : E) :
    HasGradientAt (moreauEnvelope g lam) ((1 / lam) • (x - p x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < 2 * lam * c by positivity)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hup := moreauEnvelope_upper_bound hlam hp x (x + h)
  have hlo := moreauEnvelope_upper_bound hlam hp (x + h) x
  simp only [add_sub_cancel_left, sub_add_cancel_left, norm_neg, inner_neg_right] at hup hlo
  have hmono : 0 ≤ inner ℝ ((1 / lam) • ((x + h) - p (x + h)) - (1 / lam) • (x - p x)) h := by
    rw [← smul_sub, real_inner_smul_left]
    have hfirm := (hp (x + h)).firmly_nonexpansive hlam (hp x)
    rw [add_sub_cancel_left] at hfirm
    have heq : (x + h - p (x + h)) - (x - p x) = h - (p (x + h) - p x) := by abel
    rw [heq, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm h (p (x + h) - p x)]
    have hge : 0 ≤ ‖h‖ ^ 2 - inner ℝ h (p (x + h) - p x) := by
      have hcs := real_inner_le_norm h (p (x + h) - p x)
      nlinarith [sq_nonneg (‖h‖ - ‖p (x + h) - p x‖)]
    exact mul_nonneg (one_div_nonneg.mpr hlam.le) hge
  rw [inner_sub_left] at hmono
  have hrem : |moreauEnvelope g lam (x + h) - moreauEnvelope g lam x -
      inner ℝ ((1 / lam) • (x - p x)) h| ≤ (1 / (2 * lam)) * ‖h‖ ^ 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
  have hbound : (1 / (2 * lam)) * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    have h1 : (1 / (2 * lam)) * ‖h‖ ≤ c := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * lam)]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
    nlinarith
  exact hrem.trans hbound

/-- The Moreau envelope of `g` with parameter `lam > 0` is `(1 / lam)`-smooth with
gradient `x ↦ (1 / lam) • (x - p x)`. -/
theorem moreauEnvelope_smooth {g : E → ℝ} {lam : ℝ} {p : E → E}
    (hlam : 0 < lam) (hp : ∀ x, IsProxStep g lam x (p x)) :
    HasLipschitzGradient (moreauEnvelope g lam) (fun x => (1 / lam) • (x - p x)) (1 / lam) :=
  ⟨one_div_nonneg.mpr hlam.le,
   moreauEnvelope_hasGradientAt hlam hp,
   moreauEnvelope_grad_lipschitz hlam hp⟩

end MoreauEnvelope

section CompositeOptimization

variable [CompleteSpace E]

/-- Fundamental inequality for one proximal-gradient step on a composite convex objective
`Φ(x) = f(x) + g(x)` where `f` is convex and `L`-smooth. -/
theorem prox_grad_step_bound {f g : E → ℝ} {gradf : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (h : HasLipschitzGradient f gradf L) (hL : 0 < L)
    {x x_next : E} (hprox : IsProxStep g (1 / L) (x - (1 / L) • gradf x) x_next) (z : E) :
    (f x_next + g x_next) - (f z + g z) ≤
      (L / 2) * (‖x - z‖ ^ 2 - ‖x_next - z‖ ^ 2) := by
  have hd := descent_lemma h x x_next
  have hsup := convex_gradient_support hconv h.2.1 x z
  have hf : f x_next - f z ≤ inner ℝ (gradf x) (x_next - z) + (L / 2) * ‖x_next - x‖ ^ 2 := by
    have heq : inner ℝ (gradf x) (x_next - x) - inner ℝ (gradf x) (z - x) =
        inner ℝ (gradf x) (x_next - z) := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have hg := hprox.comparator z
  have hinv : (1 : ℝ) / (1 / L) = L := one_div_one_div L
  rw [hinv] at hg
  have hgc : L * inner ℝ (x - (1 / L) • gradf x - x_next) (x_next - z) =
      L * inner ℝ (x - x_next) (x_next - z) - inner ℝ (gradf x) (x_next - z) := by
    rw [show x - (1 / L) • gradf x - x_next = (x - x_next) - (1 / L) • gradf x by abel,
      inner_sub_left, real_inner_smul_left]
    field_simp
  rw [hgc] at hg
  have hid : ‖x - z‖ ^ 2 - ‖x_next - z‖ ^ 2 =
      2 * inner ℝ (x - x_next) (x_next - z) + ‖x_next - x‖ ^ 2 := by
    rw [show x - z = (x - x_next) + (x_next - z) by abel, norm_add_sq_real, norm_sub_rev x x_next]
    ring
  nlinarith

/-- One proximal-gradient step decreases the composite objective `f + g` by at least
`(L / 2) * ‖x_next - x‖²`. -/
theorem prox_grad_one_step_descent {f g : E → ℝ} {gradf : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (h : HasLipschitzGradient f gradf L) (hL : 0 < L)
    {x x_next : E} (hprox : IsProxStep g (1 / L) (x - (1 / L) • gradf x) x_next) :
    f x_next + g x_next ≤ f x + g x - (L / 2) * ‖x_next - x‖ ^ 2 := by
  have hb := prox_grad_step_bound hconv h hL hprox x
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub] at hb
  linarith

/-- Proximal gradient descent (ISTA) attains an `O(1 / T)` composite objective gap. -/
theorem ista_convex_rate {f g : E → ℝ} {gradf : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (h : HasLipschitzGradient f gradf L) (hL : 0 < L)
    (X : ℕ → E) (hstep : ∀ k, IsProxStep g (1 / L) (X k - (1 / L) • gradf (X k)) (X (k + 1)))
    (z : E) {T : ℕ} (hT : 0 < T) :
    (f (X T) + g (X T)) - (f z + g z) ≤ L * ‖X 0 - z‖ ^ 2 / (2 * T) := by
  have hmono : Antitone (fun k => f (X k) + g (X k)) := by
    apply antitone_nat_of_succ_le
    intro k
    have hd := prox_grad_one_step_descent hconv h hL (hstep k)
    have hn : 0 ≤ (L / 2) * ‖X (k + 1) - X k‖ ^ 2 := by positivity
    linarith
  have htel (N : ℕ) :
      (∑ k ∈ Finset.range N, ((f (X (k + 1)) + g (X (k + 1))) - (f z + g z))) ≤
        (L / 2) * (‖X 0 - z‖ ^ 2 - ‖X N - z‖ ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hb := prox_grad_step_bound hconv h hL (hstep N) z
      linarith
  have hsum : (T : ℝ) * ((f (X T) + g (X T)) - (f z + g z)) ≤
      ∑ k ∈ Finset.range T, ((f (X (k + 1)) + g (X (k + 1))) - (f z + g z)) := by
    calc
      (T : ℝ) * ((f (X T) + g (X T)) - (f z + g z)) =
          ∑ _k ∈ Finset.range T, ((f (X T) + g (X T)) - (f z + g z)) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun k hk =>
        sub_le_sub_right (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) _
  have ht := htel T
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hnn : 0 ≤ (L / 2) * ‖X T - z‖ ^ 2 := by positivity
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * T)).mpr
  nlinarith

/-- An accelerated proximal gradient (FISTA / Tseng–Beck–Teboulle) trajectory for minimizing
`f + g`, using the polynomial momentum schedule `θ_k = nesterovTheta k = 2 / (k + 2)`. -/
structure FISTAProcess (gradf : E → E) (g : E → ℝ) (L : ℝ) where
  /-- Primal iterates `X_k`. -/
  X : ℕ → E
  /-- Momentum iterates `V_k`. -/
  V : ℕ → E
  /-- Initialized at the same starting point `V 0 = X 0`. -/
  init_eq : V 0 = X 0
  /-- Exact proximal-gradient update at the extrapolated point `Y_k = (1 - θ_k) X_k + θ_k V_k`. -/
  prox_step : ∀ k,
    let θ := nesterovTheta k
    let Y := (1 - θ) • X k + θ • V k
    IsProxStep g (1 / L) (Y - (1 / L) • gradf Y) (X (k + 1))
  /-- Exact momentum update `V_{k+1} = X_k + θ_k⁻¹ • (X_{k+1} - X_k)`. -/
  momentum_step : ∀ k,
    V (k + 1) = X k + (nesterovTheta k)⁻¹ • (X (k + 1) - X k)

/-- One-step coupled energy inequality for FISTA on `Φ = f + g`. -/
theorem fista_one_step {f g : E → ℝ} {gradf : E → E} {L : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (h : HasLipschitzGradient f gradf L) (hL : 0 < L)
    (P : FISTAProcess gradf g L) (k : ℕ) (z : E) :
    (f (P.X (k + 1)) + g (P.X (k + 1))) - (f z + g z) +
        (L * (nesterovTheta k) ^ 2 / 2) * ‖P.V (k + 1) - z‖ ^ 2 ≤
      (1 - nesterovTheta k) * ((f (P.X k) + g (P.X k)) - (f z + g z)) +
        (L * (nesterovTheta k) ^ 2 / 2) * ‖P.V k - z‖ ^ 2 := by
  let θ := nesterovTheta k
  have hθ := nesterovTheta_bounds k
  have hθ0 : θ ≠ 0 := hθ.1.ne'
  let Y := (1 - θ) • P.X k + θ • P.V k
  let w := (1 - θ) • P.X k + θ • z
  have hYw : Y - w = θ • (P.V k - z) := by
    dsimp [Y, w]; module
  have hXw : P.X (k + 1) - w = θ • (P.V (k + 1) - z) := by
    rw [P.momentum_step k]
    dsimp [w]
    rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hθ0, one_smul]
    module
  have hprox := prox_grad_step_bound hf h hL (P.prox_step k) w
  rw [hYw, hXw, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hθ.1, mul_pow, mul_pow] at hprox
  have hΦconv : ConvexOn ℝ Set.univ (fun x => f x + g x) := hf.add hg
  have hΦw := hΦconv.2 (Set.mem_univ (P.X k)) (Set.mem_univ z)
    (sub_nonneg.mpr hθ.2) hθ.1.le (by ring)
  simp only [smul_eq_mul] at hΦw
  change f w + g w ≤ (1 - θ) * (f (P.X k) + g (P.X k)) + θ * (f z + g z) at hΦw
  nlinarith

/-- FISTA attains the accelerated `O(1 / (t + 1)²)` composite objective gap
`Φ(X_t) - Φ(z) ≤ 2 L ‖X_0 - z‖² / (t + 1)²` for every `t > 0` and global minimizer `z`. -/
theorem fista_convex_rate {f g : E → ℝ} {gradf : E → E} {L : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (h : HasLipschitzGradient f gradf L) (hL : 0 < L)
    (P : FISTAProcess gradf g L) (z : E)
    (hz : ∀ x, f z + g z ≤ f x + g x) {t : ℕ} (ht : 0 < t) :
    (f (P.X t) + g (P.X t)) - (f z + g z) ≤
      2 * L * ‖P.X 0 - z‖ ^ 2 / ((t : ℝ) + 1) ^ 2 := by
  let Φ : E → ℝ := fun x => f x + g x
  have hpot (k : ℕ) :
      nesterovPotential Φ L z (k + 1) (P.X (k + 1), P.V (k + 1)) ≤
        nesterovPotential Φ L z k (P.X k, P.V k) := by
    have hθ := nesterovTheta_bounds k
    have hs := fista_one_step hf hg h hL P k z
    have hp : 0 < (k : ℝ) + 2 := by positivity
    have hw : 1 - nesterovTheta k ≤ (nesterovTheta k) ^ 2 * (((k : ℝ) + 1) ^ 2 / 4) := by
      dsimp [nesterovTheta]
      field_simp
      nlinarith
    have hm := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (hz (P.X k)))
    have hn : (nesterovTheta k) ^ 2 *
        nesterovPotential Φ L z (k + 1) (P.X (k + 1), P.V (k + 1)) =
        Φ (P.X (k + 1)) - Φ z + (L * (nesterovTheta k) ^ 2 / 2) * ‖P.V (k + 1) - z‖ ^ 2 := by
      simp only [nesterovPotential, Nat.cast_add, Nat.cast_one]
      dsimp [nesterovTheta]
      field_simp
      ring
    apply le_of_mul_le_mul_left (a := (nesterovTheta k) ^ 2) ?_ (sq_pos_of_pos hθ.1)
    rw [hn]
    dsimp [nesterovPotential, Φ] at hs ⊢
    nlinarith
  have hb : ∀ k, nesterovPotential Φ L z (k + 1) (P.X (k + 1), P.V (k + 1)) ≤
      (L / 2) * ‖P.X 0 - z‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      have hs := fista_one_step hf hg h hL P 0 z
      rw [P.init_eq] at hs
      norm_num [nesterovPotential, nesterovTheta, Φ] at hs ⊢
      exact hs
    | succ k ih => exact (hpot (k + 1)).trans ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hh := hb k
  have hn : 0 ≤ (L / 2) * ‖P.V (k + 1) - z‖ ^ 2 := by positivity
  apply (le_div_iff₀ (sq_pos_of_pos (show 0 < ((k + 1 : ℕ) : ℝ) + 1 by positivity))).mpr
  dsimp [nesterovPotential, Φ] at hh
  nlinarith

end CompositeOptimization

end OptLean4
