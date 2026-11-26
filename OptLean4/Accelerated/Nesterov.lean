module

public import OptLean4.Tools.ConvexSmooth
public import OptLean4.Stochastic.SGD
import Mathlib.Tactic

/-! # Nesterov acceleration from actual coupled updates -/

@[expose] public section
namespace OptLean4
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The polynomial momentum schedule for convex acceleration. -/
noncomputable def nesterovTheta (k : ℕ) : ℝ := 2 / (k + 2)

/-- A coupled Nesterov step; the pair stores the objective iterate and the momentum iterate. -/
noncomputable def nesterovConvexStep (g : E → E) (L θ : ℝ) (s : E × E) : E × E :=
  let x := (1 - θ) • s.1 + θ • s.2
  (x - (1 / L) • g x, s.2 - (1 / (L * θ)) • g x)

/-- The actual recursively defined convex Nesterov trajectory. -/
noncomputable def nesterovIterate (g : E → E) (L : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 => nesterovConvexStep g L (nesterovTheta k) (nesterovIterate g L x₀ k)

/-- The convex accelerated Lyapunov potential with quadratic objective weight. -/
noncomputable def nesterovPotential (f : E → ℝ) (L : ℝ) (z : E) (k : ℕ) (s : E × E) : ℝ :=
  (((k : ℝ) + 1) ^ 2 / 4) * (f s.1 - f z) + (L / 2) * ‖s.2 - z‖ ^ 2

/-- Every convex acceleration weight is positive and at most one. -/
theorem nesterovTheta_bounds (k : ℕ) : 0 < nesterovTheta k ∧ nesterovTheta k ≤ 1 := by
  have hp : 0 < (k : ℝ) + 2 := by positivity
  refine ⟨div_pos (by norm_num) hp, (div_le_one hp).mpr ?_⟩
  have := Nat.cast_nonneg (α := ℝ) k
  linarith

omit [InnerProductSpace ℝ E] in
/-- The accelerated potential is nonnegative at a global minimizer. -/
theorem nesterovPotential_nonneg {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    {z : E} (hz : ∀ x, f z ≤ f x) (k : ℕ) (s : E × E) :
    0 ≤ nesterovPotential f L z k s := by
  dsimp [nesterovPotential]
  exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hz s.1)))
    (mul_nonneg (by positivity) (sq_nonneg _))

variable [CompleteSpace E]

/-- Smooth descent and convex support prove the coupled one-step energy inequality. -/
theorem nesterov_convex_one_step {f : E → ℝ} {g : E → E} {L θ : ℝ}
    (hc : ConvexOn ℝ Set.univ f) (h : HasLipschitzGradient f g L)
    (hL : 0 < L) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (s : E × E) (z : E) :
    f (nesterovConvexStep g L θ s).1 - f z +
        (L * θ ^ 2 / 2) * ‖(nesterovConvexStep g L θ s).2 - z‖ ^ 2 ≤
      (1 - θ) * (f s.1 - f z) + (L * θ ^ 2 / 2) * ‖s.2 - z‖ ^ 2 := by
  let x := (1 - θ) • s.1 + θ • s.2
  have hd := gd_one_step_descent h hL (one_div_pos.mpr hL) le_rfl x
  have hy := mul_le_mul_of_nonneg_left (convex_gradient_support hc h.2.1 x s.1) (sub_nonneg.mpr hθ1)
  have hz := mul_le_mul_of_nonneg_left (convex_gradient_support hc h.2.1 x z) hθ.le
  have hv : (1 - θ) • (s.1 - x) + θ • (z - x) = -(θ • (s.2 - z)) := by
    dsimp [x]
    module
  have hi := congrArg (fun w => inner ℝ (g x) w) hv
  simp only [inner_add_right, inner_smul_right, inner_neg_right] at hi
  have hn : (L * θ ^ 2 / 2) * ‖s.2 - (1 / (L * θ)) • g x - z‖ ^ 2 =
      (L * θ ^ 2 / 2) * ‖s.2 - z‖ ^ 2 - θ * inner ℝ (g x) (s.2 - z) +
        (1 / (2 * L)) * ‖g x‖ ^ 2 := by
    rw [step_distance_sq, real_inner_comm (s.2 - z) (g x)]
    field_simp
  change f (x - (1 / L) • g x) - f z +
      (L * θ ^ 2 / 2) * ‖s.2 - (1 / (L * θ)) • g x - z‖ ^ 2 ≤ _
  rw [hn, show 1 / (2 * L) = 1 / L / 2 by ring]
  nlinarith

/-- The scheduled Nesterov potential decreases at every actual update. -/
theorem nesterov_convex_potential_step {f : E → ℝ} {g : E → E} {L : ℝ}
    (hc : ConvexOn ℝ Set.univ f) (h : HasLipschitzGradient f g L) (hL : 0 < L)
    (z : E) (hz : ∀ x, f z ≤ f x) (k : ℕ) (s : E × E) :
    nesterovPotential f L z (k + 1) (nesterovConvexStep g L (nesterovTheta k) s) ≤
      nesterovPotential f L z k s := by
  have hθ := nesterovTheta_bounds k
  have hs := nesterov_convex_one_step hc h hL hθ.1 hθ.2 s z
  have hp : 0 < (k : ℝ) + 2 := by positivity
  have hw : 1 - nesterovTheta k ≤ (nesterovTheta k) ^ 2 * (((k : ℝ) + 1) ^ 2 / 4) := by
    dsimp [nesterovTheta]
    field_simp
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (hz s.1))
  have hn : (nesterovTheta k) ^ 2 *
      nesterovPotential f L z (k + 1) (nesterovConvexStep g L (nesterovTheta k) s) =
      f (nesterovConvexStep g L (nesterovTheta k) s).1 - f z +
        (L * (nesterovTheta k) ^ 2 / 2) * ‖(nesterovConvexStep g L (nesterovTheta k) s).2 - z‖ ^ 2 := by
    simp only [nesterovPotential, Nat.cast_add, Nat.cast_one]
    dsimp [nesterovTheta]
    field_simp
    ring
  apply le_of_mul_le_mul_left (a := (nesterovTheta k) ^ 2) ?_ (sq_pos_of_pos hθ.1)
  rw [hn]
  dsimp [nesterovPotential]
  nlinarith

/-- Nesterov's actual convex iterates attain the quadratic objective rate after the first step. -/
theorem nesterov_convex_rate {f : E → ℝ} {g : E → E} {L : ℝ}
    (hc : ConvexOn ℝ Set.univ f) (h : HasLipschitzGradient f g L) (hL : 0 < L)
    (x₀ z : E) (hz : ∀ x, f z ≤ f x) {t : ℕ} (ht : 0 < t) :
    f (nesterovIterate g L x₀ t).1 - f z ≤ 2 * L * ‖x₀ - z‖ ^ 2 / ((t : ℝ) + 1) ^ 2 := by
  have hb : ∀ k, nesterovPotential f L z (k + 1) (nesterovIterate g L x₀ (k + 1)) ≤
      (L / 2) * ‖x₀ - z‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      have hs := nesterov_convex_one_step hc h hL (by norm_num : (0 : ℝ) < 1) le_rfl (x₀, x₀) z
      norm_num [nesterovPotential, nesterovIterate, nesterovTheta] at hs ⊢
      exact hs
    | succ k ih =>
      exact (nesterov_convex_potential_step hc h hL z hz (k + 1)
        (nesterovIterate g L x₀ (k + 1))).trans ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hh := hb k
  have hn := mul_nonneg (div_nonneg hL.le (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg ‖(nesterovIterate g L x₀ (k + 1)).2 - z‖)
  apply (le_div_iff₀ (sq_pos_of_pos (show 0 < ((k + 1 : ℕ) : ℝ) + 1 by positivity))).mpr
  dsimp [nesterovPotential] at hh
  nlinarith

omit [CompleteSpace E] in
/-- The exact squared-norm identity for an affine combination. -/
theorem norm_affine_combination_sq (u v : E) (q : ℝ) :
    ‖(1 - q) • u + q • v‖ ^ 2 =
      (1 - q) * ‖u‖ ^ 2 + q * ‖v‖ ^ 2 - q * (1 - q) * ‖u - v‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, inner_smul_right, norm_sub_sq_real]
  ring

/-- The strongly convex coupled update, with coupling parameter `q = sqrt (μ / L)`. -/
noncomputable def nesterovStrongStep (g : E → E) (L μ q : ℝ) (s : E × E) : E × E :=
  let x := (1 / (1 + q)) • (s.1 + q • s.2)
  (x - (1 / L) • g x, (1 - q) • s.2 + q • x - (q / μ) • g x)

/-- The strongly convex accelerated energy. -/
noncomputable def nesterovStrongEnergy (f : E → ℝ) (μ : ℝ) (z : E) (s : E × E) : ℝ :=
  f s.1 - f z + (μ / 2) * ‖s.2 - z‖ ^ 2

/-- The actual recursively defined strongly convex accelerated trajectory. -/
noncomputable def nesterovStrongIterate (g : E → E) (L μ : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 => nesterovStrongStep g L μ (Real.sqrt (μ / L))
      (nesterovStrongIterate g L μ x₀ k)

/-- Smooth descent and strong convexity contract the coupled accelerated energy. -/
theorem nesterov_strong_energy_step {f : E → ℝ} {g : E → E} {L μ q : ℝ}
    (h : HasLipschitzGradient f g L) (hs : IsStrongConvexWithGrad f g μ)
    (hL : 0 < L) (hμ : 0 < μ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hrel : L * q ^ 2 = μ) (s : E × E) (z : E) :
    nesterovStrongEnergy f μ z (nesterovStrongStep g L μ q s) ≤
      (1 - q) * nesterovStrongEnergy f μ z s := by
  let x := (1 / (1 + q)) • (s.1 + q • s.2)
  let a := (1 - q) • s.2 + q • x
  have hd := gd_one_step_descent h hL (one_div_pos.mpr hL) le_rfl x
  have hy := mul_le_mul_of_nonneg_left (hs.2 x s.1) (sub_nonneg.mpr hq1)
  have hz := mul_le_mul_of_nonneg_left (hs.2 x z) hq.le
  have hc : inner ℝ (g x) (s.1 - x) + q * inner ℝ (g x) (s.2 - x) = 0 := by
    dsimp [x]
    simp only [inner_sub_right, inner_smul_right, inner_add_right]
    have hp : 1 + q ≠ 0 := by positivity
    field_simp
    ring
  have hic := congrArg (fun r : ℝ => (1 - q) * r) hc
  have ha : a - z = (1 - q) • (s.2 - z) + q • (x - z) := by
    dsimp [a]
    module
  have hn : ‖a - z‖ ^ 2 = (1 - q) * ‖s.2 - z‖ ^ 2 +
      q * ‖x - z‖ ^ 2 - q * (1 - q) * ‖s.2 - x‖ ^ 2 := by
    rw [ha, norm_affine_combination_sq, sub_sub_sub_cancel_right]
  have hi : inner ℝ (g x) (a - z) =
      (1 - q) * inner ℝ (g x) (s.2 - x) + inner ℝ (g x) (x - z) := by
    dsimp [a]
    simp only [inner_sub_right, inner_add_right, inner_smul_right]
    ring
  have hu : (μ / 2) * ‖a - (q / μ) • g x - z‖ ^ 2 =
      (1 - q) * (μ / 2) * ‖s.2 - z‖ ^ 2 + q * (μ / 2) * ‖x - z‖ ^ 2 -
      q * (1 - q) * (μ / 2) * ‖s.2 - x‖ ^ 2 - q * inner ℝ (g x) (a - z) +
      (1 / L / 2) * ‖g x‖ ^ 2 := by
    rw [step_distance_sq, real_inner_comm (a - z) (g x), hn, ← hrel]
    field_simp
  have hz' : inner ℝ (g x) (z - x) = -inner ℝ (g x) (x - z) := by
    rw [← inner_neg_right, neg_sub]
  rw [hz', norm_sub_rev z x] at hz
  have hp₁ : 0 ≤ q * (1 - q) * (μ / 2) * ‖s.2 - x‖ ^ 2 := by positivity
  have hp₂ : 0 ≤ (1 - q) * (μ / 2) * ‖s.1 - x‖ ^ 2 := by positivity
  change f (x - (1 / L) • g x) - f z + (μ / 2) *
    ‖a - (q / μ) • g x - z‖ ^ 2 ≤ _
  rw [hu, hi]
  dsimp [nesterovStrongEnergy]
  nlinarith only [hd, hy, hz, hic, hp₁, hp₂]

/-- The strongly convex accelerated step has contraction factor `1 - sqrt (μ / L)`. -/
theorem nesterov_strongly_convex_step {f : E → ℝ} {g : E → E} {L μ : ℝ}
    (h : HasLipschitzGradient f g L) (hs : IsStrongConvexWithGrad f g μ)
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (s : E × E) (z : E) :
    nesterovStrongEnergy f μ z (nesterovStrongStep g L μ (Real.sqrt (μ / L)) s) ≤
      (1 - Real.sqrt (μ / L)) * nesterovStrongEnergy f μ z s := by
  apply nesterov_strong_energy_step h hs hL hμ (Real.sqrt_pos.mpr (div_pos hμ hL))
    (Real.sqrt_le_one.mpr ((div_le_one hL).mpr hμL))
  rw [Real.sq_sqrt (div_nonneg hμ.le hL.le)]
  field_simp

/-- The recursively defined strongly convex iterates satisfy the accelerated geometric rate. -/
theorem nesterov_strongly_convex_rate {f : E → ℝ} {g : E → E} {L μ : ℝ}
    (h : HasLipschitzGradient f g L) (hs : IsStrongConvexWithGrad f g μ)
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (x₀ z : E) (k : ℕ) :
    f (nesterovStrongIterate g L μ x₀ k).1 - f z ≤
      (1 - Real.sqrt (μ / L)) ^ k * (f x₀ - f z + (μ / 2) * ‖x₀ - z‖ ^ 2) := by
  have hq : 0 ≤ 1 - Real.sqrt (μ / L) :=
    sub_nonneg.mpr (Real.sqrt_le_one.mpr ((div_le_one hL).mpr hμL))
  have hb : ∀ n, nesterovStrongEnergy f μ z (nesterovStrongIterate g L μ x₀ n) ≤
      (1 - Real.sqrt (μ / L)) ^ n * nesterovStrongEnergy f μ z (x₀, x₀) := by
    intro n
    induction n with
    | zero => simp [nesterovStrongIterate]
    | succ n ih =>
      exact (nesterov_strongly_convex_step h hs hL hμ hμL _ z).trans
        (by simpa [pow_succ, mul_comm, mul_left_comm, nesterovStrongIterate] using
          mul_le_mul_of_nonneg_left ih hq)
  have hn : 0 ≤ (μ / 2) * ‖(nesterovStrongIterate g L μ x₀ k).2 - z‖ ^ 2 := by positivity
  have hh := hb k
  dsimp [nesterovStrongEnergy] at hh
  linarith

end OptLean4
