module

public import OptLean4.Deterministic.GradDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Heavy-ball momentum

The Hilbert-space statement specializes directly to finite-dimensional
`EuclideanSpace ℝ (Fin d)` without changing the Lyapunov constant.
-/

@[expose] public section
namespace OptLean4
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One Polyak heavy-ball step from the previous and current iterates. -/
def heavyBallStep (g : E → E) (α β : ℝ) (previous x : E) : E :=
  x - α • g x + β • (x - previous)

/-- The heavy-ball Lyapunov energy, with kinetic coefficient `β/(2α)`. -/
noncomputable def heavyBallEnergy (f : E → ℝ) (f_star α β : ℝ) (previous x : E) : ℝ :=
  f x - f_star + (β / (2 * α)) * ‖x - previous‖ ^ 2

variable [CompleteSpace E]

/-- Heavy-ball energy decreases for positive steps at most `2(1-β)/L` and nonnegative momentum.
These step restrictions with `L > 0` also imply `β < 1`. -/
theorem heavy_ball_lyapunov_descent {f : E → ℝ} {g : E → E} {L α β f_star : ℝ}
    (h : HasLipschitzGradient f g L) (hL : 0 < L) (hα : 0 < α) (hβ : 0 ≤ β)
    (hsmall : α ≤ 2 * (1 - β) / L) (previous x : E) :
    heavyBallEnergy f f_star α β x (heavyBallStep g α β previous x) ≤
      heavyBallEnergy f f_star α β previous x := by
  let y := heavyBallStep g α β previous x
  have hv : α • g x = β • (x - previous) - (y - x) := by
    dsimp [y, heavyBallStep]
    module
  have hi := congrArg (fun v => inner ℝ v (y - x)) hv
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
  have hn := sq_nonneg ‖(x - previous) - (y - x)‖
  rw [norm_sub_sq_real] at hn
  have hb := mul_nonneg hβ hn
  have hd := mul_le_mul_of_nonneg_left (descent_lemma h x y) hα.le
  have hs : α * L ≤ 2 * (1 - β) := (le_div_iff₀ hL).mp hsmall
  have hm := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg ‖y - x‖)
  change f y - f_star + (β / (2 * α)) * ‖y - x‖ ^ 2 ≤
    f x - f_star + (β / (2 * α)) * ‖x - previous‖ ^ 2
  apply le_of_mul_le_mul_left (a := 2 * α) ?_ (show 0 < 2 * α by positivity)
  have heq : (2 * α) * (β / (2 * α)) = β := by field_simp
  simp only [mul_add, mul_sub, ← mul_assoc, heq]
  nlinarith [mul_nonneg (mul_nonneg hα.le hL.le) (sq_nonneg ‖y - x‖)]

/-- The heavy-ball energy is monotone along a trajectory satisfying the momentum recursion. -/
theorem heavy_ball_energy_monotone {f : E → ℝ} {g : E → E} {L α β f_star : ℝ}
    (h : HasLipschitzGradient f g L) (hL : 0 < L) (hα : 0 < α) (hβ : 0 ≤ β)
    (hsmall : α ≤ 2 * (1 - β) / L) (x : ℕ → E)
    (hstep : ∀ k, x (k + 1) = heavyBallStep g α β (x (k - 1)) (x k)) (k : ℕ) :
    heavyBallEnergy f f_star α β (x k) (x (k + 1)) ≤
      heavyBallEnergy f f_star α β (x (k - 1)) (x k) := by
  rw [hstep k]
  exact heavy_ball_lyapunov_descent h hL hα hβ hsmall _ _

end OptLean4
