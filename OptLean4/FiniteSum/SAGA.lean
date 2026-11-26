module

public import OptLean4.FiniteSum.Basic
import Mathlib.Tactic

/-! # SAGA's table estimator

The table stores the most recent evaluation point for each component. Uniform
finite averages express expectations over the freshly sampled table index.
-/

@[expose] public section
namespace OptLean4
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The current SAGA iterate and the component evaluation-point table. -/
structure SAGAState (n : ℕ) where
  /-- Current optimization variable. -/
  x : E
  /-- Last evaluation point for each component gradient. -/
  table : Fin n → E

/-- The unbiased table-corrected SAGA gradient estimator. -/
noncomputable def sagaGrad (g_i : Fin n → E → E) (x : E) (table : Fin n → E) (j : Fin n) : E :=
  g_i j x - g_i j (table j) + finiteMean (fun i => g_i i (table i))

/-- SAGA updates the iterate and refreshes the selected table entry at the old iterate. -/
noncomputable def sagaStep (g_i : Fin n → E → E) (η : ℝ) (s : SAGAState (E := E) n)
    (j : Fin n) : SAGAState (E := E) n :=
  ⟨s.x - η • sagaGrad g_i s.x s.table j, Function.update s.table j s.x⟩

variable [CompleteSpace E]

/-- Uniformly sampling the table index makes the SAGA estimator unbiased. -/
theorem saga_unbiased (P : FiniteSumProblem (E := E) n) (x : E) (table : Fin n → E) :
    finiteMean (sagaGrad P.gradient x table) = P.gradF x := by
  unfold sagaGrad
  rw [finiteMean_add, finiteMean_sub, finiteMean_const P.positive]
  change P.gradF x - finiteMean (fun i => P.gradient i (table i)) +
    finiteMean (fun i => P.gradient i (table i)) = P.gradF x
  abel

/-- SAGA's second moment is bounded by the current objective gap and the stored gradient errors. -/
theorem saga_variance_bound (P : FiniteSumProblem (E := E) n) {L : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L) (hL : 0 < L)
    (z : E) (hz : P.gradF z = 0) (x : E) (table : Fin n → E) :
    finiteMean (fun i => ‖sagaGrad P.gradient x table i‖ ^ 2) ≤
      4 * L * (P.F x - P.F z) +
        2 * finiteMean (fun i => ‖P.gradient i (table i) - P.gradient i z‖ ^ 2) := by
  let u := fun i => P.gradient i x - P.gradient i z
  let v := fun i => P.gradient i (table i) - P.gradient i z
  have hm : finiteMean v = finiteMean (fun i => P.gradient i (table i)) := by
    dsimp [v]
    rw [finiteMean_sub]
    change finiteMean (fun i => P.gradient i (table i)) - P.gradF z = _
    rw [hz, sub_zero]
  have heq : ∀ i, u i - v i + finiteMean v = sagaGrad P.gradient x table i := by
    intro i
    rw [hm]
    dsimp [u, v, sagaGrad]
    abel
  have hb := finiteMean_control_variate_bound P.positive u v
  simp_rw [heq] at hb
  have hx := finite_sum_gradient_gap P hc h hL z hz x
  dsimp [u, v] at hb
  linarith

end OptLean4
