module

public import OptLean4.FiniteSum.Basic
public import OptLean4.Stochastic.SGDRates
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

/-- Refreshing one uniformly chosen entry has an exact average-error identity. -/
theorem finiteMean_refresh (hn : 0 < n) (a b : Fin n → ℝ) :
    finiteMean (fun j => finiteMean (Function.update a j (b j))) =
      (1 - (n : ℝ)⁻¹) * finiteMean a + (n : ℝ)⁻¹ * finiteMean b := by
  classical
  have hu (j : Fin n) : finiteMean (Function.update a j (b j)) =
      finiteMean a + (n : ℝ)⁻¹ * (b j - a j) := by
    have he : Function.update a j (b j) = fun i => a i + if i = j then b j - a j else 0 := by
      funext i
      by_cases hi : i = j <;> simp [hi, Function.update]
    rw [he]
    simp only [finiteMean, smul_eq_mul, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp_rw [hu]
  rw [finiteMean_add, finiteMean_const hn, finiteMean_mul, finiteMean_sub]
  ring

/-- Average stored squared gradient error relative to a stationary comparator. -/
noncomputable def sagaTableError (g : Fin n → E → E) (z : E) (s : SAGAState (E := E) n) : ℝ :=
  finiteMean (fun i => ‖g i (s.table i) - g i z‖ ^ 2)

/-- Distance plus a weighted gradient-table error, for smooth strongly convex SAGA. -/
noncomputable def sagaLyapunov (g : Fin n → E → E) (z : E) (γ : ℝ)
    (s : SAGAState (E := E) n) : ℝ :=
  ‖s.x - z‖ ^ 2 + (4 * n * γ ^ 2) * sagaTableError g z s

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The SAGA Lyapunov functional is nonnegative for every table and step size. -/
theorem sagaLyapunov_nonneg (g : Fin n → E → E) (z : E) (γ : ℝ)
    (s : SAGAState (E := E) n) : 0 ≤ sagaLyapunov g z γ s := by
  have ht : 0 ≤ sagaTableError g z s := by
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold sagaLyapunov
  positivity

omit [CompleteSpace E] in
/-- Uniform table refresh replaces exactly one nth of the old average error. -/
theorem saga_table_refresh (hn : 0 < n) (g : Fin n → E → E) (z : E) (γ : ℝ)
    (s : SAGAState (E := E) n) :
    finiteMean (fun j => sagaTableError g z (sagaStep g γ s j)) =
      (1 - (n : ℝ)⁻¹) * sagaTableError g z s +
        (n : ℝ)⁻¹ * finiteMean (fun i => ‖g i s.x - g i z‖ ^ 2) := by
  classical
  have he (j : Fin n) : (fun i => ‖g i ((Function.update s.table j s.x) i) - g i z‖ ^ 2) =
      Function.update (fun i => ‖g i (s.table i) - g i z‖ ^ 2) j (‖g j s.x - g j z‖ ^ 2) := by
    funext i
    by_cases hi : i = j <;> simp [hi, Function.update]
  simp only [sagaTableError, sagaStep, he]
  exact finiteMean_refresh hn _ _

/-- One uniform SAGA step contracts the distance/table Lyapunov function.
The numerical conditions permit any positive step with `L * γ ≤ 1/8`; `r` bounds
both `1-μ*γ` and `1-1/(2*n)`. No descent inequality is assumed. -/
theorem saga_lyapunov_contraction (P : FiniteSumProblem (E := E) n) {L μ γ r : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (hμ : 0 < μ) (hγ : 0 < γ) (hsmall : L * γ ≤ 1 / 8)
    (hsc : IsStrongConvexWithGrad P.F P.gradF μ) (z : E) (hz : P.gradF z = 0)
    (_hr : 0 ≤ r) (_hr1 : r < 1) (hrd : 1 - μ * γ ≤ r)
    (hrt : 1 - (n : ℝ)⁻¹ / 2 ≤ r) (s : SAGAState (E := E) n) :
    finiteMean (fun j => sagaLyapunov P.gradient z γ (sagaStep P.gradient γ s j)) ≤
      r * sagaLyapunov P.gradient z γ s := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.positive.ne'
  have hi : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have ht : 0 ≤ sagaTableError P.gradient z s := by
    exact mul_nonneg hi (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hg : 0 ≤ P.F s.x - P.F z := by
    have hs := hsc.2 z s.x
    rw [hz, inner_zero_left, add_zero] at hs
    nlinarith [sq_nonneg ‖s.x - z‖]
  have hs := hsc.2 s.x z
  rw [show z - s.x = -(s.x - z) by abel, inner_neg_right, norm_neg] at hs
  have hd : finiteMean (fun j => ‖(sagaStep P.gradient γ s j).x - z‖ ^ 2) =
      ‖s.x - z‖ ^ 2 - 2 * γ * inner ℝ (P.gradF s.x) (s.x - z) +
        γ ^ 2 * finiteMean (fun j => ‖sagaGrad P.gradient s.x s.table j‖ ^ 2) := by
    simp only [sagaStep]
    simp_rw [step_distance_sq, real_inner_comm (sagaGrad P.gradient s.x s.table _)]
    rw [finiteMean_add, finiteMean_sub, finiteMean_const P.positive,
      finiteMean_mul, finiteMean_mul, finiteMean_inner, saga_unbiased]
  have hv := mul_le_mul_of_nonneg_left (saga_variance_bound P hc h hL z hz s.x s.table)
    (sq_nonneg γ)
  have hgap := mul_le_mul_of_nonneg_left (finite_sum_gradient_gap P hc h hL z hz s.x)
    (show 0 ≤ (4 * n * γ ^ 2) * (n : ℝ)⁻¹ by positivity)
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * γ by positivity)
  have hrd' := mul_le_mul_of_nonneg_right hrd (sq_nonneg ‖s.x - z‖)
  have hrt' := mul_le_mul_of_nonneg_right hrt
    (show 0 ≤ (4 * n * γ ^ 2) * sagaTableError P.gradient z s by positivity)
  have he : (4 * n * γ ^ 2) * (n : ℝ)⁻¹ = 4 * γ ^ 2 := by field_simp
  rw [he] at hgap
  have hbad : (-2 * γ + 12 * L * γ ^ 2) * (P.F s.x - P.F z) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ hg
    have hh := mul_le_mul_of_nonneg_right hsmall hγ.le
    nlinarith
  change γ ^ 2 * _ ≤ γ ^ 2 * (4 * L * (P.F s.x - P.F z) +
    2 * sagaTableError P.gradient z s) at hv
  simp only [sagaLyapunov, finiteMean_add, finiteMean_mul]
  rw [hd, saga_table_refresh P.positive]
  have htalg (A B : ℝ) : 4 * n * γ ^ 2 * ((1 - (n : ℝ)⁻¹) * A + (n : ℝ)⁻¹ * B) =
      (4 * n * γ ^ 2 - 4 * γ ^ 2) * A + 4 * γ ^ 2 * B := by field_simp
  rw [htalg]
  have hrt'' : (4 * n * γ ^ 2 - 2 * γ ^ 2) * sagaTableError P.gradient z s ≤
      r * (4 * n * γ ^ 2 * sagaTableError P.gradient z s) := by
    convert hrt' using 1; field_simp; ring
  nlinarith only [hv, hgap, hs', hrd', hrt'', hbad]

/-- The explicit maximum of the distance and table factors is a strict nonnegative contraction. -/
theorem saga_factor_admissible (hn : 0 < n) {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) :
    0 ≤ max (1 - μ * γ) (1 - (n : ℝ)⁻¹ / 2) ∧
      max (1 - μ * γ) (1 - (n : ℝ)⁻¹ / 2) < 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hip : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  constructor
  · exact le_trans (by linarith : 0 ≤ 1 - (n : ℝ)⁻¹ / 2) (le_max_right _ _)
  · exact max_lt (by nlinarith [mul_pos hμ hγ]) (by linarith)

open MeasureTheory
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- A SAGA trajectory with actual index/table updates and the fresh uniform Markov law.
The law is stated for arbitrary integrable test functions, not for a convergence bound. -/
structure SAGAProcess (g : Fin n → E → E) (γ : ℝ) where
  /-- Random iterate/table states. -/
  state : ℕ → Ω → SAGAState (E := E) n
  /-- Sampled component indices. -/
  index : ℕ → Ω → Fin n
  /-- The actual update, including refresh at the old iterate. -/
  step : ∀ k ω, state (k + 1) ω = sagaStep g γ (state k ω) (index k ω)
  /-- Fresh uniform sampling expressed by the transition law. -/
  transition : ∀ k (φ : SAGAState (E := E) n → ℝ),
    Integrable (fun ω => φ (state (k + 1) ω)) →
    Integrable (fun ω => finiteMean (fun j => φ (sagaStep g γ (state k ω) j))) →
    (∫ ω, φ (state (k + 1) ω)) =
      ∫ ω, finiteMean (fun j => φ (sagaStep g γ (state k ω) j))

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Expected Lyapunov error decays geometrically along the actual SAGA Markov trajectory.
Moment assumptions are explicit to prevent totalized integrals hiding missing moments. -/
theorem saga_linear_convergence (P : FiniteSumProblem (E := E) n) {L μ γ r : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (hμ : 0 < μ) (hγ : 0 < γ) (hsmall : L * γ ≤ 1 / 8)
    (hsc : IsStrongConvexWithGrad P.F P.gradF μ) (z : E) (hz : P.gradF z = 0)
    (hr : 0 ≤ r) (hr1 : r < 1) (hrd : 1 - μ * γ ≤ r)
    (hrt : 1 - (n : ℝ)⁻¹ / 2 ≤ r) (Q : SAGAProcess (Ω := Ω) P.gradient γ)
    (hV : ∀ k, Integrable (fun ω => sagaLyapunov P.gradient z γ (Q.state k ω)))
    (htrial : ∀ k, Integrable (fun ω => finiteMean (fun j =>
      sagaLyapunov P.gradient z γ (sagaStep P.gradient γ (Q.state k ω) j)))) (k : ℕ) :
    (∫ ω, sagaLyapunov P.gradient z γ (Q.state k ω)) ≤
      r ^ k * (∫ ω, sagaLyapunov P.gradient z γ (Q.state 0 ω)) := by
  have hs (t : ℕ) : (∫ ω, sagaLyapunov P.gradient z γ (Q.state (t + 1) ω)) ≤
      r * (∫ ω, sagaLyapunov P.gradient z γ (Q.state t ω)) := by
    rw [Q.transition t _ (hV (t + 1)) (htrial t)]
    have hi := integral_mono (htrial t) ((hV t).const_mul r) (fun ω =>
      saga_lyapunov_contraction P hc h hL hμ hγ hsmall hsc z hz hr hr1 hrd hrt (Q.state t ω))
    simpa only [integral_const_mul] using hi
  have hb := affine_recurrence_bound
    (u := fun t => ∫ ω, sagaLyapunov P.gradient z γ (Q.state t ω))
    (C := 0) hr (fun t => by simpa using hs t) k
  simpa using hb

end OptLean4
