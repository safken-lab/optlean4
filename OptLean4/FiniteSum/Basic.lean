module

public import OptLean4.Tools.ConvexSmooth
import Mathlib.Tactic

/-! # Finite averages and certified finite-sum objectives -/

@[expose] public section
namespace OptLean4
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The uniform finite average of vectors; nonempty averages use `0 < n`. -/
noncomputable def finiteMean (v : Fin n → E) : E := (n : ℝ)⁻¹ • ∑ i, v i

/-- Finite averaging commutes with addition. -/
theorem finiteMean_add (u v : Fin n → E) :
    finiteMean (fun i => u i + v i) = finiteMean u + finiteMean v := by
  simp only [finiteMean, Finset.sum_add_distrib, smul_add]

/-- Finite averaging commutes with subtraction. -/
theorem finiteMean_sub (u v : Fin n → E) :
    finiteMean (fun i => u i - v i) = finiteMean u - finiteMean v := by
  simp only [finiteMean, Finset.sum_sub_distrib, smul_sub]

/-- A nonempty uniform average preserves constants. -/
theorem finiteMean_const (hn : 0 < n) (v : E) : finiteMean (fun _ : Fin n => v) = v := by
  simp only [finiteMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- The norm of an average is bounded by the average of norms. -/
theorem norm_finiteMean_le (v : Fin n → E) : ‖finiteMean v‖ ≤ finiteMean (fun i => ‖v i‖) := by
  simp only [finiteMean, norm_smul, Real.norm_eq_abs, smul_eq_mul]
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Scalar averaging preserves pointwise order. -/
theorem finiteMean_mono {u v : Fin n → ℝ} (h : ∀ i, u i ≤ v i) : finiteMean u ≤ finiteMean v := by
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Scalar constants can be pulled outside a scalar finite average. -/
theorem finiteMean_mul (c : ℝ) (v : Fin n → ℝ) :
    finiteMean (fun i => c * v i) = c * finiteMean v := by
  simp only [finiteMean, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Pairing an average with a fixed vector commutes with averaging. -/
theorem finiteMean_inner (v : Fin n → E) (z : E) :
    finiteMean (fun i => inner ℝ (v i) z) = inner ℝ (finiteMean v) z := by
  simp only [finiteMean, real_inner_smul_left, sum_inner, smul_eq_mul]

/-- Centering a finite sample subtracts the squared norm of its mean from its second moment. -/
theorem finiteMean_centered_sq (hn : 0 < n) (v : Fin n → E) :
    finiteMean (fun i => ‖v i - finiteMean v‖ ^ 2) =
      finiteMean (fun i => ‖v i‖ ^ 2) - ‖finiteMean v‖ ^ 2 := by
  simp_rw [norm_sub_sq_real]
  rw [finiteMean_add, finiteMean_sub, finiteMean_mul, finiteMean_inner,
    finiteMean_const hn, real_inner_self_eq_norm_sq]
  ring

/-- Centering cannot increase a finite second moment. -/
theorem finiteMean_centered_sq_le (hn : 0 < n) (v : Fin n → E) :
    finiteMean (fun i => ‖v i - finiteMean v‖ ^ 2) ≤ finiteMean (fun i => ‖v i‖ ^ 2) := by
  rw [finiteMean_centered_sq hn]
  exact sub_le_self _ (sq_nonneg _)

/-- The common variance-reduced estimator bound used by SVRG and SAGA. -/
theorem finiteMean_control_variate_bound (hn : 0 < n) (u v : Fin n → E) :
    finiteMean (fun i => ‖u i - v i + finiteMean v‖ ^ 2) ≤
      2 * finiteMean (fun i => ‖u i‖ ^ 2) + 2 * finiteMean (fun i => ‖v i‖ ^ 2) := by
  have hp := finiteMean_mono (fun i => show ‖u i - v i + finiteMean v‖ ^ 2 ≤
      2 * ‖u i‖ ^ 2 + 2 * ‖v i - finiteMean v‖ ^ 2 from by
    rw [show u i - v i + finiteMean v = u i - (v i - finiteMean v) by abel]
    have ht := norm_sub_le (u i) (v i - finiteMean v)
    have hs := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr ht
    nlinarith [sq_nonneg (‖u i‖ - ‖v i - finiteMean v‖)])
  rw [finiteMean_add, finiteMean_mul, finiteMean_mul] at hp
  have hc := finiteMean_centered_sq_le hn v
  linarith

variable [CompleteSpace E]

/-- A nonempty finite collection of differentiable component objectives and their gradients. -/
structure FiniteSumProblem (n : ℕ) where
  /-- The component objectives. -/
  component : Fin n → E → ℝ
  /-- The component gradient maps. -/
  gradient : Fin n → E → E
  /-- The uniform distribution has at least one index. -/
  positive : 0 < n
  /-- Each supplied gradient is the actual derivative of its component objective. -/
  hasGradient : ∀ i x, HasGradientAt (component i) (gradient i x) x

/-- The average objective of a finite-sum problem. -/
noncomputable def FiniteSumProblem.F (P : FiniteSumProblem (E := E) n) (x : E) : ℝ :=
  finiteMean (fun i => P.component i x)

/-- The average component gradient. -/
noncomputable def FiniteSumProblem.gradF (P : FiniteSumProblem (E := E) n) (x : E) : E :=
  finiteMean (fun i => P.gradient i x)

/-- Differentiation commutes with a finite average of component objectives. -/
theorem finite_sum_has_gradient (P : FiniteSumProblem (E := E) n) (x : E) :
    HasGradientAt P.F (P.gradF x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! (HasFDerivAt.sum (u := Finset.univ)
    (fun i _ => (P.hasGradient i x).hasFDerivAt)).const_mul ((n : ℝ)⁻¹) using 1
  · funext y
    simp [FiniteSumProblem.F, finiteMean, smul_eq_mul]
  · simp [FiniteSumProblem.gradF, finiteMean]

/-- A common component smoothness constant is also a smoothness constant for their average. -/
theorem finite_sum_smooth (P : FiniteSumProblem (E := E) n) {L : ℝ}
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L) :
    HasLipschitzGradient P.F P.gradF L := by
  have hn : Nonempty (Fin n) := ⟨⟨0, P.positive⟩⟩
  refine ⟨(h (Classical.choice hn)).1, finite_sum_has_gradient P, ?_⟩
  intro x y
  change ‖finiteMean (fun i => P.gradient i x) - finiteMean (fun i => P.gradient i y)‖ ≤ _
  rw [← finiteMean_sub]
  calc
    _ ≤ finiteMean (fun i => ‖P.gradient i x - P.gradient i y‖) := norm_finiteMean_le _
    _ ≤ finiteMean (fun _ : Fin n => L * ‖x - y‖) := finiteMean_mono fun i => (h i).2.2 x y
    _ = _ := finiteMean_const P.positive _

/-- Averaged convex-smooth interpolation bounds component gradient differences at a stationary point. -/
theorem finite_sum_gradient_gap (P : FiniteSumProblem (E := E) n) {L : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L) (hL : 0 < L)
    (z : E) (hz : P.gradF z = 0) (x : E) :
    finiteMean (fun i => ‖P.gradient i x - P.gradient i z‖ ^ 2) ≤
      2 * L * (P.F x - P.F z) := by
  have hi := finiteMean_mono (fun i => convex_smooth_gradient_gap (hc i) (h i) hL x z)
  rw [finiteMean_mul, finiteMean_sub, finiteMean_sub, finiteMean_inner] at hi
  change (1 / (2 * L)) * finiteMean (fun i => ‖P.gradient i x - P.gradient i z‖ ^ 2) ≤
    P.F x - P.F z - inner ℝ (P.gradF z) (x - z) at hi
  rw [hz, inner_zero_left, sub_zero] at hi
  have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * L by positivity)
  field_simp at hm
  nlinarith

end OptLean4
