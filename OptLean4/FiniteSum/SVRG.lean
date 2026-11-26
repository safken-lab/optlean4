module

public import OptLean4.FiniteSum.Basic
public import OptLean4.Stochastic.SGDRates
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # SVRG estimators and epoch estimates

The finite averages below are expectations over a uniform component index.
The epoch interface records the uniform-mixture marginal transition law for
arbitrary integrable test functions. Fresh independent uniform indices imply
this law; the interface does not itself assert independence of the indices.
-/

@[expose] public section
namespace OptLean4
open MeasureTheory
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- SVRG's snapshot-corrected component gradient. -/
def svrgGrad (g_i : Fin n → E → E) (gradF : E → E) (x snapshot : E) (i : Fin n) : E :=
  g_i i x - g_i i snapshot + gradF snapshot

variable [CompleteSpace E]

/-- Uniform sampling makes the SVRG estimator unbiased. -/
theorem svrg_unbiased (P : FiniteSumProblem (E := E) n) (x snapshot : E) :
    finiteMean (svrgGrad P.gradient P.gradF x snapshot) = P.gradF x := by
  unfold svrgGrad
  rw [finiteMean_add, finiteMean_sub, finiteMean_const P.positive]
  change P.gradF x - P.gradF snapshot + P.gradF snapshot = P.gradF x
  abel

/-- The SVRG raw second moment is controlled by the current and snapshot objective gaps. -/
theorem svrg_variance_bound (P : FiniteSumProblem (E := E) n) {L : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L) (hL : 0 < L)
    (z : E) (hz : P.gradF z = 0) (x snapshot : E) :
    finiteMean (fun i => ‖svrgGrad P.gradient P.gradF x snapshot i‖ ^ 2) ≤
      4 * L * (P.F x - P.F z + P.F snapshot - P.F z) := by
  let u := fun i => P.gradient i x - P.gradient i z
  let v := fun i => P.gradient i snapshot - P.gradient i z
  have hm : finiteMean v = P.gradF snapshot := by
    dsimp [v]
    rw [finiteMean_sub]
    change P.gradF snapshot - P.gradF z = P.gradF snapshot
    rw [hz, sub_zero]
  have heq : ∀ i, u i - v i + finiteMean v = svrgGrad P.gradient P.gradF x snapshot i := by
    intro i
    rw [hm]
    dsimp [u, v, svrgGrad]
    abel
  have hb := finiteMean_control_variate_bound P.positive u v
  simp_rw [heq] at hb
  have hx := finite_sum_gradient_gap P hc h hL z hz x
  have hs := finite_sum_gradient_gap P hc h hL z hz snapshot
  dsimp [u, v] at hb
  linarith

/-- The uniform SVRG update satisfies the exact squared-distance identity. -/
theorem svrg_distance_identity (P : FiniteSumProblem (E := E) n) (x snapshot z : E) (η : ℝ) :
    finiteMean (fun i => ‖x - η • svrgGrad P.gradient P.gradF x snapshot i - z‖ ^ 2) =
      ‖x - z‖ ^ 2 - 2 * η * inner ℝ (P.gradF x) (x - z) +
        η ^ 2 * finiteMean (fun i => ‖svrgGrad P.gradient P.gradF x snapshot i‖ ^ 2) := by
  simp_rw [step_distance_sq, real_inner_comm (svrgGrad P.gradient P.gradF x snapshot _)]
  rw [finiteMean_add, finiteMean_sub, finiteMean_const P.positive,
    finiteMean_mul, finiteMean_mul, finiteMean_inner, svrg_unbiased]

/-- Convexity and the SVRG variance estimate give pointwise expected distance progress. -/
theorem svrg_distance_step (P : FiniteSumProblem (E := E) n) {L η : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L) (hL : 0 < L)
    (hη : 0 ≤ η) {μ : ℝ} (hsc : IsStrongConvexWithGrad P.F P.gradF μ)
    (z : E) (hz : P.gradF z = 0) (x snapshot : E) :
    finiteMean (fun i => ‖x - η • svrgGrad P.gradient P.gradF x snapshot i - z‖ ^ 2) ≤
      ‖x - z‖ ^ 2 - 2 * η * (1 - 2 * L * η) * (P.F x - P.F z) +
        4 * L * η ^ 2 * (P.F snapshot - P.F z) := by
  rw [svrg_distance_identity]
  have hv := mul_le_mul_of_nonneg_left (svrg_variance_bound P hc h hL z hz x snapshot) (sq_nonneg η)
  have hs := hsc.2 x z
  rw [show z - x = -(x - z) by abel, inner_neg_right, norm_neg] at hs
  have hn := mul_nonneg (div_nonneg hsc.1 (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg ‖x - z‖)
  have hm : η * (P.F x - P.F z) ≤ η * inner ℝ (P.gradF x) (x - z) :=
    mul_le_mul_of_nonneg_left (by linarith) hη
  nlinarith

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- A sampled SVRG epoch with a uniform-mixture marginal law for arbitrary test functions. -/
structure SVRGEpoch (P : FiniteSumProblem (E := E) n) (η : ℝ) (snapshot : E) where
  /-- The random inner iterates. -/
  X : ℕ → Ω → E
  /-- The sampled component indices. -/
  index : ℕ → Ω → Fin n
  /-- Each epoch starts at its snapshot. -/
  initial : ∀ ω, X 0 ω = snapshot
  /-- The pathwise SVRG recursion. -/
  step : ∀ k ω, X (k + 1) ω = X k ω - η • svrgGrad P.gradient P.gradF (X k ω) snapshot (index k ω)
  /-- Uniform-mixture marginal law, implied by fresh sampling and independent of the objective bound. -/
  transition : ∀ k (φ : E → ℝ), Integrable (fun ω => φ (X (k + 1) ω)) →
    Integrable (fun ω => finiteMean (fun i => φ (X k ω - η • svrgGrad P.gradient P.gradF (X k ω) snapshot i))) →
    (∫ ω, φ (X (k + 1) ω)) =
      ∫ ω, finiteMean (fun i => φ (X k ω - η • svrgGrad P.gradient P.gradF (X k ω) snapshot i))

/-- The requested SVRG epoch factor; contraction additionally requires this number to be below one. -/
noncomputable def svrgContractionFactor (μ L η : ℝ) (m : ℕ) : ℝ :=
  1 / (μ * η * (1 - 4 * L * η) * m) +
    (4 * L * η * (m + 1)) / ((1 - 4 * L * η) * m)

/-- Fresh uniform SVRG epochs satisfy the explicit objective-gap factor bound.
The left side is the expectation obtained by independently selecting a uniform inner iterate. -/
theorem svrg_epoch_factor_bound (P : FiniteSumProblem (E := E) n) {L μ η : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (hμ : 0 < μ) (hη : 0 < η) (hsmall : η < 1 / (4 * L))
    (hsc : IsStrongConvexWithGrad P.F P.gradF μ) (z snapshot : E) (hz : P.gradF z = 0)
    (Q : SVRGEpoch (Ω := Ω) P η snapshot)
    (hobj : ∀ k, Integrable (fun ω => P.F (Q.X k ω)))
    (hdist : ∀ k, Integrable (fun ω => ‖Q.X k ω - z‖ ^ 2))
    (htrial : ∀ k, Integrable (fun ω => finiteMean (fun i =>
      ‖Q.X k ω - η • svrgGrad P.gradient P.gradF (Q.X k ω) snapshot i - z‖ ^ 2)))
    {m : ℕ} (hm : 0 < m) :
    (∑ k ∈ Finset.range m, ((∫ ω, P.F (Q.X k ω)) - P.F z)) / m ≤
      svrgContractionFactor μ L η m * (P.F snapshot - P.F z) := by
  let A := fun k => (∫ ω, P.F (Q.X k ω)) - P.F z
  let R := fun k => ∫ ω, ‖Q.X k ω - z‖ ^ 2
  let Δ := P.F snapshot - P.F z
  have hlower : ∀ x, P.F z ≤ P.F x := by
    intro x
    have hh := hsc.2 z x
    rw [hz, inner_zero_left, add_zero] at hh
    have hn := mul_nonneg (div_nonneg hμ.le (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg ‖x - z‖)
    linarith
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hlower snapshot)
  have hA : ∀ k, 0 ≤ A k := by
    intro k
    have hi := integral_mono (integrable_const (P.F z)) (hobj k) (fun ω => hlower (Q.X k ω))
    simp only [integral_const, probReal_univ, one_smul] at hi
    exact sub_nonneg.mpr hi
  have hstep : ∀ k, 2 * η * (1 - 2 * L * η) * A k ≤ R k - R (k + 1) + 4 * L * η ^ 2 * Δ := by
    intro k
    have ha : Integrable (fun ω => 2 * η * (1 - 2 * L * η) * (P.F (Q.X k ω) - P.F z)) :=
      ((hobj k).sub (integrable_const _)).const_mul _
    have hb : Integrable (fun ω => ‖Q.X k ω - z‖ ^ 2 -
        2 * η * (1 - 2 * L * η) * (P.F (Q.X k ω) - P.F z)) := (hdist k).sub ha
    have hi := integral_mono (htrial k) (hb.add (integrable_const (4 * L * η ^ 2 * Δ)))
      (fun ω => svrg_distance_step P hc h hL hη.le hsc z hz (Q.X k ω) snapshot)
    simp only [Pi.add_apply] at hi
    rw [← Q.transition k (fun x => ‖x - z‖ ^ 2) (hdist (k + 1)) (htrial k),
      integral_add hb (integrable_const _), integral_sub (hdist k) ha,
      integral_const_mul, integral_sub (hobj k) (integrable_const _)] at hi
    simp only [integral_const, probReal_univ, one_smul] at hi
    dsimp [A, R, Δ]
    linarith
  have htel : ∀ t, 2 * η * (1 - 2 * L * η) * (∑ k ∈ Finset.range t, A k) ≤
      R 0 - R t + 4 * L * η ^ 2 * t * Δ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep t
      simp only [Nat.cast_add, Nat.cast_one]
      nlinarith
  have hr0 : R 0 = ‖snapshot - z‖ ^ 2 := by simp [R, Q.initial]
  have hr : 0 ≤ R m := integral_nonneg fun _ => sq_nonneg _
  have hs := htel m
  rw [hr0] at hs
  have hstrong := hsc.2 z snapshot
  rw [hz, inner_zero_left, add_zero] at hstrong
  have hinit : ‖snapshot - z‖ ^ 2 ≤ 2 * Δ / μ := by
    apply (le_div_iff₀ hμ).mpr
    dsimp [Δ]
    nlinarith
  have hsumn : 0 ≤ ∑ k ∈ Finset.range m, A k := Finset.sum_nonneg fun k _ => hA k
  have hcpos : 0 < 1 - 4 * L * η := by
    have hh := (lt_div_iff₀ (show 0 < 4 * L by positivity)).mp hsmall
    nlinarith
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcoef : 0 < 2 * η * (1 - 4 * L * η) := by positivity
  change (∑ k ∈ Finset.range m, A k) / m ≤ svrgContractionFactor μ L η m * Δ
  apply (div_le_iff₀ hmpos).mpr
  apply le_of_mul_le_mul_left (a := 2 * η * (1 - 4 * L * η)) ?_ hcoef
  calc
    _ ≤ ‖snapshot - z‖ ^ 2 + 4 * L * η ^ 2 * m * Δ := by
      have hh := mul_nonneg (show 0 ≤ 4 * L * η ^ 2 by positivity) hsumn
      nlinarith
    _ ≤ 2 * Δ / μ + 8 * L * η ^ 2 * (m + 1) * Δ := by
      have hh := mul_nonneg (show 0 ≤ 4 * L * η ^ 2 * (m + 2) by positivity) hΔ
      nlinarith
    _ = _ := by
      dsimp [svrgContractionFactor]
      field_simp [show 1 - L * η * 4 ≠ 0 by nlinarith]
      ring

/-- Johnson and Zhang's Theorem 1 epoch factor, with zero-based inner iterates. -/
noncomputable def svrgPaperFactor (μ L η : ℝ) (m : ℕ) : ℝ :=
  1 / (μ * η * (1 - 2 * L * η) * m) + 2 * L * η / (1 - 2 * L * η)

/-- Fresh uniform SVRG epochs satisfy the explicit objective-gap factor bound.
This is the factor in Johnson and Zhang (2013), Theorem 1, before imposing strict contraction. -/
theorem svrg_epoch_paper_bound (P : FiniteSumProblem (E := E) n) {L μ η : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (hμ : 0 < μ) (hη : 0 < η) (hsmall : η < 1 / (2 * L))
    (hsc : IsStrongConvexWithGrad P.F P.gradF μ) (z snapshot : E) (hz : P.gradF z = 0)
    (Q : SVRGEpoch (Ω := Ω) P η snapshot)
    (hobj : ∀ k, Integrable (fun ω => P.F (Q.X k ω)))
    (hdist : ∀ k, Integrable (fun ω => ‖Q.X k ω - z‖ ^ 2))
    (htrial : ∀ k, Integrable (fun ω => finiteMean (fun i =>
      ‖Q.X k ω - η • svrgGrad P.gradient P.gradF (Q.X k ω) snapshot i - z‖ ^ 2)))
    {m : ℕ} (hm : 0 < m) :
    (∑ k ∈ Finset.range m, ((∫ ω, P.F (Q.X k ω)) - P.F z)) / m ≤
      svrgPaperFactor μ L η m * (P.F snapshot - P.F z) := by
  let A := fun k => (∫ ω, P.F (Q.X k ω)) - P.F z
  let R := fun k => ∫ ω, ‖Q.X k ω - z‖ ^ 2
  let Δ := P.F snapshot - P.F z
  have hstep : ∀ k, 2 * η * (1 - 2 * L * η) * A k ≤ R k - R (k + 1) + 4 * L * η ^ 2 * Δ := by
    intro k
    have ha : Integrable (fun ω => 2 * η * (1 - 2 * L * η) * (P.F (Q.X k ω) - P.F z)) :=
      ((hobj k).sub (integrable_const _)).const_mul _
    have hb : Integrable (fun ω => ‖Q.X k ω - z‖ ^ 2 -
        2 * η * (1 - 2 * L * η) * (P.F (Q.X k ω) - P.F z)) := (hdist k).sub ha
    have hi := integral_mono (htrial k) (hb.add (integrable_const (4 * L * η ^ 2 * Δ)))
      (fun ω => svrg_distance_step P hc h hL hη.le hsc z hz (Q.X k ω) snapshot)
    simp only [Pi.add_apply] at hi
    rw [← Q.transition k (fun x => ‖x - z‖ ^ 2) (hdist (k + 1)) (htrial k),
      integral_add hb (integrable_const _), integral_sub (hdist k) ha,
      integral_const_mul, integral_sub (hobj k) (integrable_const _)] at hi
    simp only [integral_const, probReal_univ, one_smul] at hi
    dsimp [A, R, Δ]
    linarith
  have htel : ∀ t, 2 * η * (1 - 2 * L * η) * (∑ k ∈ Finset.range t, A k) ≤
      R 0 - R t + 4 * L * η ^ 2 * t * Δ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep t
      simp only [Nat.cast_add, Nat.cast_one]
      nlinarith
  have hr0 : R 0 = ‖snapshot - z‖ ^ 2 := by simp [R, Q.initial]
  have hr : 0 ≤ R m := integral_nonneg fun _ => sq_nonneg _
  have hs := htel m
  rw [hr0] at hs
  have hstrong := hsc.2 z snapshot
  rw [hz, inner_zero_left, add_zero] at hstrong
  have hinit : ‖snapshot - z‖ ^ 2 ≤ 2 * Δ / μ := by
    apply (le_div_iff₀ hμ).mpr
    dsimp [Δ]
    nlinarith
  have hcpos : 0 < 1 - 2 * L * η := by
    have hh := (lt_div_iff₀ (show 0 < 2 * L by positivity)).mp hsmall
    nlinarith
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcoef : 0 < 2 * η * (1 - 2 * L * η) := by positivity
  change (∑ k ∈ Finset.range m, A k) / m ≤ svrgPaperFactor μ L η m * Δ
  apply (div_le_iff₀ hmpos).mpr
  apply le_of_mul_le_mul_left (a := 2 * η * (1 - 2 * L * η)) ?_ hcoef
  calc
    _ ≤ ‖snapshot - z‖ ^ 2 + 4 * L * η ^ 2 * m * Δ := by linarith
    _ ≤ 2 * Δ / μ + 4 * L * η ^ 2 * m * Δ := by linarith
    _ = _ := by
      dsimp [svrgPaperFactor]
      field_simp [show 1 - L * η * 2 ≠ 0 by nlinarith]
      ring

/-- An SVRG epoch has a genuinely contracting factor under the paper's numerical condition. -/
theorem svrg_epoch_contraction (P : FiniteSumProblem (E := E) n) {L μ η : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (hμ : 0 < μ) (hη : 0 < η) (hsmall : η < 1 / (2 * L))
    (hsc : IsStrongConvexWithGrad P.F P.gradF μ) (z snapshot : E) (hz : P.gradF z = 0)
    (Q : SVRGEpoch (Ω := Ω) P η snapshot)
    (hobj : ∀ k, Integrable (fun ω => P.F (Q.X k ω)))
    (hdist : ∀ k, Integrable (fun ω => ‖Q.X k ω - z‖ ^ 2))
    (htrial : ∀ k, Integrable (fun ω => finiteMean (fun i =>
      ‖Q.X k ω - η • svrgGrad P.gradient P.gradF (Q.X k ω) snapshot i - z‖ ^ 2)))
    {m : ℕ} (hm : 0 < m) (hcontract : svrgPaperFactor μ L η m < 1) :
    (∑ k ∈ Finset.range m, ((∫ ω, P.F (Q.X k ω)) - P.F z)) / m ≤
      svrgPaperFactor μ L η m * (P.F snapshot - P.F z) ∧
      svrgPaperFactor μ L η m < 1 := by
  exact ⟨svrg_epoch_paper_bound P hc h hL hμ hη hsmall hsc z snapshot hz Q hobj hdist htrial hm,
    hcontract⟩


/-- The uniform probability law on a positive number of epoch indices; zero gives the zero measure. -/
noncomputable def uniformEpochMeasure (m : ℕ) : Measure (Fin m) :=
  ENNReal.ofReal (1 / (m : ℝ)) • Measure.count

/-- The epoch-index law is a probability measure whenever the epoch is nonempty. -/
theorem uniformEpochMeasure_isProbability {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (uniformEpochMeasure m) := by
  constructor
  have hn : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  simp [uniformEpochMeasure, Measure.count_univ, Nat.cast_pos.mpr hm]
  exact ENNReal.inv_mul_cancel hn (by simp)

/-- The actual output obtained by an independent uniform choice of an inner-iterate index. -/
def SVRGEpoch.sampledOutput {P : FiniteSumProblem (E := E) n} {η : ℝ} {snapshot : E}
    (Q : SVRGEpoch (Ω := Ω) P η snapshot) (m : ℕ) (u : Fin m × Ω) : E :=
  Q.X u.1.val u.2

/-- Product-measure sampling identifies the output's expected gap with the finite epoch average.
Integrability explicitly prevents the totalized Bochner integral from hiding a missing moment. -/
theorem SVRGEpoch.sampledOutput_expectation {P : FiniteSumProblem (E := E) n}
    {η : ℝ} {snapshot : E} (Q : SVRGEpoch (Ω := Ω) P η snapshot) (m : ℕ) (z : E)
    (hobj : ∀ k, Integrable (fun ω => P.F (Q.X k ω)))
    (hout : Integrable (fun u => P.F (Q.sampledOutput m u) - P.F z)
      ((uniformEpochMeasure m).prod volume)) :
    (∫ u, P.F (Q.sampledOutput m u) - P.F z ∂(uniformEpochMeasure m).prod volume) =
      (∑ k ∈ Finset.range m, ((∫ ω, P.F (Q.X k ω)) - P.F z)) / m := by
  rw [integral_prod _ hout]
  simp only [sampledOutput]
  simp_rw [integral_sub (hobj _) (integrable_const _), integral_const,
    probReal_univ, one_smul]
  rw [uniformEpochMeasure, integral_smul_measure, integral_count]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((∫ ω, P.F (Q.X k ω)) - P.F z))]
  ring

-- Nontrivial admissible parameters: the strict-contraction requirement is satisfiable.
example : svrgPaperFactor 1 1 (1 / 8) 32 = 2 / 3 := by norm_num [svrgPaperFactor]

/-- Strict SVRG contraction for an actual independently sampled output on the product probability space. -/
theorem svrg_sampled_epoch_contraction (P : FiniteSumProblem (E := E) n) {L μ η : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (hμ : 0 < μ) (hη : 0 < η) (hsmall : η < 1 / (2 * L))
    (hsc : IsStrongConvexWithGrad P.F P.gradF μ) (z snapshot : E) (hz : P.gradF z = 0)
    (Q : SVRGEpoch (Ω := Ω) P η snapshot)
    (hobj : ∀ k, Integrable (fun ω => P.F (Q.X k ω)))
    (hdist : ∀ k, Integrable (fun ω => ‖Q.X k ω - z‖ ^ 2))
    (htrial : ∀ k, Integrable (fun ω => finiteMean (fun i =>
      ‖Q.X k ω - η • svrgGrad P.gradient P.gradF (Q.X k ω) snapshot i - z‖ ^ 2)))
    {m : ℕ} (hm : 0 < m) (hcontract : svrgPaperFactor μ L η m < 1)
    (hout : Integrable (fun u => P.F (Q.sampledOutput m u) - P.F z)
      ((uniformEpochMeasure m).prod volume)) :
    (∫ u, P.F (Q.sampledOutput m u) - P.F z ∂(uniformEpochMeasure m).prod volume) ≤
      svrgPaperFactor μ L η m * (P.F snapshot - P.F z) ∧
      svrgPaperFactor μ L η m < 1 := by
  rw [Q.sampledOutput_expectation m z hobj hout]
  exact svrg_epoch_contraction P hc h hL hμ hη hsmall hsc z snapshot hz Q hobj hdist htrial hm hcontract

variable {Ξ : Type*} [MeasureSpace Ξ] [IsProbabilityMeasure (volume : Measure Ξ)]

/-- Successive SVRG epochs with actual sampled outputs and a fresh-output transition law.
The inner probability space describes a fresh epoch conditional on its input snapshot;
the outer space carries the entire snapshot trajectory. -/
structure SVRGMultiEpoch (P : FiniteSumProblem (E := E) n) (η : ℝ) (m : ℕ) where
  /-- Random outer snapshots. -/
  snapshot : ℕ → Ξ → E
  /-- A certified fresh inner epoch at each current snapshot. -/
  epoch : ∀ s ξ, SVRGEpoch (Ω := Ω) P η (snapshot s ξ)
  /-- Actual epoch-output draws. -/
  draw : ℕ → Ξ → Fin m × Ω
  /-- The next snapshot is an actual inner iterate. -/
  step : ∀ s ξ, snapshot (s + 1) ξ = (epoch s ξ).sampledOutput m (draw s ξ)
  /-- Fresh epoch and uniform output sampling, for arbitrary integrable tests. -/
  transition : ∀ s (φ : E → ℝ), Integrable (fun ξ => φ (snapshot (s + 1) ξ)) →
    Integrable (fun ξ => ∫ u, φ ((epoch s ξ).sampledOutput m u)
      ∂(uniformEpochMeasure m).prod volume) →
    (∫ ξ, φ (snapshot (s + 1) ξ)) =
      ∫ ξ, ∫ u, φ ((epoch s ξ).sampledOutput m u) ∂(uniformEpochMeasure m).prod volume

omit [IsProbabilityMeasure (volume : Measure Ξ)] in
/-- Multi-epoch SVRG contracts expected suboptimality geometrically. Every epoch satisfies
the actual inner update and sampled-output law; its contraction is derived from the
single-epoch theorem rather than imposed as a process field. -/
theorem svrg_multiepoch_convergence (P : FiniteSumProblem (E := E) n) {L μ η : ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (P.component i))
    (h : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (hμ : 0 < μ) (hη : 0 < η) (hsmall : η < 1 / (2 * L))
    (hsc : IsStrongConvexWithGrad P.F P.gradF μ) (z : E) (hz : P.gradF z = 0)
    {m : ℕ} (hm : 0 < m) (hcontract : svrgPaperFactor μ L η m < 1)
    (Q : SVRGMultiEpoch (Ω := Ω) (Ξ := Ξ) P η m)
    (hobj : ∀ s ξ k, Integrable (fun ω => P.F ((Q.epoch s ξ).X k ω)))
    (hdist : ∀ s ξ k, Integrable (fun ω => ‖(Q.epoch s ξ).X k ω - z‖ ^ 2))
    (htrial : ∀ s ξ k, Integrable (fun ω => finiteMean (fun i =>
      ‖(Q.epoch s ξ).X k ω - η • svrgGrad P.gradient P.gradF
        ((Q.epoch s ξ).X k ω) (Q.snapshot s ξ) i - z‖ ^ 2)))
    (hout : ∀ s ξ, Integrable (fun u => P.F ((Q.epoch s ξ).sampledOutput m u) - P.F z)
      ((uniformEpochMeasure m).prod volume))
    (hgap : ∀ s, Integrable (fun ξ => P.F (Q.snapshot s ξ) - P.F z))
    (hmix : ∀ s, Integrable (fun ξ => ∫ u, P.F ((Q.epoch s ξ).sampledOutput m u) - P.F z
      ∂(uniformEpochMeasure m).prod volume)) (s : ℕ) :
    (∫ ξ, P.F (Q.snapshot s ξ) - P.F z) ≤
      (svrgPaperFactor μ L η m) ^ s * (∫ ξ, P.F (Q.snapshot 0 ξ) - P.F z) := by
  let r := svrgPaperFactor μ L η m
  have hr : 0 ≤ r := by
    have hp : 0 < 1 - 2 * L * η := by
      have hh := (lt_div_iff₀ (show 0 < 2 * L by positivity)).mp hsmall
      nlinarith
    dsimp [r, svrgPaperFactor]
    positivity
  have hs (t : ℕ) : (∫ ξ, P.F (Q.snapshot (t + 1) ξ) - P.F z) ≤
      r * (∫ ξ, P.F (Q.snapshot t ξ) - P.F z) := by
    rw [Q.transition t (fun x => P.F x - P.F z) (hgap (t + 1)) (hmix t)]
    have hi := integral_mono (hmix t) ((hgap t).const_mul r) (fun ξ =>
      (svrg_sampled_epoch_contraction P hc h hL hμ hη hsmall hsc z (Q.snapshot t ξ) hz
        (Q.epoch t ξ) (hobj t ξ) (hdist t ξ) (htrial t ξ) hm hcontract (hout t ξ)).1)
    simpa only [integral_const_mul] using hi
  have hb := geom_series_bound
    (a := fun t => ∫ ξ, P.F (Q.snapshot t ξ) - P.F z) (b := 0) (c := 1 - r)
    (sub_pos.mpr hcontract) (by linarith) le_rfl
    (fun t => by simpa only [sub_sub_cancel, add_zero] using hs t) s
  simpa only [sub_sub_cancel, zero_div, add_zero] using hb

end OptLean4
