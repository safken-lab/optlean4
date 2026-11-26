module

public import OptLean4.Geometry.Bregman
public import OptLean4.Stochastic.SGDRates
import Mathlib.Tactic

/-! # Stochastic mirror descent from first-order optimality -/

@[expose] public section
namespace OptLean4
open MeasureTheory ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A feasible mirror update characterized by its first-order variational inequality. -/
def IsMirrorStep (C : Set E) (gradψ : E → E) (α : ℝ) (x d y : E) : Prop :=
  y ∈ C ∧ ∀ z ∈ C, 0 ≤ inner ℝ (α • d + gradψ y - gradψ x) (z - y)

/-- A strongly convex mirror potential yields the standard one-step Bregman progress bound. -/
theorem mirror_descent_one_step {ψ : E → ℝ} {gradψ : E → E} {μ α : ℝ} {C : Set E}
    (hψ : IsStrongConvexWithGrad ψ gradψ μ) (hμ : 0 < μ) (hα : 0 ≤ α)
    {x d y z : E} (hstep : IsMirrorStep C gradψ α x d y) (hz : z ∈ C) :
    α * inner ℝ d (x - z) ≤ bregmanDiv ψ gradψ z x - bregmanDiv ψ gradψ z y +
      (α ^ 2 / (2 * μ)) * ‖d‖ ^ 2 := by
  have hc := mul_le_mul_of_nonneg_left (real_inner_le_norm d (x - y)) hα
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * μ by positivity)
  have hy : α * inner ℝ d (x - y) - (μ / 2) * ‖x - y‖ ^ 2 ≤
      (α ^ 2 * ‖d‖ ^ 2) / (2 * μ) := by
    apply (le_div_iff₀ (show 0 < 2 * μ by positivity)).mpr
    nlinarith [sq_nonneg (α * ‖d‖ - μ * ‖x - y‖)]
  have hl := bregman_strong_convex_lb hψ y x
  rw [norm_sub_rev y x] at hl
  have ht := bregman_three_point ψ gradψ x y z
  have ho := hstep.2 z hz
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_right] at ho ht hy ⊢
  have heq : (α ^ 2 / (2 * μ)) * ‖d‖ ^ 2 = (α ^ 2 * ‖d‖ ^ 2) / (2 * μ) := by ring
  rw [heq]
  linarith

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- A filtered mirror trajectory driven by conditionally unbiased square-integrable directions. -/
structure FilteredSMD (C : Set E) (gradψ g : E → E) (α : ℕ → ℝ) where
  /-- Information available before each sampled direction. -/
  filtration : Filtration ℕ (inferInstance : MeasurableSpace Ω)
  /-- Deterministic initial point. -/
  initial : E
  /-- Feasibility of the initial point. -/
  initial_mem : initial ∈ C
  /-- Random iterates. -/
  X : ℕ → Ω → E
  /-- Random oracle directions. -/
  D : ℕ → Ω → E
  /-- Initialization of every path. -/
  initial_eq : ∀ ω, X 0 ω = initial
  /-- The actual mirror-step optimality condition on every path. -/
  step : ∀ k ω, IsMirrorStep C gradψ (α k) (X k ω) (D k ω) (X (k + 1) ω)
  /-- The current iterate is known before sampling the direction. -/
  adapted : ∀ k, AEStronglyMeasurable[filtration k] (X k) volume
  /-- Integrable iterates. -/
  iterate_integrable : ∀ k, Integrable (X k)
  /-- Finite iterate second moments. -/
  iterate_square_integrable : ∀ k, Integrable (fun ω => ‖X k ω‖ ^ 2)
  /-- Integrable sampled directions. -/
  direction_integrable : ∀ k, Integrable (D k)
  /-- Finite direction second moments. -/
  direction_square_integrable : ∀ k, Integrable (fun ω => ‖D k ω‖ ^ 2)
  /-- Conditional unbiasedness of the oracle. -/
  unbiased : ∀ k, volume[D k | filtration k] =ᵐ[volume] fun ω => g (X k ω)

variable [CompleteSpace E] {C : Set E} {ψ f : E → ℝ} {gradψ g : E → E} {α : ℕ → ℝ}

/-- Every filtered SGD trajectory is an unconstrained Euclidean mirror-descent trajectory.
This transfers actual updates and conditional laws, with no convergence assumption. -/
noncomputable def FilteredSGD.toEuclideanSMD {σ : ℝ}
    (P : FilteredSGD (Ω := Ω) g α σ) : FilteredSMD (Ω := Ω) Set.univ id g α where
  filtration := P.filtration
  initial := P.initial
  initial_mem := Set.mem_univ _
  X := P.X
  D := P.D
  initial_eq := P.initial_eq
  step := by
    intro k ω
    refine ⟨Set.mem_univ _, ?_⟩
    intro z _
    have heq : α k • P.D k ω + id (P.X (k + 1) ω) - id (P.X k ω) = 0 := by
      rw [P.step]
      simp only [id_eq]
      module
    rw [heq, inner_zero_left]
  adapted := P.iterate_adapted
  iterate_integrable := P.iterate_integrable
  iterate_square_integrable := P.iterate_square_integrable
  direction_integrable := P.direction_integrable
  direction_square_integrable := P.direction_square_integrable
  unbiased := P.unbiased

/-- Conditional unbiasedness preserves the comparator pairing needed for mirror descent. -/
theorem FilteredSMD.expected_pairing (P : FilteredSMD (Ω := Ω) C gradψ g α) (z : E) (k : ℕ) :
    Integrable (fun ω => inner ℝ (P.X k ω - z) (P.D k ω)) ∧
    Integrable (fun ω => inner ℝ (P.X k ω - z) (g (P.X k ω))) ∧
    (∫ ω, inner ℝ (P.X k ω - z) (P.D k ω)) = ∫ ω, inner ℝ (P.X k ω - z) (g (P.X k ω)) := by
  have hd : Integrable (fun ω => ‖P.X k ω - z‖ ^ 2) := by
    simp_rw [norm_sub_sq_real]
    exact ((P.iterate_square_integrable k).sub
      (((P.iterate_integrable k).inner_const z).const_mul 2)).add (integrable_const _)
  have hi := integrable_pairing_of_square_moments (fun ω => P.X k ω - z) (P.D k)
    ((P.iterate_integrable k).sub (integrable_const z)).aestronglyMeasurable
    (P.direction_integrable k).aestronglyMeasurable hd (P.direction_square_integrable k)
  have hp := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ)
    ((P.adapted k).sub aestronglyMeasurable_const) hi (P.direction_integrable k)
  have heq : volume[fun ω => inner ℝ (P.X k ω - z) (P.D k ω) | P.filtration k]
      =ᵐ[volume] fun ω => inner ℝ (P.X k ω - z) (g (P.X k ω)) := by
    filter_upwards [hp, P.unbiased k] with ω hω hu
    convert! hω using 1
    simp [hu]
    exact inner_sub_left _ _ _
  refine ⟨hi, integrable_condExp.congr heq, ?_⟩
  rw [← integral_condExp (P.filtration.le k)]
  exact integral_congr_ae heq

/-- Conditional expected mirror progress for a convex objective. -/
theorem smd_expected_one_step (P : FilteredSMD (Ω := Ω) C gradψ g α)
    {μ G : ℝ} (hψ : IsStrongConvexWithGrad ψ gradψ μ) (hμ : 0 < μ)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (z : E) (hz : z ∈ C) (hα : ∀ k, 0 ≤ α k)
    (hobj : ∀ k, Integrable (fun ω => f (P.X k ω)))
    (hB : ∀ k, Integrable (fun ω => bregmanDiv ψ gradψ z (P.X k ω)))
    (hG : ∀ k, (∫ ω, ‖P.D k ω‖ ^ 2) ≤ G ^ 2) (k : ℕ) :
    α k * ((∫ ω, f (P.X k ω)) - f z) ≤
      (∫ ω, bregmanDiv ψ gradψ z (P.X k ω)) -
        (∫ ω, bregmanDiv ψ gradψ z (P.X (k + 1) ω)) + (α k) ^ 2 / (2 * μ) * G ^ 2 := by
  have hp := P.expected_pairing z k
  have hs : Integrable (fun ω => bregmanDiv ψ gradψ z (P.X k ω) -
      bregmanDiv ψ gradψ z (P.X (k + 1) ω)) := (hB k).sub (hB (k + 1))
  have hn : Integrable (fun ω => (α k) ^ 2 / (2 * μ) * ‖P.D k ω‖ ^ 2) :=
    (P.direction_square_integrable k).const_mul _
  have hi := integral_mono (hp.1.const_mul (α k)) (hs.add hn) (fun ω => by
    simpa only [real_inner_comm (P.D k ω) (P.X k ω - z), Pi.add_apply] using
      mirror_descent_one_step hψ hμ (hα k) (P.step k ω) hz)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hs hn, integral_sub (hB k) (hB (k + 1)),
    integral_const_mul, hp.2.2] at hi
  have hc' := integral_mono ((hobj k).sub (integrable_const (f z))) hp.2.1 (fun ω => by
    have hh := convex_gradient_support hc hg (P.X k ω) z
    simp only [inner_sub_right] at hh
    simp only [Pi.sub_apply, inner_sub_left]
    rw [real_inner_comm (g (P.X k ω)) (P.X k ω), real_inner_comm (g (P.X k ω)) z]
    linarith)
  simp only [Pi.sub_apply] at hc'
  rw [integral_sub (hobj k) (integrable_const (f z))] at hc'
  simp only [integral_const, probReal_univ, one_smul] at hc'
  have hm := mul_le_mul_of_nonneg_left hc' (hα k)
  have hnoise := mul_le_mul_of_nonneg_left (hG k) (show 0 ≤ (α k) ^ 2 / (2 * μ) by positivity)
  linarith

omit [CompleteSpace E] [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Feasible initialization and mirror steps keep every iterate in the constraint set. -/
theorem FilteredSMD.iterate_mem (P : FilteredSMD (Ω := Ω) C gradψ g α) (k : ℕ) (ω : Ω) :
    P.X k ω ∈ C := by
  cases k with
  | zero => rw [P.initial_eq]; exact P.initial_mem
  | succ k => exact (P.step k ω).1

omit [CompleteSpace E] [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Convex constraints contain every positive-weight average of the mirror iterates. -/
theorem FilteredSMD.weightedIterate_mem (P : FilteredSMD (Ω := Ω) C gradψ g α)
    (hC : Convex ℝ C) (hα : ∀ k, 0 < α k) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    weightedIterate α P.X T ω ∈ C := by
  have hp : 0 < ∑ k ∈ Finset.range T, α k :=
    Finset.sum_pos (fun k _ => hα k) (Finset.nonempty_range_iff.mpr hT.ne')
  exact hC.centerMass_mem (fun k _ => (hα k).le) hp (fun k _ => P.iterate_mem k ω)

/-- Integrable convex objective values at the iterates imply integrability at their weighted average. -/
theorem convex_weighted_objective_integrable (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (g x) x) (X : ℕ → Ω → E)
    (hX : ∀ k, Integrable (X k)) (ho : ∀ k, Integrable (fun ω => f (X k ω)))
    (hα : ∀ k, 0 < α k) {T : ℕ} (hT : 0 < T) :
    Integrable (fun ω => f (weightedIterate α X T ω)) := by
  have hx : Integrable (weightedIterate α X T) :=
    (integrable_finsetSum (Finset.range T) (fun k _ => (hX k).smul (α k))).smul _
  have hl : Integrable (fun ω => f 0 + inner ℝ (g 0) (weightedIterate α X T ω)) :=
    (integrable_const _).add (hx.const_inner (g 0))
  have hu : Integrable (fun ω => (∑ k ∈ Finset.range T, α k * f (X k ω)) /
      (∑ k ∈ Finset.range T, α k)) :=
    (integrable_finsetSum (Finset.range T) (fun k _ => (ho k).const_mul (α k))).div_const _
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  apply (hl.abs.add hu.abs).mono' (hf.comp_aestronglyMeasurable hx.aestronglyMeasurable)
  filter_upwards [] with ω
  have hlo := convex_gradient_support hc hg 0 (weightedIterate α X T ω)
  simp only [sub_zero] at hlo
  have hup := weightedIterate_jensen hc X hα hT ω
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (f 0 + inner ℝ (g 0) (weightedIterate α X T ω)),
      abs_nonneg ((∑ k ∈ Finset.range T, α k * f (X k ω)) / (∑ k ∈ Finset.range T, α k))]
  · linarith [le_abs_self ((∑ k ∈ Finset.range T, α k * f (X k ω)) /
      (∑ k ∈ Finset.range T, α k)), abs_nonneg (f 0 + inner ℝ (g 0) (weightedIterate α X T ω))]

/-- Stochastic mirror descent bounds the expected objective at its weighted average.
Constant steps proportional to `T⁻¹/²` give the standard inverse-square-root rate. -/
theorem smd_convex_ergodic_rate (P : FilteredSMD (Ω := Ω) C gradψ g α)
    {μ G : ℝ} (hψ : IsStrongConvexWithGrad ψ gradψ μ) (hμ : 0 < μ)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (z : E) (hz : z ∈ C) (hα : ∀ k, 0 < α k)
    (hobj : ∀ k, Integrable (fun ω => f (P.X k ω)))
    (hB : ∀ k, Integrable (fun ω => bregmanDiv ψ gradψ z (P.X k ω)))
    (hG : ∀ k, (∫ ω, ‖P.D k ω‖ ^ 2) ≤ G ^ 2) {T : ℕ} (hT : 0 < T) :
    (∫ ω, f (weightedIterate α P.X T ω) - f z) ≤
      (bregmanDiv ψ gradψ z P.initial + (G ^ 2 / (2 * μ)) * ∑ k ∈ Finset.range T, (α k) ^ 2) /
        (∑ k ∈ Finset.range T, α k) := by
  have ht : ∀ t, (∑ k ∈ Finset.range t, α k * ((∫ ω, f (P.X k ω)) - f z)) ≤
      (∫ ω, bregmanDiv ψ gradψ z (P.X 0 ω)) -
        (∫ ω, bregmanDiv ψ gradψ z (P.X t ω)) +
          (G ^ 2 / (2 * μ)) * ∑ k ∈ Finset.range t, (α k) ^ 2 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hs := smd_expected_one_step P hψ hμ hc hg z hz (fun k => (hα k).le) hobj hB hG t
      have heq : (α t) ^ 2 / (2 * μ) * G ^ 2 = (G ^ 2 / (2 * μ)) * (α t) ^ 2 := by ring
      rw [heq] at hs
      nlinarith
  have htel := ht T
  simp only [P.initial_eq, integral_const, probReal_univ, one_smul] at htel
  have hn : 0 ≤ ∫ ω, bregmanDiv ψ gradψ z (P.X T ω) := integral_nonneg fun ω =>
    (show 0 ≤ (μ / 2) * ‖z - P.X T ω‖ ^ 2 by positivity).trans (bregman_strong_convex_lb hψ _ _)
  have hbo := convex_weighted_objective_integrable hc hg P.X P.iterate_integrable hobj hα hT
  have hsum : Integrable (fun ω => ∑ k ∈ Finset.range T, α k * f (P.X k ω)) :=
    integrable_finsetSum (Finset.range T) (fun k _ => (hobj k).const_mul (α k))
  have hj := integral_mono hbo (hsum.div_const _) (weightedIterate_jensen hc P.X hα hT)
  rw [integral_div, integral_finsetSum (Finset.range T) (fun k _ => (hobj k).const_mul (α k))] at hj
  simp_rw [integral_const_mul] at hj
  have hp : 0 < ∑ k ∈ Finset.range T, α k :=
    Finset.sum_pos (fun k _ => hα k) (Finset.nonempty_range_iff.mpr hT.ne')
  have hjm := (le_div_iff₀ hp).mp hj
  have heq : (∑ k ∈ Finset.range T, α k * ((∫ ω, f (P.X k ω)) - f z)) =
      (∑ k ∈ Finset.range T, α k * (∫ ω, f (P.X k ω))) -
        (∑ k ∈ Finset.range T, α k) * f z := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [integral_sub hbo (integrable_const (f z))]
  simp only [integral_const, probReal_univ, one_smul]
  apply (le_div_iff₀ hp).mpr
  nlinarith

/-- A horizon-tuned constant mirror step gives an explicit inverse-square-root objective bound. -/
theorem smd_constant_step_rate {T : ℕ} (hT : 0 < T) {c μ G : ℝ} (hcstep : 0 < c)
    (P : FilteredSMD (Ω := Ω) C gradψ g (fun _ => c / Real.sqrt T))
    (hψ : IsStrongConvexWithGrad ψ gradψ μ) (hμ : 0 < μ)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (z : E) (hz : z ∈ C) (hobj : ∀ k, Integrable (fun ω => f (P.X k ω)))
    (hB : ∀ k, Integrable (fun ω => bregmanDiv ψ gradψ z (P.X k ω)))
    (hG : ∀ k, (∫ ω, ‖P.D k ω‖ ^ 2) ≤ G ^ 2) :
    (∫ ω, f (weightedIterate (fun _ => c / Real.sqrt T) P.X T ω) - f z) ≤
      (bregmanDiv ψ gradψ z P.initial / c + c * G ^ 2 / (2 * μ)) / Real.sqrt T := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr ht
  have hs2 := Real.sq_sqrt ht.le
  have hr := smd_convex_ergodic_rate P hψ hμ hc hg z hz
    (fun _ => div_pos hcstep hs) hobj hB hG hT
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hr
  convert! hr using 1
  field_simp
  rw [hs2]
  ring

end OptLean4
