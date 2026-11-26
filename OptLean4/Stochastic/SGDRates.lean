module

public import OptLean4.Stochastic.Trajectory
public import OptLean4.Tools.Recurrences
public import OptLean4.Tools.ConvexSmooth
public import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-! # Expected convergence rates for filtered SGD trajectories -/

@[expose] public section
namespace OptLean4
open MeasureTheory

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
variable {f : E → ℝ} {g : E → E} {L σ f_star : ℝ} {α : ℕ → ℝ}

/-- Admissible steps convert conditional expected descent into a stationarity estimate. -/
theorem FilteredSGD.stationarity_step (P : FilteredSGD (Ω := Ω) g α σ)
    (h : HasLipschitzGradient f g L) (hL : 0 < L)
    (hobj : ∀ k, Integrable (fun ω => f (P.X k ω)))
    (hα : ∀ k, 0 ≤ α k) (hsmall : ∀ k, α k ≤ 1 / L) (k : ℕ) :
    α k * (∫ ω, ‖g (P.X k ω)‖ ^ 2) ≤
      2 * ((∫ ω, f (P.X k ω)) - (∫ ω, f (P.X (k + 1) ω))) +
        L * σ ^ 2 * (α k) ^ 2 := by
  have hd := iterated_expectation_descent h P hobj k
  have hn : 0 ≤ ∫ ω, ‖g (P.X k ω)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hs : L * α k ≤ 1 := by
    have hh := (le_div_iff₀ hL).mp (hsmall k)
    nlinarith
  have hc : α k / 2 ≤ α k * (1 - L * α k / 2) := by
    nlinarith [mul_nonneg (hα k) (sub_nonneg.mpr hs)]
  have hm := mul_le_mul_of_nonneg_right hc hn
  nlinarith

/-- Telescoping stationarity bound for varying steps and actual random iterates. -/
theorem sgd_nonconvex_smooth_sum (P : FilteredSGD (Ω := Ω) g α σ)
    (h : HasLipschitzGradient f g L) (hL : 0 < L)
    (hobj : ∀ k, Integrable (fun ω => f (P.X k ω)))
    (hα : ∀ k, 0 ≤ α k) (hsmall : ∀ k, α k ≤ 1 / L)
    (hlower : ∀ x, f_star ≤ f x) (T : ℕ) :
    (∑ k ∈ Finset.range T, α k * (∫ ω, ‖g (P.X k ω)‖ ^ 2)) ≤
      2 * (f P.initial - f_star) + L * σ ^ 2 * ∑ k ∈ Finset.range T, (α k) ^ 2 := by
  have ht : ∀ n, (∑ k ∈ Finset.range n, α k * (∫ ω, ‖g (P.X k ω)‖ ^ 2)) ≤
      2 * ((∫ ω, f (P.X 0 ω)) - (∫ ω, f (P.X n ω))) +
        L * σ ^ 2 * ∑ k ∈ Finset.range n, (α k) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hs := P.stationarity_step h hL hobj hα hsmall n
      linarith
  have hb := integral_mono (integrable_const f_star) (hobj T) (fun ω => hlower (P.X T ω))
  have hs := ht T
  simp only [P.initial_eq, integral_const, probReal_univ, one_smul] at hs hb
  linarith

/-- The weighted mean squared gradient is bounded by the initial gap and accumulated noise. -/
theorem sgd_nonconvex_smooth_rate (P : FilteredSGD (Ω := Ω) g α σ)
    (h : HasLipschitzGradient f g L) (hL : 0 < L)
    (hobj : ∀ k, Integrable (fun ω => f (P.X k ω)))
    (hα : ∀ k, 0 < α k) (hsmall : ∀ k, α k ≤ 1 / L)
    (hlower : ∀ x, f_star ≤ f x) {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T, α k * (∫ ω, ‖g (P.X k ω)‖ ^ 2)) /
        (∑ k ∈ Finset.range T, α k) ≤
      (2 * (f P.initial - f_star) + L * σ ^ 2 * ∑ k ∈ Finset.range T, (α k) ^ 2) /
        (∑ k ∈ Finset.range T, α k) := by
  have hp : 0 < ∑ k ∈ Finset.range T, α k :=
    Finset.sum_pos (fun k _ => hα k) (Finset.nonempty_range_iff.mpr hT.ne')
  exact div_le_div_of_nonneg_right
    (sgd_nonconvex_smooth_sum P h hL hobj (fun k => (hα k).le) hsmall hlower T) hp.le

/-- At least one expected squared gradient satisfies the same weighted bound. -/
theorem sgd_nonconvex_min_rate (P : FilteredSGD (Ω := Ω) g α σ)
    (h : HasLipschitzGradient f g L) (hL : 0 < L)
    (hobj : ∀ k, Integrable (fun ω => f (P.X k ω)))
    (hα : ∀ k, 0 < α k) (hsmall : ∀ k, α k ≤ 1 / L)
    (hlower : ∀ x, f_star ≤ f x) {T : ℕ} (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun k => ∫ ω, ‖g (P.X k ω)‖ ^ 2) ≤
      (2 * (f P.initial - f_star) + L * σ ^ 2 * ∑ k ∈ Finset.range T, (α k) ^ 2) /
        (∑ k ∈ Finset.range T, α k) :=
  telescoping_weighted_avg hT hα
    (sgd_nonconvex_smooth_sum P h hL hobj (fun k => (hα k).le) hsmall hlower T)

/-- A smooth objective is integrable along any square-integrable random vector. -/
theorem smooth_objective_integrable (h : HasLipschitzGradient f g L)
    (Y : Ω → E) (hY : Integrable Y) (hsq : Integrable (fun ω => ‖Y ω‖ ^ 2)) :
    Integrable (fun ω => f (Y ω)) := by
  have ha : Integrable (fun ω => f 0 + inner ℝ (g 0) (Y ω)) :=
    (integrable_const _).add (hY.const_inner (g 0))
  have hb : Integrable (fun ω => (L / 2) * ‖Y ω‖ ^ 2) := hsq.const_mul _
  apply (ha.abs.add hb).mono' (h.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable)
  filter_upwards [] with ω
  have hu := descent_lemma h 0 (Y ω)
  have hl := descent_lemma h.neg 0 (Y ω)
  simp only [sub_zero, inner_neg_left] at hu hl
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (f 0 + inner ℝ (g 0) (Y ω))]
  · linarith [le_abs_self (f 0 + inner ℝ (g 0) (Y ω))]

/-- The moment fields of a filtered trajectory suffice for objective integrability. -/
theorem FilteredSGD.objective_integrable (P : FilteredSGD (Ω := Ω) g α σ)
    (h : HasLipschitzGradient f g L) (k : ℕ) : Integrable (fun ω => f (P.X k ω)) :=
  smooth_objective_integrable h (P.X k) (P.iterate_integrable k) (P.iterate_square_integrable k)

/-- PL converts the derived stationarity estimate into an expected-gap recurrence. -/
theorem FilteredSGD.pl_recurrence (P : FilteredSGD (Ω := Ω) g α σ)
    (h : HasLipschitzGradient f g L) (hL : 0 < L) {μ : ℝ}
    (hpl : SatisfiesPL f g f_star μ)
    (hα : ∀ k, 0 ≤ α k) (hsmall : ∀ k, α k ≤ 1 / L) (k : ℕ) :
    (∫ ω, f (P.X (k + 1) ω)) - f_star ≤
      (1 - μ * α k) * ((∫ ω, f (P.X k ω)) - f_star) +
        (L * σ ^ 2 / 2) * (α k) ^ 2 := by
  have ho := P.objective_integrable h
  have hs := P.stationarity_step h hL ho hα hsmall k
  have hi := integral_mono (((ho k).sub (integrable_const f_star)).const_mul μ)
    ((P.gradient_square_integrable k).const_mul (1 / 2)) (fun ω => hpl.2 (P.X k ω))
  simp only [Pi.sub_apply] at hi
  rw [integral_const_mul, integral_const_mul,
    integral_sub (ho k) (integrable_const f_star)] at hi
  simp only [integral_const, probReal_univ, one_smul] at hi
  have hm := mul_le_mul_of_nonneg_left hi (hα k)
  nlinarith

/-- Inverse-time steps yield an explicit inverse-time expected PL objective gap. -/
theorem sgd_pl_diminishing_rate {μ β γ : ℝ}
    (P : FilteredSGD (Ω := Ω) g (fun k => β / (k + γ)) σ)
    (h : HasLipschitzGradient f g L) (hL : 0 < L)
    (hpl : SatisfiesPL f g f_star μ) (hlower : ∀ x, f_star ≤ f x)
    (hβ : 0 < β) (hγ : 0 < γ) (hμβ : 1 < μ * β)
    (hsmallμ : β / γ ≤ 1 / μ) (hsmallL : β / γ ≤ 1 / L) (k : ℕ) :
    (∫ ω, f (P.X k ω) - f_star) ≤
      diminishingRateConstant (f P.initial - f_star) μ β γ (L * σ ^ 2 / 2) / (k + γ) := by
  have ho := P.objective_integrable h
  have hα : ∀ j : ℕ, 0 ≤ β / (j + γ) := fun j => by positivity
  have hs : ∀ j : ℕ, β / (j + γ) ≤ 1 / L := fun j =>
    (div_le_div_of_nonneg_left hβ.le hγ (le_add_of_nonneg_left (Nat.cast_nonneg j))).trans hsmallL
  have hn : ∀ j, 0 ≤ (∫ ω, f (P.X j ω)) - f_star := by
    intro j
    have hi := integral_mono (integrable_const f_star) (ho j) (fun ω => hlower (P.X j ω))
    simp only [integral_const, probReal_univ, one_smul] at hi
    linarith
  have hr := diminishing_step_rate hpl.1 hβ hμβ hγ hsmallμ
    (by positivity : 0 ≤ L * σ ^ 2 / 2) hn (P.pl_recurrence h hL hpl hα hs) k
  rw [integral_sub (ho k) (integrable_const f_star)]
  simp only [P.initial_eq, integral_const, probReal_univ, one_smul] at hr ⊢
  exact hr

/-- The horizon-tuned constant step gives an explicit stationarity bound of order `T⁻¹/²`. -/
theorem sgd_nonconvex_constant_rate {T : ℕ} (hT : 0 < T) {c : ℝ} (hc : 0 < c)
    (P : FilteredSGD (Ω := Ω) g (fun _ => min (1 / L) (c / Real.sqrt T)) σ)
    (h : HasLipschitzGradient f g L) (hL : 0 < L) (hlower : ∀ x, f_star ≤ f x) :
    (∑ k ∈ Finset.range T, ∫ ω, ‖g (P.X k ω)‖ ^ 2) / T ≤
      2 * (f P.initial - f_star) * L / T +
        (2 * (f P.initial - f_star) / c + L * c * σ ^ 2) / Real.sqrt T := by
  let a := min (1 / L) (c / Real.sqrt T)
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr ht
  have hs2 := Real.sq_sqrt ht.le
  have ha : 0 < a := lt_min (one_div_pos.mpr hL) (div_pos hc hs)
  have hgap : 0 ≤ f P.initial - f_star := sub_nonneg.mpr (hlower _)
  have hi : 1 / a ≤ L + Real.sqrt T / c := by
    dsimp [a]
    rcases le_total (1 / L) (c / Real.sqrt T) with hh | hh
    · rw [min_eq_left hh, one_div_div, div_one]
      exact le_add_of_nonneg_right (div_nonneg hs.le hc.le)
    · rw [min_eq_right hh, one_div_div]
      exact le_add_of_nonneg_left hL.le
  have hnoise := mul_le_mul_of_nonneg_left (min_le_right (1 / L) (c / Real.sqrt T))
    (mul_nonneg hL.le (sq_nonneg σ))
  have hinit := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 2 * (f P.initial - f_star) / T by positivity)
  have hsum := sgd_nonconvex_smooth_sum P h hL (P.objective_integrable h)
    (fun _ => ha.le) (fun _ => min_le_left _ _) hlower T
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  change a * (∑ k ∈ Finset.range T, ∫ ω, ‖g (P.X k ω)‖ ^ 2) ≤
    2 * (f P.initial - f_star) + L * σ ^ 2 * ((T : ℝ) * a ^ 2) at hsum
  have hb : (∑ k ∈ Finset.range T, ∫ ω, ‖g (P.X k ω)‖ ^ 2) / T ≤
      2 * (f P.initial - f_star) / T * (1 / a) + L * σ ^ 2 * a := by
    apply (div_le_iff₀ ht).mpr
    apply (le_of_mul_le_mul_left (a := a) ?_ ha)
    calc
      _ ≤ _ := hsum
      _ = _ := by field_simp
  have heq : 2 * (f P.initial - f_star) / T * (L + Real.sqrt T / c) +
      L * σ ^ 2 * (c / Real.sqrt T) =
      2 * (f P.initial - f_star) * L / T +
        (2 * (f P.initial - f_star) / c + L * c * σ ^ 2) / Real.sqrt T := by
    field_simp
    nlinarith [hs2]
  exact hb.trans (heq ▸ add_le_add hinit hnoise)

omit [CompleteSpace E] [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Square-integrable vector observables have integrable scalar pairings. -/
theorem integrable_pairing_of_square_moments (U V : Ω → E)
    (hU : AEStronglyMeasurable U) (hV : AEStronglyMeasurable V)
    (hUs : Integrable (fun ω => ‖U ω‖ ^ 2)) (hVs : Integrable (fun ω => ‖V ω‖ ^ 2)) :
    Integrable (fun ω => inner ℝ (U ω) (V ω)) := by
  apply ((hUs.add hVs).div_const 2).mono' (hU.inner hV)
  filter_upwards [] with ω
  have hn := norm_inner_le_norm (𝕜 := ℝ) (U ω) (V ω)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖U ω‖ - ‖V ω‖)]

/-- Pairing an adapted observable with an unbiased direction preserves its expectation. -/
theorem FilteredSGD.expected_pairing (P : FilteredSGD (Ω := Ω) g α σ) (k : ℕ)
    (U : Ω → E) (hU : AEStronglyMeasurable[P.filtration k] U volume)
    (hi : Integrable (fun ω => inner ℝ (U ω) (P.D k ω))) :
    Integrable (fun ω => inner ℝ (U ω) (g (P.X k ω))) ∧
    (∫ ω, inner ℝ (U ω) (P.D k ω)) = ∫ ω, inner ℝ (U ω) (g (P.X k ω)) := by
  have hp := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hU hi
    (P.direction_integrable k)
  have heq : volume[fun ω => inner ℝ (U ω) (P.D k ω) | P.filtration k]
      =ᵐ[volume] fun ω => inner ℝ (U ω) (g (P.X k ω)) := by
    filter_upwards [hp, P.unbiased k] with ω hω hu
    convert! hω using 1
    simp [hu]
    rfl
  refine ⟨integrable_condExp.congr heq, ?_⟩
  rw [← integral_condExp (P.filtration.le k)]
  exact integral_congr_ae heq

omit [CompleteSpace E] in
/-- Squared distance to any deterministic reference has a finite expectation. -/
theorem FilteredSGD.distance_integrable (P : FilteredSGD (Ω := Ω) g α σ) (z : E) (k : ℕ) :
    Integrable (fun ω => ‖P.X k ω - z‖ ^ 2) := by
  simp_rw [norm_sub_sq_real]
  exact ((P.iterate_square_integrable k).sub
    (((P.iterate_integrable k).inner_const z).const_mul 2)).add (integrable_const _)

/-- Convexity and conditional unbiasedness give the expected squared-distance progress bound. -/
theorem FilteredSGD.convex_distance_step (P : FilteredSGD (Ω := Ω) g α σ)
    (h : HasLipschitzGradient f g L) (hconv : ConvexOn ℝ Set.univ f)
    (z : E) {M : ℝ} (hM : ∀ k, (∫ ω, ‖P.D k ω‖ ^ 2) ≤ M ^ 2)
    (hα : ∀ k, 0 ≤ α k) (k : ℕ) :
    2 * α k * ((∫ ω, f (P.X k ω)) - f z) ≤
      (∫ ω, ‖P.X k ω - z‖ ^ 2) - (∫ ω, ‖P.X (k + 1) ω - z‖ ^ 2) +
        (α k) ^ 2 * M ^ 2 := by
  have hu := (P.iterate_integrable k).sub (integrable_const z)
  have hi := integrable_pairing_of_square_moments (fun ω => P.X k ω - z) (P.D k)
    hu.aestronglyMeasurable (P.direction_integrable k).aestronglyMeasurable
    (P.distance_integrable z k) (P.direction_square_integrable k)
  have hp := P.expected_pairing k (fun ω => P.X k ω - z)
    ((P.iterate_adapted k).sub aestronglyMeasurable_const) hi
  have ho := P.objective_integrable h
  have hc := integral_mono ((ho k).sub (integrable_const (f z))) hp.1 (fun ω => by
    have hh := convex_gradient_support hconv h.2.1 (P.X k ω) z
    simp only [inner_sub_right] at hh
    simp only [Pi.sub_apply, inner_sub_left]
    rw [real_inner_comm (g (P.X k ω)) (P.X k ω), real_inner_comm (g (P.X k ω)) z]
    linarith)
  simp only [Pi.sub_apply] at hc
  rw [integral_sub (ho k) (integrable_const (f z))] at hc
  simp only [integral_const, probReal_univ, one_smul] at hc
  have hd : (∫ ω, ‖P.X (k + 1) ω - z‖ ^ 2) =
      (∫ ω, ‖P.X k ω - z‖ ^ 2) - (2 * α k) * (∫ ω, inner ℝ (P.X k ω - z) (P.D k ω)) +
        (α k) ^ 2 * (∫ ω, ‖P.D k ω‖ ^ 2) := by
    calc
      _ = ∫ ω, ‖P.X k ω - z‖ ^ 2 - (2 * α k) * inner ℝ (P.X k ω - z) (P.D k ω) +
          (α k) ^ 2 * ‖P.D k ω‖ ^ 2 := integral_congr_ae (Filter.Eventually.of_forall fun ω => by
            rw [P.step, step_distance_sq])
      _ = _ := by
        have ht : Integrable (fun ω => (2 * α k) * inner ℝ (P.X k ω - z) (P.D k ω)) :=
          hi.const_mul _
        have ha : Integrable (fun ω => ‖P.X k ω - z‖ ^ 2 -
            (2 * α k) * inner ℝ (P.X k ω - z) (P.D k ω)) := (P.distance_integrable z k).sub ht
        have hb : Integrable (fun ω => (α k) ^ 2 * ‖P.D k ω‖ ^ 2) :=
          (P.direction_square_integrable k).const_mul _
        rw [integral_add ha hb, integral_sub (P.distance_integrable z k) ht,
          integral_const_mul, integral_const_mul]
  rw [hp.2] at hd
  have hm := mul_le_mul_of_nonneg_left (hM k) (sq_nonneg (α k))
  have hcm := mul_le_mul_of_nonneg_left hc (hα k)
  nlinarith

/-- The step-size-weighted average of a finite trajectory. -/
noncomputable def weightedIterate (α : ℕ → ℝ) (X : ℕ → Ω → E) (T : ℕ) (ω : Ω) : E :=
  (∑ k ∈ Finset.range T, α k)⁻¹ • ∑ k ∈ Finset.range T, α k • X k ω

omit [CompleteSpace E] [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Jensen's inequality controls the objective at the weighted average on every sample path. -/
theorem weightedIterate_jensen (hconv : ConvexOn ℝ Set.univ f)
    (X : ℕ → Ω → E) (hα : ∀ k, 0 < α k) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    f (weightedIterate α X T ω) ≤
      (∑ k ∈ Finset.range T, α k * f (X k ω)) / (∑ k ∈ Finset.range T, α k) := by
  have hp : 0 < ∑ k ∈ Finset.range T, α k :=
    Finset.sum_pos (fun k _ => hα k) (Finset.nonempty_range_iff.mpr hT.ne')
  have hj := hconv.map_centerMass_le (p := fun k => X k ω)
    (fun k (_ : k ∈ Finset.range T) => (hα k).le) hp (fun _ _ => Set.mem_univ _)
  simpa only [weightedIterate, Finset.centerMass, Function.comp_apply, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using hj

omit [CompleteSpace E] in
/-- Weighted averages retain the trajectory's second-moment integrability. -/
theorem FilteredSGD.weightedIterate_memLp (P : FilteredSGD (Ω := Ω) g α σ) (T : ℕ) :
    MemLp (weightedIterate α P.X T) 2 volume := by
  have hx : ∀ k, MemLp (P.X k) 2 volume := fun k =>
    (memLp_two_iff_integrable_sq_norm (P.iterate_integrable k).aestronglyMeasurable).mpr
      (P.iterate_square_integrable k)
  exact (memLp_finsetSum (Finset.range T) (fun k _ => (hx k).const_smul (α k))).const_smul _

/-- Convex SGD controls the expected objective at the weighted average, for any comparator. -/
theorem sgd_convex_ergodic_rate (P : FilteredSGD (Ω := Ω) g α σ)
    (h : HasLipschitzGradient f g L) (hconv : ConvexOn ℝ Set.univ f)
    (z : E) {M : ℝ} (hM : ∀ k, (∫ ω, ‖P.D k ω‖ ^ 2) ≤ M ^ 2)
    (hα : ∀ k, 0 < α k) {T : ℕ} (hT : 0 < T) :
    (∫ ω, f (weightedIterate α P.X T ω) - f z) ≤
      (‖P.initial - z‖ ^ 2 + M ^ 2 * ∑ k ∈ Finset.range T, (α k) ^ 2) /
        (2 * ∑ k ∈ Finset.range T, α k) := by
  have ho := P.objective_integrable h
  have ht : ∀ n, 2 * (∑ k ∈ Finset.range n, α k * ((∫ ω, f (P.X k ω)) - f z)) ≤
      (∫ ω, ‖P.X 0 ω - z‖ ^ 2) - (∫ ω, ‖P.X n ω - z‖ ^ 2) +
        M ^ 2 * ∑ k ∈ Finset.range n, (α k) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hs := P.convex_distance_step h hconv z hM (fun k => (hα k).le) n
      nlinarith
  have htel := ht T
  simp only [P.initial_eq, integral_const, probReal_univ, one_smul] at htel
  have hn : 0 ≤ ∫ ω, ‖P.X T ω - z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hbar := P.weightedIterate_memLp T
  have hbo := smooth_objective_integrable h (weightedIterate α P.X T)
    (hbar.integrable (by norm_num))
    ((memLp_two_iff_integrable_sq_norm hbar.aestronglyMeasurable).mp hbar)
  have hsum : Integrable (fun ω => ∑ k ∈ Finset.range T, α k * f (P.X k ω)) :=
    integrable_finsetSum (Finset.range T) (fun k _ => (ho k).const_mul (α k))
  have hj := integral_mono hbo (hsum.div_const _)
    (weightedIterate_jensen hconv P.X hα hT)
  rw [integral_div, integral_finsetSum (Finset.range T)
    (fun k _ => (ho k).const_mul (α k))] at hj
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
  apply (le_div_iff₀ (mul_pos (by norm_num) hp)).mpr
  nlinarith

end OptLean4
