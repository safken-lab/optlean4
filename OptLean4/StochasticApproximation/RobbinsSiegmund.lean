module

public import OptLean4.Stochastic.SGDRates
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic

/-! # Almost-supermartingales and predictable localization -/

@[expose] public section
namespace OptLean4
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
variable {Ω : Type*}

/-- The multiplicative normalization for an almost-supermartingale. -/
noncomputable def rsScale (β : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.range n, (1 + β k ω)

/-- The finite predictable sum of a sequence. -/
noncomputable def rsPrefix (u : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, u k ω

/-- Predictable localization suppresses an increment when the next noise budget exceeds `R`. -/
noncomputable def rsLocalized (S Z : ℕ → Ω → ℝ) (R : ℝ) : ℕ → Ω → ℝ
  | 0 => Z 0
  | n + 1 => rsLocalized S Z R n + {ω | S (n + 1) ω ≤ R}.indicator (Z (n + 1) - Z n)

/-- The normalizing product gains one factor at each step. -/
theorem rsScale_succ (β : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rsScale β (n + 1) ω = rsScale β n ω * (1 + β n ω) := by
  simp only [rsScale, Finset.prod_range_succ]

/-- Nonnegative multiplicative errors keep the normalizer at least one. -/
theorem rsScale_one_le {β : ℕ → Ω → ℝ} (hβ : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    1 ≤ rsScale β n ω := by
  induction n with
  | zero => simp [rsScale]
  | succ n ih =>
    rw [rsScale_succ]
    have hn := mul_nonneg (le_trans zero_le_one ih) (hβ n ω)
    nlinarith

/-- The normalizing product is positive. -/
theorem rsScale_pos {β : ℕ → Ω → ℝ} (hβ : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    0 < rsScale β n ω := lt_of_lt_of_le zero_lt_one (rsScale_one_le hβ n ω)

/-- The normalizing product is increasing on each sample path. -/
theorem rsScale_monotone {β : ℕ → Ω → ℝ} (hβ : ∀ n ω, 0 ≤ β n ω) (ω : Ω) :
    Monotone (fun n => rsScale β n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [rsScale_succ]
  have hn := mul_nonneg (rsScale_pos hβ n ω).le (hβ n ω)
  nlinarith

/-- A predictable prefix gains its current summand. -/
theorem rsPrefix_succ (u : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rsPrefix u (n + 1) ω = rsPrefix u n ω + u n ω := by
  simp only [rsPrefix, Finset.sum_range_succ]

/-- Before the increasing noise budget crosses its threshold, localization leaves the process intact. -/
theorem rsLocalized_eq {S Z : ℕ → Ω → ℝ} {R : ℝ}
    (hS : ∀ ω, Monotone (fun n => S n ω)) (n : ℕ) (ω : Ω) :
    S n ω ≤ R → rsLocalized S Z R n ω = Z n ω := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hp := ih ((hS ω (Nat.le_succ n)).trans hn)
    simp only [rsLocalized, Pi.add_apply]
    rw [Set.indicator_of_mem (show ω ∈ {ω | S (n + 1) ω ≤ R} from hn)]
    simp only [Pi.sub_apply, hp]
    ring

/-- Localization gives a deterministic lower bound without integrability of the total noise budget. -/
theorem rsLocalized_lower {S Z : ℕ → Ω → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hS₀ : ∀ ω, S 0 ω = 0) (hS : ∀ ω, Monotone (fun n => S n ω))
    (hZ : ∀ n ω, -S n ω ≤ Z n ω) (n : ℕ) (ω : Ω) :
    -R ≤ rsLocalized S Z R n ω := by
  induction n with
  | zero =>
    have hz := hZ 0 ω
    rw [hS₀ ω] at hz
    change -R ≤ Z 0 ω
    linarith
  | succ n ih =>
    by_cases hn : S (n + 1) ω ≤ R
    · have hp := rsLocalized_eq (Z := Z) hS n ω ((hS ω (Nat.le_succ n)).trans hn)
      simp only [rsLocalized, Pi.add_apply]
      rw [Set.indicator_of_mem (show ω ∈ {ω | S (n + 1) ω ≤ R} from hn)]
      simp only [Pi.sub_apply, hp]
      linarith [hZ (n + 1) ω]
    · simpa only [rsLocalized, Pi.add_apply,
        Set.indicator_of_notMem (show ω ∉ {ω | S (n + 1) ω ≤ R} from hn), add_zero] using ih

section Measurable
variable [MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}

/-- The normalizing product up to `n` is measurable at every time at least `n−1`. -/
theorem rsScale_stronglyMeasurable {β : ℕ → Ω → ℝ} (hβ : StronglyAdapted ℱ β)
    {n m : ℕ} (hn : n ≤ m + 1) : StronglyMeasurable[ℱ m] (rsScale β n) := by
  apply Finset.stronglyMeasurable_fun_prod
  intro k hk
  have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
  exact stronglyMeasurable_const.add ((hβ k).mono (ℱ.mono hkm))

/-- A prefix of adapted summands is predictable at its upper endpoint. -/
theorem rsPrefix_stronglyMeasurable {u : ℕ → Ω → ℝ} (hu : StronglyAdapted ℱ u)
    {n m : ℕ} (hn : n ≤ m + 1) : StronglyMeasurable[ℱ m] (rsPrefix u n) := by
  apply Finset.stronglyMeasurable_fun_sum
  intro k hk
  exact (hu k).mono (ℱ.mono (by have := Finset.mem_range.mp hk; omega))

/-- Integrable summands have integrable finite prefixes. -/
theorem rsPrefix_integrable {u : ℕ → Ω → ℝ} (hu : ∀ n, Integrable (u n) μ) (n : ℕ) :
    Integrable (rsPrefix u n) μ := by
  induction n with
  | zero =>
    have he : rsPrefix u 0 = 0 := by ext ω; simp [rsPrefix]
    rw [he]
    exact integrable_zero Ω ℝ μ
  | succ n ih =>
    have he : rsPrefix u (n + 1) = rsPrefix u n + u n := by
      ext ω
      exact rsPrefix_succ u n ω
    rw [he]
    exact ih.add (hu n)

variable [IsProbabilityMeasure μ]

/-- A real supermartingale with a deterministic lower bound converges almost surely. -/
theorem supermartingale_bounded_below_converges {Z : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z ℱ μ) {R : ℝ} (hR : 0 ≤ R) (hlo : ∀ n ω, -R ≤ Z n ω) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n => Z n ω) atTop (𝓝 c) := by
  have hm (n : ℕ) : (∫ ω, Z n ω ∂μ) ≤ ∫ ω, Z 0 ω ∂μ := by
    simpa using hZ.setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
  have hb (n : ℕ) : eLpNorm ((-Z) n) 1 μ ≤ ENNReal.ofReal ((∫ ω, Z 0 ω ∂μ) + 2 * R) := by
    change eLpNorm (-(Z n)) 1 μ ≤ _
    rw [eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm (hZ.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hZ.integrable n)]
    apply ENNReal.ofReal_le_ofReal
    have hn := integral_mono (hZ.integrable n).norm
      ((hZ.integrable n).add (integrable_const (2 * R))) (fun ω => by
        rw [Real.norm_eq_abs]
        simp only [Pi.add_apply]
        exact abs_le.mpr ⟨by linarith [hlo n ω], by linarith⟩)
    have hn' : (∫ ω, ‖Z n ω‖ ∂μ) ≤ (∫ ω, Z n ω ∂μ) + 2 * R := by
      simpa [integral_add (hZ.integrable n) (integrable_const (2 * R))] using hn
    linarith [hm n]
  have hc := hZ.neg.exists_ae_tendsto_of_bdd
    ((iSup_le hb).trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [hc] with ω hω
  obtain ⟨c, hc⟩ := hω
  refine ⟨-c, ?_⟩
  simpa only [Pi.neg_apply, neg_neg] using hc.neg

/-- Suppressing increments on a predictable event preserves the supermartingale property. -/
theorem rsLocalized_supermartingale {S Z : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z ℱ μ)
    (hS : ∀ n, StronglyMeasurable[ℱ n] (S (n + 1))) (R : ℝ) :
    Supermartingale (rsLocalized S Z R) ℱ μ := by
  have hset (n : ℕ) : MeasurableSet[ℱ n] {ω | S (n + 1) ω ≤ R} :=
    measurableSet_le (hS n).measurable measurable_const
  have hint (n : ℕ) : Integrable ({ω | S (n + 1) ω ≤ R}.indicator (Z (n + 1) - Z n)) μ :=
    ((hZ.integrable (n + 1)).sub (hZ.integrable n)).indicator ((ℱ.le n) _ (hset n))
  have hadp : StronglyAdapted ℱ (rsLocalized S Z R) := by
    intro n
    induction n with
    | zero => exact hZ.stronglyAdapted 0
    | succ n ih =>
      exact (ih.mono (ℱ.mono (Nat.le_succ n))).add
        (((hZ.stronglyAdapted (n + 1)).sub
          ((hZ.stronglyAdapted n).mono (ℱ.mono (Nat.le_succ n)))).indicator
            ((ℱ.mono (Nat.le_succ n)) _ (hset n)))
  have hli : ∀ n, Integrable (rsLocalized S Z R n) μ := by
    intro n
    induction n with
    | zero => exact hZ.integrable 0
    | succ n ih => exact ih.add (hint n)
  apply supermartingale_nat hadp hli
  intro n
  have hc₁ := condExp_add (m := ℱ n) (hli n) (hint n)
  have hc₂ := condExp_indicator ((hZ.integrable (n + 1)).sub (hZ.integrable n)) (hset n)
  have hc₃ := condExp_sub (m := ℱ n) (hZ.integrable (n + 1)) (hZ.integrable n)
  have he₁ := condExp_of_stronglyMeasurable (ℱ.le n) (hadp n) (hli n)
  have he₂ := condExp_of_stronglyMeasurable (ℱ.le n) (hZ.stronglyAdapted n) (hZ.integrable n)
  filter_upwards [hc₁, hc₂, hc₃, hZ.condExp_ae_le (Nat.le_succ n)] with ω h₁ h₂ h₃ hz
  change μ[rsLocalized S Z R n + {ω | S (n + 1) ω ≤ R}.indicator (Z (n + 1) - Z n) | ℱ n] ω ≤ _
  rw [h₁, Pi.add_apply, he₁, h₂]
  by_cases hh : S (n + 1) ω ≤ R
  · rw [Set.indicator_of_mem hh, h₃, Pi.sub_apply, he₂]
    linarith
  · simp only [Set.indicator_of_notMem (show ω ∉ {ω | S (n + 1) ω ≤ R} from hh), add_zero, le_refl]

/-- A predictable increasing, almost-surely bounded lower envelope suffices for supermartingale
convergence. No integrable bound on the envelope is required. -/
theorem supermartingale_predictable_lower_converges {S Z : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z ℱ μ)
    (hSmeas : ∀ n, StronglyMeasurable[ℱ n] (S (n + 1)))
    (hS₀ : ∀ ω, S 0 ω = 0) (hS : ∀ ω, Monotone (fun n => S n ω))
    (hlo : ∀ n ω, -S n ω ≤ Z n ω)
    (hbd : ∀ᵐ ω ∂μ, BddAbove (Set.range (fun n => S n ω))) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n => Z n ω) atTop (𝓝 c) := by
  have hc : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ c : ℝ,
      Tendsto (fun n => rsLocalized S Z (N : ℝ) n ω) atTop (𝓝 c) := by
    rw [ae_all_iff]
    intro N
    exact supermartingale_bounded_below_converges (rsLocalized_supermartingale hZ hSmeas N)
      (Nat.cast_nonneg N) (rsLocalized_lower (Nat.cast_nonneg N) hS₀ hS hlo)
  filter_upwards [hc, hbd] with ω hconv hbound
  obtain ⟨b, hb⟩ := hbound
  obtain ⟨N, hN⟩ := exists_nat_gt b
  have he (n : ℕ) : rsLocalized S Z (N : ℝ) n ω = Z n ω :=
    rsLocalized_eq hS n ω ((hb ⟨n, rfl⟩).trans hN.le)
  obtain ⟨c, hc⟩ := hconv N
  exact ⟨c, by simpa only [he] using hc⟩

/-- The additive almost-supermartingale theorem with a pathwise summable error budget. -/
theorem robbins_siegmund_additive {V ξ ζ : ℕ → Ω → ℝ}
    (hVa : StronglyAdapted ℱ V) (hξa : StronglyAdapted ℱ ξ)
    (hζa : StronglyAdapted ℱ ζ)
    (hVi : ∀ n, Integrable (V n) μ) (hξi : ∀ n, Integrable (ξ n) μ)
    (hζi : ∀ n, Integrable (ζ n) μ)
    (hV : ∀ n ω, 0 ≤ V n ω) (hξ : ∀ n ω, 0 ≤ ξ n ω)
    (hζ : ∀ n ω, 0 ≤ ζ n ω)
    (hstep : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => V n ω + ξ n ω - ζ n ω)
    (hsum : ∀ᵐ ω ∂μ, Summable (fun n => ξ n ω)) :
    (∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n => V n ω) atTop (𝓝 c)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n => ζ n ω)) := by
  let C := rsPrefix (fun n => ζ n - ξ n)
  let S := rsPrefix ξ
  let Z := fun n => V n + C n
  have hCa : ∀ n, StronglyMeasurable[ℱ n] (C (n + 1)) := fun n =>
    rsPrefix_stronglyMeasurable (fun k => (hζa k).sub (hξa k)) (le_refl _)
  have hCi : ∀ n, Integrable (C n) μ :=
    rsPrefix_integrable (fun n => (hζi n).sub (hξi n))
  have hZa : StronglyAdapted ℱ Z := fun n => (hVa n).add
    (rsPrefix_stronglyMeasurable (fun k => (hζa k).sub (hξa k)) (Nat.le_succ n))
  have hZi : ∀ n, Integrable (Z n) μ := fun n => (hVi n).add (hCi n)
  have hZm : Supermartingale Z ℱ μ := by
    apply supermartingale_nat hZa hZi
    intro n
    have he := condExp_add (m := ℱ n) (hVi (n + 1)) (hCi (n + 1))
    have hc := condExp_of_stronglyMeasurable (ℱ.le n) (hCa n) (hCi (n + 1))
    filter_upwards [he, hstep n] with ω he hs
    change μ[V (n + 1) + C (n + 1) | ℱ n] ω ≤ V n ω + C n ω
    rw [he, Pi.add_apply, hc]
    have hcs : C (n + 1) ω = C n ω + (ζ n ω - ξ n ω) :=
      rsPrefix_succ _ n ω
    linarith
  have hSa : ∀ n, StronglyMeasurable[ℱ n] (S (n + 1)) := fun n =>
    rsPrefix_stronglyMeasurable hξa (le_refl _)
  have hS₀ : ∀ ω, S 0 ω = 0 := by intro ω; simp [S, rsPrefix]
  have hSm : ∀ ω, Monotone (fun n => S n ω) := by
    intro ω
    apply monotone_nat_of_le_succ
    intro n
    change rsPrefix ξ n ω ≤ rsPrefix ξ (n + 1) ω
    rw [rsPrefix_succ]
    exact le_add_of_nonneg_right (hξ n ω)
  have hid (n : ℕ) (ω : Ω) : Z n ω + S n ω = V n ω + rsPrefix ζ n ω := by
    simp only [Z, C, S, rsPrefix, Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib]
    ring
  have hlo (n : ℕ) (ω : Ω) : -S n ω ≤ Z n ω := by
    have hp : 0 ≤ rsPrefix ζ n ω := Finset.sum_nonneg (fun k _ => hζ k ω)
    linarith [hid n ω, hV n ω]
  have hbd : ∀ᵐ ω ∂μ, BddAbove (Set.range (fun n => S n ω)) := by
    filter_upwards [hsum] with ω hs
    refine ⟨∑' n, ξ n ω, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hs.sum_le_tsum (Finset.range n) (fun k _ => hξ k ω)
  have hconv := supermartingale_predictable_lower_converges hZm hSa hS₀ hSm hlo hbd
  have hboth : ∀ᵐ ω ∂μ, (∃ c : ℝ, Tendsto (fun n => V n ω) atTop (𝓝 c)) ∧
      Summable (fun n => ζ n ω) := by
    filter_upwards [hconv, hsum] with ω hz hs
    obtain ⟨c, hc⟩ := hz
    have hsconv : Tendsto (fun n => S n ω) atTop (𝓝 (∑' n, ξ n ω)) :=
      hs.hasSum.tendsto_sum_nat
    have htot := hc.add hsconv
    obtain ⟨b, hb⟩ := htot.bddAbove_range
    have hζsum : Summable (fun n => ζ n ω) := by
      apply summable_of_sum_range_le (fun n => hζ n ω) (c := b)
      intro n
      have hn := hb (Set.mem_range_self n)
      have hi := hid n ω
      change rsPrefix ζ n ω ≤ b
      linarith [hV n ω]
    refine ⟨⟨c + (∑' n, ξ n ω) - (∑' n, ζ n ω), ?_⟩, hζsum⟩
    have hl := htot.sub hζsum.hasSum.tendsto_sum_nat
    convert hl using 1
    ext n
    have hi := hid n ω
    change V n ω = Z n ω + S n ω - rsPrefix ζ n ω
    linarith
  exact ⟨hboth.mono (fun _ h => h.1), hboth.mono (fun _ h => h.2)⟩

omit [MeasurableSpace Ω] in
/-- The product normalizer is bounded by the exponential of the cumulative multiplicative error. -/
theorem rsScale_le_exp {β : ℕ → Ω → ℝ} (hβ : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    rsScale β n ω ≤ Real.exp (rsPrefix β n ω) := by
  induction n with
  | zero => simp [rsScale, rsPrefix]
  | succ n ih =>
    rw [rsScale_succ, rsPrefix_succ, Real.exp_add]
    exact mul_le_mul ih (by simpa [add_comm] using Real.add_one_le_exp (β n ω))
      (by linarith [hβ n ω]) (Real.exp_pos _).le

/-- Robbins–Siegmund with almost-sure summability of the random multiplicative and additive
errors. No summability of their expectations is assumed. -/
theorem robbins_siegmund {V β ξ ζ : ℕ → Ω → ℝ}
    (hVa : StronglyAdapted ℱ V) (hβa : StronglyAdapted ℱ β)
    (hξa : StronglyAdapted ℱ ξ) (hζa : StronglyAdapted ℱ ζ)
    (hVi : ∀ n, Integrable (V n) μ) (_hβi : ∀ n, Integrable (β n) μ)
    (hξi : ∀ n, Integrable (ξ n) μ) (hζi : ∀ n, Integrable (ζ n) μ)
    (hV : ∀ n ω, 0 ≤ V n ω) (hβ : ∀ n ω, 0 ≤ β n ω)
    (hξ : ∀ n ω, 0 ≤ ξ n ω) (hζ : ∀ n ω, 0 ≤ ζ n ω)
    (hstep : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ]
      fun ω => (1 + β n ω) * V n ω + ξ n ω - ζ n ω)
    (hβsum : ∀ᵐ ω ∂μ, Summable (fun n => β n ω))
    (hξsum : ∀ᵐ ω ∂μ, Summable (fun n => ξ n ω)) :
    (∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n => V n ω) atTop (𝓝 c)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n => ζ n ω)) := by
  let P := rsScale β
  let D := fun n ω => (P n ω)⁻¹
  let U := fun n => D n * V n
  let A := fun n => D (n + 1) * ξ n
  let B := fun n => D (n + 1) * ζ n
  have hP (n : ℕ) (ω : Ω) : 0 < P n ω := rsScale_pos hβ n ω
  have hD (n : ℕ) (ω : Ω) : 0 ≤ D n ω := (inv_pos.mpr (hP n ω)).le
  have hD₁ (n : ℕ) (ω : Ω) : D n ω ≤ 1 :=
    inv_le_one_of_one_le₀ (rsScale_one_le hβ n ω)
  have hDa {n m : ℕ} (hn : n ≤ m + 1) : StronglyMeasurable[ℱ m] (D n) :=
    (rsScale_stronglyMeasurable hβa hn).measurable.inv.stronglyMeasurable
  have hmul {f : Ω → ℝ} (hf : Integrable f μ) (n : ℕ) : Integrable (D n * f) μ := by
    apply hf.norm.mono' (((hDa (Nat.le_succ n)).mono (ℱ.le n)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    filter_upwards [] with ω
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hD n ω)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hD₁ n ω)
  have hUi (n : ℕ) : Integrable (U n) μ := hmul (hVi n) n
  have hAi (n : ℕ) : Integrable (A n) μ := hmul (hξi n) (n + 1)
  have hBi (n : ℕ) : Integrable (B n) μ := hmul (hζi n) (n + 1)
  have hUa : StronglyAdapted ℱ U := fun n => (hDa (Nat.le_succ n)).mul (hVa n)
  have hAa : StronglyAdapted ℱ A := fun n => (hDa (le_refl _)).mul (hξa n)
  have hBa : StronglyAdapted ℱ B := fun n => (hDa (le_refl _)).mul (hζa n)
  have hUn (n : ℕ) (ω : Ω) : 0 ≤ U n ω := mul_nonneg (hD n ω) (hV n ω)
  have hAn (n : ℕ) (ω : Ω) : 0 ≤ A n ω := mul_nonneg (hD (n + 1) ω) (hξ n ω)
  have hBn (n : ℕ) (ω : Ω) : 0 ≤ B n ω := mul_nonneg (hD (n + 1) ω) (hζ n ω)
  have hUs : ∀ n, μ[U (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => U n ω + A n ω - B n ω := by
    intro n
    have he := condExp_mul_of_stronglyMeasurable_left (hDa (le_refl (n + 1)))
      (hUi (n + 1)) (hVi (n + 1))
    filter_upwards [he, hstep n] with ω he hs
    change μ[D (n + 1) * V (n + 1) | ℱ n] ω ≤ _
    rw [he, Pi.mul_apply]
    have hn := mul_le_mul_of_nonneg_left hs (hD (n + 1) ω)
    have hid : D (n + 1) ω * (1 + β n ω) = D n ω := by
      change (rsScale β (n + 1) ω)⁻¹ * (1 + β n ω) = (rsScale β n ω)⁻¹
      rw [rsScale_succ]
      have hp := ne_of_gt (hP n ω)
      have hb : 1 + β n ω ≠ 0 := ne_of_gt (by linarith [hβ n ω])
      field_simp
    change D (n + 1) ω * μ[V (n + 1) | ℱ n] ω ≤
      D n ω * V n ω + D (n + 1) ω * ξ n ω - D (n + 1) ω * ζ n ω
    nlinarith only [hn, congrArg (fun r : ℝ => r * V n ω) hid]
  have hAs : ∀ᵐ ω ∂μ, Summable (fun n => A n ω) := by
    filter_upwards [hξsum] with ω hs
    exact Summable.of_nonneg_of_le (fun n => hAn n ω)
      (fun n => mul_le_of_le_one_left (hξ n ω) (hD₁ (n + 1) ω)) hs
  obtain ⟨hUc, hBs⟩ := robbins_siegmund_additive hUa hAa hBa hUi hAi hBi hUn hAn hBn hUs hAs
  have hboth : ∀ᵐ ω ∂μ, (∃ c : ℝ, Tendsto (fun n => V n ω) atTop (𝓝 c)) ∧
      Summable (fun n => ζ n ω) := by
    filter_upwards [hUc, hBs, hβsum] with ω hu hb hs
    obtain ⟨c, hc⟩ := hu
    let K := Real.exp (∑' n, β n ω)
    have hbound (n : ℕ) : P n ω ≤ K := (rsScale_le_exp hβ n ω).trans
      (Real.exp_le_exp.mpr (hs.sum_le_tsum (Finset.range n) (fun k _ => hβ k ω)))
    have hpconv := tendsto_atTop_ciSup (rsScale_monotone hβ ω)
      (show BddAbove (Set.range (fun n => P n ω)) from ⟨K, by
        rintro _ ⟨n, rfl⟩; exact hbound n⟩)
    have hcancel (n : ℕ) : P n ω * U n ω = V n ω := by
      change P n ω * ((P n ω)⁻¹ * V n ω) = V n ω
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hP n ω)), one_mul]
    refine ⟨⟨(⨆ n, P n ω) * c, ?_⟩, ?_⟩
    · have hpconv' : Tendsto (fun n => P n ω) atTop (𝓝 (⨆ n, P n ω)) := hpconv
      simpa only [hcancel] using hpconv'.mul hc
    · apply Summable.of_nonneg_of_le (fun n => hζ n ω) _ (hb.mul_left K)
      intro n
      have he : P (n + 1) ω * B n ω = ζ n ω := by
        change P (n + 1) ω * ((P (n + 1) ω)⁻¹ * ζ n ω) = ζ n ω
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hP (n + 1) ω)), one_mul]
      rw [← he]
      exact mul_le_mul_of_nonneg_right (hbound (n + 1)) (hBn n ω)
  exact ⟨hboth.mono (fun _ h => h.1), hboth.mono (fun _ h => h.2)⟩

end Measurable

/-- Deterministic almost-supermartingale convergence, obtained by a one-point probability space. -/
theorem robbins_siegmund_deterministic {v β ξ ζ : ℕ → ℝ}
    (hv : ∀ n, 0 ≤ v n) (hβ : ∀ n, 0 ≤ β n)
    (hξ : ∀ n, 0 ≤ ξ n) (hζ : ∀ n, 0 ≤ ζ n)
    (hstep : ∀ n, v (n + 1) ≤ (1 + β n) * v n + ξ n - ζ n)
    (hβsum : Summable β) (hξsum : Summable ξ) :
    (∃ c : ℝ, Tendsto v atTop (𝓝 c)) ∧ Summable ζ := by
  let μ : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    Filtration.const ℕ inferInstance le_rfl
  have hc := robbins_siegmund (μ := μ) (ℱ := ℱ)
    (V := fun n _ => v n) (β := fun n _ => β n)
    (ξ := fun n _ => ξ n) (ζ := fun n _ => ζ n)
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const)
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const)
    (fun _ => integrable_const _) (fun _ => integrable_const _)
    (fun _ => integrable_const _) (fun _ => integrable_const _)
    (fun n _ => hv n) (fun n _ => hβ n) (fun n _ => hξ n) (fun n _ => hζ n)
    (fun n => by
      rw [condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_const (integrable_const _)]
      exact Filter.Eventually.of_forall (fun _ => hstep n))
    (Filter.Eventually.of_forall (fun _ => hβsum))
    (Filter.Eventually.of_forall (fun _ => hξsum))
  obtain ⟨ω, hω⟩ := (hc.1.and hc.2).exists
  exact hω

/-- A convergent nonnegative sequence with summable weighted values tends to zero when the
nonnegative weights have divergent sum. -/
theorem tendsto_zero_of_weighted_summable {a v : ℕ → ℝ} {c : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hv : ∀ n, 0 ≤ v n) (hdiv : ¬ Summable a)
    (hconv : Tendsto v atTop (𝓝 c)) (hsum : Summable (fun n => a n * v n)) :
    Tendsto v atTop (𝓝 0) := by
  have hc : 0 ≤ c := le_of_tendsto_of_tendsto tendsto_const_nhds hconv
    (Filter.Eventually.of_forall hv)
  have he : c = 0 := by
    by_contra hne
    have hp : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
    have hevent : ∀ᶠ n in atTop, c / 2 < v n :=
      hconv.eventually (eventually_gt_nhds (by linarith : c / 2 < c))
    apply hdiv
    apply (hsum.mul_left (2 / c)).of_norm_bounded_eventually_nat
    filter_upwards [hevent] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (ha n)]
    have hcn : 0 < 2 / c := div_pos (by norm_num) hp
    have hh := mul_le_mul_of_nonneg_left hn.le (ha n)
    have hh' := mul_le_mul_of_nonneg_left hh hcn.le
    have hid : (2 / c) * (a n * (c / 2)) = a n := by field_simp
    nlinarith only [hh', hid]
  simpa only [he] using hconv

end OptLean4
