module

public import OptLean4.Stochastic.Trajectory
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # High-probability martingale concentration (Hoeffding & Azuma–Hoeffding)

This module proves the classical Azuma–Hoeffding concentration inequality for
bounded martingale difference sequences on a filtered probability space:

1. Elementary hyperbolic bound `(exp t + exp (-t)) / 2 ≤ exp (t² / 2)` (`cosh_le_exp_half_sq`).
2. Conditional Hoeffding MGF bound `E[exp (s * D_k) | F_k] ≤ exp (s² * c_k² / 2)` for
   `|D_k| ≤ c_k` a.e. and `E[D_k | F_k] = 0` a.e. (`conditional_hoeffding_mgf`).
3. Cumulative MGF induction (`azuma_hoeffding_mgf`) and one-sided / two-sided
   exponential tail bounds (`azuma_hoeffding`, `azuma_hoeffding_two_sided`).
-/

@[expose] public section

namespace OptLean4

open MeasureTheory ProbabilityTheory Set

section ScalarHoeffding

/-- Elementary hyperbolic inequality: `(exp t + exp (-t)) / 2 ≤ exp (t² / 2)` for all `t : ℝ`. -/
theorem cosh_le_exp_half_sq (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have hnonneg (u : ℝ) (hu : 0 ≤ u) :
      (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
    let ψ : ℝ → ℝ := fun x => x - (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))
    have hden_pos (x : ℝ) : 0 < Real.exp x + Real.exp (-x) := by positivity
    have hψ_deriv (x : ℝ) :
        HasDerivAt ψ (1 - 4 / (Real.exp x + Real.exp (-x)) ^ 2) x := by
      have h1 : HasDerivAt (fun y => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
      have h2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hnum : HasDerivAt (fun y => Real.exp y - Real.exp (-y)) (Real.exp x + Real.exp (-x)) x := by
        convert h1.sub h2 using 1
        ring
      have hden : HasDerivAt (fun y => Real.exp y + Real.exp (-y)) (Real.exp x - Real.exp (-x)) x := by
        convert h1.add h2 using 1
      have hdiv := hnum.div hden (hden_pos x).ne'
      have hsub := (hasDerivAt_id x).sub hdiv
      have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      have halg : 1 - ((Real.exp x + Real.exp (-x)) * (Real.exp x + Real.exp (-x)) -
          (Real.exp x - Real.exp (-x)) * (Real.exp x - Real.exp (-x))) /
          (Real.exp x + Real.exp (-x)) ^ 2 =
          1 - 4 / (Real.exp x + Real.exp (-x)) ^ 2 := by
        have h4 : (Real.exp x + Real.exp (-x)) * (Real.exp x + Real.exp (-x)) -
            (Real.exp x - Real.exp (-x)) * (Real.exp x - Real.exp (-x)) = 4 := by
          nlinarith [hprod]
        rw [h4]
      rw [halg] at hsub
      exact hsub
    have hψ_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ψ x := by
      have hmono : MonotoneOn ψ (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr fun y => (hψ_deriv y).continuousAt).continuousOn
        · exact fun y _ => (hψ_deriv y).differentiableAt.differentiableWithinAt
        · intro y _
          rw [(hψ_deriv y).deriv]
          have hprod : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
          have hge4 : 4 ≤ (Real.exp y + Real.exp (-y)) ^ 2 := by
            nlinarith [sq_nonneg (Real.exp y - Real.exp (-y)), hprod]
          have hdiv1 : 4 / (Real.exp y + Real.exp (-y)) ^ 2 ≤ 1 :=
            (div_le_one (sq_pos_of_pos (hden_pos y))).mpr hge4
          linarith
      have h0 : ψ 0 = 0 := by simp [ψ]
      simpa [h0] using hmono Set.self_mem_Ici hx hx
    let φ : ℝ → ℝ := fun x => x ^ 2 / 2 - Real.log ((Real.exp x + Real.exp (-x)) / 2)
    have hφ_deriv (x : ℝ) : HasDerivAt φ (ψ x) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using (hasDerivAt_pow 2 x).div_const 2
      have ha := Real.hasDerivAt_exp x
      have hb : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have harg : HasDerivAt (fun y => (Real.exp y + Real.exp (-y)) / 2)
          ((Real.exp x - Real.exp (-x)) / 2) x := by
        simpa [sub_eq_add_neg] using (ha.add hb).div_const 2
      have h2 := harg.log (div_pos (hden_pos x) (by norm_num)).ne'
      have hsub := h1.sub h2
      have halg : x - ((Real.exp x - Real.exp (-x)) / 2) / ((Real.exp x + Real.exp (-x)) / 2) = ψ x := by
        dsimp [ψ]; field_simp
      rw [halg] at hsub
      exact hsub
    have hφ_nonneg : 0 ≤ φ u := by
      have hmono : MonotoneOn φ (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr fun y => (hφ_deriv y).continuousAt).continuousOn
        · exact fun y _ => (hφ_deriv y).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [(hφ_deriv y).deriv]
          exact hψ_nonneg y (interior_subset hy)
      have h0 : φ 0 = 0 := by simp [φ]
      simpa [h0] using hmono Set.self_mem_Ici hu hu
    have hlog : Real.log ((Real.exp u + Real.exp (-u)) / 2) ≤ u ^ 2 / 2 := by
      dsimp [φ] at hφ_nonneg; linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (div_pos (hden_pos u) (by norm_num))] at hexp
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have h := hnonneg (-t) (neg_nonneg.mpr ht)
    simpa [add_comm, neg_sq] using h

/-- Pointwise convexity inequality for `exp (s * x)` on `[-c, c]`. -/
theorem exp_mul_le_of_abs_le {s c x : ℝ} (hc : 0 < c) (hx : |x| ≤ c) :
    Real.exp (s * x) ≤
      (Real.exp (s * c) + Real.exp (-(s * c))) / 2 +
        (x / c) * ((Real.exp (s * c) - Real.exp (-(s * c))) / 2) := by
  have hx1 : -c ≤ x := (abs_le.mp hx).1
  have hx2 : x ≤ c := (abs_le.mp hx).2
  let a : ℝ := (c - x) / (2 * c)
  let b : ℝ := (c + x) / (2 * c)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have hcomb : a * (-(s * c)) + b * (s * c) = s * x := by
    dsimp [a, b]; field_simp; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (-(s * c))) (Set.mem_univ (s * c)) ha hb hab
  simp only [smul_eq_mul, hcomb] at hconv
  have hrhs : a * Real.exp (-(s * c)) + b * Real.exp (s * c) =
      (Real.exp (s * c) + Real.exp (-(s * c))) / 2 +
        (x / c) * ((Real.exp (s * c) - Real.exp (-(s * c))) / 2) := by
    dsimp [a, b]; field_simp; ring
  linarith

end ScalarHoeffding

section AzumaHoeffding

variable {Ω : Type*} [MS : MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- Conditional Hoeffding MGF bound: if `|D| ≤ c` a.e. and `E[D | m] = 0` a.e., then
`E[exp (s * D) | m] ≤ exp (s² * c² / 2)` a.e. -/
theorem conditional_hoeffding_mgf {m : MeasurableSpace Ω}
    (hm : m ≤ MS.toMeasurableSpace)
    {D : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hD : Integrable D) (hbound : ∀ᵐ ω, |D ω| ≤ c)
    (hmean : volume[D | m] =ᵐ[volume] 0) (s : ℝ) :
    volume[fun ω => Real.exp (s * D ω) | m] ≤ᵐ[volume] fun _ => Real.exp (s ^ 2 * c ^ 2 / 2) := by
  have hexp_int : Integrable (fun ω => Real.exp (s * D ω)) := by
    apply (integrable_const (Real.exp (|s| * c))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hD.aestronglyMeasurable.const_mul s))
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 : s * D ω ≤ |s * D ω| := le_abs_self _
    rw [abs_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hω (abs_nonneg s))
  rcases eq_or_lt_of_le hc with rfl | hcp
  · have hD0 : D =ᵐ[volume] 0 := by
      filter_upwards [hbound] with ω hω
      exact abs_nonpos_iff.mp hω
    have heq : (fun ω => Real.exp (s * D ω)) =ᵐ[volume] fun _ => (1 : ℝ) := by
      filter_upwards [hD0] with ω hω
      simp [hω]
    have hce := condExp_congr_ae (m := m) (μ := volume) heq
    have hconst : volume[fun _ : Ω => (1 : ℝ) | m] = fun _ => (1 : ℝ) := condExp_const hm (1 : ℝ)
    filter_upwards [hce] with ω hω
    rw [hω, hconst]
    simp
  · let A : ℝ := (Real.exp (s * c) + Real.exp (-(s * c))) / 2
    let B : ℝ := (Real.exp (s * c) - Real.exp (-(s * c))) / (2 * c)
    have hpw : (fun ω => Real.exp (s * D ω)) ≤ᵐ[volume] fun ω => A + B * D ω := by
      filter_upwards [hbound] with ω hω
      have h1 := exp_mul_le_of_abs_le (s := s) hcp hω
      have h2 : D ω / c * ((Real.exp (s * c) - Real.exp (-(s * c))) / 2) = B * D ω := by
        dsimp [B]; ring
      dsimp only [A]
      linarith
    have hmono := condExp_mono (m := m) hexp_int
      ((integrable_const A).add (hD.const_mul B)) hpw
    have hadd := condExp_add (m := m) (integrable_const A) (hD.const_mul B)
    have hsmul : volume[fun ω => B * D ω | m] =ᵐ[volume] fun ω => B * volume[D | m] ω :=
      condExp_smul (m := m) (μ := volume) B D
    have hconstA : volume[fun _ : Ω => A | m] = fun _ => A := condExp_const hm A
    have hcosh : A ≤ Real.exp (s ^ 2 * c ^ 2 / 2) := by
      dsimp [A]
      have h1 := cosh_le_exp_half_sq (s * c)
      simpa only [mul_pow] using h1
    filter_upwards [hmono, hadd, hsmul, hmean] with ω h1 h2 h3 h4
    have hB0 : B * volume[D | m] ω = 0 := by simp [h4]
    have hle : volume[fun ω => Real.exp (s * D ω) | m] ω ≤ A := by
      calc
        volume[fun ω => Real.exp (s * D ω) | m] ω
            ≤ volume[fun ω => A + B * D ω | m] ω := h1
        _ = volume[fun _ : Ω => A | m] ω + volume[fun ω => B * D ω | m] ω := h2
        _ = A + B * volume[D | m] ω := by rw [hconstA, h3]
        _ = A := by rw [hB0, add_zero]
    exact hle.trans hcosh

/-- Azuma–Hoeffding MGF bound for a bounded martingale difference sequence `D` adapted
to `F (k + 1)` with `E[D_k | F_k] = 0` a.e. and `|D_k| ≤ c_k` a.e. -/
theorem azuma_hoeffding_mgf (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (D : ℕ → Ω → ℝ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hadapt : ∀ k, AEStronglyMeasurable[F (k + 1)] (D k) volume)
    (hD : ∀ k, Integrable (D k))
    (hbound : ∀ k, ∀ᵐ ω, |D k ω| ≤ c k)
    (hmean : ∀ k, volume[D k | F k] =ᵐ[volume] 0)
    (s : ℝ) (T : ℕ) :
    (∫ ω, Real.exp (s * ∑ k ∈ Finset.range T, D k ω)) ≤
      Real.exp (s ^ 2 / 2 * ∑ k ∈ Finset.range T, (c k) ^ 2) := by
  have hsum_bound (N : ℕ) : ∀ᵐ ω, |∑ k ∈ Finset.range N, D k ω| ≤ ∑ k ∈ Finset.range N, c k := by
    induction N with
    | zero => simp
    | succ N ih =>
      filter_upwards [ih, hbound N] with ω h1 h2
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsum_adapt (N : ℕ) :
      AEStronglyMeasurable[F N] (fun ω => ∑ k ∈ Finset.range N, D k ω) volume := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact aestronglyMeasurable_const
    | succ N ih =>
      have h1 : AEStronglyMeasurable[F (N + 1)] (fun ω => ∑ k ∈ Finset.range N, D k ω) volume :=
        ih.mono (F.mono (Nat.le_succ N))
      simp_rw [Finset.sum_range_succ]
      exact h1.add (hadapt N)
  have hexp_sum_int (N : ℕ) :
      Integrable (fun ω => Real.exp (s * ∑ k ∈ Finset.range N, D k ω)) := by
    apply (integrable_const (Real.exp (|s| * ∑ k ∈ Finset.range N, c k))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((hsum_adapt N).mono (F.le N) |>.const_mul s))
    filter_upwards [hsum_bound N] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 : s * ∑ k ∈ Finset.range N, D k ω ≤ |s * ∑ k ∈ Finset.range N, D k ω| := le_abs_self _
    rw [abs_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hω (abs_nonneg s))
  induction T with
  | zero => simp
  | succ N ih =>
    have hfactor (ω : Ω) :
        Real.exp (s * ∑ k ∈ Finset.range (N + 1), D k ω) =
          Real.exp (s * ∑ k ∈ Finset.range N, D k ω) * Real.exp (s * D N ω) := by
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    have hS_adapt : AEStronglyMeasurable[F N]
        (fun ω => Real.exp (s * ∑ k ∈ Finset.range N, D k ω)) volume :=
      Real.continuous_exp.comp_aestronglyMeasurable ((hsum_adapt N).const_mul s)
    have hDN_exp_int : Integrable (fun ω => Real.exp (s * D N ω)) := by
      apply (integrable_const (Real.exp (|s| * c N))).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable ((hD N).aestronglyMeasurable.const_mul s))
      filter_upwards [hbound N] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have h1 : s * D N ω ≤ |s * D N ω| := le_abs_self _
      rw [abs_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hω (abs_nonneg s))
    have hprod_int : Integrable (fun ω =>
        Real.exp (s * ∑ k ∈ Finset.range N, D k ω) * Real.exp (s * D N ω)) := by
      simpa only [← hfactor] using hexp_sum_int (N + 1)
    have hpull := condExp_mul_of_aestronglyMeasurable_left hS_adapt hprod_int hDN_exp_int
    have hhoef := conditional_hoeffding_mgf (F.le N) (hc N) (hD N) (hbound N) (hmean N) s
    have hce_le :
        volume[fun ω => Real.exp (s * ∑ k ∈ Finset.range N, D k ω) * Real.exp (s * D N ω) | F N]
          ≤ᵐ[volume]
        fun ω => Real.exp (s * ∑ k ∈ Finset.range N, D k ω) * Real.exp (s ^ 2 * (c N) ^ 2 / 2) := by
      filter_upwards [hpull, hhoef] with ω h1 h2
      change volume[(fun ω => Real.exp (s * ∑ k ∈ Finset.range N, D k ω)) *
        (fun ω => Real.exp (s * D N ω)) | F N] ω ≤ _
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have hint_le :
        (∫ ω, Real.exp (s * ∑ k ∈ Finset.range (N + 1), D k ω)) ≤
          (∫ ω, Real.exp (s * ∑ k ∈ Finset.range N, D k ω)) * Real.exp (s ^ 2 * (c N) ^ 2 / 2) := by
      simp_rw [hfactor]
      rw [← integral_condExp (F.le N)]
      have hi := integral_mono_ae integrable_condExp
        ((hexp_sum_int N).mul_const (Real.exp (s ^ 2 * (c N) ^ 2 / 2))) hce_le
      rwa [integral_mul_const] at hi
    calc
      (∫ ω, Real.exp (s * ∑ k ∈ Finset.range (N + 1), D k ω))
          ≤ (∫ ω, Real.exp (s * ∑ k ∈ Finset.range N, D k ω)) *
              Real.exp (s ^ 2 * (c N) ^ 2 / 2) := hint_le
      _ ≤ Real.exp (s ^ 2 / 2 * ∑ k ∈ Finset.range N, (c k) ^ 2) *
            Real.exp (s ^ 2 * (c N) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 / 2 * ∑ k ∈ Finset.range (N + 1), (c k) ^ 2) := by
          rw [← Real.exp_add, Finset.sum_range_succ]
          congr 1; ring

/-- Azuma–Hoeffding one-sided tail inequality:
for a bounded martingale difference sequence `|D_k| ≤ c_k` a.e. with `E[D_k | F_k] = 0` a.e.,
`P(∑_{k < T} D_k ≥ ε) ≤ exp (-ε² / (2 ∑_{k < T} c_k²))`. -/
theorem azuma_hoeffding (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (D : ℕ → Ω → ℝ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hadapt : ∀ k, AEStronglyMeasurable[F (k + 1)] (D k) volume)
    (hD : ∀ k, Integrable (D k))
    (hbound : ∀ k, ∀ᵐ ω, |D k ω| ≤ c k)
    (hmean : ∀ k, volume[D k | F k] =ᵐ[volume] 0)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) (hV : 0 < ∑ k ∈ Finset.range T, (c k) ^ 2) :
    (volume : Measure Ω).real {ω | ε ≤ ∑ k ∈ Finset.range T, D k ω} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range T, (c k) ^ 2)) := by
  let V : ℝ := ∑ k ∈ Finset.range T, (c k) ^ 2
  let s : ℝ := ε / V
  have hs : 0 < s := div_pos hε hV
  have hmgf := azuma_hoeffding_mgf F D c hc hadapt hD hbound hmean s T
  have hsum_bound : ∀ N, ∀ᵐ ω, |∑ k ∈ Finset.range N, D k ω| ≤ ∑ k ∈ Finset.range N, c k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      filter_upwards [ih, hbound N] with ω h1 h2
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsum_int : Integrable (fun ω => ∑ k ∈ Finset.range T, D k ω) :=
    integrable_finsetSum (Finset.range T) (fun k _ => hD k)
  have hexp_int : Integrable (fun ω => Real.exp (s * ∑ k ∈ Finset.range T, D k ω)) := by
    apply (integrable_const (Real.exp (|s| * ∑ k ∈ Finset.range T, c k))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hsum_int.aestronglyMeasurable.const_mul s))
    filter_upwards [hsum_bound T] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 : s * ∑ k ∈ Finset.range T, D k ω ≤ |s * ∑ k ∈ Finset.range T, D k ω| := le_abs_self _
    rw [abs_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hω (abs_nonneg s))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := volume)
    (f := fun ω => Real.exp (s * ∑ k ∈ Finset.range T, D k ω))
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hexp_int (Real.exp (s * ε))
  have hsub : {ω | ε ≤ ∑ k ∈ Finset.range T, D k ω} ⊆
      {ω | Real.exp (s * ε) ≤ Real.exp (s * ∑ k ∈ Finset.range T, D k ω)} := by
    intro ω hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hs.le)
  have hmeas_le : (volume : Measure Ω).real {ω | ε ≤ ∑ k ∈ Finset.range T, D k ω} ≤
      (volume : Measure Ω).real
        {ω | Real.exp (s * ε) ≤ Real.exp (s * ∑ k ∈ Finset.range T, D k ω)} :=
    measureReal_mono hsub
  have h1 : Real.exp (s * ε) * (volume : Measure Ω).real {ω | ε ≤ ∑ k ∈ Finset.range T, D k ω} ≤
      Real.exp (s ^ 2 / 2 * V) :=
    (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans (hmarkov.trans hmgf)
  have h2 := (le_div_iff₀' (Real.exp_pos (s * ε))).mpr h1
  rw [← Real.exp_sub] at h2
  have hexp_eq : s ^ 2 / 2 * V - s * ε = -ε ^ 2 / (2 * V) := by
    dsimp [s]
    field_simp
    ring
  rw [hexp_eq] at h2
  exact h2

/-- Azuma–Hoeffding two-sided tail inequality:
`P(|∑_{k < T} D_k| ≥ ε) ≤ 2 * exp (-ε² / (2 ∑_{k < T} c_k²))`. -/
theorem azuma_hoeffding_two_sided (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (D : ℕ → Ω → ℝ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hadapt : ∀ k, AEStronglyMeasurable[F (k + 1)] (D k) volume)
    (hD : ∀ k, Integrable (D k))
    (hbound : ∀ k, ∀ᵐ ω, |D k ω| ≤ c k)
    (hmean : ∀ k, volume[D k | F k] =ᵐ[volume] 0)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) (hV : 0 < ∑ k ∈ Finset.range T, (c k) ^ 2) :
    (volume : Measure Ω).real {ω | ε ≤ |∑ k ∈ Finset.range T, D k ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range T, (c k) ^ 2)) := by
  have hpos := azuma_hoeffding F D c hc hadapt hD hbound hmean T hε hV
  have hneg_mean (k : ℕ) : volume[fun ω => -D k ω | F k] =ᵐ[volume] 0 := by
    have h1 := condExp_neg (m := F k) (D k) (μ := volume)
    filter_upwards [h1, hmean k] with ω hω hm
    change volume[-(D k) | F k] ω = 0
    rw [hω, Pi.neg_apply, hm, Pi.zero_apply, neg_zero]
  have hneg := azuma_hoeffding F (fun k ω => -D k ω) c hc
    (fun k => (hadapt k).neg) (fun k => (hD k).neg)
    (fun k => by filter_upwards [hbound k] with ω hω; simpa [abs_neg] using hω)
    hneg_mean T hε hV
  have hunion : {ω | ε ≤ |∑ k ∈ Finset.range T, D k ω|} ⊆
      {ω | ε ≤ ∑ k ∈ Finset.range T, D k ω} ∪
        {ω | ε ≤ ∑ k ∈ Finset.range T, -D k ω} := by
    intro ω hω
    change ε ≤ |∑ k ∈ Finset.range T, D k ω| at hω
    simp only [Set.mem_union, Finset.sum_neg_distrib]
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by change ε ≤ -(∑ k ∈ Finset.range T, D k ω); linarith)
  have hm := (measureReal_mono (μ := volume) hunion).trans (measureReal_union_le (μ := volume) _ _)
  linarith

end AzumaHoeffding

end OptLean4
