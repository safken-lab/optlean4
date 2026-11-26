module

public import OptLean4.FiniteSum.Basic
public import OptLean4.Adaptive.Momentum
public import OptLean4.StochasticApproximation.RobbinsSiegmund
public import OptLean4.Stochastic.SGDRates
import Mathlib.Tactic

/-! # Doubly stochastic mixing and decentralized consensus

Network states carry the product ℓ² norm, not the supremum norm on function spaces.
The average update is exact even when local directions are evaluated at different nodes.
Contraction is a separate spectral assumption; double stochasticity alone does not imply it.
-/

@[expose] public section
namespace OptLean4
open Filter
open scoped Topology

/-- A finite network of vectors, equipped with the product ℓ² geometry. -/
abbrev NetworkState (m : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin m => E)

/-- Nonnegative mixing weights with unit row and column sums. -/
structure DoublyStochastic {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : Prop where
  /-- Every mixing weight is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ W i j
  /-- Each node takes a convex combination of its neighbors. -/
  rows : ∀ i, ∑ j, W i j = 1
  /-- Mixing preserves the sum over nodes. -/
  columns : ∀ j, ∑ i, W i j = 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- Uniform average of the node states. -/
noncomputable def networkMean (X : NetworkState m E) : E := finiteMean (fun i => X i)

/-- Broadcast a vector to all nodes. -/
def networkBroadcast (m : ℕ) (x : E) : NetworkState m E := WithLp.toLp 2 (fun _ => x)

/-- The centered network state measures disagreement. -/
noncomputable def networkCenter (X : NetworkState m E) : NetworkState m E :=
  X - networkBroadcast m (networkMean X)

/-- Matrix mixing of all node vectors. -/
noncomputable def networkMix (W : Matrix (Fin m) (Fin m) ℝ) (X : NetworkState m E) :
    NetworkState m E := WithLp.toLp 2 (fun i => ∑ j, W i j • X j)

/-- A decentralized gradient/gossip step with local directions `G`. -/
noncomputable def decentralizedStep (W : Matrix (Fin m) (Fin m) ℝ) (a : ℝ)
    (X G : NetworkState m E) : NetworkState m E := networkMix W X - a • G

/-- Averaging commutes with subtraction. -/
theorem networkMean_sub (X Y : NetworkState m E) :
    networkMean (X - Y) = networkMean X - networkMean Y := finiteMean_sub _ _

/-- Averaging commutes with scalar multiplication. -/
theorem networkMean_smul (a : ℝ) (X : NetworkState m E) :
    networkMean (a • X) = a • networkMean X := by
  simp only [networkMean, finiteMean, PiLp.smul_apply, ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- The average of a broadcast vector is that vector on a nonempty network. -/
theorem networkMean_broadcast (hm : 0 < m) (x : E) :
    networkMean (networkBroadcast m x) = x := finiteMean_const hm x

omit [InnerProductSpace ℝ E] in
/-- Broadcasting commutes with subtraction. -/
theorem networkBroadcast_sub (x y : E) :
    networkBroadcast m (x - y) = networkBroadcast m x - networkBroadcast m y := by
  apply PiLp.ext
  intro i
  rfl

/-- Broadcasting commutes with scalar multiplication. -/
theorem networkBroadcast_smul (a : ℝ) (x : E) :
    networkBroadcast m (a • x) = a • networkBroadcast m x := by
  apply PiLp.ext
  intro i
  rfl

/-- Centering commutes with subtraction. -/
theorem networkCenter_sub (X Y : NetworkState m E) :
    networkCenter (X - Y) = networkCenter X - networkCenter Y := by
  simp only [networkCenter, networkMean_sub, networkBroadcast_sub]
  abel

/-- Centering commutes with scalar multiplication. -/
theorem networkCenter_smul (a : ℝ) (X : NetworkState m E) :
    networkCenter (a • X) = a • networkCenter X := by
  simp only [networkCenter, networkMean_smul, networkBroadcast_smul, smul_sub]

/-- Column stochasticity preserves the network average under mixing. -/
theorem networkMean_mix {W : Matrix (Fin m) (Fin m) ℝ} (hW : DoublyStochastic W)
    (X : NetworkState m E) : networkMean (networkMix W X) = networkMean X := by
  simp only [networkMean, finiteMean, networkMix, PiLp.toLp_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hW.columns, one_smul]

/-- Row stochasticity fixes every consensus state. -/
theorem networkMix_broadcast {W : Matrix (Fin m) (Fin m) ℝ} (hW : DoublyStochastic W)
    (x : E) : networkMix W (networkBroadcast m x) = networkBroadcast m x := by
  apply PiLp.ext
  intro i
  simp only [networkMix, networkBroadcast, PiLp.toLp_apply, ← Finset.sum_smul, hW.rows, one_smul]

/-- The exact central-like average update for arbitrary local directions. -/
theorem consensus_average_preserved {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : DoublyStochastic W) (a : ℝ) (X G : NetworkState m E) :
    networkMean (decentralizedStep W a X G) = networkMean X - (a / m) • ∑ i, G i := by
  rw [decentralizedStep, networkMean_sub, networkMean_mix hW, networkMean_smul]
  simp only [networkMean, finiteMean, smul_smul, div_eq_mul_inv]

/-- Spectral contraction on the disagreement subspace in the product ℓ² norm. -/
structure HasConsensusContraction (W : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) : Prop where
  /-- Nonnegative contraction factor. -/
  nonneg : 0 ≤ ρ
  /-- Strict contraction on disagreements. -/
  lt_one : ρ < 1
  /-- Mixing contracts the centered state. -/
  contract : ∀ X : NetworkState m E,
    ‖networkMix W X - networkBroadcast m (networkMean X)‖ ≤ ρ * ‖networkCenter X‖

/-- The disagreement update separates the mixed state and centered local directions. -/
theorem networkCenter_step {W : Matrix (Fin m) (Fin m) ℝ} (hW : DoublyStochastic W)
    (a : ℝ) (X G : NetworkState m E) :
    networkCenter (decentralizedStep W a X G) =
      (networkMix W X - networkBroadcast m (networkMean X)) - a • networkCenter G := by
  rw [decentralizedStep, networkCenter_sub, networkCenter_smul]
  simp only [networkCenter, networkMean_mix hW]

/-- Local gradient disagreement is the forcing term in the consensus recurrence. -/
theorem consensus_error_step {W : Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (a : ℝ) (X G : NetworkState m E) :
    ‖networkCenter (decentralizedStep W a X G)‖ ≤
      ρ * ‖networkCenter X‖ + |a| * ‖networkCenter G‖ := by
  rw [networkCenter_step hW]
  exact (norm_sub_le _ _).trans (add_le_add (H.contract X) (by rw [norm_smul, Real.norm_eq_abs]))

/-- A constant step and uniformly bounded direction disagreement give a geometric transient
and an explicit consensus error floor. -/
theorem decentralized_consensus_bound {W : Matrix (Fin m) (Fin m) ℝ} {ρ a B : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (X G : ℕ → NetworkState m E)
    (hstep : ∀ n, X (n + 1) = decentralizedStep W a (X n) (G n))
    (hG : ∀ n, ‖networkCenter (G n)‖ ≤ B) (n : ℕ) :
    ‖networkCenter (X n)‖ ≤ ρ ^ n * ‖networkCenter (X 0)‖ + a * B / (1 - ρ) := by
  have hp : 0 < 1 - ρ := sub_pos.mpr H.lt_one
  apply affine_recurrence_noise_bound (u := fun k => ‖networkCenter (X k)‖)
    H.nonneg (div_nonneg (mul_nonneg ha hB) hp.le) _ n
  intro k
  rw [hstep k]
  have hs := consensus_error_step hW H a (X k) (G k)
  rw [abs_of_nonneg ha] at hs
  have hg := mul_le_mul_of_nonneg_left (hG k) ha
  have he : (1 - ρ) * (a * B / (1 - ρ)) = a * B := by field_simp
  rw [he]
  linarith

/-- Young's inequality converts the linear consensus recursion to a square-summable forcing
recursion with the same contraction factor. -/
theorem consensus_square_step {e e' b ρ : ℝ} (he : 0 ≤ e) (he' : 0 ≤ e')
    (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hs : e' ≤ ρ * e + b) :
    e' ^ 2 ≤ ρ * e ^ 2 + b ^ 2 / (1 - ρ) := by
  have hp : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hsq := (sq_le_sq₀ he' (add_nonneg (mul_nonneg hρ he) hb)).mpr hs
  have hm := mul_le_mul_of_nonneg_left hsq hp.le
  have hn := mul_nonneg hρ (sq_nonneg ((1 - ρ) * e - b))
  have ht : (e' ^ 2 - ρ * e ^ 2) * (1 - ρ) ≤ b ^ 2 := by nlinarith
  have hh := (le_div_iff₀ hp).mpr ht
  linarith

/-- Square-summable steps imply vanishing consensus error for bounded local disagreement. -/
theorem decentralized_consensus_convergence {W : Matrix (Fin m) (Fin m) ℝ} {ρ B : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (hB : 0 ≤ B) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hsq : Summable (fun n => (a n) ^ 2)) (X G : ℕ → NetworkState m E)
    (hstep : ∀ n, X (n + 1) = decentralizedStep W (a n) (X n) (G n))
    (hG : ∀ n, ‖networkCenter (G n)‖ ≤ B) :
    Summable (fun n => ‖networkCenter (X n)‖ ^ 2) ∧
      Tendsto (fun n => ‖networkCenter (X n)‖) atTop (𝓝 0) := by
  have hp : 0 < 1 - ρ := sub_pos.mpr H.lt_one
  have hs (n : ℕ) : ‖networkCenter (X (n + 1))‖ ^ 2 ≤
      ρ * ‖networkCenter (X n)‖ ^ 2 + (B ^ 2 / (1 - ρ)) * (a n) ^ 2 := by
    have hl := consensus_error_step hW H (a n) (X n) (G n)
    rw [← hstep n, abs_of_nonneg (ha n)] at hl
    have hg := mul_le_mul_of_nonneg_left (hG n) (ha n)
    have hb : ‖networkCenter (X (n + 1))‖ ≤ ρ * ‖networkCenter (X n)‖ + a n * B := by linarith
    have hh := consensus_square_step (norm_nonneg _) (norm_nonneg _) (mul_nonneg (ha n) hB)
      H.nonneg H.lt_one hb
    convert hh using 1; ring
  have hr := robbins_siegmund_deterministic
    (v := fun n => ‖networkCenter (X n)‖ ^ 2) (β := fun _ => 0)
    (ξ := fun n => (B ^ 2 / (1 - ρ)) * (a n) ^ 2)
    (ζ := fun n => (1 - ρ) * ‖networkCenter (X n)‖ ^ 2)
    (fun _ => sq_nonneg _) (fun _ => le_rfl) (fun _ => by positivity)
    (fun _ => mul_nonneg hp.le (sq_nonneg _))
    (fun n => by have := hs n; nlinarith) summable_zero (hsq.mul_left _)
  have ht : Summable (fun n => ‖networkCenter (X n)‖ ^ 2) :=
    (summable_mul_left_iff (ne_of_gt hp)).mp hr.2
  refine ⟨ht, ?_⟩
  have hz := (Real.continuous_sqrt.tendsto 0).comp ht.tendsto_atTop_zero
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hz

/-- Pure gossip converges geometrically to the broadcast initial average. -/
theorem gossip_convergence {W : Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (X : ℕ → NetworkState m E) (hstep : ∀ n, X (n + 1) = networkMix W (X n)) :
    (∀ n, networkMean (X n) = networkMean (X 0)) ∧
      (∀ n, ‖networkCenter (X n)‖ ≤ ρ ^ n * ‖networkCenter (X 0)‖) ∧
      Tendsto X atTop (𝓝 (networkBroadcast m (networkMean (X 0)))) := by
  have hav (n : ℕ) : networkMean (X n) = networkMean (X 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hstep n, networkMean_mix hW, ih]
  have hs (n : ℕ) : ‖networkCenter (X (n + 1))‖ ≤ ρ * ‖networkCenter (X n)‖ := by
    rw [hstep n]
    simpa only [networkCenter, networkMean_mix hW] using H.contract (X n)
  have hb (n : ℕ) : ‖networkCenter (X n)‖ ≤ ρ ^ n * ‖networkCenter (X 0)‖ := by
    have hh := affine_recurrence_bound (u := fun k => ‖networkCenter (X k)‖)
      (C := 0) H.nonneg (fun k => by simpa using hs k) n
    simpa using hh
  refine ⟨hav, hb, ?_⟩
  have hz : Tendsto (fun n => ‖networkCenter (X n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hb (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one H.nonneg H.lt_one).mul_const
        ‖networkCenter (X 0)‖)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [networkCenter, hav] using hz

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
/-- Uniform averaging is a concrete doubly stochastic matrix on every nonempty network. -/
theorem uniform_doubly_stochastic (hm : 0 < m) :
    DoublyStochastic (fun _ _ : Fin m => (m : ℝ)⁻¹) := by
  have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg m), ?_, ?_⟩ <;>
    intro i <;> simp [nsmul_eq_mul, hn]

/-- Uniform mixing produces exact consensus in one step. -/
theorem uniform_networkMix (X : NetworkState m E) :
    networkMix (fun _ _ : Fin m => (m : ℝ)⁻¹) X = networkBroadcast m (networkMean X) := by
  apply PiLp.ext
  intro i
  simp only [networkMix, networkBroadcast, networkMean, finiteMean, PiLp.toLp_apply,
    Finset.smul_sum]

/-- Uniform mixing witnesses the spectral contraction assumption with factor zero. -/
theorem uniform_consensus_contraction :
    HasConsensusContraction (E := E) (fun _ _ : Fin m => (m : ℝ)⁻¹) 0 := by
  refine ⟨le_rfl, by norm_num, ?_⟩
  intro X
  simp only [uniform_networkMix, sub_self, norm_zero, zero_mul, le_refl]

section Random
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Random local directions satisfy the integrated squared-consensus recursion whenever their
centered second moments are finite. Independence and unbiasedness are not needed for this bound. -/
theorem decentralized_expected_square_step {W : Matrix (Fin m) (Fin m) ℝ} {ρ a : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (X G Y : Ω → NetworkState m E)
    (hstep : ∀ ω, Y ω = decentralizedStep W a (X ω) (G ω))
    (hX : Integrable (fun ω => ‖networkCenter (X ω)‖ ^ 2) μ)
    (hG : Integrable (fun ω => ‖networkCenter (G ω)‖ ^ 2) μ)
    (hY : Integrable (fun ω => ‖networkCenter (Y ω)‖ ^ 2) μ) :
    (∫ ω, ‖networkCenter (Y ω)‖ ^ 2 ∂μ) ≤
      ρ * (∫ ω, ‖networkCenter (X ω)‖ ^ 2 ∂μ) +
      (a ^ 2 / (1 - ρ)) * (∫ ω, ‖networkCenter (G ω)‖ ^ 2 ∂μ) := by
  have hp : 0 < 1 - ρ := sub_pos.mpr H.lt_one
  have hi := integral_mono hY ((hX.const_mul ρ).add (hG.const_mul (a ^ 2 / (1 - ρ))))
    (fun ω => by
      have hs := consensus_error_step hW H a (X ω) (G ω)
      rw [← hstep ω] at hs
      have hh := consensus_square_step (norm_nonneg _) (norm_nonneg _)
        (mul_nonneg (abs_nonneg a) (norm_nonneg _)) H.nonneg H.lt_one hs
      simp only [Pi.add_apply]
      convert hh using 1
      rw [mul_pow, sq_abs]
      ring)
  simp only [Pi.add_apply] at hi
  rw [integral_add (hX.const_mul ρ) (hG.const_mul (a ^ 2 / (1 - ρ))),
    integral_const_mul, integral_const_mul] at hi
  exact hi

/-- Square-summable steps and bounded expected direction disagreement give mean-square
consensus. This conclusion concerns disagreement, not optimality of the network average. -/
theorem decentralized_mean_square_consensus {W : Matrix (Fin m) (Fin m) ℝ} {ρ B : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (a : ℕ → ℝ) (hsq : Summable (fun n => (a n) ^ 2))
    (X G : ℕ → Ω → NetworkState m E)
    (hstep : ∀ n ω, X (n + 1) ω = decentralizedStep W (a n) (X n ω) (G n ω))
    (hX : ∀ n, Integrable (fun ω => ‖networkCenter (X n ω)‖ ^ 2) μ)
    (hG : ∀ n, Integrable (fun ω => ‖networkCenter (G n ω)‖ ^ 2) μ)
    (hB : ∀ n, (∫ ω, ‖networkCenter (G n ω)‖ ^ 2 ∂μ) ≤ B ^ 2) :
    Summable (fun n => ∫ ω, ‖networkCenter (X n ω)‖ ^ 2 ∂μ) ∧
      Tendsto (fun n => ∫ ω, ‖networkCenter (X n ω)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let v := fun n => ∫ ω, ‖networkCenter (X n ω)‖ ^ 2 ∂μ
  have hv (n : ℕ) : 0 ≤ v n := integral_nonneg (fun _ => sq_nonneg _)
  have hp : 0 < 1 - ρ := sub_pos.mpr H.lt_one
  have hr := robbins_siegmund_deterministic (v := v) (β := fun _ => 0)
    (ξ := fun n => (B ^ 2 / (1 - ρ)) * (a n) ^ 2) (ζ := fun n => (1 - ρ) * v n)
    hv (fun _ => le_rfl) (fun _ => by positivity) (fun n => mul_nonneg hp.le (hv n))
    (fun n => by
      have hh := decentralized_expected_square_step hW H (X n) (G n) (X (n + 1))
        (hstep n) (hX n) (hG n) (hX (n + 1))
      have hb := mul_le_mul_of_nonneg_left (hB n)
        (div_nonneg (sq_nonneg (a n)) hp.le)
      change v (n + 1) ≤ (1 + 0) * v n + _ - _
      change v (n + 1) ≤ ρ * v n + _ at hh
      have he : (a n) ^ 2 / (1 - ρ) * B ^ 2 = B ^ 2 / (1 - ρ) * (a n) ^ 2 := by ring
      rw [he] at hb
      nlinarith) summable_zero (hsq.mul_left _)
  have ht : Summable v := (summable_mul_left_iff (ne_of_gt hp)).mp hr.2
  exact ⟨ht, ht.tendsto_atTop_zero⟩

end Random

/-- Lipschitz local gradients quantify the bias caused by evaluating them at different nodes. -/
theorem network_gradient_bias (hm : 0 < m) {L : ℝ} (hL : 0 ≤ L)
    (g : Fin m → E → E)
    (hg : ∀ i x y, ‖g i x - g i y‖ ≤ L * ‖x - y‖) (X : NetworkState m E) :
    ‖finiteMean (fun i => g i (X i)) - finiteMean (fun i => g i (networkMean X))‖ ≤
      L * ‖networkCenter X‖ := by
  rw [← finiteMean_sub]
  apply (norm_finiteMean_le _).trans
  have hh := finiteMean_mono (fun i =>
    (hg i (X i) (networkMean X)).trans (mul_le_mul_of_nonneg_left
      (show ‖X i - networkMean X‖ ≤ ‖networkCenter X‖ from
        PiLp.norm_apply_le (networkCenter X) i) hL))
  exact hh.trans_eq (finiteMean_const hm _)

/-- A finite-horizon bound on accumulated squared disagreement from the actual network updates. -/
theorem decentralized_consensus_square_sum {W : Matrix (Fin m) (Fin m) ℝ} {ρ a B : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (X G : ℕ → NetworkState m E)
    (hstep : ∀ n, X (n + 1) = decentralizedStep W a (X n) (G n))
    (hG : ∀ n, ‖networkCenter (G n)‖ ≤ B) (T : ℕ) :
    (∑ n ∈ Finset.range T, ‖networkCenter (X n)‖ ^ 2) ≤
      (‖networkCenter (X 0)‖ ^ 2 + T * ((a * B) ^ 2 / (1 - ρ))) / (1 - ρ) := by
  have hp : 0 < 1 - ρ := sub_pos.mpr H.lt_one
  have hs (n : ℕ) : ‖networkCenter (X (n + 1))‖ ^ 2 ≤
      ρ * ‖networkCenter (X n)‖ ^ 2 + (a * B) ^ 2 / (1 - ρ) := by
    have hh := consensus_error_step hW H a (X n) (G n)
    rw [← hstep n, abs_of_nonneg ha] at hh
    have hg := mul_le_mul_of_nonneg_left (hG n) ha
    exact consensus_square_step (norm_nonneg _) (norm_nonneg _) (mul_nonneg ha hB)
      H.nonneg H.lt_one (by linarith)
  have ht (N : ℕ) : (1 - ρ) * (∑ n ∈ Finset.range N, ‖networkCenter (X n)‖ ^ 2) ≤
      ‖networkCenter (X 0)‖ ^ 2 - ‖networkCenter (X N)‖ ^ 2 +
        N * ((a * B) ^ 2 / (1 - ρ)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [hs N]
  apply (le_div_iff₀ hp).mpr
  nlinarith [ht T, sq_nonneg ‖networkCenter (X T)‖]

section Objective
variable [CompleteSpace E]

/-- A smooth gradient step with an arbitrary direction error has an explicit descent penalty. -/
theorem perturbed_gradient_descent_step {f : E → ℝ} {g : E → E} {L a : ℝ}
    (h : HasLipschitzGradient f g L) (hL : 0 < L) (ha : 0 ≤ a)
    (hsmall : a ≤ 1 / (4 * L)) (x v : E) :
    f (x - a • v) ≤ f x - (a / 4) * ‖g x‖ ^ 2 + a * ‖v - g x‖ ^ 2 := by
  have hs := direction_step_upper_bound h x v a
  have hinner : ‖g x‖ ^ 2 / 2 - ‖v - g x‖ ^ 2 / 2 ≤ inner ℝ (g x) v := by
    have hi := norm_inner_le_norm (𝕜 := ℝ) (g x) (v - g x)
    rw [Real.norm_eq_abs] at hi
    have hl := (abs_le.mp hi).1
    simp only [inner_sub_right, real_inner_self_eq_norm_sq] at hl
    nlinarith [sq_nonneg (‖g x‖ - ‖v - g x‖)]
  have hv : ‖v‖ ≤ ‖g x‖ + ‖v - g x‖ := by
    calc
      ‖v‖ = ‖g x + (v - g x)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hv₂ := (sq_le_sq₀ (norm_nonneg v) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hv
  have hb : ‖v‖ ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * ‖v - g x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖g x‖ - ‖v - g x‖)]
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ L * a ^ 2 / 2 by positivity)
  have hi := mul_le_mul_of_nonneg_left hinner ha
  have haL : L * a ≤ 1 / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * L by positivity)).mp hsmall
    nlinarith
  have h₁ := mul_nonneg ha (mul_nonneg (sub_nonneg.mpr haL) (sq_nonneg ‖g x‖))
  have h₂ := mul_nonneg ha (mul_nonneg (sub_nonneg.mpr haL) (sq_nonneg ‖v - g x‖))
  nlinarith [mul_nonneg ha (sq_nonneg ‖v - g x‖)]

/-- Objective stationarity along the network average, retaining the actual averaged-direction
error. Local evaluation bias is not silently treated as unbiased noise at the average. -/
theorem decentralized_stationarity_bound {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : DoublyStochastic W) {f : E → ℝ} {g : E → E} {L a fstar : ℝ}
    (h : HasLipschitzGradient f g L) (hL : 0 < L) (ha : 0 ≤ a)
    (hsmall : a ≤ 1 / (4 * L)) (hlower : ∀ x, fstar ≤ f x)
    (X G : ℕ → NetworkState m E)
    (hstep : ∀ n, X (n + 1) = decentralizedStep W a (X n) (G n)) (T : ℕ) :
    (a / 4) * (∑ n ∈ Finset.range T, ‖g (networkMean (X n))‖ ^ 2) ≤
      f (networkMean (X 0)) - fstar +
      a * (∑ n ∈ Finset.range T, ‖networkMean (G n) - g (networkMean (X n))‖ ^ 2) := by
  have ht (N : ℕ) : (a / 4) * (∑ n ∈ Finset.range N, ‖g (networkMean (X n))‖ ^ 2) ≤
      f (networkMean (X 0)) - f (networkMean (X N)) +
      a * (∑ n ∈ Finset.range N, ‖networkMean (G n) - g (networkMean (X n))‖ ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have he : networkMean (X (N + 1)) = networkMean (X N) - a • networkMean (G N) := by
        rw [hstep N, decentralizedStep, networkMean_sub, networkMean_mix hW, networkMean_smul]
      have hd := perturbed_gradient_descent_step h hL ha hsmall (networkMean (X N)) (networkMean (G N))
      rw [← he] at hd
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith
  linarith [ht T, hlower (networkMean (X T))]

/-- The averaged squared gradient is controlled by an inverse-horizon initial-gap term and
the mean squared error of the actual averaged local directions. -/
theorem decentralized_stationarity_rate {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : DoublyStochastic W) {f : E → ℝ} {g : E → E} {L a fstar : ℝ}
    (h : HasLipschitzGradient f g L) (hL : 0 < L) (ha : 0 < a)
    (hsmall : a ≤ 1 / (4 * L)) (hlower : ∀ x, fstar ≤ f x)
    (X G : ℕ → NetworkState m E)
    (hstep : ∀ n, X (n + 1) = decentralizedStep W a (X n) (G n)) {T : ℕ} (hT : 0 < T) :
    (∑ n ∈ Finset.range T, ‖g (networkMean (X n))‖ ^ 2) / T ≤
      4 * (f (networkMean (X 0)) - fstar +
        a * (∑ n ∈ Finset.range T, ‖networkMean (G n) - g (networkMean (X n))‖ ^ 2)) /
        (a * T) := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hb := decentralized_stationarity_bound hW h hL ha.le hsmall hlower X G hstep T
  apply (div_le_div_iff₀ ht (mul_pos ha ht)).mpr
  have hm := mul_le_mul_of_nonneg_right hb ht.le
  nlinarith

/-- A closed stationarity bound for actual decentralized component-gradient steps. Consensus
controls the local-evaluation bias, so no unspecified direction-error term remains in this rate. -/
theorem decentralized_gradient_stationarity_rate {W : Matrix (Fin m) (Fin m) ℝ} {ρ L a B fstar : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (P : FiniteSumProblem (E := E) m)
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (ha : 0 < a) (hsmall : a ≤ 1 / (4 * L)) (hB : 0 ≤ B)
    (hlower : ∀ x, fstar ≤ P.F x) (X G : ℕ → NetworkState m E)
    (hstep : ∀ n, X (n + 1) = decentralizedStep W a (X n) (G n))
    (hlocal : ∀ n i, G n i = P.gradient i (X n i))
    (hG : ∀ n, ‖networkCenter (G n)‖ ≤ B) {T : ℕ} (hT : 0 < T) :
    (∑ n ∈ Finset.range T, ‖P.gradF (networkMean (X n))‖ ^ 2) / T ≤
      4 * (P.F (networkMean (X 0)) - fstar + a * L ^ 2 *
        ((‖networkCenter (X 0)‖ ^ 2 + T * ((a * B) ^ 2 / (1 - ρ))) / (1 - ρ))) / (a * T) := by
  have hb (n : ℕ) : ‖networkMean (G n) - P.gradF (networkMean (X n))‖ ≤
      L * ‖networkCenter (X n)‖ := by
    simpa only [networkMean, FiniteSumProblem.gradF, hlocal] using
      network_gradient_bias P.positive hL.le P.gradient (fun i => (hcomp i).2.2) (X n)
  have hsum : (∑ n ∈ Finset.range T, ‖networkMean (G n) - P.gradF (networkMean (X n))‖ ^ 2) ≤
      L ^ 2 * (∑ n ∈ Finset.range T, ‖networkCenter (X n)‖ ^ 2) := by
    have hh := Finset.sum_le_sum (s := Finset.range T) (fun n _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hb n) 2)
    simpa only [mul_pow, ← Finset.mul_sum] using hh
  have hcons := decentralized_consensus_square_sum hW H ha.le hB X G hstep hG T
  have herr := hsum.trans (mul_le_mul_of_nonneg_left hcons (sq_nonneg L))
  have hr := decentralized_stationarity_rate hW (finite_sum_smooth P hcomp)
    hL ha hsmall hlower X G hstep hT
  apply hr.trans
  apply div_le_div_of_nonneg_right _ (mul_nonneg ha.le (Nat.cast_nonneg T))
  have hm := mul_le_mul_of_nonneg_left herr ha.le
  nlinarith

end Objective

section StochasticDSGD

open MeasureTheory

/-! ### Finite-index averaging, product `ℓ²` norm, and integral-exchange helpers -/

omit [InnerProductSpace ℝ E] in
/-- The squared product `ℓ²` norm equals the sum of squared node norms. -/
theorem networkState_norm_sq (X : NetworkState m E) :
    ‖X‖ ^ 2 = ∑ i, ‖X i‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin m => E) X

/-- Mean per-node squared disagreement across the network. -/
noncomputable def networkConsensusError (X : NetworkState m E) : ℝ :=
  finiteMean (fun i => ‖X i - networkMean X‖ ^ 2)

/-- Mean per-node consensus error equals the normalized squared `ℓ²` norm of `networkCenter`. -/
theorem networkConsensusError_eq (X : NetworkState m E) :
    networkConsensusError X = (m : ℝ)⁻¹ * ‖networkCenter X‖ ^ 2 := by
  rw [networkConsensusError, finiteMean, smul_eq_mul, networkState_norm_sq]
  rfl

/-- Mean per-node consensus error is nonnegative. -/
theorem networkConsensusError_nonneg (X : NetworkState m E) :
    0 ≤ networkConsensusError X :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [InnerProductSpace ℝ E] in
/-- Three-term squared triangle inequality. -/
theorem norm_add_three_sq_le (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖a‖ + ‖b‖ + ‖c‖)).mpr h1
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- Squared Jensen inequality for `finiteMean` on a nonempty index set. -/
theorem norm_finiteMean_sq_le (hm : 0 < m) (v : Fin m → E) :
    ‖finiteMean v‖ ^ 2 ≤ finiteMean (fun i => ‖v i‖ ^ 2) := by
  have hc := finiteMean_centered_sq hm v
  have hn : 0 ≤ finiteMean (fun i => ‖v i - finiteMean v‖ ^ 2) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

variable {Ω : Type*} [MeasureSpace Ω]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Scalar finite averaging commutes with Bochner integration. -/
theorem finiteMean_integral_eq (f : Fin m → Ω → ℝ) (hf : ∀ i, Integrable (f i)) :
    finiteMean (fun i => ∫ ω, f i ω) = ∫ ω, finiteMean (fun i => f i ω) := by
  simp only [finiteMean, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hf i)]

/-- Hilbert-space finite averaging commutes with Bochner integration. -/
theorem networkMean_integral_eq (V : Fin m → Ω → E) (hV : ∀ i, Integrable (V i)) :
    (∫ ω, finiteMean (fun i => V i ω)) = finiteMean (fun i => ∫ ω, V i ω) := by
  simp only [finiteMean]
  rw [integral_smul, integral_finsetSum Finset.univ (fun i _ => hV i)]

variable [IsProbabilityMeasure (volume : Measure Ω)]

/-- Network vector of stochastic node gradients evaluated at each node's local state. -/
def networkOracleDir {g : Fin m → E → E} {σ : ℝ}
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (g i) σ)
    (X : NetworkState m E) (ω : Ω) : NetworkState m E :=
  WithLp.toLp 2 (fun i => (O i).G (X i) ω)

/-- The averaged stochastic node direction is `L²`-integrable. -/
theorem networkOracleDir_mean_memLp {g : Fin m → E → E} {σ : ℝ}
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (g i) σ) (X : NetworkState m E) :
    MemLp (fun ω => networkMean (networkOracleDir O X ω)) 2 volume := by
  have hi : ∀ i : Fin m, MemLp ((O i).G (X i)) 2 volume := fun i =>
    (memLp_two_iff_integrable_sq_norm ((O i).integrable (X i)).aestronglyMeasurable).mpr
      ((O i).square_integrable (X i))
  have hsum : MemLp (fun ω => ∑ i : Fin m, (O i).G (X i) ω) 2 volume :=
    memLp_finsetSum Finset.univ (fun i _ => hi i)
  exact hsum.const_smul ((m : ℝ)⁻¹)

/-- The averaged stochastic node direction is Bochner integrable. -/
theorem networkOracleDir_mean_integrable {g : Fin m → E → E} {σ : ℝ}
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (g i) σ) (X : NetworkState m E) :
    Integrable (fun ω => networkMean (networkOracleDir O X ω)) :=
  (networkOracleDir_mean_memLp O X).integrable (by norm_num)

/-- The squared norm of the averaged stochastic node direction is integrable. -/
theorem networkOracleDir_mean_sq_integrable {g : Fin m → E → E} {σ : ℝ}
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (g i) σ) (X : NetworkState m E) :
    Integrable (fun ω => ‖networkMean (networkOracleDir O X ω)‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm
    (networkOracleDir_mean_memLp O X).aestronglyMeasurable).mp (networkOracleDir_mean_memLp O X)

/-- The squared disagreement norm of the stochastic node directions is integrable. -/
theorem networkOracleDir_center_sq_integrable {g : Fin m → E → E} {σ : ℝ}
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (g i) σ) (X : NetworkState m E) :
    Integrable (fun ω => ‖networkCenter (networkOracleDir O X ω)‖ ^ 2) := by
  have hm := networkOracleDir_mean_memLp O X
  have hcomp (i : Fin m) :
      Integrable (fun ω => ‖(O i).G (X i) ω - networkMean (networkOracleDir O X ω)‖ ^ 2) := by
    have hi : MemLp ((O i).G (X i)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm ((O i).integrable (X i)).aestronglyMeasurable).mpr
        ((O i).square_integrable (X i))
    have hdiff := hi.sub hm
    exact (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  simp_rw [networkState_norm_sq]
  exact integrable_finsetSum Finset.univ (fun i _ => hcomp i)

/-- After one decentralized step, the squared disagreement norm is integrable. -/
theorem networkOracleDir_step_center_sq_integrable {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : DoublyStochastic W) {g : Fin m → E → E} {σ : ℝ}
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (g i) σ) (η : ℝ) (X : NetworkState m E) :
    Integrable (fun ω =>
      ‖networkCenter (decentralizedStep W η X (networkOracleDir O X ω))‖ ^ 2) := by
  have hm := networkOracleDir_mean_memLp O X
  have hcomp (i : Fin m) :
      Integrable (fun ω =>
        ‖(networkMix W X - networkBroadcast m (networkMean X)) i -
          η • ((O i).G (X i) ω - networkMean (networkOracleDir O X ω))‖ ^ 2) := by
    have hi : MemLp ((O i).G (X i)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm ((O i).integrable (X i)).aestronglyMeasurable).mpr
        ((O i).square_integrable (X i))
    have hmem : MemLp (fun ω =>
        (networkMix W X - networkBroadcast m (networkMean X)) i -
          η • ((O i).G (X i) ω - networkMean (networkOracleDir O X ω))) 2 volume :=
      (memLp_const _).sub ((hi.sub hm).const_smul η)
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  simp_rw [networkCenter_step hW, networkState_norm_sq]
  exact integrable_finsetSum Finset.univ (fun i _ => hcomp i)

variable [CompleteSpace E]

/-- Uniform bounded data heterogeneity across network nodes:
`m⁻¹ ∑ i, ‖∇f_i(x) - ∇F(x)‖² ≤ ζ²` for every point `x`. -/
def HasDataHeterogeneity (P : FiniteSumProblem (E := E) m) (ζ : ℝ) : Prop :=
  ∀ x, finiteMean (fun i => ‖P.gradient i x - P.gradF x‖ ^ 2) ≤ ζ ^ 2

/-- Expected centered direction disagreement splits into local smoothness bias,
sampling variance `σ²`, and data heterogeneity `ζ²`. -/
theorem dsgd_direction_disagreement_bound (P : FiniteSumProblem (E := E) m) {L σ ζ : ℝ}
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hhet : HasDataHeterogeneity P ζ)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (P.gradient i) σ)
    (X : NetworkState m E) :
    (∫ ω, networkConsensusError (networkOracleDir O X ω)) ≤
      3 * L ^ 2 * networkConsensusError X + 3 * σ ^ 2 + 3 * ζ ^ 2 := by
  have hm := P.positive
  have hL : 0 ≤ L := (hcomp ⟨0, hm⟩).1
  have hcent_int : Integrable (fun ω => networkConsensusError (networkOracleDir O X ω)) := by
    simp_rw [networkConsensusError_eq]
    exact (networkOracleDir_center_sq_integrable O X).const_mul _
  have hnoise_int : Integrable (fun ω =>
      finiteMean (fun i => ‖(O i).G (X i) ω - P.gradient i (X i)‖ ^ 2)) := by
    simp only [finiteMean, smul_eq_mul]
    exact (integrable_finsetSum Finset.univ fun i _ =>
      (O i).variance_integrable (X i)).const_mul _
  have hpw (ω : Ω) : networkConsensusError (networkOracleDir O X ω) ≤
      3 * finiteMean (fun i => ‖(O i).G (X i) ω - P.gradient i (X i)‖ ^ 2) +
      3 * L ^ 2 * networkConsensusError X + 3 * ζ ^ 2 := by
    let v : Fin m → E := fun i => (O i).G (X i) ω - P.gradF (networkMean X)
    have hshift : networkConsensusError (networkOracleDir O X ω) =
        finiteMean (fun i => ‖v i - finiteMean v‖ ^ 2) := by
      simp only [networkConsensusError, v, networkMean, networkOracleDir, PiLp.toLp_apply]
      rw [finiteMean_sub, finiteMean_const hm]
      congr 1; funext i; congr 2; abel
    have hle1 : networkConsensusError (networkOracleDir O X ω) ≤
        finiteMean (fun i => ‖(O i).G (X i) ω - P.gradF (networkMean X)‖ ^ 2) := by
      rw [hshift]
      exact finiteMean_centered_sq_le hm v
    have hsplit (i : Fin m) :
        ‖(O i).G (X i) ω - P.gradF (networkMean X)‖ ^ 2 ≤
          3 * (‖(O i).G (X i) ω - P.gradient i (X i)‖ ^ 2 +
            ‖P.gradient i (X i) - P.gradient i (networkMean X)‖ ^ 2 +
            ‖P.gradient i (networkMean X) - P.gradF (networkMean X)‖ ^ 2) := by
      have heq : (O i).G (X i) ω - P.gradF (networkMean X) =
          ((O i).G (X i) ω - P.gradient i (X i)) +
          (P.gradient i (X i) - P.gradient i (networkMean X)) +
          (P.gradient i (networkMean X) - P.gradF (networkMean X)) := by abel
      rw [heq]
      exact norm_add_three_sq_le _ _ _
    have hlip (i : Fin m) :
        ‖P.gradient i (X i) - P.gradient i (networkMean X)‖ ^ 2 ≤
          L ^ 2 * ‖X i - networkMean X‖ ^ 2 := by
      have hh := (hcomp i).2.2 (X i) (networkMean X)
      have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr hh
      simpa only [mul_pow] using hs
    have havg := finiteMean_mono hsplit
    simp only [finiteMean_mul, finiteMean_add] at havg
    have hlip_avg :
        finiteMean (fun i => ‖P.gradient i (X i) - P.gradient i (networkMean X)‖ ^ 2) ≤
          L ^ 2 * networkConsensusError X := by
      calc
        _ ≤ finiteMean (fun i => L ^ 2 * ‖X i - networkMean X‖ ^ 2) := finiteMean_mono hlip
        _ = L ^ 2 * networkConsensusError X := finiteMean_mul _ _
    have hhet_avg := hhet (networkMean X)
    nlinarith
  have hi := integral_mono hcent_int
    ((hnoise_int.const_mul 3).add (integrable_const (3 * L ^ 2 * networkConsensusError X + 3 * ζ ^ 2)))
    (fun ω => by simp only [Pi.add_apply]; linarith [hpw ω])
  simp only [Pi.add_apply] at hi
  rw [integral_add (hnoise_int.const_mul 3) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    ← finiteMean_integral_eq _ (fun i => (O i).variance_integrable (X i))] at hi
  have hvar : finiteMean (fun i => ∫ ω, ‖(O i).G (X i) ω - P.gradient i (X i)‖ ^ 2) ≤ σ ^ 2 :=
    (finiteMean_mono fun i => (O i).variance_bound (X i)).trans_eq (finiteMean_const hm _)
  nlinarith

/-- One-step expected consensus contraction under the small-step condition
`6 * L² * η² ≤ (1 - ρ)²`. -/
theorem dsgd_consensus_one_step {W : Matrix (Fin m) (Fin m) ℝ} {ρ L σ ζ η : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (P : FiniteSumProblem (E := E) m)
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hhet : HasDataHeterogeneity P ζ)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (P.gradient i) σ)
    (hsmall : 6 * L ^ 2 * η ^ 2 ≤ (1 - ρ) ^ 2) (X : NetworkState m E) :
    (∫ ω, networkConsensusError (decentralizedStep W η X (networkOracleDir O X ω))) ≤
      (1 - (1 - ρ) / 2) * networkConsensusError X + 3 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) := by
  have hp : 0 < 1 - ρ := sub_pos.mpr H.lt_one
  have hinv : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  have hstep := decentralized_expected_square_step (μ := volume) hW H
    (fun _ => X) (networkOracleDir O X)
    (fun ω => decentralizedStep W η X (networkOracleDir O X ω))
    (fun _ => rfl) (integrable_const _)
    (networkOracleDir_center_sq_integrable O X)
    (networkOracleDir_step_center_sq_integrable hW O η X)
  simp only [integral_const, probReal_univ, one_smul] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hinv
  have hleft : (m : ℝ)⁻¹ * (∫ ω, ‖networkCenter (decentralizedStep W η X (networkOracleDir O X ω))‖ ^ 2) =
      ∫ ω, networkConsensusError (decentralizedStep W η X (networkOracleDir O X ω)) := by
    simp_rw [networkConsensusError_eq, integral_const_mul]
  have hdir : (m : ℝ)⁻¹ * (∫ ω, ‖networkCenter (networkOracleDir O X ω)‖ ^ 2) =
      ∫ ω, networkConsensusError (networkOracleDir O X ω) := by
    simp_rw [networkConsensusError_eq, integral_const_mul]
  rw [hleft, mul_add, ← mul_assoc, mul_comm (m : ℝ)⁻¹ ρ, mul_assoc, ← networkConsensusError_eq,
    ← mul_assoc, mul_comm (m : ℝ)⁻¹ (η ^ 2 / (1 - ρ)), mul_assoc, hdir] at hmul
  have hbd := dsgd_direction_disagreement_bound P hcomp hhet O X
  have hbd' := mul_le_mul_of_nonneg_left hbd (div_nonneg (sq_nonneg η) hp.le)
  have hcoeff : η ^ 2 / (1 - ρ) * (3 * L ^ 2) ≤ (1 - ρ) / 2 := by
    rw [show η ^ 2 / (1 - ρ) * (3 * L ^ 2) = 3 * L ^ 2 * η ^ 2 / (1 - ρ) by ring]
    rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hC := mul_le_mul_of_nonneg_right hcoeff (networkConsensusError_nonneg X)
  have halg : η ^ 2 / (1 - ρ) * (3 * L ^ 2 * networkConsensusError X + 3 * σ ^ 2 + 3 * ζ ^ 2) =
      (η ^ 2 / (1 - ρ) * (3 * L ^ 2)) * networkConsensusError X +
        3 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) := by ring
  rw [halg] at hbd'
  nlinarith

/-- One-step expected descent of the average objective `P.F (networkMean X)` under
`0 ≤ η ≤ 1 / L`. Local evaluation bias is retained explicitly as `(η * L² / 2) * C(X)`.
Without cross-node noise independence, the sampling variance enters as `(L * η² / 2) * σ²`
(no `1 / m` linear-speedup factor is claimed). -/
theorem dsgd_objective_one_step {W : Matrix (Fin m) (Fin m) ℝ} {L σ η : ℝ}
    (hW : DoublyStochastic W) (P : FiniteSumProblem (E := E) m)
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (hη : 0 ≤ η) (hηL : η ≤ 1 / L)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (P.gradient i) σ)
    (X : NetworkState m E) :
    (∫ ω, P.F (networkMean (decentralizedStep W η X (networkOracleDir O X ω)))) ≤
      P.F (networkMean X) - (η / 2) * ‖P.gradF (networkMean X)‖ ^ 2 +
        (η * L ^ 2 / 2) * networkConsensusError X + (L * η ^ 2 / 2) * σ ^ 2 := by
  have hm := P.positive
  have hF := finite_sum_smooth P hcomp
  let xbar := networkMean X
  let gbar := finiteMean (fun i => P.gradient i (X i))
  let Gbar : Ω → E := fun ω => networkMean (networkOracleDir O X ω)
  have hGbar_int : Integrable Gbar := networkOracleDir_mean_integrable O X
  have hGbar_sq : Integrable (fun ω => ‖Gbar ω‖ ^ 2) := networkOracleDir_mean_sq_integrable O X
  have hGbar_mean : (∫ ω, Gbar ω) = gbar := by
    change (∫ ω, finiteMean (fun i => (O i).G (X i) ω)) = _
    rw [networkMean_integral_eq _ (fun i => (O i).integrable (X i))]
    congr 1; funext i; exact (O i).unbiased (X i)
  have hGbar_var_int : Integrable (fun ω => ‖Gbar ω - gbar‖ ^ 2) := by
    simp_rw [norm_sub_sq_real]
    exact (hGbar_sq.sub ((hGbar_int.inner_const gbar).const_mul 2)).add (integrable_const _)
  have hGbar_second : (∫ ω, ‖Gbar ω‖ ^ 2) = (∫ ω, ‖Gbar ω - gbar‖ ^ 2) + ‖gbar‖ ^ 2 := by
    have hi : Integrable (fun ω => inner ℝ gbar (Gbar ω)) := hGbar_int.const_inner gbar
    have ht : Integrable (fun ω => 2 * inner ℝ gbar (Gbar ω)) := hi.const_mul 2
    have hs : Integrable (fun ω => ‖Gbar ω‖ ^ 2 - 2 * inner ℝ gbar (Gbar ω)) := hGbar_sq.sub ht
    have hv : (∫ ω, ‖Gbar ω - gbar‖ ^ 2) = (∫ ω, ‖Gbar ω‖ ^ 2) - ‖gbar‖ ^ 2 := by
      simp_rw [norm_sub_sq_real, real_inner_comm gbar]
      rw [integral_add hs (integrable_const _), integral_sub hGbar_sq ht,
        integral_const_mul, integral_inner hGbar_int, hGbar_mean]
      simp; ring
    linarith
  have hGbar_var : (∫ ω, ‖Gbar ω - gbar‖ ^ 2) ≤ σ ^ 2 := by
    have hnoise_int : Integrable (fun ω =>
        finiteMean (fun i => ‖(O i).G (X i) ω - P.gradient i (X i)‖ ^ 2)) := by
      simp only [finiteMean, smul_eq_mul]
      exact (integrable_finsetSum Finset.univ fun i _ =>
        (O i).variance_integrable (X i)).const_mul _
    have hpw (ω : Ω) : ‖Gbar ω - gbar‖ ^ 2 ≤
        finiteMean (fun i => ‖(O i).G (X i) ω - P.gradient i (X i)‖ ^ 2) := by
      have heq : Gbar ω - gbar = finiteMean (fun i => (O i).G (X i) ω - P.gradient i (X i)) := by
        simp only [Gbar, gbar, networkMean, networkOracleDir, PiLp.toLp_apply, finiteMean_sub]
      rw [heq]
      exact norm_finiteMean_sq_le hm _
    have hi := integral_mono hGbar_var_int hnoise_int hpw
    rw [← finiteMean_integral_eq _ (fun i => (O i).variance_integrable (X i))] at hi
    exact hi.trans ((finiteMean_mono fun i => (O i).variance_bound (X i)).trans_eq
      (finiteMean_const hm _))
  have hstep_eq (ω : Ω) :
      networkMean (decentralizedStep W η X (networkOracleDir O X ω)) = xbar - η • Gbar ω := by
    rw [decentralizedStep, networkMean_sub, networkMean_mix hW, networkMean_smul]
  simp_rw [hstep_eq]
  have hy_mem : MemLp (fun ω => xbar - η • Gbar ω) 2 volume :=
    (memLp_const xbar).sub ((networkOracleDir_mean_memLp O X).const_smul η)
  have hobj_int : Integrable (fun ω => P.F (xbar - η • Gbar ω)) :=
    smooth_objective_integrable hF _ (hy_mem.integrable (by norm_num))
      ((memLp_two_iff_integrable_sq_norm hy_mem.aestronglyMeasurable).mp hy_mem)
  have ha : Integrable (fun ω => P.F xbar - η * inner ℝ (P.gradF xbar) (Gbar ω)) :=
    (integrable_const _).sub ((hGbar_int.const_inner (P.gradF xbar)).const_mul η)
  have hb : Integrable (fun ω => (L * η ^ 2 / 2) * ‖Gbar ω‖ ^ 2) := hGbar_sq.const_mul _
  have hi := integral_mono hobj_int (ha.add hb)
    (fun ω => direction_step_upper_bound hF xbar (Gbar ω) η)
  simp only [Pi.add_apply] at hi
  rw [integral_add ha hb, integral_sub (integrable_const _)
    ((hGbar_int.const_inner (P.gradF xbar)).const_mul η),
    integral_const_mul, integral_const_mul, integral_inner hGbar_int, hGbar_mean,
    integral_const, probReal_univ, one_smul] at hi
  have hpol : inner ℝ (P.gradF xbar) gbar =
      (‖P.gradF xbar‖ ^ 2 + ‖gbar‖ ^ 2 - ‖P.gradF xbar - gbar‖ ^ 2) / 2 := by
    have hns := norm_sub_sq_real (P.gradF xbar) gbar
    linarith
  have hbias : ‖P.gradF xbar - gbar‖ ^ 2 ≤ L ^ 2 * networkConsensusError X := by
    have heq : P.gradF xbar - gbar =
        finiteMean (fun i => P.gradient i xbar - P.gradient i (X i)) := by
      simp only [FiniteSumProblem.gradF, gbar, finiteMean_sub]
    rw [heq]
    calc
      _ ≤ finiteMean (fun i => ‖P.gradient i xbar - P.gradient i (X i)‖ ^ 2) :=
        norm_finiteMean_sq_le hm _
      _ ≤ finiteMean (fun i => L ^ 2 * ‖X i - xbar‖ ^ 2) := finiteMean_mono fun i => by
        have hl := (hcomp i).2.2 xbar (X i)
        rw [norm_sub_rev xbar (X i)] at hl
        have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))).mpr hl
        simpa only [mul_pow] using hs
      _ = L ^ 2 * networkConsensusError X := finiteMean_mul _ _
  have hLη : L * η ≤ 1 := by
    have hh := (le_div_iff₀ hL).mp hηL
    nlinarith
  have hdrop : 0 ≤ (η / 2) * (1 - L * η) * ‖gbar‖ ^ 2 := by
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hLη), sq_nonneg ‖gbar‖]
  have hvar' := mul_le_mul_of_nonneg_left hGbar_var (by positivity : 0 ≤ L * η ^ 2 / 2)
  have hbias' := mul_le_mul_of_nonneg_left hbias (by positivity : 0 ≤ η / 2)
  rw [hpol, hGbar_second] at hi
  change (∫ ω, P.F (xbar - η • Gbar ω)) ≤
    P.F xbar - (η / 2) * ‖P.gradF xbar‖ ^ 2 +
      (η * L ^ 2 / 2) * networkConsensusError X + (L * η ^ 2 / 2) * σ ^ 2
  nlinarith

/-- A decentralized SGD trajectory on a network of `m` nodes with doubly stochastic mixing `W`,
node stochastic gradient oracles `O`, and step schedule `η`. The structure records the actual
pathwise decentralized update and a fresh-sample Markov transition law for arbitrary integrable
test functions; no consensus or convergence inequality is assumed. -/
structure DSGDProcess {g : Fin m → E → E} {σ : ℝ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (g i) σ)
    (η : ℕ → ℝ)
    (Ξ : Type*) [MeasureSpace Ξ] [IsProbabilityMeasure (volume : Measure Ξ)] where
  /-- Deterministic initial network state. -/
  initial : NetworkState m E
  /-- Random network states along the trajectory. -/
  state : ℕ → Ξ → NetworkState m E
  /-- Sampled oracle noise at each step. -/
  noise : ℕ → Ξ → Ω
  /-- Every trajectory starts at `initial`. -/
  initial_eq : ∀ ξ, state 0 ξ = initial
  /-- Actual pathwise decentralized SGD update. -/
  step : ∀ t ξ, state (t + 1) ξ =
    decentralizedStep W (η t) (state t ξ) (networkOracleDir O (state t ξ) (noise t ξ))
  /-- Fresh-sample transition identity for arbitrary integrable test functions. -/
  transition : ∀ (t : ℕ) (φ : NetworkState m E → ℝ),
    Integrable (fun ξ => φ (state (t + 1) ξ)) →
    Integrable (fun ξ =>
      ∫ ω, φ (decentralizedStep W (η t) (state t ξ) (networkOracleDir O (state t ξ) ω))) →
    (∫ ξ, φ (state (t + 1) ξ)) =
      ∫ ξ, ∫ ω, φ (decentralizedStep W (η t) (state t ξ) (networkOracleDir O (state t ξ) ω))

variable {Ξ : Type*} [MeasureSpace Ξ] [IsProbabilityMeasure (volume : Measure Ξ)]

/-- Expected one-step consensus recurrence along a `DSGDProcess`. -/
theorem dsgd_consensus_expected_step {W : Matrix (Fin m) (Fin m) ℝ} {ρ L σ ζ : ℝ}
    {η : ℕ → ℝ} (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (P : FiniteSumProblem (E := E) m)
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hhet : HasDataHeterogeneity P ζ)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (P.gradient i) σ)
    (Q : DSGDProcess W O η Ξ)
    (hsmall : ∀ t, 6 * L ^ 2 * (η t) ^ 2 ≤ (1 - ρ) ^ 2)
    (hcons : ∀ t, Integrable (fun ξ => networkConsensusError (Q.state t ξ)))
    (hckernel : ∀ t, Integrable (fun ξ =>
      ∫ ω, networkConsensusError
        (decentralizedStep W (η t) (Q.state t ξ) (networkOracleDir O (Q.state t ξ) ω))))
    (t : ℕ) :
    (∫ ξ, networkConsensusError (Q.state (t + 1) ξ)) ≤
      (1 - (1 - ρ) / 2) * (∫ ξ, networkConsensusError (Q.state t ξ)) +
        3 * (η t) ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) := by
  have hi := integral_mono (hckernel t)
    (((hcons t).const_mul (1 - (1 - ρ) / 2)).add (integrable_const _))
    (fun ξ => by
      simp only [Pi.add_apply]
      exact dsgd_consensus_one_step hW H P hcomp hhet O (hsmall t) (Q.state t ξ))
  simp only [Pi.add_apply] at hi
  rw [integral_add ((hcons t).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hi
  rw [Q.transition t networkConsensusError (hcons (t + 1)) (hckernel t)]
  exact hi

/-- Mean per-node consensus error bound for constant-step decentralized SGD, exposing
initial disagreement, spectral contraction `ρ`, step size `η`, sampling variance `σ²`,
and data heterogeneity `ζ²` under `6 * L² * η² ≤ (1 - ρ)²`. -/
theorem dsgd_consensus_error_bound {W : Matrix (Fin m) (Fin m) ℝ} {ρ L σ ζ η : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (P : FiniteSumProblem (E := E) m)
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hhet : HasDataHeterogeneity P ζ)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (P.gradient i) σ)
    (Q : DSGDProcess W O (fun _ => η) Ξ)
    (hsmall : 6 * L ^ 2 * η ^ 2 ≤ (1 - ρ) ^ 2)
    (hnode : ∀ t i, Integrable (fun ξ => ‖Q.state t ξ i - networkMean (Q.state t ξ)‖ ^ 2))
    (hckernel : ∀ t, Integrable (fun ξ =>
      ∫ ω, networkConsensusError
        (decentralizedStep W η (Q.state t ξ) (networkOracleDir O (Q.state t ξ) ω))))
    (t : ℕ) :
    finiteMean (fun i => ∫ ξ, ‖Q.state t ξ i - networkMean (Q.state t ξ)‖ ^ 2) ≤
      (1 - (1 - ρ) / 2) ^ t * networkConsensusError Q.initial +
        6 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2 := by
  have hp : 0 < 1 - ρ := sub_pos.mpr H.lt_one
  have hc : 0 < (1 - ρ) / 2 := by linarith
  have hc1 : (1 - ρ) / 2 ≤ 1 := by linarith [H.nonneg]
  have hb : 0 ≤ 3 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) := by positivity
  have hcons (k : ℕ) : Integrable (fun ξ => networkConsensusError (Q.state k ξ)) := by
    simp only [networkConsensusError, finiteMean, smul_eq_mul]
    exact (integrable_finsetSum Finset.univ (fun i _ => hnode k i)).const_mul _
  have hrec (k : ℕ) :=
    dsgd_consensus_expected_step hW H P hcomp hhet O Q (fun _ => hsmall) hcons hckernel k
  have hgeom := geom_series_bound
    (a := fun k => ∫ ξ, networkConsensusError (Q.state k ξ)) hc hc1 hb hrec t
  have hinit : (∫ ξ, networkConsensusError (Q.state 0 ξ)) = networkConsensusError Q.initial := by
    simp [Q.initial_eq]
  have hdiv : 3 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) / ((1 - ρ) / 2) =
      6 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2 := by
    field_simp; ring
  rw [hinit, hdiv] at hgeom
  rw [finiteMean_integral_eq _ (hnode t)]
  exact hgeom

/-- Accumulated expected consensus error across a finite horizon `T`. -/
theorem dsgd_consensus_sum_bound {W : Matrix (Fin m) (Fin m) ℝ} {ρ L σ ζ η : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (P : FiniteSumProblem (E := E) m)
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hhet : HasDataHeterogeneity P ζ)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (P.gradient i) σ)
    (Q : DSGDProcess W O (fun _ => η) Ξ)
    (hsmall : 6 * L ^ 2 * η ^ 2 ≤ (1 - ρ) ^ 2)
    (hcons : ∀ t, Integrable (fun ξ => networkConsensusError (Q.state t ξ)))
    (hckernel : ∀ t, Integrable (fun ξ =>
      ∫ ω, networkConsensusError
        (decentralizedStep W η (Q.state t ξ) (networkOracleDir O (Q.state t ξ) ω))))
    (T : ℕ) :
    (∑ t ∈ Finset.range T, ∫ ξ, networkConsensusError (Q.state t ξ)) ≤
      2 * networkConsensusError Q.initial / (1 - ρ) +
        T * (6 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2) := by
  have hp : 0 < 1 - ρ := sub_pos.mpr H.lt_one
  have hrec (t : ℕ) :=
    dsgd_consensus_expected_step hW H P hcomp hhet O Q (fun _ => hsmall) hcons hckernel t
  have ht (N : ℕ) :
      ((1 - ρ) / 2) * (∑ t ∈ Finset.range N, ∫ ξ, networkConsensusError (Q.state t ξ)) ≤
        (∫ ξ, networkConsensusError (Q.state 0 ξ)) -
          (∫ ξ, networkConsensusError (Q.state N ξ)) +
          N * (3 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [hrec N]
  have hT := ht T
  have hinit : (∫ ξ, networkConsensusError (Q.state 0 ξ)) = networkConsensusError Q.initial := by
    simp [Q.initial_eq]
  have hnonneg : 0 ≤ ∫ ξ, networkConsensusError (Q.state T ξ) :=
    integral_nonneg fun ξ => networkConsensusError_nonneg _
  rw [hinit] at hT
  have hmul := mul_le_mul_of_nonneg_left (by linarith : ((1 - ρ) / 2) *
      (∑ t ∈ Finset.range T, ∫ ξ, networkConsensusError (Q.state t ξ)) ≤
      networkConsensusError Q.initial + T * (3 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ)))
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp.le)
  have hleft : 2 / (1 - ρ) * (((1 - ρ) / 2) *
      (∑ t ∈ Finset.range T, ∫ ξ, networkConsensusError (Q.state t ξ))) =
      ∑ t ∈ Finset.range T, ∫ ξ, networkConsensusError (Q.state t ξ) := by
    field_simp
  have hright : 2 / (1 - ρ) *
      (networkConsensusError Q.initial + T * (3 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ))) =
      2 * networkConsensusError Q.initial / (1 - ρ) +
        T * (6 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2) := by
    field_simp; ring
  rw [hleft, hright] at hmul
  exact hmul

/-- Expected one-step average-objective descent along a `DSGDProcess`. -/
theorem dsgd_objective_expected_step {W : Matrix (Fin m) (Fin m) ℝ} {L σ : ℝ} {η : ℕ → ℝ}
    (hW : DoublyStochastic W) (P : FiniteSumProblem (E := E) m)
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (hη : ∀ t, 0 ≤ η t) (hηL : ∀ t, η t ≤ 1 / L)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (P.gradient i) σ)
    (Q : DSGDProcess W O η Ξ)
    (hobj : ∀ t, Integrable (fun ξ => P.F (networkMean (Q.state t ξ))))
    (hgrad : ∀ t, Integrable (fun ξ => ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2))
    (hcons : ∀ t, Integrable (fun ξ => networkConsensusError (Q.state t ξ)))
    (hokernel : ∀ t, Integrable (fun ξ =>
      ∫ ω, P.F (networkMean
        (decentralizedStep W (η t) (Q.state t ξ) (networkOracleDir O (Q.state t ξ) ω)))))
    (t : ℕ) :
    (∫ ξ, P.F (networkMean (Q.state (t + 1) ξ))) ≤
      (∫ ξ, P.F (networkMean (Q.state t ξ))) -
        (η t / 2) * (∫ ξ, ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) +
        (η t * L ^ 2 / 2) * (∫ ξ, networkConsensusError (Q.state t ξ)) +
        (L * (η t) ^ 2 / 2) * σ ^ 2 := by
  have ha : Integrable (fun ξ =>
      P.F (networkMean (Q.state t ξ)) - (η t / 2) * ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) :=
    (hobj t).sub ((hgrad t).const_mul (η t / 2))
  have hb : Integrable (fun ξ => (η t * L ^ 2 / 2) * networkConsensusError (Q.state t ξ)) :=
    (hcons t).const_mul _
  have hab : Integrable (fun ξ =>
      (P.F (networkMean (Q.state t ξ)) - (η t / 2) * ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) +
        (η t * L ^ 2 / 2) * networkConsensusError (Q.state t ξ)) := ha.add hb
  have hc : Integrable (fun _ξ : Ξ => (L * (η t) ^ 2 / 2) * σ ^ 2) := integrable_const _
  have hi := integral_mono (hokernel t) (hab.add hc) (fun ξ => by
    simp only [Pi.add_apply]
    exact dsgd_objective_one_step hW P hcomp hL (hη t) (hηL t) O (Q.state t ξ))
  simp only [Pi.add_apply] at hi
  rw [integral_add hab hc, integral_add ha hb,
    integral_sub (hobj t) ((hgrad t).const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hi
  rw [Q.transition t (fun X => P.F (networkMean X)) (hobj (t + 1)) (hokernel t)]
  exact hi

/-- Smooth nonconvex stationarity rate for constant-step decentralized SGD, combining
average-iterate descent with coupled consensus error control. Exposes initial objective gap,
sampling variance `σ²`, initial network disagreement, and data heterogeneity `ζ²`.
This theorem does not assume cross-node noise independence and therefore does not claim the
`1 / m` linear-speedup factor of Lian et al. -/
theorem dsgd_smooth_convergence {W : Matrix (Fin m) (Fin m) ℝ} {ρ L σ ζ η f_star : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (P : FiniteSumProblem (E := E) m)
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hhet : HasDataHeterogeneity P ζ)
    (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L)
    (hsmall : 6 * L ^ 2 * η ^ 2 ≤ (1 - ρ) ^ 2)
    (hlower : ∀ x, f_star ≤ P.F x)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (P.gradient i) σ)
    (Q : DSGDProcess W O (fun _ => η) Ξ)
    (hobj : ∀ t, Integrable (fun ξ => P.F (networkMean (Q.state t ξ))))
    (hgrad : ∀ t, Integrable (fun ξ => ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2))
    (hcons : ∀ t, Integrable (fun ξ => networkConsensusError (Q.state t ξ)))
    (hckernel : ∀ t, Integrable (fun ξ =>
      ∫ ω, networkConsensusError
        (decentralizedStep W η (Q.state t ξ) (networkOracleDir O (Q.state t ξ) ω))))
    (hokernel : ∀ t, Integrable (fun ξ =>
      ∫ ω, P.F (networkMean
        (decentralizedStep W η (Q.state t ξ) (networkOracleDir O (Q.state t ξ) ω)))))
    {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, ∫ ξ, ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) / T ≤
      2 * (P.F (networkMean Q.initial) - f_star) / (η * T) +
        L * η * σ ^ 2 +
        2 * L ^ 2 * networkConsensusError Q.initial / ((1 - ρ) * T) +
        6 * L ^ 2 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2 := by
  have hp : 0 < 1 - ρ := sub_pos.mpr H.lt_one
  have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hstep (t : ℕ) :=
    dsgd_objective_expected_step hW P hcomp hL (fun _ => hη.le) (fun _ => hηL)
      O Q hobj hgrad hcons hokernel t
  have htel (N : ℕ) :
      (η / 2) * (∑ t ∈ Finset.range N, ∫ ξ, ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) ≤
        (∫ ξ, P.F (networkMean (Q.state 0 ξ))) - (∫ ξ, P.F (networkMean (Q.state N ξ))) +
          (η * L ^ 2 / 2) * (∑ t ∈ Finset.range N, ∫ ξ, networkConsensusError (Q.state t ξ)) +
          N * ((L * η ^ 2 / 2) * σ ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [hstep N]
  have hTtel := htel T
  have hinit : (∫ ξ, P.F (networkMean (Q.state 0 ξ))) = P.F (networkMean Q.initial) := by
    simp [Q.initial_eq]
  have hlow := integral_mono (integrable_const f_star) (hobj T)
    (fun ξ => hlower (networkMean (Q.state T ξ)))
  simp only [integral_const, probReal_univ, one_smul] at hlow
  rw [hinit] at hTtel
  have hcsum := dsgd_consensus_sum_bound hW H P hcomp hhet O Q hsmall hcons hckernel T
  have hcsum' := mul_le_mul_of_nonneg_left hcsum (by positivity : 0 ≤ η * L ^ 2 / 2)
  have hcomb :
      (η / 2) * (∑ t ∈ Finset.range T, ∫ ξ, ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) ≤
        (P.F (networkMean Q.initial) - f_star) +
          (η * L ^ 2 / 2) *
            (2 * networkConsensusError Q.initial / (1 - ρ) +
              T * (6 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2)) +
          T * ((L * η ^ 2 / 2) * σ ^ 2) := by
    linarith
  apply (div_le_iff₀ hTp).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < η / 2)).mp
  have hrhs :
      (η / 2) * ((2 * (P.F (networkMean Q.initial) - f_star) / (η * T) +
        L * η * σ ^ 2 +
        2 * L ^ 2 * networkConsensusError Q.initial / ((1 - ρ) * T) +
        6 * L ^ 2 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2) * T) =
      (P.F (networkMean Q.initial) - f_star) +
        (η * L ^ 2 / 2) *
          (2 * networkConsensusError Q.initial / (1 - ρ) +
            T * (6 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2)) +
        T * ((L * η ^ 2 / 2) * σ ^ 2) := by
    field_simp
    ring
  rw [hrhs]
  exact hcomb

section LinearSpeedup

variable [MeasurableSpace E] [BorelSpace E]

/-- Under cross-node independence (`iIndepFun`), averaging the `m` stochastic node gradients
reduces sampling variance by `1 / m`:
`E[F(X̄⁺)] ≤ F(X̄) - (η / 2) ‖∇F(X̄)‖² + (η L² / 2) C(X) + (L η² / 2) (σ² / m)`. -/
theorem dsgd_independent_objective_one_step {W : Matrix (Fin m) (Fin m) ℝ} {L σ η : ℝ}
    (hW : DoublyStochastic W) (P : FiniteSumProblem (E := E) m)
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hL : 0 < L) (hη : 0 ≤ η) (hηL : η ≤ 1 / L)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (P.gradient i) σ)
    (X : NetworkState m E)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => (O i).G (X i) ω) volume) :
    (∫ ω, P.F (networkMean (decentralizedStep W η X (networkOracleDir O X ω)))) ≤
      P.F (networkMean X) - (η / 2) * ‖P.gradF (networkMean X)‖ ^ 2 +
        (η * L ^ 2 / 2) * networkConsensusError X + (L * η ^ 2 / 2) * (σ ^ 2 / m) := by
  have hm := P.positive
  have hF := finite_sum_smooth P hcomp
  let xbar := networkMean X
  let gbar := finiteMean (fun i => P.gradient i (X i))
  let Gbar : Ω → E := fun ω => networkMean (networkOracleDir O X ω)
  have hGbar_int : Integrable Gbar := networkOracleDir_mean_integrable O X
  have hGbar_sq : Integrable (fun ω => ‖Gbar ω‖ ^ 2) := networkOracleDir_mean_sq_integrable O X
  have hGbar_mean : (∫ ω, Gbar ω) = gbar := by
    change (∫ ω, finiteMean (fun i => (O i).G (X i) ω)) = _
    rw [networkMean_integral_eq _ (fun i => (O i).integrable (X i))]
    congr 1; funext i; exact (O i).unbiased (X i)
  have hGbar_second : (∫ ω, ‖Gbar ω‖ ^ 2) = (∫ ω, ‖Gbar ω - gbar‖ ^ 2) + ‖gbar‖ ^ 2 := by
    have hi : Integrable (fun ω => inner ℝ gbar (Gbar ω)) := hGbar_int.const_inner gbar
    have ht : Integrable (fun ω => 2 * inner ℝ gbar (Gbar ω)) := hi.const_mul 2
    have hs : Integrable (fun ω => ‖Gbar ω‖ ^ 2 - 2 * inner ℝ gbar (Gbar ω)) := hGbar_sq.sub ht
    have hv : (∫ ω, ‖Gbar ω - gbar‖ ^ 2) = (∫ ω, ‖Gbar ω‖ ^ 2) - ‖gbar‖ ^ 2 := by
      simp_rw [norm_sub_sq_real, real_inner_comm gbar]
      rw [integral_add hs (integrable_const _), integral_sub hGbar_sq ht,
        integral_const_mul, integral_inner hGbar_int, hGbar_mean]
      simp; ring
    linarith
  have hGbar_var : (∫ ω, ‖Gbar ω - gbar‖ ^ 2) ≤ σ ^ 2 / m := by
    let Z : Fin m → Ω → E := fun i ω => (O i).G (X i) ω - P.gradient i (X i)
    have hZ_int (i : Fin m) : Integrable (Z i) := (O i).integrable (X i) |>.sub (integrable_const _)
    have hZ_sq (i : Fin m) : Integrable (fun ω => ‖Z i ω‖ ^ 2) := (O i).variance_integrable (X i)
    have hZ_mean (i : Fin m) : (∫ ω, Z i ω) = 0 := by
      simp only [Z, integral_sub ((O i).integrable (X i)) (integrable_const _),
        (O i).unbiased, integral_const, probReal_univ, one_smul, sub_self]
    have hZ_ind : ProbabilityTheory.iIndepFun Z volume :=
      hind.comp (fun i y => y - P.gradient i (X i)) (fun i => measurable_id.sub_const _)
    have hsum := independent_sum_second_moment Z hZ_ind hZ_int hZ_sq hZ_mean
    have hbound : (∫ ω, ‖∑ i, Z i ω‖ ^ 2) ≤ (m : ℝ) * σ ^ 2 := by
      rw [hsum]
      calc
        _ ≤ ∑ _i : Fin m, σ ^ 2 := Finset.sum_le_sum fun i _ => (O i).variance_bound (X i)
        _ = (m : ℝ) * σ ^ 2 := by simp
    have hcenter (ω : Ω) : Gbar ω - gbar = (m : ℝ)⁻¹ • ∑ i, Z i ω := by
      simp only [Gbar, gbar, Z, networkMean, networkOracleDir, PiLp.toLp_apply, finiteMean,
        Finset.sum_sub_distrib, smul_sub]
    simp_rw [hcenter, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [integral_const_mul]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    calc
      (m : ℝ)⁻¹ ^ 2 * (∫ ω, ‖∑ i, Z i ω‖ ^ 2) ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ = σ ^ 2 / m := by field_simp
  have hstep_eq (ω : Ω) :
      networkMean (decentralizedStep W η X (networkOracleDir O X ω)) = xbar - η • Gbar ω := by
    rw [decentralizedStep, networkMean_sub, networkMean_mix hW, networkMean_smul]
  simp_rw [hstep_eq]
  have hy_mem : MemLp (fun ω => xbar - η • Gbar ω) 2 volume :=
    (memLp_const xbar).sub ((networkOracleDir_mean_memLp O X).const_smul η)
  have hobj_int : Integrable (fun ω => P.F (xbar - η • Gbar ω)) :=
    smooth_objective_integrable hF _ (hy_mem.integrable (by norm_num))
      ((memLp_two_iff_integrable_sq_norm hy_mem.aestronglyMeasurable).mp hy_mem)
  have ha : Integrable (fun ω => P.F xbar - η * inner ℝ (P.gradF xbar) (Gbar ω)) :=
    (integrable_const _).sub ((hGbar_int.const_inner (P.gradF xbar)).const_mul η)
  have hb : Integrable (fun ω => (L * η ^ 2 / 2) * ‖Gbar ω‖ ^ 2) := hGbar_sq.const_mul _
  have hi := integral_mono hobj_int (ha.add hb)
    (fun ω => direction_step_upper_bound hF xbar (Gbar ω) η)
  simp only [Pi.add_apply] at hi
  rw [integral_add ha hb, integral_sub (integrable_const _)
    ((hGbar_int.const_inner (P.gradF xbar)).const_mul η),
    integral_const_mul, integral_const_mul, integral_inner hGbar_int, hGbar_mean,
    integral_const, probReal_univ, one_smul] at hi
  have hpol : inner ℝ (P.gradF xbar) gbar =
      (‖P.gradF xbar‖ ^ 2 + ‖gbar‖ ^ 2 - ‖P.gradF xbar - gbar‖ ^ 2) / 2 := by
    have hns := norm_sub_sq_real (P.gradF xbar) gbar
    linarith
  have hbias : ‖P.gradF xbar - gbar‖ ^ 2 ≤ L ^ 2 * networkConsensusError X := by
    have heq : P.gradF xbar - gbar =
        finiteMean (fun i => P.gradient i xbar - P.gradient i (X i)) := by
      simp only [FiniteSumProblem.gradF, gbar, finiteMean_sub]
    rw [heq]
    calc
      _ ≤ finiteMean (fun i => ‖P.gradient i xbar - P.gradient i (X i)‖ ^ 2) :=
        norm_finiteMean_sq_le hm _
      _ ≤ finiteMean (fun i => L ^ 2 * ‖X i - xbar‖ ^ 2) := finiteMean_mono fun i => by
        have hl := (hcomp i).2.2 xbar (X i)
        rw [norm_sub_rev xbar (X i)] at hl
        have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))).mpr hl
        simpa only [mul_pow] using hs
      _ = L ^ 2 * networkConsensusError X := finiteMean_mul _ _
  have hLη : L * η ≤ 1 := by
    have hh := (le_div_iff₀ hL).mp hηL
    nlinarith
  have hdrop : 0 ≤ (η / 2) * (1 - L * η) * ‖gbar‖ ^ 2 := by
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hLη), sq_nonneg ‖gbar‖]
  have hvar' := mul_le_mul_of_nonneg_left hGbar_var (by positivity : 0 ≤ L * η ^ 2 / 2)
  have hbias' := mul_le_mul_of_nonneg_left hbias (by positivity : 0 ≤ η / 2)
  rw [hpol, hGbar_second] at hi
  change (∫ ω, P.F (xbar - η • Gbar ω)) ≤
    P.F xbar - (η / 2) * ‖P.gradF xbar‖ ^ 2 +
      (η * L ^ 2 / 2) * networkConsensusError X + (L * η ^ 2 / 2) * (σ ^ 2 / m)
  nlinarith

/-- Linear-speedup stationarity rate for decentralized SGD with independent node noise:
the dominant sampling-variance term improves by `1 / m` (`L * η * σ² / m`). -/
theorem dsgd_smooth_convergence_linear_speedup {W : Matrix (Fin m) (Fin m) ℝ}
    {ρ L σ ζ η f_star : ℝ}
    (hW : DoublyStochastic W) (H : HasConsensusContraction (E := E) W ρ)
    (P : FiniteSumProblem (E := E) m)
    (hcomp : ∀ i, HasLipschitzGradient (P.component i) (P.gradient i) L)
    (hhet : HasDataHeterogeneity P ζ)
    (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L)
    (hsmall : 6 * L ^ 2 * η ^ 2 ≤ (1 - ρ) ^ 2)
    (hlower : ∀ x, f_star ≤ P.F x)
    (O : ∀ i : Fin m, StochasticGradientOracle Ω (P.gradient i) σ)
    (hind : ∀ X : NetworkState m E,
      ProbabilityTheory.iIndepFun (fun i ω => (O i).G (X i) ω) volume)
    (Q : DSGDProcess W O (fun _ => η) Ξ)
    (hobj : ∀ t, Integrable (fun ξ => P.F (networkMean (Q.state t ξ))))
    (hgrad : ∀ t, Integrable (fun ξ => ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2))
    (hcons : ∀ t, Integrable (fun ξ => networkConsensusError (Q.state t ξ)))
    (hckernel : ∀ t, Integrable (fun ξ =>
      ∫ ω, networkConsensusError
        (decentralizedStep W η (Q.state t ξ) (networkOracleDir O (Q.state t ξ) ω))))
    (hokernel : ∀ t, Integrable (fun ξ =>
      ∫ ω, P.F (networkMean
        (decentralizedStep W η (Q.state t ξ) (networkOracleDir O (Q.state t ξ) ω)))))
    {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, ∫ ξ, ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) / T ≤
      2 * (P.F (networkMean Q.initial) - f_star) / (η * T) +
        L * η * σ ^ 2 / m +
        2 * L ^ 2 * networkConsensusError Q.initial / ((1 - ρ) * T) +
        6 * L ^ 2 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2 := by
  have hp : 0 < 1 - ρ := sub_pos.mpr H.lt_one
  have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hstep (t : ℕ) :
      (∫ ξ, P.F (networkMean (Q.state (t + 1) ξ))) ≤
        (∫ ξ, P.F (networkMean (Q.state t ξ))) -
          (η / 2) * (∫ ξ, ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) +
          (η * L ^ 2 / 2) * (∫ ξ, networkConsensusError (Q.state t ξ)) +
          (L * η ^ 2 / 2) * (σ ^ 2 / m) := by
    have ha : Integrable (fun ξ =>
        P.F (networkMean (Q.state t ξ)) - (η / 2) * ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) :=
      (hobj t).sub ((hgrad t).const_mul (η / 2))
    have hb : Integrable (fun ξ => (η * L ^ 2 / 2) * networkConsensusError (Q.state t ξ)) :=
      (hcons t).const_mul _
    have hab : Integrable (fun ξ =>
        (P.F (networkMean (Q.state t ξ)) - (η / 2) * ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) +
          (η * L ^ 2 / 2) * networkConsensusError (Q.state t ξ)) := ha.add hb
    have hc : Integrable (fun _ξ : Ξ => (L * η ^ 2 / 2) * (σ ^ 2 / m)) := integrable_const _
    have hi := integral_mono (hokernel t) (hab.add hc) (fun ξ => by
      simp only [Pi.add_apply]
      exact dsgd_independent_objective_one_step hW P hcomp hL hη.le hηL O
        (Q.state t ξ) (hind (Q.state t ξ)))
    simp only [Pi.add_apply] at hi
    rw [integral_add hab hc, integral_add ha hb,
      integral_sub (hobj t) ((hgrad t).const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hi
    rw [Q.transition t (fun X => P.F (networkMean X)) (hobj (t + 1)) (hokernel t)]
    exact hi
  have htel (N : ℕ) :
      (η / 2) * (∑ t ∈ Finset.range N, ∫ ξ, ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) ≤
        (∫ ξ, P.F (networkMean (Q.state 0 ξ))) - (∫ ξ, P.F (networkMean (Q.state N ξ))) +
          (η * L ^ 2 / 2) * (∑ t ∈ Finset.range N, ∫ ξ, networkConsensusError (Q.state t ξ)) +
          N * ((L * η ^ 2 / 2) * (σ ^ 2 / m)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [hstep N]
  have hTtel := htel T
  have hinit : (∫ ξ, P.F (networkMean (Q.state 0 ξ))) = P.F (networkMean Q.initial) := by
    simp [Q.initial_eq]
  have hlow := integral_mono (integrable_const f_star) (hobj T)
    (fun ξ => hlower (networkMean (Q.state T ξ)))
  simp only [integral_const, probReal_univ, one_smul] at hlow
  rw [hinit] at hTtel
  have hcsum := dsgd_consensus_sum_bound hW H P hcomp hhet O Q hsmall hcons hckernel T
  have hcsum' := mul_le_mul_of_nonneg_left hcsum (by positivity : 0 ≤ η * L ^ 2 / 2)
  have hcomb :
      (η / 2) * (∑ t ∈ Finset.range T, ∫ ξ, ‖P.gradF (networkMean (Q.state t ξ))‖ ^ 2) ≤
        (P.F (networkMean Q.initial) - f_star) +
          (η * L ^ 2 / 2) *
            (2 * networkConsensusError Q.initial / (1 - ρ) +
              T * (6 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2)) +
          T * ((L * η ^ 2 / 2) * (σ ^ 2 / m)) := by
    linarith
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.positive.ne'
  apply (div_le_iff₀ hTp).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < η / 2)).mp
  have hrhs :
      (η / 2) * ((2 * (P.F (networkMean Q.initial) - f_star) / (η * T) +
        L * η * σ ^ 2 / m +
        2 * L ^ 2 * networkConsensusError Q.initial / ((1 - ρ) * T) +
        6 * L ^ 2 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2) * T) =
      (P.F (networkMean Q.initial) - f_star) +
        (η * L ^ 2 / 2) *
          (2 * networkConsensusError Q.initial / (1 - ρ) +
            T * (6 * η ^ 2 * (σ ^ 2 + ζ ^ 2) / (1 - ρ) ^ 2)) +
        T * ((L * η ^ 2 / 2) * (σ ^ 2 / m)) := by
    field_simp
    ring
  rw [hrhs]
  exact hcomb

end LinearSpeedup

end StochasticDSGD
end OptLean4
