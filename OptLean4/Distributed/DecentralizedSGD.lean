module

public import OptLean4.FiniteSum.Basic
public import OptLean4.Adaptive.Momentum
public import OptLean4.StochasticApproximation.RobbinsSiegmund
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
end OptLean4
