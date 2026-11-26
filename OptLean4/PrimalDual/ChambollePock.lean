module

public import OptLean4.Duality.Fenchel
public import OptLean4.Adaptive.AdaGrad
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! # Primal-first Chambolle–Pock with exact proximal steps -/

@[expose] public section
namespace OptLean4
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact proximal optimality: the scaled proximal residual is a subgradient. -/
def IsProxStep (f : E → ℝ) (τ : ℝ) (u v : E) : Prop :=
  IsSubgradient f ((1 / τ) • (u - v)) v

/-- Proximal optimality gives the comparator inequality used in splitting methods. -/
theorem IsProxStep.comparator {f : E → ℝ} {τ : ℝ} {u v : E}
    (h : IsProxStep f τ u v) (z : E) :
    f v - f z ≤ (1 / τ) * inner ℝ (u - v) (v - z) := by
  have hh := h z
  change f v + inner ℝ ((1 / τ) • (u - v)) (z - v) ≤ f z at hh
  rw [real_inner_smul_left, ← neg_sub v z, inner_neg_right] at hh
  linarith

/-- The proximal certificate implies minimization of the actual quadratic-regularized objective. -/
theorem IsProxStep.minimizes {f : E → ℝ} {τ : ℝ} {u v : E}
    (h : IsProxStep f τ u v) (hτ : 0 < τ) (z : E) :
    f v + ‖v - u‖ ^ 2 / (2 * τ) ≤ f z + ‖z - u‖ ^ 2 / (2 * τ) := by
  have hh := mul_le_mul_of_nonneg_left (h.comparator z) hτ.le
  have he : τ * ((1 / τ) * inner ℝ (u - v) (v - z)) =
      inner ℝ (u - v) (v - z) := by field_simp
  rw [he] at hh
  have hn := sq_nonneg ‖v - z‖
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm u v, real_inner_comm u z] at hh hn ⊢
  apply (le_of_mul_le_mul_left (a := 2 * τ) ?_ (by positivity))
  field_simp
  nlinarith

/-- Saddle-point gap against a fixed primal-dual comparator. -/
noncomputable def pdhgGap (g : E → ℝ) (hstar : F → ℝ) (K : E →L[ℝ] F)
    (z : E) (w : F) (s : E × F) : ℝ :=
  g s.1 - g z + hstar s.2 - hstar w + inner ℝ (K s.1) w - inner ℝ (K z) s.2

/-- The positive block-metric energy for the primal-first update order. -/
noncomputable def pdhgEnergy (K : E →L[ℝ] F) (τ σ : ℝ) (u : E) (v : F) : ℝ :=
  ‖u‖ ^ 2 / (2 * τ) + ‖v‖ ^ 2 / (2 * σ) - inner ℝ (K u) v

/-- The step-size stability condition makes the block energy nonnegative. -/
theorem pdhgEnergy_nonneg (K : E →L[ℝ] F) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstable : τ * σ * ‖K‖ ^ 2 ≤ 1) (u : E) (v : F) :
    0 ≤ pdhgEnergy K τ σ u v := by
  have hi : inner ℝ (K u) v ≤ ‖K‖ * ‖u‖ * ‖v‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg v))
  have hb := mul_le_mul_of_nonneg_right hstable (sq_nonneg ‖u‖)
  have hb' := mul_le_mul_of_nonneg_left hb hσ.le
  have hy := mul_nonneg hτ.le (sq_nonneg (σ * ‖K‖ * ‖u‖ - ‖v‖))
  have hi' := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * τ * σ by positivity)
  apply le_of_mul_le_mul_left (a := 2 * τ * σ) ?_ (by positivity)
  rw [mul_zero]
  dsimp [pdhgEnergy]
  have he : (2 * τ * σ) *
      (‖u‖ ^ 2 / (2 * τ) + ‖v‖ ^ 2 / (2 * σ) - inner ℝ (K u) v) =
      σ * ‖u‖ ^ 2 + τ * ‖v‖ ^ 2 - 2 * τ * σ * inner ℝ (K u) v := by
    field_simp
  rw [he]
  nlinarith only [hb', hy, hi']

/-- The exact block-metric polarization identity underlying the PDHG telescope. -/
theorem pdhg_energy_identity (K : E →L[ℝ] F) {τ σ : ℝ}
    (hτ : τ ≠ 0) (hσ : σ ≠ 0) (x x' z : E) (y y' w : F) :
    (1 / τ) * inner ℝ (x - x') (x' - z) +
      (1 / σ) * inner ℝ (y - y') (y' - w) +
      inner ℝ (K (x' - z)) (y' - y) + inner ℝ (K (x' - x)) (y' - w) =
    pdhgEnergy K τ σ (x - z) (y - w) - pdhgEnergy K τ σ (x' - z) (y' - w) -
      pdhgEnergy K τ σ (x' - x) (y' - y) := by
  simp only [pdhgEnergy, norm_sub_sq_real, map_sub, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x' x, real_inner_comm y' y]
  field_simp
  ring

variable [CompleteSpace E] [CompleteSpace F]

/-- A primal-first PDHG trajectory with extrapolation one and exact proximal optimality. -/
structure PDHGProcess (g : E → ℝ) (hstar : F → ℝ) (K : E →L[ℝ] F) (τ σ : ℝ) where
  /-- Primal iterates. -/
  X : ℕ → E
  /-- Dual iterates. -/
  Y : ℕ → F
  /-- Exact primal proximal step using the previous dual iterate. -/
  primal_step : ∀ k, IsProxStep g τ (X k - τ • K.adjoint (Y k)) (X (k + 1))
  /-- Exact dual proximal step using the extrapolated new primal iterate. -/
  dual_step : ∀ k, IsProxStep hstar σ
    (Y k + σ • K (X (k + 1) + (X (k + 1) - X k))) (Y (k + 1))

/-- Proximal supports derive the one-step energy inequality, including its nonnegative remainder. -/
theorem PDHGProcess.energy_step {g : E → ℝ} {hstar : F → ℝ} {K : E →L[ℝ] F}
    {τ σ : ℝ} (p : PDHGProcess g hstar K τ σ) (hτ : 0 < τ) (hσ : 0 < σ)
    (k : ℕ) (z : E) (w : F) :
    pdhgGap g hstar K z w (p.X (k + 1), p.Y (k + 1)) ≤
      pdhgEnergy K τ σ (p.X k - z) (p.Y k - w) -
        pdhgEnergy K τ σ (p.X (k + 1) - z) (p.Y (k + 1) - w) -
        pdhgEnergy K τ σ (p.X (k + 1) - p.X k) (p.Y (k + 1) - p.Y k) := by
  have hx := (p.primal_step k).comparator z
  have hy := (p.dual_step k).comparator w
  have hex : (1 / τ) * inner ℝ
      (p.X k - τ • K.adjoint (p.Y k) - p.X (k + 1)) (p.X (k + 1) - z) =
      (1 / τ) * inner ℝ (p.X k - p.X (k + 1)) (p.X (k + 1) - z) -
      inner ℝ (K (p.X (k + 1) - z)) (p.Y k) := by
    simp only [inner_sub_left, real_inner_smul_left, K.adjoint_inner_left]
    rw [real_inner_comm (p.Y k)]
    field_simp
    ring
  have hey : (1 / σ) * inner ℝ
      (p.Y k + σ • K (p.X (k + 1) + (p.X (k + 1) - p.X k)) - p.Y (k + 1))
      (p.Y (k + 1) - w) =
      (1 / σ) * inner ℝ (p.Y k - p.Y (k + 1)) (p.Y (k + 1) - w) +
      inner ℝ (K (p.X (k + 1) + (p.X (k + 1) - p.X k))) (p.Y (k + 1) - w) := by
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    field_simp
    ring
  rw [hex] at hx
  rw [hey] at hy
  rw [← pdhg_energy_identity K hτ.ne' hσ.ne']
  dsimp [pdhgGap]
  simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_sub_right] at hx hy ⊢
  linarith

/-- Stable PDHG updates telescope to a finite cumulative comparator gap. -/
theorem PDHGProcess.gap_sum {g : E → ℝ} {hstar : F → ℝ} {K : E →L[ℝ] F}
    {τ σ : ℝ} (p : PDHGProcess g hstar K τ σ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstable : τ * σ * ‖K‖ ^ 2 < 1) (T : ℕ) (z : E) (w : F) :
    (∑ k ∈ Finset.range T, pdhgGap g hstar K z w (p.X (k + 1), p.Y (k + 1))) ≤
      pdhgEnergy K τ σ (p.X 0 - z) (p.Y 0 - w) := by
  have hb : ∀ t, (∑ k ∈ Finset.range t,
      pdhgGap g hstar K z w (p.X (k + 1), p.Y (k + 1))) ≤
      pdhgEnergy K τ σ (p.X 0 - z) (p.Y 0 - w) -
        pdhgEnergy K τ σ (p.X t - z) (p.Y t - w) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hh := p.energy_step hτ hσ t z w
      have hn := pdhgEnergy_nonneg K hτ hσ hstable.le
        (p.X (t + 1) - p.X t) (p.Y (t + 1) - p.Y t)
      linarith
  have hn := pdhgEnergy_nonneg K hτ hσ hstable.le (p.X T - z) (p.Y T - w)
  linarith [hb T]

omit [CompleteSpace E] [CompleteSpace F] in
/-- For fixed comparators the saddle gap is jointly convex in the primal-dual output. -/
theorem pdhgGap_convex {g : E → ℝ} {hstar : F → ℝ} (K : E →L[ℝ] F)
    (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ hstar) (z : E) (w : F) :
    ConvexOn ℝ Set.univ (pdhgGap g hstar K z w) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h₁ := hg.2 (Set.mem_univ x.1) (Set.mem_univ y.1) ha hb hab
  have h₂ := hh.2 (Set.mem_univ x.2) (Set.mem_univ y.2) ha hb hab
  have h₃ : a * (g z + hstar w) + b * (g z + hstar w) = g z + hstar w := by
    rw [← add_mul, hab, one_mul]
  change g (a • x.1 + b • y.1) - g z + hstar (a • x.2 + b • y.2) - hstar w +
    inner ℝ (K (a • x.1 + b • y.1)) w - inner ℝ (K z) (a • x.2 + b • y.2) ≤
    a * pdhgGap g hstar K z w x + b * pdhgGap g hstar K z w y
  simp only [pdhgGap,
    map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    inner_smul_right, smul_eq_mul] at h₁ h₂ ⊢
  linarith

/-- Averaged PDHG outputs have an inverse-time saddle gap against every fixed comparator. -/
theorem chambolle_pock_ergodic_rate {g : E → ℝ} {hstar : F → ℝ} {K : E →L[ℝ] F}
    {τ σ : ℝ} (p : PDHGProcess g hstar K τ σ)
    (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ hstar)
    (hτ : 0 < τ) (hσ : 0 < σ) (hstable : τ * σ * ‖K‖ ^ 2 < 1)
    {T : ℕ} (hT : 0 < T) (z : E) (w : F) :
    pdhgGap g hstar K z w (ergodicAverage (fun k => (p.X (k + 1), p.Y (k + 1))) T) ≤
      pdhgEnergy K τ σ (p.X 0 - z) (p.Y 0 - w) / T := by
  have hz : pdhgGap g hstar K z w (z, w) = 0 := by simp [pdhgGap]
  have hb := p.gap_sum hτ hσ hstable T z w
  have hr := convex_regret_to_rate (pdhgGap_convex K hg hh z w)
    (fun k => (p.X (k + 1), p.Y (k + 1))) (z, w) hT (by simpa [hz] using hb)
  simpa [hz] using hr

end OptLean4
