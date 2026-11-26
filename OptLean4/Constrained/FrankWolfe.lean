module

public import OptLean4.Tools.ConvexSmooth
import Mathlib.Tactic

/-! # Frank–Wolfe with an exact linear minimization oracle

The diameter-only rate starts at iteration one: the initial objective gap can
be arbitrarily large even for a linear objective on a fixed bounded interval.
-/

@[expose] public section
namespace OptLean4
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Frank–Wolfe dual gap over a specified feasible set. -/
noncomputable def fwGap (g : E → E) (C : Set E) (x : E) : ℝ :=
  sSup (Set.range (fun s : C => inner ℝ (g x) (x - s.1)))

/-- An exact feasible linear minimization oracle; this is an algorithmic condition, not a rate. -/
def IsFWOracle (C : Set E) (g : E → E) (x s : E) : Prop :=
  s ∈ C ∧ ∀ z ∈ C, inner ℝ (g x) (s - x) ≤ inner ℝ (g x) (z - x)

/-- The convex-combination Frank–Wolfe update. -/
def fwStep (x s : E) (γ : ℝ) : E := (1 - γ) • x + γ • s

/-- The standard zero-based Frank–Wolfe step schedule. -/
noncomputable def fwStepSize (k : ℕ) : ℝ := 2 / (k + 2)

/-- Every scheduled Frank–Wolfe step is positive and at most one. -/
theorem fwStepSize_bounds (k : ℕ) : 0 < fwStepSize k ∧ fwStepSize k ≤ 1 := by
  have hp : 0 < (k : ℝ) + 2 := by positivity
  refine ⟨div_pos (by norm_num) hp, ?_⟩
  exact (div_le_one hp).mpr (by have := Nat.cast_nonneg (α := ℝ) k; linarith)

/-- An exact oracle attains the supremum defining the gap and supplies its boundedness. -/
theorem fwGap_eq_oracle {C : Set E} {g : E → E} {x s : E} (hs : IsFWOracle C g x s) :
    fwGap g C x = inner ℝ (g x) (x - s) := by
  let : Nonempty C := ⟨⟨s, hs.1⟩⟩
  have hu : ∀ z : C, inner ℝ (g x) (x - z.1) ≤ inner ℝ (g x) (x - s) := by
    intro z
    have hh := hs.2 z.1 z.2
    simp only [inner_sub_right] at hh ⊢
    linarith
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hu z)
  · exact le_csSup ⟨_, by rintro _ ⟨z, rfl⟩; exact hu z⟩ (Set.mem_range_self (⟨s, hs.1⟩ : C))

variable [CompleteSpace E]

/-- The Frank–Wolfe gap bounds the objective gap against any feasible comparator. -/
theorem fwGap_bounds_objective {f : E → ℝ} {g : E → E} {C : Set E}
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    {x s z : E} (hs : IsFWOracle C g x s) (hz : z ∈ C) : f x - f z ≤ fwGap g C x := by
  rw [fwGap_eq_oracle hs]
  have ho := hs.2 z hz
  have hf := convex_gradient_support hc hg x z
  simp only [inner_sub_right] at ho hf ⊢
  linarith

/-- Smoothness gives the Frank–Wolfe one-step descent inequality with an explicit squared diameter. -/
theorem frank_wolfe_one_step {f : E → ℝ} {g : E → E} {L γ D₂ : ℝ}
    (h : HasLipschitzGradient f g L) (x s : E) (hD : ‖s - x‖ ^ 2 ≤ D₂) :
    f (fwStep x s γ) ≤ f x + γ * inner ℝ (g x) (s - x) + (L * γ ^ 2 / 2) * D₂ := by
  have hd := descent_lemma h x (fwStep x s γ)
  have heq : fwStep x s γ - x = γ • (s - x) := by dsimp [fwStep]; module
  rw [heq, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hd
  have hm := mul_le_mul_of_nonneg_left hD (show 0 ≤ L * γ ^ 2 / 2 by positivity [h.1])
  nlinarith

/-- Actual iterates and exact oracle calls for the prescribed Frank–Wolfe schedule. -/
structure FrankWolfeProcess (C : Set E) (g : E → E) where
  /-- Primal iterates. -/
  X : ℕ → E
  /-- Linear minimization oracle outputs. -/
  S : ℕ → E
  /-- The initial point is feasible. -/
  initial_feasible : X 0 ∈ C
  /-- Each oracle call solves the linear subproblem. -/
  oracle : ∀ k, IsFWOracle C g (X k) (S k)
  /-- The actual scheduled update. -/
  step : ∀ k, X (k + 1) = fwStep (X k) (S k) (fwStepSize k)

omit [CompleteSpace E] in
/-- Convexity of the feasible set preserves feasibility of every Frank–Wolfe iterate. -/
theorem FrankWolfeProcess.feasible {C : Set E} {g : E → E}
    (P : FrankWolfeProcess C g) (hC : Convex ℝ C) (k : ℕ) : P.X k ∈ C := by
  induction k with
  | zero => exact P.initial_feasible
  | succ k ih =>
    rw [P.step]
    exact hC ih (P.oracle k).1 (sub_nonneg.mpr (fwStepSize_bounds k).2)
      (fwStepSize_bounds k).1.le (by ring)

/-- Convexity and the linear oracle give the objective-gap recurrence from the actual updates. -/
theorem FrankWolfeProcess.gap_step {C : Set E} {f : E → ℝ} {g : E → E} {L D₂ : ℝ}
    (P : FrankWolfeProcess C g) (hC : Convex ℝ C) (hc : ConvexOn ℝ Set.univ f)
    (h : HasLipschitzGradient f g L)
    (hD : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ^ 2 ≤ D₂) (z : E) (hz : z ∈ C) (k : ℕ) :
    f (P.X (k + 1)) - f z ≤ (1 - fwStepSize k) * (f (P.X k) - f z) +
      (L * (fwStepSize k) ^ 2 / 2) * D₂ := by
  rw [P.step]
  have hd := frank_wolfe_one_step h (P.X k) (P.S k)
    (hD _ (P.oracle k).1 _ (P.feasible hC k)) (γ := fwStepSize k)
  have hs := convex_gradient_support hc h.2.1 (P.X k) z
  have ho := (P.oracle k).2 z hz
  have hm := mul_le_mul_of_nonneg_left (show inner ℝ (g (P.X k)) (P.S k - P.X k) ≤ f z - f (P.X k) by linarith)
    (fwStepSize_bounds k).1.le
  nlinarith

/-- The classical diameter-only rate holds after at least one exact Frank–Wolfe step. -/
theorem frank_wolfe_rate {C : Set E} {f : E → ℝ} {g : E → E} {L D₂ : ℝ}
    (P : FrankWolfeProcess C g) (hC : Convex ℝ C) (hc : ConvexOn ℝ Set.univ f)
    (h : HasLipschitzGradient f g L)
    (hD : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ^ 2 ≤ D₂) (z : E) (hz : z ∈ C)
    {t : ℕ} (ht : 0 < t) : f (P.X t) - f z ≤ 2 * L * D₂ / (t + 2) := by
  have hD0 : 0 ≤ D₂ := by simpa using hD z hz z hz
  have hB : 0 ≤ L * D₂ := mul_nonneg h.1 hD0
  have hb : ∀ k : ℕ, f (P.X (k + 1)) - f z ≤ 2 * L * D₂ / (k + 3) := by
    intro k
    induction k with
    | zero =>
      have hs := P.gap_step hC hc h hD z hz 0
      norm_num [fwStepSize] at hs ⊢
      nlinarith
    | succ k ih =>
      have hs := P.gap_step hC hc h hD z hz (k + 1)
      have hm := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (fwStepSize_bounds (k + 1)).2)
      have hp : 0 < (k : ℝ) + 3 := by positivity
      have hq : 0 < (k : ℝ) + 4 := by positivity
      have heq : (1 - fwStepSize (k + 1)) * (2 * L * D₂ / (k + 3)) +
          (L * (fwStepSize (k + 1)) ^ 2 / 2) * D₂ =
          (2 * L * D₂ * (k + 2)) / ((k : ℝ) + 3) ^ 2 := by
        simp only [fwStepSize, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      have hnum : (2 * L * D₂ * (k + 2)) / ((k : ℝ) + 3) ^ 2 ≤
          2 * L * D₂ / (k + 4) := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hp) hq).mpr
        nlinarith
      simp only [Nat.cast_add, Nat.cast_one] at ⊢
      have heq' : (k : ℝ) + 1 + 3 = k + 4 := by ring
      rw [heq']
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  convert hb k using 1; norm_num [Nat.succ_eq_add_one, add_assoc]

end OptLean4
