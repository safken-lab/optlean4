# Mathematical Scope, Honest Caveats & Verification Audit

OptLean4 prioritizes **faithful mathematical statements** over inflated theorem counts. Every theorem states its exact domain, integrability, and parameter-admissibility assumptions.

## Verification Status

- **40 source modules**, **441 public theorems**, **142 public definitions/structures**.
- Full `lake build`: passes with `autoImplicit = false` and `warningAsError = true`.
- Proof-gap scan (`sorry`, `axiom`, `admit`): **0 matches**.
- `#print axioms` audit on principal theorems: strictly `[propext, Classical.choice, Quot.sound]`.

## Key Mathematical Scope Notes

1. **Real-valued conjugates & dual infima** (`Duality.Fenchel`, `Duality.Lagrange`):
   - Conjugates and dual functions take values in `ℝ` with explicit `BddAbove` / `BddBelow` finiteness hypotheses (no extended-real `EReal` framework yet).
   - `slater_strong_duality` and `slater_kkt_necessity` cover finitely many convex inequality constraints under Slater's strict feasibility condition via Hahn–Banach separation.
2. **Proximal, FISTA, ADMM & Monotone Splitting** (`Nonsmooth.Proximal`, `PrimalDual.ADMM`, `Duality.Monotone`):
   - Exact proximal/resolvent steps are certified via their first-order variational/subgradient characterization (`IsProxStep`, `IsResolvent`); universal existence of resolvents (Minty's surjectivity theorem) is not assumed or claimed.
3. **Variance Reduction** (`FiniteSum.SAGA`, `FiniteSum.SVRG`, `FiniteSum.SARAH`):
   - SAGA covers smooth strongly convex objectives (`L * γ ≤ 1/8`), not composite proximal SAGA or its sharpest constants.
   - SVRG proves multi-epoch geometric contraction using Johnson–Zhang's paper factor.
   - SARAH proves the nonconvex epoch stationarity bound under `L * η + m * L² * η² ≤ 1`.
4. **Robust & Heavy-Tailed Optimization** (`Robust.HeavyTailed`, `Robust.ClippedSGD`):
   - `HeavyTailed.lean` defines bounded central `p`-th moments (`1 < p ≤ 2`) and symmetric max-norm `(L₀, L₁)`-smoothness with a local FTC descent lemma under `L₁ * ‖y - x‖ ≤ 1/2`.
   - `ClippedSGD.lean` proves multi-step stationarity bounds under finite variance (`p = 2`) and the half-threshold gradient condition `‖g(X_k)‖ ≤ lam_k / 2`; it does not claim a `p < 2` or high-probability clipped-SGD convergence theorem.
5. **Decentralized SGD** (`Distributed.DecentralizedSGD`):
   - `ρ` denotes the product-`ℓ²` norm contraction factor (`0 ≤ ρ < 1`), not a squared spectral norm.
   - `dsgd_smooth_convergence` holds without cross-node independence (sampling term `L * η * σ²`); `dsgd_smooth_convergence_linear_speedup` explicitly requires `iIndepFun` across nodes to derive the `1 / m` speedup term `L * η * σ² / m`.
6. **Adaptive Methods** (`Adaptive.AdaGrad`, `Adaptive.Adam`):
   - `Adaptive.Adam` formalizes projected **AMSGrad** (not vanilla Adam) with bounded-gradient constants rather than data-dependent bounds.
7. **Second-Order Methods** (`SecondOrder.SelfConcordant`, `SecondOrder.CubicNewton`, `Deterministic.LineSearchBFGS`):
   - Self-concordance uses explicit Hessian-comparison hypotheses (no third-derivative equivalence proof).
   - Cubic Newton proves the global `O(ε^(-3/2))` first-order complexity assuming exact cubic-model minimizers (`IsCubicStep`).
   - BFGS proves symmetry, exact secant equation, and positive-definiteness preservation in Hilbert space (local superlinear convergence is future work).
