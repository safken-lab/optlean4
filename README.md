<p align="center">
  <img src="docs/assets/logo.jpeg" alt="OptLean4 logo" width="320" />
</p>

<p align="center">
  Formalized mathematical optimization in Lean 4, built directly on
  <a href="https://github.com/leanprover-community/mathlib4">Mathlib</a>.
</p>

<p align="center">
  <a href="https://safken-lab.github.io/optlean4/"><b>Documentation &amp; declaration index</b></a>
</p>

---

## Introduction

`optlean4` develops optimization definitions, algorithm trajectories, and convergence proofs over complete real inner product spaces using Mathlib's `HasGradientAt`, `HasFDerivAt`, convexity, and Bochner-integration APIs. The library currently spans 40 modules and 441 theorems across convex duality, nonsmooth/proximal splitting, primal–dual methods, deterministic and second-order methods, stochastic/variance-reduced optimization, online learning, concentration inequalities, Kurdyka–Łojasiewicz analysis, stochastic approximation, and decentralized SGD.

Every module compiles with `autoImplicit = false` and `warningAsError = true`, with no `sorry`, `admit`, or custom axioms (`#print axioms` on principal theorems depends only on `propext`, `Classical.choice`, and `Quot.sound`).

## Building

Install [elan](https://github.com/leanprover/elan), then download Mathlib's prebuilt cache and build:

```sh
git clone https://github.com/safken-lab/optlean4.git
cd optlean4
lake exe cache get
lake build
```

Toolchain and dependency revisions are pinned in `lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`) and `lake-manifest.json`. Always fetch the prebuilt cache rather than compiling Mathlib from source.

To depend on `optlean4` in another Lean 4 project (`lakefile.toml`):

```toml
[[require]]
name = "optlean4"
git = "https://github.com/safken-lab/optlean4.git"
rev = "main"
```

Minimal usage:

```lean
import OptLean4

#check OptLean4.gd_pl_linear_rate
#check OptLean4.fista_convex_rate
#check OptLean4.slater_strong_duality
#check OptLean4.admm_ergodic_rate
#check OptLean4.azuma_hoeffding_two_sided
#check OptLean4.dsgd_smooth_convergence_linear_speedup
```

## Modeling conventions

- **Algorithms and assumptions are separated from conclusions.** Process structures (`FilteredSGD`, `SAGAProcess`, `SVRGEpoch`, `DSGDProcess`, `ADMMProcess`, `FISTAProcess`, `AMSGradProcess`) state the actual iterate recursion and fresh-sample or optimality conditions; descent and convergence inequalities are proved from them.
- **Explicit integrability and admissibility.** Because Mathlib's Bochner integral returns `0` for non-integrable functions, stochastic theorems carry explicit integrability and moment hypotheses. Similarly, PL linear-rate theorems state nonnegative-contraction conditions (`μ ≤ L` or `μ * α ≤ 1`) explicitly.
- **Scope caveats.** Where a Lean theorem formalizes a Hilbert-space, finite-valued, or bounded-gradient specialization of a cited paper rather than its full extended-real or data-dependent version, the exact scope is recorded in [`docs/guides/mathematical-scope.md`](docs/guides/mathematical-scope.md).

## Modules

| Area | Modules | Key results |
| --- | --- | --- |
| Foundations | [`Basic`](OptLean4/Basic.lean), [`Oracle`](OptLean4/Oracle.lean), [`Tools/Recurrences`](OptLean4/Tools/Recurrences.lean), [`Tools/ConvexSmooth`](OptLean4/Tools/ConvexSmooth.lean) | Lipschitz gradients, strong convexity, PL, Baillon–Haddad cocoercivity, stochastic oracles, recurrences |
| Convex duality & monotone operators | [`Duality/Fenchel`](OptLean4/Duality/Fenchel.lean), [`Duality/Lagrange`](OptLean4/Duality/Lagrange.lean), [`Duality/Monotone`](OptLean4/Duality/Monotone.lean) | Fenchel–Moreau biconjugacy, `(f □ g)* = f* + g*`, Slater strong duality & KKT necessity, resolvents & Douglas–Rachford |
| Nonsmooth & primal–dual | [`Nonsmooth/Proximal`](OptLean4/Nonsmooth/Proximal.lean), [`PrimalDual/ChambollePock`](OptLean4/PrimalDual/ChambollePock.lean), [`PrimalDual/ADMM`](OptLean4/PrimalDual/ADMM.lean) | Moreau envelope `1/λ`-smoothness, ISTA `O(1/T)`, FISTA `O(1/(t+1)²)`, PDHG & two-block ADMM ergodic `O(1/T)` |
| Deterministic & constrained | [`Deterministic/GradDescent`](OptLean4/Deterministic/GradDescent.lean), [`Deterministic/LineSearchBFGS`](OptLean4/Deterministic/LineSearchBFGS.lean), [`Accelerated/Nesterov`](OptLean4/Accelerated/Nesterov.lean), [`Constrained/FrankWolfe`](OptLean4/Constrained/FrankWolfe.lean), [`Constrained/ProjectedVI`](OptLean4/Constrained/ProjectedVI.lean), [`Minimax/Extragradient`](OptLean4/Minimax/Extragradient.lean) | GD rates, Armijo line search, Hilbert-space BFGS, trust-region Cauchy decrease, Nesterov acceleration, Frank–Wolfe, projected GD/VI & extragradient |
| Second-order | [`SecondOrder/SelfConcordant`](OptLean4/SecondOrder/SelfConcordant.lean), [`SecondOrder/CubicNewton`](OptLean4/SecondOrder/CubicNewton.lean) | Damped & local quadratic self-concordant Newton, cubic-regularized Newton `O(ε^(-3/2))` complexity |
| Stochastic & concentration | [`Stochastic/SGD`](OptLean4/Stochastic/SGD.lean), [`Stochastic/Trajectory`](OptLean4/Stochastic/Trajectory.lean), [`Stochastic/SGDRates`](OptLean4/Stochastic/SGDRates.lean), [`Stochastic/Concentration`](OptLean4/Stochastic/Concentration.lean) | Filtered SGD trajectories, nonconvex `O(1/√T)` & PL `O(1/T)` rates, minibatch variance reduction, Azuma–Hoeffding |
| Finite-sum variance reduction | [`FiniteSum/Basic`](OptLean4/FiniteSum/Basic.lean), [`FiniteSum/SVRG`](OptLean4/FiniteSum/SVRG.lean), [`FiniteSum/SAGA`](OptLean4/FiniteSum/SAGA.lean), [`FiniteSum/SARAH`](OptLean4/FiniteSum/SARAH.lean) | Multi-epoch SVRG & SAGA geometric convergence, nonconvex SARAH/SPIDER epoch stationarity |
| Mirror, online, adaptive & robust | [`Geometry/Bregman`](OptLean4/Geometry/Bregman.lean), [`MirrorDescent/SMD`](OptLean4/MirrorDescent/SMD.lean), [`Online/FTRL`](OptLean4/Online/FTRL.lean), [`Adaptive/Momentum`](OptLean4/Adaptive/Momentum.lean), [`Adaptive/AdaGrad`](OptLean4/Adaptive/AdaGrad.lean), [`Adaptive/Adam`](OptLean4/Adaptive/Adam.lean), [`Robust/ClippedSGD`](OptLean4/Robust/ClippedSGD.lean), [`Robust/HeavyTailed`](OptLean4/Robust/HeavyTailed.lean) | Bregman mirror descent, FTRL `O(√T)` regret, heavy ball, projected AdaGrad & AMSGrad, clipped SGD, central `p`-th moment & `(L₀, L₁)`-smoothness |
| Nonconvex KL, SA & distributed | [`NonConvex/KurdykaLojasiewicz`](OptLean4/NonConvex/KurdykaLojasiewicz.lean), [`StochasticApproximation/RobbinsSiegmund`](OptLean4/StochasticApproximation/RobbinsSiegmund.lean), [`StochasticApproximation/SA`](OptLean4/StochasticApproximation/SA.lean), [`StochasticApproximation/TwoTimescale`](OptLean4/StochasticApproximation/TwoTimescale.lean), [`Distributed/DecentralizedSGD`](OptLean4/Distributed/DecentralizedSGD.lean), [`Papers/Bridge`](OptLean4/Papers/Bridge.lean) | KL finite length & `θ = 1/2` linear rate, a.s. Robbins–Siegmund, Robbins–Monro & two-timescale SA, DSGD with `1/m` linear speedup, reusable step schedules |

All modules are re-exported from [`OptLean4.lean`](OptLean4.lean).

## Documentation and references

- [`docs/guides/getting-started.md`](docs/guides/getting-started.md) — toolchain setup, cache workflow, and build gates
- [`docs/guides/architecture.md`](docs/guides/architecture.md) — module layout and shared interfaces
- [`docs/guides/mathematical-scope.md`](docs/guides/mathematical-scope.md) — theorem scope notes and axiom audit
- [`docs/guides/audit-history.md`](docs/guides/audit-history.md) — detailed phase-by-phase specification audit and theorem inventory
- [`papers/README.md`](papers/README.md) & [`papers/references.bib`](papers/references.bib) — bibliography and mapping from source publications to Lean declarations

## Citation

If you use `optlean4` in research or formalization work, you can cite it as:

```bibtex
@software{optlean4,
  title   = {OptLean4: Mathematical Optimization in Lean 4},
  author  = {{S{\"a}fken Lab}},
  url     = {https://github.com/safken-lab/optlean4},
  license = {Apache-2.0}
}
```

## License

Apache License 2.0. See [LICENSE](LICENSE).
