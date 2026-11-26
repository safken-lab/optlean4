# OptLean4 Architecture & Design Principles

## Ambient Space & Core Predicates

OptLean4 works on a complete real inner product space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`), uniformly covering both finite-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin d)`) and infinite-dimensional Hilbert spaces.

Core analytic predicates in `OptLean4.Basic` and `OptLean4.Duality.Fenchel`:

- `HasLipschitzGradient f g L` — actual `HasGradientAt f (g x) x` plus global `L`-Lipschitz continuity of `g`.
- `IsStrongConvexWithGrad f g μ` — global supporting-quadratic inequality, with proved bridges to Mathlib's `ConvexOn` and `StrongConvexOn`.
- `SatisfiesPL f g f_star μ` — Polyak–Łojasiewicz condition relative to an explicit reference value `f_star`.
- `IsSubgradient f g x` — global supporting subgradient inequality.
- `IsProxStep f τ u v` / `IsResolvent A γ u v` — exact proximal and monotone-operator resolvent certificates.
- `IsProjection K x p` — variational Euclidean projection characterization.

## Probability & Trajectory Interfaces

To avoid unsound substitution of correlated iterates into pointwise oracle laws or hiding missing integrability inside Lean's totalized Bochner integral, OptLean4 uses two clean stochastic patterns:

1. **Filtered Martingale-Difference Processes** (`FilteredSGD`, `FilteredSMD`, `SAProcess`, `TwoTimescaleSA`, `azuma_hoeffding`):
   - Built on Mathlib's `Filtration ℕ` and Bochner conditional expectation `volume[· | F k]`.
   - Adaptedness, integrability, conditional unbiasedness, and conditional variance bounds are explicit fields.
2. **Fresh-Sample Markov Transition Processes** (`SGDProcess`, `SAGAProcess`, `SVRGEpoch`, `SVRGMultiEpoch`, `ClippedSGDProcess`, `DSGDProcess`, `SARAHEpoch`):
   - Separate the trajectory space `Ξ` from the fresh-noise space `Ω` (or uniform finite index `Fin n`).
   - Record the actual pathwise update equation alongside a transition identity for arbitrary integrable test functions `φ`.
   - Never embed a convergence or descent inequality in a process structure.

## Module Organization (40 Modules)

- **Core & Tools**: `Basic`, `Oracle`, `Tools.Recurrences`, `Tools.ConvexSmooth`, `Geometry.Bregman`, `Papers.Bridge`
- **Deterministic & Second-Order**: `Deterministic.GradDescent`, `Deterministic.LineSearchBFGS`, `Accelerated.Nesterov`, `SecondOrder.SelfConcordant`, `SecondOrder.CubicNewton`
- **Convex Duality, Nonsmooth & Constrained**: `Duality.Fenchel`, `Duality.Lagrange`, `Duality.Monotone`, `Nonsmooth.Proximal`, `Constrained.FrankWolfe`, `Constrained.ProjectedVI`, `PrimalDual.ChambollePock`, `PrimalDual.ADMM`, `Minimax.Extragradient`
- **Stochastic, Online & Adaptive**: `Stochastic.SGD`, `Stochastic.Trajectory`, `Stochastic.SGDRates`, `Stochastic.Concentration`, `MirrorDescent.SMD`, `Online.FTRL`, `Adaptive.Momentum`, `Adaptive.AdaGrad`, `Adaptive.Adam`, `Robust.ClippedSGD`, `Robust.HeavyTailed`
- **Finite-Sum, Distributed, SA & Nonconvex**: `FiniteSum.Basic`, `FiniteSum.SVRG`, `FiniteSum.SAGA`, `FiniteSum.SARAH`, `Distributed.DecentralizedSGD`, `StochasticApproximation.RobbinsSiegmund`, `StochasticApproximation.SA`, `StochasticApproximation.TwoTimescale`, `NonConvex.KurdykaLojasiewicz`
