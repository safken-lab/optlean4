# optlean4

Mathematical optimization in Lean 4, built directly on
[Mathlib](https://github.com/leanprover-community/mathlib4). Apache-2.0 licensed.

## Build

Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get
lake build
```

`lean-toolchain` and `lake-manifest.json` pin the compatible Lean and Mathlib
versions. Download Mathlib's prebuilt cache before building; do not build
Mathlib from source. No third-party optimization library is used.

## Mathematical scope

The ambient space is a complete real inner product space, allowing both
finite-dimensional Euclidean optimization and Hilbert-space applications.
Gradients use Mathlib's `HasGradientAt`; expectations use Bochner integrals.

The PL inequality alone does not assert that the reference value is a minimum.
Linear-rate results therefore state a nonnegative-contraction hypothesis
explicitly (`μ ≤ L` or `μ * α ≤ 1`). For example, `f = 0`, `g = 0`,
`f_star = 1`, `L = 1`, and `μ = 3` satisfy the specified smoothness and PL
predicates, but the proposed unrestricted deterministic rate fails at `k = 2`:
it would assert `-1 ≤ -4`.

Stochastic multi-step results must additionally specify fresh-sample transition
laws and integrability; pointwise unbiasedness at deterministic inputs alone
does not justify substituting an iterate correlated with its oracle noise.

## Modules

| Module | Contents |
| --- | --- |
| `OptLean4.Basic` | Lipschitz gradients, supporting-quadratic convexity, PL, admissible steps, geometric recurrences, and bridges to Mathlib convexity |
| `OptLean4.Oracle` | Exact and stochastic gradient oracles; variance integrability and second-moment decomposition |
| `OptLean4.Deterministic.GradDescent` | FTC descent lemma, one-step decrease, convex last-iterate rate, PL and strongly convex linear rates |
| `OptLean4.Stochastic.SGD` | Objective integrability, expected descent, fresh-sample processes, PL/strongly convex noise-ball rates, convex average-gap bound |
| `OptLean4.Tools.Recurrences` | Geometric forcing bounds, explicit inverse-time recurrence constants, positive-weight minimum bounds |
| `OptLean4.Tools.ConvexSmooth` | Native convex gradient support, gradient monotonicity, convex-smooth interpolation, Baillon–Haddad cocoercivity |
| `OptLean4.Stochastic.Trajectory` | Measurable sampled recursion, filtered conditional oracles, tower-property descent, independent minibatch variance reduction |
| `OptLean4.Stochastic.SGDRates` | Weighted nonconvex stationarity, explicit horizon-tuned rate, PL inverse-time rate, Jensen-based convex weighted-average rate |
| `OptLean4.FiniteSum.Basic` | Certified component objectives, differentiation and smoothness of averages, variance decomposition, control-variate and gradient-gap bounds |
| `OptLean4.FiniteSum.SVRG` | Unbiased estimator, `4L` second-moment bound, distance progress, sampled epoch interface, paper factor, strict contraction and product-space output |
| `OptLean4.FiniteSum.SAGA` | Iterate/table state, table refresh update, unbiased estimator, objective-gap plus table-error second-moment bound |
| `OptLean4.Geometry.Bregman` | Diagonal, nonnegativity, Euclidean and three-point identities, strong-convexity lower bound, relative smoothness |
| `OptLean4.MirrorDescent.SMD` | Variational mirror update, one-step Bregman progress, filtered stochastic process, feasible weighted averages, explicit ergodic rates |
| `OptLean4.Adaptive.Momentum` | Heavy-ball update and Lyapunov decrease with coefficient `β/(2α)` |
| `OptLean4.Adaptive.AdaGrad` | Scalar adaptive sum, weighted metric telescoping, unprojected and box-projected updates, adaptive regret and explicit bounded-gradient rates |
| `OptLean4.Adaptive.Adam` | Projected AMSGrad process, paper-compatible schedules, moment invariants, weighted effective-step sum, online regret, feasible averages and static convergence |
| `OptLean4.Robust.ClippedSGD` | Radial clipping, norm cap, measurability and integrability, finite-variance bias/second-moment bounds, expected clipped descent |
| `OptLean4.Minimax.Extragradient` | Monotone/Lipschitz operators, two-evaluation update, distance decrease, comparator VI rate and bounded-test-set supremum gap |
| `OptLean4.Duality.Fenchel` | Finite-valued conjugates, Fenchel–Young inequality and subgradient equivalence, conjugate convexity, squared-norm conjugate witness |
| `OptLean4.Duality.Lagrange` | Real-valued dual infima, weak duality, KKT stationarity and primal-dual optimality certificates |
| `OptLean4.Accelerated.Nesterov` | Recursive coupled updates, convex quadratic rate, strongly convex energy contraction and geometric rate |
| `OptLean4.Constrained.FrankWolfe` | Exact linear oracle, attained gap, feasible updates, smooth descent and inverse-time rate |
| `OptLean4.PrimalDual.ChambollePock` | Exact proximal optimality, primal-first extrapolated updates, block energy telescope and ergodic saddle gap |
| `OptLean4.SecondOrder.SelfConcordant` | Actual Hessians, local seminorms, Hessian comparisons, standard and conservative damped descent, local Newton decrement convergence |
| `OptLean4.SecondOrder.CubicNewton` | Indefinite Hessians, cubic Taylor model, global model minimizers, derived stationarity and nonconvex descent |
| `OptLean4.StochasticApproximation.RobbinsSiegmund` | Predictable localization, full almost-supermartingale theorem with pathwise summable random errors, deterministic corollary |
| `OptLean4.StochasticApproximation.SA` | Actual Robbins–Monro updates, propagated initial moments, coercive drift, conditional distance recurrence, almost-sure and mean-square root convergence |
| `OptLean4.NonConvex.KurdykaLojasiewicz` | Concave desingularizers, local KL inequality, finite path length, and critical-limit convergence for actual gradient descent |
| `OptLean4.Distributed.DecentralizedSGD` | Product ℓ² network geometry, double stochasticity, exact average update, spectral consensus, mean-square consensus, local-gradient bias and objective stationarity |
| `OptLean4` | Public entry point importing all modules |

Every public definition and theorem is documented in its source file.

```lean
module
import OptLean4

#check OptLean4.descent_lemma
#check OptLean4.gd_one_step_descent
#check OptLean4.gd_pl_linear_rate
#check OptLean4.sgd_one_step_expectation
#check OptLean4.sgd_pl_constant_step_rate
```

## Proved bounds

Write `g = ∇f`, let `L` be the gradient's Lipschitz constant, and use a positive
step `α ≤ 1/L` when a rate theorem requires it.

- `descent_lemma` proves
  `f(y) ≤ f(x) + ⟨g(x), y-x⟩ + (L/2) ‖y-x‖²` by integrating the directional
  derivative on `[0,1]` with Mathlib's FTC inequality.
- `gd_one_step_descent` proves
  `f(x-αg(x)) ≤ f(x) - (α/2) ‖g(x)‖²`.
- `gd_pl_linear_rate` proves
  `f(x_k)-f_star ≤ (1-μ/L)^k (f(x_0)-f_star)` at step `1/L`, assuming `0 < L`
  and `μ ≤ L`. `gd_pl_rate` handles other admissible constant steps.
- `gd_convex_rate` proves
  `f(x_k)-f(z) ≤ ‖x_0-z‖²/(2αk)` for `k > 0` and the supporting-hyperplane
  condition `IsStrongConvexWithGrad f g 0`.
- `sgd_one_step_expectation` proves
  `E[f(x-αG)] ≤ f(x) - α(1-Lα/2)‖g(x)‖² + (Lα²/2)σ²`.
  This inequality actually holds for every real `α`; integrability is derived
  from smoothness and the oracle's finite second moment.
- `sgd_pl_constant_step_rate` proves
  `E[f(X_k)-f_star] ≤ (1-μα)^k (f(X_0)-f_star) + Lασ²/(2μ)`
  with the additional sign condition `μα ≤ 1`.
- `sgd_convex_average_rate` proves
  `(1/k) ∑_{i<k} (E[f(X_i)]-f(z)) ≤ ‖X_0-z‖²/(2αk) + αM²/2`
  under a uniform **raw second-moment** bound `E[‖G(x)‖²] ≤ M²`.
  This is an average of objective gaps, not a separately formalized theorem
  about the objective at an averaged iterate. A horizon-dependent step of order
  `1/√k` gives the familiar convex SGD scaling.

Both deterministic and stochastic strongly convex corollaries use
`IsStrongConvexWithGrad.satisfies_pl`. The supporting-quadratic condition also
implies native Mathlib `ConvexOn` and `StrongConvexOn`; it does not identify an
arbitrary direction field as a gradient without a separate calculus hypothesis.
Reference points need not be minimizers for the stated inequalities, although
choosing a minimizer gives the usual optimization interpretation.

## Probability model

`StochasticGradientOracle Ω g σ` uses Mathlib's probability measure `volume` on
`Ω`. Its fields require Bochner-integrable samples, integrable squared norms,
unbiasedness, and the centered variance bound. Centered-square integrability and
the second-moment bound are proved from these fields. No sign assumption on `σ`
is needed because the assumptions and bounds use `σ²`.

`SGDProcess O α Ξ` separates the trajectory space `Ξ` from the fresh-noise
space `Ω`. It records a deterministic initial point, measurable iterates, and
the marginal transition identity

```text
E_Ξ[φ(X_{k+1})] = E_Ξ[E_Ω[φ(X_k - α G(X_k, ω))]]
```

for every test function whose two sides are integrable. This is an interface
for processes with the SGD transition law; constructing an infinite independent
noise sequence is outside this foundational library. The rate proofs derive
their expectation recurrences from this law and the one-step theorems.

The PL rate explicitly requires integrability of the objective along the
process and of its one-step expectation as a function of the current iterate.
The convex rate instead requires integrability of the objective, squared
distance, and the one-step distance expectation. The pointwise one-step
objective and distance integrability results are supplied by the library.

## Reproducibility

Lean: `leanprover/lean4:v4.37.0-rc1`.
Mathlib: `348837d3aa976624060d7c35c183fff587c5a24a`.
All transitive dependency revisions are recorded in `lake-manifest.json`.
The Lake configuration treats warnings as errors and disables implicit variable
declarations for the library.

## Extension progress and mathematical specifications

The requested core results across six phases are implemented under the specifications below.
These are selected guarantees, not complete formalizations of every cited paper. `geom_series_bound` requires a nonnegative forcing
term: without it, the requested bound can fail already at time zero.
`diminishing_step_rate` uses the explicit constant
`max (γ * a 0) (β² * C / (μβ - 1))`.
`telescoping_weighted_avg` requires `T > 0`.

`strong_convex_grad_norm_bound` requires that the reference value is attained.
Merely being a global lower bound is insufficient: for `f(x) = x²`, `g(x) = 2x`,
`μ = 2`, and `f_star = -1`, the proposed inequality at zero would be `2 ≤ 0`.
The attained-value version reuses the already proved strong-convexity-to-PL lemma.

The new `FilteredSGD` interface specifies the pathwise recursion, adaptedness,
conditional unbiasedness, conditional variance, and finite moments. The expected
descent recurrence is proved from these fields. `sgdTrajectory` separately gives
an explicit recursion driven by a measurable noise sequence, with measurability
and integrability proofs. `FilteredSGD.ofDeterministic` constructs a valid filtered
process from any exact-gradient recursion, without a descent assumption.
`minibatch_variance_reduction` derives unbiasedness and
the variance bound `σ² / b` from independent, square-integrable samples.

For the constant step `min (1/L) (c/√T)`, `sgd_nonconvex_constant_rate` proves
the mean expected squared-gradient bound
`2 Δ₀ L / T + (2 Δ₀ / c + L c σ²) / √T`, where `Δ₀ = f(x₀) - f_star`.
The PL inverse-time constant is
`max (γ Δ₀) (β² L σ² / (2 (μβ - 1)))`.
The convex ergodic theorem bounds the expected objective at the actual weighted
average, using finite-sum Jensen. It holds against any fixed comparator, hence
also against a minimizer, and derives the required integrability from moments.

SVRG's epoch interface includes an actual sampled recursion and a uniform-mixture
marginal transition law for arbitrary integrable test functions. Independent
fresh sampling implies that law; the interface does not assert independence.
Objective, distance, and trial-distance integrability remain explicit.
`svrg_epoch_factor_bound` preserves the originally requested, looser factor.
`svrg_epoch_paper_bound` proves Johnson and Zhang's Theorem 1 factor
`ρ = 1/(μη(1−2Lη)m) + 2Lη/(1−2Lη)`.
`svrg_epoch_contraction` now requires the numerical condition `ρ < 1`.
For example, `μ = L = 1`, `η = 1/8`, and `m = 32` give `ρ = 2/3`, checked in Lean.
`uniformEpochMeasure` is proved to be a probability measure for positive `m`;
`SVRGEpoch.sampledOutput` selects an actual iterate on the independent product
space. Its expectation identity and `svrg_sampled_epoch_contraction` connect
that output to the epoch bound, with explicit output integrability.
These are single-epoch statements, not a constructed multi-epoch process.
SAGA's bound is `4L (F(x) - F(z)) + 2 mean_i ‖g_i(table_i) - g_i(z)‖²`.

Relative smoothness takes both the objective gradient `g` and the potential
gradient `gradψ`; the former was missing from the requested schematic signature.
Mirror updates use the first-order variational inequality on the feasible set.
`FilteredSGD.toEuclideanSMD` realizes Euclidean mirror descent from any filtered
SGD process. `FilteredSMD` includes actual mirror steps, adaptedness, conditional unbiasedness,
and finite moments. Objective and Bregman integrability along the process are
explicit. Objective integrability at the weighted average is proved using convex
upper and affine lower bounds. The constant-step corollary gives
`(Dψ(z,x₀)/c + c G²/(2 μψ)) / √T` for steps `c/√T`.

Heavy-ball energy decreases for `0 < α ≤ 2(1-β)/L` and `β ≥ 0`; these conditions
with `L > 0` imply `β < 1`. The Hilbert-space proof includes Euclidean space.
The original unprojected AdaGrad theorem explicitly assumes `|x_t i - z i| ≤ D`;
a bounded feasible domain alone cannot establish that hypothesis for unprojected updates.
`ProjectedAdaGradProcess` adds actual coordinate projection onto a box.
`projected_adagrad_convex_regret_and_rate` derives the distance bound from box
widths and a feasible comparator, and `projected_adagrad_bounded_gradient_rate`
gives the explicit rate. This is a box-constrained specialization with regularization
inside the square root, not the paper's entire composite/proximal framework.
Its adaptive regret bound is `(D²/(2η) + η) ∑ᵢ √(v_T i + ε)`.
The explicit inverse-square-root corollary additionally states bounded
coordinate gradients, yielding constant `(D²/(2η) + η) d √(ε + G²)`.

The AMSGrad specification follows the agreed
[Reddi–Kale–Kumar paper](https://www.satyenkale.com/papers/amsgrad.pdf) variant:
diagonal-metric projected updates, `α_t = α/√(t+1)`,
`β₁,t = β₁ λ^t`, `0 ≤ λ < 1`, and `β₁ < √β₂`.
Nonnegative ε includes both the paper's zero-regularization case and the
positive regularization requested initially. Zero-weight coordinates have
zero momentum, as proved by a moment invariant.
The effective-step lemma includes the step weights; an unweighted sum can
grow linearly even with constant gradients. The explicit convex bound is
`C/√T + B/T`, with
`C = d (D² √(G²+ε)/(2α) + α √(G²+ε)/(1-β₂))` and
`B = 2 d G D β₁/(1-λ)`. These are bounded-gradient constants, not the
paper's data-dependent Theorem 4 constants. `AMSGradProcess` now accepts
`g : ℕ → E → E`; for a static gradient, pass `fun _ => g`.
`amsgrad_online_regret` proves `∑ₜ(fₜ(xₜ)−fₜ(z)) ≤ C√T+B` for time-varying
convex losses. The static theorem follows by Jensen; average feasibility has
its own theorem requiring convexity of the feasible set. This proves AMSGrad,
not ordinary Adam, and does not assert a stochastic unbiased-gradient extension.

Clipping has the requested bias bound `4σ²/λ` and centered second-moment bound
`4σ²` when `‖g‖ ≤ λ/2`, with genuine integrability hypotheses. The bias/variance
theorem also handles threshold zero. For positive thresholds, the one-step
smooth descent bound has bias penalty `α ‖g(x)‖ (4σ²/λ)` and quadratic penalty
`(L α²/2) λ²`.
This covers finite-variance clipping ingredients, not accelerated or high-probability
complexity, and not noise with infinite variance.
Extragradient bounds every comparator pairing by `‖x₀-z‖²/(2αT)` when
`0 < α < 1/L`. Its supremum-gap corollary uses a nonempty test set with
`‖x₀-z‖ ≤ R`, giving `R²/(2αT)`; it does not presume that an unbounded-domain
supremum is finite. The update is unconstrained; this is a Minty test-set gap,
not the full projected constrained algorithm in Korpelevich's paper.

References for these tools:

- Bottou, Curtis, and Nocedal, [Optimization Methods for Large-Scale Machine Learning](https://leon.bottou.org/publications/pdf/tr-optml-2016.pdf), SIAM Review 60(2), 2018; diminishing-step recurrence analysis.
- Bauschke and Combettes, [The Baillon–Haddad Theorem Revisited](https://arxiv.org/abs/0906.0807), Journal of Convex Analysis 17, 2010; convex smoothness and cocoercivity.
- Johnson and Zhang, [Accelerating Stochastic Gradient Descent using Predictive Variance Reduction](https://proceedings.neurips.cc/paper/2013/file/ac1dd209cbcc5e5d1c6e28598e8cbbe8-Paper.pdf), NeurIPS 2013; SVRG.
- Defazio, Bach, and Lacoste-Julien, [SAGA: A Fast Incremental Gradient Method With Support for Non-Strongly Convex Composite Objectives](https://proceedings.neurips.cc/paper_files/paper/2014/file/937964195d6fb3a55cd7cc578165f058-Paper.pdf), NeurIPS 2014.
- Nemirovski, Juditsky, Lan, and Shapiro, [Robust Stochastic Approximation Approach to Stochastic Programming](https://www2.isye.gatech.edu/~nemirovs/JudLanNemShap.pdf), SIAM Journal on Optimization 19(4), 2009; stochastic mirror descent.
- Polyak, [Some Methods of Speeding Up the Convergence of Iteration Methods](https://www.mathnet.ru/php/archive.phtml?jrnid=zvmmf&option_lang=eng&paperid=7713&wshow=paper), 1964; heavy-ball momentum.
- Duchi, Hazan, and Singer, [Adaptive Subgradient Methods for Online Learning and Stochastic Optimization](https://jmlr.org/papers/v12/duchi11a.html), JMLR 12, 2011; AdaGrad.
- Gorbunov, Danilova, and Gasnikov, [Stochastic Optimization with Heavy-Tailed Noise via Accelerated Gradient Clipping](https://proceedings.neurips.cc/paper_files/paper/2020/file/abd1c782880cc59759f4112fda0b8f98-Paper.pdf), NeurIPS 2020; finite-variance clipping analysis.
- Korpelevich, [The Extragradient Method for Finding Saddle Points and Other Problems](https://cs.uwaterloo.ca/~y328yu/classics/extragrad.pdf), 1976; extragradient.

To download only the cache needed by this project:

```sh
lake exe cache get Mathlib.Analysis.Calculus.Gradient.Basic Mathlib.Analysis.Convex.Strong Mathlib.MeasureTheory.Function.L2Space Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.Tactic
lake build
```

## Six-phase statement audit

The audit checked update equations, parameter compatibility, reference values,
finite moments, output selection, and the scope of each cited result. No
contradictory standing assumptions were found in the intended nonempty settings.
Process interfaces impose oracle laws or projection optimality, never a claimed
convergence inequality. They describe certified trajectories; they do not prove
existence of a projection for every arbitrary set supplied as a parameter.

| Phase | Finding and resolution |
| --- | --- |
| 1 — Analytic tools | The forcing sign and attained-reference corrections are mathematically necessary. Cocoercivity is a global real-Hilbert-space result. The inverse-time recurrence matches the scalar argument underlying Bottou–Curtis–Nocedal Theorem 4.7. |
| 2 — SGD | Expectations have explicit moment hypotheses, and descent is derived from conditional laws. Added a deterministic-process constructor to demonstrate compatibility. A joint-measurable sampled recursion is available separately; an automatic independent-noise-to-filtered-oracle construction is not claimed. |
| 3 — Variance reduction | Replaced the misleading contraction-only name with a factor-bound API, added the sharper paper factor and strict-contraction API, and formalized an actual sampled output. SAGA covers the requested estimator and table bounds, not its full composite linear-convergence theorem. |
| 4 — Mirror descent | Added the SGD-to-Euclidean-mirror bridge. The expected ergodic result corresponds to the Hilbert/differentiable specialization of the paper's Bregman argument (equation 2.41); it does not cover arbitrary dual norms or potentials defined only on a domain interior. |
| 5 — Adaptive methods | Enlarged the heavy-ball step range. Added box-projected AdaGrad to avoid treating bounded unprojected trajectories as a consequence of domain boundedness. Generalized AMSGrad to online losses and proved average feasibility, while distinguishing its bounded-gradient constants from the cited data-dependent bound. |
| 6 — Clipping and extragradient | Retained the requested finite-variance one-step clipping result and unconstrained extragradient rate. Explicitly limited the citations: no accelerated/high-probability clipping theorem or projected constrained extragradient theorem is claimed. |

API changes: the old SVRG factor estimate is now `svrg_epoch_factor_bound`;
`svrg_epoch_contraction` uses the paper factor and requires it to be below one.
AMSGrad gradients now have a time argument. The original unprojected AdaGrad
API is retained alongside the new projected API. Existing stricter heavy-ball
step choices remain valid under the enlarged bound.

## Phases 7–11 development

Phases 7–11 are complete. All modules are exported by `OptLean4`.
Fenchel conjugates take values in `ℝ`, so finiteness is an explicit `BddAbove`
hypothesis. The equality theorem proves both directions of the subgradient
equivalence. Dual functions likewise use `BddBelow` when bounding their infima.
KKT stationarity is the actual zero-gradient condition for the Lagrangian.
The general zero-gap theorem requires Lagrangian minimization; the convex
version derives minimization from stationarity and certifies primal and dual
optimality. No constraint qualification or general strong-duality theorem is
implicitly assumed.

Phase 8 derives its rates from actual update equations. Convex Nesterov gives
`2 L ‖x₀ − x★‖² / (t+1)²` for `t ≥ 1`; the strongly convex trajectory has
energy contraction `1 − sqrt(μ/L)` for `0 < μ ≤ L`. These are coupled
objective/momentum formulations of acceleration; no potential-decrease
hypothesis is supplied by the caller. See Nesterov's
[Introductory Lectures, §2.2](https://hengshuaiyao.github.io/papers/nesterov03.pdf).

Frank–Wolfe uses the exact linear oracle and `γₖ = 2/(k+2)`. The rate
`2 L D²/(t+2)` starts at `t = 1`, as in
[Jaggi (2013), Theorem 1](https://proceedings.mlr.press/v28/jaggi13.pdf).
A diameter-only bound at `t = 0` is false: a linear objective can have an
arbitrarily large initial gap on a fixed bounded interval. Oracle attainment
proves that the gap supremum is finite.

Chambolle–Pock follows the requested primal-first update with primal
extrapolation one. `IsProxStep` is an exact subgradient optimality condition,
and `IsProxStep.minimizes` verifies minimization of the quadratic proximal
objective. The energy includes the cross term `−⟨K(x−z), y−w⟩`; stability
`τσ‖K‖² < 1` makes it nonnegative. The averaged gap against each comparator
is bounded by its initial energy divided by the horizon. This formalizes the
real-valued Hilbert-space saddle-gap argument associated with
[Chambolle–Pock (2011), §3](https://optimization-online.org/wp-content/uploads/2010/06/2646.pdf),
with the update order and energy stated explicitly. It does not assert
existence of every proximal map, extended-real constraint handling, or the
paper's additional convergence-of-iterates theorem.

Phase 9 separates `SecondDerivativeInfo` (actual gradient derivative and
symmetry) from `HessianInfo` (additionally positive semidefinite). Cubic Newton
uses the former, so its nonconvex theorem permits indefinite Hessians.
`IsSelfConcordant` packages local quadratic-form comparisons and bilinear
Hessian variation, with a constant-Hessian constructor demonstrating
compatibility. No equivalence with a third-derivative definition is proved.
The local norm can be a seminorm; a supplied Newton direction must solve the
actual Hessian equation. Existence of such directions is not asserted.

The original self-concordant analysis uses conservative, explicit constants:
damping `1/(1+2δ)` decreases the objective by at least
`δ²/(2(1+2δ))`; a full step has
`δ_next ≤ δ²/(1−δ)³`, hence `δ_next ≤ 3δ²` for `δ ≤ 1/4`.
Repeated full steps stay in that neighborhood and their decrements tend to
zero. These are comparison-based variants, not the sharper standard damping
and decrement constants in Nesterov's §4.1.
The audit also adds `standardDampedNewtonStep` with the standard `1/(1+δ)`
step size. A sharper local upper model, derived by tracking the intermediate
Hessian radius, proves decrease at least `δ²/(2(1+δ))`. This uses the standard
update but does not claim the sharper logarithmic decrease `δ − log(1+δ)`.

Cubic Newton proves the `L/6` Taylor remainder and derives model stationarity
from global minimization. It first obtains the standard bounds
`f(x+s) ≤ f(x) − L‖s‖³/12` and `‖grad(x+s)‖ ≤ L‖s‖²`, following
[Nesterov–Polyak's cubic-regularization analysis](https://webdoc.sub.gwdg.de/ebook/serien/e/CORE/dp2003-41.pdf).
A coupled objective/gradient remainder estimate then strengthens the result to
`‖grad(x+s)‖³ ≤ 18 L (f(x)−f(x+s))²` and the requested
`f(x+s) ≤ f(x) − ‖grad(x+s)‖^(3/2)/(6 sqrt(L/2))` for `L > 0`.
The proof integrates forward and backward gradient bounds on two subintervals,
then uses a polynomial nonnegativity certificate. The separate, more
conservative estimate is retained under the `_coarse` name.

Phase 10 proves the Robbins–Siegmund theorem with **almost-sure summability**
of both random error sequences. It does not replace this with summability of
expectations. The proof uses predictable localization of a compensated
supermartingale and a product normalization; see the original
[Robbins–Siegmund theorem](https://www.sciencedirect.com/science/chapter/edited-volume/pii/B9780126045505500158)
and the standard formulation and localization argument in
[Neri–Powell, Theorem 1.1 and Section 3](https://arxiv.org/html/2410.15986v2).
The stochastic-approximation process records the actual update, adaptedness,
individual-time second moments, conditional mean-zero noise, and a conditional
variance bound. Coercivity and linear growth of the drift imply the distance
recurrence. Nonnegative steps with divergent sum and summable squares give
almost-sure and mean-square convergence to the certified root. Mean-square
convergence is proved separately from the integrated recurrence.
`SAProcess.of_initial_moments` removes the need for callers to supply moments
at every iterate: `sa_distance_integrable` propagates the initial second moment
using the actual recursion, linear drift growth, and individual noise moments.

Phase 11's KL result uses a continuous **concave** desingularizer, with positive
derivative only at positive gaps, as in
[Attouch–Bolte–Svaiter, Definition 2.4](https://bolte.perso.math.cnrs.fr/MPA.pdf).
The trajectory stays in the specified neighborhood and value band, and stationary
iterates stop (automatic for gradient steps). These conditions prevent flat-objective
wandering and application of the local inequality outside its domain. Sufficient
descent gives total path length at most `φ(f(X₀) − f(xstar))/c` and convergence to
a limit. The theorem does not identify that limit with `xstar` or assert its
criticality without further hypotheses.
For actual fixed-step gradient descent with `0 < a ≤ 1/L`, the new
`kl_gradient_descent_convergence` derives sufficient descent and stationary
stopping, and proves that the limit is critical. Its path-length bound is
`2 φ(f(X₀) − f(xstar))`; neighborhood and value-band invariance remain explicit.

The decentralized module uses `PiLp 2` for the node vectors; take
`E = EuclideanSpace ℝ (Fin d)` for `m` nodes in dimension `d`. Double stochasticity
proves the exact average update. A separate norm contraction `0 ≤ ρ < 1` gives
`errorₜ ≤ ρ^t error₀ + α B/(1−ρ)` under bounded direction disagreement.
Square-summable steps imply summable squared disagreement and consensus; bounded
expected squared disagreement of random directions gives mean-square consensus.
Pure gossip converges to the initial average, and uniform averaging provides a
concrete contraction witness. Lipschitz local gradients bound evaluation bias by
`L * errorₜ`. A separate stationarity rate for the network average retains its
actual averaged-direction error explicitly. These are modular consensus and
stationarity guarantees, not a formalization of the full stochastic complexity
theorem of [Lian et al.](https://proceedings.neurips.cc/paper_files/paper/2017/file/f75526659f31040afeb61cb7133e4e6d-Paper.pdf).
In particular, our `ρ` denotes norm contraction, whereas that paper uses a squared
spectral quantity.
`decentralized_gradient_stationarity_rate` closes the direction-error term for
actual component-gradient updates of a `FiniteSumProblem`. Writing `e₀` for
initial disagreement and `Δ₀` for the initial average-objective gap, its bound
is algebraically
`4Δ₀/(aT) + 4L²e₀²/((1−ρ)T) + 4L²a²B²/(1−ρ)²`, under bounded centered local
directions `B` and `0 < a ≤ 1/(4L)`. This is an explicit deterministic rate,
not the stochastic noise/heterogeneity complexity theorem in Lian et al.

### Phase 7–11 specification audit

The audit checked public hypotheses, process fields, update equations, rate
constants, index ranges, real supremum/infimum side conditions, and the cited
source variants. No contradictory parameter assumptions or convergence
conclusions hidden in process fields were found. The following distinctions
and improvements are material:

| Phase | Audit result |
| --- | --- |
| 7 | Real conjugates and dual infima require explicit finiteness. Convex KKT derives Lagrangian minimization from actual stationarity. The squared-norm conjugate now supplies a proved, nontrivial finiteness witness. |
| 8 | Accelerated, Frank–Wolfe, and PDHG rates follow from actual updates. Frank–Wolfe's positive-horizon restriction is necessary. PDHG uses the requested primal-first order and finite-valued proximal objectives; the paper's extended-real and iterate-convergence claims are not implied. |
| 9 | Added standard Newton damping alongside the conservative variant. The Hessian-comparison predicate is explicit and no third-derivative equivalence is claimed. Cubic Newton retains the requested coefficient and derives stationarity from model minimization with an indefinite Hessian. |
| 10 | The full random-error Robbins–Siegmund theorem keeps almost-sure summability, with no expectation-summability substitution. SA now derives all-time iterate moments from initial data. |
| 11 | Added critical-limit convergence for actual fixed-step gradient descent and a closed decentralized component-gradient rate. Generic finite length, consensus, and stationarity remain separate conclusions with their necessary assumptions. |

Two restrictions prevent false conclusions. A flat objective permits arbitrary
motion under the generic KL descent inequality unless stationary iterates stop.
Likewise, a zero Hessian and constant objective permit Newton directions in the
kernel: their decrements vanish even while iterates wander. Thus the general
seminorm Newton theorem asserts decrement convergence, not iterate convergence.
Almost-sure summability is also genuinely weaker than summability of expectations:
if `P(N=n)=2^(-n-1)` and `ξₙ=2^n 1{N=n}`, every path has one finite error while
every `E[ξₙ]=1/2`. The Robbins–Siegmund proof preserves this distinction.

## Public theorem inventory

The library has 295 public theorems: 34 from v0.1 and 261 added in the
extension phases, across 25 new source modules. All names below are in the
`OptLean4` namespace. The module table above describes definitions and algorithms;
this inventory includes the supporting theorems as well as the principal rates.

| Source module | Count | Theorems |
| --- | ---: | --- |
| [Basic](OptLean4/Basic.lean) | 6 | `HasLipschitzGradient.continuous`, `IsStrongConvexWithGrad.satisfies_pl`, `IsStrongConvexWithGrad.convex_on`, `IsStrongConvexWithGrad.strong_convex_on`, `affine_recurrence_bound`, `affine_recurrence_noise_bound` |
| [Oracle](OptLean4/Oracle.lean) | 3 | `StochasticGradientOracle.variance_integrable`, `StochasticGradientOracle.second_moment_identity`, `StochasticGradientOracle.second_moment_bound` |
| [Deterministic/GradDescent](OptLean4/Deterministic/GradDescent.lean) | 10 | `descent_lemma`, `gd_step_upper_bound`, `gd_one_step_descent`, `gd_pl_one_step`, `gd_pl_rate`, `gd_pl_linear_rate`, `gd_strong_convex_linear_rate`, `gd_convex_distance_step`, `gd_convex_sum_bound`, `gd_convex_rate` |
| [Stochastic/SGD](OptLean4/Stochastic/SGD.lean) | 15 | `HasLipschitzGradient.neg`, `direction_step_upper_bound`, `sgd_objective_integrable`, `sgd_one_step_expectation`, `sgd_one_step_descent`, `sgd_pl_one_step`, `sgd_pl_expected_step`, `sgd_pl_constant_step_rate`, `sgd_strong_convex_constant_step_rate`, `step_distance_sq`, `sgd_distance_integrable`, `sgd_distance_identity`, `sgd_convex_distance_step`, `sgd_convex_expected_step`, `sgd_convex_average_rate` |
| [Tools/Recurrences](OptLean4/Tools/Recurrences.lean) | 3 | `geom_series_bound`, `diminishing_step_rate`, `telescoping_weighted_avg` |
| [Tools/ConvexSmooth](OptLean4/Tools/ConvexSmooth.lean) | 7 | `convex_gradient_support`, `convex_with_gradient`, `convex_gradient_monotonicity`, `HasLipschitzGradient.sub_inner`, `convex_smooth_gradient_gap`, `cocoercivity`, `strong_convex_grad_norm_bound` |
| [Stochastic/Trajectory](OptLean4/Stochastic/Trajectory.lean) | 11 | `sgdTrajectory_zero`, `sgdTrajectory_succ`, `sgdTrajectory_measurable`, `sgdTrajectory_integrable`, `FilteredSGD.iterate_integrable`, `FilteredSGD.expected_alignment`, `FilteredSGD.second_moment_bound`, `iterated_expectation_descent`, `minibatch_unbiased`, `independent_sum_second_moment`, `minibatch_variance_reduction` |
| [Stochastic/SGDRates](OptLean4/Stochastic/SGDRates.lean) | 16 | `FilteredSGD.stationarity_step`, `sgd_nonconvex_smooth_sum`, `sgd_nonconvex_smooth_rate`, `sgd_nonconvex_min_rate`, `smooth_objective_integrable`, `FilteredSGD.objective_integrable`, `FilteredSGD.pl_recurrence`, `sgd_pl_diminishing_rate`, `sgd_nonconvex_constant_rate`, `integrable_pairing_of_square_moments`, `FilteredSGD.expected_pairing`, `FilteredSGD.distance_integrable`, `FilteredSGD.convex_distance_step`, `weightedIterate_jensen`, `FilteredSGD.weightedIterate_memLp`, `sgd_convex_ergodic_rate` |
| [FiniteSum/Basic](OptLean4/FiniteSum/Basic.lean) | 13 | `finiteMean_add`, `finiteMean_sub`, `finiteMean_const`, `norm_finiteMean_le`, `finiteMean_mono`, `finiteMean_mul`, `finiteMean_inner`, `finiteMean_centered_sq`, `finiteMean_centered_sq_le`, `finiteMean_control_variate_bound`, `finite_sum_has_gradient`, `finite_sum_smooth`, `finite_sum_gradient_gap` |
| [FiniteSum/SVRG](OptLean4/FiniteSum/SVRG.lean) | 10 | `svrg_unbiased`, `svrg_variance_bound`, `svrg_distance_identity`, `svrg_distance_step`, `svrg_epoch_factor_bound`, `svrg_epoch_paper_bound`, `svrg_epoch_contraction`, `uniformEpochMeasure_isProbability`, `SVRGEpoch.sampledOutput_expectation`, `svrg_sampled_epoch_contraction` |
| [FiniteSum/SAGA](OptLean4/FiniteSum/SAGA.lean) | 2 | `saga_unbiased`, `saga_variance_bound` |
| [Geometry/Bregman](OptLean4/Geometry/Bregman.lean) | 6 | `bregman_self`, `bregman_euclidean`, `bregman_three_point`, `bregman_nonneg`, `bregman_strong_convex_lb`, `HasLipschitzGradient.relative_smooth_euclidean` |
| [MirrorDescent/SMD](OptLean4/MirrorDescent/SMD.lean) | 8 | `mirror_descent_one_step`, `FilteredSMD.expected_pairing`, `smd_expected_one_step`, `FilteredSMD.iterate_mem`, `FilteredSMD.weightedIterate_mem`, `convex_weighted_objective_integrable`, `smd_convex_ergodic_rate`, `smd_constant_step_rate` |
| [Adaptive/Momentum](OptLean4/Adaptive/Momentum.lean) | 2 | `heavy_ball_lyapunov_descent`, `heavy_ball_energy_monotone` |
| [Adaptive/AdaGrad](OptLean4/Adaptive/AdaGrad.lean) | 15 | `adagradAccum_succ`, `adagradAccum_pos`, `adagrad_scalar_sum_telescope`, `adagrad_scalar_sum_lemma`, `sum_inv_sqrt_succ_le`, `weighted_distance_telescope`, `adagrad_coordinate_regret`, `adagrad_projected_coordinate_regret`, `convex_regret_to_rate`, `AdaGradProcess.accumulator_eq`, `adagrad_convex_regret_and_rate`, `adagrad_bounded_gradient_rate`, `ProjectedAdaGradProcess.accumulator_eq`, `projected_adagrad_convex_regret_and_rate`, `projected_adagrad_bounded_gradient_rate` |
| [Adaptive/Adam](OptLean4/Adaptive/Adam.lean) | 24 | `AMSGradParameters.beta1_lt_one`, `AMSGradParameters.beta_bounds`, `AMSGradParameters.stepSize_pos`, `diagonal_projection_distance_le`, `AMSGradProcess.vhat_mono_step`, `AMSGradProcess.momentum_bound`, `AMSGradProcess.variance_bounds`, `AMSGradProcess.max_variance_bounds`, `AMSGradProcess.momentum_variance_bound`, `AMSGradProcess.weight_nonneg`, `AMSGradProcess.weight_mono`, `AMSGradProcess.weight_bound`, `AMSGradProcess.metricWeight_mono`, `AMSGradProcess.step_metric`, `AMSGradProcess.momentum_eq_zero_of_weight_eq_zero`, `AMSGradProcess.effective_ratio_bound`, `amsgrad_effective_step_sum_lemma`, `AMSGradParameters.beta_sum_le`, `AMSGradProcess.momentum_distance_step`, `AMSGradProcess.momentum_regret_bound`, `AMSGradProcess.gradient_momentum_pairing`, `amsgrad_online_regret`, `amsgrad_convex_convergence`, `AMSGradProcess.ergodicAverage_mem` |
| [Robust/ClippedSGD](OptLean4/Robust/ClippedSGD.lean) | 12 | `clipGrad_norm_le`, `clipGrad_residual_norm`, `clipGrad_zero`, `clipGrad_residual_le`, `clipGrad_error_sq_le`, `clipGrad_residual_quadratic`, `clipGrad_aestronglyMeasurable`, `clipGrad_integrable`, `clipGrad_square_integrable`, `clipGrad_bias_variance_bound_of_pos`, `clipGrad_bias_variance_bound`, `clipped_sgd_one_step` |
| [Minimax/Extragradient](OptLean4/Minimax/Extragradient.lean) | 6 | `extragradient_distance_identity`, `extragradient_pairing_step`, `extragradient_one_step`, `extragradient_vi_step`, `extragradient_ergodic_vi_rate`, `extragradient_bounded_gap_rate` |
| [Duality/Fenchel](OptLean4/Duality/Fenchel.lean) | 5 | `fenchel_young_inequality`, `fenchel_conjugate_convexOn`, `fenchel_young_equality_iff_subgradient`, `fenchel_conjugate_norm_sq`, `isSubgradient_of_convex_gradient` |
| [Duality/Lagrange](OptLean4/Duality/Lagrange.lean) | 5 | `weak_duality`, `convex_stationary_minimizes`, `kkt_implies_zero_duality_gap`, `convex_kkt_zero_duality_gap`, `convex_kkt_primal_dual_optimal` |
| [Accelerated/Nesterov](OptLean4/Accelerated/Nesterov.lean) | 9 | `nesterovTheta_bounds`, `nesterovPotential_nonneg`, `nesterov_convex_one_step`, `nesterov_convex_potential_step`, `nesterov_convex_rate`, `norm_affine_combination_sq`, `nesterov_strong_energy_step`, `nesterov_strongly_convex_step`, `nesterov_strongly_convex_rate` |
| [Constrained/FrankWolfe](OptLean4/Constrained/FrankWolfe.lean) | 7 | `fwStepSize_bounds`, `fwGap_eq_oracle`, `fwGap_bounds_objective`, `frank_wolfe_one_step`, `FrankWolfeProcess.feasible`, `FrankWolfeProcess.gap_step`, `frank_wolfe_rate` |
| [PrimalDual/ChambollePock](OptLean4/PrimalDual/ChambollePock.lean) | 8 | `IsProxStep.comparator`, `IsProxStep.minimizes`, `pdhgEnergy_nonneg`, `pdhg_energy_identity`, `PDHGProcess.energy_step`, `PDHGProcess.gap_sum`, `pdhgGap_convex`, `chambolle_pock_ergodic_rate` |
| [SecondOrder/SelfConcordant](OptLean4/SecondOrder/SelfConcordant.lean) | 19 | `localNorm_sq`, `localNorm_nonneg`, `localNormSq_smul`, `localNorm_smul`, `scalar_derivative_affine_upper`, `scalar_second_derivative_upper`, `SecondDerivativeInfo.taylor_upper`, `IsSelfConcordant.local_upper`, `SecondDerivativeInfo.gradient_remainder_pairing`, `newton_direction_pairing`, `damped_newton_descent`, `IsSelfConcordant.gradient_remainder`, `newton_decrement_quadratic`, `newton_decrement_quarter_ball`, `isSelfConcordant_of_constant_hessian`, `newton_local_convergence`, `scalar_derivative_rational_upper`, `IsSelfConcordant.local_upper_standard`, `standard_damped_newton_descent` |
| [SecondOrder/CubicNewton](OptLean4/SecondOrder/CubicNewton.lean) | 15 | `HasLipschitzHessian.pairing`, `cubic_model_stationarity`, `cubic_model_linear_nonpos`, `cubic_model_decrease`, `cubic_taylor_upper`, `gradient_taylor_remainder`, `cubic_newton_descent`, `cubic_newton_gradient_bound`, `cubic_newton_stationarity_descent_coarse`, `scalar_derivative_affine_interval`, `integral_quadratic_polynomial`, `scalar_cubic_remainder_tradeoff`, `cubic_taylor_gradient_tradeoff`, `cubic_newton_stationarity_descent`, `cubic_newton_gradient_descent` |
| [StochasticApproximation/RobbinsSiegmund](OptLean4/StochasticApproximation/RobbinsSiegmund.lean) | 18 | `rsScale_succ`, `rsScale_one_le`, `rsScale_pos`, `rsScale_monotone`, `rsPrefix_succ`, `rsLocalized_eq`, `rsLocalized_lower`, `rsScale_stronglyMeasurable`, `rsPrefix_stronglyMeasurable`, `rsPrefix_integrable`, `supermartingale_bounded_below_converges`, `rsLocalized_supermartingale`, `supermartingale_predictable_lower_converges`, `robbins_siegmund_additive`, `rsScale_le_exp`, `robbins_siegmund`, `robbins_siegmund_deterministic`, `tendsto_zero_of_weighted_summable` |
| [StochasticApproximation/SA](OptLean4/StochasticApproximation/SA.lean) | 8 | `HasRootDrift.root`, `sa_distance_integrable`, `SAProcess.distance_step`, `SAProcess.centered_pairing`, `SAProcess.conditional_distance_step`, `SAProcess.almost_sure_convergence`, `SAProcess.mean_square_step`, `SAProcess.mean_square_convergence` |
| [NonConvex/KurdykaLojasiewicz](OptLean4/NonConvex/KurdykaLojasiewicz.lean) | 5 | `KLDesingularizer.support`, `KLDesingularizer.nonneg`, `kl_length_step`, `kl_finite_length_and_convergence`, `kl_gradient_descent_convergence` |
| [Distributed/DecentralizedSGD](OptLean4/Distributed/DecentralizedSGD.lean) | 27 | `networkMean_sub`, `networkMean_smul`, `networkMean_broadcast`, `networkBroadcast_sub`, `networkBroadcast_smul`, `networkCenter_sub`, `networkCenter_smul`, `networkMean_mix`, `networkMix_broadcast`, `consensus_average_preserved`, `networkCenter_step`, `consensus_error_step`, `decentralized_consensus_bound`, `consensus_square_step`, `decentralized_consensus_convergence`, `gossip_convergence`, `uniform_doubly_stochastic`, `uniform_networkMix`, `uniform_consensus_contraction`, `decentralized_expected_square_step`, `decentralized_mean_square_consensus`, `network_gradient_bias`, `decentralized_consensus_square_sum`, `perturbed_gradient_descent_step`, `decentralized_stationarity_bound`, `decentralized_stationarity_rate`, `decentralized_gradient_stationarity_rate` |
