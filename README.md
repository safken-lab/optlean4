<p align="center">
  <img src="docs/assets/logo.jpeg" alt="OptLean4 logo" width="320" />
</p>

<h1 align="center">OptLean4</h1>

<p align="center">
  <strong>A reusable, rigorously verified mathematical optimization library in Lean 4, built directly on Mathlib.</strong>
</p>

<p align="center">
  <a href="https://ananyapam7.github.io/optlean4/"><img src="https://img.shields.io/badge/Docs-Live%20Website-2563eb?style=flat-square" alt="Live Website" /></a>
  <img src="https://img.shields.io/badge/Lean%204-v4.37.0--rc1-0f172a?style=flat-square" alt="Lean 4 v4.37.0-rc1" />
  <img src="https://img.shields.io/badge/Modules-40-1e293b?style=flat-square" alt="40 Modules" />
  <img src="https://img.shields.io/badge/Verified%20Theorems-441-16a34a?style=flat-square" alt="441 Verified Theorems" />
  <img src="https://img.shields.io/badge/sorry%20%7C%20custom%20axioms-0-16a34a?style=flat-square" alt="0 sorry, 0 custom axioms" />
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0-475569?style=flat-square" alt="Apache-2.0 License" /></a>
</p>

---

**OptLean4** formalizes core definitions, algorithms, descent inequalities, convergence rates, regret bounds, and concentration tools for mathematical optimization on complete real inner product (Hilbert) spaces — from convex duality, FISTA, and ADMM to SAGA, SVRG, SARAH, decentralized SGD, online FTRL, Azuma–Hoeffding concentration, BFGS, and cubic-regularized Newton.

- **Live Documentation & Interactive Theorem Explorer:** [ananyapam7.github.io/optlean4](https://ananyapam7.github.io/optlean4/)
- **Source Publications & Formalization Map:** [`papers/README.md`](papers/README.md) · [`papers/references.bib`](papers/references.bib)
- **Guides & Audit History:** [`docs/guides/getting-started.md`](docs/guides/getting-started.md) · [`docs/guides/architecture.md`](docs/guides/architecture.md) · [`docs/guides/mathematical-scope.md`](docs/guides/mathematical-scope.md) · [`docs/guides/audit-history.md`](docs/guides/audit-history.md)

---

## Design Philosophy

> **Define the actual algorithm and realistic analytic/probabilistic assumptions, then derive its guarantees. Never hide the desired convergence inequality inside an assumption or process structure.**

- **Genuine calculus & integration:** Gradients are certified via Mathlib's `HasGradientAt`, Hessians via `HasFDerivAt`, and expectations via Bochner integrals with explicit integrability and moment hypotheses.
- **Honest process interfaces:** Process structures (`FilteredSGD`, `SAGAProcess`, `SVRGEpoch`, `DSGDProcess`, `ADMMProcess`, `FISTAProcess`, `AMSGradProcess`) record actual pathwise updates and fresh-sample or optimality laws — never the convergence bound being proved.
- **Audited foundations:** Compiled with `autoImplicit = false` and `warningAsError = true`. Zero `sorry`, zero `admit`, zero custom axioms. Every audited principal theorem depends strictly on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Quickstart

Install [elan](https://github.com/leanprover/elan), then fetch Mathlib's prebuilt cache and build:

```sh
lake exe cache get
lake build
```

> `lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`) and `lake-manifest.json` pin exact Lean and Mathlib revisions. Always fetch the Mathlib cache rather than building Mathlib from source.

Import the full library in Lean 4:

```lean
module
import OptLean4

#check OptLean4.fista_convex_rate
#check OptLean4.slater_strong_duality
#check OptLean4.admm_ergodic_rate
#check OptLean4.saga_linear_convergence
#check OptLean4.azuma_hoeffding_two_sided
#check OptLean4.dsgd_smooth_convergence_linear_speedup
#check OptLean4.cubic_newton_complexity
```

---

## Highlighted Verified Guarantees

| Area | Principal Theorem | Verified Rate / Guarantee | Module |
| --- | --- | --- | --- |
| **Convex Duality** | `slater_strong_duality` & `slater_kkt_necessity` | Zero duality gap $d(\lambda^*) = p^*$ and KKT necessity under Slater's condition | [`Duality/Lagrange.lean`](OptLean4/Duality/Lagrange.lean) |
| **Fenchel & Monotone** | `fenchel_moreau_biconjugacy` & `douglas_rachford_fejer_step` | $f^{**} = f$, $(f \square g)^* = f^* + g^*$, and Douglas–Rachford Fejér monotonicity | [`Duality/Fenchel.lean`](OptLean4/Duality/Fenchel.lean), [`Duality/Monotone.lean`](OptLean4/Duality/Monotone.lean) |
| **Proximal & FISTA** | `fista_convex_rate` & `moreauEnvelope_smooth` | Composite FISTA $O(1/(t+1)^2)$ and $1/\lambda$-smoothness of the Moreau envelope | [`Nonsmooth/Proximal.lean`](OptLean4/Nonsmooth/Proximal.lean) |
| **Primal–Dual & ADMM** | `admm_ergodic_rate` & `chambolle_pock_ergodic_rate` | Ergodic $O(1/T)$ primal–dual gap for two-block ADMM and Chambolle–Pock PDHG | [`PrimalDual/ADMM.lean`](OptLean4/PrimalDual/ADMM.lean), [`PrimalDual/ChambollePock.lean`](OptLean4/PrimalDual/ChambollePock.lean) |
| **Variance Reduction** | `saga_linear_convergence`, `svrg_multiepoch_convergence`, `sarah_nonconvex_epoch_rate` | Geometric SAGA/SVRG linear rates and nonconvex SARAH epoch stationarity | [`FiniteSum/SAGA.lean`](OptLean4/FiniteSum/SAGA.lean), [`FiniteSum/SVRG.lean`](OptLean4/FiniteSum/SVRG.lean), [`FiniteSum/SARAH.lean`](OptLean4/FiniteSum/SARAH.lean) |
| **Stochastic & Concentration** | `sgd_nonconvex_constant_rate`, `azuma_hoeffding_two_sided` | Nonconvex $O(1/\sqrt{T})$ SGD, PL $O(1/T)$, and two-sided Azuma–Hoeffding tails | [`Stochastic/SGDRates.lean`](OptLean4/Stochastic/SGDRates.lean), [`Stochastic/Concentration.lean`](OptLean4/Stochastic/Concentration.lean) |
| **Online & Adaptive** | `ftrl_sqrt_regret`, `projected_adagrad_convex_regret_and_rate`, `amsgrad_online_regret` | $O(\sqrt{T})$ online regret for FTRL, box-projected AdaGrad, and projected AMSGrad | [`Online/FTRL.lean`](OptLean4/Online/FTRL.lean), [`Adaptive/AdaGrad.lean`](OptLean4/Adaptive/AdaGrad.lean), [`Adaptive/Adam.lean`](OptLean4/Adaptive/Adam.lean) |
| **Second-Order & Quasi-Newton** | `cubic_newton_complexity`, `bfgsUpdate_pos_def`, `standard_damped_newton_descent` | Global $O(\varepsilon^{-3/2})$ cubic Newton, Hilbert-space BFGS PD preservation, self-concordant Newton | [`SecondOrder/CubicNewton.lean`](OptLean4/SecondOrder/CubicNewton.lean), [`Deterministic/LineSearchBFGS.lean`](OptLean4/Deterministic/LineSearchBFGS.lean), [`SecondOrder/SelfConcordant.lean`](OptLean4/SecondOrder/SelfConcordant.lean) |
| **Nonconvex KL & SA** | `kl_half_gd_linear_rate`, `robbins_siegmund`, `two_timescale_coupled_convergence` | KL finite length & $\theta=1/2$ linear rate, a.s. Robbins–Siegmund, two-timescale SA | [`NonConvex/KurdykaLojasiewicz.lean`](OptLean4/NonConvex/KurdykaLojasiewicz.lean), [`StochasticApproximation/RobbinsSiegmund.lean`](OptLean4/StochasticApproximation/RobbinsSiegmund.lean), [`StochasticApproximation/TwoTimescale.lean`](OptLean4/StochasticApproximation/TwoTimescale.lean) |
| **Decentralized SGD** | `dsgd_smooth_convergence_linear_speedup` | Smooth nonconvex DSGD with heterogeneity $\zeta$ and $1/m$ independent-noise linear speedup | [`Distributed/DecentralizedSGD.lean`](OptLean4/Distributed/DecentralizedSGD.lean) |

---

## Library Structure (40 Modules · 441 Theorems)

<details>
<summary><strong>Foundations & Analytic Tools (4 modules)</strong></summary>

| Module | Summary |
| --- | --- |
| [`OptLean4.Basic`](OptLean4/Basic.lean) | Lipschitz gradients, strong convexity, PL condition, admissible steps, geometric recurrences, Mathlib convexity bridges |
| [`OptLean4.Oracle`](OptLean4/Oracle.lean) | Exact & stochastic gradient oracles, variance integrability, second-moment decomposition |
| [`OptLean4.Tools.Recurrences`](OptLean4/Tools/Recurrences.lean) | Geometric forcing bounds, diminishing-step inverse-time recurrences, positive-weight minimum bounds |
| [`OptLean4.Tools.ConvexSmooth`](OptLean4/Tools/ConvexSmooth.lean) | Convex gradient support, monotonicity, convex-smooth interpolation, Baillon–Haddad cocoercivity |

</details>

<details>
<summary><strong>Convex Analysis, Duality & Nonsmooth Splitting (6 modules)</strong></summary>

| Module | Summary |
| --- | --- |
| [`OptLean4.Duality.Fenchel`](OptLean4/Duality/Fenchel.lean) | Fenchel conjugates, Fenchel–Young equality, Fenchel–Moreau biconjugacy, infimal convolution $(f \square g)^* = f^* + g^*$ |
| [`OptLean4.Duality.Lagrange`](OptLean4/Duality/Lagrange.lean) | Weak duality, KKT stationarity & optimality certificates, Slater strong duality, KKT necessity |
| [`OptLean4.Duality.Monotone`](OptLean4/Duality/Monotone.lean) | Set-valued monotone operators, resolvent firm non-expansiveness, Cayley operator, Douglas–Rachford Fejér monotonicity |
| [`OptLean4.Nonsmooth.Proximal`](OptLean4/Nonsmooth/Proximal.lean) | Proximal operator properties, Moreau envelope gradient & $1/\lambda$-smoothness, ISTA $O(1/T)$, FISTA $O(1/(t+1)^2)$ |
| [`OptLean4.PrimalDual.ChambollePock`](OptLean4/PrimalDual/ChambollePock.lean) | Primal-first extrapolated PDHG updates, block energy stability, ergodic $O(1/T)$ saddle gap |
| [`OptLean4.PrimalDual.ADMM`](OptLean4/PrimalDual/ADMM.lean) | Two-block augmented Lagrangian ADMM, Lyapunov variational inequality, ergodic $O(1/T)$ primal–dual gap |

</details>

<details>
<summary><strong>Deterministic, Constrained, Minimax & Second-Order (8 modules)</strong></summary>

| Module | Summary |
| --- | --- |
| [`OptLean4.Deterministic.GradDescent`](OptLean4/Deterministic/GradDescent.lean) | FTC descent lemma, one-step decrease, convex $O(1/k)$, PL & strongly convex linear rates |
| [`OptLean4.Deterministic.LineSearchBFGS`](OptLean4/Deterministic/LineSearchBFGS.lean) | Armijo line search & $O(1/T)$ GD, Hilbert-space BFGS symmetry/secant/PD preservation, trust-region Cauchy decrease |
| [`OptLean4.Accelerated.Nesterov`](OptLean4/Accelerated/Nesterov.lean) | Coupled Nesterov acceleration: convex $O(1/(t+1)^2)$ and strongly convex $(1-\sqrt{\mu/L})^t$ rates |
| [`OptLean4.Constrained.FrankWolfe`](OptLean4/Constrained/FrankWolfe.lean) | Exact linear oracle, attained gap, feasible updates, $2LD^2/(t+2)$ rate |
| [`OptLean4.Constrained.ProjectedVI`](OptLean4/Constrained/ProjectedVI.lean) | Euclidean projection, projected GD $O(1/T)$, strongly monotone VI linear rate, projected extragradient $O(1/T)$ |
| [`OptLean4.Minimax.Extragradient`](OptLean4/Minimax/Extragradient.lean) | Unconstrained extragradient two-step update, comparator VI rate & bounded test-set supremum gap |
| [`OptLean4.SecondOrder.SelfConcordant`](OptLean4/SecondOrder/SelfConcordant.lean) | Actual Hessians, local seminorms, standard & conservative damped Newton descent, local quadratic convergence |
| [`OptLean4.SecondOrder.CubicNewton`](OptLean4/SecondOrder/CubicNewton.lean) | Indefinite Hessians, cubic Taylor model, derived stationarity, nonconvex descent, global $O(\varepsilon^{-3/2})$ complexity |

</details>

<details>
<summary><strong>Stochastic, Variance-Reduced, Online, Adaptive & Robust (16 modules)</strong></summary>

| Module | Summary |
| --- | --- |
| [`OptLean4.Stochastic.SGD`](OptLean4/Stochastic/SGD.lean) | Objective integrability, expected descent, fresh-sample processes, PL noise-ball & convex average-gap rates |
| [`OptLean4.Stochastic.Trajectory`](OptLean4/Stochastic/Trajectory.lean) | Measurable sampled recursion, filtered conditional oracles, tower-property descent, minibatch variance reduction |
| [`OptLean4.Stochastic.SGDRates`](OptLean4/Stochastic/SGDRates.lean) | Nonconvex $O(1/\sqrt{T})$ stationarity, PL $O(1/T)$ inverse-time rate, Jensen-based convex ergodic rate |
| [`OptLean4.Stochastic.Concentration`](OptLean4/Stochastic/Concentration.lean) | Conditional Hoeffding MGF, one-sided & two-sided Azuma–Hoeffding martingale concentration |
| [`OptLean4.FiniteSum.Basic`](OptLean4/FiniteSum/Basic.lean) | Certified finite-sum objectives, smoothness of averages, variance decomposition, control-variate bounds |
| [`OptLean4.FiniteSum.SVRG`](OptLean4/FiniteSum/SVRG.lean) | Unbiased SVRG estimator, $4L$ variance bound, Johnson–Zhang Theorem 1 factor, multi-epoch geometric convergence |
| [`OptLean4.FiniteSum.SAGA`](OptLean4/FiniteSum/SAGA.lean) | SAGA table refresh, variance bound, Lyapunov contraction, smooth strongly convex linear convergence |
| [`OptLean4.FiniteSum.SARAH`](OptLean4/FiniteSum/SARAH.lean) | Recursive SARAH/SPIDER estimator, orthogonal variance recursion, nonconvex epoch stationarity rate |
| [`OptLean4.Geometry.Bregman`](OptLean4/Geometry/Bregman.lean) | Bregman divergence nonnegativity, three-point identity, strong-convexity lower bound, relative smoothness |
| [`OptLean4.MirrorDescent.SMD`](OptLean4/MirrorDescent/SMD.lean) | Variational mirror update, filtered stochastic mirror descent, feasible weighted averages, ergodic $O(1/\sqrt{T})$ rate |
| [`OptLean4.Online.FTRL`](OptLean4/Online/FTRL.lean) | Online regret, Be-the-Leader lemma, FTRL stability, general & horizon-tuned $O(\sqrt{T})$ regret |
| [`OptLean4.Adaptive.Momentum`](OptLean4/Adaptive/Momentum.lean) | Heavy-ball update and Lyapunov decrease with coefficient $\beta/(2\alpha)$ |
| [`OptLean4.Adaptive.AdaGrad`](OptLean4/Adaptive/AdaGrad.lean) | Unprojected & box-projected AdaGrad adaptive regret and bounded-gradient $O(1/\sqrt{T})$ rates |
| [`OptLean4.Adaptive.Adam`](OptLean4/Adaptive/Adam.lean) | Projected AMSGrad process, moment invariants, weighted effective-step sum, online regret & static convergence |
| [`OptLean4.Robust.ClippedSGD`](OptLean4/Robust/ClippedSGD.lean) | Radial clipping, measurability/integrability, finite-variance bias & second-moment bounds, multi-step stationarity |
| [`OptLean4.Robust.HeavyTailed`](OptLean4/Robust/HeavyTailed.lean) | Bounded central $p$-th moments ($1 < p \le 2$), symmetric max-norm $(L_0, L_1)$-smoothness & local FTC descent |

</details>

<details>
<summary><strong>Nonconvex KL, Stochastic Approximation, Distributed & Paper Bridge (6 modules + root)</strong></summary>

| Module | Summary |
| --- | --- |
| [`OptLean4.NonConvex.KurdykaLojasiewicz`](OptLean4/NonConvex/KurdykaLojasiewicz.lean) | Concave KL desingularizers, finite path length, critical-limit GD convergence, KL-exponent $\theta = 1/2$ linear rate |
| [`OptLean4.StochasticApproximation.RobbinsSiegmund`](OptLean4/StochasticApproximation/RobbinsSiegmund.lean) | Predictable localization, full almost-supermartingale theorem with pathwise a.s. summable random errors |
| [`OptLean4.StochasticApproximation.SA`](OptLean4/StochasticApproximation/SA.lean) | Robbins–Monro updates, propagated moments, coercive drift, almost-sure and mean-square root convergence |
| [`OptLean4.StochasticApproximation.TwoTimescale`](OptLean4/StochasticApproximation/TwoTimescale.lean) | Coupled two-timescale SA process, timescale-separated Lyapunov recurrence, coupled tracking convergence |
| [`OptLean4.Distributed.DecentralizedSGD`](OptLean4/Distributed/DecentralizedSGD.lean) | Product $\ell^2$ network mixing, data heterogeneity, DSGD consensus & nonconvex convergence, $1/m$ linear speedup |
| [`OptLean4.Papers.Bridge`](OptLean4/Papers/Bridge.lean) | Reusable step schedules (`constStep`, `invSqrtStep`, `invTimeStep`) and scalar descent / coupled-Lyapunov helpers |
| [`OptLean4`](OptLean4.lean) | Public root entry point re-exporting all 40 modules |

</details>

---

## Papers & Source Attribution

The [`papers/`](papers/) directory contains:

- **[`papers/README.md`](papers/README.md)** — Full map of all 28 foundational publications to exact `OptLean4` modules and theorems.
- **[`papers/references.bib`](papers/references.bib)** — Ready-to-cite BibTeX bibliography.
- **[`papers/fetch_open_access.py`](papers/fetch_open_access.py)** — Optional script to download open-access reference PDFs locally into `papers/pdfs/` (gitignored).

---

## Verification & Reproducibility

- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` · **Mathlib:** `348837d3aa976624060d7c35c183fff587c5a24a`
- **Build:** `lake build` passes cleanly with `autoImplicit = false` and `warningAsError = true`.
- **Proof-gap scan:** `rg -n 'sorry|axiom|admit' OptLean4/` returns **0 matches**.
- **Axiom audit:** `#print axioms` on principal theorems confirms strictly `[propext, Classical.choice, Quot.sound]`.
- **Detailed audit trail:** See [`docs/guides/mathematical-scope.md`](docs/guides/mathematical-scope.md) and [`docs/guides/audit-history.md`](docs/guides/audit-history.md).

## License

Licensed under the [Apache License 2.0](LICENSE).
