window.OPTLEAN4_CATALOG = {
  "generatedAt": "2026-11-26",
  "leanVersion": "leanprover/lean4:v4.37.0-rc1",
  "moduleCount": 40,
  "theoremCount": 441.0,
  "defCount": 142.0,
  "modules": [
    {
      "module": "OptLean4.Accelerated.Nesterov",
      "path": "OptLean4/Accelerated/Nesterov.lean",
      "category": "Accelerated",
      "summary": "# Nesterov acceleration from actual coupled updates",
      "theoremCount": 9,
      "defCount": 7,
      "declarations": [
        {
          "kind": "def",
          "name": "nesterovTheta",
          "line": 14,
          "doc": "The polynomial momentum schedule for convex acceleration."
        },
        {
          "kind": "def",
          "name": "nesterovConvexStep",
          "line": 17,
          "doc": "A coupled Nesterov step; the pair stores the objective iterate and the momentum iterate."
        },
        {
          "kind": "def",
          "name": "nesterovIterate",
          "line": 22,
          "doc": "The actual recursively defined convex Nesterov trajectory."
        },
        {
          "kind": "def",
          "name": "nesterovPotential",
          "line": 27,
          "doc": "The convex accelerated Lyapunov potential with quadratic objective weight."
        },
        {
          "kind": "theorem",
          "name": "nesterovTheta_bounds",
          "line": 31,
          "doc": "Every convex acceleration weight is positive and at most one."
        },
        {
          "kind": "theorem",
          "name": "nesterovPotential_nonneg",
          "line": 39,
          "doc": "The accelerated potential is nonnegative at a global minimizer."
        },
        {
          "kind": "theorem",
          "name": "nesterov_convex_one_step",
          "line": 49,
          "doc": "Smooth descent and convex support prove the coupled one-step energy inequality."
        },
        {
          "kind": "theorem",
          "name": "nesterov_convex_potential_step",
          "line": 75,
          "doc": "The scheduled Nesterov potential decreases at every actual update."
        },
        {
          "kind": "theorem",
          "name": "nesterov_convex_rate",
          "line": 102,
          "doc": "Nesterov's actual convex iterates attain the quadratic objective rate after the first step."
        },
        {
          "kind": "theorem",
          "name": "norm_affine_combination_sq",
          "line": 127,
          "doc": "The exact squared-norm identity for an affine combination."
        },
        {
          "kind": "def",
          "name": "nesterovStrongStep",
          "line": 135,
          "doc": "The strongly convex coupled update, with coupling parameter `q = sqrt (μ / L)`."
        },
        {
          "kind": "def",
          "name": "nesterovStrongEnergy",
          "line": 140,
          "doc": "The strongly convex accelerated energy."
        },
        {
          "kind": "def",
          "name": "nesterovStrongIterate",
          "line": 144,
          "doc": "The actual recursively defined strongly convex accelerated trajectory."
        },
        {
          "kind": "theorem",
          "name": "nesterov_strong_energy_step",
          "line": 150,
          "doc": "Smooth descent and strong convexity contract the coupled accelerated energy."
        },
        {
          "kind": "theorem",
          "name": "nesterov_strongly_convex_step",
          "line": 197,
          "doc": "The strongly convex accelerated step has contraction factor `1 - sqrt (μ / L)`."
        },
        {
          "kind": "theorem",
          "name": "nesterov_strongly_convex_rate",
          "line": 208,
          "doc": "The recursively defined strongly convex iterates satisfy the accelerated geometric rate."
        }
      ]
    },
    {
      "module": "OptLean4.Adaptive.AdaGrad",
      "path": "OptLean4/Adaptive/AdaGrad.lean",
      "category": "Adaptive",
      "summary": "# AdaGrad accumulators and coordinate regret",
      "theoremCount": 15,
      "defCount": 4,
      "declarations": [
        {
          "kind": "def",
          "name": "adagradAccum",
          "line": 14,
          "doc": "A regularized cumulative sum over the first `T` observations."
        },
        {
          "kind": "theorem",
          "name": "adagradAccum_succ",
          "line": 18,
          "doc": "Accumulators add exactly the newly observed scalar."
        },
        {
          "kind": "theorem",
          "name": "adagradAccum_pos",
          "line": 24,
          "doc": "Positive regularization makes a nonnegative accumulator strictly positive."
        },
        {
          "kind": "theorem",
          "name": "adagrad_scalar_sum_telescope",
          "line": 29,
          "doc": "The adaptive scalar sum telescopes through differences of square roots."
        },
        {
          "kind": "theorem",
          "name": "adagrad_scalar_sum_lemma",
          "line": 48,
          "doc": "AdaGrad's core scalar sum bound, with `S (T-1)` equal to the accumulator after `T` observations."
        },
        {
          "kind": "theorem",
          "name": "sum_inv_sqrt_succ_le",
          "line": 57,
          "doc": "The inverse-square-root step schedule has cumulative weight at most `2√T`."
        },
        {
          "kind": "theorem",
          "name": "weighted_distance_telescope",
          "line": 74,
          "doc": "Increasing nonnegative weights telescope squared-distance potentials bounded by `B`."
        },
        {
          "kind": "theorem",
          "name": "adagrad_coordinate_regret",
          "line": 87,
          "doc": "The exact coordinate AdaGrad recursion gives a regret bound in its cumulative gradient norm."
        },
        {
          "kind": "theorem",
          "name": "adagrad_projected_coordinate_regret",
          "line": 128,
          "doc": "The scalar projection variational inequality gives AdaGrad regret against a feasible comparator."
        },
        {
          "kind": "def",
          "name": "ergodicAverage",
          "line": 179,
          "doc": "The arithmetic average of the first `T` iterates."
        },
        {
          "kind": "theorem",
          "name": "convex_regret_to_rate",
          "line": 183,
          "doc": "Convexity turns a finite regret bound into an objective bound at the arithmetic average."
        },
        {
          "kind": "structure",
          "name": "AdaGradProcess",
          "line": 199,
          "doc": "Coordinate AdaGrad on a finite-dimensional Euclidean space, with exact accumulator and iterate updates."
        },
        {
          "kind": "theorem",
          "name": "AdaGradProcess.accumulator_eq",
          "line": 212,
          "doc": "AdaGrad's stored accumulator equals the sum of its past squared gradients."
        },
        {
          "kind": "theorem",
          "name": "adagrad_convex_regret_and_rate",
          "line": 221,
          "doc": "Coordinate-bounded AdaGrad has an adaptive convex regret bound and an ergodic objective bound."
        },
        {
          "kind": "theorem",
          "name": "adagrad_bounded_gradient_rate",
          "line": 265,
          "doc": "Bounded coordinate gradients make the AdaGrad ergodic bound explicitly of order `T⁻¹/²`."
        },
        {
          "kind": "structure",
          "name": "ProjectedAdaGradProcess",
          "line": 301,
          "doc": "AdaGrad with coordinate projection onto a fixed box, characterized by projection optimality."
        },
        {
          "kind": "theorem",
          "name": "ProjectedAdaGradProcess.accumulator_eq",
          "line": 320,
          "doc": "AdaGrad's stored accumulator equals the sum of its past squared gradients."
        },
        {
          "kind": "theorem",
          "name": "projected_adagrad_convex_regret_and_rate",
          "line": 329,
          "doc": "Coordinate-bounded AdaGrad has an adaptive convex regret bound and an ergodic objective bound."
        },
        {
          "kind": "theorem",
          "name": "projected_adagrad_bounded_gradient_rate",
          "line": 381,
          "doc": "Bounded coordinate gradients make the AdaGrad ergodic bound explicitly of order `T⁻¹/²`."
        }
      ]
    },
    {
      "module": "OptLean4.Adaptive.Adam",
      "path": "OptLean4/Adaptive/Adam.lean",
      "category": "Adaptive",
      "summary": "# Projected AMSGrad with decaying momentum\n\nThe schedule and projection follow the convex paper variant. Nonnegative\nregularization includes both the paper's zero-regularization case and practical\npositive regularization. Only step-weighted effective sums are asserted.",
      "theoremCount": 24,
      "defCount": 9,
      "declarations": [
        {
          "kind": "structure",
          "name": "AMSGradParameters",
          "line": 17,
          "doc": "Parameters for the projected, inverse-square-root, geometrically decaying-momentum AMSGrad variant."
        },
        {
          "kind": "def",
          "name": "AMSGradParameters.beta",
          "line": 46,
          "doc": "The decaying first-moment coefficient at zero-based time `t`."
        },
        {
          "kind": "def",
          "name": "AMSGradParameters.stepSize",
          "line": 50,
          "doc": "The paper's inverse-square-root step schedule at zero-based time `t`."
        },
        {
          "kind": "theorem",
          "name": "AMSGradParameters.beta1_lt_one",
          "line": 54,
          "doc": "The compatibility condition implies the first-moment coefficient is less than one."
        },
        {
          "kind": "theorem",
          "name": "AMSGradParameters.beta_bounds",
          "line": 62,
          "doc": "Every scheduled first-moment coefficient is a convex-combination weight."
        },
        {
          "kind": "theorem",
          "name": "AMSGradParameters.stepSize_pos",
          "line": 71,
          "doc": "All inverse-square-root steps are positive."
        },
        {
          "kind": "def",
          "name": "IsDiagonalProjection",
          "line": 75,
          "doc": "First-order characterization of projection in a nonnegative diagonal metric."
        },
        {
          "kind": "theorem",
          "name": "diagonal_projection_distance_le",
          "line": 80,
          "doc": "A diagonal metric projection cannot increase weighted distance to a feasible comparator."
        },
        {
          "kind": "def",
          "name": "amsgradTrial",
          "line": 96,
          "doc": "The unprojected diagonal trial point used inside an AMSGrad step."
        },
        {
          "kind": "structure",
          "name": "AMSGradProcess",
          "line": 101,
          "doc": "Actual AMSGrad moment recursions followed by diagonal-metric projection."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.vhat_mono_step",
          "line": 134,
          "doc": "Running second-moment maxima are nondecreasing."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.momentum_bound",
          "line": 138,
          "doc": "Bounded coordinate gradients bound every first moment."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.variance_bounds",
          "line": 155,
          "doc": "Exponential second moments stay between zero and the squared gradient bound."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.max_variance_bounds",
          "line": 171,
          "doc": "The running maximum inherits the second-moment bounds."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.momentum_variance_bound",
          "line": 180,
          "doc": "The first-moment square is controlled by the maximum second moment, including zero-weight coordinates."
        },
        {
          "kind": "def",
          "name": "AMSGradProcess.weight",
          "line": 205,
          "doc": "The diagonal projection weight after `t` observations."
        },
        {
          "kind": "def",
          "name": "AMSGradProcess.metricWeight",
          "line": 209,
          "doc": "The cumulative metric weight, including the inverse step size."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.weight_nonneg",
          "line": 213,
          "doc": "Projection weights are nonnegative."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.weight_mono",
          "line": 217,
          "doc": "Projection weights are nondecreasing."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.weight_bound",
          "line": 222,
          "doc": "Projection weights are bounded by the regularized gradient bound."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.metricWeight_mono",
          "line": 228,
          "doc": "Including the inverse-square-root schedule preserves metric monotonicity."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.step_metric",
          "line": 235,
          "doc": "The step scale cancels the cumulative inverse-step metric."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.momentum_eq_zero_of_weight_eq_zero",
          "line": 244,
          "doc": "Zero metric coordinates also have zero momentum, so they cause no singular update term."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.effective_ratio_bound",
          "line": 257,
          "doc": "The moment-to-metric ratio is uniformly bounded without positive regularization."
        },
        {
          "kind": "theorem",
          "name": "amsgrad_effective_step_sum_lemma",
          "line": 274,
          "doc": "The step-weighted effective AMSGrad sum is at most an explicit multiple of `√T`."
        },
        {
          "kind": "theorem",
          "name": "AMSGradParameters.beta_sum_le",
          "line": 298,
          "doc": "The total decaying momentum weight is bounded independently of the horizon."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.momentum_distance_step",
          "line": 317,
          "doc": "The projected update pays for the momentum pairing with weighted distance progress."
        },
        {
          "kind": "def",
          "name": "amsgradRateConstant",
          "line": 356,
          "doc": "An explicit leading constant for the projected AMSGrad regret bound."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.momentum_regret_bound",
          "line": 361,
          "doc": "Summed momentum pairings are controlled by the monotone metric and the weighted effective-step sum."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.gradient_momentum_pairing",
          "line": 410,
          "doc": "Geometrically decaying momentum introduces a summable error in each comparator pairing."
        },
        {
          "kind": "theorem",
          "name": "amsgrad_online_regret",
          "line": 433,
          "doc": "Online convex regret for time-varying losses under the paper schedules. This bounded-gradient estimate is distinct from the paper's data-dependent Theorem 4 constant."
        },
        {
          "kind": "theorem",
          "name": "amsgrad_convex_convergence",
          "line": 470,
          "doc": "Projected AMSGrad has an explicit inverse-square-root convex ergodic rate under the paper schedules. The additional inverse-time term is the summable decaying-momentum error."
        },
        {
          "kind": "theorem",
          "name": "AMSGradProcess.ergodicAverage_mem",
          "line": 490,
          "doc": "Convex feasibility is preserved by the arithmetic output average."
        }
      ]
    },
    {
      "module": "OptLean4.Adaptive.Momentum",
      "path": "OptLean4/Adaptive/Momentum.lean",
      "category": "Adaptive",
      "summary": "# Heavy-ball momentum\n\nThe Hilbert-space statement specializes directly to finite-dimensional\n`EuclideanSpace ℝ (Fin d)` without changing the Lyapunov constant.",
      "theoremCount": 2,
      "defCount": 2,
      "declarations": [
        {
          "kind": "def",
          "name": "heavyBallStep",
          "line": 18,
          "doc": "One Polyak heavy-ball step from the previous and current iterates."
        },
        {
          "kind": "def",
          "name": "heavyBallEnergy",
          "line": 22,
          "doc": "The heavy-ball Lyapunov energy, with kinetic coefficient `β/(2α)`."
        },
        {
          "kind": "theorem",
          "name": "heavy_ball_lyapunov_descent",
          "line": 29,
          "doc": "Heavy-ball energy decreases for positive steps at most `2(1-β)/L` and nonnegative momentum. These step restrictions with `L > 0` also imply `β < 1`."
        },
        {
          "kind": "theorem",
          "name": "heavy_ball_energy_monotone",
          "line": 54,
          "doc": "The heavy-ball energy is monotone along a trajectory satisfying the momentum recursion."
        }
      ]
    },
    {
      "module": "OptLean4.Basic",
      "path": "OptLean4/Basic.lean",
      "category": "Core",
      "summary": "# First-order optimization assumptions\n\nAll objectives are defined on a complete real inner product space.\nThe first-order strong-convexity predicate intentionally records the supporting\nquadratic inequality; smoothness separately identifies its vector field as a gradient.",
      "theoremCount": 6,
      "defCount": 5,
      "declarations": [
        {
          "kind": "def",
          "name": "HasLipschitzGradient",
          "line": 24,
          "doc": "A globally differentiable objective with an `L`-Lipschitz gradient."
        },
        {
          "kind": "def",
          "name": "IsStrongConvexWithGrad",
          "line": 29,
          "doc": "The global first-order supporting-quadratic inequality with curvature `μ`."
        },
        {
          "kind": "def",
          "name": "SatisfiesPL",
          "line": 34,
          "doc": "The Polyak–Łojasiewicz inequality relative to a reference objective value. This predicate does not itself assert that `f_star` is a minimum."
        },
        {
          "kind": "def",
          "name": "IsAdmissibleStep",
          "line": 38,
          "doc": "A positive constant step no larger than the reciprocal smoothness constant."
        },
        {
          "kind": "def",
          "name": "gradientStep",
          "line": 42,
          "doc": "One first-order update using the supplied direction field."
        },
        {
          "kind": "theorem",
          "name": "HasLipschitzGradient.continuous",
          "line": 46,
          "doc": "A smooth objective is continuous."
        },
        {
          "kind": "theorem",
          "name": "IsStrongConvexWithGrad.satisfies_pl",
          "line": 52,
          "doc": "Strong convexity implies PL relative to the value at any reference point."
        },
        {
          "kind": "theorem",
          "name": "IsStrongConvexWithGrad.convex_on",
          "line": 68,
          "doc": "The supporting-quadratic condition implies Mathlib's native convexity predicate."
        },
        {
          "kind": "theorem",
          "name": "IsStrongConvexWithGrad.strong_convex_on",
          "line": 91,
          "doc": "The first-order supporting-quadratic condition implies Mathlib's strong convexity."
        },
        {
          "kind": "theorem",
          "name": "affine_recurrence_bound",
          "line": 107,
          "doc": "A scalar affine recurrence has an exact geometric upper bound."
        },
        {
          "kind": "theorem",
          "name": "affine_recurrence_noise_bound",
          "line": 119,
          "doc": "Dropping the nonnegative transient correction gives the usual noise-ball bound."
        }
      ]
    },
    {
      "module": "OptLean4.Constrained.FrankWolfe",
      "path": "OptLean4/Constrained/FrankWolfe.lean",
      "category": "Constrained",
      "summary": "# Frank–Wolfe with an exact linear minimization oracle\n\nThe diameter-only rate starts at iteration one: the initial objective gap can\nbe arbitrarily large even for a linear objective on a fixed bounded interval.",
      "theoremCount": 7,
      "defCount": 5,
      "declarations": [
        {
          "kind": "def",
          "name": "fwGap",
          "line": 17,
          "doc": "The Frank–Wolfe dual gap over a specified feasible set."
        },
        {
          "kind": "def",
          "name": "IsFWOracle",
          "line": 21,
          "doc": "An exact feasible linear minimization oracle; this is an algorithmic condition, not a rate."
        },
        {
          "kind": "def",
          "name": "fwStep",
          "line": 25,
          "doc": "The convex-combination Frank–Wolfe update."
        },
        {
          "kind": "def",
          "name": "fwStepSize",
          "line": 28,
          "doc": "The standard zero-based Frank–Wolfe step schedule."
        },
        {
          "kind": "theorem",
          "name": "fwStepSize_bounds",
          "line": 31,
          "doc": "Every scheduled Frank–Wolfe step is positive and at most one."
        },
        {
          "kind": "theorem",
          "name": "fwGap_eq_oracle",
          "line": 37,
          "doc": "An exact oracle attains the supremum defining the gap and supplies its boundedness."
        },
        {
          "kind": "theorem",
          "name": "fwGap_bounds_objective",
          "line": 52,
          "doc": "The Frank–Wolfe gap bounds the objective gap against any feasible comparator."
        },
        {
          "kind": "theorem",
          "name": "frank_wolfe_one_step",
          "line": 62,
          "doc": "Smoothness gives the Frank–Wolfe one-step descent inequality with an explicit squared diameter."
        },
        {
          "kind": "structure",
          "name": "FrankWolfeProcess",
          "line": 72,
          "doc": "Actual iterates and exact oracle calls for the prescribed Frank–Wolfe schedule."
        },
        {
          "kind": "theorem",
          "name": "FrankWolfeProcess.feasible",
          "line": 86,
          "doc": "Convexity of the feasible set preserves feasibility of every Frank–Wolfe iterate."
        },
        {
          "kind": "theorem",
          "name": "FrankWolfeProcess.gap_step",
          "line": 96,
          "doc": "Convexity and the linear oracle give the objective-gap recurrence from the actual updates."
        },
        {
          "kind": "theorem",
          "name": "frank_wolfe_rate",
          "line": 112,
          "doc": "The classical diameter-only rate holds after at least one exact Frank–Wolfe step."
        }
      ]
    },
    {
      "module": "OptLean4.Constrained.ProjectedVI",
      "path": "OptLean4/Constrained/ProjectedVI.lean",
      "category": "Constrained",
      "summary": "# Euclidean projection, projected gradient descent, and constrained variational inequalities\n\nThis module formalizes constrained optimization and variational inequalities on a\nconvex set `K ⊆ E`:\n\n1. Euclidean projection `IsProjection K x p` (`p ∈ K ∧ ∀ z ∈ K, ⟨x - p, z - p⟩ ≤ 0`),\n   nearest-point minimization, uniqueness, firm non-expansiveness, and non-expansiveness.\n2. Projected gradient descent (`projected_gd_step_bound`, `projected_gd_convex_rate`)\n   achieving `O(1 / T)` on `L`-smooth convex objectives over `K`.\n3. Constrained variational inequalities `IsVISolution K F x_star`, projection fixed-point\n   characterization (`vi_iff_projection_fixed_point`), geometric convergence for strongly\n   monotone Lipschitz operators (`projected_vi_strongly_monotone_rate`), and Korpelevich's\n   projected extragradient `O(1 / T)` ergodic Minty VI rate (`projected_extragradient_vi_rate`).",
      "theoremCount": 10,
      "defCount": 2,
      "declarations": [
        {
          "kind": "def",
          "name": "IsProjection",
          "line": 32,
          "doc": "Exact Euclidean projection `p = Π_K(x)` via the variational inequality characterization."
        },
        {
          "kind": "theorem",
          "name": "IsProjection.minimizes",
          "line": 36,
          "doc": "The variational characterization implies nearest-point minimization on `K`."
        },
        {
          "kind": "theorem",
          "name": "IsProjection.firmly_nonexpansive",
          "line": 46,
          "doc": "Euclidean projection is firmly non-expansive: `‖p₁ - p₂‖² ≤ ⟨x₁ - x₂, p₁ - p₂⟩`."
        },
        {
          "kind": "theorem",
          "name": "IsProjection.unique",
          "line": 59,
          "doc": "Euclidean projection onto `K` is unique."
        },
        {
          "kind": "theorem",
          "name": "IsProjection.nonexpansive",
          "line": 67,
          "doc": "Euclidean projection is non-expansive: `‖p₁ - p₂‖ ≤ ‖x₁ - x₂‖`."
        },
        {
          "kind": "theorem",
          "name": "projected_gd_step_bound",
          "line": 85,
          "doc": "Fundamental one-step inequality for projected gradient descent on a convex set `K`: `f(x⁺) - f(z) ≤ (L / 2) * (‖x - z‖² - ‖x⁺ - z‖²)`."
        },
        {
          "kind": "theorem",
          "name": "projected_gd_convex_rate",
          "line": 113,
          "doc": "Projected gradient descent with step `1 / L` on a convex set `K` achieves an `O(1 / T)` objective gap `f(X_T) - f(z) ≤ L ‖X_0 - z‖² / (2 T)` for every `z ∈ K`."
        },
        {
          "kind": "def",
          "name": "IsVISolution",
          "line": 154,
          "doc": "A solution `x_star ∈ K` to the constrained variational inequality `VI(K, F)`: `⟨F x_star, z - x_star⟩ ≥ 0` for all `z ∈ K`."
        },
        {
          "kind": "theorem",
          "name": "vi_iff_projection_fixed_point",
          "line": 159,
          "doc": "Fixed-point characterization: for any `α > 0`, `x_star` solves `VI(K, F)` if and only if `x_star = Π_K(x_star - α • F x_star)`."
        },
        {
          "kind": "theorem",
          "name": "projected_vi_strongly_monotone_rate",
          "line": 177,
          "doc": "Strongly monotone Lipschitz variational inequalities converge geometrically under projected forward steps `X_{k+1} = Π_K(X_k - α • F X_k)` for `0 < α ≤ μ / L²`."
        },
        {
          "kind": "theorem",
          "name": "projected_extragradient_step",
          "line": 218,
          "doc": "Projected Korpelevich extragradient one-step distance inequality on a convex set `K`: for `y = Π_K(x - α • F x)` and `x⁺ = Π_K(x - α • F y)` with `0 < α ≤ 1 / L`, `2 α ⟨F y, y - z⟩ ≤ ‖x - z‖² - ‖x⁺ - z‖²` for every `z ∈ K`."
        },
        {
          "kind": "theorem",
          "name": "projected_extragradient_vi_rate",
          "line": 266,
          "doc": "Korpelevich's projected extragradient method on a convex set `K` achieves an `O(1 / T)` ergodic Minty variational-inequality rate for monotone `L`-Lipschitz operators `F` with `0 < α ≤ 1 / L`."
        }
      ]
    },
    {
      "module": "OptLean4.Deterministic.GradDescent",
      "path": "OptLean4/Deterministic/GradDescent.lean",
      "category": "Deterministic",
      "summary": "# Gradient descent\n\nThe smoothness inequality is proved by integrating the directional derivative\nalong the segment joining the two points. Linear convergence uses the PL\ninequality and an explicitly nonnegative contraction factor.",
      "theoremCount": 10,
      "defCount": 0,
      "declarations": [
        {
          "kind": "theorem",
          "name": "descent_lemma",
          "line": 24,
          "doc": "The descent lemma, obtained from FTC along `t ↦ x + t • (y - x)`."
        },
        {
          "kind": "theorem",
          "name": "gd_step_upper_bound",
          "line": 62,
          "doc": "The smooth quadratic upper bound after an arbitrary gradient step."
        },
        {
          "kind": "theorem",
          "name": "gd_one_step_descent",
          "line": 71,
          "doc": "A positive step of at most `1 / L` decreases the objective by a gradient-square term."
        },
        {
          "kind": "theorem",
          "name": "gd_pl_one_step",
          "line": 82,
          "doc": "PL gives a one-step contraction whenever the step is admissible."
        },
        {
          "kind": "theorem",
          "name": "gd_pl_rate",
          "line": 90,
          "doc": "Constant-step gradient descent converges geometrically under PL."
        },
        {
          "kind": "theorem",
          "name": "gd_pl_linear_rate",
          "line": 106,
          "doc": "With step `1 / L`, PL yields the factor `1 - μ / L`; `μ ≤ L` ensures its sign."
        },
        {
          "kind": "theorem",
          "name": "gd_strong_convex_linear_rate",
          "line": 116,
          "doc": "Strong convexity specializes the PL linear rate to a reference point's objective value."
        },
        {
          "kind": "theorem",
          "name": "gd_convex_distance_step",
          "line": 124,
          "doc": "For a convex objective, one step pays for its objective gap with squared distance."
        },
        {
          "kind": "theorem",
          "name": "gd_convex_sum_bound",
          "line": 143,
          "doc": "Telescoping the convex distance estimate controls the sum of objective gaps."
        },
        {
          "kind": "theorem",
          "name": "gd_convex_rate",
          "line": 158,
          "doc": "The last iterate of convex gradient descent has an `O(1/k)` objective gap."
        }
      ]
    },
    {
      "module": "OptLean4.Deterministic.LineSearchBFGS",
      "path": "OptLean4/Deterministic/LineSearchBFGS.lean",
      "category": "Deterministic",
      "summary": "# Armijo line search and BFGS quasi-Newton updates\n\nThis module formalizes two classical pillars of deterministic smooth optimization:\n\n1. **Armijo sufficient-decrease line search** (`SatisfiesArmijo`): every step\n   `0 < α ≤ 2 (1 - c₁) / L` satisfies Armijo for `-∇f(x)` on an `L`-smooth objective\n   (`armijo_exists_step`), and any Armijo gradient trajectory with steps bounded below\n   by `α_min > 0` achieves `O(1 / T)` stationarity (`armijo_gd_convergence`).\n2. **BFGS quasi-Newton updates** (`bfgsUpdate`) on a real Hilbert space: exact\n   symmetry preservation (`bfgsUpdate_symmetric`), exact secant equation\n   `B₊ s = y` (`bfgsUpdate_secant`), and positive-definiteness preservation under\n   the curvature condition `⟨y, s⟩ > 0` (`bfgsUpdate_pos_def`).",
      "theoremCount": 9,
      "defCount": 7,
      "declarations": [
        {
          "kind": "def",
          "name": "SatisfiesArmijo",
          "line": 30,
          "doc": "The Armijo sufficient-decrease condition at `x` along direction `d` with step `α` and slope parameter `c₁`."
        },
        {
          "kind": "theorem",
          "name": "armijo_exists_step",
          "line": 37,
          "doc": "On an `L`-smooth objective (`L > 0`), every step `0 ≤ α ≤ 2 (1 - c₁) / L` satisfies the Armijo condition for the steepest descent direction `-g x`."
        },
        {
          "kind": "theorem",
          "name": "armijo_gd_convergence",
          "line": 55,
          "doc": "Any gradient trajectory using Armijo steps bounded below by `α_min > 0` on a lower-bounded objective attains `O(1 / T)` average squared-gradient stationarity."
        },
        {
          "kind": "def",
          "name": "IsSymmetricOp",
          "line": 92,
          "doc": "A bounded linear operator `B` is symmetric if `⟨u, B v⟩ = ⟨v, B u⟩` for all `u, v`."
        },
        {
          "kind": "def",
          "name": "IsPosDefOp",
          "line": 96,
          "doc": "A bounded linear operator `B` is positive definite if `⟨v, B v⟩ > 0` for all `v ≠ 0`."
        },
        {
          "kind": "theorem",
          "name": "IsPosDefOp.nonneg",
          "line": 100,
          "doc": "Positive definite operators are nonnegative on all vectors."
        },
        {
          "kind": "def",
          "name": "bfgsUpdate",
          "line": 108,
          "doc": "The rank-two BFGS Hessian-approximation update in Hilbert space: `B₊ v = B v - (⟨B s, v⟩ / ⟨s, B s⟩) • B s + (⟨y, v⟩ / ⟨y, s⟩) • y`."
        },
        {
          "kind": "theorem",
          "name": "bfgsUpdate_apply",
          "line": 113,
          "doc": "Explicit action of `bfgsUpdate B s y` on a vector `v`."
        },
        {
          "kind": "theorem",
          "name": "bfgsUpdate_symmetric",
          "line": 120,
          "doc": "The BFGS update preserves symmetry."
        },
        {
          "kind": "theorem",
          "name": "bfgsUpdate_secant",
          "line": 130,
          "doc": "The BFGS update satisfies the exact secant equation `B₊ s = y` whenever `⟨s, B s⟩ ≠ 0` and `⟨y, s⟩ ≠ 0`."
        },
        {
          "kind": "theorem",
          "name": "bfgsUpdate_pos_def",
          "line": 138,
          "doc": "The BFGS update preserves positive definiteness whenever `B` is symmetric positive definite, `s ≠ 0`, and the curvature condition `⟨y, s⟩ > 0` holds."
        },
        {
          "kind": "def",
          "name": "trustRegionModel",
          "line": 210,
          "doc": "Quadratic trust-region model `m(s) = ⟨g, s⟩ + (1 / 2) ⟨s, B s⟩`."
        },
        {
          "kind": "def",
          "name": "cauchyTau",
          "line": 215,
          "doc": "The Cauchy-point step length scaling `τ ∈ [0, 1]` along `-g` inside the trust region of radius `Δ`."
        },
        {
          "kind": "def",
          "name": "cauchyStep",
          "line": 219,
          "doc": "The trust-region Cauchy point `s_C = -(τ * Δ / ‖g‖) • g` (or `0` when `g = 0`)."
        },
        {
          "kind": "theorem",
          "name": "cauchyStep_norm_le",
          "line": 224,
          "doc": "The Cauchy point lies inside the trust-region ball `‖s_C‖ ≤ Δ` whenever `0 ≤ Δ`."
        },
        {
          "kind": "theorem",
          "name": "trust_region_cauchy_decrease",
          "line": 250,
          "doc": "Powell / Nocedal–Wright Cauchy-point decrease theorem: for any trust-region radius `Δ > 0` and curvature bound `‖B‖ ≤ M` (`M > 0`), `-m(s_C) ≥ (1 / 2) * ‖g‖ * min Δ (‖g‖ / M)`."
        }
      ]
    },
    {
      "module": "OptLean4.Distributed.DecentralizedSGD",
      "path": "OptLean4/Distributed/DecentralizedSGD.lean",
      "category": "Distributed",
      "summary": "# Doubly stochastic mixing and decentralized consensus\n\nNetwork states carry the product ℓ² norm, not the supremum norm on function spaces.\nThe average update is exact even when local directions are evaluated at different nodes.\nContraction is a separate spectral assumption; double stochasticity alone does not imply it.",
      "theoremCount": 49,
      "defCount": 12,
      "declarations": [
        {
          "kind": "abbrev",
          "name": "NetworkState",
          "line": 22,
          "doc": "A finite network of vectors, equipped with the product ℓ² geometry."
        },
        {
          "kind": "structure",
          "name": "DoublyStochastic",
          "line": 25,
          "doc": "Nonnegative mixing weights with unit row and column sums."
        },
        {
          "kind": "def",
          "name": "networkMean",
          "line": 36,
          "doc": "Uniform average of the node states."
        },
        {
          "kind": "def",
          "name": "networkBroadcast",
          "line": 39,
          "doc": "Broadcast a vector to all nodes."
        },
        {
          "kind": "def",
          "name": "networkCenter",
          "line": 42,
          "doc": "The centered network state measures disagreement."
        },
        {
          "kind": "def",
          "name": "networkMix",
          "line": 46,
          "doc": "Matrix mixing of all node vectors."
        },
        {
          "kind": "def",
          "name": "decentralizedStep",
          "line": 50,
          "doc": "A decentralized gradient/gossip step with local directions `G`."
        },
        {
          "kind": "theorem",
          "name": "networkMean_sub",
          "line": 54,
          "doc": "Averaging commutes with subtraction."
        },
        {
          "kind": "theorem",
          "name": "networkMean_smul",
          "line": 58,
          "doc": "Averaging commutes with scalar multiplication."
        },
        {
          "kind": "theorem",
          "name": "networkMean_broadcast",
          "line": 64,
          "doc": "The average of a broadcast vector is that vector on a nonempty network."
        },
        {
          "kind": "theorem",
          "name": "networkBroadcast_sub",
          "line": 69,
          "doc": "Broadcasting commutes with subtraction."
        },
        {
          "kind": "theorem",
          "name": "networkBroadcast_smul",
          "line": 76,
          "doc": "Broadcasting commutes with scalar multiplication."
        },
        {
          "kind": "theorem",
          "name": "networkCenter_sub",
          "line": 83,
          "doc": "Centering commutes with subtraction."
        },
        {
          "kind": "theorem",
          "name": "networkCenter_smul",
          "line": 89,
          "doc": "Centering commutes with scalar multiplication."
        },
        {
          "kind": "theorem",
          "name": "networkMean_mix",
          "line": 94,
          "doc": "Column stochasticity preserves the network average under mixing."
        },
        {
          "kind": "theorem",
          "name": "networkMix_broadcast",
          "line": 101,
          "doc": "Row stochasticity fixes every consensus state."
        },
        {
          "kind": "theorem",
          "name": "consensus_average_preserved",
          "line": 108,
          "doc": "The exact central-like average update for arbitrary local directions."
        },
        {
          "kind": "structure",
          "name": "HasConsensusContraction",
          "line": 115,
          "doc": "Spectral contraction on the disagreement subspace in the product ℓ² norm."
        },
        {
          "kind": "theorem",
          "name": "networkCenter_step",
          "line": 125,
          "doc": "The disagreement update separates the mixed state and centered local directions."
        },
        {
          "kind": "theorem",
          "name": "consensus_error_step",
          "line": 133,
          "doc": "Local gradient disagreement is the forcing term in the consensus recurrence."
        },
        {
          "kind": "theorem",
          "name": "decentralized_consensus_bound",
          "line": 143,
          "doc": "A constant step and uniformly bounded direction disagreement give a geometric transient and an explicit consensus error floor."
        },
        {
          "kind": "theorem",
          "name": "consensus_square_step",
          "line": 163,
          "doc": "Young's inequality converts the linear consensus recursion to a square-summable forcing recursion with the same contraction factor."
        },
        {
          "kind": "theorem",
          "name": "decentralized_consensus_convergence",
          "line": 175,
          "doc": "Square-summable steps imply vanishing consensus error for bounded local disagreement."
        },
        {
          "kind": "theorem",
          "name": "gossip_convergence",
          "line": 207,
          "doc": "Pure gossip converges geometrically to the broadcast initial average."
        },
        {
          "kind": "theorem",
          "name": "uniform_doubly_stochastic",
          "line": 234,
          "doc": "Uniform averaging is a concrete doubly stochastic matrix on every nonempty network."
        },
        {
          "kind": "theorem",
          "name": "uniform_networkMix",
          "line": 241,
          "doc": "Uniform mixing produces exact consensus in one step."
        },
        {
          "kind": "theorem",
          "name": "uniform_consensus_contraction",
          "line": 249,
          "doc": "Uniform mixing witnesses the spectral contraction assumption with factor zero."
        },
        {
          "kind": "theorem",
          "name": "decentralized_expected_square_step",
          "line": 261,
          "doc": "Random local directions satisfy the integrated squared-consensus recursion whenever their centered second moments are finite. Independence and unbiasedness are not needed for this bound."
        },
        {
          "kind": "theorem",
          "name": "decentralized_mean_square_consensus",
          "line": 289,
          "doc": "Square-summable steps and bounded expected direction disagreement give mean-square consensus. This conclusion concerns disagreement, not optimality of the network average."
        },
        {
          "kind": "theorem",
          "name": "network_gradient_bias",
          "line": 321,
          "doc": "Lipschitz local gradients quantify the bias caused by evaluating them at different nodes."
        },
        {
          "kind": "theorem",
          "name": "decentralized_consensus_square_sum",
          "line": 335,
          "doc": "A finite-horizon bound on accumulated squared disagreement from the actual network updates."
        },
        {
          "kind": "theorem",
          "name": "perturbed_gradient_descent_step",
          "line": 365,
          "doc": "A smooth gradient step with an arbitrary direction error has an explicit descent penalty."
        },
        {
          "kind": "theorem",
          "name": "decentralized_stationarity_bound",
          "line": 394,
          "doc": "Objective stationarity along the network average, retaining the actual averaged-direction error. Local evaluation bias is not silently treated as unbiased noise at the average."
        },
        {
          "kind": "theorem",
          "name": "decentralized_stationarity_rate",
          "line": 419,
          "doc": "The averaged squared gradient is controlled by an inverse-horizon initial-gap term and the mean squared error of the actual averaged local directions."
        },
        {
          "kind": "theorem",
          "name": "decentralized_gradient_stationarity_rate",
          "line": 437,
          "doc": "A closed stationarity bound for actual decentralized component-gradient steps. Consensus controls the local-evaluation bias, so no unspecified direction-error term remains in this rate."
        },
        {
          "kind": "theorem",
          "name": "networkState_norm_sq",
          "line": 477,
          "doc": "The squared product `ℓ²` norm equals the sum of squared node norms."
        },
        {
          "kind": "def",
          "name": "networkConsensusError",
          "line": 482,
          "doc": "Mean per-node squared disagreement across the network."
        },
        {
          "kind": "theorem",
          "name": "networkConsensusError_eq",
          "line": 486,
          "doc": "Mean per-node consensus error equals the normalized squared `ℓ²` norm of `networkCenter`."
        },
        {
          "kind": "theorem",
          "name": "networkConsensusError_nonneg",
          "line": 492,
          "doc": "Mean per-node consensus error is nonnegative."
        },
        {
          "kind": "theorem",
          "name": "norm_add_three_sq_le",
          "line": 498,
          "doc": "Three-term squared triangle inequality."
        },
        {
          "kind": "theorem",
          "name": "norm_finiteMean_sq_le",
          "line": 506,
          "doc": "Squared Jensen inequality for `finiteMean` on a nonempty index set."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_integral_eq",
          "line": 517,
          "doc": "Scalar finite averaging commutes with Bochner integration."
        },
        {
          "kind": "theorem",
          "name": "networkMean_integral_eq",
          "line": 523,
          "doc": "Hilbert-space finite averaging commutes with Bochner integration."
        },
        {
          "kind": "def",
          "name": "networkOracleDir",
          "line": 531,
          "doc": "Network vector of stochastic node gradients evaluated at each node's local state."
        },
        {
          "kind": "theorem",
          "name": "networkOracleDir_mean_memLp",
          "line": 537,
          "doc": "The averaged stochastic node direction is `L²`-integrable."
        },
        {
          "kind": "theorem",
          "name": "networkOracleDir_mean_integrable",
          "line": 548,
          "doc": "The averaged stochastic node direction is Bochner integrable."
        },
        {
          "kind": "theorem",
          "name": "networkOracleDir_mean_sq_integrable",
          "line": 554,
          "doc": "The squared norm of the averaged stochastic node direction is integrable."
        },
        {
          "kind": "theorem",
          "name": "networkOracleDir_center_sq_integrable",
          "line": 561,
          "doc": "The squared disagreement norm of the stochastic node directions is integrable."
        },
        {
          "kind": "theorem",
          "name": "networkOracleDir_step_center_sq_integrable",
          "line": 576,
          "doc": "After one decentralized step, the squared disagreement norm is integrable."
        },
        {
          "kind": "def",
          "name": "HasDataHeterogeneity",
          "line": 601,
          "doc": "Uniform bounded data heterogeneity across network nodes: `m⁻¹ ∑ i, ‖∇f_i(x) - ∇F(x)‖² ≤ ζ²` for every point `x`."
        },
        {
          "kind": "theorem",
          "name": "dsgd_direction_disagreement_bound",
          "line": 606,
          "doc": "Expected centered direction disagreement splits into local smoothness bias, sampling variance `σ²`, and data heterogeneity `ζ²`."
        },
        {
          "kind": "theorem",
          "name": "dsgd_consensus_one_step",
          "line": 676,
          "doc": "One-step expected consensus contraction under the small-step condition `6 * L² * η² ≤ (1 - ρ)²`."
        },
        {
          "kind": "theorem",
          "name": "dsgd_objective_one_step",
          "line": 720,
          "doc": "One-step expected descent of the average objective `P.F (networkMean X)` under `0 ≤ η ≤ 1 / L`. Local evaluation bias is retained explicitly as `(η * L² / 2) * C(X)`. Without cross-node noise independence, the sampling variance enters as `(L * η² / 2) * σ²` (no `1 / m` linear-speedup factor is claimed)."
        },
        {
          "kind": "structure",
          "name": "DSGDProcess",
          "line": 823,
          "doc": "A decentralized SGD trajectory on a network of `m` nodes with doubly stochastic mixing `W`, node stochastic gradient oracles `O`, and step schedule `η`. The structure records the actual pathwise decentralized update and a fresh-sample Markov transition law for arbitrary integrable test functions; no consensus or convergence inequality is assumed."
        },
        {
          "kind": "theorem",
          "name": "dsgd_consensus_expected_step",
          "line": 850,
          "doc": "Expected one-step consensus recurrence along a `DSGDProcess`."
        },
        {
          "kind": "theorem",
          "name": "dsgd_consensus_error_bound",
          "line": 880,
          "doc": "Mean per-node consensus error bound for constant-step decentralized SGD, exposing initial disagreement, spectral contraction `ρ`, step size `η`, sampling variance `σ²`, and data heterogeneity `ζ²` under `6 * L² * η² ≤ (1 - ρ)²`."
        },
        {
          "kind": "theorem",
          "name": "dsgd_consensus_sum_bound",
          "line": 917,
          "doc": "Accumulated expected consensus error across a finite horizon `T`."
        },
        {
          "kind": "theorem",
          "name": "dsgd_objective_expected_step",
          "line": 969,
          "doc": "Expected one-step average-objective descent along a `DSGDProcess`."
        },
        {
          "kind": "theorem",
          "name": "dsgd_smooth_convergence",
          "line": 1011,
          "doc": "Smooth nonconvex stationarity rate for constant-step decentralized SGD, combining average-iterate descent with coupled consensus error control. Exposes initial objective gap, sampling variance `σ²`, initial network disagreement, and data heterogeneity `ζ²`. This theorem does not assume cross-node noise independence and therefore does not claim the `1 / m` linear-speedup factor of Lian et al."
        },
        {
          "kind": "theorem",
          "name": "dsgd_independent_objective_one_step",
          "line": 1092,
          "doc": "Under cross-node independence (`iIndepFun`), averaging the `m` stochastic node gradients reduces sampling variance by `1 / m`: `E[F(X̄⁺)] ≤ F(X̄) - (η / 2) ‖∇F(X̄)‖² + (η L² / 2) C(X) + (L η² / 2) (σ² / m)`."
        },
        {
          "kind": "theorem",
          "name": "dsgd_smooth_convergence_linear_speedup",
          "line": 1200,
          "doc": "Linear-speedup stationarity rate for decentralized SGD with independent node noise: the dominant sampling-variance term improves by `1 / m` (`L * η * σ² / m`)."
        }
      ]
    },
    {
      "module": "OptLean4.Duality.Fenchel",
      "path": "OptLean4/Duality/Fenchel.lean",
      "category": "Duality",
      "summary": "# Finite-valued Fenchel conjugates\n\nReal-valued suprema require boundedness. The hypotheses below exclude the\nextended-real value `+∞`; no conclusion relies on a totalized unbounded supremum.",
      "theoremCount": 12,
      "defCount": 4,
      "declarations": [
        {
          "kind": "def",
          "name": "fenchelConjugate",
          "line": 17,
          "doc": "The real-valued Fenchel conjugate, used only with explicit boundedness hypotheses."
        },
        {
          "kind": "def",
          "name": "IsSubgradient",
          "line": 21,
          "doc": "A global supporting subgradient of a real-valued objective."
        },
        {
          "kind": "theorem",
          "name": "fenchel_young_inequality",
          "line": 25,
          "doc": "Fenchel–Young inequality whenever the conjugate is finite at the dual point."
        },
        {
          "kind": "theorem",
          "name": "fenchel_conjugate_convexOn",
          "line": 33,
          "doc": "A finite-valued conjugate is convex on the whole dual Hilbert space."
        },
        {
          "kind": "theorem",
          "name": "fenchel_young_equality_iff_subgradient",
          "line": 47,
          "doc": "Fenchel–Young equality is equivalent to the global subgradient inequality."
        },
        {
          "kind": "theorem",
          "name": "fenchel_conjugate_norm_sq",
          "line": 67,
          "doc": "A nontrivial finite-conjugate witness: the squared norm has conjugate one quarter of the squared dual norm. Boundedness is proved, so the real-supremum hypotheses are inhabited."
        },
        {
          "kind": "theorem",
          "name": "isSubgradient_of_convex_gradient",
          "line": 94,
          "doc": "The gradient of a differentiable convex objective is a subgradient."
        },
        {
          "kind": "def",
          "name": "fenchelBiconjugate",
          "line": 102,
          "doc": "The real-valued Fenchel biconjugate `f**`."
        },
        {
          "kind": "theorem",
          "name": "fenchel_biconjugate_le",
          "line": 107,
          "doc": "The biconjugate always minorizes `f` whenever `f*` is finite everywhere."
        },
        {
          "kind": "theorem",
          "name": "fenchel_moreau_at",
          "line": 121,
          "doc": "Pointwise Fenchel–Moreau equality at any point with a supporting subgradient."
        },
        {
          "kind": "theorem",
          "name": "fenchel_moreau_biconjugacy",
          "line": 136,
          "doc": "Global Fenchel–Moreau biconjugacy `f** = f` for any real-valued function having a subgradient at every point with finite first and second conjugates."
        },
        {
          "kind": "theorem",
          "name": "fenchel_moreau_of_convex_gradient",
          "line": 146,
          "doc": "Differentiable convex functions with finite conjugates satisfy `f** = f`."
        },
        {
          "kind": "def",
          "name": "infConv",
          "line": 155,
          "doc": "Real-valued infimal convolution `(f □ g)(x) = inf_u (f(u) + g(x - u))`."
        },
        {
          "kind": "theorem",
          "name": "infConv_le",
          "line": 160,
          "doc": "Infimal convolution is bounded above by every splitting `u + (x - u) = x`."
        },
        {
          "kind": "theorem",
          "name": "infConv_comm",
          "line": 167,
          "doc": "Infimal convolution is symmetric: `(f □ g)(x) = (g □ f)(x)`."
        },
        {
          "kind": "theorem",
          "name": "fenchelConjugate_infConv",
          "line": 182,
          "doc": "The Fenchel conjugate of an infimal convolution is the sum of the conjugates: `(f □ g)* = f* + g*`, under explicit real-valued boundedness hypotheses."
        }
      ]
    },
    {
      "module": "OptLean4.Duality.Lagrange",
      "path": "OptLean4/Duality/Lagrange.lean",
      "category": "Duality",
      "summary": "# Lagrangian weak duality and KKT certificates\n\nAll dual infima are real-valued. Boundedness is explicit when comparing a dual\nvalue with a primal value; convex KKT certificates supply their own lower bound.",
      "theoremCount": 8,
      "defCount": 5,
      "declarations": [
        {
          "kind": "def",
          "name": "lagrangian",
          "line": 18,
          "doc": "The Lagrangian for finitely many inequality constraints `c i x ≤ 0`."
        },
        {
          "kind": "def",
          "name": "dualFunc",
          "line": 22,
          "doc": "The real-valued dual function, used with a lower-bounded Lagrangian."
        },
        {
          "kind": "theorem",
          "name": "weak_duality",
          "line": 27,
          "doc": "Every finite dual value is a lower bound on every feasible primal objective."
        },
        {
          "kind": "structure",
          "name": "KKTConditions",
          "line": 40,
          "doc": "Classical differentiable KKT conditions, with stationarity of the actual Lagrangian."
        },
        {
          "kind": "theorem",
          "name": "convex_stationary_minimizes",
          "line": 51,
          "doc": "A stationary point of a globally convex differentiable-at-that-point function minimizes it."
        },
        {
          "kind": "theorem",
          "name": "kkt_implies_zero_duality_gap",
          "line": 66,
          "doc": "Complementary slackness and Lagrangian minimization give exact zero duality gap."
        },
        {
          "kind": "theorem",
          "name": "convex_kkt_zero_duality_gap",
          "line": 80,
          "doc": "For a convex Lagrangian, KKT stationarity derives minimization and zero duality gap."
        },
        {
          "kind": "structure",
          "name": "PrimalDualOptimal",
          "line": 87,
          "doc": "A primal-dual certificate, comparing only dual multipliers with finite dual infima."
        },
        {
          "kind": "theorem",
          "name": "convex_kkt_primal_dual_optimal",
          "line": 104,
          "doc": "Convex KKT conditions certify primal and finite-valued dual optimality."
        },
        {
          "kind": "def",
          "name": "SatisfiesSlater",
          "line": 123,
          "doc": "Slater's strict feasibility condition for convex inequality constraints `c i x ≤ 0`."
        },
        {
          "kind": "theorem",
          "name": "slater_dual_attainment",
          "line": 131,
          "doc": "Slater's strong duality theorem (finite-dimensional inequality constraints on any real inner product space): if `f` and each `c i` are convex, `p_star` is a lower bound on the feasible primal values, and a strictly feasible Slater point exists, then there exists a nonnegative dual multiplier `lam_star` with finite dual value `p_star ≤ dualFunc f c lam_star`."
        },
        {
          "kind": "theorem",
          "name": "slater_strong_duality",
          "line": 305,
          "doc": "Strong Lagrangian duality under Slater's condition: at any primal minimizer `x_star` of a convex inequality-constrained problem satisfying Slater's condition, there exists a dual optimal multiplier `lam_star ≥ 0` achieving zero duality gap (`PrimalDualOptimal`), complementary slackness (`lam_star i * c i x_star = 0`), and global Lagrangian minimization."
        },
        {
          "kind": "theorem",
          "name": "slater_kkt_necessity",
          "line": 343,
          "doc": "KKT necessity under Slater's condition: if `f` and `c i` are differentiable at a primal minimizer `x_star` of a convex problem satisfying Slater's condition, then there exists `lam_star` satisfying the full `KKTConditions`."
        }
      ]
    },
    {
      "module": "OptLean4.Duality.Monotone",
      "path": "OptLean4/Duality/Monotone.lean",
      "category": "Duality",
      "summary": "# Set-valued monotone operators, resolvents, and operator splitting\n\nThis module formalizes set-valued monotone operators `A : E → Set E` on a real\ninner product space:\n\n1. Set-valued monotonicity (`IsSetMonotone`) and strong monotonicity (`IsSetStronglyMonotone`).\n2. The resolvent relation `IsResolvent A γ u v` (`u ∈ v + γ • A v`), uniqueness,\n   firm non-expansiveness, non-expansiveness, and zero-set fixed-point characterization.\n3. The subdifferential operator `subdiffOp f` is monotone, and its resolvent coincides\n   with `IsProxStep`.\n4. Reflected resolvent (Cayley operator) non-expansiveness and one-step Douglas–Rachford\n   fixed-point contraction/Fejér monotonicity.",
      "theoremCount": 9,
      "defCount": 3,
      "declarations": [
        {
          "kind": "def",
          "name": "IsSetMonotone",
          "line": 28,
          "doc": "A set-valued operator `A : E → Set E` is monotone if `⟨u₁ - u₂, x₁ - x₂⟩ ≥ 0` whenever `u₁ ∈ A x₁` and `u₂ ∈ A x₂`."
        },
        {
          "kind": "def",
          "name": "IsSetStronglyMonotone",
          "line": 33,
          "doc": "A set-valued operator `A : E → Set E` is `μ`-strongly monotone if `μ * ‖x₁ - x₂‖² ≤ ⟨u₁ - u₂, x₁ - x₂⟩` whenever `u₁ ∈ A x₁` and `u₂ ∈ A x₂`."
        },
        {
          "kind": "theorem",
          "name": "IsSetStronglyMonotone.monotone",
          "line": 38,
          "doc": "Strongly monotone set-valued operators are monotone."
        },
        {
          "kind": "theorem",
          "name": "isSetMonotone_subdiff",
          "line": 43,
          "doc": "The subdifferential operator `x ↦ {g | IsSubgradient f g x}` is always monotone."
        },
        {
          "kind": "def",
          "name": "IsResolvent",
          "line": 53,
          "doc": "The resolvent relation `v ∈ J_{γA}(u)`, meaning `(1 / γ) • (u - v) ∈ A v`."
        },
        {
          "kind": "theorem",
          "name": "isProxStep_iff_isResolvent_subdiff",
          "line": 58,
          "doc": "The proximal step `IsProxStep f γ u v` is literally the resolvent of the subdifferential operator of `f`."
        },
        {
          "kind": "theorem",
          "name": "IsResolvent.firmly_nonexpansive",
          "line": 64,
          "doc": "The resolvent of a monotone operator is firmly non-expansive: `‖v₁ - v₂‖² ≤ ⟨u₁ - u₂, v₁ - v₂⟩`."
        },
        {
          "kind": "theorem",
          "name": "IsResolvent.unique",
          "line": 79,
          "doc": "The resolvent of a monotone operator is single-valued (unique)."
        },
        {
          "kind": "theorem",
          "name": "IsResolvent.nonexpansive",
          "line": 89,
          "doc": "The resolvent of a monotone operator is non-expansive."
        },
        {
          "kind": "theorem",
          "name": "IsResolvent.fixed_point_iff_zero",
          "line": 102,
          "doc": "Fixed points of the resolvent `J_{γA}` are exactly the zeros of `A`: `IsResolvent A γ x x ↔ 0 ∈ A x`."
        },
        {
          "kind": "theorem",
          "name": "reflected_resolvent_nonexpansive",
          "line": 107,
          "doc": "The reflected resolvent (Cayley operator) `R = 2 J_{γA} - I` is non-expansive."
        },
        {
          "kind": "theorem",
          "name": "douglas_rachford_fejer_step",
          "line": 123,
          "doc": "One Douglas–Rachford splitting step `z⁺ = (1 / 2) • (z + R_B(R_A(z)))` is firmly non-expansive, hence Fejér-monotone with respect to every fixed point `z_star`."
        }
      ]
    },
    {
      "module": "OptLean4.FiniteSum.Basic",
      "path": "OptLean4/FiniteSum/Basic.lean",
      "category": "FiniteSum",
      "summary": "# Finite averages and certified finite-sum objectives",
      "theoremCount": 13,
      "defCount": 4,
      "declarations": [
        {
          "kind": "def",
          "name": "finiteMean",
          "line": 13,
          "doc": "The uniform finite average of vectors; nonempty averages use `0 < n`."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_add",
          "line": 16,
          "doc": "Finite averaging commutes with addition."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_sub",
          "line": 21,
          "doc": "Finite averaging commutes with subtraction."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_const",
          "line": 26,
          "doc": "A nonempty uniform average preserves constants."
        },
        {
          "kind": "theorem",
          "name": "norm_finiteMean_le",
          "line": 31,
          "doc": "The norm of an average is bounded by the average of norms."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_mono",
          "line": 37,
          "doc": "Scalar averaging preserves pointwise order."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_mul",
          "line": 42,
          "doc": "Scalar constants can be pulled outside a scalar finite average."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_inner",
          "line": 48,
          "doc": "Pairing an average with a fixed vector commutes with averaging."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_centered_sq",
          "line": 53,
          "doc": "Centering a finite sample subtracts the squared norm of its mean from its second moment."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_centered_sq_le",
          "line": 62,
          "doc": "Centering cannot increase a finite second moment."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_control_variate_bound",
          "line": 68,
          "doc": "The common variance-reduced estimator bound used by SVRG and SAGA."
        },
        {
          "kind": "structure",
          "name": "FiniteSumProblem",
          "line": 84,
          "doc": "A nonempty finite collection of differentiable component objectives and their gradients."
        },
        {
          "kind": "def",
          "name": "FiniteSumProblem.F",
          "line": 95,
          "doc": "The average objective of a finite-sum problem."
        },
        {
          "kind": "def",
          "name": "FiniteSumProblem.gradF",
          "line": 99,
          "doc": "The average component gradient."
        },
        {
          "kind": "theorem",
          "name": "finite_sum_has_gradient",
          "line": 103,
          "doc": "Differentiation commutes with a finite average of component objectives."
        },
        {
          "kind": "theorem",
          "name": "finite_sum_smooth",
          "line": 113,
          "doc": "A common component smoothness constant is also a smoothness constant for their average."
        },
        {
          "kind": "theorem",
          "name": "finite_sum_gradient_gap",
          "line": 127,
          "doc": "Averaged convex-smooth interpolation bounds component gradient differences at a stationary point."
        }
      ]
    },
    {
      "module": "OptLean4.FiniteSum.SAGA",
      "path": "OptLean4/FiniteSum/SAGA.lean",
      "category": "FiniteSum",
      "summary": "# SAGA's table estimator\n\nThe table stores the most recent evaluation point for each component. Uniform\nfinite averages express expectations over the freshly sampled table index.",
      "theoremCount": 8,
      "defCount": 6,
      "declarations": [
        {
          "kind": "structure",
          "name": "SAGAState",
          "line": 18,
          "doc": "The current SAGA iterate and the component evaluation-point table."
        },
        {
          "kind": "def",
          "name": "sagaGrad",
          "line": 25,
          "doc": "The unbiased table-corrected SAGA gradient estimator."
        },
        {
          "kind": "def",
          "name": "sagaStep",
          "line": 29,
          "doc": "SAGA updates the iterate and refreshes the selected table entry at the old iterate."
        },
        {
          "kind": "theorem",
          "name": "saga_unbiased",
          "line": 36,
          "doc": "Uniformly sampling the table index makes the SAGA estimator unbiased."
        },
        {
          "kind": "theorem",
          "name": "saga_variance_bound",
          "line": 45,
          "doc": "SAGA's second moment is bounded by the current objective gap and the stored gradient errors."
        },
        {
          "kind": "theorem",
          "name": "finiteMean_refresh",
          "line": 71,
          "doc": "Refreshing one uniformly chosen entry has an exact average-error identity."
        },
        {
          "kind": "def",
          "name": "sagaTableError",
          "line": 89,
          "doc": "Average stored squared gradient error relative to a stationary comparator."
        },
        {
          "kind": "def",
          "name": "sagaLyapunov",
          "line": 93,
          "doc": "Distance plus a weighted gradient-table error, for smooth strongly convex SAGA."
        },
        {
          "kind": "theorem",
          "name": "sagaLyapunov_nonneg",
          "line": 99,
          "doc": "The SAGA Lyapunov functional is nonnegative for every table and step size."
        },
        {
          "kind": "theorem",
          "name": "saga_table_refresh",
          "line": 109,
          "doc": "Uniform table refresh replaces exactly one nth of the old average error."
        },
        {
          "kind": "theorem",
          "name": "saga_lyapunov_contraction",
          "line": 125,
          "doc": "One uniform SAGA step contracts the distance/table Lyapunov function. The numerical conditions permit any positive step with `L * γ ≤ 1/8`; `r` bounds both `1-μ*γ` and `1-1/(2*n)`. No descent inequality is assumed."
        },
        {
          "kind": "theorem",
          "name": "saga_factor_admissible",
          "line": 178,
          "doc": "The explicit maximum of the distance and table factors is a strict nonnegative contraction."
        },
        {
          "kind": "structure",
          "name": "SAGAProcess",
          "line": 193,
          "doc": "A SAGA trajectory with actual index/table updates and the fresh uniform Markov law. The law is stated for arbitrary integrable test functions, not for a convergence bound."
        },
        {
          "kind": "theorem",
          "name": "saga_linear_convergence",
          "line": 210,
          "doc": "Expected Lyapunov error decays geometrically along the actual SAGA Markov trajectory. Moment assumptions are explicit to prevent totalized integrals hiding missing moments."
        }
      ]
    },
    {
      "module": "OptLean4.FiniteSum.SARAH",
      "path": "OptLean4/FiniteSum/SARAH.lean",
      "category": "FiniteSum",
      "summary": "# SARAH / SPIDER recursive variance reduction for nonconvex finite-sum optimization\n\nThis module formalizes the SARAH recursive gradient estimator\n`v_k = ∇f_{i_k}(x_k) - ∇f_{i_k}(x_{k-1}) + v_{k-1}` (initialized at `v_0 = ∇F(x_0)`):\n\n1. Exact conditional mean (`sarah_conditional_mean`) and exact orthogonal variance\n   decomposition (`sarah_variance_identity`, `sarah_variance_recursion`).\n2. One-step smooth descent with gradient-estimator error (`sarah_smooth_descent_step`).\n3. Certified `SARAHEpoch` process with actual recursive updates and a fresh uniform-index\n   transition law, proving the nonconvex epoch stationarity bound\n   `sarah_nonconvex_epoch_rate`:\n   `(1 / m) ∑_{k < m} E[‖∇F(x_k)‖²] ≤ 2 (F(x_0) - f_star) / (η * m)`\n   under `L * η + m * L² * η² ≤ 1`.",
      "theoremCount": 6,
      "defCount": 2,
      "declarations": [
        {
          "kind": "def",
          "name": "sarahGrad",
          "line": 31,
          "doc": "The SARAH recursive gradient estimator for component index `j`."
        },
        {
          "kind": "theorem",
          "name": "sarah_conditional_mean",
          "line": 36,
          "doc": "Uniformly averaging the SARAH estimator over `j : Fin n` gives `∇F(x) - ∇F(x_prev) + v_prev`."
        },
        {
          "kind": "theorem",
          "name": "sarah_variance_identity",
          "line": 44,
          "doc": "Exact orthogonal decomposition of the SARAH estimator's mean squared error."
        },
        {
          "kind": "theorem",
          "name": "sarah_variance_recursion",
          "line": 70,
          "doc": "Smoothness of component gradients bounds the SARAH variance increase by `L² * ‖x - x_prev‖²`."
        },
        {
          "kind": "theorem",
          "name": "sarah_smooth_descent_step",
          "line": 94,
          "doc": "One smooth step `x - η • v` satisfies the exact gradient-error descent inequality."
        },
        {
          "kind": "structure",
          "name": "SARAHEpoch",
          "line": 110,
          "doc": "A SARAH inner epoch starting from an exact full-gradient snapshot `v_0 = ∇F(x_0)`, with actual recursive iterate/direction updates and a fresh uniform-index transition law."
        },
        {
          "kind": "theorem",
          "name": "sarah_expected_variance_bound",
          "line": 138,
          "doc": "Expected SARAH variance accumulation over `k` steps of an epoch."
        },
        {
          "kind": "theorem",
          "name": "sarah_nonconvex_epoch_rate",
          "line": 174,
          "doc": "Nonconvex finite-sum stationarity rate for a SARAH epoch of length `m > 0`: under `0 < η` and `L * η + m * L² * η² ≤ 1`, `(1 / m) ∑_{k < m} E[‖∇F(X_k)‖²] ≤ 2 * (F(X_0) - f_star) / (η * m)`."
        }
      ]
    },
    {
      "module": "OptLean4.FiniteSum.SVRG",
      "path": "OptLean4/FiniteSum/SVRG.lean",
      "category": "FiniteSum",
      "summary": "# SVRG estimators and epoch estimates\n\nThe finite averages below are expectations over a uniform component index.\nThe epoch interface records the uniform-mixture marginal transition law for\narbitrary integrable test functions. Fresh independent uniform indices imply\nthis law; the interface does not itself assert independence of the indices.",
      "theoremCount": 11,
      "defCount": 7,
      "declarations": [
        {
          "kind": "def",
          "name": "svrgGrad",
          "line": 24,
          "doc": "SVRG's snapshot-corrected component gradient."
        },
        {
          "kind": "theorem",
          "name": "svrg_unbiased",
          "line": 30,
          "doc": "Uniform sampling makes the SVRG estimator unbiased."
        },
        {
          "kind": "theorem",
          "name": "svrg_variance_bound",
          "line": 38,
          "doc": "The SVRG raw second moment is controlled by the current and snapshot objective gaps."
        },
        {
          "kind": "theorem",
          "name": "svrg_distance_identity",
          "line": 64,
          "doc": "The uniform SVRG update satisfies the exact squared-distance identity."
        },
        {
          "kind": "theorem",
          "name": "svrg_distance_step",
          "line": 73,
          "doc": "Convexity and the SVRG variance estimate give pointwise expected distance progress."
        },
        {
          "kind": "structure",
          "name": "SVRGEpoch",
          "line": 93,
          "doc": "A sampled SVRG epoch with a uniform-mixture marginal law for arbitrary test functions."
        },
        {
          "kind": "def",
          "name": "svrgContractionFactor",
          "line": 109,
          "doc": "The requested SVRG epoch factor; contraction additionally requires this number to be below one."
        },
        {
          "kind": "theorem",
          "name": "svrg_epoch_factor_bound",
          "line": 115,
          "doc": "Fresh uniform SVRG epochs satisfy the explicit objective-gap factor bound. The left side is the expectation obtained by independently selecting a uniform inner iterate."
        },
        {
          "kind": "def",
          "name": "svrgPaperFactor",
          "line": 200,
          "doc": "Johnson and Zhang's Theorem 1 epoch factor, with zero-based inner iterates."
        },
        {
          "kind": "theorem",
          "name": "svrg_epoch_paper_bound",
          "line": 205,
          "doc": "Fresh uniform SVRG epochs satisfy the explicit objective-gap factor bound. This is the factor in Johnson and Zhang (2013), Theorem 1, before imposing strict contraction."
        },
        {
          "kind": "theorem",
          "name": "svrg_epoch_contraction",
          "line": 273,
          "doc": "An SVRG epoch has a genuinely contracting factor under the paper's numerical condition."
        },
        {
          "kind": "def",
          "name": "uniformEpochMeasure",
          "line": 292,
          "doc": "The uniform probability law on a positive number of epoch indices; zero gives the zero measure."
        },
        {
          "kind": "theorem",
          "name": "uniformEpochMeasure_isProbability",
          "line": 296,
          "doc": "The epoch-index law is a probability measure whenever the epoch is nonempty."
        },
        {
          "kind": "def",
          "name": "SVRGEpoch.sampledOutput",
          "line": 304,
          "doc": "The actual output obtained by an independent uniform choice of an inner-iterate index."
        },
        {
          "kind": "theorem",
          "name": "SVRGEpoch.sampledOutput_expectation",
          "line": 310,
          "doc": "Product-measure sampling identifies the output's expected gap with the finite epoch average. Integrability explicitly prevents the totalized Bochner integral from hiding a missing moment."
        },
        {
          "kind": "theorem",
          "name": "svrg_sampled_epoch_contraction",
          "line": 331,
          "doc": "Strict SVRG contraction for an actual independently sampled output on the product probability space."
        },
        {
          "kind": "structure",
          "name": "SVRGMultiEpoch",
          "line": 355,
          "doc": "Successive SVRG epochs with actual sampled outputs and a fresh-output transition law. The inner probability space describes a fresh epoch conditional on its input snapshot; the outer space carries the entire snapshot trajectory."
        },
        {
          "kind": "theorem",
          "name": "svrg_multiepoch_convergence",
          "line": 375,
          "doc": "Multi-epoch SVRG contracts expected suboptimality geometrically. Every epoch satisfies the actual inner update and sampled-output law; its contraction is derived from the single-epoch theorem rather than imposed as a process field."
        }
      ]
    },
    {
      "module": "OptLean4.Geometry.Bregman",
      "path": "OptLean4/Geometry/Bregman.lean",
      "category": "Geometry",
      "summary": "# Bregman geometry and relative smoothness",
      "theoremCount": 6,
      "defCount": 2,
      "declarations": [
        {
          "kind": "def",
          "name": "bregmanDiv",
          "line": 13,
          "doc": "The Bregman divergence generated by a potential and its supplied gradient map."
        },
        {
          "kind": "theorem",
          "name": "bregman_self",
          "line": 17,
          "doc": "Bregman divergence vanishes on the diagonal."
        },
        {
          "kind": "theorem",
          "name": "bregman_euclidean",
          "line": 21,
          "doc": "The half-squared-norm potential recovers half the squared Euclidean distance."
        },
        {
          "kind": "theorem",
          "name": "bregman_three_point",
          "line": 28,
          "doc": "The three-point Bregman identity."
        },
        {
          "kind": "theorem",
          "name": "bregman_nonneg",
          "line": 37,
          "doc": "Convex differentiable potentials have nonnegative Bregman divergence."
        },
        {
          "kind": "theorem",
          "name": "bregman_strong_convex_lb",
          "line": 46,
          "doc": "A strongly convex potential controls squared distance by Bregman divergence."
        },
        {
          "kind": "def",
          "name": "IsRelativeSmooth",
          "line": 54,
          "doc": "Relative smoothness records the objective gradient separately from the potential gradient."
        },
        {
          "kind": "theorem",
          "name": "HasLipschitzGradient.relative_smooth_euclidean",
          "line": 58,
          "doc": "Ordinary Lipschitz-gradient smoothness implies relative smoothness for the Euclidean potential."
        }
      ]
    },
    {
      "module": "OptLean4.Minimax.Extragradient",
      "path": "OptLean4/Minimax/Extragradient.lean",
      "category": "Minimax",
      "summary": "# Extragradient for monotone Lipschitz operators",
      "theoremCount": 6,
      "defCount": 5,
      "declarations": [
        {
          "kind": "def",
          "name": "IsMonotoneOperator",
          "line": 14,
          "doc": "Monotonicity of an operator in a real inner product space."
        },
        {
          "kind": "def",
          "name": "IsLipschitzOperator",
          "line": 18,
          "doc": "A norm Lipschitz bound for an operator."
        },
        {
          "kind": "def",
          "name": "extragradientPredictor",
          "line": 22,
          "doc": "The first, exploratory extragradient point."
        },
        {
          "kind": "def",
          "name": "extragradientStep",
          "line": 25,
          "doc": "Korpelevich's second evaluation updates from the original point."
        },
        {
          "kind": "theorem",
          "name": "extragradient_distance_identity",
          "line": 29,
          "doc": "The exact two-direction squared-distance identity behind extragradient."
        },
        {
          "kind": "theorem",
          "name": "extragradient_pairing_step",
          "line": 40,
          "doc": "Lipschitz continuity controls the extragradient distance identity."
        },
        {
          "kind": "theorem",
          "name": "extragradient_one_step",
          "line": 57,
          "doc": "Extragradient decreases distance to a zero of a monotone Lipschitz operator."
        },
        {
          "kind": "theorem",
          "name": "extragradient_vi_step",
          "line": 69,
          "doc": "Under a stable step, extragradient pays for a comparator's monotone VI pairing."
        },
        {
          "kind": "theorem",
          "name": "extragradient_ergodic_vi_rate",
          "line": 84,
          "doc": "The averaged exploratory iterates satisfy a pointwise inverse-time variational inequality bound."
        },
        {
          "kind": "def",
          "name": "variationalGap",
          "line": 113,
          "doc": "The Minty variational gap over a specified test set."
        },
        {
          "kind": "theorem",
          "name": "extragradient_bounded_gap_rate",
          "line": 117,
          "doc": "On a bounded test set, the supremum VI gap has an explicit inverse-time bound."
        }
      ]
    },
    {
      "module": "OptLean4.MirrorDescent.SMD",
      "path": "OptLean4/MirrorDescent/SMD.lean",
      "category": "MirrorDescent",
      "summary": "# Stochastic mirror descent from first-order optimality",
      "theoremCount": 8,
      "defCount": 3,
      "declarations": [
        {
          "kind": "def",
          "name": "IsMirrorStep",
          "line": 15,
          "doc": "A feasible mirror update characterized by its first-order variational inequality."
        },
        {
          "kind": "theorem",
          "name": "mirror_descent_one_step",
          "line": 19,
          "doc": "A strongly convex mirror potential yields the standard one-step Bregman progress bound."
        },
        {
          "kind": "structure",
          "name": "FilteredSMD",
          "line": 42,
          "doc": "A filtered mirror trajectory driven by conditionally unbiased square-integrable directions."
        },
        {
          "kind": "def",
          "name": "FilteredSGD.toEuclideanSMD",
          "line": 74,
          "doc": "Every filtered SGD trajectory is an unconstrained Euclidean mirror-descent trajectory. This transfers actual updates and conditional laws, with no convergence assumption."
        },
        {
          "kind": "theorem",
          "name": "FilteredSMD.expected_pairing",
          "line": 99,
          "doc": "Conditional unbiasedness preserves the comparator pairing needed for mirror descent."
        },
        {
          "kind": "theorem",
          "name": "smd_expected_one_step",
          "line": 123,
          "doc": "Conditional expected mirror progress for a convex objective."
        },
        {
          "kind": "theorem",
          "name": "FilteredSMD.iterate_mem",
          "line": 159,
          "doc": "Feasible initialization and mirror steps keep every iterate in the constraint set."
        },
        {
          "kind": "theorem",
          "name": "FilteredSMD.weightedIterate_mem",
          "line": 167,
          "doc": "Convex constraints contain every positive-weight average of the mirror iterates."
        },
        {
          "kind": "theorem",
          "name": "convex_weighted_objective_integrable",
          "line": 175,
          "doc": "Integrable convex objective values at the iterates imply integrability at their weighted average."
        },
        {
          "kind": "theorem",
          "name": "smd_convex_ergodic_rate",
          "line": 204,
          "doc": "Stochastic mirror descent bounds the expected objective at its weighted average. Constant steps proportional to `T⁻¹/²` give the standard inverse-square-root rate."
        },
        {
          "kind": "theorem",
          "name": "smd_constant_step_rate",
          "line": 250,
          "doc": "A horizon-tuned constant mirror step gives an explicit inverse-square-root objective bound."
        }
      ]
    },
    {
      "module": "OptLean4.NonConvex.KurdykaLojasiewicz",
      "path": "OptLean4/NonConvex/KurdykaLojasiewicz.lean",
      "category": "NonConvex",
      "summary": "# Finite length from a concave Kurdyka–Łojasiewicz desingularizer\n\nThe trajectory must stay in the KL neighborhood and value band. Stationary iterates stop;\nthis is automatic for gradient steps and prevents arbitrary motion on a flat objective.",
      "theoremCount": 8,
      "defCount": 2,
      "declarations": [
        {
          "kind": "structure",
          "name": "KLDesingularizer",
          "line": 19,
          "doc": "A concave KL desingularizer, differentiable with positive derivative away from zero."
        },
        {
          "kind": "theorem",
          "name": "KLDesingularizer.support",
          "line": 36,
          "doc": "Concavity bounds a value difference below by the derivative at its upper endpoint."
        },
        {
          "kind": "theorem",
          "name": "KLDesingularizer.nonneg",
          "line": 47,
          "doc": "Desingularized nonnegative objective gaps have nonnegative values."
        },
        {
          "kind": "structure",
          "name": "HasKLInequality",
          "line": 54,
          "doc": "The smooth KL inequality in a neighborhood of a certified critical point."
        },
        {
          "kind": "theorem",
          "name": "kl_length_step",
          "line": 71,
          "doc": "One descent step consumes enough desingularized objective value to pay for its length."
        },
        {
          "kind": "theorem",
          "name": "kl_finite_length_and_convergence",
          "line": 102,
          "doc": "KL descent in the certified neighborhood has finite path length and a convergent iterate sequence. This theorem does not identify its limit with the reference critical point."
        },
        {
          "kind": "theorem",
          "name": "kl_gradient_descent_convergence",
          "line": 134,
          "doc": "Actual fixed-step smooth gradient descent has finite length and converges to a critical point. Sufficient descent and stopping at stationary iterates are derived, not assumed. The local KL neighborhood and value-band hypotheses remain explicit."
        },
        {
          "kind": "theorem",
          "name": "kl_exponent_half_desingularizer",
          "line": 169,
          "doc": "The concave power desingularizer `φ(r) = c * √r` (KL exponent `θ = 1 / 2`) satisfies all `KLDesingularizer` fields on `[0, η)` for any `c > 0` and `η > 0`."
        },
        {
          "kind": "theorem",
          "name": "kl_half_implies_local_pl",
          "line": 215,
          "doc": "The KL inequality with exponent `θ = 1 / 2` (`φ(r) = c * √r`) implies the local Polyak–Łojasiewicz inequality `(4 / c²) * (f x - f xstar) ≤ ‖grad x‖²` on `U`."
        },
        {
          "kind": "theorem",
          "name": "kl_half_gd_linear_rate",
          "line": 237,
          "doc": "Under the KL inequality with exponent `θ = 1 / 2` (`φ(r) = c * √r`), fixed-step smooth gradient descent converges geometrically (linearly) at rate `1 - 2 a / c²`."
        }
      ]
    },
    {
      "module": "OptLean4.Nonsmooth.Proximal",
      "path": "OptLean4/Nonsmooth/Proximal.lean",
      "category": "Nonsmooth",
      "summary": "# Proximal operators, Moreau envelope, ISTA, and FISTA\n\nThis module builds on `IsProxStep` (from `OptLean4.PrimalDual.ChambollePock`) and\n`nesterovTheta` / `nesterovPotential` (from `OptLean4.Accelerated.Nesterov`) to prove:\n\n1. Uniqueness, firm non-expansiveness, non-expansiveness, and fixed-point optimality\n   characterization of exact proximal steps.\n2. Exact value, gradient formula `∇ M_λ g(x) = λ⁻¹ (x - prox_{λg}(x))`, and\n   `1 / λ`-smoothness of the Moreau envelope `M_λ g`.\n3. Composite proximal gradient descent (ISTA) with `O(1 / T)` convergence and\n   accelerated proximal gradient descent (FISTA / Tseng-Beck–Teboulle) with\n   `O(1 / (t + 1)²)` convergence on `f + g`.",
      "theoremCount": 14,
      "defCount": 2,
      "declarations": [
        {
          "kind": "theorem",
          "name": "IsProxStep.unique",
          "line": 30,
          "doc": "Exact proximal steps are unique for any positive parameter `τ > 0`."
        },
        {
          "kind": "theorem",
          "name": "IsProxStep.firmly_nonexpansive",
          "line": 50,
          "doc": "Exact proximal steps are firmly non-expansive: `‖v₁ - v₂‖² ≤ ⟨u₁ - u₂, v₁ - v₂⟩`."
        },
        {
          "kind": "theorem",
          "name": "IsProxStep.nonexpansive",
          "line": 70,
          "doc": "Firm non-expansiveness implies non-expansiveness: `‖v₁ - v₂‖ ≤ ‖u₁ - u₂‖`."
        },
        {
          "kind": "theorem",
          "name": "IsProxStep.fixed_point_iff_minimizer",
          "line": 82,
          "doc": "Fixed-point characterization of optimality: `x` is a fixed point of the proximal step `IsProxStep g τ x x` if and only if `x` globally minimizes `g`."
        },
        {
          "kind": "def",
          "name": "moreauEnvelope",
          "line": 99,
          "doc": "The Moreau envelope of `g` with smoothing parameter `lam > 0`: `M_lam g(x) = inf_y (g(y) + ‖y - x‖² / (2 * lam))`."
        },
        {
          "kind": "theorem",
          "name": "moreauEnvelope_eq_of_prox",
          "line": 104,
          "doc": "Whenever `p` is an exact proximal point of `g` at `x`, the Moreau envelope attains its infimum at `p`."
        },
        {
          "kind": "theorem",
          "name": "moreauEnvelope_grad_lipschitz",
          "line": 120,
          "doc": "The Moreau envelope gradient map `x ↦ lam⁻¹ • (x - p x)` is `(1 / lam)`-Lipschitz whenever `p` selects exact proximal points of `g`."
        },
        {
          "kind": "theorem",
          "name": "moreauEnvelope_upper_bound",
          "line": 134,
          "doc": "Quadratic upper bound for the Moreau envelope around any point `x`."
        },
        {
          "kind": "theorem",
          "name": "moreauEnvelope_hasGradientAt",
          "line": 157,
          "doc": "The Moreau envelope is differentiable everywhere with gradient `∇ M_lam g(x) = (1 / lam) • (x - p x)`."
        },
        {
          "kind": "theorem",
          "name": "moreauEnvelope_smooth",
          "line": 194,
          "doc": "The Moreau envelope of `g` with parameter `lam > 0` is `(1 / lam)`-smooth with gradient `x ↦ (1 / lam) • (x - p x)`."
        },
        {
          "kind": "theorem",
          "name": "prox_grad_step_bound",
          "line": 209,
          "doc": "Fundamental inequality for one proximal-gradient step on a composite convex objective `Φ(x) = f(x) + g(x)` where `f` is convex and `L`-smooth."
        },
        {
          "kind": "theorem",
          "name": "prox_grad_one_step_descent",
          "line": 238,
          "doc": "One proximal-gradient step decreases the composite objective `f + g` by at least `(L / 2) * ‖x_next - x‖²`."
        },
        {
          "kind": "theorem",
          "name": "ista_convex_rate",
          "line": 247,
          "doc": "Proximal gradient descent (ISTA) attains an `O(1 / T)` composite objective gap."
        },
        {
          "kind": "structure",
          "name": "FISTAProcess",
          "line": 282,
          "doc": "An accelerated proximal gradient (FISTA / Tseng–Beck–Teboulle) trajectory for minimizing `f + g`, using the polynomial momentum schedule `θ_k = nesterovTheta k = 2 / (k + 2)`."
        },
        {
          "kind": "theorem",
          "name": "fista_one_step",
          "line": 299,
          "doc": "One-step coupled energy inequality for FISTA on `Φ = f + g`."
        },
        {
          "kind": "theorem",
          "name": "fista_convex_rate",
          "line": 330,
          "doc": "FISTA attains the accelerated `O(1 / (t + 1)²)` composite objective gap `Φ(X_t) - Φ(z) ≤ 2 L ‖X_0 - z‖² / (t + 1)²` for every `t > 0` and global minimizer `z`."
        }
      ]
    },
    {
      "module": "OptLean4.Online.FTRL",
      "path": "OptLean4/Online/FTRL.lean",
      "category": "Online",
      "summary": "# Online Convex Optimization and Follow-the-Regularized-Leader (FTRL)\n\nThis module formalizes online convex optimization on a convex feasible set `C ⊆ E`:\n\n1. Cumulative online regret `onlineRegret`.\n2. The general Be-the-Leader lemma (`be_the_leader_lemma`).\n3. Follow-the-Regularized-Leader (`FTRLProcess`) with a `μ`-strongly convex\n   regularizer `ψ` and step size `η > 0`, proving the stability bound\n   `⟨g_t, X_t - X_{t+1}⟩ ≤ (η / μ) ‖g_t‖²`, the general regret bound\n   `ftrl_regret_bound`, and the `O(√T)` regret rate `ftrl_sqrt_regret`.",
      "theoremCount": 5,
      "defCount": 2,
      "declarations": [
        {
          "kind": "def",
          "name": "onlineRegret",
          "line": 26,
          "doc": "Cumulative online regret against a fixed comparator `z` over `T` rounds."
        },
        {
          "kind": "theorem",
          "name": "be_the_leader_lemma",
          "line": 33,
          "doc": "The Be-the-Leader lemma: if `X t` minimizes the cumulative loss `h 0 + ∑_{s < t} h (s + 1)` over `C` for every `t`, then playing one step ahead has cumulative regret bounded by `h 0 z - h 0 (X 0)`."
        },
        {
          "kind": "structure",
          "name": "FTRLProcess",
          "line": 57,
          "doc": "Follow-the-Regularized-Leader (FTRL) with `μ`-strongly convex regularizer `ψ`, learning rate `η > 0`, and linearized convex losses `g_t`."
        },
        {
          "kind": "theorem",
          "name": "ftrl_strong_convex_min",
          "line": 71,
          "doc": "Strong-convexity optimality gap for a constrained minimizer of `(1 / η) ψ + ⟨w, ·⟩`: if `x ∈ C` minimizes `H(z) = (1 / η) ψ(z) + ⟨w, z⟩` on convex `C` and `ψ` is `μ`-strongly convex, then `H(x) + (μ / (2 η)) ‖z - x‖² ≤ H(z)` for all `z ∈ C`."
        },
        {
          "kind": "theorem",
          "name": "ftrl_stability",
          "line": 122,
          "doc": "FTRL stability: each consecutive iterate pair satisfies `⟨g t, X t - X (t + 1)⟩ ≤ (η / μ) * ‖g t‖²`."
        },
        {
          "kind": "theorem",
          "name": "ftrl_regret_bound",
          "line": 159,
          "doc": "General FTRL regret bound for convex online losses `f_t` with subgradients `g_t`: `∑_{t < T} (f_t(X_t) - f_t(z)) ≤ (ψ(z) - ψ(X_0)) / η + (η / μ) ∑_{t < T} ‖g_t‖²`."
        },
        {
          "kind": "theorem",
          "name": "ftrl_sqrt_regret",
          "line": 193,
          "doc": "Horizon-tuned `O(√T)` regret bound for FTRL with bounded subgradients `‖g_t‖ ≤ G`, bounded regularizer range `ψ(z) - ψ(X_0) ≤ Dψ`, and `η = c / √T`."
        }
      ]
    },
    {
      "module": "OptLean4.Oracle",
      "path": "OptLean4/Oracle.lean",
      "category": "Core",
      "summary": "# First-order oracles\n\nStochastic samples live on an arbitrary probability space. Integrability of the\ngradient and its squared norm is explicit, so unbiasedness refers to a genuine\nBochner expectation. Centered-square integrability is derived, not assumed.",
      "theoremCount": 3,
      "defCount": 2,
      "declarations": [
        {
          "kind": "structure",
          "name": "GradientOracle",
          "line": 23,
          "doc": "An exact first-order oracle certified by Mathlib's gradient predicate."
        },
        {
          "kind": "structure",
          "name": "StochasticGradientOracle",
          "line": 30,
          "doc": "An unbiased stochastic gradient with uniformly bounded variance."
        },
        {
          "kind": "theorem",
          "name": "StochasticGradientOracle.variance_integrable",
          "line": 47,
          "doc": "Finite second moments imply integrability of the centered squared norm."
        },
        {
          "kind": "theorem",
          "name": "StochasticGradientOracle.second_moment_identity",
          "line": 56,
          "doc": "The second moment decomposes into squared mean plus variance."
        },
        {
          "kind": "theorem",
          "name": "StochasticGradientOracle.second_moment_bound",
          "line": 73,
          "doc": "Unbiasedness and bounded variance control the uncentered second moment."
        }
      ]
    },
    {
      "module": "OptLean4.Papers.Bridge",
      "path": "OptLean4/Papers/Bridge.lean",
      "category": "Papers",
      "summary": "# Paper-formalization bridge: step schedules and descent composition\n\nThis module provides reusable building blocks for formalizing optimization papers:\n\n1. Standard step-size schedules (`constStep`, `invSqrtStep`, `invTimeStep`) with\n   positivity, monotonicity, finite-sum bounds, and square-summability results.\n2. Generic scalar descent-composition and telescoping helpers (`telescoping_descent_sum`,\n   `telescoping_descent_weighted_rate`, `telescoping_descent_min_rate`,\n   `telescoping_descent_const_step_rate`, `smooth_biased_descent_step`, and\n   `coupled_lyapunov_contraction`).\n\nThese scalar composition lemmas intentionally take one-step scalar inequalities as inputs;\nalgorithm-specific theorems in the rest of `OptLean4` always derive those inequalities\nfrom actual updates and analytic/probabilistic assumptions.",
      "theoremCount": 20,
      "defCount": 3,
      "declarations": [
        {
          "kind": "def",
          "name": "constStep",
          "line": 31,
          "doc": "Constant step-size schedule `t ↦ η`."
        },
        {
          "kind": "def",
          "name": "invSqrtStep",
          "line": 34,
          "doc": "Inverse-square-root step-size schedule `t ↦ c / √(t + 1)`."
        },
        {
          "kind": "def",
          "name": "invTimeStep",
          "line": 37,
          "doc": "Inverse-time step-size schedule `t ↦ c / (t + 1)`."
        },
        {
          "kind": "theorem",
          "name": "constStep_pos",
          "line": 40,
          "doc": "Positive constant steps are everywhere positive."
        },
        {
          "kind": "theorem",
          "name": "constStep_sum",
          "line": 43,
          "doc": "Exact sum of a constant step schedule over `T` steps."
        },
        {
          "kind": "theorem",
          "name": "constStep_sq_sum",
          "line": 48,
          "doc": "Exact sum of squared constant steps over `T` steps."
        },
        {
          "kind": "theorem",
          "name": "invSqrtStep_pos",
          "line": 53,
          "doc": "Inverse-square-root steps are positive whenever `c > 0`."
        },
        {
          "kind": "theorem",
          "name": "invSqrtStep_le",
          "line": 58,
          "doc": "Inverse-square-root steps are bounded above by `c` when `0 ≤ c`."
        },
        {
          "kind": "theorem",
          "name": "invSqrtStep_antitone",
          "line": 65,
          "doc": "Inverse-square-root steps are antitone when `0 ≤ c`."
        },
        {
          "kind": "theorem",
          "name": "invTimeStep_pos",
          "line": 74,
          "doc": "Inverse-time steps are positive whenever `c > 0`."
        },
        {
          "kind": "theorem",
          "name": "invTimeStep_le",
          "line": 79,
          "doc": "Inverse-time steps are bounded above by `c` when `0 ≤ c`."
        },
        {
          "kind": "theorem",
          "name": "invTimeStep_antitone",
          "line": 84,
          "doc": "Inverse-time steps are antitone when `0 ≤ c`."
        },
        {
          "kind": "theorem",
          "name": "invSqrtStep_sq_eq",
          "line": 92,
          "doc": "The square of `invSqrtStep c t` equals `c * invTimeStep c t`."
        },
        {
          "kind": "theorem",
          "name": "invSqrtStep_sum_lower",
          "line": 101,
          "doc": "Lower bound on accumulated inverse-square-root steps: `c * √T ≤ ∑_{t=0}^{T-1} c / √(t + 1)`."
        },
        {
          "kind": "theorem",
          "name": "invSqrtStep_sum_upper",
          "line": 124,
          "doc": "Upper bound on accumulated inverse-square-root steps: `∑_{t=0}^{T-1} c / √(t + 1) ≤ 2 * c * √T`."
        },
        {
          "kind": "theorem",
          "name": "invTimeStep_sq_sum_le",
          "line": 162,
          "doc": "Uniform finite-horizon bound on squared inverse-time steps: `∑_{t=0}^{T-1} (c / (t + 1))² ≤ 2 * c²`."
        },
        {
          "kind": "theorem",
          "name": "invTimeStep_sq_summable",
          "line": 202,
          "doc": "Inverse-time steps are square-summable, matching the step-size condition in Robbins–Monro stochastic approximation and decentralized consensus."
        },
        {
          "kind": "theorem",
          "name": "smooth_biased_descent_step",
          "line": 222,
          "doc": "Generic algebraic helper: absorb a linear bias pairing `α * g * B` into a quadratic descent term `-α * g²` via Young's inequality."
        },
        {
          "kind": "theorem",
          "name": "telescoping_descent_sum",
          "line": 231,
          "doc": "Generic finite-horizon telescoping of a one-step scalar descent inequality `F (k + 1) ≤ F k - c * α k * g k + e k`."
        },
        {
          "kind": "theorem",
          "name": "telescoping_descent_weighted_rate",
          "line": 244,
          "doc": "Weighted-average stationarity bound obtained by telescoping a one-step scalar descent inequality over `T > 0` steps with positive weights `α k` and lower bound `F_star ≤ F T`."
        },
        {
          "kind": "theorem",
          "name": "telescoping_descent_min_rate",
          "line": 258,
          "doc": "Minimum-iterate stationarity bound obtained from a telescoped scalar descent inequality."
        },
        {
          "kind": "theorem",
          "name": "telescoping_descent_const_step_rate",
          "line": 279,
          "doc": "Constant-step specialization of `telescoping_descent_weighted_rate` for a one-step bound with linear bias `b₁ * η` and quadratic variance `b₂ * η²`."
        },
        {
          "kind": "theorem",
          "name": "coupled_lyapunov_contraction",
          "line": 302,
          "doc": "Composing a descent inequality `F (k + 1) ≤ F k - c₁ * g k + c₂ * u k + b₁` with a contracting auxiliary error `u (k + 1) ≤ (1 - q) * u k + b₂` yields a one-step descent inequality for the coupled Lyapunov potential `V k = F k + (c₂ / q) * u k`."
        }
      ]
    },
    {
      "module": "OptLean4.PrimalDual.ADMM",
      "path": "OptLean4/PrimalDual/ADMM.lean",
      "category": "PrimalDual",
      "summary": "# Two-block convex ADMM\n\nThis module formalizes two-block Alternating Direction Method of Multipliers (ADMM)\nfor separable convex optimization with linear coupling `A x + B z = c`:\n\n`min_{x, z} f(x) + g(z)  subject to  A x + B z = c`.\n\nWe define the augmented Lagrangian `augmentedLagrangian`, verify that the exact\nfirst-order subgradient optimality conditions minimize each augmented-Lagrangian block,\nprove the exact one-step Lyapunov-energy variational inequality, and derive the\nergodic `O(1 / T)` primal-dual gap rate `admm_ergodic_rate`.",
      "theoremCount": 7,
      "defCount": 4,
      "declarations": [
        {
          "kind": "def",
          "name": "augmentedLagrangian",
          "line": 29,
          "doc": "The augmented Lagrangian for `min f(x) + g(z)` subject to `A x + B z = c`."
        },
        {
          "kind": "theorem",
          "name": "admm_x_step_minimizes",
          "line": 36,
          "doc": "The exact `x`-block subgradient condition implies global minimization of the augmented Lagrangian in `x` (with `z` and `lam` fixed)."
        },
        {
          "kind": "theorem",
          "name": "admm_z_step_minimizes",
          "line": 58,
          "doc": "The exact `z`-block subgradient condition implies global minimization of the augmented Lagrangian in `z` (with `x` and `lam` fixed)."
        },
        {
          "kind": "structure",
          "name": "ADMMProcess",
          "line": 78,
          "doc": "Two-block ADMM trajectory with exact primal block optimality and dual ascent update."
        },
        {
          "kind": "def",
          "name": "admmEnergy",
          "line": 96,
          "doc": "The ADMM Lyapunov energy relative to a comparator `(z_star, lam_star)`."
        },
        {
          "kind": "theorem",
          "name": "admmEnergy_nonneg",
          "line": 101,
          "doc": "The ADMM Lyapunov energy is nonnegative for `ρ > 0`."
        },
        {
          "kind": "def",
          "name": "admmGap",
          "line": 109,
          "doc": "The ADMM primal-dual Lagrangian gap relative to a feasible comparator `(x_star, z_star)` and arbitrary dual multiplier `lam_star`."
        },
        {
          "kind": "theorem",
          "name": "ADMMProcess.energy_step",
          "line": 114,
          "doc": "Exact one-step variational inequality for two-block ADMM."
        },
        {
          "kind": "theorem",
          "name": "ADMMProcess.gap_sum",
          "line": 180,
          "doc": "Telescoping the ADMM energy inequality bounds the cumulative primal-dual gap."
        },
        {
          "kind": "theorem",
          "name": "admmGap_convex",
          "line": 202,
          "doc": "For fixed comparators, the ADMM gap is jointly convex in `(x, z)`."
        },
        {
          "kind": "theorem",
          "name": "admm_ergodic_rate",
          "line": 233,
          "doc": "Ergodic `O(1 / T)` convergence rate for two-block convex ADMM: for every feasible comparator `(x_star, z_star)` and every dual vector `lam_star`, the averaged iterates `(x̄_T, z̄_T)` satisfy `f(x̄_T) + g(z̄_T) - (f(x_star) + g(z_star)) + ⟨lam_star, A x̄_T + B z̄_T - c⟩ ≤ E₀ / T`."
        }
      ]
    },
    {
      "module": "OptLean4.PrimalDual.ChambollePock",
      "path": "OptLean4/PrimalDual/ChambollePock.lean",
      "category": "PrimalDual",
      "summary": "# Primal-first Chambolle–Pock with exact proximal steps",
      "theoremCount": 8,
      "defCount": 4,
      "declarations": [
        {
          "kind": "def",
          "name": "IsProxStep",
          "line": 16,
          "doc": "Exact proximal optimality: the scaled proximal residual is a subgradient."
        },
        {
          "kind": "theorem",
          "name": "IsProxStep.comparator",
          "line": 20,
          "doc": "Proximal optimality gives the comparator inequality used in splitting methods."
        },
        {
          "kind": "theorem",
          "name": "IsProxStep.minimizes",
          "line": 29,
          "doc": "The proximal certificate implies minimization of the actual quadratic-regularized objective."
        },
        {
          "kind": "def",
          "name": "pdhgGap",
          "line": 44,
          "doc": "Saddle-point gap against a fixed primal-dual comparator."
        },
        {
          "kind": "def",
          "name": "pdhgEnergy",
          "line": 49,
          "doc": "The positive block-metric energy for the primal-first update order."
        },
        {
          "kind": "theorem",
          "name": "pdhgEnergy_nonneg",
          "line": 53,
          "doc": "The step-size stability condition makes the block energy nonnegative."
        },
        {
          "kind": "theorem",
          "name": "pdhg_energy_identity",
          "line": 73,
          "doc": "The exact block-metric polarization identity underlying the PDHG telescope."
        },
        {
          "kind": "structure",
          "name": "PDHGProcess",
          "line": 88,
          "doc": "A primal-first PDHG trajectory with extrapolation one and exact proximal optimality."
        },
        {
          "kind": "theorem",
          "name": "PDHGProcess.energy_step",
          "line": 100,
          "doc": "Proximal supports derive the one-step energy inequality, including its nonnegative remainder."
        },
        {
          "kind": "theorem",
          "name": "PDHGProcess.gap_sum",
          "line": 133,
          "doc": "Stable PDHG updates telescope to a finite cumulative comparator gap."
        },
        {
          "kind": "theorem",
          "name": "pdhgGap_convex",
          "line": 156,
          "doc": "For fixed comparators the saddle gap is jointly convex in the primal-dual output."
        },
        {
          "kind": "theorem",
          "name": "chambolle_pock_ergodic_rate",
          "line": 174,
          "doc": "Averaged PDHG outputs have an inverse-time saddle gap against every fixed comparator."
        }
      ]
    },
    {
      "module": "OptLean4.Robust.ClippedSGD",
      "path": "OptLean4/Robust/ClippedSGD.lean",
      "category": "Robust",
      "summary": "# Euclidean clipping under finite variance",
      "theoremCount": 16,
      "defCount": 2,
      "declarations": [
        {
          "kind": "def",
          "name": "clipGrad",
          "line": 14,
          "doc": "Radial clipping to the ball of radius `lam`."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_norm_le",
          "line": 18,
          "doc": "Clipping at a nonnegative threshold produces a vector within that threshold."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_residual_norm",
          "line": 26,
          "doc": "Outside the clipping ball, the removed norm is exactly the norm excess."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_zero",
          "line": 37,
          "doc": "Zero-threshold clipping returns the zero vector."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_residual_le",
          "line": 41,
          "doc": "If a comparator is inside the ball, clipping removes at most its distance from the sample."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_error_sq_le",
          "line": 52,
          "doc": "Clipping around a comparator in the ball inflates squared error by at most four."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_residual_quadratic",
          "line": 62,
          "doc": "A half-threshold comparator gives a quadratic pointwise bound on clipping bias."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_aestronglyMeasurable",
          "line": 79,
          "doc": "Radial clipping preserves almost-everywhere strong measurability."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_integrable",
          "line": 89,
          "doc": "Bounded clipped samples are Bochner integrable."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_square_integrable",
          "line": 95,
          "doc": "Bounded clipped samples also have integrable squared norms."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_bias_variance_bound_of_pos",
          "line": 106,
          "doc": "Finite-variance unbiased samples have the requested clipping bias and centered second-moment bounds."
        },
        {
          "kind": "theorem",
          "name": "clipGrad_bias_variance_bound",
          "line": 132,
          "doc": "Clipping bias and variance bounds, including the zero-threshold case forced to have zero mean."
        },
        {
          "kind": "theorem",
          "name": "clipped_sgd_one_step",
          "line": 145,
          "doc": "Smooth clipped SGD satisfies explicit expected descent with a clipping-bias penalty."
        },
        {
          "kind": "theorem",
          "name": "clipped_sgd_one_step_young",
          "line": 190,
          "doc": "Absorbing the clipping-bias pairing with Young's inequality yields a one-step descent bound with a `‖g x‖²` decrease term and explicit bias and threshold-noise penalties."
        },
        {
          "kind": "structure",
          "name": "ClippedSGDProcess",
          "line": 210,
          "doc": "A multi-step clipped-SGD trajectory with time-varying step sizes `γ`, clipping thresholds `lam`, and fresh-sample finite-variance gradient oracles `O`. The structure records the actual pathwise clipped update and a fresh-sample transition law for arbitrary integrable test functions; no descent or convergence inequality is assumed."
        },
        {
          "kind": "theorem",
          "name": "clipped_sgd_expected_step",
          "line": 238,
          "doc": "Expected one-step smooth descent along a `ClippedSGDProcess` under finite-variance oracles and the half-threshold gradient condition."
        },
        {
          "kind": "theorem",
          "name": "clipped_sgd_multistep_descent",
          "line": 271,
          "doc": "Telescoping multi-step descent for finite-variance clipped SGD across `T` steps. This theorem uses the finite-variance (`p = 2`) clipping bias bound; it does not claim a heavy-tailed `p < 2` convergence rate."
        },
        {
          "kind": "theorem",
          "name": "clipped_sgd_stationarity_rate",
          "line": 304,
          "doc": "Weighted-average stationarity bound for finite-variance clipped SGD across `T > 0` steps, exposing the initial objective gap, step sizes, clipping thresholds, and noise variance."
        }
      ]
    },
    {
      "module": "OptLean4.Robust.HeavyTailed",
      "path": "OptLean4/Robust/HeavyTailed.lean",
      "category": "Robust",
      "summary": "# Heavy-tailed moment primitives and generalized `(L₀, L₁)`-smoothness\n\nThis module defines bounded central `p`-th moments for `1 < p ≤ 2` using `Real.rpow`,\nwith explicit integrability of both the random vector and its centered `p`-th moment,\nand formalizes the symmetric max-norm variant of generalized `(L₀, L₁)`-smoothness:\n\n`‖g x - g y‖ ≤ (L₀ + L₁ * max ‖g x‖ ‖g y‖) * ‖x - y‖`.\n\nUnder the explicit locality condition `L₁ * ‖y - x‖ ≤ 1 / 2`, integrating the\ndirectional derivative along the segment yields a local quadratic upper model\nwith local curvature `2 * (L₀ + L₁ * ‖g x‖)`.",
      "theoremCount": 10,
      "defCount": 2,
      "declarations": [
        {
          "kind": "structure",
          "name": "HasBoundedCentralMoment",
          "line": 36,
          "doc": "A random vector with a genuine finite central `p`-th moment for `1 < p ≤ 2`. Both integrability of `ξ` (so the Bochner expectation is genuine) and integrability of `‖ξ - E[ξ]‖ ^ p` are explicit fields."
        },
        {
          "kind": "theorem",
          "name": "HasBoundedCentralMoment.of_variance",
          "line": 52,
          "doc": "A finite-variance random vector satisfies `HasBoundedCentralMoment` at `p = 2`."
        },
        {
          "kind": "theorem",
          "name": "HasBoundedCentralMoment.variance_bound",
          "line": 66,
          "doc": "At `p = 2`, `HasBoundedCentralMoment` recovers the centered variance bound."
        },
        {
          "kind": "theorem",
          "name": "StochasticGradientOracle.hasBoundedCentralMoment",
          "line": 76,
          "doc": "Every `StochasticGradientOracle` with nonnegative scale `σ` satisfies `HasBoundedCentralMoment` with `p = 2` at each query point."
        },
        {
          "kind": "theorem",
          "name": "hasBoundedCentralMoment_const",
          "line": 84,
          "doc": "A deterministic constant random vector has zero central `p`-th moment for any `1 < p ≤ 2`."
        },
        {
          "kind": "def",
          "name": "HasGeneralizedSmoothness",
          "line": 107,
          "doc": "Generalized `(L₀, L₁)`-smoothness (symmetric max-norm gradient-Lipschitz variant): `f` has gradient `g` everywhere and `‖g x - g y‖ ≤ (L₀ + L₁ * max ‖g x‖ ‖g y‖) * ‖x - y‖`. Setting `L₁ = 0` recovers standard `L₀`-Lipschitz gradient smoothness."
        },
        {
          "kind": "theorem",
          "name": "HasLipschitzGradient.hasGeneralizedSmoothness",
          "line": 113,
          "doc": "Standard `L`-Lipschitz gradient smoothness is the `L₁ = 0` specialization of generalized `(L₀, L₁)`-smoothness."
        },
        {
          "kind": "theorem",
          "name": "HasGeneralizedSmoothness.continuous",
          "line": 119,
          "doc": "A generalized `(L₀, L₁)`-smooth objective is continuous."
        },
        {
          "kind": "theorem",
          "name": "HasGeneralizedSmoothness.gradient_bound_local",
          "line": 125,
          "doc": "Within the locality radius `L₁ * ‖z - x‖ ≤ 1 / 2`, the gradient variation from `x` is linearly bounded by `2 * (L₀ + L₁ * ‖g x‖) * ‖z - x‖`."
        },
        {
          "kind": "theorem",
          "name": "generalized_smooth_descent_lemma",
          "line": 147,
          "doc": "Local descent lemma for generalized `(L₀, L₁)`-smooth objectives. Under the explicit short-step condition `L₁ * ‖y - x‖ ≤ 1 / 2`, integrating the directional derivative along `t ↦ x + t • (y - x)` gives the local quadratic upper model `f y ≤ f x + ⟨g x, y - x⟩ + (L₀ + L₁ * ‖g x‖) * ‖y - x‖ ^ 2`."
        },
        {
          "kind": "theorem",
          "name": "generalized_smooth_step_upper_bound",
          "line": 194,
          "doc": "Local upper bound along an arbitrary direction step `x - α • v` for a generalized `(L₀, L₁)`-smooth objective, under the locality condition `L₁ * |α| * ‖v‖ ≤ 1 / 2`."
        },
        {
          "kind": "theorem",
          "name": "generalized_smooth_gd_one_step",
          "line": 208,
          "doc": "One exact gradient step on a generalized `(L₀, L₁)`-smooth objective decreases the objective by `(α / 2) * ‖g x‖ ^ 2` whenever the step is locally admissible."
        }
      ]
    },
    {
      "module": "OptLean4.SecondOrder.CubicNewton",
      "path": "OptLean4/SecondOrder/CubicNewton.lean",
      "category": "SecondOrder",
      "summary": "# Cubic regularization with possibly indefinite Hessians",
      "theoremCount": 17,
      "defCount": 3,
      "declarations": [
        {
          "kind": "def",
          "name": "HasLipschitzHessian",
          "line": 16,
          "doc": "Global Lipschitz continuity of the Hessian in operator norm."
        },
        {
          "kind": "theorem",
          "name": "HasLipschitzHessian.pairing",
          "line": 20,
          "doc": "Operator-norm Hessian regularity controls every bilinear pairing."
        },
        {
          "kind": "def",
          "name": "cubicModel",
          "line": 29,
          "doc": "The cubic model without the constant objective value."
        },
        {
          "kind": "def",
          "name": "IsCubicStep",
          "line": 33,
          "doc": "An exact globally minimizing cubic-regularized step."
        },
        {
          "kind": "theorem",
          "name": "cubic_model_stationarity",
          "line": 37,
          "doc": "Global cubic-model minimization implies its true first-order stationarity equation."
        },
        {
          "kind": "theorem",
          "name": "cubic_model_linear_nonpos",
          "line": 64,
          "doc": "Comparing a global model minimizer with its negative controls the linear term."
        },
        {
          "kind": "theorem",
          "name": "cubic_model_decrease",
          "line": 71,
          "doc": "A globally minimizing cubic model decreases by a cubic power of the step norm."
        },
        {
          "kind": "theorem",
          "name": "cubic_taylor_upper",
          "line": 84,
          "doc": "Lipschitz Hessians imply the sharp cubic Taylor upper bound with coefficient `L / 6`."
        },
        {
          "kind": "theorem",
          "name": "gradient_taylor_remainder",
          "line": 97,
          "doc": "The gradient Taylor remainder is quadratic in the step norm."
        },
        {
          "kind": "theorem",
          "name": "cubic_newton_descent",
          "line": 119,
          "doc": "Exact cubic regularization with parameter `L` decreases a nonconvex objective by `L‖s‖³/12`."
        },
        {
          "kind": "theorem",
          "name": "cubic_newton_gradient_bound",
          "line": 130,
          "doc": "Cubic-model stationarity and the Taylor remainder bound control the new gradient."
        },
        {
          "kind": "theorem",
          "name": "cubic_newton_stationarity_descent_coarse",
          "line": 145,
          "doc": "A denominator-free nonconvex stationarity bound equivalent to a gradient-to-the-three-halves descent estimate with constant `1 / (12 * sqrt L)` when `L > 0`."
        },
        {
          "kind": "theorem",
          "name": "scalar_derivative_affine_interval",
          "line": 162,
          "doc": "An affine derivative bound integrated over an arbitrary ordered interval."
        },
        {
          "kind": "theorem",
          "name": "integral_quadratic_polynomial",
          "line": 178,
          "doc": "Exact integration of a scalar quadratic polynomial."
        },
        {
          "kind": "theorem",
          "name": "scalar_cubic_remainder_tradeoff",
          "line": 194,
          "doc": "Coupling endpoint gradient and objective remainders improves on separate Taylor bounds."
        },
        {
          "kind": "theorem",
          "name": "cubic_taylor_gradient_tradeoff",
          "line": 227,
          "doc": "Lipschitz Hessians couple the cubic objective remainder to the endpoint gradient remainder."
        },
        {
          "kind": "theorem",
          "name": "cubic_newton_stationarity_descent",
          "line": 257,
          "doc": "Cubic Newton's requested three-halves descent coefficient, expressed without square roots: `‖grad(x+s)‖³ ≤ 18 L (f(x)−f(x+s))²`, together with nonnegative objective decrease."
        },
        {
          "kind": "theorem",
          "name": "cubic_newton_gradient_descent",
          "line": 313,
          "doc": "The requested nonconvex cubic descent bound with coefficient `1 / (6 * sqrt (L / 2))`."
        },
        {
          "kind": "theorem",
          "name": "cubic_newton_global_rate",
          "line": 342,
          "doc": "Global `O(T^(-2/3))` stationarity rate for cubic-regularized Newton on a lower-bounded objective: telescoping `cubic_newton_gradient_descent` over `T > 0` steps bounds the minimum `‖grad (X (k + 1))‖^(3/2)` by `6 * √(L / 2) * (f (X 0) - f_star) / T`."
        },
        {
          "kind": "theorem",
          "name": "cubic_newton_complexity",
          "line": 394,
          "doc": "Global `O(ε^(-3/2))` first-order iteration complexity for cubic-regularized Newton (Nesterov–Polyak): after `T ≥ 6 * √(L / 2) * (f (X 0) - f_star) / ε^(3/2)` iterations, at least one iterate `X (k + 1)` (`k < T`) has `‖grad (X (k + 1))‖ ≤ ε`."
        }
      ]
    },
    {
      "module": "OptLean4.SecondOrder.SelfConcordant",
      "path": "OptLean4/SecondOrder/SelfConcordant.lean",
      "category": "SecondOrder",
      "summary": "# Hessians and self-concordant Newton geometry\n\nThe self-concordance interface uses local Hessian comparison estimates. These are\nanalytic regularity assumptions, not assumptions about optimization trajectories.",
      "theoremCount": 19,
      "defCount": 8,
      "declarations": [
        {
          "kind": "structure",
          "name": "SecondDerivativeInfo",
          "line": 19,
          "doc": "Actual first and second derivatives with a symmetric, possibly indefinite Hessian."
        },
        {
          "kind": "structure",
          "name": "HessianInfo",
          "line": 29,
          "doc": "Second derivative information for convex local Hessian geometry."
        },
        {
          "kind": "def",
          "name": "localNormSq",
          "line": 35,
          "doc": "The Hessian quadratic form at the base point."
        },
        {
          "kind": "def",
          "name": "localNorm",
          "line": 39,
          "doc": "The local Hessian seminorm; positive definiteness is not implicit."
        },
        {
          "kind": "theorem",
          "name": "localNorm_sq",
          "line": 43,
          "doc": "The square of the local seminorm recovers the nonnegative Hessian form."
        },
        {
          "kind": "theorem",
          "name": "localNorm_nonneg",
          "line": 49,
          "doc": "Local Hessian seminorms are nonnegative."
        },
        {
          "kind": "theorem",
          "name": "localNormSq_smul",
          "line": 54,
          "doc": "The local quadratic form is homogeneous of degree two."
        },
        {
          "kind": "theorem",
          "name": "localNorm_smul",
          "line": 61,
          "doc": "The local seminorm is absolutely homogeneous."
        },
        {
          "kind": "structure",
          "name": "IsSelfConcordant",
          "line": 69,
          "doc": "Self-concordant local Hessian comparisons, stated directly in quadratic and bilinear forms. The segment variation bound is a convenient consequence of the usual relative Hessian estimate. This interface does not claim a formal equivalence with a third-derivative definition."
        },
        {
          "kind": "theorem",
          "name": "scalar_derivative_affine_upper",
          "line": 85,
          "doc": "An upper bound on a scalar derivative integrates to a linear-plus-quadratic bound."
        },
        {
          "kind": "theorem",
          "name": "scalar_second_derivative_upper",
          "line": 104,
          "doc": "A scalar second derivative bounded by an affine function gives a cubic Taylor upper bound."
        },
        {
          "kind": "theorem",
          "name": "SecondDerivativeInfo.taylor_upper",
          "line": 133,
          "doc": "Integrating the actual Hessian along a segment proves the corresponding Taylor upper bound."
        },
        {
          "kind": "theorem",
          "name": "IsSelfConcordant.local_upper",
          "line": 150,
          "doc": "Local self-concordant Hessian bounds imply a local quadratic upper model."
        },
        {
          "kind": "theorem",
          "name": "SecondDerivativeInfo.gradient_remainder_pairing",
          "line": 160,
          "doc": "Integrating Hessian variation bounds a scalar pairing of the gradient Taylor remainder."
        },
        {
          "kind": "def",
          "name": "IsNewtonDirection",
          "line": 177,
          "doc": "A Newton direction solves the actual Hessian equation. Existence is not implicit."
        },
        {
          "kind": "def",
          "name": "dampedNewtonStep",
          "line": 182,
          "doc": "A conservative damped Newton update that stays strictly inside the local unit ball."
        },
        {
          "kind": "theorem",
          "name": "newton_direction_pairing",
          "line": 186,
          "doc": "Newton's equation identifies the directional decrease with the squared decrement."
        },
        {
          "kind": "theorem",
          "name": "damped_newton_descent",
          "line": 193,
          "doc": "Conservative damping gives an explicit positive decrease in the squared Newton decrement."
        },
        {
          "kind": "theorem",
          "name": "IsSelfConcordant.gradient_remainder",
          "line": 233,
          "doc": "Self-concordant Hessian variation bounds the gradient remainder in the local dual pairing."
        },
        {
          "kind": "theorem",
          "name": "newton_decrement_quadratic",
          "line": 248,
          "doc": "A full Newton step has a quadratic decrement estimate inside the unit local ball. The cubic denominator is a conservative consequence of the segment variation bound."
        },
        {
          "kind": "theorem",
          "name": "newton_decrement_quarter_ball",
          "line": 291,
          "doc": "In a quarter-unit local ball, a full Newton step reduces the decrement quadratically."
        },
        {
          "kind": "theorem",
          "name": "isSelfConcordant_of_constant_hessian",
          "line": 307,
          "doc": "Constant positive-semidefinite Hessians satisfy the local comparison interface."
        },
        {
          "kind": "theorem",
          "name": "newton_local_convergence",
          "line": 338,
          "doc": "Repeated full Newton updates stay in the quarter-unit ball; their decrements converge to zero and satisfy the quadratic estimate at every iteration."
        },
        {
          "kind": "theorem",
          "name": "scalar_derivative_rational_upper",
          "line": 374,
          "doc": "Integrating a rational Hessian bound gives the corresponding first-derivative bound."
        },
        {
          "kind": "theorem",
          "name": "IsSelfConcordant.local_upper_standard",
          "line": 401,
          "doc": "Using the Hessian bound at each intermediate radius improves the local quadratic model from a squared denominator to a single denominator."
        },
        {
          "kind": "def",
          "name": "standardDampedNewtonStep",
          "line": 446,
          "doc": "The standard self-concordant Newton damping `1 / (1 + δ)`."
        },
        {
          "kind": "theorem",
          "name": "standard_damped_newton_descent",
          "line": 451,
          "doc": "Standard Newton damping decreases the objective by at least `δ² / (2(1+δ))`. The logarithmic sharp paper bound is stronger; this estimate uses the same update."
        }
      ]
    },
    {
      "module": "OptLean4.Stochastic.Concentration",
      "path": "OptLean4/Stochastic/Concentration.lean",
      "category": "Stochastic",
      "summary": "# High-probability martingale concentration (Hoeffding & Azuma–Hoeffding)\n\nThis module proves the classical Azuma–Hoeffding concentration inequality for\nbounded martingale difference sequences on a filtered probability space:\n\n1. Elementary hyperbolic bound `(exp t + exp (-t)) / 2 ≤ exp (t² / 2)` (`cosh_le_exp_half_sq`).\n2. Conditional Hoeffding MGF bound `E[exp (s * D_k) | F_k] ≤ exp (s² * c_k² / 2)` for\n   `|D_k| ≤ c_k` a.e. and `E[D_k | F_k] = 0` a.e. (`conditional_hoeffding_mgf`).\n3. Cumulative MGF induction (`azuma_hoeffding_mgf`) and one-sided / two-sided\n   exponential tail bounds (`azuma_hoeffding`, `azuma_hoeffding_two_sided`).",
      "theoremCount": 6,
      "defCount": 0,
      "declarations": [
        {
          "kind": "theorem",
          "name": "cosh_le_exp_half_sq",
          "line": 29,
          "doc": "Elementary hyperbolic inequality: `(exp t + exp (-t)) / 2 ≤ exp (t² / 2)` for all `t : ℝ`."
        },
        {
          "kind": "theorem",
          "name": "exp_mul_le_of_abs_le",
          "line": 109,
          "doc": "Pointwise convexity inequality for `exp (s * x)` on `[-c, c]`."
        },
        {
          "kind": "theorem",
          "name": "conditional_hoeffding_mgf",
          "line": 138,
          "doc": "Conditional Hoeffding MGF bound: if `|D| ≤ c` a.e. and `E[D | m] = 0` a.e., then `E[exp (s * D) | m] ≤ exp (s² * c² / 2)` a.e."
        },
        {
          "kind": "theorem",
          "name": "azuma_hoeffding_mgf",
          "line": 197,
          "doc": "Azuma–Hoeffding MGF bound for a bounded martingale difference sequence `D` adapted to `F (k + 1)` with `E[D_k | F_k] = 0` a.e. and `|D_k| ≤ c_k` a.e."
        },
        {
          "kind": "theorem",
          "name": "azuma_hoeffding",
          "line": 290,
          "doc": "Azuma–Hoeffding one-sided tail inequality: for a bounded martingale difference sequence `|D_k| ≤ c_k` a.e. with `E[D_k | F_k] = 0` a.e., `P(∑_{k < T} D_k ≥ ε) ≤ exp (-ε² / (2 ∑_{k < T} c_k²))`."
        },
        {
          "kind": "theorem",
          "name": "azuma_hoeffding_two_sided",
          "line": 347,
          "doc": "Azuma–Hoeffding two-sided tail inequality: `P(|∑_{k < T} D_k| ≥ ε) ≤ 2 * exp (-ε² / (2 ∑_{k < T} c_k²))`."
        }
      ]
    },
    {
      "module": "OptLean4.Stochastic.SGD",
      "path": "OptLean4/Stochastic/SGD.lean",
      "category": "Stochastic",
      "summary": "# Stochastic gradient descent\n\nOne-step results use actual Bochner expectations on a probability space.\nThe multi-step interface expresses fresh resampling through a transition law\nfor integrable test functions; it does not assume a convergence recurrence.",
      "theoremCount": 15,
      "defCount": 1,
      "declarations": [
        {
          "kind": "theorem",
          "name": "HasLipschitzGradient.neg",
          "line": 25,
          "doc": "Negation preserves the Lipschitz-gradient constant."
        },
        {
          "kind": "theorem",
          "name": "direction_step_upper_bound",
          "line": 36,
          "doc": "The smooth quadratic model applies to every search direction, including noisy ones."
        },
        {
          "kind": "theorem",
          "name": "sgd_objective_integrable",
          "line": 44,
          "doc": "Smooth objectives of one-step samples are integrable by quadratic domination."
        },
        {
          "kind": "theorem",
          "name": "sgd_one_step_expectation",
          "line": 67,
          "doc": "Expected one-step SGD descent under unbiasedness and bounded variance."
        },
        {
          "kind": "theorem",
          "name": "sgd_one_step_descent",
          "line": 87,
          "doc": "An admissible step simplifies expected descent to a gradient-square decrease plus noise."
        },
        {
          "kind": "theorem",
          "name": "sgd_pl_one_step",
          "line": 100,
          "doc": "PL turns expected descent into a one-step affine contraction."
        },
        {
          "kind": "structure",
          "name": "SGDProcess",
          "line": 112,
          "doc": "A process whose marginal transitions use a fresh sample from the oracle. The law is stated for every integrable real test function, independently of any objective or convergence bound. `Ξ` carries trajectories and `Ω` carries fresh noise."
        },
        {
          "kind": "theorem",
          "name": "sgd_pl_expected_step",
          "line": 132,
          "doc": "Integrating the pointwise PL bound gives the process's affine expectation recurrence."
        },
        {
          "kind": "theorem",
          "name": "sgd_pl_constant_step_rate",
          "line": 157,
          "doc": "Constant-step SGD converges geometrically up to the classical PL noise ball. Objective and kernel integrability are explicit, and the process supplies the fresh-sample law. The condition `μ * α ≤ 1` makes the contraction nonnegative."
        },
        {
          "kind": "theorem",
          "name": "sgd_strong_convex_constant_step_rate",
          "line": 185,
          "doc": "The PL noise-ball theorem applies to strongly convex objectives."
        },
        {
          "kind": "theorem",
          "name": "step_distance_sq",
          "line": 199,
          "doc": "The squared-distance identity underlying stochastic convex regret bounds."
        },
        {
          "kind": "theorem",
          "name": "sgd_distance_integrable",
          "line": 208,
          "doc": "One stochastic step has an integrable squared distance from any fixed reference point."
        },
        {
          "kind": "theorem",
          "name": "sgd_distance_identity",
          "line": 216,
          "doc": "The exact expected squared-distance identity for an unbiased oracle."
        },
        {
          "kind": "theorem",
          "name": "sgd_convex_distance_step",
          "line": 231,
          "doc": "A bounded raw second moment gives the standard convex SGD distance estimate."
        },
        {
          "kind": "theorem",
          "name": "sgd_convex_expected_step",
          "line": 246,
          "doc": "The fresh-sample law lifts the convex distance bound to random iterates."
        },
        {
          "kind": "theorem",
          "name": "sgd_convex_average_rate",
          "line": 274,
          "doc": "Convex SGD's average expected gap is bounded by a distance term plus a sampling term. The assumption is a uniformly bounded raw second moment, as in the classical convex SGD theorem. Taking the step proportional to `1 / √k` yields `O(1/√k)`."
        }
      ]
    },
    {
      "module": "OptLean4.Stochastic.SGDRates",
      "path": "OptLean4/Stochastic/SGDRates.lean",
      "category": "Stochastic",
      "summary": "# Expected convergence rates for filtered SGD trajectories",
      "theoremCount": 16,
      "defCount": 1,
      "declarations": [
        {
          "kind": "theorem",
          "name": "FilteredSGD.stationarity_step",
          "line": 20,
          "doc": "Admissible steps convert conditional expected descent into a stationarity estimate."
        },
        {
          "kind": "theorem",
          "name": "sgd_nonconvex_smooth_sum",
          "line": 38,
          "doc": "Telescoping stationarity bound for varying steps and actual random iterates."
        },
        {
          "kind": "theorem",
          "name": "sgd_nonconvex_smooth_rate",
          "line": 61,
          "doc": "The weighted mean squared gradient is bounded by the initial gap and accumulated noise."
        },
        {
          "kind": "theorem",
          "name": "sgd_nonconvex_min_rate",
          "line": 76,
          "doc": "At least one expected squared gradient satisfies the same weighted bound."
        },
        {
          "kind": "theorem",
          "name": "smooth_objective_integrable",
          "line": 89,
          "doc": "A smooth objective is integrable along any square-integrable random vector."
        },
        {
          "kind": "theorem",
          "name": "FilteredSGD.objective_integrable",
          "line": 108,
          "doc": "The moment fields of a filtered trajectory suffice for objective integrability."
        },
        {
          "kind": "theorem",
          "name": "FilteredSGD.pl_recurrence",
          "line": 113,
          "doc": "PL converts the derived stationarity estimate into an expected-gap recurrence."
        },
        {
          "kind": "theorem",
          "name": "sgd_pl_diminishing_rate",
          "line": 132,
          "doc": "Inverse-time steps yield an explicit inverse-time expected PL objective gap."
        },
        {
          "kind": "theorem",
          "name": "sgd_nonconvex_constant_rate",
          "line": 156,
          "doc": "The horizon-tuned constant step gives an explicit stationarity bound of order `T⁻¹/²`."
        },
        {
          "kind": "theorem",
          "name": "integrable_pairing_of_square_moments",
          "line": 202,
          "doc": "Square-integrable vector observables have integrable scalar pairings."
        },
        {
          "kind": "theorem",
          "name": "FilteredSGD.expected_pairing",
          "line": 213,
          "doc": "Pairing an adapted observable with an unbiased direction preserves its expectation."
        },
        {
          "kind": "theorem",
          "name": "FilteredSGD.distance_integrable",
          "line": 232,
          "doc": "Squared distance to any deterministic reference has a finite expectation."
        },
        {
          "kind": "theorem",
          "name": "FilteredSGD.convex_distance_step",
          "line": 239,
          "doc": "Convexity and conditional unbiasedness give the expected squared-distance progress bound."
        },
        {
          "kind": "def",
          "name": "weightedIterate",
          "line": 284,
          "doc": "The step-size-weighted average of a finite trajectory."
        },
        {
          "kind": "theorem",
          "name": "weightedIterate_jensen",
          "line": 289,
          "doc": "Jensen's inequality controls the objective at the weighted average on every sample path."
        },
        {
          "kind": "theorem",
          "name": "FilteredSGD.weightedIterate_memLp",
          "line": 302,
          "doc": "Weighted averages retain the trajectory's second-moment integrability."
        },
        {
          "kind": "theorem",
          "name": "sgd_convex_ergodic_rate",
          "line": 310,
          "doc": "Convex SGD controls the expected objective at the weighted average, for any comparator."
        }
      ]
    },
    {
      "module": "OptLean4.Stochastic.Trajectory",
      "path": "OptLean4/Stochastic/Trajectory.lean",
      "category": "Stochastic",
      "summary": "# Sampled trajectories and conditional first-order oracles\n\nThe recursive trajectory can use any measurable noise sequence, including an\ni.i.d. sequence on a product probability space. `FilteredSGD` records the weaker\nmartingale-difference assumptions actually needed by the expectation proofs.",
      "theoremCount": 11,
      "defCount": 4,
      "declarations": [
        {
          "kind": "def",
          "name": "sgdTrajectory",
          "line": 23,
          "doc": "SGD driven by an explicit sequence of noise samples and varying deterministic steps."
        },
        {
          "kind": "theorem",
          "name": "sgdTrajectory_zero",
          "line": 29,
          "doc": "The sampled trajectory starts at its specified deterministic initial point."
        },
        {
          "kind": "theorem",
          "name": "sgdTrajectory_succ",
          "line": 33,
          "doc": "The sampled trajectory satisfies the SGD update exactly, on every sample path."
        },
        {
          "kind": "theorem",
          "name": "sgdTrajectory_measurable",
          "line": 39,
          "doc": "Joint measurability of the oracle and measurable noise give measurable iterates."
        },
        {
          "kind": "theorem",
          "name": "sgdTrajectory_integrable",
          "line": 49,
          "doc": "Integrable sampled directions give integrable finite-time iterates."
        },
        {
          "kind": "structure",
          "name": "FilteredSGD",
          "line": 61,
          "doc": "A filtered SGD trajectory with conditional unbiasedness and conditional bounded variance. Moment assumptions ensure that every scalar and vector expectation used below is genuine."
        },
        {
          "kind": "def",
          "name": "FilteredSGD.ofDeterministic",
          "line": 97,
          "doc": "Every exact-gradient trajectory defines a filtered SGD process with zero noise. This constructor witnesses compatibility of the moment, adaptedness, and conditional laws; it does not assume any descent or convergence inequality."
        },
        {
          "kind": "theorem",
          "name": "FilteredSGD.iterate_integrable",
          "line": 122,
          "doc": "The pathwise recursion and integrable directions imply integrable iterates."
        },
        {
          "kind": "theorem",
          "name": "FilteredSGD.expected_alignment",
          "line": 134,
          "doc": "Conditional unbiasedness determines the expected alignment with the true gradient."
        },
        {
          "kind": "theorem",
          "name": "FilteredSGD.second_moment_bound",
          "line": 148,
          "doc": "Conditional variance control implies the unconditional raw second-moment bound."
        },
        {
          "kind": "theorem",
          "name": "iterated_expectation_descent",
          "line": 165,
          "doc": "The one-step smooth model and the tower property give full expected descent."
        },
        {
          "kind": "def",
          "name": "minibatchMean",
          "line": 190,
          "doc": "The arithmetic mean of finitely many sampled directions."
        },
        {
          "kind": "theorem",
          "name": "minibatch_unbiased",
          "line": 196,
          "doc": "Averaging integrable estimators with a common mean preserves unbiasedness."
        },
        {
          "kind": "theorem",
          "name": "independent_sum_second_moment",
          "line": 206,
          "doc": "Independent centered Hilbert-space samples have additive second moments."
        },
        {
          "kind": "theorem",
          "name": "minibatch_variance_reduction",
          "line": 240,
          "doc": "A batch of `b` independent unbiased estimators has variance at most `σ² / b`."
        }
      ]
    },
    {
      "module": "OptLean4.StochasticApproximation.RobbinsSiegmund",
      "path": "OptLean4/StochasticApproximation/RobbinsSiegmund.lean",
      "category": "StochasticApproximation",
      "summary": "# Almost-supermartingales and predictable localization",
      "theoremCount": 18,
      "defCount": 3,
      "declarations": [
        {
          "kind": "def",
          "name": "rsScale",
          "line": 16,
          "doc": "The multiplicative normalization for an almost-supermartingale."
        },
        {
          "kind": "def",
          "name": "rsPrefix",
          "line": 20,
          "doc": "The finite predictable sum of a sequence."
        },
        {
          "kind": "def",
          "name": "rsLocalized",
          "line": 24,
          "doc": "Predictable localization suppresses an increment when the next noise budget exceeds `R`."
        },
        {
          "kind": "theorem",
          "name": "rsScale_succ",
          "line": 29,
          "doc": "The normalizing product gains one factor at each step."
        },
        {
          "kind": "theorem",
          "name": "rsScale_one_le",
          "line": 34,
          "doc": "Nonnegative multiplicative errors keep the normalizer at least one."
        },
        {
          "kind": "theorem",
          "name": "rsScale_pos",
          "line": 44,
          "doc": "The normalizing product is positive."
        },
        {
          "kind": "theorem",
          "name": "rsScale_monotone",
          "line": 48,
          "doc": "The normalizing product is increasing on each sample path."
        },
        {
          "kind": "theorem",
          "name": "rsPrefix_succ",
          "line": 57,
          "doc": "A predictable prefix gains its current summand."
        },
        {
          "kind": "theorem",
          "name": "rsLocalized_eq",
          "line": 62,
          "doc": "Before the increasing noise budget crosses its threshold, localization leaves the process intact."
        },
        {
          "kind": "theorem",
          "name": "rsLocalized_lower",
          "line": 76,
          "doc": "Localization gives a deterministic lower bound without integrability of the total noise budget."
        },
        {
          "kind": "theorem",
          "name": "rsScale_stronglyMeasurable",
          "line": 101,
          "doc": "The normalizing product up to `n` is measurable at every time at least `n−1`."
        },
        {
          "kind": "theorem",
          "name": "rsPrefix_stronglyMeasurable",
          "line": 109,
          "doc": "A prefix of adapted summands is predictable at its upper endpoint."
        },
        {
          "kind": "theorem",
          "name": "rsPrefix_integrable",
          "line": 116,
          "doc": "Integrable summands have integrable finite prefixes."
        },
        {
          "kind": "theorem",
          "name": "supermartingale_bounded_below_converges",
          "line": 133,
          "doc": "A real supermartingale with a deterministic lower bound converges almost surely."
        },
        {
          "kind": "theorem",
          "name": "rsLocalized_supermartingale",
          "line": 159,
          "doc": "Suppressing increments on a predictable event preserves the supermartingale property."
        },
        {
          "kind": "theorem",
          "name": "supermartingale_predictable_lower_converges",
          "line": 198,
          "doc": "A predictable increasing, almost-surely bounded lower envelope suffices for supermartingale convergence. No integrable bound on the envelope is required."
        },
        {
          "kind": "theorem",
          "name": "robbins_siegmund_additive",
          "line": 220,
          "doc": "The additive almost-supermartingale theorem with a pathwise summable error budget."
        },
        {
          "kind": "theorem",
          "name": "rsScale_le_exp",
          "line": 300,
          "doc": "The product normalizer is bounded by the exponential of the cumulative multiplicative error."
        },
        {
          "kind": "theorem",
          "name": "robbins_siegmund",
          "line": 311,
          "doc": "Robbins–Siegmund with almost-sure summability of the random multiplicative and additive errors. No summability of their expectations is assumed."
        },
        {
          "kind": "theorem",
          "name": "robbins_siegmund_deterministic",
          "line": 400,
          "doc": "Deterministic almost-supermartingale convergence, obtained by a one-point probability space."
        },
        {
          "kind": "theorem",
          "name": "tendsto_zero_of_weighted_summable",
          "line": 427,
          "doc": "A convergent nonnegative sequence with summable weighted values tends to zero when the nonnegative weights have divergent sum."
        }
      ]
    },
    {
      "module": "OptLean4.StochasticApproximation.SA",
      "path": "OptLean4/StochasticApproximation/SA.lean",
      "category": "StochasticApproximation",
      "summary": "# Robbins–Monro stochastic approximation with coercive drift",
      "theoremCount": 8,
      "defCount": 3,
      "declarations": [
        {
          "kind": "structure",
          "name": "HasRootDrift",
          "line": 16,
          "doc": "Coercivity toward a root and linear growth of a stochastic-approximation drift."
        },
        {
          "kind": "theorem",
          "name": "HasRootDrift.root",
          "line": 28,
          "doc": "The growth condition certifies that the reference point is an actual root."
        },
        {
          "kind": "structure",
          "name": "SAProcess",
          "line": 39,
          "doc": "An actual Robbins–Monro recursion with adapted iterates and square-integrable martingale noise. Moment assumptions concern individual times, not a convergence rate or a summable trajectory."
        },
        {
          "kind": "theorem",
          "name": "sa_distance_integrable",
          "line": 66,
          "doc": "Linear growth propagates the initial second moment through the actual recursion. No all-time moment assumption is needed when constructing a stochastic-approximation process."
        },
        {
          "kind": "def",
          "name": "SAProcess.of_initial_moments",
          "line": 104,
          "doc": "Build the process from an initial second moment and the noise laws; all later distance moments are proved from linear drift growth."
        },
        {
          "kind": "theorem",
          "name": "SAProcess.distance_step",
          "line": 125,
          "doc": "The actual update and drift bounds give a pathwise squared-distance estimate."
        },
        {
          "kind": "theorem",
          "name": "SAProcess.centered_pairing",
          "line": 146,
          "doc": "Conditional mean-zero noise eliminates the adapted distance/noise pairing."
        },
        {
          "kind": "theorem",
          "name": "SAProcess.conditional_distance_step",
          "line": 166,
          "doc": "The Robbins–Siegmund recurrence is derived from the recursion and conditional noise moments."
        },
        {
          "kind": "theorem",
          "name": "SAProcess.almost_sure_convergence",
          "line": 204,
          "doc": "Robbins–Monro steps give almost-sure convergence of the actual iterates to the drift root."
        },
        {
          "kind": "theorem",
          "name": "SAProcess.mean_square_step",
          "line": 235,
          "doc": "Integrating the derived conditional estimate gives a deterministic mean-square recurrence."
        },
        {
          "kind": "theorem",
          "name": "SAProcess.mean_square_convergence",
          "line": 254,
          "doc": "Robbins–Monro steps also give mean-square convergence, using the integrated recurrence."
        }
      ]
    },
    {
      "module": "OptLean4.StochasticApproximation.TwoTimescale",
      "path": "OptLean4/StochasticApproximation/TwoTimescale.lean",
      "category": "StochasticApproximation",
      "summary": "# Two-timescale stochastic approximation\n\nThis module formalizes coupled two-timescale stochastic approximation recursions\non real Hilbert spaces `E` (slow iterate `X`) and `F` (fast iterate `Y`):\n\n`X (n + 1) = X n - a n • (h (X n) (Y n) + ξ n)`\n`Y (n + 1) = Y n - b n • (g (X n) (Y n) + ζ n)`\n\nIt provides the filtered process interface `TwoTimescaleSA`, the coupled Lyapunov\nrecurrence `two_timescale_lyapunov_step` under timescale separation `a n ≤ r * b n`,\nand the coupled convergence theorem `two_timescale_coupled_convergence` proving\n`u n → 0` and `v n → 0` via `robbins_siegmund_deterministic` and\n`tendsto_zero_of_weighted_summable`.",
      "theoremCount": 2,
      "defCount": 1,
      "declarations": [
        {
          "kind": "structure",
          "name": "TwoTimescaleSA",
          "line": 35,
          "doc": "A coupled two-timescale stochastic approximation process with actual slow/fast updates, adaptedness, finite second moments, conditional mean-zero noise, and bounded noise variances."
        },
        {
          "kind": "theorem",
          "name": "two_timescale_lyapunov_step",
          "line": 72,
          "doc": "Coupled Lyapunov step for two-timescale SA: combining slow error `u n` and fast tracking error `v n` into `V n = u n + w * v n` yields a Robbins–Siegmund supermartingale recurrence under explicit timescale-separation conditions `w * C_yx * a n ≤ (μ_x / 2) * a n` and `C_xy * a n ≤ w * (μ_y / 2) * b n`."
        },
        {
          "kind": "theorem",
          "name": "two_timescale_coupled_convergence",
          "line": 100,
          "doc": "Coupled convergence theorem for two-timescale SA: under nonsummable slow steps `a`, square-summable `a` and `b`, and timescale separation `a n ≤ r * b n` with `w * C_yx ≤ μ_x / 2` and `C_xy * r ≤ w * (μ_y / 2)`, both `u n → 0` and `v n → 0`."
        }
      ]
    },
    {
      "module": "OptLean4.Tools.ConvexSmooth",
      "path": "OptLean4/Tools/ConvexSmooth.lean",
      "category": "Tools",
      "summary": "# First-order convexity and cocoercivity on real Hilbert spaces",
      "theoremCount": 7,
      "defCount": 0,
      "declarations": [
        {
          "kind": "theorem",
          "name": "convex_gradient_support",
          "line": 16,
          "doc": "A differentiable convex function lies above its gradient's supporting hyperplane."
        },
        {
          "kind": "theorem",
          "name": "convex_with_gradient",
          "line": 32,
          "doc": "Native convexity and gradients supply the first-order convexity predicate."
        },
        {
          "kind": "theorem",
          "name": "convex_gradient_monotonicity",
          "line": 38,
          "doc": "The gradient of a differentiable convex function is a monotone operator."
        },
        {
          "kind": "theorem",
          "name": "HasLipschitzGradient.sub_inner",
          "line": 48,
          "doc": "Subtracting a linear functional preserves the Lipschitz-gradient constant."
        },
        {
          "kind": "theorem",
          "name": "convex_smooth_gradient_gap",
          "line": 59,
          "doc": "The convex smooth interpolation inequality controls gradient differences by a Bregman gap."
        },
        {
          "kind": "theorem",
          "name": "cocoercivity",
          "line": 73,
          "doc": "Baillon–Haddad cocoercivity for a convex function with an `L`-Lipschitz gradient."
        },
        {
          "kind": "theorem",
          "name": "strong_convex_grad_norm_bound",
          "line": 88,
          "doc": "Strong convexity implies the PL gradient bound at an attained reference value. An arbitrary lower bound is insufficient: the reference value must be attained (or specified as the infimum with a separate approximation argument)."
        }
      ]
    },
    {
      "module": "OptLean4.Tools.Recurrences",
      "path": "OptLean4/Tools/Recurrences.lean",
      "category": "Tools",
      "summary": "# Scalar recurrences and weighted bounds",
      "theoremCount": 3,
      "defCount": 1,
      "declarations": [
        {
          "kind": "theorem",
          "name": "geom_series_bound",
          "line": 12,
          "doc": "A nonnegative forcing term gives the usual geometric noise-floor bound."
        },
        {
          "kind": "def",
          "name": "diminishingRateConstant",
          "line": 21,
          "doc": "An explicit constant for the inverse-time recurrence bound."
        },
        {
          "kind": "theorem",
          "name": "diminishing_step_rate",
          "line": 25,
          "doc": "Chung's inverse-time bound, with the explicit maximum of the initial and noise constants."
        },
        {
          "kind": "theorem",
          "name": "telescoping_weighted_avg",
          "line": 68,
          "doc": "A positive weighted sum bounds the minimum over a nonempty finite horizon."
        }
      ]
    }
  ]
};