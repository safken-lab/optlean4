# Getting Started with OptLean4

## Prerequisites

Install [elan](https://github.com/leanprover/elan), the Lean 4 toolchain manager.
The exact Lean and Mathlib versions are pinned in `lean-toolchain` and `lake-manifest.json`.

## Building the Library

Always download Mathlib's prebuilt `.olean` cache before building so you do not compile Mathlib from source:

```sh
lake exe cache get
lake build
```

To build a single module during development:

```sh
lake build OptLean4.Nonsmooth.Proximal
```

The repository builds with `autoImplicit = false` and `warningAsError = true`.

## Your First Import

Create a Lean file in a project depending on `OptLean4` (or run `lake env lean --stdin` inside the repo):

```lean
import OptLean4

#check OptLean4.descent_lemma
#check OptLean4.fista_convex_rate
#check OptLean4.slater_strong_duality
#check OptLean4.admm_ergodic_rate
#check OptLean4.dsgd_smooth_convergence_linear_speedup
#check OptLean4.azuma_hoeffding_two_sided
```

## Verification Standards

Before committing changes to `OptLean4`:

1. Build each modified module (`lake build OptLean4.<Module>`).
2. Run a full `lake build` with zero warnings or errors.
3. Verify zero proof gaps (`sorry`, `admit`, or custom `axiom` declarations).
4. Audit principal theorems with `#print axioms` to confirm they depend only on `[propext, Classical.choice, Quot.sound]`.
