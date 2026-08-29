# Singular Information-Geometric PTQ — Lean 4 proofs

A Lean 4 / mathlib formalization of the mechanizable core used in the paper's theoretical section on low-bit post-training quantization.

## Pinned environment

- Lean: `v4.33.1`
- mathlib: `v4.33.1`

## Build

```bash
./scripts/build.sh
```

The build compiles all modules, rejects proof placeholders and user-declared axioms, and checks the aggregate import file.

## Scope

The package proves the finite-dimensional algebra, discrete-rounding identities, rank-one continuous-compensator reduction, deterministic selection bounds, singular counterexamples, scalar distributionally robust bounds, no-free-lunch witness, and rate monotonicity.

See `PROOF_MANIFEST.md` for the exact boundary between mechanized statements and external singular-learning-theory results.
