# Formalization boundary and review finding

The theory note states several general matrix and singular-asymptotic results. A strict formal review separates them into three classes.

## Class A — proved in Lean in this release

All finite algebra and order arguments listed in `PROOF_MANIFEST.md` are machine checked.

## Class B — proved only as exact lower-dimensional instances

The matrix quotient-shortened Fisher theorem is represented by its exact 2x2/rank-one Schur case. The full trace-ball spectral duality is represented by its exact one-dimensional two-sided case. These instances validate the algebra but do not substitute for a formal proof of the full matrix theorem.

## Class C — external theory, not machine checked here

Resolution of singularities, RLCT asymptotics, WBIC, WAIC, analytic contact-order results for arbitrary neural likelihoods, and general Fisher/KL expansions remain external mathematical inputs. A paper using them must give precise hypotheses and cite the original results. They are not silently postulated as Lean axioms in this project.
