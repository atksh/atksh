# Mechanized proof manifest

This project machine-checks the algebraic and finite-optimization core of the paper's singular information-geometric PTQ framework. The Lean sources contain no proof placeholders and introduce no user axioms.

## Fully mechanized statements

1. Fractional teacher anchor: `scalar_fractional_decode`, `scalar_fractional_mem_unit`, `fractional_anchor_global_min`, `fractional_anchor_value`.
2. Fixed-grid Boolean rounding: `binary_square_linearization`, midpoint optimality and strictness theorems.
3. Scalar Fisher pullback and coordinate invariance: `scalar_pullback_fisher`, `scalar_fisher_reparameterization`, finite-sample nullity and nonnegativity.
4. Continuous-compensator elimination: completion of the square, closed-form response, global minimality, and nonnegative rank-one Schur coefficient.
5. Singular Fisher witness: quartic KL positivity, zero fiber, Fisher insufficiency, and distinct quartic zero-fiber examples.
6. Exact empirical search: deterministic `2 ε` oracle inequality and remainder-interval ranking certificates.
7. Calibration-free minimax controls: scalar and two-sided trace-budget bounds and attainability.
8. Weight-only no-free-lunch witness.
9. Rate-budget monotonicity.

## Deliberately not claimed as mechanized here

The package does not formalize Watanabe's resolution-of-singularities theorem, RLCT/WBIC asymptotics, analytic KL Taylor expansion for arbitrary neural statistical models, the full matrix pseudoinverse shortened-Fisher formula, or the matrix spectral-norm trace-ball duality. Those require substantial analytic and algebraic-geometry infrastructure beyond the current mathlib formalization. The paper must cite them as external mathematical results or state them as assumptions; it must not present this package as a formal verification of singular learning theory in full.

The rank-one shortening and scalar DRO theorems are exact, nontrivial special cases of the matrix statements and serve as executable proof witnesses for the algebra used by the method.
