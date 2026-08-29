# Paper-to-Lean theorem map

| Paper claim | Lean theorem(s) | Formalization level |
|---|---|---|
| Full-precision teacher is a fractional relaxed optimum | `scalar_fractional_decode`, `fractional_anchor_global_min` | General nonnegative discrepancy |
| Diagonal fixed-grid objective linearizes over Boolean codes | `binary_square_linearization` | Exact |
| Frobenius/diagonal scalar rounding reduces to nearest rounding | `round_down_optimal`, `round_up_optimal` | Exact scalar coordinate |
| Fisher metric pulls back through the decoder Jacobian | `scalar_pullback_fisher` | Exact one-dimensional chart |
| Fisher quadratic is coordinate invariant | `scalar_fisher_reparameterization` | Exact nonzero scalar reparameterization |
| Continuous response induces a Schur-shortened objective | `blockQuadratic_complete_square`, `blockQuadratic_global_min` | Exact rank-one compensator |
| Shortened curvature remains nonnegative under PSD conditions | `shortenedCoeff_nonnegative` | Exact 2x2 principal block |
| Fisher can miss identifiable singular directions | `fisher_insufficiency_witness` | Exact quartic witness |
| Contact order alone does not determine singular zero-fiber geometry | `productSingularity_axis`, `isolatedQuartic_axis_positive`, `quartic_diagonal_scaling` | Exact polynomial witnesses |
| Exact empirical optimization pays a `2 ε` transfer term | `exact_search_oracle_inequality` | Deterministic uniform-deviation theorem |
| Taylor/jet intervals can certify the true candidate ordering | `remainder_ranking_certificate`, `unique_min_of_interval_separation` | Exact interval logic |
| Weight-only information cannot identify deployment-optimal rounding | `weight_only_no_free_lunch` | Exact two-geometry counterexample |
| Trace-bounded uncertainty gives a worst-case endpoint in 1D | `scalar_dro_upper`, `scalar_dro_attained`, `two_sided_dro_upper` | Exact scalar analogue |
| Increasing rate budget enlarges feasibility | `rateFeasible_mono` | Exact |
