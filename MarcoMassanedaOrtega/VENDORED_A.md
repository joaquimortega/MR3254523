# Vendored files (portA)

Source: `MR2006561/MarcoMassanedaOrtega/`. All files became modules with
`@[expose] public noncomputable section`; `import OrtegaCerdaMultipliers` and `Bridge` were removed.

## `Doubling/Basic.lean` (from `Doubling/Basic.lean`)

Dropped: `massRadius_nonneg`, `massRadius_le_add_dist` (the statements of
`AnalysisToolkit.massRadius_nonneg`, `AnalysisToolkit.massRadius_le_add_dist`, which replace them).
`rhoClosedBall` of the source `Basic.lean` is not ported (nothing uses it here).
Added: `IsDoublingMeasure.isUnifLocDoublingMeasure` (bridge to the common library).

| source | replacement |
|---|---|
| `OC.measure_sphere_plane` | `IsUnifLocDoublingMeasure.measure_sphere_eq_zero` |
| `OC.measure_eq_zero_of_isPorous_plane`, `OC.isPorous_line` | `IsPorous.measure_eq_zero`, `isPorous_setOf_sub_mem` |
| `OC.IsLocDoublingM.measure_closedBall` | `IsUnifLocDoublingMeasure.measure_closedBall_eq_measure_ball` |
| `OC.continuous_measure_ball_plane` | `IsUnifLocDoublingMeasure.continuous_measure_ball` |
| `OC.IsLocDoublingM.massRadiusM_pos`, `…measure_ball_massRadiusM` | `massRadius_pos`, `measure_ball_massRadius` |
| `OC.measure_ball_lt_one_of_lt_massRadiusM` | `measure_ball_lt_one_of_lt_massRadius` |
| `OC.lipschitzWith_massRadiusM` | `lipschitzWith_massRadius` |
| `massRadius_antitone_measure` (proof) | `massRadius_anti` |
| `OC.rpow_logb_comm` | private copy from `OrtegaCerdaMultipliers/Doubling/Abstract.lean` of MR2006561 (the library's is private) |
| `IsSubharmonicWeight` fields `finite_of_compact`, `carried`, `laplacian_eq` | `measure_lt_top`, `measure_compl`, `integral_mul_laplacian` |

## `Integrals.lean` (from `Integrals.lean`)

Kept: everything about single integrals (up to `remark2'`, including the auxiliary estimates).
Dropped: the whole section on separated sequences (`IsRhoSeparatedWith`, `lemma6`, `corollary7`,
`corollary7'`, `countRho_le`, `encard_setOf_mem_rhoBall_le` and their helpers).

| source | replacement |
|---|---|
| `OC.ofReal_log_le_tsum_indicator` | private copy from `OrtegaCerdaMultipliers/Doubling/Abstract.lean` of MR2006561 (the library's is private) |
| `OC.IsLocDoublingM.integrableOn_log_dist` | `integrableOn_log_dist` |

## `Metric.lean` (from `Metric.lean`)

Dropped: `isRhoSeparated_iff_rhoDist`. No other change (docstrings).

## `Local/LogEstimates.lean` (from `Local/LogEstimates.lean`)

No change except the header and docstrings.

## `Local/MeanValue.lean` (from `Local/MeanValue.lean`)

| source | replacement |
|---|---|
| `OC.lintegral_ball_eq_lintegral_circle` | `setLIntegral_ball_eq_lintegral_circleMap` |
| `OC.norm_circleMap_sub_center` | `circleMap_sub_center`, `norm_circleMap_zero` |

## `LocalPotential.lean` (from `LocalPotential.lean`)

Kept: everything from `localPotential` on, including `lemma13*` and `norm_mul_exp_le_of_sphere`.
Dropped: the API of `fockNorm` and `seqNorm`; the import of `Foundations/NormalFamily` (unused).

| source | replacement |
|---|---|
| `OC.integral_logPotential_mul_laplacian` | `integral_integral_log_norm_sub_mul_laplacian` |
| `OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian` | `ContDiff.continuous_laplacian`, `HasCompactSupport.laplacian` |
| `OC.harmonicOnNhd_of_weakHarmonic` | `harmonicOnNhd_of_integral_laplacian_smul_eq_zero` |
| `IsSubharmonicWeight.laplacian_eq` | `integral_mul_laplacian` |

## `Local.lean` (from `Local.lean`)

Kept: `lemma19c`, `lemma19a`, `lemma19a_pow`, `abs_exp_sub_one_le_exp_abs_mul`, `oscillation`,
`oscillation_small` and their private helpers. Dropped: everything else (`lemma20_radius`,
`lemma20`, inclusions, Bessel, completeness, normal families). No `OC` name is used.
`Foundations/NormalFamily.lean` is not ported.
