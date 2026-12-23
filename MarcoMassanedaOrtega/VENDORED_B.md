# Vendored files (portB)

Source: `MR2006561/MarcoMassanedaOrtega/`. All files became modules with
`@[expose] public noncomputable section`; `import OrtegaCerdaMultipliers` and `Bridge` were removed,
and `OC.*` was replaced by `AnalysisToolkit` (or Tau Ceti / Mathlib) lemmas. Module docstrings were
rewritten; names and namespaces of what stays are unchanged.

## `Appendix/Tools.lean` (from `Appendix/Tools.lean`)

Imports only the toolkit and Mathlib (not `Regularization`, `Local`). Nothing dropped.
`OC.lap` is `ddbar` (both `¼Δ`); the names `lap_*` are kept.

| source | replacement |
|---|---|
| `OC.lap`, `OC.lap_add`, `_const_mul`, `_congr`, `_comp_sub` | `ddbar`, `ddbar_*` |
| `OC.lap_comp_normSq`, `OC.lap_log_normSq` | `ddbar_comp_norm_sq`, `ddbar_log_norm_sq` |
| `OC.dbar`, `OC.cplx`, `OC.dbar_mul`, `_comp_sub`, `_eq_zero_of_differentiableAt` | same names |
| `OC.dbar_cplx_comp_normSq` | `dbar_cplx_comp_norm_sq` |

## `Regularization/Kernel.lean` (from `Regularization/Kernel.lean`)

Statements are now about `mollifierKernel` (same kernel as `OC.bumpKernel`, same normalisation).

| source | replacement |
|---|---|
| `OC.bumpKernel`, `contDiff_`, `hasCompactSupport_`, `_eq_zero` | `mollifierKernel` and the same |
| `OC.kernel_scale` | `mollifierKernel_scale` |

## `Regularization.lean` (from `Regularization.lean`)

Dropped: `smoothed_rhoBall_sandwich`, `remark5`, `theorem14`, `exists_isRegularWeight_comparable`,
`exists_regularWeight_transfer`. In `theorem14_regular` the function `ε` and the sandwich of discs
`μ(D^{s-ε(s)}) ≤ …` were removed. `IsComparableWeight` is in `Defs` (nothing was needed from
`Transfer`). Added private: `hasCompactSupport_laplacian`, `laplacian_eq_zero_of_notMem_tsupport`,
`lintegral_ofReal_mollifierKernel_le_one` (private in the toolkit; from
`OrtegaCerdaMultipliers/Potential/Local.lean` of MR1949832),
`exists_setLIntegral_one_add_log_le` (replaces `OC.logSmall_plane`; new proof from
`measure_rhoBall_bounds` and `lemma5a`).

| source | replacement |
|---|---|
| `OC.smoothedDensity`, `OC.localPot`, `OC.bumpPot` | `smoothedDensity`, `localPotential`, `mollifierPotential` |
| `OC.IsLocalPotData` (fields `bdd`, `carried`, `locFin`, `logSmall`) | `IsLocalPotentialData` (`exists_le`, `measure_compl`, `measure_nbhd_lt_top`, `exists_setLIntegral_log_le`) |
| `OC.bumpKernel_le`, `OC.le_bumpKernel` | `mollifierKernel_le_indicator`, `indicator_le_mollifierKernel` |
| `OC.exists_bumpPot_le` | `exists_mollifierPotential_le_log` |
| `OC.integral_logPotential_mul_laplacian` | `integral_integral_log_norm_sub_mul_laplacian` |
| `OC.harmonicOnNhd_of_weakHarmonic` | `harmonicOnNhd_of_integral_laplacian_smul_eq_zero` |
| `OC.locallyIntegrable_log_norm_sub` | `TauCeti.locallyIntegrable_log_norm_sub` |
| `OC.continuous_laplacian` | `ContDiff.continuous_laplacian` |
| `integrable_mul` of weights | continuity and compact support |

## `Appendix/Basic.lean`, `Appendix/Main.lean` (from the same files)

Nothing dropped.

| source | replacement |
|---|---|
| `OC.lap*` | `ddbar*` |
| `OC.dbar_congr`, `OC.continuousOn_dbar` | `dbar_congr`, `continuous_dbar` |
| `OC.integral_mul_laplacian_of_contDiffOn` | `integral_mul_laplacian_eq_integral_laplacian_mul` |
| `OC.hormander` | `exists_isWeakDbarSol_setLIntegral_le` |
| `OC.isWeakDbarSol_of_contDiffOn`, `IsWeakDbarSol.sub`, `.congr` | the same in the toolkit |
| `OC.IsWeakDbarSol.exists_holomorphic` | `IsWeakDbarSol.exists_differentiableOn_ae_eq` |
| `OC.removable_of_lintegral_div_normSq` | `differentiableOn_update_zero_of_setLIntegral_norm_sq_div_lt_top` |

## `Appendix.lean` (from `Appendix.lean`)

Dropped: `appendix_reduction`, `theorem18_appendix`. **Changed statements**: `appendix_claim` and
`appendix_peak` are uniform in the doubling constant (`∀ Cd …, ∃ C, ∀ φ μ …`); in `appendix_peak`
and `appendix_claim` the exponent comes after `Cd`. `norm_mul_exp_le_of_sphere` is in
`LocalPotential.lean`.

## `Examples.lean` (from `Examples.lean`, `Examples/{CalculusCutoff,CalculusLaplacian,Measure}.lean`)

Only the closure of `example_rpow`: all of `CalculusCutoff`; `norm_rpow_eq_comp_normSq`,
`contDiffAt_norm_rpow`, `laplacian_norm_rpow`, `locallyIntegrable_of_withDensity_ball_lt_top` of
`CalculusLaplacian`; `Measure` up to `isDoublingMeasure_of_rpow_bounds`;
`isSubharmonicWeight_of_contDiffOn_compl`, `isDoublingMeasure_of_rpow_comparable`, `rpowDensity`,
`example_rpow` of `Examples`. Added: `isDoublingWeight_rpow`. Dropped: the other examples.

| source | replacement |
|---|---|
| `OC.integral_mul_laplacian_of_contDiffOn` | `integral_mul_laplacian_eq_integral_laplacian_mul` |
| `OC.lintegral_ball_comp_norm_sub` | `setLIntegral_ball_comp_norm_sub` |
| `OC.laplacian_eq_four_mul_lap`, `OC.lap_comp_normSq` | `laplacian_eq_four_mul_ddbar`, `ddbar_comp_norm_sq` |
| `OC.volume_ball_complex` | `volume_ball_eq_ofReal` (`Integrals.lean`) |
| `OC.hasCompactSupport_laplacian`, `OC.laplacian_eq_zero_of_notMem_tsupport` | private lemmas via `ddbar` |
| `OC.continuous_laplacian` | `ContDiff.continuous_laplacian` |
