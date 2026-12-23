# rv2: Kernel, System, Frames, PowerWeights (M01, M02, M03, M10)

**Result.** No blocker. Every statement is judged true as written. Three majors, all in written proofs (F1, F2, F12); no major in a statement.
State reviewed: working copy of 23 December, 16:47, with the declarations `exists_canonicalDual` and `posSemidef_covKernel` that were added while I was working.
Parsing: all statements of the six files printed with `pp.parens` (`scratch/rv2_pp.lean`); no integral or sum swallows a following term.
"checked" = there is a complete proof in Lean, without `sorry`, axioms only `propext, Classical.choice, Quot.sound`. "by hand" = I only checked the mathematics.

## Complete Lean proofs that can be reused
They use `import all WeightedFock.Psi` etc. to reach `private` lemmas of the vendored files. This works inside the package, so nothing has to be copied from there.

| Scratch file | Module declarations proved |
|---|---|
| `scratch/rv2_reg.lean` | `isRegularization_fockWeight` (`reg`, with `fockWeight` unfolded) |
| `scratch/rv2_decay.lean` | `norm_bergmanKernel_le_of_isRegularization` (`final`) |
| `scratch/rv2_l2.lean` | `IsGAFSystem.summable` (`summ`), `continuous_covKernel` (`K_cont`), `differentiable_covKernel` (`K_hol`), `posSemidef_corr`, `posSemidef_covKernel`, `norm_sq_le_mul_one_sub_corr`, `exists_mul_one_sub_corr`, `laplacian_log_covKernel` |
| `scratch/rv2_basic.lean` | `massRadius_pos` (`rho_pos`), `continuous_fockWeight`, `memFockSpace_iff`, `fockInner_eq_integral`, `fockNormSq_eq_integral`, `fockNormSq_nonneg`, `fockInner_self`, `memFockSpace_of_decay`, `isFockKernel_iff`, `existsUnique_isFockKernel'`, `IsFockKernel.conj_symm`, `IsFockKernel.self_eq`, `conj_covKernel`, `corr_self` (the last two without `hu`) |

`rv2_l2.lean` also has the general lemmas `U_diff` (`z ↦ (uₙ(z))ₙ` is holomorphic with values in `ℓ²`), `K_smooth` (`K(z,z)` is smooth) and `laplacian_log_norm_sq`
(`Δ log‖A‖² = 4(‖A‖²‖A'‖² - |⟪A,A'⟫|²)/‖A‖⁴` for `A` holomorphic with values in a Hilbert space).

## Verdict per declaration
### Kernel/Basic
| Declaration | Statement | Written proof |
|---|---|---|
| `IsDoublingWeight.scaled`, `IsDoublingWith.scaled` | true, proved in the file | - |
| `exists_isDoublingMeasure` | true, duplicate (F4) | - |
| `massRadius_pos`, `continuous_fockWeight` | true, checked | ok |
| `memFockSpace_iff`, `fockInner_eq_integral`, `fockNormSq_eq_integral` | true, checked, also for non-measurable `f`, `g` | ok |
| `fockNormSq_nonneg`, `fockInner_self` | true, checked | ok |
| `MemFockSpace.add`, `.const_mul`, `.sum` | true, by hand (`s = ∅` ok) | ok |
| `memFockSpace_of_decay` | true, checked (`B < 0` is vacuous) | ok, simpler with F6 |
| `norm_sq_le_fockNormSq` | true, by hand | ok (`lemma19a_pow` with `p = 2` is more direct) |
| `isFockKernel_iff` | true, checked; the conjugations are right | ok |
| `existsUnique_isFockKernel'` | true, checked | ok |
| `IsFockKernel.conj_symm`, `.self_eq` | true, checked | ok; `hφ` superfluous (F5) |
| `exists_isFockBasis'` | true, by hand | ok, wrong ambient space (F7) |

### Kernel/Regularization, Kernel/Decay
| Declaration | Statement | Written proof |
|---|---|---|
| `isRegularization_fockWeight` | true, checked | correct; the choice of `M` is not circular (F8 for a pointer) |
| `norm_bergmanKernel_le_of_isRegularization` | true, checked | the claim is right: see below |
| `norm_fockKernel_le` | true, by hand from the two above | ok |

Uses of `IsDoublingWeight φ μ` in the proof of the decay theorem, all of them replaceable:
1. `hφ.isDoublingMeasure`, `hφ.continuous`: hypotheses here. `berndtsson`, `exists_orthogonal_solution`, `lintegral_norm_sq_solution_le` only need `Continuous χ` and `IsRegularization`.
2. `proposition2_9`: replaced by the hypothesis on `Φ`.
3. `lemma3_3`: uses it only through `isDoublingMeasure`.
4. `lemma2_8a` at `ζ`: apply it to `(Φ, ΔΦ dm)` with radius `r/A`; `|χ - Φ| ≤ A` costs `e^{4A}A²`.
5. `proposition2_11`: only the *upper* bound of `K(z,z)`, from item 4 at `ζ = z`. The lower bound (peak functions, not available for `χ`) is not needed; if `K(z,z) = 0` it is trivial.

`A` is an arbitrary real number: if `A < 1` the hypothesis is contradictory (`IsRegularization.one_le`); start with `by_cases hA : 1 ≤ A`.

### System
| Declaration | Statement | Written proof |
|---|---|---|
| `IsFockExpansion`, `IsGAFSystem`, `corr`, `HasKernelEstimates` | fine | - |
| `HasKernelEstimates.isGAFSystem` | true, by hand | ok |
| `IsGAFSystem.summable`, `.continuous_covKernel` | true, checked | ok |
| `summable_mul_conj`, `covKernel_self`, `norm_corr_le_one` | true, by hand (`K(z,z) = 0` gives `corr = 0`) | ok |
| `conj_covKernel` | true, checked | ok |
| `corr_self` | true, checked; `hu` unused (F5) | ok |
| `posSemidef_corr` | true, checked, for any index type | ok |
| `posSemidef_covKernel` (new) | true, checked | none, same Gram matrix argument |
| `differentiable_covKernel` | true, checked; not used by any other blueprint | ok |
| `norm_sq_le_mul_one_sub_corr`, `exists_mul_one_sub_corr` | true, checked, with `K(z,z) = 0` or `K(w,w) = 0` | ok |
| `laplacian_log_covKernel` | true, checked: factor 4 right, maximum attained | incomplete (F2) |
| `IsFockExpansion.memFockSpace_tsum` | true, by hand | ok |
| `covKernel_self_bounds` | true, by hand; `B < 1` is vacuous | ok |
| `laplacian_log_covKernel_bounds` | true, by hand | ok |
| `one_sub_corr_bounds` | true, by hand, with `z = w` | ok; `|f(z)| = |g(z)|` holds because `lemma13_holomorphic` gives `H z = 0` |
| `le_norm_covKernel` | true, by hand | ok |

### Frames
| Declaration | Statement | Written proof |
|---|---|---|
| `HasBoundedCount` | fine | - |
| `tsum_exp_phiDist_le`, `tsum_exp_phiDist_tail_le` | true, by hand (any `ι`; `0^0 = 1` if `k = 0`) | ok, `s = 1/2` works |
| `encard_mem_ball_le` | true, by hand (`N = 0` ok) | ok |
| `exists_separated_covering` | true, by hand; `C` does not depend on `δ` | ok: `D^{δ/4}(p) ⊂ D^{3/2}(ζ)`, `N = ⌊36A²/δ²⌋` |
| `IsFockBasis.isFockExpansion`, `.covKernel_eq` | true, by hand | ok |
| `IsSamplingWith.hasBoundedCount` | true, by hand | small gap (F9) |
| `IsFockFrame.isFockExpansion` | true, by hand | argument right, named lemma not applicable (F3) |
| `exists_canonicalDual` (new) | true, by hand | missing (F12) |
| `norm_normalizedKernel_le`, `IsFockSystem.isFockExpansion` | true, by hand | ok (monotonicity in `B` compiled in `scratch/rv2_stmt.lean`) |
| `norm_covKernel_le`, `IsFockSystem.hasKernelEstimates` | true, by hand | ok |
| `exists_isSamplingWith'` | true, by hand | wrong step (F1); order `η`, then `δ` right |

### PowerWeights
All seven statements are true, by hand, and the written proofs are complete. `hasFastDecay_rpow'`: the two ranges of `n` give `e^{-0.32X+2x}` and `e^{-X/4+2ex}`, `2e < 6`, so the choice of `R'` works;
`R` depends on `z₀`, as the definition allows; one also needs `L₀ ≥ 1`, so that `X = LR'^α ≥ 1`. `c_n` does not depend on `L`.

## Findings
**F1. major (written proof), `exists_isSamplingWith'`, M03.** The proof uses `∑ₙ 1_{D^1(pₙ)} ≤ N_δ`. `HasBoundedCount` counts the `pₙ` in `D^1(w)`; here one counts the `n` with `w ∈ D^1(pₙ)`, and then `ρ(pₙ)` may be larger than `ρ(w)`, so `pₙ ∈ D^1(w)` can fail.
Fix: use `oscillation_small` and `lemma19a` with `r = 1/2`. If `|w - p| < ρ(p)/2` then `ρ(w) ≥ ρ(p)/2 > |w - p|`, so `p ∈ D^1(w)` and `∑ₙ 1_{D^{1/2}(pₙ)} ≤ N_δ`. Replace `D^1(pₙ)` by `D^{1/2}(pₙ)` in both inequalities. The rest is unchanged; take `δ = min(δ(η), 1)`.

**F2. major (written proof), `laplacian_log_covKernel`, M02.** The proof needs that `K(ζ,ζ)` is smooth. It is derived from "`∑|D^k uₙ|²` bounded on compact sets" and `contDiff_tsum`. That lemma needs summable majorants `vₖ(n)`, valid on the whole plane; bounded sums do not give them.
Fix: `z ↦ (uₙ(z))ₙ ∈ ℓ²` is the locally uniform limit of its partial sums (equicontinuous by Cauchy's estimate, pointwise convergent), hence holomorphic, and `K(ζ,ζ) = ‖U ζ‖²` is smooth.
The Laplacian then follows from `laplacian_log_norm_sq`; the splitting `F₁, F₂, T` is not needed. Complete proof in `scratch/rv2_l2.lean`. The same map gives `continuous_covKernel` and `differentiable_covKernel` in two lines.

**F3. minor, `IsFockFrame.isFockExpansion`, M03.** `IsCoercive.continuousLinearEquivOfBilin` is only for *real* Hilbert spaces. Fix: `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map` (`Mathlib/Analysis/InnerProductSpace/Positive.lean`), for `RCLike 𝕜`, with `c = B₀⁻¹`.

**F4. minor, `exists_isDoublingMeasure`.** It is `MMO.IsDoublingWeight.exists_isDoublingMeasure`. `Main.lean` now uses it five times. Fix: write `hφ.exists_isDoublingMeasure` there and delete it, or keep it with this one-line proof; correct the item in M01.

**F5. minor, superfluous hypotheses.** `corr_self`: `hu` is not used (`covKernel_self` has no hypothesis), the linter will complain. `IsFockKernel.self_eq`: `hφ` is not used, the reproducing property for `f = K(·,w)` and `fockInner_self` suffice.
`IsFockKernel.conj_symm`: `hφ` can be removed too (`K(w,z) = ⟨K_z,K_w⟩`), though the proof through `isFockKernel_iff` uses it. Fix: remove `hu` from `corr_self` and `hφ` from `self_eq` (and preferably from `conj_symm`) before the freeze.

**F6. minor, `memFockSpace_of_decay`, M01.** `MMO.lemma5b_sigma` is exactly the integral needed: `M = m₀/2`. `corollary3`, the scaling and the constant `γ` can go.

**F7. minor, `exists_isFockBasis'`, M01.** The Hilbert space of the library is `TauCeti.weightedBergmanSpace ℂ ⊤ (fockMeasure χ)`, a subspace of `L²(e^{-2χ}dm)`, not of `L²(dm)`. Fix: say so, and name `memFock_two_iff`, `inner_toLp_fockMeasure`, `isBergmanMeasure_fockMeasure`, `MemFock.toLp_mem_weightedBergmanSpace`.

**F8. minor, `isRegularization_fockWeight`, M01, step 4.** The model for "`Φ` is a doubling weight for `ΔΦ dm`" is `exists_isDoublingWeight_of_laplacian_mem` in `WeightedFock/Psi.lean`, not `Regularization.lean`.
With `M = 4A₁C₂` one has `¾MΔΦ₁ ≤ ΔΦ ≤ (5/4)MΔΦ₁`, so that lemma applies directly to `(5/4)MΦ₁`; `measure_unique` identifies the measure. For step 3, `norm_iteratedFDeriv_comp_le'` for `log ∘ (s/s(z))` and `MMO.Calc.abs_laplacian_le` are enough.

**F9. minor, `IsSamplingWith.hasBoundedCount`, M03.** The centres of the discs `D^r(ζᵢ)` that meet `D^1(ζ)` need not be in `D^1(ζ)`, so the count of `exists_separated_covering` does not bound their number.
Fix: with `r ≤ 1/2` they satisfy `|ζᵢ - ζ| < 3ρ(ζ)`; use `encard_mem_ball_le` with `R = 3ρ(ζ)` and `measure_rhoBall_bounds`.

**F10. solved.** Proposition 2.12 was announced in the README and stated nowhere; it is now `exists_canonicalDual` and `Main.proposition2_12`.

**F11. minor, `PowerWeights.lean`.** `universe v` and `open ProbabilityTheory` are not used. Fix: delete.

**F12. major (written proof), `exists_canonicalDual`.** M03 has no proof of this new declaration. It is true; proposed text, with `kₙ = k_{pₙ}`, `T : F² → ℓ²`, `Tf = (⟨f,kₙ⟩)ₙ`, `T*c = ∑cₙkₙ`, `S = T*T` invertible and self-adjoint (as in `IsFockFrame.isFockExpansion`):
* Put `kt n = S⁻¹kₙ`. For `c ∈ ℓ²` the sum `∑cₙkₙ` converges unconditionally in `F²`, hence pointwise (`norm_sq_le_fockNormSq`), to `T*c`.
* `∑ₙ⟨kt m,kₙ⟩kₙ = S(kt m) = k_m`. Also `⟨f,kt n⟩ = ⟨S⁻¹f,kₙ⟩`, that is `(⟨f,kt n⟩)ₙ = TS⁻¹f`, so `∑ₙ⟨f,kt n⟩kₙ = S S⁻¹f = f`.
* Let `c = (conj kₙ(w))ₙ`; it is in `ℓ²` (`covKernel_self_bounds`). Then `K_w := covKernel k (·,w) = T*c ∈ F²`, and `(⟨K_w,kt n⟩)ₙ = TS⁻¹T*c`. The operator `TS⁻¹T*` is self-adjoint and `TS⁻¹T*(TS⁻¹f) = TS⁻¹f`.
  Hence `∑ₙ⟨f,kt n⟩ conj⟨K_w,kt n⟩ = ⟨TS⁻¹f, TS⁻¹T*c⟩ = ⟨TS⁻¹f, c⟩ = ∑ₙ⟨f,kt n⟩kₙ(w) = f(w)`. The series converges absolutely, as a product of two `ℓ²` sequences, which gives `HasSum`.
It is best to define `T`, `S` once, as private definitions, and to use them for `IsFockFrame.isFockExpansion` too.

## Possible simplifications
* `differentiable_covKernel` can be dropped, or kept as a two-line corollary of `U_diff`.
* `laplacian_log_covKernel` is only used for part (c) of Propositions 2.9 and 2.13. The formula of `laplacian_log_norm_sq` with `extremal_le`, `extremal_exists` would do instead of the `IsGreatest` statement; as it is proved, keep it.
* Put `U`, `U_diff`, `K_eq`, `K_smooth` in `System.lean` as public lemmas.

## For NOTEBOOK.md
* p. 749, (2.3): the variables are mixed, `∑ |z-λ|^k / exp d(z,λ)^ε ≤ C ρ(ζ)^k` should have `ζ` for `z` on the left.
* p. 751, remark after Proposition 2.9: "minor modifications to the proof in [10]". The weight is `φ + log ρ`, which need not be subharmonic; one needs a regularization of it (`isRegularization_fockWeight`).
* p. 754, Remark 1 and Proposition 2.13 (d) use (2.5), false for weights that are not smooth (`|z|^b`, `0 < b < 1`). `oscillation_small` and `one_sub_corr_bounds` replace it.
