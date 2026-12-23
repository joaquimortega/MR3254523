# rv1: statements of `Defs.lean` and `Main.lean` (independent referee)

**Verdict.** No blocker. All 19 theorems are, in my judgement, true as written in Lean and at least as strong as the printed theorems, with one exception of
strength (`hasFastDecay_rpow`, finding 2, forced by the weaker Definition 2.14). One major finding, of coverage: Proposition 2.12 is stated nowhere, although
the README assigns it to M03. The statements can be frozen after findings 1 and 2; the others are optional.

"True" means: I checked the statement mathematically, by a sketch of proof and by a search for counterexamples; nothing in `Main.lean` is proved.

**What was checked.** PDF pages 740-747, 750-755, 776 and 779 read as images; the other pages of 739-755 and of the appendix, and §§3-7 where needed, in the TeX
(`reviews/tex_vs_pdf.md` reports no mathematical difference). Lean files (all run with `scripts/lbuild --file`):
- `scratch/rv1_pp.lean`, output `scratch/rv1_pp.out`: the 19 theorems and all definitions with `pp.parens`. **No parsing error**: every `∫ … ∂P - …`, `∫ … ∂μ`, `Δ ψ z ^ 2`,
  `-phiDist μ z w ^ ε`, `-‖z‖ ^ 2`, `C⁻¹ / ρ ^ 2` and all casts of `L`, `n`, `⊤` are read as intended. The integrals for `volume`, which have no `∂`, are always the last factor.
- `scratch/rv1_a.lean`: junk values (below), proved. `scratch/rv1_b.lean`: the statements proposed below elaborate (with `sorry`). `scratch/rv1_c.lean`: hypothesis of Appendix A satisfiable, proved without `sorry`.
- `scratch/rv1_fast.py`: numerical test for finding 2.

## Definitions
| Declaration | Verdict |
|---|---|
| `massRadius`, `IsSubharmonicWeight`, `IsDoublingWith`, `IsDoublingWeight`, `sigmaMeasure`, `rhoBall` | Correct. A nonzero doubling measure on `ℂ` has infinite mass and does not charge points or circles, so `0 < ρ < ∞` and `μ(D(z,ρ(z))) = 1` exactly; the `sInf` has no junk. `Cd < 1` or `Cd = 0` only makes hypotheses contradictory. Continuity of `φ` loses nothing. |
| `phiDist`, `curveLength`, `IsPiecewiseC1` | Correct: the set of lengths is nonempty and bounded below by 0; the values of `deriv γ` at 0, 1 and the breakpoints do not matter. |
| `scaled` | Correct for `L > 0`; `0` for `L ≤ 0`, never used there. |
| `IsLocallyFlat` | Faithful to Definition 2.2. `μ(D(z,r)) = 1` forces `r > 0`; `.real` is harmless (`μ(D') ≤ 1`). |
| `MemFockSpace`, `fockInner`, `fockNormSq` | Correct, for the norm of p. 741. See finding 6 (the set on p. 740 is defined with `dμ`). |
| `IsFockBasis` | Correct: `F²_φ` is complete, so "only 0 is orthogonal" is an orthonormal basis. Index `ℕ` is right, the space is infinite dimensional and separable. |
| `IsFockKernel`, `normalizedKernel` | Correct (`√‖K ζ ζ‖` is the cast of a real root, `K(ζ,ζ) > 0`). |
| `IsSamplingWith` | Faithful to (2.9). The `[0,∞]` sums avoid the junk value of `tsum`. Repetitions allowed (more general). Monotone in `C` (proved in `rv1_a`), so "constant `Cs`" means "at most `Cs`". |
| `IsFockFrame`, `IsFockSystem` | Correct. `Cs ≤ 0`: no frames (proved), the bases remain, and all theorems stay true. |
| `covKernel` | Correct, absolutely convergent for both systems. |
| `HasFastDecay` | Weaker than Definition 2.14, finding 2. Uses `D^R` for `ρ` and the measure for `ρ_L`, as printed. |
| `stdComplexGaussian`, `IsGaussianSeq` | Correct. `HasLaw` makes `P` a probability measure, so no hypothesis is missing. |
| `gaf` | Correct: `limUnder` has junk values only on a null set. `tsum` would be wrong for a general basis. |
| `zeroMeasure`, `linStat` | Correct for entire `f ≠ 0` (locally finite, so `∫ ψ dn` is a finite sum). `f = 0` gives measure 0 (proved): a null event. |

## Theorems
| Theorem | True | Faithful | Remarks |
|---|---|---|---|
| `proposition2_9` | yes | yes | Constants depend only on `Cd`, chosen before `φ, μ, K`. In (d) the printed `C` must be a small constant; `C⁻¹` is right. Coefficient 1 in the exponent is reached by decreasing `ε`. |
| `existsUnique_isFockKernel`, `exists_isFockBasis` | yes | yes | Needed for nonvacuity; keep. |
| `exists_isSamplingWith` | yes | yes | Remark 1, p. 754. `Lμ` has the same `Cd`, so uniformity in `L` is included. |
| `proposition2_13` | yes | stronger | Also bases, any sequence with repetitions, and summability. |
| `ae_gaf_entire` | yes | yes | Simplicity holds for both systems, since `K(z,z) > 0` and `‖θ(z,w)‖ < 1` for `z ≠ w`. |
| `theorem1_2a` | yes | stronger | All `L > 0`; 1.2(a) and 1.5(a). The dependence on `Cs` is necessary (below). |
| `theorem1_2b` | yes | stronger | Any coupling. The second moments are `O(L⁻²)`. |
| `theorem1_3_upper` | yes | yes | All `L > 0`, with `MemLp 2`, so `variance` is not a junk value. |
| `theorem1_3_lower` | yes | yes | A threshold depending on `ψ` is necessary: for fixed `ψ` and `L → 0`, `∫Δψ = 0` makes `L² Var → 0` while `∫(Δψ)²ρ_L² → ∞`. `ψ = 0` gives `0 ≤ 0`. `L₀` does not depend on `u, Ω`. |
| `theorem1_5b` | yes | stronger | Bases too. `∫ψ dμ ≠ 0` justified (below). |
| `corollary1_6a`, `corollary1_6b` | yes | corrected | `μ(∂U) = 0` necessary (below). (a) is uniform in the system, so it gives the limit; `U = ∅` is fine there. `U ≠ ∅` is necessary in (b). |
| `theorem1_7` | yes | stronger | Any filter, bases too. `ψ ≠ 0` is assumed in the paper (p. 742). `0 < L i` for all `i` is needed because `TendstoInDistribution` asks measurability for all `i`. |
| `theorem1_8` | yes | stronger | `U` unbounded allowed, frames too. `U ≠ ∅` necessary. |
| `theorem1_9a` | yes | stronger | `τ` depends only on `Cd`, not on `Cs`; right, since only the decay of the reproducing kernel enters. `U` arbitrary bounded (put it in a disc; the outer measure is monotone). |
| `theorem1_9b` | yes | stronger | Weaker hypothesis than printed. `D^r(0) ⊇ U` for one `r` is enough, so a dependence of `R`, `L₀` on `z₀` is harmless. |
| `hasFastDecay_rpow` | yes | weaker than the literal text | Finding 2. |
| `isFockBasis_rpow` | yes | stronger | `c_n` does not depend on `L`: `μ(λE) = λ^α μ(E)` gives `ρ_L(z) = L^{-1/α}ρ(L^{1/α}z)` exactly. Consistent for `α = 2`: `‖zⁿ‖² = 2π²n!`, as on p. 743. |

Universe levels: constants are chosen before `Ω : Type v`, separately for each `v`. This is harmless, the statements depend only on laws. No change needed.

## The claimed deviations
1. **`μ(∂U) = 0` in Corollary 1.6: confirmed, both parts are false without it.** Let `ν` be a singular doubling measure on `ℝ` (Beurling-Ahlfors), `F'' = ν` with `F` convex, `φ(z) = F(Re z)`, `μ = ν × dy`:
   `φ` is continuous and subharmonic, `μ` is doubling. Take a compact `K₀ ⊂ ℝ` with `|K₀| = 0 < ν(K₀)`, `K = K₀ × [0,1]`, an open disc `D ⊃ K`, `U = D ∖ K`, open and bounded.
   By Edelman-Kostlan `E n_L = (4π)⁻¹ Δ log K_L(z,z) dm`, absolutely continuous, so `n_L(K) = 0` a.s. and `n_L(U) = n_L(D)` a.s. for every `L`. The corrected corollary for `D` gives
   `E n_L(U)/L → μ(D)/2π > μ(U)/2π`, against (a), and `n_L(U)/L ÷ (μ(U)/2π) → μ(D)/μ(U) > 1` in probability, so the probability in (b) tends to 1 for `δ < μ(K)/μ(U)`. (Here `∂U ⊇ K`.)
2. **`∫ψ dμ ≠ 0`: justified.** With value 0 the quotient is meaningless on paper; in Lean the random variable is constantly 1 (proved), so the statement is false for `δ < 1`. See finding 4.
3. **`R` depending on `z₀`: justified** for 1.9(b), and it is what Appendix A proves (`R` is chosen large compared with `|z₀|`). See finding 2.
4. **`Cs`: justified and necessary.** Proposition 2.13 says so itself; the paper hides it in 1.5(a). If the sampling constants are not uniform in `L`, repeating one point `e^{L²}` times makes `log K_L(z,z) - 2Lφ` of order `L²` near it, and the bound `O(1/L)` fails.
5. **Bases and frames together: justified.** Both have the same estimates (2.9, 2.13) and only these are used. `theorem1_9a/b` are rightly for frames only.

## Findings
1. **Proposition 2.12, major (coverage).** `blueprint/README.md` says that M03 covers it, but no Lean file and no `Mxx` document states it. It is a numbered result with a proof in the paper. Not needed by any other proof.
   Fix: add to `Frames.lean` (and to `Main.lean` and `comparator/config.json`) the statement `proposition2_12` of `scratch/rv1_b.lean`: with `k n = normalizedKernel K (p n)` there are `kt n ∈ F²_φ` with
   `S(kt m) = k m` (this fixes the canonical dual frame), `f = ∑ ⟨f, kt n⟩ k n`, `K(·,w) ∈ F²_φ` and `∑ ⟨f, kt n⟩ conj ⟨K(·,w), kt n⟩ = f(w)`. Otherwise delete "Prop. 2.12" from the README and say why it is omitted.
2. **`hasFastDecay_rpow`, minor (documentation of a weaker claim).** The paper asserts one `R` for all `z₀`; the Lean theorem gives `R(z₀)`, `L₀(z₀)`. The docstring does not say so, and that of `HasFastDecay` mentions only `R`.
   I think that the uniform claim is true: for `α = 4`, `-log(|K(z,w)|² e^{-2φ(z)-2φ(w)}) / (|z-w|/ρ(z))²` stays above `0.0176` in my test (`|z| = 1, 1.5, 2, 2.5, 3`, `L = 1`, distance at least `6ρ`, grid in `w`, points with `2|zw|² > 430` skipped because the series is cut at 520 terms); this is evidence, not a proof. The proof in the paper does not give it, since only `c_n² ≃ Γ` is used.
   Fix: add to the docstring of the theorem "Here `R` and `L₀` depend on `z₀`, as in the proof in the paper; the uniformity in `z₀` asserted there is not proved", and "`R` and `L₀`" in that of `HasFastDecay`. Add to the notebook of errata.
3. **`hasFastDecay_rpow`, `isFockBasis_rpow`, minor (nonvacuity).** The hypothesis `IsDoublingWeight (‖z‖^α/2) μ` is satisfiable, but no statement of `Main` shows it. Fix: add the theorem of `scratch/rv1_c.lean` (proved, three lines, from the vendored
   `isDoublingWeight_rpow` and `const_mul`): `IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) (ENNReal.ofReal (1/2) • densityMeasure fun z ↦ α ^ 2 * ‖z‖ ^ (α - 2))`.
4. **`theorem1_5b`, minor.** The additive form `measure_abs_integral_zeroMeasure_sub_gt_le` (`LargeDeviations.lean`) needs no condition on `∫ψ dμ` and implies the printed one. Fix: optionally state it in `Main` for `IsFockSystem`, as the version that also covers `∫ψ dμ = 0`.
5. **Remarks with mathematical content that no statement covers, minor; I recommend adding (a)-(c).** (a)-(c) elaborate in `scratch/rv1_b.lean`.
   (a) p. 742: the covariance of the random function is the reproducing kernel, and the law does not depend on the basis. `IsFockBasis.covKernel_eq` and `hasLaw_gaf` exist in the modules; put `IsFockKernel φ μ (covKernel e)` and `E[f(z) conj f(w)] = covKernel u z w` in `Main`: they certify that `gaf` is the object of the paper.
   (b) Remark after 1.3: for locally flat `μ` and `ψ ≠ 0`, `Var ≃ L⁻³` for `L` large (`variance_of_isLocallyFlat`); it follows from 1.3 and (2.8).
   (c) Remark after 1.6: `n_L(U)/L → μ(U)/2π` a.s. along the integers, with `μ(∂U) = 0` (`ae_tendsto_zeroMeasure`); it follows from the additive estimate and Borel-Cantelli.
   (d) p. 743, optional: for `|z|²/2` the basis is exactly `(√L z)ⁿ/(π√2 √n!)`. Correct with this norm; a good test of the definitions.
   (e) The corrected Theorem 4.1 is a numbered theorem but is only in `CLT.lean`, outside the comparator list. Either add it or say in the header of `Main.lean` that the printed version is false.
   Rightly omitted: Theorem 2.11 and the asymptotics of Nishry on pp. 745-746 (quoted, not proved, not used), and Remark 2 after 2.14.
6. **`MemFockSpace`, minor (docstring).** On p. 740 the space is defined by `∫|f|²e^{-2φ}dμ < ∞`; Lean uses the norm of p. 741, as the rest of the paper does. That both give the same set is only sketched in the paper and is not formalized here. Fix: say this in the docstring.
7. **Header of `Main.lean`, minor.** Say there that Theorem 1.5(a) is included in `theorem1_2a`, and that the constant of the paper, "depending only on the doubling constant", needs sampling constants uniform in `L`.

## For the notebook of errata
Corollary 1.6 (item 1 above; U nonempty in 1.6(b), 1.8 and the upper bound of 1.9(a)); 1.5(b) needs `∫ψ dμ ≠ 0`; 1.3 needs `L` large for the lower bound; uniformity in `z₀` in Definition 2.14 and Appendix A; 2.9(d), 2.13(d) `C` should be `c`; p. 776, the last display has a spurious exponent `1/2` on `Γ`.
