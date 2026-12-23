# rv5: final review of the statements, the notebook, the corrected paper and the README

**General verdict.** The Lean statements are right. I found no false, vacuous or accidentally weakened statement in `Main.lean`, and no wrong claim of error in `NOTEBOOK.md`.
The corrected paper needs a few changes: one step of the proof of Theorem 1.7 no longer follows from the text (finding 1), and there are three small errors inside the new text (findings 2–4).
The README is not finished (finding 5).

**How it was checked.** I read the printed PDF (text, and some pages as images), the statements and definitions named in the task, the TeX of the red version and its PDF pages 16, 17 and 33. I did not check the Lean proofs and I did not run Lean.
Two small numerical tests of my own support B1 and A3 (below).

## Verdict for each theorem

| Theorem | Verdict |
|---|---|
| 1.2 (a), 1.5 (a): `theorem1_2a` | Right. All `L > 0`. The constant depends on the doubling and sampling constants. Integrability is stated. |
| 1.2 (b): `theorem1_2b` | Right, stronger: any relation between the different `L`, and frames too. |
| 1.3: `theorem1_3_upper`, `theorem1_3_lower` | Right. The upper bound contains `MemLp 2`, so the variance is not a junk value. The threshold for `L` is needed (A9) and is said in the README. |
| Remark after 1.3: `variance_of_isLocallyFlat` | Right for the locally flat part. The first sentence of the remark (polynomial decay for every `μ`) is not stated (finding 6). |
| 1.5 (b): `theorem1_5b` | Right, with `∫ψdμ ≠ 0`; bases too. |
| 1.6: `corollary1_6a`, `corollary1_6b`, `ae_tendsto_zeroMeasure` | Right, with `μ(∂U) = 0`, which is necessary. |
| 1.7: `theorem1_7` | Right, stronger: any filter, bases too. |
| 4.1: `tendstoInDistribution_integral_log` | Right form of the corrected theorem. `ε i` plays the role of `sup ∫|Ξ|dν`; (4.1) and (4.2) corrected give the hypotheses. |
| 1.8: `theorem1_8` | Right, stronger: `U` need not be bounded, frames too. It contains the upper bound of 1.9 (a). |
| 1.9 (a), (b): `theorem1_9a`, `theorem1_9b` | Right. `τ ≥ 2` depends only on the doubling constant. (b) has a weaker hypothesis than the paper. |
| 2.9, 2.12, 2.13, Remark 1 after 2.13 | Right. `exists_isSamplingWith` shows that the hypothesis on frames is not empty, with one constant for all `L`. |
| Appendix A: `isFockBasis_rpow`, `hasFastDecay_rpow` | Right. In the second, `R` and `L₀` depend on `z₀`; this is said in Lean, in the README and in A4. |

Points checked: `Δφ = μ` with the standard Laplacian; the factors `1/2π`; `dm/ρ²` and `dm/ρ_L²`; `ρ` as an infimum (no junk for a nonzero doubling measure); `limUnder` (junk only on a null set, by `ae_gaf_entire`);
zero sets of `f = 0` (a null event); `Measure.real` (finite on bounded sets); division by zero (excluded by `U ≠ ∅` and `∫ψdμ ≠ 0`); the lengths in `phiDist`. The 25 statements of `RandomZerosChallenge.lean` are, as text, the same as those of `Main.lean`.

## Findings, by importance

### Errors

1. **Corrected paper, Section 4, proof of Theorem 1.7, sentence "By a computation almost identical to that in the proof of Theorem 1.3".** This is no longer true.
   Condition (4.1) needs a lower bound for the term `n = 1`, `∬|Ξ_L|²ΘΘdνdν`. The new proof of Theorem 1.3 bounds only the term `|θ_L|^{2n}` with `n` large; it gives nothing for `n = 1`. The theorem is true, and `blueprint/M07_CLT.md` has the right argument; it is missing in the paper.
   *Correction.* Replace the sentence by: "Put `a = Δψ`. We have `∬a(z)a(w)|Ξ_L|² = ∫a(z)²∫|Ξ_L(z,w)|²dm(w)dm(z) - ½∬(a(z)-a(w))²|Ξ_L|²`. By Proposition 2.13 (b), (d) the first term is `≳ ∫a²ρ_L²dm ≃ L⁻¹∫a²ρ²dm`.
   Since `|a(z)-a(w)| ≤ C|z-w|` and one of the two points is in the support of `ψ`, the second term is `≲ ∫_{supp ψ}ρ_L⁴dm ≲ L⁻²` by Lemma 2.7 and (2.8). So for `L` large …". Add this to B2 of the notebook and to `CHANGES.md`.

2. **Corrected paper, Section 3, new proof of the lower bound (red PDF p. 16): "the norms of sup|∇p| and of L² are equivalent for the polynomials p".** This is false: `sup|∇p| = 0` for constants. Only one inequality is true, and only this one is used.
   *Correction.* "since `ρ_L(z) sup_{D(z,ρ_L(z)/4)}|∇p| ≤ C_k (ρ_L(z)⁻²∫_{D(z,ρ_L(z)/2)}|p|²dm)^{1/2}` for the polynomials `p` of degree less than `k`".

3. **Corrected paper, Section 3, same proof: the reference `[10, Appendix]` for the function `P`.** By the headers of the Lean files, the peak functions are in the appendix of Marco–Massaneda–Ortega-Cerdà (pp. 910–912), which is `[9]`; `[10]` is Marzo–Ortega-Cerdà.
   *Correction.* Replace `\cite[Appendix]{MO}` by `\cite[Appendix]{MMO}` (the authors should look at the two papers; I did not have them).

4. **Red version only, proof of Theorem 1.9 (b) (red PDF p. 33).** The whole integrand `|K_L(z,ζ)|²e^{-2φ_L(ζ)}dm(ζ)/ρ_L(ζ)²` is printed inside the subscript of the integral, and it is not red. The clean version is right.
   *Correction.* In the red TeX, write `\int_{\C\setminus D^{C_3r}(z_0)}{\color{red}|\K_L(z,\zeta)|^2…}`; the cause is the unbalanced brace that this change starts from in `make_fixed.py`.

5. **README, section "Checks".** It contains only the placeholder `@@CHECKS@@`. Also, when I read it, `comparator/last_run.log` stopped at "Running Lean default kernel on solution", with no final result.
   *Correction.* Fill the section after the final run, and claim the comparator check only if the log ends with success.

6. **README: results of the introduction that are missing without being said.** The README says "All the main theorems", and this is true; but the line "Theorem 1.3 and the remark after it" claims too much. Not in Lean, and not said in README or NOTEBOOK:
   (a) the first sentence of that remark, that the integral decays polynomially in `L` for every doubling `μ` (`massRadius_scaled_bounds` has the needed estimate);
   (b) the precise asymptotics of the hole probability on pp. 745–746 for `|z|²/2` and `|z|^α/2`, quoted from Nishry; the last one is stated by the authors with "we omit the details";
   (c) the examples `|Re z|^α + |Im z|^β` and polynomials on p. 740; (d) an explicit value of `τ` (Remark 2 after Theorem 1.9). Theorem 2.11 is mentioned only in the notebook (D5).
   *Correction.* Write "the locally flat case of the remark after it", and add a line "Not included: …" with this list.

7. **README: "the central limit theorem of Sodin and Tsirelson" is proved.** Their Theorem 2.2 is more general (the paper itself says so on p. 758). Lean has the case of `log|F|` with `|Ξ|²` in the numerator.
   *Correction.* "the case used here of the central limit theorem of Sodin and Tsirelson".

8. **Corrected paper: errors of the print that remain, and are not in the notebook.** None changes a result.
   - p. 770, proof of Claim 6.4: `log((3/2)r/|ζ₀-z|)` must be `log((3/2)rρ(z₀)/|ζ₀-z|)`. The same error was corrected in Lemma 5.3; here only the index was corrected.
   - p. 765 (proof of Lemma 5.1, `r_j ≲ δ^γ`) and p. 771 (proof of Claim 6.6): the estimate used is Lemma 2.1, not Lemma 2.3.
   - p. 769: `C₀δ^{3/2}` must be `C₀δ^{1/2}`, as in the display above it (up to the constant of Claim 6.4). The conclusion holds because `α < 1/4`.
   - p. 769, proof of Claim 6.4: `log|g_L(ζ_j)| - φ_L(ζ_j) ≥ -μ(D)L` must have `ζ₀`.
   - p. 770, end of the proof of Claim 6.4: "Applying Lemma 5.2 once more" must be Lemma 6.1, since the function is `g_L`. The constant then depends on `φ` and `r`, which the claim allows.
   - p. 770, proof of Claim 6.6: `φ(z₀+rφ(z₀)w)` must be `φ(z₀+rρ(z₀)w)`.
   - p. 754, Remark 1: `∑|f(λ)|²e^{-2φ(λ)} ≃ ‖f‖` must have `φ_L` and `‖f‖²`.
   - p. 761: for `‖A‖_∞ ≤ ½` the sum must be `max_n ∑_{m≠n}|σ_{mn}|`, with the absolute value inside.
   *Correction.* Add them to part C of the notebook and to `make_fixed.py`.

9. **Corrected paper: the sampling constants (A8) are corrected in only one place.** Theorem 1.5 (a) now names them. The constants of Theorem 1.5 (b), Corollary 1.6 (b), Theorem 1.9 and Lemmas 5.1–5.3 also depend on them, and the text still says "depending only on `δ, ψ` and `μ`" or "only on the doubling constant".
   *Correction.* One sentence after (1.2): "All constants in the theorems about `f_L` may also depend on the sampling constants." (`τ` in Theorem 1.9 does not.)

### Suggestions

10. **NOTEBOOK, first paragraph.** "a hypothesis that is implicit in the paper" is right for `∫ψdμ ≠ 0` and `U ≠ ∅`, but not for `μ(∂U) = 0`: without it Corollary 1.6 is false. Also "all the main theorems are right" should except the lower bound of Theorem 1.3 for small `L`.
    Proposed: "The main theorems are right after small changes: Corollary 1.6 needs `μ(∂U) = 0`, the lower bound of Theorem 1.3 needs `L` large, and some conditions are implicit. The quoted Theorem 4.1 is false as printed."
11. **NOTEBOOK A8.** The bound that fails is that of Theorem 1.5 (a); Theorem 1.2 is about bases. The example is right: for `φ = |z|²/2` the mean of `n(ψ,L)` tends to 0 and not to `(1/2π)∫ψdμ`.
12. **NOTEBOOK D2.** Formula (1.1) uses the same `(a_n)` for all `L`, but the bases are not related. Say: "the bases for different `L` are arbitrary, so the relation between the functions `g_L` is not determined".
13. **Corrected paper, proof of Theorem 1.2 (b).** `V[n(ψ,L)] ≃ …` is now stated only for `L ≥ L₀`. Only the upper bound is used: write `≲`.
14. **Corrected paper, Theorem 1.5.** The remark that (b) and Corollary 1.6 hold for bases is only in Section 6. A short note after Theorem 1.5 would help the reader. In `CHANGES.md` the word "nonempty" in Corollary 1.6 has the tag A1; it is A2.
15. **Corrected paper, introduction and Appendix.** "`(1/L)dn_L` gets close to `μ`" is `μ/2π`. And "actually `c_{αn} = c_{αn}^{(L)}`" can be removed, by D4.
16. **README, table.** `isFockKernel_covKernel` is proved from `Frames.lean`, not from `Kernel/Basic.lean`.
17. **Comparator list.** The corrected Theorem 4.1 is a numbered theorem and is not among the 25 statements. Add `tendstoInDistribution_integral_log`, or say in the README that it is outside the comparator check.

## The notebook: the entries asked for

- **A1: right.** `n_L(K) = 0` almost surely because the mean is absolutely continuous, and `D` satisfies the corrected corollary. The condition `μ(∂D) = 0` holds for every disc (a doubling measure does not charge circles).
- **A3: right.** On `[0,1]` the variance is exactly 1. `sup∫|Ξ|dν ≈ η`, `∬|Ξ|² ≈ sup∫|Ξ|² ≈ η²`, so (4.1) as printed and (4.2) hold. The oscillation of the rest is `O(η^{3/2})`, smaller than `½η(|X|²-1)`, whose law is a centred exponential.
  In a simulation (`η = 0.1`, `0.05`, 400 samples) the correlation of `Z - EZ` with `½η(|X|²-1)` is 0.88 and 0.93, and the skewness is 1.0 and 1.3 (0 for a normal law, 2 for the limit). With `sup∫|Ξ|dν` in the denominator the quotient is `≈ η → 0`, so the corrected theorem does not apply. `sup∫|Ξ_L|dν ≃ L⁻¹` for locally flat `μ` is right.
- **A9: right.** `L²Var → 0` because `J_L` tends to a constant and `∫Δψ = 0`, while `ρ_L → ∞`.
- **B1: right.** For `μ = |z|^{12}dm`, both `∫|z|²ρ_L²` and `∫|z|ρ_L³` near 0 are of order `L^{-3/7}`; numerically their quotient is 0.80, 0.78, 0.77, 0.77 for `L = 10², 10⁴, 10⁶, 10⁸`. So the printed argument does not give the result (this is a gap in the proof, not a counterexample to the theorem).
- **E1: right.** `E e^{|ξ|²/2} = 2`; with (2.4) and Jensen, `P[max|ĝ_L| ≥ e^{δL}] ≤ C L^b exp(-c e^{2δL})`. Only the diagonal estimate is used, so it holds for bases. The first part of Lemma 5.2 and Lemmas 5.3 and 5.1 use only the covariance kernel.
- The other entries of A, B, C, D and E are right as far as I could check from the paper. I could not verify the numerical test for `α = 4` in A4, and it is presented correctly as evidence and not as a proof.

## The corrected paper: the changes asked for

- **Section 3, lower bound: right,** apart from findings 2 and 3. Checked: positivity of each term; both inequalities of (3.3); the first term `c₁/n`; the far region `C₁qⁿ` (with the symmetry of `θ_L` for the part with `a(w)²`); the Taylor estimate; the factor `n⁻²`; Fubini with `ρ_L(z) ≤ 2ρ_L(ζ)`;
  the exponents `L^{-2/γ}` and `L^{-γ(2k+2)}`; the order of the choices (`k` from `γ`, then `n`, then `L₀`). The final constant depends only on the doubling constant.
- **Theorem 4.1: right** as changed, and (4.2) and the denominator of (4.1) are verified correctly in the proof of Theorem 1.7. The numerator is finding 1.
- **(2.5): right,** and its two uses (Proposition 2.13 (d) and Remark 1 after it) work with the exponent `κ`.
- **Lemma 5.2: right.** `R₁` large, `R₂` small, the discs `D^{r/2}` and `D^{2r}`, "for some `λ`", `e^{-e^{δL/2}}` and the exponent `2+2γ` are consistent.
- **Lemma 7.1: right.** `C^{2N}L^{2/γ}` and `c^N L^{-1/γ} ≥ e^{-C₀L}` agree, because `N ≤ 2L/δ₀`.
- **Theorem 1.9:** `D` containing `U`, `k_λ` in place of `k̃_λ`, and the value of `τ` are consistent.
- **Known errors of the notebook left uncorrected:** none of the listed ones; but see findings 8 (first item) and 9.
