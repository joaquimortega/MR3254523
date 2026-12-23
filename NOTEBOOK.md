# Notebook
Mistakes, clarifications and simplifications found while formalizing J. Buckley, X. Massaneda, J. Ortega-Cerdà, *Inhomogeneous random zero sets*, Indiana Univ. Math. J. **63** (2014), 739–781. Page numbers are those of the journal.
All the main theorems are right, some of them after adding a hypothesis that is implicit in the paper; two proofs needed a repair.

## A. Corrections to statements
1. **Corollary 1.6 (p. 745) needs `μ(∂U) = 0`.** A doubling measure can be singular with respect to Lebesgue measure. Then there is a compact set `K` of Lebesgue measure 0 with `μ(K) > 0`. For `D` a disc containing `K` with `μ(∂D) = 0` and `U = D ∖ K`, almost surely there are no zeros on `K`, because the mean of the number of zeros is absolutely
   continuous (Edelman–Kostlan). So `L⁻¹E n_L(U) = L⁻¹E n_L(D) → μ(D)/2π > μ(U)/2π`. The proof uses the condition when it chooses `ψ₂` with `∫ψ₂dμ ≤ (1+δ)μ(U)`. Theorems 1.8 and 1.9 do not need it.
2. **Theorem 1.5 (b) (p. 744) needs `∫ψdμ ≠ 0`**, and Corollary 1.6 (b), Theorem 1.8 and the upper bound of Theorem 1.9 need `U ≠ ∅`. Theorem 1.7 needs `ψ ≢ 0` (said in Theorem 1.2).
3. **Theorem 4.1 (p. 757) is false as printed**, for the normalized functions `f/K^{1/2}` to which it is applied (literally, `Ξ(z,z) = 1` for an analytic function forces it to be constant). In condition (4.1) the denominator must be `sup_z ∫|Ξ_m(z,w)| dν(w)`, as in Sodin–Tsirelson, and not `sup_z ∫|Ξ_m|²`. The remark that this change "does not affect the proof" is not right.
   Example: `√η X + √(1-η) e^{-ℓ²z²/2} ∑ aₙ(ℓz)ⁿ/√n!`, `ℓ = η⁻³`, `ν` the length on `[0,1]`, `Θ = 1`, `η → 0`: both conditions hold as printed, but `Z - EZ ≈ ½η(|X|²-1)` is not asymptotically normal. Theorem 1.7 is not affected: by the off-diagonal decay and local flatness, `sup∫|Ξ_L|dν ≃ L⁻¹`; the Cauchy–Schwarz estimate (∗) on p. 759 gives only `L^{-1/2}`, which is not enough.
4. **Definition 2.14 (p. 754):** `R` should be allowed to depend on `z₀`. The Appendix uses `R ≥ C|z₀|`, and Theorem 1.9 (b) needs only one centre. With the weaker condition Theorem 1.9 (b) is stronger, and the statement of the Appendix is what its proof gives (only `c_n² ≃ Γ` is used there). A numerical test for `α = 4` suggests that the uniform statement is true; we do not prove it.
5. **Lemma 2.5 (p. 749):** the exponent in the upper bound for `|z-w| > rρ(z)` must be `1/δ`, not `2-δ` (known from Marzo–Ortega-Cerdà).
6. **Estimate (2.5) (p. 750)**, a Lipschitz bound for `|f|e^{-φ}`, needs a regular weight: for a general doubling weight `φ` is only Hölder continuous. The estimate with a small power of `|z-w|/ρ(z)` is true.
7. **The equivalence of norms on p. 741.** `∫_{D(w,ρ(w))}|f|²e^{-2φ}dμ ≃ ∫_{D(w,ρ(w))}|f|²e^{-2φ}dm/ρ²` cannot hold with the same disc on both sides (`f = (z-w)ⁿ`, and `μ` with little or much mass near the boundary). It is only used as motivation for the definition of the norm. The global inequality `∫|f|²e^{-2φ}dμ ≲ ∫|f|²e^{-2φ}dm/ρ²` is true (Lemma 2.8 and Fubini), and there is equivalence if `Δφ ≃ ρ⁻²`; we did not decide whether the two spaces coincide for every doubling measure, so the corrected text defines `F²_φ` by the second norm, the one used in all the proofs.

8. **Sampling constants (Proposition 2.13, Theorems 1.2–1.9 for frames).** The constants must be uniform in `L`; this is said in Proposition 2.13 but not in the theorems. If one point is repeated `e^{L²}` times, the bound `O(1/L)` of Theorem 1.2 fails.
9. **Theorem 1.3, lower bound:** only for `L ≥ L₀(φ,ψ)`. For fixed `ψ` and `L → 0`, `L²Var → 0` (because `∫Δψ = 0`) and `∫(Δψ)²ρ_L² → ∞`.

## B. Repairs of proofs
1. **Theorem 1.3, lower bound (pp. 755–756).** The estimate `|I₂| = o(I₃)` gives an error `∫|Δψ|·o(ρ_L²)`, and not `o(∫(Δψ)²ρ_L²)`, because `ρ_L(z)/ρ_L(w)` is not bounded uniformly in `L` on the support of `ψ`, unless `μ` is locally flat. For `μ = |z|^{12}dm` and `|Δψ| ≈ |z|` near 0 the bound for the error is comparable to the main term for all `L`.
   New proof (module M06): every term of the series of the covariance gives a nonnegative quadratic form, so one can keep the term `|θ|^{2n}` with `n` large but fixed; `ab = ½(a²+b²-(a-b)²)` and a Taylor expansion at the scale `ρ_L` control the difference. The constant depends only on the doubling constant (and the sampling constant).
2. **Theorem 1.7.** With Theorem 4.1 corrected, the proof is as in the paper. We also prove Theorem 4.1 itself, by a differential equation for the characteristic function (module M07).
3. **Lemma 5.2, second part (p. 761).** The displayed estimate `P(∑|a_λ|² ≥ e^{δL}) ≤ P(|a_λ|² ≥ e^{δL}/#Λ̃ for all λ)` must have "for some `λ`", and the bound is `#Λ̃ exp(-e^{δL}/#Λ̃)`; the conclusion does not change.
4. **Proof of Theorem 1.9 (pp. 773–775).** The heading says "upper bounds", but lower bounds are proved. For a lower bound, the disc `D` must *contain* `U`; the text takes one contained in `U`. In the expansion of `f_L - h_L` the functions are `k_λ`, not `k̃_λ`.
5. **Proof of Lemma 7.1 (p. 773).** The bound for `∫|k_δ|^{2N}…` has another factor `C^{2N}`, and `L^{1/γ}` should be `L^{-1/γ}`. Neither affects the conclusion `≥ e^{-C₀L}`.
6. **Proof of Corollary 1.6 (a) (p. 765)**, second estimate: `ψ₁`, not `ψ₂`.

## C. Misprints
(2.3): `ρ^k(ζ)` must be `ρ^k(z)`. Propositions 2.9 (d) and 2.13 (d): a small constant `c`, not the same `C`. (4.1): the denominator is integrated in `w`. The factor `1/L` appears twice in the proofs of Theorem 1.2 (b) and Corollary 1.6 (b), since `n(ψ,L)` already contains it. Proof of Lemma 5.1: `∫_U` is `∫_D`.
Proof of Lemma 5.2: for the number of points one covers `D^{r/2}` by discs with `R₁` *large*, and the discs with `R₂` *small* are disjoint and contained in `D^{2r}` (the print has small and large, and `D^{2r}`, `D^r`, interchanged); in the estimate of `P[A]` the exponent `2+2/γ` must be `2+2γ`. Proof of Lemma 5.3: `log((3/2)rρ(z₀)/|ζ-z|)`.
Proof of Theorem 1.8: `ζ₀` must be `z₀`. p. 775: the integration variable is `ζ`, and `|K_L|` must be squared. Appendix: `‖zⁿ‖² ≃ L^{-2n/α}Γ(2n/α+1)`, without the exponent `½`; the coefficients of `|K_L|²` are `1/(c²_{αm}c²_{αn})`; `D^L(0)` is `D_L(0)`; the first integral has `u^{(2n+2)/α-1}`, not `u^{1+(2n+2)/α}`.

## D. Clarifications
1. The proof of Proposition 2.9 is said to be a minor modification of that of Marzo–Ortega-Cerdà, whose norm is `∫|f|²e^{-2φ}dm`. The space `F²_φ` of this paper is theirs for the weight `φ + log ρ`, which is not subharmonic in general but is at bounded distance of a smooth weight with Laplacian `≃ ρ⁻²`. This is enough for their proof.
2. Theorem 1.2 (b) does not say how the functions `g_L` for different `L` are related. The theorem is true for any coupling on one probability space.
3. The sum `∑aₙeₙ(z)` need not converge absolutely for a general basis: it is the limit of the partial sums, almost surely locally uniform.
4. By homogeneity, for `φ = |z|^α/2` the numbers `c_{αn}` do not depend on `L`.
5. Theorem 2.11 is quoted in the paper and not used.

## E. Simplifications
1. **Section 6 is not needed.** The upper bound for the maximum in Lemma 5.2 can be proved for *every* system with the kernel estimates, in particular for orthonormal bases: cover the disc by polynomially many discs `D_L(z_j)`, and on each one use the mean value property for `|f|²e^{-2φ_L}` and `E e^{|f̂|²/2} = 2`. The paper says that the authors could not prove this for bases (p. 767).
   So Theorem 1.5 (b) and Corollary 1.6 hold for bases as well, and Theorem 1.8 is a consequence, as the upper bound of Theorem 1.9.
2. **Lemma 5.3 without Theorem 5.4.** It is enough to take means over discs centred at the good point `ζ`.
3. **Lemma 5.2, first part.** The covariance matrix of the values at the separated points has determinant `≥ 2^{-N}` (Gershgorin), so the density of the vector is bounded and there is no need of `B⁻¹ξ`.
4. **Proposition 2.13 (d)** follows from `1-|θ(z,w)|² ≤ C|z-w|²/ρ(z)²`, an extremal problem.
5. **Appendix.** `Γ(s+1,X) ≤ 2^{s+1}e^{-X/2}Γ(s+1)` and `x^s ≤ e^xΓ(s+1)` replace Stirling's formula and the asymptotics of the Mittag-Leffler function.
6. **Covariance of `log|ξ|` and `log|η|`** (quoted in the paper from Sodin–Tsirelson, Shiffman–Zelditch, Nazarov–Sodin): Frullani's formula and `E e^{-u|ξ|²-v|η|²} = ((1+u)(1+v)-uv|θ|²)⁻¹` give `¼∑|θ|^{2n}/n²` by expanding a geometric series, without Hermite or Laguerre polynomials (module M05).
