# First analysis of the paper (coordinator, 2026-12-23) — working notes, to be turned into the modules

Notation: μ = Δφ doubling (constant Cd), ρ = massRadius μ, φ_L = Lφ, ρ_L = massRadius (Lμ), d_L; norm of F²_L: ∫|f|² e^{-2φ_L} dm/ρ_L².
θ_L(z,w) = K_L(z,w)/(K_L(z,z)K_L(w,w))^{1/2} (Ξ_L in the paper).

## What can be vendored
- MR2538941 `WeightedFock/` + `MarcoMassanedaOrtega/` (as MR2754834 did): Lemmas 2.1, 2.3-2.8, Bergman kernel for e^{-2φ}dm, Berndtsson, test functions, distance d_φ.
- Library v0.3.0: massRadius, IsSubharmonicWeight, Christ's lemma (Lemma 2.4), Green function of the disc.

## Prop 2.9 for the norm with dm/ρ² ("minor modifications" in the paper)
The weight is e^{-2φ'} with φ' = φ + log ρ (continuous). Take M large, φ_M, ρ_M averages at the scale of mass M: ψ = φ_M + log ρ_M (smoothed) is a doubling weight, Δψ ≃ ρ^{-2},
and |ψ - φ'| ≤ B(Cd). `berndtsson_of_bounded` only uses a continuous weight and an L² solvability hypothesis `hsol`, and hsol passes to weights at bounded distance.
So: re-run the proof of Theorem 1.1 of MR2538941 for any continuous φ' with |φ' - ψ| ≤ B, ψ a doubling weight. Constants depend on Cd, B only.
(c): Bergman metric, sup{|f'(z)|² : f(z)=0, ‖f‖≤1}; see MR2754834 (comparison with the Bergman metric) for the dm weight.

## GAF
f = Σ a_n e_n(z), a_n iid N_C(0,1); converges a.s. locally uniformly; laws of finite vectors determined by the covariance kernel. n = Σ_{zeros} (multiplicity) δ.
- Poincaré-Lelong: ∫ψ dn = (1/2π)∫Δψ log|f| dm. Edelman-Kostlan from E log|f(z)| = ½ log K(z,z) + const and ∫Δψ = 0.
- Covariance formula: Cov(log|ξ|, log|η|) = ¼ Σ |θ|^{2n}/n². Short proof: conditionally on ξ, E log|η| = ½[log(tR) + E1(tR/(1-t))], R=|ξ|² ~ Exp(1), t=|θ|²;
  G'(t) = -log(1-t)/(4t) with E[log R e^{-sR}] = (-γ - log(1+s))/(1+s).

## Theorem 1.3: GAP in the paper (lower bound)
|I₂| = o(I₃) does not give ∫Δψ(z)(I₂+...)=o(∫(Δψ)²ρ_L²): ρ_L is not comparable at different points uniformly in L, so where Δψ is small and ρ_L large the error can win pointwise.
Repair (a = Δψ): keep one term n of J_L ≥ (1/16π²n²)|θ|^{2n}; use a(z)a(w) = ½(a(z)²+a(w)²-(a(z)-a(w))²):
 ∬aa|θ|^{2n} = ∫a² I^{(n)} - ½∬(a(z)-a(w))²|θ|^{2n},  I^{(n)} ≥ cρ_L²/n,  error ≤ (C/n²)∫|∇a|²ρ_L⁴ (localized) .
 Taylor + Markov at scale ρ_L: ∫|∇a|²ρ_L⁴ ≤ C_k∫a²ρ_L² + C_a L^{-(2k+2)γ}; k large (∫a²ρ_L² ≥ c L^{-2/γ}), then n large, then L large. Constants depend only on Cd.
 Needs: 1-|θ(z,w)|² ≥ c min(1,|z-w|/ρ)² = sup{|f(z)|²: f(w)=0}/K(z,z), test function h(ζ)(ζ-w)/max(ρ,|z-w|).
Upper bound: Schur's test, no condition on L nor continuity.

## Theorem 4.1: FALSE as modified in the paper
In Sodin-Tsirelson the denominator of (4.1) is sup∫|Ξ| (first power). With |Ξ|² ("it is easy to verify that this does not affect the proof") it is false:
f = √η X + √(1-η) N with N of very short range: Ξ≈η off the diagonal, both conditions hold, and Z ≈ c η(|X|²-1) is not normal. (ν on [0,1]; polynomials are dense in C[0,1], so it is realized by GAFs.)
Theorem 1.7 is saved: with the off-diagonal decay sup∫|Ξ_L|dν ≃ L^{-1} (local flatness), not only L^{-1/2}.
### Direct proof of the CLT (hyp: σ² ≥ cε, ε = sup∫|Ξ|dν → 0), only laws of ≤4-dimensional Gaussian vectors
1. log|x| = h_δ + r_δ, h_δ = log max(|x|,δ) Lipschitz. |Cov(r_δ(ξ),r_δ(η))| ≤ o_δ(1)|Ξ| (density ratio if |Ξ|≤1/2, Cauchy-Schwarz otherwise). So replace log by h Lipschitz, centred.
2. f(w) = Ξ(w,z)f(z) + f^z(w), f^z independent of f(z). Z^z = ∫h(f^z(w))Θdν. E[h(f(z))e^{itZ}] = E[h(f(z))(e^{itZ}-e^{itZ^z})], |Z-Z^z| ≤ Cε|f(z)|, so
   E[Z e^{itZ}] = it E[e^{itZ}T] + O(t²ε²), T = ∬ΘΘ h(f(z))(h(f(w))-h(f^z(w))), E T = Var Z.
3. Var T ≤ C∬∬|Ξ(z,w)||Ξ(z',w')|(Σ of the four cross |Ξ|)^{1/2} ≤ Cε^{5/2} = o(σ⁴).
   Covariance lemma: X,Y ∈ ℂ² jointly Gaussian with cross covariance ≤ κ, F,G locally Lipschitz: |Cov(F(X),G(Y))| ≲ √κ. Proof: add noise; [[κI,C],[C*,κI]] ≥ 0, so (X+N,Y+N') has the law of (X'+U,Y'+V), X',Y' independent.
4. ODE for the characteristic function of Z/σ.

## Other errata found while reading
- Cor 1.6 needs μ(∂U)=0: false otherwise (μ singular doubling, K compact with μ(K)>0, m(K)=0, U = D∖K: E n_L(K)=0). Also U nonempty (1.6b, 1.8, 1.9).
- Thm 1.5(b) needs ∫ψdμ ≠ 0.
- Def 2.14: R uniform in z₀ is not what Appendix A proves (R ≥ |z₀| is used). Let R depend on z₀: enough for Thm 1.9(b), and the theorem is stronger.
- p.762: "P(Σ|a|² ≥ e^{δL}) ≤ P(all |a_λ|² ≥ ...)" must be "some λ"; bound #·exp(-e^{δL}/#).
- Thm 1.2(b), p.757: factor 1/L twice. p.773-775: k̃_λ written for k_λ; heading "upper bounds" is lower bounds; for the lower bound the disc must CONTAIN U.
- Lemma 2.5: upper exponent 2-δ false, 1/δ right (known from MR2538941).
- App. A: ‖z^n‖² ≃ L^{-2n/α}Γ(2n/α+1) without ^{1/2}; |K|² has 1/(c²c²); by homogeneity ρ_L(z)=L^{-1/α}ρ(L^{1/α}z), so c_{αn} does not depend on L at all.
- Prop 2.13 (d), 2.9 (d): constant c, not C. Lemma 5.1/5.3: ∫_U must be ∫_D.
- Thm 1.2(b): coupling of the g_L for different L is not specified: true for any coupling (Borel-Cantelli / monotone convergence).
- Theorem 2.11 (Beurling density) is quoted and not used. Theorems for f_L: hypothesis = sampling (2.9) with constants uniform in L; existence by Remark (1) after 2.13.

## Design decisions (2026-12-23)
- GAF = limit of partial sums (`limUnder atTop`), index ℕ: for a general orthonormal basis Σ|a_n||e_n(z)| = ∞ is possible, so `tsum` would be wrong. Frames: sequences λ : ℕ → ℂ (repetitions allowed).
- K_L is the Bergman kernel (WeightedFock.IsBergmanKernel) of the continuous weight φ_L + log ρ_L.
- Regularization of φ + log ρ: Φ' = MΦ₁ + g, Φ₁ regularization of φ/M for μ/M, g = -½ log(smoothedDens (μ/M)), M ≥ 2A C₂ (MMO.smoothedDens_deriv_bounds). Then copy lemma3_3, norm_sq_le_exp_neg_psi, theorem1_1 with IsRegularization φ' μ Φ' instead of IsDoublingWeight φ μ.
- General system u : ℕ → ℂ → ℂ in F² with: Σ|b_n|² < ∞ ⇒ ‖Σ b_n u_n‖² ≤ BΣ|b_n|²; each f ∈ F² is Σ b_n u_n with Σ|b_n|² ≤ B‖f‖²; decay of K = Σ u_n(z) conj u_n(w). Bases and frames are instances.
- zeroMeasure f = Σ_z (order of f at z)·δ_z; also prove: zeros a.s. simple (Wronskian argument: f = f₀ + a_n e_n, W = f₀'e_n - f₀e_n').
- Intro p.741: the local comparison ∫_D|f|²e^{-2φ}dμ ≃ ∫_D|f|²e^{-2φ}dm/ρ² with the SAME disc is false (z^n, μ singular near the boundary; for one direction the disc must be enlarged). Only motivation.
