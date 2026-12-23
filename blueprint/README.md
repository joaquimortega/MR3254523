# Blueprint: inhomogeneous random zero sets
Paper: J. Buckley, X. Massaneda, J. Ortega-Cerdà, Indiana Univ. Math. J. 63 (2014), 739–781. The PDF in `literature/` (local) is authoritative; the local TeX has the same mathematics.
The `.lean` files of `RandomZeros/` are the source of the statements; the documents `Mxx_*.md` contain the proofs, as they were written before the implementation, with notes on what changed. `QUALITY_PASS.md` is the report of the last revision of the code.

| Module | Lean files | Paper | Depends on |
|---|---|---|---|
| M00 | `Defs`, `Main` | definitions and main theorems | all |
| M01 | `Kernel/Basic`, `Kernel/Regularization`, `Kernel/Decay` | the space `F²_φ`, Proposition 2.9 (a) | vendored `WeightedFock`, `MarcoMassanedaOrtega` |
| M02 | `System`, `System/*`, `Correlation` | Propositions 2.9 and 2.13 (b), (c), (d); `1 - |θ|²` | M01 |
| M03 | `Frames`, `Frames/*` | Lemma 2.7 for sums, frames, Prop. 2.12, 2.13 (a), Remark 1 after 2.13 | M01, M02 |
| M04 | `GAF/Law`, `GAF/Zeros` | convergence, laws, `Δ log|f| = 2π n`, simple zeros | M02 |
| M05 | `LogCovariance`, `MeanVariance` | Theorem 1.2 (a), Theorem 1.3 (upper) | M04 |
| M06 | `VarianceLower`, `VarianceLower/*` | Theorem 1.3 (lower) | M05 |
| M07 | `CLT`, `CLT/*`, `Normality` | Theorem 4.1 (corrected), Theorem 1.7 | M05, M06 |
| M08 | `LargeDeviations`, `LargeDeviations/*` | §5; it also gives Theorem 1.8 | M03, M04, M06 (`massRadius_scaled_bounds`) |
| M09 | `HoleFrames`, `HoleFrames/*` | §7, Theorem 1.9 (a), (b) in `Main` | M03, M04, M06 (`massRadius_scaled_bounds`) |
| M10 | `PowerWeights`, `PowerWeights/*` | Appendix A | M03 |

Nothing is quoted without proof. The theorem of Beurling type (Theorem 2.11) is only quoted in the paper, and is not used.

**What is proved in another way than in the paper, and why.**
(a) Proposition 2.13 (d) follows from `1 - |θ(z,w)|² ≤ C (|z-w|/ρ(z))²`; the paper uses (2.5), which is not true for every doubling weight.
(b) Theorem 1.3, lower bound: the proof in the paper has a gap (`ρ_L` at different points is not comparable uniformly in `L`); see M06.
(c) Theorem 4.1 is false as printed; the corrected theorem has a direct proof; see M07.
(d) Lemma 5.2, upper bound: covering by small discs and a Gaussian tail on each, instead of the splitting of the frame. It works for every system, so Theorem 1.5 (b) and Corollary 1.6 hold for bases too,
and Theorem 1.8 is a consequence. The whole of §6 (Lemmas 6.1–6.3, Claims 6.4–6.6) is not needed.
(e) Lemma 5.3: means over discs centred at the good point instead of Theorem 5.4.
(f) Lemma 5.2, lower bound: density of the Gaussian vector instead of `B⁻¹ξ`.
(g) Appendix A: elementary inequalities for the Gamma function instead of Stirling's formula.

**Notation.** `ρ = massRadius μ`, `d = phiDist μ`, `q(z,w) = qdist μ z w = |z-w|/ρ(z)`, `D^r(z) = rhoBall μ z r`, `dσ = dm/ρ² = sigmaMeasure μ`, `μ_L = scaled L μ`, `φ_L = Lφ`, `K = covKernel u`,
`θ = corr u`, `f = gaf u a ω`, `f̂ = normGaf u a ω`. Constants `C` may change from line to line; they depend only on `Cd` and on the constants named in the statement.
`IsDoublingWeight φ μ` + `IsDoublingWith μ Cd` give `IsDoublingMeasure μ Cd`. The weight `(φ_L, μ_L)` is a doubling weight with the same `Cd` (`IsDoublingWeight.const_mul`, `isDoublingWith_smul`; `scaled L μ` unfolds to
`ENNReal.ofReal L • μ`).
