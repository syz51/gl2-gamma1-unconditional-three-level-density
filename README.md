[![5-Kernel Lean 4 Verification](https://github.com/syz51/gl2-gamma1-unconditional-three-level-density/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/gl2-gamma1-unconditional-three-level-density/actions/workflows/verify.yml)
[![FLINT & PDF](https://github.com/syz51/gl2-gamma1-unconditional-three-level-density/actions/workflows/verify-paper-flint.yml/badge.svg)](https://github.com/syz51/gl2-gamma1-unconditional-three-level-density/actions/workflows/verify-paper-flint.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25174205.svg)](https://doi.org/10.5281/zenodo.25174205)
[![Hexagon](https://img.shields.io/badge/Hexagon-2612.02860-0969da.svg)](https://hexagonmath.org/2612.02860)
[![License: MIT / CC-BY-4.0 / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0%20%2F%20Apache--2.0-blue.svg)](LICENSE)

# Unconditional Harmonic Unitary One-Level Density to $(-3, 3)$ and All-*n* Bilinear Off-Diagonal Decay for Dyadic-Level $\Gamma_1(q)$ Cusp Forms via Reduced-Fraction Parseval and the Additive Large Sieve

**[Read the Paper (PDF)](paper/gl2-gamma1-unconditional-three-level-density.pdf)** · **Hexagon:** [hexagon:2612.02860](https://hexagonmath.org/2612.02860) · [Release `v1.0.1`](https://github.com/syz51/gl2-gamma1-unconditional-three-level-density/releases/tag/v1.0.1) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/StatementTrack1.lean`](lean/StatementTrack1.lean)), and 65- and 95-digit FLINT/Arb numerical verification suite.

## Main Results (100% Unconditional, Zero RH/GRH, Zero Deligne, `Bucket B = 0`)

### Theorem 1.1 — Unconditional Harmonic $\Gamma_1(q)$ One-Level Density to $(-3, 3)$ for All Weights $k \ge 2$

For every integer weight $k \ge 2$, every $0 < \sigma < 3$, every even real-valued $\psi \in C_c^2(\mathbb{R})$ supported in $[-\sigma, \sigma]$, and any dyadic level weights $c_W / Q^2 \le W_Q(q) \le C_W / Q^2$ on $[Q, 2Q)$:

1. **Positive harmonic mass:** The harmonic family mass denominator is eventually $\ge c_W / 40$.
2. **Unitary one-level density limit:** The normalized harmonic family one-level density converges unconditionally to $\psi(0)$ as $Q \to \infty$.

### Proposition 3.1 — Exact Divisor-Free Multi-Divisor Parseval and Uniform Shell Energy

Distinct primitive conductors $q \mid q'$ induce pairwise orthogonal characters on $(\mathbb{Z}/q'\mathbb{Z})^{\times}$, annihilating all cross-divisor terms identically and giving the uniform dyadic-shell bound $`L_2(W, Q') \le 2 \sum_q \lVert W(q) \rVert^2`$ with zero divisor-function loss.

### Theorem 1.2 — Unconditional All-Level ($n \ge 1$) Bilinear Off-Diagonal Decay on $`\mathcal{R}_n^{\mathrm{ALS}}`$

For every weight $k \ge 2$ and every $n \ge 1$, the harmonic bilinear off-diagonal family average over disjoint dyadic shells converges unconditionally to $0$ as $Q \to \infty$ on the additive-large-sieve polytope $`\mathcal{R}_n^{\mathrm{ALS}} = \{2\sum_{j=1}^n \sigma_j - \max_i \sigma_i < 3\}`$.

### Theorem 1.3 — Exact Prime and Prime-Square Evaluation of the Near-Diagonal Kernel $A_{M,N}(0; c)$

For all positive integers $M, N$ and every prime $\ell \nmid M N (M - N)$, the $h = 0$ near-diagonal twisted Kloosterman kernel satisfies $A_{M,N}(0; \ell) = \ell + 1$ and $A_{M,N}(0; \ell^2) = 0$ (heuristically inducing a local $\zeta(1 - s) / \zeta(2 - 2s)$ Euler factor and a $\zeta(2 - 2s)^{-1}$ non-continuability wall beyond the unitary pair-correlation diagonal).

## Repository Structure

| Path | Contents |
| :--- | :--- |
| [`paper/gl2-gamma1-unconditional-three-level-density.pdf`](paper/gl2-gamma1-unconditional-three-level-density.pdf) | Compiled `amsart` manuscript (`0` TeX/BibTeX/overfull warnings) + [`.tex`](paper/gl2-gamma1-unconditional-three-level-density.tex) and [`references.bib`](paper/references.bib) |
| [`lean/Headline.lean`](lean/Headline.lean) | Canonical raw-Mathlib statements of Theorems 1.1–1.3 + specialization witness preserving every headline conclusion |
| [`lean/StatementTrack1.lean`](lean/StatementTrack1.lean), [`lean/StatementTrack2A.lean`](lean/StatementTrack2A.lean), [`lean/StatementWall.lean`](lean/StatementWall.lean) | Sharded proof-free Table A specifications checked by `lake comparator` |
| [`lean/INDEX.md`](lean/INDEX.md) | 1-to-1 manuscript-to-Lean map strictly split into **Table A** (new results) and **Table B** (classical prerequisites) |
| [`lean/DEPARTURES.md`](lean/DEPARTURES.md) | Statement-departure audit confirming **`Bucket B = 0`** |
| [`lean/README.md`](lean/README.md) | Lean 4 build, axiom audit, and 5-kernel verification instructions |
| [`scripts/verify_flint.py`](scripts/verify_flint.py) | 65- and 95-digit FLINT/Arb numerical verification suite |
| [`REFERENCES.md`](REFERENCES.md) | Primary-source and Crossref/arXiv bibliographic verification log |

## Quick Verification

```bash
# 1. Run 65- and 95-digit FLINT/Arb numerical cross-checks
cd scripts && uv run python verify_flint.py

# 2. Verify Lean 4 formalization locally (v4.36.0)
cd ../lean
lake exe cache get
lake build --wfail
lake env lean VerifyAxioms.lean
```

## Acknowledgments and Transparency Disclosure

The author is an independent researcher who built and ran the AI-assisted research and formal-verification workflow (Gemini 4 Neon via Antigravity) and takes sole responsibility for this release and its verification pipeline. Large-language-model agents carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across five independent Lean 4 kernels in three programming languages, whose exact theorem statements can be audited directly in the companion Lean 4 specification files (`lean/Headline.lean` and `lean/Statement*.lean`).

## License & Third-Party Attributions

- **Original Lean 4 formalization (`89` original `.lean` files), scripts, and tooling:** MIT License ([`LICENSE`](LICENSE)).
- **Manuscript (`paper/`):** CC-BY-4.0 ([`LICENSE`](LICENSE)).
- **Third-party Lean 4 prerequisites (`110` ported `.lean` files, `199` total under `lean/`, located in `lean/FormalMath/`, `lean/OpenAI/`, `lean/Foundations/LibGL2/FundamentalDomainVolume.lean`, and `lean/Foundations/LibGL2/StepanovWeil/` except `DischargeCore.lean`):** Apache License 2.0 ([`NOTICE`](NOTICE), [`lean/NOTICE`](lean/NOTICE), [`LICENSE-APACHE`](LICENSE-APACHE)), with full commit-level attribution to `anthropics/formal-math`, `PrimeNumberTheoremAnd` (`AlexKontorovich/PrimeNumberTheoremAnd`, via `lean/FormalMath/Zeta23/FromPNTPlus/`), `AxiomMath/RamanujanPetersson`, `openai/math` (`3344da59`, Apache-2.0), `anthropics/fermats-last-theorem`, and `Goldbach-Proofs/binary-goldbach-chowla` (originally adapted from `subfish-zhou/goldbach-lean`).
