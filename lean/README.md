# Lean 4 Formalization (`lean/`)

End-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, `mathlib4@fc4f59e5`) of all numbered results in [`paper/gl2-gamma1-unconditional-three-level-density.pdf`](../paper/gl2-gamma1-unconditional-three-level-density.pdf), with **zero `sorry`**, **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only), **zero RH/GRH**, **zero Deligne**, and **`Bucket B = 0`** (see [`DEPARTURES.md`](DEPARTURES.md) and [`INDEX.md`](INDEX.md)).

## Where to Start Auditing

1. **[`Headline.lean`](Headline.lean):** Canonical raw-Mathlib statements of Theorems 1.1, 1.2, and 1.3 (zero wrapper types exposed on the statement surface) plus a specialization `example` witness instantiating every conclusion of Theorems 1.1–1.3 at $k = 2$, $\sigma = 5/2$, growing shell $M_0(Q) = Q + 1$, and $(M, N) = (11, 13)$, $`\ell \in \{3, 5\}`$.
2. **Sharded Proof-Free Specifications & Comparator Configs (Table A ONLY):**
   - Shard 1 (`track1`): [`StatementTrack1.lean`](StatementTrack1.lean) / [`SolutionTrack1.lean`](SolutionTrack1.lean) / [`comparator-track1.json`](comparator-track1.json) — Theorem 1.1 and Proposition 3.1.
   - Shard 2 (`track2a`): [`StatementTrack2A.lean`](StatementTrack2A.lean) / [`SolutionTrack2A.lean`](SolutionTrack2A.lean) / [`comparator-track2a.json`](comparator-track2a.json) — Theorem 1.2.
   - Shard 3 (`wall`): [`StatementWall.lean`](StatementWall.lean) / [`SolutionWall.lean`](SolutionWall.lean) / [`comparator-wall.json`](comparator-wall.json) — Theorem 1.3.
3. **[`Gamma1Density/KnownExternalInputs.lean`](Gamma1Density/KnownExternalInputs.lean):** Strictly segregated Table B exports of the four classical prerequisites formalized from Mathlib for completeness (Stepanov–Harcos Weil, Montgomery–Vaughan ALS, Atkin–Lehner–Li & Petersson $k \ge 2$, and zero-Deligne explicit formula).
4. **[`VerifyAxioms.lean`](VerifyAxioms.lean):** Prints the exact axiom list for every Table A and Table B theorem.

## Local Reproduction Commands

```bash
cd lean
lake exe cache get
lake build --wfail
lake env lean VerifyAxioms.lean
for mod in SolutionTrack1 SolutionTrack2A SolutionWall Headline Solution; do
  lake env leanchecker "$mod"
  lake env leanchecker-paranoid "$mod"
done
```

On Linux with `bubblewrap` (`bwrap`), the five-kernel three-language verification workflow (`.github/workflows/verify.yml`) additionally runs `lake comparator` (`C++` Lean kernel + Rust `nanoda_bin`), Rust `con-ron --verified`, Lean `con-leche --verified`, and `digama0/lean4lean --fresh Solution`.

## Licensing and Third-Party Attribution

Original Lean 4 modules in `lean/Gamma1Density/`, `lean/Foundations/`, and the top-level specification/solution files are licensed under the MIT License (`../LICENSE`). Ported third-party Apache-2.0 prerequisite modules (`lean/FormalMath/`, `lean/OpenAI/`, `lean/Foundations/LibGL2/FundamentalDomainVolume.lean`, and the nine Stepanov–Harcos Weil modules under `lean/Foundations/LibGL2/StepanovWeil/`) retain their original copyright notices and Apache-2.0 SPDX headers; see [`NOTICE`](NOTICE) and [`../LICENSE-APACHE`](../LICENSE-APACHE).
