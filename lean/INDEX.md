# Manuscript-to-Lean 4 Declaration Map (`lean/INDEX.md`)

Every numbered theorem and proposition in [`paper/gl2-gamma1-unconditional-three-level-density.pdf`](../paper/gl2-gamma1-unconditional-three-level-density.pdf) maps 1-to-1 to a verified Lean 4 declaration below, with all four Table A results verified by sharded `lake comparator`. Following strict novelty separation, new main results and substantive technical propositions (**Table A**) are kept completely separate from classical prerequisites formalized from Mathlib for end-to-end completeness (**Table B**).

## Table A — New Main Results & Substantive Technical Propositions

| Paper Ref | Lean 4 Declaration | Shard & Spec / Solution | Mathematical Statement |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1** | `Gamma1Density.Paper.thm1_one_level_density_sigma_three` (and `Gamma1Density.Headline.headline_thm1_one_level_density_sigma_three`) | `comparator-track1.json` (`StatementTrack1.lean` / `SolutionTrack1.lean` / `Headline.lean`) | Unconditional (zero RH, zero GRH, zero Deligne) harmonic $\Gamma_1(q)$ unitary 1-level density to $(-3, 3)$ for all weights $k \ge 2$, together with eventual $\Theta(1)$ harmonic family mass $\ge c_W / 40$. |
| **Theorem 1.2** | `Gamma1Density.Paper.thm2_all_n_als_polytope` (and `Gamma1Density.Headline.headline_thm2_all_n_als_polytope`) | `comparator-track2a.json` (`StatementTrack2A.lean` / `SolutionTrack2A.lean` / `Headline.lean`) | Unconditional all-level ($n \ge 1$) bilinear off-diagonal `Filter.Tendsto ... (nhds 0)` over disjoint dyadic shells on $`\mathcal{R}_n^{\mathrm{ALS}} = \{2\sum \sigma_j - \max_i \sigma_i < 3\}`$ for all weights $k \ge 2$. |
| **Theorem 1.3** | `Gamma1Density.Paper.thm3_near_diagonal_kernel_eval` (and `Gamma1Density.Headline.headline_thm3_near_diagonal_kernel_eval`) | `comparator-wall.json` (`StatementWall.lean` / `SolutionWall.lean` / `Headline.lean`) | Exact prime and prime-square evaluations $A_{M,N}(0; \ell) = \ell + 1$ and $A_{M,N}(0; \ell^2) = 0$ of the $h = 0$ near-diagonal twisted Kloosterman kernel for every prime $\ell \nmid M N (M - N)$. |
| **Proposition 3.1** | `Gamma1Density.Paper.prop_multi_divisor_parseval_and_shell_l2` | `comparator-track1.json` (`StatementTrack1.lean` / `SolutionTrack1.lean`) | Exact divisor-free (zero $\tau(q')$ loss) multi-divisor character-orthogonality Parseval identity on $(\mathbb{Z}/q'\mathbb{Z})^{\times}$ and uniform dyadic-shell $\ell^2$ bound $`L_2(W, Q') \le 2 \sum_q \lVert W(q) \rVert^2`$. |

## Table B — Known / Classical Prerequisites Formalized from Mathlib for Completeness

*These four bundles formalize classical analytic number theory prerequisites directly from Mathlib so that Table A has zero external axioms or unformalized hypotheses. They are strictly excluded from `Headline.lean`, all `comparator-*.json` shards, and the novel-result count.*

| Paper Ref | Lean 4 Declaration | Module | Classical Result Formalized |
| :--- | :--- | :--- | :--- |
| **Proposition 2.1** (Table B.1) | `Gamma1Density.known_stepanov_harcos_weil` | [`Gamma1Density/KnownExternalInputs.lean`](Gamma1Density/KnownExternalInputs.lean) | Weil Kloosterman bounds $`\lVert S(m, n; p) \rVert \le 2\sqrt{p}`$ and $`\lVert S(m, n; c) \rVert \le \tau(c)\sqrt{\gcd(m, n, c)}\sqrt{c}`$ via Stepanov's elementary method. |
| **Proposition 2.2** (Table B.2) | `Gamma1Density.known_montgomery_vaughan_als` | [`Gamma1Density/KnownExternalInputs.lean`](Gamma1Density/KnownExternalInputs.lean) | Log-free Montgomery–Vaughan Farey additive large sieve ($L + 29 Q'^2$) and uniform $O_k(1)$ Fourier/Mellin $L^1$ separation of $J_{k-1}$ for all $k \ge 2$. |
| **Proposition 2.4** (Table B.3) | `Gamma1Density.known_atkin_lehner_li_and_petersson` | [`Gamma1Density/KnownExternalInputs.lean`](Gamma1Density/KnownExternalInputs.lean) | Atkin–Lehner–Li oldform vanishing for primitive $\chi \bmod q$, orthogonal-basis Petersson trace formula for $k \ge 3$, and Hecke $s$-continued weight-2 Petersson trace formula. |
| **Proposition 2.5** (Table B.4) | `Gamma1Density.known_zero_deligne_explicit_formula` | [`Gamma1Density/KnownExternalInputs.lean`](Gamma1Density/KnownExternalInputs.lean) | Zero-Deligne Landau local zero count $N_f(T, T+1] \le A_0 \log(\lvert T \rvert + 3)$ and nebentypus Weil explicit formula for all $k \ge 2$. |
