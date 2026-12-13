# Primary-Source Verification Log (`REFERENCES.md`)

Every bibliographic entry in [`paper/references.bib`](paper/references.bib) was checked directly against primary sources, Crossref metadata, and arXiv (`math.NT`) on 2026-12-14 (UTC).

## 3-Channel Prior-Art Sweep Summary (2026-12-14 UTC)

- **arXiv (`math.NT`):** Verified that Arijit Paul's preprint [`arXiv:2512.20066v2`](https://arxiv.org/abs/2512.20066) (20 May 2026) is the latest version for the fixed prime $q$, odd-weight $k \ge 3$ GRH harmonic $\Gamma_1(q)$ one-level density to $(-8/3, 8/3)$. No prior preprint establishes unconditional dyadic-level $q$ unitary one-level density to $(-3, 3)$ across all weights $k \ge 2$ via reduced-fraction Parseval and the additive large sieve, or machine-verifies such a family density theorem from Mathlib.
- **Crossref / OpenAlex:** Verified publication status, DOIs, print years, volumes, and page ranges for every cited journal article and monograph below (including the 2025 journal publication of Devin–Fiorilli–Södergren in *Algebra & Number Theory* 19(8), 1621–1635).
- **Zenodo & Lean 4 / Mathlib:** Confirmed no overlapping Zenodo preprint or Lean 4 formalization exists for $\Gamma_1(q)$ low-lying zero density.

## Verified Citation Table

| BibTeX Key | Citation & Live Verification | Role in Manuscript |
| :--- | :--- | :--- |
| `KatzSarnak1999` | N. M. Katz and P. Sarnak, *Zeroes of zeta functions and symmetry*, Bull. Amer. Math. Soc. **36** (1999), no. 1, 1–26 (`10.1090/S0273-0979-99-00766-1`). Crossref verified. | Unitary symmetry-type philosophy and one-level / $n$-level density predictions. |
| `IwaniecLuoSarnak2000` | H. Iwaniec, W. Luo, and P. Sarnak, *Low lying zeros of families of* $L$-*functions*, Publ. Math. IHÉS **91** (2000), 55–131 (`10.1007/BF02698741`). Crossref verified. | Foundational GL(2) low-lying zero framework and $(-2, 2)$ benchmark. |
| `Paul2026` | A. Paul, *One-level density of zeros of* $\Gamma_1(q)$ $L$-*functions*, arXiv:2512.20066v2 (20 May 2026). Primary text inspected (Sections 1–5, Theorem 1.1, Corollary 1.2, Lemmas 2.1–2.5). | Direct benchmark: fixed prime $q$, odd $k \ge 3$, GRH $(-8/3, 8/3)$ support and 62.5% non-vanishing. |
| `ChandeeKlingerLoganLi2022` | V. Chandee, K. Klinger-Logan, and X. Li, *Pair correlation of zeros of* $\Gamma_1(q)$ $L$-*functions*, Math. Z. **302** (2022), no. 1, 219–258 (`10.1007/s00209-022-03034-3`). Crossref verified. | Prior $\Gamma_1(q)$ pair-correlation background. |
| `ChandeeLee2020` | V. Chandee and Y. Lee, $n$-*level density of the low-lying zeros of primitive Dirichlet* $L$-*functions*, Adv. Math. **369** (2020), 107185 (`10.1016/j.aim.2020.107185`). Crossref verified. | Unitary $n$-level density context for primitive character families. |
| `DrappeauPrattRadziwill2023` | S. Drappeau, K. Pratt, and M. Radziwiłł, *One-level density estimates for Dirichlet* $L$-*functions with extended support*, Algebra & Number Theory **17** (2023), no. 4, 805–830 (`10.2140/ant.2023.17.805`). Crossref verified. | Unconditional dyadic-level $q$ unitary GL(1) benchmark past $(-2, 2)$. |
| `FiorilliMiller2015` | D. Fiorilli and S. J. Miller, *Surpassing the ratios conjecture in the 1-level density of Dirichlet* $L$-*functions*, Algebra & Number Theory **9** (2015), no. 1, 13–52 (`10.2140/ant.2015.9.13`). Crossref verified. | Dyadic-level $q$ averaging comparison in unitary families. |
| `DevinFiorilliSodergren2025` | L. Devin, D. Fiorilli, and A. Södergren, *Extending the unconditional support in an Iwaniec–Luo–Sarnak family*, Algebra & Number Theory **19** (2025), no. 8, 1621–1635 (`10.2140/ant.2025.19.1621`). Crossref verified. | Recent unconditional support extension in GL(2) families. |
| `HughesRudnick2003` | C. P. Hughes and Z. Rudnick, *Linear statistics of low-lying zeros of* $L$-*functions*, Q. J. Math. **54** (2003), no. 3, 309–333 (`10.1093/qmath/hag021`). Crossref verified. | Classical $(-2, 2)$ unitary one-level density benchmark. |
| `IwaniecLi2007` | H. Iwaniec and X. Li, *The orthogonality of Hecke eigenvalues*, Compositio Math. **143** (2007), no. 3, 541–565 (`10.1112/S0010437X07002679`). Crossref verified. | Nebentypus Petersson trace formula framework. |
| `MontgomeryVaughan1974` | H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London Math. Soc. **s2-8** (1974), no. 1, 73–82 (`10.1112/jlms/s2-8.1.73`). Crossref verified. | Classical additive large sieve (formalized in Table B). |
| `AtkinLi1978` | A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of* $W$-*operators*, Invent. Math. **48** (1978), no. 3, 221–243 (`10.1007/BF01390245`). Crossref verified. | Oldform vanishing for primitive nebentypus characters (formalized in Table B). |
| `Weil1948` | A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. **34** (1948), no. 5, 204–207 (`10.1073/pnas.34.5.204`). Crossref verified. | Kloosterman sum bound (formalized via Stepanov's elementary method in Table B). |
| `Stepanov1972` | S. A. Stepanov, *An elementary proof of the Hasse–Weil theorem for hyperelliptic curves*, J. Number Theory **4** (1972), no. 2, 118–143 (`10.1016/0022-314X(72)90059-5`). Crossref verified. | Elementary polynomial method behind the formalized Weil bound in Table B. |
| `CarneiroChirreMilinovich2022` | E. Carneiro, A. Chirre, and M. B. Milinovich, *Hilbert spaces and low-lying zeros of* $L$-*functions*, Adv. Math. **410** (2022), 108748 (`10.1016/j.aim.2022.108748`). Crossref verified. | Context for conditional central non-vanishing applications. |
| `Iwaniec1997` | H. Iwaniec, *Topics in Classical Automorphic Forms*, AMS GSM **17** (1997) (`10.1090/gsm/017`). Crossref verified. | Standard reference for Hecke $s$-continuation of weight-2 Petersson trace formula. |
| `IwaniecKowalski2004` | H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. **53** (2004) (`10.1090/coll/053`). Crossref verified. | Standard reference for explicit formulas and analytic conductor normalizations. |
| `Watson1944` | G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge Univ. Press (1944). Primary edition verified. | Bessel $J_{k-1}$ power series and Weber–Schafheitlin integral identities. |
