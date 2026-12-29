# Triangle Codes of Graphs: Exact Values on Seven and Eight Vertices, and the Dual Problem on $n$ Vertices

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization of exact triangle-code and odd-cycle-code capacities of graphs, the quantities $M_F(n)$ and $D_F(n)$ defined by Alon, Gujgiczer, Körner, Milojević and Simonyi:

1. **Exact values at $n = 7, 8$ (`paper_values`):** $M_{K_3}(7) = M_{C_{\mathrm{odd}}}(7) = 512 = 2^9$ and $M_{K_3}(8) = M_{C_{\mathrm{odd}}}(8) = 4096 = 2^{12}$, attained by explicit $\mathbb{F}_2$-linear triangle codes. This extends the equality $M_{K_3}(n) = 2^{\binom{n}{2} - \lfloor n^2/4 \rfloor}$ through $n = 8$.
2. **The dual problem for every $n$ (`paper_dual`, with `paper_compression`, `paper_zykov`, `paper_deletion` and `paper_cor_lemma1`):** $D_{K_3}(n) = D_{C_{\mathrm{odd}}}(n) = 2^{\lfloor n^2/4 \rfloor}$ for every $n \ge 0$, via downward compression, Zykov symmetrization and vertex deletion.
3. **Linear families in the dual problem (`paper_lindual`, `paper_lindual_n3`):** every linear triangle-free graph family $S$ on $n$ vertices has $\dim S \le \lfloor n^2/4 \rfloor$; for $n \ne 3$, equality holds exactly for the subgraph spaces of balanced complete bipartite graphs, and the four extremal families at $n = 3$ are classified.
4. **Symmetries that bound-attaining codes do not have (`paper_symmetry`, with `paper_complement`, `paper_orbit` and `no_perm_with_forbidden_pow_n7`):** calling a linear triangle code *bound-attaining* (termed *optimal* in the companion paper) when it achieves the bipartite upper bound $\dim V = \binom{n}{2} - \lfloor n^2/4 \rfloor$, no bound-attaining linear triangle code is invariant under a transposition ($n \ge 5$), a 3-cycle ($n \ge 6$) or a product of two disjoint transpositions (odd $n \ge 7$).
5. **Two codes on eight vertices (`paper_two_codes`, `paper_weights`):** two non-isomorphic bound-attaining (dimension-12) linear triangle codes on 8 vertices, both invariant under the same order-7 permutation, separated by their numbers of weight-4 members (7 and 0).

## Coverage

The [companion paper](https://mathdiscoveries.org/results/alon-korner-triangle-free-code-capacity) states and proves 17 numbered claims. This package's Palomar comparison exposes 18 compared theorems in `Challenge.lean`, `Solution.lean` and `comparator.json`, namespace `TriangleFreeCodeCapChallenge`:

| Paper claim | Compared theorem |
|---|---|
| Theorem 1 | `paper_values` |
| Theorem 2 | `paper_dual` |
| Theorem 3 | `paper_lindual`; its $n = 3$ case `paper_lindual_n3` |
| Theorem 4 | `paper_symmetry` |
| Theorem 5 | `paper_two_codes` |
| Proposition 7 | `paper_upper` |
| Proposition 8 | `paper_small` |
| Lemma 9 | `paper_compression` |
| Lemma 10 | `paper_zykov` |
| Lemma 11 | `paper_deletion` |
| Corollary 12 | `paper_cor_lemma1` |
| Lemma 13 | `paper_complement` |
| Lemma 14 | `paper_orbit` |
| Proposition 15 | `no_perm_with_forbidden_pow_n7` |
| Proposition 16 | `paper_symmetric_seven` |
| Proposition 17 | `paper_seven_types` |
| Proposition 18 | `paper_weights` |

So all 17 of the paper's 17 numbered claims are compared in Lean in full, including all 5 of its 5 main theorems. For Proposition 17 (the cycle types of permutations of 7 vertices that leave some bound-attaining, i.e., dimension-9, linear triangle code invariant) the paper and the Lean proof in `TriangleFreeCodeCap/SevenTypes.lean` split the graph space under the 7-cycle, and the kernel checks the 1,584 plane-line pairs that remain. The paper's replay script excludes 4,089 of the 10,660 submodules in groups and tests the other 6,571 individually. Whether $M_{K_3}(n) = 2^{\binom{n}{2} - \lfloor n^2/4 \rfloor}$ holds for $n \ge 9$ is open and not claimed here.

All 18 compared theorems in `Solution.lean` and the audited `TriangleFreeCodeCap` library are proved with zero `sorry`, zero `native_decide`, and only the standard axioms `propext`, `Classical.choice` and `Quot.sound` (`Challenge.lean` intentionally holds 18 Palomar Comparator `sorry` specification placeholders); `comparator.json` permits only these three.

AI systems generated and checked this work. No human mathematician has yet refereed the proof.

## Build & Verify

```bash
lake build Challenge Solution TriangleFreeCodeCap
lake env lean TriangleFreeCodeCap/Verify.lean
```

`lean-toolchain` pins Lean 4 to `v4.35.0` and `lakefile.toml` pins Mathlib to `v4.35.0`. The package does not bundle the external Palomar Comparator binary. For Comparator comparison of `Solution.lean` against `Challenge.lean`, see the pinned workflow in `.github/workflows/palomar-preflight.yml`.

`TriangleFreeCodeCap/Verify.lean` prints the axioms of 351 explicitly queried declarations across the eight core modules, including the 3 public theorems of `SevenTypes.lean` and excluding `Sanity.lean` and `SanityGraphs.lean`. The reported axiom sets reflect transitive dependencies, including helpers without separate queries. The module docstring in `Verify.lean` is preserved verbatim from the pinned Lean kernel receipt. Each line must list only `propext`, `Classical.choice` and `Quot.sound`. The library modules are described in `TriangleFreeCodeCap/README.md`.

## Prior Work and Antecedents

- **Noga Alon, Anna Gujgiczer, János Körner, Aleksa Milojević, and Gábor Simonyi**, *"Structured codes of graphs"* (SIAM J. Discrete Math. 37 (2023), 379-403; `https://arxiv.org/abs/2202.06810`) — Cited statements checked in arXiv:2202.06810v3. Introduces $M_F(n)$ and $D_F(n)$, proves the bipartite upper bound (their Proposition 9), establishes $M_{K_3}(n)$ for $3 \le n \le 6$ and $M_{C_{\mathrm{odd}}}(7) = 2^9$, and poses Problem 4 on equality for larger $n$.
- **Noga Alon**, *"Graph-codes: questions, results and methods"* (Jpn. J. Math. 21 (2026), 1-20; `https://doi.org/10.1007/s11537-026-2536-1`) — Survey noting that determining exact maximum graph-code sizes remains open even for triangles (author's copy read in full; metadata and abstract of the published version verified on the publisher page, its body is paywalled).
- **B. Bai, Y. Gao, J. Ma, and Y. Wu**, *"Phase transitions of structured codes of graphs"* (`https://arxiv.org/abs/2307.08266`, 2023) — Cited statements checked in arXiv:2307.08266v1; asymptotic rate results for structured graph codes.
- **József Balogh**, *"A remark on the number of edge colorings of graphs"* (European J. Combin. 27 (2006), 565-573; `https://doi.org/10.1016/j.ejc.2004.12.004`) — For sufficiently large $n$, Balogh's bound for two-colorings avoiding a fixed nonmonochromatic clique pattern, as quoted in Gupta, Pehova, Powierski and Staden, Section 1.2, implies $D_{K_3}(n) \le 2^{\lfloor n^2/4 \rfloor}$. `paper_dual` extends this consequence independently to every natural $n$. Only the original abstract was read. The article body was paywalled.
- **L. Beers and M. B. Botnan**, *"Extremal Betti numbers and persistence in flag complexes"* (`https://arxiv.org/abs/2502.21294`, 2025) — Cited statements checked in arXiv:2502.21294v1; extremal Betti numbers of flag complexes. They note that their Theorem 10 follows from Theorem 3.4 of Kozlov, and prove it by adapting an argument of Adamaszek.
- **Pranshu Gupta, Yani Pehova, Emil Powierski, and Katherine Staden**, *"A framework for the generalised Erdős-Rothschild problem and a resolution of the dichromatic triangle case"* (`https://arxiv.org/abs/2502.12291`, 2025) — Cited statements checked in arXiv:2502.12291v1. Section 1.2 of this survey of the generalised Erdős-Rothschild problem gives Balogh's forbidden-pattern bound. The survey also discusses Zykov symmetrisation.
- **C. Hoppen, H. Lefmann, and D. R. Schmidt**, *"Edge-colorings avoiding patterns in a triangle"* (`https://arxiv.org/abs/2209.06991`, 2022) — Cited statements checked in arXiv:2209.06991v1; pattern-avoiding edge-colorings for large $n$.
- **Dmitry N. Kozlov**, *"Convex hulls of $f$- and $\beta$-vectors"* (Discrete Comput. Geom. 18 (1997), 421-431; `https://doi.org/10.1007/PL00009326`) — Cited statement checked in the journal PDF; Theorem 3.4 on convex hulls of $\beta$-vectors of flag complexes.
- **Willem Mantel**, *"Vraagstuk XXVIII"* (Wiskundige Opgaven 10 (1907), 60-61; JFM 38.0270.01; `https://zbmath.org/2643703`) — zbMATH Open record checked (original print not read); sharp triangle-free edge bound $\lfloor n^2/4 \rfloor$ and balanced complete bipartite equality case, as quoted in Zhao, Theorem 1.1.1 and Remark 1.1.2, invoked in Theorem 3 (self-contained proof formalized in `LinearDual.lean`).
- **Yufei Zhao**, *"Graph Theory and Additive Combinatorics: Exploring Structure and Randomness"* (Cambridge University Press, 2023, `https://doi.org/10.1017/9781009310956`) — [Theorem 1.1.1 and Remark 1.1.2 in the author's version](https://yufeizhao.com/gtacbook/gtacbook.pdf#page=28) give the bound and equality case proved in `LinearDual.lean`.
- **S. Norin and Y. R. Sun**, *"Triangle-independent sets vs. cuts"* (`https://arxiv.org/abs/1602.04370`, 2016) — Cited statements checked in arXiv:1602.04370v1; triangle-independent edge sets.
- **O. Pikhurko, K. Staden, and Z. B. Yilma**, *"The Erdős-Rothschild problem on edge-colourings with forbidden monochromatic cliques"* (Math. Proc. Cambridge Philos. Soc. 163 (2017), 341-356; `https://arxiv.org/abs/1605.05074`) — Cited statements checked in arXiv:1605.05074v2; Zykov symmetrisation with product decomposition.
- **Leo Versteegen**, *"Upper bounds for linear graph codes"* (`https://arxiv.org/abs/2310.19891`, 2023/2024) — Cited statements checked in arXiv:2310.19891v2; upper bounds and comparisons for linear vs. general graph codes.
- Michal Adamaszek, "Extremal problems related to Betti numbers of flag complexes" ([arXiv:1109.4775](https://arxiv.org/abs/1109.4775)).
- Fabricio S. Benevides, Carlos Hoppen, Rudini Menezes Sampaio, "Edge-colorings of graphs avoiding complete graphs with a prescribed coloring" ([arXiv:1605.08013](https://arxiv.org/abs/1605.08013)).
- Noga Alon, "Graph-codes" ([arXiv:2301.13305](https://arxiv.org/abs/2301.13305)).

## Links

- Companion paper: https://mathdiscoveries.org/results/alon-korner-triangle-free-code-capacity
- License: Apache-2.0

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
