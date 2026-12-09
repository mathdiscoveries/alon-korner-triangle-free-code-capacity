# Triangle Codes of Graphs: Exact Values on Seven and Eight Vertices, and the Dual Problem on $n$ Vertices

Unconditional pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization establishing all **5 of 5 main results (100%)** and **16 of 17 all numbered claims (94%)** of the companion Draft 2 preprint:

1. **Exact triangle & odd-cycle code capacities at $n = 7, 8$ (`paper_values`):** $M_{K_3}(7) = M_{C_{\mathrm{odd}}}(7) = 512 = 2^9$ and $M_{K_3}(8) = M_{C_{\mathrm{odd}}}(8) = 4096 = 2^{12}$ via explicit $\mathbb{F}_2$-linear triangle codes (extending the equality range with $2^{\binom{n}{2}-\lfloor n^2/4\rfloor}$ from Alon–Gujgiczer–Körner–Milojević–Simonyi, *SIDMA* 2023, through $n = 8$; $n \ge 9$ stays open).
2. **Exact all-$n$ dual capacities (`paper_dual`, `paper_compression`, `paper_zykov`, `paper_deletion`, `paper_cor_lemma1`):** $D_{K_3}(n) = D_{C_{\mathrm{odd}}}(n) = 2^{\lfloor n^2/4\rfloor}$ for every $n \ge 0$, proved in pure natural-number arithmetic via Kleitman compression, Zykov symmetrization, and vertex deletion.
3. **Extremal linear dual uniqueness (`paper_lindual`, `paper_lindual_n3`):** Every linear triangle-free graph family $S$ on $n$ vertices has $\dim S \le \lfloor n^2/4\rfloor$, with equality for $n \ne 3$ if and only if $S$ consists of all subgraphs of a balanced complete bipartite graph (plus the exact 4-family classification at $n = 3$).
4. **All-$n$ symmetry obstructions (`paper_symmetry`, `paper_complement`, `paper_orbit`):** No optimal linear triangle code is invariant under a transposition ($n \ge 5$), a $3$-cycle ($n \ge 6$), or a double transposition (odd $n \ge 7$).
5. **Non-uniqueness at $n = 8$ (`paper_two_codes`, `paper_weights`):** Two non-isomorphic optimal linear triangle codes on $8$ vertices sharing an order-$7$ automorphism, separated by their weight-$4$ counts ($7$ vs $0$).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page & working paper:** https://mathdiscoveries.org/results/alon-korner-triangle-free-code-capacity
- **Repository:** https://github.com/mathdiscoveries/alon-korner-triangle-free-code-capacity
- **License:** Apache-2.0
- **Coverage:** **5 of 5 main results (100%)** · **5 of 5 abstract claims (100%)** · **16 of 17 all numbered claims (94%)** in pure-kernel Lean 4 (`341/341` declarations audited with `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only); **1** supporting claim (`Proposition prop:seventypes`, 7-cycle symmetry exclusion at $n = 7$ over $10{,}660$ submodules) remains certificate-only in `recompute.py`; **0** claims remain written-only.

## Build and Verify

```bash
lake build
lake env lean TriangleFreeCodeCap/VerifyDraft2.lean
```

## Prior Work and Antecedents

- **Noga Alon, Anna Gujgiczer, János Körner, Aleksa Milojević, Gábor Simonyi**, *"Structured codes of graphs"* ([arXiv:2202.06810](https://arxiv.org/abs/2202.06810)) — Read in full as arXiv:2202.06810v3 (journal version numbering not compared). Introduces M_F(n) and D_F(n), proves Lemma 1 and Proposition 9 (bipartite upper bound), establishes M_{K_3}(n) for 3 <= n <= 6 and M_{C_odd}(7) = 2^9, and poses Problem 4 on equality for larger n.
- **József Balogh**, *"A remark on the number of edge colorings of graphs"* ([doi:10.1016/j.ejc.2004.12.004](https://doi.org/10.1016/j.ejc.2004.12.004)) — Abstract and secondary description read; full article unread [to check]. Implies the dual bound I(G) <= 2^{floor(n^2/4)} for sufficiently large n; our Lean proof establishes it unconditionally for every n >= 0.
- **Lies Beers, Magnus Bakke Botnan**, *"Extremal Betti numbers and persistence in flag complexes"* ([arXiv:2502.21294](https://arxiv.org/abs/2502.21294)) — Partially read (Sections 1, 3 through Theorem 10, parts of Section 6) [to check]. Bounds the first Betti number of flag complexes on n vertices by floor(n^2/4); our Lean library proves the graph-family linear dual bound and n != 3 uniqueness directly via Mantel's theorem.
- **Willem Mantel**, *"Vraagstuk XXVIII"* ([https://zbmath.org/2643703](https://zbmath.org/2643703)) — Historical reference unread in print [to check]. Mantel's theorem and its exact balanced-bipartite equality case are proved self-contained inside TriangleFreeCodeCap/LinearDual.lean.
- **Noga Alon**, *"Graph-codes: questions, results and methods"* ([doi:10.1007/s11537-026-2536-1](https://doi.org/10.1007/s11537-026-2536-1)) — Author's copy, local-properties section only [to check]. Notes exact graph-code sizes remain open even for triangles.
- **Bo Bai, Yu Gao, Jie Ma, Yuze Wu**, *"Phase transitions of structured codes of graphs"* ([arXiv:2307.08266](https://arxiv.org/abs/2307.08266)) — Introduction and Section 2 only [to check]. Asymptotic results on structured graph codes.

## Provenance and Review Status

Generated and checked by AI systems built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
