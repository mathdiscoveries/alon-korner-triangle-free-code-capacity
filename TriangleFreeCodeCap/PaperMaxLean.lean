module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import TriangleFreeCodeCap.PaperDraft1
public import TriangleFreeCodeCap.LinearDual
public import TriangleFreeCodeCap.DualCapacity

/-!
# Full 5/5 Max-Lean Statements (`TriangleFreeCodeCap.PaperMaxLean`)

Additive umbrella module re-exporting all 3/5 Lean statements from `PaperDraft1` together with
unconditional pure-kernel Lean 4 proofs of the remaining 2/5 main results (`thm:dual`,
`thm:lindual`) and all 4 supporting dual lemmas/corollaries (`lem:compression`, `lem:zykov`,
`lem:deletion`, `cor:lemma1`), plus the exact `n = 3` linear dual classification.

None of the pinned Draft 1 files (`TriangleFreeCodeCap.lean`, `Basic.lean`, `SymmetryNoGo.lean`,
`Witnesses.lean`, `PaperDraft1.lean`) are modified.
-/

@[expose] public section

namespace TriangleFreeCodeCap

/-- A bipartition `P` of `Fin n` has `⌊n^2 / 4⌋` cross edges if and only if `P` is balanced. -/
lemma card_crossEdges_eq_sq_div_four_iff_isBalancedPart {n : ℕ} (P : Fin n → Bool) :
    (crossEdges P).card = n ^ 2 / 4 ↔ IsBalancedPart P := by
  constructor
  · intro h
    rw [card_crossEdges_eq] at h
    exact eq_half_or_half_of_mul_eq_sq_div_four (card_filter_true_add_false P) h
  · exact card_crossEdges_of_balanced

/-- **Theorem `thm:dual`:** `D_{K_3}(n) = D_{C_odd}(n) = 2^{⌊n^2 / 4⌋}` for every `n : ℕ`. -/
theorem paper_dual (n : ℕ) :
    D_K3 n = 2 ^ (n ^ 2 / 4) ∧ D_Codd n = 2 ^ (n ^ 2 / 4) :=
  ⟨D_K3_eq n, D_Codd_eq n⟩

/-- **Theorem `thm:lindual`:** Every linear triangle-free family `S` on `Fin n` has
`dim S ≤ ⌊n^2 / 4⌋`, and for `n ≠ 3` equality holds if and only if `S` is the family of all
subgraphs of a balanced complete bipartite graph on `Fin n`. -/
theorem paper_lindual (n : ℕ) (S : Submodule (ZMod 2) (Graph n))
    (hS : IsLinearTriangleFreeFamily S) :
    Module.finrank (ZMod 2) S ≤ n ^ 2 / 4 ∧
    (n ≠ 3 → (Module.finrank (ZMod 2) S = n ^ 2 / 4 ↔
      ∃ P : Fin n → Bool, IsBalancedPart P ∧ S = supportSubspace (crossEdges P))) :=
  ⟨finrank_le_of_isLinearTriangleFreeFamily hS,
    fun hn3 => linearDual_extremal_iff_ne_three hn3 hS⟩

/-- **Exact `n = 3` classification (Remark `rem:scope` & Section `ssec:lindual`):**
At `n = 3`, the extremal linear triangle-free families of dimension `2` are precisely the
balanced bipartite subgraph spaces (the subgraphs of the paths with two edges, each triangle-free
of dimension `2`) together with the distinct subspace `evenWeightSubspace 3` of all even-weight
graphs on 3 vertices, and there are exactly four of them. -/
theorem paper_lindual_n3 :
    (∀ S : Submodule (ZMod 2) (Graph 3), IsLinearTriangleFreeFamily S →
      (Module.finrank (ZMod 2) S = 2 ↔
        (∃ P : Fin 3 → Bool, IsBalancedPart P ∧ S = supportSubspace (crossEdges P)) ∨
        S = evenWeightSubspace 3)) ∧
    (∀ P : Fin 3 → Bool, IsBalancedPart P →
      IsLinearTriangleFreeFamily (supportSubspace (crossEdges P)) ∧
      Module.finrank (ZMod 2) (supportSubspace (crossEdges P)) = 2) ∧
    IsLinearTriangleFreeFamily (evenWeightSubspace 3) ∧
    Module.finrank (ZMod 2) (evenWeightSubspace 3) = 2 ∧
    (∀ P : Fin 3 → Bool, IsBalancedPart P →
      evenWeightSubspace 3 ≠ supportSubspace (crossEdges P)) ∧
    {S : Submodule (ZMod 2) (Graph 3) |
      IsLinearTriangleFreeFamily S ∧ Module.finrank (ZMod 2) S = 2}.ncard = 4 :=
  ⟨fun _ hS => linearDual_extremal_n3_iff hS,
    fun P hbal => ⟨crossSubspace_isLinearTriangleFree P, finrank_crossSubspace_three hbal⟩,
    evenWeightSubspace_three_isLinearTriangleFree,
    finrank_evenWeightSubspace_three,
    evenWeightSubspace_three_ne_crossSubspace,
    ncard_linearTriangleFree_dim_two_three⟩

/-- **Lemma `lem:compression`:** For every `n : ℕ`, `D_{K_3}(n) = max_G I(G)`. -/
theorem paper_compression (n : ℕ) :
    D_K3 n = Finset.univ.sup (triIndepCount (n := n)) :=
  D_K3_eq_sup_triIndepCount n

/-- **Lemma `lem:zykov`:** For every `n : ℕ`, some complete multipartite graph on `Fin n`
attains `max_G I(G)`. -/
theorem paper_zykov (n : ℕ) :
    ∃ G : Graph n, IsCompleteMultipartite G ∧
      ∀ H : Graph n, triIndepCount H ≤ triIndepCount G :=
  exists_completeMultipartite_max_triIndepCount n

/-- **Lemma `lem:deletion`:** For every complete multipartite graph `G` on `m + 1` vertices and
every vertex `v`, `I(G) ≤ (1 + ∑ Q ∈ (parts G).erase (partOf G v), (2 ^ Q.card - 1)) * I(G - v)`. -/
theorem paper_deletion {m : ℕ} {G : Graph (m + 1)} (hcm : IsCompleteMultipartite G)
    (v : Fin (m + 1)) :
    triIndepCount G ≤
      (1 + ∑ Q ∈ (parts G).erase (partOf G v), (2 ^ Q.card - 1)) * triIndepCount (delVert G v) :=
  triIndepCount_le_deletion hcm v

/-- **Corollary `cor:lemma1`:** Alon et al.'s Lemma 1 inequality `M_F(n) * D_F(n) ≤ 2 ^ C(n, 2)`
is equivalent to `M_F(n) ≤ 2 ^ (C(n, 2) - ⌊n^2 / 4⌋)` for all `n : ℕ` (`F ∈ {K_3, C_odd}`),
and holds with exact equality for `3 ≤ n ≤ 8`. -/
theorem paper_cor_lemma1 :
    (∀ n : ℕ,
      M_K3 n * D_K3 n ≤ 2 ^ n.choose 2 ∧
      M_Codd n * D_Codd n ≤ 2 ^ n.choose 2 ∧
      (M_K3 n * D_K3 n ≤ 2 ^ n.choose 2 ↔ M_K3 n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4)) ∧
      (M_Codd n * D_Codd n ≤ 2 ^ n.choose 2 ↔ M_Codd n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4))) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 8 →
      M_K3 n * D_K3 n = 2 ^ n.choose 2 ∧ M_Codd n * D_Codd n = 2 ^ n.choose 2) := by
  refine ⟨fun n => ⟨M_K3_mul_D_K3_le n, M_Codd_mul_D_Codd_le n,
    lemma1_iff_bipartiteBound_K3 n, lemma1_iff_bipartiteBound_Codd n⟩, ?_⟩
  intro n hn3 hn8
  have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [M_K3_three, M_Codd_three, D_K3_eq, D_Codd_eq]; decide
  · rw [M_K3_four, M_Codd_four, D_K3_eq, D_Codd_eq]; decide
  · rw [M_K3_five, M_Codd_five, D_K3_eq, D_Codd_eq]; decide
  · rw [M_K3_six, M_Codd_six, D_K3_eq, D_Codd_eq]; decide
  · rw [M_K3_seven, M_Codd_seven, D_K3_eq, D_Codd_eq]; decide
  · rw [M_K3_eight, M_Codd_eight, D_K3_eq, D_Codd_eq]; decide

/-- **Proposition `prop:weights` (with explicit order-7 symmetry):** Existential statement: there
exists an order-7 permutation `π` of `Fin 8` and a `π`-invariant optimal linear triangle code `V`
on 8 vertices containing `K_8`, consisting exclusively of even-weight graphs, and having exact
weight distribution `(1, 0, 7, 14, 105, 336, 847, 1476, 847, 336, 105, 14, 7, 0, 1)` on even
weights `0, 2, ..., 28`. The proof instantiates the witness with `perm8_c7` and `code8_c7`; for
properties proved directly for the named code `code8_c7`, see `code8_c7_optimal`,
`code8_c7_invariant`, `completeGraph_mem_code8_c7`, `code8_c7_all_even_weights`, and
`weightCount_code8_c7`. -/
theorem paper_weights_sym :
    ∃ (π : Equiv.Perm (Fin 8)) (V : Submodule (ZMod 2) (Graph 8)),
      orderOf π = 7 ∧ IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V ∧
      completeGraph 8 ∈ V ∧ (∀ G ∈ V, Even (graphWeight G)) ∧
      weightCount V 0 = 1 ∧ weightCount V 2 = 0 ∧ weightCount V 4 = 7 ∧
      weightCount V 6 = 14 ∧ weightCount V 8 = 105 ∧ weightCount V 10 = 336 ∧
      weightCount V 12 = 847 ∧ weightCount V 14 = 1476 ∧ weightCount V 16 = 847 ∧
      weightCount V 18 = 336 ∧ weightCount V 20 = 105 ∧ weightCount V 22 = 14 ∧
      weightCount V 24 = 7 ∧ weightCount V 26 = 0 ∧ weightCount V 28 = 1 := by
  refine ⟨perm8_c7, code8_c7, orderOf_perm8_c7, code8_c7_optimal, code8_c7_invariant,
    completeGraph_mem_code8_c7, fun _ hG => code8_c7_all_even_weights hG, ?_⟩
  simp only [weightCount_code8_c7]
  decide

end TriangleFreeCodeCap
