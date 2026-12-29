module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import TriangleFreeCodeCap.Basic
public import TriangleFreeCodeCap.LinearDual

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Exact All-`n` Dual Capacity `D_{K_3}(n) = D_{C_odd}(n) = 2^{⌊n^2/4⌋}`

Unconditional pure-kernel Lean 4 formalization of Theorem `thm:dual`, Lemmas `lem:compression`,
`lem:zykov`, `lem:deletion`, and Corollary `cor:lemma1` of the Draft 1 manuscript
`papers/alon-korner-triangle-free-code-capacity/draft1`:

1. **Dual families and capacities (`IsTriangleFreeDiffFamily`, `IsOddCycleFreeDiffFamily`,
   `D_K3`, `D_Codd`):**
   - Lower bound `2 ^ (n ^ 2 / 4) ≤ D_Codd n ≤ D_K3 n` from `supportSubspace (crossEdges (balPart n))`.
   - Alon et al. Lemma 1: `M_K3 n * D_K3 n ≤ 2 ^ n.choose 2` and `M_Codd n * D_Codd n ≤ 2 ^ n.choose 2`.
2. **Triangle-independent sets and Lemma `lem:compression` (`IsTriangleIndep`, `triIndepCount`,
   `D_K3_eq_sup_triIndepCount`):**
   - `I(G) := triIndepCount G` counts subgraphs `S ⊆ G` containing at most one edge of every
     triangle of `G`.
   - Downward compression proves `D_K3 n = Finset.univ.sup triIndepCount` for every `n : ℕ`.
3. **Zykov symmetrization and Lemma `lem:zykov` (`IsCompleteMultipartite`,
   `exists_completeMultipartite_max_triIndepCount`):**
   - Non-adjacent vertex symmetrization satisfies `2 * I(G) ≤ I(G_u) + I(G_v)`.
   - Iterating symmetrization produces a complete multipartite graph maximizing `I(G)`.
4. **Vertex deletion and Lemma `lem:deletion` (`triIndepCount_le_deletion`):**
   - For any complete multipartite graph `G` on `m + 1` vertices and any vertex `v`,
     `I(G) ≤ (1 + ∑ Q ∈ (parts G).erase (partOf G v), (2 ^ Q.card - 1)) * I(delVert G v)`.
5. **Theorem `thm:dual` (`triIndepCount_le_two_pow_sq_div_four`, `D_K3_eq`, `D_Codd_eq`):**
   - Induction on `n` with pure natural-number bounds proves `I(G) ≤ 2 ^ (n ^ 2 / 4)` for every
     `n : ℕ` and `G : Graph n`, hence `D_K3 n = 2 ^ (n ^ 2 / 4)` and `D_Codd n = 2 ^ (n ^ 2 / 4)`.
6. **Corollary `cor:lemma1` (`lemma1_iff_bipartiteBound_K3`, `lemma1_iff_bipartiteBound_Codd`):**
   - For every `n : ℕ`, `M_F(n) * D_F(n) ≤ 2 ^ n.choose 2 ↔ M_F(n) ≤ 2 ^ (n.choose 2 - n ^ 2 / 4)`.
-/

@[expose] public section

namespace TriangleFreeCodeCap

open Finset

/-! ## Section 1: Dual Families, `D_K3`, `D_Codd`, Lower Bound, and Lemma 1 -/

/-- A family of graphs on `Fin n` whose pairwise symmetric differences contain no triangle. -/
def IsTriangleFreeDiffFamily {n : ℕ} (F : Finset (Graph n)) : Prop :=
  ∀ G ∈ F, ∀ H ∈ F, G ≠ H → ¬ HasTriangle (G + H)

/-- A family of graphs on `Fin n` whose pairwise symmetric differences contain no odd cycle. -/
def IsOddCycleFreeDiffFamily {n : ℕ} (F : Finset (Graph n)) : Prop :=
  ∀ G ∈ F, ∀ H ∈ F, G ≠ H → ¬ HasOddCycle (G + H)

lemma isTriangleFreeDiffFamily_of_isOddCycleFreeDiffFamily {n : ℕ} {F : Finset (Graph n)}
    (h : IsOddCycleFreeDiffFamily F) : IsTriangleFreeDiffFamily F :=
  fun G hG H hH hne ht => h G hG H hH hne (hasOddCycle_of_hasTriangle ht)

lemma not_hasTriangle_zero (n : ℕ) : ¬ HasTriangle (0 : Graph n) := by
  rintro ⟨a, b, _, hab, _, eab, _, _⟩
  have h1 : (0 : Graph n) (mkEdge (ne_of_lt hab)) = 1 :=
    (adj_iff_mkEdge (0 : Graph n) (ne_of_lt hab)).mp eab
  exact zero_ne_one h1

lemma adj_symm_iff {n : ℕ} (G : Graph n) (u v : Fin n) : adj G u v ↔ adj G v u :=
  ⟨adj_symm, adj_symm⟩

lemma isTriangleFreeDiffFamily_iff_all {n : ℕ} (F : Finset (Graph n)) :
    IsTriangleFreeDiffFamily F ↔ ∀ G ∈ F, ∀ H ∈ F, ¬ HasTriangle (G + H) := by
  constructor
  · intro h G hG H hH
    by_cases heq : G = H
    · subst heq; rw [graph_add_self]; exact not_hasTriangle_zero n
    · exact h G hG H hH heq
  · intro h G hG H hH _
    exact h G hG H hH

lemma isLinearTriangleFreeFamily_iff_isTriangleFreeDiffFamily {n : ℕ}
    (S : Submodule (ZMod 2) (Graph n)) :
    IsLinearTriangleFreeFamily S ↔ IsTriangleFreeDiffFamily (submoduleFinset S) := by
  constructor
  · intro h G hG H hH _
    exact h (G + H) (S.add_mem (mem_submoduleFinset.mp hG) (mem_submoduleFinset.mp hH))
  · intro h G hG
    by_cases h0 : G = 0
    · subst h0; exact not_hasTriangle_zero n
    · have := h G (mem_submoduleFinset.mpr hG) 0 (mem_submoduleFinset.mpr S.zero_mem) h0
      simpa using this

/-- Exact dual triangle capacity `D_{K_3}(n)`. -/
noncomputable def D_K3 (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun F : Finset (Graph n) => IsTriangleFreeDiffFamily F)
  (Finset.univ.filter (fun F : Finset (Graph n) => IsTriangleFreeDiffFamily F)).sup Finset.card

/-- Exact dual odd-cycle capacity `D_{C_odd}(n)`. -/
noncomputable def D_Codd (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun F : Finset (Graph n) => IsOddCycleFreeDiffFamily F)
  (Finset.univ.filter (fun F : Finset (Graph n) => IsOddCycleFreeDiffFamily F)).sup Finset.card

lemma card_le_D_K3 {n : ℕ} {F : Finset (Graph n)} (hF : IsTriangleFreeDiffFamily F) :
    F.card ≤ D_K3 n := by
  unfold D_K3
  exact Finset.le_sup (f := Finset.card) (by simp [hF])

lemma card_le_D_Codd {n : ℕ} {F : Finset (Graph n)} (hF : IsOddCycleFreeDiffFamily F) :
    F.card ≤ D_Codd n := by
  unfold D_Codd
  exact Finset.le_sup (f := Finset.card) (by simp [hF])

lemma D_Codd_le_D_K3 (n : ℕ) : D_Codd n ≤ D_K3 n := by
  unfold D_Codd D_K3
  apply Finset.sup_mono
  intro F hF
  simp only [mem_filter, mem_univ, true_and] at hF ⊢
  exact isTriangleFreeDiffFamily_of_isOddCycleFreeDiffFamily hF

lemma exists_triangleFreeDiffFamily_card_eq_D_K3 (n : ℕ) :
    ∃ F : Finset (Graph n), IsTriangleFreeDiffFamily F ∧ F.card = D_K3 n := by
  classical
  have hne : (Finset.univ.filter (fun F : Finset (Graph n) => IsTriangleFreeDiffFamily F)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun G hG => (Finset.notMem_empty G hG).elim⟩⟩
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [mem_filter, mem_univ, true_and] at hFmem
  refine ⟨F, hFmem, ?_⟩
  unfold D_K3
  convert hFmax.symm

lemma exists_oddCycleFreeDiffFamily_card_eq_D_Codd (n : ℕ) :
    ∃ F : Finset (Graph n), IsOddCycleFreeDiffFamily F ∧ F.card = D_Codd n := by
  classical
  have hne : (Finset.univ.filter (fun F : Finset (Graph n) => IsOddCycleFreeDiffFamily F)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun G hG => (Finset.notMem_empty G hG).elim⟩⟩
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [mem_filter, mem_univ, true_and] at hFmem
  refine ⟨F, hFmem, ?_⟩
  unfold D_Codd
  convert hFmax.symm

/-- Lower bound `2 ^ ⌊n^2 / 4⌋ ≤ D_{C_odd}(n)` attained by all subgraphs of a balanced
complete bipartite graph. -/
theorem two_pow_le_D_Codd (n : ℕ) : 2 ^ (n ^ 2 / 4) ≤ D_Codd n := by
  let V := supportSubspace (crossEdges (balPart n))
  have hF : IsOddCycleFreeDiffFamily (submoduleFinset V) := by
    intro G hG H hH _
    have hmem : G + H ∈ V := V.add_mem (mem_submoduleFinset.mp hG) (mem_submoduleFinset.mp hH)
    exact not_hasOddCycle_of_isBipartite (isBipartite_of_mem_crossSubspace hmem)
  have hcard : (submoduleFinset V).card = 2 ^ (n ^ 2 / 4) := by
    rw [card_submoduleFinset, finrank_supportSubspace,
      card_crossEdges_of_balanced (isBalancedPart_balPart n)]
  rw [← hcard]
  exact card_le_D_Codd hF

lemma card_graph (n : ℕ) : Fintype.card (Graph n) = 2 ^ n.choose 2 := by
  rw [Fintype.card_fun, ZMod.card, card_UEdge]

/-- **Alon et al. Lemma 1 (for `K_3`):** `M_{K_3}(n) * D_{K_3}(n) ≤ 2 ^ C(n, 2)`. -/
theorem M_K3_mul_D_K3_le (n : ℕ) : M_K3 n * D_K3 n ≤ 2 ^ n.choose 2 := by
  obtain ⟨C, hC, hCcard⟩ := exists_triangleCode_card_eq_M_K3 n
  obtain ⟨D, hD, hDcard⟩ := exists_triangleFreeDiffFamily_card_eq_D_K3 n
  rw [← hCcard, ← hDcard, ← Finset.card_product, ← card_graph n, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun p : Graph n × Graph n => p.1 + p.2)
    (fun _ _ => Finset.mem_univ _) ?_
  intro p hp q hq heq
  rcases mem_product.mp hp with ⟨hp1, hp2⟩
  rcases mem_product.mp hq with ⟨hq1, hq2⟩
  have heq' : p.1 + p.2 = q.1 + q.2 := heq
  have hdiff : p.1 + q.1 = p.2 + q.2 := by
    calc p.1 + q.1 = (p.1 + p.2) + (q.1 + p.2) := by
          ext e
          change p.1 e + q.1 e = (p.1 e + p.2 e) + (q.1 e + p.2 e)
          calc p.1 e + q.1 e = p.1 e + q.1 e + (p.2 e + p.2 e) := by
                rw [zmod2_add_self (p.2 e), add_zero]
            _ = (p.1 e + p.2 e) + (q.1 e + p.2 e) := by ring
      _ = (q.1 + q.2) + (q.1 + p.2) := by rw [heq']
      _ = p.2 + q.2 := by
          ext e
          change (q.1 e + q.2 e) + (q.1 e + p.2 e) = p.2 e + q.2 e
          calc (q.1 e + q.2 e) + (q.1 e + p.2 e) = (q.1 e + q.1 e) + (p.2 e + q.2 e) := by ring
            _ = p.2 e + q.2 e := by rw [zmod2_add_self (q.1 e), zero_add]
  have h1 : p.1 = q.1 := by
    by_contra hne
    have ht : HasTriangle (p.1 + q.1) := hC p.1 hp1 q.1 hq1 hne
    rw [hdiff] at ht
    exact (isTriangleFreeDiffFamily_iff_all D).mp hD p.2 hp2 q.2 hq2 ht
  have h2 : p.2 = q.2 := by
    rw [h1, graph_add_self] at hdiff
    exact (graph_add_eq_zero_iff p.2 q.2).mp hdiff.symm
  exact Prod.ext h1 h2

/-- **Alon et al. Lemma 1 (for `C_odd`):** `M_{C_odd}(n) * D_{C_odd}(n) ≤ 2 ^ C(n, 2)`. -/
theorem M_Codd_mul_D_Codd_le (n : ℕ) : M_Codd n * D_Codd n ≤ 2 ^ n.choose 2 := by
  obtain ⟨C, hC, hCcard⟩ := exists_oddCycleCode_card_eq_M_Codd n
  obtain ⟨D, hD, hDcard⟩ := exists_oddCycleFreeDiffFamily_card_eq_D_Codd n
  rw [← hCcard, ← hDcard, ← Finset.card_product, ← card_graph n, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun p : Graph n × Graph n => p.1 + p.2)
    (fun _ _ => Finset.mem_univ _) ?_
  intro p hp q hq heq
  rcases mem_product.mp hp with ⟨hp1, hp2⟩
  rcases mem_product.mp hq with ⟨hq1, hq2⟩
  have heq' : p.1 + p.2 = q.1 + q.2 := heq
  have hdiff : p.1 + q.1 = p.2 + q.2 := by
    calc p.1 + q.1 = (p.1 + p.2) + (q.1 + p.2) := by
          ext e
          change p.1 e + q.1 e = (p.1 e + p.2 e) + (q.1 e + p.2 e)
          calc p.1 e + q.1 e = p.1 e + q.1 e + (p.2 e + p.2 e) := by
                rw [zmod2_add_self (p.2 e), add_zero]
            _ = (p.1 e + p.2 e) + (q.1 e + p.2 e) := by ring
      _ = (q.1 + q.2) + (q.1 + p.2) := by rw [heq']
      _ = p.2 + q.2 := by
          ext e
          change (q.1 e + q.2 e) + (q.1 e + p.2 e) = p.2 e + q.2 e
          calc (q.1 e + q.2 e) + (q.1 e + p.2 e) = (q.1 e + q.1 e) + (p.2 e + q.2 e) := by ring
            _ = p.2 e + q.2 e := by rw [zmod2_add_self (q.1 e), zero_add]
  have h1 : p.1 = q.1 := by
    by_contra hne
    have ho : HasOddCycle (p.1 + q.1) := hC p.1 hp1 q.1 hq1 hne
    have h2ne : p.2 ≠ q.2 := by
      intro h2eq
      rw [h2eq, graph_add_self] at hdiff
      exact hne ((graph_add_eq_zero_iff p.1 q.1).mp hdiff)
    rw [hdiff] at ho
    exact hD p.2 hp2 q.2 hq2 h2ne ho
  have h2 : p.2 = q.2 := by
    rw [h1, graph_add_self] at hdiff
    exact (graph_add_eq_zero_iff p.2 q.2).mp hdiff.symm
  exact Prod.ext h1 h2

/-! ## Section 2: Triangle-Independent Sets `I(G)` and Lemma `lem:compression` -/

/-- `S` is a subgraph of `G` (every edge of `S` is an edge of `G`). -/
def IsSubgraph {n : ℕ} (S G : Graph n) : Prop :=
  ∀ e : UEdge n, S e = 1 → G e = 1

lemma isSubgraph_iff_edgeSet {n : ℕ} {S G : Graph n} :
    IsSubgraph S G ↔ edgeSet S ⊆ edgeSet G := by
  simp [IsSubgraph, Finset.subset_iff, mem_edgeSet_iff]

lemma isSubgraph_adj {n : ℕ} {S G : Graph n} (h : IsSubgraph S G) {u v : Fin n}
    (hadj : adj S u v) : adj G u v := by
  have hne : u ≠ v := adj_ne hadj
  exact (adj_iff_mkEdge G hne).mpr (h (mkEdge hne) ((adj_iff_mkEdge S hne).mp hadj))

/-- `S` is a triangle-independent subgraph of `G`: `S ⊆ G` and `S` contains at most one edge of
every triangle of `G`. -/
def IsTriangleIndep {n : ℕ} (G S : Graph n) : Prop :=
  IsSubgraph S G ∧
  ∀ a b c : Fin n, adj G a b → adj G b c → adj G a c → ¬ (adj S a b ∧ adj S b c)

/-- The set `ℐ(G)` of all triangle-independent subgraphs of `G`. -/
noncomputable def triIndepFinset {n : ℕ} (G : Graph n) : Finset (Graph n) :=
  letI := Classical.decPred (IsTriangleIndep G)
  Finset.univ.filter (IsTriangleIndep G)

/-- The count `I(G) = |ℐ(G)|` of triangle-independent subgraphs of `G`. -/
noncomputable def triIndepCount {n : ℕ} (G : Graph n) : ℕ :=
  (triIndepFinset G).card

lemma mem_triIndepFinset_iff {n : ℕ} {G S : Graph n} :
    S ∈ triIndepFinset G ↔ IsTriangleIndep G S := by
  simp [triIndepFinset]

lemma isTriangleFreeDiffFamily_triIndepFinset {n : ℕ} (G : Graph n) :
    IsTriangleFreeDiffFamily (triIndepFinset G) := by
  intro S hS S' hS' _ htri
  rcases mem_triIndepFinset_iff.mp hS with ⟨hSG, hSind⟩
  rcases mem_triIndepFinset_iff.mp hS' with ⟨hS'G, hS'ind⟩
  rcases (hasTriangle_iff_unordered (S + S')).mp htri with ⟨a, b, c, hab, hbc, hac⟩
  have hsub_add : IsSubgraph (S + S') G := by
    intro e he
    rcases zmod2_eq_zero_or_one (S e) with h1 | h1
    · rcases zmod2_eq_zero_or_one (S' e) with h2 | h2
      · exfalso; change S e + S' e = 1 at he; rw [h1, h2] at he; exact zero_ne_one he
      · exact hS'G e h2
    · exact hSG e h1
  have habG : adj G a b := isSubgraph_adj hsub_add hab
  have hbcG : adj G b c := isSubgraph_adj hsub_add hbc
  have hacG : adj G a c := isSubgraph_adj hsub_add hac
  have hdisj : ∀ u v : Fin n, adj (S + S') u v → adj S u v ∨ adj S' u v := by
    intro u v huv
    rw [adj_add_iff] at huv
    by_cases h1 : adj S u v
    · exact Or.inl h1
    · exact Or.inr (by tauto)
  rcases hdisj a b hab with h1 | h1 <;>
    rcases hdisj b c hbc with h2 | h2 <;>
    rcases hdisj a c hac with h3 | h3
  · exact hSind a b c habG hbcG hacG ⟨h1, h2⟩
  · exact hSind a b c habG hbcG hacG ⟨h1, h2⟩
  · exact hSind b a c (adj_symm habG) hacG hbcG ⟨adj_symm h1, h3⟩
  · exact hS'ind a c b hacG (adj_symm hbcG) habG ⟨h3, adj_symm h2⟩
  · exact hSind a c b hacG (adj_symm hbcG) habG ⟨h3, adj_symm h2⟩
  · exact hS'ind b a c (adj_symm habG) hacG hbcG ⟨adj_symm h1, h3⟩
  · exact hS'ind a b c habG hbcG hacG ⟨h1, h2⟩
  · exact hS'ind a b c habG hbcG hacG ⟨h1, h2⟩

lemma triIndepCount_le_D_K3 {n : ℕ} (G : Graph n) : triIndepCount G ≤ D_K3 n :=
  card_le_D_K3 (isTriangleFreeDiffFamily_triIndepFinset G)

/-- Delete a single edge `e` from graph `A`. -/
def dropEdge {n : ℕ} (e : UEdge n) (A : Graph n) : Graph n :=
  fun e' => if e' = e then 0 else A e'

lemma dropEdge_apply_self {n : ℕ} (e : UEdge n) (A : Graph n) : dropEdge e A e = 0 := by
  simp [dropEdge]

lemma dropEdge_apply_ne {n : ℕ} {e e' : UEdge n} (hne : e' ≠ e) (A : Graph n) :
    dropEdge e A e' = A e' := by
  simp [dropEdge, hne]

lemma edgeSet_dropEdge {n : ℕ} (e : UEdge n) (A : Graph n) :
    edgeSet (dropEdge e A) = (edgeSet A).erase e := by
  ext e'
  rw [mem_edgeSet_iff, mem_erase, mem_edgeSet_iff]
  by_cases h : e' = e
  · subst e'; simp [dropEdge]
  · simp [dropEdge, h]

lemma graphWeight_dropEdge_lt {n : ℕ} {e : UEdge n} {A : Graph n} (hA : A e = 1) :
    graphWeight (dropEdge e A) < graphWeight A := by
  rw [← card_edgeSet, ← card_edgeSet, edgeSet_dropEdge]
  exact Finset.card_erase_lt_of_mem (mem_edgeSet_iff.mpr hA)

lemma dropEdge_add_dropEdge {n : ℕ} {e : UEdge n} {A B : Graph n}
    (hA : A e = 1) (hB : B e = 1) :
    dropEdge e A + dropEdge e B = A + B := by
  ext e'
  by_cases h : e' = e
  · subst e'
    change dropEdge e A e + dropEdge e B e = A e + B e
    rw [dropEdge_apply_self, dropEdge_apply_self, hA, hB]
    decide
  · change dropEdge e A e' + dropEdge e B e' = A e' + B e'
    rw [dropEdge_apply_ne h, dropEdge_apply_ne h]

lemma dropEdge_add_of_one {n : ℕ} {e : UEdge n} {A B : Graph n}
    (hA : A e = 1) (hB : B e = 1) :
    dropEdge e A + B = A + dropEdge e B := by
  ext e'
  by_cases h : e' = e
  · subst e'
    change dropEdge e A e + B e = A e + dropEdge e B e
    rw [dropEdge_apply_self, dropEdge_apply_self, hA, hB, zero_add, add_zero]
  · change dropEdge e A e' + B e' = A e' + dropEdge e B e'
    rw [dropEdge_apply_ne h, dropEdge_apply_ne h]

lemma isSubgraph_dropEdge_add_of_zero {n : ℕ} {e : UEdge n} {A B : Graph n} (hB : B e = 0) :
    IsSubgraph (dropEdge e A + B) (A + B) := by
  intro e' he'
  by_cases h : e' = e
  · subst e'
    change dropEdge e A e + B e = 1 at he'
    rw [dropEdge_apply_self, hB, add_zero] at he'
    exact absurd he' zero_ne_one
  · change dropEdge e A e' + B e' = 1 at he'
    rw [dropEdge_apply_ne h] at he'
    exact he'

/-- Kleitman / Alon–Körner downward compression on one edge `e`. -/
def compressOne {n : ℕ} (e : UEdge n) (F : Finset (Graph n)) (A : Graph n) : Graph n :=
  if A e = 1 ∧ dropEdge e A ∉ F then dropEdge e A else A

/-- Compressed family along edge `e`. -/
def compressFamily {n : ℕ} (e : UEdge n) (F : Finset (Graph n)) : Finset (Graph n) :=
  F.image (compressOne e F)

lemma compressOne_injOn {n : ℕ} (e : UEdge n) (F : Finset (Graph n)) :
    Set.InjOn (compressOne e F) (F : Set (Graph n)) := by
  intro A hA B hB heq
  unfold compressOne at heq
  split_ifs at heq with h1 h2 h3
  · ext e'
    by_cases h : e' = e
    · subst h; rw [h1.1, h2.1]
    · have := congr_fun heq e'
      simpa [dropEdge, h] using this
  · exfalso; rw [heq] at h1; exact h1.2 hB
  · exfalso; rw [← heq] at h3; exact h3.2 hA
  · exact heq

lemma card_compressFamily {n : ℕ} (e : UEdge n) (F : Finset (Graph n)) :
    (compressFamily e F).card = F.card :=
  Finset.card_image_of_injOn (compressOne_injOn e F)

lemma isTriangleFreeDiffFamily_compressFamily {n : ℕ} (e : UEdge n) {F : Finset (Graph n)}
    (hF : IsTriangleFreeDiffFamily F) :
    IsTriangleFreeDiffFamily (compressFamily e F) := by
  rw [isTriangleFreeDiffFamily_iff_all] at hF ⊢
  intro A' hA' B' hB'
  rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
  rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
  unfold compressOne
  split_ifs with h1 h2 h3
  · rw [dropEdge_add_dropEdge h1.1 h2.1]
    exact hF A hA B hB
  · rcases zmod2_eq_zero_or_one (B e) with hB0 | hB1
    · intro htri
      exact hF A hA B hB (hasTriangle_mono (isSubgraph_dropEdge_add_of_zero hB0) htri)
    · have hBdrop : dropEdge e B ∈ F := by
        by_contra hnot
        exact h2 ⟨hB1, hnot⟩
      rw [dropEdge_add_of_one h1.1 hB1]
      exact hF A hA (dropEdge e B) hBdrop
  · rcases zmod2_eq_zero_or_one (A e) with hA0 | hA1
    · intro htri
      rw [add_comm] at htri
      have htri' := hasTriangle_mono (isSubgraph_dropEdge_add_of_zero hA0) htri
      rw [add_comm] at htri'
      exact hF A hA B hB htri'
    · have hAdrop : dropEdge e A ∈ F := by
        by_contra hnot
        exact h1 ⟨hA1, hnot⟩
      rw [add_comm, dropEdge_add_of_one h3.1 hA1, add_comm]
      exact hF (dropEdge e A) hAdrop B hB
  · exact hF A hA B hB

/-- Total edge count across all graphs in a family `F`. -/
def familyWeight {n : ℕ} (F : Finset (Graph n)) : ℕ :=
  ∑ A ∈ F, graphWeight A

lemma familyWeight_compressFamily_lt {n : ℕ} (e : UEdge n) {F : Finset (Graph n)}
    {A₀ : Graph n} (hA₀ : A₀ ∈ F) (he1 : A₀ e = 1) (hnot : dropEdge e A₀ ∉ F) :
    familyWeight (compressFamily e F) < familyWeight F := by
  unfold familyWeight compressFamily
  rw [Finset.sum_image (compressOne_injOn e F)]
  refine Finset.sum_lt_sum ?_ ⟨A₀, hA₀, ?_⟩
  · intro A _
    unfold compressOne
    split_ifs with h
    · exact le_of_lt (graphWeight_dropEdge_lt h.1)
    · exact le_rfl
  · unfold compressOne
    split_ifs with h
    · exact graphWeight_dropEdge_lt he1
    · exact absurd ⟨he1, hnot⟩ h

lemma mem_of_isSubgraph_of_dropClosed {n : ℕ} {F : Finset (Graph n)}
    (hclosed : ∀ A ∈ F, ∀ e : UEdge n, A e = 1 → dropEdge e A ∈ F) :
    ∀ {A B : Graph n}, A ∈ F → IsSubgraph B A → B ∈ F := by
  intro A B hA hsub
  have haux : ∀ k : ℕ, ∀ A : Graph n, A ∈ F → IsSubgraph B A →
      (edgeSet A \ edgeSet B).card = k → B ∈ F := by
    intro k
    induction k with
    | zero =>
      intro A hAF hBA hcard
      have hemp : edgeSet A \ edgeSet B = ∅ := Finset.card_eq_zero.mp hcard
      have hAB : edgeSet A ⊆ edgeSet B := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hBA' : edgeSet B ⊆ edgeSet A := isSubgraph_iff_edgeSet.mp hBA
      have heq : B = A := edgeSet_injective n (Finset.Subset.antisymm hBA' hAB)
      rwa [heq]
    | succ k ih =>
      intro A hAF hBA hcard
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (edgeSet A \ edgeSet B).card)
      rcases mem_sdiff.mp he with ⟨heA, heB⟩
      have hAe : A e = 1 := mem_edgeSet_iff.mp heA
      have hBe : B e = 0 := by
        rcases zmod2_eq_zero_or_one (B e) with h0 | h1
        · exact h0
        · exact absurd (mem_edgeSet_iff.mpr h1) heB
      have hdrop_mem : dropEdge e A ∈ F := hclosed A hAF e hAe
      have hBdrop : IsSubgraph B (dropEdge e A) := by
        intro e' hBe'
        by_cases h : e' = e
        · subst h; rw [hBe] at hBe'; exact absurd hBe' zero_ne_one
        · rw [dropEdge_apply_ne h]; exact hBA e' hBe'
      have hsdiff_eq : edgeSet (dropEdge e A) \ edgeSet B = (edgeSet A \ edgeSet B).erase e := by
        rw [edgeSet_dropEdge]
        ext e'
        simp only [mem_sdiff, mem_erase]
        tauto
      have hcard' : (edgeSet (dropEdge e A) \ edgeSet B).card = k := by
        rw [hsdiff_eq, Finset.card_erase_of_mem he, hcard]
        omega
      exact ih (dropEdge e A) hdrop_mem hBdrop hcard'
  exact haux (edgeSet A \ edgeSet B).card A hA hsub rfl

/-- **Lemma `lem:compression` (Upper Bound Direction):** For every triangle-free-difference family
`F`, there exists a graph `G` on `Fin n` with `F.card ≤ I(G)`. -/
lemma exists_triIndepCount_ge_of_isTriangleFreeDiffFamily {n : ℕ}
    {F : Finset (Graph n)} (hF : IsTriangleFreeDiffFamily F) :
    ∃ G : Graph n, F.card ≤ triIndepCount G := by
  classical
  let cands := Finset.univ.filter
    (fun F' : Finset (Graph n) => IsTriangleFreeDiffFamily F' ∧ F'.card = F.card)
  have hFmem : F ∈ cands := by simp [cands, hF]
  obtain ⟨F₀, hF₀mem, hF₀min⟩ := Finset.exists_min_image cands familyWeight ⟨F, hFmem⟩
  rcases (mem_filter.mp hF₀mem).2 with ⟨hF₀_adm, hF₀_card⟩
  have hclosed : ∀ A ∈ F₀, ∀ e : UEdge n, A e = 1 → dropEdge e A ∈ F₀ := by
    intro A hA e hAe
    by_contra hnot
    have hcmem : compressFamily e F₀ ∈ cands := by
      simp only [cands, mem_filter, mem_univ, true_and]
      exact ⟨isTriangleFreeDiffFamily_compressFamily e hF₀_adm,
        (card_compressFamily e F₀).trans hF₀_card⟩
    have hle := hF₀min (compressFamily e F₀) hcmem
    have hlt := familyWeight_compressFamily_lt e hA hAe hnot
    omega
  let G : Graph n := fun e => if ∃ A ∈ F₀, A e = 1 then 1 else 0
  refine ⟨G, ?_⟩
  rw [← hF₀_card]
  refine Finset.card_le_card ?_
  intro S hS
  rw [mem_triIndepFinset_iff]
  refine ⟨fun e he => by
    have hex : ∃ A ∈ F₀, A e = 1 := ⟨S, hS, he⟩
    simp only [G, hex, ↓reduceIte], ?_⟩
  intro a b c habG hbcG hacG ⟨habS, hbcS⟩
  have hne_ab : a ≠ b := adj_ne habG
  have hne_bc : b ≠ c := adj_ne hbcG
  have hne_ac : a ≠ c := adj_ne hacG
  have he_ac_G : G (mkEdge hne_ac) = 1 := (adj_iff_mkEdge G hne_ac).mp hacG
  have hex_ac : ∃ A ∈ F₀, A (mkEdge hne_ac) = 1 := by
    by_contra hnot
    simp [G, hnot] at he_ac_G
  rcases hex_ac with ⟨A, hAF₀, hAac⟩
  let e1 := mkEdge hne_ab
  let e2 := mkEdge hne_bc
  let e3 := mkEdge hne_ac
  have h13 : e1 ≠ e3 := by
    intro h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne_bc h2
    · exact hne_ac h1
  have h23 : e2 ≠ e3 := by
    intro h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_ab h1.symm
    · exact hne_bc h1
  have h12 : e1 ≠ e2 := by
    intro h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_ab h1
    · exact hne_ac h1
  let T₁ : Graph n := indicatorGraph {e1, e2}
  let T₂ : Graph n := indicatorGraph {e3}
  have hT₁_sub : IsSubgraph T₁ S := by
    intro e he
    have hmem : e ∈ ({e1, e2} : Finset (UEdge n)) := by
      by_contra hnot; simp [T₁, indicatorGraph, hnot] at he
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (adj_iff_mkEdge S hne_ab).mp habS
    · exact (adj_iff_mkEdge S hne_bc).mp hbcS
  have hT₂_sub : IsSubgraph T₂ A := by
    intro e he
    have hmem : e ∈ ({e3} : Finset (UEdge n)) := by
      by_contra hnot; simp [T₂, indicatorGraph, hnot] at he
    rw [mem_singleton.mp hmem]
    exact hAac
  have hT₁_mem : T₁ ∈ F₀ := mem_of_isSubgraph_of_dropClosed hclosed hS hT₁_sub
  have hT₂_mem : T₂ ∈ F₀ := mem_of_isSubgraph_of_dropClosed hclosed hAF₀ hT₂_sub
  have htri : HasTriangle (T₁ + T₂) := by
    rw [hasTriangle_iff_unordered]
    refine ⟨a, b, c, ?_, ?_, ?_⟩
    · rw [adj_iff_mkEdge (T₁ + T₂) hne_ab]
      change T₁ e1 + T₂ e1 = 1
      simp [T₁, T₂, indicatorGraph, h13]
    · rw [adj_iff_mkEdge (T₁ + T₂) hne_bc]
      change T₁ e2 + T₂ e2 = 1
      simp [T₁, T₂, indicatorGraph, h23]
    · rw [adj_iff_mkEdge (T₁ + T₂) hne_ac]
      change T₁ e3 + T₂ e3 = 1
      simp [T₁, T₂, indicatorGraph, h13.symm, h23.symm]
  exact (isTriangleFreeDiffFamily_iff_all F₀).mp hF₀_adm T₁ hT₁_mem T₂ hT₂_mem htri

/-- **Lemma `lem:compression`:** For every `n : ℕ`, `D_{K_3}(n) = max_G I(G)`. -/
theorem D_K3_eq_sup_triIndepCount (n : ℕ) :
    D_K3 n = Finset.univ.sup (triIndepCount (n := n)) := by
  apply le_antisymm
  · obtain ⟨F, hF, hFcard⟩ := exists_triangleFreeDiffFamily_card_eq_D_K3 n
    obtain ⟨G, hG⟩ := exists_triIndepCount_ge_of_isTriangleFreeDiffFamily hF
    rw [← hFcard]
    exact le_trans hG (Finset.le_sup (f := triIndepCount) (mem_univ G))
  · rw [Finset.sup_le_iff]
    intro G _
    exact triIndepCount_le_D_K3 G

/-! ## Section 3: Zykov Symmetrization and Lemma `lem:zykov` -/

/-- Build a `Graph n` from any decidable symmetric relation `R` on `Fin n`. -/
def graphOfRel {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hsym : ∀ x y : Fin n, R x y → R y x) : Graph n :=
  fun e => Sym2.lift ⟨fun x y => if R x y then 1 else 0, fun x y => by
    by_cases h : R x y
    · simp [h, hsym x y h]
    · have hyx : ¬ R y x := fun h' => h (hsym y x h')
      simp [h, hyx]⟩ e.1

lemma adj_graphOfRel_iff {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hsym : ∀ x y : Fin n, R x y → R y x) (x y : Fin n) :
    adj (graphOfRel R hsym) x y ↔ x ≠ y ∧ R x y := by
  by_cases h : x = y
  · subst h; simp [adj_irrefl]
  · rw [adj_iff_mkEdge _ h]
    change (if R x y then (1 : ZMod 2) else 0) = 1 ↔ x ≠ y ∧ R x y
    by_cases hr : R x y <;> simp [h, hr]

/-- Zero out all edges incident to `u` or `v` in `G`. -/
def zeroUV {n : ℕ} (G : Graph n) (u v : Fin n) : Graph n :=
  graphOfRel (fun x y => x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ adj G x y)
    (fun _ _ h => ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, adj_symm h.2.2.2.2⟩)

lemma adj_zeroUV_iff {n : ℕ} (G : Graph n) (u v x y : Fin n) :
    adj (zeroUV G u v) x y ↔ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ adj G x y := by
  rw [zeroUV, adj_graphOfRel_iff]
  constructor
  · exact And.right
  · intro h; exact ⟨adj_ne h.2.2.2.2, h⟩

/-- Zykov symmetrization: replace vertex `v`'s neighborhood by `u`'s neighborhood. -/
def symmetrize {n : ℕ} (G : Graph n) (u v : Fin n) : Graph n :=
  graphOfRel (fun x y => if x = v then adj G u y else if y = v then adj G x u else adj G x y)
    (fun x y h => by
      by_cases hx : x = v <;> by_cases hy : y = v
      · subst hx hy; simp only [↓reduceIte] at h ⊢; exact h
      · subst hx; simp only [↓reduceIte, hy] at h ⊢; exact adj_symm h
      · subst hy; simp only [↓reduceIte, hx] at h ⊢; exact adj_symm h
      · simp only [hx, hy, ↓reduceIte] at h ⊢; exact adj_symm h)

lemma adj_symmetrize_of_not_adj {n : ℕ} {G : Graph n} {u v : Fin n} (huv : ¬ adj G u v)
    (x y : Fin n) :
    adj (symmetrize G u v) x y ↔
      if x = v then adj G u y else if y = v then adj G x u else adj G x y := by
  rw [symmetrize, adj_graphOfRel_iff]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro heq
    subst heq
    by_cases hx : x = v
    · subst hx; simp only [↓reduceIte] at h; exact huv h
    · simp only [hx, ↓reduceIte] at h; exact adj_irrefl G x h

lemma zeroUV_symmetrize {n : ℕ} {G : Graph n} {u v : Fin n} (huv : ¬ adj G u v) :
    zeroUV (symmetrize G u v) u v = zeroUV G u v := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hne : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
    have hmk : (⟨s(x, y), he⟩ : UEdge n) = mkEdge hne := rfl
    rw [hmk]
    have hiff : adj (zeroUV (symmetrize G u v) u v) x y ↔ adj (zeroUV G u v) x y := by
      rw [adj_zeroUV_iff, adj_zeroUV_iff, adj_symmetrize_of_not_adj huv]
      by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy]
    rcases zmod2_eq_zero_or_one (zeroUV (symmetrize G u v) u v (mkEdge hne)) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (zeroUV G u v (mkEdge hne)) with h2 | h2
    · rw [h1, h2]
    · exfalso
      have := hiff.mpr ((adj_iff_mkEdge _ hne).mpr h2)
      rw [adj_iff_mkEdge _ hne, h1] at this
      exact zero_ne_one this
    · exfalso
      have := hiff.mp ((adj_iff_mkEdge _ hne).mpr h1)
      rw [adj_iff_mkEdge _ hne, h2] at this
      exact zero_ne_one this
    · rw [h1, h2]

lemma nbrs_symmetrize_left {n : ℕ} {G : Graph n} {u v : Fin n} (huv : ¬ adj G u v) :
    nbrs (symmetrize G u v) u = nbrs G u := by
  ext y
  rw [mem_nbrs_iff, mem_nbrs_iff, adj_symmetrize_of_not_adj huv]
  by_cases h1 : u = v
  · subst h1; simp
  · by_cases h2 : y = v
    · subst h2; simp [h1, huv, adj_irrefl]
    · simp [h1, h2]

lemma nbrs_symmetrize_right {n : ℕ} {G : Graph n} {u v : Fin n} (huv : ¬ adj G u v) :
    nbrs (symmetrize G u v) v = nbrs G u := by
  ext y
  rw [mem_nbrs_iff, mem_nbrs_iff, adj_symmetrize_of_not_adj huv]
  simp

/-- Predicate characterizing valid incident edge sets `X ⊆ N` at a vertex whose neighborhood in
the host graph is `N` (avoiding `{u, v}`), given the triangle-independent graph `T` on `V \ {u, v}`. -/
def ValidExt {n : ℕ} (G₀ T : Graph n) (N X : Finset (Fin n)) : Prop :=
  X ⊆ N ∧ ∀ x ∈ N, ∀ y ∈ N, adj G₀ x y → ¬ (x ∈ X ∧ y ∈ X) ∧ ¬ (x ∈ X ∧ adj T x y)

/-- Number of valid extensions `X ⊆ N` for a fixed triangle-independent subgraph `T` on `V \ {u, v}`. -/
noncomputable def extCount {n : ℕ} (G₀ T : Graph n) (N : Finset (Fin n)) : ℕ :=
  letI := Classical.decPred (ValidExt G₀ T N)
  (Finset.univ.filter (ValidExt G₀ T N)).card

/-- Factorization `I(H) = ∑_{T ∈ ℐ(H - u - v)} f_u(T) * f_v(T)` for any non-adjacent `u ≠ v`. -/
lemma triIndepCount_factor {n : ℕ} (H : Graph n) {u v : Fin n} (hne : u ≠ v) (huv : ¬ adj H u v) :
    triIndepCount H =
      ∑ T ∈ triIndepFinset (zeroUV H u v),
        extCount (zeroUV H u v) T (nbrs H u) * extCount (zeroUV H u v) T (nbrs H v) := by
  classical
  let G₀ := zeroUV H u v
  let Nu := nbrs H u
  let Nv := nbrs H v
  have hu_Nu : u ∉ Nu := by simp [Nu, mem_nbrs_iff, adj_irrefl]
  have hv_Nu : v ∉ Nu := by simp [Nu, mem_nbrs_iff, huv]
  have hu_Nv : u ∉ Nv := by simp [Nv, mem_nbrs_iff]; intro h; exact huv (adj_symm h)
  have hv_Nv : v ∉ Nv := by simp [Nv, mem_nbrs_iff, adj_irrefl]
  -- Rewrite RHS as cardinality of a sigma finset
  let dom : Finset (Σ _T : Graph n, Finset (Fin n) × Finset (Fin n)) :=
    (triIndepFinset G₀).sigma fun T =>
      (Finset.univ.filter (ValidExt G₀ T Nu)) ×ˢ (Finset.univ.filter (ValidExt G₀ T Nv))
  have hdom_card : dom.card =
      ∑ T ∈ triIndepFinset G₀, extCount G₀ T Nu * extCount G₀ T Nv := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_product]
    rfl
  rw [← hdom_card]
  unfold triIndepCount
  refine Finset.card_bij
    (fun S _ => ⟨zeroUV S u v, (nbrs S u, nbrs S v)⟩)
    ?_ ?_ ?_
  · -- Maps into dom
    intro S hS
    rcases mem_triIndepFinset_iff.mp hS with ⟨hSH, hSind⟩
    rw [Finset.mem_sigma, mem_product, mem_filter, mem_filter, mem_triIndepFinset_iff]
    refine ⟨?_, ⟨mem_univ _, ?_⟩, ⟨mem_univ _, ?_⟩⟩
    · -- IsTriangleIndep G₀ (zeroUV S u v)
      refine ⟨?_, ?_⟩
      · intro ⟨e, he⟩ h1
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
          have hmk : (⟨s(x, y), he⟩ : UEdge n) = mkEdge hxy := rfl
          rw [hmk] at h1 ⊢
          have hadj : adj (zeroUV S u v) x y := (adj_iff_mkEdge _ hxy).mpr h1
          rw [adj_zeroUV_iff] at hadj
          exact (adj_iff_mkEdge G₀ hxy).mp ((adj_zeroUV_iff H u v x y).mpr
            ⟨hadj.1, hadj.2.1, hadj.2.2.1, hadj.2.2.2.1, isSubgraph_adj hSH hadj.2.2.2.2⟩)
      · intro a b c habG hbcG hacG ⟨habT, hbcT⟩
        rw [adj_zeroUV_iff] at habG hbcG hacG habT hbcT
        exact hSind a b c habG.2.2.2.2 hbcG.2.2.2.2 hacG.2.2.2.2 ⟨habT.2.2.2.2, hbcT.2.2.2.2⟩
    · -- ValidExt G₀ (zeroUV S u v) Nu (nbrs S u)
      refine ⟨fun x hx => mem_nbrs_iff.mpr (isSubgraph_adj hSH (mem_nbrs_iff.mp hx)), ?_⟩
      intro x hx y hy hxyG
      rw [adj_zeroUV_iff] at hxyG
      have hux : adj H u x := mem_nbrs_iff.mp hx
      have huy : adj H u y := mem_nbrs_iff.mp hy
      refine ⟨?_, ?_⟩
      · rintro ⟨hxS, hyS⟩
        exact hSind x u y (adj_symm hux) huy hxyG.2.2.2.2
          ⟨adj_symm (mem_nbrs_iff.mp hxS), mem_nbrs_iff.mp hyS⟩
      · rintro ⟨hxS, hxyT⟩
        rw [adj_zeroUV_iff] at hxyT
        exact hSind u x y hux hxyG.2.2.2.2 huy ⟨mem_nbrs_iff.mp hxS, hxyT.2.2.2.2⟩
    · -- ValidExt G₀ (zeroUV S u v) Nv (nbrs S v)
      refine ⟨fun x hx => mem_nbrs_iff.mpr (isSubgraph_adj hSH (mem_nbrs_iff.mp hx)), ?_⟩
      intro x hx y hy hxyG
      rw [adj_zeroUV_iff] at hxyG
      have hvx : adj H v x := mem_nbrs_iff.mp hx
      have hvy : adj H v y := mem_nbrs_iff.mp hy
      refine ⟨?_, ?_⟩
      · rintro ⟨hxS, hyS⟩
        exact hSind x v y (adj_symm hvx) hvy hxyG.2.2.2.2
          ⟨adj_symm (mem_nbrs_iff.mp hxS), mem_nbrs_iff.mp hyS⟩
      · rintro ⟨hxS, hxyT⟩
        rw [adj_zeroUV_iff] at hxyT
        exact hSind v x y hvx hxyG.2.2.2.2 hvy ⟨mem_nbrs_iff.mp hxS, hxyT.2.2.2.2⟩
  · -- Injective
    intro S₁ hS₁ S₂ hS₂ heq
    have hT : zeroUV S₁ u v = zeroUV S₂ u v := congrArg Sigma.fst heq
    have hpair : (nbrs S₁ u, nbrs S₁ v) = (nbrs S₂ u, nbrs S₂ v) := by
      simpa using eq_of_heq (Sigma.mk.inj heq).2
    have hNu : nbrs S₁ u = nbrs S₂ u := congrArg Prod.fst hpair
    have hNv : nbrs S₁ v = nbrs S₂ v := congrArg Prod.snd hpair
    have hS₁H := (mem_triIndepFinset_iff.mp hS₁).1
    have hS₂H := (mem_triIndepFinset_iff.mp hS₂).1
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
      have hmk : (⟨s(x, y), he⟩ : UEdge n) = mkEdge hxy := rfl
      rw [hmk]
      have hadj_iff : adj S₁ x y ↔ adj S₂ x y := by
        by_cases hxu : x = u
        · subst x; rw [← mem_nbrs_iff, ← mem_nbrs_iff, hNu]
        · by_cases hyu : y = u
          · subst y; rw [adj_symm_iff S₁, adj_symm_iff S₂, ← mem_nbrs_iff, ← mem_nbrs_iff, hNu]
          · by_cases hxv : x = v
            · subst x; rw [← mem_nbrs_iff, ← mem_nbrs_iff, hNv]
            · by_cases hyv : y = v
              · subst y; rw [adj_symm_iff S₁, adj_symm_iff S₂, ← mem_nbrs_iff, ← mem_nbrs_iff, hNv]
              · have := congr_fun hT (mkEdge hxy)
                have h1 : adj (zeroUV S₁ u v) x y ↔ adj S₁ x y := by
                  simp [adj_zeroUV_iff, hxu, hxv, hyu, hyv]
                have h2 : adj (zeroUV S₂ u v) x y ↔ adj S₂ x y := by
                  simp [adj_zeroUV_iff, hxu, hxv, hyu, hyv]
                rw [← h1, ← h2, adj_iff_mkEdge _ hxy, adj_iff_mkEdge _ hxy, this]
      rcases zmod2_eq_zero_or_one (S₁ (mkEdge hxy)) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (S₂ (mkEdge hxy)) with h2 | h2
      · rw [h1, h2]
      · exfalso
        have := hadj_iff.mpr ((adj_iff_mkEdge S₂ hxy).mpr h2)
        rw [adj_iff_mkEdge S₁ hxy, h1] at this; exact zero_ne_one this
      · exfalso
        have := hadj_iff.mp ((adj_iff_mkEdge S₁ hxy).mpr h1)
        rw [adj_iff_mkEdge S₂ hxy, h2] at this; exact zero_ne_one this
      · rw [h1, h2]
  · -- Surjective
    rintro ⟨T, X, Y⟩ hmem
    rw [Finset.mem_sigma, mem_product, mem_filter, mem_filter, mem_triIndepFinset_iff] at hmem
    rcases hmem with ⟨⟨hTG₀, hTind⟩, ⟨_, hXsub, hXext⟩, ⟨_, hYsub, hYext⟩⟩
    let R : Fin n → Fin n → Prop := fun x y =>
      (x = u ∧ y ∈ X) ∨ (y = u ∧ x ∈ X) ∨ (x = v ∧ y ∈ Y) ∨ (y = v ∧ x ∈ Y) ∨ adj T x y
    have hRsym : ∀ x y, R x y → R y x := by
      intro x y h
      rcases h with h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (adj_symm h))))
    let S : Graph n := graphOfRel R hRsym
    have hSadj : ∀ x y, adj S x y ↔ R x y := by
      intro x y
      rw [adj_graphOfRel_iff]
      refine ⟨And.right, fun hr => ⟨?_, hr⟩⟩
      intro heq
      subst heq
      rcases hr with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | hTxy
      · exact hu_Nu (hXsub hx)
      · exact hu_Nu (hXsub hx)
      · exact hv_Nv (hYsub hy)
      · exact hv_Nv (hYsub hy)
      · exact adj_irrefl T x hTxy
    have hT_no_u : ∀ x y, adj T x y → x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v := by
      intro x y hxy
      have hG := isSubgraph_adj hTG₀ hxy
      rw [adj_zeroUV_iff] at hG
      exact ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1⟩
    have hSH : IsSubgraph S H := by
      intro ⟨e, he⟩ h1
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
        have hmk : (⟨s(x, y), he⟩ : UEdge n) = mkEdge hxy := rfl
        rw [hmk] at h1 ⊢
        have hadj : adj S x y := (adj_iff_mkEdge S hxy).mpr h1
        rw [hSadj] at hadj
        rw [← adj_iff_mkEdge H hxy]
        rcases hadj with ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | hTxy
        · exact mem_nbrs_iff.mp (hXsub hy)
        · exact adj_symm (mem_nbrs_iff.mp (hXsub hx))
        · exact mem_nbrs_iff.mp (hYsub hy)
        · exact adj_symm (mem_nbrs_iff.mp (hYsub hx))
        · exact ((adj_zeroUV_iff H u v x y).mp (isSubgraph_adj hTG₀ hTxy)).2.2.2.2
    have hSind : IsTriangleIndep H S := by
      refine ⟨hSH, fun a b c habH hbcH hacH ⟨habS, hbcS⟩ => ?_⟩
      -- No triangle of H contains both u and v since ¬ adj H u v
      by_cases hau : a = u
      · subst a
        have hbv : b ≠ v := fun h => by subst b; exact huv habH
        have hcv : c ≠ v := fun h => by subst c; exact huv hacH
        have hbu : b ≠ u := (adj_ne habH).symm
        have hcu : c ≠ u := (adj_ne hacH).symm
        have hbNu : b ∈ Nu := mem_nbrs_iff.mpr habH
        have hcNu : c ∈ Nu := mem_nbrs_iff.mpr hacH
        have hbcG₀ : adj G₀ b c := (adj_zeroUV_iff H u v b c).mpr ⟨hbu, hbv, hcu, hcv, hbcH⟩
        have hbX : b ∈ X := by
          rw [hSadj] at habS
          rcases habS with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
          · exact h
          · exact absurd h hbu
          · exact absurd h hne
          · exact absurd h hbv
          · exact absurd rfl (hT_no_u u b hT').1
        have hbcT : adj T b c := by
          rw [hSadj] at hbcS
          rcases hbcS with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
          · exact absurd h hbu
          · exact absurd h hcu
          · exact absurd h hbv
          · exact absurd h hcv
          · exact hT'
        exact (hXext b hbNu c hcNu hbcG₀).2 ⟨hbX, hbcT⟩
      · by_cases hbu : b = u
        · subst b
          have hav : a ≠ v := fun h => by subst a; exact huv (adj_symm habH)
          have hcv : c ≠ v := fun h => by subst c; exact huv hbcH
          have hcu : c ≠ u := (adj_ne hbcH).symm
          have haNu : a ∈ Nu := mem_nbrs_iff.mpr (adj_symm habH)
          have hcNu : c ∈ Nu := mem_nbrs_iff.mpr hbcH
          have hacG₀ : adj G₀ a c := (adj_zeroUV_iff H u v a c).mpr ⟨hau, hav, hcu, hcv, hacH⟩
          have haX : a ∈ X := by
            rw [hSadj] at habS
            rcases habS with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
            · exact absurd h hau
            · exact h
            · exact absurd h hav
            · exact absurd h hne
            · exact absurd rfl (hT_no_u a u hT').2.2.1
          have hcX : c ∈ X := by
            rw [hSadj] at hbcS
            rcases hbcS with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
            · exact h
            · exact absurd h hcu
            · exact absurd h hne
            · exact absurd h hcv
            · exact absurd rfl (hT_no_u u c hT').1
          exact (hXext a haNu c hcNu hacG₀).1 ⟨haX, hcX⟩
        · by_cases hcu : c = u
          · subst c
            have hav : a ≠ v := fun h => by subst a; exact huv (adj_symm hacH)
            have hbv : b ≠ v := fun h => by subst b; exact huv (adj_symm hbcH)
            have haNu : a ∈ Nu := mem_nbrs_iff.mpr (adj_symm hacH)
            have hbNu : b ∈ Nu := mem_nbrs_iff.mpr (adj_symm hbcH)
            have hbaG₀ : adj G₀ b a := (adj_zeroUV_iff H u v b a).mpr ⟨hbu, hbv, hau, hav, adj_symm habH⟩
            have hbX : b ∈ X := by
              rw [hSadj] at hbcS
              rcases hbcS with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
              · exact absurd h hbu
              · exact h
              · exact absurd h hbv
              · exact absurd h hne
              · exact absurd rfl (hT_no_u b u hT').2.2.1
            have hbaT : adj T b a := by
              rw [hSadj] at habS
              rcases habS with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
              · exact absurd h hau
              · exact absurd h hbu
              · exact absurd h hav
              · exact absurd h hbv
              · exact adj_symm hT'
            exact (hXext b hbNu a haNu hbaG₀).2 ⟨hbX, hbaT⟩
          · -- None of a, b, c is u; now split on v
            by_cases hav : a = v
            · subst a
              have hbv : b ≠ v := (adj_ne habH).symm
              have hcv : c ≠ v := (adj_ne hacH).symm
              have hbNv : b ∈ Nv := mem_nbrs_iff.mpr habH
              have hcNv : c ∈ Nv := mem_nbrs_iff.mpr hacH
              have hbcG₀ : adj G₀ b c := (adj_zeroUV_iff H u v b c).mpr ⟨hbu, hbv, hcu, hcv, hbcH⟩
              have hbY : b ∈ Y := by
                rw [hSadj] at habS
                rcases habS with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | hT'
                · exact absurd h hau
                · exact absurd h hbu
                · exact h
                · exact absurd h hbv
                · exact absurd rfl (hT_no_u v b hT').2.1
              have hbcT : adj T b c := by
                rw [hSadj] at hbcS
                rcases hbcS with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
                · exact absurd h hbu
                · exact absurd h hcu
                · exact absurd h hbv
                · exact absurd h hcv
                · exact hT'
              exact (hYext b hbNv c hcNv hbcG₀).2 ⟨hbY, hbcT⟩
            · by_cases hbv : b = v
              · subst b
                have hcv : c ≠ v := (adj_ne hbcH).symm
                have haNv : a ∈ Nv := mem_nbrs_iff.mpr (adj_symm habH)
                have hcNv : c ∈ Nv := mem_nbrs_iff.mpr hbcH
                have hacG₀ : adj G₀ a c := (adj_zeroUV_iff H u v a c).mpr ⟨hau, hav, hcu, hcv, hacH⟩
                have haY : a ∈ Y := by
                  rw [hSadj] at habS
                  rcases habS with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | hT'
                  · exact absurd h hau
                  · exact absurd h hbu
                  · exact absurd h hav
                  · exact h
                  · exact absurd rfl (hT_no_u a v hT').2.2.2
                have hcY : c ∈ Y := by
                  rw [hSadj] at hbcS
                  rcases hbcS with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | hT'
                  · exact absurd h hbu
                  · exact absurd h hcu
                  · exact h
                  · exact absurd h hcv
                  · exact absurd rfl (hT_no_u v c hT').2.1
                exact (hYext a haNv c hcNv hacG₀).1 ⟨haY, hcY⟩
              · by_cases hcv : c = v
                · subst c
                  have haNv : a ∈ Nv := mem_nbrs_iff.mpr (adj_symm hacH)
                  have hbNv : b ∈ Nv := mem_nbrs_iff.mpr (adj_symm hbcH)
                  have hbaG₀ : adj G₀ b a := (adj_zeroUV_iff H u v b a).mpr ⟨hbu, hbv, hau, hav, adj_symm habH⟩
                  have hbY : b ∈ Y := by
                    rw [hSadj] at hbcS
                    rcases hbcS with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | hT'
                    · exact absurd h hbu
                    · exact absurd h hcu
                    · exact absurd h hbv
                    · exact h
                    · exact absurd rfl (hT_no_u b v hT').2.2.2
                  have hbaT : adj T b a := by
                    rw [hSadj] at habS
                    rcases habS with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
                    · exact absurd h hau
                    · exact absurd h hbu
                    · exact absurd h hav
                    · exact absurd h hbv
                    · exact adj_symm hT'
                  exact (hYext b hbNv a haNv hbaG₀).2 ⟨hbY, hbaT⟩
                · -- Neither u nor v is in {a, b, c}
                  have habG₀ : adj G₀ a b := (adj_zeroUV_iff H u v a b).mpr ⟨hau, hav, hbu, hbv, habH⟩
                  have hbcG₀ : adj G₀ b c := (adj_zeroUV_iff H u v b c).mpr ⟨hbu, hbv, hcu, hcv, hbcH⟩
                  have hacG₀ : adj G₀ a c := (adj_zeroUV_iff H u v a c).mpr ⟨hau, hav, hcu, hcv, hacH⟩
                  have habT : adj T a b := by
                    rw [hSadj] at habS
                    rcases habS with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
                    · exact absurd h hau
                    · exact absurd h hbu
                    · exact absurd h hav
                    · exact absurd h hbv
                    · exact hT'
                  have hbcT : adj T b c := by
                    rw [hSadj] at hbcS
                    rcases hbcS with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
                    · exact absurd h hbu
                    · exact absurd h hcu
                    · exact absurd h hbv
                    · exact absurd h hcv
                    · exact hT'
                  exact hTind a b c habG₀ hbcG₀ hacG₀ ⟨habT, hbcT⟩
    refine ⟨S, mem_triIndepFinset_iff.mpr hSind, ?_⟩
    -- Verify zeroUV S u v = T, nbrs S u = X, nbrs S v = Y
    have hzeroS : zeroUV S u v = T := by
      ext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
        have hmk : (⟨s(x, y), he⟩ : UEdge n) = mkEdge hxy := rfl
        rw [hmk]
        have hiff : adj (zeroUV S u v) x y ↔ adj T x y := by
          rw [adj_zeroUV_iff, hSadj]
          constructor
          · rintro ⟨hxu, hxv, hyu, hyv, hR⟩
            rcases hR with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hT'
            · exact absurd h hxu
            · exact absurd h hyu
            · exact absurd h hxv
            · exact absurd h hyv
            · exact hT'
          · intro hT'
            have hn := hT_no_u x y hT'
            exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, Or.inr (Or.inr (Or.inr (Or.inr hT')))⟩
        rcases zmod2_eq_zero_or_one (zeroUV S u v (mkEdge hxy)) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (T (mkEdge hxy)) with h2 | h2
        · rw [h1, h2]
        · exfalso; have := hiff.mpr ((adj_iff_mkEdge T hxy).mpr h2)
          rw [adj_iff_mkEdge _ hxy, h1] at this; exact zero_ne_one this
        · exfalso; have := hiff.mp ((adj_iff_mkEdge _ hxy).mpr h1)
          rw [adj_iff_mkEdge T hxy, h2] at this; exact zero_ne_one this
        · rw [h1, h2]
    have hnbrU : nbrs S u = X := by
      ext y
      rw [mem_nbrs_iff, hSadj]
      constructor
      · rintro (⟨_, hy⟩ | ⟨rfl, hx⟩ | ⟨h, _⟩ | ⟨_, hx⟩ | hT')
        · exact hy
        · exact absurd (hXsub hx) hu_Nu
        · exact absurd h hne
        · exact absurd (hYsub hx) hu_Nv
        · exact absurd rfl (hT_no_u u y hT').1
      · intro hy; exact Or.inl ⟨rfl, hy⟩
    have hnbrV : nbrs S v = Y := by
      ext y
      rw [mem_nbrs_iff, hSadj]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, hx⟩ | ⟨_, hy⟩ | ⟨rfl, hx⟩ | hT')
        · exact absurd h hne.symm
        · exact absurd (hXsub hx) hv_Nu
        · exact hy
        · exact absurd (hYsub hx) hv_Nv
        · exact absurd rfl (hT_no_u v y hT').2.1
      · intro hy; exact Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩))
    simp [hzeroS, hnbrU, hnbrV]

/-- **Zykov's Inequality:** For non-adjacent `u ≠ v`,
`2 * I(G) ≤ I(symmetrize G u v) + I(symmetrize G v u)`. -/
lemma two_mul_triIndepCount_le_symmetrize {n : ℕ} (G : Graph n) {u v : Fin n}
    (hne : u ≠ v) (huv : ¬ adj G u v) :
    2 * triIndepCount G ≤
      triIndepCount (symmetrize G u v) + triIndepCount (symmetrize G v u) := by
  have hvu : ¬ adj G v u := fun h => huv (adj_symm h)
  have huv_sym : ¬ adj (symmetrize G u v) u v := by
    rw [adj_symmetrize_of_not_adj huv]
    simp only [hne, ↓reduceIte]
    exact adj_irrefl G u
  have hvu_sym : ¬ adj (symmetrize G v u) u v := by
    rw [adj_symmetrize_of_not_adj hvu]
    simp only [↓reduceIte]
    exact adj_irrefl G v
  rw [triIndepCount_factor G hne huv,
    triIndepCount_factor (symmetrize G u v) hne huv_sym,
    triIndepCount_factor (symmetrize G v u) hne hvu_sym]
  rw [zeroUV_symmetrize huv, nbrs_symmetrize_left huv, nbrs_symmetrize_right huv]
  have hzero_vu : zeroUV (symmetrize G v u) u v = zeroUV G u v := by
    have hswap : ∀ H : Graph n, zeroUV H u v = zeroUV H v u := by
      intro H
      ext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
        have hmk : (⟨s(x, y), he⟩ : UEdge n) = mkEdge hxy := rfl
        rw [hmk]
        have hiff : adj (zeroUV H u v) x y ↔ adj (zeroUV H v u) x y := by
          rw [adj_zeroUV_iff, adj_zeroUV_iff]; tauto
        rcases zmod2_eq_zero_or_one (zeroUV H u v (mkEdge hxy)) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (zeroUV H v u (mkEdge hxy)) with h2 | h2
        · rw [h1, h2]
        · exfalso; have := hiff.mpr ((adj_iff_mkEdge _ hxy).mpr h2)
          rw [adj_iff_mkEdge _ hxy, h1] at this; exact zero_ne_one this
        · exfalso; have := hiff.mp ((adj_iff_mkEdge _ hxy).mpr h1)
          rw [adj_iff_mkEdge _ hxy, h2] at this; exact zero_ne_one this
        · rw [h1, h2]
    rw [hswap (symmetrize G v u), zeroUV_symmetrize hvu, ← hswap G]
  rw [hzero_vu, nbrs_symmetrize_right hvu, nbrs_symmetrize_left hvu]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  set a := extCount (zeroUV G u v) T (nbrs G u)
  set b := extCount (zeroUV G u v) T (nbrs G v)
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

/-- If `G` maximizes `I`, then `symmetrize G u v` also maximizes `I` for any non-adjacent `u ≠ v`. -/
lemma max_triIndepCount_symmetrize {n : ℕ} {G : Graph n}
    (hmax : ∀ H : Graph n, triIndepCount H ≤ triIndepCount G)
    {u v : Fin n} (hne : u ≠ v) (huv : ¬ adj G u v) :
    ∀ H : Graph n, triIndepCount H ≤ triIndepCount (symmetrize G u v) := by
  have h2 := two_mul_triIndepCount_le_symmetrize G hne huv
  have h1 := hmax (symmetrize G u v)
  have h3 := hmax (symmetrize G v u)
  have heq : triIndepCount (symmetrize G u v) = triIndepCount G := by omega
  intro H
  rw [heq]
  exact hmax H

/-- A graph `G` on `Fin n` is complete multipartite if non-adjacency is transitive (hence an
equivalence relation whose classes are the independent parts, with all edges between distinct
parts). -/
def IsCompleteMultipartite {n : ℕ} (G : Graph n) : Prop :=
  ∀ u v w : Fin n, ¬ adj G u v → ¬ adj G v w → ¬ adj G u w

/-- All vertices non-adjacent to `x`, including `x` itself. In a complete multipartite graph
this is the part containing `x`. -/
def partOf {n : ℕ} (G : Graph n) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y : Fin n => ¬ adj G x y)

/-- The distinct sets `partOf G x` as `x` varies. For complete multipartite `G`,
these are its parts. -/
def parts {n : ℕ} (G : Graph n) : Finset (Finset (Fin n)) :=
  Finset.univ.image (partOf G)

/-- Clone `u`'s neighborhood onto a set `S` of vertices (all non-adjacent to `u`, not containing `u`). -/
lemma symmetrize_nonNbrs_step {n : ℕ} (G : Graph n)
    (hmax : ∀ H : Graph n, triIndepCount H ≤ triIndepCount G)
    (u : Fin n) (S : Finset (Fin n))
    (huS : u ∉ S) (hnon : ∀ v ∈ S, ¬ adj G u v) :
    ∃ G' : Graph n,
      (∀ H : Graph n, triIndepCount H ≤ triIndepCount G') ∧
      (∀ x y : Fin n, x ∉ S → y ∉ S → (adj G' x y ↔ adj G x y)) ∧
      (∀ v ∈ S, ∀ y : Fin n, adj G' v y ↔ (y ∉ S ∧ adj G u y)) := by
  induction S using Finset.induction generalizing G with
  | empty =>
    exact ⟨G, hmax, fun _ _ _ _ => Iff.rfl, fun v hv => (Finset.notMem_empty v hv).elim⟩
  | @insert w S' hwS' ih =>
    have huS' : u ∉ S' := fun h => huS (mem_insert_of_mem h)
    have huw : u ≠ w := fun h => huS (h ▸ mem_insert_self w S')
    have hnon' : ∀ v ∈ S', ¬ adj G u v := fun v hv => hnon v (mem_insert_of_mem hv)
    have hGuw : ¬ adj G u w := hnon w (mem_insert_self w S')
    obtain ⟨G₁, hmax₁, hpres₁, hS'₁⟩ := ih G hmax huS' hnon'
    have hG₁uw : ¬ adj G₁ u w := by
      rw [hpres₁ u w huS' hwS']; exact hGuw
    let G₂ := symmetrize G₁ u w
    have hmax₂ : ∀ H : Graph n, triIndepCount H ≤ triIndepCount G₂ :=
      max_triIndepCount_symmetrize hmax₁ huw hG₁uw
    refine ⟨G₂, hmax₂, ?_, ?_⟩
    · intro x y hx hy
      have hxw : x ≠ w := fun h => hx (h ▸ mem_insert_self w S')
      have hyw : y ≠ w := fun h => hy (h ▸ mem_insert_self w S')
      have hxS' : x ∉ S' := fun h => hx (mem_insert_of_mem h)
      have hyS' : y ∉ S' := fun h => hy (mem_insert_of_mem h)
      rw [adj_symmetrize_of_not_adj hG₁uw]
      simp only [hxw, hyw, ↓reduceIte]
      exact hpres₁ x y hxS' hyS'
    · intro v hv y
      rcases mem_insert.mp hv with hvw | hvS'
      · subst v
        rw [adj_symmetrize_of_not_adj hG₁uw]
        simp only [↓reduceIte]
        by_cases hyw : y = w
        · subst y; simp [hG₁uw]
        · by_cases hyS' : y ∈ S'
          · have hfalse : ¬ adj G₁ u y := by
              intro h
              have := (hS'₁ y hyS' u).mp (adj_symm h)
              exact adj_irrefl G u this.2
            simp [hyS', hfalse]
          · rw [hpres₁ u y huS' hyS']
            simp [hyw, hyS']
      · have hvw : v ≠ w := fun h => hwS' (h ▸ hvS')
        rw [adj_symmetrize_of_not_adj hG₁uw]
        simp only [hvw, ↓reduceIte]
        by_cases hyw : y = w
        · subst y
          simp only [↓reduceIte]
          have hfalse : ¬ adj G₁ v u := by
            intro h
            have := (hS'₁ v hvS' u).mp h
            exact adj_irrefl G u this.2
          simp [hfalse]
        · simp only [hyw, ↓reduceIte]
          rw [hS'₁ v hvS' y]
          simp [hyw]

/-- **Lemma `lem:zykov`:** For every `n : ℕ`, some complete multipartite graph on `Fin n`
attains `max_G I(G)`. -/
theorem exists_completeMultipartite_max_triIndepCount (n : ℕ) :
    ∃ G : Graph n, IsCompleteMultipartite G ∧ ∀ H : Graph n, triIndepCount H ≤ triIndepCount G := by
  classical
  have hne : (Finset.univ : Finset (Graph n)).Nonempty := ⟨0, mem_univ 0⟩
  obtain ⟨G₀, _, hmax₀⟩ := Finset.exists_max_image Finset.univ (triIndepCount (n := n)) hne
  have hmax₀' : ∀ H : Graph n, triIndepCount H ≤ triIndepCount G₀ := fun H => hmax₀ H (mem_univ H)
  -- Invariant on the set `D` of already-symmetrized vertices:
  -- (1) every x ∈ D is adjacent to every y ∉ D;
  -- (2) non-adjacency is transitive on D.
  have hstep : ∀ k : ℕ, ∀ (D : Finset (Fin n)) (G : Graph n),
      n - D.card = k →
      (∀ H : Graph n, triIndepCount H ≤ triIndepCount G) →
      (∀ x ∈ D, ∀ y : Fin n, y ∉ D → adj G x y) →
      (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ¬ adj G x y → ¬ adj G y z → ¬ adj G x z) →
      ∃ G' : Graph n, IsCompleteMultipartite G' ∧
        ∀ H : Graph n, triIndepCount H ≤ triIndepCount G' := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro D G hk hmax hcross htrans
      by_cases hD : D = Finset.univ
      · refine ⟨G, ?_, hmax⟩
        intro x y z
        exact htrans x (hD ▸ mem_univ x) y (hD ▸ mem_univ y) z (hD ▸ mem_univ z)
      · have hlt : D.card < n := by
          have hle : D.card ≤ n := by simpa using Finset.card_le_univ D
          have hne_c : D.card ≠ n := fun h => hD (Finset.eq_univ_of_card D (by simpa using h))
          omega
        obtain ⟨u, _, huD⟩ : ∃ u ∈ (Finset.univ : Finset (Fin n)), u ∉ D := by
          by_contra hall
          push Not at hall
          exact hD (Finset.eq_univ_iff_forall.mpr fun x => hall x (mem_univ x))
        let U := Finset.univ.filter (fun v : Fin n => ¬ adj G u v)
        have huU : u ∈ U := by simp [U, adj_irrefl]
        have hdisj : Disjoint D U := by
          rw [Finset.disjoint_left]
          intro x hxD hxU
          have hna : ¬ adj G u x := (mem_filter.mp hxU).2
          exact hna (adj_symm (hcross x hxD u huD))
        let S := U.erase u
        have huS : u ∉ S := Finset.notMem_erase u U
        have hnon : ∀ v ∈ S, ¬ adj G u v := fun v hv => (mem_filter.mp (Finset.mem_of_mem_erase hv)).2
        obtain ⟨G₁, hmax₁, hpres₁, hS₁⟩ := symmetrize_nonNbrs_step G hmax u S huS hnon
        -- Check properties of G₁ on U
        have hU_adj : ∀ v ∈ U, ∀ y : Fin n, adj G₁ v y ↔ y ∉ U := by
          intro v hv y
          by_cases hvu : v = u
          · subst v
            by_cases hyS : y ∈ S
            · have hyU : y ∈ U := Finset.mem_of_mem_erase hyS
              have hna : ¬ adj G₁ u y := fun h => by
                have := (hS₁ y hyS u).mp (adj_symm h)
                exact adj_irrefl G u this.2
              simp [hyU, hna]
            · rw [hpres₁ u y huS hyS]
              simp only [U, mem_filter, mem_univ, true_and, not_not]
          · have hvS : v ∈ S := Finset.mem_erase.mpr ⟨hvu, hv⟩
            rw [hS₁ v hvS y]
            constructor
            · rintro ⟨hyS, huy⟩ hyU
              by_cases hyu : y = u
              · subst y; exact adj_irrefl G u huy
              · exact hyS (Finset.mem_erase.mpr ⟨hyu, hyU⟩)
            · intro hyU
              refine ⟨fun h => hyU (Finset.mem_of_mem_erase h), ?_⟩
              by_contra hnot
              exact hyU (mem_filter.mpr ⟨mem_univ y, hnot⟩)
        let D' := D ∪ U
        have hcard_lt : n - D'.card < k := by
          have hc : D'.card = D.card + U.card := Finset.card_union_of_disjoint hdisj
          have hUpos : 0 < U.card := Finset.card_pos.mpr ⟨u, huU⟩
          have hle' : D'.card ≤ n := by simpa using Finset.card_le_univ D'
          omega
        have hD_notS : ∀ x ∈ D, x ∉ S := fun x hx hS =>
          Finset.disjoint_left.mp hdisj hx (Finset.mem_of_mem_erase hS)
        refine ih (n - D'.card) hcard_lt D' G₁ rfl hmax₁ ?_ ?_
        · -- Cross property for D' = D ∪ U
          intro x hxD' y hyD'
          have hyD : y ∉ D := fun h => hyD' (mem_union_left U h)
          have hyU : y ∉ U := fun h => hyD' (mem_union_right D h)
          have hyS : y ∉ S := fun h => hyU (Finset.mem_of_mem_erase h)
          rcases mem_union.mp hxD' with hxD | hxU
          · rw [hpres₁ x y (hD_notS x hxD) hyS]
            exact hcross x hxD y hyD
          · exact (hU_adj x hxU y).mpr hyU
        · -- Transitivity of non-adjacency on D' = D ∪ U
          intro x hx y hy z hz hxy hyz
          rcases mem_union.mp hx with hxD | hxU
          · have hyD : y ∈ D := by
              rcases mem_union.mp hy with hyD | hyU
              · exact hyD
              · exfalso
                have hxU : x ∉ U := Finset.disjoint_left.mp hdisj hxD
                exact hxy (adj_symm ((hU_adj y hyU x).mpr hxU))
            have hzD : z ∈ D := by
              rcases mem_union.mp hz with hzD | hzU
              · exact hzD
              · exfalso
                have hyU : y ∉ U := Finset.disjoint_left.mp hdisj hyD
                exact hyz (adj_symm ((hU_adj z hzU y).mpr hyU))
            rw [hpres₁ x z (hD_notS x hxD) (hD_notS z hzD)]
            rw [hpres₁ x y (hD_notS x hxD) (hD_notS y hyD)] at hxy
            rw [hpres₁ y z (hD_notS y hyD) (hD_notS z hzD)] at hyz
            exact htrans x hxD y hyD z hzD hxy hyz
          · have hyU : y ∈ U := by
              by_contra hnot
              exact hxy ((hU_adj x hxU y).mpr hnot)
            have hzU : z ∈ U := by
              by_contra hnot
              exact hyz ((hU_adj y hyU z).mpr hnot)
            intro hxz
            exact ((hU_adj x hxU z).mp hxz) hzU
  exact hstep n ∅ G₀ (by simp) hmax₀'
    (fun _ hx => (Finset.notMem_empty _ hx).elim)
    (fun _ hx => (Finset.notMem_empty _ hx).elim)

/-! ## Section 4: Part Structure and Deletion Lemma (`lem:deletion`) -/

lemma mem_partOf_self {n : ℕ} (G : Graph n) (x : Fin n) : x ∈ partOf G x := by
  simp [partOf, adj_irrefl]

lemma partOf_eq_iff_not_adj {n : ℕ} {G : Graph n} (hcm : IsCompleteMultipartite G) (x y : Fin n) :
    partOf G x = partOf G y ↔ ¬ adj G x y := by
  constructor
  · intro heq
    have hy : y ∈ partOf G x := heq ▸ mem_partOf_self G y
    exact (mem_filter.mp hy).2
  · intro hna
    ext z
    simp only [partOf, mem_filter, mem_univ, true_and]
    exact ⟨fun hxz => hcm y x z (fun h => hna (adj_symm h)) hxz,
      fun hyz => hcm x y z hna hyz⟩

lemma parts_pairwiseDisjoint {n : ℕ} {G : Graph n} (hcm : IsCompleteMultipartite G) :
    (parts G : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro P hP Q hQ hne
  rcases mem_image.mp hP with ⟨x, _, rfl⟩
  rcases mem_image.mp hQ with ⟨y, _, rfl⟩
  rw [Function.onFun, Finset.disjoint_left]
  intro z hzx hzy
  have h1 : ¬ adj G x z := (mem_filter.mp hzx).2
  have h2 : ¬ adj G y z := (mem_filter.mp hzy).2
  have hxy : ¬ adj G x y := hcm x z y h1 (fun h => h2 (adj_symm h))
  exact hne ((partOf_eq_iff_not_adj hcm x y).mpr hxy)

lemma biUnion_parts_eq_univ {n : ℕ} (G : Graph n) :
    (parts G).biUnion id = Finset.univ := by
  ext x
  simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  exact ⟨partOf G x, mem_image_of_mem _ (mem_univ x), mem_partOf_self G x⟩

lemma sum_card_parts {n : ℕ} {G : Graph n} (hcm : IsCompleteMultipartite G) :
    ∑ Q ∈ parts G, Q.card = n := by
  have h := Finset.card_biUnion (parts_pairwiseDisjoint hcm)
  rw [biUnion_parts_eq_univ G, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma card_pos_of_mem_parts {n : ℕ} {G : Graph n} {Q : Finset (Fin n)} (hQ : Q ∈ parts G) :
    0 < Q.card := by
  rcases mem_image.mp hQ with ⟨x, _, rfl⟩
  exact Finset.card_pos.mpr ⟨x, mem_partOf_self G x⟩

/-- Induced subgraph `G - v` on `Fin m` obtained by deleting vertex `v : Fin (m + 1)`. -/
def delVert {m : ℕ} (G : Graph (m + 1)) (v : Fin (m + 1)) : Graph m :=
  graphOfRel (fun i j => adj G (v.succAbove i) (v.succAbove j))
    (fun _ _ h => adj_symm h)

lemma adj_delVert_iff {m : ℕ} (G : Graph (m + 1)) (v : Fin (m + 1)) (i j : Fin m) :
    adj (delVert G v) i j ↔ adj G (v.succAbove i) (v.succAbove j) := by
  rw [delVert, adj_graphOfRel_iff]
  exact ⟨And.right, fun h => ⟨fun heq => adj_irrefl G _ (heq ▸ h), h⟩⟩

lemma delVert_mem_triIndep {m : ℕ} {G S : Graph (m + 1)} (v : Fin (m + 1))
    (hS : IsTriangleIndep G S) :
    IsTriangleIndep (delVert G v) (delVert S v) := by
  refine ⟨?_, ?_⟩
  · intro ⟨e, he⟩ h1
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp he
      have hmk : (⟨s(i, j), he⟩ : UEdge m) = mkEdge hij := rfl
      rw [hmk] at h1 ⊢
      have hadj : adj (delVert S v) i j := (adj_iff_mkEdge _ hij).mpr h1
      rw [adj_delVert_iff] at hadj
      exact (adj_iff_mkEdge _ hij).mp ((adj_delVert_iff G v i j).mpr (isSubgraph_adj hS.1 hadj))
  · intro a b c habG hbcG hacG ⟨habS, hbcS⟩
    rw [adj_delVert_iff] at habG hbcG hacG habS hbcS
    exact hS.2 _ _ _ habG hbcG hacG ⟨habS, hbcS⟩

/-- **Lemma `lem:deletion`:** For any complete multipartite graph `G` on `m + 1` vertices and
any vertex `v : Fin (m + 1)`,
`I(G) ≤ (1 + ∑ Q ∈ (parts G).erase (partOf G v), (2 ^ Q.card - 1)) * I(G - v)`. -/
theorem triIndepCount_le_deletion {m : ℕ} {G : Graph (m + 1)} (hcm : IsCompleteMultipartite G)
    (v : Fin (m + 1)) :
    triIndepCount G ≤
      (1 + ∑ Q ∈ (parts G).erase (partOf G v), (2 ^ Q.card - 1)) * triIndepCount (delVert G v) := by
  classical
  let otherParts := (parts G).erase (partOf G v)
  let validNbrs : Finset (Finset (Fin (m + 1))) :=
    insert ∅ (otherParts.biUnion fun Q => Q.powerset.erase ∅)
  have hvalid_card : validNbrs.card ≤ 1 + ∑ Q ∈ otherParts, (2 ^ Q.card - 1) := by
    calc validNbrs.card
        ≤ 1 + (otherParts.biUnion fun Q => Q.powerset.erase ∅).card := by
          dsimp only [validNbrs]
          have := Finset.card_insert_le (∅ : Finset (Fin (m + 1)))
            (otherParts.biUnion fun Q => Q.powerset.erase ∅)
          omega
      _ ≤ 1 + ∑ Q ∈ otherParts, (Q.powerset.erase ∅).card := by
          gcongr
          exact Finset.card_biUnion_le
      _ = 1 + ∑ Q ∈ otherParts, (2 ^ Q.card - 1) := by
          congr 1
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset Q), Finset.card_powerset]
  have hinj : Set.InjOn (fun S : Graph (m + 1) => (delVert S v, nbrs S v))
      (triIndepFinset G : Set (Graph (m + 1))) := by
    intro S₁ _ S₂ _ heq
    have hd : delVert S₁ v = delVert S₂ v := congrArg Prod.fst heq
    have hn : nbrs S₁ v = nbrs S₂ v := congrArg Prod.snd heq
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
      have hmk : (⟨s(x, y), he⟩ : UEdge (m + 1)) = mkEdge hxy := rfl
      rw [hmk]
      have hiff : adj S₁ x y ↔ adj S₂ x y := by
        by_cases hxv : x = v
        · subst x; rw [← mem_nbrs_iff, ← mem_nbrs_iff, hn]
        · by_cases hyv : y = v
          · subst y; rw [adj_symm_iff S₁, adj_symm_iff S₂, ← mem_nbrs_iff, ← mem_nbrs_iff, hn]
          · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hxv
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hyv
            rw [← hi, ← hj, ← adj_delVert_iff S₁ v i j, ← adj_delVert_iff S₂ v i j, hd]
      rcases zmod2_eq_zero_or_one (S₁ (mkEdge hxy)) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (S₂ (mkEdge hxy)) with h2 | h2
      · rw [h1, h2]
      · exfalso; have := hiff.mpr ((adj_iff_mkEdge S₂ hxy).mpr h2)
        rw [adj_iff_mkEdge S₁ hxy, h1] at this; exact zero_ne_one this
      · exfalso; have := hiff.mp ((adj_iff_mkEdge S₁ hxy).mpr h1)
        rw [adj_iff_mkEdge S₂ hxy, h2] at this; exact zero_ne_one this
      · rw [h1, h2]
  have hmaps : ∀ S ∈ triIndepFinset G,
      (delVert S v, nbrs S v) ∈ triIndepFinset (delVert G v) ×ˢ validNbrs := by
    intro S hS
    have hSind := mem_triIndepFinset_iff.mp hS
    rw [mem_product, mem_triIndepFinset_iff]
    refine ⟨delVert_mem_triIndep v hSind, ?_⟩
    by_cases hemp : nbrs S v = ∅
    · rw [hemp]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      rw [mem_biUnion]
      refine ⟨partOf G x₀, ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, mem_image_of_mem _ (mem_univ x₀)⟩
        intro heq
        have hvx₀ : adj G v x₀ := isSubgraph_adj hSind.1 (mem_nbrs_iff.mp hx₀)
        exact ((partOf_eq_iff_not_adj hcm x₀ v).mp heq) (adj_symm hvx₀)
      · rw [Finset.mem_erase, Finset.mem_powerset]
        refine ⟨hemp, fun y hy => ?_⟩
        simp only [partOf, mem_filter, mem_univ, true_and]
        intro hxyG
        have hvx₀ : adj G v x₀ := isSubgraph_adj hSind.1 (mem_nbrs_iff.mp hx₀)
        have hvy : adj G v y := isSubgraph_adj hSind.1 (mem_nbrs_iff.mp hy)
        exact hSind.2 x₀ v y (adj_symm hvx₀) hvy hxyG
          ⟨adj_symm (mem_nbrs_iff.mp hx₀), mem_nbrs_iff.mp hy⟩
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product] at hle
  calc triIndepCount G ≤ triIndepCount (delVert G v) * validNbrs.card := hle
    _ = validNbrs.card * triIndepCount (delVert G v) := mul_comm _ _
    _ ≤ (1 + ∑ Q ∈ otherParts, (2 ^ Q.card - 1)) * triIndepCount (delVert G v) :=
        Nat.mul_le_mul_right _ hvalid_card

/-! ## Section 5: Pure Natural-Number Arithmetic Helpers and Direct Cases -/

lemma two_pow_sub_one_superadd (x y : ℕ) :
    (2 ^ x - 1) + (2 ^ y - 1) ≤ 2 ^ (x + y) - 1 := by
  have hx : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by omega)
  have hy : 1 ≤ 2 ^ y := Nat.one_le_pow y 2 (by omega)
  have hxy : 1 ≤ 2 ^ (x + y) := Nat.one_le_pow (x + y) 2 (by omega)
  rw [pow_add] at hxy ⊢
  have hx' : (1 : ℤ) ≤ 2 ^ x := by exact_mod_cast hx
  have hy' : (1 : ℤ) ≤ 2 ^ y := by exact_mod_cast hy
  zify [hx, hy, hxy]
  nlinarith

lemma sum_two_pow_sub_one_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ i ∈ s, (2 ^ f i - 1) ≤ 2 ^ (∑ i ∈ s, f i) - 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left ih _) (two_pow_sub_one_superadd (f a) (∑ i ∈ s, f i))

lemma two_pow_sub_one_mul_le {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (2 ^ x - 1) * y ≤ (2 ^ y - 1) * x := by
  induction hxy with
  | refl => exact le_rfl
  | @step z hxz ih =>
    have hz1 : 1 ≤ z := le_trans hx hxz
    have hstep : (2 ^ z - 1) * (z + 1) ≤ (2 ^ (z + 1) - 1) * z := by
      have h2z : 1 ≤ 2 ^ z := Nat.one_le_pow z 2 (by omega)
      have h2z1 : 1 ≤ 2 ^ (z + 1) := Nat.one_le_pow (z + 1) 2 (by omega)
      have hz1' : (1 : ℤ) ≤ z := by exact_mod_cast hz1
      have h2z' : (1 : ℤ) ≤ 2 ^ z := by exact_mod_cast h2z
      zify [h2z, h2z1]
      rw [pow_succ]
      nlinarith
    have hmul : (2 ^ x - 1) * (z + 1) * z ≤ (2 ^ (z + 1) - 1) * x * z := by
      calc (2 ^ x - 1) * (z + 1) * z = ((2 ^ x - 1) * z) * (z + 1) := by ring
        _ ≤ ((2 ^ z - 1) * x) * (z + 1) := Nat.mul_le_mul_right _ ih
        _ = ((2 ^ z - 1) * (z + 1)) * x := by ring
        _ ≤ ((2 ^ (z + 1) - 1) * z) * x := Nat.mul_le_mul_right _ hstep
        _ = (2 ^ (z + 1) - 1) * x * z := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < z)

/-- Monotonicity of `(n - a) * (2^a - 1) / a` for `1 ≤ a ≤ A` when `n ≥ 2 * A + 2`,
stated cross-multiplied in `ℕ`. -/
lemma weighted_g_mono {n a A : ℕ} (ha : 1 ≤ a) (haA : a ≤ A) (hn : 2 * A + 2 ≤ n) :
    (n - a) * (2 ^ a - 1) * A ≤ (n - A) * (2 ^ A - 1) * a := by
  induction haA with
  | refl => exact le_rfl
  | @step B haB ih =>
    have hnB : 2 * B + 2 ≤ n := by omega
    have hih := ih hnB
    have hB1 : 1 ≤ B := le_trans ha haB
    have hstep : (n - B) * (2 ^ B - 1) * (B + 1) ≤ (n - (B + 1)) * (2 ^ (B + 1) - 1) * B := by
      have h2B : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by omega)
      have h2B1 : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow (B + 1) 2 (by omega)
      by_cases hBeq : B = 1
      · subst hBeq
        have hn4 : 4 ≤ n := by omega
        have : (n - 1) * (2 ^ 1 - 1) * 2 = 2 * (n - 1) := by ring
        have : (n - 2) * (2 ^ 2 - 1) * 1 = 3 * (n - 2) := by ring
        omega
      · have hB2 : 2 ≤ B := by omega
        have hlin : (n - B) * (B + 1) ≤ (n - (B + 1)) * (2 * B) := by
          have h1 : B + 4 ≤ n - B := by omega
          have h2 : n - (B + 1) + 1 = n - B := by omega
          zify [show B ≤ n by omega, show B + 1 ≤ n by omega]
          nlinarith
        have hpow : 2 * (2 ^ B - 1) ≤ 2 ^ (B + 1) - 1 := by
          rw [pow_succ]; omega
        calc (n - B) * (2 ^ B - 1) * (B + 1)
            = ((n - B) * (B + 1)) * (2 ^ B - 1) := by ring
          _ ≤ ((n - (B + 1)) * (2 * B)) * (2 ^ B - 1) := Nat.mul_le_mul_right _ hlin
          _ = (n - (B + 1)) * (2 * (2 ^ B - 1)) * B := by ring
          _ ≤ (n - (B + 1)) * (2 ^ (B + 1) - 1) * B :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    have hmul : (n - a) * (2 ^ a - 1) * (B + 1) * B ≤ (n - (B + 1)) * (2 ^ (B + 1) - 1) * a * B := by
      calc (n - a) * (2 ^ a - 1) * (B + 1) * B
          = ((n - a) * (2 ^ a - 1) * B) * (B + 1) := by ring
        _ ≤ ((n - B) * (2 ^ B - 1) * a) * (B + 1) := Nat.mul_le_mul_right _ hih
        _ = ((n - B) * (2 ^ B - 1) * (B + 1)) * a := by ring
        _ ≤ ((n - (B + 1)) * (2 ^ (B + 1) - 1) * B) * a := Nat.mul_le_mul_right _ hstep
        _ = (n - (B + 1)) * (2 ^ (B + 1) - 1) * a * B := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < B)

/-- Pure-`ℕ` telescoping bound `(m + 1) ^ j * (m - j) ≤ m ^ (j + 1)` for `j ≤ m`. -/
lemma succ_pow_mul_sub_le (m j : ℕ) (hjm : j ≤ m) :
    (m + 1) ^ j * (m - j) ≤ m ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm' : j ≤ m := by omega
    have hih := ih hjm'
    have hstep : (m + 1) * (m - (j + 1)) ≤ m * (m - j) := by
      have hsub : m - (j + 1) + 1 = m - j := by omega
      zify [hjm, hjm']
      nlinarith
    calc (m + 1) ^ (j + 1) * (m - (j + 1))
        = (m + 1) ^ j * ((m + 1) * (m - (j + 1))) := by rw [pow_succ]; ring
      _ ≤ (m + 1) ^ j * (m * (m - j)) := Nat.mul_le_mul_left _ hstep
      _ = ((m + 1) ^ j * (m - j)) * m := by ring
      _ ≤ m ^ (j + 1) * m := Nat.mul_le_mul_right _ hih
      _ = m ^ (j + 2) := by rw [← pow_succ]

lemma two_mul_le_two_pow (k : ℕ) (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

lemma add_two_le_two_pow (k : ℕ) (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  have := two_mul_le_two_pow k hk
  omega

/-- Pure-`ℕ` bound for the `K_{1, k, k}` case (`k ≥ 2`): `2 * (2 ^ k + 1) ^ k ≤ 2 ^ (k ^ 2 + k)`. -/
lemma k1kk_arith_bound (k : ℕ) (hk : 2 ≤ k) :
    2 * (2 ^ k + 1) ^ k ≤ 2 ^ (k ^ 2 + k) := by
  set m := 2 ^ k
  have hm_pos : 0 < m := Nat.two_pow_pos k
  have h2k : 2 * k ≤ m := two_mul_le_two_pow k hk
  have hsub : m ≤ 2 * (m - k) := by omega
  have htel := succ_pow_mul_sub_le m k (by omega)
  have hpow_le : (m + 1) ^ k ≤ 2 * m ^ k := by
    have h1 : (m + 1) ^ k * m ≤ (2 * m ^ k) * m := by
      calc (m + 1) ^ k * m ≤ (m + 1) ^ k * (2 * (m - k)) := Nat.mul_le_mul_left _ hsub
        _ = 2 * ((m + 1) ^ k * (m - k)) := by ring
        _ ≤ 2 * m ^ (k + 1) := Nat.mul_le_mul_left 2 htel
        _ = (2 * m ^ k) * m := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right h1 hm_pos
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hmk : m ^ k = 2 ^ (k ^ 2) := by
    rw [← pow_mul, sq]
  calc 2 * (m + 1) ^ k ≤ 2 * (2 * m ^ k) := Nat.mul_le_mul_left 2 hpow_le
    _ = 4 * 2 ^ (k ^ 2) := by rw [hmk]; ring
    _ ≤ 2 ^ k * 2 ^ (k ^ 2) := Nat.mul_le_mul_right _ h4
    _ = 2 ^ (k ^ 2 + k) := by rw [← pow_add, add_comm]

/-- Bounds the sum of the two powers by its common endpoint value on the natural
number interval `[2, k - 1]`. -/
lemma two_pow_convex_pair {k x : ℕ} (hx2 : 2 ≤ x) (hxk : x ≤ k - 1) :
    2 ^ x + 2 ^ (k + 1 - x) ≤ 4 + 2 ^ (k - 1) := by
  let d := x - 2
  let e := k - 1 - x
  have hy_eq : k + 1 - x = 2 + e := by omega
  have hx_eq : x = 2 + d := by omega
  have hk_eq : k - 1 = 2 + (d + e) := by omega
  rw [hy_eq, hx_eq, hk_eq, pow_add, pow_add, pow_add]
  have hd : (1 : ℤ) ≤ 2 ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by omega)
  have he : (1 : ℤ) ≤ 2 ^ e := by exact_mod_cast Nat.one_le_pow e 2 (by omega)
  have h4 : (2 : ℕ) ^ 2 = 4 := by decide
  rw [h4, pow_add]
  zify
  nlinarith

/-- Binomial-sum identity over the powerset: `∑ X' ∈ X.powerset, c ^ (X.card - X'.card) = (c + 1) ^ X.card`. -/
lemma sum_powerset_pow_sub {α : Type*} [DecidableEq α] (X : Finset α) (c : ℕ) :
    ∑ X' ∈ X.powerset, c ^ (X.card - X'.card) = (c + 1) ^ X.card := by
  induction X using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ X' ∈ s.powerset, c ^ ((insert a s).card - X'.card) =
          c * ∑ X' ∈ s.powerset, c ^ (s.card - X'.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X' hX' => ?_
        have hle : X'.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hX')
        rw [Finset.card_insert_of_notMem ha]
        have heq : s.card + 1 - X'.card = (s.card - X'.card) + 1 := by omega
        rw [heq, pow_succ, mul_comm]
      have h2 : ∑ X' ∈ s.powerset.image (insert a), c ^ ((insert a s).card - X'.card) =
          ∑ X' ∈ s.powerset, c ^ (s.card - X'.card) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun X' hX' => ?_
          have ha' : a ∉ X' := fun h => ha (Finset.mem_powerset.mp hX' h)
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem ha']
          have : s.card + 1 - (X'.card + 1) = s.card - X'.card := by omega
          rw [this]
        · intro X₁ hX₁ X₂ hX₂ heq
          have ha₁ : a ∉ X₁ := fun h => ha (Finset.mem_powerset.mp hX₁ h)
          have ha₂ : a ∉ X₂ := fun h => ha (Finset.mem_powerset.mp hX₂ h)
          have h := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h
      rw [h1, h2, ih, Finset.card_insert_of_notMem ha, pow_succ]
      ring
    · rw [Finset.disjoint_left]
      intro X' hX' himg
      rcases mem_image.mp himg with ⟨Y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hX' (mem_insert_self a Y))

/-- Every triangle-independent subgraph of `K_m` is a matching (maximum degree `≤ 1`),
hence has at most `m / 2` edges. -/
lemma edgeSet_card_le_of_triIndep_complete {m : ℕ} {S : Graph m}
    (hS : IsTriangleIndep (completeGraph m) S) :
    2 * (edgeSet S).card ≤ m := by
  have hdeg : ∀ u : Fin m, deg S u ≤ 1 := by
    intro u
    by_contra hgt
    have h2 : 1 < (nbrs S u).card := by unfold deg at hgt; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    have hux : adj S u x := mem_nbrs_iff.mp hx
    have huy : adj S u y := mem_nbrs_iff.mp hy
    have hne_ux : u ≠ x := adj_ne hux
    have hne_uy : u ≠ y := adj_ne huy
    have hK_xu : adj (completeGraph m) x u := (adj_iff_mkEdge _ hne_ux.symm).mpr rfl
    have hK_uy : adj (completeGraph m) u y := (adj_iff_mkEdge _ hne_uy).mpr rfl
    have hK_xy : adj (completeGraph m) x y := (adj_iff_mkEdge _ hxy).mpr rfl
    exact hS.2 x u y hK_xu hK_uy hK_xy ⟨adj_symm hux, huy⟩
  -- Handshaking: ∑ u, deg S u = 2 * (edgeSet S).card via sum_deg_subset_eq_edges_add_inside on P = const false
  let P : Fin m → Bool := fun _ => false
  have hhand := sum_deg_subset_eq_edges_add_inside S P (fun _ _ h => Bool.noConfusion h)
  have hfilter : Finset.univ.filter (fun x : Fin m => P x = false) = Finset.univ := by
    ext x; simp [P]
  have hinside : insideEdges P = Finset.univ := by
    ext e; simp [insideEdges, isCrossEdge, P]
    rcases e with ⟨e, _⟩
    induction e using Sym2.ind with
    | _ u v => rfl
  rw [hfilter, hinside, Finset.inter_univ] at hhand
  have hsum_le : ∑ u : Fin m, deg S u ≤ m := by
    calc ∑ u : Fin m, deg S u ≤ ∑ _u : Fin m, 1 := Finset.sum_le_sum fun u _ => hdeg u
      _ = m := by simp
  omega

/-- Direct bound for `K_3` (`I(K_3) ≤ 4 = 2^{⌊3^2/4⌋}`). -/
lemma triIndepCount_complete3_le : triIndepCount (completeGraph 3) ≤ 2 ^ (3 ^ 2 / 4) := by
  classical
  let target : Finset (Finset (UEdge 3)) :=
    (Finset.univ : Finset (UEdge 3)).powersetCard 0 ∪
    (Finset.univ : Finset (UEdge 3)).powersetCard 1
  have hle : triIndepCount (completeGraph 3) ≤ target.card := by
    unfold triIndepCount
    refine Finset.card_le_card_of_injOn edgeSet (fun S hS => ?_)
      (fun _ _ _ _ h => edgeSet_injective 3 h)
    have hcard := edgeSet_card_le_of_triIndep_complete (mem_triIndepFinset_iff.mp hS)
    have hle1 : (edgeSet S).card ≤ 1 := by omega
    dsimp only [target]
    rw [Finset.mem_coe, mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · left; exact ⟨Finset.subset_univ _, h0⟩
    · right; exact ⟨Finset.subset_univ _, h1⟩
  have htcard : target.card ≤ 4 := by
    calc target.card
        ≤ ((Finset.univ : Finset (UEdge 3)).powersetCard 0).card +
          ((Finset.univ : Finset (UEdge 3)).powersetCard 1).card := Finset.card_union_le _ _
      _ = (Fintype.card (UEdge 3)).choose 0 + (Fintype.card (UEdge 3)).choose 1 := by
          simp [Finset.card_powersetCard]
      _ = 4 := by rw [card_UEdge]; decide
  have h4 : 2 ^ (3 ^ 2 / 4) = 4 := by decide
  omega

/-- Direct bound for `K_5` (`I(K_5) ≤ 56 ≤ 64 = 2^{⌊5^2/4⌋}`). -/
lemma triIndepCount_complete5_le : triIndepCount (completeGraph 5) ≤ 2 ^ (5 ^ 2 / 4) := by
  classical
  let target : Finset (Finset (UEdge 5)) :=
    (Finset.univ : Finset (UEdge 5)).powersetCard 0 ∪
    (Finset.univ : Finset (UEdge 5)).powersetCard 1 ∪
    (Finset.univ : Finset (UEdge 5)).powersetCard 2
  have hle : triIndepCount (completeGraph 5) ≤ target.card := by
    unfold triIndepCount
    refine Finset.card_le_card_of_injOn edgeSet (fun S hS => ?_)
      (fun _ _ _ _ h => edgeSet_injective 5 h)
    have hcard := edgeSet_card_le_of_triIndep_complete (mem_triIndepFinset_iff.mp hS)
    have hle2 : (edgeSet S).card ≤ 2 := by omega
    dsimp only [target]
    rw [Finset.mem_coe, mem_union, mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard,
      Finset.mem_powersetCard]
    have hcases : (edgeSet S).card = 0 ∨ (edgeSet S).card = 1 ∨ (edgeSet S).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact Or.inl (Or.inl ⟨Finset.subset_univ _, h0⟩)
    · exact Or.inl (Or.inr ⟨Finset.subset_univ _, h1⟩)
    · exact Or.inr ⟨Finset.subset_univ _, h2⟩
  have htcard : target.card ≤ 56 := by
    dsimp only [target]
    have h1 := Finset.card_union_le
      ((Finset.univ : Finset (UEdge 5)).powersetCard 0 ∪
        (Finset.univ : Finset (UEdge 5)).powersetCard 1)
      ((Finset.univ : Finset (UEdge 5)).powersetCard 2)
    have h2 := Finset.card_union_le
      ((Finset.univ : Finset (UEdge 5)).powersetCard 0)
      ((Finset.univ : Finset (UEdge 5)).powersetCard 1)
    have h0' : ((Finset.univ : Finset (UEdge 5)).powersetCard 0).card = 1 := by
      rw [Finset.card_powersetCard, Finset.card_univ, card_UEdge]; decide
    have h1' : ((Finset.univ : Finset (UEdge 5)).powersetCard 1).card = 10 := by
      rw [Finset.card_powersetCard, Finset.card_univ, card_UEdge]; decide
    have h2' : ((Finset.univ : Finset (UEdge 5)).powersetCard 2).card = 45 := by
      rw [Finset.card_powersetCard, Finset.card_univ, card_UEdge]; decide
    omega
  have h64 : 2 ^ (5 ^ 2 / 4) = 64 := by decide
  omega

/-- Half-side bound for `K_{1, k, k}`: if `G` is complete tripartite with parts `{w}`, `X`, `Y`,
then the subset of `ℐ(G)` with no edge from `w` to `Y` has size at most `(2 ^ |Y| + 1) ^ |X|`. -/
lemma card_k1kk_half_le {n : ℕ} {G : Graph n} (hcm : IsCompleteMultipartite G)
    {w : Fin n} {X Y : Finset (Fin n)}
    (hparts : parts G = {X, Y, {w}})
    (hXY : X ≠ Y) (hXw : X ≠ {w}) (hYw : Y ≠ {w}) :
    ((triIndepFinset G).filter (fun S => ∀ y ∈ Y, ¬ adj S w y)).card ≤
      (2 ^ Y.card + 1) ^ X.card := by
  classical
  have hdisj := parts_pairwiseDisjoint hcm
  have hXmem : X ∈ parts G := by rw [hparts]; simp
  have hYmem : Y ∈ parts G := by rw [hparts]; simp
  have hwmem : ({w} : Finset (Fin n)) ∈ parts G := by rw [hparts]; simp
  have hdisjXY : Disjoint X Y := hdisj hXmem hYmem hXY
  have hdisjXw : Disjoint X {w} := hdisj hXmem hwmem hXw
  have hdisjYw : Disjoint Y {w} := hdisj hYmem hwmem hYw
  have hpart_eq : ∀ {Q : Finset (Fin n)}, Q ∈ parts G → ∀ x ∈ Q, partOf G x = Q := by
    intro Q hQ x hx
    rcases mem_image.mp hQ with ⟨z, _, rfl⟩
    exact (partOf_eq_iff_not_adj hcm x z).mpr (fun h => (mem_filter.mp hx).2 (adj_symm h))
  have hadj_diff : ∀ {Q₁ Q₂ : Finset (Fin n)}, Q₁ ∈ parts G → Q₂ ∈ parts G → Q₁ ≠ Q₂ →
      ∀ a ∈ Q₁, ∀ b ∈ Q₂, adj G a b := by
    intro Q₁ Q₂ hQ₁ hQ₂ hne a ha b hb
    by_contra hna
    have heq := (partOf_eq_iff_not_adj hcm a b).mpr hna
    rw [hpart_eq hQ₁ a ha, hpart_eq hQ₂ b hb] at heq
    exact hne heq
  have hnotadj_same : ∀ {Q : Finset (Fin n)}, Q ∈ parts G →
      ∀ a ∈ Q, ∀ b ∈ Q, ¬ adj G a b := by
    intro Q hQ a ha b hb
    exact (partOf_eq_iff_not_adj hcm a b).mp (by rw [hpart_eq hQ a ha, hpart_eq hQ b hb])
  have huniv : ∀ v : Fin n, v ∈ X ∨ v ∈ Y ∨ v = w := by
    intro v
    have hv : v ∈ (parts G).biUnion id := by rw [biUnion_parts_eq_univ]; exact mem_univ v
    rcases mem_biUnion.mp hv with ⟨Q, hQ, hvQ⟩
    rw [hparts] at hQ
    simp only [mem_insert, mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact Or.inl hvQ
    · exact Or.inr (Or.inl hvQ)
    · exact Or.inr (Or.inr (mem_singleton.mp hvQ))
  let dom : Finset (Σ X' : Finset (Fin n), Finset (Fin n × Fin n)) :=
    X.powerset.sigma fun X' => ((X \ X') ×ˢ Y).powerset
  have hdom_card : dom.card = (2 ^ Y.card + 1) ^ X.card := by
    rw [Finset.card_sigma]
    have h1 : ∑ X' ∈ X.powerset, (((X \ X') ×ˢ Y).powerset).card =
        ∑ X' ∈ X.powerset, (2 ^ Y.card) ^ (X.card - X'.card) := by
      refine Finset.sum_congr rfl fun X' hX' => ?_
      have hsdiff : (X \ X').card = X.card - X'.card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hX')
        omega
      rw [Finset.card_powerset, Finset.card_product, hsdiff, mul_comm, pow_mul]
    rw [h1, sum_powerset_pow_sub]
  rw [← hdom_card]
  refine Finset.card_le_card_of_injOn
    (fun S : Graph n => ⟨X.filter (adj S w), ((X \ X.filter (adj S w)) ×ˢ Y).filter (fun p => adj S p.1 p.2)⟩)
    (fun S _ => by
      dsimp only [dom]
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩)
    ?_
  intro S₁ hS₁ S₂ hS₂ heq
  rcases mem_filter.mp hS₁ with ⟨hS₁_mem, hS₁_noY⟩
  rcases mem_filter.mp hS₂ with ⟨hS₂_mem, hS₂_noY⟩
  have hS₁_ind := mem_triIndepFinset_iff.mp hS₁_mem
  have hS₂_ind := mem_triIndepFinset_iff.mp hS₂_mem
  have hX'eq : X.filter (adj S₁ w) = X.filter (adj S₂ w) := congrArg Sigma.fst heq
  have hMeq : ((X \ X.filter (adj S₁ w)) ×ˢ Y).filter (fun p => adj S₁ p.1 p.2) =
      ((X \ X.filter (adj S₂ w)) ×ˢ Y).filter (fun p => adj S₂ p.1 p.2) := by
    simpa [hX'eq] using eq_of_heq (Sigma.mk.inj heq).2
  -- Helper: in any S ∈ A_X, if x ∈ X and y ∈ Y and adj S w x, then ¬ adj S x y
  have hno_cross_of_w : ∀ S : Graph n, IsTriangleIndep G S →
      ∀ x ∈ X, ∀ y ∈ Y, adj S w x → ¬ adj S x y := by
    intro S hS x hx y hy hwx hxy
    have hGwx : adj G w x := hadj_diff hwmem hXmem hXw.symm w (mem_singleton_self w) x hx
    have hGxy : adj G x y := hadj_diff hXmem hYmem hXY x hx y hy
    have hGwy : adj G w y := hadj_diff hwmem hYmem hYw.symm w (mem_singleton_self w) y hy
    exact hS.2 w x y hGwx hGxy hGwy ⟨hwx, hxy⟩
  have hadj_iff : ∀ a b : Fin n, adj S₁ a b ↔ adj S₂ a b := by
    have haux : ∀ a b : Fin n,
        (a ∈ X ∧ b ∈ Y) ∨ (a = w ∧ b ∈ X) ∨ (a = w ∧ b ∈ Y) →
        (adj S₁ a b ↔ adj S₂ a b) := by
      rintro a b (⟨haX, hbY⟩ | ⟨ha, hbX⟩ | ⟨ha, hbY⟩)
      · by_cases hwa : adj S₁ w a
        · have hwa2 : adj S₂ w a := by
            have : a ∈ X.filter (adj S₂ w) := hX'eq ▸ mem_filter.mpr ⟨haX, hwa⟩
            exact (mem_filter.mp this).2
          exact ⟨fun h => absurd h (hno_cross_of_w S₁ hS₁_ind a haX b hbY hwa),
            fun h => absurd h (hno_cross_of_w S₂ hS₂_ind a haX b hbY hwa2)⟩
        · have hwa2 : ¬ adj S₂ w a := by
            intro h
            have : a ∈ X.filter (adj S₁ w) := hX'eq.symm ▸ mem_filter.mpr ⟨haX, h⟩
            exact hwa (mem_filter.mp this).2
          have ha_in1 : (a, b) ∈ (X \ X.filter (adj S₁ w)) ×ˢ Y :=
            mem_product.mpr ⟨mem_sdiff.mpr ⟨haX, by simp [hwa]⟩, hbY⟩
          have ha_in2 : (a, b) ∈ (X \ X.filter (adj S₂ w)) ×ˢ Y :=
            mem_product.mpr ⟨mem_sdiff.mpr ⟨haX, by simp [hwa2]⟩, hbY⟩
          constructor
          · intro h
            have : (a, b) ∈ ((X \ X.filter (adj S₂ w)) ×ˢ Y).filter (fun p => adj S₂ p.1 p.2) :=
              hMeq ▸ mem_filter.mpr ⟨ha_in1, h⟩
            exact (mem_filter.mp this).2
          · intro h
            have : (a, b) ∈ ((X \ X.filter (adj S₁ w)) ×ˢ Y).filter (fun p => adj S₁ p.1 p.2) :=
              hMeq.symm ▸ mem_filter.mpr ⟨ha_in2, h⟩
            exact (mem_filter.mp this).2
      · subst a
        constructor
        · intro h
          have : b ∈ X.filter (adj S₂ w) := hX'eq ▸ mem_filter.mpr ⟨hbX, h⟩
          exact (mem_filter.mp this).2
        · intro h
          have : b ∈ X.filter (adj S₁ w) := hX'eq.symm ▸ mem_filter.mpr ⟨hbX, h⟩
          exact (mem_filter.mp this).2
      · subst a
        exact ⟨fun h => absurd h (hS₁_noY b hbY), fun h => absurd h (hS₂_noY b hbY)⟩
    intro a b
    rcases huniv a with haX | haY | haw <;> rcases huniv b with hbX | hbY | hbw
    · exact ⟨fun h => absurd (isSubgraph_adj hS₁_ind.1 h) (hnotadj_same hXmem a haX b hbX),
        fun h => absurd (isSubgraph_adj hS₂_ind.1 h) (hnotadj_same hXmem a haX b hbX)⟩
    · exact haux a b (Or.inl ⟨haX, hbY⟩)
    · subst b; rw [adj_symm_iff S₁, adj_symm_iff S₂]; exact haux w a (Or.inr (Or.inl ⟨rfl, haX⟩))
    · rw [adj_symm_iff S₁, adj_symm_iff S₂]; exact haux b a (Or.inl ⟨hbX, haY⟩)
    · exact ⟨fun h => absurd (isSubgraph_adj hS₁_ind.1 h) (hnotadj_same hYmem a haY b hbY),
        fun h => absurd (isSubgraph_adj hS₂_ind.1 h) (hnotadj_same hYmem a haY b hbY)⟩
    · subst b; rw [adj_symm_iff S₁, adj_symm_iff S₂]; exact haux w a (Or.inr (Or.inr ⟨rfl, haY⟩))
    · subst a; exact haux w b (Or.inr (Or.inl ⟨rfl, hbX⟩))
    · subst a; exact haux w b (Or.inr (Or.inr ⟨rfl, hbY⟩))
    · subst a; subst b; simp [adj_irrefl]
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
    have hmk : (⟨s(x, y), he⟩ : UEdge n) = mkEdge hxy := rfl
    rw [hmk]
    rcases zmod2_eq_zero_or_one (S₁ (mkEdge hxy)) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (S₂ (mkEdge hxy)) with h2 | h2
    · rw [h1, h2]
    · exfalso; have := (hadj_iff x y).mpr ((adj_iff_mkEdge S₂ hxy).mpr h2)
      rw [adj_iff_mkEdge S₁ hxy, h1] at this; exact zero_ne_one this
    · exfalso; have := (hadj_iff x y).mp ((adj_iff_mkEdge S₁ hxy).mpr h1)
      rw [adj_iff_mkEdge S₂ hxy, h2] at this; exact zero_ne_one this
    · rw [h1, h2]

/-- Direct bound for `K_{1, k, k}` (`k ≥ 2`): `I(G) ≤ 2 * (2^k + 1)^k ≤ 2^{⌊(2k+1)^2 / 4⌋}`. -/
lemma triIndepCount_k1kk_le {n k : ℕ} (hk : 2 ≤ k) (hn : n = 2 * k + 1)
    {G : Graph n} (hcm : IsCompleteMultipartite G)
    {w : Fin n} {X Y : Finset (Fin n)}
    (hparts : parts G = {X, Y, {w}})
    (hXcard : X.card = k) (hYcard : Y.card = k) :
    triIndepCount G ≤ 2 ^ (n ^ 2 / 4) := by
  classical
  have hXw : X ≠ {w} := fun h => by rw [h, Finset.card_singleton] at hXcard; omega
  have hYw : Y ≠ {w} := fun h => by rw [h, Finset.card_singleton] at hYcard; omega
  have hXY : X ≠ Y := by
    intro heq
    have hsum := sum_card_parts hcm
    rw [hparts, heq] at hsum
    have hset : ({Y, Y, ({w} : Finset (Fin n))} : Finset (Finset (Fin n))) = {Y, {w}} := by
      ext Q; simp
    rw [hset, Finset.sum_pair hYw, Finset.card_singleton, hYcard] at hsum
    omega
  have hXmem : X ∈ parts G := by rw [hparts]; simp
  have hYmem : Y ∈ parts G := by rw [hparts]; simp
  have hwmem : ({w} : Finset (Fin n)) ∈ parts G := by rw [hparts]; simp
  have hpart_eq : ∀ {Q : Finset (Fin n)}, Q ∈ parts G → ∀ x ∈ Q, partOf G x = Q := by
    intro Q hQ x hx
    rcases mem_image.mp hQ with ⟨z, _, rfl⟩
    exact (partOf_eq_iff_not_adj hcm x z).mpr (fun h => (mem_filter.mp hx).2 (adj_symm h))
  have hadj_diff : ∀ {Q₁ Q₂ : Finset (Fin n)}, Q₁ ∈ parts G → Q₂ ∈ parts G → Q₁ ≠ Q₂ →
      ∀ a ∈ Q₁, ∀ b ∈ Q₂, adj G a b := by
    intro Q₁ Q₂ hQ₁ hQ₂ hne a ha b hb
    by_contra hna
    have heq := (partOf_eq_iff_not_adj hcm a b).mpr hna
    rw [hpart_eq hQ₁ a ha, hpart_eq hQ₂ b hb] at heq
    exact hne heq
  let AX := (triIndepFinset G).filter (fun S => ∀ y ∈ Y, ¬ adj S w y)
  let AY := (triIndepFinset G).filter (fun S => ∀ x ∈ X, ¬ adj S w x)
  have hcov : triIndepFinset G ⊆ AX ∪ AY := by
    intro S hS
    rw [mem_union, mem_filter, mem_filter]
    by_cases hY : ∀ y ∈ Y, ¬ adj S w y
    · exact Or.inl ⟨hS, hY⟩
    · right
      refine ⟨hS, fun x hx hwx => ?_⟩
      push Not at hY
      rcases hY with ⟨y, hy, hwy⟩
      have hGwx : adj G w x := hadj_diff hwmem hXmem hXw.symm w (mem_singleton_self w) x hx
      have hGwy : adj G w y := hadj_diff hwmem hYmem hYw.symm w (mem_singleton_self w) y hy
      have hGxy : adj G x y := hadj_diff hXmem hYmem hXY x hx y hy
      exact (mem_triIndepFinset_iff.mp hS).2 x w y (adj_symm hGwx) hGwy hGxy ⟨adj_symm hwx, hwy⟩
  have hAX : AX.card ≤ (2 ^ k + 1) ^ k := by
    simpa [hXcard, hYcard] using card_k1kk_half_le hcm hparts hXY hXw hYw
  have hparts_swap : parts G = {Y, X, {w}} := by
    rw [hparts]; ext Q; simp [or_left_comm]
  have hAY : AY.card ≤ (2 ^ k + 1) ^ k := by
    simpa [hXcard, hYcard] using card_k1kk_half_le hcm hparts_swap hXY.symm hYw hXw
  have hsq : n ^ 2 / 4 = k ^ 2 + k := by
    rw [hn]
    have h : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [h]; omega
  calc triIndepCount G ≤ (AX ∪ AY).card := Finset.card_le_card hcov
    _ ≤ AX.card + AY.card := Finset.card_union_le AX AY
    _ ≤ (2 ^ k + 1) ^ k + (2 ^ k + 1) ^ k := Nat.add_le_add hAX hAY
    _ = 2 * (2 ^ k + 1) ^ k := by ring
    _ ≤ 2 ^ (k ^ 2 + k) := k1kk_arith_bound k hk
    _ = 2 ^ (n ^ 2 / 4) := by rw [hsq]

/-! ## Section 6: Theorem `thm:dual` (`D_{K_3}(n) = D_{C_odd}(n) = 2^{⌊n^2/4⌋}`) and Corollary `cor:lemma1` -/

lemma sq_div_four_succ (m : ℕ) : (m + 1) ^ 2 / 4 = m ^ 2 / 4 + (m + 1) / 2 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    have h2 : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [h1, h2]; omega
  · have h1 : (2 * k + 1 + 1) ^ 2 = 4 * (k * k + 2 * k + 1) := by ring
    have h2 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    rw [h1, h2]; omega

/-- **Core Counting Bound (all `n : ℕ`):** Every graph `G` on `Fin n` has at most
`2 ^ ⌊n^2 / 4⌋` triangle-independent subgraphs (`I(G) ≤ 2 ^ ⌊n^2 / 4⌋`). -/
theorem triIndepCount_le_two_pow_sq_div_four :
    ∀ (n : ℕ) (G : Graph n), triIndepCount G ≤ 2 ^ (n ^ 2 / 4)
  | 0, G => by
    have hcard : triIndepCount G ≤ Fintype.card (Graph 0) := by
      unfold triIndepCount
      exact Finset.card_le_univ _
    rw [card_graph 0] at hcard
    simpa using hcard
  | m + 1, G₀ => by
    classical
    obtain ⟨G, hcm, hmax⟩ := exists_completeMultipartite_max_triIndepCount (m + 1)
    refine le_trans (hmax G₀) ?_
    let n : ℕ := m + 1
    let k : ℕ := n / 2
    have hparts_ne : (parts G).Nonempty := ⟨partOf G ⟨0, Nat.succ_pos m⟩, mem_image_of_mem _ (mem_univ _)⟩
    obtain ⟨P₁, hP₁mem, hP₁max⟩ := Finset.exists_max_image (parts G) Finset.card hparts_ne
    let a : ℕ := P₁.card
    have ha_pos : 1 ≤ a := card_pos_of_mem_parts hP₁mem
    have hsum_all : ∑ Q ∈ parts G, Q.card = n := sum_card_parts hcm
    -- If r ≤ 2, G is bipartite, so |E(G)| ≤ n^2/4 and I(G) ≤ 2^|E(G)| ≤ 2^(n^2/4).
    by_cases hr2 : (parts G).card ≤ 2
    · let col : Fin n → Bool := fun x => decide (x ∈ P₁)
      have hG_sub : edgeSet G ⊆ crossEdges col := by
        intro ⟨e, he⟩ heG
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
          have hmk : (⟨s(x, y), he⟩ : UEdge n) = mkEdge hxy := rfl
          rw [hmk] at heG ⊢
          have hadj : adj G x y := (mem_edgeSet_mkEdge_iff hxy).mp heG
          simp only [crossEdges, mem_filter, mem_univ, true_and, isCrossEdge_mkEdge, bne_iff_ne]
          intro hcol_eq
          have hpart_eq : ∀ z ∈ P₁, partOf G z = P₁ := by
            intro z hz
            rcases mem_image.mp hP₁mem with ⟨w, _, rfl⟩
            exact (partOf_eq_iff_not_adj hcm z w).mpr (fun h => (mem_filter.mp hz).2 (adj_symm h))
          by_cases hxP : x ∈ P₁
          · have hyP : y ∈ P₁ := by simpa [col, hxP] using hcol_eq.symm
            have := (partOf_eq_iff_not_adj hcm x y).mp (by rw [hpart_eq x hxP, hpart_eq y hyP])
            exact this hadj
          · have hyP : y ∉ P₁ := by simpa [col, hxP] using hcol_eq.symm
            have hpx_ne : partOf G x ≠ P₁ := fun h => hxP (h ▸ mem_partOf_self G x)
            have hpy_ne : partOf G y ≠ P₁ := fun h => hyP (h ▸ mem_partOf_self G y)
            have hpx_eq_py : partOf G x = partOf G y := by
              by_contra hneq
              have h3 : ({P₁, partOf G x, partOf G y} : Finset (Finset (Fin n))) ⊆ parts G := by
                intro Q hQ
                simp only [mem_insert, mem_singleton] at hQ
                rcases hQ with rfl | rfl | rfl
                · exact hP₁mem
                · exact mem_image_of_mem _ (mem_univ x)
                · exact mem_image_of_mem _ (mem_univ y)
              have hcard3 := Finset.card_le_card h3
              rw [Finset.card_insert_of_notMem (by simp [hpx_ne.symm, hpy_ne.symm]),
                Finset.card_pair hneq] at hcard3
              omega
            exact ((partOf_eq_iff_not_adj hcm x y).mp hpx_eq_py) hadj
      have hG_tri_le : triIndepCount G ≤ 2 ^ (edgeSet G).card := by
        have hsub_sp : triIndepFinset G ⊆ submoduleFinset (supportSubspace (edgeSet G)) := by
          intro S hS
          rw [mem_submoduleFinset, mem_supportSubspace]
          intro e he
          rcases zmod2_eq_zero_or_one (S e) with h0 | h1
          · exact h0
          · exact absurd (mem_edgeSet_iff.mpr ((mem_triIndepFinset_iff.mp hS).1 e h1)) he
        calc triIndepCount G ≤ (submoduleFinset (supportSubspace (edgeSet G))).card :=
              Finset.card_le_card hsub_sp
          _ = 2 ^ (edgeSet G).card := by rw [card_submoduleFinset, finrank_supportSubspace]
      have hE_le : (edgeSet G).card ≤ n ^ 2 / 4 := by
        calc (edgeSet G).card ≤ (crossEdges col).card := Finset.card_le_card hG_sub
          _ = (Finset.univ.filter (fun v : Fin n => col v = true)).card *
              (Finset.univ.filter (fun v : Fin n => col v = false)).card := card_crossEdges_eq col
          _ ≤ n ^ 2 / 4 := mul_le_sq_div_four (card_filter_true_add_false col)
      exact le_trans hG_tri_le (Nat.pow_le_pow_right (by omega) hE_le)
    · -- r ≥ 3
      have hr3 : 3 ≤ (parts G).card := by omega
      obtain ⟨v, hvP₁⟩ := Finset.card_pos.mp (by omega : 0 < P₁.card)
      have hpart_v : partOf G v = P₁ := by
        rcases mem_image.mp hP₁mem with ⟨w, _, rfl⟩
        exact (partOf_eq_iff_not_adj hcm v w).mpr (fun h => (mem_filter.mp hvP₁).2 (adj_symm h))
      let otherParts := (parts G).erase P₁
      have hother_sum : ∑ Q ∈ otherParts, Q.card = n - a := by
        have h := Finset.add_sum_erase (parts G) Finset.card hP₁mem
        change P₁.card + ∑ Q ∈ otherParts, Q.card = ∑ Q ∈ parts G, Q.card at h
        dsimp only [a]
        omega
      have hother_card : 2 ≤ otherParts.card := by
        rw [Finset.card_erase_of_mem hP₁mem]; omega
      let L := 1 + ∑ Q ∈ otherParts, (2 ^ Q.card - 1)
      -- Deletion + IH: suffices to show L ≤ 2 ^ k
      have hdel_suff : L ≤ 2 ^ k → triIndepCount G ≤ 2 ^ (n ^ 2 / 4) := by
        intro hL
        have hdel := triIndepCount_le_deletion hcm v
        rw [hpart_v] at hdel
        have hih := triIndepCount_le_two_pow_sq_div_four m (delVert G v)
        calc triIndepCount G ≤ L * triIndepCount (delVert G v) := hdel
          _ ≤ 2 ^ k * 2 ^ (m ^ 2 / 4) := Nat.mul_le_mul hL hih
          _ = 2 ^ (m ^ 2 / 4 + k) := by rw [← pow_add, add_comm]
          _ = 2 ^ (n ^ 2 / 4) := by rw [sq_div_four_succ m]
      -- Case 1: n - a ≤ k
      by_cases hcase1 : n - a ≤ k
      · apply hdel_suff
        have hsum_le := sum_two_pow_sub_one_le otherParts Finset.card
        rw [hother_sum] at hsum_le
        have h1 : 1 ≤ 2 ^ (n - a) := Nat.one_le_pow _ 2 (by omega)
        calc L ≤ 2 ^ (n - a) := by omega
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hcase1
      · -- Now n - a > k, so a ≤ n - k - 1.
        have hLa_bound : (L - 1) * a ≤ (n - a) * (2 ^ a - 1) := by
          have h1 : L - 1 = ∑ Q ∈ otherParts, (2 ^ Q.card - 1) := by omega
          rw [h1, Finset.sum_mul]
          calc ∑ Q ∈ otherParts, (2 ^ Q.card - 1) * a
              ≤ ∑ Q ∈ otherParts, (2 ^ a - 1) * Q.card := by
                refine Finset.sum_le_sum fun Q hQ => ?_
                have hQmem := Finset.mem_of_mem_erase hQ
                exact two_pow_sub_one_mul_le (card_pos_of_mem_parts hQmem) (hP₁max Q hQmem)
            _ = (2 ^ a - 1) * ∑ Q ∈ otherParts, Q.card := (Finset.mul_sum _ _ _).symm
            _ = (n - a) * (2 ^ a - 1) := by rw [hother_sum, mul_comm]
        rcases Nat.even_or_odd' n with ⟨k', hn_even | hn_odd⟩
        · -- Case 2: n = 2 * k is even; a ≤ k - 1, so k ≥ 2.
          have hk_eq : k = k' := by omega
          have ha_le : a ≤ k - 1 := by omega
          have hk2 : 2 ≤ k := by omega
          apply hdel_suff
          have hmono := weighted_g_mono ha_pos ha_le (by omega : 2 * (k - 1) + 2 ≤ n)
          have hcomb : (L - 1) * (k - 1) * a ≤ (k + 1) * (2 ^ (k - 1) - 1) * a := by
            have hnk : n - (k - 1) = k + 1 := by omega
            calc (L - 1) * (k - 1) * a = ((L - 1) * a) * (k - 1) := by ring
              _ ≤ ((n - a) * (2 ^ a - 1)) * (k - 1) := Nat.mul_le_mul_right _ hLa_bound
              _ ≤ (n - (k - 1)) * (2 ^ (k - 1) - 1) * a := hmono
              _ = (k + 1) * (2 ^ (k - 1) - 1) * a := by rw [hnk]
          have hred : (L - 1) * (k - 1) ≤ (k + 1) * (2 ^ (k - 1) - 1) :=
            Nat.le_of_mul_le_mul_right hcomb (by omega : 0 < a)
          by_cases hk_eq2 : k = 2
          · rw [hk_eq2] at hred ⊢
            have : (L - 1) * 1 ≤ 3 * (2 ^ 1 - 1) := hred
            have h2k : 2 ^ 2 = 4 := by decide
            omega
          · have hk3 : 3 ≤ k := by omega
            have h2fac : k + 1 ≤ 2 * (k - 1) := by omega
            have h2pow : 2 * (2 ^ (k - 1) - 1) = 2 ^ k - 2 := by
              have hks : k = (k - 1) + 1 := by omega
              have hp : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
              conv_rhs => rw [hks, pow_succ]
              omega
            have hred2 : (L - 1) * (k - 1) ≤ (2 ^ k - 2) * (k - 1) := by
              calc (L - 1) * (k - 1) ≤ (k + 1) * (2 ^ (k - 1) - 1) := hred
                _ ≤ (2 * (k - 1)) * (2 ^ (k - 1) - 1) := Nat.mul_le_mul_right _ h2fac
                _ = (2 * (2 ^ (k - 1) - 1)) * (k - 1) := by ring
                _ = (2 ^ k - 2) * (k - 1) := by rw [h2pow]
            have hL1 : L - 1 ≤ 2 ^ k - 2 :=
              Nat.le_of_mul_le_mul_right hred2 (by omega : 0 < k - 1)
            have h2k : 2 ≤ 2 ^ k := by
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        · -- Odd n = 2 * k + 1
          have hk_eq : k = k' := by omega
          have ha_le_k : a ≤ k := by omega
          by_cases hcase3 : a ≤ k - 1
          · -- Case 3: n = 2 * k + 1 and a ≤ k - 1 (so k ≥ 2)
            have hk2 : 2 ≤ k := by omega
            by_cases hk_eq2 : k = 2
            · -- k = 2, n = 5, a = 1: G = completeGraph 5
              have hn5 : n = 5 := by omega
              have ha1 : a = 1 := by omega
              have hG_comp : G = completeGraph n := by
                ext ⟨e, he⟩
                induction e using Sym2.ind with
                | _ x y =>
                  have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
                  have hmk : (⟨s(x, y), he⟩ : UEdge n) = mkEdge hxy := rfl
                  rw [hmk]
                  have hadj : adj G x y := by
                    by_contra hna
                    have hy_mem : y ∈ partOf G x := mem_filter.mpr ⟨mem_univ y, hna⟩
                    have hx_mem : x ∈ partOf G x := mem_partOf_self G x
                    have hle1 : (partOf G x).card ≤ 1 := by
                      have := hP₁max (partOf G x) (mem_image_of_mem _ (mem_univ x))
                      omega
                    have hge2 : 2 ≤ (partOf G x).card := by
                      have hsub : ({x, y} : Finset (Fin n)) ⊆ partOf G x := by
                        intro z hz
                        simp only [mem_insert, mem_singleton] at hz
                        rcases hz with rfl | rfl <;> assumption
                      have hc := Finset.card_le_card hsub
                      rw [Finset.card_pair hxy] at hc
                      exact hc
                    omega
                  exact (adj_iff_mkEdge G hxy).mp hadj
              rw [hG_comp]
              have : ∀ (n' : ℕ) (h : n' = 5),
                  triIndepCount (completeGraph n') ≤ 2 ^ (n' ^ 2 / 4) := by
                rintro _ rfl; exact triIndepCount_complete5_le
              exact this n hn5
            · -- k ≥ 3
              apply hdel_suff
              have hmono := weighted_g_mono ha_pos hcase3 (by omega : 2 * (k - 1) + 2 ≤ n)
              have hcomb : (L - 1) * (k - 1) * a ≤ (k + 2) * (2 ^ (k - 1) - 1) * a := by
                have hnk : n - (k - 1) = k + 2 := by omega
                calc (L - 1) * (k - 1) * a = ((L - 1) * a) * (k - 1) := by ring
                  _ ≤ ((n - a) * (2 ^ a - 1)) * (k - 1) := Nat.mul_le_mul_right _ hLa_bound
                  _ ≤ (n - (k - 1)) * (2 ^ (k - 1) - 1) * a := hmono
                  _ = (k + 2) * (2 ^ (k - 1) - 1) * a := by rw [hnk]
              have hred : (L - 1) * (k - 1) ≤ (k + 2) * (2 ^ (k - 1) - 1) :=
                Nat.le_of_mul_le_mul_right hcomb (by omega : 0 < a)
              by_cases hk_eq3 : k = 3
              · rw [hk_eq3] at hred ⊢
                have : (L - 1) * 2 ≤ 5 * (2 ^ 2 - 1) := hred
                have h23 : 2 ^ 3 = 8 := by decide
                omega
              · have hk4 : 4 ≤ k := by omega
                have h2fac : k + 2 ≤ 2 * (k - 1) := by omega
                have h2pow : 2 * (2 ^ (k - 1) - 1) = 2 ^ k - 2 := by
                  have hks : k = (k - 1) + 1 := by omega
                  have hp : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
                  conv_rhs => rw [hks, pow_succ]
                  omega
                have hred2 : (L - 1) * (k - 1) ≤ (2 ^ k - 2) * (k - 1) := by
                  calc (L - 1) * (k - 1) ≤ (k + 2) * (2 ^ (k - 1) - 1) := hred
                    _ ≤ (2 * (k - 1)) * (2 ^ (k - 1) - 1) := Nat.mul_le_mul_right _ h2fac
                    _ = (2 * (2 ^ (k - 1) - 1)) * (k - 1) := by ring
                    _ = (2 ^ k - 2) * (k - 1) := by rw [h2pow]
                have hL1 : L - 1 ≤ 2 ^ k - 2 :=
                  Nat.le_of_mul_le_mul_right hred2 (by omega : 0 < k - 1)
                have h2k : 2 ≤ 2 ^ k := by
                  calc 2 = 2 ^ 1 := by decide
                    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
                omega
          · -- Case 4: n = 2 * k + 1 and a = k (so k ≥ 1)
            have ha_eq : a = k := by omega
            have hk1 : 1 ≤ k := by omega
            have hother_ne : otherParts.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨P₂, hP₂mem, hP₂max⟩ := Finset.exists_max_image otherParts Finset.card hother_ne
            let a₂ : ℕ := P₂.card
            have hP₂_in : P₂ ∈ parts G := Finset.mem_of_mem_erase hP₂mem
            have ha₂_pos : 1 ≤ a₂ := card_pos_of_mem_parts hP₂_in
            have ha₂_le : a₂ ≤ k := by
              have := hP₁max P₂ hP₂_in; omega
            by_cases ha₂_eq : a₂ = k
            · -- Subcase 4a: a₂ = k, so G = K_{1, k, k}
              by_cases hk_eq1 : k = 1
              · -- k = 1, n = 3, a = 1: G = completeGraph 3
                have hn3 : n = 3 := by omega
                have hG_comp : G = completeGraph n := by
                  ext ⟨e, he⟩
                  induction e using Sym2.ind with
                  | _ x y =>
                    have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
                    have hmk : (⟨s(x, y), he⟩ : UEdge n) = mkEdge hxy := rfl
                    rw [hmk]
                    have hadj : adj G x y := by
                      by_contra hna
                      have hy_mem : y ∈ partOf G x := mem_filter.mpr ⟨mem_univ y, hna⟩
                      have hx_mem : x ∈ partOf G x := mem_partOf_self G x
                      have hle1 : (partOf G x).card ≤ 1 := by
                        have := hP₁max (partOf G x) (mem_image_of_mem _ (mem_univ x))
                        omega
                      have hge2 : 2 ≤ (partOf G x).card := by
                        have hsub : ({x, y} : Finset (Fin n)) ⊆ partOf G x := by
                          intro z hz
                          simp only [mem_insert, mem_singleton] at hz
                          rcases hz with rfl | rfl <;> assumption
                        have hc := Finset.card_le_card hsub
                        rw [Finset.card_pair hxy] at hc
                        exact hc
                      omega
                    exact (adj_iff_mkEdge G hxy).mp hadj
                rw [hG_comp]
                have : ∀ (n' : ℕ) (h : n' = 3),
                    triIndepCount (completeGraph n') ≤ 2 ^ (n' ^ 2 / 4) := by
                  rintro _ rfl; exact triIndepCount_complete3_le
                exact this n hn3
              · -- k ≥ 2: G is K_{1, k, k} with parts {P₁, P₂, {w}}
                have hk2 : 2 ≤ k := by omega
                let remParts := otherParts.erase P₂
                have hrem_sum : ∑ Q ∈ remParts, Q.card = 1 := by
                  have h := Finset.add_sum_erase otherParts Finset.card hP₂mem
                  change P₂.card + ∑ Q ∈ remParts, Q.card = ∑ Q ∈ otherParts, Q.card at h
                  have hP₂c : P₂.card = k := ha₂_eq
                  omega
                have hrem_card : remParts.card = 1 := by
                  have hle : remParts.card ≤ ∑ Q ∈ remParts, Q.card := by
                    calc remParts.card = ∑ _Q ∈ remParts, 1 := by simp
                      _ ≤ ∑ Q ∈ remParts, Q.card :=
                        Finset.sum_le_sum fun Q hQ =>
                          card_pos_of_mem_parts (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ))
                  have hge : 1 ≤ remParts.card := by
                    rw [Finset.card_erase_of_mem hP₂mem]; omega
                  omega
                obtain ⟨P₃, hrem_eq⟩ := Finset.card_eq_one.mp hrem_card
                have hP₃card : P₃.card = 1 := by
                  rw [hrem_eq, Finset.sum_singleton] at hrem_sum; exact hrem_sum
                obtain ⟨w, hP₃eq⟩ := Finset.card_eq_one.mp hP₃card
                have hparts_eq : parts G = {P₁, P₂, {w}} := by
                  have h1 : otherParts = insert P₂ remParts :=
                    (Finset.insert_erase hP₂mem).symm
                  have h2 : parts G = insert P₁ otherParts :=
                    (Finset.insert_erase hP₁mem).symm
                  rw [h2, h1, hrem_eq, hP₃eq]
                exact triIndepCount_k1kk_le hk2 (by omega) hcm hparts_eq ha_eq ha₂_eq
            · -- a₂ ≤ k - 1
              by_cases ha₂_ge2 : 2 ≤ a₂
              · -- Subcase 4b: 2 ≤ a₂ ≤ k - 1 (so k ≥ 3)
                have hk3 : 3 ≤ k := by omega
                apply hdel_suff
                let remParts := otherParts.erase P₂
                have hrem_sum : ∑ Q ∈ remParts, Q.card = k + 1 - a₂ := by
                  have h := Finset.add_sum_erase otherParts Finset.card hP₂mem
                  change P₂.card + ∑ Q ∈ remParts, Q.card = ∑ Q ∈ otherParts, Q.card at h
                  dsimp only [a₂]
                  omega
                have hrem_le := sum_two_pow_sub_one_le remParts Finset.card
                rw [hrem_sum] at hrem_le
                have hL_split : L = 1 + (2 ^ a₂ - 1) + ∑ Q ∈ remParts, (2 ^ Q.card - 1) := by
                  have h := Finset.add_sum_erase otherParts (fun Q : Finset (Fin n) => 2 ^ Q.card - 1) hP₂mem
                  change (2 ^ a₂ - 1) + ∑ Q ∈ remParts, (2 ^ Q.card - 1) =
                    ∑ Q ∈ otherParts, (2 ^ Q.card - 1) at h
                  dsimp only [L]
                  omega
                have hconv := two_pow_convex_pair ha₂_ge2 (by omega : a₂ ≤ k - 1)
                have h2a₂ : 1 ≤ 2 ^ a₂ := Nat.one_le_pow _ 2 (by omega)
                have h2r : 1 ≤ 2 ^ (k + 1 - a₂) := Nat.one_le_pow _ 2 (by omega)
                have h2k1 : 4 ≤ 2 ^ (k - 1) := by
                  calc 4 = 2 ^ 2 := by decide
                    _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
                have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
                  have hks : k = (k - 1) + 1 := by omega
                  conv_lhs => rw [hks, pow_succ]
                  ring
                omega
              · -- Subcase 4c: a₂ = 1 (and since a₂ < k, k ≥ 2)
                have hk2 : 2 ≤ k := by omega
                apply hdel_suff
                have hall1 : ∀ Q ∈ otherParts, 2 ^ Q.card - 1 = Q.card := by
                  intro Q hQ
                  have h1 : 1 ≤ Q.card := card_pos_of_mem_parts (Finset.mem_of_mem_erase hQ)
                  have h2 : Q.card ≤ a₂ := hP₂max Q hQ
                  have hQ1 : Q.card = 1 := by omega
                  rw [hQ1]; decide
                have hL_eq : L = k + 2 := by
                  have hsum_eq : ∑ Q ∈ otherParts, (2 ^ Q.card - 1) = ∑ Q ∈ otherParts, Q.card :=
                    Finset.sum_congr rfl hall1
                  omega
                rw [hL_eq]
                exact add_two_le_two_pow k hk2

/-- **Theorem `thm:dual` (Part 1):** `D_{K_3}(n) = 2 ^ ⌊n^2 / 4⌋` for every `n : ℕ`. -/
theorem D_K3_eq (n : ℕ) : D_K3 n = 2 ^ (n ^ 2 / 4) := by
  apply le_antisymm
  · rw [D_K3_eq_sup_triIndepCount, Finset.sup_le_iff]
    intro G _
    exact triIndepCount_le_two_pow_sq_div_four n G
  · exact le_trans (two_pow_le_D_Codd n) (D_Codd_le_D_K3 n)

/-- **Theorem `thm:dual` (Part 2):** `D_{C_odd}(n) = 2 ^ ⌊n^2 / 4⌋` for every `n : ℕ`. -/
theorem D_Codd_eq (n : ℕ) : D_Codd n = 2 ^ (n ^ 2 / 4) := by
  apply le_antisymm
  · exact le_trans (D_Codd_le_D_K3 n) (le_of_eq (D_K3_eq n))
  · exact two_pow_le_D_Codd n

/-- **Corollary `cor:lemma1` (equivalence for `K_3`):** For every `n : ℕ`,
`M_{K_3}(n) * D_{K_3}(n) ≤ 2 ^ C(n, 2) ↔ M_{K_3}(n) ≤ 2 ^ (C(n, 2) - ⌊n^2 / 4⌋)`. -/
theorem lemma1_iff_bipartiteBound_K3 (n : ℕ) :
    M_K3 n * D_K3 n ≤ 2 ^ n.choose 2 ↔ M_K3 n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4) := by
  rw [D_K3_eq n]
  have hle := sq_div_four_le_choose_two n
  have hpow : 2 ^ n.choose 2 = 2 ^ (n.choose 2 - n ^ 2 / 4) * 2 ^ (n ^ 2 / 4) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  exact Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)

/-- **Corollary `cor:lemma1` (equivalence for `C_odd`):** For every `n : ℕ`,
`M_{C_odd}(n) * D_{C_odd}(n) ≤ 2 ^ C(n, 2) ↔ M_{C_odd}(n) ≤ 2 ^ (C(n, 2) - ⌊n^2 / 4⌋)`. -/
theorem lemma1_iff_bipartiteBound_Codd (n : ℕ) :
    M_Codd n * D_Codd n ≤ 2 ^ n.choose 2 ↔ M_Codd n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4) := by
  rw [D_Codd_eq n]
  have hle := sq_div_four_le_choose_two n
  have hpow : 2 ^ n.choose 2 = 2 ^ (n.choose 2 - n ^ 2 / 4) * 2 ^ (n ^ 2 / 4) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  exact Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)

end TriangleFreeCodeCap
