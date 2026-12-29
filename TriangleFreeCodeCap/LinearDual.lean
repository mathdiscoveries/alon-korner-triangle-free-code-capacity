module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import TriangleFreeCodeCap.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Mantel's Theorem (with Equality Case) and Extremal Linear Dual Families

Unconditional pure-kernel Lean 4 formalization of Theorem `thm:lindual` (linear families in the
dual Alon–Körner problem) and the exact `n = 3` classification for `TriangleFreeCodeCap`:

1. **Edge sets, vertex degrees, and Mantel's theorem with equality (`mantel_theorem`,
   `mantel_equality`):**
   - For every `n : ℕ` and triangle-free graph `G : Graph n`, `graphWeight G ≤ n ^ 2 / 4`.
   - Equality `graphWeight G = n ^ 2 / 4` holds if and only if `edgeSet G = crossEdges P`
     for some balanced bipartition `P : Fin n → Bool`.
2. **Linear triangle-free families (`IsLinearTriangleFreeFamily`):**
   - `DualCapacity.lean` proves the equivalence
     `IsLinearTriangleFreeFamily S ↔ IsTriangleFreeDiffFamily (submoduleFinset S)`.
   - Triangle cocycle law: on the support `H` of `S`, every triangle `{e, f, g} ⊆ H` satisfies
     `G e + G f + G g = 0` for all `G ∈ S`.
3. **Theorem `thm:lindual` (`finrank_le_of_isLinearTriangleFreeFamily`,
   `linearDual_extremal_iff_ne_three`):**
   - For every `n : ℕ` and linear triangle-free family `S : Submodule (ZMod 2) (Graph n)`,
     `Module.finrank (ZMod 2) S ≤ n ^ 2 / 4`.
   - For every `n ≠ 3`, `Module.finrank (ZMod 2) S = n ^ 2 / 4` if and only if
     `∃ P : Fin n → Bool, IsBalancedPart P ∧ S = supportSubspace (crossEdges P)`.
4. **Exact `n = 3` classification (`linearDual_extremal_n3_iff`):**
   - At `n = 3`, a linear triangle-free family `S` has dimension `2 = 3 ^ 2 / 4` if and only if
     `S = supportSubspace (crossEdges P)` for a balanced bipartition `P` (3 subspaces) OR
     `S = evenWeightSubspace 3` (the 4th subspace of all even-weight graphs on 3 vertices).
   - Each balanced cross-edge subspace on 3 vertices (the subgraphs of a path with two edges) is
     a linear triangle-free family of dimension `2`, the three are pairwise distinct, and exactly
     four linear triangle-free families on 3 vertices have dimension `2`
     (`ncard_linearTriangleFree_dim_two_three`).
-/

@[expose] public section

namespace TriangleFreeCodeCap

open Finset

/-! ## Section 1: Edge Sets, Indicator Graphs, and Degrees -/

/-- The finset of edges present in `G : Graph n`. -/
def edgeSet {n : ℕ} (G : Graph n) : Finset (UEdge n) :=
  Finset.univ.filter (fun e : UEdge n => G e = 1)

/-- The indicator graph of an edge subset `S : Finset (UEdge n)`. -/
def indicatorGraph {n : ℕ} (S : Finset (UEdge n)) : Graph n :=
  fun e => if e ∈ S then 1 else 0

lemma card_edgeSet {n : ℕ} (G : Graph n) : (edgeSet G).card = graphWeight G := rfl

lemma mem_edgeSet_iff {n : ℕ} {G : Graph n} {e : UEdge n} :
    e ∈ edgeSet G ↔ G e = 1 := by
  simp [edgeSet]

lemma mem_edgeSet_mkEdge_iff {n : ℕ} {G : Graph n} {u v : Fin n} (h : u ≠ v) :
    mkEdge h ∈ edgeSet G ↔ adj G u v := by
  rw [mem_edgeSet_iff, adj_iff_mkEdge]

lemma edgeSet_indicatorGraph {n : ℕ} (S : Finset (UEdge n)) :
    edgeSet (indicatorGraph S) = S := by
  ext e
  by_cases h : e ∈ S <;> simp [edgeSet, indicatorGraph, h]

lemma indicatorGraph_edgeSet {n : ℕ} (G : Graph n) :
    indicatorGraph (edgeSet G) = G := by
  ext e
  rcases zmod2_eq_zero_or_one (G e) with h | h <;> simp [indicatorGraph, edgeSet, h]

lemma edgeSet_injective (n : ℕ) : Function.Injective (@edgeSet n) := by
  intro G H h
  rw [← indicatorGraph_edgeSet G, ← indicatorGraph_edgeSet H, h]

/-- Neighborhood of vertex `u` in `G : Graph n`. -/
def nbrs {n : ℕ} (G : Graph n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => adj G u v)

/-- Degree of vertex `u` in `G : Graph n`. -/
def deg {n : ℕ} (G : Graph n) (u : Fin n) : ℕ :=
  (nbrs G u).card

lemma mem_nbrs_iff {n : ℕ} {G : Graph n} {u v : Fin n} :
    v ∈ nbrs G u ↔ adj G u v := by
  simp [nbrs]

/-! ## Section 2: Mantel's Theorem and Its Equality Case -/

lemma four_mul_le_sq_of_add {a b n : ℕ} (h : a + b = n) :
    4 * (a * b) ≤ n ^ 2 := by
  zify [← h]
  nlinarith [sq_nonneg ((a : ℤ) - b)]

lemma mul_le_sq_div_four {a b n : ℕ} (h : a + b = n) :
    a * b ≤ n ^ 2 / 4 := by
  have h4 := four_mul_le_sq_of_add h
  omega

lemma eq_half_or_half_of_mul_eq_sq_div_four {a b n : ℕ}
    (hsum : a + b = n) (hmul : a * b = n ^ 2 / 4) :
    a = n / 2 ∨ b = n / 2 := by
  have hdiff : ((a : ℤ) - b) ^ 2 ≤ 1 := by
    have h4 : (n : ℤ) ^ 2 - 4 * ((n ^ 2 / 4 : ℕ) : ℤ) ≤ 1 := by
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have : (2 * k) ^ 2 / 4 = k * k := by
          have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
          rw [h1, Nat.mul_div_cancel_left _ (by omega)]
        rw [this]; push_cast; linarith
      · have : (2 * k + 1) ^ 2 / 4 = k * k + k := by
          have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
          rw [h1]; omega
        rw [this]; push_cast; linarith
    have hsq : ((a : ℤ) + b) ^ 2 - 4 * ((a : ℤ) * b) = ((a : ℤ) - b) ^ 2 := by ring
    have hsumZ : (a : ℤ) + b = n := by exact_mod_cast hsum
    have hmulZ : (a : ℤ) * b = (n ^ 2 / 4 : ℕ) := by exact_mod_cast hmul
    rw [hsumZ, hmulZ] at hsq
    linarith
  have hba : (a : ℤ) - b = -1 ∨ (a : ℤ) - b = 0 ∨ (a : ℤ) - b = 1 := by
    by_contra hnot
    push Not at hnot
    have : ((a : ℤ) - b) ^ 2 ≥ 4 := by
      rcases lt_or_gt_of_ne hnot.2.1 with hlt | hgt
      · have : (a : ℤ) - b ≤ -2 := by omega
        nlinarith
      · have : (a : ℤ) - b ≥ 2 := by omega
        nlinarith
    linarith
  rcases hba with h1 | h0 | h2
  · left; omega
  · left; omega
  · right; omega

/-- Double-counting edges between two disjoint parts `A` and `B` versus edges inside `B`,
when `A` is an independent set of `G`. -/
lemma sum_deg_subset_eq_edges_add_inside {n : ℕ} (G : Graph n) (P : Fin n → Bool)
    (hind : ∀ u v : Fin n, P u = true → P v = true → ¬ adj G u v) :
    ∑ v ∈ Finset.univ.filter (fun x : Fin n => P x = false), deg G v =
      (edgeSet G).card + (edgeSet G ∩ insideEdges P).card := by
  let A := Finset.univ.filter (fun x : Fin n => P x = true)
  let B := Finset.univ.filter (fun x : Fin n => P x = false)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hAB_union : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases P x <;> simp
  have hdeg_split : ∀ v ∈ B,
      deg G v = (A.filter (fun w => adj G v w)).card + (B.filter (fun w => adj G v w)).card := by
    intro v _
    unfold deg nbrs
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h
        have hw : w ∈ A ∪ B := by rw [hAB_union]; exact mem_univ w
        rcases mem_union.mp hw with hA | hB
        · exact Or.inl ⟨hA, h⟩
        · exact Or.inr ⟨hB, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAB_disj
  rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib]
  -- Term 1: ∑ v ∈ B, (A.filter (adj G v)).card = (edgeSet G ∩ crossEdges P).card
  have hterm1 : ∑ v ∈ B, (A.filter (fun w => adj G v w)).card =
      (edgeSet G ∩ crossEdges P).card := by
    have h1 : ∑ v ∈ B, (A.filter (fun w => adj G v w)).card =
        ((B ×ˢ A).filter (fun p => adj G p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    refine Finset.card_bij
      (fun p hp => mkEdge (adj_ne (mem_filter.mp hp).2))
      ?_ ?_ ?_
    · intro p hp
      have hp' := mem_filter.mp hp
      have hB : P p.1 = false := (mem_filter.mp (mem_product.mp hp'.1).1).2
      have hA : P p.2 = true := (mem_filter.mp (mem_product.mp hp'.1).2).2
      rw [mem_inter, mem_edgeSet_mkEdge_iff]
      refine ⟨hp'.2, ?_⟩
      simp [crossEdges, isCrossEdge_mkEdge, hB, hA]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hB₁ : P p₁.1 = false := (mem_filter.mp (mem_product.mp (mem_filter.mp hp₁).1).1).2
      have hA₁ : P p₁.2 = true := (mem_filter.mp (mem_product.mp (mem_filter.mp hp₁).1).2).2
      have hB₂ : P p₂.1 = false := (mem_filter.mp (mem_product.mp (mem_filter.mp hp₂).1).1).2
      have hA₂ : P p₂.2 = true := (mem_filter.mp (mem_product.mp (mem_filter.mp hp₂).1).2).2
      have hsym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        rw [h1] at hB₁
        rw [hB₁] at hA₂
        exact Bool.noConfusion hA₂
    · intro e he
      rcases mem_inter.mp he with ⟨heG, heC⟩
      rcases e with ⟨e, hnd⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
        have hmk : (⟨s(u, v), hnd⟩ : UEdge n) = mkEdge hne := rfl
        rw [hmk] at heG heC ⊢
        have hadj : adj G u v := (mem_edgeSet_mkEdge_iff hne).mp heG
        have hcr : P u ≠ P v := by
          simpa [crossEdges, isCrossEdge_mkEdge, bne_iff_ne] using heC
        cases hPu : P u <;> cases hPv : P v
        · exact absurd (hPu.trans hPv.symm) hcr
        · refine ⟨(u, v), ?_, rfl⟩
          simp [A, B, hPu, hPv, hadj]
        · refine ⟨(v, u), ?_, mkEdge_symm hne.symm⟩
          simp [A, B, hPu, hPv, adj_symm hadj]
        · exact absurd (hPu.trans hPv.symm) hcr
  -- Term 2: ∑ v ∈ B, (B.filter (adj G v)).card = 2 * (edgeSet G ∩ insideEdges P).card
  have hterm2 : ∑ v ∈ B, (B.filter (fun w => adj G v w)).card =
      2 * (edgeSet G ∩ insideEdges P).card := by
    have h1 : ∑ v ∈ B, (B.filter (fun w => adj G v w)).card =
        ((B ×ˢ B).filter (fun p => adj G p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    let S_lt := (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ adj G p.1 p.2)
    let S_gt := (B ×ˢ B).filter (fun p => p.2 < p.1 ∧ adj G p.1 p.2)
    have hsplit : (B ×ˢ B).filter (fun p => adj G p.1 p.2) = S_lt ∪ S_gt := by
      ext p
      simp only [S_lt, S_gt, mem_union, mem_filter]
      constructor
      · intro ⟨hp, hadj⟩
        rcases lt_or_gt_of_ne (adj_ne hadj) with hlt | hgt
        · exact Or.inl ⟨hp, hlt, hadj⟩
        · exact Or.inr ⟨hp, hgt, hadj⟩
      · rintro (⟨hp, _, hadj⟩ | ⟨hp, _, hadj⟩) <;> exact ⟨hp, hadj⟩
    have hdisj : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1.1 h2.1
    have hswap_card : S_gt.card = S_lt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpB, hgt, hadj⟩
        rcases mem_product.mp hpB with ⟨h1, h2⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hgt, adj_symm hadj⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpB, hlt, hadj⟩
        rcases mem_product.mp hpB with ⟨h1, h2⟩
        exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt, adj_symm hadj⟩, rfl⟩
    have hlt_eq : S_lt.card = (edgeSet G ∩ insideEdges P).card := by
      refine Finset.card_bij (fun p hp => mkEdge (ne_of_lt (mem_filter.mp hp).2.1)) ?_ ?_ ?_
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpB, hlt, hadj⟩
        have hB1 : P p.1 = false := (mem_filter.mp (mem_product.mp hpB).1).2
        have hB2 : P p.2 = false := (mem_filter.mp (mem_product.mp hpB).2).2
        rw [mem_inter, mem_edgeSet_mkEdge_iff]
        refine ⟨hadj, ?_⟩
        simp [insideEdges, isCrossEdge_mkEdge, hB1, hB2]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hlt₁ := (mem_filter.mp hp₁).2.1
        have hlt₂ := (mem_filter.mp hp₂).2.1
        have hsym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; rw [h1, h2] at hlt₁; exact lt_asymm hlt₁ hlt₂
      · intro e he
        rcases mem_inter.mp he with ⟨heG, heI⟩
        rcases e with ⟨e, hnd⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
          have hmk : (⟨s(u, v), hnd⟩ : UEdge n) = mkEdge hne := rfl
          rw [hmk] at heG heI ⊢
          have hadj : adj G u v := (mem_edgeSet_mkEdge_iff hne).mp heG
          have heqP : P u = P v := by
            have hf : (P u != P v) = false := by
              simpa [insideEdges, isCrossEdge_mkEdge] using heI
            simpa [bne_eq_false_iff_eq] using hf
          have hPu : P u = false := by
            cases h : P u
            · rfl
            · exfalso
              have hPv : P v = true := heqP.symm.trans h
              exact hind u v h hPv hadj
          have hPv : P v = false := heqP.symm.trans hPu
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨(u, v), ?_, rfl⟩
            simp [S_lt, B, hPu, hPv, hlt, hadj]
          · refine ⟨(v, u), ?_, mkEdge_symm hne.symm⟩
            simp [S_lt, B, hPu, hPv, hgt, adj_symm hadj]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hswap_card, ← two_mul, hlt_eq]
  -- Combine: |E ∩ cross| + 2 * |E ∩ inside| = |E| + |E ∩ inside|
  have hE_split : (edgeSet G ∩ crossEdges P).card + (edgeSet G ∩ insideEdges P).card =
      (edgeSet G).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [mem_union, mem_inter, crossEdges, insideEdges, mem_filter, mem_univ, true_and]
      cases isCrossEdge P e <;> simp
    · rw [Finset.disjoint_left]
      intro e h1 h2
      have hc := (mem_filter.mp (mem_inter.mp h1).2).2
      have hi := (mem_filter.mp (mem_inter.mp h2).2).2
      rw [hc] at hi
      exact Bool.noConfusion hi
  rw [hterm1, hterm2]
  omega

/-- Key structural inequality behind Mantel's theorem and its equality case:
for any triangle-free graph `G` on `n ≥ 1` vertices, taking the neighborhood `A` of a
maximum-degree vertex yields a bipartition `P` with
`|E(G)| + |E(G) ∩ insideEdges P| ≤ |A| * (n - |A|) ≤ ⌊n^2 / 4⌋`. -/
lemma mantel_structural {n : ℕ} (hn : 0 < n) {G : Graph n} (htf : ¬ HasTriangle G) :
    ∃ P : Fin n → Bool,
      (edgeSet G).card + (edgeSet G ∩ insideEdges P).card ≤
        (Finset.univ.filter (fun v : Fin n => P v = true)).card *
        (Finset.univ.filter (fun v : Fin n => P v = false)).card := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ (deg G) Finset.univ_nonempty
  let P : Fin n → Bool := fun v => decide (adj G u₀ v)
  refine ⟨P, ?_⟩
  have hind : ∀ u v : Fin n, P u = true → P v = true → ¬ adj G u v := by
    intro u v hu hv huv
    have hu' : adj G u₀ u := by simpa [P] using hu
    have hv' : adj G u₀ v := by simpa [P] using hv
    exact htf ((hasTriangle_iff_unordered G).mpr ⟨u₀, u, v, hu', huv, hv'⟩)
  rw [← sum_deg_subset_eq_edges_add_inside G P hind]
  have hA : (Finset.univ.filter (fun v : Fin n => P v = true)).card = deg G u₀ := by
    unfold deg nbrs
    refine congrArg Finset.card ?_
    ext v
    simp [P]
  rw [hA, mul_comm]
  calc ∑ v ∈ Finset.univ.filter (fun x : Fin n => P x = false), deg G v
      ≤ ∑ _v ∈ Finset.univ.filter (fun x : Fin n => P x = false), deg G u₀ :=
        Finset.sum_le_sum fun v _ => hu₀ v (mem_univ v)
    _ = (Finset.univ.filter (fun x : Fin n => P x = false)).card * deg G u₀ := by
        rw [Finset.sum_const, smul_eq_mul]

/-- **Mantel's Theorem (all `n : ℕ`):** Every triangle-free graph on `Fin n` has at most
`⌊n^2 / 4⌋` edges. -/
theorem mantel_theorem {n : ℕ} {G : Graph n} (htf : ¬ HasTriangle G) :
    (edgeSet G).card ≤ n ^ 2 / 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : edgeSet G = ∅ := by
      ext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u _ => exact Fin.elim0 u
    simp [h0]
  · obtain ⟨P, hP⟩ := mantel_structural hn htf
    have hmul : (Finset.univ.filter (fun v : Fin n => P v = true)).card *
        (Finset.univ.filter (fun v : Fin n => P v = false)).card ≤ n ^ 2 / 4 :=
      mul_le_sq_div_four (card_filter_true_add_false P)
    omega

/-- **Equality Case of Mantel's Theorem (all `n : ℕ`):** A triangle-free graph `G` on `Fin n`
attains `|E(G)| = ⌊n^2 / 4⌋` if and only if its edge set is `crossEdges P` for some balanced
bipartition `P : Fin n → Bool`. -/
theorem mantel_equality {n : ℕ} {G : Graph n} (htf : ¬ HasTriangle G) :
    (edgeSet G).card = n ^ 2 / 4 ↔
      ∃ P : Fin n → Bool, IsBalancedPart P ∧ edgeSet G = crossEdges P := by
  constructor
  · intro hcard
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨balPart 0, isBalancedPart_balPart 0, ?_⟩
      ext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u _ => exact Fin.elim0 u
    · obtain ⟨P, hP⟩ := mantel_structural hn htf
      have hsum := card_filter_true_add_false P
      have hmul_le := mul_le_sq_div_four hsum
      have hinside_zero : (edgeSet G ∩ insideEdges P).card = 0 := by omega
      have hmul_eq : (Finset.univ.filter (fun v : Fin n => P v = true)).card *
          (Finset.univ.filter (fun v : Fin n => P v = false)).card = n ^ 2 / 4 := by omega
      have hbal : IsBalancedPart P := eq_half_or_half_of_mul_eq_sq_div_four hsum hmul_eq
      have hsub : edgeSet G ⊆ crossEdges P := by
        intro e he
        by_contra hnot
        have hfalse : isCrossEdge P e = false := by
          simp only [crossEdges, mem_filter, mem_univ, true_and] at hnot
          exact Bool.eq_false_iff.mpr hnot
        have hin : e ∈ edgeSet G ∩ insideEdges P :=
          mem_inter.mpr ⟨he, by simp [insideEdges, hfalse]⟩
        have hpos : 0 < (edgeSet G ∩ insideEdges P).card := Finset.card_pos.mpr ⟨e, hin⟩
        omega
      refine ⟨P, hbal, ?_⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [card_crossEdges_of_balanced hbal, hcard])
  · rintro ⟨P, hbal, hEq⟩
    rw [hEq, card_crossEdges_of_balanced hbal]

/-! ## Section 3: Linear Triangle-Free Families and the Triangle Cocycle Law -/

/-- A linear family of graphs on `Fin n` none of whose members contains a triangle. -/
def IsLinearTriangleFreeFamily {n : ℕ} (S : Submodule (ZMod 2) (Graph n)) : Prop :=
  ∀ G ∈ S, ¬ HasTriangle G

/-- A `ZMod 2`-subspace of `Fin 3 → ZMod 2` avoiding `(1, 1, 1)` on which every coordinate is
nonzero satisfies `v 0 + v 1 + v 2 = 0` everywhere. -/
lemma zmod2_fin3_cocycle (U : Submodule (ZMod 2) (Fin 3 → ZMod 2))
    (h111 : (![1, 1, 1] : Fin 3 → ZMod 2) ∉ U)
    (h0 : ∃ v ∈ U, v 0 = 1) (h1 : ∃ v ∈ U, v 1 = 1) (h2 : ∃ v ∈ U, v 2 = 1) :
    ∀ v ∈ U, v 0 + v 1 + v 2 = 0 := by
  -- Helper: no standard basis vector lies in U.
  have no_e0 : (![1, 0, 0] : Fin 3 → ZMod 2) ∉ U := by
    intro he0
    rcases h1 with ⟨v₁, hv₁, hv₁1⟩
    rcases h2 with ⟨v₂, hv₂, hv₂2⟩
    have hv₁2 : v₁ 2 = 0 := by
      rcases zmod2_eq_zero_or_one (v₁ 2) with h | h
      · exact h
      · exfalso
        apply h111
        rcases zmod2_eq_zero_or_one (v₁ 0) with h0' | h0'
        · convert U.add_mem he0 hv₁ using 1
          ext i; fin_cases i <;> simp [h0', hv₁1, h]
        · convert hv₁ using 1
          ext i; fin_cases i <;> simp [h0', hv₁1, h]
    have he1 : (![0, 1, 0] : Fin 3 → ZMod 2) ∈ U := by
      rcases zmod2_eq_zero_or_one (v₁ 0) with h0' | h0'
      · convert hv₁ using 1
        ext i; fin_cases i <;> simp [h0', hv₁1, hv₁2]
      · convert U.add_mem he0 hv₁ using 1
        ext i; fin_cases i <;> simp [h0', hv₁1, hv₁2]; decide
    apply h111
    have hc : (1 + v₂ 0) • (![1, 0, 0] : Fin 3 → ZMod 2) +
        (1 + v₂ 1) • (![0, 1, 0] : Fin 3 → ZMod 2) + v₂ ∈ U :=
      U.add_mem (U.add_mem (U.smul_mem _ he0) (U.smul_mem _ he1)) hv₂
    convert hc using 1
    ext i
    fin_cases i
    · rcases zmod2_eq_zero_or_one (v₂ 0) with h | h
      · simp [h]
      · simp [h]; decide
    · rcases zmod2_eq_zero_or_one (v₂ 1) with h | h
      · simp [h]
      · simp [h]; decide
    · simp [hv₂2]
  have no_e1 : (![0, 1, 0] : Fin 3 → ZMod 2) ∉ U := by
    intro he1
    rcases h0 with ⟨v₀, hv₀, hv₀0⟩
    rcases h2 with ⟨v₂, hv₂, hv₂2⟩
    have hv₀2 : v₀ 2 = 0 := by
      rcases zmod2_eq_zero_or_one (v₀ 2) with h | h
      · exact h
      · exfalso
        apply h111
        rcases zmod2_eq_zero_or_one (v₀ 1) with h1' | h1'
        · convert U.add_mem he1 hv₀ using 1
          ext i; fin_cases i <;> simp [hv₀0, h1', h]
        · convert hv₀ using 1
          ext i; fin_cases i <;> simp [hv₀0, h1', h]
    have he0 : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ U := by
      rcases zmod2_eq_zero_or_one (v₀ 1) with h1' | h1'
      · convert hv₀ using 1
        ext i; fin_cases i <;> simp [hv₀0, h1', hv₀2]
      · convert U.add_mem he1 hv₀ using 1
        ext i; fin_cases i <;> simp [hv₀0, h1', hv₀2]; decide
    exact no_e0 he0
  have no_e2 : (![0, 0, 1] : Fin 3 → ZMod 2) ∉ U := by
    intro he2
    rcases h0 with ⟨v₀, hv₀, hv₀0⟩
    rcases h1 with ⟨v₁, hv₁, hv₁1⟩
    have hv₀1 : v₀ 1 = 0 := by
      rcases zmod2_eq_zero_or_one (v₀ 1) with h | h
      · exact h
      · exfalso
        apply h111
        rcases zmod2_eq_zero_or_one (v₀ 2) with h2' | h2'
        · convert U.add_mem he2 hv₀ using 1
          ext i; fin_cases i <;> simp [hv₀0, h, h2']
        · convert hv₀ using 1
          ext i; fin_cases i <;> simp [hv₀0, h, h2']
    have he0 : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ U := by
      rcases zmod2_eq_zero_or_one (v₀ 2) with h2' | h2'
      · convert hv₀ using 1
        ext i; fin_cases i <;> simp [hv₀0, hv₀1, h2']
      · convert U.add_mem he2 hv₀ using 1
        ext i; fin_cases i <;> simp [hv₀0, hv₀1, h2']; decide
    exact no_e0 he0
  intro v hv
  rcases zmod2_eq_zero_or_one (v 0) with a | a <;>
    rcases zmod2_eq_zero_or_one (v 1) with b | b <;>
    rcases zmod2_eq_zero_or_one (v 2) with c | c
  · simp [a, b, c]
  · exfalso; apply no_e2; convert hv using 1; ext i; fin_cases i <;> simp [a, b, c]
  · exfalso; apply no_e1; convert hv using 1; ext i; fin_cases i <;> simp [a, b, c]
  · simp [a, b, c]; decide
  · exfalso; apply no_e0; convert hv using 1; ext i; fin_cases i <;> simp [a, b, c]
  · simp [a, b, c]; decide
  · simp [a, b, c]; decide
  · exfalso; apply h111; convert hv using 1; ext i; fin_cases i <;> simp [a, b, c]

/-- The support of a linear family `S`: the finset of edges appearing in at least one member of `S`. -/
noncomputable def familySupport {n : ℕ} (S : Submodule (ZMod 2) (Graph n)) : Finset (UEdge n) :=
  letI := Classical.decPred (fun e : UEdge n => ∃ G ∈ S, G e = 1)
  Finset.univ.filter (fun e : UEdge n => ∃ G ∈ S, G e = 1)

lemma mem_familySupport_iff {n : ℕ} {S : Submodule (ZMod 2) (Graph n)} {e : UEdge n} :
    e ∈ familySupport S ↔ ∃ G ∈ S, G e = 1 := by
  simp [familySupport]

lemma le_supportSubspace_familySupport {n : ℕ} (S : Submodule (ZMod 2) (Graph n)) :
    S ≤ supportSubspace (familySupport S) := by
  intro G hG e he
  rcases zmod2_eq_zero_or_one (G e) with h0 | h1
  · exact h0
  · exact absurd (mem_familySupport_iff.mpr ⟨G, hG, h1⟩) he

/-- **Triangle Cocycle Law:** If `S` is a linear triangle-free family and `{a, b, c}` is a
triangle in `familySupport S`, then `G ab + G bc + G ac = 0` for every `G ∈ S`. -/
lemma linearTriangleFree_triangle_cocycle {n : ℕ} {S : Submodule (ZMod 2) (Graph n)}
    (hS : IsLinearTriangleFreeFamily S) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (he1 : mkEdge hab ∈ familySupport S)
    (he2 : mkEdge hbc ∈ familySupport S)
    (he3 : mkEdge hac ∈ familySupport S) :
    ∀ G ∈ S, G (mkEdge hab) + G (mkEdge hbc) + G (mkEdge hac) = 0 := by
  let φ : S →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun G => ![G.1 (mkEdge hab), G.1 (mkEdge hbc), G.1 (mkEdge hac)]
      map_add' := fun G H => by ext i; fin_cases i <;> rfl
      map_smul' := fun r G => by ext i; fin_cases i <;> rfl }
  have h111 : (![1, 1, 1] : Fin 3 → ZMod 2) ∉ LinearMap.range φ := by
    rintro ⟨⟨G, hGS⟩, hGeq⟩
    have h1 : G (mkEdge hab) = 1 := by simpa [φ] using congr_fun hGeq 0
    have h2 : G (mkEdge hbc) = 1 := by simpa [φ] using congr_fun hGeq 1
    have h3 : G (mkEdge hac) = 1 := by simpa [φ] using congr_fun hGeq 2
    exact hS G hGS ((hasTriangle_iff_unordered G).mpr
      ⟨a, b, c, (adj_iff_mkEdge G hab).mpr h1, (adj_iff_mkEdge G hbc).mpr h2,
        (adj_iff_mkEdge G hac).mpr h3⟩)
  have h0 : ∃ v ∈ LinearMap.range φ, v 0 = 1 := by
    rcases mem_familySupport_iff.mp he1 with ⟨G, hGS, hGe⟩
    exact ⟨φ ⟨G, hGS⟩, ⟨⟨G, hGS⟩, rfl⟩, hGe⟩
  have h1 : ∃ v ∈ LinearMap.range φ, v 1 = 1 := by
    rcases mem_familySupport_iff.mp he2 with ⟨G, hGS, hGe⟩
    exact ⟨φ ⟨G, hGS⟩, ⟨⟨G, hGS⟩, rfl⟩, hGe⟩
  have h2 : ∃ v ∈ LinearMap.range φ, v 2 = 1 := by
    rcases mem_familySupport_iff.mp he3 with ⟨G, hGS, hGe⟩
    exact ⟨φ ⟨G, hGS⟩, ⟨⟨G, hGS⟩, rfl⟩, hGe⟩
  intro G hGS
  exact zmod2_fin3_cocycle (LinearMap.range φ) h111 h0 h1 h2 (φ ⟨G, hGS⟩) ⟨⟨G, hGS⟩, rfl⟩

/-- Linear projection of a graph onto an arbitrary edge subset `K`. -/
def edgeProj {n : ℕ} (K : Finset (UEdge n)) :
    Graph n →ₗ[ZMod 2] ({ e : UEdge n // e ∈ K } → ZMod 2) where
  toFun G e := G e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Minimal injective coordinate set inside `familySupport S`: triangle-free and of cardinality
at least `finrank S`. -/
lemma exists_triangleFree_inj_coords {n : ℕ} {S : Submodule (ZMod 2) (Graph n)}
    (hS : IsLinearTriangleFreeFamily S) :
    ∃ K : Finset (UEdge n),
      K ⊆ familySupport S ∧
      Function.Injective ((edgeProj K).domRestrict S) ∧
      ¬ HasTriangle (indicatorGraph K) ∧
      Module.finrank (ZMod 2) S ≤ K.card := by
  classical
  let injSets := (familySupport S).powerset.filter
    (fun K => Function.Injective ((edgeProj K).domRestrict S))
  have hH_mem : familySupport S ∈ injSets := by
    rw [mem_filter, Finset.mem_powerset]
    refine ⟨Subset.rfl, ?_⟩
    intro ⟨G, hG⟩ ⟨H, hH⟩ heq
    apply Subtype.ext
    ext e
    by_cases he : e ∈ familySupport S
    · exact congr_fun heq ⟨e, he⟩
    · dsimp only
      rw [le_supportSubspace_familySupport S hG e he, le_supportSubspace_familySupport S hH e he]
  obtain ⟨K, hKmem, hKmin⟩ := Finset.exists_min_image injSets Finset.card ⟨familySupport S, hH_mem⟩
  rw [mem_filter, Finset.mem_powerset] at hKmem
  rcases hKmem with ⟨hKH, hKinj⟩
  have hKtf : ¬ HasTriangle (indicatorGraph K) := by
    intro htri
    rcases (hasTriangle_iff_unordered (indicatorGraph K)).mp htri with ⟨a, b, c, hab, hbc, hac⟩
    have hne_ab : a ≠ b := adj_ne hab
    have hne_bc : b ≠ c := adj_ne hbc
    have hne_ac : a ≠ c := adj_ne hac
    have he1 : mkEdge hne_ab ∈ K := by
      have := (adj_iff_mkEdge (indicatorGraph K) hne_ab).mp hab
      by_contra hnot; simp [indicatorGraph, hnot] at this
    have he2 : mkEdge hne_bc ∈ K := by
      have := (adj_iff_mkEdge (indicatorGraph K) hne_bc).mp hbc
      by_contra hnot; simp [indicatorGraph, hnot] at this
    have he3 : mkEdge hne_ac ∈ K := by
      have := (adj_iff_mkEdge (indicatorGraph K) hne_ac).mp hac
      by_contra hnot; simp [indicatorGraph, hnot] at this
    have hcoc := linearTriangleFree_triangle_cocycle hS hne_ab hne_bc hne_ac
      (hKH he1) (hKH he2) (hKH he3)
    have h12 : mkEdge hne_ab ≠ mkEdge hne_bc := by
      intro h
      have hsym : s(a, b) = s(b, c) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_ab h1
      · exact hne_ac h1
    have h13 : mkEdge hne_ab ≠ mkEdge hne_ac := by
      intro h
      have hsym : s(a, b) = s(a, c) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hne_bc h2
      · exact hne_ab h2.symm
    let K' := K.erase (mkEdge hne_ab)
    have hK'_mem : K' ∈ injSets := by
      rw [mem_filter, Finset.mem_powerset]
      refine ⟨Subset.trans (Finset.erase_subset _ _) hKH, ?_⟩
      rw [injective_iff_map_eq_zero]
      intro ⟨G, hG⟩ hzero
      apply hKinj
      rw [map_zero]
      ext ⟨e, he⟩
      by_cases heq : e = mkEdge hne_ab
      · subst heq
        have h2z : G (mkEdge hne_bc) = 0 :=
          congr_fun hzero ⟨mkEdge hne_bc, Finset.mem_erase.mpr ⟨h12.symm, he2⟩⟩
        have h3z : G (mkEdge hne_ac) = 0 :=
          congr_fun hzero ⟨mkEdge hne_ac, Finset.mem_erase.mpr ⟨h13.symm, he3⟩⟩
        have hsum := hcoc G hG
        rw [h2z, h3z, add_zero, add_zero] at hsum
        exact hsum
      · exact congr_fun hzero ⟨e, Finset.mem_erase.mpr ⟨heq, he⟩⟩
    have hle := hKmin K' hK'_mem
    have hlt : K'.card < K.card := Finset.card_erase_lt_of_mem he1
    omega
  have hdim : Module.finrank (ZMod 2) S ≤ K.card := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hKinj
    simpa [Module.finrank_pi, Fintype.card_coe] using h1
  exact ⟨K, hKH, hKinj, hKtf, hdim⟩

/-! ## Section 4: Theorem `thm:lindual` and Exact `n = 3` Classification -/

/-- **Theorem `thm:lindual` (Part 1, Dimension Bound, all `n : ℕ`):**
Every linear triangle-free family `S` of graphs on `Fin n` satisfies
`Module.finrank (ZMod 2) S ≤ n ^ 2 / 4`. -/
theorem finrank_le_of_isLinearTriangleFreeFamily {n : ℕ}
    {S : Submodule (ZMod 2) (Graph n)} (hS : IsLinearTriangleFreeFamily S) :
    Module.finrank (ZMod 2) S ≤ n ^ 2 / 4 := by
  obtain ⟨K, _, _, hKtf, hdim⟩ := exists_triangleFree_inj_coords hS
  have hM := mantel_theorem hKtf
  rw [edgeSet_indicatorGraph] at hM
  exact le_trans hdim hM

/-- **Theorem `thm:lindual` (Part 2, Uniqueness for `n ≠ 3`):**
For every `n ≠ 3` and every linear triangle-free family `S : Submodule (ZMod 2) (Graph n)`,
`Module.finrank (ZMod 2) S = n ^ 2 / 4` if and only if `S = supportSubspace (crossEdges P)`
for some balanced bipartition `P : Fin n → Bool`. -/
theorem linearDual_extremal_iff_ne_three {n : ℕ} (hn3 : n ≠ 3)
    {S : Submodule (ZMod 2) (Graph n)} (hS : IsLinearTriangleFreeFamily S) :
    Module.finrank (ZMod 2) S = n ^ 2 / 4 ↔
      ∃ P : Fin n → Bool, IsBalancedPart P ∧ S = supportSubspace (crossEdges P) := by
  constructor
  · intro hdim
    obtain ⟨K, hKH, hKinj, hKtf, hleK⟩ := exists_triangleFree_inj_coords hS
    have hM := mantel_theorem hKtf
    rw [edgeSet_indicatorGraph] at hM
    have hKcard : K.card = n ^ 2 / 4 := by omega
    have hKcard' : (edgeSet (indicatorGraph K)).card = n ^ 2 / 4 := by
      rw [edgeSet_indicatorGraph]; exact hKcard
    obtain ⟨P, hbal, hPeq⟩ := (mantel_equality hKtf).mp hKcard'
    rw [edgeSet_indicatorGraph] at hPeq
    -- Projection to K is surjective on S (same finrank).
    have hKsurj : Function.Surjective ((edgeProj K).domRestrict S) := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hKinj, hdim, Module.finrank_pi, Fintype.card_coe, hKcard]
    -- Show familySupport S = K.
    have hHK : familySupport S = K := by
      apply Finset.Subset.antisymm _ hKH
      intro e heH
      by_contra heK
      rcases e with ⟨e', hnd⟩
      induction e' using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
        have hmk : (⟨s(a, b), hnd⟩ : UEdge n) = mkEdge hab := rfl
        rw [hmk] at heH heK
        have hPaPb : P a = P b := by
          rw [hPeq] at heK
          simp only [crossEdges, mem_filter, mem_univ, true_and, isCrossEdge_mkEdge,
            bne_iff_ne, not_not] at heK
          exact heK
        let sameSide := Finset.univ.filter (fun v : Fin n => P v = P a)
        let otherSide := Finset.univ.filter (fun v : Fin n => P v ≠ P a)
        have hsame_ge2 : 2 ≤ sameSide.card := by
          have hsub : ({a, b} : Finset (Fin n)) ⊆ sameSide := by
            intro v hv
            simp only [mem_insert, mem_singleton] at hv
            rcases hv with rfl | rfl <;> simp [sameSide, hPaPb]
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hab] at hc
          exact hc
        have hsum_sides : sameSide.card + otherSide.card = n := by
          have h := card_filter_true_add_false P
          cases hPa : P a
          · have hs : sameSide = Finset.univ.filter (fun v : Fin n => P v = false) := by
              ext v; simp [sameSide, hPa]
            have ho : otherSide = Finset.univ.filter (fun v : Fin n => P v = true) := by
              ext v; simp [otherSide, hPa]
            rw [hs, ho]; omega
          · have hs : sameSide = Finset.univ.filter (fun v : Fin n => P v = true) := by
              ext v; simp [sameSide, hPa]
            have ho : otherSide = Finset.univ.filter (fun v : Fin n => P v = false) := by
              ext v; simp [otherSide, hPa]
            rw [hs, ho]; omega
        have hbal_sides : sameSide.card = n / 2 ∨ otherSide.card = n / 2 := by
          cases hPa : P a
          · have hs : sameSide = Finset.univ.filter (fun v : Fin n => P v = false) := by
              ext v; simp [sameSide, hPa]
            have ho : otherSide = Finset.univ.filter (fun v : Fin n => P v = true) := by
              ext v; simp [otherSide, hPa]
            rw [hs, ho]; exact hbal.symm
          · have hs : sameSide = Finset.univ.filter (fun v : Fin n => P v = true) := by
              ext v; simp [sameSide, hPa]
            have ho : otherSide = Finset.univ.filter (fun v : Fin n => P v = false) := by
              ext v; simp [otherSide, hPa]
            rw [hs, ho]; exact hbal
        have hother_ge2 : 1 < otherSide.card := by
          omega
        obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hother_ge2
        have hPy : P y ≠ P a := (mem_filter.mp hy).2
        have hPz : P z ≠ P a := (mem_filter.mp hz).2
        have hay : a ≠ y := fun h => hPy (congrArg P h.symm)
        have hby : b ≠ y := fun h => hPy ((congrArg P h.symm).trans hPaPb.symm)
        have haz : a ≠ z := fun h => hPz (congrArg P h.symm)
        have hbz : b ≠ z := fun h => hPz ((congrArg P h.symm).trans hPaPb.symm)
        have hmem_ay : mkEdge hay ∈ K := by
          rw [hPeq]; simp [crossEdges, isCrossEdge_mkEdge, bne_iff_ne, hPy.symm]
        have hmem_by : mkEdge hby ∈ K := by
          rw [hPeq]; simp [crossEdges, isCrossEdge_mkEdge, bne_iff_ne, ← hPaPb, hPy.symm]
        have hmem_az : mkEdge haz ∈ K := by
          rw [hPeq]; simp [crossEdges, isCrossEdge_mkEdge, bne_iff_ne, hPz.symm]
        have hmem_bz : mkEdge hbz ∈ K := by
          rw [hPeq]; simp [crossEdges, isCrossEdge_mkEdge, bne_iff_ne, ← hPaPb, hPz.symm]
        -- Cocycle relations on triangles {a, b, y} and {a, b, z} in familySupport S
        have hcoc_y := linearTriangleFree_triangle_cocycle hS hab hby hay
          heH (hKH hmem_by) (hKH hmem_ay)
        have hcoc_z := linearTriangleFree_triangle_cocycle hS hab hbz haz
          heH (hKH hmem_bz) (hKH hmem_az)
        -- The four cross edges ay, by, az, bz are pairwise distinct, in particular ay differs from the other three
        have hne_ay_by : mkEdge hay ≠ mkEdge hby := by
          intro h
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hab h1
          · exact hay h1
        have hne_ay_az : mkEdge hay ≠ mkEdge haz := by
          intro h
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hyz h2
          · exact haz h1
        have hne_ay_bz : mkEdge hay ≠ mkEdge hbz := by
          intro h
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hab h1
          · exact haz h1
        -- Pick G ∈ S projecting to 1 on ay and 0 on all other edges of K
        let target : { x : UEdge n // x ∈ K } → ZMod 2 :=
          fun x => if x.1 = mkEdge hay then 1 else 0
        obtain ⟨⟨G, hGS⟩, hGproj⟩ := hKsurj target
        have hv_ay : G (mkEdge hay) = 1 := by
          have := congr_fun hGproj ⟨mkEdge hay, hmem_ay⟩
          simpa [edgeProj, target] using this
        have hv_by : G (mkEdge hby) = 0 := by
          have := congr_fun hGproj ⟨mkEdge hby, hmem_by⟩
          simpa [edgeProj, target, hne_ay_by.symm] using this
        have hv_az : G (mkEdge haz) = 0 := by
          have := congr_fun hGproj ⟨mkEdge haz, hmem_az⟩
          simpa [edgeProj, target, hne_ay_az.symm] using this
        have hv_bz : G (mkEdge hbz) = 0 := by
          have := congr_fun hGproj ⟨mkEdge hbz, hmem_bz⟩
          simpa [edgeProj, target, hne_ay_bz.symm] using this
        have hy_eq := hcoc_y G hGS
        have hz_eq := hcoc_z G hGS
        rw [hv_by, hv_ay, add_zero] at hy_eq
        rw [hv_bz, hv_az, add_zero, add_zero] at hz_eq
        rw [hz_eq, zero_add] at hy_eq
        exact one_ne_zero hy_eq
    refine ⟨P, hbal, ?_⟩
    have hle : S ≤ supportSubspace (crossEdges P) := by
      rw [← hPeq, ← hHK]
      exact le_supportSubspace_familySupport S
    exact Submodule.eq_of_le_of_finrank_eq hle
      (by rw [hdim, finrank_supportSubspace, card_crossEdges_of_balanced hbal])
  · rintro ⟨P, hbal, rfl⟩
    rw [finrank_supportSubspace, card_crossEdges_of_balanced hbal]

/-- Linear functional summing all edge indicators of `G : Graph n` in `ZMod 2`. -/
def edgeSumLin (n : ℕ) : Graph n →ₗ[ZMod 2] ZMod 2 where
  toFun G := ∑ e : UEdge n, G e
  map_add' G H := by simp [Finset.sum_add_distrib]
  map_smul' r G := by simp [Finset.mul_sum]

/-- The subspace of graphs on `Fin n` with an even number of edges (`∑ e, G e = 0` in `ZMod 2`). -/
def evenWeightSubspace (n : ℕ) : Submodule (ZMod 2) (Graph n) :=
  LinearMap.ker (edgeSumLin n)

lemma mem_evenWeightSubspace_iff {n : ℕ} {G : Graph n} :
    G ∈ evenWeightSubspace n ↔ ∑ e : UEdge n, G e = 0 := Iff.rfl

lemma evenWeightSubspace_three_isLinearTriangleFree :
    IsLinearTriangleFreeFamily (evenWeightSubspace 3) := by
  intro G hG htri
  rcases htri with ⟨a, b, c, hab, hbc, eab, ebc, eac⟩
  have ha : a = 0 := by omega
  have hb : b = 1 := by omega
  have hc : c = 2 := by omega
  subst ha hb hc
  have h1 : G (mkEdge (by decide : (0 : Fin 3) ≠ 1)) = 1 := (adj_iff_mkEdge G _).mp eab
  have h2 : G (mkEdge (by decide : (1 : Fin 3) ≠ 2)) = 1 := (adj_iff_mkEdge G _).mp ebc
  have h3 : G (mkEdge (by decide : (0 : Fin 3) ≠ 2)) = 1 := (adj_iff_mkEdge G _).mp eac
  have hall : ∀ e : UEdge 3, G e = 1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v
      · exact absurd rfl he
      · exact h1
      · exact h3
      · convert h1 using 2; exact Subtype.ext Sym2.eq_swap
      · exact absurd rfl he
      · exact h2
      · convert h3 using 2; exact Subtype.ext Sym2.eq_swap
      · convert h2 using 2; exact Subtype.ext Sym2.eq_swap
      · exact absurd rfl he
  have hsum : ∑ e : UEdge 3, G e = 1 := by
    calc ∑ e : UEdge 3, G e = ∑ _e : UEdge 3, (1 : ZMod 2) :=
          Finset.sum_congr rfl (fun e _ => hall e)
      _ = (Fintype.card (UEdge 3) : ZMod 2) := by simp
      _ = ((Nat.choose 3 2 : ℕ) : ZMod 2) := by rw [card_UEdge]
      _ = 1 := by decide
  rw [mem_evenWeightSubspace_iff] at hG
  rw [hsum] at hG
  exact one_ne_zero hG

lemma finrank_evenWeightSubspace_three :
    Module.finrank (ZMod 2) (evenWeightSubspace 3) = 2 := by
  have hsurj : LinearMap.range (edgeSumLin 3) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · exact ⟨0, by simp [edgeSumLin]⟩
    · let e01 : UEdge 3 := mkEdge (by decide : (0 : Fin 3) ≠ 1)
      refine ⟨fun e => if e = e01 then 1 else 0, ?_⟩
      simp [edgeSumLin]
  have hrk := LinearMap.finrank_range_add_finrank_ker (edgeSumLin 3)
  rw [hsurj, finrank_top, finrank_graph, Module.finrank_self] at hrk
  have hc : Nat.choose 3 2 = 3 := by decide
  unfold evenWeightSubspace
  omega

lemma evenWeightSubspace_three_ne_crossSubspace (P : Fin 3 → Bool) (hbal : IsBalancedPart P) :
    evenWeightSubspace 3 ≠ supportSubspace (crossEdges P) := by
  intro heq
  have hinside_card : (insideEdges P).card = 1 := by
    rw [card_insideEdges_of_balanced hbal]; decide
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by omega : 0 < (insideEdges P).card)
  have hcross_card : (crossEdges P).card = 2 := by
    rw [card_crossEdges_of_balanced hbal]; decide
  obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by omega : 0 < (crossEdges P).card)
  have hne : e0 ≠ e1 := by
    intro h
    subst h
    have h1 := (mem_filter.mp he0).2
    have h2 := (mem_filter.mp he1).2
    rw [h1] at h2
    exact Bool.noConfusion h2
  let G : Graph 3 := fun e => if e = e0 ∨ e = e1 then 1 else 0
  have hG_even : G ∈ evenWeightSubspace 3 := by
    rw [mem_evenWeightSubspace_iff]
    have hpair : ∑ e : UEdge 3, G e = ∑ e ∈ ({e0, e1} : Finset (UEdge 3)), (1 : ZMod 2) := by
      rw [← Finset.sum_subset (Finset.subset_univ {e0, e1})]
      · refine Finset.sum_congr rfl fun e he => ?_
        simp only [mem_insert, mem_singleton] at he
        simp [G, he]
      · intro e _ he
        simp only [mem_insert, mem_singleton, not_or] at he
        simp [G, he.1, he.2]
    rw [hpair, Finset.sum_const, Finset.card_pair hne]
    decide
  rw [heq, mem_supportSubspace] at hG_even
  have hnot_cross : e0 ∉ crossEdges P := by
    have h1 := (mem_filter.mp he0).2
    simp [crossEdges, h1]
  have hzero := hG_even e0 hnot_cross
  simp [G] at hzero

/-- **Exact `n = 3` Classification:** A linear triangle-free family `S` on `Fin 3` has maximum
dimension `2` if and only if it is either `supportSubspace (crossEdges P)` for a balanced
bipartition `P` (3 subspaces) or `evenWeightSubspace 3` (the 4th exceptional subspace). -/
theorem linearDual_extremal_n3_iff
    {S : Submodule (ZMod 2) (Graph 3)} (hS : IsLinearTriangleFreeFamily S) :
    Module.finrank (ZMod 2) S = 2 ↔
      (∃ P : Fin 3 → Bool, IsBalancedPart P ∧ S = supportSubspace (crossEdges P)) ∨
      S = evenWeightSubspace 3 := by
  constructor
  · intro hdim
    obtain ⟨K, hKH, _, hKtf, hleK⟩ := exists_triangleFree_inj_coords hS
    have hM := mantel_theorem hKtf
    rw [edgeSet_indicatorGraph] at hM
    have h3 : (3 : ℕ) ^ 2 / 4 = 2 := by decide
    have hKcard : K.card = 2 := by omega
    have hKcard' : (edgeSet (indicatorGraph K)).card = 3 ^ 2 / 4 := by
      rw [edgeSet_indicatorGraph, h3]; exact hKcard
    obtain ⟨P, hbal, hPeq⟩ := (mantel_equality hKtf).mp hKcard'
    rw [edgeSet_indicatorGraph] at hPeq
    by_cases hEq : familySupport S = K
    · left
      refine ⟨P, hbal, ?_⟩
      have hle : S ≤ supportSubspace (crossEdges P) := by
        rw [← hPeq, ← hEq]
        exact le_supportSubspace_familySupport S
      exact Submodule.eq_of_le_of_finrank_eq hle
        (by rw [hdim, finrank_supportSubspace, card_crossEdges_of_balanced hbal]; decide)
    · right
      have hH_gt : K.card < (familySupport S).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hKH, Ne.symm hEq⟩)
      have hH_le : (familySupport S).card ≤ 3 := by
        calc (familySupport S).card ≤ (Finset.univ : Finset (UEdge 3)).card :=
              Finset.card_le_univ _
          _ = 3 := by rw [Finset.card_univ, card_UEdge]; decide
      have hH_univ : familySupport S = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [card_UEdge]
        have : Nat.choose 3 2 = 3 := by decide
        omega
      have hcoc := linearTriangleFree_triangle_cocycle hS
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
        (by rw [hH_univ]; exact mem_univ _)
        (by rw [hH_univ]; exact mem_univ _)
        (by rw [hH_univ]; exact mem_univ _)
      have hle : S ≤ evenWeightSubspace 3 := by
        intro G hGS
        rw [mem_evenWeightSubspace_iff]
        let e01 : UEdge 3 := mkEdge (by decide : (0 : Fin 3) ≠ 1)
        let e12 : UEdge 3 := mkEdge (by decide : (1 : Fin 3) ≠ 2)
        let e02 : UEdge 3 := mkEdge (by decide : (0 : Fin 3) ≠ 2)
        have huniv : (Finset.univ : Finset (UEdge 3)) = {e01, e12, e02} := by
          ext ⟨e, he⟩
          simp only [mem_univ, mem_insert, mem_singleton, true_iff]
          induction e using Sym2.ind with
          | _ u v =>
            fin_cases u <;> fin_cases v
            · exact absurd rfl he
            · left; rfl
            · right; right; rfl
            · left; apply Subtype.ext; exact Sym2.eq_swap
            · exact absurd rfl he
            · right; left; rfl
            · right; right; apply Subtype.ext; exact Sym2.eq_swap
            · right; left; apply Subtype.ext; exact Sym2.eq_swap
            · exact absurd rfl he
        have h12 : e01 ≠ e12 := by decide
        have h13 : e01 ≠ e02 := by decide
        have h23 : e12 ≠ e02 := by decide
        rw [huniv, Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]), Finset.sum_singleton, ← add_assoc]
        exact hcoc G hGS
      exact Submodule.eq_of_le_of_finrank_eq hle
        (by rw [hdim, finrank_evenWeightSubspace_three])
  · rintro (⟨P, hbal, rfl⟩ | rfl)
    · rw [finrank_supportSubspace, card_crossEdges_of_balanced hbal]; decide
    · exact finrank_evenWeightSubspace_three

/-! ### The four extremal families at `n = 3` -/

/-- `supportSubspace` is injective: different edge sets give different subspaces. -/
lemma supportSubspace_injective {n : ℕ} : Function.Injective (@supportSubspace n) := by
  have key : ∀ {A B : Finset (UEdge n)}, supportSubspace A = supportSubspace B → A ⊆ B := by
    intro A B hAB e heA
    by_contra heB
    let G : Graph n := fun f => if f = e then 1 else 0
    have hmem : G ∈ supportSubspace A := by
      rw [mem_supportSubspace]
      intro f hf
      have hfe : f ≠ e := by
        rintro rfl
        exact hf heA
      simp [G, hfe]
    rw [hAB, mem_supportSubspace] at hmem
    have h1 := hmem e heB
    simp [G] at h1
  intro A B hAB
  exact Finset.Subset.antisymm (key hAB) (key hAB.symm)

/-- Every cross-edge subspace consists of bipartite graphs, so it is triangle-free. -/
lemma crossSubspace_isLinearTriangleFree {n : ℕ} (P : Fin n → Bool) :
    IsLinearTriangleFreeFamily (supportSubspace (crossEdges P)) :=
  fun _ hG => not_hasTriangle_of_isBipartite (isBipartite_of_mem_crossSubspace hG)

/-- A balanced cross-edge subspace on 3 vertices has dimension `2`. -/
lemma finrank_crossSubspace_three {P : Fin 3 → Bool} (hbal : IsBalancedPart P) :
    Module.finrank (ZMod 2) (supportSubspace (crossEdges P)) = 2 := by
  rw [finrank_supportSubspace, card_crossEdges_of_balanced hbal]
  decide

/-- The bipartition of `Fin 3` putting vertex `i` alone on one side. Its cross edges are the
two edges at `i`, a path with two edges. -/
def starPart (i : Fin 3) : Fin 3 → Bool := fun j => decide (j = i)

lemma starPart_balanced (i : Fin 3) : IsBalancedPart (starPart i) := by
  left
  fin_cases i <;> decide

/-- For distinct vertices `i`, `j`, `k` of `Fin 3`, the edge `{j, k}` crosses `starPart j` but
not `starPart i`, so the two cross-edge sets differ. -/
lemma crossEdges_starPart_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    crossEdges (starPart i) ≠ crossEdges (starPart j) := by
  intro h
  have hj : mkEdge hjk ∈ crossEdges (starPart j) := by
    simp only [crossEdges, mem_filter, mem_univ, true_and, isCrossEdge_mkEdge, starPart]
    simp [hjk, Ne.symm hjk]
  have hi : mkEdge hjk ∉ crossEdges (starPart i) := by
    simp only [crossEdges, mem_filter, mem_univ, true_and, isCrossEdge_mkEdge, starPart]
    simp [Ne.symm hij, Ne.symm hik]
  rw [h] at hi
  exact hi hj

/-- **Exactly four extremal families at `n = 3`:** the set of linear triangle-free families on
`Fin 3` of dimension `2` has exactly four elements, namely the three balanced cross-edge subspaces
(subgraphs of the paths with two edges) and `evenWeightSubspace 3`. -/
theorem ncard_linearTriangleFree_dim_two_three :
    {S : Submodule (ZMod 2) (Graph 3) |
      IsLinearTriangleFreeFamily S ∧ Module.finrank (ZMod 2) S = 2}.ncard = 4 := by
  -- Upper bound: every such family is `evenWeightSubspace 3` or the support subspace of a
  -- 2-element edge set, and there are only three 2-element edge sets.
  have hTU : {S : Submodule (ZMod 2) (Graph 3) |
      IsLinearTriangleFreeFamily S ∧ Module.finrank (ZMod 2) S = 2} ⊆
      insert (evenWeightSubspace 3)
        (supportSubspace '' (↑((Finset.univ : Finset (UEdge 3)).powersetCard 2) :
          Set (Finset (UEdge 3)))) := by
    intro S hS
    rw [Set.mem_setOf_eq] at hS
    obtain ⟨hS, hdim⟩ := hS
    rcases (linearDual_extremal_n3_iff hS).mp hdim with ⟨P, hbal, rfl⟩ | rfl
    · refine Set.mem_insert_of_mem _ ⟨crossEdges P, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [card_crossEdges_of_balanced hbal]
      decide
    · exact Set.mem_insert _ _
  have hfin : (insert (evenWeightSubspace 3)
      (supportSubspace '' (↑((Finset.univ : Finset (UEdge 3)).powersetCard 2) :
        Set (Finset (UEdge 3))))).Finite :=
    ((Finset.finite_toSet _).image _).insert _
  have hU4 : (insert (evenWeightSubspace 3)
      (supportSubspace '' (↑((Finset.univ : Finset (UEdge 3)).powersetCard 2) :
        Set (Finset (UEdge 3))))).ncard ≤ 4 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    have himg := Set.ncard_image_le (f := @supportSubspace 3)
      (Finset.finite_toSet ((Finset.univ : Finset (UEdge 3)).powersetCard 2))
    rw [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, card_UEdge] at himg
    have hc : (Nat.choose 3 2).choose 2 = 3 := by decide
    omega
  -- Lower bound: the four named families are distinct members.
  have hE0 := evenWeightSubspace_three_ne_crossSubspace _ (starPart_balanced 0)
  have hE1 := evenWeightSubspace_three_ne_crossSubspace _ (starPart_balanced 1)
  have hE2 := evenWeightSubspace_three_ne_crossSubspace _ (starPart_balanced 2)
  have h01 : supportSubspace (crossEdges (starPart 0)) ≠ supportSubspace (crossEdges (starPart 1)) :=
    fun h => crossEdges_starPart_ne (k := 2) (by decide) (by decide) (by decide)
      (supportSubspace_injective h)
  have h02 : supportSubspace (crossEdges (starPart 0)) ≠ supportSubspace (crossEdges (starPart 2)) :=
    fun h => crossEdges_starPart_ne (k := 1) (by decide) (by decide) (by decide)
      (supportSubspace_injective h)
  have h12 : supportSubspace (crossEdges (starPart 1)) ≠ supportSubspace (crossEdges (starPart 2)) :=
    fun h => crossEdges_starPart_ne (k := 0) (by decide) (by decide) (by decide)
      (supportSubspace_injective h)
  have hsub : ({evenWeightSubspace 3, supportSubspace (crossEdges (starPart 0)),
      supportSubspace (crossEdges (starPart 1)), supportSubspace (crossEdges (starPart 2))} :
        Set (Submodule (ZMod 2) (Graph 3))) ⊆
      {S : Submodule (ZMod 2) (Graph 3) |
        IsLinearTriangleFreeFamily S ∧ Module.finrank (ZMod 2) S = 2} := by
    intro S hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rw [Set.mem_setOf_eq]
    rcases hS with rfl | rfl | rfl | rfl
    · exact ⟨evenWeightSubspace_three_isLinearTriangleFree, finrank_evenWeightSubspace_three⟩
    all_goals exact ⟨crossSubspace_isLinearTriangleFree _,
      finrank_crossSubspace_three (starPart_balanced _)⟩
  have hX : ({supportSubspace (crossEdges (starPart 0)),
      supportSubspace (crossEdges (starPart 1)), supportSubspace (crossEdges (starPart 2))} :
        Set (Submodule (ZMod 2) (Graph 3))).ncard = 3 := by
    have hn0 : supportSubspace (crossEdges (starPart 0)) ∉
        ({supportSubspace (crossEdges (starPart 1)), supportSubspace (crossEdges (starPart 2))} :
          Set (Submodule (ZMod 2) (Graph 3))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h01, h02⟩
    rw [Set.ncard_insert_of_notMem hn0 (Set.toFinite _), Set.ncard_pair h12]
  have h4 : ({evenWeightSubspace 3, supportSubspace (crossEdges (starPart 0)),
      supportSubspace (crossEdges (starPart 1)), supportSubspace (crossEdges (starPart 2))} :
        Set (Submodule (ZMod 2) (Graph 3))).ncard = 4 := by
    have hnE : evenWeightSubspace 3 ∉
        ({supportSubspace (crossEdges (starPart 0)), supportSubspace (crossEdges (starPart 1)),
          supportSubspace (crossEdges (starPart 2))} : Set (Submodule (ZMod 2) (Graph 3))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hE0, hE1, hE2⟩
    rw [Set.ncard_insert_of_notMem hnE (Set.toFinite _), hX]
  apply le_antisymm
  · exact (Set.ncard_le_ncard hTU hfin).trans hU4
  · rw [← h4]
    exact Set.ncard_le_ncard hsub (hfin.subset hTU)

end TriangleFreeCodeCap
