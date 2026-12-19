module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Labelled Simple Graphs, Triangle & Odd-Cycle Codes, and the Bipartite Upper Bound

Foundational definitions and unconditional all-`n` theorems for `TriangleFreeCodeCap`,
formalizing the Alon–Gujgiczer–Körner–Milojević–Simonyi (SIAM J. Discrete Math. 37,
2023, Proposition 8 / arXiv:2202.06810 Proposition 9) graph-code framework:

1. **Undirected edges & `ZMod 2`-edge space (`UEdge n`, `Graph n`):**
   - `UEdge n := { e : Sym2 (Fin n) // ¬ e.IsDiag }`, with exact cardinality `n.choose 2`.
   - `Graph n := UEdge n → ZMod 2`, inheriting `AddCommGroup`, `Module (ZMod 2)`, `Fintype`,
     and `DecidableEq`, proved equivalent to Mathlib's `SimpleGraph (Fin n)` with addition `+`
     equal to symmetric difference of edge sets.
2. **Triangles, simple odd cycles, and bipartiteness:**
   - `HasTriangle G`, `HasOddCycle G`, `IsBipartite G`.
   - `hasOddCycle_of_hasTriangle`, `not_hasOddCycle_of_isBipartite`,
     `not_hasTriangle_of_isBipartite`.
3. **Triangle codes, odd-cycle codes, and linear codes:**
   - `IsTriangleCode C`, `IsOddCycleCode C`, `IsLinearTriangleCode V`,
     `IsOptimalLinearTriangleCode V`.
   - Exact equivalence `isLinearTriangleCode_iff_isTriangleCode` and
     `card_submoduleFinset : (submoduleFinset V).card = 2 ^ Module.finrank (ZMod 2) V`.
4. **Unconditional Bipartite Upper Bound (`∀ n : ℕ`):**
   - For any bipartition `P : Fin n → Bool`, projection onto inside edges is injective on
     every odd-cycle code, yielding `C.card ≤ 2 ^ (insideEdges P).card`.
   - For any balanced bipartition (`balPart n`), `(crossEdges P).card = n ^ 2 / 4` and
     `(insideEdges P).card = n.choose 2 - n ^ 2 / 4 = (n / 2).choose 2 + ((n + 1) / 2).choose 2`.
   - Exact capacities `M_K3 n` and `M_Codd n` satisfy
     `M_K3 n ≤ M_Codd n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4)` for all `n : ℕ`.
5. **Necessary direct-sum complement and inside-projection properties of bound-attaining linear triangle codes (`dim = C(n,2) - floor(n^2/4)`):**
   - Every bound-attaining linear triangle code `V` (`IsOptimalLinearTriangleCode V`) is complementary
     to `supportSubspace (crossEdges P)` for every balanced bipartition `P`, and projects
     surjectively onto all inside-edge patterns.
-/

@[expose] public section

namespace TriangleFreeCodeCap

open Finset

/-! ## Section 1: Undirected Edges and Labelled Simple Graphs over `ZMod 2` -/

/-- An undirected edge (unordered pair of distinct vertices) on `Fin n`. -/
abbrev UEdge (n : ℕ) := { e : Sym2 (Fin n) // ¬ e.IsDiag }

/-- An ordered pair `(u, v)` with `u < v` in `Fin n`. -/
abbrev OrderedPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Construct an undirected edge from two distinct vertices `u ≠ v`. -/
def mkEdge {n : ℕ} {u v : Fin n} (h : u ≠ v) : UEdge n :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

lemma mkEdge_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    mkEdge h = mkEdge h.symm := by
  apply Subtype.ext
  exact Sym2.eq_swap

lemma sym2_mk_out_eq {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

/-- Canonical equivalence between strictly ordered pairs `u < v` and undirected edges `UEdge n`. -/
noncomputable def orderedPairEquivUEdge (n : ℕ) : OrderedPair n ≃ UEdge n where
  toFun p := mkEdge (ne_of_lt p.2)
  invFun e :=
    let p := e.1.out
    have hne : p.1 ≠ p.2 := by
      intro heq
      apply e.2
      rw [← sym2_mk_out_eq e.1, Sym2.mk_isDiag_iff]
      exact heq
    if hlt : p.1 < p.2 then ⟨(p.1, p.2), hlt⟩
    else ⟨(p.2, p.1), lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩
  left_inv p := by
    apply Subtype.ext
    have hmem : s(p.1.1, p.1.2) = s((s(p.1.1, p.1.2) : Sym2 (Fin n)).out.1,
        (s(p.1.1, p.1.2) : Sym2 (Fin n)).out.2) := (sym2_mk_out_eq _).symm
    rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [mkEdge, ← h1, ← h2, p.2, ↓reduceDIte]
    · have hnot : ¬ p.1.2 < p.1.1 := not_lt.mpr (le_of_lt p.2)
      simp only [mkEdge, ← h1, ← h2, hnot, ↓reduceDIte]
  right_inv e := by
    apply Subtype.ext
    dsimp only [mkEdge]
    split_ifs
    · exact sym2_mk_out_eq e.1
    · rw [Sym2.eq_swap]
      exact sym2_mk_out_eq e.1

lemma card_orderedPair (n : ℕ) : Fintype.card (OrderedPair n) = n.choose 2 := by
  have hsplit : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } =
      2 * Fintype.card (OrderedPair n) := by
    have heq : { p : Fin n × Fin n // p.1 ≠ p.2 } ≃ OrderedPair n ⊕ OrderedPair n :=
      { toFun := fun p =>
          if h : p.1.1 < p.1.2 then Sum.inl ⟨p.1, h⟩
          else Sum.inr ⟨(p.1.2, p.1.1), lt_of_le_of_ne (not_lt.mp h) p.2.symm⟩
        invFun := fun s => match s with
          | Sum.inl p => ⟨p.1, ne_of_lt p.2⟩
          | Sum.inr p => ⟨(p.1.2, p.1.1), (ne_of_lt p.2).symm⟩
        left_inv := fun p => by
          dsimp only
          split_ifs with h
          · rfl
          · exact Subtype.ext rfl
        right_inv := fun s => by
          cases s with
          | inl p => simp [p.2]
          | inr p =>
            have hnot : ¬ p.1.2 < p.1.1 := not_lt.mpr (le_of_lt p.2)
            simp [hnot] }
    rw [Fintype.card_congr heq, Fintype.card_sum, two_mul]
  have hoff : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } = n * (n - 1) := by
    have hcomp := Fintype.card_subtype_compl (fun p : Fin n × Fin n => p.1 = p.2)
    have hdiag : Fintype.card { p : Fin n × Fin n // p.1 = p.2 } = n := by
      have heq : { p : Fin n × Fin n // p.1 = p.2 } ≃ Fin n :=
        { toFun := fun p => p.1.1
          invFun := fun i => ⟨(i, i), rfl⟩
          left_inv := fun p => Subtype.ext (Prod.ext rfl p.2)
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_fin]
    have htot : Fintype.card (Fin n × Fin n) = n * n := by
      rw [Fintype.card_prod, Fintype.card_fin]
    have hmul : n * n - n = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_sub_one]
        have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        omega
    have hne_card : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } =
        Fintype.card { p : Fin n × Fin n // ¬ (p.1 = p.2) } := rfl
    rw [hne_card, hcomp, htot, hdiag, hmul]
  rw [Nat.choose_two_right]
  omega

lemma card_UEdge (n : ℕ) : Fintype.card (UEdge n) = n.choose 2 := by
  rw [← Fintype.card_congr (orderedPairEquivUEdge n), card_orderedPair]

/-- A labelled simple graph on `Fin n`, represented as an indicator vector in `UEdge n → ZMod 2`.
Vector addition `G + H` is symmetric difference of edge sets. -/
abbrev Graph (n : ℕ) := UEdge n → ZMod 2

/-- The `ZMod 2`-valued adjacency indicator of `G` at `(u, v)`. -/
def edgeVal {n : ℕ} (G : Graph n) (u v : Fin n) : ZMod 2 :=
  if h : u = v then 0 else G (mkEdge h)

/-- Adjacency relation of a labelled simple graph `G : Graph n`. -/
def adj {n : ℕ} (G : Graph n) (u v : Fin n) : Prop :=
  edgeVal G u v = 1

instance instDecidableAdj {n : ℕ} (G : Graph n) (u v : Fin n) : Decidable (adj G u v) :=
  inferInstanceAs (Decidable (edgeVal G u v = 1))

lemma edgeVal_self {n : ℕ} (G : Graph n) (u : Fin n) : edgeVal G u u = 0 := by
  simp [edgeVal]

lemma edgeVal_of_ne {n : ℕ} (G : Graph n) {u v : Fin n} (h : u ≠ v) :
    edgeVal G u v = G (mkEdge h) := by
  simp [edgeVal, h]

lemma edgeVal_symm {n : ℕ} (G : Graph n) (u v : Fin n) :
    edgeVal G u v = edgeVal G v u := by
  by_cases h : u = v
  · subst h; rfl
  · rw [edgeVal_of_ne G h, edgeVal_of_ne G (Ne.symm h), mkEdge_symm h]

lemma edgeVal_add {n : ℕ} (G H : Graph n) (u v : Fin n) :
    edgeVal (G + H) u v = edgeVal G u v + edgeVal H u v := by
  by_cases h : u = v
  · subst h; simp [edgeVal]
  · simp [edgeVal, h]

lemma adj_irrefl {n : ℕ} (G : Graph n) (u : Fin n) : ¬ adj G u u := by
  simp [adj, edgeVal]

lemma adj_symm {n : ℕ} {G : Graph n} {u v : Fin n} (h : adj G u v) : adj G v u := by
  rwa [adj, edgeVal_symm]

lemma adj_ne {n : ℕ} {G : Graph n} {u v : Fin n} (h : adj G u v) : u ≠ v := by
  intro heq
  subst heq
  exact adj_irrefl G u h

lemma adj_iff_mkEdge {n : ℕ} (G : Graph n) {u v : Fin n} (h : u ≠ v) :
    adj G u v ↔ G (mkEdge h) = 1 := by
  simp [adj, edgeVal, h]

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

lemma zmod2_add_eq_one_iff (x y : ZMod 2) : x + y = 1 ↔ (x = 1 ↔ y ≠ 1) := by
  revert x y
  decide

lemma graph_add_self {n : ℕ} (G : Graph n) : G + G = 0 := by
  ext e
  exact zmod2_add_self (G e)

lemma graph_sub_eq_add {n : ℕ} (G H : Graph n) : G - H = G + H := by
  ext e
  change G e - H e = G e + H e
  rcases zmod2_eq_zero_or_one (G e) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (H e) with h2 | h2 <;>
    rw [h1, h2] <;> decide

lemma graph_add_eq_zero_iff {n : ℕ} (G H : Graph n) : G + H = 0 ↔ G = H := by
  constructor
  · intro h
    calc G = G + (H + H) := by rw [graph_add_self, add_zero]
      _ = (G + H) + H := by rw [add_assoc]
      _ = H := by rw [h, zero_add]
  · intro h
    subst h
    exact graph_add_self G

lemma adj_add_iff {n : ℕ} (G H : Graph n) (u v : Fin n) :
    adj (G + H) u v ↔ (adj G u v ↔ ¬ adj H u v) := by
  rw [adj, edgeVal_add, zmod2_add_eq_one_iff]
  rfl

/-- Convert `G : Graph n` to a Mathlib `SimpleGraph (Fin n)`. -/
def toSimpleGraph {n : ℕ} (G : Graph n) : SimpleGraph (Fin n) where
  Adj u v := adj G u v
  symm := ⟨fun _ _ h => adj_symm (G := G) h⟩
  loopless := ⟨fun u => adj_irrefl G u⟩

/-- Convert a Mathlib `SimpleGraph (Fin n)` to `Graph n`. -/
noncomputable def ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Graph n :=
  fun e => by
    classical
    exact if e.1 ∈ G.edgeSet then 1 else 0

/-- Exact equivalence `Graph n ≃ SimpleGraph (Fin n)`, certifying mathematical fidelity. -/
noncomputable def graphEquivSimpleGraph (n : ℕ) : Graph n ≃ SimpleGraph (Fin n) where
  toFun := toSimpleGraph
  invFun := ofSimpleGraph
  left_inv G := by
    classical
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      have hmk : (⟨s(u, v), he⟩ : UEdge n) = mkEdge hne := rfl
      rw [hmk]
      simp only [ofSimpleGraph, mkEdge, SimpleGraph.mem_edgeSet]
      by_cases hadj : adj G u v
      · have h1 : (toSimpleGraph G).Adj u v := hadj
        simp only [h1, ↓reduceIte]
        exact ((adj_iff_mkEdge G hne).mp hadj).symm
      · have h0 : ¬ (toSimpleGraph G).Adj u v := hadj
        simp only [h0, ↓reduceIte]
        rcases zmod2_eq_zero_or_one (G (mkEdge hne)) with hz | ho
        · exact hz.symm
        · exact absurd ((adj_iff_mkEdge G hne).mpr ho) hadj
  right_inv G := by
    classical
    ext u v
    by_cases h : u = v
    · subst h
      simp [toSimpleGraph]
    · change adj (ofSimpleGraph G) u v ↔ G.Adj u v
      rw [adj_iff_mkEdge (ofSimpleGraph G) h]
      simp [ofSimpleGraph, mkEdge]

/-- The complete graph `K_n` (all edges present). -/
def completeGraph (n : ℕ) : Graph n := fun _ => 1

/-- The edge count (Hamming weight) of `G : Graph n`. -/
def graphWeight {n : ℕ} (G : Graph n) : ℕ :=
  (Finset.univ.filter (fun e : UEdge n => G e = 1)).card

lemma finrank_graph (n : ℕ) : Module.finrank (ZMod 2) (Graph n) = n.choose 2 := by
  rw [Module.finrank_pi, card_UEdge]

/-! ## Section 2: Triangles, Simple Odd Cycles, and Bipartiteness -/

/-- `G` contains a triangle (`K_3` subgraph). -/
def HasTriangle {n : ℕ} (G : Graph n) : Prop :=
  ∃ a b c : Fin n, a < b ∧ b < c ∧ adj G a b ∧ adj G b c ∧ adj G a c

lemma hasTriangle_iff_unordered {n : ℕ} (G : Graph n) :
    HasTriangle G ↔ ∃ a b c : Fin n, adj G a b ∧ adj G b c ∧ adj G a c := by
  constructor
  · rintro ⟨a, b, c, _, _, hab, hbc, hac⟩
    exact ⟨a, b, c, hab, hbc, hac⟩
  · rintro ⟨a, b, c, hab, hbc, hac⟩
    have hne_ab : a ≠ b := adj_ne hab
    have hne_bc : b ≠ c := adj_ne hbc
    have hne_ac : a ≠ c := adj_ne hac
    rcases lt_or_gt_of_ne hne_ab with h1 | h1
    · rcases lt_or_gt_of_ne hne_bc with h2 | h2
      · exact ⟨a, b, c, h1, h2, hab, hbc, hac⟩
      · rcases lt_or_gt_of_ne hne_ac with h3 | h3
        · exact ⟨a, c, b, h3, h2, hac, adj_symm hbc, hab⟩
        · exact ⟨c, a, b, h3, h1, adj_symm hac, hab, adj_symm hbc⟩
    · rcases lt_or_gt_of_ne hne_ac with h3 | h3
      · exact ⟨b, a, c, h1, h3, adj_symm hab, hac, hbc⟩
      · rcases lt_or_gt_of_ne hne_bc with h2 | h2
        · exact ⟨b, c, a, h2, h3, hbc, adj_symm hac, adj_symm hab⟩
        · exact ⟨c, b, a, h2, h1, adj_symm hbc, adj_symm hab, adj_symm hac⟩

lemma hasTriangle_mono {n : ℕ} {G H : Graph n}
    (hsub : ∀ e : UEdge n, G e = 1 → H e = 1) (ht : HasTriangle G) : HasTriangle H := by
  rcases ht with ⟨a, b, c, hab, hbc, e1, e2, e3⟩
  refine ⟨a, b, c, hab, hbc, ?_, ?_, ?_⟩
  · rw [adj_iff_mkEdge H (ne_of_lt hab)]
    exact hsub _ ((adj_iff_mkEdge G (ne_of_lt hab)).mp e1)
  · rw [adj_iff_mkEdge H (ne_of_lt hbc)]
    exact hsub _ ((adj_iff_mkEdge G (ne_of_lt hbc)).mp e2)
  · rw [adj_iff_mkEdge H (ne_of_lt (lt_trans hab hbc))]
    exact hsub _ ((adj_iff_mkEdge G (ne_of_lt (lt_trans hab hbc))).mp e3)

/-- `G` contains a genuine simple odd cycle of length `2k + 3`. -/
def HasOddCycle {n : ℕ} (G : Graph n) : Prop :=
  ∃ (k : ℕ) (v : Fin (2 * k + 3) → Fin n),
    Function.Injective v ∧ ∀ i : Fin (2 * k + 3), adj G (v i) (v (i + 1))

lemma hasOddCycle_of_hasTriangle {n : ℕ} {G : Graph n} (h : HasTriangle G) :
    HasOddCycle G := by
  rcases h with ⟨a, b, c, hab, hbc, eab, ebc, eac⟩
  refine ⟨0, ![a, b, c], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ne_of_lt, ne_of_gt, lt_trans hab hbc]
  · intro i
    fin_cases i
    · simpa using eab
    · simpa using ebc
    · simpa using adj_symm eac

/-- `G` is bipartite (admits a proper 2-coloring `Fin n → Bool`). -/
def IsBipartite {n : ℕ} (G : Graph n) : Prop :=
  ∃ color : Fin n → Bool, ∀ u v : Fin n, adj G u v → color u ≠ color v

lemma not_hasOddCycle_of_isBipartite {n : ℕ} {G : Graph n} (hbip : IsBipartite G) :
    ¬ HasOddCycle G := by
  intro hodd
  rcases hbip with ⟨color, hcol⟩
  rcases hodd with ⟨k, v, _, hadj⟩
  have hstep : ∀ (m : ℕ) (hm : m < 2 * k + 3),
      color (v ⟨m, hm⟩) = Bool.xor (color (v ⟨0, by omega⟩)) (decide (m % 2 = 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp
    | succ m ih =>
      intro hm
      have hm' : m < 2 * k + 3 := by omega
      have hsucc_eq : (⟨m, hm'⟩ : Fin (2 * k + 3)) + 1 = ⟨m + 1, hm⟩ := by
        apply Fin.ext
        change (m + 1 % (2 * k + 3)) % (2 * k + 3) = m + 1
        have h1 : 1 % (2 * k + 3) = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.mod_eq_of_lt hm]
      have hne := hcol (v ⟨m, hm'⟩) (v ⟨m + 1, hm⟩) (by rw [← hsucc_eq]; exact hadj ⟨m, hm'⟩)
      have hprev := ih hm'
      rw [hprev] at hne
      cases hc : color (v ⟨0, by omega⟩) <;> cases hcur : color (v ⟨m + 1, hm⟩) <;>
        by_cases hpar : m % 2 = 1 <;> simp_all <;> omega
  have hlast := hstep (2 * k + 2) (by omega)
  have heven : (2 * k + 2) % 2 = 0 := by omega
  simp only [heven, zero_ne_one, decide_false, Bool.xor_false] at hlast
  have hwrap : (⟨2 * k + 2, by omega⟩ : Fin (2 * k + 3)) + 1 = ⟨0, by omega⟩ := by
    apply Fin.ext
    change (2 * k + 2 + 1 % (2 * k + 3)) % (2 * k + 3) = 0
    have h1 : 1 % (2 * k + 3) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.mod_self (2 * k + 3)
  have hclose := hcol (v ⟨2 * k + 2, by omega⟩) (v ⟨0, by omega⟩)
    (by rw [← hwrap]; exact hadj ⟨2 * k + 2, by omega⟩)
  exact hclose hlast

lemma not_hasTriangle_of_isBipartite {n : ℕ} {G : Graph n} (hbip : IsBipartite G) :
    ¬ HasTriangle G :=
  fun ht => not_hasOddCycle_of_isBipartite hbip (hasOddCycle_of_hasTriangle ht)

/-! ## Section 3: Bipartitions, Cross/Inside Edge Counts, and Support Subspaces -/

/-- Decidable predicate indicating whether undirected edge `e` crosses bipartition `P`. -/
def isCrossEdge {n : ℕ} (P : Fin n → Bool) (e : UEdge n) : Bool :=
  Sym2.lift ⟨fun u v => P u != P v, fun u v => by dsimp only; cases P u <;> cases P v <;> rfl⟩ e.1

lemma isCrossEdge_mkEdge {n : ℕ} (P : Fin n → Bool) {u v : Fin n} (h : u ≠ v) :
    isCrossEdge P (mkEdge h) = (P u != P v) := rfl

/-- The finset of edges crossing bipartition `P`. -/
def crossEdges {n : ℕ} (P : Fin n → Bool) : Finset (UEdge n) :=
  Finset.univ.filter (fun e => isCrossEdge P e = true)

/-- The finset of edges inside one of the two parts of bipartition `P`. -/
def insideEdges {n : ℕ} (P : Fin n → Bool) : Finset (UEdge n) :=
  Finset.univ.filter (fun e => isCrossEdge P e = false)

/-- Subspace of graphs supported on an edge subset `S : Finset (UEdge n)`. -/
def supportSubspace {n : ℕ} (S : Finset (UEdge n)) : Submodule (ZMod 2) (Graph n) where
  carrier := { G | ∀ e : UEdge n, e ∉ S → G e = 0 }
  add_mem' hG hH e he := by simp [hG e he, hH e he]
  zero_mem' _ _ := rfl
  smul_mem' c _ hG e he := by simp [hG e he]

lemma mem_supportSubspace {n : ℕ} {S : Finset (UEdge n)} {G : Graph n} :
    G ∈ supportSubspace S ↔ ∀ e : UEdge n, e ∉ S → G e = 0 := Iff.rfl

/-- Linear equivalence between `supportSubspace S` and `S → ZMod 2`. -/
def supportSubspaceEquiv {n : ℕ} (S : Finset (UEdge n)) :
    supportSubspace S ≃ₗ[ZMod 2] ({ e : UEdge n // e ∈ S } → ZMod 2) where
  toFun G e := G.1 e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun e => if h : e ∈ S then f ⟨e, h⟩ else 0, fun e he => by simp [he]⟩
  left_inv G := by
    apply Subtype.ext
    ext e
    by_cases h : e ∈ S
    · simp [h]
    · simp [h, G.2 e h]
  right_inv f := by
    ext ⟨e, he⟩
    simp [he]

lemma finrank_supportSubspace {n : ℕ} (S : Finset (UEdge n)) :
    Module.finrank (ZMod 2) (supportSubspace S) = S.card := by
  rw [(supportSubspaceEquiv S).finrank_eq, Module.finrank_pi, Fintype.card_coe]

lemma isBipartite_of_mem_crossSubspace {n : ℕ} {P : Fin n → Bool} {G : Graph n}
    (hG : G ∈ supportSubspace (crossEdges P)) : IsBipartite G := by
  refine ⟨P, fun u v hadj => ?_⟩
  have hne : u ≠ v := adj_ne hadj
  have h1 : G (mkEdge hne) = 1 := (adj_iff_mkEdge G hne).mp hadj
  have hmem : mkEdge hne ∈ crossEdges P := by
    by_contra hnot
    have h0 := hG (mkEdge hne) hnot
    rw [h0] at h1
    exact zero_ne_one h1
  simp only [crossEdges, mem_filter, mem_univ, true_and, isCrossEdge_mkEdge, bne_iff_ne] at hmem
  exact hmem

lemma card_crossEdges_add_insideEdges {n : ℕ} (P : Fin n → Bool) :
    (crossEdges P).card + (insideEdges P).card = n.choose 2 := by
  have hdisj : Disjoint (crossEdges P) (insideEdges P) := by
    rw [crossEdges, insideEdges, Finset.disjoint_filter]
    intro e _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : crossEdges P ∪ insideEdges P = Finset.univ := by
    ext e
    simp only [crossEdges, insideEdges, mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases isCrossEdge P e <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_UEdge]

lemma card_crossEdges_eq {n : ℕ} (P : Fin n → Bool) :
    (crossEdges P).card =
      (Finset.univ.filter (fun v : Fin n => P v = true)).card *
      (Finset.univ.filter (fun v : Fin n => P v = false)).card := by
  let A := Finset.univ.filter (fun v : Fin n => P v = true)
  let B := Finset.univ.filter (fun v : Fin n => P v = false)
  have heq : { e : UEdge n // e ∈ crossEdges P } ≃
      { u : Fin n // u ∈ A } × { v : Fin n // v ∈ B } :=
    { toFun := fun ⟨e, he⟩ =>
        let p := e.1.out
        have hcr : P p.1 ≠ P p.2 := by
          have he' : isCrossEdge P e = true := (mem_filter.mp he).2
          unfold isCrossEdge at he'
          rw [← sym2_mk_out_eq e.1, Sym2.lift_mk, bne_iff_ne] at he'
          exact he'
        if h1 : P p.1 = true then
          have h2 : P p.2 = false := by
            cases hp2 : P p.2
            · rfl
            · exfalso; exact hcr (h1.trans hp2.symm)
          (⟨p.1, by simp [A, h1]⟩, ⟨p.2, by simp [B, h2]⟩)
        else
          have h1f : P p.1 = false := Bool.eq_false_iff.mpr h1
          have h2t : P p.2 = true := by
            cases hp2 : P p.2
            · exfalso; exact hcr (h1f.trans hp2.symm)
            · rfl
          (⟨p.2, by simp [A, h2t]⟩, ⟨p.1, by simp [B, h1f]⟩)
      invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ =>
        have hPu : P u = true := (mem_filter.mp hu).2
        have hPv : P v = false := (mem_filter.mp hv).2
        have hne : u ≠ v := by
          intro h; subst h; rw [hPu] at hPv; exact Bool.noConfusion hPv
        ⟨mkEdge hne, by simp [crossEdges, isCrossEdge_mkEdge, hPu, hPv]⟩
      left_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        dsimp only
        split_ifs
        · exact sym2_mk_out_eq e.1
        · dsimp only [mkEdge]
          rw [Sym2.eq_swap]
          exact sym2_mk_out_eq e.1
      right_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => by
        have hPu : P u = true := (mem_filter.mp hu).2
        have hPv : P v = false := (mem_filter.mp hv).2
        have hne : u ≠ v := by
          intro h; subst h; rw [hPu] at hPv; exact Bool.noConfusion hPv
        have hmem : s(u, v) = s((s(u, v) : Sym2 (Fin n)).out.1,
            (s(u, v) : Sym2 (Fin n)).out.2) := (sym2_mk_out_eq _).symm
        rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · apply Prod.ext <;> apply Subtype.ext <;>
            simp [mkEdge, ← h1, ← h2, hPu]
        · apply Prod.ext <;> apply Subtype.ext <;>
            simp [mkEdge, ← h1, ← h2, hPv] }
  have hcard := Fintype.card_congr heq
  simpa only [Fintype.card_coe, Fintype.card_prod] using hcard

/-- A bipartition `P : Fin n → Bool` is balanced if one side has size `⌊n / 2⌋`
(hence the other has size `⌈n / 2⌉ = n - ⌊n / 2⌋`). -/
def IsBalancedPart {n : ℕ} (P : Fin n → Bool) : Prop :=
  (Finset.univ.filter (fun v : Fin n => P v = true)).card = n / 2 ∨
  (Finset.univ.filter (fun v : Fin n => P v = false)).card = n / 2

/-- The canonical balanced bipartition `{0, ..., ⌊n/2⌋ - 1} | {⌊n/2⌋, ..., n - 1}`. -/
def balPart (n : ℕ) (i : Fin n) : Bool := decide (i.val < n / 2)

lemma card_filter_true_add_false {n : ℕ} (P : Fin n → Bool) :
    (Finset.univ.filter (fun v : Fin n => P v = true)).card +
    (Finset.univ.filter (fun v : Fin n => P v = false)).card = n := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun v : Fin n => P v = true))
      (Finset.univ.filter (fun v : Fin n => P v = false)) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : Finset.univ.filter (fun v : Fin n => P v = true) ∪
      Finset.univ.filter (fun v : Fin n => P v = false) = Finset.univ := by
    ext v
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases P v <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

lemma isBalancedPart_balPart (n : ℕ) : IsBalancedPart (balPart n) := by
  left
  have hle : n / 2 ≤ n := Nat.div_le_self n 2
  have heq : { v : Fin n // balPart n v = true } ≃ Fin (n / 2) :=
    { toFun := fun v => ⟨v.1.val, by simpa [balPart] using v.2⟩
      invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.2 hle⟩, by simp [balPart, i.2]⟩
      left_inv := fun v => by apply Subtype.ext; apply Fin.ext; rfl
      right_inv := fun i => by apply Fin.ext; rfl }
  have hcard : (Finset.univ.filter (fun v : Fin n => balPart n v = true)).card =
      Fintype.card { v : Fin n // balPart n v = true } := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr heq, Fintype.card_fin]

lemma half_mul_sub_half (n : ℕ) : (n / 2) * (n - n / 2) = n ^ 2 / 4 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) / 2 = k := by omega
    have h2 : 2 * k - k = k := by omega
    have h3 : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [h1, h2, h3, Nat.mul_div_cancel_left _ (by omega)]
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : 2 * k + 1 - k = k + 1 := by omega
    have h3 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [h1, h2, h3]
    omega

lemma sq_div_four_le_choose_two (n : ℕ) : n ^ 2 / 4 ≤ n.choose 2 := by
  have h := card_crossEdges_add_insideEdges (balPart n)
  have hc : (crossEdges (balPart n)).card = n ^ 2 / 4 := by
    rw [card_crossEdges_eq]
    have hbal := isBalancedPart_balPart n
    have hsum := card_filter_true_add_false (balPart n)
    rcases hbal with h1 | h2
    · have h2' : (Finset.univ.filter (fun v : Fin n => balPart n v = false)).card =
          n - n / 2 := by omega
      rw [h1, h2', half_mul_sub_half]
    · have h1' : (Finset.univ.filter (fun v : Fin n => balPart n v = true)).card =
          n - n / 2 := by omega
      rw [h1', h2, mul_comm, half_mul_sub_half]
  omega

lemma choose_succ_two (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma choose_two_sub_sq_div_four : ∀ n : ℕ,
    n.choose 2 - n ^ 2 / 4 = (n / 2).choose 2 + ((n + 1) / 2).choose 2
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := choose_two_sub_sq_div_four n
    have hle := sq_div_four_le_choose_two n
    have hc : (n + 2).choose 2 = n.choose 2 + 2 * n + 1 := by
      rw [choose_succ_two (n + 1), choose_succ_two n]
      omega
    have hsq : (n + 2) ^ 2 / 4 = n ^ 2 / 4 + n + 1 := by
      have h : (n + 2) ^ 2 = n ^ 2 + 4 * (n + 1) := by ring
      rw [h]
      omega
    have hd1 : (n + 2) / 2 = n / 2 + 1 := by omega
    have hd2 : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
    have hch1 : (n / 2 + 1).choose 2 = (n / 2).choose 2 + n / 2 := choose_succ_two (n / 2)
    have hch2 : ((n + 1) / 2 + 1).choose 2 = ((n + 1) / 2).choose 2 + (n + 1) / 2 :=
      choose_succ_two ((n + 1) / 2)
    rw [hc, hsq, hd1, hd2, hch1, hch2]
    omega

lemma card_crossEdges_of_balanced {n : ℕ} {P : Fin n → Bool} (hbal : IsBalancedPart P) :
    (crossEdges P).card = n ^ 2 / 4 := by
  rw [card_crossEdges_eq]
  have hsum := card_filter_true_add_false P
  rcases hbal with h1 | h2
  · have h2' : (Finset.univ.filter (fun v : Fin n => P v = false)).card = n - n / 2 := by omega
    rw [h1, h2', half_mul_sub_half]
  · have h1' : (Finset.univ.filter (fun v : Fin n => P v = true)).card = n - n / 2 := by omega
    rw [h1', h2, mul_comm, half_mul_sub_half]

lemma card_insideEdges_of_balanced {n : ℕ} {P : Fin n → Bool} (hbal : IsBalancedPart P) :
    (insideEdges P).card = n.choose 2 - n ^ 2 / 4 := by
  have h1 := card_crossEdges_add_insideEdges P
  have h2 := card_crossEdges_of_balanced hbal
  omega

/-! ## Section 4: Graph Codes, Bipartite Upper Bound, and Exact Capacities -/

/-- A triangle code on `Fin n`: a family of labelled graphs whose pairwise symmetric differences
all contain a triangle. -/
def IsTriangleCode {n : ℕ} (C : Finset (Graph n)) : Prop :=
  ∀ G ∈ C, ∀ H ∈ C, G ≠ H → HasTriangle (G + H)

/-- An odd-cycle code on `Fin n`: a family of labelled graphs whose pairwise symmetric differences
all contain a simple odd cycle. -/
def IsOddCycleCode {n : ℕ} (C : Finset (Graph n)) : Prop :=
  ∀ G ∈ C, ∀ H ∈ C, G ≠ H → HasOddCycle (G + H)

lemma isOddCycleCode_of_isTriangleCode {n : ℕ} {C : Finset (Graph n)}
    (h : IsTriangleCode C) : IsOddCycleCode C :=
  fun G hG H hH hne => hasOddCycle_of_hasTriangle (h G hG H hH hne)

/-- A linear triangle code on `Fin n`: a `ZMod 2`-subspace of `Graph n` in which every nonzero
graph contains a triangle. -/
def IsLinearTriangleCode {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) : Prop :=
  ∀ G ∈ V, G ≠ 0 → HasTriangle G

/-- An optimal linear triangle code on `Fin n`: a linear triangle code meeting the bipartite
dimension bound `n.choose 2 - n ^ 2 / 4`. -/
def IsOptimalLinearTriangleCode {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) : Prop :=
  IsLinearTriangleCode V ∧ Module.finrank (ZMod 2) V = n.choose 2 - n ^ 2 / 4

/-- Underlying `Finset` of a subspace `V : Submodule (ZMod 2) (Graph n)`. -/
noncomputable def submoduleFinset {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) : Finset (Graph n) :=
  letI := Classical.decPred (fun G : Graph n => G ∈ V)
  Finset.univ.filter (fun G => G ∈ V)

lemma mem_submoduleFinset {n : ℕ} {V : Submodule (ZMod 2) (Graph n)} {G : Graph n} :
    G ∈ submoduleFinset V ↔ G ∈ V := by
  simp [submoduleFinset]

lemma card_submoduleFinset {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) :
    (submoduleFinset V).card = 2 ^ Module.finrank (ZMod 2) V := by
  classical
  have h1 : (submoduleFinset V).card = Fintype.card V := by
    unfold submoduleFinset
    rw [Fintype.card_subtype]
  rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := V)]
  simp

lemma isLinearTriangleCode_iff_isTriangleCode {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) :
    IsLinearTriangleCode V ↔ IsTriangleCode (submoduleFinset V) := by
  constructor
  · intro h G hG H hH hne
    have hmem : G + H ∈ V := V.add_mem (mem_submoduleFinset.mp hG) (mem_submoduleFinset.mp hH)
    have hnz : G + H ≠ 0 := fun h0 => hne ((graph_add_eq_zero_iff G H).mp h0)
    exact h (G + H) hmem hnz
  · intro h G hG hnz
    have h0 : (0 : Graph n) ∈ submoduleFinset V := mem_submoduleFinset.mpr V.zero_mem
    have hG' : G ∈ submoduleFinset V := mem_submoduleFinset.mpr hG
    simpa using h G hG' 0 h0 hnz

/-- Linear projection of a graph onto the inside edges of bipartition `P`. -/
def insideProj {n : ℕ} (P : Fin n → Bool) :
    Graph n →ₗ[ZMod 2] ({ e : UEdge n // e ∈ insideEdges P } → ZMod 2) where
  toFun G e := G e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ker_insideProj {n : ℕ} (P : Fin n → Bool) :
    LinearMap.ker (insideProj P) = supportSubspace (crossEdges P) := by
  ext G
  rw [LinearMap.mem_ker, mem_supportSubspace]
  constructor
  · intro h e hnot
    have hfalse : isCrossEdge P e = false := by
      simp only [crossEdges, mem_filter, mem_univ, true_and] at hnot
      exact Bool.eq_false_iff.mpr hnot
    have hmem : e ∈ insideEdges P := by simp [insideEdges, hfalse]
    exact congr_fun h ⟨e, hmem⟩
  · intro h
    ext ⟨e, he⟩
    have hfalse : isCrossEdge P e = false := (mem_filter.mp he).2
    have hnot : e ∉ crossEdges P := by
      simp [crossEdges, hfalse]
    exact h e hnot

lemma insideProj_injOn_oddCycleCode {n : ℕ} (P : Fin n → Bool) {C : Finset (Graph n)}
    (hC : IsOddCycleCode C) :
    Set.InjOn (insideProj P) (C : Set (Graph n)) := by
  intro G hG H hH heq
  by_contra hne
  have hker : G + H ∈ LinearMap.ker (insideProj P) := by
    rw [LinearMap.mem_ker, map_add, heq]
    ext e
    exact zmod2_add_self _
  rw [ker_insideProj] at hker
  have hbip : IsBipartite (G + H) := isBipartite_of_mem_crossSubspace hker
  exact not_hasOddCycle_of_isBipartite hbip (hC G hG H hH hne)

/-- General bipartition upper bound: every odd-cycle code has at most `2 ^ |(insideEdges P)|`
members for any bipartition `P`. -/
theorem card_le_two_pow_insideEdges_of_isOddCycleCode {n : ℕ} (P : Fin n → Bool)
    {C : Finset (Graph n)} (hC : IsOddCycleCode C) :
    C.card ≤ 2 ^ (insideEdges P).card := by
  have hle := Finset.card_le_card_of_injOn (insideProj P) (fun _ _ => Finset.mem_univ _)
    (insideProj_injOn_oddCycleCode P hC)
  simpa only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe] using hle

/-- **Alon–Gujgiczer–Körner–Milojević–Simonyi Bipartite Upper Bound (Proposition 8 / 9, all `n`):**
Every odd-cycle code `C` on `Fin n` has size at most `2 ^ (n.choose 2 - n ^ 2 / 4)`. -/
theorem card_le_bipartiteBound_of_isOddCycleCode {n : ℕ} {C : Finset (Graph n)}
    (hC : IsOddCycleCode C) :
    C.card ≤ 2 ^ (n.choose 2 - n ^ 2 / 4) := by
  have h := card_le_two_pow_insideEdges_of_isOddCycleCode (balPart n) hC
  rwa [card_insideEdges_of_balanced (isBalancedPart_balPart n)] at h

/-- **Bipartite Upper Bound for triangle codes (all `n`):**
Every triangle code `C` on `Fin n` has size at most `2 ^ (n.choose 2 - n ^ 2 / 4)`. -/
theorem card_le_bipartiteBound_of_isTriangleCode {n : ℕ} {C : Finset (Graph n)}
    (hC : IsTriangleCode C) :
    C.card ≤ 2 ^ (n.choose 2 - n ^ 2 / 4) :=
  card_le_bipartiteBound_of_isOddCycleCode (isOddCycleCode_of_isTriangleCode hC)

/-- **Linear Bipartite Dimension Bound (all `n`):**
Every linear triangle code `V` on `Fin n` has `finrank V ≤ n.choose 2 - n ^ 2 / 4`. -/
theorem finrank_le_bipartiteExp_of_isLinearTriangleCode {n : ℕ}
    {V : Submodule (ZMod 2) (Graph n)} (hV : IsLinearTriangleCode V) :
    Module.finrank (ZMod 2) V ≤ n.choose 2 - n ^ 2 / 4 := by
  have hcard := card_le_bipartiteBound_of_isTriangleCode
    ((isLinearTriangleCode_iff_isTriangleCode V).mp hV)
  rw [card_submoduleFinset] at hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard

/-- Exact triangle-code capacity `M_K3(n)`: the maximum cardinality of a triangle code on `Fin n`. -/
noncomputable def M_K3 (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun C : Finset (Graph n) => IsTriangleCode C)
  (Finset.univ.filter (fun C : Finset (Graph n) => IsTriangleCode C)).sup Finset.card

/-- Exact odd-cycle-code capacity `M_Codd(n)`: the maximum cardinality of an odd-cycle code on `Fin n`. -/
noncomputable def M_Codd (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun C : Finset (Graph n) => IsOddCycleCode C)
  (Finset.univ.filter (fun C : Finset (Graph n) => IsOddCycleCode C)).sup Finset.card

lemma card_le_M_K3 {n : ℕ} {C : Finset (Graph n)} (hC : IsTriangleCode C) :
    C.card ≤ M_K3 n := by
  unfold M_K3
  exact Finset.le_sup (f := Finset.card) (by simp [hC])

lemma card_le_M_Codd {n : ℕ} {C : Finset (Graph n)} (hC : IsOddCycleCode C) :
    C.card ≤ M_Codd n := by
  unfold M_Codd
  exact Finset.le_sup (f := Finset.card) (by simp [hC])

lemma M_K3_le_M_Codd (n : ℕ) : M_K3 n ≤ M_Codd n := by
  unfold M_K3 M_Codd
  apply Finset.sup_mono
  intro C hC
  simp only [mem_filter, mem_univ, true_and] at hC ⊢
  exact isOddCycleCode_of_isTriangleCode hC

lemma M_Codd_le_bipartiteBound (n : ℕ) : M_Codd n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4) := by
  unfold M_Codd
  rw [Finset.sup_le_iff]
  intro C hC
  simp only [mem_filter, mem_univ, true_and] at hC
  exact card_le_bipartiteBound_of_isOddCycleCode hC

lemma M_K3_le_bipartiteBound (n : ℕ) : M_K3 n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4) :=
  le_trans (M_K3_le_M_Codd n) (M_Codd_le_bipartiteBound n)

lemma exists_triangleCode_card_eq_M_K3 (n : ℕ) :
    ∃ C : Finset (Graph n), IsTriangleCode C ∧ C.card = M_K3 n := by
  classical
  have hne : (Finset.univ.filter (fun C : Finset (Graph n) => IsTriangleCode C)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun G hG => (Finset.notMem_empty G hG).elim⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ :=
    Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [mem_filter, mem_univ, true_and] at hCmem
  refine ⟨C, hCmem, ?_⟩
  unfold M_K3
  convert hCmax.symm

lemma exists_oddCycleCode_card_eq_M_Codd (n : ℕ) :
    ∃ C : Finset (Graph n), IsOddCycleCode C ∧ C.card = M_Codd n := by
  classical
  have hne : (Finset.univ.filter (fun C : Finset (Graph n) => IsOddCycleCode C)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun G hG => (Finset.notMem_empty G hG).elim⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ :=
    Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [mem_filter, mem_univ, true_and] at hCmem
  refine ⟨C, hCmem, ?_⟩
  unfold M_Codd
  convert hCmax.symm

/-- An optimal linear triangle code on `Fin n` simultaneously forces both `M_K3(n)` and `M_Codd(n)`
to equal the exact bipartite bound `2 ^ (n.choose 2 - n ^ 2 / 4)`. -/
theorem M_K3_and_M_Codd_eq_of_optimal_linear {n : ℕ}
    {V : Submodule (ZMod 2) (Graph n)} (hopt : IsOptimalLinearTriangleCode V) :
    M_K3 n = 2 ^ (n.choose 2 - n ^ 2 / 4) ∧ M_Codd n = 2 ^ (n.choose 2 - n ^ 2 / 4) := by
  have hcode : IsTriangleCode (submoduleFinset V) :=
    (isLinearTriangleCode_iff_isTriangleCode V).mp hopt.1
  have hcard : (submoduleFinset V).card = 2 ^ (n.choose 2 - n ^ 2 / 4) := by
    rw [card_submoduleFinset, hopt.2]
  have hle1 : 2 ^ (n.choose 2 - n ^ 2 / 4) ≤ M_K3 n := by
    rw [← hcard]
    exact card_le_M_K3 hcode
  have hle2 : M_K3 n ≤ M_Codd n := M_K3_le_M_Codd n
  have hle3 : M_Codd n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4) := M_Codd_le_bipartiteBound n
  exact ⟨le_antisymm (le_trans hle2 hle3) hle1, le_antisymm hle3 (le_trans hle1 hle2)⟩

/-! ## Section 5: Necessary Direct-Sum Complement Properties of Bound-Attaining Linear Triangle Codes -/

lemma inf_crossSubspace_eq_bot_of_isLinearTriangleCode {n : ℕ} (P : Fin n → Bool)
    {V : Submodule (ZMod 2) (Graph n)} (hV : IsLinearTriangleCode V) :
    V ⊓ supportSubspace (crossEdges P) = ⊥ := by
  rw [eq_bot_iff]
  intro G ⟨hGV, hGB⟩
  by_contra hnz
  exact not_hasTriangle_of_isBipartite (isBipartite_of_mem_crossSubspace hGB) (hV G hGV hnz)

/-- Every bound-attaining linear triangle code `V` (`IsOptimalLinearTriangleCode V`) is a
direct-sum complement to the cross-edge subspace of ANY balanced bipartition `P`. -/
theorem isCompl_crossSubspace_of_optimal {n : ℕ} {P : Fin n → Bool} (hbal : IsBalancedPart P)
    {V : Submodule (ZMod 2) (Graph n)} (hopt : IsOptimalLinearTriangleCode V) :
    IsCompl V (supportSubspace (crossEdges P)) := by
  have hinf : V ⊓ supportSubspace (crossEdges P) = ⊥ :=
    inf_crossSubspace_eq_bot_of_isLinearTriangleCode P hopt.1
  have hsup : V ⊔ supportSubspace (crossEdges P) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq V (supportSubspace (crossEdges P))
    rw [hinf, finrank_bot, add_zero, hopt.2, finrank_supportSubspace,
      card_crossEdges_of_balanced hbal] at hadd
    rw [finrank_graph]
    have hle := sq_div_four_le_choose_two n
    omega
  exact ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩

/-- On a bound-attaining linear triangle code `V` (`IsOptimalLinearTriangleCode V`), projection
onto the inside edges of ANY balanced bipartition `P` is surjective onto all
`2 ^ (n.choose 2 - n ^ 2 / 4)` inside-edge patterns. -/
theorem insideProj_surjective_of_optimal {n : ℕ} {P : Fin n → Bool} (hbal : IsBalancedPart P)
    {V : Submodule (ZMod 2) (Graph n)} (hopt : IsOptimalLinearTriangleCode V) :
    ∀ f : { e : UEdge n // e ∈ insideEdges P } → ZMod 2, ∃ G ∈ V, insideProj P G = f := by
  intro f
  let G0 : Graph n := fun e => if h : e ∈ insideEdges P then f ⟨e, h⟩ else 0
  have hG0 : insideProj P G0 = f := by
    ext ⟨e, he⟩
    simp [insideProj, G0, he]
  have hcompl := isCompl_crossSubspace_of_optimal hbal hopt
  have hmem_top : G0 ∈ V ⊔ supportSubspace (crossEdges P) := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hmem_top with ⟨v, hv, b, hb, hvbg⟩
  refine ⟨v, hv, ?_⟩
  have hb_ker : insideProj P b = 0 := by
    rw [← LinearMap.mem_ker, ker_insideProj]
    exact hb
  calc insideProj P v = insideProj P v + insideProj P b := by rw [hb_ker, add_zero]
    _ = insideProj P (v + b) := (map_add _ _ _).symm
    _ = insideProj P G0 := by rw [hvbg]
    _ = f := hG0

end TriangleFreeCodeCap
