module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import TriangleFreeCodeCap.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

/-!
# Vertex-Permutation Symmetry No-Go Theorems and the Orbit-Space Direct-Sum Lemma

Unconditional all-`n` and `n = 7` algebraic symmetry obstructions for optimal linear
triangle codes:

1. **Vertex-permutation action (`permUEdge`, `permGraph`, `permGraphLin`, `permSubmodule`):**
   - Left action of `Equiv.Perm (Fin n)` on `UEdge n` and `Graph n`, preserving `HasTriangle`,
     `graphWeight`, optimality, and codeword weight counts (`weightCount_permSubmodule`),
     yielding the non-isomorphism criterion `not_permSubmodule_eq_of_weightCount_ne`.
2. **All-`n` Transposition No-Go (`no_transposition_invariant_optimal_code`, `∀ n ≥ 5`):**
   - No optimal linear triangle code on `Fin n` (`n ≥ 5`) is invariant under any transposition
     `Equiv.swap a b`.
3. **Orbit-Space Direct-Sum Lemma (`orbit_lemma_dim_fixed`, `orbit_lemma_triangleFree_bound`,
   `orbit_lemma_bipartition_obstruction`, `∀ n`, `∀ H : Subgroup (Equiv.Perm (Fin n))`):**
   - For any subgroup `H ≤ S_n`, any `H`-invariant optimal linear triangle code `V`, and any
     balanced bipartition `P` with `H`-invariant cross-edge set:
     1. `finrank (V ⊓ fixedGraphs H) + orbitCount H (crossEdges P) = orbitCount H Finset.univ`.
     2. For every `H`-invariant triangle-free edge set `S`,
        `orbitCount H S ≤ orbitCount H (crossEdges P)`.
     3. In particular, if any (possibly unbalanced) `H`-invariant bipartition `Q` has strictly
        more cross-edge orbits than `P`, no `H`-invariant optimal linear triangle code exists.
4. **All-`n` 3-Cycle No-Go (`no_threeCycle_invariant_optimal_code`, `∀ n ≥ 6`):**
   - Unconditional consequence of the Orbit-Space Direct-Sum Lemma via the unified formula
     `orbitCount H (crossEdges P_A) = (A.card - 2) * (n - A.card)` applied to `|A| = ⌊n/2⌋`
     versus `|A'| = ⌊n/2⌋ + 1`.
5. **All-Odd-`n` & `n = 7` Double-Transposition No-Go (`no_doubleTransposition_odd`,
   `no_doubleTransposition_n7`):**
   - Unconditional consequence of the Orbit-Space Direct-Sum Lemma comparing
     `(r - 1) * r` against `r^2 - r + 1` for odd `n = 2r + 1 ≥ 7` (6 vs 7 at `n = 7`).
6. **Power-obstruction corollaries (`no_perm_with_forbidden_pow_n7`):**
   - Any `π ∈ S_7` with a power equal to a transposition, 3-cycle, or double transposition
     cannot fix an optimal linear triangle code on `Fin 7`.
-/

@[expose] public section

namespace TriangleFreeCodeCap

open Finset

/-! ## Section 1: Vertex-Permutation Action on Edges, Graphs, and Subspaces -/

/-- Action of a vertex permutation `π : Equiv.Perm (Fin n)` on undirected edges `UEdge n`. -/
def permUEdge {n : ℕ} (π : Equiv.Perm (Fin n)) (e : UEdge n) : UEdge n :=
  ⟨Sym2.map π e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      intro h
      apply he
      change s(π u, π v).IsDiag at h
      rw [Sym2.mk_isDiag_iff] at h
      rw [Sym2.mk_isDiag_iff]
      exact π.injective h⟩

lemma permUEdge_mkEdge {n : ℕ} (π : Equiv.Perm (Fin n)) {u v : Fin n} (h : u ≠ v) :
    permUEdge π (mkEdge h) = mkEdge (π.injective.ne h) := by
  apply Subtype.ext
  rfl

lemma permUEdge_one {n : ℕ} (e : UEdge n) : permUEdge (1 : Equiv.Perm (Fin n)) e = e := by
  rcases e with ⟨e, he⟩
  apply Subtype.ext
  induction e using Sym2.ind with
  | _ u v => rfl

lemma permUEdge_mul {n : ℕ} (π σ : Equiv.Perm (Fin n)) (e : UEdge n) :
    permUEdge (π * σ) e = permUEdge π (permUEdge σ e) := by
  rcases e with ⟨e, he⟩
  apply Subtype.ext
  induction e using Sym2.ind with
  | _ u v => rfl

lemma permUEdge_inv_cancel {n : ℕ} (π : Equiv.Perm (Fin n)) (e : UEdge n) :
    permUEdge π (permUEdge π⁻¹ e) = e := by
  rw [← permUEdge_mul, mul_inv_cancel, permUEdge_one]

lemma permUEdge_cancel_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (e : UEdge n) :
    permUEdge π⁻¹ (permUEdge π e) = e := by
  rw [← permUEdge_mul, inv_mul_cancel, permUEdge_one]

/-- Permutation equivalence on `UEdge n` induced by `π : Equiv.Perm (Fin n)`. -/
def permUEdgeEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) : UEdge n ≃ UEdge n where
  toFun := permUEdge π
  invFun := permUEdge π⁻¹
  left_inv := permUEdge_cancel_inv π
  right_inv := permUEdge_inv_cancel π

/-- Left action of `π : Equiv.Perm (Fin n)` on labelled graphs `Graph n`. -/
def permGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (G : Graph n) : Graph n :=
  fun e => G (permUEdge π⁻¹ e)

lemma permGraph_one {n : ℕ} (G : Graph n) : permGraph (1 : Equiv.Perm (Fin n)) G = G := by
  ext e
  simp [permGraph, permUEdge_one]

lemma permGraph_mul {n : ℕ} (π σ : Equiv.Perm (Fin n)) (G : Graph n) :
    permGraph (π * σ) G = permGraph π (permGraph σ G) := by
  ext e
  simp [permGraph, mul_inv_rev, permUEdge_mul]

lemma permGraph_inv_cancel {n : ℕ} (π : Equiv.Perm (Fin n)) (G : Graph n) :
    permGraph π (permGraph π⁻¹ G) = G := by
  rw [← permGraph_mul, mul_inv_cancel, permGraph_one]

lemma permGraph_cancel_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (G : Graph n) :
    permGraph π⁻¹ (permGraph π G) = G := by
  rw [← permGraph_mul, inv_mul_cancel, permGraph_one]

lemma permGraph_add {n : ℕ} (π : Equiv.Perm (Fin n)) (G H : Graph n) :
    permGraph π (G + H) = permGraph π G + permGraph π H := rfl

lemma permGraph_smul {n : ℕ} (π : Equiv.Perm (Fin n)) (c : ZMod 2) (G : Graph n) :
    permGraph π (c • G) = c • permGraph π G := rfl

lemma permGraph_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permGraph π (0 : Graph n) = 0 := rfl

/-- Linear automorphism of `Graph n` induced by a vertex permutation `π`. -/
def permGraphLin {n : ℕ} (π : Equiv.Perm (Fin n)) : Graph n ≃ₗ[ZMod 2] Graph n where
  toFun := permGraph π
  map_add' := permGraph_add π
  map_smul' := permGraph_smul π
  invFun := permGraph π⁻¹
  left_inv := permGraph_cancel_inv π
  right_inv := permGraph_inv_cancel π

lemma adj_permGraph_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (G : Graph n) (u v : Fin n) :
    adj (permGraph π G) u v ↔ adj G (π⁻¹ u) (π⁻¹ v) := by
  by_cases h : u = v
  · subst h
    simp [adj_irrefl]
  · have h' : π⁻¹ u ≠ π⁻¹ v := π⁻¹.injective.ne h
    rw [adj_iff_mkEdge _ h, adj_iff_mkEdge _ h']
    simp only [permGraph, permUEdge_mkEdge]

lemma adj_permGraph_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (G : Graph n) (u v : Fin n) :
    adj (permGraph π G) (π u) (π v) ↔ adj G u v := by
  rw [adj_permGraph_iff]
  simp

lemma hasTriangle_permGraph_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (G : Graph n) :
    HasTriangle (permGraph π G) ↔ HasTriangle G := by
  rw [hasTriangle_iff_unordered, hasTriangle_iff_unordered]
  constructor
  · rintro ⟨a, b, c, h1, h2, h3⟩
    exact ⟨π⁻¹ a, π⁻¹ b, π⁻¹ c,
      (adj_permGraph_iff π G a b).mp h1,
      (adj_permGraph_iff π G b c).mp h2,
      (adj_permGraph_iff π G a c).mp h3⟩
  · rintro ⟨a, b, c, h1, h2, h3⟩
    exact ⟨π a, π b, π c,
      (adj_permGraph_apply π G a b).mpr h1,
      (adj_permGraph_apply π G b c).mpr h2,
      (adj_permGraph_apply π G a c).mpr h3⟩

lemma graphWeight_permGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (G : Graph n) :
    graphWeight (permGraph π G) = graphWeight G := by
  unfold graphWeight
  refine Finset.card_bij (fun e _ => permUEdge π⁻¹ e) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact he
  · intro e₁ _ e₂ _ h
    exact (permUEdgeEquiv π⁻¹).injective h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨permUEdge π e, ?_, permUEdge_cancel_inv π e⟩
    exact mem_filter.mpr ⟨mem_univ _, by simpa [permGraph, permUEdge_cancel_inv] using he⟩

/-- Image of a linear code `V` under vertex relabelling `π : Equiv.Perm (Fin n)`. -/
def permSubmodule {n : ℕ} (π : Equiv.Perm (Fin n)) (V : Submodule (ZMod 2) (Graph n)) :
    Submodule (ZMod 2) (Graph n) :=
  V.map (permGraphLin π).toLinearMap

lemma mem_permSubmodule_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (V : Submodule (ZMod 2) (Graph n)) (G : Graph n) :
    G ∈ permSubmodule π V ↔ permGraph π⁻¹ G ∈ V := by
  simp only [permSubmodule, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨H, hH, rfl⟩
    change permGraph π⁻¹ (permGraph π H) ∈ V
    rwa [permGraph_cancel_inv]
  · intro h
    exact ⟨permGraph π⁻¹ G, h, permGraph_inv_cancel π G⟩

/-- Number of codewords of exact edge weight `w` in linear code `V`. -/
noncomputable def weightCount {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) (w : ℕ) : ℕ :=
  ((submoduleFinset V).filter (fun G => graphWeight G = w)).card

lemma weightCount_permSubmodule {n : ℕ} (π : Equiv.Perm (Fin n))
    (V : Submodule (ZMod 2) (Graph n)) (w : ℕ) :
    weightCount (permSubmodule π V) w = weightCount V w := by
  unfold weightCount
  refine Finset.card_bij (fun G _ => permGraph π⁻¹ G) ?_ ?_ ?_
  · intro G hG
    simp only [mem_filter, mem_submoduleFinset, mem_permSubmodule_iff] at hG ⊢
    exact ⟨hG.1, by rw [graphWeight_permGraph]; exact hG.2⟩
  · intro G₁ _ G₂ _ h
    exact (permGraphLin π⁻¹).injective h
  · intro G hG
    simp only [mem_filter, mem_submoduleFinset] at hG
    refine ⟨permGraph π G, ?_, permGraph_cancel_inv π G⟩
    simp only [mem_filter, mem_submoduleFinset, mem_permSubmodule_iff, permGraph_cancel_inv,
      graphWeight_permGraph]
    exact hG

/-- Non-isomorphism criterion: two linear codes with different weight counts at any weight `w`
are not equivalent under any vertex permutation `π ∈ S_n`. -/
theorem not_permSubmodule_eq_of_weightCount_ne {n : ℕ}
    {V₁ V₂ : Submodule (ZMod 2) (Graph n)} {w : ℕ}
    (hne : weightCount V₁ w ≠ weightCount V₂ w) :
    ∀ π : Equiv.Perm (Fin n), permSubmodule π V₁ ≠ V₂ := by
  intro π heq
  apply hne
  rw [← heq, weightCount_permSubmodule]

/-- A subspace `V` is invariant under vertex permutation `π`. -/
def IsPermInvariant {n : ℕ} (π : Equiv.Perm (Fin n)) (V : Submodule (ZMod 2) (Graph n)) : Prop :=
  ∀ G ∈ V, permGraph π G ∈ V

/-- A subspace `V` is invariant under every permutation in subgroup `H ≤ S_n`. -/
def IsGroupInvariant {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (V : Submodule (ZMod 2) (Graph n)) : Prop :=
  ∀ π ∈ H, IsPermInvariant π V

lemma isPermInvariant_pow {n : ℕ} {π : Equiv.Perm (Fin n)} {V : Submodule (ZMod 2) (Graph n)}
    (h : IsPermInvariant π V) : ∀ k : ℕ, IsPermInvariant (π ^ k) V
  | 0 => fun G hG => by simpa [permGraph_one] using hG
  | k + 1 => fun G hG => by
    rw [pow_succ', permGraph_mul]
    exact h _ (isPermInvariant_pow h k G hG)

lemma isPermInvariant_inv {n : ℕ} {π : Equiv.Perm (Fin n)} {V : Submodule (ZMod 2) (Graph n)}
    (h : IsPermInvariant π V) : IsPermInvariant π⁻¹ V := by
  have hfin : IsOfFinOrder π := isOfFinOrder_of_finite π
  have hpos : 0 < orderOf π := hfin.orderOf_pos
  have hpow : π * π ^ (orderOf π - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  have hinv : π⁻¹ = π ^ (orderOf π - 1) := inv_eq_of_mul_eq_one_right hpow
  rw [hinv]
  exact isPermInvariant_pow h (orderOf π - 1)

lemma isPermInvariant_iff_zpowers {n : ℕ} {π : Equiv.Perm (Fin n)}
    {V : Submodule (ZMod 2) (Graph n)} :
    IsPermInvariant π V ↔ IsGroupInvariant (Subgroup.zpowers π) V := by
  constructor
  · intro h σ hσ
    rcases Subgroup.mem_zpowers_iff.mp hσ with ⟨k, rfl⟩
    cases k with
    | ofNat m =>
      simpa using isPermInvariant_pow h m
    | negSucc m =>
      have hinv := isPermInvariant_inv h
      have heq : π ^ Int.negSucc m = (π⁻¹) ^ (m + 1) := by
        rw [zpow_negSucc, inv_pow]
      rw [heq]
      exact isPermInvariant_pow hinv (m + 1)
  · intro h
    exact h π (Subgroup.mem_zpowers π)

/-! ## Section 2: All-`n` Transposition No-Go Theorem (`∀ n ≥ 5`) -/

/-- **All-`n` Transposition No-Go (unconditional for every `n ≥ 5`):**
No optimal linear triangle code on `Fin n` (`n ≥ 5`) is invariant under any transposition
`Equiv.swap a b` (`a ≠ b`). -/
theorem no_transposition_invariant_optimal_code
    {n : ℕ} (hn : 5 ≤ n) {a b : Fin n} (hab : a ≠ b)
    (V : Submodule (ZMod 2) (Graph n))
    (hopt : IsOptimalLinearTriangleCode V) :
    ¬ IsPermInvariant (Equiv.swap a b) V := by
  intro hinv
  let s : Equiv.Perm (Fin n) := Equiv.swap a b
  have hs_inv : s⁻¹ = s := Equiv.swap_inv a b
  -- Step 1: Every `G ∈ V` must be fixed by `s`, since `G + s(G)` is bipartite.
  have hfixed : ∀ G ∈ V, permGraph s G = G := by
    intro G hG
    have hmem : G + permGraph s G ∈ V := V.add_mem hG (hinv G hG)
    have hbip : IsBipartite (G + permGraph s G) := by
      refine ⟨fun x => decide (x = a ∨ x = b), fun u v hadj => ?_⟩
      have hne : u ≠ v := adj_ne hadj
      have h1 : (G + permGraph s G) (mkEdge hne) = 1 := (adj_iff_mkEdge _ hne).mp hadj
      intro hcol
      dsimp only at hcol
      have hfix_e : permUEdge s (mkEdge hne) = mkEdge hne := by
        by_cases hu : u = a ∨ u = b
        · have hv : v = a ∨ v = b := by
            have hu' : decide (u = a ∨ u = b) = true := decide_eq_true hu
            rw [hu'] at hcol
            exact of_decide_eq_true hcol.symm
          apply Subtype.ext
          change s(s u, s v) = s(u, v)
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl hne
          · simp [s, Sym2.eq_swap]
          · simp [s, Sym2.eq_swap]
          · exact absurd rfl hne
        · have hv : ¬ (v = a ∨ v = b) := by
            have hu' : decide (u = a ∨ u = b) = false := decide_eq_false hu
            rw [hu'] at hcol
            exact of_decide_eq_false hcol.symm
          push Not at hu hv
          apply Subtype.ext
          change s(s u, s v) = s(u, v)
          rw [Equiv.swap_apply_of_ne_of_ne hu.1 hu.2, Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
      have hsame : (permGraph s G) (mkEdge hne) = G (mkEdge hne) := by
        change G (permUEdge s⁻¹ (mkEdge hne)) = G (mkEdge hne)
        rw [hs_inv, hfix_e]
      change G (mkEdge hne) + (permGraph s G) (mkEdge hne) = 1 at h1
      rw [hsame, zmod2_add_self] at h1
      exact zero_ne_one h1
    have hzero : G + permGraph s G = 0 := by
      by_contra hnz
      exact not_hasTriangle_of_isBipartite hbip (hopt.1 _ hmem hnz)
    exact ((graph_add_eq_zero_iff G (permGraph s G)).mp hzero).symm
  -- Step 2: Pick a third vertex `x ∉ {a, b}` and put `{a, b, x}` on the larger side of a
  -- balanced bipartition `P` (possible since `n - n / 2 ≥ 3` for `n ≥ 5`).
  have hrest_pos : 0 < (Finset.univ \ ({a, b} : Finset (Fin n))).card := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, Finset.card_pair hab]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hrest_pos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
  have hxa : x ≠ a := fun h => hx.2 (Or.inl h)
  have hxb : x ≠ b := fun h => hx.2 (Or.inr h)
  let T : Finset (Fin n) := {a, b, x}
  have hTcard : T.card = 3 := by
    have h1 : a ∉ ({b, x} : Finset (Fin n)) := by simp [hab, hxa.symm]
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair hxb.symm]
  have hle_side : T.card ≤ n - n / 2 := by omega
  have hside_le : n - n / 2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨S, hTS, hScard⟩ := Finset.exists_superset_card_eq hle_side hside_le
  let P : Fin n → Bool := fun v => decide (v ∉ S)
  have hS_eq : Finset.univ.filter (fun v : Fin n => P v = false) = S := by
    ext v
    simp [P]
  have hbal : IsBalancedPart P := by
    left
    have hsum := card_filter_true_add_false P
    rw [hS_eq, hScard] at hsum
    omega
  have haS : a ∈ S := hTS (by simp [T])
  have hbS : b ∈ S := hTS (by simp [T])
  have hxS : x ∈ S := hTS (by simp [T])
  have hax_in : mkEdge hxa.symm ∈ insideEdges P := by
    simp [insideEdges, isCrossEdge_mkEdge, P, haS, hxS]
  have hbx_in : mkEdge hxb.symm ∈ insideEdges P := by
    simp [insideEdges, isCrossEdge_mkEdge, P, hbS, hxS]
  have hed_ne : mkEdge hxa.symm ≠ mkEdge hxb.symm := by
    intro heq
    have hsym := congrArg Subtype.val heq
    change s(a, x) = s(b, x) at hsym
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hxa h1.symm
  -- Step 3: Surjectivity of inside-edge projection yields `G ∈ V` with `G(ax) = 1`, `G(bx) = 0`.
  obtain ⟨G, hGV, hproj⟩ := insideProj_surjective_of_optimal hbal hopt
    (fun e => if e.1 = mkEdge hxa.symm then 1 else 0)
  have hGax : G (mkEdge hxa.symm) = 1 := by
    have := congr_fun hproj ⟨mkEdge hxa.symm, hax_in⟩
    simpa [insideProj] using this
  have hGbx : G (mkEdge hxb.symm) = 0 := by
    have := congr_fun hproj ⟨mkEdge hxb.symm, hbx_in⟩
    simpa [insideProj, hed_ne.symm] using this
  have hGs := congr_fun (hfixed G hGV) (mkEdge hxa.symm)
  have hswap_e : permUEdge s⁻¹ (mkEdge hxa.symm) = mkEdge hxb.symm := by
    rw [hs_inv]
    apply Subtype.ext
    change s(s a, s x) = s(b, x)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  change G (permUEdge s⁻¹ (mkEdge hxa.symm)) = G (mkEdge hxa.symm) at hGs
  rw [hswap_e, hGbx, hGax] at hGs
  exact zero_ne_one hGs

/-! ## Section 3: Orbit-Space Direct-Sum Lemma (All `n`, All `H ≤ S_n`) -/

/-- The subspace of `H`-fixed graphs in `Graph n`. -/
def fixedGraphs {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) : Submodule (ZMod 2) (Graph n) where
  carrier := { G | ∀ π ∈ H, permGraph π G = G }
  add_mem' hG hH π hπ := by rw [permGraph_add, hG π hπ, hH π hπ]
  zero_mem' _ _ := rfl
  smul_mem' c _ hG π hπ := by rw [permGraph_smul, hG π hπ]

lemma mem_fixedGraphs {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {G : Graph n} :
    G ∈ fixedGraphs H ↔ ∀ π ∈ H, permGraph π G = G := Iff.rfl

/-- An edge finset `S` is `H`-invariant if every `π ∈ H` maps `S` into `S`. -/
def IsEdgeSetInvariant {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (S : Finset (UEdge n)) : Prop :=
  ∀ π ∈ H, ∀ e ∈ S, permUEdge π e ∈ S

lemma isEdgeSetInvariant_univ {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :
    IsEdgeSetInvariant H (Finset.univ : Finset (UEdge n)) :=
  fun _ _ _ _ => Finset.mem_univ _

lemma isGroupInvariant_supportSubspace {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (UEdge n)} (hS : IsEdgeSetInvariant H S) :
    IsGroupInvariant H (supportSubspace S) := by
  intro π hπ G hG e he
  change G (permUEdge π⁻¹ e) = 0
  apply hG
  intro hmem
  have hback : permUEdge π (permUEdge π⁻¹ e) ∈ S := hS π hπ _ hmem
  rw [permUEdge_inv_cancel] at hback
  exact he hback

/-- The `H`-orbit of an undirected edge `e : UEdge n`. -/
noncomputable def edgeOrbit {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (e : UEdge n) :
    Finset (UEdge n) :=
  letI := Classical.decPred (fun π : Equiv.Perm (Fin n) => π ∈ H)
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ∈ H)).image (fun π => permUEdge π e)

/-- The finset of `H`-orbits intersecting an edge subset `S`. -/
noncomputable def orbitSet {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (S : Finset (UEdge n)) :
    Finset (Finset (UEdge n)) :=
  S.image (edgeOrbit H)

/-- The number of `H`-orbits on an `H`-invariant edge set `S`. -/
noncomputable def orbitCount {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (S : Finset (UEdge n)) :
    ℕ :=
  (orbitSet H S).card

lemma mem_edgeOrbit_iff {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {e e' : UEdge n} :
    e' ∈ edgeOrbit H e ↔ ∃ π ∈ H, permUEdge π e = e' := by
  classical
  simp [edgeOrbit]

lemma mem_edgeOrbit_self {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (e : UEdge n) :
    e ∈ edgeOrbit H e :=
  mem_edgeOrbit_iff.mpr ⟨1, H.one_mem, permUEdge_one e⟩

lemma edgeOrbit_nonempty {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (e : UEdge n) :
    (edgeOrbit H e).Nonempty :=
  ⟨e, mem_edgeOrbit_self H e⟩

lemma edgeOrbit_eq_of_mem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {e e' : UEdge n}
    (h : e' ∈ edgeOrbit H e) : edgeOrbit H e' = edgeOrbit H e := by
  rcases mem_edgeOrbit_iff.mp h with ⟨π, hπ, rfl⟩
  ext x
  simp only [mem_edgeOrbit_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ * π, H.mul_mem hσ hπ, permUEdge_mul σ π e⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨σ * π⁻¹, H.mul_mem hσ (H.inv_mem hπ), ?_⟩
    rw [permUEdge_mul, permUEdge_cancel_inv]

lemma edgeOrbit_permUEdge {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ H) (e : UEdge n) :
    edgeOrbit H (permUEdge π e) = edgeOrbit H e :=
  edgeOrbit_eq_of_mem (mem_edgeOrbit_iff.mpr ⟨π, hπ, rfl⟩)

lemma edgeOrbit_subset_of_invariant {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (UEdge n)} (hS : IsEdgeSetInvariant H S) {e : UEdge n} (he : e ∈ S) :
    edgeOrbit H e ⊆ S := by
  intro e' he'
  rcases mem_edgeOrbit_iff.mp he' with ⟨π, hπ, rfl⟩
  exact hS π hπ e he

/-- Exact dimension of `supportSubspace S ⊓ fixedGraphs H`: equals `orbitCount H S` for every
`H`-invariant edge set `S`, in any characteristic (including `ZMod 2`) and for every `H ≤ S_n`. -/
theorem finrank_supportSubspace_inf_fixedGraphs {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (UEdge n)} (hS : IsEdgeSetInvariant H S) :
    Module.finrank (ZMod 2)
      (supportSubspace S ⊓ fixedGraphs H : Submodule (ZMod 2) (Graph n)) = orbitCount H S := by
  classical
  have hO_ne : ∀ O ∈ orbitSet H S, O.Nonempty := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨e, _, rfl⟩
    exact edgeOrbit_nonempty H e
  let rep : { O : Finset (UEdge n) // O ∈ orbitSet H S } → UEdge n :=
    fun O => (hO_ne O.1 O.2).choose
  have hrep_mem : ∀ O : { O : Finset (UEdge n) // O ∈ orbitSet H S }, rep O ∈ O.1 :=
    fun O => (hO_ne O.1 O.2).choose_spec
  have hrep_in_S : ∀ O : { O : Finset (UEdge n) // O ∈ orbitSet H S }, rep O ∈ S := by
    intro O
    rcases Finset.mem_image.mp O.2 with ⟨e, heS, heq⟩
    have hmem : rep O ∈ edgeOrbit H e := by rw [heq]; exact hrep_mem O
    exact edgeOrbit_subset_of_invariant hS heS hmem
  have hrep_orbit : ∀ O : { O : Finset (UEdge n) // O ∈ orbitSet H S },
      edgeOrbit H (rep O) = O.1 := by
    intro O
    rcases Finset.mem_image.mp O.2 with ⟨e, _, heq⟩
    have hmem : rep O ∈ edgeOrbit H e := by rw [heq]; exact hrep_mem O
    rw [edgeOrbit_eq_of_mem hmem, heq]
  let eEquiv : (supportSubspace S ⊓ fixedGraphs H : Submodule (ZMod 2) (Graph n)) ≃ₗ[ZMod 2]
      ({ O : Finset (UEdge n) // O ∈ orbitSet H S } → ZMod 2) :=
    { toFun := fun G O => G.1 (rep O)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun e => if he : e ∈ S then f ⟨edgeOrbit H e, Finset.mem_image_of_mem _ he⟩ else 0,
          ⟨fun e he => by simp [he],
           fun π hπ => by
             ext e
             change (if he' : permUEdge π⁻¹ e ∈ S then
               f ⟨edgeOrbit H (permUEdge π⁻¹ e), Finset.mem_image_of_mem _ he'⟩ else 0) =
               if he : e ∈ S then f ⟨edgeOrbit H e, Finset.mem_image_of_mem _ he⟩ else 0
             have hiff : permUEdge π⁻¹ e ∈ S ↔ e ∈ S := by
               constructor
               · intro h; simpa [permUEdge_inv_cancel] using hS π hπ _ h
               · intro h; exact hS π⁻¹ (H.inv_mem hπ) _ h
             by_cases he : e ∈ S
             · have he' : permUEdge π⁻¹ e ∈ S := hiff.mpr he
               simp only [he, he', ↓reduceDIte]
               congr 1
               exact Subtype.ext (edgeOrbit_permUEdge (H.inv_mem hπ) e)
             · have he' : permUEdge π⁻¹ e ∉ S := fun h => he (hiff.mp h)
               simp [he, he']⟩⟩
      left_inv := fun G => by
        apply Subtype.ext
        ext e
        by_cases he : e ∈ S
        · simp only [he, ↓reduceDIte]
          have hmem : rep ⟨edgeOrbit H e, Finset.mem_image_of_mem _ he⟩ ∈ edgeOrbit H e :=
            hrep_mem ⟨edgeOrbit H e, Finset.mem_image_of_mem _ he⟩
          rcases mem_edgeOrbit_iff.mp hmem with ⟨π, hπ, hπe⟩
          have hfix := congr_fun (G.2.2 π⁻¹ (H.inv_mem hπ)) e
          change G.1 (permUEdge (π⁻¹)⁻¹ e) = G.1 e at hfix
          rw [inv_inv, hπe] at hfix
          exact hfix
        · simp only [he, ↓reduceDIte]
          exact (G.2.1 e he).symm
      right_inv := fun f => by
        ext O
        have hSrep : rep O ∈ S := hrep_in_S O
        simp only [hSrep, ↓reduceDIte]
        congr 1
        exact Subtype.ext (hrep_orbit O) }
  rw [eEquiv.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  rfl

lemma finrank_fixedGraphs {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :
    Module.finrank (ZMod 2) (fixedGraphs H) = orbitCount H Finset.univ := by
  have htop : supportSubspace (Finset.univ : Finset (UEdge n)) = ⊤ := by
    ext G
    simp [supportSubspace]
  have h := finrank_supportSubspace_inf_fixedGraphs (isEdgeSetInvariant_univ H)
  rw [htop, top_inf_eq] at h
  exact h

/-- Direct-sum decomposition of `H`-fixed subspaces: if `V` and `B` are complementary
`H`-invariant subspaces of `Graph n`, then `V ⊓ fixedGraphs H` and `B ⊓ fixedGraphs H`
give a direct-sum decomposition of `fixedGraphs H` (valid in characteristic 2, with no
coprimality assumption on `|H|`). -/
theorem finrank_fixed_direct_sum {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {V B : Submodule (ZMod 2) (Graph n)}
    (hV : IsGroupInvariant H V) (hB : IsGroupInvariant H B)
    (hcompl : IsCompl V B) :
    Module.finrank (ZMod 2) (V ⊓ fixedGraphs H : Submodule (ZMod 2) (Graph n)) +
      Module.finrank (ZMod 2) (B ⊓ fixedGraphs H : Submodule (ZMod 2) (Graph n)) =
      Module.finrank (ZMod 2) (fixedGraphs H) := by
  have hinf : (V ⊓ fixedGraphs H) ⊓ (B ⊓ fixedGraphs H) = ⊥ := by
    rw [eq_bot_iff]
    intro G ⟨⟨hGV, _⟩, ⟨hGB, _⟩⟩
    have hmem : G ∈ V ⊓ B := ⟨hGV, hGB⟩
    rw [hcompl.inf_eq_bot] at hmem
    exact hmem
  have hsup : (V ⊓ fixedGraphs H) ⊔ (B ⊓ fixedGraphs H) = fixedGraphs H := by
    apply le_antisymm
    · exact sup_le inf_le_right inf_le_right
    · intro x hx
      have htop : x ∈ V ⊔ B := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨v, hv, b, hb, hvbx⟩
      have hv_fix : v ∈ fixedGraphs H := by
        intro π hπ
        have hsum_eq : permGraph π v + permGraph π b = v + b := by
          rw [← permGraph_add, hvbx, hx π hπ]
        have hdiff_eq : permGraph π v + v = permGraph π b + b := by
          calc permGraph π v + v
              = (permGraph π v + permGraph π b) + (permGraph π b + v) := by
                rw [add_assoc, ← add_assoc (permGraph π b), graph_add_self, zero_add]
            _ = (v + b) + (permGraph π b + v) := by rw [hsum_eq]
            _ = (v + v) + (permGraph π b + b) := by abel
            _ = permGraph π b + b := by rw [graph_add_self, zero_add]
        have hmemV : permGraph π v + v ∈ V := V.add_mem (hV π hπ v hv) hv
        have hmemB : permGraph π v + v ∈ B := by
          rw [hdiff_eq]
          exact B.add_mem (hB π hπ b hb) hb
        have hzero : permGraph π v + v = 0 := by
          have : permGraph π v + v ∈ V ⊓ B := ⟨hmemV, hmemB⟩
          rw [hcompl.inf_eq_bot] at this
          exact this
        exact (graph_add_eq_zero_iff _ _).mp hzero
      have hb_fix : b ∈ fixedGraphs H := by
        intro π hπ
        have hsum_eq : permGraph π v + permGraph π b = v + b := by
          rw [← permGraph_add, hvbx, hx π hπ]
        rw [hv_fix π hπ] at hsum_eq
        exact add_left_cancel hsum_eq
      rw [← hvbx]
      exact Submodule.add_mem_sup ⟨hv, hv_fix⟩ ⟨hb, hb_fix⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ fixedGraphs H) (B ⊓ fixedGraphs H)
  rw [hsup, hinf, finrank_bot, add_zero] at hadd
  exact hadd.symm

/-- **Orbit-Space Direct-Sum Lemma, Part 1 (all `n` and all `H ≤ S_n`):**
If `V` is an `H`-invariant optimal linear triangle code and `P` is a balanced bipartition
with `H`-invariant cross-edge set, then
`dim(V^H) + orb_H(cross(P)) = orb_H(E)`. -/
theorem orbit_lemma_dim_fixed
    {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {V : Submodule (ZMod 2) (Graph n)}
    (hopt : IsOptimalLinearTriangleCode V)
    (hV : IsGroupInvariant H V)
    {P : Fin n → Bool} (hbal : IsBalancedPart P)
    (hP : IsEdgeSetInvariant H (crossEdges P)) :
    Module.finrank (ZMod 2) (V ⊓ fixedGraphs H : Submodule (ZMod 2) (Graph n)) +
      orbitCount H (crossEdges P) = orbitCount H Finset.univ := by
  have hcompl := isCompl_crossSubspace_of_optimal hbal hopt
  have hB := isGroupInvariant_supportSubspace hP
  have hsum := finrank_fixed_direct_sum hV hB hcompl
  rw [finrank_supportSubspace_inf_fixedGraphs hP, finrank_fixedGraphs] at hsum
  exact hsum

/-- **Orbit-Space Direct-Sum Lemma, Part 2 (all `n` and all `H ≤ S_n`):**
Under the hypotheses of Part 1, every `H`-invariant triangle-free edge set `S` satisfies
`orb_H(S) ≤ orb_H(cross(P))`. -/
theorem orbit_lemma_triangleFree_bound
    {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {V : Submodule (ZMod 2) (Graph n)}
    (hopt : IsOptimalLinearTriangleCode V)
    (hV : IsGroupInvariant H V)
    {P : Fin n → Bool} (hbal : IsBalancedPart P)
    (hP : IsEdgeSetInvariant H (crossEdges P))
    {S : Finset (UEdge n)} (hS : IsEdgeSetInvariant H S)
    (htf : ¬ HasTriangle (fun e => if e ∈ S then 1 else 0)) :
    orbitCount H S ≤ orbitCount H (crossEdges P) := by
  have hdim1 := orbit_lemma_dim_fixed hopt hV hbal hP
  have hinf : (V ⊓ fixedGraphs H) ⊓ (supportSubspace S ⊓ fixedGraphs H) = ⊥ := by
    rw [eq_bot_iff]
    intro G ⟨⟨hGV, _⟩, ⟨hGS, _⟩⟩
    by_contra hnz
    have ht : HasTriangle G := hopt.1 G hGV hnz
    apply htf
    refine hasTriangle_mono ?_ ht
    intro e he
    have hmem : e ∈ S := by
      by_contra hnot
      have h0 := hGS e hnot
      rw [h0] at he
      exact zero_ne_one he
    simp [hmem]
  have hle_sup : (V ⊓ fixedGraphs H) ⊔ (supportSubspace S ⊓ fixedGraphs H) ≤ fixedGraphs H :=
    sup_le inf_le_right inf_le_right
  have hle_rank :
      Module.finrank (ZMod 2)
        ((V ⊓ fixedGraphs H) ⊔ (supportSubspace S ⊓ fixedGraphs H) :
          Submodule (ZMod 2) (Graph n)) ≤
      Module.finrank (ZMod 2) (fixedGraphs H) :=
    Submodule.finrank_mono hle_sup
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (V ⊓ fixedGraphs H) (supportSubspace S ⊓ fixedGraphs H)
  rw [hinf, finrank_bot, add_zero] at hadd
  rw [hadd, finrank_supportSubspace_inf_fixedGraphs hS, finrank_fixedGraphs] at hle_rank
  omega

/-- **Bipartition Obstruction Corollary:** If `P` is a balanced bipartition with `H`-invariant
cross-edge set and `Q` is any (possibly unbalanced) bipartition with `H`-invariant cross-edge
set satisfying `orb_H(cross(P)) < orb_H(cross(Q))`, then no optimal linear triangle code on
`Fin n` is `H`-invariant. -/
theorem orbit_lemma_bipartition_obstruction
    {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {P Q : Fin n → Bool}
    (hbal : IsBalancedPart P)
    (hP : IsEdgeSetInvariant H (crossEdges P))
    (hQ : IsEdgeSetInvariant H (crossEdges Q))
    (hlt : orbitCount H (crossEdges P) < orbitCount H (crossEdges Q))
    (V : Submodule (ZMod 2) (Graph n))
    (hopt : IsOptimalLinearTriangleCode V) :
    ¬ IsGroupInvariant H V := by
  intro hV
  have htf : ¬ HasTriangle (fun e => if e ∈ crossEdges Q then 1 else 0) := by
    apply not_hasTriangle_of_isBipartite
    apply isBipartite_of_mem_crossSubspace (P := Q)
    intro e he
    simp [he]
  have hle := orbit_lemma_triangleFree_bound hopt hV hbal hP hQ htf
  omega

lemma isEdgeSetInvariant_crossEdges_of_part {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {P : Fin n → Bool} (hP : ∀ π ∈ H, ∀ v : Fin n, P (π v) = P v) :
    IsEdgeSetInvariant H (crossEdges P) := by
  intro π hπ e he
  rcases e with ⟨e, hnd⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
    have hmk : (⟨s(u, v), hnd⟩ : UEdge n) = mkEdge hne := rfl
    rw [hmk] at he ⊢
    rw [permUEdge_mkEdge]
    simp only [crossEdges, mem_filter, mem_univ, true_and, isCrossEdge_mkEdge] at he ⊢
    rw [hP π hπ u, hP π hπ v]
    exact he

/-! ## Section 4: All-`n` 3-Cycle No-Go (`∀ n ≥ 6`) -/

/-- The 3-cycle `(a b c)` sending `a ↦ b ↦ c ↦ a` and fixing all other vertices. -/
def threeCycle {n : ℕ} (a b c : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap a b * Equiv.swap b c

lemma threeCycle_apply_a {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) :
    threeCycle a b c a = b := by
  simp [threeCycle, Equiv.swap_apply_of_ne_of_ne hab hac]

lemma threeCycle_apply_b {n : ℕ} {a b c : Fin n} (hbc : b ≠ c) (hac : a ≠ c) :
    threeCycle a b c b = c := by
  simp [threeCycle, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

lemma threeCycle_apply_c {n : ℕ} {a b c : Fin n} :
    threeCycle a b c c = a := by
  simp [threeCycle]

lemma threeCycle_apply_other {n : ℕ} {a b c x : Fin n}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    threeCycle a b c x = x := by
  simp [threeCycle, Equiv.swap_apply_of_ne_of_ne hxb hxc,
    Equiv.swap_apply_of_ne_of_ne hxa hxb]

lemma threeCycle_pow_three {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (threeCycle a b c) ^ 3 = 1 := by
  ext x
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hxa : x = a
  · rw [hxa, threeCycle_apply_a hab hac, threeCycle_apply_b hbc hac, threeCycle_apply_c]
  · by_cases hxb : x = b
    · rw [hxb, threeCycle_apply_b hbc hac, threeCycle_apply_c, threeCycle_apply_a hab hac]
    · by_cases hxc : x = c
      · rw [hxc, threeCycle_apply_c, threeCycle_apply_a hab hac, threeCycle_apply_b hbc hac]
      · rw [threeCycle_apply_other hxa hxb hxc, threeCycle_apply_other hxa hxb hxc,
          threeCycle_apply_other hxa hxb hxc]

lemma mem_zpowers_threeCycle_cases {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ Subgroup.zpowers (threeCycle a b c)) :
    π = 1 ∨ π = threeCycle a b c ∨ π = (threeCycle a b c) ^ 2 := by
  rcases Subgroup.mem_zpowers_iff.mp hπ with ⟨k, rfl⟩
  have h3 : (threeCycle a b c) ^ (3 : ℤ) = 1 := by
    exact_mod_cast threeCycle_pow_three hab hbc hac
  have hmod : (threeCycle a b c) ^ k = (threeCycle a b c) ^ (k % 3) := by
    have hk : k = 3 * (k / 3) + k % 3 := by omega
    conv_lhs => rw [hk, zpow_add, zpow_mul, h3, one_zpow, one_mul]
  rw [hmod]
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h | h | h
  · left; rw [h]; rfl
  · right; left; rw [h]; simp
  · right; right; rw [h]; rfl

/-- Exact cross-edge orbit count for the 3-cycle `(a b c)` when `{a, b, c} ⊆ A`:
`orb_H(cross(P_A)) = (|A| - 2) * (n - |A|)`. -/
lemma orbitCount_crossEdges_threeCycle {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {A : Finset (Fin n)} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    orbitCount (Subgroup.zpowers (threeCycle a b c))
      (crossEdges (fun v : Fin n => decide (v ∈ A))) =
      (A.card - 2) * (n - A.card) := by
  let σ := threeCycle a b c
  let H := Subgroup.zpowers σ
  let P : Fin n → Bool := fun v => decide (v ∈ A)
  let A' : Finset (Fin n) := (A.erase b).erase c
  have hσ_mem_A : ∀ v : Fin n, σ v ∈ A ↔ v ∈ A := by
    intro v
    by_cases hva : v = a
    · rw [hva]; simp [σ, threeCycle_apply_a hab hac, ha, hb]
    · by_cases hvb : v = b
      · rw [hvb]; simp [σ, threeCycle_apply_b hbc hac, hb, hc]
      · by_cases hvc : v = c
        · rw [hvc]; simp [σ, threeCycle_apply_c, hc, ha]
        · simp [σ, threeCycle_apply_other hva hvb hvc]
  have hπ_mem_A : ∀ π ∈ H, ∀ v : Fin n, π v ∈ A ↔ v ∈ A := by
    intro π hπ v
    rcases mem_zpowers_threeCycle_cases hab hbc hac hπ with rfl | rfl | rfl
    · rfl
    · exact hσ_mem_A v
    · simp only [pow_two, Equiv.Perm.mul_apply]
      rw [hσ_mem_A, hσ_mem_A]
  have hπ_fix_compl : ∀ π ∈ H, ∀ v : Fin n, v ∉ A → π v = v := by
    intro π hπ v hv
    have hva : v ≠ a := fun h => hv (h ▸ ha)
    have hvb : v ≠ b := fun h => hv (h ▸ hb)
    have hvc : v ≠ c := fun h => hv (h ▸ hc)
    have hσv : σ v = v := threeCycle_apply_other hva hvb hvc
    rcases mem_zpowers_threeCycle_cases hab hbc hac hπ with rfl | rfl | rfl
    · rfl
    · exact hσv
    · simp only [pow_two, Equiv.Perm.mul_apply]
      rw [hσv, hσv]
  have hA'_card : A'.card = A.card - 2 := by
    have hc_in : c ∈ A.erase b := Finset.mem_erase.mpr ⟨hbc.symm, hc⟩
    rw [Finset.card_erase_of_mem hc_in, Finset.card_erase_of_mem hb]
    omega
  have hAc_card : Aᶜ.card = n - A.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have ha_in_A' : a ∈ A' :=
    Finset.mem_erase.mpr ⟨hac, Finset.mem_erase.mpr ⟨hab, ha⟩⟩
  have hne_pair : ∀ p ∈ A' ×ˢ Aᶜ, p.1 ≠ p.2 := by
    intro p hp heq
    rw [Finset.mem_product] at hp
    have hu : p.1 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp.1)
    have hv : p.2 ∉ A := Finset.mem_compl.mp hp.2
    exact hv (heq ▸ hu)
  have hbij : (A' ×ˢ Aᶜ).card = (orbitSet H (crossEdges P)).card := by
    refine Finset.card_bij
      (fun p hp => edgeOrbit H (mkEdge (hne_pair p hp))) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product] at hp
      have hu : p.1 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp.1)
      have hv : p.2 ∉ A := Finset.mem_compl.mp hp.2
      exact Finset.mem_image_of_mem _ (by simp [crossEdges, isCrossEdge_mkEdge, P, hu, hv])
    · intro p₁ hp₁ p₂ hp₂ heq
      have hmem : mkEdge (hne_pair p₂ hp₂) ∈ edgeOrbit H (mkEdge (hne_pair p₁ hp₁)) := by
        rw [heq]; exact mem_edgeOrbit_self H _
      rcases mem_edgeOrbit_iff.mp hmem with ⟨π, hπ, hπeq⟩
      rw [permUEdge_mkEdge] at hπeq
      have hsym : s(π p₁.1, π p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val hπeq
      rw [Finset.mem_product] at hp₁ hp₂
      have hu₁ : p₁.1 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₁.1)
      have hv₁ : p₁.2 ∉ A := Finset.mem_compl.mp hp₁.2
      have hv₂ : p₂.2 ∉ A := Finset.mem_compl.mp hp₂.2
      have hπu₁ : π p₁.1 ∈ A := (hπ_mem_A π hπ p₁.1).mpr hu₁
      have hπv₁ : π p₁.2 = p₁.2 := hπ_fix_compl π hπ p₁.2 hv₁
      have hpair : π p₁.1 = p₂.1 ∧ p₁.2 = p₂.2 := by
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, hπv₁ ▸ h2⟩
        · exact absurd (h1 ▸ hπu₁) hv₂
      have hu₁_ne_b : p₁.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp₁.1)).1
      have hu₁_ne_c : p₁.1 ≠ c := (Finset.mem_erase.mp hp₁.1).1
      have hu₂_ne_b : p₂.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp₂.1)).1
      have hu₂_ne_c : p₂.1 ≠ c := (Finset.mem_erase.mp hp₂.1).1
      have hu_eq : p₁.1 = p₂.1 := by
        by_cases h1a : p₁.1 = a
        · rcases mem_zpowers_threeCycle_cases hab hbc hac hπ with rfl | rfl | rfl
          · exact hpair.1
          · exfalso; apply hu₂_ne_b
            rw [← hpair.1, h1a]; exact threeCycle_apply_a hab hac
          · exfalso; apply hu₂_ne_c
            rw [← hpair.1, h1a]
            simp only [pow_two, Equiv.Perm.mul_apply]
            rw [threeCycle_apply_a hab hac, threeCycle_apply_b hbc hac]
        · have hσu : σ p₁.1 = p₁.1 := threeCycle_apply_other h1a hu₁_ne_b hu₁_ne_c
          have hπu : π p₁.1 = p₁.1 := by
            rcases mem_zpowers_threeCycle_cases hab hbc hac hπ with rfl | rfl | rfl
            · rfl
            · exact hσu
            · simp only [pow_two, Equiv.Perm.mul_apply]; rw [hσu, hσu]
          rw [← hpair.1, hπu]
      exact Prod.ext hu_eq hpair.2
    · intro O hO
      rcases Finset.mem_image.mp hO with ⟨⟨e, hnd⟩, heC, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
        have hmk : (⟨s(u, v), hnd⟩ : UEdge n) = mkEdge hne := rfl
        rw [hmk] at heC ⊢
        simp only [crossEdges, mem_filter, mem_univ, true_and, isCrossEdge_mkEdge,
          bne_iff_ne] at heC
        have hcases : (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [P, hu, hv] at heC ⊢
        have hex : ∀ x y : Fin n, x ∈ A → y ∉ A → ∀ hxy : x ≠ y,
            ∃ p : Fin n × Fin n, ∃ hp : p ∈ A' ×ˢ Aᶜ,
              edgeOrbit H (mkEdge (hne_pair p hp)) = edgeOrbit H (mkEdge hxy) := by
          intro x y hxA hyA hxy
          have hyc : y ∈ Aᶜ := Finset.mem_compl.mpr hyA
          have hσy : σ y = y := hπ_fix_compl σ (Subgroup.mem_zpowers σ) y hyA
          by_cases hxb : x = b
          · refine ⟨(a, y), Finset.mem_product.mpr ⟨ha_in_A', hyc⟩, ?_⟩
            apply edgeOrbit_eq_of_mem
            refine mem_edgeOrbit_iff.mpr ⟨σ⁻¹, H.inv_mem (Subgroup.mem_zpowers σ), ?_⟩
            rw [permUEdge_mkEdge]
            apply Subtype.ext
            change s(σ⁻¹ x, σ⁻¹ y) = s(a, y)
            have h1 : σ⁻¹ x = a := by
              apply σ.injective
              simp [hxb, σ, threeCycle_apply_a hab hac]
            have h2 : σ⁻¹ y = y := by
              apply σ.injective
              simp [hσy]
            rw [h1, h2]
          · by_cases hxc : x = c
            · refine ⟨(a, y), Finset.mem_product.mpr ⟨ha_in_A', hyc⟩, ?_⟩
              apply edgeOrbit_eq_of_mem
              refine mem_edgeOrbit_iff.mpr ⟨σ, Subgroup.mem_zpowers σ, ?_⟩
              rw [permUEdge_mkEdge]
              apply Subtype.ext
              change s(σ x, σ y) = s(a, y)
              rw [hxc, threeCycle_apply_c, hσy]
            · have hxA' : x ∈ A' :=
                Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, hxA⟩⟩
              exact ⟨(x, y), Finset.mem_product.mpr ⟨hxA', hyc⟩, rfl⟩
        rcases hcases with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact hex u v hu hv hne
        · obtain ⟨p, hp, hpeq⟩ := hex v u hv hu hne.symm
          exact ⟨p, hp, by rw [hpeq, mkEdge_symm hne]⟩
  rw [orbitCount, ← hbij, Finset.card_product, hA'_card, hAc_card]

/-- **All-`n` 3-Cycle No-Go (unconditional for every `n ≥ 6`):**
No optimal linear triangle code on `Fin n` (`n ≥ 6`) is invariant under any 3-cycle
`(a b c)` (`a, b, c` pairwise distinct). -/
theorem no_threeCycle_invariant_optimal_code
    {n : ℕ} (hn : 6 ≤ n) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (V : Submodule (ZMod 2) (Graph n))
    (hopt : IsOptimalLinearTriangleCode V) :
    ¬ IsPermInvariant (threeCycle a b c) V := by
  intro hinv
  let σ := threeCycle a b c
  let H := Subgroup.zpowers σ
  have hV : IsGroupInvariant H V := isPermInvariant_iff_zpowers.mp hinv
  let T : Finset (Fin n) := {a, b, c}
  have hTcard : T.card = 3 := by
    have h1 : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair hbc]
  have hle1 : T.card ≤ n / 2 := by omega
  have hle2 : n / 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨A, hTA, hAcard⟩ := Finset.exists_superset_card_eq hle1 hle2
  have hle3 : A.card ≤ n / 2 + 1 := by omega
  have hle4 : n / 2 + 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨A', hAA', hA'card⟩ := Finset.exists_superset_card_eq hle3 hle4
  let P : Fin n → Bool := fun v => decide (v ∈ A)
  let Q : Fin n → Bool := fun v => decide (v ∈ A')
  have hbal : IsBalancedPart P := by
    left
    have hfilt : Finset.univ.filter (fun v : Fin n => P v = true) = A := by
      ext v; simp [P]
    rw [hfilt, hAcard]
  have haA : a ∈ A := hTA (by simp [T])
  have hbA : b ∈ A := hTA (by simp [T])
  have hcA : c ∈ A := hTA (by simp [T])
  have haA' : a ∈ A' := hAA' haA
  have hbA' : b ∈ A' := hAA' hbA
  have hcA' : c ∈ A' := hAA' hcA
  have hpart_inv : ∀ {S : Finset (Fin n)}, a ∈ S → b ∈ S → c ∈ S →
      IsEdgeSetInvariant H (crossEdges (fun v : Fin n => decide (v ∈ S))) := by
    intro S haS hbS hcS
    apply isEdgeSetInvariant_crossEdges_of_part
    have hσS : ∀ v : Fin n, σ v ∈ S ↔ v ∈ S := by
      intro v
      by_cases hva : v = a
      · rw [hva]; simp [σ, threeCycle_apply_a hab hac, haS, hbS]
      · by_cases hvb : v = b
        · rw [hvb]; simp [σ, threeCycle_apply_b hbc hac, hbS, hcS]
        · by_cases hvc : v = c
          · rw [hvc]; simp [σ, threeCycle_apply_c, hcS, haS]
          · simp [σ, threeCycle_apply_other hva hvb hvc]
    intro π hπ v
    rcases mem_zpowers_threeCycle_cases hab hbc hac hπ with rfl | rfl | rfl
    · rfl
    · exact decide_eq_decide.mpr (hσS v)
    · simp only [pow_two, Equiv.Perm.mul_apply]
      exact decide_eq_decide.mpr ((hσS (σ v)).trans (hσS v))
  have hP := hpart_inv haA hbA hcA
  have hQ := hpart_inv haA' hbA' hcA'
  have hcP := orbitCount_crossEdges_threeCycle hab hbc hac haA hbA hcA
  have hcQ := orbitCount_crossEdges_threeCycle hab hbc hac haA' hbA' hcA'
  have hlt : orbitCount H (crossEdges P) < orbitCount H (crossEdges Q) := by
    rw [hcP, hcQ, hAcard, hA'card]
    set r := n / 2
    have hr3 : 3 ≤ r := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr3
    have hrem : n = 2 * r ∨ n = 2 * r + 1 := by omega
    rcases hrem with hn_eq | hn_eq
    · have h1 : n - r = k + 3 := by omega
      have h2 : n - (r + 1) = k + 2 := by omega
      have h3 : r - 2 = k + 1 := by omega
      have h4 : r + 1 - 2 = k + 2 := by omega
      rw [h1, h2, h3, h4]
      nlinarith
    · have h1 : n - r = k + 4 := by omega
      have h2 : n - (r + 1) = k + 3 := by omega
      have h3 : r - 2 = k + 1 := by omega
      have h4 : r + 1 - 2 = k + 2 := by omega
      rw [h1, h2, h3, h4]
      nlinarith
  exact orbit_lemma_bipartition_obstruction hbal hP hQ hlt V hopt hV

/-! ## Section 5: All-Odd-`n` (`n ≥ 7`) and `n = 7` Double-Transposition No-Go -/

/-- The double transposition `(a b)(c d)`. -/
def doubleTransposition {n : ℕ} (a b c d : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap a b * Equiv.swap c d

lemma doubleTransposition_apply_a {n : ℕ} {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) :
    doubleTransposition a b c d a = b := by
  simp [doubleTransposition, Equiv.swap_apply_of_ne_of_ne hac had]

lemma doubleTransposition_apply_b {n : ℕ} {a b c d : Fin n}
    (hbc : b ≠ c) (hbd : b ≠ d) :
    doubleTransposition a b c d b = a := by
  simp [doubleTransposition, Equiv.swap_apply_of_ne_of_ne hbc hbd]

lemma doubleTransposition_apply_c {n : ℕ} {a b c d : Fin n}
    (had : a ≠ d) (hbd : b ≠ d) :
    doubleTransposition a b c d c = d := by
  simp [doubleTransposition, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]

lemma doubleTransposition_apply_d {n : ℕ} {a b c d : Fin n}
    (hac : a ≠ c) (hbc : b ≠ c) :
    doubleTransposition a b c d d = c := by
  simp [doubleTransposition, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

lemma doubleTransposition_apply_other {n : ℕ} {a b c d x : Fin n}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) :
    doubleTransposition a b c d x = x := by
  simp [doubleTransposition, Equiv.swap_apply_of_ne_of_ne hxc hxd,
    Equiv.swap_apply_of_ne_of_ne hxa hxb]

lemma doubleTransposition_sq {n : ℕ} {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (doubleTransposition a b c d) ^ 2 = 1 := by
  ext x
  simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hxa : x = a
  · rw [hxa, doubleTransposition_apply_a hac had, doubleTransposition_apply_b hbc hbd]
  · by_cases hxb : x = b
    · rw [hxb, doubleTransposition_apply_b hbc hbd, doubleTransposition_apply_a hac had]
    · by_cases hxc : x = c
      · rw [hxc, doubleTransposition_apply_c had hbd, doubleTransposition_apply_d hac hbc]
      · by_cases hxd : x = d
        · rw [hxd, doubleTransposition_apply_d hac hbc, doubleTransposition_apply_c had hbd]
        · rw [doubleTransposition_apply_other hxa hxb hxc hxd,
            doubleTransposition_apply_other hxa hxb hxc hxd]

lemma mem_zpowers_doubleTransposition_cases {n : ℕ} {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ Subgroup.zpowers (doubleTransposition a b c d)) :
    π = 1 ∨ π = doubleTransposition a b c d := by
  rcases Subgroup.mem_zpowers_iff.mp hπ with ⟨k, rfl⟩
  have h2 : (doubleTransposition a b c d) ^ (2 : ℤ) = 1 := by
    exact_mod_cast doubleTransposition_sq hac had hbc hbd
  have hmod : (doubleTransposition a b c d) ^ k = (doubleTransposition a b c d) ^ (k % 2) := by
    have hk : k = 2 * (k / 2) + k % 2 := by omega
    conv_lhs => rw [hk, zpow_add, zpow_mul, h2, one_zpow, one_mul]
  rw [hmod]
  have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hcases with h | h
  · left; rw [h]; rfl
  · right; rw [h]; simp

/-- Exact cross-edge orbit count for `(a b)(c d)` when `{a, b, c, d} ⊆ A`:
`orb_H(cross(P_A)) = (|A| - 2) * (n - |A|)`. -/
lemma orbitCount_crossEdges_doubleTrans_same {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {A : Finset (Fin n)} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    orbitCount (Subgroup.zpowers (doubleTransposition a b c d))
      (crossEdges (fun v : Fin n => decide (v ∈ A))) =
      (A.card - 2) * (n - A.card) := by
  let τ := doubleTransposition a b c d
  let H := Subgroup.zpowers τ
  let P : Fin n → Bool := fun v => decide (v ∈ A)
  let A' : Finset (Fin n) := (A.erase b).erase d
  have hτ_mem_A : ∀ v : Fin n, τ v ∈ A ↔ v ∈ A := by
    intro v
    by_cases hva : v = a
    · rw [hva]; simp [τ, doubleTransposition_apply_a hac had, ha, hb]
    · by_cases hvb : v = b
      · rw [hvb]; simp [τ, doubleTransposition_apply_b hbc hbd, hb, ha]
      · by_cases hvc : v = c
        · rw [hvc]; simp [τ, doubleTransposition_apply_c had hbd, hc, hd]
        · by_cases hvd : v = d
          · rw [hvd]; simp [τ, doubleTransposition_apply_d hac hbc, hd, hc]
          · simp [τ, doubleTransposition_apply_other hva hvb hvc hvd]
  have hπ_mem_A : ∀ π ∈ H, ∀ v : Fin n, π v ∈ A ↔ v ∈ A := by
    intro π hπ v
    rcases mem_zpowers_doubleTransposition_cases hac had hbc hbd hπ with rfl | rfl
    · rfl
    · exact hτ_mem_A v
  have hπ_fix_compl : ∀ π ∈ H, ∀ v : Fin n, v ∉ A → π v = v := by
    intro π hπ v hv
    have hva : v ≠ a := fun h => hv (h ▸ ha)
    have hvb : v ≠ b := fun h => hv (h ▸ hb)
    have hvc : v ≠ c := fun h => hv (h ▸ hc)
    have hvd : v ≠ d := fun h => hv (h ▸ hd)
    rcases mem_zpowers_doubleTransposition_cases hac had hbc hbd hπ with rfl | rfl
    · rfl
    · exact doubleTransposition_apply_other hva hvb hvc hvd
  have hA'_card : A'.card = A.card - 2 := by
    have hd_in : d ∈ A.erase b := Finset.mem_erase.mpr ⟨hbd.symm, hd⟩
    rw [Finset.card_erase_of_mem hd_in, Finset.card_erase_of_mem hb]
    omega
  have hAc_card : Aᶜ.card = n - A.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have ha_in_A' : a ∈ A' := Finset.mem_erase.mpr ⟨had, Finset.mem_erase.mpr ⟨hab, ha⟩⟩
  have hc_in_A' : c ∈ A' := Finset.mem_erase.mpr ⟨hcd, Finset.mem_erase.mpr ⟨hbc.symm, hc⟩⟩
  have hne_pair : ∀ p ∈ A' ×ˢ Aᶜ, p.1 ≠ p.2 := by
    intro p hp heq
    rw [Finset.mem_product] at hp
    have hu : p.1 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp.1)
    have hv : p.2 ∉ A := Finset.mem_compl.mp hp.2
    exact hv (heq ▸ hu)
  have hbij : (A' ×ˢ Aᶜ).card = (orbitSet H (crossEdges P)).card := by
    refine Finset.card_bij
      (fun p hp => edgeOrbit H (mkEdge (hne_pair p hp))) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product] at hp
      have hu : p.1 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp.1)
      have hv : p.2 ∉ A := Finset.mem_compl.mp hp.2
      exact Finset.mem_image_of_mem _ (by simp [crossEdges, isCrossEdge_mkEdge, P, hu, hv])
    · intro p₁ hp₁ p₂ hp₂ heq
      have hmem : mkEdge (hne_pair p₂ hp₂) ∈ edgeOrbit H (mkEdge (hne_pair p₁ hp₁)) := by
        rw [heq]; exact mem_edgeOrbit_self H _
      rcases mem_edgeOrbit_iff.mp hmem with ⟨π, hπ, hπeq⟩
      rw [permUEdge_mkEdge] at hπeq
      have hsym : s(π p₁.1, π p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val hπeq
      rw [Finset.mem_product] at hp₁ hp₂
      have hu₁ : p₁.1 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₁.1)
      have hv₁ : p₁.2 ∉ A := Finset.mem_compl.mp hp₁.2
      have hv₂ : p₂.2 ∉ A := Finset.mem_compl.mp hp₂.2
      have hπu₁ : π p₁.1 ∈ A := (hπ_mem_A π hπ p₁.1).mpr hu₁
      have hπv₁ : π p₁.2 = p₁.2 := hπ_fix_compl π hπ p₁.2 hv₁
      have hpair : π p₁.1 = p₂.1 ∧ p₁.2 = p₂.2 := by
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, hπv₁ ▸ h2⟩
        · exact absurd (h1 ▸ hπu₁) hv₂
      have hu₁_ne_b : p₁.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp₁.1)).1
      have hu₁_ne_d : p₁.1 ≠ d := (Finset.mem_erase.mp hp₁.1).1
      have hu₂_ne_b : p₂.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp₂.1)).1
      have hu₂_ne_d : p₂.1 ≠ d := (Finset.mem_erase.mp hp₂.1).1
      have hu_eq : p₁.1 = p₂.1 := by
        rcases mem_zpowers_doubleTransposition_cases hac had hbc hbd hπ with rfl | rfl
        · exact hpair.1
        · by_cases h1a : p₁.1 = a
          · exfalso; apply hu₂_ne_b
            rw [← hpair.1, h1a]; exact doubleTransposition_apply_a hac had
          · by_cases h1c : p₁.1 = c
            · exfalso; apply hu₂_ne_d
              rw [← hpair.1, h1c]; exact doubleTransposition_apply_c had hbd
            · rw [← hpair.1]
              exact (doubleTransposition_apply_other h1a hu₁_ne_b h1c hu₁_ne_d).symm
      exact Prod.ext hu_eq hpair.2
    · intro O hO
      rcases Finset.mem_image.mp hO with ⟨⟨e, hnd⟩, heC, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
        have hmk : (⟨s(u, v), hnd⟩ : UEdge n) = mkEdge hne := rfl
        rw [hmk] at heC ⊢
        simp only [crossEdges, mem_filter, mem_univ, true_and, isCrossEdge_mkEdge,
          bne_iff_ne] at heC
        have hcases : (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [P, hu, hv] at heC ⊢
        have hex : ∀ x y : Fin n, x ∈ A → y ∉ A → ∀ hxy : x ≠ y,
            ∃ p : Fin n × Fin n, ∃ hp : p ∈ A' ×ˢ Aᶜ,
              edgeOrbit H (mkEdge (hne_pair p hp)) = edgeOrbit H (mkEdge hxy) := by
          intro x y hxA hyA hxy
          have hyc : y ∈ Aᶜ := Finset.mem_compl.mpr hyA
          have hτy : τ y = y := hπ_fix_compl τ (Subgroup.mem_zpowers τ) y hyA
          by_cases hxb : x = b
          · refine ⟨(a, y), Finset.mem_product.mpr ⟨ha_in_A', hyc⟩, ?_⟩
            apply edgeOrbit_eq_of_mem
            refine mem_edgeOrbit_iff.mpr ⟨τ, Subgroup.mem_zpowers τ, ?_⟩
            rw [permUEdge_mkEdge]
            apply Subtype.ext
            change s(τ x, τ y) = s(a, y)
            rw [hxb, doubleTransposition_apply_b hbc hbd, hτy]
          · by_cases hxd : x = d
            · refine ⟨(c, y), Finset.mem_product.mpr ⟨hc_in_A', hyc⟩, ?_⟩
              apply edgeOrbit_eq_of_mem
              refine mem_edgeOrbit_iff.mpr ⟨τ, Subgroup.mem_zpowers τ, ?_⟩
              rw [permUEdge_mkEdge]
              apply Subtype.ext
              change s(τ x, τ y) = s(c, y)
              rw [hxd, doubleTransposition_apply_d hac hbc, hτy]
            · have hxA' : x ∈ A' :=
                Finset.mem_erase.mpr ⟨hxd, Finset.mem_erase.mpr ⟨hxb, hxA⟩⟩
              exact ⟨(x, y), Finset.mem_product.mpr ⟨hxA', hyc⟩, rfl⟩
        rcases hcases with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact hex u v hu hv hne
        · obtain ⟨p, hp, hpeq⟩ := hex v u hv hu hne.symm
          exact ⟨p, hp, by rw [hpeq, mkEdge_symm hne]⟩
  rw [orbitCount, ← hbij, Finset.card_product, hA'_card, hAc_card]

/-- Exact cross-edge orbit count for `(a b)(c d)` when `{a, b} ⊆ A` and `{c, d} ⊆ Aᶜ`:
`orb_H(cross(P_A)) = (n - |A|) + (|A| - 2) * (n - |A| - 1)`. -/
lemma orbitCount_crossEdges_doubleTrans_split {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {A : Finset (Fin n)} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (hd : d ∉ A) :
    orbitCount (Subgroup.zpowers (doubleTransposition a b c d))
      (crossEdges (fun v : Fin n => decide (v ∈ A))) =
      (n - A.card) + (A.card - 2) * (n - A.card - 1) := by
  let τ := doubleTransposition a b c d
  let H := Subgroup.zpowers τ
  let P : Fin n → Bool := fun v => decide (v ∈ A)
  let A_rest : Finset (Fin n) := (A.erase a).erase b
  let B_rest : Finset (Fin n) := Aᶜ.erase d
  let R : Finset (Fin n × Fin n) := ({a} ×ˢ Aᶜ) ∪ (A_rest ×ˢ B_rest)
  have hτ_mem_A : ∀ v : Fin n, τ v ∈ A ↔ v ∈ A := by
    intro v
    by_cases hva : v = a
    · rw [hva]; simp [τ, doubleTransposition_apply_a hac had, ha, hb]
    · by_cases hvb : v = b
      · rw [hvb]; simp [τ, doubleTransposition_apply_b hbc hbd, hb, ha]
      · by_cases hvc : v = c
        · rw [hvc]; simp [τ, doubleTransposition_apply_c had hbd, hc, hd]
        · by_cases hvd : v = d
          · rw [hvd]; simp [τ, doubleTransposition_apply_d hac hbc, hd, hc]
          · simp [τ, doubleTransposition_apply_other hva hvb hvc hvd]
  have hπ_mem_A : ∀ π ∈ H, ∀ v : Fin n, π v ∈ A ↔ v ∈ A := by
    intro π hπ v
    rcases mem_zpowers_doubleTransposition_cases hac had hbc hbd hπ with rfl | rfl
    · rfl
    · exact hτ_mem_A v
  have hR_disj : Disjoint ({a} ×ˢ Aᶜ) (A_rest ×ˢ B_rest) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product, Finset.mem_singleton] at hp1
    rw [Finset.mem_product] at hp2
    have hna : p.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp2.1)).1
    exact hna hp1.1
  have hR_card : R.card = (n - A.card) + (A.card - 2) * (n - A.card - 1) := by
    rw [Finset.card_union_of_disjoint hR_disj, Finset.card_product, Finset.card_product,
      Finset.card_singleton, one_mul, Finset.card_compl, Fintype.card_fin]
    have hb_in : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hd_in : d ∈ Aᶜ := Finset.mem_compl.mpr hd
    have hA_rest : A_rest.card = A.card - 2 := by
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha]; omega
    have hB_rest : B_rest.card = n - A.card - 1 := by
      rw [Finset.card_erase_of_mem hd_in, Finset.card_compl, Fintype.card_fin]
    rw [hA_rest, hB_rest]
  have hR_mem_A : ∀ p ∈ R, p.1 ∈ A ∧ p.2 ∉ A := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rw [Finset.mem_product, Finset.mem_singleton] at hp1
      exact ⟨hp1.1 ▸ ha, Finset.mem_compl.mp hp1.2⟩
    · rw [Finset.mem_product] at hp2
      exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp2.1),
        Finset.mem_compl.mp (Finset.mem_of_mem_erase hp2.2)⟩
  have hne_pair : ∀ p ∈ R, p.1 ≠ p.2 := fun p hp heq =>
    (hR_mem_A p hp).2 (heq ▸ (hR_mem_A p hp).1)
  have hbij : R.card = (orbitSet H (crossEdges P)).card := by
    refine Finset.card_bij
      (fun p hp => edgeOrbit H (mkEdge (hne_pair p hp))) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu, hv⟩ := hR_mem_A p hp
      exact Finset.mem_image_of_mem _ (by simp [crossEdges, isCrossEdge_mkEdge, P, hu, hv])
    · intro p₁ hp₁ p₂ hp₂ heq
      have hmem : mkEdge (hne_pair p₂ hp₂) ∈ edgeOrbit H (mkEdge (hne_pair p₁ hp₁)) := by
        rw [heq]; exact mem_edgeOrbit_self H _
      rcases mem_edgeOrbit_iff.mp hmem with ⟨π, hπ, hπeq⟩
      rw [permUEdge_mkEdge] at hπeq
      have hsym : s(π p₁.1, π p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val hπeq
      obtain ⟨hu₁, hv₁⟩ := hR_mem_A p₁ hp₁
      obtain ⟨_, hv₂⟩ := hR_mem_A p₂ hp₂
      have hπu₁ : π p₁.1 ∈ A := (hπ_mem_A π hπ p₁.1).mpr hu₁
      have hpair : π p₁.1 = p₂.1 ∧ π p₁.2 = p₂.2 := by
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd (h1 ▸ hπu₁) hv₂
      rcases mem_zpowers_doubleTransposition_cases hac had hbc hbd hπ with rfl | rfl
      · exact Prod.ext hpair.1 hpair.2
      · rcases Finset.mem_union.mp hp₁ with h1 | h1
        · rw [Finset.mem_product, Finset.mem_singleton] at h1
          have hτu : τ p₁.1 = b := by rw [h1.1]; exact doubleTransposition_apply_a hac had
          have hp2_b : p₂.1 = b := hpair.1.symm.trans hτu
          exfalso
          rcases Finset.mem_union.mp hp₂ with h2 | h2
          · rw [Finset.mem_product, Finset.mem_singleton] at h2
            exact hab (h2.1.symm.trans hp2_b)
          · rw [Finset.mem_product] at h2
            exact (Finset.mem_erase.mp h2.1).1 hp2_b
        · rw [Finset.mem_product] at h1
          have hu₁_ne_b : p₁.1 ≠ b := (Finset.mem_erase.mp h1.1).1
          have hu₁_ne_a : p₁.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h1.1)).1
          have hu₁_ne_c : p₁.1 ≠ c := fun h => hc (h ▸ hu₁)
          have hu₁_ne_d : p₁.1 ≠ d := fun h => hd (h ▸ hu₁)
          have hτu : τ p₁.1 = p₁.1 :=
            doubleTransposition_apply_other hu₁_ne_a hu₁_ne_b hu₁_ne_c hu₁_ne_d
          have hu_eq : p₁.1 = p₂.1 := hτu.symm.trans hpair.1
          have hp2_rest : p₂ ∈ A_rest ×ˢ B_rest := by
            rcases Finset.mem_union.mp hp₂ with h2 | h2
            · rw [Finset.mem_product, Finset.mem_singleton] at h2
              exact absurd (hu_eq.trans h2.1) hu₁_ne_a
            · exact h2
          rw [Finset.mem_product] at hp2_rest
          have hv₁_ne_d : p₁.2 ≠ d := (Finset.mem_erase.mp h1.2).1
          have hv₂_ne_d : p₂.2 ≠ d := (Finset.mem_erase.mp hp2_rest.2).1
          have hv₁_ne_a : p₁.2 ≠ a := fun h => hv₁ (h ▸ ha)
          have hv₁_ne_b : p₁.2 ≠ b := fun h => hv₁ (h ▸ hb)
          have hv_eq : p₁.2 = p₂.2 := by
            by_cases hv₁c : p₁.2 = c
            · exfalso; apply hv₂_ne_d
              rw [← hpair.2, hv₁c]; exact doubleTransposition_apply_c had hbd
            · rw [← hpair.2]
              exact (doubleTransposition_apply_other hv₁_ne_a hv₁_ne_b hv₁c hv₁_ne_d).symm
          exact Prod.ext hu_eq hv_eq
    · intro O hO
      rcases Finset.mem_image.mp hO with ⟨⟨e, hnd⟩, heC, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
        have hmk : (⟨s(u, v), hnd⟩ : UEdge n) = mkEdge hne := rfl
        rw [hmk] at heC ⊢
        simp only [crossEdges, mem_filter, mem_univ, true_and, isCrossEdge_mkEdge,
          bne_iff_ne] at heC
        have hcases : (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [P, hu, hv] at heC ⊢
        have hex : ∀ x y : Fin n, x ∈ A → y ∉ A → ∀ hxy : x ≠ y,
            ∃ p : Fin n × Fin n, ∃ hp : p ∈ R,
              edgeOrbit H (mkEdge (hne_pair p hp)) = edgeOrbit H (mkEdge hxy) := by
          intro x y hxA hyA hxy
          by_cases hxa : x = a
          · have hp : (a, y) ∈ R := Finset.mem_union_left _
              (Finset.mem_product.mpr ⟨Finset.mem_singleton_self a, Finset.mem_compl.mpr hyA⟩)
            refine ⟨(a, y), hp, ?_⟩
            congr 1
            apply Subtype.ext
            change s(a, y) = s(x, y)
            rw [hxa]
          · by_cases hxb : x = b
            · have hτy : τ y ∉ A := mt (hτ_mem_A y).mp hyA
              have hp : (a, τ y) ∈ R := Finset.mem_union_left _
                (Finset.mem_product.mpr ⟨Finset.mem_singleton_self a, Finset.mem_compl.mpr hτy⟩)
              refine ⟨(a, τ y), hp, ?_⟩
              apply edgeOrbit_eq_of_mem
              refine mem_edgeOrbit_iff.mpr ⟨τ, Subgroup.mem_zpowers τ, ?_⟩
              rw [permUEdge_mkEdge]
              apply Subtype.ext
              change s(τ x, τ y) = s(a, τ y)
              rw [hxb, doubleTransposition_apply_b hbc hbd]
            · have hx_rest : x ∈ A_rest :=
                Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxA⟩⟩
              have hxc : x ≠ c := fun h => hc (h ▸ hxA)
              have hxd : x ≠ d := fun h => hd (h ▸ hxA)
              have hτx : τ x = x := doubleTransposition_apply_other hxa hxb hxc hxd
              by_cases hyd : y = d
              · have hc_B : c ∈ B_rest :=
                  Finset.mem_erase.mpr ⟨hcd, Finset.mem_compl.mpr hc⟩
                have hp : (x, c) ∈ R := Finset.mem_union_right _
                  (Finset.mem_product.mpr ⟨hx_rest, hc_B⟩)
                refine ⟨(x, c), hp, ?_⟩
                apply edgeOrbit_eq_of_mem
                refine mem_edgeOrbit_iff.mpr ⟨τ, Subgroup.mem_zpowers τ, ?_⟩
                rw [permUEdge_mkEdge]
                apply Subtype.ext
                change s(τ x, τ y) = s(x, c)
                rw [hyd, hτx, doubleTransposition_apply_d hac hbc]
              · have hy_B : y ∈ B_rest :=
                  Finset.mem_erase.mpr ⟨hyd, Finset.mem_compl.mpr hyA⟩
                have hp : (x, y) ∈ R := Finset.mem_union_right _
                  (Finset.mem_product.mpr ⟨hx_rest, hy_B⟩)
                exact ⟨(x, y), hp, rfl⟩
        rcases hcases with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact hex u v hu hv hne
        · obtain ⟨p, hp, hpeq⟩ := hex v u hv hu hne.symm
          exact ⟨p, hp, by rw [hpeq, mkEdge_symm hne]⟩
  rw [orbitCount, ← hbij, hR_card]

/-- **All-Odd-`n` Double-Transposition No-Go (unconditional for every odd `n ≥ 7`):**
No optimal linear triangle code on `Fin n` (odd `n ≥ 7`) is invariant under any double
transposition `(a b)(c d)` (`a, b, c, d` pairwise distinct). -/
theorem no_doubleTransposition_odd
    {n : ℕ} (hn : 7 ≤ n) (hodd : n % 2 = 1) {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (V : Submodule (ZMod 2) (Graph n))
    (hopt : IsOptimalLinearTriangleCode V) :
    ¬ IsPermInvariant (doubleTransposition a b c d) V := by
  intro hinv
  let τ := doubleTransposition a b c d
  let H := Subgroup.zpowers τ
  have hV : IsGroupInvariant H V := isPermInvariant_iff_zpowers.mp hinv
  set r := n / 2
  have hr3 : 3 ≤ r := by omega
  have hn_eq : n = 2 * r + 1 := by omega
  -- Bipartition P: `{a, b, c, d} ⊆ A_P` with `|A_P| = r + 1` (balanced since `n - (r + 1) = r`).
  let T4 : Finset (Fin n) := {a, b, c, d}
  have hT4_card : T4.card = 4 := by
    have h1 : a ∉ ({b, c, d} : Finset (Fin n)) := by simp [hab, hac, had]
    have h2 : b ∉ ({c, d} : Finset (Fin n)) := by simp [hbc, hbd]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hcd]
  have hle_P1 : T4.card ≤ r + 1 := by omega
  have hle_P2 : r + 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨AP, hT4_AP, hAP_card⟩ := Finset.exists_superset_card_eq hle_P1 hle_P2
  -- Bipartition Q: `{a, b} ⊆ A_Q ⊆ univ \ {c, d}` with `|A_Q| = r` (also balanced).
  let U : Finset (Fin n) := Finset.univ \ ({c, d} : Finset (Fin n))
  let T2 : Finset (Fin n) := {a, b}
  have hT2_U : T2 ⊆ U := by
    intro x hx
    simp only [T2, U, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | rfl
    · simp [hac, had]
    · simp [hbc, hbd]
  have hT2_card : T2.card = 2 := Finset.card_pair hab
  have hU_card : U.card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hcd]
  have hrem_card : r - 2 ≤ (U \ T2).card := by
    rw [Finset.card_sdiff_of_subset hT2_U, hU_card, hT2_card]
    omega
  obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hrem_card
  let AQ : Finset (Fin n) := T2 ∪ W
  have hT2_W_disj : Disjoint T2 W := by
    rw [Finset.disjoint_left]
    intro x hxT hxW
    exact (Finset.mem_sdiff.mp (hW_sub hxW)).2 hxT
  have hT2_AQ : T2 ⊆ AQ := Finset.subset_union_left
  have hAQ_U : AQ ⊆ U := Finset.union_subset hT2_U (hW_sub.trans Finset.sdiff_subset)
  have hAQ_card : AQ.card = r := by
    rw [Finset.card_union_of_disjoint hT2_W_disj, hT2_card, hW_card]
    omega
  let P : Fin n → Bool := fun v => decide (v ∈ AP)
  let Q : Fin n → Bool := fun v => decide (v ∈ AQ)
  have hbal : IsBalancedPart P := by
    right
    have hfilt : Finset.univ.filter (fun v : Fin n => P v = false) = APᶜ := by
      ext v; simp [P]
    rw [hfilt, Finset.card_compl, Fintype.card_fin, hAP_card]
    omega
  have haAP : a ∈ AP := hT4_AP (by simp [T4])
  have hbAP : b ∈ AP := hT4_AP (by simp [T4])
  have hcAP : c ∈ AP := hT4_AP (by simp [T4])
  have hdAP : d ∈ AP := hT4_AP (by simp [T4])
  have haAQ : a ∈ AQ := hT2_AQ (by simp [T2])
  have hbAQ : b ∈ AQ := hT2_AQ (by simp [T2])
  have hcAQ : c ∉ AQ := fun h => by
    have := hAQ_U h
    simp [U] at this
  have hdAQ : d ∉ AQ := fun h => by
    have := hAQ_U h
    simp [U] at this
  have hP : IsEdgeSetInvariant H (crossEdges P) := by
    apply isEdgeSetInvariant_crossEdges_of_part
    intro π hπ v
    rcases mem_zpowers_doubleTransposition_cases hac had hbc hbd hπ with rfl | rfl
    · rfl
    · apply decide_eq_decide.mpr
      by_cases hva : v = a
      · rw [hva]; simp [doubleTransposition_apply_a hac had, haAP, hbAP]
      · by_cases hvb : v = b
        · rw [hvb]; simp [doubleTransposition_apply_b hbc hbd, hbAP, haAP]
        · by_cases hvc : v = c
          · rw [hvc]; simp [doubleTransposition_apply_c had hbd, hcAP, hdAP]
          · by_cases hvd : v = d
            · rw [hvd]; simp [doubleTransposition_apply_d hac hbc, hdAP, hcAP]
            · simp [doubleTransposition_apply_other hva hvb hvc hvd]
  have hQ : IsEdgeSetInvariant H (crossEdges Q) := by
    apply isEdgeSetInvariant_crossEdges_of_part
    intro π hπ v
    rcases mem_zpowers_doubleTransposition_cases hac had hbc hbd hπ with rfl | rfl
    · rfl
    · apply decide_eq_decide.mpr
      by_cases hva : v = a
      · rw [hva]; simp [doubleTransposition_apply_a hac had, haAQ, hbAQ]
      · by_cases hvb : v = b
        · rw [hvb]; simp [doubleTransposition_apply_b hbc hbd, hbAQ, haAQ]
        · by_cases hvc : v = c
          · rw [hvc]; simp [doubleTransposition_apply_c had hbd, hcAQ, hdAQ]
          · by_cases hvd : v = d
            · rw [hvd]; simp [doubleTransposition_apply_d hac hbc, hdAQ, hcAQ]
            · simp [doubleTransposition_apply_other hva hvb hvc hvd]
  have hcP := orbitCount_crossEdges_doubleTrans_same hab hac had hbc hbd hcd haAP hbAP hcAP hdAP
  have hcQ := orbitCount_crossEdges_doubleTrans_split hab hac had hbc hbd hcd haAQ hbAQ hcAQ hdAQ
  have hlt : orbitCount H (crossEdges P) < orbitCount H (crossEdges Q) := by
    rw [hcP, hcQ, hAP_card, hAQ_card]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr3
    have h1 : r + 1 - 2 = k + 2 := by omega
    have h2 : n - (r + 1) = k + 3 := by omega
    have h3 : n - r = k + 4 := by omega
    have h4 : r - 2 = k + 1 := by omega
    have h5 : k + 4 - 1 = k + 3 := by omega
    rw [h1, h2, h3, h4, h5]
    nlinarith
  exact orbit_lemma_bipartition_obstruction hbal hP hQ hlt V hopt hV

/-- **`n = 7` Double-Transposition No-Go (unconditional):**
No optimal linear triangle code on `Fin 7` is invariant under any double transposition
`(a b)(c d)` (in particular `(0 1)(2 3)`). -/
theorem no_doubleTransposition_n7 {a b c d : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (V : Submodule (ZMod 2) (Graph 7))
    (hopt : IsOptimalLinearTriangleCode V) :
    ¬ IsPermInvariant (doubleTransposition a b c d) V :=
  no_doubleTransposition_odd (by omega) (by decide) hab hac had hbc hbd hcd V hopt

/-- Concrete `n = 7` `(0 1)(2 3)` specialization of the double-transposition no-go theorem. -/
theorem no_doubleTransposition_01_23_n7
    (V : Submodule (ZMod 2) (Graph 7))
    (hopt : IsOptimalLinearTriangleCode V) :
    ¬ IsPermInvariant (doubleTransposition (0 : Fin 7) 1 2 3) V :=
  no_doubleTransposition_n7 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) V hopt

/-- Concrete `n = 7` `(0 1 2)` specialization of the 3-cycle no-go theorem. -/
theorem no_threeCycle_012_n7
    (V : Submodule (ZMod 2) (Graph 7))
    (hopt : IsOptimalLinearTriangleCode V) :
    ¬ IsPermInvariant (threeCycle (0 : Fin 7) 1 2) V :=
  no_threeCycle_invariant_optimal_code (by omega) (by decide) (by decide) (by decide) V hopt

/-- Power-obstruction principle: if `π ^ k` equals a transposition (`n ≥ 5`), a 3-cycle
(`n ≥ 6`), or a double transposition (odd `n ≥ 7`), then `π` cannot fix any optimal linear
triangle code on `Fin 7`. -/
theorem no_perm_with_forbidden_pow_n7
    {π : Equiv.Perm (Fin 7)} (V : Submodule (ZMod 2) (Graph 7))
    (hopt : IsOptimalLinearTriangleCode V)
    (hforb :
      (∃ (k : ℕ) (a b : Fin 7), a ≠ b ∧ π ^ k = Equiv.swap a b) ∨
      (∃ (k : ℕ) (a b c : Fin 7), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ π ^ k = threeCycle a b c) ∨
      (∃ (k : ℕ) (a b c d : Fin 7),
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        π ^ k = doubleTransposition a b c d)) :
    ¬ IsPermInvariant π V := by
  intro hinv
  rcases hforb with ⟨k, a, b, hab, hpow⟩ | ⟨k, a, b, c, hab, hbc, hac, hpow⟩ |
      ⟨k, a, b, c, d, hab, hac, had, hbc, hbd, hcd, hpow⟩
  · have h := isPermInvariant_pow hinv k
    rw [hpow] at h
    exact no_transposition_invariant_optimal_code (by omega) hab V hopt h
  · have h := isPermInvariant_pow hinv k
    rw [hpow] at h
    exact no_threeCycle_invariant_optimal_code (by omega) hab hbc hac V hopt h
  · have h := isPermInvariant_pow hinv k
    rw [hpow] at h
    exact no_doubleTransposition_n7 hab hac had hbc hbd hcd V hopt h

end TriangleFreeCodeCap
