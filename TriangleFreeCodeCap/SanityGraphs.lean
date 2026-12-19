module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Solution
public import Mathlib.Tactic

/-!
# Small test graphs for the Sanity checks

Concrete graphs on three vertices (`K_3`, the single edge `{0, 1}`) and the
elementary facts about them that `TriangleFreeCodeCap/Sanity.lean` uses: small
`Fin`/`ZMod 2` disequalities, adjacency in `K_3` and in the single edge,
bipartiteness of the single edge, and edge counts of complete graphs. The
checks themselves live in `Sanity.lean`.
-/

@[expose] public section

namespace TriangleFreeCodeCap

section Helpers

/-- `0 ≠ 1` in `Fin 3`. -/
theorem ak_ne01 : (0 : Fin 3) ≠ 1 := by decide

/-- `0 ≠ 2` in `Fin 3`. -/
theorem ak_ne02 : (0 : Fin 3) ≠ 2 := by decide

/-- `1 ≠ 2` in `Fin 3`. -/
theorem ak_ne12 : (1 : Fin 3) ≠ 2 := by decide

/-- `0 ≠ 1` in `Fin 2`. -/
theorem ak2_ne01 : (0 : Fin 2) ≠ 1 := by decide

/-- `0 ≠ 1` in `ZMod 2`. -/
theorem ak_zmod_ne : (0 : ZMod 2) ≠ 1 := by decide

/-- Adjacency in the complete graph is distinctness. -/
theorem ak_adj_complete_iff {n : ℕ} (u v : Fin n) : adj (completeGraph n) u v ↔ u ≠ v := by
  by_cases h : u = v
  · subst h
    exact ⟨fun h' => absurd h' (adj_irrefl _ _), fun h' => absurd rfl h'⟩
  · exact ⟨fun _ => h, fun _ => (adj_iff_mkEdge _ h).2 rfl⟩

/-- The empty graph has no adjacent pair. -/
theorem ak_not_adj_zero {n : ℕ} (u v : Fin n) : ¬ adj (0 : Graph n) u v := by
  by_cases h : u = v
  · subst h
    exact adj_irrefl _ _
  · exact fun h' => ak_zmod_ne ((adj_iff_mkEdge _ h).1 h')

/-- The complete graph is complete multipartite (all parts are singletons). -/
theorem ak_cm_complete (n : ℕ) : IsCompleteMultipartite (completeGraph n) := by
  intro u v w h1 h2 h3
  have huv : u = v :=
    Classical.byContradiction fun hne => h1 ((ak_adj_complete_iff u v).2 hne)
  have hvw : v = w :=
    Classical.byContradiction fun hne => h2 ((ak_adj_complete_iff v w).2 hne)
  exact (ak_adj_complete_iff u w).1 h3 (huv.trans hvw)

/-- `0 ~ 1` in `K_3`. -/
theorem ak_K3_01 : adj (completeGraph 3) 0 1 := (ak_adj_complete_iff _ _).2 ak_ne01

/-- `1 ~ 2` in `K_3`. -/
theorem ak_K3_12 : adj (completeGraph 3) 1 2 := (ak_adj_complete_iff _ _).2 ak_ne12

/-- `0 ~ 2` in `K_3`. -/
theorem ak_K3_02 : adj (completeGraph 3) 0 2 := (ak_adj_complete_iff _ _).2 ak_ne02

/-- `K_3` has a triangle. -/
theorem ak_K3 : HasTriangle (completeGraph 3) :=
  ⟨0, 1, 2, by decide, by decide, ak_K3_01, ak_K3_12, ak_K3_02⟩

/-- `K_3` is not the zero graph. -/
theorem ak_K3_ne_zero : completeGraph 3 ≠ 0 :=
  fun h => ak_zmod_ne (congrFun h (mkEdge ak_ne01)).symm

/-- The symmetric relation `x + y = 1` on `Fin 3` (only the pair `{0, 1}`). -/
abbrev ak_rel01 (x y : Fin 3) : Prop := x.val + y.val = 1

/-- `ak_rel01` is symmetric. -/
theorem ak_rel01_symm : ∀ x y : Fin 3, ak_rel01 x y → ak_rel01 y x :=
  fun x y (h : x.val + y.val = 1) => show y.val + x.val = 1 by omega

/-- The single-edge graph `{0, 1}` on `Fin 3`. -/
def ak_edge01 : Graph 3 := graphOfRel ak_rel01 ak_rel01_symm

/-- Adjacency in the single-edge graph `{0, 1}`. -/
theorem ak_adj_edge01_iff (x y : Fin 3) : adj ak_edge01 x y ↔ x ≠ y ∧ x.val + y.val = 1 :=
  adj_graphOfRel_iff ak_rel01 ak_rel01_symm x y

/-- Non-adjacency in the single-edge graph `{0, 1}`. -/
theorem ak_edge01_not_adj (x y : Fin 3) (h : ¬ (x ≠ y ∧ x.val + y.val = 1)) :
    ¬ adj ak_edge01 x y :=
  fun h' => h ((ak_adj_edge01_iff x y).1 h')

/-- `0 ~ 1` in the single-edge graph. -/
theorem ak_adj01 : adj ak_edge01 0 1 := (ak_adj_edge01_iff 0 1).2 ⟨by decide, by decide⟩

/-- The single-edge graph is bipartite. -/
theorem ak_edge01_bip : IsBipartite ak_edge01 := by
  have key : ∀ u v : Fin 3, (u ≠ v ∧ u.val + v.val = 1) → decide (u = 0) ≠ decide (v = 0) := by
    decide
  exact ⟨fun v => decide (v = 0), fun u v h => key u v ((ak_adj_edge01_iff u v).1 h)⟩

/-- The single-edge graph has no triangle. -/
theorem ak_not_tri_edge01 : ¬ HasTriangle ak_edge01 := not_hasTriangle_of_isBipartite ak_edge01_bip

/-- The single-edge graph is not the zero graph. -/
theorem ak_edge01_ne_zero : ak_edge01 ≠ 0 := fun h =>
  ak_zmod_ne ((congrFun h (mkEdge ak_ne01)).symm.trans ((adj_iff_mkEdge ak_edge01 ak_ne01).1 ak_adj01))

/-- Edges with equal endpoints are equal. -/
theorem ak_mkEdge_congr {n : ℕ} {u v u' v' : Fin n} (h : u ≠ v) (h' : u' ≠ v')
    (hu : u = u') (hv : v = v') : mkEdge h = mkEdge h' := by
  subst hu
  subst hv
  rfl

/-- The complete graph is fixed by every vertex permutation. -/
theorem ak_permGraph_complete {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permGraph π (completeGraph n) = completeGraph n := rfl

/-- The trivial subgroup fixes every edge set. -/
theorem ak_bot_edgeSetInvariant {n : ℕ} (S : Finset (UEdge n)) :
    IsEdgeSetInvariant (⊥ : Subgroup (Equiv.Perm (Fin n))) S := by
  intro π hπ e he
  rw [Subgroup.mem_bot] at hπ
  subst hπ
  rwa [permUEdge_one]

/-- The trivial subgroup leaves every subspace invariant. -/
theorem ak_bot_groupInvariant {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) :
    IsGroupInvariant (⊥ : Subgroup (Equiv.Perm (Fin n))) V := by
  intro π hπ
  rw [Subgroup.mem_bot] at hπ
  subst hπ
  intro G hG
  rw [permGraph_one]
  exact hG

/-- Under the trivial subgroup every edge orbit is a singleton. -/
theorem ak_edgeOrbit_bot {n : ℕ} (e : UEdge n) :
    edgeOrbit (⊥ : Subgroup (Equiv.Perm (Fin n))) e = {e} := by
  ext e'
  rw [mem_edgeOrbit_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨π, hπ, rfl⟩
    rw [Subgroup.mem_bot] at hπ
    subst hπ
    exact permUEdge_one e
  · intro h
    subst h
    exact ⟨1, Subgroup.one_mem _, permUEdge_one _⟩

/-- A two-element family `{0, G}` has the pairwise property `P` when `P G` holds. -/
theorem ak_pair {P : Graph 3 → Prop} {G : Graph 3} (hP : P G) :
    ∀ A ∈ ({0, G} : Finset (Graph 3)), ∀ B ∈ ({0, G} : Finset (Graph 3)),
      A ≠ B → P (A + B) := by
  intro A hA B hB hAB
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact absurd rfl hAB
  · rwa [zero_add]
  · rwa [add_zero]
  · exact absurd rfl hAB

/-- Two edges of the single-edge graph `{0, 1}` never form a path `a - b - c` with `a ≠ c`. -/
theorem ak_edge01_no_path : ∀ a b c : Fin 3, a ≠ c → (a ≠ b ∧ a.val + b.val = 1) →
    (b ≠ c ∧ b.val + c.val = 1) → False := by
  decide

/-- The complete graph on `n` vertices has `C(n, 2)` edges. -/
theorem ak_graphWeight_complete (n : ℕ) : graphWeight (completeGraph n) = n.choose 2 := by
  have h : (Finset.univ.filter (fun e : UEdge n => completeGraph n e = 1)) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ => rfl
  unfold graphWeight
  rw [h, Finset.card_univ]
  exact card_UEdge n

/-- The edge sum of `K_3` is `3 = 1` in `ZMod 2`. -/
theorem ak_sum_K3 : ∑ e : UEdge 3, completeGraph 3 e = 1 := by
  calc ∑ e : UEdge 3, completeGraph 3 e = ∑ _e : UEdge 3, (1 : ZMod 2) := rfl
    _ = (Fintype.card (UEdge 3) : ZMod 2) := by simp
    _ = ((Nat.choose 3 2 : ℕ) : ZMod 2) := by rw [card_UEdge]
    _ = 1 := by decide

end Helpers

end TriangleFreeCodeCap
