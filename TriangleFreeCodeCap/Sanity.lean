module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Solution
public import TriangleFreeCodeCap.SanityGraphs

/-!
# Sanity checks for the triangle-free code capacity Challenge surface

Pure-kernel checks of the trusted definitions in `Challenge.lean`, stated
against the library definitions that `Solution.lean` bridges them to:

* hypothesis-satisfiability witnesses: every compared theorem with binders has its
  binders (including every hypothesis) met by concrete data, for example the
  optimal linear triangle code `code7_main` on seven vertices, the balanced
  part `balPart 7`, the trivial subgroup `⊥`, the transposition `swap 0 1`,
  and the complete multipartite graph `K_3`;
* definition calibration tests, each with an affirmative and a negative
  statement on small concrete graphs: `K_3` has a triangle and an odd cycle,
  a single edge has neither; `{0, K_3}` is a triangle code and `{0, e}` is not;
  `M_K3 3 = 2` and `D_K3 3 = 4`; the edge `{0, 1}` is a cross edge of a split
  part but not of a constant part; and so on.
-/

@[expose] public section

namespace TriangleFreeCodeCap

section NonVacuityWitnesses

/-- `paper_dual` has only the binder `n`. -/
theorem paper_dual_nonvacuous : ∃ (n : ℕ), True := ⟨0, trivial⟩

/-- `paper_upper` has only the binder `n`. -/
theorem paper_upper_nonvacuous : ∃ (n : ℕ), True := ⟨0, trivial⟩

/-- `paper_compression` has only the binder `n`. -/
theorem paper_compression_nonvacuous : ∃ (n : ℕ), True := ⟨0, trivial⟩

/-- `paper_zykov` has only the binder `n`. -/
theorem paper_zykov_nonvacuous : ∃ (n : ℕ), True := ⟨0, trivial⟩

/-- The hypothesis of `paper_lindual` is met by the even-weight subspace on three vertices. -/
theorem paper_lindual_nonvacuous :
    ∃ (n : ℕ) (S : Submodule (ZMod 2) (Graph n)) (_ : IsLinearTriangleFreeFamily S), True :=
  ⟨3, evenWeightSubspace 3, evenWeightSubspace_three_isLinearTriangleFree, trivial⟩

/-- The hypothesis of `paper_symmetry` is met by the optimal code `code7_main`. -/
theorem paper_symmetry_nonvacuous :
    ∃ (n : ℕ) (V : Submodule (ZMod 2) (Graph n)) (_ : IsOptimalLinearTriangleCode V), True :=
  ⟨7, code7_main, code7_main_optimal, trivial⟩

/-- The hypotheses of `paper_deletion` are met by `K_3` (complete multipartite) and vertex `0`. -/
theorem paper_deletion_nonvacuous :
    ∃ (m : ℕ) (G : Graph (m + 1)) (_ : IsCompleteMultipartite G) (_ : Fin (m + 1)), True :=
  ⟨2, completeGraph (2 + 1), ak_cm_complete (2 + 1), (0 : Fin (2 + 1)), trivial⟩

/-- The hypotheses of `paper_complement` are met by `code7_main` and `balPart 7`. -/
theorem paper_complement_nonvacuous :
    ∃ (n : ℕ) (V : Submodule (ZMod 2) (Graph n)) (_ : IsOptimalLinearTriangleCode V)
      (P : Fin n → Bool) (_ : IsBalancedPart P), True :=
  ⟨7, code7_main, code7_main_optimal, balPart 7, isBalancedPart_balPart 7, trivial⟩

/-- The hypotheses of `paper_orbit` are met by `H = ⊥`, `code7_main` and `balPart 7`. -/
theorem paper_orbit_nonvacuous :
    ∃ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (V : Submodule (ZMod 2) (Graph n))
      (_ : IsOptimalLinearTriangleCode V) (_ : IsGroupInvariant H V) (P : Fin n → Bool)
      (_ : IsBalancedPart P) (_ : IsEdgeSetInvariant H (crossEdges P)), True :=
  ⟨7, ⊥, code7_main, code7_main_optimal, ak_bot_groupInvariant code7_main, balPart 7,
    isBalancedPart_balPart 7, ak_bot_edgeSetInvariant (crossEdges (balPart 7)), trivial⟩

/-- The hypotheses of `no_perm_with_forbidden_pow_n7` are met by `π = swap 0 1` (`k = 1`)
and `V = code7_main`. -/
theorem no_perm_with_forbidden_pow_n7_nonvacuous :
    ∃ (π : Equiv.Perm (Fin 7)) (V : Submodule (ZMod 2) (Graph 7))
      (_ : IsOptimalLinearTriangleCode V)
      (_ : (∃ (k : ℕ) (a b : Fin 7), a ≠ b ∧ π ^ k = Equiv.swap a b) ∨
        (∃ (k : ℕ) (a b c : Fin 7), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ π ^ k = threeCycle a b c) ∨
        (∃ (k : ℕ) (a b c d : Fin 7),
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          π ^ k = doubleTransposition a b c d)), True :=
  ⟨Equiv.swap 0 1, code7_main, code7_main_optimal, Or.inl ⟨1, 0, 1, by decide, pow_one _⟩,
    trivial⟩

/-- `paper_seven_types` has only the binder `π : Equiv.Perm (Fin 7)`. -/
theorem paper_seven_types_nonvacuous : ∃ (_ : Equiv.Perm (Fin 7)), True := ⟨1, trivial⟩

/-- The hypothesis of `adj_symm_local` (library `adj_symm`) is met by `0 ~ 1` in `K_3`. -/
theorem adj_symm_local_nonvacuous :
    ∃ (n : ℕ) (G : Graph n) (u v : Fin n) (_ : adj G u v), True :=
  ⟨3, completeGraph 3, 0, 1, ak_K3_01, trivial⟩

end NonVacuityWitnesses

section DefinitionTests

/-! ### Edges, graphs and adjacency -/

/-- `UEdge 4` has the `C(4, 2) = 6` unordered edges of `K_4`. -/
theorem ak_UEdge_card : Fintype.card (UEdge 4) = 6 := (card_UEdge 4).trans (by decide)

/-- `UEdge 4` is not the set of `12` ordered pairs. -/
theorem ak_UEdge_card_ne : Fintype.card (UEdge 4) ≠ 12 := by
  have := ak_UEdge_card
  omega

/-- There are `2 ^ 3 = 8` graphs on three labelled vertices. -/
theorem ak_Graph_card : Fintype.card (Graph 3) = 8 := (card_graph 3).trans (by decide)

/-- `Graph 3` is not the `2 ^ 6 = 64` labelled directed graphs. -/
theorem ak_Graph_card_ne : Fintype.card (Graph 3) ≠ 64 := by
  have := ak_Graph_card
  omega

/-- `mkEdge` is unordered: `{0, 1} = {1, 0}`. -/
theorem ak_mkEdge_symm : mkEdge ak_ne01 = mkEdge ak_ne01.symm := mkEdge_symm ak_ne01

/-- Different endpoint pairs give different edges: `{0, 1} ≠ {0, 2}`. -/
theorem ak_mkEdge_ne : mkEdge ak_ne01 ≠ mkEdge ak_ne02 := by
  intro h
  have h' := congrArg (isCrossEdge (fun v : Fin 3 => decide (v = 1))) h
  exact absurd h' (by decide)

/-- The edge value of `K_3` on the pair `0, 1` is `1`. -/
theorem ak_edgeVal_K3 : edgeVal (completeGraph 3) 0 1 = 1 := ak_K3_01

/-- `edgeVal` is `0` on the diagonal, even in `K_3`. -/
theorem ak_edgeVal_K3_diag : edgeVal (completeGraph 3) 0 0 ≠ 1 :=
  fun h => ak_zmod_ne ((edgeVal_self _ _).symm.trans h)

/-- `0 ~ 1` in `K_3`. -/
theorem ak_adj_K3 : adj (completeGraph 3) 0 1 := ak_K3_01

/-- No loops: `0` is not adjacent to itself in `K_3`. -/
theorem ak_adj_K3_irrefl : ¬ adj (completeGraph 3) 0 0 := adj_irrefl _ _

/-- `K_3` contains the edge `{0, 1}`. -/
theorem ak_completeGraph_edge : completeGraph 3 (mkEdge ak_ne01) = 1 := rfl

/-- `K_3` is not the empty graph. -/
theorem ak_completeGraph_ne_zero : completeGraph 3 ≠ 0 := ak_K3_ne_zero

/-- `K_3` has weight `3`. -/
theorem ak_graphWeight_K3 : graphWeight (completeGraph 3) = 3 :=
  (ak_graphWeight_complete 3).trans (by decide)

/-- `graphWeight` counts unordered edges, not the `6` ordered pairs. -/
theorem ak_graphWeight_K3_ne : graphWeight (completeGraph 3) ≠ 6 := by
  have := ak_graphWeight_K3
  omega

/-! ### Triangles and odd cycles -/

/-- `K_3` has a triangle. -/
theorem ak_HasTriangle_K3 : HasTriangle (completeGraph 3) := ak_K3

/-- A single edge has no triangle. -/
theorem ak_HasTriangle_edge : ¬ HasTriangle ak_edge01 := ak_not_tri_edge01

/-- `K_3` has an odd cycle. -/
theorem ak_HasOddCycle_K3 : HasOddCycle (completeGraph 3) := hasOddCycle_of_hasTriangle ak_K3

/-- A single edge (bipartite) has no odd cycle. -/
theorem ak_HasOddCycle_edge : ¬ HasOddCycle ak_edge01 :=
  not_hasOddCycle_of_isBipartite ak_edge01_bip

/-! ### Cross edges, inside edges, supports and balanced parts -/

/-- The edge `{0, 1}` is a cross edge of the split part `0 | 1`. -/
theorem ak_isCrossEdge_split :
    isCrossEdge (fun v : Fin 2 => decide (v = 0)) (mkEdge ak2_ne01) = true := by
  decide

/-- The edge `{0, 1}` is not a cross edge of the constant part. -/
theorem ak_isCrossEdge_const : isCrossEdge (fun _ : Fin 2 => true) (mkEdge ak2_ne01) ≠ true := by
  decide

/-- `{0, 1}` crosses the part `{0} | {1, 2}`. -/
theorem ak_crossEdges_mem :
    mkEdge ak_ne01 ∈ crossEdges (fun v : Fin 3 => decide (v = 0)) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩

/-- `{1, 2}` does not cross the part `{0} | {1, 2}`. -/
theorem ak_crossEdges_not_mem :
    mkEdge ak_ne12 ∉ crossEdges (fun v : Fin 3 => decide (v = 0)) :=
  fun h => absurd (Finset.mem_filter.1 h).2 (by decide)

/-- `{1, 2}` lies inside the part `{0} | {1, 2}`. -/
theorem ak_insideEdges_mem :
    mkEdge ak_ne12 ∈ insideEdges (fun v : Fin 3 => decide (v = 0)) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩

/-- `{0, 1}` does not lie inside the part `{0} | {1, 2}`. -/
theorem ak_insideEdges_not_mem :
    mkEdge ak_ne01 ∉ insideEdges (fun v : Fin 3 => decide (v = 0)) :=
  fun h => absurd (Finset.mem_filter.1 h).2 (by decide)

/-- `K_3` is supported on all edges. -/
theorem ak_supportSubspace_univ :
    completeGraph 3 ∈ supportSubspace (Finset.univ : Finset (UEdge 3)) :=
  mem_supportSubspace.2 fun e he => absurd (Finset.mem_univ e) he

/-- `K_3` is not supported on the empty edge set. -/
theorem ak_supportSubspace_empty :
    completeGraph 3 ∉ supportSubspace (∅ : Finset (UEdge 3)) :=
  fun h => ak_zmod_ne (mem_supportSubspace.1 h (mkEdge ak_ne01) (by simp)).symm

/-- The parity part `{0, 2} | {1, 3}` of `Fin 4` is balanced. -/
theorem ak_IsBalancedPart_parity : IsBalancedPart (fun v : Fin 4 => decide (v.val % 2 = 0)) := by
  unfold IsBalancedPart
  decide

/-- The constant part of `Fin 4` is not balanced. -/
theorem ak_IsBalancedPart_const : ¬ IsBalancedPart (fun _ : Fin 4 => true) := by
  unfold IsBalancedPart
  decide

/-! ### Codes -/

/-- `{0, K_3}` is a triangle code. -/
theorem ak_IsTriangleCode_K3 : IsTriangleCode ({0, completeGraph 3} : Finset (Graph 3)) :=
  ak_pair (P := HasTriangle) ak_K3

/-- `{0, e}` (a single edge) is not a triangle code. -/
theorem ak_IsTriangleCode_edge : ¬ IsTriangleCode ({0, ak_edge01} : Finset (Graph 3)) := by
  intro h
  have h1 := h 0 (Finset.mem_insert_self _ _) ak_edge01
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Ne.symm ak_edge01_ne_zero)
  rw [zero_add] at h1
  exact ak_not_tri_edge01 h1

/-- `{0, K_3}` is an odd-cycle code. -/
theorem ak_IsOddCycleCode_K3 : IsOddCycleCode ({0, completeGraph 3} : Finset (Graph 3)) :=
  ak_pair (P := HasOddCycle) ak_HasOddCycle_K3

/-- `{0, e}` (a single edge) is not an odd-cycle code. -/
theorem ak_IsOddCycleCode_edge : ¬ IsOddCycleCode ({0, ak_edge01} : Finset (Graph 3)) := by
  intro h
  have h1 := h 0 (Finset.mem_insert_self _ _) ak_edge01
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Ne.symm ak_edge01_ne_zero)
  rw [zero_add] at h1
  exact ak_HasOddCycle_edge h1

/-- The optimal code `code3` is a linear triangle code. -/
theorem ak_IsLinearTriangleCode_code3 : IsLinearTriangleCode code3 := code3_optimal.1

/-- The full space on three vertices is not a linear triangle code (it holds a single edge). -/
theorem ak_IsLinearTriangleCode_top : ¬ IsLinearTriangleCode (⊤ : Submodule (ZMod 2) (Graph 3)) :=
  fun h => ak_not_tri_edge01 (h ak_edge01 (by simp) ak_edge01_ne_zero)

/-- `code3` is an optimal linear triangle code. -/
theorem ak_IsOptimal_code3 : IsOptimalLinearTriangleCode code3 := code3_optimal

/-- The zero subspace (vacuously a linear triangle code) is not optimal: its dimension is `0`,
not `C(3, 2) - ⌊9 / 4⌋ = 1`. -/
theorem ak_IsOptimal_bot : ¬ IsOptimalLinearTriangleCode (⊥ : Submodule (ZMod 2) (Graph 3)) := by
  intro h
  have h2 := h.2
  rw [finrank_bot] at h2
  exact absurd h2 (by decide)

/-- `code3` (dimension `1`) has `2` elements. -/
theorem ak_submoduleFinset_code3 : (submoduleFinset code3).card = 2 := by
  rw [card_submoduleFinset, code3_optimal.2]; decide

/-- `code3` does not have only `1` element. -/
theorem ak_submoduleFinset_code3_ne : (submoduleFinset code3).card ≠ 1 := by
  have := ak_submoduleFinset_code3
  omega

/-- `M_K3 3 = 2`. -/
theorem ak_M_K3_three : M_K3 3 = 2 := M_K3_three

/-- `M_K3 3 ≠ 3`. -/
theorem ak_M_K3_three_ne : M_K3 3 ≠ 3 := by
  have := M_K3_three
  omega

/-- `M_Codd 3 = 2`. -/
theorem ak_M_Codd_three : M_Codd 3 = 2 := M_Codd_three

/-- `M_Codd 3 ≠ 3`. -/
theorem ak_M_Codd_three_ne : M_Codd 3 ≠ 3 := by
  have := M_Codd_three
  omega

/-! ### Permutations and invariance -/

/-- `swap 1 2` sends the edge `{0, 1}` to `{0, 2}`. -/
theorem ak_permUEdge_test :
    permUEdge (Equiv.swap (1 : Fin 3) 2) (mkEdge ak_ne01) = mkEdge ak_ne02 := by
  exact (permUEdge_mkEdge (Equiv.swap (1 : Fin 3) 2) ak_ne01).trans
    (ak_mkEdge_congr _ _ (by decide) (by decide))

/-- `swap 1 2` moves the edge `{0, 1}`. -/
theorem ak_permUEdge_ne :
    permUEdge (Equiv.swap (1 : Fin 3) 2) (mkEdge ak_ne01) ≠ mkEdge ak_ne01 :=
  fun h => ak_mkEdge_ne (h.symm.trans ak_permUEdge_test)

/-- Relabelling the edge `{0, 1}` by `swap 1 2` gives the edge `{0, 2}`. -/
theorem ak_permGraph_test : adj (permGraph (Equiv.swap (1 : Fin 3) 2) ak_edge01) 0 2 :=
  (adj_permGraph_iff _ _ _ _).2 ((ak_adj_edge01_iff _ _).2
    (by decide))

/-- Relabelling the edge `{0, 1}` by `swap 1 2` changes the graph. -/
theorem ak_permGraph_neg : permGraph (Equiv.swap (1 : Fin 3) 2) ak_edge01 ≠ ak_edge01 := by
  intro h
  have h1 := ak_permGraph_test
  rw [h] at h1
  exact ak_edge01_not_adj 0 2 (by decide) h1

/-- `K_8` lies in the relabelled code `swap 0 1 • code8_c7`. -/
theorem ak_permSubmodule_mem :
    completeGraph 8 ∈ permSubmodule (Equiv.swap (0 : Fin 8) 1) code8_c7 :=
  (mem_permSubmodule_iff _ _ _).2 (by rw [ak_permGraph_complete]; exact completeGraph_mem_code8_c7)

/-- Swapping vertices `0` and `1` in `code8_c7` does not give `code8_t8`. -/
theorem ak_permSubmodule_ne : permSubmodule (Equiv.swap (0 : Fin 8) 1) code8_c7 ≠ code8_t8 :=
  non_uniqueness_optimal_linear_n8 _

/-- `code8_c7` has `7` codewords of weight `4`. -/
theorem ak_weightCount_c7 : weightCount code8_c7 4 = 7 := by
  rw [weightCount_code8_c7 4]
  rfl

/-- `code8_t8` does not have `7` codewords of weight `4` (it has none). -/
theorem ak_weightCount_t8_ne : weightCount code8_t8 4 ≠ 7 := by
  have := weightCount_code8_t8_four
  omega

/-- `code7_z3` is invariant under the order-3 permutation `perm7_z3`. -/
theorem ak_IsPermInvariant_z3 : IsPermInvariant perm7_z3 code7_z3 := code7_z3_invariant

/-- `code7_main` is not invariant under the transposition `swap 0 1`. -/
theorem ak_IsPermInvariant_neg : ¬ IsPermInvariant (Equiv.swap (0 : Fin 7) 1) code7_main :=
  no_transposition_invariant_optimal_code (by decide) (by decide) code7_main code7_main_optimal

/-- The full-support space on three vertices is invariant under all of `S_3`. -/
theorem ak_IsGroupInvariant_top :
    IsGroupInvariant (⊤ : Subgroup (Equiv.Perm (Fin 3))) (supportSubspace Finset.univ) :=
  isGroupInvariant_supportSubspace (isEdgeSetInvariant_univ ⊤)

/-- `code7_main` is not invariant under all of `S_7`. -/
theorem ak_IsGroupInvariant_neg :
    ¬ IsGroupInvariant (⊤ : Subgroup (Equiv.Perm (Fin 7))) code7_main :=
  fun h => ak_IsPermInvariant_neg (h _ (Subgroup.mem_top _))

/-- `K_3` is fixed by all of `S_3`. -/
theorem ak_fixedGraphs_K3 :
    completeGraph 3 ∈ fixedGraphs (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
  mem_fixedGraphs.2 fun π _ => ak_permGraph_complete π

/-- The single edge `{0, 1}` is not fixed by all of `S_3`. -/
theorem ak_fixedGraphs_edge :
    ak_edge01 ∉ fixedGraphs (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
  fun h => ak_permGraph_neg (mem_fixedGraphs.1 h _ (Subgroup.mem_top _))

/-- The trivial subgroup fixes the edge set `{{0, 1}}`. -/
theorem ak_IsEdgeSetInvariant_bot :
    IsEdgeSetInvariant (⊥ : Subgroup (Equiv.Perm (Fin 3))) {mkEdge ak_ne01} :=
  ak_bot_edgeSetInvariant _

/-- All of `S_3` does not fix the edge set `{{0, 1}}`. -/
theorem ak_IsEdgeSetInvariant_top :
    ¬ IsEdgeSetInvariant (⊤ : Subgroup (Equiv.Perm (Fin 3))) {mkEdge ak_ne01} := by
  intro h
  have h1 := h (Equiv.swap 1 2) (Subgroup.mem_top _) (mkEdge ak_ne01)
    (Finset.mem_singleton_self _)
  rw [Finset.mem_singleton, ak_permUEdge_test] at h1
  exact ak_mkEdge_ne h1.symm

/-! ### Orbits -/

/-- Under `S_3` the orbit of `{0, 1}` contains `{0, 2}`. -/
theorem ak_edgeOrbit_top :
    mkEdge ak_ne02 ∈ edgeOrbit (⊤ : Subgroup (Equiv.Perm (Fin 3))) (mkEdge ak_ne01) :=
  mem_edgeOrbit_iff.2 ⟨Equiv.swap 1 2, Subgroup.mem_top _, ak_permUEdge_test⟩

/-- Under the trivial subgroup the orbit of `{0, 1}` does not contain `{0, 2}`. -/
theorem ak_edgeOrbit_bot_not_mem :
    mkEdge ak_ne02 ∉ edgeOrbit (⊥ : Subgroup (Equiv.Perm (Fin 3))) (mkEdge ak_ne01) := by
  rw [ak_edgeOrbit_bot, Finset.mem_singleton]
  exact fun h => ak_mkEdge_ne h.symm

/-- Under the trivial subgroup `{{0, 1}}` is an orbit. -/
theorem ak_orbitSet_bot :
    ({mkEdge ak_ne01} : Finset (UEdge 3)) ∈
      orbitSet (⊥ : Subgroup (Equiv.Perm (Fin 3))) Finset.univ := by
  unfold orbitSet
  exact Finset.mem_image.2 ⟨mkEdge ak_ne01, Finset.mem_univ _, ak_edgeOrbit_bot _⟩

/-- Under the trivial subgroup the pair `{{0, 1}, {0, 2}}` is not an orbit. -/
theorem ak_orbitSet_bot_pair :
    ({mkEdge ak_ne01, mkEdge ak_ne02} : Finset (UEdge 3)) ∉
      orbitSet (⊥ : Subgroup (Equiv.Perm (Fin 3))) Finset.univ := by
  intro h
  unfold orbitSet at h
  obtain ⟨e, -, he⟩ := Finset.mem_image.1 h
  rw [ak_edgeOrbit_bot] at he
  have h1 : mkEdge ak_ne01 ∈ ({e} : Finset (UEdge 3)) := by
    rw [he]
    exact Finset.mem_insert_self _ _
  have h2 : mkEdge ak_ne02 ∈ ({e} : Finset (UEdge 3)) := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [Finset.mem_singleton] at h1 h2
  exact ak_mkEdge_ne (h1.trans h2.symm)

/-- Under the trivial subgroup two edges form two orbits. -/
theorem ak_orbitCount_bot :
    orbitCount (⊥ : Subgroup (Equiv.Perm (Fin 3))) {mkEdge ak_ne01, mkEdge ak_ne02} = 2 := by
  have hinj : Function.Injective (edgeOrbit (⊥ : Subgroup (Equiv.Perm (Fin 3)))) := by
    intro a b hab
    rw [ak_edgeOrbit_bot, ak_edgeOrbit_bot] at hab
    exact Finset.singleton_injective hab
  unfold orbitCount orbitSet
  rw [Finset.card_image_of_injective _ hinj]
  exact Finset.card_pair ak_mkEdge_ne

/-- Under the trivial subgroup two edges do not form a single orbit. -/
theorem ak_orbitCount_bot_ne :
    orbitCount (⊥ : Subgroup (Equiv.Perm (Fin 3))) {mkEdge ak_ne01, mkEdge ak_ne02} ≠ 1 := by
  have := ak_orbitCount_bot
  omega

/-- The 3-cycle `(0 1 2)` (as `swap 0 1 * swap 1 2`) sends `0` to `1`. -/
theorem ak_threeCycle_apply : threeCycle (0 : Fin 3) 1 2 0 = 1 := by
  decide

/-- The 3-cycle `(0 1 2)` does not send `0` to `2`. -/
theorem ak_threeCycle_apply_ne : threeCycle (0 : Fin 3) 1 2 0 ≠ 2 := by
  decide

/-- The double transposition `(0 1)(2 3)` sends `0` to `1`. -/
theorem ak_doubleTransposition_apply : doubleTransposition (0 : Fin 4) 1 2 3 0 = 1 := by
  decide

/-- The double transposition `(0 1)(2 3)` is not the single transposition `(0 1)`. -/
theorem ak_doubleTransposition_ne :
    doubleTransposition (0 : Fin 4) 1 2 3 ≠ Equiv.swap 0 1 :=
  fun h => absurd (congrArg (fun σ : Equiv.Perm (Fin 4) => σ 2) h) (by decide)

/-! ### Linear dual -/

/-- The even-weight subspace on three vertices is linear triangle-free. -/
theorem ak_IsLinearTriangleFreeFamily_even :
    IsLinearTriangleFreeFamily (evenWeightSubspace 3) :=
  evenWeightSubspace_three_isLinearTriangleFree

/-- The full space on three vertices is not triangle-free: it contains `K_3`. -/
theorem ak_IsLinearTriangleFreeFamily_top :
    ¬ IsLinearTriangleFreeFamily (⊤ : Submodule (ZMod 2) (Graph 3)) :=
  fun h => h (completeGraph 3) (by simp) ak_K3

/-- The edge sum of `K_3` is `1` (three edges). -/
theorem ak_edgeSumLin_K3 : edgeSumLin 3 (completeGraph 3) = 1 := ak_sum_K3

/-- The edge sum of `K_3` is not `0`. -/
theorem ak_edgeSumLin_K3_ne : edgeSumLin 3 (completeGraph 3) ≠ 0 :=
  fun h => ak_zmod_ne (h.symm.trans ak_edgeSumLin_K3)

/-- The even-weight subspace on three vertices has dimension `2`. -/
theorem ak_evenWeightSubspace_finrank :
    Module.finrank (ZMod 2) (evenWeightSubspace 3) = 2 :=
  finrank_evenWeightSubspace_three

/-- `K_3` (three edges, odd) is not in the even-weight subspace. -/
theorem ak_evenWeightSubspace_K3 : completeGraph 3 ∉ evenWeightSubspace 3 :=
  fun h => ak_zmod_ne ((mem_evenWeightSubspace_iff.1 h).symm.trans ak_sum_K3)

/-! ### Dual capacity -/

/-- `{0, e}` (a single edge) is a triangle-free difference family. -/
theorem ak_IsTriangleFreeDiffFamily_edge :
    IsTriangleFreeDiffFamily ({0, ak_edge01} : Finset (Graph 3)) :=
  ak_pair (P := fun X => ¬ HasTriangle X) ak_not_tri_edge01

/-- `{0, K_3}` is not a triangle-free difference family. -/
theorem ak_IsTriangleFreeDiffFamily_K3 :
    ¬ IsTriangleFreeDiffFamily ({0, completeGraph 3} : Finset (Graph 3)) := by
  intro h
  have h1 := h 0 (Finset.mem_insert_self _ _) (completeGraph 3)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Ne.symm ak_K3_ne_zero)
  rw [zero_add] at h1
  exact h1 ak_K3

/-- `{0, e}` (a single edge) is an odd-cycle-free difference family. -/
theorem ak_IsOddCycleFreeDiffFamily_edge :
    IsOddCycleFreeDiffFamily ({0, ak_edge01} : Finset (Graph 3)) :=
  ak_pair (P := fun X => ¬ HasOddCycle X) ak_HasOddCycle_edge

/-- `{0, K_3}` is not an odd-cycle-free difference family. -/
theorem ak_IsOddCycleFreeDiffFamily_K3 :
    ¬ IsOddCycleFreeDiffFamily ({0, completeGraph 3} : Finset (Graph 3)) := by
  intro h
  have h1 := h 0 (Finset.mem_insert_self _ _) (completeGraph 3)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Ne.symm ak_K3_ne_zero)
  rw [zero_add] at h1
  exact h1 ak_HasOddCycle_K3

/-- `D_K3 3 = 2 ^ ⌊9 / 4⌋ = 4`. -/
theorem ak_D_K3_three : D_K3 3 = 4 := (D_K3_eq 3).trans (by decide)

/-- `D_K3 3` is not the number `8` of all graphs on three vertices. -/
theorem ak_D_K3_three_ne : D_K3 3 ≠ 8 := by
  have := ak_D_K3_three
  omega

/-- `D_Codd 3 = 4`. -/
theorem ak_D_Codd_three : D_Codd 3 = 4 := (D_Codd_eq 3).trans (by decide)

/-- `D_Codd 3 ≠ 8`. -/
theorem ak_D_Codd_three_ne : D_Codd 3 ≠ 8 := by
  have := ak_D_Codd_three
  omega

/-! ### Triangle-independent subgraphs -/

/-- The single edge `{0, 1}` is a subgraph of `K_3`. -/
theorem ak_IsSubgraph_edge : IsSubgraph ak_edge01 (completeGraph 3) := fun _ _ => rfl

/-- `K_3` is not a subgraph of the single edge `{0, 1}`. -/
theorem ak_IsSubgraph_K3 : ¬ IsSubgraph (completeGraph 3) ak_edge01 :=
  fun h => ak_edge01_not_adj 0 2 (by decide) ((adj_iff_mkEdge ak_edge01 ak_ne02).2 (h _ rfl))

/-- A single edge of `K_3` is triangle-independent. -/
theorem ak_IsTriangleIndep_edge : IsTriangleIndep (completeGraph 3) ak_edge01 :=
  ⟨fun _ _ => rfl, fun a b c _ _ hac hS => ak_edge01_no_path a b c
    ((ak_adj_complete_iff _ _).1 hac) ((ak_adj_edge01_iff _ _).1 hS.1)
    ((ak_adj_edge01_iff _ _).1 hS.2)⟩

/-- `K_3` is not triangle-independent in itself. -/
theorem ak_IsTriangleIndep_K3 : ¬ IsTriangleIndep (completeGraph 3) (completeGraph 3) :=
  fun h => h.2 0 1 2 ak_K3_01 ak_K3_12 ak_K3_02 ⟨ak_K3_01, ak_K3_12⟩

/-- The single edge lies in `ℐ(K_3)`. -/
theorem ak_triIndepFinset_edge : ak_edge01 ∈ triIndepFinset (completeGraph 3) :=
  mem_triIndepFinset_iff.2 ak_IsTriangleIndep_edge

/-- `K_3` does not lie in `ℐ(K_3)`. -/
theorem ak_triIndepFinset_K3 : completeGraph 3 ∉ triIndepFinset (completeGraph 3) :=
  fun h => ak_IsTriangleIndep_K3 (mem_triIndepFinset_iff.1 h)

/-- `I(K_3) ≤ 4`. -/
theorem ak_triIndepCount_K3 : triIndepCount (completeGraph 3) ≤ 4 :=
  (triIndepCount_le_D_K3 _).trans (le_of_eq ak_D_K3_three)

/-- `I(K_3)` is not the number `8` of all subgraphs of `K_3`. -/
theorem ak_triIndepCount_K3_ne : triIndepCount (completeGraph 3) ≠ 8 := by
  have := ak_triIndepCount_K3
  omega

/-! ### Multipartite graphs and vertex deletion -/

/-- The relation `x.val + y.val = 1` in `ℕ` defines a graph with the edge `{0, 1}`. -/
theorem ak_graphOfRel_adj : adj (graphOfRel ak_rel01 ak_rel01_symm) 0 1 :=
  (adj_graphOfRel_iff _ _ 0 1).2 ⟨by decide, by decide⟩

/-- The relation `x.val + y.val = 1` in `ℕ` does not give the edge `{0, 2}`. -/
theorem ak_graphOfRel_not_adj : ¬ adj (graphOfRel ak_rel01 ak_rel01_symm) 0 2 :=
  fun h => absurd ((adj_graphOfRel_iff _ _ 0 2).1 h) (by decide)

/-- `K_3` is complete multipartite. -/
theorem ak_IsCompleteMultipartite_K3 : IsCompleteMultipartite (completeGraph 3) := ak_cm_complete 3

/-- The single edge `{0, 1}` plus the isolated vertex `2` is not complete multipartite. -/
theorem ak_IsCompleteMultipartite_edge : ¬ IsCompleteMultipartite ak_edge01 :=
  fun h => h 0 2 1 (ak_edge01_not_adj 0 2 (by decide)) (ak_edge01_not_adj 2 1 (by decide)) ak_adj01

/-- The set of non-neighbors of `0` in the single-edge graph contains the isolated vertex `2`. -/
theorem ak_partOf_mem : (2 : Fin 3) ∈ partOf ak_edge01 0 :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, ak_edge01_not_adj 0 2 (by decide)⟩

/-- The set of non-neighbors of `0` in the single-edge graph does not contain its neighbour `1`. -/
theorem ak_partOf_not_mem : (1 : Fin 3) ∉ partOf ak_edge01 0 :=
  fun h => (Finset.mem_filter.1 h).2 ak_adj01

/-- The empty graph on three vertices has the single part `Fin 3`. -/
theorem ak_parts_zero : (Finset.univ : Finset (Fin 3)) ∈ parts (0 : Graph 3) :=
  Finset.mem_image.2 ⟨0, Finset.mem_univ _,
    Finset.eq_univ_of_forall fun y => Finset.mem_filter.2 ⟨Finset.mem_univ _, ak_not_adj_zero 0 y⟩⟩

/-- `K_3` does not have `Fin 3` as a part (its parts are singletons). -/
theorem ak_parts_K3 : (Finset.univ : Finset (Fin 3)) ∉ parts (completeGraph 3) := by
  intro h
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
  have h0 : (0 : Fin 3) ∈ partOf (completeGraph 3) x := by
    rw [hx]
    exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ partOf (completeGraph 3) x := by
    rw [hx]
    exact Finset.mem_univ _
  have e0 : x = 0 := Classical.byContradiction fun hne =>
    (Finset.mem_filter.1 h0).2 ((ak_adj_complete_iff _ _).2 hne)
  have e1 : x = 1 := Classical.byContradiction fun hne =>
    (Finset.mem_filter.1 h1).2 ((ak_adj_complete_iff _ _).2 hne)
  exact ak_ne01 (e0.symm.trans e1)

/-- Deleting vertex `0` from `K_3` leaves an edge. -/
theorem ak_delVert_K3 : adj (delVert (m := 2) (completeGraph 3) 0) 0 1 :=
  (adj_delVert_iff _ _ _ _).2 ((ak_adj_complete_iff _ _).2 (by decide))

/-- Deleting vertex `0` from the single edge `{0, 1}` leaves no edge. -/
theorem ak_delVert_edge : ¬ adj (delVert (m := 2) ak_edge01 0) 0 1 :=
  fun h => ak_edge01_not_adj _ _ (by decide) ((adj_delVert_iff _ _ _ _).1 h)

end DefinitionTests

end TriangleFreeCodeCap
