module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import TriangleFreeCodeCap.Basic
public import TriangleFreeCodeCap.SymmetryNoGo
public import TriangleFreeCodeCap.Witnesses

/-!
# Statements behind the governed Draft 1 paper (`TriangleFreeCodeCap.PaperDraft1`)

This file is additive: it changes no declaration of the three modules imported by
`TriangleFreeCodeCap`. Each `paper_*` theorem gathers statements proved there, in the
form printed as one numbered statement of the paper
`papers/alon-korner-triangle-free-code-capacity/draft1`.
-/

@[expose] public section

namespace TriangleFreeCodeCap

/-- The bipartite upper bound, and the criterion that turns an optimal linear triangle code
into the two exact values. -/
theorem paper_upper (n : ℕ) :
    M_K3 n ≤ M_Codd n ∧ M_Codd n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4) ∧
    ∀ V : Submodule (ZMod 2) (Graph n), IsOptimalLinearTriangleCode V →
      M_K3 n = 2 ^ (n.choose 2 - n ^ 2 / 4) ∧ M_Codd n = 2 ^ (n.choose 2 - n ^ 2 / 4) :=
  ⟨M_K3_le_M_Codd n, M_Codd_le_bipartiteBound n,
    fun _ hV => M_K3_and_M_Codd_eq_of_optimal_linear hV⟩

/-- The values at `n = 3, 4, 5, 6`. -/
theorem paper_small :
    (M_K3 3 = 2 ∧ M_Codd 3 = 2) ∧ (M_K3 4 = 4 ∧ M_Codd 4 = 4) ∧
    (M_K3 5 = 16 ∧ M_Codd 5 = 16) ∧ (M_K3 6 = 64 ∧ M_Codd 6 = 64) :=
  ⟨⟨M_K3_three, M_Codd_three⟩, ⟨M_K3_four, M_Codd_four⟩,
    ⟨M_K3_five, M_Codd_five⟩, ⟨M_K3_six, M_Codd_six⟩⟩

/-- The values at `n = 7, 8`, attained by linear triangle codes. -/
theorem paper_values :
    (M_K3 7 = 512 ∧ M_Codd 7 = 512) ∧ (M_K3 8 = 4096 ∧ M_Codd 8 = 4096) ∧
    (∃ V : Submodule (ZMod 2) (Graph 7),
      IsLinearTriangleCode V ∧ Module.finrank (ZMod 2) V = 9) ∧
    (∃ V : Submodule (ZMod 2) (Graph 8),
      IsLinearTriangleCode V ∧ Module.finrank (ZMod 2) V = 12) :=
  ⟨⟨M_K3_seven, M_Codd_seven⟩, ⟨M_K3_eight, M_Codd_eight⟩,
    ⟨code7_main, code7_main_optimal.1, by rw [code7_main_optimal.2]; decide⟩,
    ⟨code8_c7, code8_c7_optimal.1, by rw [code8_c7_optimal.2]; decide⟩⟩

/-- An optimal linear triangle code is a complement of the space of subgraphs of every
balanced complete bipartite graph, and takes every pattern on the inside pairs. -/
theorem paper_complement {n : ℕ} {V : Submodule (ZMod 2) (Graph n)}
    (hopt : IsOptimalLinearTriangleCode V) {P : Fin n → Bool} (hbal : IsBalancedPart P) :
    IsCompl V (supportSubspace (crossEdges P)) ∧
    ∀ f : { e : UEdge n // e ∈ insideEdges P } → ZMod 2,
      ∃ G ∈ V, ∀ e : { e : UEdge n // e ∈ insideEdges P }, G e.1 = f e := by
  refine ⟨isCompl_crossSubspace_of_optimal hbal hopt, fun f => ?_⟩
  obtain ⟨G, hG, hf⟩ := insideProj_surjective_of_optimal hbal hopt f
  exact ⟨G, hG, fun e => by rw [← hf]; rfl⟩

/-- The orbit lemma; `min` of two subspaces is their intersection. -/
theorem paper_orbit {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {V : Submodule (ZMod 2) (Graph n)} (hopt : IsOptimalLinearTriangleCode V)
    (hV : IsGroupInvariant H V) {P : Fin n → Bool} (hbal : IsBalancedPart P)
    (hP : IsEdgeSetInvariant H (crossEdges P)) :
    Module.finrank (ZMod 2) (min V (fixedGraphs H) : Submodule (ZMod 2) (Graph n)) +
      orbitCount H (crossEdges P) = orbitCount H Finset.univ ∧
    ∀ S : Finset (UEdge n), IsEdgeSetInvariant H S →
      ¬ HasTriangle (fun e => if e ∈ S then 1 else 0) →
      orbitCount H S ≤ orbitCount H (crossEdges P) :=
  ⟨orbit_lemma_dim_fixed hopt hV hbal hP,
    fun _ hS htf => orbit_lemma_triangleFree_bound hopt hV hbal hP hS htf⟩

/-- Symmetries that no optimal linear triangle code has. -/
theorem paper_symmetry {n : ℕ} {V : Submodule (ZMod 2) (Graph n)}
    (hopt : IsOptimalLinearTriangleCode V) :
    (5 ≤ n → ∀ a b : Fin n, a ≠ b → ¬ IsPermInvariant (Equiv.swap a b) V) ∧
    (6 ≤ n → ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      ¬ IsPermInvariant (threeCycle a b c) V) ∧
    (7 ≤ n → n % 2 = 1 → ∀ a b c d : Fin n,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ IsPermInvariant (doubleTransposition a b c d) V) :=
  ⟨fun hn _ _ hab => no_transposition_invariant_optimal_code hn hab V hopt,
    fun hn _ _ _ hab hbc hac => no_threeCycle_invariant_optimal_code hn hab hbc hac V hopt,
    fun hn hodd _ _ _ _ hab hac had hbc hbd hcd =>
      no_doubleTransposition_odd hn hodd hab hac had hbc hbd hcd V hopt⟩

/-- Optimal linear triangle codes on seven vertices with symmetries of order 3, 5 and 6. -/
theorem paper_symmetric_seven :
    (∃ (π : Equiv.Perm (Fin 7)) (V : Submodule (ZMod 2) (Graph 7)),
      orderOf π = 3 ∧ IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V) ∧
    (∃ (π : Equiv.Perm (Fin 7)) (V : Submodule (ZMod 2) (Graph 7)),
      orderOf π = 5 ∧ IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V) ∧
    (∃ (π : Equiv.Perm (Fin 7)) (V : Submodule (ZMod 2) (Graph 7)),
      orderOf π = 6 ∧ IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V) :=
  ⟨⟨perm7_z3, code7_z3, orderOf_perm7_z3, code7_z3_optimal, code7_z3_invariant⟩,
    ⟨perm7_c5, code7_c5, orderOf_perm7_c5, code7_c5_optimal, code7_c5_invariant⟩,
    ⟨perm7_c6, code7_c6, orderOf_perm7_c6, code7_c6_optimal, code7_c6_invariant⟩⟩

/-- Two optimal linear triangle codes on eight vertices, invariant under the same permutation
of order 7, that no relabelling of the vertices identifies. -/
theorem paper_two_codes :
    ∃ (π : Equiv.Perm (Fin 8)) (V W : Submodule (ZMod 2) (Graph 8)),
      orderOf π = 7 ∧
      (IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V ∧ completeGraph 8 ∈ V ∧
        weightCount V 4 = 7) ∧
      (IsOptimalLinearTriangleCode W ∧ IsPermInvariant π W ∧ completeGraph 8 ∈ W ∧
        weightCount W 4 = 0) ∧
      ∀ σ : Equiv.Perm (Fin 8), permSubmodule σ V ≠ W :=
  ⟨perm8_c7, code8_c7, code8_t8, orderOf_perm8_c7,
    ⟨code8_c7_optimal, code8_c7_invariant, completeGraph_mem_code8_c7,
      by rw [weightCount_code8_c7 4]; rfl⟩,
    ⟨code8_t8_optimal, code8_t8_invariant, completeGraph_mem_code8_t8,
      weightCount_code8_t8_four⟩,
    non_uniqueness_optimal_linear_n8⟩

/-- An optimal linear triangle code on eight vertices with its full weight distribution. -/
theorem paper_weights :
    ∃ V : Submodule (ZMod 2) (Graph 8), IsOptimalLinearTriangleCode V ∧
      (∀ G ∈ V, Even (graphWeight G)) ∧
      weightCount V 0 = 1 ∧ weightCount V 2 = 0 ∧ weightCount V 4 = 7 ∧
      weightCount V 6 = 14 ∧ weightCount V 8 = 105 ∧ weightCount V 10 = 336 ∧
      weightCount V 12 = 847 ∧ weightCount V 14 = 1476 ∧ weightCount V 16 = 847 ∧
      weightCount V 18 = 336 ∧ weightCount V 20 = 105 ∧ weightCount V 22 = 14 ∧
      weightCount V 24 = 7 ∧ weightCount V 26 = 0 ∧ weightCount V 28 = 1 := by
  refine ⟨code8_c7, code8_c7_optimal, fun _ hG => code8_c7_all_even_weights hG, ?_⟩
  simp only [weightCount_code8_c7]
  decide

/-- Four vertices have six pairs. -/
theorem sanity_card_UEdge_four : Fintype.card (UEdge 4) = 6 := by
  rw [card_UEdge]; rfl

/-- The exponent of the bipartite bound at `n = 7`. -/
theorem sanity_exponent_seven : Nat.choose 7 2 - 7 ^ 2 / 4 = 9 := by decide

/-- The exponent of the bipartite bound at `n = 8`. -/
theorem sanity_exponent_eight : Nat.choose 8 2 - 8 ^ 2 / 4 = 12 := by decide

/-- The smallest case: two graphs on three vertices. -/
theorem sanity_M_K3_three : M_K3 3 = 2 := M_K3_three

end TriangleFreeCodeCap
