module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Palomar Challenge: Triangle Codes of Graphs: Exact Values on Seven and Eight Vertices, and the Dual Problem on n Vertices

Self-contained definitions of labeled simple graphs on `Fin n` as `UEdge n → ZMod 2`,
triangle and odd-cycle graph-difference codes (`M_K3`, `M_Codd`), dual triangle-free and
odd-cycle-free difference families (`D_K3`, `D_Codd`), linear triangle-free families
(`IsLinearTriangleFreeFamily`, `evenWeightSubspace`), triangle-independent subgraph counts
(`triIndepCount`), complete multipartite graphs (`IsCompleteMultipartite`, `parts`, `delVert`),
and vertex-permutation symmetries (`IsPermInvariant`, `IsGroupInvariant`, `orbitCount`,
`weightCount`), together with all 18 compared theorems (all 5 main theorems, all 12 Lean-proved
supporting lemmas/propositions including `paper_seven_types`, and the exact `n = 3` linear dual
classification) of the companion paper.

Scope, stated plainly:
* All 18 compared statements are unconditional (zero external hypotheses).
* Whether `M_{K_3}(n) = 2 ^ (C(n, 2) - floor(n^2/4))` holds for `n >= 9` remains open.
* This file contains the 18 expected Palomar challenge statement `sorry` placeholders; the
  proof-bearing files (`Solution.lean` and `TriangleFreeCodeCap/*.lean`) contain zero `sorry`
  and zero `native_decide`.
-/

@[expose] public section

namespace TriangleFreeCodeCapChallenge

/-- Unordered pairs of distinct vertices in `Fin n`. -/
abbrev UEdge (n : ℕ) := { e : Sym2 (Fin n) // ¬ e.IsDiag }

/-- Construct an unordered edge from two distinct vertices. -/
def mkEdge {n : ℕ} {u v : Fin n} (h : u ≠ v) : UEdge n :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- Labeled simple graphs on `Fin n` represented as `UEdge n → ZMod 2` (addition = XOR). -/
abbrev Graph (n : ℕ) := UEdge n → ZMod 2

/-- Edge indicator `G(u, v) ∈ ZMod 2`, `0` on the diagonal. -/
def edgeVal {n : ℕ} (G : Graph n) (u v : Fin n) : ZMod 2 :=
  if h : u = v then 0 else G (mkEdge h)

/-- Adjacency predicate in `G`. -/
def adj {n : ℕ} (G : Graph n) (u v : Fin n) : Prop :=
  edgeVal G u v = 1

instance instDecidableAdj {n : ℕ} (G : Graph n) (u v : Fin n) : Decidable (adj G u v) :=
  inferInstanceAs (Decidable (edgeVal G u v = 1))

theorem adj_symm_local {n : ℕ} {G : Graph n} {u v : Fin n} (h : adj G u v) : adj G v u :=
  if huv : u = v then huv ▸ h
  else
    have h1 : edgeVal G u v = G (mkEdge huv) := dite_eq_right_of_eq_false (eq_false huv)
    have h2 : edgeVal G v u = G (mkEdge (Ne.symm huv)) :=
      dite_eq_right_of_eq_false (eq_false (Ne.symm huv))
    have hswap : mkEdge (Ne.symm huv) = mkEdge huv := Subtype.ext (Sym2.eq_swap (a := v) (b := u))
    Eq.trans h2 (Eq.trans (congrArg G hswap) (Eq.trans h1.symm h))

/-- Complete graph `K_n`. -/
def completeGraph (n : ℕ) : Graph n := fun _ => 1

/-- Number of edges (Hamming weight) of `G`. -/
def graphWeight {n : ℕ} (G : Graph n) : ℕ :=
  (Finset.univ.filter (fun e : UEdge n => G e = 1)).card

/-- `G` contains a triangle `a < b < c`. -/
def HasTriangle {n : ℕ} (G : Graph n) : Prop :=
  ∃ a b c : Fin n, a < b ∧ b < c ∧ adj G a b ∧ adj G b c ∧ adj G a c

/-- `G` contains a simple odd cycle of length `2k + 3`. -/
def HasOddCycle {n : ℕ} (G : Graph n) : Prop :=
  ∃ (k : ℕ) (v : Fin (2 * k + 3) → Fin n),
    Function.Injective v ∧ ∀ i : Fin (2 * k + 3), adj G (v i) (v (i + 1))

/-- Whether an edge crosses the bipartition `P : Fin n → Bool`. -/
def isCrossEdge {n : ℕ} (P : Fin n → Bool) (e : UEdge n) : Bool :=
  Sym2.lift ⟨fun u v => P u != P v, fun u v =>
    Bool.casesOn (motive := fun a => (a != P v) = (P v != a)) (P u)
      (Bool.casesOn (motive := fun b => (false != b) = (b != false)) (P v) rfl rfl)
      (Bool.casesOn (motive := fun b => (true != b) = (b != true)) (P v) rfl rfl)⟩ e.1

/-- Cross edges `E_P` of a bipartition `P`. -/
def crossEdges {n : ℕ} (P : Fin n → Bool) : Finset (UEdge n) :=
  Finset.univ.filter (fun e => isCrossEdge P e = true)

/-- Inside edges of a bipartition `P`. -/
def insideEdges {n : ℕ} (P : Fin n → Bool) : Finset (UEdge n) :=
  Finset.univ.filter (fun e => isCrossEdge P e = false)

/-- Subspace of graphs supported on an edge set `S`. -/
def supportSubspace {n : ℕ} (S : Finset (UEdge n)) : Submodule (ZMod 2) (Graph n) where
  carrier := { G | ∀ e : UEdge n, e ∉ S → G e = 0 }
  add_mem' hG hH e he := Eq.trans (congrArg₂ (· + ·) (hG e he) (hH e he)) (add_zero 0)
  zero_mem' _ _ := rfl
  smul_mem' c _ hG e he := Eq.trans (congrArg (c • ·) (hG e he)) (smul_zero c)

/-- Balanced bipartition of `Fin n`: one side has `⌊n / 2⌋` vertices. -/
def IsBalancedPart {n : ℕ} (P : Fin n → Bool) : Prop :=
  (Finset.univ.filter (fun v : Fin n => P v = true)).card = n / 2 ∨
  (Finset.univ.filter (fun v : Fin n => P v = false)).card = n / 2

/-- A finite family of graphs is a triangle code if every pairwise difference has a triangle. -/
def IsTriangleCode {n : ℕ} (C : Finset (Graph n)) : Prop :=
  ∀ G ∈ C, ∀ H ∈ C, G ≠ H → HasTriangle (G + H)

/-- A finite family of graphs is an odd-cycle code if every pairwise difference has an odd cycle. -/
def IsOddCycleCode {n : ℕ} (C : Finset (Graph n)) : Prop :=
  ∀ G ∈ C, ∀ H ∈ C, G ≠ H → HasOddCycle (G + H)

/-- A linear triangle code: a `ZMod 2`-subspace whose nonzero members all contain a triangle. -/
def IsLinearTriangleCode {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) : Prop :=
  ∀ G ∈ V, G ≠ 0 → HasTriangle G

/-- An optimal linear triangle code attaining dimension `C(n, 2) - ⌊n^2 / 4⌋`. -/
def IsOptimalLinearTriangleCode {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) : Prop :=
  IsLinearTriangleCode V ∧ Module.finrank (ZMod 2) V = n.choose 2 - n ^ 2 / 4

/-- Finite set of elements of a subspace `V`. -/
noncomputable def submoduleFinset {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) : Finset (Graph n) :=
  letI := Classical.decPred (fun G : Graph n => G ∈ V)
  Finset.univ.filter (fun G => G ∈ V)

/-- Maximum size `M_{K_3}(n)` of a triangle code on `Fin n`. -/
noncomputable def M_K3 (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun C : Finset (Graph n) => IsTriangleCode C)
  (Finset.univ.filter (fun C : Finset (Graph n) => IsTriangleCode C)).sup Finset.card

/-- Maximum size `M_{C_odd}(n)` of an odd-cycle code on `Fin n`. -/
noncomputable def M_Codd (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun C : Finset (Graph n) => IsOddCycleCode C)
  (Finset.univ.filter (fun C : Finset (Graph n) => IsOddCycleCode C)).sup Finset.card

/-- Vertex permutation action on unordered edges. -/
def permUEdge {n : ℕ} (π : Equiv.Perm (Fin n)) (e : UEdge n) : UEdge n :=
  ⟨Sym2.map π e.1,
    @Sym2.ind (Fin n) (fun x => ¬ x.IsDiag → ¬ (Sym2.map π x).IsDiag)
      (fun _ _ hne hdiag => hne (Sym2.mk_isDiag_iff.mpr (π.injective (Sym2.mk_isDiag_iff.mp hdiag))))
      e.1 e.2⟩

/-- Left action of a vertex permutation on labeled graphs. -/
def permGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (G : Graph n) : Graph n :=
  fun e => G (permUEdge π⁻¹ e)

/-- Image of a linear code under a vertex permutation. -/
def permSubmodule {n : ℕ} (π : Equiv.Perm (Fin n)) (V : Submodule (ZMod 2) (Graph n)) :
    Submodule (ZMod 2) (Graph n) :=
  V.map ({ toFun := permGraph π, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
    Graph n →ₗ[ZMod 2] Graph n)

/-- Number of codewords in `V` of Hamming weight `w`. -/
noncomputable def weightCount {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) (w : ℕ) : ℕ :=
  ((submoduleFinset V).filter (fun G => graphWeight G = w)).card

/-- Invariance of a linear code under a single vertex permutation. -/
def IsPermInvariant {n : ℕ} (π : Equiv.Perm (Fin n)) (V : Submodule (ZMod 2) (Graph n)) : Prop :=
  ∀ G ∈ V, permGraph π G ∈ V

/-- Invariance of a linear code under a subgroup `H ≤ Sym(Fin n)`. -/
def IsGroupInvariant {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (V : Submodule (ZMod 2) (Graph n)) : Prop :=
  ∀ π ∈ H, IsPermInvariant π V

/-- Subspace `Fix(H)` of graphs fixed by every permutation in `H`. -/
def fixedGraphs {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) : Submodule (ZMod 2) (Graph n) where
  carrier := { G | ∀ π ∈ H, permGraph π G = G }
  add_mem' hG hH π hπ := congrArg₂ (· + ·) (hG π hπ) (hH π hπ)
  zero_mem' _ _ := rfl
  smul_mem' c _ hG π hπ := congrArg (c • ·) (hG π hπ)

/-- `H`-invariance of an edge set `S`. -/
def IsEdgeSetInvariant {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (S : Finset (UEdge n)) : Prop :=
  ∀ π ∈ H, ∀ e ∈ S, permUEdge π e ∈ S

/-- `H`-orbit of an edge `e`. -/
noncomputable def edgeOrbit {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (e : UEdge n) :
    Finset (UEdge n) :=
  letI := Classical.decPred (fun π : Equiv.Perm (Fin n) => π ∈ H)
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ∈ H)).image (fun π => permUEdge π e)

/-- Set of `H`-orbits intersecting `S`. -/
noncomputable def orbitSet {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (S : Finset (UEdge n)) :
    Finset (Finset (UEdge n)) :=
  S.image (edgeOrbit H)

/-- Number `orb_H(S)` of `H`-orbits in `S`. -/
noncomputable def orbitCount {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (S : Finset (UEdge n)) :
    ℕ :=
  (orbitSet H S).card

/-- The 3-cycle `(a b c)`. -/
def threeCycle {n : ℕ} (a b c : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap a b * Equiv.swap b c

/-- The double transposition `(a b)(c d)`. -/
def doubleTransposition {n : ℕ} (a b c d : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap a b * Equiv.swap c d

/-- A linear family of graphs none of whose members contains a triangle. -/
def IsLinearTriangleFreeFamily {n : ℕ} (S : Submodule (ZMod 2) (Graph n)) : Prop :=
  ∀ G ∈ S, ¬ HasTriangle G

/-- Linear parity functional `G ↦ ∑ e, G e`. -/
def edgeSumLin (n : ℕ) : Graph n →ₗ[ZMod 2] ZMod 2 where
  toFun G := ∑ e : UEdge n, G e
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' r G := (Finset.mul_sum Finset.univ G r).symm

/-- Subspace of even-weight graphs on `Fin n`. -/
def evenWeightSubspace (n : ℕ) : Submodule (ZMod 2) (Graph n) :=
  LinearMap.ker (edgeSumLin n)

/-- Dual triangle-free-difference family: no two distinct members differ by a graph with a triangle. -/
def IsTriangleFreeDiffFamily {n : ℕ} (F : Finset (Graph n)) : Prop :=
  ∀ G ∈ F, ∀ H ∈ F, G ≠ H → ¬ HasTriangle (G + H)

/-- Dual odd-cycle-free-difference family: no two distinct members differ by a graph with an odd cycle. -/
def IsOddCycleFreeDiffFamily {n : ℕ} (F : Finset (Graph n)) : Prop :=
  ∀ G ∈ F, ∀ H ∈ F, G ≠ H → ¬ HasOddCycle (G + H)

/-- Exact dual triangle capacity `D_{K_3}(n)`. -/
noncomputable def D_K3 (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun F : Finset (Graph n) => IsTriangleFreeDiffFamily F)
  (Finset.univ.filter (fun F : Finset (Graph n) => IsTriangleFreeDiffFamily F)).sup Finset.card

/-- Exact dual odd-cycle capacity `D_{C_odd}(n)`. -/
noncomputable def D_Codd (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun F : Finset (Graph n) => IsOddCycleFreeDiffFamily F)
  (Finset.univ.filter (fun F : Finset (Graph n) => IsOddCycleFreeDiffFamily F)).sup Finset.card

/-- Edgewise subgraph relation `S ⊆ G`. -/
def IsSubgraph {n : ℕ} (S G : Graph n) : Prop :=
  ∀ e : UEdge n, S e = 1 → G e = 1

/-- Triangle-independent subgraph: `S ⊆ G` containing at most one edge of every triangle of `G`. -/
def IsTriangleIndep {n : ℕ} (G S : Graph n) : Prop :=
  IsSubgraph S G ∧
  ∀ a b c : Fin n, adj G a b → adj G b c → adj G a c → ¬ (adj S a b ∧ adj S b c)

/-- The finite set `ℐ(G)` of all triangle-independent subgraphs of `G`. -/
noncomputable def triIndepFinset {n : ℕ} (G : Graph n) : Finset (Graph n) :=
  letI := Classical.decPred (IsTriangleIndep G)
  Finset.univ.filter (IsTriangleIndep G)

/-- The count `I(G) = |ℐ(G)|` of triangle-independent subgraphs of `G`. -/
noncomputable def triIndepCount {n : ℕ} (G : Graph n) : ℕ :=
  (triIndepFinset G).card

/-- Graph defined by a decidable symmetric relation on `Fin n`. -/
def graphOfRel {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hsym : ∀ x y : Fin n, R x y → R y x) : Graph n :=
  fun e => Sym2.lift ⟨fun x y => if R x y then 1 else 0,
    fun x y => if_congr ⟨hsym x y, hsym y x⟩ rfl rfl⟩ e.1

/-- Complete multipartite graph: non-adjacency is transitive. -/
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

/-- Vertex-deleted induced subgraph `G - v`. -/
def delVert {m : ℕ} (G : Graph (m + 1)) (v : Fin (m + 1)) : Graph m :=
  graphOfRel (fun i j => adj G (v.succAbove i) (v.succAbove j))
    (fun _ _ h => adj_symm_local h)

/-! ## Compared Theorems (All 18 Paper-Level Statements) -/

/-- Draft 3 Theorem `thm:values`: `M_{K_3}(7) = M_{C_odd}(7) = 512`,
`M_{K_3}(8) = M_{C_odd}(8) = 4096`, attained by linear triangle codes of dimensions 9 and 12. -/
theorem paper_values :
    (M_K3 7 = 512 ∧ M_Codd 7 = 512) ∧ (M_K3 8 = 4096 ∧ M_Codd 8 = 4096) ∧
    (∃ V : Submodule (ZMod 2) (Graph 7),
      IsLinearTriangleCode V ∧ Module.finrank (ZMod 2) V = 9) ∧
    (∃ V : Submodule (ZMod 2) (Graph 8),
      IsLinearTriangleCode V ∧ Module.finrank (ZMod 2) V = 12) := by
  sorry

/-- Draft 3 Theorem `thm:dual`: `D_{K_3}(n) = D_{C_odd}(n) = 2 ^ ⌊n^2 / 4⌋`
for every `n : ℕ`. -/
theorem paper_dual (n : ℕ) :
    D_K3 n = 2 ^ (n ^ 2 / 4) ∧ D_Codd n = 2 ^ (n ^ 2 / 4) := by
  sorry

/-- Draft 3 Theorem `thm:lindual`: every linear triangle-free graph family `S`
on `Fin n` satisfies `dim S ≤ ⌊n^2 / 4⌋`, and for `n ≠ 3` equality holds iff `S` is the family
of all subgraphs of a balanced complete bipartite graph. -/
theorem paper_lindual (n : ℕ) (S : Submodule (ZMod 2) (Graph n))
    (hS : IsLinearTriangleFreeFamily S) :
    Module.finrank (ZMod 2) S ≤ n ^ 2 / 4 ∧
    (n ≠ 3 → (Module.finrank (ZMod 2) S = n ^ 2 / 4 ↔
      ∃ P : Fin n → Bool, IsBalancedPart P ∧ S = supportSubspace (crossEdges P))) := by
  sorry

/-- Exact `n = 3` linear dual classification (Draft 3, Section `ssec:lindual`, the paragraph after the proof of `thm:lindual`): the four
2-dimensional linear triangle-free families on 3 vertices are the three balanced bipartite
subgraph spaces (subgraphs of the paths with two edges, each triangle-free of dimension 2) and
the distinct subspace `evenWeightSubspace 3`, and there are exactly four of them. -/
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
      IsLinearTriangleFreeFamily S ∧ Module.finrank (ZMod 2) S = 2}.ncard = 4 := by
  sorry

/-- Draft 3 Theorem `thm:symmetry`: no optimal linear triangle code is invariant
under a transposition (`n ≥ 5`), a 3-cycle (`n ≥ 6`), or a double transposition (odd `n ≥ 7`). -/
theorem paper_symmetry {n : ℕ} {V : Submodule (ZMod 2) (Graph n)}
    (hopt : IsOptimalLinearTriangleCode V) :
    (5 ≤ n → ∀ a b : Fin n, a ≠ b → ¬ IsPermInvariant (Equiv.swap a b) V) ∧
    (6 ≤ n → ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      ¬ IsPermInvariant (threeCycle a b c) V) ∧
    (7 ≤ n → n % 2 = 1 → ∀ a b c d : Fin n,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ IsPermInvariant (doubleTransposition a b c d) V) := by
  sorry

/-- Draft 3 Theorem `thm:twocodes`: two non-isomorphic optimal linear triangle codes
on 8 vertices sharing an order-7 symmetry and containing `K_8`, separated by weight-4 count. -/
theorem paper_two_codes :
    ∃ (π : Equiv.Perm (Fin 8)) (V W : Submodule (ZMod 2) (Graph 8)),
      orderOf π = 7 ∧
      (IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V ∧ completeGraph 8 ∈ V ∧
        weightCount V 4 = 7) ∧
      (IsOptimalLinearTriangleCode W ∧ IsPermInvariant π W ∧ completeGraph 8 ∈ W ∧
        weightCount W 4 = 0) ∧
      ∀ σ : Equiv.Perm (Fin 8), permSubmodule σ V ≠ W := by
  sorry

/-- Draft 3 Proposition `prop:upper`: general bipartite upper bound and equality
criterion from an optimal linear triangle code. -/
theorem paper_upper (n : ℕ) :
    M_K3 n ≤ M_Codd n ∧ M_Codd n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4) ∧
    ∀ V : Submodule (ZMod 2) (Graph n), IsOptimalLinearTriangleCode V →
      M_K3 n = 2 ^ (n.choose 2 - n ^ 2 / 4) ∧ M_Codd n = 2 ^ (n.choose 2 - n ^ 2 / 4) := by
  sorry

/-- Draft 3 Proposition `prop:small`: exact values at `n = 3, 4, 5, 6`. -/
theorem paper_small :
    (M_K3 3 = 2 ∧ M_Codd 3 = 2) ∧ (M_K3 4 = 4 ∧ M_Codd 4 = 4) ∧
    (M_K3 5 = 16 ∧ M_Codd 5 = 16) ∧ (M_K3 6 = 64 ∧ M_Codd 6 = 64) := by
  sorry

/-- Draft 3 Lemma `lem:compression`: `D_{K_3}(n) = max_G I(G)` for every `n : ℕ`. -/
theorem paper_compression (n : ℕ) :
    D_K3 n = Finset.univ.sup (triIndepCount (n := n)) := by
  sorry

/-- Draft 3 Lemma `lem:zykov`: some complete multipartite graph on `Fin n` attains
`max_G I(G)` for every `n : ℕ`. -/
theorem paper_zykov (n : ℕ) :
    ∃ G : Graph n, IsCompleteMultipartite G ∧
      ∀ H : Graph n, triIndepCount H ≤ triIndepCount G := by
  sorry

/-- Draft 3 Lemma `lem:deletion`: vertex deletion inequality for `I(G)` on any
complete multipartite graph `G` on `m + 1` vertices and any vertex `v`. -/
theorem paper_deletion {m : ℕ} {G : Graph (m + 1)} (hcm : IsCompleteMultipartite G)
    (v : Fin (m + 1)) :
    triIndepCount G ≤
      (1 + ∑ Q ∈ (parts G).erase (partOf G v), (2 ^ Q.card - 1)) * triIndepCount (delVert G v) := by
  sorry

/-- Draft 3 Corollary `cor:lemma1`: Alon et al. Lemma 1 equivalence for all `n` and
exact equality for `3 ≤ n ≤ 8`. -/
theorem paper_cor_lemma1 :
    (∀ n : ℕ,
      M_K3 n * D_K3 n ≤ 2 ^ n.choose 2 ∧
      M_Codd n * D_Codd n ≤ 2 ^ n.choose 2 ∧
      (M_K3 n * D_K3 n ≤ 2 ^ n.choose 2 ↔ M_K3 n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4)) ∧
      (M_Codd n * D_Codd n ≤ 2 ^ n.choose 2 ↔ M_Codd n ≤ 2 ^ (n.choose 2 - n ^ 2 / 4))) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 8 →
      M_K3 n * D_K3 n = 2 ^ n.choose 2 ∧ M_Codd n * D_Codd n = 2 ^ n.choose 2) := by
  sorry

/-- Draft 3 Lemma `lem:complement`: direct-sum complement and inside-edge
surjectivity for an optimal linear triangle code. -/
theorem paper_complement {n : ℕ} {V : Submodule (ZMod 2) (Graph n)}
    (hopt : IsOptimalLinearTriangleCode V) {P : Fin n → Bool} (hbal : IsBalancedPart P) :
    IsCompl V (supportSubspace (crossEdges P)) ∧
    ∀ f : { e : UEdge n // e ∈ insideEdges P } → ZMod 2,
      ∃ G ∈ V, ∀ e : { e : UEdge n // e ∈ insideEdges P }, G e.1 = f e := by
  sorry

/-- Draft 3 Lemma `lem:orbit`: fixed-space dimension identity and triangle-free
orbit bound for an `H`-invariant optimal linear triangle code. -/
theorem paper_orbit {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {V : Submodule (ZMod 2) (Graph n)} (hopt : IsOptimalLinearTriangleCode V)
    (hV : IsGroupInvariant H V) {P : Fin n → Bool} (hbal : IsBalancedPart P)
    (hP : IsEdgeSetInvariant H (crossEdges P)) :
    Module.finrank (ZMod 2) (min V (fixedGraphs H) : Submodule (ZMod 2) (Graph n)) +
      orbitCount H (crossEdges P) = orbitCount H Finset.univ ∧
    ∀ S : Finset (UEdge n), IsEdgeSetInvariant H S →
      ¬ HasTriangle (fun e => if e ∈ S then 1 else 0) →
      orbitCount H S ≤ orbitCount H (crossEdges P) := by
  sorry

/-- Draft 3 Proposition `prop:forbidden`: no optimal linear triangle code on 7
vertices is invariant under a permutation having a forbidden power. -/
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
  sorry

/-- Draft 3 Proposition `prop:sevensym`: optimal linear triangle codes on 7
vertices invariant under permutations of orders 3, 5, and 6. -/
theorem paper_symmetric_seven :
    (∃ (π : Equiv.Perm (Fin 7)) (V : Submodule (ZMod 2) (Graph 7)),
      orderOf π = 3 ∧ IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V) ∧
    (∃ (π : Equiv.Perm (Fin 7)) (V : Submodule (ZMod 2) (Graph 7)),
      orderOf π = 5 ∧ IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V) ∧
    (∃ (π : Equiv.Perm (Fin 7)) (V : Submodule (ZMod 2) (Graph 7)),
      orderOf π = 6 ∧ IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V) := by
  sorry

/-- Draft 3 Proposition `prop:weights` (existence form): some optimal linear triangle code
on 8 vertices that contains `K_8` and is invariant under some order-7 permutation `π` has
this exact even weight distribution. The compared theorem asserts existence only. -/
theorem paper_weights :
    ∃ (π : Equiv.Perm (Fin 8)) (V : Submodule (ZMod 2) (Graph 8)),
      orderOf π = 7 ∧ IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V ∧
      completeGraph 8 ∈ V ∧ (∀ G ∈ V, Even (graphWeight G)) ∧
      weightCount V 0 = 1 ∧ weightCount V 2 = 0 ∧ weightCount V 4 = 7 ∧
      weightCount V 6 = 14 ∧ weightCount V 8 = 105 ∧ weightCount V 10 = 336 ∧
      weightCount V 12 = 847 ∧ weightCount V 14 = 1476 ∧ weightCount V 16 = 847 ∧
      weightCount V 18 = 336 ∧ weightCount V 20 = 105 ∧ weightCount V 22 = 14 ∧
      weightCount V 24 = 7 ∧ weightCount V 26 = 0 ∧ weightCount V 28 = 1 := by
  sorry

/-- Proposition `prop:seventypes`: a permutation `π` of `Fin 7` leaves some optimal linear
triangle code on 7 vertices invariant if and only if its cycle type is `1^7`, `2^3 1`, `3^2 1`,
`5 1^2`, or `6 1` (in Mathlib's `Equiv.Perm.cycleType`, recording cycle lengths `≥ 2`:
`0`, `{2, 2, 2}`, `{3, 3}`, `{5}`, or `{6}`). -/
theorem paper_seven_types (π : Equiv.Perm (Fin 7)) :
    (∃ V : Submodule (ZMod 2) (Graph 7),
      IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V) ↔
    (π.cycleType = 0 ∨ π.cycleType = {2, 2, 2} ∨ π.cycleType = {3, 3} ∨
      π.cycleType = {5} ∨ π.cycleType = {6}) := by
  sorry

end TriangleFreeCodeCapChallenge
