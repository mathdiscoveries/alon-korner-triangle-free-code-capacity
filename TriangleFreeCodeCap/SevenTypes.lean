module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import TriangleFreeCodeCap.Basic
public import TriangleFreeCodeCap.SymmetryNoGo
public import TriangleFreeCodeCap.Witnesses
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Exact Classification of Permissible Cycle Types on Seven Vertices (`TriangleFreeCodeCap.SevenTypes`)

Unconditional pure-kernel Lean 4 proof of Proposition `prop:seventypes` (`paper_seven_types`):
a permutation `π : Equiv.Perm (Fin 7)` leaves some optimal linear triangle code on 7 vertices
invariant if and only if its cycle type is `1^7`, `2^3 1`, `3^2 1`, `5 1^2`, or `6 1`
(in Mathlib's `Equiv.Perm.cycleType`, recording cycle lengths `≥ 2`:
`0`, `{2, 2, 2}`, `{3, 3}`, `{5}`, or `{6}`).

## Proof Architecture (pure kernel, standard axioms only)

1. **Positive direction (`1^7, 2^3 1, 3^2 1, 5 1^2, 6 1`):**
   - Witnessed by `code7_main` (invariant under `1`), `code7_c6` (invariant under `perm7_c6 ^ 3`
     of cycle type `{2, 2, 2}` and `perm7_c6` of cycle type `{6}`), `code7_z3` (invariant under
     `perm7_z3` of cycle type `{3, 3}`), and `code7_c5` (invariant under `perm7_c5` of cycle
     type `{5}`), transported to every conjugate permutation via `exists_optimal_invariant_of_isConj`.
2. **Forbidden power exclusion (9 of 10 remaining cycle types):**
   - Every cycle type in `S_7` other than `{0, {2,2,2}, {3,3}, {5}, {6}, {7}}` has a power
     equal to a transposition, a 3-cycle, or a double transposition, excluded by
     `no_perm_with_forbidden_pow_n7`.
3. **7-cycle exclusion (`no_perm7_c7_invariant_optimal_code`):**
   - Decomposes `Graph 7 ≅ (F_2[x]/(x^7 - 1))^3` under the canonical 7-cycle `perm7_c7`
     via the three orthogonal idempotent projections
     `P0 = 1 + T + T^2 + T^3 + T^4 + T^5 + T^6`,
     `P1 = 1 + T + T^2 + T^4`,
     `P2 = 1 + T^3 + T^5 + T^6`
     into `W0 ⊕ W1 ⊕ W2` (`dim = 3 + 9 + 9 = 21`).
   - Any `perm7_c7`-invariant 9-dimensional code `V` decomposes as `V0 ⊕ V1 ⊕ V2`.
     Since `T` has no nonzero fixed vectors in `W1` or `W2`, every nonzero orbit in `V1` or `V2`
     has size `7`, forcing `7 ∣ (2 ^ dim V_i - 1)` and hence `dim V1, dim V2 ∈ {0, 3, 6, 9}`,
     so `dim V0 ∈ {0, 3}`.
   - `dim V0 = 3` forces the distance-1 7-cycle `C_7 ∈ V` (triangle-free).
   - `(dim V1, dim V2) ∈ {(9, 0), (0, 9)}` forces a nonzero pure distance-1 graph in `V`
     (triangle-free).
   - `(dim V1, dim V2) = (3, 6)` reduces to `(6, 3)` by conjugating `V` with the vertex
     reflection `i ↦ -i (mod 7)`, which swaps `P1` and `P2`.
   - For `(6, 3)`, `V1` is a 2-dimensional `F_8`-subspace of `F_8^3` (uniquely cut out by a
     canonical normal vector `n ∈ PG(2, F_8)`, 73 possibilities) and `V2` contains a canonical
     line `l ∈ PG(2, F_8)` (73 possibilities): 49 planes already contain a triangle-free
     nonzero graph, 7 lines are already triangle-free, and every one of the remaining
     `24 × 66 = 1,584` pairs `(n, l)` has an explicit triangle-free witness `v + l ∈ V`
     checked in pure Lean kernel (`decide +kernel`).
-/

@[expose] public section

namespace TriangleFreeCodeCap

/-- The canonical 7-cycle `(0 1 2 3 4 5 6)` on `Fin 7`. -/
def perm7_c7 : Equiv.Perm (Fin 7) where
  toFun := ![1, 2, 3, 4, 5, 6, 0]
  invFun := ![6, 0, 1, 2, 3, 4, 5]
  left_inv := by decide
  right_inv := by decide

end TriangleFreeCodeCap

end

namespace TriangleFreeCodeCap

open Finset

/-! ## Section 1: Concrete `F_8` Arithmetic and `Mask7` Representation -/

/-- Elements of `F_8` represented by 3-bit polynomials `a_0 + a_1 x + a_2 x^2`. -/
private inductive F8 where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7
  deriving DecidableEq

private abbrev Vec3 := F8 × F8 × F8

private def vecZero : Vec3 := (.c0, .c0, .c0)

/-- Flat 7-Boolean bitmask for one cyclic edge-distance orbit on `Fin 7`. -/
private structure Mask7 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  deriving DecidableEq

namespace F8

private def toFin8 : F8 → Fin 8
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3
  | .c4 => 4 | .c5 => 5 | .c6 => 6 | .c7 => 7

private def ofFin8 : Fin 8 → F8
  | ⟨0, _⟩ => .c0 | ⟨1, _⟩ => .c1 | ⟨2, _⟩ => .c2 | ⟨3, _⟩ => .c3
  | ⟨4, _⟩ => .c4 | ⟨5, _⟩ => .c5 | ⟨6, _⟩ => .c6 | ⟨7, _⟩ => .c7

private def equivFin8 : F8 ≃ Fin 8 where
  toFun := toFin8
  invFun := ofFin8
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by fin_cases x <;> rfl

private instance instFintypeF8 : Fintype F8 :=
  Fintype.ofEquiv (Fin 8) equivFin8.symm

private lemma card_F8 : Fintype.card F8 = 8 := by
  rw [Fintype.card_congr equivFin8, Fintype.card_fin]

private def add : F8 → F8 → F8
  | .c0, .c0 => .c0
  | .c0, .c1 => .c1
  | .c0, .c2 => .c2
  | .c0, .c3 => .c3
  | .c0, .c4 => .c4
  | .c0, .c5 => .c5
  | .c0, .c6 => .c6
  | .c0, .c7 => .c7
  | .c1, .c0 => .c1
  | .c1, .c1 => .c0
  | .c1, .c2 => .c3
  | .c1, .c3 => .c2
  | .c1, .c4 => .c5
  | .c1, .c5 => .c4
  | .c1, .c6 => .c7
  | .c1, .c7 => .c6
  | .c2, .c0 => .c2
  | .c2, .c1 => .c3
  | .c2, .c2 => .c0
  | .c2, .c3 => .c1
  | .c2, .c4 => .c6
  | .c2, .c5 => .c7
  | .c2, .c6 => .c4
  | .c2, .c7 => .c5
  | .c3, .c0 => .c3
  | .c3, .c1 => .c2
  | .c3, .c2 => .c1
  | .c3, .c3 => .c0
  | .c3, .c4 => .c7
  | .c3, .c5 => .c6
  | .c3, .c6 => .c5
  | .c3, .c7 => .c4
  | .c4, .c0 => .c4
  | .c4, .c1 => .c5
  | .c4, .c2 => .c6
  | .c4, .c3 => .c7
  | .c4, .c4 => .c0
  | .c4, .c5 => .c1
  | .c4, .c6 => .c2
  | .c4, .c7 => .c3
  | .c5, .c0 => .c5
  | .c5, .c1 => .c4
  | .c5, .c2 => .c7
  | .c5, .c3 => .c6
  | .c5, .c4 => .c1
  | .c5, .c5 => .c0
  | .c5, .c6 => .c3
  | .c5, .c7 => .c2
  | .c6, .c0 => .c6
  | .c6, .c1 => .c7
  | .c6, .c2 => .c4
  | .c6, .c3 => .c5
  | .c6, .c4 => .c2
  | .c6, .c5 => .c3
  | .c6, .c6 => .c0
  | .c6, .c7 => .c1
  | .c7, .c0 => .c7
  | .c7, .c1 => .c6
  | .c7, .c2 => .c5
  | .c7, .c3 => .c4
  | .c7, .c4 => .c3
  | .c7, .c5 => .c2
  | .c7, .c6 => .c1
  | .c7, .c7 => .c0

private def mul1 : F8 → F8 → F8
  | .c0, .c0 => .c0
  | .c0, .c1 => .c0
  | .c0, .c2 => .c0
  | .c0, .c3 => .c0
  | .c0, .c4 => .c0
  | .c0, .c5 => .c0
  | .c0, .c6 => .c0
  | .c0, .c7 => .c0
  | .c1, .c0 => .c0
  | .c1, .c1 => .c1
  | .c1, .c2 => .c2
  | .c1, .c3 => .c3
  | .c1, .c4 => .c4
  | .c1, .c5 => .c5
  | .c1, .c6 => .c6
  | .c1, .c7 => .c7
  | .c2, .c0 => .c0
  | .c2, .c1 => .c2
  | .c2, .c2 => .c4
  | .c2, .c3 => .c6
  | .c2, .c4 => .c3
  | .c2, .c5 => .c1
  | .c2, .c6 => .c7
  | .c2, .c7 => .c5
  | .c3, .c0 => .c0
  | .c3, .c1 => .c3
  | .c3, .c2 => .c6
  | .c3, .c3 => .c5
  | .c3, .c4 => .c7
  | .c3, .c5 => .c4
  | .c3, .c6 => .c1
  | .c3, .c7 => .c2
  | .c4, .c0 => .c0
  | .c4, .c1 => .c4
  | .c4, .c2 => .c3
  | .c4, .c3 => .c7
  | .c4, .c4 => .c6
  | .c4, .c5 => .c2
  | .c4, .c6 => .c5
  | .c4, .c7 => .c1
  | .c5, .c0 => .c0
  | .c5, .c1 => .c5
  | .c5, .c2 => .c1
  | .c5, .c3 => .c4
  | .c5, .c4 => .c2
  | .c5, .c5 => .c7
  | .c5, .c6 => .c3
  | .c5, .c7 => .c6
  | .c6, .c0 => .c0
  | .c6, .c1 => .c6
  | .c6, .c2 => .c7
  | .c6, .c3 => .c1
  | .c6, .c4 => .c5
  | .c6, .c5 => .c3
  | .c6, .c6 => .c2
  | .c6, .c7 => .c4
  | .c7, .c0 => .c0
  | .c7, .c1 => .c7
  | .c7, .c2 => .c5
  | .c7, .c3 => .c2
  | .c7, .c4 => .c1
  | .c7, .c5 => .c6
  | .c7, .c6 => .c4
  | .c7, .c7 => .c3

private def mul2 : F8 → F8 → F8
  | .c0, .c0 => .c0
  | .c0, .c1 => .c0
  | .c0, .c2 => .c0
  | .c0, .c3 => .c0
  | .c0, .c4 => .c0
  | .c0, .c5 => .c0
  | .c0, .c6 => .c0
  | .c0, .c7 => .c0
  | .c1, .c0 => .c0
  | .c1, .c1 => .c1
  | .c1, .c2 => .c2
  | .c1, .c3 => .c3
  | .c1, .c4 => .c4
  | .c1, .c5 => .c5
  | .c1, .c6 => .c6
  | .c1, .c7 => .c7
  | .c2, .c0 => .c0
  | .c2, .c1 => .c2
  | .c2, .c2 => .c4
  | .c2, .c3 => .c6
  | .c2, .c4 => .c5
  | .c2, .c5 => .c7
  | .c2, .c6 => .c1
  | .c2, .c7 => .c3
  | .c3, .c0 => .c0
  | .c3, .c1 => .c3
  | .c3, .c2 => .c6
  | .c3, .c3 => .c5
  | .c3, .c4 => .c1
  | .c3, .c5 => .c2
  | .c3, .c6 => .c7
  | .c3, .c7 => .c4
  | .c4, .c0 => .c0
  | .c4, .c1 => .c4
  | .c4, .c2 => .c5
  | .c4, .c3 => .c1
  | .c4, .c4 => .c7
  | .c4, .c5 => .c3
  | .c4, .c6 => .c2
  | .c4, .c7 => .c6
  | .c5, .c0 => .c0
  | .c5, .c1 => .c5
  | .c5, .c2 => .c7
  | .c5, .c3 => .c2
  | .c5, .c4 => .c3
  | .c5, .c5 => .c6
  | .c5, .c6 => .c4
  | .c5, .c7 => .c1
  | .c6, .c0 => .c0
  | .c6, .c1 => .c6
  | .c6, .c2 => .c1
  | .c6, .c3 => .c7
  | .c6, .c4 => .c2
  | .c6, .c5 => .c4
  | .c6, .c6 => .c3
  | .c6, .c7 => .c5
  | .c7, .c0 => .c0
  | .c7, .c1 => .c7
  | .c7, .c2 => .c3
  | .c7, .c3 => .c4
  | .c7, .c4 => .c6
  | .c7, .c5 => .c1
  | .c7, .c6 => .c5
  | .c7, .c7 => .c2

private def inv1 : F8 → F8
  | .c0 => .c0
  | .c1 => .c1
  | .c2 => .c5
  | .c3 => .c6
  | .c4 => .c7
  | .c5 => .c2
  | .c6 => .c3
  | .c7 => .c4

private def inv2 : F8 → F8
  | .c0 => .c0
  | .c1 => .c1
  | .c2 => .c6
  | .c3 => .c4
  | .c4 => .c3
  | .c5 => .c7
  | .c6 => .c2
  | .c7 => .c5

private def mulX1 (a : F8) : F8 := mul1 .c2 a
private def mulX2 (a : F8) : F8 := mul2 .c2 a

private lemma fadd_comm (a b : F8) : add a b = add b a := by cases a <;> cases b <;> rfl
private lemma fadd_assoc (a b c : F8) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma fadd_zero (a : F8) : add a .c0 = a := by cases a <;> rfl
private lemma fzero_add (a : F8) : add .c0 a = a := by cases a <;> rfl
private lemma fadd_self (a : F8) : add a a = .c0 := by cases a <;> rfl
private lemma eq_of_add_eq_zero {a b : F8} (h : add a b = .c0) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private lemma mul1_comm (a b : F8) : mul1 a b = mul1 b a := by cases a <;> cases b <;> rfl
private lemma mul1_assoc (a b c : F8) : mul1 (mul1 a b) c = mul1 a (mul1 b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma mul1_one (a : F8) : mul1 a .c1 = a := by cases a <;> rfl
private lemma one_mul1 (a : F8) : mul1 .c1 a = a := by cases a <;> rfl
private lemma mul1_zero (a : F8) : mul1 a .c0 = .c0 := by cases a <;> rfl
private lemma zero_mul1 (a : F8) : mul1 .c0 a = .c0 := by cases a <;> rfl
private lemma mul1_add (a b c : F8) : mul1 a (add b c) = add (mul1 a b) (mul1 a c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma add_mul1 (a b c : F8) : mul1 (add a b) c = add (mul1 a c) (mul1 b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma mul1_inv1 {a : F8} (ha : a ≠ .c0) : mul1 a (inv1 a) = .c1 := by
  cases a <;> first | exact absurd rfl ha | rfl
private lemma inv1_mul1 {a : F8} (ha : a ≠ .c0) : mul1 (inv1 a) a = .c1 := by
  cases a <;> first | exact absurd rfl ha | rfl
private lemma mul1_eq_zero {a b : F8} (h : mul1 a b = .c0) : a = .c0 ∨ b = .c0 := by
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

private lemma mul2_comm (a b : F8) : mul2 a b = mul2 b a := by cases a <;> cases b <;> rfl
private lemma mul2_assoc (a b c : F8) : mul2 (mul2 a b) c = mul2 a (mul2 b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma mul2_one (a : F8) : mul2 a .c1 = a := by cases a <;> rfl
private lemma one_mul2 (a : F8) : mul2 .c1 a = a := by cases a <;> rfl
private lemma mul2_zero (a : F8) : mul2 a .c0 = .c0 := by cases a <;> rfl
private lemma zero_mul2 (a : F8) : mul2 .c0 a = .c0 := by cases a <;> rfl
private lemma mul2_add (a b c : F8) : mul2 a (add b c) = add (mul2 a b) (mul2 a c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma mul2_inv2 {a : F8} (ha : a ≠ .c0) : mul2 a (inv2 a) = .c1 := by
  cases a <;> first | exact absurd rfl ha | rfl
private lemma inv2_mul2 {a : F8} (ha : a ≠ .c0) : mul2 (inv2 a) a = .c1 := by
  cases a <;> first | exact absurd rfl ha | rfl

private lemma xor6_cancel (x y z : F8) :
    add (add (add x y) (add z x)) (add y z) = .c0 := by
  cases x <;> cases y <;> cases z <;> rfl

end F8

open F8

private def vecAdd (u v : Vec3) : Vec3 :=
  (add u.1 v.1, add u.2.1 v.2.1, add u.2.2 v.2.2)

private def smul1 (k : F8) (u : Vec3) : Vec3 :=
  (mul1 k u.1, mul1 k u.2.1, mul1 k u.2.2)

private def smul2 (k : F8) (u : Vec3) : Vec3 :=
  (mul2 k u.1, mul2 k u.2.1, mul2 k u.2.2)

private def dot1 (u v : Vec3) : F8 :=
  add (add (mul1 u.1 v.1) (mul1 u.2.1 v.2.1)) (mul1 u.2.2 v.2.2)

private def cross1 (a b : Vec3) : Vec3 :=
  (add (mul1 a.2.1 b.2.2) (mul1 a.2.2 b.2.1),
   add (mul1 a.2.2 b.1) (mul1 a.1 b.2.2),
   add (mul1 a.1 b.2.1) (mul1 a.2.1 b.1))

private def normScale1 (u : Vec3) : F8 :=
  if u.1 ≠ .c0 then inv1 u.1
  else if u.2.1 ≠ .c0 then inv1 u.2.1
  else inv1 u.2.2

private def normScale2 (u : Vec3) : F8 :=
  if u.1 ≠ .c0 then inv2 u.1
  else if u.2.1 ≠ .c0 then inv2 u.2.1
  else inv2 u.2.2

private def normalize1 (u : Vec3) : Vec3 := smul1 (normScale1 u) u
private def normalize2 (u : Vec3) : Vec3 := smul2 (normScale2 u) u

private lemma vecAdd_self (u : Vec3) : vecAdd u u = vecZero := by
  rcases u with ⟨a, b, c⟩
  simp [vecAdd, vecZero, fadd_self]

private lemma vecAdd_comm (u v : Vec3) : vecAdd u v = vecAdd v u := by
  rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩
  simp [vecAdd, fadd_comm]

private lemma vecAdd_assoc (u v w : Vec3) : vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩; rcases w with ⟨a3, b3, c3⟩
  simp [vecAdd, fadd_assoc]

private lemma vecAdd_zero (u : Vec3) : vecAdd u vecZero = u := by
  rcases u with ⟨a, b, c⟩; simp [vecAdd, vecZero, fadd_zero]

private lemma smul1_one (u : Vec3) : smul1 .c1 u = u := by
  rcases u with ⟨a, b, c⟩; simp [smul1, one_mul1]

private lemma smul1_zero (u : Vec3) : smul1 .c0 u = vecZero := by
  rcases u with ⟨a, b, c⟩; simp [smul1, vecZero, zero_mul1]

private lemma smul1_assoc (k m : F8) (u : Vec3) : smul1 k (smul1 m u) = smul1 (mul1 k m) u := by
  rcases u with ⟨a, b, c⟩; simp [smul1, mul1_assoc]

private lemma smul1_vecAdd (k : F8) (u v : Vec3) :
    smul1 k (vecAdd u v) = vecAdd (smul1 k u) (smul1 k v) := by
  rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩
  simp [smul1, vecAdd, mul1_add]

private lemma add_smul1 (k m : F8) (u : Vec3) :
    smul1 (add k m) u = vecAdd (smul1 k u) (smul1 m u) := by
  rcases u with ⟨a, b, c⟩; simp [smul1, vecAdd, add_mul1]

private lemma add_four_comm (a b c d : F8) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [fadd_assoc, ← fadd_assoc b c d, fadd_comm b c, fadd_assoc c b d, ← fadd_assoc]

private lemma dot1_vecAdd_right (n u v : Vec3) :
    dot1 n (vecAdd u v) = add (dot1 n u) (dot1 n v) := by
  rcases n with ⟨n1, n2, n3⟩; rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [dot1, vecAdd, mul1_add]
  rw [add_four_comm (mul1 n1 u1) (mul1 n1 v1) (mul1 n2 u2) (mul1 n2 v2),
    add_four_comm (add (mul1 n1 u1) (mul1 n2 u2)) (add (mul1 n1 v1) (mul1 n2 v2))
      (mul1 n3 u3) (mul1 n3 v3)]

private lemma dot1_smul1_right (n : Vec3) (k : F8) (u : Vec3) :
    dot1 n (smul1 k u) = mul1 k (dot1 n u) := by
  rcases n with ⟨n1, n2, n3⟩; rcases u with ⟨u1, u2, u3⟩
  simp only [dot1, smul1, mul1_add]
  have hr : ∀ x y : F8, mul1 x (mul1 k y) = mul1 k (mul1 x y) := by
    intro x y; rw [← mul1_assoc, mul1_comm x k, mul1_assoc]
  rw [hr, hr, hr]

private lemma dot1_smul1_left (k : F8) (n u : Vec3) :
    dot1 (smul1 k n) u = mul1 k (dot1 n u) := by
  rcases n with ⟨n1, n2, n3⟩; rcases u with ⟨u1, u2, u3⟩
  simp only [dot1, smul1, mul1_add, mul1_assoc]

private lemma dot1_cross1_left (a b : Vec3) : dot1 (cross1 a b) a = .c0 := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp only [dot1, cross1, add_mul1]
  have h1 : mul1 (mul1 a2 b3) a1 = mul1 (mul1 a1 a2) b3 := by
    rw [mul1_comm (mul1 a2 b3) a1, ← mul1_assoc]
  have h2 : mul1 (mul1 a3 b2) a1 = mul1 (mul1 a1 a3) b2 := by
    rw [mul1_comm (mul1 a3 b2) a1, ← mul1_assoc]
  have h3 : mul1 (mul1 a3 b1) a2 = mul1 (mul1 a2 a3) b1 := by
    rw [mul1_comm (mul1 a3 b1) a2, ← mul1_assoc]
  have h4 : mul1 (mul1 a1 b3) a2 = mul1 (mul1 a1 a2) b3 := by
    rw [mul1_assoc, mul1_comm b3 a2, ← mul1_assoc]
  have h5 : mul1 (mul1 a1 b2) a3 = mul1 (mul1 a1 a3) b2 := by
    rw [mul1_assoc, mul1_comm b2 a3, ← mul1_assoc]
  have h6 : mul1 (mul1 a2 b1) a3 = mul1 (mul1 a2 a3) b1 := by
    rw [mul1_assoc, mul1_comm b1 a3, ← mul1_assoc]
  rw [h1, h2, h3, h4, h5, h6]
  exact xor6_cancel _ _ _

private lemma dot1_cross1_right (a b : Vec3) : dot1 (cross1 a b) b = .c0 := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp only [dot1, cross1, add_mul1]
  have h1 : mul1 (mul1 a2 b3) b1 = mul1 (mul1 b1 b3) a2 := by
    rw [mul1_comm (mul1 a2 b3) b1, mul1_comm a2 b3, ← mul1_assoc]
  have h2 : mul1 (mul1 a3 b2) b1 = mul1 (mul1 b1 b2) a3 := by
    rw [mul1_comm (mul1 a3 b2) b1, mul1_comm a3 b2, ← mul1_assoc]
  have h3 : mul1 (mul1 a3 b1) b2 = mul1 (mul1 b1 b2) a3 := by
    rw [mul1_assoc, mul1_comm a3 (mul1 b1 b2)]
  have h4 : mul1 (mul1 a1 b3) b2 = mul1 (mul1 b2 b3) a1 := by
    rw [mul1_assoc, mul1_comm b3 b2, mul1_comm a1 (mul1 b2 b3)]
  have h5 : mul1 (mul1 a1 b2) b3 = mul1 (mul1 b2 b3) a1 := by
    rw [mul1_assoc, mul1_comm a1 (mul1 b2 b3)]
  have h6 : mul1 (mul1 a2 b1) b3 = mul1 (mul1 b1 b3) a2 := by
    rw [mul1_assoc, mul1_comm a2 (mul1 b1 b3)]
  rw [h1, h2, h3, h4, h5, h6]
  have h0 : ∀ x y z : F8, add (add (add x y) (add y z)) (add z x) = .c0 := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  exact h0 _ _ _

private lemma cross1_ne_zero_of_not_smul (a b : Vec3) (ha : a ≠ vecZero)
    (hnb : ∀ k : F8, b ≠ smul1 k a) : cross1 a b ≠ vecZero := by
  intro hcr
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  have hc1 : add (mul1 a2 b3) (mul1 a3 b2) = .c0 := congrArg Prod.fst hcr
  have hc2 : add (mul1 a3 b1) (mul1 a1 b3) = .c0 := congrArg (fun p => p.2.1) hcr
  have hc3 : add (mul1 a1 b2) (mul1 a2 b1) = .c0 := congrArg (fun p => p.2.2) hcr
  have hne : a1 ≠ .c0 ∨ a2 ≠ .c0 ∨ a3 ≠ .c0 := by
    by_contra hall; push Not at hall
    exact ha (by simp [vecZero, hall.1, hall.2.1, hall.2.2])
  rcases hne with ha1 | ha2 | ha3
  · apply hnb (mul1 b1 (inv1 a1))
    have e1 : mul1 (mul1 b1 (inv1 a1)) a1 = b1 := by
      rw [mul1_assoc, inv1_mul1 ha1, mul1_one]
    have e2 : mul1 (mul1 b1 (inv1 a1)) a2 = b2 := by
      have h := eq_of_add_eq_zero hc3
      calc mul1 (mul1 b1 (inv1 a1)) a2
          = mul1 (inv1 a1) (mul1 a2 b1) := by rw [mul1_comm b1 (inv1 a1), mul1_assoc, mul1_comm b1 a2]
        _ = mul1 (inv1 a1) (mul1 a1 b2) := by rw [← h]
        _ = b2 := by rw [← mul1_assoc, inv1_mul1 ha1, one_mul1]
    have e3 : mul1 (mul1 b1 (inv1 a1)) a3 = b3 := by
      have h := eq_of_add_eq_zero hc2
      calc mul1 (mul1 b1 (inv1 a1)) a3
          = mul1 (inv1 a1) (mul1 a3 b1) := by rw [mul1_comm b1 (inv1 a1), mul1_assoc, mul1_comm b1 a3]
        _ = mul1 (inv1 a1) (mul1 a1 b3) := by rw [h]
        _ = b3 := by rw [← mul1_assoc, inv1_mul1 ha1, one_mul1]
    simp only [smul1, e1, e2, e3]
  · apply hnb (mul1 b2 (inv1 a2))
    have e2 : mul1 (mul1 b2 (inv1 a2)) a2 = b2 := by
      rw [mul1_assoc, inv1_mul1 ha2, mul1_one]
    have e1 : mul1 (mul1 b2 (inv1 a2)) a1 = b1 := by
      have h := eq_of_add_eq_zero hc3
      calc mul1 (mul1 b2 (inv1 a2)) a1
          = mul1 (inv1 a2) (mul1 a1 b2) := by rw [mul1_comm b2 (inv1 a2), mul1_assoc, mul1_comm b2 a1]
        _ = mul1 (inv1 a2) (mul1 a2 b1) := by rw [h]
        _ = b1 := by rw [← mul1_assoc, inv1_mul1 ha2, one_mul1]
    have e3 : mul1 (mul1 b2 (inv1 a2)) a3 = b3 := by
      have h := eq_of_add_eq_zero hc1
      calc mul1 (mul1 b2 (inv1 a2)) a3
          = mul1 (inv1 a2) (mul1 a3 b2) := by rw [mul1_comm b2 (inv1 a2), mul1_assoc, mul1_comm b2 a3]
        _ = mul1 (inv1 a2) (mul1 a2 b3) := by rw [← h]
        _ = b3 := by rw [← mul1_assoc, inv1_mul1 ha2, one_mul1]
    simp only [smul1, e1, e2, e3]
  · apply hnb (mul1 b3 (inv1 a3))
    have e3 : mul1 (mul1 b3 (inv1 a3)) a3 = b3 := by
      rw [mul1_assoc, inv1_mul1 ha3, mul1_one]
    have e1 : mul1 (mul1 b3 (inv1 a3)) a1 = b1 := by
      have h := eq_of_add_eq_zero hc2
      calc mul1 (mul1 b3 (inv1 a3)) a1
          = mul1 (inv1 a3) (mul1 a1 b3) := by rw [mul1_comm b3 (inv1 a3), mul1_assoc, mul1_comm b3 a1]
        _ = mul1 (inv1 a3) (mul1 a3 b1) := by rw [← h]
        _ = b1 := by rw [← mul1_assoc, inv1_mul1 ha3, one_mul1]
    have e2 : mul1 (mul1 b3 (inv1 a3)) a2 = b2 := by
      have h := eq_of_add_eq_zero hc1
      calc mul1 (mul1 b3 (inv1 a3)) a2
          = mul1 (inv1 a3) (mul1 a2 b3) := by rw [mul1_comm b3 (inv1 a3), mul1_assoc, mul1_comm b3 a2]
        _ = mul1 (inv1 a3) (mul1 a3 b2) := by rw [h]
        _ = b2 := by rw [← mul1_assoc, inv1_mul1 ha3, one_mul1]
    simp only [smul1, e1, e2, e3]

private lemma normScale1_ne_zero {u : Vec3} (hu : u ≠ vecZero) : normScale1 u ≠ .c0 := by
  rcases u with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> first | exact absurd rfl hu | decide

private lemma normalize1_ne_zero {u : Vec3} (hu : u ≠ vecZero) : normalize1 u ≠ vecZero := by
  rcases u with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> first | exact absurd rfl hu | decide

private lemma normalize2_ne_zero {u : Vec3} (hu : u ≠ vecZero) : normalize2 u ≠ vecZero := by
  rcases u with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> first | exact absurd rfl hu | decide

private lemma mul1_inv1_cancel {a : F8} (ha : a ≠ .c0) (x : F8) :
    mul1 a (mul1 (inv1 a) x) = x := by
  rw [← mul1_assoc, mul1_inv1 ha, one_mul1]

private lemma inv1_mul1_cancel {a : F8} (ha : a ≠ .c0) (x : F8) :
    mul1 (inv1 a) (mul1 a x) = x := by
  rw [← mul1_assoc, inv1_mul1 ha, one_mul1]

private lemma add3_solve_left {x y z : F8} (h : add (add x y) z = .c0) : x = add y z := by
  cases x <;> cases y <;> cases z <;> first | rfl | cases h

private lemma add3_solve_mid {x y z : F8} (h : add (add x y) z = .c0) : y = add x z := by
  cases x <;> cases y <;> cases z <;> first | rfl | cases h

private lemma add3_solve_right {x y z : F8} (h : add (add x y) z = .c0) : z = add x y := by
  cases x <;> cases y <;> cases z <;> first | rfl | cases h

private lemma add3_cancel_left (x y : F8) : add (add (add x y) x) y = .c0 := by
  cases x <;> cases y <;> rfl

private lemma add3_cancel_mid (x y : F8) : add (add x (add x y)) y = .c0 := by
  cases x <;> cases y <;> rfl

private lemma card_plane1 (n : Vec3) (hn : n ≠ vecZero) :
    (Finset.univ.filter (fun v : Vec3 => dot1 n v = .c0)).card = 64 := by
  rcases n with ⟨n1, n2, n3⟩
  have hne : n1 ≠ .c0 ∨ n2 ≠ .c0 ∨ n3 ≠ .c0 := by
    by_contra hall; push Not at hall
    exact hn (by simp [vecZero, hall.1, hall.2.1, hall.2.2])
  have hcard_pair : (Finset.univ : Finset (F8 × F8)).card = 64 := by
    rw [Finset.card_univ, Fintype.card_prod, card_F8]
  rw [← hcard_pair]
  symm
  rcases hne with hn1 | hn2 | hn3
  · refine Finset.card_bij
      (fun p _ => (mul1 (inv1 n1) (add (mul1 n2 p.1) (mul1 n3 p.2)), p.1, p.2)) ?_ ?_ ?_
    · intro p _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show add (add (mul1 n1 (mul1 (inv1 n1) (add (mul1 n2 p.1) (mul1 n3 p.2))))
        (mul1 n2 p.1)) (mul1 n3 p.2) = .c0
      rw [mul1_inv1_cancel hn1]
      exact add3_cancel_left _ _
    · intro p1 _ p2 _ h
      have e1 := congrArg (fun q : Vec3 => q.2.1) h
      have e2 := congrArg (fun q : Vec3 => q.2.2) h
      exact Prod.ext e1 e2
    · rintro ⟨a, b, c⟩ hv
      have hv' : add (add (mul1 n1 a) (mul1 n2 b)) (mul1 n3 c) = .c0 :=
        (Finset.mem_filter.mp hv).2
      refine ⟨(b, c), Finset.mem_univ _, ?_⟩
      show (mul1 (inv1 n1) (add (mul1 n2 b) (mul1 n3 c)), b, c) = (a, b, c)
      rw [← add3_solve_left hv', inv1_mul1_cancel hn1]
  · refine Finset.card_bij
      (fun p _ => (p.1, mul1 (inv1 n2) (add (mul1 n1 p.1) (mul1 n3 p.2)), p.2)) ?_ ?_ ?_
    · intro p _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show add (add (mul1 n1 p.1) (mul1 n2 (mul1 (inv1 n2) (add (mul1 n1 p.1) (mul1 n3 p.2)))))
        (mul1 n3 p.2) = .c0
      rw [mul1_inv1_cancel hn2]
      exact add3_cancel_mid _ _
    · intro p1 _ p2 _ h
      have e1 := congrArg (fun q : Vec3 => q.1) h
      have e2 := congrArg (fun q : Vec3 => q.2.2) h
      exact Prod.ext e1 e2
    · rintro ⟨a, b, c⟩ hv
      have hv' : add (add (mul1 n1 a) (mul1 n2 b)) (mul1 n3 c) = .c0 :=
        (Finset.mem_filter.mp hv).2
      refine ⟨(a, c), Finset.mem_univ _, ?_⟩
      show (a, mul1 (inv1 n2) (add (mul1 n1 a) (mul1 n3 c)), c) = (a, b, c)
      rw [← add3_solve_mid hv', inv1_mul1_cancel hn2]
  · refine Finset.card_bij
      (fun p _ => (p.1, p.2, mul1 (inv1 n3) (add (mul1 n1 p.1) (mul1 n2 p.2)))) ?_ ?_ ?_
    · intro p _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show add (add (mul1 n1 p.1) (mul1 n2 p.2))
        (mul1 n3 (mul1 (inv1 n3) (add (mul1 n1 p.1) (mul1 n2 p.2)))) = .c0
      rw [mul1_inv1_cancel hn3]
      exact fadd_self _
    · intro p1 _ p2 _ h
      have e1 := congrArg (fun q : Vec3 => q.1) h
      have e2 := congrArg (fun q : Vec3 => q.2.1) h
      exact Prod.ext e1 e2
    · rintro ⟨a, b, c⟩ hv
      have hv' : add (add (mul1 n1 a) (mul1 n2 b)) (mul1 n3 c) = .c0 :=
        (Finset.mem_filter.mp hv).2
      refine ⟨(a, b), Finset.mem_univ _, ?_⟩
      show (a, b, mul1 (inv1 n3) (add (mul1 n1 a) (mul1 n2 b))) = (a, b, c)
      rw [← add3_solve_right hv', inv1_mul1_cancel hn3]

/-! ## Section 2: `Mask7`, Idempotent Projections, and `Graph 7` Bijection -/

namespace Mask7

private def zero : Mask7 := ⟨false, false, false, false, false, false, false⟩
private def ones : Mask7 := ⟨true, true, true, true, true, true, true⟩

private def xor (x y : Mask7) : Mask7 :=
  ⟨Bool.xor x.b0 y.b0, Bool.xor x.b1 y.b1, Bool.xor x.b2 y.b2, Bool.xor x.b3 y.b3,
   Bool.xor x.b4 y.b4, Bool.xor x.b5 y.b5, Bool.xor x.b6 y.b6⟩

/-- Right cyclic shift on `Z/7Z`: `(shift m)_i = m_{i - 1}`, matching `permGraph perm7_c7`. -/
private def shift (m : Mask7) : Mask7 :=
  ⟨m.b6, m.b0, m.b1, m.b2, m.b3, m.b4, m.b5⟩

private def shift2 (m : Mask7) : Mask7 := m.shift.shift
private def shift3 (m : Mask7) : Mask7 := m.shift2.shift
private def shift4 (m : Mask7) : Mask7 := m.shift3.shift
private def shift5 (m : Mask7) : Mask7 := m.shift4.shift
private def shift6 (m : Mask7) : Mask7 := m.shift5.shift

private def proj0 (m : Mask7) : Mask7 :=
  xor (xor (xor m m.shift) (xor m.shift2 m.shift3)) (xor (xor m.shift4 m.shift5) m.shift6)

private def proj1 (m : Mask7) : Mask7 :=
  xor (xor m m.shift) (xor m.shift2 m.shift4)

private def proj2 (m : Mask7) : Mask7 :=
  xor (xor m m.shift3) (xor m.shift5 m.shift6)

private def get (m : Mask7) : Fin 7 → Bool
  | ⟨0, _⟩ => m.b0 | ⟨1, _⟩ => m.b1 | ⟨2, _⟩ => m.b2 | ⟨3, _⟩ => m.b3
  | ⟨4, _⟩ => m.b4 | ⟨5, _⟩ => m.b5 | ⟨6, _⟩ => m.b6

private lemma forall_mask7 (P : Mask7 → Prop)
    (h : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, P ⟨b0, b1, b2, b3, b4, b5, b6⟩) :
    ∀ m : Mask7, P m := fun ⟨b0, b1, b2, b3, b4, b5, b6⟩ => h b0 b1 b2 b3 b4 b5 b6

private lemma proj0_xor_proj1_xor_proj2 :
    ∀ m : Mask7, xor (xor m.proj0 m.proj1) m.proj2 = m :=
  forall_mask7 _ (by decide)

private lemma proj0_proj0 : ∀ m : Mask7, m.proj0.proj0 = m.proj0 :=
  forall_mask7 _ (by decide)

private lemma proj1_proj1 : ∀ m : Mask7, m.proj1.proj1 = m.proj1 :=
  forall_mask7 _ (by decide)

private lemma proj2_proj2 : ∀ m : Mask7, m.proj2.proj2 = m.proj2 :=
  forall_mask7 _ (by decide)

private lemma proj0_proj1 : ∀ m : Mask7, m.proj1.proj0 = zero :=
  forall_mask7 _ (by decide)

private lemma proj0_proj2 : ∀ m : Mask7, m.proj2.proj0 = zero :=
  forall_mask7 _ (by decide)

private lemma proj1_proj0 : ∀ m : Mask7, m.proj0.proj1 = zero :=
  forall_mask7 _ (by decide)

private lemma proj1_proj2 : ∀ m : Mask7, m.proj2.proj1 = zero :=
  forall_mask7 _ (by decide)

private lemma proj2_proj0 : ∀ m : Mask7, m.proj0.proj2 = zero :=
  forall_mask7 _ (by decide)

private lemma proj2_proj1 : ∀ m : Mask7, m.proj1.proj2 = zero :=
  forall_mask7 _ (by decide)

private lemma proj0_eq_bool :
    ∀ m : Mask7, m.proj0 = zero ∨ m.proj0 = ones :=
  forall_mask7 _ (by decide)

private lemma zero_proj0 : zero.proj0 = zero := by decide
private lemma ones_proj0 : ones.proj0 = ones := by decide

private lemma proj1_shift_fix :
    ∀ m : Mask7, m.proj1.shift = m.proj1 → m.proj1 = zero :=
  forall_mask7 _ (by decide)

private lemma proj2_shift_fix :
    ∀ m : Mask7, m.proj2.shift = m.proj2 → m.proj2 = zero :=
  forall_mask7 _ (by decide)

end Mask7

private def mask1 : F8 → Mask7
  | .c0 => ⟨false, false, false, false, false, false, false⟩
  | .c1 => ⟨true, true, true, false, true, false, false⟩
  | .c2 => ⟨false, true, true, true, false, true, false⟩
  | .c3 => ⟨true, false, false, true, true, true, false⟩
  | .c4 => ⟨false, false, true, true, true, false, true⟩
  | .c5 => ⟨true, true, false, true, false, false, true⟩
  | .c6 => ⟨false, true, false, false, true, true, true⟩
  | .c7 => ⟨true, false, true, false, false, true, true⟩

private def mask2 : F8 → Mask7
  | .c0 => ⟨false, false, false, false, false, false, false⟩
  | .c1 => ⟨true, false, false, true, false, true, true⟩
  | .c2 => ⟨true, true, false, false, true, false, true⟩
  | .c3 => ⟨false, true, false, true, true, true, false⟩
  | .c4 => ⟨true, true, true, false, false, true, false⟩
  | .c5 => ⟨false, true, true, true, false, false, true⟩
  | .c6 => ⟨false, false, true, false, true, true, true⟩
  | .c7 => ⟨true, false, true, true, true, false, false⟩

private lemma proj1_eq_mask1 : ∀ m : Mask7, ∃ a : F8, m.proj1 = mask1 a :=
  Mask7.forall_mask7 _ (by decide)

private lemma proj2_eq_mask2 : ∀ m : Mask7, ∃ a : F8, m.proj2 = mask2 a :=
  Mask7.forall_mask7 _ (by decide)

private lemma mask1_proj1 (a : F8) : (mask1 a).proj1 = mask1 a := by cases a <;> decide
private lemma mask2_proj2 (a : F8) : (mask2 a).proj2 = mask2 a := by cases a <;> decide
private lemma mask1_zero : mask1 .c0 = Mask7.zero := rfl
private lemma mask2_zero : mask2 .c0 = Mask7.zero := rfl
private lemma mask1_xor (a b : F8) : Mask7.xor (mask1 a) (mask1 b) = mask1 (add a b) := by
  cases a <;> cases b <;> rfl
private lemma mask2_xor (a b : F8) : Mask7.xor (mask2 a) (mask2 b) = mask2 (add a b) := by
  cases a <;> cases b <;> rfl
private lemma mask1_shift (a : F8) : (mask1 a).shift = mask1 (mulX1 a) := by
  cases a <;> rfl
private lemma mask2_shift (a : F8) : (mask2 a).shift = mask2 (mulX2 a) := by
  cases a <;> rfl
private lemma mask1_injective : Function.Injective mask1 := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h
private lemma mask2_injective : Function.Injective mask2 := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-! ### Triangle predicate on three 7-bit orbit masks (all 35 = 5 × 7 triangles on `Fin 7`) -/

private def hasTri7 (m1 m2 m3 : Mask7) : Bool :=
  (m1.b0 && m1.b1 && m2.b0) || (m1.b1 && m1.b2 && m2.b1) || (m1.b2 && m1.b3 && m2.b2) ||
  (m1.b3 && m1.b4 && m2.b3) || (m1.b4 && m1.b5 && m2.b4) || (m1.b5 && m1.b6 && m2.b5) ||
  (m1.b6 && m1.b0 && m2.b6) ||
  (m1.b0 && m2.b1 && m3.b0) || (m1.b1 && m2.b2 && m3.b1) || (m1.b2 && m2.b3 && m3.b2) ||
  (m1.b3 && m2.b4 && m3.b3) || (m1.b4 && m2.b5 && m3.b4) || (m1.b5 && m2.b6 && m3.b5) ||
  (m1.b6 && m2.b0 && m3.b6) ||
  (m2.b0 && m1.b2 && m3.b0) || (m2.b1 && m1.b3 && m3.b1) || (m2.b2 && m1.b4 && m3.b2) ||
  (m2.b3 && m1.b5 && m3.b3) || (m2.b4 && m1.b6 && m3.b4) || (m2.b5 && m1.b0 && m3.b5) ||
  (m2.b6 && m1.b1 && m3.b6) ||
  (m1.b0 && m3.b1 && m3.b4) || (m1.b1 && m3.b2 && m3.b5) || (m1.b2 && m3.b3 && m3.b6) ||
  (m1.b3 && m3.b4 && m3.b0) || (m1.b4 && m3.b5 && m3.b1) || (m1.b5 && m3.b6 && m3.b2) ||
  (m1.b6 && m3.b0 && m3.b3) ||
  (m2.b0 && m2.b2 && m3.b4) || (m2.b1 && m2.b3 && m3.b5) || (m2.b2 && m2.b4 && m3.b6) ||
  (m2.b3 && m2.b5 && m3.b0) || (m2.b4 && m2.b6 && m3.b1) || (m2.b5 && m2.b0 && m3.b2) ||
  (m2.b6 && m2.b1 && m3.b3)

private def edgeOfMasks (m1 m2 m3 : Mask7) (u v : Fin 7) : Bool :=
  match (v.val + 7 - u.val) % 7 with
  | 1 => m1.get u
  | 2 => m2.get u
  | 3 => m3.get u
  | 4 => m3.get v
  | 5 => m2.get v
  | 6 => m1.get v
  | _ => false

private lemma edgeOfMasks_symm (m1 m2 m3 : Mask7) (u v : Fin 7) :
    edgeOfMasks m1 m2 m3 u v = edgeOfMasks m1 m2 m3 v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma hasTri7_of_edgeOfMasks (m1 m2 m3 : Mask7) (a b c : Fin 7)
    (hab : a < b) (hbc : b < c)
    (h1 : edgeOfMasks m1 m2 m3 a b = true)
    (h2 : edgeOfMasks m1 m2 m3 b c = true)
    (h3 : edgeOfMasks m1 m2 m3 a c = true) :
    hasTri7 m1 m2 m3 = true := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals
    first
    | (exfalso; revert hab hbc; decide)
    | (simp only [edgeOfMasks, Mask7.get] at h1 h2 h3
       simp [hasTri7, h1, h2, h3])

private def masksToGraph (m1 m2 m3 : Mask7) : Graph 7 :=
  fun e => Sym2.lift ⟨fun u v => if edgeOfMasks m1 m2 m3 u v then (1 : ZMod 2) else 0,
    fun u v => congrArg (fun b : Bool => if b then (1 : ZMod 2) else 0)
      (edgeOfMasks_symm m1 m2 m3 u v)⟩ e.1

private lemma adj_masksToGraph_iff (m1 m2 m3 : Mask7) (u v : Fin 7) :
    adj (masksToGraph m1 m2 m3) u v ↔ edgeOfMasks m1 m2 m3 u v = true := by
  by_cases huv : u = v
  · subst huv
    have hf : edgeOfMasks m1 m2 m3 u u = false := by fin_cases u <;> rfl
    simp [adj_irrefl, hf]
  · rw [adj_iff_mkEdge _ huv]
    simp only [masksToGraph, mkEdge, Sym2.lift_mk]
    cases edgeOfMasks m1 m2 m3 u v <;> decide

private lemma not_hasTriangle_of_hasTri7_false {m1 m2 m3 : Mask7}
    (h : hasTri7 m1 m2 m3 = false) : ¬ HasTriangle (masksToGraph m1 m2 m3) := by
  rintro ⟨a, b, c, hab, hbc, h1, h2, h3⟩
  have ht := hasTri7_of_edgeOfMasks m1 m2 m3 a b c hab hbc
    ((adj_masksToGraph_iff m1 m2 m3 a b).mp h1)
    ((adj_masksToGraph_iff m1 m2 m3 b c).mp h2)
    ((adj_masksToGraph_iff m1 m2 m3 a c).mp h3)
  rw [h] at ht
  cases ht

private lemma ite_xor_zmod2 (a b : Bool) :
    (if Bool.xor a b then (1 : ZMod 2) else 0) =
    (if a then (1 : ZMod 2) else 0) + (if b then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> decide

private lemma masksToGraph_xor (m1 m2 m3 n1 n2 n3 : Mask7) :
    masksToGraph (Mask7.xor m1 n1) (Mask7.xor m2 n2) (Mask7.xor m3 n3) =
    masksToGraph m1 m2 m3 + masksToGraph n1 n2 n3 := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    change (if edgeOfMasks (Mask7.xor m1 n1) (Mask7.xor m2 n2) (Mask7.xor m3 n3) u v
            then (1 : ZMod 2) else 0) =
           (if edgeOfMasks m1 m2 m3 u v then (1 : ZMod 2) else 0) +
           (if edgeOfMasks n1 n2 n3 u v then (1 : ZMod 2) else 0)
    fin_cases u <;> fin_cases v
    all_goals first | rfl | exact ite_xor_zmod2 _ _

private lemma masksToGraph_zero :
    masksToGraph Mask7.zero Mask7.zero Mask7.zero = 0 := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    change (if edgeOfMasks Mask7.zero Mask7.zero Mask7.zero u v then (1 : ZMod 2) else 0) = 0
    fin_cases u <;> fin_cases v <;> rfl

private lemma permGraph_perm7_c7_masksToGraph (m1 m2 m3 : Mask7) :
    permGraph perm7_c7 (masksToGraph m1 m2 m3) =
    masksToGraph m1.shift m2.shift m3.shift := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    change (if edgeOfMasks m1 m2 m3 (perm7_c7⁻¹ u) (perm7_c7⁻¹ v) then (1 : ZMod 2) else 0) =
           (if edgeOfMasks m1.shift m2.shift m3.shift u v then (1 : ZMod 2) else 0)
    fin_cases u <;> fin_cases v <;> rfl

private def edgeBool (G : Graph 7) (u v : Fin 7) : Bool :=
  decide (adj G u v)

private def graphToMasks (G : Graph 7) : Mask7 × Mask7 × Mask7 :=
  (⟨edgeBool G 0 1, edgeBool G 1 2, edgeBool G 2 3, edgeBool G 3 4,
    edgeBool G 4 5, edgeBool G 5 6, edgeBool G 6 0⟩,
   ⟨edgeBool G 0 2, edgeBool G 1 3, edgeBool G 2 4, edgeBool G 3 5,
    edgeBool G 4 6, edgeBool G 5 0, edgeBool G 6 1⟩,
   ⟨edgeBool G 0 3, edgeBool G 1 4, edgeBool G 2 5, edgeBool G 3 6,
    edgeBool G 4 0, edgeBool G 5 1, edgeBool G 6 2⟩)

private lemma masksToGraph_graphToMasks (G : Graph 7) :
    let t := graphToMasks G
    masksToGraph t.1 t.2.1 t.2.2 = G := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    have hstep : ∀ (x y : Fin 7) (hxy : x ≠ y),
        (if edgeBool G x y then (1 : ZMod 2) else 0) = G (mkEdge hxy) := by
      intro x y hxy
      rcases zmod2_eq_zero_or_one (G (mkEdge hxy)) with h0 | h1
      · have hn : ¬ adj G x y := by rw [adj_iff_mkEdge G hxy, h0]; decide
        simp [edgeBool, hn, h0]
      · have hp : adj G x y := by rw [adj_iff_mkEdge G hxy]; exact h1
        simp [edgeBool, hp, h1]
    have hstep_symm : ∀ (x y : Fin 7) (hxy : x ≠ y),
        (if edgeBool G y x then (1 : ZMod 2) else 0) = G (mkEdge hxy) := by
      intro x y hxy
      rw [← mkEdge_symm hxy.symm]
      exact hstep y x hxy.symm
    change (if edgeOfMasks (graphToMasks G).1 (graphToMasks G).2.1 (graphToMasks G).2.2 u v
            then (1 : ZMod 2) else 0) = G (mkEdge huv)
    fin_cases u <;> fin_cases v
    all_goals
      first
      | exact absurd rfl huv
      | exact hstep _ _ huv
      | exact hstep_symm _ _ huv

private lemma edgeBool_masksToGraph (m1 m2 m3 : Mask7) (u v : Fin 7) :
    edgeBool (masksToGraph m1 m2 m3) u v = edgeOfMasks m1 m2 m3 u v := by
  unfold edgeBool
  cases h : edgeOfMasks m1 m2 m3 u v
  · exact decide_eq_false (fun ha => by
      rw [adj_masksToGraph_iff, h] at ha
      cases ha)
  · exact decide_eq_true ((adj_masksToGraph_iff m1 m2 m3 u v).mpr h)

private lemma graphToMasks_masksToGraph (m1 m2 m3 : Mask7) :
    graphToMasks (masksToGraph m1 m2 m3) = (m1, m2, m3) := by
  rcases m1 with ⟨a0, a1, a2, a3, a4, a5, a6⟩
  rcases m2 with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  rcases m3 with ⟨c0, c1, c2, c3, c4, c5, c6⟩
  simp only [graphToMasks, edgeBool_masksToGraph]
  rfl

private lemma masksToGraph_injective {m1 m2 m3 n1 n2 n3 : Mask7}
    (h : masksToGraph m1 m2 m3 = masksToGraph n1 n2 n3) :
    m1 = n1 ∧ m2 = n2 ∧ m3 = n3 := by
  have e := congrArg graphToMasks h
  rw [graphToMasks_masksToGraph, graphToMasks_masksToGraph] at e
  simp only [Prod.mk.injEq] at e
  exact e

/-! ## Section 3: Linear Projections `P0`, `P1`, `P2` and Direct-Sum Decomposition -/

private def T_lin : Graph 7 →ₗ[ZMod 2] Graph 7 := (permGraphLin perm7_c7).toLinearMap

private def T_pow (k : ℕ) : Graph 7 →ₗ[ZMod 2] Graph 7 :=
  (permGraphLin (perm7_c7 ^ k)).toLinearMap

private lemma perm7_c7_pow_seven : perm7_c7 ^ 7 = 1 := by
  ext x; fin_cases x <;> decide

private lemma T_pow_apply (k : ℕ) (G : Graph 7) :
    T_pow k G = permGraph (perm7_c7 ^ k) G := rfl

private lemma T_pow_succ (k : ℕ) (G : Graph 7) :
    T_pow (k + 1) G = permGraph perm7_c7 (T_pow k G) := by
  simp only [T_pow_apply, pow_succ', permGraph_mul]

private lemma T_pow_masksToGraph (m1 m2 m3 : Mask7) :
    T_pow 0 (masksToGraph m1 m2 m3) = masksToGraph m1 m2 m3 ∧
    T_pow 1 (masksToGraph m1 m2 m3) = masksToGraph m1.shift m2.shift m3.shift ∧
    T_pow 2 (masksToGraph m1 m2 m3) = masksToGraph m1.shift2 m2.shift2 m3.shift2 ∧
    T_pow 3 (masksToGraph m1 m2 m3) = masksToGraph m1.shift3 m2.shift3 m3.shift3 ∧
    T_pow 4 (masksToGraph m1 m2 m3) = masksToGraph m1.shift4 m2.shift4 m3.shift4 ∧
    T_pow 5 (masksToGraph m1 m2 m3) = masksToGraph m1.shift5 m2.shift5 m3.shift5 ∧
    T_pow 6 (masksToGraph m1 m2 m3) = masksToGraph m1.shift6 m2.shift6 m3.shift6 := by
  have h0 : T_pow 0 (masksToGraph m1 m2 m3) = masksToGraph m1 m2 m3 := by
    simp [T_pow_apply, permGraph_one]
  have h1 : T_pow 1 (masksToGraph m1 m2 m3) = masksToGraph m1.shift m2.shift m3.shift := by
    rw [T_pow_succ 0, h0, permGraph_perm7_c7_masksToGraph]
  have h2 : T_pow 2 (masksToGraph m1 m2 m3) = masksToGraph m1.shift2 m2.shift2 m3.shift2 := by
    rw [T_pow_succ 1, h1, permGraph_perm7_c7_masksToGraph]; rfl
  have h3 : T_pow 3 (masksToGraph m1 m2 m3) = masksToGraph m1.shift3 m2.shift3 m3.shift3 := by
    rw [T_pow_succ 2, h2, permGraph_perm7_c7_masksToGraph]; rfl
  have h4 : T_pow 4 (masksToGraph m1 m2 m3) = masksToGraph m1.shift4 m2.shift4 m3.shift4 := by
    rw [T_pow_succ 3, h3, permGraph_perm7_c7_masksToGraph]; rfl
  have h5 : T_pow 5 (masksToGraph m1 m2 m3) = masksToGraph m1.shift5 m2.shift5 m3.shift5 := by
    rw [T_pow_succ 4, h4, permGraph_perm7_c7_masksToGraph]; rfl
  have h6 : T_pow 6 (masksToGraph m1 m2 m3) = masksToGraph m1.shift6 m2.shift6 m3.shift6 := by
    rw [T_pow_succ 5, h5, permGraph_perm7_c7_masksToGraph]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private def P0 : Graph 7 →ₗ[ZMod 2] Graph 7 :=
  ((T_pow 0 + T_pow 1) + (T_pow 2 + T_pow 3)) + ((T_pow 4 + T_pow 5) + T_pow 6)

private def P1 : Graph 7 →ₗ[ZMod 2] Graph 7 :=
  (T_pow 0 + T_pow 1) + (T_pow 2 + T_pow 4)

private def P2 : Graph 7 →ₗ[ZMod 2] Graph 7 :=
  (T_pow 0 + T_pow 3) + (T_pow 5 + T_pow 6)

private lemma P0_masksToGraph (m1 m2 m3 : Mask7) :
    P0 (masksToGraph m1 m2 m3) = masksToGraph m1.proj0 m2.proj0 m3.proj0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := T_pow_masksToGraph m1 m2 m3
  simp only [P0, LinearMap.add_apply, h0, h1, h2, h3, h4, h5, h6, ← masksToGraph_xor]
  rfl

private lemma P1_masksToGraph (m1 m2 m3 : Mask7) :
    P1 (masksToGraph m1 m2 m3) = masksToGraph m1.proj1 m2.proj1 m3.proj1 := by
  obtain ⟨h0, h1, h2, _, h4, _, _⟩ := T_pow_masksToGraph m1 m2 m3
  simp only [P1, LinearMap.add_apply, h0, h1, h2, h4, ← masksToGraph_xor]
  rfl

private lemma P2_masksToGraph (m1 m2 m3 : Mask7) :
    P2 (masksToGraph m1 m2 m3) = masksToGraph m1.proj2 m2.proj2 m3.proj2 := by
  obtain ⟨h0, _, _, h3, _, h5, h6⟩ := T_pow_masksToGraph m1 m2 m3
  simp only [P2, LinearMap.add_apply, h0, h3, h5, h6, ← masksToGraph_xor]
  rfl

private lemma P_sum_id (G : Graph 7) : P0 G + P1 G + P2 G = G := by
  rw [← masksToGraph_graphToMasks G]
  rw [P0_masksToGraph, P1_masksToGraph, P2_masksToGraph, ← masksToGraph_xor, ← masksToGraph_xor,
    Mask7.proj0_xor_proj1_xor_proj2, Mask7.proj0_xor_proj1_xor_proj2,
    Mask7.proj0_xor_proj1_xor_proj2]

private lemma P0_P0 (G : Graph 7) : P0 (P0 G) = P0 G := by
  rw [← masksToGraph_graphToMasks G, P0_masksToGraph, P0_masksToGraph,
    Mask7.proj0_proj0, Mask7.proj0_proj0, Mask7.proj0_proj0]

private lemma P1_P1 (G : Graph 7) : P1 (P1 G) = P1 G := by
  rw [← masksToGraph_graphToMasks G, P1_masksToGraph, P1_masksToGraph,
    Mask7.proj1_proj1, Mask7.proj1_proj1, Mask7.proj1_proj1]

private lemma P2_P2 (G : Graph 7) : P2 (P2 G) = P2 G := by
  rw [← masksToGraph_graphToMasks G, P2_masksToGraph, P2_masksToGraph,
    Mask7.proj2_proj2, Mask7.proj2_proj2, Mask7.proj2_proj2]

private lemma P0_P1 (G : Graph 7) : P0 (P1 G) = 0 := by
  rw [← masksToGraph_graphToMasks G, P1_masksToGraph, P0_masksToGraph,
    Mask7.proj0_proj1, Mask7.proj0_proj1, Mask7.proj0_proj1, masksToGraph_zero]

private lemma P0_P2 (G : Graph 7) : P0 (P2 G) = 0 := by
  rw [← masksToGraph_graphToMasks G, P2_masksToGraph, P0_masksToGraph,
    Mask7.proj0_proj2, Mask7.proj0_proj2, Mask7.proj0_proj2, masksToGraph_zero]

private lemma P1_P0 (G : Graph 7) : P1 (P0 G) = 0 := by
  rw [← masksToGraph_graphToMasks G, P0_masksToGraph, P1_masksToGraph,
    Mask7.proj1_proj0, Mask7.proj1_proj0, Mask7.proj1_proj0, masksToGraph_zero]

private lemma P1_P2 (G : Graph 7) : P1 (P2 G) = 0 := by
  rw [← masksToGraph_graphToMasks G, P2_masksToGraph, P1_masksToGraph,
    Mask7.proj1_proj2, Mask7.proj1_proj2, Mask7.proj1_proj2, masksToGraph_zero]

private lemma P2_P0 (G : Graph 7) : P2 (P0 G) = 0 := by
  rw [← masksToGraph_graphToMasks G, P0_masksToGraph, P2_masksToGraph,
    Mask7.proj2_proj0, Mask7.proj2_proj0, Mask7.proj2_proj0, masksToGraph_zero]

private lemma P2_P1 (G : Graph 7) : P2 (P1 G) = 0 := by
  rw [← masksToGraph_graphToMasks G, P1_masksToGraph, P2_masksToGraph,
    Mask7.proj2_proj1, Mask7.proj2_proj1, Mask7.proj2_proj1, masksToGraph_zero]

private lemma P0_mem_of_inv {V : Submodule (ZMod 2) (Graph 7)}
    (hinv : IsPermInvariant perm7_c7 V) {G : Graph 7} (hG : G ∈ V) : P0 G ∈ V := by
  simp only [P0, LinearMap.add_apply, T_pow_apply]
  exact V.add_mem
    (V.add_mem (V.add_mem (isPermInvariant_pow hinv 0 G hG) (isPermInvariant_pow hinv 1 G hG))
               (V.add_mem (isPermInvariant_pow hinv 2 G hG) (isPermInvariant_pow hinv 3 G hG)))
    (V.add_mem (V.add_mem (isPermInvariant_pow hinv 4 G hG) (isPermInvariant_pow hinv 5 G hG))
               (isPermInvariant_pow hinv 6 G hG))

private lemma P1_mem_of_inv {V : Submodule (ZMod 2) (Graph 7)}
    (hinv : IsPermInvariant perm7_c7 V) {G : Graph 7} (hG : G ∈ V) : P1 G ∈ V := by
  simp only [P1, LinearMap.add_apply, T_pow_apply]
  exact V.add_mem
    (V.add_mem (isPermInvariant_pow hinv 0 G hG) (isPermInvariant_pow hinv 1 G hG))
    (V.add_mem (isPermInvariant_pow hinv 2 G hG) (isPermInvariant_pow hinv 4 G hG))

private lemma P2_mem_of_inv {V : Submodule (ZMod 2) (Graph 7)}
    (hinv : IsPermInvariant perm7_c7 V) {G : Graph 7} (hG : G ∈ V) : P2 G ∈ V := by
  simp only [P2, LinearMap.add_apply, T_pow_apply]
  exact V.add_mem
    (V.add_mem (isPermInvariant_pow hinv 0 G hG) (isPermInvariant_pow hinv 3 G hG))
    (V.add_mem (isPermInvariant_pow hinv 5 G hG) (isPermInvariant_pow hinv 6 G hG))

private def W0 : Submodule (ZMod 2) (Graph 7) := LinearMap.range P0
private def W1 : Submodule (ZMod 2) (Graph 7) := LinearMap.range P1
private def W2 : Submodule (ZMod 2) (Graph 7) := LinearMap.range P2

private lemma mem_W0_iff (G : Graph 7) : G ∈ W0 ↔ P0 G = G := by
  constructor
  · rintro ⟨H, rfl⟩; exact P0_P0 H
  · intro h; exact ⟨G, h⟩

private lemma mem_W1_iff (G : Graph 7) : G ∈ W1 ↔ P1 G = G := by
  constructor
  · rintro ⟨H, rfl⟩; exact P1_P1 H
  · intro h; exact ⟨G, h⟩

private lemma mem_W2_iff (G : Graph 7) : G ∈ W2 ↔ P2 G = G := by
  constructor
  · rintro ⟨H, rfl⟩; exact P2_P2 H
  · intro h; exact ⟨G, h⟩

private lemma W0_inf_W1_sup_W2 : W0 ⊓ (W1 ⊔ W2) = ⊥ := by
  rw [eq_bot_iff]
  intro G hG
  obtain ⟨h0, h12⟩ := Submodule.mem_inf.mp hG
  obtain ⟨G1, hG1, G2, hG2, rfl⟩ := Submodule.mem_sup.mp h12
  obtain ⟨H1, rfl⟩ := LinearMap.mem_range.mp hG1
  obtain ⟨H2, rfl⟩ := LinearMap.mem_range.mp hG2
  have hEq : P0 (P1 H1 + P2 H2) = P1 H1 + P2 H2 := (mem_W0_iff _).mp h0
  rw [map_add, P0_P1, P0_P2, add_zero] at hEq
  rw [Submodule.mem_bot]
  exact hEq.symm

private lemma W1_inf_W2 : W1 ⊓ W2 = ⊥ := by
  rw [eq_bot_iff]
  intro G hG
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hG
  obtain ⟨H2, rfl⟩ := LinearMap.mem_range.mp h2
  have hEq : P1 (P2 H2) = P2 H2 := (mem_W1_iff _).mp h1
  rw [P1_P2] at hEq
  rw [Submodule.mem_bot]
  exact hEq.symm

private lemma permGraph_c7_comm_pow (k : ℕ) (G : Graph 7) :
    permGraph perm7_c7 (permGraph (perm7_c7 ^ k) G) =
      permGraph (perm7_c7 ^ k) (permGraph perm7_c7 G) := by
  rw [← permGraph_mul, ← permGraph_mul, (Commute.self_pow perm7_c7 k).eq]

private lemma permGraph_comm_P1 (G : Graph 7) :
    permGraph perm7_c7 (P1 G) = P1 (permGraph perm7_c7 G) := by
  simp only [P1, LinearMap.add_apply, T_pow_apply, permGraph_add, permGraph_c7_comm_pow]

private lemma permGraph_comm_P2 (G : Graph 7) :
    permGraph perm7_c7 (P2 G) = P2 (permGraph perm7_c7 G) := by
  simp only [P2, LinearMap.add_apply, T_pow_apply, permGraph_add, permGraph_c7_comm_pow]

private lemma isPermInvariant_W1 : IsPermInvariant perm7_c7 W1 := by
  intro G hG
  obtain ⟨H, rfl⟩ := LinearMap.mem_range.mp hG
  exact LinearMap.mem_range.mpr ⟨permGraph perm7_c7 H, (permGraph_comm_P1 H).symm⟩

private lemma isPermInvariant_W2 : IsPermInvariant perm7_c7 W2 := by
  intro G hG
  obtain ⟨H, rfl⟩ := LinearMap.mem_range.mp hG
  exact LinearMap.mem_range.mpr ⟨permGraph perm7_c7 H, (permGraph_comm_P2 H).symm⟩

private lemma finrank_decomp {V : Submodule (ZMod 2) (Graph 7)}
    (hinv : IsPermInvariant perm7_c7 V) :
    Module.finrank (ZMod 2) V =
      Module.finrank (ZMod 2) (V ⊓ W0 : Submodule (ZMod 2) (Graph 7)) +
      Module.finrank (ZMod 2) (V ⊓ W1 : Submodule (ZMod 2) (Graph 7)) +
      Module.finrank (ZMod 2) (V ⊓ W2 : Submodule (ZMod 2) (Graph 7)) := by
  have hsup : (V ⊓ W0) ⊔ ((V ⊓ W1) ⊔ (V ⊓ W2)) = V := by
    apply le_antisymm
    · exact sup_le inf_le_left (sup_le inf_le_left inf_le_left)
    · intro G hG
      rw [← P_sum_id G, add_assoc]
      exact Submodule.add_mem_sup
        ⟨P0_mem_of_inv hinv hG, ⟨G, rfl⟩⟩
        (Submodule.add_mem_sup ⟨P1_mem_of_inv hinv hG, ⟨G, rfl⟩⟩
                               ⟨P2_mem_of_inv hinv hG, ⟨G, rfl⟩⟩)
  have hinf0 : (V ⊓ W0) ⊓ ((V ⊓ W1) ⊔ (V ⊓ W2)) = ⊥ := by
    rw [eq_bot_iff, ← W0_inf_W1_sup_W2]
    exact le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans (sup_le (inf_le_right.trans le_sup_left) (inf_le_right.trans le_sup_right)))
  have hinf12 : (V ⊓ W1) ⊓ (V ⊓ W2) = ⊥ := by
    rw [eq_bot_iff, ← W1_inf_W2]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ W0) ((V ⊓ W1) ⊔ (V ⊓ W2))
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ W1) (V ⊓ W2)
  rw [hsup, hinf0, finrank_bot, add_zero] at h1
  rw [hinf12, finrank_bot, add_zero] at h2
  omega

/-! ### Explicit bijections for `W0`, `W1`, `W2` and their dimensions `3, 9, 9` -/

private def embed0 (b : Bool × Bool × Bool) : Graph 7 :=
  masksToGraph (if b.1 then Mask7.ones else Mask7.zero)
               (if b.2.1 then Mask7.ones else Mask7.zero)
               (if b.2.2 then Mask7.ones else Mask7.zero)

private def embed1 (u : Vec3) : Graph 7 :=
  masksToGraph (mask1 u.1) (mask1 u.2.1) (mask1 u.2.2)

private def embed2 (u : Vec3) : Graph 7 :=
  masksToGraph (mask2 u.1) (mask2 u.2.1) (mask2 u.2.2)

private lemma embed0_mem_W0 (b : Bool × Bool × Bool) : embed0 b ∈ W0 := by
  rw [mem_W0_iff, embed0, P0_masksToGraph]
  cases b.1 <;> cases b.2.1 <;> cases b.2.2 <;> simp [Mask7.zero_proj0, Mask7.ones_proj0]

private lemma embed1_mem_W1 (u : Vec3) : embed1 u ∈ W1 := by
  rw [mem_W1_iff, embed1, P1_masksToGraph, mask1_proj1, mask1_proj1, mask1_proj1]

private lemma embed2_mem_W2 (u : Vec3) : embed2 u ∈ W2 := by
  rw [mem_W2_iff, embed2, P2_masksToGraph, mask2_proj2, mask2_proj2, mask2_proj2]

private lemma exists_embed0_of_mem_W0 {G : Graph 7} (hG : G ∈ W0) :
    ∃ b : Bool × Bool × Bool, embed0 b = G := by
  rw [mem_W0_iff] at hG
  rw [← hG, ← masksToGraph_graphToMasks G, P0_masksToGraph]
  rcases Mask7.proj0_eq_bool (graphToMasks G).1 with h1 | h1 <;>
  rcases Mask7.proj0_eq_bool (graphToMasks G).2.1 with h2 | h2 <;>
  rcases Mask7.proj0_eq_bool (graphToMasks G).2.2 with h3 | h3
  · exact ⟨(false, false, false), by simp [embed0, h1, h2, h3]⟩
  · exact ⟨(false, false, true), by simp [embed0, h1, h2, h3]⟩
  · exact ⟨(false, true, false), by simp [embed0, h1, h2, h3]⟩
  · exact ⟨(false, true, true), by simp [embed0, h1, h2, h3]⟩
  · exact ⟨(true, false, false), by simp [embed0, h1, h2, h3]⟩
  · exact ⟨(true, false, true), by simp [embed0, h1, h2, h3]⟩
  · exact ⟨(true, true, false), by simp [embed0, h1, h2, h3]⟩
  · exact ⟨(true, true, true), by simp [embed0, h1, h2, h3]⟩

private lemma exists_embed1_of_mem_W1 {G : Graph 7} (hG : G ∈ W1) :
    ∃ u : Vec3, embed1 u = G := by
  rw [mem_W1_iff] at hG
  rw [← hG, ← masksToGraph_graphToMasks G, P1_masksToGraph]
  obtain ⟨a, ha⟩ := proj1_eq_mask1 (graphToMasks G).1
  obtain ⟨b, hb⟩ := proj1_eq_mask1 (graphToMasks G).2.1
  obtain ⟨c, hc⟩ := proj1_eq_mask1 (graphToMasks G).2.2
  exact ⟨(a, b, c), by simp [embed1, ha, hb, hc]⟩

private lemma exists_embed2_of_mem_W2 {G : Graph 7} (hG : G ∈ W2) :
    ∃ u : Vec3, embed2 u = G := by
  rw [mem_W2_iff] at hG
  rw [← hG, ← masksToGraph_graphToMasks G, P2_masksToGraph]
  obtain ⟨a, ha⟩ := proj2_eq_mask2 (graphToMasks G).1
  obtain ⟨b, hb⟩ := proj2_eq_mask2 (graphToMasks G).2.1
  obtain ⟨c, hc⟩ := proj2_eq_mask2 (graphToMasks G).2.2
  exact ⟨(a, b, c), by simp [embed2, ha, hb, hc]⟩

private lemma embed0_injective : Function.Injective embed0 := by
  intro b1 b2 h
  obtain ⟨h1, h2, h3⟩ := masksToGraph_injective h
  rcases b1 with ⟨x1, y1, z1⟩; rcases b2 with ⟨x2, y2, z2⟩
  have hne : Mask7.ones ≠ Mask7.zero := by decide
  have hx : x1 = x2 := by cases x1 <;> cases x2 <;> first | rfl | exact absurd h1 hne | exact absurd h1.symm hne
  have hy : y1 = y2 := by cases y1 <;> cases y2 <;> first | rfl | exact absurd h2 hne | exact absurd h2.symm hne
  have hz : z1 = z2 := by cases z1 <;> cases z2 <;> first | rfl | exact absurd h3 hne | exact absurd h3.symm hne
  subst hx hy hz; rfl

private lemma embed1_injective : Function.Injective embed1 := by
  intro u v h
  obtain ⟨h1, h2, h3⟩ := masksToGraph_injective h
  exact Prod.ext (mask1_injective h1) (Prod.ext (mask1_injective h2) (mask1_injective h3))

private lemma embed2_injective : Function.Injective embed2 := by
  intro u v h
  obtain ⟨h1, h2, h3⟩ := masksToGraph_injective h
  exact Prod.ext (mask2_injective h1) (Prod.ext (mask2_injective h2) (mask2_injective h3))

private lemma embed1_vecAdd (u v : Vec3) : embed1 (vecAdd u v) = embed1 u + embed1 v := by
  simp only [embed1, vecAdd, ← mask1_xor, masksToGraph_xor]

private lemma embed2_vecAdd (u v : Vec3) : embed2 (vecAdd u v) = embed2 u + embed2 v := by
  simp only [embed2, vecAdd, ← mask2_xor, masksToGraph_xor]

private lemma embed1_zero : embed1 vecZero = 0 := by
  simp only [embed1, vecZero, mask1_zero, masksToGraph_zero]

private lemma embed2_zero : embed2 vecZero = 0 := by
  simp only [embed2, vecZero, mask2_zero, masksToGraph_zero]

private lemma permGraph_embed1 (u : Vec3) :
    permGraph perm7_c7 (embed1 u) = embed1 (smul1 .c2 u) := by
  simp only [embed1, permGraph_perm7_c7_masksToGraph, mask1_shift, smul1, mulX1]

private lemma permGraph_embed2 (u : Vec3) :
    permGraph perm7_c7 (embed2 u) = embed2 (smul2 .c2 u) := by
  simp only [embed2, permGraph_perm7_c7_masksToGraph, mask2_shift, smul2, mulX2]

private lemma embed1_smul1_mem {V : Submodule (ZMod 2) (Graph 7)}
    (hinv : IsPermInvariant perm7_c7 V) {u : Vec3} (hu : embed1 u ∈ V) (k : F8) :
    embed1 (smul1 k u) ∈ V := by
  have hT1 : embed1 (smul1 .c2 u) ∈ V := by
    rw [← permGraph_embed1]; exact hinv _ hu
  have hT2 : embed1 (smul1 .c4 u) ∈ V := by
    have h4 : smul1 .c4 u = smul1 .c2 (smul1 .c2 u) := by
      rw [smul1_assoc]; rfl
    rw [h4, ← permGraph_embed1]; exact hinv _ hT1
  cases k
  · rw [smul1_zero, embed1_zero]; exact V.zero_mem
  · rw [smul1_one]; exact hu
  · exact hT1
  · have h3 : smul1 .c3 u = vecAdd (smul1 .c1 u) (smul1 .c2 u) := by
      rw [← add_smul1]; rfl
    rw [h3, embed1_vecAdd, smul1_one]; exact V.add_mem hu hT1
  · exact hT2
  · have h5 : smul1 .c5 u = vecAdd (smul1 .c1 u) (smul1 .c4 u) := by
      rw [← add_smul1]; rfl
    rw [h5, embed1_vecAdd, smul1_one]; exact V.add_mem hu hT2
  · have h6 : smul1 .c6 u = vecAdd (smul1 .c2 u) (smul1 .c4 u) := by
      rw [← add_smul1]; rfl
    rw [h6, embed1_vecAdd]; exact V.add_mem hT1 hT2
  · have h7 : smul1 .c7 u = vecAdd (vecAdd (smul1 .c1 u) (smul1 .c2 u)) (smul1 .c4 u) := by
      rw [← add_smul1, ← add_smul1]; rfl
    rw [h7, embed1_vecAdd, embed1_vecAdd, smul1_one]; exact V.add_mem (V.add_mem hu hT1) hT2

private lemma embed2_smul2_mem {V : Submodule (ZMod 2) (Graph 7)}
    (hinv : IsPermInvariant perm7_c7 V) {u : Vec3} (hu : embed2 u ∈ V) (k : F8) :
    embed2 (smul2 k u) ∈ V := by
  have smul2_one : ∀ v : Vec3, smul2 .c1 v = v := fun ⟨a, b, c⟩ => by simp [smul2, one_mul2]
  have smul2_zero : ∀ v : Vec3, smul2 .c0 v = vecZero := fun ⟨a, b, c⟩ => by simp [smul2, vecZero, zero_mul2]
  have smul2_assoc : ∀ a b : F8, ∀ v : Vec3, smul2 a (smul2 b v) = smul2 (mul2 a b) v :=
    fun a b ⟨x, y, z⟩ => by simp [smul2, mul2_assoc]
  have add_smul2 : ∀ a b : F8, ∀ v : Vec3, smul2 (add a b) v = vecAdd (smul2 a v) (smul2 b v) := by
    intro a b ⟨x, y, z⟩
    have h : ∀ p q r : F8, mul2 (add p q) r = add (mul2 p r) (mul2 q r) := by
      intro p q r; rw [mul2_comm, mul2_add, mul2_comm r p, mul2_comm r q]
    simp [smul2, vecAdd, h]
  have hT1 : embed2 (smul2 .c2 u) ∈ V := by
    rw [← permGraph_embed2]; exact hinv _ hu
  have hT2 : embed2 (smul2 .c4 u) ∈ V := by
    have h4 : smul2 .c4 u = smul2 .c2 (smul2 .c2 u) := by rw [smul2_assoc]; rfl
    rw [h4, ← permGraph_embed2]; exact hinv _ hT1
  cases k
  · rw [smul2_zero, embed2_zero]; exact V.zero_mem
  · rw [smul2_one]; exact hu
  · exact hT1
  · have h3 : smul2 .c3 u = vecAdd (smul2 .c1 u) (smul2 .c2 u) := by rw [← add_smul2]; rfl
    rw [h3, embed2_vecAdd, smul2_one]; exact V.add_mem hu hT1
  · exact hT2
  · have h5 : smul2 .c5 u = vecAdd (smul2 .c1 u) (smul2 .c4 u) := by rw [← add_smul2]; rfl
    rw [h5, embed2_vecAdd, smul2_one]; exact V.add_mem hu hT2
  · have h6 : smul2 .c6 u = vecAdd (smul2 .c2 u) (smul2 .c4 u) := by rw [← add_smul2]; rfl
    rw [h6, embed2_vecAdd]; exact V.add_mem hT1 hT2
  · have h7 : smul2 .c7 u = vecAdd (vecAdd (smul2 .c1 u) (smul2 .c2 u)) (smul2 .c4 u) := by
      rw [← add_smul2, ← add_smul2]; rfl
    rw [h7, embed2_vecAdd, embed2_vecAdd, smul2_one]; exact V.add_mem (V.add_mem hu hT1) hT2

private lemma finrank_W0 : Module.finrank (ZMod 2) W0 = 3 := by
  have hcard : (submoduleFinset W0).card = 8 := by
    have hb : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
    rw [← hb]
    symm
    refine Finset.card_bij (fun b _ => embed0 b) ?_ ?_ ?_
    · intro b _; rw [mem_submoduleFinset]; exact embed0_mem_W0 b
    · intro _ _ _ _ h; exact embed0_injective h
    · intro G hG
      rw [mem_submoduleFinset] at hG
      obtain ⟨b, rfl⟩ := exists_embed0_of_mem_W0 hG
      exact ⟨b, Finset.mem_univ _, rfl⟩
  rw [card_submoduleFinset] at hcard
  exact Nat.pow_right_injective (by norm_num : 1 < 2) (hcard.trans (by norm_num : 8 = 2 ^ 3))

private lemma finrank_W1 : Module.finrank (ZMod 2) W1 = 9 := by
  have hcard : (submoduleFinset W1).card = 512 := by
    have hb : (Finset.univ : Finset Vec3).card = 512 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, card_F8]
    rw [← hb]
    symm
    refine Finset.card_bij (fun u _ => embed1 u) ?_ ?_ ?_
    · intro u _; rw [mem_submoduleFinset]; exact embed1_mem_W1 u
    · intro _ _ _ _ h; exact embed1_injective h
    · intro G hG
      rw [mem_submoduleFinset] at hG
      obtain ⟨u, rfl⟩ := exists_embed1_of_mem_W1 hG
      exact ⟨u, Finset.mem_univ _, rfl⟩
  rw [card_submoduleFinset] at hcard
  exact Nat.pow_right_injective (by norm_num : 1 < 2) (hcard.trans (by norm_num : 512 = 2 ^ 9))

private lemma finrank_W2 : Module.finrank (ZMod 2) W2 = 9 := by
  have hcard : (submoduleFinset W2).card = 512 := by
    have hb : (Finset.univ : Finset Vec3).card = 512 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, card_F8]
    rw [← hb]
    symm
    refine Finset.card_bij (fun u _ => embed2 u) ?_ ?_ ?_
    · intro u _; rw [mem_submoduleFinset]; exact embed2_mem_W2 u
    · intro _ _ _ _ h; exact embed2_injective h
    · intro G hG
      rw [mem_submoduleFinset] at hG
      obtain ⟨u, rfl⟩ := exists_embed2_of_mem_W2 hG
      exact ⟨u, Finset.mem_univ _, rfl⟩
  rw [card_submoduleFinset] at hcard
  exact Nat.pow_right_injective (by norm_num : 1 < 2) (hcard.trans (by norm_num : 512 = 2 ^ 9))

/-! ## Section 4: Orbit Divisibility `finrank ∈ {0, 3, 6, 9}` and Reflection Symmetry -/

private lemma permGraph_perm7_c7_mod (k : ℕ) (G : Graph 7) :
    permGraph (perm7_c7 ^ k) G = permGraph (perm7_c7 ^ (k % 7)) G := by
  have hpow : perm7_c7 ^ k = perm7_c7 ^ (k % 7) := by
    conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, perm7_c7_pow_seven, one_pow, one_mul]
  rw [hpow]

private lemma no_fixed_nonzero_in_W1 {G : Graph 7} (hG : G ∈ W1)
    (hfix : permGraph perm7_c7 G = G) : G = 0 := by
  rw [mem_W1_iff] at hG
  rw [← hG, ← masksToGraph_graphToMasks G, P1_masksToGraph] at hfix ⊢
  rw [permGraph_perm7_c7_masksToGraph] at hfix
  obtain ⟨h1, h2, h3⟩ := masksToGraph_injective hfix
  rw [Mask7.proj1_shift_fix _ h1, Mask7.proj1_shift_fix _ h2, Mask7.proj1_shift_fix _ h3,
    masksToGraph_zero]

private lemma no_fixed_nonzero_in_W2 {G : Graph 7} (hG : G ∈ W2)
    (hfix : permGraph perm7_c7 G = G) : G = 0 := by
  rw [mem_W2_iff] at hG
  rw [← hG, ← masksToGraph_graphToMasks G, P2_masksToGraph] at hfix ⊢
  rw [permGraph_perm7_c7_masksToGraph] at hfix
  obtain ⟨h1, h2, h3⟩ := masksToGraph_injective hfix
  rw [Mask7.proj2_shift_fix _ h1, Mask7.proj2_shift_fix _ h2, Mask7.proj2_shift_fix _ h3,
    masksToGraph_zero]

private def orbit7 (G : Graph 7) : Finset (Graph 7) :=
  (Finset.univ : Finset (Fin 7)).image (fun i => permGraph (perm7_c7 ^ i.val) G)

private lemma mem_orbit7 {G X : Graph 7} :
    X ∈ orbit7 G ↔ ∃ i : Fin 7, permGraph (perm7_c7 ^ i.val) G = X := by
  unfold orbit7
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

private lemma mem_orbit7_self (G : Graph 7) : G ∈ orbit7 G :=
  mem_orbit7.mpr ⟨⟨0, by norm_num⟩, by
    show permGraph (perm7_c7 ^ 0) G = G
    rw [pow_zero, permGraph_one]⟩

private lemma permGraph_inj (π : Equiv.Perm (Fin 7)) {G H : Graph 7}
    (h : permGraph π G = permGraph π H) : G = H := by
  rw [← permGraph_cancel_inv π G, h, permGraph_cancel_inv]

private lemma perm7_c7_pow_mod (a : ℕ) : perm7_c7 ^ a = perm7_c7 ^ (a % 7) := by
  conv_lhs => rw [← Nat.div_add_mod a 7, pow_add, pow_mul, perm7_c7_pow_seven, one_pow, one_mul]

private lemma perm7_c7_pow_eq_of_mod {m n : ℕ} (h : m % 7 = n % 7) :
    perm7_c7 ^ m = perm7_c7 ^ n := by
  rw [perm7_c7_pow_mod m, perm7_c7_pow_mod n, h]

private lemma orbit7_pow_fix {G : Graph 7} (hG0 : G ≠ 0)
    (hfix0 : permGraph perm7_c7 G = G → G = 0) :
    ∀ d : ℕ, 0 < d → d < 7 → permGraph (perm7_c7 ^ d) G ≠ G := by
  intro d hd0 hd7 heq
  have hiter : ∀ m : ℕ, permGraph (perm7_c7 ^ (d * m)) G = G := by
    intro m
    induction m with
    | zero => rw [Nat.mul_zero, pow_zero, permGraph_one]
    | succ m ih =>
      rw [Nat.mul_add, Nat.mul_one, pow_add, permGraph_mul, heq, ih]
  have key : ∀ m : ℕ, (d * m) % 7 = 1 → permGraph perm7_c7 G = G := by
    intro m hm
    have h := hiter m
    rw [perm7_c7_pow_mod, hm, pow_one] at h
    exact h
  have hfix : permGraph perm7_c7 G = G := by
    interval_cases d
    · exact key 1 (by norm_num)
    · exact key 4 (by norm_num)
    · exact key 5 (by norm_num)
    · exact key 2 (by norm_num)
    · exact key 3 (by norm_num)
    · exact key 6 (by norm_num)
  exact hG0 (hfix0 hfix)

private lemma orbit7_card {G : Graph 7} (hG0 : G ≠ 0)
    (hfix0 : permGraph perm7_c7 G = G → G = 0) : (orbit7 G).card = 7 := by
  have hpow_fix := orbit7_pow_fix hG0 hfix0
  unfold orbit7
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hij' : permGraph (perm7_c7 ^ i.val) G = permGraph (perm7_c7 ^ j.val) G := hij
    by_contra hne
    have hlt : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    rcases hlt with h | h
    · have hd : permGraph (perm7_c7 ^ (j.val - i.val)) G = G := by
        have hk : j.val = (j.val - i.val) + i.val := (Nat.sub_add_cancel (le_of_lt h)).symm
        have h1 : permGraph (perm7_c7 ^ i.val) (permGraph (perm7_c7 ^ (j.val - i.val)) G) =
                  permGraph (perm7_c7 ^ i.val) G := by
          rw [← permGraph_mul, ← pow_add, Nat.add_comm, ← hk, ← hij']
        exact permGraph_inj _ h1
      exact hpow_fix (j.val - i.val) (by omega) (by omega) hd
    · have hd : permGraph (perm7_c7 ^ (i.val - j.val)) G = G := by
        have hk : i.val = (i.val - j.val) + j.val := (Nat.sub_add_cancel (le_of_lt h)).symm
        have h1 : permGraph (perm7_c7 ^ j.val) (permGraph (perm7_c7 ^ (i.val - j.val)) G) =
                  permGraph (perm7_c7 ^ j.val) G := by
          rw [← permGraph_mul, ← pow_add, Nat.add_comm, ← hk, hij']
        exact permGraph_inj _ h1
      exact hpow_fix (i.val - j.val) (by omega) (by omega) hd

private lemma orbit7_eq_of_mem {G H X : Graph 7} (hG : X ∈ orbit7 G) (hH : X ∈ orbit7 H) :
    orbit7 G = orbit7 H := by
  obtain ⟨i, hi'⟩ := mem_orbit7.mp hG
  obtain ⟨j, hj'⟩ := mem_orbit7.mp hH
  have hilt := i.isLt
  have hjlt := j.isLt
  have hGH : H = permGraph (perm7_c7 ^ (i.val + 7 - j.val)) G := by
    have hmul : permGraph (perm7_c7 ^ j.val) (permGraph (perm7_c7 ^ (i.val + 7 - j.val)) G) =
                permGraph (perm7_c7 ^ j.val) H := by
      rw [← permGraph_mul, ← pow_add, hj', ← hi',
        perm7_c7_pow_eq_of_mod (m := j.val + (i.val + 7 - j.val)) (n := i.val) (by omega)]
    exact (permGraph_inj _ hmul).symm
  ext Y
  rw [mem_orbit7, mem_orbit7]
  constructor
  · rintro ⟨a, ha⟩
    have halt := a.isLt
    refine ⟨⟨(a.val + j.val + 7 - i.val) % 7, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    rw [← ha]
    show permGraph (perm7_c7 ^ ((a.val + j.val + 7 - i.val) % 7)) H =
      permGraph (perm7_c7 ^ a.val) G
    rw [hGH, ← permGraph_mul, ← pow_add,
      perm7_c7_pow_eq_of_mod (m := (a.val + j.val + 7 - i.val) % 7 + (i.val + 7 - j.val))
        (n := a.val) (by omega)]
  · rintro ⟨b, hb⟩
    have hblt := b.isLt
    refine ⟨⟨(b.val + i.val + 7 - j.val) % 7, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    rw [← hb]
    show permGraph (perm7_c7 ^ ((b.val + i.val + 7 - j.val) % 7)) G =
      permGraph (perm7_c7 ^ b.val) H
    rw [hGH, ← permGraph_mul, ← pow_add,
      perm7_c7_pow_eq_of_mod (m := b.val + (i.val + 7 - j.val))
        (n := (b.val + i.val + 7 - j.val) % 7) (by omega)]

private lemma seven_dvd_card_aux {U : Submodule (ZMod 2) (Graph 7)}
    (hinv : IsPermInvariant perm7_c7 U)
    (hnofix : ∀ G ∈ U, permGraph perm7_c7 G = G → G = 0)
    (S : Finset (Graph 7)) (hmemS : ∀ G : Graph 7, G ∈ S ↔ G ≠ 0 ∧ G ∈ U) :
    7 ∣ S.card := by
  have horb_sub : ∀ G ∈ S, orbit7 G ⊆ S := by
    intro G hG X hX
    obtain ⟨i, hi'⟩ := mem_orbit7.mp hX
    subst hi'
    obtain ⟨hG0, hGU⟩ := (hmemS G).mp hG
    refine (hmemS _).mpr ⟨?_, isPermInvariant_pow hinv i.val G hGU⟩
    intro h0
    exact hG0 (permGraph_inj (perm7_c7 ^ i.val)
      (h0.trans (permGraph_zero (perm7_c7 ^ i.val)).symm))
  have hpart : S = (S.image orbit7).biUnion id := by
    ext G
    rw [Finset.mem_biUnion]
    constructor
    · intro hG
      exact ⟨orbit7 G, Finset.mem_image_of_mem orbit7 hG, mem_orbit7_self G⟩
    · rintro ⟨O, hO, hGO⟩
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hO
      exact horb_sub H hH hGO
  have hdisj : (S.image orbit7 : Set (Finset (Graph 7))).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    rw [Finset.mem_coe, Finset.mem_image] at hO1 hO2
    obtain ⟨G1, _, rfl⟩ := hO1
    obtain ⟨G2, _, rfl⟩ := hO2
    exact Finset.disjoint_left.mpr (fun X hX1 hX2 => hne (orbit7_eq_of_mem hX1 hX2))
  have hcard_S : S.card = (S.image orbit7).card * 7 := by
    calc S.card = ((S.image orbit7).biUnion id).card := by rw [← hpart]
      _ = ∑ O ∈ S.image orbit7, (id O).card := Finset.card_biUnion hdisj
      _ = ∑ _O ∈ S.image orbit7, 7 := Finset.sum_congr rfl (fun O hO => by
          obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hO
          obtain ⟨hG0, hGU⟩ := (hmemS G).mp hG
          exact orbit7_card hG0 (hnofix G hGU))
      _ = (S.image orbit7).card * 7 := by rw [Finset.sum_const, smul_eq_mul]
  exact Dvd.intro_left _ hcard_S.symm

private lemma seven_dvd_card_erase_zero {U : Submodule (ZMod 2) (Graph 7)}
    (hinv : IsPermInvariant perm7_c7 U)
    (hnofix : ∀ G ∈ U, permGraph perm7_c7 G = G → G = 0) :
    7 ∣ ((submoduleFinset U).erase 0).card :=
  seven_dvd_card_aux hinv hnofix _ (fun G => by rw [Finset.mem_erase, mem_submoduleFinset])

private lemma zero_mem_submoduleFinset' {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) :
    (0 : Graph n) ∈ submoduleFinset V := mem_submoduleFinset.mpr V.zero_mem

/-- Generic in `n`: instantiating at `n = 7` avoids a `whnf` blow-up when elaborating
`0 ∈ submoduleFinset U` directly over `Graph 7`. -/
private lemma card_submoduleFinset_erase_zero {n : ℕ} (V : Submodule (ZMod 2) (Graph n)) :
    ((submoduleFinset V).erase 0).card = 2 ^ Module.finrank (ZMod 2) V - 1 := by
  rw [Finset.card_erase_of_mem (zero_mem_submoduleFinset' V), card_submoduleFinset]

private lemma finrank_of_seven_dvd {k : ℕ} (hle : k ≤ 9) (hdvd : 7 ∣ 2 ^ k - 1) :
    k = 0 ∨ k = 3 ∨ k = 6 ∨ k = 9 := by
  interval_cases k <;> omega

private lemma finrank_mod_three_of_sub_W1 {U : Submodule (ZMod 2) (Graph 7)}
    (hsub : U ≤ W1) (hinv : IsPermInvariant perm7_c7 U) :
    Module.finrank (ZMod 2) U = 0 ∨ Module.finrank (ZMod 2) U = 3 ∨
    Module.finrank (ZMod 2) U = 6 ∨ Module.finrank (ZMod 2) U = 9 := by
  have hle : Module.finrank (ZMod 2) U ≤ 9 := by
    calc Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) W1 := Submodule.finrank_mono hsub
      _ = 9 := finrank_W1
  have hdvd := seven_dvd_card_erase_zero hinv (fun G hG => no_fixed_nonzero_in_W1 (hsub hG))
  rw [card_submoduleFinset_erase_zero U] at hdvd
  exact finrank_of_seven_dvd hle hdvd

private lemma finrank_mod_three_of_sub_W2 {U : Submodule (ZMod 2) (Graph 7)}
    (hsub : U ≤ W2) (hinv : IsPermInvariant perm7_c7 U) :
    Module.finrank (ZMod 2) U = 0 ∨ Module.finrank (ZMod 2) U = 3 ∨
    Module.finrank (ZMod 2) U = 6 ∨ Module.finrank (ZMod 2) U = 9 := by
  have hle : Module.finrank (ZMod 2) U ≤ 9 := by
    calc Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) W2 := Submodule.finrank_mono hsub
      _ = 9 := finrank_W2
  have hdvd := seven_dvd_card_erase_zero hinv (fun G hG => no_fixed_nonzero_in_W2 (hsub hG))
  rw [card_submoduleFinset_erase_zero U] at hdvd
  exact finrank_of_seven_dvd hle hdvd


/-- Vertex reflection `i ↦ -i (mod 7)` on `Fin 7`, conjugating `perm7_c7` to `perm7_c7⁻¹`
and swapping `W1` and `W2`. -/
private def refl7 : Equiv.Perm (Fin 7) where
  toFun := ![0, 6, 5, 4, 3, 2, 1]
  invFun := ![0, 6, 5, 4, 3, 2, 1]
  left_inv := by decide
  right_inv := by decide

private lemma permGraph_refl7_P1 (G : Graph 7) :
    permGraph refl7 (P1 G) = P2 (permGraph refl7 G) := by
  have h1 : refl7 * perm7_c7 ^ 1 = perm7_c7 ^ 6 * refl7 := by ext x; fin_cases x <;> decide
  have h2 : refl7 * perm7_c7 ^ 2 = perm7_c7 ^ 5 * refl7 := by ext x; fin_cases x <;> decide
  have h4 : refl7 * perm7_c7 ^ 4 = perm7_c7 ^ 3 * refl7 := by ext x; fin_cases x <;> decide
  have e0 : permGraph refl7 (permGraph (perm7_c7 ^ 0) G) =
      permGraph (perm7_c7 ^ 0) (permGraph refl7 G) := by
    rw [← permGraph_mul, ← permGraph_mul, pow_zero, mul_one, one_mul]
  have e1 : permGraph refl7 (permGraph (perm7_c7 ^ 1) G) =
      permGraph (perm7_c7 ^ 6) (permGraph refl7 G) := by
    rw [← permGraph_mul, ← permGraph_mul, h1]
  have e2 : permGraph refl7 (permGraph (perm7_c7 ^ 2) G) =
      permGraph (perm7_c7 ^ 5) (permGraph refl7 G) := by
    rw [← permGraph_mul, ← permGraph_mul, h2]
  have e4 : permGraph refl7 (permGraph (perm7_c7 ^ 4) G) =
      permGraph (perm7_c7 ^ 3) (permGraph refl7 G) := by
    rw [← permGraph_mul, ← permGraph_mul, h4]
  simp only [P1, P2, LinearMap.add_apply, T_pow_apply, permGraph_add]
  rw [e0, e1, e2, e4]
  abel

private lemma permGraph_refl7_P2 (G : Graph 7) :
    permGraph refl7 (P2 G) = P1 (permGraph refl7 G) := by
  have hinv : refl7 * refl7 = 1 := by ext x; fin_cases x <;> decide
  have h := congrArg (permGraph refl7) (permGraph_refl7_P1 (permGraph refl7 G))
  simp only [← permGraph_mul, hinv, permGraph_one] at h
  exact h.symm

/-! ## Section 5: Pure-Kernel Witness Elimination of `(dim V1, dim V2) = (6, 3)` -/

private def canon73 : List Vec3 := [
  (c1, c0, c0), (c1, c0, c1), (c1, c0, c2), (c1, c0, c3), (c1, c0, c4), (c1, c0, c5),
  (c1, c0, c6), (c1, c0, c7), (c1, c1, c0), (c1, c1, c1), (c1, c1, c2), (c1, c1, c3),
  (c1, c1, c4), (c1, c1, c5), (c1, c1, c6), (c1, c1, c7), (c1, c2, c0), (c1, c2, c1),
  (c1, c2, c2), (c1, c2, c3), (c1, c2, c4), (c1, c2, c5), (c1, c2, c6), (c1, c2, c7),
  (c1, c3, c0), (c1, c3, c1), (c1, c3, c2), (c1, c3, c3), (c1, c3, c4), (c1, c3, c5),
  (c1, c3, c6), (c1, c3, c7), (c1, c4, c0), (c1, c4, c1), (c1, c4, c2), (c1, c4, c3),
  (c1, c4, c4), (c1, c4, c5), (c1, c4, c6), (c1, c4, c7), (c1, c5, c0), (c1, c5, c1),
  (c1, c5, c2), (c1, c5, c3), (c1, c5, c4), (c1, c5, c5), (c1, c5, c6), (c1, c5, c7),
  (c1, c6, c0), (c1, c6, c1), (c1, c6, c2), (c1, c6, c3), (c1, c6, c4), (c1, c6, c5),
  (c1, c6, c6), (c1, c6, c7), (c1, c7, c0), (c1, c7, c1), (c1, c7, c2), (c1, c7, c3),
  (c1, c7, c4), (c1, c7, c5), (c1, c7, c6), (c1, c7, c7), (c0, c1, c0), (c0, c1, c1),
  (c0, c1, c2), (c0, c1, c3), (c0, c1, c4), (c0, c1, c5), (c0, c1, c6), (c0, c1, c7),
  (c0, c0, c1)
]

private def badPlanes49 : List (Vec3 × Vec3) := [
  ((c1, c0, c0), (c0, c0, c1)), ((c1, c0, c1), (c0, c1, c0)), ((c1, c0, c2), (c0, c1, c0)),
  ((c1, c0, c3), (c0, c1, c0)), ((c1, c0, c4), (c0, c1, c0)), ((c1, c0, c5), (c0, c1, c0)),
  ((c1, c0, c6), (c0, c1, c0)), ((c1, c0, c7), (c0, c1, c0)), ((c1, c1, c0), (c0, c0, c1)),
  ((c1, c1, c3), (c1, c4, c3)), ((c1, c1, c5), (c0, c1, c2)), ((c1, c1, c6), (c1, c0, c3)),
  ((c1, c2, c0), (c0, c0, c1)), ((c1, c2, c1), (c0, c1, c2)), ((c1, c2, c6), (c1, c0, c3)),
  ((c1, c2, c7), (c1, c4, c3)), ((c1, c3, c0), (c0, c0, c1)), ((c1, c3, c2), (c1, c4, c3)),
  ((c1, c3, c4), (c0, c1, c2)), ((c1, c3, c6), (c1, c0, c3)), ((c1, c4, c0), (c0, c0, c1)),
  ((c1, c4, c2), (c0, c1, c2)), ((c1, c4, c4), (c1, c4, c3)), ((c1, c4, c6), (c1, c0, c3)),
  ((c1, c5, c0), (c0, c0, c1)), ((c1, c5, c1), (c1, c4, c3)), ((c1, c5, c6), (c1, c0, c3)),
  ((c1, c5, c7), (c0, c1, c2)), ((c1, c6, c0), (c0, c0, c1)), ((c1, c6, c3), (c0, c1, c2)),
  ((c1, c6, c5), (c1, c4, c3)), ((c1, c6, c6), (c1, c0, c3)), ((c1, c7, c0), (c0, c0, c1)),
  ((c1, c7, c1), (c1, c4, c0)), ((c1, c7, c2), (c1, c4, c0)), ((c1, c7, c3), (c1, c4, c0)),
  ((c1, c7, c4), (c1, c4, c0)), ((c1, c7, c5), (c1, c4, c0)), ((c1, c7, c6), (c0, c1, c2)),
  ((c1, c7, c7), (c1, c4, c0)), ((c0, c1, c0), (c0, c0, c1)), ((c0, c1, c1), (c1, c0, c0)),
  ((c0, c1, c2), (c1, c0, c0)), ((c0, c1, c3), (c1, c0, c0)), ((c0, c1, c4), (c1, c0, c0)),
  ((c0, c1, c5), (c0, c1, c2)), ((c0, c1, c6), (c1, c0, c0)), ((c0, c1, c7), (c1, c0, c0)),
  ((c0, c0, c1), (c0, c1, c0))
]

private def badLines7 : List Vec3 := [
  (c1, c0, c0), (c1, c0, c4), (c1, c7, c0), (c1, c7, c4),
  (c0, c1, c0), (c0, c1, c3), (c0, c0, c1)
]

private def okLines66 : List Vec3 := [
  (c1, c0, c1), (c1, c0, c2), (c1, c0, c3), (c1, c0, c5), (c1, c0, c6), (c1, c0, c7),
  (c1, c1, c0), (c1, c1, c1), (c1, c1, c2), (c1, c1, c3), (c1, c1, c4), (c1, c1, c5),
  (c1, c1, c6), (c1, c1, c7), (c1, c2, c0), (c1, c2, c1), (c1, c2, c2), (c1, c2, c3),
  (c1, c2, c4), (c1, c2, c5), (c1, c2, c6), (c1, c2, c7), (c1, c3, c0), (c1, c3, c1),
  (c1, c3, c2), (c1, c3, c3), (c1, c3, c4), (c1, c3, c5), (c1, c3, c6), (c1, c3, c7),
  (c1, c4, c0), (c1, c4, c1), (c1, c4, c2), (c1, c4, c3), (c1, c4, c4), (c1, c4, c5),
  (c1, c4, c6), (c1, c4, c7), (c1, c5, c0), (c1, c5, c1), (c1, c5, c2), (c1, c5, c3),
  (c1, c5, c4), (c1, c5, c5), (c1, c5, c6), (c1, c5, c7), (c1, c6, c0), (c1, c6, c1),
  (c1, c6, c2), (c1, c6, c3), (c1, c6, c4), (c1, c6, c5), (c1, c6, c6), (c1, c6, c7),
  (c1, c7, c1), (c1, c7, c2), (c1, c7, c3), (c1, c7, c5), (c1, c7, c6), (c1, c7, c7),
  (c0, c1, c1), (c0, c1, c2), (c0, c1, c4), (c0, c1, c5), (c0, c1, c6), (c0, c1, c7)
]

private def pairTable24 : List (Vec3 × List Vec3) := [
  ((c1, c1, c1), [
      (c2, c0, c2), (c4, c0, c4), (c2, c0, c2), (c2, c0, c2), (c3, c5, c6), (c1, c0, c1),
      (c3, c3, c0), (c4, c7, c3), (c2, c7, c5), (c2, c7, c5), (c0, c7, c7), (c3, c6, c5),
      (c3, c5, c6), (c3, c7, c4), (c3, c3, c0), (c0, c5, c5), (c3, c5, c6), (c3, c5, c6),
      (c2, c5, c7), (c0, c5, c5), (c3, c1, c2), (c3, c0, c3), (c2, c2, c0), (c4, c3, c7),
      (c3, c5, c6), (c3, c6, c5), (c3, c4, c7), (c3, c6, c5), (c5, c2, c7), (c0, c3, c3),
      (c3, c2, c1), (c3, c1, c2), (c5, c1, c4), (c0, c2, c2), (c3, c2, c1), (c3, c1, c2),
      (c5, c1, c4), (c3, c2, c1), (c3, c3, c0), (c0, c5, c5), (c3, c2, c1), (c3, c0, c3),
      (c3, c4, c7), (c0, c5, c5), (c4, c2, c6), (c3, c2, c1), (c3, c3, c0), (c3, c4, c7),
      (c3, c2, c1), (c0, c6, c6), (c3, c4, c7), (c0, c6, c6), (c3, c7, c4), (c5, c7, c2),
      (c3, c1, c2), (c1, c4, c5), (c3, c0, c3), (c5, c0, c5), (c3, c1, c2), (c3, c2, c1),
      (c0, c2, c2), (c0, c5, c5), (c0, c5, c5), (c0, c2, c2), (c0, c3, c3), (c0, c3, c3)
  ]),
  ((c1, c1, c2), [
      (c3, c0, c4), (c1, c0, c5), (c3, c5, c3), (c1, c0, c5), (c2, c0, c1), (c2, c0, c1),
      (c3, c3, c0), (c3, c6, c7), (c0, c7, c6), (c3, c5, c3), (c5, c7, c1), (c3, c7, c2),
      (c0, c7, c6), (c3, c5, c3), (c3, c3, c0), (c7, c6, c5), (c2, c5, c6), (c3, c5, c3),
      (c0, c5, c7), (c5, c4, c5), (c4, c1, c7), (c3, c1, c1), (c2, c2, c0), (c3, c6, c7),
      (c3, c4, c6), (c5, c3, c3), (c3, c6, c7), (c4, c3, c6), (c0, c3, c4), (c3, c1, c1),
      (c3, c3, c0), (c3, c7, c2), (c3, c1, c1), (c3, c7, c2), (c0, c2, c1), (c3, c2, c5),
      (c3, c0, c4), (c2, c1, c4), (c3, c3, c0), (c0, c5, c7), (c3, c4, c6), (c3, c4, c6),
      (c3, c2, c5), (c0, c4, c2), (c3, c4, c6), (c3, c0, c4), (c3, c3, c0), (c0, c6, c3),
      (c0, c7, c6), (c3, c4, c6), (c3, c6, c7), (c3, c2, c5), (c0, c7, c6), (c0, c6, c3),
      (c1, c4, c7), (c2, c3, c5), (c5, c1, c2), (c2, c3, c5), (c3, c0, c4), (c3, c1, c1),
      (c0, c3, c4), (c0, c2, c1), (c0, c4, c2), (c0, c5, c7), (c0, c2, c1), (c0, c3, c4)
  ]),
  ((c1, c1, c4), [
      (c1, c0, c7), (c2, c0, c5), (c2, c0, c5), (c2, c0, c5), (c3, c0, c2), (c3, c7, c1),
      (c3, c3, c0), (c0, c7, c3), (c2, c7, c6), (c0, c7, c3), (c3, c7, c1), (c4, c7, c2),
      (c3, c5, c4), (c0, c7, c3), (c3, c3, c0), (c7, c0, c3), (c0, c5, c6), (c2, c5, c3),
      (c5, c6, c2), (c5, c3, c4), (c0, c5, c6), (c3, c5, c4), (c2, c2, c0), (c0, c2, c5),
      (c3, c6, c6), (c0, c3, c2), (c3, c6, c6), (c0, c2, c5), (c3, c5, c4), (c4, c3, c3),
      (c3, c3, c0), (c0, c2, c5), (c3, c6, c6), (c4, c7, c2), (c3, c1, c5), (c0, c2, c5),
      (c3, c2, c7), (c4, c0, c1), (c3, c2, c7), (c3, c2, c7), (c0, c5, c6), (c3, c4, c3),
      (c3, c2, c7), (c3, c1, c5), (c0, c5, c6), (c3, c4, c3), (c3, c3, c0), (c5, c7, c5),
      (c3, c6, c6), (c0, c7, c3), (c5, c4, c7), (c5, c6, c2), (c0, c6, c4), (c0, c7, c3),
      (c2, c3, c7), (c3, c1, c5), (c3, c4, c3), (c3, c1, c5), (c1, c4, c6), (c3, c1, c5),
      (c0, c2, c5), (c0, c3, c2), (c0, c3, c2), (c0, c2, c5), (c0, c5, c6), (c0, c4, c1)
  ]),
  ((c1, c1, c7), [
      (c2, c0, c3), (c3, c7, c6), (c2, c0, c3), (c1, c0, c4), (c1, c0, c4), (c1, c0, c4),
      (c3, c3, c0), (c5, c5, c0), (c3, c7, c6), (c3, c7, c6), (c0, c7, c1), (c2, c7, c2),
      (c0, c7, c1), (c3, c4, c1), (c3, c3, c0), (c3, c1, c3), (c3, c7, c6), (c3, c1, c3),
      (c3, c5, c5), (c0, c5, c2), (c2, c5, c1), (c2, c5, c1), (c2, c2, c0), (c0, c3, c7),
      (c5, c3, c5), (c0, c2, c3), (c3, c0, c7), (c3, c6, c2), (c3, c2, c4), (c0, c2, c3),
      (c3, c3, c0), (c2, c1, c7), (c3, c7, c6), (c0, c2, c3), (c2, c1, c7), (c3, c2, c4),
      (c3, c2, c4), (c0, c2, c3), (c0, c5, c2), (c5, c5, c0), (c3, c4, c1), (c5, c0, c2),
      (c3, c0, c7), (c4, c2, c5), (c3, c0, c7), (c3, c1, c3), (c3, c3, c0), (c4, c6, c3),
      (c0, c6, c5), (c3, c1, c3), (c5, c0, c2), (c3, c6, c2), (c3, c6, c2), (c3, c2, c4),
      (c3, c1, c3), (c5, c3, c5), (c1, c4, c2), (c5, c2, c1), (c3, c2, c4), (c2, c3, c4),
      (c0, c3, c7), (c0, c4, c6), (c0, c5, c2), (c0, c5, c2), (c0, c3, c7), (c0, c2, c3)
  ]),
  ((c1, c2, c2), [
      (c3, c0, c4), (c1, c0, c5), (c3, c2, c6), (c1, c0, c5), (c2, c0, c1), (c2, c0, c1),
      (c3, c3, c7), (c3, c3, c7), (c2, c7, c6), (c3, c7, c3), (c0, c7, c7), (c5, c2, c5),
      (c3, c0, c4), (c3, c5, c1), (c3, c4, c0), (c0, c5, c5), (c3, c1, c5), (c3, c1, c5),
      (c3, c3, c7), (c0, c5, c5), (c2, c5, c4), (c2, c5, c4), (c3, c4, c0), (c3, c3, c7),
      (c3, c2, c6), (c3, c6, c2), (c4, c3, c1), (c3, c6, c2), (c3, c3, c7), (c0, c3, c3),
      (c2, c1, c0), (c3, c7, c3), (c3, c2, c6), (c0, c2, c2), (c3, c1, c5), (c3, c1, c5),
      (c3, c0, c4), (c3, c5, c1), (c3, c4, c0), (c0, c5, c5), (c3, c2, c6), (c3, c2, c6),
      (c4, c5, c7), (c0, c5, c5), (c3, c2, c6), (c3, c0, c4), (c3, c4, c0), (c5, c0, c7),
      (c2, c4, c5), (c0, c6, c6), (c5, c6, c1), (c0, c6, c6), (c3, c0, c4), (c3, c5, c1),
      (c4, c1, c3), (c3, c1, c5), (c2, c3, c2), (c3, c1, c5), (c3, c0, c4), (c1, c4, c1),
      (c0, c2, c2), (c0, c5, c5), (c0, c5, c5), (c0, c2, c2), (c0, c3, c3), (c0, c3, c3)
  ]),
  ((c1, c2, c3), [
      (c2, c0, c7), (c1, c0, c6), (c4, c0, c5), (c3, c6, c5), (c1, c0, c6), (c3, c0, c1),
      (c3, c4, c0), (c0, c7, c3), (c4, c7, c6), (c0, c7, c3), (c3, c5, c7), (c3, c6, c5),
      (c2, c7, c4), (c0, c7, c3), (c3, c4, c0), (c3, c5, c7), (c0, c5, c6), (c3, c1, c6),
      (c3, c5, c7), (c5, c5, c5), (c0, c5, c6), (c2, c5, c1), (c3, c4, c0), (c0, c2, c5),
      (c3, c0, c1), (c0, c3, c2), (c3, c3, c3), (c0, c2, c5), (c3, c2, c4), (c3, c0, c1),
      (c2, c1, c0), (c0, c2, c5), (c3, c1, c6), (c3, c1, c6), (c3, c5, c7), (c0, c2, c5),
      (c3, c1, c6), (c3, c0, c1), (c3, c4, c0), (c5, c2, c6), (c0, c5, c6), (c5, c4, c2),
      (c5, c4, c2), (c3, c4, c0), (c0, c5, c6), (c3, c2, c4), (c3, c4, c0), (c5, c6, c7),
      (c3, c1, c6), (c0, c7, c3), (c4, c3, c7), (c3, c4, c0), (c0, c6, c4), (c0, c7, c3),
      (c1, c4, c7), (c2, c3, c5), (c3, c1, c6), (c2, c3, c5), (c3, c1, c6), (c3, c0, c1),
      (c0, c2, c5), (c0, c3, c2), (c0, c3, c2), (c0, c2, c5), (c0, c5, c6), (c0, c4, c1)
  ]),
  ((c1, c2, c4), [
      (c1, c0, c7), (c2, c0, c5), (c2, c0, c5), (c2, c0, c5), (c3, c0, c2), (c4, c0, c1),
      (c3, c4, c0), (c2, c7, c3), (c0, c7, c6), (c3, c2, c3), (c3, c5, c5), (c3, c5, c5),
      (c0, c7, c6), (c3, c6, c1), (c3, c4, c0), (c5, c6, c5), (c5, c6, c5), (c5, c3, c2),
      (c0, c5, c7), (c2, c5, c2), (c3, c1, c7), (c3, c1, c7), (c3, c4, c0), (c5, c2, c7),
      (c3, c3, c6), (c3, c2, c3), (c3, c6, c1), (c3, c3, c6), (c0, c3, c4), (c3, c6, c1),
      (c2, c1, c0), (c3, c1, c7), (c5, c0, c6), (c3, c2, c3), (c0, c2, c1), (c3, c7, c4),
      (c5, c2, c7), (c3, c2, c3), (c3, c4, c0), (c0, c5, c7), (c3, c3, c6), (c3, c2, c3),
      (c4, c7, c7), (c0, c4, c2), (c5, c2, c7), (c3, c2, c3), (c3, c4, c0), (c0, c6, c3),
      (c0, c7, c6), (c5, c1, c3), (c2, c4, c7), (c3, c4, c0), (c0, c7, c6), (c0, c6, c3),
      (c3, c1, c7), (c1, c4, c5), (c3, c2, c3), (c5, c2, c7), (c3, c1, c7), (c5, c2, c7),
      (c0, c3, c4), (c0, c2, c1), (c0, c4, c2), (c0, c5, c7), (c0, c2, c1), (c0, c3, c4)
  ]),
  ((c1, c2, c5), [
      (c4, c0, c3), (c3, c0, c6), (c1, c0, c2), (c1, c0, c2), (c2, c0, c4), (c2, c0, c4),
      (c3, c4, c0), (c5, c5, c3), (c2, c7, c5), (c2, c7, c5), (c0, c7, c1), (c4, c7, c2),
      (c0, c7, c1), (c3, c5, c4), (c3, c4, c0), (c5, c5, c3), (c2, c5, c6), (c3, c6, c3),
      (c4, c1, c7), (c0, c5, c2), (c3, c1, c2), (c3, c5, c4), (c3, c3, c1), (c0, c3, c7),
      (c5, c3, c6), (c0, c2, c3), (c3, c3, c1), (c5, c6, c4), (c3, c0, c6), (c0, c2, c3),
      (c2, c1, c0), (c3, c1, c2), (c3, c0, c6), (c0, c2, c3), (c3, c7, c7), (c3, c1, c2),
      (c3, c5, c4), (c0, c2, c3), (c0, c5, c2), (c4, c0, c3), (c6, c2, c4), (c5, c2, c2),
      (c3, c2, c5), (c3, c2, c5), (c3, c5, c4), (c4, c5, c1), (c3, c4, c0), (c3, c6, c3),
      (c0, c6, c5), (c3, c6, c3), (c4, c1, c7), (c3, c2, c5), (c5, c6, c4), (c3, c3, c1),
      (c2, c3, c3), (c3, c0, c6), (c3, c1, c2), (c1, c4, c4), (c3, c1, c2), (c3, c3, c1),
      (c0, c3, c7), (c0, c4, c6), (c0, c5, c2), (c0, c5, c2), (c0, c3, c7), (c0, c2, c3)
  ]),
  ((c1, c3, c1), [
      (c2, c0, c2), (c4, c0, c4), (c2, c0, c2), (c2, c0, c2), (c3, c4, c4), (c0, c1, c3),
      (c2, c7, c0), (c3, c5, c7), (c3, c3, c6), (c0, c7, c2), (c3, c5, c7), (c0, c7, c2),
      (c3, c4, c4), (c3, c7, c1), (c3, c1, c0), (c3, c5, c7), (c2, c5, c6), (c7, c5, c3),
      (c3, c5, c7), (c5, c0, c5), (c3, c3, c6), (c0, c5, c4), (c3, c1, c0), (c3, c6, c2),
      (c0, c2, c6), (c3, c6, c2), (c4, c1, c7), (c3, c3, c6), (c0, c2, c6), (c3, c4, c4),
      (c3, c1, c0), (c5, c1, c6), (c0, c2, c6), (c3, c0, c3), (c3, c5, c7), (c3, c1, c0),
      (c0, c2, c6), (c2, c1, c1), (c3, c1, c0), (c3, c0, c3), (c3, c3, c6), (c3, c0, c3),
      (c3, c2, c5), (c3, c2, c5), (c0, c5, c4), (c3, c4, c4), (c3, c1, c0), (c5, c7, c7),
      (c2, c4, c5), (c5, c4, c2), (c0, c6, c1), (c3, c2, c5), (c3, c4, c4), (c3, c7, c1),
      (c0, c1, c3), (c3, c1, c0), (c3, c0, c3), (c3, c1, c0), (c1, c4, c6), (c4, c3, c1),
      (c0, c5, c4), (c0, c2, c6), (c0, c3, c5), (c0, c3, c5), (c0, c2, c6), (c0, c5, c4)
  ]),
  ((c1, c3, c3), [
      (c2, c0, c7), (c1, c0, c6), (c4, c0, c5), (c3, c5, c4), (c1, c0, c6), (c3, c0, c1),
      (c2, c7, c0), (c3, c6, c7), (c3, c7, c6), (c3, c2, c3), (c0, c7, c7), (c3, c3, c2),
      (c3, c5, c4), (c3, c0, c1), (c3, c1, c0), (c0, c5, c5), (c3, c1, c0), (c5, c1, c2),
      (c5, c1, c2), (c0, c5, c5), (c3, c5, c4), (c3, c5, c4), (c3, c1, c0), (c3, c6, c7),
      (c3, c0, c1), (c3, c2, c3), (c3, c6, c7), (c2, c2, c5), (c3, c5, c4), (c0, c3, c3),
      (c3, c1, c0), (c7, c1, c5), (c3, c7, c6), (c0, c2, c2), (c3, c2, c3), (c3, c1, c0),
      (c2, c1, c6), (c3, c0, c1), (c3, c1, c0), (c0, c5, c5), (c5, c5, c6), (c3, c2, c3),
      (c3, c4, c5), (c0, c5, c5), (c3, c5, c4), (c3, c2, c3), (c3, c1, c0), (c2, c4, c3),
      (c3, c7, c6), (c0, c6, c6), (c3, c4, c5), (c0, c6, c6), (c3, c6, c7), (c3, c6, c7),
      (c5, c3, c0), (c3, c1, c0), (c1, c4, c2), (c3, c1, c0), (c5, c2, c1), (c2, c3, c4),
      (c0, c2, c2), (c0, c5, c5), (c0, c5, c5), (c0, c2, c2), (c0, c3, c3), (c0, c3, c3)
  ]),
  ((c1, c3, c5), [
      (c4, c0, c3), (c3, c0, c6), (c1, c0, c2), (c1, c0, c2), (c2, c0, c4), (c2, c0, c4),
      (c2, c7, c0), (c3, c3, c7), (c6, c3, c6), (c3, c4, c3), (c3, c5, c5), (c3, c5, c5),
      (c3, c7, c2), (c0, c7, c4), (c3, c1, c0), (c5, c1, c7), (c3, c0, c6), (c0, c5, c3),
      (c2, c5, c7), (c3, c5, c5), (c3, c6, c4), (c0, c5, c3), (c3, c1, c0), (c3, c3, c7),
      (c5, c2, c6), (c3, c0, c6), (c0, c3, c1), (c3, c6, c4), (c3, c0, c6), (c3, c2, c1),
      (c3, c1, c0), (c2, c1, c2), (c3, c0, c6), (c3, c7, c2), (c3, c2, c1), (c3, c1, c0),
      (c3, c6, c4), (c3, c2, c1), (c3, c1, c0), (c4, c0, c3), (c3, c2, c1), (c0, c5, c3),
      (c4, c7, c7), (c5, c4, c4), (c3, c6, c4), (c0, c5, c3), (c3, c1, c0), (c5, c6, c3),
      (c3, c0, c6), (c0, c6, c2), (c4, c6, c1), (c0, c6, c2), (c3, c6, c4), (c2, c4, c1),
      (c1, c4, c7), (c2, c3, c5), (c3, c4, c3), (c2, c3, c5), (c4, c4, c6), (c3, c2, c1),
      (c0, c4, c5), (c0, c3, c1), (c0, c2, c7), (c0, c3, c1), (c0, c5, c3), (c0, c5, c3)
  ]),
  ((c1, c3, c7), [
      (c2, c0, c3), (c3, c4, c6), (c2, c0, c3), (c1, c0, c4), (c1, c0, c4), (c1, c0, c4),
      (c2, c7, c0), (c0, c7, c3), (c3, c4, c6), (c0, c7, c3), (c3, c3, c5), (c3, c3, c5),
      (c3, c7, c4), (c0, c7, c3), (c3, c1, c0), (c2, c5, c5), (c0, c5, c6), (c3, c6, c3),
      (c4, c4, c7), (c5, c1, c5), (c0, c5, c6), (c3, c5, c1), (c3, c1, c0), (c0, c2, c5),
      (c2, c2, c6), (c0, c3, c2), (c3, c0, c7), (c0, c2, c5), (c4, c3, c4), (c3, c6, c3),
      (c3, c1, c0), (c0, c2, c5), (c5, c1, c5), (c3, c2, c2), (c5, c0, c2), (c0, c2, c5),
      (c5, c2, c7), (c2, c1, c4), (c3, c1, c0), (c3, c2, c2), (c0, c5, c6), (c3, c4, c6),
      (c3, c0, c7), (c3, c2, c2), (c0, c5, c6), (c3, c5, c1), (c3, c1, c0), (c3, c6, c3),
      (c5, c6, c6), (c0, c7, c3), (c4, c4, c7), (c4, c6, c2), (c0, c6, c4), (c0, c7, c3),
      (c4, c4, c7), (c1, c4, c5), (c5, c4, c3), (c3, c1, c0), (c3, c4, c6), (c4, c3, c4),
      (c0, c2, c5), (c0, c3, c2), (c0, c3, c2), (c0, c2, c5), (c0, c5, c6), (c0, c4, c1)
  ]),
  ((c1, c4, c1), [
      (c2, c0, c2), (c3, c6, c6), (c2, c0, c2), (c2, c0, c2), (c3, c3, c4), (c1, c0, c1),
      (c3, c2, c0), (c2, c7, c3), (c3, c5, c1), (c4, c7, c5), (c0, c7, c1), (c3, c7, c2),
      (c0, c7, c1), (c3, c3, c4), (c2, c5, c0), (c5, c6, c0), (c3, c5, c1), (c5, c3, c2),
      (c3, c1, c7), (c0, c5, c2), (c3, c1, c7), (c3, c0, c3), (c3, c2, c0), (c0, c3, c7),
      (c3, c6, c6), (c0, c2, c3), (c3, c6, c6), (c3, c3, c4), (c3, c3, c4), (c0, c2, c3),
      (c3, c1, c7), (c3, c1, c7), (c3, c6, c6), (c0, c2, c3), (c3, c1, c7), (c3, c7, c2),
      (c2, c1, c6), (c0, c2, c3), (c0, c5, c2), (c3, c0, c3), (c5, c4, c3), (c3, c0, c3),
      (c3, c4, c5), (c3, c2, c0), (c5, c2, c6), (c3, c5, c1), (c3, c2, c0), (c5, c4, c3),
      (c0, c6, c5), (c3, c6, c6), (c3, c4, c5), (c5, c0, c5), (c3, c3, c4), (c3, c5, c1),
      (c1, c4, c7), (c2, c3, c5), (c3, c0, c3), (c2, c3, c5), (c3, c1, c7), (c3, c3, c4),
      (c0, c3, c7), (c0, c4, c6), (c0, c5, c2), (c0, c5, c2), (c0, c3, c7), (c0, c2, c3)
  ]),
  ((c1, c4, c3), [
      (c2, c0, c7), (c1, c0, c6), (c4, c0, c5), (c3, c6, c2), (c1, c0, c6), (c3, c0, c1),
      (c3, c2, c0), (c4, c7, c3), (c0, c7, c6), (c3, c4, c3), (c2, c7, c1), (c3, c3, c5),
      (c0, c7, c6), (c3, c0, c1), (c2, c5, c0), (c5, c6, c0), (c3, c5, c6), (c3, c4, c3),
      (c0, c5, c7), (c3, c1, c4), (c3, c1, c4), (c3, c1, c4), (c3, c2, c0), (c3, c6, c2),
      (c2, c2, c6), (c3, c4, c3), (c4, c3, c1), (c3, c3, c5), (c0, c3, c4), (c3, c0, c1),
      (c3, c2, c0), (c2, c1, c2), (c5, c1, c6), (c3, c5, c6), (c0, c2, c1), (c5, c2, c2),
      (c3, c1, c4), (c3, c0, c1), (c3, c2, c0), (c0, c5, c7), (c3, c5, c6), (c3, c4, c3),
      (c5, c2, c2), (c0, c4, c2), (c3, c1, c4), (c3, c4, c3), (c3, c2, c0), (c0, c6, c3),
      (c0, c7, c6), (c5, c2, c2), (c4, c4, c7), (c3, c6, c2), (c0, c7, c6), (c0, c6, c3),
      (c2, c3, c3), (c3, c5, c6), (c3, c4, c3), (c1, c4, c4), (c5, c1, c6), (c3, c0, c1),
      (c0, c3, c4), (c0, c2, c1), (c0, c4, c2), (c0, c5, c7), (c0, c2, c1), (c0, c3, c4)
  ]),
  ((c1, c4, c5), [
      (c4, c0, c3), (c3, c0, c6), (c1, c0, c2), (c1, c0, c2), (c2, c0, c4), (c0, c1, c3),
      (c3, c2, c0), (c3, c5, c2), (c2, c7, c6), (c0, c7, c2), (c4, c5, c7), (c0, c7, c2),
      (c3, c7, c4), (c3, c3, c3), (c2, c5, c0), (c3, c5, c2), (c3, c0, c6), (c3, c1, c5),
      (c5, c1, c2), (c3, c5, c2), (c3, c7, c4), (c0, c5, c4), (c3, c2, c0), (c3, c6, c7),
      (c0, c2, c6), (c3, c0, c6), (c3, c3, c3), (c4, c3, c6), (c0, c2, c6), (c3, c3, c3),
      (c3, c2, c0), (c2, c1, c7), (c0, c2, c6), (c3, c3, c3), (c2, c1, c7), (c3, c1, c5),
      (c0, c2, c6), (c3, c7, c4), (c3, c2, c0), (c4, c0, c3), (c3, c4, c1), (c5, c1, c2),
      (c4, c5, c7), (c3, c1, c5), (c0, c5, c4), (c3, c4, c1), (c3, c2, c0), (c2, c4, c3),
      (c3, c0, c6), (c3, c3, c3), (c0, c6, c1), (c4, c6, c2), (c3, c6, c7), (c3, c4, c1),
      (c0, c1, c3), (c1, c4, c5), (c3, c3, c3), (c3, c1, c5), (c3, c7, c4), (c3, c1, c5),
      (c0, c5, c4), (c0, c2, c6), (c0, c3, c5), (c0, c3, c5), (c0, c2, c6), (c0, c5, c4)
  ]),
  ((c1, c4, c7), [
      (c2, c0, c3), (c4, c0, c6), (c2, c0, c3), (c1, c0, c4), (c1, c0, c4), (c1, c0, c4),
      (c3, c2, c0), (c3, c7, c3), (c3, c3, c6), (c3, c3, c6), (c5, c5, c1), (c3, c6, c5),
      (c2, c7, c7), (c0, c7, c4), (c2, c5, c0), (c5, c6, c0), (c5, c6, c0), (c0, c5, c3),
      (c3, c1, c1), (c7, c5, c2), (c3, c3, c6), (c0, c5, c3), (c3, c2, c0), (c3, c0, c7),
      (c3, c3, c6), (c3, c6, c5), (c0, c3, c1), (c3, c3, c6), (c2, c2, c4), (c3, c1, c1),
      (c3, c2, c0), (c3, c7, c3), (c3, c1, c1), (c3, c7, c3), (c4, c2, c1), (c2, c1, c5),
      (c3, c5, c4), (c3, c1, c1), (c3, c2, c0), (c3, c4, c2), (c3, c3, c6), (c0, c5, c3),
      (c3, c0, c7), (c3, c2, c0), (c3, c0, c7), (c0, c5, c3), (c3, c2, c0), (c5, c6, c0),
      (c3, c3, c6), (c0, c6, c2), (c4, c3, c7), (c0, c6, c2), (c4, c6, c4), (c3, c7, c3),
      (c4, c4, c3), (c3, c1, c1), (c2, c3, c2), (c5, c1, c4), (c5, c4, c7), (c1, c4, c1),
      (c0, c4, c5), (c0, c3, c1), (c0, c2, c7), (c0, c3, c1), (c0, c5, c3), (c0, c5, c3)
  ]),
  ((c1, c5, c2), [
      (c3, c0, c4), (c1, c0, c5), (c3, c1, c3), (c1, c0, c5), (c2, c0, c1), (c2, c0, c1),
      (c3, c6, c0), (c0, c7, c3), (c3, c3, c6), (c0, c7, c3), (c3, c7, c7), (c2, c7, c2),
      (c3, c0, c4), (c0, c7, c3), (c3, c6, c0), (c3, c1, c3), (c0, c5, c6), (c3, c1, c3),
      (c2, c5, c7), (c3, c5, c2), (c0, c5, c6), (c5, c1, c0), (c3, c6, c0), (c0, c2, c5),
      (c3, c3, c6), (c0, c3, c2), (c5, c0, c7), (c0, c2, c5), (c2, c2, c4), (c3, c2, c1),
      (c3, c2, c1), (c0, c2, c5), (c5, c1, c0), (c3, c1, c3), (c3, c2, c1), (c0, c2, c5),
      (c2, c1, c6), (c3, c1, c3), (c3, c6, c0), (c4, c2, c7), (c0, c5, c6), (c5, c2, c2),
      (c3, c4, c5), (c3, c0, c4), (c0, c5, c6), (c3, c0, c4), (c2, c4, c0), (c3, c7, c7),
      (c3, c2, c1), (c0, c7, c3), (c3, c4, c5), (c5, c3, c5), (c0, c6, c4), (c0, c7, c3),
      (c2, c3, c3), (c3, c3, c6), (c3, c1, c3), (c1, c4, c4), (c3, c0, c4), (c3, c2, c1),
      (c0, c2, c5), (c0, c3, c2), (c0, c3, c2), (c0, c2, c5), (c0, c5, c6), (c0, c4, c1)
  ]),
  ((c1, c5, c3), [
      (c2, c0, c7), (c1, c0, c6), (c3, c7, c3), (c3, c5, c5), (c1, c0, c6), (c0, c1, c3),
      (c3, c6, c0), (c3, c7, c3), (c2, c7, c5), (c0, c7, c2), (c3, c5, c5), (c0, c7, c2),
      (c3, c3, c4), (c3, c0, c1), (c3, c6, c0), (c7, c6, c5), (c7, c6, c5), (c2, c5, c3),
      (c3, c5, c5), (c3, c1, c2), (c3, c1, c2), (c0, c5, c4), (c3, c6, c0), (c3, c3, c4),
      (c0, c2, c6), (c5, c3, c6), (c7, c3, c1), (c3, c3, c4), (c0, c2, c6), (c3, c0, c1),
      (c3, c6, c0), (c3, c1, c2), (c0, c2, c6), (c3, c7, c3), (c4, c7, c7), (c3, c1, c2),
      (c0, c2, c6), (c2, c1, c4), (c3, c2, c7), (c3, c2, c7), (c3, c4, c6), (c3, c4, c6),
      (c3, c2, c7), (c5, c2, c5), (c0, c5, c4), (c4, c5, c1), (c2, c4, c0), (c6, c6, c3),
      (c3, c6, c0), (c3, c4, c6), (c0, c6, c1), (c5, c2, c5), (c3, c3, c4), (c3, c7, c3),
      (c0, c1, c3), (c3, c4, c6), (c2, c3, c2), (c3, c4, c6), (c3, c1, c2), (c1, c4, c1),
      (c0, c5, c4), (c0, c2, c6), (c0, c3, c5), (c0, c3, c5), (c0, c2, c6), (c0, c5, c4)
  ]),
  ((c1, c5, c4), [
      (c1, c0, c7), (c2, c0, c5), (c2, c0, c5), (c2, c0, c5), (c3, c0, c2), (c4, c0, c1),
      (c3, c6, c0), (c5, c3, c7), (c3, c5, c1), (c3, c7, c6), (c2, c7, c1), (c5, c5, c5),
      (c5, c3, c7), (c0, c7, c4), (c3, c6, c0), (c5, c5, c5), (c2, c5, c6), (c0, c5, c3),
      (c4, c1, c7), (c3, c1, c4), (c3, c1, c4), (c0, c5, c3), (c3, c6, c0), (c4, c6, c3),
      (c3, c6, c0), (c3, c3, c3), (c0, c3, c1), (c3, c6, c0), (c3, c1, c4), (c3, c3, c3),
      (c3, c6, c0), (c5, c1, c0), (c3, c2, c5), (c2, c1, c3), (c3, c7, c6), (c3, c2, c5),
      (c3, c1, c4), (c3, c1, c4), (c3, c4, c7), (c3, c4, c7), (c5, c4, c3), (c0, c5, c3),
      (c3, c2, c5), (c3, c2, c5), (c3, c1, c4), (c0, c5, c3), (c2, c4, c0), (c3, c4, c7),
      (c3, c6, c0), (c0, c6, c2), (c3, c4, c7), (c0, c6, c2), (c3, c7, c6), (c3, c5, c1),
      (c3, c4, c7), (c5, c0, c6), (c1, c4, c2), (c3, c1, c4), (c3, c4, c7), (c2, c3, c4),
      (c0, c4, c5), (c0, c3, c1), (c0, c2, c7), (c0, c3, c1), (c0, c5, c3), (c0, c5, c3)
  ]),
  ((c1, c5, c5), [
      (c4, c0, c3), (c3, c0, c6), (c1, c0, c2), (c1, c0, c2), (c2, c0, c4), (c2, c0, c4),
      (c3, c6, c0), (c2, c7, c3), (c5, c5, c4), (c3, c5, c3), (c0, c7, c7), (c3, c3, c5),
      (c4, c5, c6), (c3, c5, c3), (c3, c6, c0), (c0, c5, c5), (c3, c0, c6), (c3, c5, c3),
      (c3, c1, c7), (c0, c5, c5), (c2, c5, c1), (c2, c5, c1), (c3, c6, c0), (c7, c6, c3),
      (c2, c2, c6), (c3, c0, c6), (c4, c4, c7), (c3, c3, c5), (c3, c0, c6), (c0, c3, c3),
      (c3, c1, c7), (c3, c1, c7), (c3, c0, c6), (c0, c2, c2), (c3, c1, c7), (c2, c1, c5),
      (c3, c2, c4), (c5, c1, c0), (c3, c6, c0), (c0, c5, c5), (c5, c4, c5), (c3, c5, c3),
      (c5, c2, c3), (c0, c5, c5), (c3, c2, c4), (c3, c2, c4), (c2, c4, c0), (c5, c4, c5),
      (c3, c0, c6), (c0, c6, c6), (c4, c4, c7), (c0, c6, c6), (c5, c6, c7), (c3, c2, c4),
      (c2, c3, c7), (c3, c0, c6), (c3, c4, c2), (c5, c3, c2), (c1, c4, c6), (c6, c3, c4),
      (c0, c2, c2), (c0, c5, c5), (c0, c5, c5), (c0, c2, c2), (c0, c3, c3), (c0, c3, c3)
  ]),
  ((c1, c6, c1), [
      (c2, c0, c2), (c3, c4, c6), (c2, c0, c2), (c2, c0, c2), (c4, c0, c4), (c1, c0, c1),
      (c3, c5, c0), (c4, c5, c7), (c2, c7, c6), (c5, c5, c6), (c3, c7, c7), (c3, c3, c2),
      (c3, c7, c7), (c0, c7, c4), (c3, c5, c0), (c7, c6, c5), (c3, c1, c5), (c0, c5, c3),
      (c4, c1, c2), (c3, c5, c0), (c2, c5, c1), (c0, c5, c3), (c3, c5, c0), (c7, c6, c5),
      (c3, c4, c6), (c3, c3, c2), (c0, c3, c1), (c2, c2, c5), (c3, c2, c4), (c3, c6, c1),
      (c3, c5, c0), (c3, c2, c4), (c5, c1, c3), (c3, c0, c3), (c3, c1, c5), (c3, c1, c5),
      (c3, c2, c4), (c2, c1, c4), (c2, c6, c0), (c3, c0, c3), (c3, c4, c6), (c0, c5, c3),
      (c4, c5, c7), (c3, c1, c5), (c3, c2, c4), (c0, c5, c3), (c3, c5, c0), (c3, c7, c7),
      (c5, c0, c5), (c0, c6, c2), (c2, c4, c7), (c0, c6, c2), (c3, c4, c6), (c3, c2, c4),
      (c2, c3, c3), (c3, c1, c5), (c3, c0, c3), (c1, c4, c4), (c3, c2, c4), (c3, c1, c5),
      (c0, c4, c5), (c0, c3, c1), (c0, c2, c7), (c0, c3, c1), (c0, c5, c3), (c0, c5, c3)
  ]),
  ((c1, c6, c2), [
      (c3, c0, c4), (c1, c0, c5), (c4, c0, c2), (c1, c0, c5), (c2, c0, c1), (c0, c1, c3),
      (c3, c5, c0), (c2, c7, c3), (c3, c3, c1), (c0, c7, c2), (c5, c3, c2), (c0, c7, c2),
      (c3, c0, c4), (c7, c3, c3), (c3, c5, c0), (c2, c5, c5), (c3, c3, c1), (c3, c4, c3),
      (c3, c1, c7), (c3, c5, c0), (c3, c1, c7), (c0, c5, c4), (c3, c3, c1), (c2, c2, c7),
      (c0, c2, c6), (c3, c4, c3), (c3, c3, c1), (c3, c6, c5), (c0, c2, c6), (c3, c3, c1),
      (c3, c1, c7), (c2, c1, c2), (c0, c2, c6), (c3, c2, c2), (c3, c1, c7), (c5, c1, c4),
      (c0, c2, c6), (c3, c3, c1), (c2, c6, c0), (c3, c1, c7), (c4, c2, c4), (c3, c4, c3),
      (c7, c2, c0), (c3, c0, c4), (c0, c5, c4), (c3, c0, c4), (c3, c5, c0), (c4, c6, c3),
      (c3, c6, c5), (c3, c6, c5), (c0, c6, c1), (c5, c1, c4), (c3, c0, c4), (c3, c3, c1),
      (c0, c1, c3), (c4, c4, c5), (c1, c4, c2), (c5, c1, c4), (c3, c0, c4), (c2, c3, c4),
      (c0, c5, c4), (c0, c2, c6), (c0, c3, c5), (c0, c3, c5), (c0, c2, c6), (c0, c5, c4)
  ]),
  ((c1, c6, c4), [
      (c1, c0, c7), (c2, c0, c5), (c2, c0, c5), (c2, c0, c5), (c3, c0, c2), (c3, c2, c1),
      (c3, c5, c0), (c3, c6, c7), (c5, c5, c4), (c3, c7, c3), (c0, c7, c1), (c3, c3, c5),
      (c0, c7, c1), (c2, c7, c4), (c3, c5, c0), (c5, c6, c3), (c3, c1, c6), (c3, c1, c6),
      (c2, c5, c7), (c0, c5, c2), (c5, c7, c7), (c5, c5, c4), (c3, c5, c0), (c0, c3, c7),
      (c2, c2, c6), (c0, c2, c3), (c3, c6, c7), (c3, c3, c5), (c3, c6, c7), (c0, c2, c3),
      (c3, c2, c1), (c3, c7, c3), (c2, c1, c1), (c0, c2, c3), (c3, c2, c1), (c4, c2, c2),
      (c3, c1, c6), (c0, c2, c3), (c0, c5, c2), (c5, c4, c0), (c3, c1, c6), (c5, c1, c2),
      (c4, c2, c2), (c5, c2, c5), (c3, c4, c4), (c3, c2, c1), (c3, c5, c0), (c2, c4, c3),
      (c0, c6, c5), (c3, c7, c3), (c3, c6, c7), (c5, c2, c5), (c3, c4, c4), (c3, c6, c7),
      (c3, c4, c4), (c5, c0, c6), (c2, c3, c2), (c3, c4, c4), (c3, c1, c6), (c1, c4, c1),
      (c0, c3, c7), (c0, c4, c6), (c0, c5, c2), (c0, c5, c2), (c0, c3, c7), (c0, c2, c3)
  ]),
  ((c1, c6, c7), [
      (c2, c0, c3), (c4, c0, c6), (c2, c0, c3), (c1, c0, c4), (c1, c0, c4), (c1, c0, c4),
      (c3, c5, c0), (c5, c5, c5), (c0, c7, c6), (c2, c7, c5), (c3, c7, c1), (c3, c5, c0),
      (c0, c7, c6), (c3, c3, c3), (c3, c5, c0), (c4, c1, c3), (c7, c0, c1), (c4, c1, c3),
      (c0, c5, c7), (c3, c1, c2), (c2, c5, c4), (c2, c5, c4), (c3, c5, c0), (c3, c0, c7),
      (c3, c2, c6), (c3, c3, c3), (c3, c0, c7), (c3, c6, c4), (c0, c3, c4), (c3, c3, c3),
      (c3, c5, c0), (c3, c1, c2), (c3, c2, c6), (c3, c3, c3), (c0, c2, c1), (c3, c1, c2),
      (c2, c1, c6), (c5, c1, c7), (c2, c6, c0), (c0, c5, c7), (c3, c2, c6), (c3, c2, c6),
      (c3, c0, c7), (c0, c4, c2), (c3, c0, c7), (c3, c7, c1), (c3, c5, c0), (c0, c6, c3),
      (c0, c7, c6), (c3, c3, c3), (c3, c4, c5), (c3, c6, c4), (c0, c7, c6), (c0, c6, c3),
      (c2, c3, c7), (c3, c2, c6), (c3, c1, c2), (c3, c4, c5), (c1, c4, c6), (c5, c4, c0),
      (c0, c3, c4), (c0, c2, c1), (c0, c4, c2), (c0, c5, c7), (c0, c2, c1), (c0, c3, c4)
  ])
]

private lemma normalize1_mem_canon73 (u : Vec3) (hu : u ≠ vecZero) :
    normalize1 u ∈ canon73 := by
  rcases u with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> first | exact absurd rfl hu | decide

private lemma normalize2_mem_canon73 (u : Vec3) (hu : u ≠ vecZero) :
    normalize2 u ∈ canon73 := by
  rcases u with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> first | exact absurd rfl hu | decide

private def checkAllBadPlanes : Bool :=
  badPlanes49.all fun (n, v) =>
    v != vecZero && dot1 n v == .c0 && !hasTri7 (mask1 v.1) (mask1 v.2.1) (mask1 v.2.2)

private def checkAllBadLines : Bool :=
  badLines7.all fun l =>
    !hasTri7 (mask2 l.1) (mask2 l.2.1) (mask2 l.2.2)

private def checkAllSurvivingPairs : Bool :=
  pairTable24.all fun (n, wits) =>
    wits.length == okLines66.length &&
    (okLines66.zip wits).all fun (l, v) =>
      dot1 n v == .c0 &&
      !hasTri7 (Mask7.xor (mask1 v.1) (mask2 l.1))
               (Mask7.xor (mask1 v.2.1) (mask2 l.2.1))
               (Mask7.xor (mask1 v.2.2) (mask2 l.2.2))

private def checkPartitions : Bool :=
  canon73.all (fun n =>
    badPlanes49.any (fun p => p.1 == n) || pairTable24.any (fun p => p.1 == n)) &&
  canon73.all (fun l =>
    badLines7.any (fun x => x == l) || okLines66.any (fun x => x == l))

private lemma checkAllBadPlanes_true : checkAllBadPlanes = true := by decide +kernel
private lemma checkAllBadLines_true : checkAllBadLines = true := by decide +kernel
private lemma checkAllSurvivingPairs_true : checkAllSurvivingPairs = true := by decide +kernel
private lemma checkPartitions_true : checkPartitions = true := by decide +kernel

private lemma exists_zip_pair {α β : Type*} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {x : α} (hx : x ∈ xs) :
    ∃ y : β, (x, y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a tl ih =>
    cases ys with
    | nil => cases hlen
    | cons b ytl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨b, by simp⟩
      · obtain ⟨y, hy⟩ := ih hlen hmem
        exact ⟨y, by simp [hy]⟩

private lemma witness_elimination_6_3 {n l : Vec3} (hn : n ∈ canon73) (hl : l ∈ canon73) :
    (∃ v : Vec3, v ≠ vecZero ∧ dot1 n v = .c0 ∧
      hasTri7 (mask1 v.1) (mask1 v.2.1) (mask1 v.2.2) = false) ∨
    hasTri7 (mask2 l.1) (mask2 l.2.1) (mask2 l.2.2) = false ∨
    (∃ v : Vec3, dot1 n v = .c0 ∧
      hasTri7 (Mask7.xor (mask1 v.1) (mask2 l.1))
              (Mask7.xor (mask1 v.2.1) (mask2 l.2.1))
              (Mask7.xor (mask1 v.2.2) (mask2 l.2.2)) = false) := by
  have hpart := checkPartitions_true
  simp only [checkPartitions, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true, beq_iff_eq] at hpart
  rcases hpart.1 n hn with ⟨⟨n', v⟩, hmem, rfl⟩ | ⟨⟨n', wits⟩, hrow, rfl⟩
  · left
    have hb := List.all_eq_true.mp checkAllBadPlanes_true (n', v) hmem
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hb
    exact ⟨v, hb.1.1, hb.1.2, hb.2⟩
  · rcases hpart.2 l hl with ⟨l', hbl, rfl⟩ | ⟨l', hok, rfl⟩
    · right; left
      have hblt := List.all_eq_true.mp checkAllBadLines_true l' hbl
      simpa [Bool.not_eq_true'] using hblt
    · right; right
      have hrt := List.all_eq_true.mp checkAllSurvivingPairs_true (n', wits) hrow
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrt
      obtain ⟨v, hv⟩ := exists_zip_pair hrt.1.symm hok
      have hp := hrt.2 (l', v) hv
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
      exact ⟨v, hp.1, hp.2⟩

private lemma no_perm7_c7_case_6_3 {V : Submodule (ZMod 2) (Graph 7)}
    (hlin : IsLinearTriangleCode V) (hinv : IsPermInvariant perm7_c7 V)
    (h1 : Module.finrank (ZMod 2) (V ⊓ W1 : Submodule (ZMod 2) (Graph 7)) = 6)
    (h2 : Module.finrank (ZMod 2) (V ⊓ W2 : Submodule (ZMod 2) (Graph 7)) = 3) :
    False := by
  classical
  let V1 : Submodule (ZMod 2) (Graph 7) := V ⊓ W1
  let V2 : Submodule (ZMod 2) (Graph 7) := V ⊓ W2
  let S1 : Finset Vec3 := Finset.univ.filter (fun u => embed1 u ∈ V1)
  let S2 : Finset Vec3 := Finset.univ.filter (fun u => embed2 u ∈ V2)
  have hS1_card : S1.card = 64 := by
    have hV1_card : (submoduleFinset V1).card = 64 := by
      rw [card_submoduleFinset, h1]; norm_num
    rw [← hV1_card]
    refine Finset.card_bij (fun u _ => embed1 u) ?_ ?_ ?_
    · intro u hu
      rw [mem_submoduleFinset]
      exact (Finset.mem_filter.mp hu).2
    · intro _ _ _ _ heq; exact embed1_injective heq
    · intro G hG
      rw [mem_submoduleFinset] at hG
      obtain ⟨u, rfl⟩ := exists_embed1_of_mem_W1 hG.2
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩, rfl⟩
  have hS2_card : S2.card = 8 := by
    have hV2_card : (submoduleFinset V2).card = 8 := by
      rw [card_submoduleFinset, h2]; norm_num
    rw [← hV2_card]
    refine Finset.card_bij (fun u _ => embed2 u) ?_ ?_ ?_
    · intro u hu
      rw [mem_submoduleFinset]
      exact (Finset.mem_filter.mp hu).2
    · intro _ _ _ _ heq; exact embed2_injective heq
    · intro G hG
      rw [mem_submoduleFinset] at hG
      obtain ⟨u, rfl⟩ := exists_embed2_of_mem_W2 hG.2
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩, rfl⟩
  have hS1_add : ∀ u ∈ S1, ∀ v ∈ S1, vecAdd u v ∈ S1 := by
    intro u hu v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [embed1_vecAdd]
    exact V1.add_mem (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hS1_smul : ∀ u ∈ S1, ∀ k : F8, smul1 k u ∈ S1 := by
    intro u hu k
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact ⟨embed1_smul1_mem hinv (Finset.mem_filter.mp hu).2.1 k, embed1_mem_W1 _⟩
  have hS2_smul : ∀ u ∈ S2, ∀ k : F8, smul2 k u ∈ S2 := by
    intro u hu k
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact ⟨embed2_smul2_mem hinv (Finset.mem_filter.mp hu).2.1 k, embed2_mem_W2 _⟩
  -- Pick nonzero u2 ∈ S2 and normalize to l ∈ canon73
  have hS2_ne : (S2.erase vecZero).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S2 ⊆ {vecZero} := by
      intro x hx
      by_contra hne
      have : x ∈ S2.erase vecZero := Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hne, hx⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hle := Finset.card_le_card hsub
    rw [hS2_card, Finset.card_singleton] at hle; omega
  obtain ⟨u2, hu2e⟩ := hS2_ne
  obtain ⟨hu2_ne, hu2_mem⟩ := Finset.mem_erase.mp hu2e
  let l : Vec3 := normalize2 u2
  have hl_mem : l ∈ S2 := hS2_smul u2 hu2_mem (normScale2 u2)
  have hl_canon : l ∈ canon73 := normalize2_mem_canon73 u2 hu2_ne
  have hl_ne : l ≠ vecZero := normalize2_ne_zero hu2_ne
  -- Pick linearly independent a0, b0 ∈ S1 and construct normal n ∈ canon73
  have hS1_ne : (S1.erase vecZero).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S1 ⊆ {vecZero} := by
      intro x hx
      by_contra hne
      have : x ∈ S1.erase vecZero := Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hne, hx⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hle := Finset.card_le_card hsub
    rw [hS1_card, Finset.card_singleton] at hle; omega
  obtain ⟨a0, ha0e⟩ := hS1_ne
  obtain ⟨ha0_ne, ha0_mem⟩ := Finset.mem_erase.mp ha0e
  let lineA : Finset Vec3 := (Finset.univ : Finset F8).image (fun k => smul1 k a0)
  have hlineA_card : lineA.card ≤ 8 := by
    calc lineA.card ≤ (Finset.univ : Finset F8).card := Finset.card_image_le
      _ = 8 := by rw [Finset.card_univ, card_F8]
  have hdiff_ne : (S1 \ lineA).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle := Finset.card_le_card hemp
    omega
  obtain ⟨b0, hb0_diff⟩ := hdiff_ne
  obtain ⟨hb0_mem, hb0_not_line⟩ := Finset.mem_sdiff.mp hb0_diff
  have hnb : ∀ k : F8, b0 ≠ smul1 k a0 := by
    intro k hk
    exact hb0_not_line (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk.symm⟩)
  let nraw : Vec3 := cross1 a0 b0
  have hnraw_ne : nraw ≠ vecZero := cross1_ne_zero_of_not_smul a0 b0 ha0_ne hnb
  let n : Vec3 := normalize1 nraw
  have hn_canon : n ∈ canon73 := normalize1_mem_canon73 nraw hnraw_ne
  have hn_ne : n ≠ vecZero := normalize1_ne_zero hnraw_ne
  -- Show S1 equals {v | dot1 n v = c0}
  let span2 : Finset Vec3 :=
    (Finset.univ : Finset (F8 × F8)).image (fun p => vecAdd (smul1 p.1 a0) (smul1 p.2 b0))
  have hspan2_sub_S1 : span2 ⊆ S1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨k, m⟩, _, rfl⟩
    exact hS1_add _ (hS1_smul a0 ha0_mem k) _ (hS1_smul b0 hb0_mem m)
  have hspan2_inj : Function.Injective (fun p : F8 × F8 => vecAdd (smul1 p.1 a0) (smul1 p.2 b0)) := by
    intro ⟨k1, m1⟩ ⟨k2, m2⟩ h
    have h' : vecAdd (smul1 k1 a0) (smul1 m1 b0) = vecAdd (smul1 k2 a0) (smul1 m2 b0) := h
    have hsum : vecAdd (smul1 (add k1 k2) a0) (smul1 (add m1 m2) b0) = vecZero := by
      rw [add_smul1, add_smul1]
      have hcomm : vecAdd (vecAdd (smul1 k1 a0) (smul1 k2 a0))
                          (vecAdd (smul1 m1 b0) (smul1 m2 b0)) =
                   vecAdd (vecAdd (smul1 k1 a0) (smul1 m1 b0))
                          (vecAdd (smul1 k2 a0) (smul1 m2 b0)) := by
        simp only [vecAdd_assoc]
        congr 1
        rw [vecAdd_comm (smul1 k2 a0), vecAdd_assoc, vecAdd_comm (smul1 m2 b0) (smul1 k2 a0)]
      rw [hcomm, h', vecAdd_self]
    have hm_eq : m1 = m2 := by
      by_contra hne
      have hdm : add m1 m2 ≠ .c0 := fun h0 => hne (eq_of_add_eq_zero h0)
      have hba : smul1 (add m1 m2) b0 = smul1 (add k1 k2) a0 := by
        have h1 := congrArg (fun v => vecAdd (smul1 (add k1 k2) a0) v) hsum
        rw [← vecAdd_assoc, vecAdd_self, vecAdd_comm vecZero, vecAdd_zero, vecAdd_zero] at h1
        exact h1
      have hb_eq : b0 = smul1 (mul1 (inv1 (add m1 m2)) (add k1 k2)) a0 := by
        calc b0 = smul1 .c1 b0 := (smul1_one b0).symm
          _ = smul1 (mul1 (inv1 (add m1 m2)) (add m1 m2)) b0 := by rw [inv1_mul1 hdm]
          _ = smul1 (inv1 (add m1 m2)) (smul1 (add m1 m2) b0) := (smul1_assoc _ _ _).symm
          _ = smul1 (inv1 (add m1 m2)) (smul1 (add k1 k2) a0) := by rw [hba]
          _ = smul1 (mul1 (inv1 (add m1 m2)) (add k1 k2)) a0 := smul1_assoc _ _ _
      exact hnb _ hb_eq
    subst hm_eq
    rw [fadd_self, smul1_zero, vecAdd_zero] at hsum
    have hk_eq : k1 = k2 := by
      by_contra hne
      have hdk : add k1 k2 ≠ .c0 := fun h0 => hne (eq_of_add_eq_zero h0)
      have ha_zero : a0 = vecZero := by
        calc a0 = smul1 .c1 a0 := (smul1_one a0).symm
          _ = smul1 (mul1 (inv1 (add k1 k2)) (add k1 k2)) a0 := by rw [inv1_mul1 hdk]
          _ = smul1 (inv1 (add k1 k2)) (smul1 (add k1 k2) a0) := (smul1_assoc _ _ _).symm
          _ = smul1 (inv1 (add k1 k2)) vecZero := by rw [hsum]
          _ = vecZero := by simp [smul1, vecZero, mul1_zero]
      exact ha0_ne ha_zero
    subst hk_eq; rfl
  have hspan2_card : span2.card = 64 := by
    rw [Finset.card_image_of_injective _ hspan2_inj, Finset.card_univ, Fintype.card_prod, card_F8]
  have hS1_eq_span2 : S1 = span2 :=
    (Finset.eq_of_subset_of_card_le hspan2_sub_S1 (by omega)).symm
  let planeN : Finset Vec3 := Finset.univ.filter (fun v => dot1 n v = .c0)
  have hS1_sub_planeN : S1 ⊆ planeN := by
    intro v hv
    rw [hS1_eq_span2] at hv
    rcases Finset.mem_image.mp hv with ⟨⟨k, m⟩, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [n, normalize1, dot1_smul1_left, dot1_vecAdd_right, dot1_smul1_right,
      nraw, dot1_cross1_left, dot1_cross1_right, mul1_zero, fadd_zero]
  have hplaneN_card : planeN.card = 64 := card_plane1 n hn_ne
  have hS1_eq_planeN : S1 = planeN :=
    Finset.eq_of_subset_of_card_le hS1_sub_planeN (by omega)
  have hmem_V1_of_dot : ∀ v : Vec3, dot1 n v = .c0 → embed1 v ∈ V1 := by
    intro v hv
    have hv' : v ∈ S1 := by
      rw [hS1_eq_planeN]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    exact (Finset.mem_filter.mp hv').2
  have hl_V2 : embed2 l ∈ V2 := (Finset.mem_filter.mp hl_mem).2
  -- Apply the kernel-verified witness table
  rcases witness_elimination_6_3 hn_canon hl_canon with
      ⟨v, hv_ne, hv_dot, hv_notri⟩ | hl_notri | ⟨v, hv_dot, hvl_notri⟩
  · have hvV : embed1 v ∈ V := (hmem_V1_of_dot v hv_dot).1
    have hv0 : embed1 v ≠ 0 := by
      intro h0
      exact hv_ne (embed1_injective (h0.trans embed1_zero.symm))
    exact not_hasTriangle_of_hasTri7_false hv_notri (hlin _ hvV hv0)
  · have hlV : embed2 l ∈ V := hl_V2.1
    have hl0 : embed2 l ≠ 0 := by
      intro h0
      exact hl_ne (embed2_injective (h0.trans embed2_zero.symm))
    exact not_hasTriangle_of_hasTri7_false hl_notri (hlin _ hlV hl0)
  · have hvlV : embed1 v + embed2 l ∈ V := V.add_mem (hmem_V1_of_dot v hv_dot).1 hl_V2.1
    have hvl0 : embed1 v + embed2 l ≠ 0 := by
      intro hsum0
      have heq : embed2 l = embed1 v := by
        have h := congrArg (fun G => embed1 v + G) hsum0
        rw [← add_assoc, add_zero] at h
        have hself : embed1 v + embed1 v = 0 := by
          ext e; exact zmod2_add_self _
        rw [hself, zero_add] at h
        exact h
      have hmem_inf : embed2 l ∈ W1 ⊓ W2 := ⟨heq ▸ embed1_mem_W1 v, embed2_mem_W2 l⟩
      rw [W1_inf_W2, Submodule.mem_bot] at hmem_inf
      exact hl_ne (embed2_injective (hmem_inf.trans embed2_zero.symm))
    have hsum_eq : embed1 v + embed2 l =
        masksToGraph (Mask7.xor (mask1 v.1) (mask2 l.1))
                     (Mask7.xor (mask1 v.2.1) (mask2 l.2.1))
                     (Mask7.xor (mask1 v.2.2) (mask2 l.2.2)) :=
      (masksToGraph_xor _ _ _ _ _ _).symm
    rw [hsum_eq] at hvlV hvl0
    exact not_hasTriangle_of_hasTri7_false hvl_notri (hlin _ hvlV hvl0)

/-! ## Section 6: Conjugacy Invariance and Full `S_7` Cycle-Type Classification -/

private lemma isOptimalLinearTriangleCode_permSubmodule {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {V : Submodule (ZMod 2) (Graph n)}
    (hopt : IsOptimalLinearTriangleCode V) :
    IsOptimalLinearTriangleCode (permSubmodule σ V) := by
  constructor
  · intro H hH hH0
    have hG : permGraph σ⁻¹ H ∈ V := (mem_permSubmodule_iff σ V H).mp hH
    have hG0 : permGraph σ⁻¹ H ≠ 0 := by
      intro h0
      have h1 := congrArg (permGraph σ) h0
      rw [permGraph_inv_cancel, permGraph_zero] at h1
      exact hH0 h1
    exact (hasTriangle_permGraph_iff σ⁻¹ H).mp (hopt.1 _ hG hG0)
  · have heq : Module.finrank (ZMod 2) (permSubmodule σ V) = Module.finrank (ZMod 2) V := by
      unfold permSubmodule
      exact (Submodule.equivMapOfInjective (permGraphLin σ).toLinearMap
        (permGraphLin σ).injective V).finrank_eq.symm
    rw [heq, hopt.2]

private lemma isPermInvariant_permSubmodule_conj {n : ℕ}
    {π τ σ : Equiv.Perm (Fin n)} {V : Submodule (ZMod 2) (Graph n)}
    (hsemi : σ * π = τ * σ) (hinv : IsPermInvariant π V) :
    IsPermInvariant τ (permSubmodule σ V) := by
  intro H hH
  rw [mem_permSubmodule_iff] at hH ⊢
  have hconj : σ⁻¹ * τ = π * σ⁻¹ := by
    calc σ⁻¹ * τ = σ⁻¹ * (τ * σ) * σ⁻¹ := by simp [mul_assoc]
      _ = σ⁻¹ * (σ * π) * σ⁻¹ := by rw [← hsemi]
      _ = π * σ⁻¹ := by simp [mul_assoc]
  rw [← permGraph_mul, hconj, permGraph_mul]
  exact hinv _ hH

private lemma no_perm7_c7_invariant_optimal_code_aux
    (V : Submodule (ZMod 2) (Graph 7))
    (hopt : IsOptimalLinearTriangleCode V)
    (hinv : IsPermInvariant perm7_c7 V) : False := by
  have hdimV : Module.finrank (ZMod 2) V = 9 := by
    rw [hopt.2]; decide
  have hsum := finrank_decomp hinv
  rw [hdimV] at hsum
  have hd0_le : Module.finrank (ZMod 2) (V ⊓ W0 : Submodule (ZMod 2) (Graph 7)) ≤ 3 := by
    calc Module.finrank (ZMod 2) (V ⊓ W0 : Submodule (ZMod 2) (Graph 7))
        ≤ Module.finrank (ZMod 2) W0 := Submodule.finrank_mono inf_le_right
      _ = 3 := finrank_W0
  have hinv_V1 : IsPermInvariant perm7_c7 (V ⊓ W1 : Submodule (ZMod 2) (Graph 7)) :=
    fun G hG => ⟨hinv G hG.1, isPermInvariant_W1 G hG.2⟩
  have hinv_V2 : IsPermInvariant perm7_c7 (V ⊓ W2 : Submodule (ZMod 2) (Graph 7)) :=
    fun G hG => ⟨hinv G hG.1, isPermInvariant_W2 G hG.2⟩
  have hd1 := finrank_mod_three_of_sub_W1 (U := V ⊓ W1) inf_le_right hinv_V1
  have hd2 := finrank_mod_three_of_sub_W2 (U := V ⊓ W2) inf_le_right hinv_V2
  -- Case 1: dim(V ∩ W0) = 3 implies V ∩ W0 = W0, so pure distance-1 7-cycle C_7 ∈ V
  by_cases h0eq3 : Module.finrank (ZMod 2) (V ⊓ W0 : Submodule (ZMod 2) (Graph 7)) = 3
  · have hW0_eq : (V ⊓ W0 : Submodule (ZMod 2) (Graph 7)) = W0 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (h0eq3.trans finrank_W0.symm)
    have hC7_mem : embed0 (true, false, false) ∈ V := by
      have : embed0 (true, false, false) ∈ (V ⊓ W0 : Submodule (ZMod 2) (Graph 7)) := by
        rw [hW0_eq]; exact embed0_mem_W0 (true, false, false)
      exact this.1
    have hC7_ne : embed0 (true, false, false) ≠ 0 := by
      intro h0
      have hfalse : embed0 (true, false, false) = embed0 (false, false, false) :=
        h0.trans (by simp [embed0, masksToGraph_zero])
      have := embed0_injective hfalse
      cases this
    have hC7_tf : ¬ HasTriangle (embed0 (true, false, false)) := by
      unfold embed0
      exact not_hasTriangle_of_hasTri7_false (by decide)
    exact hC7_tf (hopt.1 _ hC7_mem hC7_ne)
  -- Otherwise dim(V ∩ W0) = 0 and (dim V1, dim V2) ∈ {(9,0), (0,9), (6,3), (3,6)}
  rcases hd1 with h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2
  all_goals try omega
  · -- (0, 9): V ∩ W2 = W2, pure orbit-1 mask2 c1 ∈ V (triangle-free)
    have hW2_eq : (V ⊓ W2 : Submodule (ZMod 2) (Graph 7)) = W2 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (h2.trans finrank_W2.symm)
    have hm_mem : embed2 (.c1, .c0, .c0) ∈ V := by
      have : embed2 (.c1, .c0, .c0) ∈ (V ⊓ W2 : Submodule (ZMod 2) (Graph 7)) := by
        rw [hW2_eq]; exact embed2_mem_W2 (.c1, .c0, .c0)
      exact this.1
    have hm_ne : embed2 (.c1, .c0, .c0) ≠ 0 := by
      intro h0
      have := embed2_injective (h0.trans embed2_zero.symm)
      cases this
    exact not_hasTriangle_of_hasTri7_false (m1 := mask2 .c1) (m2 := mask2 .c0) (m3 := mask2 .c0)
      (by decide) (hopt.1 _ hm_mem hm_ne)
  · -- (3, 6): conjugate V by refl7 to reduce to (6, 3)
    let V' := permSubmodule refl7 V
    have hopt' : IsOptimalLinearTriangleCode V' :=
      isOptimalLinearTriangleCode_permSubmodule refl7 hopt
    have hsemi_inv : refl7 * perm7_c7⁻¹ = perm7_c7 * refl7 := by
      ext x; fin_cases x <;> decide
    have hinv' : IsPermInvariant perm7_c7 V' :=
      isPermInvariant_permSubmodule_conj hsemi_inv (isPermInvariant_inv hinv)
    have hmap1 : permSubmodule refl7 (V ⊓ W2) = V' ⊓ W1 := by
      ext G
      simp only [Submodule.mem_inf, mem_permSubmodule_iff, V']
      have hrefl_inv : refl7⁻¹ = refl7 := by ext x; fin_cases x <;> decide
      rw [hrefl_inv]
      constructor
      · rintro ⟨hV, hW2⟩
        refine ⟨hV, ?_⟩
        rw [mem_W1_iff]
        have h2' := (mem_W2_iff _).mp hW2
        have h := congrArg (permGraph refl7) h2'
        rw [permGraph_refl7_P2, ← permGraph_mul,
          (show refl7 * refl7 = 1 by ext x; fin_cases x <;> decide), permGraph_one] at h
        exact h
      · rintro ⟨hV, hW1⟩
        refine ⟨hV, ?_⟩
        rw [mem_W2_iff]
        have h1' := (mem_W1_iff _).mp hW1
        have h := congrArg (permGraph refl7) h1'
        rw [permGraph_refl7_P1] at h
        exact h
    have hmap2 : permSubmodule refl7 (V ⊓ W1) = V' ⊓ W2 := by
      ext G
      simp only [Submodule.mem_inf, mem_permSubmodule_iff, V']
      have hrefl_inv : refl7⁻¹ = refl7 := by ext x; fin_cases x <;> decide
      rw [hrefl_inv]
      constructor
      · rintro ⟨hV, hW1⟩
        refine ⟨hV, ?_⟩
        rw [mem_W2_iff]
        have h1' := (mem_W1_iff _).mp hW1
        have h := congrArg (permGraph refl7) h1'
        rw [permGraph_refl7_P1, ← permGraph_mul,
          (show refl7 * refl7 = 1 by ext x; fin_cases x <;> decide), permGraph_one] at h
        exact h
      · rintro ⟨hV, hW2⟩
        refine ⟨hV, ?_⟩
        rw [mem_W1_iff]
        have h2' := (mem_W2_iff _).mp hW2
        have h := congrArg (permGraph refl7) h2'
        rw [permGraph_refl7_P2] at h
        exact h
    have h1' : Module.finrank (ZMod 2) (V' ⊓ W1 : Submodule (ZMod 2) (Graph 7)) = 6 := by
      rw [← hmap1]
      unfold permSubmodule
      rw [(Submodule.equivMapOfInjective (permGraphLin refl7).toLinearMap
        (permGraphLin refl7).injective (V ⊓ W2)).finrank_eq.symm, h2]
    have h2' : Module.finrank (ZMod 2) (V' ⊓ W2 : Submodule (ZMod 2) (Graph 7)) = 3 := by
      rw [← hmap2]
      unfold permSubmodule
      rw [(Submodule.equivMapOfInjective (permGraphLin refl7).toLinearMap
        (permGraphLin refl7).injective (V ⊓ W1)).finrank_eq.symm, h1]
    exact no_perm7_c7_case_6_3 hopt'.1 hinv' h1' h2'
  · -- (6, 3): direct elimination
    exact no_perm7_c7_case_6_3 hopt.1 hinv h1 h2
  · -- (9, 0): V ∩ W1 = W1, pure orbit-1 mask1 c1 ∈ V (triangle-free)
    have hW1_eq : (V ⊓ W1 : Submodule (ZMod 2) (Graph 7)) = W1 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans finrank_W1.symm)
    have hm_mem : embed1 (.c1, .c0, .c0) ∈ V := by
      have : embed1 (.c1, .c0, .c0) ∈ (V ⊓ W1 : Submodule (ZMod 2) (Graph 7)) := by
        rw [hW1_eq]; exact embed1_mem_W1 (.c1, .c0, .c0)
      exact this.1
    have hm_ne : embed1 (.c1, .c0, .c0) ≠ 0 := by
      intro h0
      have := embed1_injective (h0.trans embed1_zero.symm)
      cases this
    exact not_hasTriangle_of_hasTri7_false (m1 := mask1 .c1) (m2 := mask1 .c0) (m3 := mask1 .c0)
      (by decide) (hopt.1 _ hm_mem hm_ne)

/-! ### All 15 partitions of `≤ 7` into parts `≥ 2` and their concrete representatives in `S_7` -/

private lemma multiset_ge_two_sum_le_one {s : Multiset ℕ}
    (h2 : ∀ m ∈ s, 2 ≤ m) (hs : s.sum ≤ 1) : s = 0 := by
  by_contra hne
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have ha2 := h2 a ha
  have hle : a ≤ s.sum := Multiset.le_sum_of_mem ha
  omega

private lemma multiset_ge_two_sum_le_three {s : Multiset ℕ}
    (h2 : ∀ m ∈ s, 2 ≤ m) (hs : s.sum ≤ 3) :
    s = 0 ∨ s = {2} ∨ s = {3} := by
  by_cases h0 : s = 0
  · exact Or.inl h0
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
    have hcons := (Multiset.cons_erase ha).symm
    have ha2 := h2 a ha
    rw [hcons, Multiset.sum_cons] at hs
    have ht0 : s.erase a = 0 :=
      multiset_ge_two_sum_le_one (s := s.erase a)
        (fun m hm => h2 m (Multiset.mem_of_mem_erase hm)) (by omega)
    rw [hcons, ht0]
    have ha_cases : a = 2 ∨ a = 3 := by omega
    rcases ha_cases with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private lemma multiset_ge_two_sum_le_five {s : Multiset ℕ}
    (h2 : ∀ m ∈ s, 2 ≤ m) (hs : s.sum ≤ 5) :
    s = 0 ∨ s = {2} ∨ s = {2, 2} ∨ s = {3} ∨ s = {3, 2} ∨ s = {4} ∨ s = {5} := by
  by_cases h0 : s = 0
  · exact Or.inl h0
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
    have hcons := (Multiset.cons_erase ha).symm
    have ha2 := h2 a ha
    rw [hcons, Multiset.sum_cons] at hs
    have ht := multiset_ge_two_sum_le_three (s := s.erase a)
      (fun m hm => h2 m (Multiset.mem_of_mem_erase hm)) (by omega)
    rw [hcons]
    rcases ht with ht0 | ht2 | ht3
    · rw [ht0] at hs ⊢
      have : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by simp at hs; omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    · rw [ht2] at hs ⊢
      have : a = 2 ∨ a = 3 := by simp at hs; omega
      rcases this with rfl | rfl <;> simp
    · rw [ht3] at hs ⊢
      have : a = 2 := by simp at hs; omega
      subst this
      right; right; right; right; left
      exact Multiset.cons_swap 2 3 0

private lemma multiset_ge_two_sum_le_seven {s : Multiset ℕ}
    (h2 : ∀ m ∈ s, 2 ≤ m) (hs : s.sum ≤ 7) :
    s = 0 ∨ s = {2} ∨ s = {2, 2} ∨ s = {2, 2, 2} ∨ s = {3} ∨ s = {3, 2} ∨
    s = {3, 2, 2} ∨ s = {3, 3} ∨ s = {4} ∨ s = {4, 2} ∨ s = {4, 3} ∨
    s = {5} ∨ s = {5, 2} ∨ s = {6} ∨ s = {7} := by
  by_cases h0 : s = 0
  · exact Or.inl h0
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
    have hcons := (Multiset.cons_erase ha).symm
    have ha2 := h2 a ha
    rw [hcons, Multiset.sum_cons] at hs
    have ht := multiset_ge_two_sum_le_five (s := s.erase a)
      (fun m hm => h2 m (Multiset.mem_of_mem_erase hm)) (by omega)
    rw [hcons]
    rcases ht with ht0 | ht2 | ht22 | ht3 | ht32 | ht4 | ht5
    · rw [ht0] at hs ⊢
      have : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by simp at hs; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [ht2] at hs ⊢
      have : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by simp at hs; omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    · rw [ht22] at hs ⊢
      have : a = 2 ∨ a = 3 := by simp at hs; omega
      rcases this with rfl | rfl <;> simp
    · rw [ht3] at hs ⊢
      have : a = 2 ∨ a = 3 ∨ a = 4 := by simp at hs; omega
      rcases this with rfl | rfl | rfl
      · right; right; right; right; right; left; exact Multiset.cons_swap 2 3 0
      · simp
      · simp
    · rw [ht32] at hs ⊢
      have : a = 2 := by simp at hs; omega
      subst this
      right; right; right; right; right; right; left
      exact Multiset.cons_swap 2 3 {2}
    · rw [ht4] at hs ⊢
      have : a = 2 ∨ a = 3 := by simp at hs; omega
      rcases this with rfl | rfl
      · right; right; right; right; right; right; right; right; right; left
        exact Multiset.cons_swap 2 4 0
      · right; right; right; right; right; right; right; right; right; right; left
        exact Multiset.cons_swap 3 4 0
    · rw [ht5] at hs ⊢
      have : a = 2 := by simp at hs; omega
      subst this
      right; right; right; right; right; right; right; right; right; right; right; right; left
      exact Multiset.cons_swap 2 5 0

private def fourCycle0123 : Equiv.Perm (Fin 7) where
  toFun := ![1, 2, 3, 0, 4, 5, 6]
  invFun := ![3, 0, 1, 2, 4, 5, 6]
  left_inv := by decide
  right_inv := by decide

private lemma cycleType_threeCycle_012 : (threeCycle (0 : Fin 7) 1 2).cycleType = {3} := by
  have hc : (threeCycle (0 : Fin 7) 1 2).IsCycle := by
    refine ⟨0, by decide, fun y hy => ?_⟩
    fin_cases y
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact absurd rfl hy
  rw [hc.cycleType]
  have hs : (threeCycle (0 : Fin 7) 1 2).support.card = 3 := by decide
  rw [hs]

private lemma cycleType_threeCycle_456 : (threeCycle (4 : Fin 7) 5 6).cycleType = {3} := by
  have hc : (threeCycle (4 : Fin 7) 5 6).IsCycle := by
    refine ⟨4, by decide, fun y hy => ?_⟩
    fin_cases y
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  rw [hc.cycleType]
  have hs : (threeCycle (4 : Fin 7) 5 6).support.card = 3 := by decide
  rw [hs]

private lemma cycleType_fourCycle0123 : fourCycle0123.cycleType = {4} := by
  have hc : fourCycle0123.IsCycle := by
    refine ⟨0, by decide, fun y hy => ?_⟩
    fin_cases y
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact absurd rfl hy
  rw [hc.cycleType]
  have hs : fourCycle0123.support.card = 4 := by decide
  rw [hs]

private lemma cycleType_perm7_c5 : perm7_c5.cycleType = {5} := by
  have hc : perm7_c5.IsCycle := by
    refine ⟨0, by decide, fun y hy => ?_⟩
    fin_cases y
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact absurd rfl hy
    · exact absurd rfl hy
  rw [hc.cycleType]
  have hs : perm7_c5.support.card = 5 := by decide
  rw [hs]

private lemma cycleType_perm7_c6 : perm7_c6.cycleType = {6} := by
  have hc : perm7_c6.IsCycle := by
    refine ⟨0, by decide, fun y hy => ?_⟩
    fin_cases y
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact absurd rfl hy
  rw [hc.cycleType]
  have hs : perm7_c6.support.card = 6 := by decide
  rw [hs]

private lemma cycleType_perm7_c7 : perm7_c7.cycleType = {7} := by
  have hc : perm7_c7.IsCycle := by
    refine ⟨0, by decide, fun y hy => ?_⟩
    fin_cases y
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩
  rw [hc.cycleType]
  have hs : perm7_c7.support.card = 7 := by decide
  rw [hs]

private lemma cycleType_swap_fin7 {a b : Fin 7} (hab : a ≠ b) :
    (Equiv.swap a b).cycleType = {2} := by
  have hc : (Equiv.swap a b).IsCycle := by
    refine ⟨a, by simp; exact hab.symm, fun y hy => ?_⟩
    by_cases hya : y = a
    · exact ⟨0, by simp [hya]⟩
    · by_cases hyb : y = b
      · exact ⟨1, by simp [hyb]⟩
      · exfalso; exact hy (Equiv.swap_apply_of_ne_of_ne hya hyb)
  rw [hc.cycleType]
  have hs : (Equiv.swap a b).support = {a, b} := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra h
      push Not at h
      exact hx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
    · rintro (rfl | rfl)
      · simp; exact hab.symm
      · simp; exact hab
  rw [hs, Finset.card_pair hab]

private lemma cycleType_perm7_z3 : perm7_z3.cycleType = {3, 3} := by
  have heq : perm7_z3 = threeCycle (0 : Fin 7) 1 2 * threeCycle (4 : Fin 7) 5 6 := by
    ext x; fin_cases x <;> decide
  have hdisj : (threeCycle (0 : Fin 7) 1 2).Disjoint (threeCycle (4 : Fin 7) 5 6) := by
    intro x; fin_cases x <;> decide
  rw [heq, Equiv.Perm.Disjoint.cycleType_mul hdisj, cycleType_threeCycle_012,
    cycleType_threeCycle_456]
  simp

private lemma cycleType_perm7_c6_cube : (perm7_c6 ^ 3).cycleType = {2, 2, 2} := by
  have heq : perm7_c6 ^ 3 =
      Equiv.swap (0 : Fin 7) 3 * (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5) := by
    ext x; fin_cases x <;> decide
  have hd1 : (Equiv.swap (0 : Fin 7) 3).Disjoint
      (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5) := by
    intro x; fin_cases x <;> decide
  have hd2 : (Equiv.swap (1 : Fin 7) 4).Disjoint (Equiv.swap (2 : Fin 7) 5) := by
    intro x; fin_cases x <;> decide
  rw [heq, Equiv.Perm.Disjoint.cycleType_mul hd1, Equiv.Perm.Disjoint.cycleType_mul hd2,
    cycleType_swap_fin7 (by decide : (0 : Fin 7) ≠ 3),
    cycleType_swap_fin7 (by decide : (1 : Fin 7) ≠ 4),
    cycleType_swap_fin7 (by decide : (2 : Fin 7) ≠ 5)]
  simp

private lemma no_optimal_invariant_of_cycleType_eq {π r : Equiv.Perm (Fin 7)}
    (hct : π.cycleType = r.cycleType)
    (hno : ∀ V : Submodule (ZMod 2) (Graph 7),
      IsOptimalLinearTriangleCode V → ¬ IsPermInvariant r V) :
    ¬ ∃ V : Submodule (ZMod 2) (Graph 7),
      IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V := by
  rintro ⟨V, hopt, hinv⟩
  have hconj : IsConj π r := Equiv.Perm.isConj_iff_cycleType_eq.mpr hct
  rcases hconj with ⟨σ, hsemi⟩
  exact hno (permSubmodule σ V) (isOptimalLinearTriangleCode_permSubmodule σ hopt)
    (isPermInvariant_permSubmodule_conj hsemi hinv)

end TriangleFreeCodeCap

@[expose] public section

namespace TriangleFreeCodeCap

/-- Conjugacy invariance of having an invariant optimal linear triangle code. -/
theorem exists_optimal_invariant_of_isConj {n : ℕ} {π τ : Equiv.Perm (Fin n)}
    (hconj : IsConj π τ) :
    (∃ V : Submodule (ZMod 2) (Graph n),
      IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V) ↔
    (∃ V : Submodule (ZMod 2) (Graph n),
      IsOptimalLinearTriangleCode V ∧ IsPermInvariant τ V) := by
  constructor
  · rintro ⟨V, hopt, hinv⟩
    rcases hconj with ⟨σ, hsemi⟩
    exact ⟨permSubmodule σ V, isOptimalLinearTriangleCode_permSubmodule σ hopt,
      isPermInvariant_permSubmodule_conj hsemi hinv⟩
  · rintro ⟨V, hopt, hinv⟩
    rcases hconj.symm with ⟨σ, hsemi⟩
    exact ⟨permSubmodule σ V, isOptimalLinearTriangleCode_permSubmodule σ hopt,
      isPermInvariant_permSubmodule_conj hsemi hinv⟩

/-- No optimal linear triangle code on 7 vertices is invariant under the 7-cycle `perm7_c7`. -/
theorem no_perm7_c7_invariant_optimal_code
    (V : Submodule (ZMod 2) (Graph 7))
    (hopt : IsOptimalLinearTriangleCode V) :
    ¬ IsPermInvariant perm7_c7 V :=
  no_perm7_c7_invariant_optimal_code_aux V hopt

/-- **Proposition `prop:seventypes`:** A permutation `π` of 7 vertices leaves some optimal
linear triangle code on 7 vertices invariant if and only if its cycle type is `1^7`, `2^3 1`,
`3^2 1`, `5 1^2`, or `6 1` (in Mathlib's `Equiv.Perm.cycleType`, recording cycle lengths `≥ 2`:
`0`, `{2, 2, 2}`, `{3, 3}`, `{5}`, or `{6}`). -/
theorem paper_seven_types (π : Equiv.Perm (Fin 7)) :
    (∃ V : Submodule (ZMod 2) (Graph 7),
      IsOptimalLinearTriangleCode V ∧ IsPermInvariant π V) ↔
    (π.cycleType = 0 ∨ π.cycleType = {2, 2, 2} ∨ π.cycleType = {3, 3} ∨
      π.cycleType = {5} ∨ π.cycleType = {6}) := by
  constructor
  · intro hex
    have h2 : ∀ m ∈ π.cycleType, 2 ≤ m := fun _ hm => Equiv.Perm.two_le_of_mem_cycleType hm
    have hsum : π.cycleType.sum ≤ 7 := by
      rw [Equiv.Perm.sum_cycleType]
      calc π.support.card ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_univ _
        _ = 7 := by simp
    rcases multiset_ge_two_sum_le_seven h2 hsum with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · -- {2}: swap 0 1
      exfalso
      refine no_optimal_invariant_of_cycleType_eq (r := Equiv.swap (0 : Fin 7) 1) ?_ ?_ hex
      · rw [h, cycleType_swap_fin7 (by decide : (0 : Fin 7) ≠ 1)]
      · intro V hopt
        exact no_perm_with_forbidden_pow_n7 V hopt
          (Or.inl ⟨1, 0, 1, by decide, pow_one _⟩)
    · -- {2, 2}: doubleTransposition 0 1 2 3
      exfalso
      refine no_optimal_invariant_of_cycleType_eq (r := doubleTransposition (0 : Fin 7) 1 2 3) ?_ ?_ hex
      · have hd : (Equiv.swap (0 : Fin 7) 1).Disjoint (Equiv.swap (2 : Fin 7) 3) := by
          intro x; fin_cases x <;> decide
        rw [h, doubleTransposition, Equiv.Perm.Disjoint.cycleType_mul hd,
          cycleType_swap_fin7 (by decide : (0 : Fin 7) ≠ 1),
          cycleType_swap_fin7 (by decide : (2 : Fin 7) ≠ 3)]; simp
      · intro V hopt
        exact no_perm_with_forbidden_pow_n7 V hopt
          (Or.inr (Or.inr ⟨1, 0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide,
            by decide, pow_one _⟩))
    · exact Or.inr (Or.inl h)
    · -- {3}: threeCycle 0 1 2
      exfalso
      refine no_optimal_invariant_of_cycleType_eq (r := threeCycle (0 : Fin 7) 1 2) ?_ ?_ hex
      · rw [h, cycleType_threeCycle_012]
      · intro V hopt
        exact no_perm_with_forbidden_pow_n7 V hopt
          (Or.inr (Or.inl ⟨1, 0, 1, 2, by decide, by decide, by decide, pow_one _⟩))
    · -- {3, 2}: threeCycle 0 1 2 * swap 3 4 (cube = swap 3 4)
      exfalso
      let r := threeCycle (0 : Fin 7) 1 2 * Equiv.swap (3 : Fin 7) 4
      refine no_optimal_invariant_of_cycleType_eq (r := r) ?_ ?_ hex
      · have hd : (threeCycle (0 : Fin 7) 1 2).Disjoint (Equiv.swap (3 : Fin 7) 4) := by
          intro x; fin_cases x <;> decide
        dsimp only [r]
        rw [h, Equiv.Perm.Disjoint.cycleType_mul hd, cycleType_threeCycle_012,
          cycleType_swap_fin7 (by decide : (3 : Fin 7) ≠ 4)]; simp
      · intro V hopt
        exact no_perm_with_forbidden_pow_n7 V hopt
          (Or.inl ⟨3, 3, 4, by decide, by ext x; fin_cases x <;> decide⟩)
    · -- {3, 2, 2}: threeCycle 0 1 2 * doubleTransposition 3 4 5 6 (cube = doubleTransposition 3 4 5 6)
      exfalso
      let r := threeCycle (0 : Fin 7) 1 2 * doubleTransposition (3 : Fin 7) 4 5 6
      refine no_optimal_invariant_of_cycleType_eq (r := r) ?_ ?_ hex
      · have hd1 : (threeCycle (0 : Fin 7) 1 2).Disjoint (doubleTransposition (3 : Fin 7) 4 5 6) := by
          intro x; fin_cases x <;> decide
        have hd2 : (Equiv.swap (3 : Fin 7) 4).Disjoint (Equiv.swap (5 : Fin 7) 6) := by
          intro x; fin_cases x <;> decide
        dsimp only [r]
        rw [h, Equiv.Perm.Disjoint.cycleType_mul hd1, cycleType_threeCycle_012, doubleTransposition,
          Equiv.Perm.Disjoint.cycleType_mul hd2,
          cycleType_swap_fin7 (by decide : (3 : Fin 7) ≠ 4),
          cycleType_swap_fin7 (by decide : (5 : Fin 7) ≠ 6)]
        simp
        exact Multiset.cons_swap 3 2 {2}
      · intro V hopt
        exact no_perm_with_forbidden_pow_n7 V hopt
          (Or.inr (Or.inr ⟨3, 3, 4, 5, 6, by decide, by decide, by decide, by decide, by decide,
            by decide, by ext x; fin_cases x <;> decide⟩))
    · exact Or.inr (Or.inr (Or.inl h))
    · -- {4}: fourCycle0123 (square = doubleTransposition 0 2 1 3)
      exfalso
      refine no_optimal_invariant_of_cycleType_eq (r := fourCycle0123) ?_ ?_ hex
      · rw [h, cycleType_fourCycle0123]
      · intro V hopt
        exact no_perm_with_forbidden_pow_n7 V hopt
          (Or.inr (Or.inr ⟨2, 0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide,
            by decide, by ext x; fin_cases x <;> decide⟩))
    · -- {4, 2}: fourCycle0123 * swap 4 5 (square = doubleTransposition 0 2 1 3)
      exfalso
      let r := fourCycle0123 * Equiv.swap (4 : Fin 7) 5
      refine no_optimal_invariant_of_cycleType_eq (r := r) ?_ ?_ hex
      · have hd : fourCycle0123.Disjoint (Equiv.swap (4 : Fin 7) 5) := by
          intro x; fin_cases x <;> decide
        dsimp only [r]
        rw [h, Equiv.Perm.Disjoint.cycleType_mul hd, cycleType_fourCycle0123,
          cycleType_swap_fin7 (by decide : (4 : Fin 7) ≠ 5)]; simp
      · intro V hopt
        exact no_perm_with_forbidden_pow_n7 V hopt
          (Or.inr (Or.inr ⟨2, 0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide,
            by decide, by ext x; fin_cases x <;> decide⟩))
    · -- {4, 3}: fourCycle0123 * threeCycle 4 5 6 (4th power = threeCycle 4 5 6)
      exfalso
      let r := fourCycle0123 * threeCycle (4 : Fin 7) 5 6
      refine no_optimal_invariant_of_cycleType_eq (r := r) ?_ ?_ hex
      · have hd : fourCycle0123.Disjoint (threeCycle (4 : Fin 7) 5 6) := by
          intro x; fin_cases x <;> decide
        dsimp only [r]
        rw [h, Equiv.Perm.Disjoint.cycleType_mul hd, cycleType_fourCycle0123,
          cycleType_threeCycle_456]; simp
      · intro V hopt
        exact no_perm_with_forbidden_pow_n7 V hopt
          (Or.inr (Or.inl ⟨4, 4, 5, 6, by decide, by decide, by decide,
            by ext x; fin_cases x <;> decide⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · -- {5, 2}: perm7_c5 * swap 5 6 (5th power = swap 5 6)
      exfalso
      let r := perm7_c5 * Equiv.swap (5 : Fin 7) 6
      refine no_optimal_invariant_of_cycleType_eq (r := r) ?_ ?_ hex
      · have hd : perm7_c5.Disjoint (Equiv.swap (5 : Fin 7) 6) := by
          intro x; fin_cases x <;> decide
        dsimp only [r]
        rw [h, Equiv.Perm.Disjoint.cycleType_mul hd, cycleType_perm7_c5,
          cycleType_swap_fin7 (by decide : (5 : Fin 7) ≠ 6)]; simp
      · intro V hopt
        exact no_perm_with_forbidden_pow_n7 V hopt
          (Or.inl ⟨5, 5, 6, by decide, by ext x; fin_cases x <;> decide⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · -- {7}: perm7_c7 (eliminated by GF(8) module decomposition)
      exfalso
      exact no_optimal_invariant_of_cycleType_eq (r := perm7_c7)
        (by rw [h, cycleType_perm7_c7]) no_perm7_c7_invariant_optimal_code hex
  · rintro (h | h | h | h | h)
    · have hconj : IsConj (1 : Equiv.Perm (Fin 7)) π :=
        Equiv.Perm.isConj_iff_cycleType_eq.mpr (by rw [Equiv.Perm.cycleType_one, h])
      exact (exists_optimal_invariant_of_isConj hconj).mp
        ⟨code7_main, code7_main_optimal, fun G hG => by simpa [permGraph_one] using hG⟩
    · have hconj : IsConj (perm7_c6 ^ 3) π :=
        Equiv.Perm.isConj_iff_cycleType_eq.mpr (by rw [cycleType_perm7_c6_cube, h])
      exact (exists_optimal_invariant_of_isConj hconj).mp
        ⟨code7_c6, code7_c6_optimal, isPermInvariant_pow code7_c6_invariant 3⟩
    · have hconj : IsConj perm7_z3 π :=
        Equiv.Perm.isConj_iff_cycleType_eq.mpr (by rw [cycleType_perm7_z3, h])
      exact (exists_optimal_invariant_of_isConj hconj).mp
        ⟨code7_z3, code7_z3_optimal, code7_z3_invariant⟩
    · have hconj : IsConj perm7_c5 π :=
        Equiv.Perm.isConj_iff_cycleType_eq.mpr (by rw [cycleType_perm7_c5, h])
      exact (exists_optimal_invariant_of_isConj hconj).mp
        ⟨code7_c5, code7_c5_optimal, code7_c5_invariant⟩
    · have hconj : IsConj perm7_c6 π :=
        Equiv.Perm.isConj_iff_cycleType_eq.mpr (by rw [cycleType_perm7_c6, h])
      exact (exists_optimal_invariant_of_isConj hconj).mp
        ⟨code7_c6, code7_c6_optimal, code7_c6_invariant⟩

end TriangleFreeCodeCap

end
