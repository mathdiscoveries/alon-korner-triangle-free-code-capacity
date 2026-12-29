module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import TriangleFreeCodeCap.Basic
public import TriangleFreeCodeCap.SymmetryNoGo

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Explicit Pure-Kernel Witnesses for `M_K3(n)` (`n = 3..8`), `M_Codd(8) = 4096`, Symmetric `n = 7` Codes, & `n = 8` Structure

The kernel checks all proofs. Large finite checks use `decide +kernel` and smaller checks
also use plain `decide` (`allow_native_decide: false`, zero `set_option`, zero `native_decide`).

1. **Verified 28-bit Boolean graph representation (`GMask`):**
   - Flat 28-`Bool` structure covering all simple graphs on `n ≤ 8` vertices, with exact
     homomorphism bridge `GMask.toGraph n : GMask → Graph n`, XOR = symmetric difference,
     soundness of the short-circuiting 56-triple test for valid masks (`hasTriangle_sound`),
     depth-`k` binary-tree span verifier `checkSpan_sound`, and single-pass weight histogram `histSpan_get`.
2. **Small printed cases (`n = 3, 4, 5, 6`):**
   - `M_K3 3 = 2`, `M_K3 4 = 4`, `M_K3 5 = 16`, `M_K3 6 = 64` (and matching `M_Codd`),
     each attained by an explicit systematic linear triangle code.
3. **Headline `n = 7` (`basis7.txt`):**
   - Exact 9-vector basis from `candidates.json` (`dim = 9`, `512` distinct graphs, every
     nonzero codeword contains a triangle): Alon–Gujgiczer–Körner–Milojević–Simonyi
     (SIDMA 2023, p. 395) established **`M_Codd 7 = 512`**, while this seven-vertex
     contribution determines the triangle-code value **`M_K3 7 = 512`** and provides an
     explicit 9-dimensional linear triangle-code witness attaining both.
4. **Symmetric `n = 7` optimal linear triangle codes:**
   - `code7_z3` (invariant under `(0 1 2)(4 5 6)` of order `3`),
   - `code7_c5` (invariant under `(0 1 2 3 4)` of order `5`),
   - `code7_c6` (invariant under `(0 1 2 3 4 5)` of order `6`).
5. **Headline `n = 8` (`basis8_c7.txt`) & Exact Structural Theorems:**
   - Exact 12-vector basis from `candidates.json` (`dim = 12`, `4,096` distinct graphs),
     proving **`M_K3 8 = 4096`** and **`M_Codd 8 = 4096`**.
   - Exact invariance under the 7-cycle `σ₇ = (0 1 2 3 4 5 6)(7)` of order `7`.
   - Contains `K_8`, hence closed under edge-complementation.
   - Exact full weight distribution (`0:1, 4:7, 6:14, 8:105, 10:336, 12:847, 14:1476, 16:847,
     18:336, 20:105, 22:14, 24:7, 28:1`; all weights even).
   - The 7 weight-4 codewords are precisely the 7 Fano-plane triples `{i, i+1, i+5} mod 7`
     each paired with the spoke `{i+3, 7}`.
6. **Second `n = 8` Optimal Code (`sat/t8_basis.txt`) & Non-Uniqueness up to `S_8`:**
   - `code8_t8` is a second 12-dimensional optimal linear triangle code on `Fin 8` (also
     `Z_7`-invariant and containing `K_8`), with `weightCount code8_t8 4 = 0`, proving
     `∀ π : Equiv.Perm (Fin 8), permSubmodule π code8_c7 ≠ code8_t8`.
-/

@[expose] public section

namespace TriangleFreeCodeCap

open Finset

/-! ## Section 1: Fast 28-Bit `GMask` Representation and Bridge to `Graph n` -/

/-- Flat 28-Boolean representation of any simple graph on `n ≤ 8` vertices. -/
structure GMask where
  b01 : Bool
  b02 : Bool
  b03 : Bool
  b04 : Bool
  b05 : Bool
  b06 : Bool
  b07 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
  b15 : Bool
  b16 : Bool
  b17 : Bool
  b23 : Bool
  b24 : Bool
  b25 : Bool
  b26 : Bool
  b27 : Bool
  b34 : Bool
  b35 : Bool
  b36 : Bool
  b37 : Bool
  b45 : Bool
  b46 : Bool
  b47 : Bool
  b56 : Bool
  b57 : Bool
  b67 : Bool
  deriving DecidableEq

namespace GMask

/-- Fast conditional XOR (`if b then !a else a`), minimizing kernel thunk depth when `b` is a
constant basis bit. -/
def bxor (a b : Bool) : Bool :=
  if b then !a else a

lemma bxor_eq_xor (a b : Bool) : bxor a b = Bool.xor a b := by
  cases a <;> cases b <;> rfl

/-- The empty graph mask. -/
def zero : GMask :=
  ⟨false, false, false, false, false, false, false,
   false, false, false, false, false, false,
   false, false, false, false, false,
   false, false, false, false,
   false, false, false,
   false, false,
   false⟩

/-- The complete graph `K_8` mask. -/
def complete8 : GMask :=
  ⟨true, true, true, true, true, true, true,
   true, true, true, true, true, true,
   true, true, true, true, true,
   true, true, true, true,
   true, true, true,
   true, true,
   true⟩

/-- Bitwise XOR (symmetric difference) of two graph masks. -/
def xor (x y : GMask) : GMask :=
  ⟨bxor x.b01 y.b01, bxor x.b02 y.b02, bxor x.b03 y.b03, bxor x.b04 y.b04,
   bxor x.b05 y.b05, bxor x.b06 y.b06, bxor x.b07 y.b07,
   bxor x.b12 y.b12, bxor x.b13 y.b13, bxor x.b14 y.b14, bxor x.b15 y.b15,
   bxor x.b16 y.b16, bxor x.b17 y.b17,
   bxor x.b23 y.b23, bxor x.b24 y.b24, bxor x.b25 y.b25, bxor x.b26 y.b26, bxor x.b27 y.b27,
   bxor x.b34 y.b34, bxor x.b35 y.b35, bxor x.b36 y.b36, bxor x.b37 y.b37,
   bxor x.b45 y.b45, bxor x.b46 y.b46, bxor x.b47 y.b47,
   bxor x.b56 y.b56, bxor x.b57 y.b57,
   bxor x.b67 y.b67⟩

/-- Short-circuiting emptiness check. -/
def isZero (m : GMask) : Bool :=
  !(m.b01 || m.b02 || m.b03 || m.b04 || m.b05 || m.b06 || m.b07 ||
    m.b12 || m.b13 || m.b14 || m.b15 || m.b16 || m.b17 ||
    m.b23 || m.b24 || m.b25 || m.b26 || m.b27 ||
    m.b34 || m.b35 || m.b36 || m.b37 ||
    m.b45 || m.b46 || m.b47 ||
    m.b56 || m.b57 ||
    m.b67)

/-- Read ordered edge `(u, v)` with `0 ≤ u < v < 8`. -/
def getOrdered (m : GMask) : ℕ → ℕ → Bool
  | 0, 1 => m.b01
  | 0, 2 => m.b02
  | 0, 3 => m.b03
  | 0, 4 => m.b04
  | 0, 5 => m.b05
  | 0, 6 => m.b06
  | 0, 7 => m.b07
  | 1, 2 => m.b12
  | 1, 3 => m.b13
  | 1, 4 => m.b14
  | 1, 5 => m.b15
  | 1, 6 => m.b16
  | 1, 7 => m.b17
  | 2, 3 => m.b23
  | 2, 4 => m.b24
  | 2, 5 => m.b25
  | 2, 6 => m.b26
  | 2, 7 => m.b27
  | 3, 4 => m.b34
  | 3, 5 => m.b35
  | 3, 6 => m.b36
  | 3, 7 => m.b37
  | 4, 5 => m.b45
  | 4, 6 => m.b46
  | 4, 7 => m.b47
  | 5, 6 => m.b56
  | 5, 7 => m.b57
  | 6, 7 => m.b67
  | _, _ => false

/-- Symmetric edge lookup on vertex indices `u, v : ℕ`. -/
def getEdge (m : GMask) (u v : ℕ) : Bool :=
  if u < v then m.getOrdered u v else if v < u then m.getOrdered v u else false

/-- Set ordered edge `(u, v)` to `true`. -/
def setOrdered (m : GMask) : ℕ → ℕ → GMask
  | 0, 1 => { m with b01 := true }
  | 0, 2 => { m with b02 := true }
  | 0, 3 => { m with b03 := true }
  | 0, 4 => { m with b04 := true }
  | 0, 5 => { m with b05 := true }
  | 0, 6 => { m with b06 := true }
  | 0, 7 => { m with b07 := true }
  | 1, 2 => { m with b12 := true }
  | 1, 3 => { m with b13 := true }
  | 1, 4 => { m with b14 := true }
  | 1, 5 => { m with b15 := true }
  | 1, 6 => { m with b16 := true }
  | 1, 7 => { m with b17 := true }
  | 2, 3 => { m with b23 := true }
  | 2, 4 => { m with b24 := true }
  | 2, 5 => { m with b25 := true }
  | 2, 6 => { m with b26 := true }
  | 2, 7 => { m with b27 := true }
  | 3, 4 => { m with b34 := true }
  | 3, 5 => { m with b35 := true }
  | 3, 6 => { m with b36 := true }
  | 3, 7 => { m with b37 := true }
  | 4, 5 => { m with b45 := true }
  | 4, 6 => { m with b46 := true }
  | 4, 7 => { m with b47 := true }
  | 5, 6 => { m with b56 := true }
  | 5, 7 => { m with b57 := true }
  | 6, 7 => { m with b67 := true }
  | _, _ => m

/-- Add undirected edge `(u, v)` to mask `m`. -/
def setEdge (m : GMask) (u v : ℕ) : GMask :=
  if u < v then m.setOrdered u v else if v < u then m.setOrdered v u else m

/-- Build a `GMask` from a human-readable list of edge pairs `(u, v)`. -/
def ofEdges (es : List (ℕ × ℕ)) : GMask :=
  es.foldl (fun m p => m.setEdge p.1 p.2) zero

/-- Checks that `m` has no edges incident to vertices `≥ n`. -/
def validFor (n : ℕ) (m : GMask) : Bool :=
  (decide (7 < n) || !(m.b07 || m.b17 || m.b27 || m.b37 || m.b47 || m.b57 || m.b67)) &&
  (decide (6 < n) || !(m.b06 || m.b16 || m.b26 || m.b36 || m.b46 || m.b56)) &&
  (decide (5 < n) || !(m.b05 || m.b15 || m.b25 || m.b35 || m.b45)) &&
  (decide (4 < n) || !(m.b04 || m.b14 || m.b24 || m.b34)) &&
  (decide (3 < n) || !(m.b03 || m.b13 || m.b23)) &&
  (decide (2 < n) || !(m.b02 || m.b12)) &&
  (decide (1 < n) || !m.b01)

/-- Number of edges (Hamming weight) of `m`. -/
def weight (m : GMask) : ℕ :=
  m.b01.toNat + m.b02.toNat + m.b03.toNat + m.b04.toNat + m.b05.toNat + m.b06.toNat + m.b07.toNat +
  m.b12.toNat + m.b13.toNat + m.b14.toNat + m.b15.toNat + m.b16.toNat + m.b17.toNat +
  m.b23.toNat + m.b24.toNat + m.b25.toNat + m.b26.toNat + m.b27.toNat +
  m.b34.toNat + m.b35.toNat + m.b36.toNat + m.b37.toNat +
  m.b45.toNat + m.b46.toNat + m.b47.toNat +
  m.b56.toNat + m.b57.toNat +
  m.b67.toNat

/-- Factored short-circuiting triangle test over all `C(8, 3) = 56` triples. -/
def hasTriangle (m : GMask) : Bool :=
  (m.b01 && ((m.b02 && m.b12) || (m.b03 && m.b13) || (m.b04 && m.b14) ||
             (m.b05 && m.b15) || (m.b06 && m.b16) || (m.b07 && m.b17))) ||
  (m.b02 && ((m.b03 && m.b23) || (m.b04 && m.b24) || (m.b05 && m.b25) ||
             (m.b06 && m.b26) || (m.b07 && m.b27))) ||
  (m.b03 && ((m.b04 && m.b34) || (m.b05 && m.b35) || (m.b06 && m.b36) || (m.b07 && m.b37))) ||
  (m.b04 && ((m.b05 && m.b45) || (m.b06 && m.b46) || (m.b07 && m.b47))) ||
  (m.b05 && ((m.b06 && m.b56) || (m.b07 && m.b57))) ||
  (m.b06 && (m.b07 && m.b67)) ||
  (m.b12 && ((m.b13 && m.b23) || (m.b14 && m.b24) || (m.b15 && m.b25) ||
             (m.b16 && m.b26) || (m.b17 && m.b27))) ||
  (m.b13 && ((m.b14 && m.b34) || (m.b15 && m.b35) || (m.b16 && m.b36) || (m.b17 && m.b37))) ||
  (m.b14 && ((m.b15 && m.b45) || (m.b16 && m.b46) || (m.b17 && m.b47))) ||
  (m.b15 && ((m.b16 && m.b56) || (m.b17 && m.b57))) ||
  (m.b16 && (m.b17 && m.b67)) ||
  (m.b23 && ((m.b24 && m.b34) || (m.b25 && m.b35) || (m.b26 && m.b36) || (m.b27 && m.b37))) ||
  (m.b24 && ((m.b25 && m.b45) || (m.b26 && m.b46) || (m.b27 && m.b47))) ||
  (m.b25 && ((m.b26 && m.b56) || (m.b27 && m.b57))) ||
  (m.b26 && (m.b27 && m.b67)) ||
  (m.b34 && ((m.b35 && m.b45) || (m.b36 && m.b46) || (m.b37 && m.b47))) ||
  (m.b35 && ((m.b36 && m.b56) || (m.b37 && m.b57))) ||
  (m.b36 && (m.b37 && m.b67)) ||
  (m.b45 && ((m.b46 && m.b56) || (m.b47 && m.b57))) ||
  (m.b46 && (m.b47 && m.b67)) ||
  (m.b56 && (m.b57 && m.b67))

/-- Apply inverse vertex map `invp : ℕ → ℕ` to permute edges of `m`. -/
def perm (invp : ℕ → ℕ) (m : GMask) : GMask :=
  ⟨m.getEdge (invp 0) (invp 1), m.getEdge (invp 0) (invp 2), m.getEdge (invp 0) (invp 3),
   m.getEdge (invp 0) (invp 4), m.getEdge (invp 0) (invp 5), m.getEdge (invp 0) (invp 6),
   m.getEdge (invp 0) (invp 7),
   m.getEdge (invp 1) (invp 2), m.getEdge (invp 1) (invp 3), m.getEdge (invp 1) (invp 4),
   m.getEdge (invp 1) (invp 5), m.getEdge (invp 1) (invp 6), m.getEdge (invp 1) (invp 7),
   m.getEdge (invp 2) (invp 3), m.getEdge (invp 2) (invp 4), m.getEdge (invp 2) (invp 5),
   m.getEdge (invp 2) (invp 6), m.getEdge (invp 2) (invp 7),
   m.getEdge (invp 3) (invp 4), m.getEdge (invp 3) (invp 5), m.getEdge (invp 3) (invp 6),
   m.getEdge (invp 3) (invp 7),
   m.getEdge (invp 4) (invp 5), m.getEdge (invp 4) (invp 6), m.getEdge (invp 4) (invp 7),
   m.getEdge (invp 5) (invp 6), m.getEdge (invp 5) (invp 7),
   m.getEdge (invp 6) (invp 7)⟩

lemma getEdge_symm (m : GMask) (u v : ℕ) : m.getEdge u v = m.getEdge v u := by
  unfold getEdge
  split_ifs <;> first | rfl | omega

lemma getOrdered_zero (u v : ℕ) : zero.getOrdered u v = false := by
  unfold getOrdered
  split <;> rfl

lemma getEdge_zero (u v : ℕ) : zero.getEdge u v = false := by
  unfold getEdge
  split_ifs <;> simp [getOrdered_zero]

lemma getOrdered_xor (x y : GMask) (u v : ℕ) :
    (x.xor y).getOrdered u v = Bool.xor (x.getOrdered u v) (y.getOrdered u v) := by
  unfold getOrdered
  split <;> first | exact bxor_eq_xor _ _ | rfl

lemma getEdge_xor (x y : GMask) (u v : ℕ) :
    (x.xor y).getEdge u v = Bool.xor (x.getEdge u v) (y.getEdge u v) := by
  unfold getEdge
  split_ifs
  · exact getOrdered_xor x y u v
  · exact getOrdered_xor x y v u
  · rfl

lemma getEdge_perm (invp : ℕ → ℕ) (m : GMask) {u v : ℕ} (hu : u < 8) (hv : v < 8) (hne : u ≠ v) :
    (m.perm invp).getEdge u v = m.getEdge (invp u) (invp v) := by
  have hord : ∀ a b : ℕ, a < b → b < 8 →
      (m.perm invp).getOrdered a b = m.getEdge (invp a) (invp b) := by
    intro a b hab hb
    have ha : a < 8 := lt_trans hab hb
    interval_cases a <;> interval_cases b <;> rfl
  by_cases h1 : u < v
  · simp only [getEdge, h1, ↓reduceIte]
    exact hord u v h1 hv
  · have h2 : v < u := by omega
    simp only [getEdge, h1, h2, ↓reduceIte]
    rw [hord v u h2 hu, getEdge_symm]
    rfl

lemma eq_zero_of_isZero {m : GMask} (h : m.isZero = true) : m = zero := by
  cases m
  simp only [isZero, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h05⟩, h06⟩, h07⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩,
    h23⟩, h24⟩, h25⟩, h26⟩, h27⟩,
    h34⟩, h35⟩, h36⟩, h37⟩,
    h45⟩, h46⟩, h47⟩,
    h56⟩, h57⟩, h67⟩ := h
  subst_vars
  rfl

lemma validFor_zero (n : ℕ) : zero.validFor n = true := by
  simp [validFor, zero]

lemma validFor_xor {n : ℕ} {x y : GMask} (hx : x.validFor n = true) (hy : y.validFor n = true) :
    (x.xor y).validFor n = true := by
  cases x; cases y
  simp only [validFor, xor, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_true_eq] at hx hy ⊢
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rcases hx.1.1.1.1.1.1 with h | h <;> rcases hy.1.1.1.1.1.1 with h' | h'
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inl h'
    · right
      obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h
      obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := h'
      simp [bxor, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7]
  · rcases hx.1.1.1.1.1.2 with h | h <;> rcases hy.1.1.1.1.1.2 with h' | h'
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inl h'
    · right
      obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
      obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := h'
      simp [bxor, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
  · rcases hx.1.1.1.1.2 with h | h <;> rcases hy.1.1.1.1.2 with h' | h'
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inl h'
    · right
      obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h
      obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := h'
      simp [bxor, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  · rcases hx.1.1.1.2 with h | h <;> rcases hy.1.1.1.2 with h' | h'
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inl h'
    · right
      obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h
      obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := h'
      simp [bxor, a1, a2, a3, a4, b1, b2, b3, b4]
  · rcases hx.1.1.2 with h | h <;> rcases hy.1.1.2 with h' | h'
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inl h'
    · right
      obtain ⟨⟨a1, a2⟩, a3⟩ := h
      obtain ⟨⟨b1, b2⟩, b3⟩ := h'
      simp [bxor, a1, a2, a3, b1, b2, b3]
  · rcases hx.1.2 with h | h <;> rcases hy.1.2 with h' | h'
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inl h'
    · right
      obtain ⟨a1, a2⟩ := h
      obtain ⟨b1, b2⟩ := h'
      simp [bxor, a1, a2, b1, b2]
  · rcases hx.2 with h | h <;> rcases hy.2 with h' | h'
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inl h'
    · right
      simp [bxor, h, h']

lemma validFor_lt_of_getOrdered {n : ℕ} {m : GMask} (hval : m.validFor n = true)
    {u v : ℕ} (h : m.getOrdered u v = true) : v < n := by
  cases m
  simp only [validFor, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_true_eq] at hval
  unfold getOrdered at h
  split at h
  · rcases hval.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.1 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.1 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.1 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.1 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.1 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.2 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.1 with hlt | hf; exact hlt; simp [hf] at h
  · rcases hval.1.1.1.1.1.1 with hlt | hf; exact hlt; simp [hf] at h
  · exact Bool.noConfusion h

/-- Conversion from `GMask` to `Graph n` (`UEdge n → ZMod 2`), injective on masks with
`m.validFor n = true`. -/
def toGraph (n : ℕ) (m : GMask) : Graph n :=
  fun e =>
    if Sym2.lift ⟨fun u v : Fin n => m.getEdge u.val v.val,
      fun u v => m.getEdge_symm u.val v.val⟩ e.1
    then 1 else 0

lemma toGraph_mkEdge (n : ℕ) (m : GMask) {u v : Fin n} (h : u ≠ v) :
    m.toGraph n (mkEdge h) = if m.getEdge u.val v.val then 1 else 0 := rfl

lemma adj_toGraph_iff (n : ℕ) (m : GMask) {u v : Fin n} (h : u ≠ v) :
    adj (m.toGraph n) u v ↔ m.getEdge u.val v.val = true := by
  rw [adj_iff_mkEdge _ h, toGraph_mkEdge]
  cases m.getEdge u.val v.val <;> decide

lemma toGraph_zero (n : ℕ) : zero.toGraph n = 0 := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    change zero.toGraph n (mkEdge hne) = 0
    rw [toGraph_mkEdge, getEdge_zero]
    rfl

lemma bool_ite_xor (a b : Bool) :
    (if Bool.xor a b then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) + (if b then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> decide

lemma toGraph_xor (n : ℕ) (x y : GMask) :
    (x.xor y).toGraph n = x.toGraph n + y.toGraph n := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    change (x.xor y).toGraph n (mkEdge hne) = x.toGraph n (mkEdge hne) + y.toGraph n (mkEdge hne)
    rw [toGraph_mkEdge, toGraph_mkEdge, toGraph_mkEdge, getEdge_xor, bool_ite_xor]

lemma toGraph_complete8 : complete8.toGraph 8 = completeGraph 8 := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    change complete8.toGraph 8 (mkEdge hne) = 1
    rw [toGraph_mkEdge]
    have htrue : complete8.getEdge u.val v.val = true := by
      fin_cases u <;> fin_cases v <;> simp_all [getEdge, getOrdered, complete8]
    rw [htrue]
    rfl

lemma toGraph_perm {n : ℕ} (hn : n ≤ 8) (π : Equiv.Perm (Fin n)) (invp : ℕ → ℕ)
    (hinvp : ∀ u : Fin n, invp u.val = (π⁻¹ u).val) (m : GMask) :
    (m.perm invp).toGraph n = permGraph π (m.toGraph n) := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    have hmk : (⟨s(u, v), he⟩ : UEdge n) = mkEdge hne := rfl
    rw [hmk]
    change (m.perm invp).toGraph n (mkEdge hne) = m.toGraph n (permUEdge π⁻¹ (mkEdge hne))
    rw [permUEdge_mkEdge, toGraph_mkEdge, toGraph_mkEdge]
    rw [getEdge_perm invp m (lt_of_lt_of_le u.2 hn) (lt_of_lt_of_le v.2 hn) (Fin.val_ne_of_ne hne)]
    rw [hinvp u, hinvp v]

lemma hasTriangle_of_triple {n : ℕ} {m : GMask} (hval : m.validFor n = true)
    (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (h1 : m.getOrdered a b = true) (h2 : m.getOrdered b c = true) (h3 : m.getOrdered a c = true) :
    HasTriangle (m.toGraph n) := by
  have hcn : c < n := validFor_lt_of_getOrdered hval h2
  have hbn : b < n := lt_trans hbc hcn
  have han : a < n := lt_trans hab hbn
  let fa : Fin n := ⟨a, han⟩
  let fb : Fin n := ⟨b, hbn⟩
  let fc : Fin n := ⟨c, hcn⟩
  have hfab : fa < fb := hab
  have hfbc : fb < fc := hbc
  have hfac : fa < fc := lt_trans hfab hfbc
  refine ⟨fa, fb, fc, hfab, hfbc, ?_, ?_, ?_⟩
  · rw [adj_toGraph_iff n m (ne_of_lt hfab)]; simp [fa, fb, getEdge, hab, h1]
  · rw [adj_toGraph_iff n m (ne_of_lt hfbc)]; simp [fb, fc, getEdge, hbc, h2]
  · rw [adj_toGraph_iff n m (ne_of_lt hfac)]; simp [fa, fc, getEdge, lt_trans hab hbc, h3]

/-- For any `n`, if `m.validFor n = true` and the 56-triple test succeeds,
`m.toGraph n` contains a triangle. -/
lemma hasTriangle_sound {n : ℕ} {m : GMask} (hval : m.validFor n = true)
    (ht : m.hasTriangle = true) : HasTriangle (m.toGraph n) := by
  unfold hasTriangle at ht
  simp only [Bool.or_eq_true, Bool.and_eq_true] at ht
  rcases ht with ht | ⟨h56, h57, h67⟩
  · rcases ht with ht | ⟨h46, h47, h67⟩
    · rcases ht with ht | ⟨h45, ⟨h46, h56⟩ | ⟨h47, h57⟩⟩
      · rcases ht with ht | ⟨h36, h37, h67⟩
        · rcases ht with ht | ⟨h35, ⟨h36, h56⟩ | ⟨h37, h57⟩⟩
          · rcases ht with ht | ⟨h34, (⟨h35, h45⟩ | ⟨h36, h46⟩) | ⟨h37, h47⟩⟩
            · rcases ht with ht | ⟨h26, h27, h67⟩
              · rcases ht with ht | ⟨h25, ⟨h26, h56⟩ | ⟨h27, h57⟩⟩
                · rcases ht with ht | ⟨h24, (⟨h25, h45⟩ | ⟨h26, h46⟩) | ⟨h27, h47⟩⟩
                  · rcases ht with ht | ⟨h23, ((⟨h24, h34⟩ | ⟨h25, h35⟩) | ⟨h26, h36⟩) | ⟨h27, h37⟩⟩
                    · rcases ht with ht | ⟨h16, h17, h67⟩
                      · rcases ht with ht | ⟨h15, ⟨h16, h56⟩ | ⟨h17, h57⟩⟩
                        · rcases ht with ht | ⟨h14, (⟨h15, h45⟩ | ⟨h16, h46⟩) | ⟨h17, h47⟩⟩
                          · rcases ht with ht | ⟨h13, ((⟨h14, h34⟩ | ⟨h15, h35⟩) | ⟨h16, h36⟩) | ⟨h17, h37⟩⟩
                            · rcases ht with ht | ⟨h12, (((⟨h13, h23⟩ | ⟨h14, h24⟩) | ⟨h15, h25⟩) | ⟨h16, h26⟩) | ⟨h17, h27⟩⟩
                              · rcases ht with ht | ⟨h06, h07, h67⟩
                                · rcases ht with ht | ⟨h05, ⟨h06, h56⟩ | ⟨h07, h57⟩⟩
                                  · rcases ht with ht | ⟨h04, (⟨h05, h45⟩ | ⟨h06, h46⟩) | ⟨h07, h47⟩⟩
                                    · rcases ht with ht | ⟨h03, ((⟨h04, h34⟩ | ⟨h05, h35⟩) | ⟨h06, h36⟩) | ⟨h07, h37⟩⟩
                                      · rcases ht with ⟨h01, ((((⟨h02, h12⟩ | ⟨h03, h13⟩) | ⟨h04, h14⟩) | ⟨h05, h15⟩) | ⟨h06, h16⟩) | ⟨h07, h17⟩⟩ |
                                            ⟨h02, (((⟨h03, h23⟩ | ⟨h04, h24⟩) | ⟨h05, h25⟩) | ⟨h06, h26⟩) | ⟨h07, h27⟩⟩
                                        · exact hasTriangle_of_triple hval 0 1 2 (by omega) (by omega) h01 h12 h02
                                        · exact hasTriangle_of_triple hval 0 1 3 (by omega) (by omega) h01 h13 h03
                                        · exact hasTriangle_of_triple hval 0 1 4 (by omega) (by omega) h01 h14 h04
                                        · exact hasTriangle_of_triple hval 0 1 5 (by omega) (by omega) h01 h15 h05
                                        · exact hasTriangle_of_triple hval 0 1 6 (by omega) (by omega) h01 h16 h06
                                        · exact hasTriangle_of_triple hval 0 1 7 (by omega) (by omega) h01 h17 h07
                                        · exact hasTriangle_of_triple hval 0 2 3 (by omega) (by omega) h02 h23 h03
                                        · exact hasTriangle_of_triple hval 0 2 4 (by omega) (by omega) h02 h24 h04
                                        · exact hasTriangle_of_triple hval 0 2 5 (by omega) (by omega) h02 h25 h05
                                        · exact hasTriangle_of_triple hval 0 2 6 (by omega) (by omega) h02 h26 h06
                                        · exact hasTriangle_of_triple hval 0 2 7 (by omega) (by omega) h02 h27 h07
                                      · exact hasTriangle_of_triple hval 0 3 4 (by omega) (by omega) h03 h34 h04
                                      · exact hasTriangle_of_triple hval 0 3 5 (by omega) (by omega) h03 h35 h05
                                      · exact hasTriangle_of_triple hval 0 3 6 (by omega) (by omega) h03 h36 h06
                                      · exact hasTriangle_of_triple hval 0 3 7 (by omega) (by omega) h03 h37 h07
                                    · exact hasTriangle_of_triple hval 0 4 5 (by omega) (by omega) h04 h45 h05
                                    · exact hasTriangle_of_triple hval 0 4 6 (by omega) (by omega) h04 h46 h06
                                    · exact hasTriangle_of_triple hval 0 4 7 (by omega) (by omega) h04 h47 h07
                                  · exact hasTriangle_of_triple hval 0 5 6 (by omega) (by omega) h05 h56 h06
                                  · exact hasTriangle_of_triple hval 0 5 7 (by omega) (by omega) h05 h57 h07
                                · exact hasTriangle_of_triple hval 0 6 7 (by omega) (by omega) h06 h67 h07
                              · exact hasTriangle_of_triple hval 1 2 3 (by omega) (by omega) h12 h23 h13
                              · exact hasTriangle_of_triple hval 1 2 4 (by omega) (by omega) h12 h24 h14
                              · exact hasTriangle_of_triple hval 1 2 5 (by omega) (by omega) h12 h25 h15
                              · exact hasTriangle_of_triple hval 1 2 6 (by omega) (by omega) h12 h26 h16
                              · exact hasTriangle_of_triple hval 1 2 7 (by omega) (by omega) h12 h27 h17
                            · exact hasTriangle_of_triple hval 1 3 4 (by omega) (by omega) h13 h34 h14
                            · exact hasTriangle_of_triple hval 1 3 5 (by omega) (by omega) h13 h35 h15
                            · exact hasTriangle_of_triple hval 1 3 6 (by omega) (by omega) h13 h36 h16
                            · exact hasTriangle_of_triple hval 1 3 7 (by omega) (by omega) h13 h37 h17
                          · exact hasTriangle_of_triple hval 1 4 5 (by omega) (by omega) h14 h45 h15
                          · exact hasTriangle_of_triple hval 1 4 6 (by omega) (by omega) h14 h46 h16
                          · exact hasTriangle_of_triple hval 1 4 7 (by omega) (by omega) h14 h47 h17
                        · exact hasTriangle_of_triple hval 1 5 6 (by omega) (by omega) h15 h56 h16
                        · exact hasTriangle_of_triple hval 1 5 7 (by omega) (by omega) h15 h57 h17
                      · exact hasTriangle_of_triple hval 1 6 7 (by omega) (by omega) h16 h67 h17
                    · exact hasTriangle_of_triple hval 2 3 4 (by omega) (by omega) h23 h34 h24
                    · exact hasTriangle_of_triple hval 2 3 5 (by omega) (by omega) h23 h35 h25
                    · exact hasTriangle_of_triple hval 2 3 6 (by omega) (by omega) h23 h36 h26
                    · exact hasTriangle_of_triple hval 2 3 7 (by omega) (by omega) h23 h37 h27
                  · exact hasTriangle_of_triple hval 2 4 5 (by omega) (by omega) h24 h45 h25
                  · exact hasTriangle_of_triple hval 2 4 6 (by omega) (by omega) h24 h46 h26
                  · exact hasTriangle_of_triple hval 2 4 7 (by omega) (by omega) h24 h47 h27
                · exact hasTriangle_of_triple hval 2 5 6 (by omega) (by omega) h25 h56 h26
                · exact hasTriangle_of_triple hval 2 5 7 (by omega) (by omega) h25 h57 h27
              · exact hasTriangle_of_triple hval 2 6 7 (by omega) (by omega) h26 h67 h27
            · exact hasTriangle_of_triple hval 3 4 5 (by omega) (by omega) h34 h45 h35
            · exact hasTriangle_of_triple hval 3 4 6 (by omega) (by omega) h34 h46 h36
            · exact hasTriangle_of_triple hval 3 4 7 (by omega) (by omega) h34 h47 h37
          · exact hasTriangle_of_triple hval 3 5 6 (by omega) (by omega) h35 h56 h36
          · exact hasTriangle_of_triple hval 3 5 7 (by omega) (by omega) h35 h57 h37
        · exact hasTriangle_of_triple hval 3 6 7 (by omega) (by omega) h36 h67 h37
      · exact hasTriangle_of_triple hval 4 5 6 (by omega) (by omega) h45 h56 h46
      · exact hasTriangle_of_triple hval 4 5 7 (by omega) (by omega) h45 h57 h47
    · exact hasTriangle_of_triple hval 4 6 7 (by omega) (by omega) h46 h67 h47
  · exact hasTriangle_of_triple hval 5 6 7 (by omega) (by omega) h56 h67 h57

/-- Explicit list of all 28 undirected edges on `Fin 8`. -/
def allUEdges8 : List (UEdge 8) :=
  [mkEdge (by decide : (0 : Fin 8) ≠ 1), mkEdge (by decide : (0 : Fin 8) ≠ 2),
   mkEdge (by decide : (0 : Fin 8) ≠ 3), mkEdge (by decide : (0 : Fin 8) ≠ 4),
   mkEdge (by decide : (0 : Fin 8) ≠ 5), mkEdge (by decide : (0 : Fin 8) ≠ 6),
   mkEdge (by decide : (0 : Fin 8) ≠ 7),
   mkEdge (by decide : (1 : Fin 8) ≠ 2), mkEdge (by decide : (1 : Fin 8) ≠ 3),
   mkEdge (by decide : (1 : Fin 8) ≠ 4), mkEdge (by decide : (1 : Fin 8) ≠ 5),
   mkEdge (by decide : (1 : Fin 8) ≠ 6), mkEdge (by decide : (1 : Fin 8) ≠ 7),
   mkEdge (by decide : (2 : Fin 8) ≠ 3), mkEdge (by decide : (2 : Fin 8) ≠ 4),
   mkEdge (by decide : (2 : Fin 8) ≠ 5), mkEdge (by decide : (2 : Fin 8) ≠ 6),
   mkEdge (by decide : (2 : Fin 8) ≠ 7),
   mkEdge (by decide : (3 : Fin 8) ≠ 4), mkEdge (by decide : (3 : Fin 8) ≠ 5),
   mkEdge (by decide : (3 : Fin 8) ≠ 6), mkEdge (by decide : (3 : Fin 8) ≠ 7),
   mkEdge (by decide : (4 : Fin 8) ≠ 5), mkEdge (by decide : (4 : Fin 8) ≠ 6),
   mkEdge (by decide : (4 : Fin 8) ≠ 7),
   mkEdge (by decide : (5 : Fin 8) ≠ 6), mkEdge (by decide : (5 : Fin 8) ≠ 7),
   mkEdge (by decide : (6 : Fin 8) ≠ 7)]

lemma allUEdges8_nodup : allUEdges8.Nodup := by decide

lemma allUEdges8_mem (e : UEdge 8) : e ∈ allUEdges8 := by
  have hall : ∀ u v : Fin 8, (h : u ≠ v) → mkEdge h ∈ allUEdges8 := by decide
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    exact hall u v hne

lemma graphWeight_toGraph_eight_bit (m : GMask) (u v : Fin 8) (hne : u ≠ v) :
    (if m.toGraph 8 (mkEdge hne) = 1 then 1 else 0) = (m.getEdge u.val v.val).toNat := by
  rw [toGraph_mkEdge]
  cases m.getEdge u.val v.val <;> decide

lemma graphWeight_toGraph_eight (m : GMask) :
    graphWeight (m.toGraph 8) = m.weight := by
  have huniv : (Finset.univ : Finset (UEdge 8)) = allUEdges8.toFinset := by
    ext e
    simp [allUEdges8_mem]
  unfold graphWeight
  rw [huniv]
  have hcard : ∀ (l : List (UEdge 8)), l.Nodup →
      (l.toFinset.filter (fun e => m.toGraph 8 e = 1)).card =
        (l.map (fun e => if m.toGraph 8 e = 1 then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.filter_insert, List.map_cons, List.sum_cons]
      have hnot : a ∉ t.toFinset.filter (fun e => m.toGraph 8 e = 1) := by
        simp [hnd.1]
      split_ifs with ha
      · rw [Finset.card_insert_of_notMem hnot, ih hnd.2, add_comm]
      · rw [ih hnd.2, zero_add]
  rw [hcard allUEdges8 allUEdges8_nodup]
  simp only [allUEdges8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    graphWeight_toGraph_eight_bit]
  change m.b01.toNat + (m.b02.toNat + (m.b03.toNat + (m.b04.toNat + (m.b05.toNat +
    (m.b06.toNat + (m.b07.toNat + (m.b12.toNat + (m.b13.toNat + (m.b14.toNat +
    (m.b15.toNat + (m.b16.toNat + (m.b17.toNat + (m.b23.toNat + (m.b24.toNat +
    (m.b25.toNat + (m.b26.toNat + (m.b27.toNat + (m.b34.toNat + (m.b35.toNat +
    (m.b36.toNat + (m.b37.toNat + (m.b45.toNat + (m.b46.toNat + (m.b47.toNat +
    (m.b56.toNat + (m.b57.toNat + (m.b67.toNat + 0))))))))))))))))))))))))))) = m.weight
  unfold weight
  simp only [add_zero, add_assoc]

lemma add_bool_toNat_le {a k : ℕ} (b : Bool) (h : a ≤ k) : a + b.toNat ≤ k + 1 := by
  cases b <;> simp [Bool.toNat] <;> omega

lemma weight_le_28 (m : GMask) : m.weight ≤ 28 := by
  cases m with
  | mk b01 b02 b03 b04 b05 b06 b07 b12 b13 b14 b15 b16 b17
       b23 b24 b25 b26 b27 b34 b35 b36 b37 b45 b46 b47 b56 b57 b67 =>
    simp only [weight]
    repeat apply add_bool_toNat_le
    cases b01 <;> simp [Bool.toNat]

/-! ## Section 2: Binary-Tree Span Verification, Counting, and Single-Pass Histogram -/

/-- Depth-`k` binary-tree verifier checking every nonzero combination in `acc + span(bs)` has a
triangle. -/
def checkSpan (acc : GMask) : List GMask → Bool
  | [] => acc.isZero || acc.hasTriangle
  | b :: bs => checkSpan acc bs && checkSpan (acc.xor b) bs

lemma checkSpan_sound {n : ℕ} (acc : GMask) (bs : List GMask)
    (hacc : acc.validFor n = true)
    (hbs : ∀ b ∈ bs, b.validFor n = true)
    (hchk : checkSpan acc bs = true) :
    ∀ coeffs : Fin bs.length → ZMod 2,
      let g := acc.toGraph n + ∑ i : Fin bs.length, coeffs i • (bs.get i).toGraph n
      g ≠ 0 → HasTriangle g := by
  induction bs generalizing acc with
  | nil =>
    intro coeffs g hnz
    have hg : g = acc.toGraph n := by simp [g]
    rw [hg] at hnz ⊢
    simp only [checkSpan, Bool.or_eq_true] at hchk
    rcases hchk with hz | ht
    · exfalso; apply hnz
      rw [eq_zero_of_isZero hz, toGraph_zero]
    · exact hasTriangle_sound hacc ht
  | cons b bs ih =>
    simp only [checkSpan, Bool.and_eq_true] at hchk
    have hb : b.validFor n = true := hbs b (List.mem_cons_self ..)
    have hbs' : ∀ x ∈ bs, x.validFor n = true := fun x hx => hbs x (List.mem_cons_of_mem b hx)
    intro coeffs g hnz
    have hsplit : ∑ i : Fin (b :: bs).length, coeffs i • ((b :: bs).get i).toGraph n =
        coeffs 0 • b.toGraph n + ∑ i : Fin bs.length, coeffs i.succ • (bs.get i).toGraph n := by
      simpa using Fin.sum_univ_succ (fun i : Fin (bs.length + 1) =>
        coeffs i • ((b :: bs).get i).toGraph n)
    rcases zmod2_eq_zero_or_one (coeffs 0) with hc0 | hc1
    · have hg : g = acc.toGraph n +
          ∑ i : Fin bs.length, coeffs i.succ • (bs.get i).toGraph n := by
        dsimp only [g]
        rw [hsplit, hc0, zero_smul, zero_add]
      rw [hg] at hnz ⊢
      exact ih acc hacc hbs' hchk.1 (fun i => coeffs i.succ) hnz
    · have hg : g = (acc.xor b).toGraph n +
          ∑ i : Fin bs.length, coeffs i.succ • (bs.get i).toGraph n := by
        dsimp only [g]
        rw [hsplit, hc1, one_smul, ← add_assoc, ← toGraph_xor]
      rw [hg] at hnz ⊢
      exact ih (acc.xor b) (validFor_xor hacc hb) hbs' hchk.2 (fun i => coeffs i.succ) hnz

/-- Counts binary coefficient vectors for which the XOR of `acc` and the selected
generators satisfies `pred`. Distinct vectors may yield the same mask. -/
def countSpan (pred : GMask → Bool) (acc : GMask) : List GMask → ℕ
  | [] => if pred acc then 1 else 0
  | b :: bs => countSpan pred acc bs + countSpan pred (acc.xor b) bs

lemma countSpan_eq_finset_card (pred : GMask → Bool) (acc : GMask) (bs : List GMask) :
    countSpan pred acc bs =
      (Finset.univ.filter (fun coeffs : Fin bs.length → ZMod 2 =>
        pred (List.ofFn (fun i : Fin bs.length => if coeffs i = 1 then bs.get i else zero) |>.foldl
          GMask.xor acc) = true)).card := by
  induction bs generalizing acc with
  | nil =>
    simp only [countSpan, List.length_nil]
    have huniv : (Finset.univ : Finset (Fin 0 → ZMod 2)) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    rw [huniv]
    cases hp : pred acc <;> simp [hp]
  | cons b bs ih =>
    simp only [countSpan, List.length_cons]
    rw [ih acc, ih (acc.xor b)]
    let P : (Fin (bs.length + 1) → ZMod 2) → Prop := fun coeffs =>
      pred ((List.ofFn fun i : Fin (bs.length + 1) =>
        if coeffs i = 1 then (b :: bs).get i else zero).foldl GMask.xor acc) = true
    have hsplit : (Finset.univ.filter P).card =
        (Finset.univ.filter (fun c : Fin (bs.length + 1) → ZMod 2 => P c ∧ c 0 = 0)).card +
        (Finset.univ.filter (fun c : Fin (bs.length + 1) → ZMod 2 => P c ∧ c 0 = 1)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext c
        simp only [mem_filter, mem_univ, true_and, mem_union]
        constructor
        · intro hP
          rcases zmod2_eq_zero_or_one (c 0) with h0 | h1
          · exact Or.inl ⟨hP, h0⟩
          · exact Or.inr ⟨hP, h1⟩
        · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
      · rw [Finset.disjoint_filter]
        intro c _ h1 h2
        rw [h1.2] at h2
        exact zero_ne_one h2.2
    rw [hsplit]
    have hxor_zero : acc.xor zero = acc := by
      cases acc; simp [xor, zero, bxor]
    have hleft :
        (Finset.univ.filter (fun coeffs : Fin bs.length → ZMod 2 =>
          pred ((List.ofFn fun i : Fin bs.length =>
            if coeffs i = 1 then bs.get i else zero).foldl GMask.xor acc) = true)).card =
        (Finset.univ.filter (fun c : Fin (bs.length + 1) → ZMod 2 => P c ∧ c 0 = 0)).card := by
      refine Finset.card_bij (fun f _ => Fin.cons 0 f) ?_ ?_ ?_
      · intro f hf
        simp only [mem_filter, mem_univ, true_and, P] at hf ⊢
        refine ⟨?_, by simp⟩
        rw [List.ofFn_succ, List.foldl_cons]
        simpa [hxor_zero] using hf
      · intro f₁ _ f₂ _ heq
        ext i
        have := congr_fun heq i.succ
        simpa using this
      · intro c hc
        simp only [mem_filter, mem_univ, true_and, P] at hc
        refine ⟨fun i => c i.succ, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          rw [List.ofFn_succ, List.foldl_cons, hc.2] at hc
          simpa [hxor_zero] using hc.1
        · ext i
          cases i using Fin.cases with
          | zero => exact hc.2.symm
          | succ j => rfl
    have hright :
        (Finset.univ.filter (fun coeffs : Fin bs.length → ZMod 2 =>
          pred ((List.ofFn fun i : Fin bs.length =>
            if coeffs i = 1 then bs.get i else zero).foldl GMask.xor (acc.xor b)) = true)).card =
        (Finset.univ.filter (fun c : Fin (bs.length + 1) → ZMod 2 => P c ∧ c 0 = 1)).card := by
      refine Finset.card_bij (fun f _ => Fin.cons 1 f) ?_ ?_ ?_
      · intro f hf
        simp only [mem_filter, mem_univ, true_and, P] at hf ⊢
        refine ⟨?_, by simp⟩
        rw [List.ofFn_succ, List.foldl_cons]
        simpa using hf
      · intro f₁ _ f₂ _ heq
        ext i
        have := congr_fun heq i.succ
        simpa using this
      · intro c hc
        simp only [mem_filter, mem_univ, true_and, P] at hc
        refine ⟨fun i => c i.succ, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          rw [List.ofFn_succ, List.foldl_cons, hc.2] at hc
          simpa using hc.1
        · ext i
          cases i using Fin.cases with
          | zero => exact hc.2.symm
          | succ j => rfl
    rw [hleft, hright]

lemma toGraph_foldl_xor (n : ℕ) (acc : GMask) (ms : List GMask) :
    (ms.foldl GMask.xor acc).toGraph n =
      acc.toGraph n + ∑ i : Fin ms.length, (ms.get i).toGraph n := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    rw [List.foldl_cons, ih (acc.xor m), toGraph_xor, add_assoc]
    congr 1
    symm
    simpa using Fin.sum_univ_succ (fun i : Fin (ms.length + 1) => ((m :: ms).get i).toGraph n)

/-- Single-pass 29-bucket weight histogram (`0..28`) for `n = 8` codes. -/
structure Hist29 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ
  c11 : ℕ
  c12 : ℕ
  c13 : ℕ
  c14 : ℕ
  c15 : ℕ
  c16 : ℕ
  c17 : ℕ
  c18 : ℕ
  c19 : ℕ
  c20 : ℕ
  c21 : ℕ
  c22 : ℕ
  c23 : ℕ
  c24 : ℕ
  c25 : ℕ
  c26 : ℕ
  c27 : ℕ
  c28 : ℕ
  deriving DecidableEq

def Hist29.zero : Hist29 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Hist29.inc (h : Hist29) : ℕ → Hist29
  | 0 => { h with c0 := h.c0 + 1 }
  | 1 => { h with c1 := h.c1 + 1 }
  | 2 => { h with c2 := h.c2 + 1 }
  | 3 => { h with c3 := h.c3 + 1 }
  | 4 => { h with c4 := h.c4 + 1 }
  | 5 => { h with c5 := h.c5 + 1 }
  | 6 => { h with c6 := h.c6 + 1 }
  | 7 => { h with c7 := h.c7 + 1 }
  | 8 => { h with c8 := h.c8 + 1 }
  | 9 => { h with c9 := h.c9 + 1 }
  | 10 => { h with c10 := h.c10 + 1 }
  | 11 => { h with c11 := h.c11 + 1 }
  | 12 => { h with c12 := h.c12 + 1 }
  | 13 => { h with c13 := h.c13 + 1 }
  | 14 => { h with c14 := h.c14 + 1 }
  | 15 => { h with c15 := h.c15 + 1 }
  | 16 => { h with c16 := h.c16 + 1 }
  | 17 => { h with c17 := h.c17 + 1 }
  | 18 => { h with c18 := h.c18 + 1 }
  | 19 => { h with c19 := h.c19 + 1 }
  | 20 => { h with c20 := h.c20 + 1 }
  | 21 => { h with c21 := h.c21 + 1 }
  | 22 => { h with c22 := h.c22 + 1 }
  | 23 => { h with c23 := h.c23 + 1 }
  | 24 => { h with c24 := h.c24 + 1 }
  | 25 => { h with c25 := h.c25 + 1 }
  | 26 => { h with c26 := h.c26 + 1 }
  | 27 => { h with c27 := h.c27 + 1 }
  | 28 => { h with c28 := h.c28 + 1 }
  | _ => h

def Hist29.get (h : Hist29) : ℕ → ℕ
  | 0 => h.c0
  | 1 => h.c1
  | 2 => h.c2
  | 3 => h.c3
  | 4 => h.c4
  | 5 => h.c5
  | 6 => h.c6
  | 7 => h.c7
  | 8 => h.c8
  | 9 => h.c9
  | 10 => h.c10
  | 11 => h.c11
  | 12 => h.c12
  | 13 => h.c13
  | 14 => h.c14
  | 15 => h.c15
  | 16 => h.c16
  | 17 => h.c17
  | 18 => h.c18
  | 19 => h.c19
  | 20 => h.c20
  | 21 => h.c21
  | 22 => h.c22
  | 23 => h.c23
  | 24 => h.c24
  | 25 => h.c25
  | 26 => h.c26
  | 27 => h.c27
  | 28 => h.c28
  | _ => 0

lemma Hist29.get_zero (w : ℕ) : Hist29.zero.get w = 0 := by
  match w with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => rfl
  | _ + 29 => rfl

lemma Hist29.get_inc (h : Hist29) (k w : ℕ) (hk : k ≤ 28) :
    (h.inc k).get w = h.get w + if k == w then 1 else 0 := by
  have hcase : ∀ a b : ℕ, a ≤ 28 → (h.inc a).get b = h.get b + if a == b then 1 else 0 := by
    intro a b ha
    match a with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
    | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 =>
      match b with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
      | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => rfl
      | _ + 29 => rfl
    | _ + 29 => omega
  exact hcase k w hk

def Hist29.single (w : ℕ) : Hist29 :=
  Hist29.zero.inc w

def Hist29.add (x y : Hist29) : Hist29 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4,
   x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7, x.c8 + y.c8, x.c9 + y.c9,
   x.c10 + y.c10, x.c11 + y.c11, x.c12 + y.c12, x.c13 + y.c13, x.c14 + y.c14,
   x.c15 + y.c15, x.c16 + y.c16, x.c17 + y.c17, x.c18 + y.c18, x.c19 + y.c19,
   x.c20 + y.c20, x.c21 + y.c21, x.c22 + y.c22, x.c23 + y.c23, x.c24 + y.c24,
   x.c25 + y.c25, x.c26 + y.c26, x.c27 + y.c27, x.c28 + y.c28⟩

lemma Hist29.get_add (x y : Hist29) (w : ℕ) :
    (x.add y).get w = x.get w + y.get w := by
  match w with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => rfl
  | _ + 29 => rfl

/-- Divide-and-conquer binary-tree weight histogram (depth `k`, O(2^k) kernel reductions). -/
def histSpan (acc : GMask) : List GMask → Hist29
  | [] => Hist29.single acc.weight
  | b :: bs => (histSpan acc bs).add (histSpan (acc.xor b) bs)

lemma histSpan_get (acc : GMask) (bs : List GMask) (w : ℕ) :
    (histSpan acc bs).get w = countSpan (fun m => m.weight == w) acc bs := by
  induction bs generalizing acc with
  | nil =>
    simp only [histSpan, Hist29.single, countSpan]
    rw [Hist29.get_inc Hist29.zero acc.weight w (weight_le_28 acc), Hist29.get_zero, zero_add]
  | cons b bs ih =>
    simp only [histSpan, countSpan]
    rw [Hist29.get_add, ih acc, ih (acc.xor b)]

end GMask

/-! ## Section 3: Generic Systematic Linear Code Machinery -/

/-- Basis vector family in `Graph n` from `B : Fin k → GMask`. -/
def codeBasis (n : ℕ) {k : ℕ} (B : Fin k → GMask) : Fin k → Graph n :=
  fun i => (B i).toGraph n

/-- Linear subspace spanned by `codeBasis n B`. -/
def codeSubmodule (n : ℕ) {k : ℕ} (B : Fin k → GMask) : Submodule (ZMod 2) (Graph n) :=
  Submodule.span (ZMod 2) (Set.range (codeBasis n B))

/-- Checks that every basis vector is valid on `Fin n` and that the `k` pivot edges form the
`k × k` identity matrix on `B`. -/
def isSystematic (n : ℕ) {k : ℕ} (B : Fin k → GMask) (pivots : Fin k → ℕ × ℕ) : Bool :=
  (List.finRange k).all (fun i => (B i).validFor n) &&
  (List.finRange k).all (fun j =>
    decide ((pivots j).1 < (pivots j).2) && decide ((pivots j).2 < n)) &&
  (List.finRange k).all (fun i =>
    (List.finRange k).all (fun j =>
      (B i).getEdge (pivots j).1 (pivots j).2 == decide (i = j)))

lemma validFor_of_isSystematic {n k : ℕ} {B : Fin k → GMask} {pivots : Fin k → ℕ × ℕ}
    (hs : isSystematic n B pivots = true) (i : Fin k) : (B i).validFor n = true := by
  unfold isSystematic at hs
  simp only [Bool.and_eq_true, List.all_eq_true] at hs
  exact hs.1.1 i (List.mem_finRange i)

lemma linearIndependent_of_isSystematic {n k : ℕ} {B : Fin k → GMask} {pivots : Fin k → ℕ × ℕ}
    (hs : isSystematic n B pivots = true) :
    LinearIndependent (ZMod 2) (codeBasis n B) := by
  unfold isSystematic at hs
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hpiv := hs.1.2 j (List.mem_finRange j)
  have hu : (pivots j).1 < n := lt_trans hpiv.1 hpiv.2
  have hv : (pivots j).2 < n := hpiv.2
  have hne : (⟨(pivots j).1, hu⟩ : Fin n) ≠ ⟨(pivots j).2, hv⟩ :=
    Fin.ne_of_lt hpiv.1
  have heval := congr_fun hg (mkEdge hne)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, codeBasis,
    GMask.toGraph_mkEdge] at heval
  have hterm : ∀ i : Fin k,
      g i * (if (B i).getEdge (pivots j).1 (pivots j).2 then (1 : ZMod 2) else 0) =
      if i = j then g j else 0 := by
    intro i
    have hbit := hs.2 i (List.mem_finRange i) j (List.mem_finRange j)
    rw [hbit]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
  exact heval

lemma finrank_codeSubmodule_of_isSystematic {n k : ℕ} {B : Fin k → GMask}
    {pivots : Fin k → ℕ × ℕ} (hs : isSystematic n B pivots = true) :
    Module.finrank (ZMod 2) (codeSubmodule n B) = k := by
  have hli := linearIndependent_of_isSystematic hs
  unfold codeSubmodule
  rw [finrank_span_eq_card hli, Fintype.card_fin]

lemma isLinearTriangleCode_of_checkSpan {n k : ℕ} {B : Fin k → GMask}
    (hval : ∀ i : Fin k, (B i).validFor n = true)
    (hchk : GMask.checkSpan GMask.zero (List.ofFn B) = true) :
    IsLinearTriangleCode (codeSubmodule n B) := by
  intro G hGV hnz
  have hmem : G ∈ Submodule.span (ZMod 2) (Set.range (codeBasis n B)) := hGV
  rw [Submodule.mem_span_range_iff_exists_fun (ZMod 2)] at hmem
  rcases hmem with ⟨c, rfl⟩
  have hbs : ∀ b ∈ List.ofFn B, b.validFor n = true := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    exact hval i
  have hsound := GMask.checkSpan_sound GMask.zero (List.ofFn B) (GMask.validFor_zero n) hbs hchk
  let c' : Fin (List.ofFn B).length → ZMod 2 := fun i => c ⟨i.val, by simpa using i.2⟩
  have hsum : GMask.zero.toGraph n +
      ∑ i : Fin (List.ofFn B).length, c' i • ((List.ofFn B).get i).toGraph n =
      ∑ i : Fin k, c i • codeBasis n B i := by
    rw [GMask.toGraph_zero, zero_add]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by simpa using i.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j _
      exact ⟨⟨j.val, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      simp [c', codeBasis]
  rw [← hsum] at hnz ⊢
  exact hsound c' hnz

/-- One-shot optimal linear triangle code verifier from pure-kernel `isSystematic` + `checkSpan`. -/
lemma isOptimalLinearTriangleCode_of_checks {n k : ℕ} {B : Fin k → GMask}
    {pivots : Fin k → ℕ × ℕ}
    (hk : k = n.choose 2 - n ^ 2 / 4)
    (hs : isSystematic n B pivots = true)
    (hchk : GMask.checkSpan GMask.zero (List.ofFn B) = true) :
    IsOptimalLinearTriangleCode (codeSubmodule n B) :=
  ⟨isLinearTriangleCode_of_checkSpan (validFor_of_isSystematic hs) hchk,
   (finrank_codeSubmodule_of_isSystematic hs).trans hk⟩

/-- XOR of the basis vectors selected by the pivot bits of `m`. -/
def xorSelected {k : ℕ} (B : Fin k → GMask) (pivots : Fin k → ℕ × ℕ) (m : GMask) : GMask :=
  (List.finRange k).foldl
    (fun acc j => if m.getEdge (pivots j).1 (pivots j).2 then acc.xor (B j) else acc)
    GMask.zero

lemma xorSelected_mem_codeSubmodule (n : ℕ) {k : ℕ} (B : Fin k → GMask)
    (pivots : Fin k → ℕ × ℕ) (m : GMask) :
    (xorSelected B pivots m).toGraph n ∈ codeSubmodule n B := by
  have hfold : ∀ (l : List (Fin k)) (acc : GMask),
      acc.toGraph n ∈ codeSubmodule n B →
      (l.foldl (fun a j => if m.getEdge (pivots j).1 (pivots j).2 then a.xor (B j) else a)
        acc).toGraph n ∈ codeSubmodule n B := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons j js ih =>
      intro acc hacc
      rw [List.foldl_cons]
      apply ih
      split_ifs
      · rw [GMask.toGraph_xor]
        exact (codeSubmodule n B).add_mem hacc
          (Submodule.subset_span ⟨j, rfl⟩)
      · exact hacc
  exact hfold (List.finRange k) GMask.zero (by rw [GMask.toGraph_zero]; exact Submodule.zero_mem _)

/-- Pure-kernel check that every basis vector's permuted image lies in the systematic span. -/
def checkBasisPermInv {k : ℕ} (B : Fin k → GMask) (pivots : Fin k → ℕ × ℕ)
    (invp : ℕ → ℕ) : Bool :=
  (List.finRange k).all (fun i =>
    let pm := (B i).perm invp
    pm == xorSelected B pivots pm)

lemma isPermInvariant_of_checkBasisPermInv {n k : ℕ} (hn : n ≤ 8)
    {B : Fin k → GMask} (pivots : Fin k → ℕ × ℕ)
    (π : Equiv.Perm (Fin n)) (invp : ℕ → ℕ)
    (hinvp : ∀ u : Fin n, invp u.val = (π⁻¹ u).val)
    (hchk : checkBasisPermInv B pivots invp = true) :
    IsPermInvariant π (codeSubmodule n B) := by
  unfold checkBasisPermInv at hchk
  simp only [List.all_eq_true, beq_iff_eq] at hchk
  have hgen : ∀ i : Fin k, permGraph π (codeBasis n B i) ∈ codeSubmodule n B := by
    intro i
    have heq := hchk i (List.mem_finRange i)
    have hmem := xorSelected_mem_codeSubmodule n B pivots ((B i).perm invp)
    rw [← heq] at hmem
    rwa [GMask.toGraph_perm hn π invp hinvp (B i)] at hmem
  intro G hG
  have hle : codeSubmodule n B ≤ (codeSubmodule n B).comap (permGraphLin π).toLinearMap := by
    rw [codeSubmodule, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hgen i
  exact hle hG

/-- When `isSystematic 8 B pivots = true`, the weight-`w` test in `GMask.countSpan`
with zero accumulator gives `weightCount` at `w` for the code generated by `B`. -/
lemma countSpan_eq_weightCount_eight {k : ℕ} {B : Fin k → GMask} {pivots : Fin k → ℕ × ℕ}
    (hs : isSystematic 8 B pivots = true) (w : ℕ) :
    GMask.countSpan (fun m => m.weight == w) GMask.zero (List.ofFn B) =
      weightCount (codeSubmodule 8 B) w := by
  rw [GMask.countSpan_eq_finset_card]
  unfold weightCount
  have hli : LinearIndependent (ZMod 2) (codeBasis 8 B) := linearIndependent_of_isSystematic hs
  let eval : (Fin (List.ofFn B).length → ZMod 2) → Graph 8 := fun coeffs =>
    (List.ofFn (fun i : Fin (List.ofFn B).length =>
      if coeffs i = 1 then (List.ofFn B).get i else GMask.zero) |>.foldl
      GMask.xor GMask.zero).toGraph 8
  have heval_eq : ∀ coeffs : Fin (List.ofFn B).length → ZMod 2,
      eval coeffs = ∑ i : Fin k, coeffs ⟨i.val, by simp⟩ • codeBasis 8 B i := by
    intro coeffs
    dsimp only [eval]
    rw [GMask.toGraph_foldl_xor, GMask.toGraph_zero, zero_add]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by simpa using i.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j _; exact ⟨⟨j.val, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      simp only [List.get_eq_getElem, List.getElem_ofFn, codeBasis]
      rcases zmod2_eq_zero_or_one (coeffs ⟨i.val, by simpa using i.2⟩) with h0 | h1
      · simp [h0, GMask.toGraph_zero]
      · simp [h1]
  refine Finset.card_bij (fun coeffs _ => eval coeffs) ?_ ?_ ?_
  · intro coeffs hc
    simp only [mem_filter, mem_univ, true_and, beq_iff_eq] at hc
    simp only [mem_filter, mem_submoduleFinset]
    refine ⟨?_, ?_⟩
    · rw [heval_eq]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · dsimp only [eval]
      rw [GMask.graphWeight_toGraph_eight, hc]
  · intro c₁ _ c₂ _ heq
    rw [heval_eq, heval_eq] at heq
    have hdiff : ∑ i : Fin k,
        (c₁ ⟨i.val, by simp⟩ + c₂ ⟨i.val, by simp⟩) • codeBasis 8 B i = 0 := by
      simp only [add_smul, Finset.sum_add_distrib, heq, graph_add_self]
    have hzero := (Fintype.linearIndependent_iff.mp hli) _ hdiff
    ext j
    have hj := hzero ⟨j.val, by simpa using j.2⟩
    have hadd : c₁ j + c₂ j = 0 := by simpa using hj
    rcases zmod2_eq_zero_or_one (c₁ j) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (c₂ j) with h2 | h2 <;>
      simp [h1, h2] at hadd ⊢
  · intro G hG
    simp only [mem_filter, mem_submoduleFinset] at hG
    have hmem : G ∈ Submodule.span (ZMod 2) (Set.range (codeBasis 8 B)) := hG.1
    rw [Submodule.mem_span_range_iff_exists_fun (ZMod 2)] at hmem
    rcases hmem with ⟨c, rfl⟩
    let coeffs : Fin (List.ofFn B).length → ZMod 2 := fun i => c ⟨i.val, by simpa using i.2⟩
    refine ⟨coeffs, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, beq_iff_eq]
      have hgw := GMask.graphWeight_toGraph_eight
        (List.ofFn (fun i : Fin (List.ofFn B).length =>
          if coeffs i = 1 then (List.ofFn B).get i else GMask.zero) |>.foldl GMask.xor GMask.zero)
      have hev : eval coeffs = ∑ i : Fin k, c i • codeBasis 8 B i := by
        rw [heval_eq]
      change graphWeight (eval coeffs) = _ at hgw
      rw [hev] at hgw
      rw [← hgw, hG.2]
    · rw [heval_eq]

/-- Exact weight count directly from the divide-and-conquer `histSpan` computation. -/
lemma histSpan_get_eq_weightCount_eight {k : ℕ} {B : Fin k → GMask} {pivots : Fin k → ℕ × ℕ}
    (hs : isSystematic 8 B pivots = true) (w : ℕ) :
    (GMask.histSpan GMask.zero (List.ofFn B)).get w =
      weightCount (codeSubmodule 8 B) w := by
  rw [GMask.histSpan_get, countSpan_eq_weightCount_eight hs w]

lemma weightCount_pos_of_mem {n : ℕ} {V : Submodule (ZMod 2) (Graph n)} {G : Graph n}
    (hG : G ∈ V) : 0 < weightCount V (graphWeight G) := by
  unfold weightCount
  exact Finset.card_pos.mpr ⟨G, Finset.mem_filter.mpr ⟨mem_submoduleFinset.mpr hG, rfl⟩⟩

lemma filter_weight_eq_image {n m : ℕ} {V : Submodule (ZMod 2) (Graph n)} (w : ℕ)
    (f : Fin m → Graph n)
    (hmem : ∀ i, f i ∈ V) (hw : ∀ i, graphWeight (f i) = w)
    (hinj : Function.Injective f) (hcard : weightCount V w = m) :
    (submoduleFinset V).filter (fun G => graphWeight G = w) = Finset.univ.image f := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro G hG
    rcases Finset.mem_image.mp hG with ⟨i, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_submoduleFinset.mpr (hmem i), hw i⟩
  · have h1 : (Finset.univ.image f).card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have h2 : ((submoduleFinset V).filter (fun G => graphWeight G = w)).card = m := hcard
    omega

/-! ## Section 4: Small Printed Cases `n = 3, 4, 5, 6` -/

def pivots3 : Fin 1 → ℕ × ℕ := ![(1, 2)]
def basis3 : Fin 1 → GMask := ![GMask.ofEdges [(0, 1), (0, 2), (1, 2)]]
def code3 : Submodule (ZMod 2) (Graph 3) := codeSubmodule 3 basis3

def pivots4 : Fin 2 → ℕ × ℕ := ![(0, 1), (2, 3)]
def basis4 : Fin 2 → GMask :=
  ![GMask.ofEdges [(0, 1), (0, 2), (0, 3), (1, 2)],
    GMask.ofEdges [(0, 2), (1, 2), (1, 3), (2, 3)]]
def code4 : Submodule (ZMod 2) (Graph 4) := codeSubmodule 4 basis4

def pivots5 : Fin 4 → ℕ × ℕ := ![(0, 1), (2, 3), (2, 4), (3, 4)]
def basis5 : Fin 4 → GMask :=
  ![GMask.ofEdges [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3)],
    GMask.ofEdges [(0, 2), (0, 3), (1, 3), (1, 4), (2, 3)],
    GMask.ofEdges [(0, 2), (0, 4), (1, 2), (2, 4)],
    GMask.ofEdges [(0, 4), (1, 2), (1, 3), (1, 4), (3, 4)]]
def code5 : Submodule (ZMod 2) (Graph 5) := codeSubmodule 5 basis5

def pivots6 : Fin 6 → ℕ × ℕ := ![(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]
def basis6 : Fin 6 → GMask :=
  ![GMask.ofEdges [(0, 1), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3)],
    GMask.ofEdges [(0, 2), (0, 5), (1, 4), (2, 3), (2, 4), (2, 5)],
    GMask.ofEdges [(0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5)],
    GMask.ofEdges [(0, 3), (0, 4), (1, 3), (2, 3), (2, 5), (3, 4)],
    GMask.ofEdges [(0, 3), (0, 5), (1, 3), (1, 5), (3, 5)],
    GMask.ofEdges [(1, 3), (1, 4), (1, 5), (2, 4), (4, 5)]]
def code6 : Submodule (ZMod 2) (Graph 6) := codeSubmodule 6 basis6

lemma code3_optimal : IsOptimalLinearTriangleCode code3 :=
  isOptimalLinearTriangleCode_of_checks (pivots := pivots3) (by decide)
    (by decide +kernel) (by decide +kernel)

lemma code4_optimal : IsOptimalLinearTriangleCode code4 :=
  isOptimalLinearTriangleCode_of_checks (pivots := pivots4) (by decide)
    (by decide +kernel) (by decide +kernel)

lemma code5_optimal : IsOptimalLinearTriangleCode code5 :=
  isOptimalLinearTriangleCode_of_checks (pivots := pivots5) (by decide)
    (by decide +kernel) (by decide +kernel)

lemma code6_optimal : IsOptimalLinearTriangleCode code6 :=
  isOptimalLinearTriangleCode_of_checks (pivots := pivots6) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem M_K3_three : M_K3 3 = 2 := (M_K3_and_M_Codd_eq_of_optimal_linear code3_optimal).1
theorem M_Codd_three : M_Codd 3 = 2 := (M_K3_and_M_Codd_eq_of_optimal_linear code3_optimal).2
theorem M_K3_four : M_K3 4 = 4 := (M_K3_and_M_Codd_eq_of_optimal_linear code4_optimal).1
theorem M_Codd_four : M_Codd 4 = 4 := (M_K3_and_M_Codd_eq_of_optimal_linear code4_optimal).2
theorem M_K3_five : M_K3 5 = 16 := (M_K3_and_M_Codd_eq_of_optimal_linear code5_optimal).1
theorem M_Codd_five : M_Codd 5 = 16 := (M_K3_and_M_Codd_eq_of_optimal_linear code5_optimal).2
theorem M_K3_six : M_K3 6 = 64 := (M_K3_and_M_Codd_eq_of_optimal_linear code6_optimal).1
theorem M_Codd_six : M_Codd 6 = 64 := (M_K3_and_M_Codd_eq_of_optimal_linear code6_optimal).2

/-! ## Section 5: Headline `n = 7` (`M_K3(7) = 512`) and Symmetric `Z_3`, `Z_5`, `Z_6` Codes -/

/-- The 9 inside edges of the balanced bipartition `{0,1,2} | {3,4,5,6}` on `Fin 7`. -/
def pivots7 : Fin 9 → ℕ × ℕ :=
  ![(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

/-- Exact 9-graph basis printed in the companion paper (`basis7.txt`). -/
def basis7_main : Fin 9 → GMask :=
  ![GMask.ofEdges [(0, 1), (0, 4), (1, 4)],
    GMask.ofEdges [(0, 2), (0, 5), (0, 6), (2, 6)],
    GMask.ofEdges [(0, 3), (0, 6), (1, 2), (1, 3), (1, 4), (2, 4)],
    GMask.ofEdges [(0, 3), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 5), (2, 6), (3, 4)],
    GMask.ofEdges [(0, 3), (0, 5), (0, 6), (1, 3), (1, 5), (2, 6), (3, 5)],
    GMask.ofEdges [(0, 5), (1, 3), (1, 6), (3, 6)],
    GMask.ofEdges [(0, 4), (0, 6), (1, 4), (1, 5), (1, 6), (2, 3), (4, 5)],
    GMask.ofEdges [(0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (4, 6)],
    GMask.ofEdges [(0, 3), (1, 3), (1, 5), (2, 4), (2, 5), (2, 6), (5, 6)]]

def code7_main : Submodule (ZMod 2) (Graph 7) := codeSubmodule 7 basis7_main

theorem code7_main_optimal : IsOptimalLinearTriangleCode code7_main :=
  isOptimalLinearTriangleCode_of_checks (pivots := pivots7) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem code7_main_card : (submoduleFinset code7_main).card = 512 := by
  rw [card_submoduleFinset, code7_main_optimal.2]
  decide

theorem code7_main_isTriangleCode : IsTriangleCode (submoduleFinset code7_main) :=
  (isLinearTriangleCode_iff_isTriangleCode code7_main).mp code7_main_optimal.1

/-- **Headline Theorem (`n = 7`):** Settles Alon–Gujgiczer–Körner–Milojević–Simonyi
(SIDMA 2023, p. 395): `M_K3(7) = 2^9 = 512`. -/
theorem M_K3_seven : M_K3 7 = 512 :=
  (M_K3_and_M_Codd_eq_of_optimal_linear code7_main_optimal).1

/-- Exact odd-cycle capacity at `n = 7`: `M_Codd(7) = 512`. -/
theorem M_Codd_seven : M_Codd 7 = 512 :=
  (M_K3_and_M_Codd_eq_of_optimal_linear code7_main_optimal).2

/-- `Z_3`-invariant optimal linear triangle code on `Fin 7` (`basis7_z3.txt`). -/
def basis7_z3 : Fin 9 → GMask :=
  ![GMask.ofEdges [(0, 1), (0, 5), (0, 6), (1, 5), (2, 6)],
    GMask.ofEdges [(0, 2), (0, 4), (1, 5), (2, 4), (2, 5)],
    GMask.ofEdges [(0, 4), (1, 2), (1, 4), (1, 6), (2, 6)],
    GMask.ofEdges [(1, 3), (1, 4), (1, 5), (3, 4)],
    GMask.ofEdges [(2, 3), (2, 5), (2, 6), (3, 5)],
    GMask.ofEdges [(0, 3), (0, 4), (0, 6), (3, 6)],
    GMask.ofEdges [(0, 3), (0, 5), (0, 6), (1, 3), (1, 5), (1, 6), (2, 4), (2, 5), (4, 5)],
    GMask.ofEdges [(0, 3), (0, 4), (0, 5), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (4, 6)],
    GMask.ofEdges [(0, 5), (0, 6), (1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 6), (5, 6)]]

def code7_z3 : Submodule (ZMod 2) (Graph 7) := codeSubmodule 7 basis7_z3

/-- `Z_5`-invariant optimal linear triangle code on `Fin 7` (`basis7_g_c5.txt`). -/
def basis7_c5 : Fin 9 → GMask :=
  ![GMask.ofEdges [(0, 1), (0, 6), (1, 4), (1, 6), (2, 3), (2, 4)],
    GMask.ofEdges [(0, 2), (0, 4), (0, 5), (1, 4), (2, 3), (2, 5)],
    GMask.ofEdges [(0, 5), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 6)],
    GMask.ofEdges [(0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4)],
    GMask.ofEdges [(0, 3), (0, 5), (0, 6), (1, 4), (1, 6), (3, 5)],
    GMask.ofEdges [(0, 4), (1, 3), (1, 4), (2, 3), (2, 6), (3, 6)],
    GMask.ofEdges [(0, 4), (0, 5), (1, 5), (1, 6), (2, 3), (2, 5), (2, 6), (4, 5)],
    GMask.ofEdges [(0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (2, 3), (2, 4), (2, 6), (4, 6)],
    GMask.ofEdges [(0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (2, 4), (5, 6)]]

def code7_c5 : Submodule (ZMod 2) (Graph 7) := codeSubmodule 7 basis7_c5

/-- `Z_6`-invariant optimal linear triangle code on `Fin 7` (`basis7_g_c6.txt`). -/
def basis7_c6 : Fin 9 → GMask :=
  ![GMask.ofEdges [(0, 1), (0, 4), (0, 5), (1, 3), (1, 5), (2, 6)],
    GMask.ofEdges [(0, 2), (0, 5), (0, 6), (1, 3), (1, 5), (1, 6), (2, 3), (2, 5), (2, 6)],
    GMask.ofEdges [(0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5)],
    GMask.ofEdges [(0, 4), (1, 3), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4)],
    GMask.ofEdges [(0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 6), (2, 3), (2, 4), (2, 6), (3, 5)],
    GMask.ofEdges [(0, 3), (0, 6), (3, 6)],
    GMask.ofEdges [(0, 3), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (4, 5)],
    GMask.ofEdges [(1, 4), (1, 6), (4, 6)],
    GMask.ofEdges [(2, 5), (2, 6), (5, 6)]]

def code7_c6 : Submodule (ZMod 2) (Graph 7) := codeSubmodule 7 basis7_c6

theorem code7_z3_optimal : IsOptimalLinearTriangleCode code7_z3 :=
  isOptimalLinearTriangleCode_of_checks (pivots := pivots7) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem code7_c5_optimal : IsOptimalLinearTriangleCode code7_c5 :=
  isOptimalLinearTriangleCode_of_checks (pivots := pivots7) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem code7_c6_optimal : IsOptimalLinearTriangleCode code7_c6 :=
  isOptimalLinearTriangleCode_of_checks (pivots := pivots7) (by decide)
    (by decide +kernel) (by decide +kernel)

/-- Vertex permutation `(0 1 2)(4 5 6)` fixing `3` on `Fin 7` (order 3). -/
def perm7_z3 : Equiv.Perm (Fin 7) where
  toFun := ![1, 2, 0, 3, 5, 6, 4]
  invFun := ![2, 0, 1, 3, 6, 4, 5]
  left_inv := by decide
  right_inv := by decide

/-- Vertex permutation `(0 1 2 3 4)` fixing `5, 6` on `Fin 7` (order 5). -/
def perm7_c5 : Equiv.Perm (Fin 7) where
  toFun := ![1, 2, 3, 4, 0, 5, 6]
  invFun := ![4, 0, 1, 2, 3, 5, 6]
  left_inv := by decide
  right_inv := by decide

/-- Vertex permutation `(0 1 2 3 4 5)` fixing `6` on `Fin 7` (order 6). -/
def perm7_c6 : Equiv.Perm (Fin 7) where
  toFun := ![1, 2, 3, 4, 5, 0, 6]
  invFun := ![5, 0, 1, 2, 3, 4, 6]
  left_inv := by decide
  right_inv := by decide

lemma orderOf_perm7_z3 : orderOf perm7_z3 = 3 := by
  rw [orderOf_eq_iff (by omega)]
  exact ⟨by decide, fun m hm hlt => by interval_cases m <;> decide⟩

lemma orderOf_perm7_c5 : orderOf perm7_c5 = 5 := by
  rw [orderOf_eq_iff (by omega)]
  exact ⟨by decide, fun m hm hlt => by interval_cases m <;> decide⟩

lemma orderOf_perm7_c6 : orderOf perm7_c6 = 6 := by
  rw [orderOf_eq_iff (by omega)]
  exact ⟨by decide, fun m hm hlt => by interval_cases m <;> decide⟩

theorem code7_z3_invariant : IsPermInvariant perm7_z3 code7_z3 :=
  isPermInvariant_of_checkBasisPermInv (by omega) pivots7 perm7_z3
    (fun v => match v with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 4 | 6 => 5 | x => x)
    (by decide) (by decide +kernel)

theorem code7_c5_invariant : IsPermInvariant perm7_c5 code7_c5 :=
  isPermInvariant_of_checkBasisPermInv (by omega) pivots7 perm7_c5
    (fun v => match v with | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 5 | 6 => 6 | x => x)
    (by decide) (by decide +kernel)

theorem code7_c6_invariant : IsPermInvariant perm7_c6 code7_c6 :=
  isPermInvariant_of_checkBasisPermInv (by omega) pivots7 perm7_c6
    (fun v => match v with | 0 => 5 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 6 | x => x)
    (by decide) (by decide +kernel)

theorem code7_z3_group_invariant : IsGroupInvariant (Subgroup.zpowers perm7_z3) code7_z3 :=
  isPermInvariant_iff_zpowers.mp code7_z3_invariant

theorem code7_c5_group_invariant : IsGroupInvariant (Subgroup.zpowers perm7_c5) code7_c5 :=
  isPermInvariant_iff_zpowers.mp code7_c5_invariant

theorem code7_c6_group_invariant : IsGroupInvariant (Subgroup.zpowers perm7_c6) code7_c6 :=
  isPermInvariant_iff_zpowers.mp code7_c6_invariant

/-! ## Section 6: Headline `n = 8` (`M_K3(8) = M_Codd(8) = 4096`), Fano Structure, & Non-Uniqueness -/

/-- The 12 inside edges of the balanced bipartition `{0,1,2,3} | {4,5,6,7}` on `Fin 8`. -/
def pivots8 : Fin 12 → ℕ × ℕ :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
    (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

/-- Exact 12-graph basis of the `Z_7`-invariant code `code8_c7` printed in the companion paper (`basis8_c7.txt`). -/
def basis8_c7 : Fin 12 → GMask :=
  ![GMask.ofEdges [(0, 1), (0, 5), (1, 5), (3, 7)],
    GMask.ofEdges [(0, 2), (0, 5), (0, 6), (1, 6), (1, 7), (2, 4), (2, 5), (3, 4), (3, 5), (3, 7)],
    GMask.ofEdges [(0, 3), (0, 4), (0, 7), (1, 5), (1, 7), (3, 7)],
    GMask.ofEdges [(1, 2), (1, 4), (1, 5), (1, 6), (1, 7), (2, 7)],
    GMask.ofEdges [(0, 4), (0, 7), (1, 3), (1, 4), (2, 6), (2, 7), (3, 4), (3, 6)],
    GMask.ofEdges [(0, 5), (0, 6), (1, 6), (1, 7), (2, 3), (2, 4), (2, 6), (2, 7), (3, 4), (3, 5)],
    GMask.ofEdges [(0, 7), (2, 4), (2, 5), (4, 5)],
    GMask.ofEdges [(0, 4), (0, 6), (2, 7), (4, 6)],
    GMask.ofEdges [(1, 4), (1, 5), (1, 7), (2, 6), (2, 7), (4, 7)],
    GMask.ofEdges [(1, 7), (3, 5), (3, 6), (5, 6)],
    GMask.ofEdges [(0, 4), (0, 7), (1, 5), (1, 7), (2, 5), (2, 6), (2, 7), (5, 7)],
    GMask.ofEdges [(0, 4), (0, 7), (2, 6), (2, 7), (3, 6), (6, 7)]]

def code8_c7 : Submodule (ZMod 2) (Graph 8) := codeSubmodule 8 basis8_c7

lemma basis8_c7_systematic : isSystematic 8 basis8_c7 pivots8 = true := by
  decide +kernel

theorem code8_c7_optimal : IsOptimalLinearTriangleCode code8_c7 :=
  isOptimalLinearTriangleCode_of_checks (pivots := pivots8) (by decide)
    basis8_c7_systematic (by decide +kernel)

theorem code8_c7_card : (submoduleFinset code8_c7).card = 4096 := by
  rw [card_submoduleFinset, code8_c7_optimal.2]
  decide

theorem code8_c7_isTriangleCode : IsTriangleCode (submoduleFinset code8_c7) :=
  (isLinearTriangleCode_iff_isTriangleCode code8_c7).mp code8_c7_optimal.1

/-- **Headline Theorem (`n = 8`):** Exact triangle-code capacity `M_K3(8) = 2^12 = 4096`. -/
theorem M_K3_eight : M_K3 8 = 4096 :=
  (M_K3_and_M_Codd_eq_of_optimal_linear code8_c7_optimal).1

/-- **Headline Corollary (`n = 8`):** Exact odd-cycle-code capacity `M_Codd(8) = 4096`. -/
theorem M_Codd_eight : M_Codd 8 = 4096 :=
  (M_K3_and_M_Codd_eq_of_optimal_linear code8_c7_optimal).2

/-- The 7-cycle `σ₇ = (0 1 2 3 4 5 6)(7)` fixing vertex `7` on `Fin 8` (order 7). -/
def perm8_c7 : Equiv.Perm (Fin 8) where
  toFun := ![1, 2, 3, 4, 5, 6, 0, 7]
  invFun := ![6, 0, 1, 2, 3, 4, 5, 7]
  left_inv := by decide
  right_inv := by decide

lemma orderOf_perm8_c7 : orderOf perm8_c7 = 7 := by
  rw [orderOf_eq_iff (by omega)]
  exact ⟨by decide, fun m hm hlt => by interval_cases m <;> decide⟩

/-- `code8_c7` is invariant under the 7-cycle `(0 1 2 3 4 5 6)(7)`. -/
theorem code8_c7_invariant : IsPermInvariant perm8_c7 code8_c7 :=
  isPermInvariant_of_checkBasisPermInv (by omega) pivots8 perm8_c7
    (fun v => match v with
      | 0 => 6 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 7 | x => x)
    (by decide) (by decide +kernel)

theorem code8_c7_group_invariant : IsGroupInvariant (Subgroup.zpowers perm8_c7) code8_c7 :=
  isPermInvariant_iff_zpowers.mp code8_c7_invariant

/-- `code8_c7` contains the complete graph `K_8` (the XOR of all 12 basis vectors). -/
theorem completeGraph_mem_code8_c7 : completeGraph 8 ∈ code8_c7 := by
  have heq : GMask.complete8 = xorSelected basis8_c7 pivots8 GMask.complete8 := by
    decide +kernel
  have hmem := xorSelected_mem_codeSubmodule 8 basis8_c7 pivots8 GMask.complete8
  rw [← heq, GMask.toGraph_complete8] at hmem
  exact hmem

/-- `code8_c7` is closed under edge-complementation `G ↦ K_8 + G`. -/
theorem code8_c7_closed_compl {G : Graph 8} (hG : G ∈ code8_c7) :
    completeGraph 8 + G ∈ code8_c7 :=
  code8_c7.add_mem completeGraph_mem_code8_c7 hG

/-- Expected exact weight distribution of `code8_c7` (`0:1, 4:7, 6:14, 8:105, 10:336, 12:847,
14:1476, 16:847, 18:336, 20:105, 22:14, 24:7, 28:1`). -/
def expectedHist8 : GMask.Hist29 :=
  ⟨1, 0, 0, 0, 7, 0, 14, 0, 105, 0, 336, 0, 847, 0, 1476,
   0, 847, 0, 336, 0, 105, 0, 14, 0, 7, 0, 0, 0, 1⟩

lemma histSpan_code8_c7_eq :
    GMask.histSpan GMask.zero (List.ofFn basis8_c7) = expectedHist8 := by
  decide +kernel

/-- **Exact Full Weight Distribution of `code8_c7` (for every `w : ℕ`):**
`0:1, 4:7, 6:14, 8:105, 10:336, 12:847, 14:1476, 16:847, 18:336, 20:105, 22:14, 24:7, 28:1`,
and `0` for all other weights. -/
theorem weightCount_code8_c7 (w : ℕ) :
    weightCount code8_c7 w = expectedHist8.get w := by
  unfold code8_c7
  rw [← histSpan_get_eq_weightCount_eight basis8_c7_systematic w, histSpan_code8_c7_eq]

/-- Every codeword in `code8_c7` has even edge count. -/
theorem code8_c7_all_even_weights {G : Graph 8} (hG : G ∈ code8_c7) :
    Even (graphWeight G) := by
  have hle : graphWeight G ≤ 28 := by
    have h := Finset.card_le_univ (Finset.univ.filter (fun e : UEdge 8 => G e = 1))
    rw [card_UEdge] at h
    exact h
  have hpos : 0 < weightCount code8_c7 (graphWeight G) := weightCount_pos_of_mem hG
  rw [weightCount_code8_c7] at hpos
  have hcheck : ∀ w : ℕ, w ≤ 28 → 0 < expectedHist8.get w → Even w := by
    intro w hw hgt
    interval_cases w <;> simp [expectedHist8, GMask.Hist29.get] at hgt ⊢ <;> decide
  exact hcheck (graphWeight G) hle hpos

/-- The `i`-th Fano weight-4 codeword mask: triangle `{i, i+1, i+5} mod 7` plus spoke `{i+3, 7}`. -/
def fanoMask (i : Fin 7) : GMask :=
  let a := i.val
  let b := (i.val + 1) % 7
  let c := (i.val + 5) % 7
  let s := (i.val + 3) % 7
  GMask.ofEdges [(a, b), (b, c), (a, c), (s, 7)]

/-- The `i`-th Fano weight-4 codeword in `Graph 8`. -/
def fanoGraph (i : Fin 7) : Graph 8 := (fanoMask i).toGraph 8

lemma fanoGraph_mem_code8_c7 (i : Fin 7) : fanoGraph i ∈ code8_c7 := by
  have heq : ∀ j : Fin 7, fanoMask j = xorSelected basis8_c7 pivots8 (fanoMask j) := by
    decide +kernel
  have hmem := xorSelected_mem_codeSubmodule 8 basis8_c7 pivots8 (fanoMask i)
  rw [← heq i] at hmem
  exact hmem

lemma graphWeight_fanoGraph (i : Fin 7) : graphWeight (fanoGraph i) = 4 := by
  rw [fanoGraph, GMask.graphWeight_toGraph_eight]
  have h : ∀ j : Fin 7, (fanoMask j).weight = 4 := by decide +kernel
  exact h i

lemma fanoGraph_injective : Function.Injective fanoGraph := by
  intro i j hij
  have hdisj : ∀ a b : Fin 7, a ≠ b →
      ∃ u v : Fin 8, u ≠ v ∧ (fanoMask a).getEdge u.val v.val ≠ (fanoMask b).getEdge u.val v.val := by
    decide +kernel
  by_contra hne
  obtain ⟨u, v, huv, hdiff⟩ := hdisj i j hne
  have hev := congr_fun hij (mkEdge huv)
  simp only [fanoGraph, GMask.toGraph_mkEdge] at hev
  cases h1 : (fanoMask i).getEdge u.val v.val <;> cases h2 : (fanoMask j).getEdge u.val v.val <;>
    simp_all

/-- **Exact Fano Characterization of Weight-4 Codewords in `code8_c7`:**
The weight-4 codewords of `code8_c7` are precisely the 7 Fano-plane triples
`{i, i+1, i+5} mod 7` paired with the spoke `{i+3, 7}`. -/
theorem weight4_code8_c7_eq_fano :
    (submoduleFinset code8_c7).filter (fun G => graphWeight G = 4) =
      Finset.univ.image fanoGraph :=
  filter_weight_eq_image 4 fanoGraph fanoGraph_mem_code8_c7 graphWeight_fanoGraph
    fanoGraph_injective (weightCount_code8_c7 4)

/-- Second 12-dimensional optimal linear triangle code on `Fin 8` (`sat/t8_basis.txt`). -/
def basis8_t8 : Fin 12 → GMask :=
  ![GMask.ofEdges [(0, 1), (0, 7), (1, 5), (1, 6), (1, 7), (2, 4), (2, 6), (2, 7), (3, 4), (3, 6)],
    GMask.ofEdges [(0, 2), (0, 4), (1, 6), (2, 4), (2, 6), (3, 6)],
    GMask.ofEdges [(0, 3), (0, 5), (2, 4), (2, 5), (2, 6), (3, 5)],
    GMask.ofEdges [(0, 4), (0, 5), (1, 2), (1, 4), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5)],
    GMask.ofEdges [(0, 5), (1, 3), (1, 5), (1, 6), (2, 5), (3, 6)],
    GMask.ofEdges [(1, 5), (1, 6), (2, 3), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5)],
    GMask.ofEdges [(0, 4), (1, 4), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5)],
    GMask.ofEdges [(0, 5), (1, 4), (1, 6), (2, 4), (2, 5), (2, 6), (3, 6), (4, 6)],
    GMask.ofEdges [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (2, 7), (3, 6), (4, 7)],
    GMask.ofEdges [(0, 4), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 4), (3, 6), (3, 7), (5, 6)],
    GMask.ofEdges [(0, 4), (0, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 6), (3, 7), (5, 7)],
    GMask.ofEdges [(0, 4), (0, 6), (0, 7), (1, 5), (1, 7), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (6, 7)]]

def code8_t8 : Submodule (ZMod 2) (Graph 8) := codeSubmodule 8 basis8_t8

lemma basis8_t8_systematic : isSystematic 8 basis8_t8 pivots8 = true := by
  decide +kernel

theorem code8_t8_optimal : IsOptimalLinearTriangleCode code8_t8 :=
  isOptimalLinearTriangleCode_of_checks (pivots := pivots8) (by decide)
    basis8_t8_systematic (by decide +kernel)

theorem code8_t8_card : (submoduleFinset code8_t8).card = 4096 := by
  rw [card_submoduleFinset, code8_t8_optimal.2]
  decide

theorem code8_t8_invariant : IsPermInvariant perm8_c7 code8_t8 :=
  isPermInvariant_of_checkBasisPermInv (by omega) pivots8 perm8_c7
    (fun v => match v with
      | 0 => 6 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 7 | x => x)
    (by decide) (by decide +kernel)

theorem code8_t8_group_invariant : IsGroupInvariant (Subgroup.zpowers perm8_c7) code8_t8 :=
  isPermInvariant_iff_zpowers.mp code8_t8_invariant

theorem completeGraph_mem_code8_t8 : completeGraph 8 ∈ code8_t8 := by
  have heq : GMask.complete8 = xorSelected basis8_t8 pivots8 GMask.complete8 := by
    decide +kernel
  have hmem := xorSelected_mem_codeSubmodule 8 basis8_t8 pivots8 GMask.complete8
  rw [← heq, GMask.toGraph_complete8] at hmem
  exact hmem

theorem weightCount_code8_t8_four : weightCount code8_t8 4 = 0 := by
  unfold code8_t8
  rw [← countSpan_eq_weightCount_eight basis8_t8_systematic 4]
  decide +kernel

/-- **Non-Uniqueness of Optimal Linear Triangle Codes at `n = 8` up to `S_8` Relabelling:**
`code8_c7` has `7` weight-4 codewords whereas `code8_t8` has `0`, so no vertex permutation
`π : Equiv.Perm (Fin 8)` maps `code8_c7` to `code8_t8`. -/
theorem non_uniqueness_optimal_linear_n8 :
    ∀ π : Equiv.Perm (Fin 8), permSubmodule π code8_c7 ≠ code8_t8 := by
  apply not_permSubmodule_eq_of_weightCount_ne (w := 4)
  rw [weightCount_code8_c7 4, weightCount_code8_t8_four]
  decide

end TriangleFreeCodeCap
