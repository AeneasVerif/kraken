/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Bitblast.Src.Header

/-!
# Pure `BVP1` Bytecode Wire Format & Semantic Decoding Predicates (`Spec.Lib.Bvp1`)

Defines `u32At`, `cwordsOff`, `nodesOff`, `align8`, `countAtoms`, `validNodeAt`, `ValidBVP1`,
`ParsedBVP1`, `atomAssignAux`, and `atomAssign` (`0` `Proof.*` imports, `0` `: Spec` contracts).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec

open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src

public section

/-- Little-endian 32-bit unsigned word at 4-byte index `idx` of `bs`. -/
@[expose] def u32At (bs : List UInt8) (idx : Nat) : Nat :=
  u32OfBytesLE (bs.getD (4 * idx) 0) (bs.getD (4 * idx + 1) 0)
    (bs.getD (4 * idx + 2) 0) (bs.getD (4 * idx + 3) 0)

/-- Word offset of the constant pool (`8 + 2 * n_vars`). -/
@[expose] def cwordsOff (n_vars : Nat) : Nat :=
  8 + 2 * n_vars

/-- Word offset of the node table (`8 + 2 * n_vars + n_cwords`). -/
@[expose] def nodesOff (n_vars n_cwords : Nat) : Nat :=
  8 + 2 * n_vars + n_cwords

/-- Round `n` up to a multiple of `8` (`(n + 7) & ~7`). -/
@[expose] def align8 (n : Nat) : Nat :=
  ((n + 7) / 8) * 8

/-- Exact pure mirror of `bv_count_atoms(prog_ptr, n)` returning `0` on overflow or `1 + ∑ vw`. -/
@[expose] def countAtoms (bs : List UInt8) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let prev := countAtoms bs k
    let vw := u32At bs (8 + 2 * k + 1)
    if prev == 0 || vw ≥ bvDimacsBound || prev > bvDimacsBound - 1 - vw then 0
    else prev + vw

/-- Exact pure mirror of `bv_validate_node(prog_ptr, nodes_w, n_vars, n_cwords, i)`. -/
@[expose] def validNodeAt (bs : List UInt8) (n_vars n_cwords i : Nat) : Bool :=
  let nw0 := nodesOff n_vars n_cwords
  let base := nw0 + 5 * i
  let op := u32At bs base
  let w := u32At bs (base + 1)
  let a := u32At bs (base + 2)
  let b := u32At bs (base + 3)
  let c := u32At bs (base + 4)
  if op ≥ 32 then false
  else if op == opVar then
    if a ≥ n_vars then false
    else u32At bs (8 + 2 * a + 1) == w
  else if op == opConst then
    let nw := (w + 31) / 32
    if nw > 0 then decide (a ≤ n_cwords ∧ nw ≤ n_cwords - a)
    else true
  else if op == opExtract then
    if b ≥ i then false
    else decide (u32At bs (nw0 + 5 * b) < opEq)
  else if op ≤ opUmod then
    if a ≥ i || b ≥ i then false
    else
      let ab := nw0 + 5 * a
      let bb := nw0 + 5 * b
      decide (u32At bs ab < opEq ∧ u32At bs bb < opEq ∧
        u32At bs (ab + 1) = w ∧ u32At bs (bb + 1) = w)
  else if op ≤ opCpop then
    if a ≥ i then false
    else
      let ab := nw0 + 5 * a
      decide (u32At bs ab < opEq ∧ u32At bs (ab + 1) = w)
  else if op == opAppend then
    if a ≥ i || b ≥ i then false
    else
      let ab := nw0 + 5 * a
      let bb := nw0 + 5 * b
      decide (u32At bs ab < opEq ∧ u32At bs bb < opEq ∧
        u32At bs (ab + 1) + u32At bs (bb + 1) = w)
  else if op == opReplicate then
    if a ≥ i then false
    else
      let ab := nw0 + 5 * a
      decide (u32At bs ab < opEq ∧ u32At bs (ab + 1) * b = w)
  else if op ≤ opAshr then
    if a ≥ i || b ≥ i then false
    else
      let ab := nw0 + 5 * a
      let bb := nw0 + 5 * b
      decide (u32At bs ab < opEq ∧ u32At bs bb < opEq ∧ u32At bs (ab + 1) = w)
  else if w ≠ 1 then false
  else if op ≤ opUlt then
    if a ≥ i || b ≥ i then false
    else
      let ab := nw0 + 5 * a
      let bb := nw0 + 5 * b
      decide (u32At bs ab < opEq ∧ u32At bs bb < opEq ∧
        u32At bs (ab + 1) = u32At bs (bb + 1))
  else if op == opGetLsbD then
    if a ≥ i then false
    else decide (u32At bs (nw0 + 5 * a) < opEq)
  else if op == opBConst then
    decide (a < 2)
  else if op == opBNot then
    if a ≥ i then false
    else decide (u32At bs (nw0 + 5 * a) ≥ opEq)
  else if op ≤ opGateOr then
    if a ≥ i || b ≥ i then false
    else decide (u32At bs (nw0 + 5 * a) ≥ opEq ∧ u32At bs (nw0 + 5 * b) ≥ opEq)
  else
    if a ≥ i || b ≥ i || c ≥ i then false
    else decide (u32At bs (nw0 + 5 * a) ≥ opEq ∧ u32At bs (nw0 + 5 * b) ≥ opEq ∧
      u32At bs (nw0 + 5 * c) ≥ opEq)

/-- Complete structural validity predicate matching `bv_validate` on raw bytes `bs`. -/
structure ValidBVP1 (bs : List UInt8) : Prop where
  len_ge : 32 ≤ bs.length
  len_mod4 : bs.length % 4 = 0
  magic_eq : u32At bs 0 = bvMagic
  ver_eq : u32At bs 1 = bvVersion
  nodes_pos : 0 < u32At bs 3
  root_lt : u32At bs 5 < u32At bs 3
  total_len : 4 * (8 + 2 * u32At bs 2 + u32At bs 4 + 5 * u32At bs 3) = bs.length
  atoms_ok : countAtoms bs (u32At bs 2) ≠ 0
  nodes_ok : ∀ i < u32At bs 3, validNodeAt bs (u32At bs 2) (u32At bs 4) i = true
  root_bool : opEq ≤ u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * u32At bs 5)

/-- Decoded `BVP1` tables linked to `bs` via `BVProg.parse`. -/
structure ParsedBVP1 (bs : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
    (nodes : BinTree ProgNode) (prog : BVLogicalExpr) : Prop where
  valid : ValidBVP1 bs
  parse_eq : BVProg.parse bs = some prog
  vars_get : ∀ k < u32At bs 2,
    vars.get? k = some ⟨u32At bs (8 + 2 * k), u32At bs (8 + 2 * k + 1)⟩
  cwords_get : ∀ j < u32At bs 4,
    cwords.get? j = some (u32At bs (cwordsOff (u32At bs 2) + j))
  nodes_step : ∀ i < u32At bs 3,
    let nw0 := nodesOff (u32At bs 2) (u32At bs 4)
    let base := nw0 + 5 * i
    ∃ nd : ProgNode,
      nodes.get? i = some nd ∧
      decodeNode vars cwords nodes (u32At bs base) (u32At bs (base + 1))
        (u32At bs (base + 2)) (u32At bs (base + 3)) (u32At bs (base + 4)) = some nd ∧
      (u32At bs base < opEq → ∃ e, nd = .bv (u32At bs (base + 1)) e) ∧
      (opEq ≤ u32At bs base → ∃ e, nd = .bool e)
  root_get : nodes.get? (u32At bs 5) = some (.bool prog)

/-- Induced AIG atom assignment `1..num_atoms -> Bool` from `BVExpr.Assignment`. -/
@[expose] def atomAssignAux (bs : List UInt8) (assign : BVExpr.Assignment) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, a =>
    let base := countAtoms bs k
    let vw := u32At bs (8 + 2 * k + 1)
    if base ≤ a && a < base + vw then
      (assign.get (u32At bs (8 + 2 * k))).bv.getLsbD (a - base)
    else
      atomAssignAux bs assign k a

/-- Induced AIG atom assignment over all `n_vars = u32At bs 2` variables in `bs`. -/
@[expose] def atomAssign (bs : List UInt8) (assign : BVExpr.Assignment) (a : Nat) : Bool :=
  atomAssignAux bs assign (u32At bs 2) a

end

end LeanQbe.T.Examples.Bitblast.Spec
