/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.Header.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_lit_bytes
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_lit
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_dimacs_hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_clause_end
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_solve_bytes

/-!
# Shared Predicates for `Cec.Spec.ConeSat` (`Spec.ConeSat.Base`)

Local cone variable bijection invariants (`ConePartialMap`, `ConeAssignedInv`),
Tseitin CNF clause generation (`coneGateClauses`, `coneTargetClauses`, `coneCnf`),
DIMACS byte encoding, and refutation semantics (`ConeRefutedSemantic`) shared across
`Cec.Spec.ConeSat.*` (`0` `: Spec` contracts, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Kissat.Ref

/-- Local variable mapping memory footprint (`CecCtx` + `new_aig` + `n2l` + `l2n` + `cone`). -/
@[expose] public def coneMapMem (cxPtr : BitVec 64) (s : CecCtxState)
    (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32)) : Mem 64 → Prop :=
  cecCtxMem cxPtr s ⋆
  array64 s.new_aig newW ⋆
  array (t := i32) s.node_to_local n2l ⋆
  array (t := i32) s.local_to_node l2n ⋆
  array (t := i32) s.cone_buf cone

/-- Bijective partial cone map `[0, nv) ↔ {nd | n2l[nd] ≠ CEC_NONE}` inside `[0, newLen)`. -/
@[expose] public def ConePartialMap (newLen newCap nv : Nat)
    (n2l l2n : List (BitVec 32)) : Prop :=
  n2l.length = newCap ∧
  l2n.length = newCap ∧
  nv ≤ newLen ∧
  newLen ≤ newCap ∧
  (∀ k, k < nv → ∃ nd, l2n[k]? = some nd ∧ nd.toNat < newLen ∧
    n2l[nd.toNat]? = some (BitVec.ofNat 32 k)) ∧
  (∀ k1 k2, k1 < nv → k2 < nv → k1 ≠ k2 → l2n[k1]? ≠ l2n[k2]?) ∧
  (∀ nd, nd < newCap → (∀ k, k < nv → l2n[k]? ≠ some (BitVec.ofNat 32 nd)) →
    n2l[nd]? = some cecNone32)

/-- Topological internal-input validation on `cone[0 .. nCone - 1]` inside `newW`. -/
@[expose] public def ConeGatesValid (newW : List (BitVec 64)) (cone : List (BitVec 32))
    (nCone : Nat) : Prop :=
  ∀ i, i < nCone → ∃ nd l0 l1,
    cone[i]? = some nd ∧ newW[nd.toNat]? = some (encodeGate64 l0 l1) ∧
    2 ≤ l0.toNat ∧ 2 ≤ l1.toNat ∧
    l0.toNat / 2 < nd.toNat ∧ l1.toNat / 2 < nd.toNat

/-- Complete postcondition of `cec_assign_cone_vars`:
`ConePartialMap` + all cone/root nodes mapped. -/
@[expose] public def ConeAssignedInv (s : CecCtxState) (newW : List (BitVec 64))
    (n2l l2n cone : List (BitVec 32)) (lhs rhs : UInt32) (nCone nv : Nat) : Prop :=
  s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat ∧
  nCone ≤ s.new_len.toNat ∧
  2 ≤ lhs.toNat ∧
  ConePartialMap s.new_len.toNat s.new_cap.toNat nv n2l l2n ∧
  ConeGatesValid newW cone nCone ∧
  (∀ i, i < nCone → ∃ nd l0 l1,
    cone[i]? = some nd ∧ newW[nd.toNat]? = some (encodeGate64 l0 l1) ∧
    (∃ v, n2l[nd.toNat]? = some v ∧ v.toNat < nv) ∧
    (∃ v0, n2l[l0.toNat / 2]? = some v0 ∧ v0.toNat < nv) ∧
    (∃ v1, n2l[l1.toNat / 2]? = some v1 ∧ v1.toNat < nv)) ∧
  (lhs.toNat ≥ 2 → ∃ vt, n2l[lhs.toNat / 2]? = some vt ∧ vt.toNat < nv) ∧
  (rhs.toNat ≥ 2 → ∃ vr, n2l[rhs.toNat / 2]? = some vr ∧ vr.toNat < nv) ∧
  0 < nv

/-- Pure 0-based literal lookup for `lit` using `n2l`. -/
@[expose] public def mapLocalLit (n2l : List (BitVec 32)) (lit : UInt32) : UInt32 :=
  let v := UInt32.ofBitVec (n2l[lit.toNat / 2]?.getD cecNone32)
  (v <<< 1) ||| (lit &&& (1 : UInt32))

/-- Pure `1`-based DIMACS literal from a `0`-based Kissat literal. -/
@[expose] public def dimacsLitOf0 (loc : Nat) : Literal Nat :=
  (loc / 2 + 1, loc % 2 == 0)

/-- Three Tseitin clauses encoding AND gate `o ↔ (a ∧ b)` in 1-based DIMACS literals. -/
@[expose] public def andGateClauses1 (o a b : Nat) : List (CNF.Clause Nat) :=
  [ CNF.Clause.ofLiterals [dimacsLitOf0 (o ^^^ 1), dimacsLitOf0 a]
  , CNF.Clause.ofLiterals [dimacsLitOf0 (o ^^^ 1), dimacsLitOf0 b]
  , CNF.Clause.ofLiterals [dimacsLitOf0 o, dimacsLitOf0 (a ^^^ 1), dimacsLitOf0 (b ^^^ 1)] ]

/-- Target mismatch clauses for `(lhs, rhs)` (`unit` if `rhs ≤ 1`, else `2`-clause XOR). -/
@[expose] public def targetClauses1 (tl rl rhs : Nat) : List (CNF.Clause Nat) :=
  if rhs ≤ 1 then
    [CNF.Clause.ofLiterals [dimacsLitOf0 (tl ^^^ (rhs % 2))]]
  else
    [ CNF.Clause.ofLiterals [dimacsLitOf0 tl, dimacsLitOf0 rl]
    , CNF.Clause.ofLiterals [dimacsLitOf0 (tl ^^^ 1), dimacsLitOf0 (rl ^^^ 1)] ]

/-- Full local cone CNF (`List (CNF.Clause Nat)`) matching `cec_cone_refute_kitten` and
`cec_write_cone_dimacs` 1-to-1. -/
@[expose] public def coneCnfClauses1 (newW : List (BitVec 64))
    (n2l cone : List (BitVec 32)) (lhs rhs : UInt32) (nCone : Nat) : List (CNF.Clause Nat) :=
  let gateCls := (List.range nCone).flatMap fun i =>
    let nd := (cone[i]?.getD 0#32).toNat
    let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
    let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
    let aLoc := (mapLocalLit n2l l0).toNat
    let bLoc := (mapLocalLit n2l l1).toNat
    andGateClauses1 oLoc aLoc bLoc
  let tl := (mapLocalLit n2l lhs).toNat
  let rl := (mapLocalLit n2l rhs).toNat
  gateCls ++ targetClauses1 tl rl rhs.toNat

/-- Pure `CNF Nat` built from `coneCnfClauses1`. -/
@[expose] public def coneCnf1 (newW : List (BitVec 64))
    (n2l cone : List (BitVec 32)) (lhs rhs : UInt32) (nCone : Nat) : CNF Nat :=
  (coneCnfClauses1 newW n2l cone lhs rhs nCone).foldl CNF.add CNF.empty

/-- Semantic refutation soundness for `(ng, cone, lhs, rhs)`: either `lhs = rhs` directly
or the encoded Tseitin cone CNF is unsatisfiable. -/
@[expose] public def ConeRefutedProp (newW : List (BitVec 64))
    (n2l cone : List (BitVec 32)) (lhs rhs : UInt32) (nCone : Nat) : Prop :=
  lhs = rhs ∨ (coneCnf1 newW n2l cone lhs rhs nCone).Unsat

/-- Decimal string length of a natural number matching `bv_dec_len`. -/
@[expose] public def decLenNat (n : Nat) : Nat :=
  if n < 10 then 1 else 1 + decLenNat (n / 10)

/-- Encoded DIMACS literal byte length (`bv_lit_bytes`), including sign and trailing space. -/
@[expose] public def litBytesNat (loc : Nat) : Nat :=
  (if loc % 2 == 1 then 1 else 0) + decLenNat (loc / 2 + 1) + 1

/-- Exact DIMACS byte count formula mirroring `cec_cone_dimacs_bytes`. -/
@[expose] public def coneDimacsLenNat (newW : List (BitVec 64))
    (n2l cone : List (BitVec 32)) (lhs rhs : UInt32) (nCone nv : Nat) : Nat :=
  let nc := 3 * nCone + (if rhs.toNat ≤ 1 then 1 else 2)
  let hdr := 8 + decLenNat nv + decLenNat nc
  let gateBytes := (List.range nCone).foldl (fun acc i =>
    let nd := (cone[i]?.getD 0#32).toNat
    let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
    let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
    let aLoc := (mapLocalLit n2l l0).toNat
    let bLoc := (mapLocalLit n2l l1).toNat
    acc +
      litBytesNat (oLoc ^^^ 1) + litBytesNat aLoc + 2 +
      litBytesNat (oLoc ^^^ 1) + litBytesNat bLoc + 2 +
      litBytesNat oLoc + litBytesNat (aLoc ^^^ 1) + litBytesNat (bLoc ^^^ 1) + 2) 0
  let tl := (mapLocalLit n2l lhs).toNat
  let tailBytes :=
    if rhs.toNat ≤ 1 then
      litBytesNat (tl ^^^ (rhs.toNat % 2)) + 2
    else
      let rl := (mapLocalLit n2l rhs).toNat
      litBytesNat tl + litBytesNat rl + 2 +
      litBytesNat (tl ^^^ 1) + litBytesNat (rl ^^^ 1) + 2
  hdr + gateBytes + tailBytes

/-- Full `ConeSat` memory slice (`cecArenaMem` excluding `orig_aig` / `out_pairs` when framed). -/
@[expose] public def coneSatMem (s : CecCtxState) (newW : List (BitVec 64))
    (n2l l2n cone lits : List (BitVec 32)) (dimBs : List UInt8) : Mem 64 → Prop :=
  cecCtxMem s.work_base s ⋆
  array64 s.new_aig newW ⋆
  array (t := i32) s.node_to_local n2l ⋆
  array (t := i32) s.local_to_node l2n ⋆
  array (t := i32) s.cone_buf cone ⋆
  array (t := i32) s.lits_buf lits ⋆
  bytesMem s.dimacs_buf dimBs ⋆
  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat

/-- Minimal `ConeSat` buffer shape invariants (`l2n`, `cone`, `lits`, `dimacs_buf`, `sub_work`). -/
@[expose] public def ConeSatBufsOk (s : CecCtxState)
    (l2n cone lits : List (BitVec 32)) (dimBs : List UInt8) : Prop :=
  l2n.length = s.new_cap.toNat ∧
  cone.length = s.new_cap.toNat ∧
  lits.length = 4 ∧
  64 ≤ s.dimacs_cap.toNat ∧
  s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 ∧
  dimBs.length = s.dimacs_cap.toNat ∧
  s.sub_work.toNat ≤ s.work_end.toNat

end LeanQbe.T.Examples.Cec.Spec.ConeSat
