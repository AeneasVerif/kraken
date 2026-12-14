/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.Header
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_solve_bytes
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Coalesced Specifications for `ConeSat` (`Spec.ConeSat`)

Defines all `13` per-function `ConeSat` contracts matching `Src.ConeSat.cec_cone_fns` 1-to-1
(`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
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
open LeanQbe.T.Examples.Cec.Spec.Header

/-- Local variable mapping memory footprint (`CecCtx` + `new_aig` + `n2l` + `l2n` + `cone`). -/
@[expose] public def coneMapMem (cxPtr : BitVec 64) (s : CecCtxState)
    (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32)) : Mem 64 → Prop :=
  cecCtxMem cxPtr s ⋆
  array64 s.new_aig newW ⋆
  array (t := i32) s.node_to_local n2l ⋆
  array (t := i32) s.local_to_node l2n ⋆
  array (t := i32) s.cone_buf cone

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

/-- Stamp-free local variable assignment contract for `cec_map_local(cx, lit, nv)`. -/
@[expose] public def cecMapLocalSpec : Spec [i64, i32, i32] [i32, i32] :=
  fun (cxPtr, lit, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (n2l l2n : List (BitVec 32)) (R : Mem 64 → Prop),
      (lit >>> 1).toNat < s.new_len.toNat ∧
      ConePartialMap s.new_len.toNat s.new_cap.toNat nv.toNat n2l l2n ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.local_to_node l2n ⋆ R) m ∧
      ∀ (locLit nv' : BitVec 32) (n2l' l2n' : List (BitVec 32)) m',
        ConePartialMap s.new_len.toNat s.new_cap.toNat nv'.toNat n2l' l2n' →
        (∃ v, n2l'[(lit >>> 1).toNat]? = some v ∧ v.toNat < nv'.toNat ∧
          locLit = (v <<< 1) ||| (lit &&& 1#32)) →
        (∀ k, k < nv.toNat → l2n'[k]? = l2n[k]?) →
        (∀ nd, nd < s.new_cap.toNat → nd ≠ (lit >>> 1).toNat → n2l'[nd]? = n2l[nd]?) →
        (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l' ⋆
          array (t := i32) s.local_to_node l2n' ⋆ R) m' →
        Q (locLit, nv', ()) m'

/-- `O(|cone|)` stamp-free clear contract restoring `LocalClearInv` (`cec_clear_local(cx, nv)`). -/
@[expose] public def cecClearLocalSpec : Spec [i64, i32] [] :=
  fun (cxPtr, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (n2l l2n : List (BitVec 32)) (R : Mem 64 → Prop),
      ConePartialMap s.new_len.toNat s.new_cap.toNat nv.toNat n2l l2n ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.local_to_node l2n ⋆ R) m ∧
      ∀ (n2l' : List (BitVec 32)) m',
        LocalClearInv s.new_cap.toNat n2l' →
        (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l' ⋆
          array (t := i32) s.local_to_node l2n ⋆ R) m' →
        Q () m'

/-- Local cone numbering and gate topological validation for `cec_assign_cone_vars`. -/
@[expose] public def cecAssignConeVarsSpec : Spec [i64, i32, i32, i32] [.bool, i32] :=
  fun (cxPtr, lhs, rhs, nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (ng : Aig) (R : Mem 64 → Prop),
      NewAigInv s newW ng ∧
      LocalClearInv s.new_cap.toNat n2l ∧
      l2n.length = s.new_cap.toNat ∧
      ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone ∧
      2 ≤ lhs.toNat ∧ (lhs >>> 1).toNat < s.new_len.toNat ∧
      (rhs.toNat ≥ 2 → (rhs >>> 1).toNat < s.new_len.toNat) ∧
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ R) m ∧
      ∀ (ok : Bool) (nv : BitVec 32) (n2l' l2n' : List (BitVec 32)) m',
        (coneMapMem cxPtr s newW n2l' l2n' cone ⋆ R) m' →
        (ok = true →
          ConeAssignedInv s newW n2l' l2n' cone
            (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat) →
        (ok = false → LocalClearInv s.new_cap.toNat n2l' ∧ l2n'.length = s.new_cap.toNat) →
        Q (ok, nv, ()) m'

/-- Initializes Kitten inside `[sub_work, work_end)` when `avail ≥ 524288`. -/
@[expose] public def cecInitKittenSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (dimBs : List UInt8) (R : Mem 64 → Prop),
      64 ≤ s.dimacs_cap.toNat ∧
      s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 ∧
      dimBs.length = s.dimacs_cap.toNat ∧
      s.sub_work.toNat ≤ s.work_end.toNat ∧
      s.kitten_ok = 0#32 ∧
      (cecCtxMem cxPtr s ⋆ bytesMem s.dimacs_buf dimBs ⋆
        cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (dimBs' : List UInt8) m',
        s' = { s with kissat_hdr := s'.kissat_hdr,
                      kitten_ok := s'.kitten_ok,
                      kitten_max_v := s'.kitten_max_v } →
        dimBs'.length = s.dimacs_cap.toNat →
        (cecCtxMem cxPtr s' ⋆ bytesMem s.dimacs_buf dimBs' ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆ R) m' →
        (ok = true → s'.kitten_ok = 1#32 ∧ 0 < s'.kitten_max_v.toNat) →
        (ok = false → s'.kitten_ok = 0#32 ∧ s'.kitten_max_v = 0#32) →
        Q (ok, ()) m'

/-- Fills `lits[0..2]` with `(o^1, a, b)` local literals for `new_aig[nd]` (`0` Kitten state). -/
@[expose] public def cecFillGateLitsSpec : Spec [i64, i64, i32, i64] [] :=
  fun (aigPtr, n2lPtr, nd, litsPtr, ()) m Q _ =>
    ∃ (newW : List (BitVec 64)) (n2l lits : List (BitVec 32)) (R : Mem 64 → Prop),
      let (l0, l1) := decodeGate64 (newW[nd.toNat]?.getD 0#64)
      nd.toNat < newW.length ∧
      nd.toNat < n2l.length ∧
      l0.toNat / 2 < n2l.length ∧
      l1.toNat / 2 < n2l.length ∧
      (n2l[nd.toNat]?.getD 0#32).toNat < 0x80000000 ∧
      (n2l[l0.toNat / 2]?.getD 0#32).toNat < 0x80000000 ∧
      (n2l[l1.toNat / 2]?.getD 0#32).toNat < 0x80000000 ∧
      lits.length = 4 ∧
      (array64 aigPtr newW ⋆ array (t := i32) n2lPtr n2l ⋆
        array (t := i32) litsPtr lits ⋆ R) m ∧
      ∀ m',
        let oLoc := ((n2l[nd.toNat]?.getD 0#32).toNat) * 2
        let aLoc := (mapLocalLit n2l l0).toNat
        let bLoc := (mapLocalLit n2l l1).toNat
        let lits' := [BitVec.ofNat 32 (oLoc ^^^ 1), BitVec.ofNat 32 aLoc,
          BitVec.ofNat 32 bLoc, lits[3]?.getD 0#32]
        (array64 aigPtr newW ⋆ array (t := i32) n2lPtr n2l ⋆
          array (t := i32) litsPtr lits' ⋆ R) m' →
        Q () m'

/-- Tier-1 bounded Kitten solver refutation contract (`cec_cone_refute_kitten`). -/
@[expose] public def cecConeRefuteKittenSpec : Spec [i64, i32, i32, i32, i32, i64] [.bool] :=
  fun (cxPtr, lhs, rhs, nCone, nv, _tickLim, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone lits : List (BitVec 32))
      (R : Mem 64 → Prop),
      ConeAssignedInv s newW n2l l2n cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat ∧
      lits.length = 4 ∧
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m ∧
      ∀ (ok : Bool) (lits' : List (BitVec 32)) m',
        lits'.length = 4 →
        (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits' ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' →
        (ok = true → (coneCnf1 newW n2l cone
          (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat).Unsat) →
        Q (ok, ()) m'

/-- Exact DIMACS byte-count calculation contract for `cec_cone_dimacs_bytes`. -/
@[expose] public def cecConeDimacsBytesSpec : Spec [i64, i32, i32, i32, i32] [i64] :=
  fun (cxPtr, lhs, rhs, nCone, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (R : Mem 64 → Prop),
      ConeAssignedInv s newW n2l l2n cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat ∧
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ R) m ∧
      Q (BitVec.ofNat 64 (coneDimacsLenNat newW n2l cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat), ()) m

/-- Local cone ASCII DIMACS serializer contract matching `parseDimacs` to `coneCnf1`. -/
@[expose] public def cecWriteConeDimacsSpec : Spec [i64, i32, i32, i32, i32] [i64] :=
  fun (cxPtr, lhs, rhs, nCone, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (dimBs : List UInt8) (need : Nat) (R : Mem 64 → Prop),
      need = coneDimacsLenNat newW n2l cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat ∧
      need ≤ s.dimacs_cap.toNat ∧
      s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 ∧
      dimBs.length = s.dimacs_cap.toNat ∧
      ConeAssignedInv s newW n2l l2n cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat ∧
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ bytesMem s.dimacs_buf dimBs ⋆ R) m ∧
      ∀ (written : BitVec 64) (dimBs' : List UInt8) m',
        written = BitVec.ofNat 64 need →
        dimBs'.length = s.dimacs_cap.toNat →
        parseDimacs (dimBs'.take need) = some (coneCnf1 newW n2l cone
          (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat) →
        (coneMapMem cxPtr s newW n2l l2n cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) m' →
        Q (written, ()) m'

/-- Tier-2 Kissat DIMACS refutation fallback contract (`cec_cone_refute_kissat`). -/
@[expose] public def cecConeRefuteKissatSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (cxPtr, lhs, rhs, nCone, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone lits : List (BitVec 32))
      (dimBs : List UInt8) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      64 ≤ s.dimacs_cap.toNat ∧
      s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 ∧
      dimBs.length = s.dimacs_cap.toNat ∧
      s.sub_work.toNat ≤ s.work_end.toNat ∧
      ConeAssignedInv s newW n2l l2n cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat ∧
      (coneSatMem s newW n2l l2n cone lits dimBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (dimBs' : List UInt8) m',
        s' = { s with kissat_hdr := s'.kissat_hdr,
                      kitten_ok := s'.kitten_ok,
                      kitten_max_v := s'.kitten_max_v } →
        dimBs'.length = s.dimacs_cap.toNat →
        (coneSatMem s' newW n2l l2n cone lits dimBs' ⋆ R) m' →
        (ok = true → (coneCnf1 newW n2l cone
          (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat).Unsat) →
        Q (ok, ()) m'

/-- Three-tier (Tier 0 O(1) -> Tier 1 Kitten -> Tier 2 Kissat) cone refutation contract. -/
@[expose] public def cecConeRefuteSpec : Spec [i64, i32, i32, i32, i64] [.bool] :=
  fun (cxPtr, lhs, rhs, nCone, _tickLim, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone lits : List (BitVec 32))
      (dimBs : List UInt8) (ng : Aig) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      NewAigInv s newW ng ∧
      LocalClearInv s.new_cap.toNat n2l ∧
      l2n.length = s.new_cap.toNat ∧
      lits.length = 4 ∧
      64 ≤ s.dimacs_cap.toNat ∧
      s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 ∧
      dimBs.length = s.dimacs_cap.toNat ∧
      s.sub_work.toNat ≤ s.work_end.toNat ∧
      ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone ∧
      (coneSatMem s newW n2l l2n cone lits dimBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (n2l' l2n' lits' : List (BitVec 32))
        (dimBs' : List UInt8) m',
        s' = { s with kissat_hdr := s'.kissat_hdr,
                      kitten_ok := s'.kitten_ok,
                      kitten_max_v := s'.kitten_max_v } →
        LocalClearInv s.new_cap.toNat n2l' →
        l2n'.length = s.new_cap.toNat →
        lits'.length = 4 →
        dimBs'.length = s.dimacs_cap.toNat →
        (coneSatMem s' newW n2l' l2n' cone lits' dimBs' ⋆ R) m' →
        (ok = true →
          ∀ ρ : Nat → Bool, ng.evalLit ρ (UInt32.ofBitVec lhs) =
            ng.evalLit ρ (UInt32.ofBitVec rhs)) →
        Q (ok, ()) m'

/-- Local SAT-sweeping node equivalence verification and `subst[target] := r_w` update contract. -/
@[expose] public def cecCheckEquivSatSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (cxPtr, target, refLit, flags, nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64))
      (sub n2l l2n cone lits : List (BitVec 32))
      (dimBs hintsBs : List UInt8) (orig ng : Aig) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      NewAigInv s newW ng ∧
      SubstInv s sub ∧
      SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
      LocalClearInv s.new_cap.toNat n2l ∧
      ConeSatBufsOk s l2n cone lits dimBs ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (coneSatMem s newW n2l l2n cone lits dimBs ⋆
        array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState)
        (sub' n2l' l2n' cone' lits' : List (BitVec 32)) (dimBs' : List UInt8) m',
        s' = { s with hints_pos := s'.hints_pos,
                      kissat_hdr := s'.kissat_hdr,
                      kitten_ok := s'.kitten_ok,
                      kitten_max_v := s'.kitten_max_v } →
        SubstInv s' sub' →
        SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat →
        LocalClearInv s.new_cap.toNat n2l' →
        ConeSatBufsOk s' l2n' cone' lits' dimBs' →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        (coneSatMem s' newW n2l' l2n' cone' lits' dimBs' ⋆
          array (t := i32) s.subst sub' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        (ok = true →
          s.n_pi.toNat < target.toNat ∧ target.toNat < s.cur.toNat ∧
          (((flags &&& 1#32) = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
           ((flags &&& 1#32) = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat)) ∧
          ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone') →
        Q (ok, ()) m'

/-- Deterministic miter XOR-OR folding over all `n_out` substituted output pairs. -/
@[expose] public def cecFoldMiterXorSpec : Spec [i64] [i32] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW outW : List (BitVec 64)) (sub ht : List (BitVec 32))
      (ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      NewAigInv s newW ng ∧
      HtInv s newW ht ∧
      SubstInv s sub ∧
      OutPairsInv s outW outs ∧
      s.cur = s.orig_len ∧
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.ht ht ⋆
        array (t := i32) s.subst sub ⋆ array64 s.out_pairs outW ⋆ R) m ∧
      ∀ (acc : BitVec 32) (s' : CecCtxState) (newW' : List (BitVec 64))
        (ht' : List (BitVec 32)) (ng' : Aig) m',
        NewAigInv s' newW' ng' →
        HtInv s' newW' ht' →
        NgExtends ng ng' →
        s' = { s with new_len := s'.new_len } →
        (cecCtxMem cxPtr s' ⋆ array64 s.new_aig newW' ⋆ array (t := i32) s.ht ht' ⋆
          array (t := i32) s.subst sub ⋆ array64 s.out_pairs outW ⋆ R) m' →
        (acc ≠ cecNone32 →
          (acc >>> 1).toNat < s'.new_len.toNat ∧
          (∀ ρ, ng'.evalLit ρ (UInt32.ofBitVec acc) =
            outs.any (fun p => xor
              (ng.evalLit ρ (substLit (sub.map UInt32.ofBitVec).toArray p.1))
              (ng.evalLit ρ (substLit (sub.map UInt32.ofBitVec).toArray p.2))))) →
        Q (acc, ()) m'

/-- Final `CEC_OP_OUTPUT_SAT` miter folding + cone refutation + `out_ok := 1` contract. -/
@[expose] public def cecCheckOutputSatSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (orig ng : Aig)
      (outs : List (UInt32 × UInt32)) (hintsBs : List UInt8) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecModelInv s b orig ng outs ∧
      SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (cecArenaMem s b ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
        CecModelInv s' b' orig ng' outs →
        SubstOk orig ng' (b'.sub.map UInt32.ofBitVec).toArray s'.cur.toNat →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        s' = { s with hints_pos := s'.hints_pos,
                      new_len := s'.new_len,
                      kissat_hdr := s'.kissat_hdr,
                      kitten_ok := s'.kitten_ok,
                      kitten_max_v := s'.kitten_max_v,
                      out_ok := s'.out_ok } →
        (cecArenaMem s' b' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        (ok = true →
          s.cur = s.orig_len ∧ s.out_ok = 0#32 ∧ s.cex_found = 0#32 ∧
          s'.out_ok = 1#32 ∧
          ConeBufValid s'.n_pi.toNat s'.new_len.toNat nCone.toNat b'.cone ∧
          MiterEquiv ⟨orig, outs⟩) →
        (ok = false → s'.out_ok = s.out_ok) →
        Q (ok, ()) m'

/-- Canonical `13`-row `SpecEntry` table matching `Src.ConeSat.cec_cone_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_map_local", [i64, i32, i32], [i32, i32], cecMapLocalSpec, true⟩
  , ⟨"cec_clear_local", [i64, i32], [], cecClearLocalSpec, true⟩
  , ⟨"cec_assign_cone_vars", [i64, i32, i32, i32], [.bool, i32], cecAssignConeVarsSpec, true⟩
  , ⟨"cec_init_kitten", [i64], [.bool], cecInitKittenSpec, true⟩
  , ⟨"cec_fill_gate_lits", [i64, i64, i32, i64], [], cecFillGateLitsSpec, true⟩
  , ⟨"cec_cone_refute_kitten",
      [i64, i32, i32, i32, i32, i64], [.bool], cecConeRefuteKittenSpec, true⟩
  , ⟨"cec_cone_dimacs_bytes",
      [i64, i32, i32, i32, i32], [i64], cecConeDimacsBytesSpec, true⟩
  , ⟨"cec_write_cone_dimacs",
      [i64, i32, i32, i32, i32], [i64], cecWriteConeDimacsSpec, true⟩
  , ⟨"cec_cone_refute_kissat",
      [i64, i32, i32, i32, i32], [.bool], cecConeRefuteKissatSpec, true⟩
  , ⟨"cec_cone_refute", [i64, i32, i32, i32, i64], [.bool], cecConeRefuteSpec, true⟩
  , ⟨"cec_check_equiv_sat",
      [i64, i32, i32, i32, i32], [.bool], cecCheckEquivSatSpec, true⟩
  , ⟨"cec_fold_miter_xor", [i64], [i32], cecFoldMiterXorSpec, true⟩
  , ⟨"cec_check_output_sat", [i64, i32], [.bool], cecCheckOutputSatSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.ConeSat
