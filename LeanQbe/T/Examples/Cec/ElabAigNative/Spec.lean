/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Netlist.AigLowerCore
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.ReactiveSemantics

/-!
# Pure-Lean Specification & Soundness of the `ELAG` `ElabNetlist → AigerSeq` Witness Checker
(`LeanQbe.T.Examples.Cec.ElabAigNative.Spec`)

Defines the compact little-endian `u32` wire format `ELAG` v1 (`magic = 0x47414C45`, `version = 1`)
carrying an `AigerSeq` together with a `netToLit` literal map and flattened primitive combinational
& flop-next-state witness operations (`CONST`, `COPY/NOT`, `AND`, `OR`), plus the linear `O(N)`
executable validator `checkElabAigWire` and its `<= std3` soundness proofs:

1. **`checkAndEq_sound`:** Proves that the strashed/constant-folded AIG AND gate check implies
   exact semantic conjunction `g.evalLit ρ outLit = (g.evalLit ρ la && g.evalLit ρ lb)`.
2. **`checkElabAigWire_sound`:** Proves that `checkElabAigWire bs = true` guarantees
   `parseElabAigWire bs = some w`, `w.toAig.Wf`, and exact bit-level agreement of `w.toAig` with
   every PI binding, flop `Q` binding, primitive operation, flop next-state literal, and PO literal.
3. **`checkElabAigWire_elabNetlist_sound`:** Composes `checkElabAigWire_sound` with
   `ReactiveSemantics.elabReactiveRound_exists` and `elabReactiveRound_unique_allDriven` so any
   well-formed, all-driven `ElabNetlist` matching `w` agrees bit-for-bit with `w.toAig` on every
   input and flop state `(inp, st)` (`<= std3`, `0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ElabAigNative

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

public section

/-! ## 1. `ELAG` v1 Binary Wire Format Constants & Data Structures -/

/-- Little-endian `"ELAG"` magic (`0x47414C45`). -/
@[expose] def elabAigMagic : Nat := 0x47414C45

/-- Wire format version (`1`). -/
@[expose] def elabAigVersion : Nat := 1

/-- Maximum total atom + gate count ensuring `2 * (I + L + 1 + A) < 2^32`. -/
@[expose] def elabAigMaxVar : Nat := 0x3FFFFFFF

/-- Read a `32`-bit little-endian unsigned word from byte list `bs` at byte offset `off`. -/
@[expose] def rd32At (bs : List UInt8) (off : Nat) : UInt32 :=
  let b0 := (bs.getD off 0).toUInt32
  let b1 := (bs.getD (off + 1) 0).toUInt32
  let b2 := (bs.getD (off + 2) 0).toUInt32
  let b3 := (bs.getD (off + 3) 0).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Read word `idx` (4-byte little-endian unsigned `u32` promoted to `Nat`) from `bs`. -/
@[expose] def rdWord (bs : List UInt8) (idx : Nat) : Nat :=
  (rd32At bs (4 * idx)).toNat

/-- Primitive 2-input flattened combinational / flop-next-state witness operation:
- `tag = 0` (`CONST`): `outId := (aId != 0)` with `aId ≤ 1`,
- `tag = 1` (`COPY/NOT`): `outId := aId ^^ (bId != 0)` with `bId ≤ 1`,
- `tag = 2` (`AND`): `outId := aId && bId`,
- `tag = 3` (`OR`): `outId := aId || bId`. -/
structure ElabPrimOp where
  outId : Nat
  tag   : Nat
  aId   : Nat
  bId   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Semantic Boolean evaluation of one `ElabPrimOp` under a net valuation `env`. -/
@[expose] def ElabPrimOp.eval (env : NetId → Bool) (op : ElabPrimOp) : Bool :=
  match op.tag with
  | 0 => op.aId != 0
  | 1 => env op.aId ^^ (op.bId != 0)
  | 2 => env op.aId && env op.bId
  | _ => env op.aId || env op.bId

/-- Parsed `ELAG` v1 witness record containing the AIG gates, `netToLit` table, PI/flop/PO
bindings, and primitive witness ops. -/
structure ElabAigWire where
  numNets      : Nat
  nPi          : Nat
  nFlop        : Nat
  nPo          : Nat
  nAnd         : Nat
  nOp          : Nat
  ands         : Array (UInt32 × UInt32)
  netToLit     : Array UInt32
  piIds        : Array Nat
  flopQIds     : Array Nat
  flopNextIds  : Array Nat
  flopNextLits : Array UInt32
  poIds        : Array Nat
  poLits       : Array UInt32
  ops          : Array ElabPrimOp
  deriving DecidableEq, Repr, Inhabited

/-- Total number of 32-bit words in an `ELAG` v1 buffer for given header dimensions. -/
@[expose] def elabAigTotalWords (numNets nPi nFlop nPo nAnd nOp : Nat) : Nat :=
  8 + 2 * nAnd + numNets + nPi + 3 * nFlop + 2 * nPo + 4 * nOp

/-- Word offsets of each section inside an `ELAG` v1 buffer. -/
@[expose] def offAnds : Nat := 8
@[expose] def offNet (nAnd : Nat) : Nat := 8 + 2 * nAnd
@[expose] def offPi (nAnd numNets : Nat) : Nat := offNet nAnd + numNets
@[expose] def offFlop (nAnd numNets nPi : Nat) : Nat := offPi nAnd numNets + nPi
@[expose] def offPo (nAnd numNets nPi nFlop : Nat) : Nat := offFlop nAnd numNets nPi + 3 * nFlop
@[expose] def offOp (nAnd numNets nPi nFlop nPo : Nat) : Nat :=
  offPo nAnd numNets nPi nFlop + 2 * nPo

/-- Extract the underlying combinational `Aig` (`A = nPi + nFlop`, `nodes = ands`). -/
@[expose] def ElabAigWire.toAig (w : ElabAigWire) : Aig :=
  { A := w.nPi + w.nFlop, nodes := w.ands }

/-- Extract the sequential `AigerSeq` represented by `w`. -/
@[expose] def ElabAigWire.toAigerSeq (w : ElabAigWire) : AigerSeq :=
  { I := w.nPi, L := w.nFlop, O := w.nPo, A := w.nAnd
  , latchNext := w.flopNextLits
  , latchReset := Array.replicate w.nFlop .undef
  , outs := w.poLits
  , ands := w.ands }

/-- Parse an `ELAG` v1 byte list into `ElabAigWire` (checking magic, version, and exact byte
length `4 * totalWords`). -/
@[expose] def parseElabAigWire (bs : List UInt8) : Option ElabAigWire :=
  if bs.length < 32 then none
  else if rdWord bs 0 != elabAigMagic || rdWord bs 1 != elabAigVersion then none
  else
    let numNets := rdWord bs 2
    let nPi     := rdWord bs 3
    let nFlop   := rdWord bs 4
    let nPo     := rdWord bs 5
    let nAnd    := rdWord bs 6
    let nOp     := rdWord bs 7
    let totW    := elabAigTotalWords numNets nPi nFlop nPo nAnd nOp
    if bs.length != 4 * totW || nPi + nFlop + 1 + nAnd > elabAigMaxVar then none
    else
      let oN  := offNet nAnd
      let oP  := offPi nAnd numNets
      let oF  := offFlop nAnd numNets nPi
      let oO  := offPo nAnd numNets nPi nFlop
      let oOp := offOp nAnd numNets nPi nFlop nPo
      some
        { numNets := numNets, nPi := nPi, nFlop := nFlop, nPo := nPo, nAnd := nAnd, nOp := nOp
        , ands := Array.ofFn (n := nAnd) fun k =>
            (rd32At bs (4 * (offAnds + 2 * k.val)), rd32At bs (4 * (offAnds + 2 * k.val + 1)))
        , netToLit := Array.ofFn (n := numNets) fun id => rd32At bs (4 * (oN + id.val))
        , piIds := Array.ofFn (n := nPi) fun i => rdWord bs (oP + i.val)
        , flopQIds := Array.ofFn (n := nFlop) fun j => rdWord bs (oF + 3 * j.val)
        , flopNextIds := Array.ofFn (n := nFlop) fun j => rdWord bs (oF + 3 * j.val + 1)
        , flopNextLits := Array.ofFn (n := nFlop) fun j => rd32At bs (4 * (oF + 3 * j.val + 2))
        , poIds := Array.ofFn (n := nPo) fun k => rdWord bs (oO + 2 * k.val)
        , poLits := Array.ofFn (n := nPo) fun k => rd32At bs (4 * (oO + 2 * k.val + 1))
        , ops := Array.ofFn (n := nOp) fun k =>
            { outId := rdWord bs (oOp + 4 * k.val)
            , tag   := rdWord bs (oOp + 4 * k.val + 1)
            , aId   := rdWord bs (oOp + 4 * k.val + 2)
            , bId   := rdWord bs (oOp + 4 * k.val + 3) } }

/-! ## 2. Exact Linear-Pass Witness Checker (`checkAndEq`, `checkElabAigWire`) -/

/-- Check that `outLit` denotes the conjunction `la ∧ lb` inside the AIG stored at word offset `8`
of `bs` (with `baseLits = 2 * (nPi + nFlop + 1)` and `nAnd` gates):
handles constant folding (`la = 0`, `lb = 0`, `la = lb ^ 1`), identities (`la = 1`, `lb = 1`,
`la = lb`), and direct gate lookup (`outLit = baseLits + 2 * gIdx`,
`ands[gIdx] ∈ {(la,lb), (lb,la)}`).
-/
@[expose] def checkAndEqWords (bs : List UInt8) (baseLits nAnd outLit la lb : Nat) : Bool :=
  if la == 0 || lb == 0 || la == (lb ^^^ 1) then
    outLit == 0
  else if la == 1 then
    outLit == lb
  else if lb == 1 || la == lb then
    outLit == la
  else if outLit < baseLits || (outLit &&& 1) != 0 then
    false
  else
    let gIdx := (outLit - baseLits) >>> 1
    if gIdx >= nAnd then false
    else
      let g0 := rdWord bs (offAnds + 2 * gIdx)
      let g1 := rdWord bs (offAnds + 2 * gIdx + 1)
      (g0 == la && g1 == lb) || (g0 == lb && g1 == la)

/-- Bounded range-all predicate `∀ k ∈ [0, n), p k = true` (matching our QBE `loop`s 1-to-1). -/
@[expose] def allRange (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allRange k p && p k

/-- Check section 1: every AIG AND gate `k < nAnd` is acyclic (`a < lhs ∧ b < lhs`). -/
@[expose] def checkAndsSection (bs : List UInt8) (baseLits nAnd : Nat) : Bool :=
  allRange nAnd fun k =>
    let lhs := baseLits + 2 * k
    rdWord bs (offAnds + 2 * k) < lhs && rdWord bs (offAnds + 2 * k + 1) < lhs

/-- Check section 2: every `netToLit[id]` (`id < numNets`) is in-bounds `< maxLit`. -/
@[expose] def checkNetsSection (bs : List UInt8) (oN numNets maxLit : Nat) : Bool :=
  allRange numNets fun id => rdWord bs (oN + id) < maxLit

/-- Check section 3: every PI `i < nPi` binds `netToLit[piIds[i]] = 2 * (i + 1)`. -/
@[expose] def checkPisSection (bs : List UInt8) (oN oP numNets nPi : Nat) : Bool :=
  allRange nPi fun i =>
    let pid := rdWord bs (oP + i)
    pid < numNets && rdWord bs (oN + pid) == 2 * (i + 1)

/-- Check section 4: every flop `j < nFlop` binds `netToLit[qId] = 2 * (nPi + j + 1)` and
`netToLit[nextId] = nextLit`. -/
@[expose] def checkFlopsSection (bs : List UInt8) (oN oF numNets nPi nFlop : Nat) : Bool :=
  allRange nFlop fun j =>
    let qId     := rdWord bs (oF + 3 * j)
    let nextId  := rdWord bs (oF + 3 * j + 1)
    let nextLit := rdWord bs (oF + 3 * j + 2)
    qId < numNets && rdWord bs (oN + qId) == 2 * (nPi + j + 1) &&
    nextId < numNets && rdWord bs (oN + nextId) == nextLit

/-- Check section 5: every PO `k < nPo` binds `netToLit[poId] = poLit`. -/
@[expose] def checkPosSection (bs : List UInt8) (oN oO numNets nPo : Nat) : Bool :=
  allRange nPo fun k =>
    let poId  := rdWord bs (oO + 2 * k)
    let poLit := rdWord bs (oO + 2 * k + 1)
    poId < numNets && rdWord bs (oN + poId) == poLit

/-- Check section 6: every primitive op `k < nOp` (`CONST`/`COPY-NOT`/`AND`/`OR`) matches the AIG
under `netToLit`. -/
@[expose] def checkOpsSection (bs : List UInt8) (baseLits nAnd oN oOp numNets nOp : Nat) : Bool :=
  allRange nOp fun k =>
    let outId := rdWord bs (oOp + 4 * k)
    let tag   := rdWord bs (oOp + 4 * k + 1)
    let aId   := rdWord bs (oOp + 4 * k + 2)
    let bId   := rdWord bs (oOp + 4 * k + 3)
    if outId >= numNets then false
    else
      let outLit := rdWord bs (oN + outId)
      if tag == 0 then
        aId ≤ 1 && outLit == aId
      else if tag == 1 then
        aId < numNets && bId ≤ 1 && outLit == (rdWord bs (oN + aId) ^^^ bId)
      else if tag == 2 then
        aId < numNets && bId < numNets &&
        checkAndEqWords bs baseLits nAnd outLit (rdWord bs (oN + aId)) (rdWord bs (oN + bId))
      else if tag == 3 then
        aId < numNets && bId < numNets &&
        checkAndEqWords bs baseLits nAnd (outLit ^^^ 1)
          (rdWord bs (oN + aId) ^^^ 1) (rdWord bs (oN + bId) ^^^ 1)
      else false

/-- Complete `O(N)` linear-pass `ELAG` v1 wire validator (matched 1-to-1 by our verified x86-64
QBE checker `elab_aig_check_bytes`). -/
@[expose] def checkElabAigWire (bs : List UInt8) : Bool :=
  if bs.length < 32 then false
  else if rdWord bs 0 != elabAigMagic || rdWord bs 1 != elabAigVersion then false
  else
    let numNets := rdWord bs 2
    let nPi     := rdWord bs 3
    let nFlop   := rdWord bs 4
    let nPo     := rdWord bs 5
    let nAnd    := rdWord bs 6
    let nOp     := rdWord bs 7
    let totW    := elabAigTotalWords numNets nPi nFlop nPo nAnd nOp
    if bs.length != 4 * totW || nPi + nFlop + 1 + nAnd > elabAigMaxVar then false
    else
      let baseLits := 2 * (nPi + nFlop + 1)
      let maxLit   := baseLits + 2 * nAnd
      let oN  := offNet nAnd
      let oP  := offPi nAnd numNets
      let oF  := offFlop nAnd numNets nPi
      let oO  := offPo nAnd numNets nPi nFlop
      let oOp := offOp nAnd numNets nPi nFlop nPo
      checkAndsSection bs baseLits nAnd &&
      checkNetsSection bs oN numNets maxLit &&
      checkPisSection bs oN oP numNets nPi &&
      checkFlopsSection bs oN oF numNets nPi nFlop &&
      checkPosSection bs oN oO numNets nPo &&
      checkOpsSection bs baseLits nAnd oN oOp numNets nOp

/-- Raw atom assignment encoding `(inp : Bits nPi, st : Bits nFlop)` matching
`AigLowerCore.encodeEnv`. -/
@[expose] def encodeEnvRaw (nPi nFlop : Nat) (inp : Bits nPi) (st : Bits nFlop) : Nat → Bool :=
  fun n =>
    if n == 0 then false
    else if h1 : n - 1 < nPi then inp ⟨n - 1, h1⟩
    else if h2 : n - 1 - nPi < nFlop then st ⟨n - 1 - nPi, h2⟩
    else false

/-- Structural correspondence predicate between an `ElabNetlist` `nl` and a parsed `ElabAigWire` `w`
whose primitive ops encode `nl.drivers` and `nl.flops`' next-state expressions. -/
structure ElabWireMatchesNetlist (nl : ElabNetlist) (w : ElabAigWire) : Prop where
  nPi_eq   : w.nPi = nl.piIds.size
  nFlop_eq : w.nFlop = nl.flops.size
  nPo_eq   : w.nPo = nl.poSigs.size
  pi_eq    : ∀ i : Fin nl.piIds.size, w.piIds.getD i.val 0 = nl.piIds[i]
  flopQ_eq : ∀ j : Fin nl.flops.size, w.flopQIds.getD j.val 0 = nl.flops[j].qId
  drivers_of_ops : ∀ env : NetId → Bool,
    (∀ op ∈ w.ops.toList, env op.outId = op.eval env) →
    ∀ d ∈ nl.drivers, env d.outId = d.expr.eval env
  flops_of_ops : ∀ env : NetId → Bool,
    (∀ op ∈ w.ops.toList, env op.outId = op.eval env) →
    ∀ j : Fin nl.flops.size,
      env (w.flopNextIds.getD j.val 0) = evalFlopNext true env nl.flops[j] (env nl.flops[j].qId)
  pos_of_ops : ∀ env : NetId → Bool,
    (∀ op ∈ w.ops.toList, env op.outId = op.eval env) →
    ∀ k : Fin nl.poSigs.size,
      env (w.poIds.getD k.val 0) = nl.poSigs[k].eval env

/-! ## 3. Linear-Time `ByteArray` Encoder (`fastEncodeElabAigWireBA`) -/

/-- Push a 32-bit unsigned word in little-endian byte order onto a `ByteArray`. -/
def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  let b0 := UInt8.ofNat (w.toNat &&& 0xFF)
  let b1 := UInt8.ofNat ((w.toNat >>> 8) &&& 0xFF)
  let b2 := UInt8.ofNat ((w.toNat >>> 16) &&& 0xFF)
  let b3 := UInt8.ofNat ((w.toNat >>> 24) &&& 0xFF)
  (((ba.push b0).push b1).push b2).push b3

/-- Linear-time canonical `ELAG` v1 `ByteArray` encoder. -/
def fastEncodeElabAigWireBA (w : ElabAigWire) : ByteArray := Id.run do
  let totW := elabAigTotalWords w.numNets w.nPi w.nFlop w.nPo w.nAnd w.nOp
  let mut ba := ByteArray.emptyWithCapacity (4 * totW)
  ba := pushU32LE ba (UInt32.ofNat elabAigMagic)
  ba := pushU32LE ba (UInt32.ofNat elabAigVersion)
  ba := pushU32LE ba (UInt32.ofNat w.numNets)
  ba := pushU32LE ba (UInt32.ofNat w.nPi)
  ba := pushU32LE ba (UInt32.ofNat w.nFlop)
  ba := pushU32LE ba (UInt32.ofNat w.nPo)
  ba := pushU32LE ba (UInt32.ofNat w.nAnd)
  ba := pushU32LE ba (UInt32.ofNat w.nOp)
  for k in [0:w.nAnd] do
    let (a, b) := w.ands.getD k (0, 0)
    ba := pushU32LE ba a
    ba := pushU32LE ba b
  for id in [0:w.numNets] do
    ba := pushU32LE ba (w.netToLit.getD id 0)
  for i in [0:w.nPi] do
    ba := pushU32LE ba (UInt32.ofNat (w.piIds.getD i 0))
  for j in [0:w.nFlop] do
    ba := pushU32LE ba (UInt32.ofNat (w.flopQIds.getD j 0))
    ba := pushU32LE ba (UInt32.ofNat (w.flopNextIds.getD j 0))
    ba := pushU32LE ba (w.flopNextLits.getD j 0)
  for k in [0:w.nPo] do
    ba := pushU32LE ba (UInt32.ofNat (w.poIds.getD k 0))
    ba := pushU32LE ba (w.poLits.getD k 0)
  for k in [0:w.nOp] do
    let op := w.ops.getD k default
    ba := pushU32LE ba (UInt32.ofNat op.outId)
    ba := pushU32LE ba (UInt32.ofNat op.tag)
    ba := pushU32LE ba (UInt32.ofNat op.aId)
    ba := pushU32LE ba (UInt32.ofNat op.bId)
  return ba

end

/-! ## 4. Soundness Proofs (`<= std3`, `0` `sorry`) -/

public section

theorem allRange_iff {n : Nat} {p : Nat → Bool} :
    allRange n p = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allRange]
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hPrev, hLast⟩ j hj
      by_cases hjk : j = k
      · subst hjk; exact hLast
      · exact hPrev j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega), h k (Nat.lt_succ_self k)⟩

private theorem evalLit_zero_eq (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ 0 = false := by
  unfold Aig.evalLit
  have h0 : ((0 : UInt32) >>> 1).toNat = 0 := by decide
  have h1 : ((0 : UInt32) &&& 1) = 0 := by decide
  rw [h0, h1, Aig.evalNode_zero]; rfl

private theorem evalLit_one_eq (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ 1 = true := by
  unfold Aig.evalLit
  have h0 : ((1 : UInt32) >>> 1).toNat = 0 := by decide
  have h1 : ((1 : UInt32) &&& 1) = 1 := by decide
  rw [h0, h1, Aig.evalNode_zero]; rfl

private theorem u32_ext {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

private theorem u32_ofNat_xor_one {n : Nat} (hn : n < 2 ^ 32) :
    UInt32.ofNat (n ^^^ 1) = UInt32.ofNat n ^^^ 1 := by
  apply u32_ext
  have hlt : n ^^^ 1 < 2 ^ 32 := by
    have hbv : (BitVec.ofNat 32 n ^^^ 1#32).toNat = n ^^^ 1 := by
      rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; rfl
    rw [← hbv]; exact (BitVec.ofNat 32 n ^^^ 1#32).isLt
  simp [UInt32.toNat_ofNat']

private theorem evalLit_even_gate {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool)
    {k : Nat} (hk : k < g.nodes.size) (hBound : 2 * (g.A + 1 + k) < 2 ^ 32) :
    g.evalLit ρ (UInt32.ofNat (2 * (g.A + 1 + k))) =
      (g.evalLit ρ g.nodes[k].1 && g.evalLit ρ g.nodes[k].2) := by
  unfold Aig.evalLit
  have hToNat : (UInt32.ofNat (2 * (g.A + 1 + k))).toNat = 2 * (g.A + 1 + k) := by
    simp [UInt32.toNat_ofNat', hBound]
  have hShr : ((UInt32.ofNat (2 * (g.A + 1 + k))) >>> 1).toNat = g.A + 1 + k := by
    rw [UInt32.toNat_shiftRight, hToNat, show (1 : UInt32).toNat % 32 = 1 by decide]
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hAndEq : ((UInt32.ofNat (2 * (g.A + 1 + k))) &&& 1) = 0 := u32_ext (by
    rw [UInt32.toNat_and, hToNat]
    change (2 * (g.A + 1 + k)) &&& 1 = 0
    rw [Nat.and_one_is_mod]; omega)
  rw [hShr, hAndEq, Aig.evalNode_gate hwf ρ hk]
  simp only [bne_self_eq_false, Bool.bne_false]
  rfl

private theorem evalLit_even_atom (g : Aig) (ρ : Nat → Bool)
    {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ g.A) (hBound : 2 * n < 2 ^ 32) :
    g.evalLit ρ (UInt32.ofNat (2 * n)) = ρ n := by
  unfold Aig.evalLit
  have hToNat : (UInt32.ofNat (2 * n)).toNat = 2 * n := by
    simp [UInt32.toNat_ofNat', hBound]
  have hShr : ((UInt32.ofNat (2 * n)) >>> 1).toNat = n := by
    rw [UInt32.toNat_shiftRight, hToNat, show (1 : UInt32).toNat % 32 = 1 by decide]
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hAnd : ((UInt32.ofNat (2 * n)) &&& 1) = 0 := u32_ext (by
    rw [UInt32.toNat_and, hToNat]
    change (2 * n) &&& 1 = 0
    rw [Nat.and_one_is_mod]; omega)
  rw [hShr, hAnd, Aig.evalNode_atom g ρ h1 h2]
  simp

/-- **Soundness of `checkAndEqWords` (`<= std3`):**
For any well-formed parsed `ELAG` AIG `w.toAig`, a passing `checkAndEqWords` check guarantees exact
conjunction `w.toAig.evalLit ρ outLit = (w.toAig.evalLit ρ la && w.toAig.evalLit ρ lb)`. -/
theorem checkAndEqWords_sound {bs : List UInt8} {w : ElabAigWire}
    (hParse : parseElabAigWire bs = some w) (hWf : w.toAig.Wf)
    (ρ : Nat → Bool) {outLit la lb : UInt32}
    (hChk : checkAndEqWords bs (2 * (w.nPi + w.nFlop + 1)) w.nAnd
      outLit.toNat la.toNat lb.toNat = true) :
    w.toAig.evalLit ρ outLit = (w.toAig.evalLit ρ la && w.toAig.evalLit ρ lb) := by
  have hMax : w.nPi + w.nFlop + 1 + w.nAnd ≤ elabAigMaxVar := by
    unfold parseElabAigWire at hParse
    split at hParse; · cases hParse
    split at hParse; · cases hParse
    dsimp only at hParse
    split at hParse; · cases hParse
    next hOk =>
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Nat.not_lt] at hOk
      simp only [Option.some.injEq] at hParse
      subst w
      exact hOk.2
  have hGateAt : ∀ k (hk : k < w.nAnd),
      w.ands[k]'(by
        unfold parseElabAigWire at hParse
        split at hParse; · cases hParse
        split at hParse; · cases hParse
        dsimp only at hParse
        split at hParse; · cases hParse
        simp only [Option.some.injEq] at hParse; subst w; simpa using hk) =
      (rd32At bs (4 * (offAnds + 2 * k)), rd32At bs (4 * (offAnds + 2 * k + 1))) := by
    intro k hk
    unfold parseElabAigWire at hParse
    split at hParse; · cases hParse
    split at hParse; · cases hParse
    dsimp only at hParse
    split at hParse; · cases hParse
    simp only [Option.some.injEq] at hParse; subst w; simp
  unfold checkAndEqWords at hChk
  split at hChk
  · next hZero =>
    have hOut0 : outLit = 0 := u32_ext (beq_iff_eq.mp hChk)
    rw [hOut0, evalLit_zero_eq]
    simp only [Bool.or_eq_true, beq_iff_eq] at hZero
    rcases hZero with (hLa | hLb) | hComp
    · have : la = 0 := u32_ext hLa; rw [this, evalLit_zero_eq]; rfl
    · have : lb = 0 := u32_ext hLb; rw [this, evalLit_zero_eq]; simp
    · have : la = lb ^^^ 1 := by
        apply u32_ext; exact hComp
      rw [this, Aig.evalLit_xor_one]
      cases w.toAig.evalLit ρ lb <;> rfl
  · split at hChk
    · next hLa1 =>
      have hLa : la = 1 := u32_ext (beq_iff_eq.mp hLa1)
      have hOut : outLit = lb := u32_ext (beq_iff_eq.mp hChk)
      rw [hLa, hOut, evalLit_one_eq]; rfl
    · split at hChk
      · next hLb1 =>
        have hOut : outLit = la := u32_ext (beq_iff_eq.mp hChk)
        rw [hOut]
        simp only [Bool.or_eq_true, beq_iff_eq] at hLb1
        rcases hLb1 with hLb | hEq
        · have : lb = 1 := u32_ext hLb; rw [this, evalLit_one_eq]; simp
        · have : la = lb := u32_ext hEq; rw [← this]; cases w.toAig.evalLit ρ la <;> rfl
      · split at hChk
        · cases hChk
        · next hEven =>
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, Nat.not_lt,
            Decidable.not_not] at hEven
          dsimp only at hChk
          split at hChk
          · cases hChk
          · next hLt =>
            have hGIdxLt : (outLit.toNat - 2 * (w.nPi + w.nFlop + 1)) >>> 1 < w.nAnd := by
              simp only [Nat.not_le] at hLt; exact hLt
            let gIdx := (outLit.toNat - 2 * (w.nPi + w.nFlop + 1)) >>> 1
            have hMod2 : outLit.toNat % 2 = 0 := by
              rw [← Nat.and_one_is_mod]; exact hEven.2
            have hOutEqNat : outLit.toNat = 2 * (w.nPi + w.nFlop + 1 + gIdx) := by
              have hShr : gIdx = (outLit.toNat - 2 * (w.nPi + w.nFlop + 1)) / 2 :=
                Nat.shiftRight_eq_div_pow _ 1
              omega
            have hBound : 2 * (w.nPi + w.nFlop + 1 + gIdx) < 2 ^ 32 := by
              unfold elabAigMaxVar at hMax; omega
            have hOutU32 : outLit = UInt32.ofNat (2 * (w.nPi + w.nFlop + 1 + gIdx)) := by
              apply u32_ext
              rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hBound]; exact hOutEqNat
            have hNodesSz : gIdx < w.toAig.nodes.size := by
              unfold ElabAigWire.toAig
              unfold parseElabAigWire at hParse
              split at hParse; · cases hParse
              split at hParse; · cases hParse
              dsimp only at hParse
              split at hParse; · cases hParse
              simp only [Option.some.injEq] at hParse; subst w; simpa using hGIdxLt
            rw [hOutU32]
            change w.toAig.evalLit ρ (UInt32.ofNat (2 * (w.toAig.A + 1 + gIdx))) = _
            rw [evalLit_even_gate hWf ρ hNodesSz hBound]
            have hGA := hGateAt gIdx hGIdxLt
            simp only [ElabAigWire.toAig, hGA]
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, rdWord] at hChk
            rcases hChk with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · rw [u32_ext h0, u32_ext h1]
            · rw [u32_ext h0, u32_ext h1, Bool.and_comm]

/-- **Soundness of `checkElabAigWire` (`<= std3`):**
A passing linear-pass `ELAG` v1 check guarantees `parseElabAigWire bs = some w`, `w.toAig.Wf`,
and bit-level agreement of `env id := w.toAig.evalLit ρ (w.netToLit.getD id 0)` with every PI,
flop `Q`, primitive op, flop next-state literal, and PO literal. -/
theorem checkElabAigWire_sound {bs : List UInt8} (h : checkElabAigWire bs = true) :
    ∃ w : ElabAigWire,
      parseElabAigWire bs = some w ∧
      w.toAig.Wf ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        let env : NetId → Bool := fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)
        (∀ i : Fin w.nPi, env (w.piIds.getD i.val 0) = inp i) ∧
        (∀ j : Fin w.nFlop, env (w.flopQIds.getD j.val 0) = st j) ∧
        (∀ op ∈ w.ops.toList, env op.outId = op.eval env) ∧
        (∀ j : Fin w.nFlop,
          w.toAig.evalLit ρ (w.flopNextLits.getD j.val 0) = env (w.flopNextIds.getD j.val 0)) ∧
        (∀ k : Fin w.nPo,
          w.toAig.evalLit ρ (w.poLits.getD k.val 0) = env (w.poIds.getD k.val 0)) := by
  unfold checkElabAigWire at h
  split at h; · cases h
  next hLen32 =>
    split at h; · cases h
    next hMag =>
      dsimp only at h
      split at h; · cases h
      next hTot =>
        let w : ElabAigWire :=
          { numNets := rdWord bs 2, nPi := rdWord bs 3, nFlop := rdWord bs 4
          , nPo := rdWord bs 5, nAnd := rdWord bs 6, nOp := rdWord bs 7
          , ands := Array.ofFn (n := rdWord bs 6) fun k =>
              (rd32At bs (4 * (offAnds + 2 * k.val)), rd32At bs (4 * (offAnds + 2 * k.val + 1)))
          , netToLit := Array.ofFn (n := rdWord bs 2) fun id =>
              rd32At bs (4 * (offNet (rdWord bs 6) + id.val))
          , piIds := Array.ofFn (n := rdWord bs 3) fun i =>
              rdWord bs (offPi (rdWord bs 6) (rdWord bs 2) + i.val)
          , flopQIds := Array.ofFn (n := rdWord bs 4) fun j =>
              rdWord bs (offFlop (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) + 3 * j.val)
          , flopNextIds := Array.ofFn (n := rdWord bs 4) fun j =>
              rdWord bs (offFlop (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) + 3 * j.val + 1)
          , flopNextLits := Array.ofFn (n := rdWord bs 4) fun j =>
              rd32At bs (4 * (offFlop (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) + 3 * j.val + 2))
          , poIds := Array.ofFn (n := rdWord bs 5) fun k =>
              rdWord bs (offPo (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) +
                2 * k.val)
          , poLits := Array.ofFn (n := rdWord bs 5) fun k =>
              rd32At bs (4 * (offPo (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) +
                2 * k.val + 1))
          , ops := Array.ofFn (n := rdWord bs 7) fun k =>
              { outId := rdWord bs (offOp (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4)
                  (rdWord bs 5) + 4 * k.val)
              , tag   := rdWord bs (offOp (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4)
                  (rdWord bs 5) + 4 * k.val + 1)
              , aId   := rdWord bs (offOp (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4)
                  (rdWord bs 5) + 4 * k.val + 2)
              , bId   := rdWord bs (offOp (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4)
                  (rdWord bs 5) + 4 * k.val + 3) } }
        have hw : parseElabAigWire bs = some w := by
          unfold parseElabAigWire
          simp only [hLen32, hMag, hTot, ↓reduceIte]
          rfl
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨hAnds, _hNets⟩, hPis⟩, hFlops⟩, hPos⟩, hOps⟩ := h
        have hMax : rdWord bs 3 + rdWord bs 4 + 1 + rdWord bs 6 ≤ elabAigMaxVar := by
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Nat.not_lt] at hTot
          exact hTot.2
        -- 1. Prove `w.toAig.Wf`
        have hWf : w.toAig.Wf := by
          intro i hi
          simp only [w, ElabAigWire.toAig, Array.size_ofFn] at hi
          have hK := allRange_iff.mp hAnds i hi
          simp only [Bool.and_eq_true, rdWord] at hK
          simp only [w, ElabAigWire.toAig, Array.getElem_ofFn]
          have hShrLt : ∀ x : UInt32, x.toNat < 2 * (rdWord bs 3 + rdWord bs 4 + 1) + 2 * i →
              (x >>> 1).toNat < rdWord bs 3 + rdWord bs 4 + 1 + i := by
            intro x hx
            rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat % 32 = 1 by decide]
            rw [Nat.shiftRight_eq_div_pow]; omega
          exact ⟨hShrLt _ (of_decide_eq_true hK.1), hShrLt _ (of_decide_eq_true hK.2)⟩
        refine ⟨w, hw, hWf, fun inp st => ?_⟩
        intro ρ env
        have hWPi : w.nPi = rdWord bs 3 := rfl
        have hWFl : w.nFlop = rdWord bs 4 := rfl
        have hNetGet : ∀ id, id < w.numNets →
            w.netToLit.getD id 0 = rd32At bs (4 * (offNet w.nAnd + id)) := by
          intro id hid
          simp [w, Array.getD, hid]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · -- PIs
          intro i
          have hiLt : i.val < w.nPi := i.isLt
          have hP := allRange_iff.mp hPis i.val i.isLt
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
          have hPid : w.piIds.getD i.val 0 = rdWord bs (offPi w.nAnd w.numNets + i.val) := by
            simp [w, Array.getD, i.isLt]
          have hPidLt : w.piIds.getD i.val 0 < w.numNets := by rw [hPid]; exact hP.1
          have hLitEq : w.netToLit.getD (w.piIds.getD i.val 0) 0 =
              UInt32.ofNat (2 * (i.val + 1)) := by
            rw [hNetGet _ hPidLt, hPid]
            apply u32_ext
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by unfold elabAigMaxVar at hMax; omega)]
            exact hP.2
          dsimp only [env]
          rw [hLitEq, evalLit_even_atom w.toAig ρ (by omega)
            (by simp [w, ElabAigWire.toAig]; omega)
            (by unfold elabAigMaxVar at hMax; omega)]
          dsimp only [ρ, encodeEnvRaw]
          simp [i.isLt]
        · -- Flop Qs
          intro j
          have hjLt : j.val < w.nFlop := j.isLt
          have hF := allRange_iff.mp hFlops j.val j.isLt
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hF
          have hQid : w.flopQIds.getD j.val 0 =
              rdWord bs (offFlop w.nAnd w.numNets w.nPi + 3 * j.val) := by
            simp [w, Array.getD, j.isLt]
          have hQidLt : w.flopQIds.getD j.val 0 < w.numNets := by rw [hQid]; exact hF.1.1.1
          have hLitEq : w.netToLit.getD (w.flopQIds.getD j.val 0) 0 =
              UInt32.ofNat (2 * (w.nPi + j.val + 1)) := by
            rw [hNetGet _ hQidLt, hQid]
            apply u32_ext
            rw [UInt32.toNat_ofNat',
              Nat.mod_eq_of_lt (by unfold elabAigMaxVar at hMax; omega)]
            exact hF.1.1.2
          dsimp only [env]
          rw [hLitEq, evalLit_even_atom w.toAig ρ (by omega)
            (by simp [w, ElabAigWire.toAig]; omega)
            (by unfold elabAigMaxVar at hMax; omega)]
          dsimp only [ρ, encodeEnvRaw]
          have hNotPi : ¬ (w.nPi + j.val < w.nPi) := by omega
          simp [hNotPi, j.isLt]
        · -- Primitive ops
          intro op hOpMem
          obtain ⟨k, hk, hOpEq⟩ := List.mem_iff_getElem.mp hOpMem
          have hkN : k < rdWord bs 7 := by simpa [w] using hk
          have hO := allRange_iff.mp hOps k hkN
          have hOpVal : op =
              { outId := rdWord bs (offOp w.nAnd w.numNets w.nPi w.nFlop w.nPo + 4 * k)
              , tag   := rdWord bs (offOp w.nAnd w.numNets w.nPi w.nFlop w.nPo + 4 * k + 1)
              , aId   := rdWord bs (offOp w.nAnd w.numNets w.nPi w.nFlop w.nPo + 4 * k + 2)
              , bId   := rdWord bs (offOp w.nAnd w.numNets w.nPi w.nFlop w.nPo + 4 * k + 3) } := by
            rw [← hOpEq]; simp [w]
          dsimp only at hO
          split at hO; · cases hO
          next hOutLt =>
            have hOutLt' : op.outId < w.numNets := by
              rw [hOpVal]; simp only [Nat.not_le] at hOutLt; exact hOutLt
            have hOutLit : (w.netToLit.getD op.outId 0).toNat =
                rdWord bs (offNet w.nAnd + op.outId) := by
              rw [hNetGet _ hOutLt']; rfl
            split at hO
            · -- CONST
              next hT0 =>
              have hTag0 : op.tag = 0 := by rw [hOpVal]; exact beq_iff_eq.mp hT0
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hO
              have hA : op.aId ≤ 1 := by rw [hOpVal]; exact hO.1
              have hEqA : (w.netToLit.getD op.outId 0).toNat = op.aId := by
                rw [hOutLit, hOpVal]; exact hO.2
              dsimp only [env, ElabPrimOp.eval]; rw [hTag0]
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with ha0 | ha1
              · have h0 : w.netToLit.getD op.outId 0 = 0 := u32_ext (hEqA.trans ha0)
                rw [h0, ha0, evalLit_zero_eq]; rfl
              · have h1 : w.netToLit.getD op.outId 0 = 1 := u32_ext (hEqA.trans ha1)
                rw [h1, ha1, evalLit_one_eq]; rfl
            · split at hO
              · -- COPY/NOT
                next hT1 =>
                have hTag1 : op.tag = 1 := by rw [hOpVal]; exact beq_iff_eq.mp hT1
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hO
                have hALt : op.aId < w.numNets := by rw [hOpVal]; exact hO.1.1
                have hBLe : op.bId ≤ 1 := by rw [hOpVal]; exact hO.1.2
                have hALit : (w.netToLit.getD op.aId 0).toNat =
                    rdWord bs (offNet w.nAnd + op.aId) := by
                  rw [hNetGet _ hALt]; rfl
                have hEqXor : (w.netToLit.getD op.outId 0).toNat =
                    (w.netToLit.getD op.aId 0).toNat ^^^ op.bId := by
                  rw [hOutLit, hALit, hOpVal]; exact hO.2
                dsimp only [env, ElabPrimOp.eval]; rw [hTag1]
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hBLe with hb0 | hb1
                · have hU : w.netToLit.getD op.outId 0 = w.netToLit.getD op.aId 0 :=
                    u32_ext (by rw [hEqXor, hb0, Nat.xor_zero])
                  rw [hU, hb0]; simp
                · have hU : w.netToLit.getD op.outId 0 = w.netToLit.getD op.aId 0 ^^^ 1 := by
                    apply u32_ext; rw [hEqXor, hb1]; rfl
                  rw [hU, hb1, Aig.evalLit_xor_one]; simp
              · split at hO
                · -- AND
                  next hT2 =>
                  have hTag2 : op.tag = 2 := by rw [hOpVal]; exact beq_iff_eq.mp hT2
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
                  have hALt : op.aId < w.numNets := by rw [hOpVal]; exact hO.1.1
                  have hBLt : op.bId < w.numNets := by rw [hOpVal]; exact hO.1.2
                  have hALit : (w.netToLit.getD op.aId 0).toNat =
                      rdWord bs (offNet w.nAnd + op.aId) := by rw [hNetGet _ hALt]; rfl
                  have hBLit : (w.netToLit.getD op.bId 0).toNat =
                      rdWord bs (offNet w.nAnd + op.bId) := by rw [hNetGet _ hBLt]; rfl
                  have hAndChk : checkAndEqWords bs (2 * (w.nPi + w.nFlop + 1)) w.nAnd
                      (w.netToLit.getD op.outId 0).toNat (w.netToLit.getD op.aId 0).toNat
                      (w.netToLit.getD op.bId 0).toNat = true := by
                    rw [hOutLit, hALit, hBLit, hOpVal]; exact hO.2
                  dsimp only [env, ElabPrimOp.eval]; rw [hTag2]
                  exact checkAndEqWords_sound hw hWf ρ hAndChk
                · split at hO
                  · -- OR (via De Morgan)
                    next hT3 =>
                    have hTag3 : op.tag = 3 := by rw [hOpVal]; exact beq_iff_eq.mp hT3
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
                    have hALt : op.aId < w.numNets := by rw [hOpVal]; exact hO.1.1
                    have hBLt : op.bId < w.numNets := by rw [hOpVal]; exact hO.1.2
                    have hALit : (w.netToLit.getD op.aId 0).toNat =
                        rdWord bs (offNet w.nAnd + op.aId) := by rw [hNetGet _ hALt]; rfl
                    have hBLit : (w.netToLit.getD op.bId 0).toNat =
                        rdWord bs (offNet w.nAnd + op.bId) := by rw [hNetGet _ hBLt]; rfl
                    have hXorNat : ∀ x : UInt32, (x ^^^ 1).toNat = x.toNat ^^^ 1 := fun _ => rfl
                    have hOrChk : checkAndEqWords bs (2 * (w.nPi + w.nFlop + 1)) w.nAnd
                        (w.netToLit.getD op.outId 0 ^^^ 1).toNat
                        (w.netToLit.getD op.aId 0 ^^^ 1).toNat
                        (w.netToLit.getD op.bId 0 ^^^ 1).toNat = true := by
                      rw [hXorNat, hXorNat, hXorNat, hOutLit, hALit, hBLit, hOpVal]
                      exact hO.2
                    have hDeM := checkAndEqWords_sound hw hWf ρ hOrChk
                    rw [Aig.evalLit_xor_one, Aig.evalLit_xor_one, Aig.evalLit_xor_one] at hDeM
                    dsimp only [env, ElabPrimOp.eval]; rw [hTag3]
                    cases h1 : w.toAig.evalLit ρ (w.netToLit.getD op.outId 0) <;>
                      cases h2 : w.toAig.evalLit ρ (w.netToLit.getD op.aId 0) <;>
                      cases h3 : w.toAig.evalLit ρ (w.netToLit.getD op.bId 0) <;>
                      simp only [h1, h2, h3] at hDeM <;> first | rfl | cases hDeM
                  · cases hO
        · -- Flop next-state literals
          intro j
          have hF := allRange_iff.mp hFlops j.val j.isLt
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hF
          have hNid : w.flopNextIds.getD j.val 0 =
              rdWord bs (offFlop w.nAnd w.numNets w.nPi + 3 * j.val + 1) := by
            simp [w, Array.getD, j.isLt]
          have hNidLt : w.flopNextIds.getD j.val 0 < w.numNets := by rw [hNid]; exact hF.1.2
          have hNLit : w.flopNextLits.getD j.val 0 =
              rd32At bs (4 * (offFlop w.nAnd w.numNets w.nPi + 3 * j.val + 2)) := by
            simp [w, Array.getD, j.isLt]
          have hEq : w.flopNextLits.getD j.val 0 =
              w.netToLit.getD (w.flopNextIds.getD j.val 0) 0 := by
            rw [hNLit, hNetGet _ hNidLt, hNid]
            apply u32_ext
            exact hF.2.symm
          dsimp only [env]; rw [hEq]
        · -- PO literals
          intro k
          have hP := allRange_iff.mp hPos k.val k.isLt
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
          have hOid : w.poIds.getD k.val 0 =
              rdWord bs (offPo w.nAnd w.numNets w.nPi w.nFlop + 2 * k.val) := by
            simp [w, Array.getD, k.isLt]
          have hOidLt : w.poIds.getD k.val 0 < w.numNets := by rw [hOid]; exact hP.1
          have hOLit : w.poLits.getD k.val 0 =
              rd32At bs (4 * (offPo w.nAnd w.numNets w.nPi w.nFlop + 2 * k.val + 1)) := by
            simp [w, Array.getD, k.isLt]
          have hEq : w.poLits.getD k.val 0 = w.netToLit.getD (w.poIds.getD k.val 0) 0 := by
            rw [hOLit, hNetGet _ hOidLt, hOid]
            apply u32_ext
            exact hP.2.symm
          dsimp only [env]; rw [hEq]

/-- **End-to-End `ElabNetlist → Aig` Reactive-Round Soundness (`<= std3`):**
Composes `checkElabAigWire_sound` with `ReactiveSemantics.elabReactiveRound_exists` and
`elabReactiveRound_unique_allDriven`: whenever `checkElabAigWire bs = true` for a wire `w`
matching a well-formed, all-driven `ElabNetlist` `nl`, `w.toAig` agrees bit-for-bit with
`evalNetlistNext true nl inp st` and `evalNetlistOut nl inp st` for EVERY `(inp, st)`. -/
theorem checkElabAigWire_elabNetlist_sound {nl : ElabNetlist}
    (hwf : checkElabWf nl = true) (hAll : checkAllNetsDriven nl = true)
    {bs : List UInt8} {w : ElabAigWire}
    (hChk : checkElabAigWire bs = true)
    (hParse : parseElabAigWire bs = some w)
    (hMatch : ElabWireMatchesNetlist nl w) :
    w.toAig.Wf ∧
    ∀ (inp : Bits nl.piIds.size) (st : Bits nl.flops.size),
      (∀ j : Fin nl.flops.size,
        w.toAig.evalLit (encodeEnv nl inp st) (w.flopNextLits.getD j.val 0) =
          evalNetlistNext true nl inp st j) ∧
      (∀ k : Fin nl.poSigs.size,
        w.toAig.evalLit (encodeEnv nl inp st) (w.poLits.getD k.val 0) =
          evalNetlistOut nl inp st k) := by
  obtain ⟨w', hP', hAigWf, hSem⟩ := checkElabAigWire_sound hChk
  rw [hParse, Option.some.injEq] at hP'
  subst hP'
  refine ⟨hAigWf, fun inp st => ?_⟩
  have hPiEq := hMatch.nPi_eq
  have hFlEq := hMatch.nFlop_eq
  have hPoEq := hMatch.nPo_eq
  let inpW : Bits w.nPi := Bits.cast hPiEq.symm inp
  let stW : Bits w.nFlop := Bits.cast hFlEq.symm st
  have hRho : encodeEnvRaw w.nPi w.nFlop inpW stW = encodeEnv nl inp st := by
    funext n
    unfold encodeEnvRaw encodeEnv
    by_cases h0 : n == 0
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : n - 1 < w.nPi
      · have h1' : n - 1 < nl.piIds.size := by omega
        simp [h1, h1', inpW]
      · have h1' : ¬ (n - 1 < nl.piIds.size) := by omega
        simp only [h1, h1', ↓reduceDIte]
        by_cases h2 : n - 1 - w.nPi < w.nFlop
        · have h2' : n - 1 - nl.piIds.size < nl.flops.size := by omega
          simp only [h2, h2', ↓reduceDIte, stW, Bits.cast]
          congr 1; apply Fin.ext; simp [hPiEq]
        · have h2' : ¬ (n - 1 - nl.piIds.size < nl.flops.size) := by omega
          simp [h2, h2']
  obtain ⟨hPiS, hFlopQS, hOpsS, hFlopNS, hPoS⟩ := hSem inpW stW
  dsimp only at hPiS hFlopQS hOpsS hFlopNS hPoS
  rw [hRho] at hPiS hFlopQS hOpsS hFlopNS hPoS
  let env : NetId → Bool := fun id => w.toAig.evalLit (encodeEnv nl inp st) (w.netToLit.getD id 0)
  let st' : Bits nl.flops.size :=
    fun j => w.toAig.evalLit (encodeEnv nl inp st) (w.flopNextLits.getD j.val 0)
  let out : Bits nl.poSigs.size :=
    fun k => w.toAig.evalLit (encodeEnv nl inp st) (w.poLits.getD k.val 0)
  have hRnd : ElabReactiveRound nl true inp st env st' out :=
    { pi_eq := fun i => by
        have h := hPiS ⟨i.val, by omega⟩
        rw [hMatch.pi_eq i] at h
        simpa [env, inpW, Bits.cast] using h
    , state_eq := fun j => by
        have h := hFlopQS ⟨j.val, by omega⟩
        rw [hMatch.flopQ_eq j] at h
        simpa [env, stW, Bits.cast] using h
    , comb_eq := hMatch.drivers_of_ops env hOpsS
    , out_eq := fun k => by
        have h := hPoS ⟨k.val, by omega⟩
        exact h.trans (hMatch.pos_of_ops env hOpsS k)
    , next_eq := fun j => by
        have h := hFlopNS ⟨j.val, by omega⟩
        have hQ : env nl.flops[j].qId = st j := by
          have hq := hFlopQS ⟨j.val, by omega⟩
          rw [hMatch.flopQ_eq j] at hq
          simpa [env, stW, Bits.cast] using hq
        dsimp only [st']
        exact h.trans (by
          change env (w.flopNextIds.getD j.val 0) = _
          rw [hMatch.flops_of_ops env hOpsS j, hQ]) }
  have hEx := elabReactiveRound_exists hwf true inp st
  obtain ⟨_, hStEq, hOutEq⟩ := elabReactiveRound_unique_allDriven hwf hAll hRnd hEx
  exact ⟨fun j => congrFun hStEq j, fun k => congrFun hOutEq k⟩

end

end LeanQbe.T.Examples.Cec.ElabAigNative
