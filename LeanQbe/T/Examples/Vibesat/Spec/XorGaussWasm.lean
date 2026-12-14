/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Ref.XorF2
public import LeanQbe.T.Examples.Vibesat.Spec.Lib.Wasm
public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Cohesive Specification Module for `XorGaussWasm` (`Vibesat.Spec.XorGaussWasm`)

Pure `VXG1` byte-buffer decoders, SWAR popcount/parity-mask mirrors, witness layout and soundness
invariants (`Vxg1Layout`, `BaseRecsChecked`, `GotMaskSound`, `DerivStepSound`, `XorRowPoolInv`,
`VerifiedVxg1Ok`, `CommitStepTableOk`), FrameCalc-native host bundle `XgHdrInv`, all `18`
per-function `XorGaussWasm` contracts, and the canonical `specs` table (`0` `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 1. Pure Byte-Buffer Decoders & SWAR / Expected-Mask Mirrors -/

/-- Read byte `off` from `wmem`, defaulting to `0`. -/
@[expose] def rdU8 (wmem : List UInt8) (off : Nat) : UInt8 :=
  wmem[off]?.getD 0

/-- Read little-endian `u16` at `off` from `wmem`, zero-extended to `BitVec 32`. -/
@[expose] def rdU16At (wmem : List UInt8) (off : Nat) : BitVec 32 :=
  let b0 := (rdU8 wmem off).toNat
  let b1 := (rdU8 wmem (off + 1)).toNat
  BitVec.ofNat 32 (b0 + 256 * b1)

/-- Read little-endian `u32` at `off` from `wmem` as `BitVec 32`. -/
@[expose] def rdU32At (wmem : List UInt8) (off : Nat) : BitVec 32 :=
  let b0 := (rdU8 wmem off).toNat
  let b1 := (rdU8 wmem (off + 1)).toNat
  let b2 := (rdU8 wmem (off + 2)).toNat
  let b3 := (rdU8 wmem (off + 3)).toNat
  BitVec.ofNat 32 (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)

/-- Exact C0 SWAR Hamming-weight helper matching `vg_popcnt32`. -/
@[expose] def swarPopcnt32 (x : BitVec 32) : BitVec 32 :=
  let x1 := x - ((x >>> 1) &&& 0x55555555#32)
  let x2 := (x1 &&& 0x33333333#32) + ((x1 >>> 2) &&& 0x33333333#32)
  let x3 := (x2 + (x2 >>> 4)) &&& 0x0F0F0F0F#32
  (x3 * 0x01010101#32) >>> 24

/-- Exact parity-mask lookup table matching `vg_expected_mask(k, rhs)`. -/
@[expose] def vgExpectedMask (k rhs : BitVec 32) : BitVec 32 :=
  if k = 2#32 then if rhs ≠ 0#32 then 9#32 else 6#32
  else if k = 3#32 then if rhs ≠ 0#32 then 105#32 else 150#32
  else if k = 4#32 then if rhs ≠ 0#32 then 38505#32 else 27030#32
  else if k = 5#32 then if rhs ≠ 0#32 then 1771476585#32 else 2523490710#32
  else 0#32

/-! ## 2. FrameCalc-Native Level-0 Host Witness Bundle (`XgHdrInv`) -/

/-- Level-0 sparse solver invariant over `(hp, h, ext, vs)` with `SearchPrepMem` footprint. -/
structure XgHdrInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  geom : M6Geom hp ext
  bounds : SearchHdrBounds h
  lens : ArrLensOk h preprocessArrs vs
  inv : SearchSparseInvW F0 F_cur h vs
  level0 : h.cur_level = 0#64

/-! ## 3. Pure `VXG1` Header, Base Row, Evidence, & Derivation Step Predicates -/

/-- Decoded `VXG1` magic header word (`"VXG1"`). -/
@[expose] def vxgMagic : BitVec 32 := 0x31475856#32

@[expose] def vxgNBase (wmem : List UInt8) (outOff : Nat) : Nat :=
  (rdU32At wmem (outOff + 8)).toNat

@[expose] def vxgNCev (wmem : List UInt8) (outOff : Nat) : Nat :=
  (rdU32At wmem (outOff + 12)).toNat

@[expose] def vxgNBev (wmem : List UInt8) (outOff : Nat) : Nat :=
  (rdU32At wmem (outOff + 16)).toNat

@[expose] def vxgNSteps (wmem : List UInt8) (outOff : Nat) : Nat :=
  (rdU32At wmem (outOff + 20)).toNat

@[expose] def vxgOutLen (wmem : List UInt8) (outOff : Nat) : Nat :=
  (rdU32At wmem (outOff + 24)).toNat

@[expose] def vxgBaseOff (outOff : Nat) : Nat := outOff + 32

@[expose] def vxgCevOff (outOff nBase : Nat) : Nat := outOff + 32 + 32 * nBase

@[expose] def vxgBevOff (outOff nBase nCev : Nat) : Nat :=
  outOff + 32 + 32 * nBase + 12 * nCev

@[expose] def vxgStepsOff (outOff nBase nCev nBev : Nat) : Nat :=
  outOff + 32 + 32 * nBase + 12 * nCev + 16 * nBev

@[expose] def vxgScBase (outOff outLen : Nat) : Nat :=
  ((outOff + outLen + 15) / 16) * 16

@[expose] def vxgRowOkOff (outOff outLen nBase : Nat) : Nat :=
  vxgScBase outOff outLen + 4 * nBase

@[expose] def vxgRowOkSz (nBase nSteps : Nat) : Nat :=
  ((nBase + nSteps + 3) / 4) * 4

@[expose] def vxgStepOffOff (outOff outLen nBase nSteps : Nat) : Nat :=
  vxgRowOkOff outOff outLen nBase + vxgRowOkSz nBase nSteps

@[expose] def vxgTqOff (outOff outLen nBase nSteps : Nat) : Nat :=
  vxgStepOffOff outOff outLen nBase nSteps + 4 * nSteps

/-- Well-formed non-empty `VXG1` witness layout matching `vibesat_verify_vxg1` checks. -/
structure Vxg1Layout (wmem : List UInt8) (memBytes memCap outOff outLen : Nat) : Prop where
  wmem_len : wmem.length = memCap
  bytes_le_cap : memBytes ≤ memCap
  bytes_lt32 : memBytes < 2 ^ 32
  outLen_ge32 : 32 ≤ outLen
  out_in_bytes : outOff + outLen ≤ memBytes
  magic_eq : rdU32At wmem outOff = vxgMagic
  ver_eq : rdU16At wmem (outOff + 4) = 1#32
  totB_eq : vxgOutLen wmem outOff = outLen
  hdr_le_out :
    vxgStepsOff outOff (vxgNBase wmem outOff) (vxgNCev wmem outOff) (vxgNBev wmem outOff) ≤
      outOff + outLen
  sc_in_bytes :
    vxgTqOff outOff outLen (vxgNBase wmem outOff) (vxgNSteps wmem outOff) + 64 ≤ memBytes

/-- Decode variable list `vs[0 ..< k)` of base row `b` at `baseOff + 32 * b`. -/
@[expose] def baseRecVars (wmem : List UInt8) (baseOff b : Nat) : List Nat :=
  let recOff := baseOff + 32 * b
  let k := (rdU8 wmem (recOff + 1)).toNat
  (List.range k).map fun t => (rdU32At wmem (recOff + 12 + 4 * t)).toNat

@[expose] def baseRecKind (wmem : List UInt8) (baseOff b : Nat) : Nat :=
  (rdU8 wmem (baseOff + 32 * b)).toNat

@[expose] def baseRecK (wmem : List UInt8) (baseOff b : Nat) : Nat :=
  (rdU8 wmem (baseOff + 32 * b + 1)).toNat

@[expose] def baseRecRhs (wmem : List UInt8) (baseOff b : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (rdU8 wmem (baseOff + 32 * b + 2)).toNat

/-- Well-formedness of a single `BaseXorRec` against solver `(curVars, vals)`. -/
@[expose] def BaseRecWf (wmem : List UInt8) (baseOff curVars : Nat)
    (vals : List (BitVec 8)) (b : Nat) : Prop :=
  let recOff := baseOff + 32 * b
  let kind := baseRecKind wmem baseOff b
  let k := baseRecK wmem baseOff b
  let rhs := baseRecRhs wmem baseOff b
  let vs := baseRecVars wmem baseOff b
  rhs.toNat ≤ 1 ∧
  (if kind = 1 then
    k = 1 ∧
    let v0 := (rdU32At wmem (recOff + 12)).toNat
    v0 < curVars ∧ (vals[2 * v0 + (rhs.toNat ^^^ 1)]?.getD 0#8).slt 0#8 = false ∧
      vals[2 * v0 + (rhs.toNat ^^^ 1)]?.getD 0#8 ≠ 0#8
   else
    (kind = 2 ∧ k = 2 ∨ kind = 3 ∧ 2 ≤ k ∧ k ≤ 5) ∧
    List.Pairwise (· < ·) vs ∧
    ∀ v ∈ vs, v < curVars ∧ vals[2 * v]?.getD 0#8 = 0#8)

/-- Structural invariant after `vg_check_base_recs` returns `true`: every base record `b < nBase`
is well-formed, `kind = 1` sets `row_ok[b] = 1`, `kind ∈ {2, 3}` sets `row_ok[b] = 0`, and
`row_ok[b] = 1` implies `XorVarsSound` against `cnfOfClauses F_cur`. -/
@[expose] def BaseRecsChecked (wmem : List UInt8) (baseOff rowOkOff nBase : Nat)
    (F_cur : List (List Nat)) (curVars : Nat) (vals : List (BitVec 8)) : Prop :=
  ∀ b < nBase,
    BaseRecWf wmem baseOff curVars vals b ∧
    ((baseRecKind wmem baseOff b = 1 →
        (rdU8 wmem (rowOkOff + b)).toNat = 1 ∧
        XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem baseOff b)
          (baseRecRhs wmem baseOff b == 1#8)) ∧
     (baseRecKind wmem baseOff b ≠ 1 → (rdU8 wmem (rowOkOff + b)).toNat = 0))

/-- Soundness invariant on `got_mask[0 ..< nBase)`: every bit `midx` set in `got_mask[b]` for
`kind ∈ {2, 3}` certifies `(popcnt midx &&& 1) = rhs ^^^ 1` and
`(cnfOfClauses F_cur).EntailsClause (cnfClause (xorMaskClause vs midx))`. -/
@[expose] def GotMaskSound (wmem : List UInt8) (baseOff gotMaskOff nBase : Nat)
    (F_cur : List (List Nat)) : Prop :=
  ∀ b < nBase,
    let kind := baseRecKind wmem baseOff b
    let k := baseRecK wmem baseOff b
    let rhs := baseRecRhs wmem baseOff b
    let vs := baseRecVars wmem baseOff b
    let gm := rdU32At wmem (gotMaskOff + 4 * b)
    (kind = 2 ∨ kind = 3) →
    ∀ midx < 2 ^ k,
      gm.getLsbD midx = true →
      (swarPopcnt32 (BitVec.ofNat 32 midx) &&& 1#32).toNat = rhs.toNat ^^^ 1 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (xorMaskClause vs midx))

/-- Verified derivation step metadata at byte offset `sc` (`step_off[s]`). -/
@[expose] def derivStepOutVars (wmem : List UInt8) (sc : Nat) : List Nat :=
  let nSrcs := (rdU16At wmem (sc + 4)).toNat
  let outK := (rdU8 wmem (sc + 6)).toNat
  let outOff := sc + 12 + 4 * nSrcs
  (List.range outK).map fun t => (rdU32At wmem (outOff + 4 * t)).toNat

@[expose] def derivStepOutK (wmem : List UInt8) (sc : Nat) : Nat :=
  (rdU8 wmem (sc + 6)).toNat

@[expose] def derivStepRhs (wmem : List UInt8) (sc : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat

@[expose] def derivStepEmit (wmem : List UInt8) (sc : Nat) : UInt8 :=
  rdU8 wmem (sc + 8)

/-- Well-formedness and semantic F2 soundness of verified derivation step `s` at `sc`. -/
@[expose] def DerivStepSound (wmem : List UInt8) (outEnd curVars nBase s sc : Nat)
    (F_cur : List (List Nat)) : Prop :=
  let nSrcs := (rdU16At wmem (sc + 4)).toNat
  let outK := derivStepOutK wmem sc
  let rhs := derivStepRhs wmem sc
  let ovs := derivStepOutVars wmem sc
  (rdU32At wmem sc).toNat = nBase + s ∧
  1 ≤ nSrcs ∧ outK ≤ 8 ∧ rhs.toNat ≤ 1 ∧
  sc + 12 + 4 * (nSrcs + outK) ≤ outEnd ∧
  List.Pairwise (· < ·) ovs ∧
  (∀ v ∈ ovs, v < curVars) ∧
  XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8)

/-- Combined verified base + derivation row pool (`XorRowPoolInv`): every row `r < nBase + lim`
marked `row_ok[r] = 1` represents an F2-sound XOR equation `XorVarsSound (cnfOfClauses F_cur)`. -/
@[expose] def XorRowPoolInv (wmem : List UInt8) (baseOff rowOkOff stepOffOff outEnd curVars
    nBase lim : Nat) (F_cur : List (List Nat)) : Prop :=
  (∀ b < nBase,
    (rdU8 wmem (rowOkOff + b)).toNat = 1 →
    let k := baseRecK wmem baseOff b
    let vs := baseRecVars wmem baseOff b
    let rhs := baseRecRhs wmem baseOff b
    1 ≤ k ∧ k ≤ 5 ∧ (baseRecRhs wmem baseOff b).toNat ≤ 1 ∧
    (∀ v ∈ vs, v < curVars) ∧
    XorVarsSound (cnfOfClauses F_cur) vs (rhs == 1#8)) ∧
  (∀ s < lim,
    let sc := (rdU32At wmem (stepOffOff + 4 * s)).toNat
    (rdU8 wmem (rowOkOff + nBase + s)).toNat = 1 ∧
    DerivStepSound wmem outEnd curVars nBase s sc F_cur)

/-- Complete Phase-3 postcondition certifying `nSteps` derivation rows at `stepOffOff`. -/
@[expose] def VerifiedVxg1Ok (wmem : List UInt8) (memBase memBytes memCap outOff outLen
    stepOffAddr : BitVec 64) (nSteps : BitVec 32) (res : BitVec 32)
    (F_cur : List (List Nat)) (curVars : Nat) : Prop :=
  Vxg1Layout wmem memBytes.toNat memCap.toNat outOff.toNat outLen.toNat ∧
    let nb := vxgNBase wmem outOff.toNat
    let ns := vxgNSteps wmem outOff.toNat
    let roOff := vxgRowOkOff outOff.toNat outLen.toNat nb
    let soOff := vxgStepOffOff outOff.toNat outLen.toNat nb ns
    nSteps.toNat = ns ∧
    (res = 1#32 ∨ res = 2#32) ∧
    (ns = 0 → res = 1#32) ∧
    (0 < ns → stepOffAddr = memBase + BitVec.ofNat 64 soOff) ∧
    (0 < ns →
      XorRowPoolInv wmem (vxgBaseOff outOff.toNat) roOff soOff
        (outOff.toNat + outLen.toNat) curVars nb ns F_cur) ∧
    (res = 2#32 → ∃ s < ns,
      let sc := (rdU32At wmem (soOff + 4 * s)).toNat
      derivStepOutK wmem sc = 0 ∧ derivStepRhs wmem sc = 1#8 ∧
      (cnfOfClauses F_cur).Unsat)

/-- Clean step-offset list invariant used by `vibesat_commit_vxg1` (decoupled from scratch). -/
@[expose] def CommitStepTableOk (wmem : List UInt8) (memCap : Nat) (stepOffOff nSteps : Nat)
    (F_cur : List (List Nat)) (curVars : Nat) : Prop :=
  wmem.length = memCap ∧
  stepOffOff + 4 * nSteps ≤ memCap ∧
  ∀ s < nSteps,
    let sc := (rdU32At wmem (stepOffOff + 4 * s)).toNat
    let nSrcs := (rdU16At wmem (sc + 4)).toNat
    let outK := derivStepOutK wmem sc
    let rhs := derivStepRhs wmem sc
    let ovs := derivStepOutVars wmem sc
    outK ≤ 8 ∧ rhs.toNat ≤ 1 ∧
    sc + 12 + 4 * (nSrcs + outK) ≤ memCap ∧
    List.Pairwise (· < ·) ovs ∧
    (∀ v ∈ ovs, v < curVars) ∧
    XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8)

/-! ## 4. Per-Function Contracts (`18` `XorGaussWasm` Functions) -/

/-- Read little-endian `u32` at `memBase + off` inside Wasm linear memory `wmem`. -/
@[expose] def vgRd32Spec : Spec [i64, i64] [i32] :=
  fun (memBase, off, ()) m Q _ =>
    ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
      off.toNat + 4 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
      (wasmMemBytes memBase wmem ⋆ R) m ∧
      Q (rdU32At wmem off.toNat, ()) m

/-- Write little-endian `u32` at `memBase + off` inside Wasm linear memory `wmem`. -/
@[expose] def vgWr32Spec : Spec [i64, i64, i32] [] :=
  fun (memBase, off, v, ()) m Q _ =>
    ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
      off.toNat + 4 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
      (wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ wmem' m', wmem'.length = wmem.length →
        rdU32At wmem' off.toNat = v →
        (∀ i < wmem.length, (i < off.toNat ∨ off.toNat + 4 ≤ i) → wmem'[i]? = wmem[i]?) →
        (wasmMemBytes memBase wmem' ⋆ R) m' → Q () m'

/-- Read zero-extended little-endian `u16` at `memBase + off` inside Wasm linear memory. -/
@[expose] def vgRd16Spec : Spec [i64, i64] [i32] :=
  fun (memBase, off, ()) m Q _ =>
    ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
      off.toNat + 2 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
      (wasmMemBytes memBase wmem ⋆ R) m ∧
      Q (rdU16At wmem off.toNat, ()) m

/-- Write little-endian `u16` (`v &&& 0xFFFF`) at `memBase + off` inside Wasm linear memory. -/
@[expose] def vgWr16Spec : Spec [i64, i64, i32] [] :=
  fun (memBase, off, v, ()) m Q _ =>
    ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
      off.toNat + 2 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
      (wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ wmem' m', wmem'.length = wmem.length →
        rdU16At wmem' off.toNat = (v &&& 0xFFFF#32) →
        (∀ i < wmem.length, (i < off.toNat ∨ off.toNat + 2 ≤ i) → wmem'[i]? = wmem[i]?) →
        (wasmMemBytes memBase wmem' ⋆ R) m' → Q () m'

/-- Read zero-extended `u8` at `memBase + off` inside Wasm linear memory `wmem`. -/
@[expose] def vgRd8Spec : Spec [i64, i64] [i32] :=
  fun (memBase, off, ()) m Q _ =>
    ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
      off.toNat + 1 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
      (wasmMemBytes memBase wmem ⋆ R) m ∧
      Q (BitVec.ofNat 32 (rdU8 wmem off.toNat).toNat, ()) m

/-- Write `u8` at `memBase + off` inside Wasm linear memory `wmem`. -/
@[expose] def vgWr8Spec : Spec [i64, i64, i32] [] :=
  fun (memBase, off, v, ()) m Q _ =>
    ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
      off.toNat + 1 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
      (wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ wmem' m', wmem'.length = wmem.length →
        rdU8 wmem' off.toNat = UInt8.ofBitVec (v.truncate 8) →
        (∀ i < wmem.length, i ≠ off.toNat → wmem'[i]? = wmem[i]?) →
        (wasmMemBytes memBase wmem' ⋆ R) m' → Q () m'

/-- Pure SWAR 32-bit Hamming weight (`swarPopcnt32`). -/
@[expose] def vgPopcnt32Spec : Spec [i32] [i32] :=
  fun (x, ()) m Q _ => Q (swarPopcnt32 x, ()) m

/-- Pure `k ∈ 2..5` XOR truth-table parity mask lookup (`vgExpectedMask`). -/
@[expose] def vgExpectedMaskSpec : Spec [i32, i32] [i32] :=
  fun (k, rhs, ()) m Q _ => Q (vgExpectedMask k rhs, ()) m

/-- Sparse reset of `mrk[tq[0 ..< cnt)]` to `0#8`, preserving all untouched entries. -/
@[expose] def vgClearMarksSpec : Spec [i64, i64, i64] [] :=
  fun (mrkPtr, tqPtr, cnt, ()) m Q _ =>
    ∃ (mrk : List (BitVec 8)) (tq : List (BitVec 32)) (R : Mem 64 → Prop),
      cnt.toNat ≤ tq.length ∧ tq.length < 2 ^ 62 ∧ mrk.length < 2 ^ 62 ∧
      (∀ j < cnt.toNat, (tq[j]?.getD 0#32).toNat < mrk.length) ∧
      (array (t := i8) mrkPtr mrk ⋆ array (t := i32) tqPtr tq ⋆ R) m ∧
      ∀ mrk' m', mrk'.length = mrk.length →
        (∀ j < cnt.toNat, mrk'[(tq[j]?.getD 0#32).toNat]? = some 0#8) →
        (∀ v < mrk.length, (∀ j < cnt.toNat, (tq[j]?.getD 0#32).toNat ≠ v) →
          mrk'[v]? = mrk[v]?) →
        (array (t := i8) mrkPtr mrk' ⋆ array (t := i32) tqPtr tq ⋆ R) m' → Q () m'

/-- Phase-1 `VIN1` serializer contract (`vibesat_export_vin1(h, mem_base, mem_bytes)`):
preserves host `SearchPrepMem` read-only and outputs `(ok, outOff, outMax)` within `memBytes`. -/
@[expose] def vibesatExportVin1Spec : Spec [i64, i64, i64] [.bool, i32, i32] :=
  fun (hp, memBase, memBytes, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (memCap : BitVec 64) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧
      524288 ≤ memBytes.toNat ∧ memBytes.toNat ≤ memCap.toNat ∧ memBytes.toNat < 2 ^ 32 ∧
      (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m ∧
      ∀ (ok : Bool) (outOff outMax : BitVec 32) m',
        (ok = true → 16384 ≤ outOff.toNat ∧ 64 ≤ outMax.toNat ∧
          outOff.toNat + outMax.toNat ≤ memBytes.toNat) →
        (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m' →
        Q (ok, outOff, outMax, ()) m'

/-- Validates base XOR rows `0 ..< nBase` against solver `(h.cur_vars, vs.values)` and populates
`row_ok[0 ..< nBase)` inside Wasm linear memory `wmem`. -/
@[expose] def vgCheckBaseRecsSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (hp, memBase, baseOff, nBase, rowOkAddr, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (wmem : List UInt8) (memCap rowOkOff : Nat) (R : Mem 64 → Prop),
      XgHdrInv F0 F_cur hp h ext vs ∧
      wmem.length = memCap ∧ memCap < 2 ^ 32 ∧
      rowOkAddr = memBase + BitVec.ofNat 64 rowOkOff ∧
      baseOff.toNat + 32 * nBase.toNat ≤ rowOkOff ∧
      rowOkOff + nBase.toNat ≤ memCap ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (ok : Bool) wmem' m', wmem'.length = wmem.length →
        (∀ i < rowOkOff, wmem'[i]? = wmem[i]?) →
        (∀ i, rowOkOff + nBase.toNat ≤ i → i < memCap → wmem'[i]? = wmem[i]?) →
        (ok = true →
          BaseRecsChecked wmem' baseOff.toNat rowOkOff
            nBase.toNat F_cur h.cur_vars.toNat vs.values) →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (ok, ()) m'

/-- Validates arena-clause parity-mask evidence records (`0 ..< nCev`) and updates
`got_mask[0 ..< nBase)` while preserving `GotMaskSound`. -/
@[expose] def vgCheckClauseEvsSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (hp, memBase, outOff, gotMaskAddr, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (wmem : List UInt8) (memCap gmOff : Nat) (R : Mem 64 → Prop),
      XgHdrInv F0 F_cur hp h ext vs ∧
      wmem.length = memCap ∧ memCap < 2 ^ 32 ∧
      let nBase := vxgNBase wmem outOff.toNat
      let nCev := vxgNCev wmem outOff.toNat
      gotMaskAddr = memBase + BitVec.ofNat 64 gmOff ∧
      vxgCevOff outOff.toNat nBase + 12 * nCev ≤ gmOff ∧
      gmOff + 4 * nBase ≤ memCap ∧
      (∀ b < nBase, BaseRecWf wmem (vxgBaseOff outOff.toNat) h.cur_vars.toNat vs.values b) ∧
      GotMaskSound wmem (vxgBaseOff outOff.toNat) gmOff nBase F_cur ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (ok : Bool) wmem' m', wmem'.length = wmem.length →
        (∀ i < gmOff, wmem'[i]? = wmem[i]?) →
        (∀ i, gmOff + 4 * nBase ≤ i → i < memCap → wmem'[i]? = wmem[i]?) →
        (ok = true → GotMaskSound wmem' (vxgBaseOff outOff.toNat) gmOff nBase F_cur) →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (ok, ()) m'

/-- Validates binary-watch parity-mask evidence records (`0 ..< nBev`) and updates
`got_mask[0 ..< nBase)` while preserving `GotMaskSound`. -/
@[expose] def vgCheckBinEvsSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (hp, memBase, outOff, gotMaskAddr, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (wmem : List UInt8) (memCap gmOff : Nat) (R : Mem 64 → Prop),
      XgHdrInv F0 F_cur hp h ext vs ∧
      wmem.length = memCap ∧ memCap < 2 ^ 32 ∧
      let nBase := vxgNBase wmem outOff.toNat
      let nCev := vxgNCev wmem outOff.toNat
      let nBev := vxgNBev wmem outOff.toNat
      gotMaskAddr = memBase + BitVec.ofNat 64 gmOff ∧
      vxgBevOff outOff.toNat nBase nCev + 16 * nBev ≤ gmOff ∧
      gmOff + 4 * nBase ≤ memCap ∧
      (∀ b < nBase, BaseRecWf wmem (vxgBaseOff outOff.toNat) h.cur_vars.toNat vs.values b) ∧
      GotMaskSound wmem (vxgBaseOff outOff.toNat) gmOff nBase F_cur ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (ok : Bool) wmem' m', wmem'.length = wmem.length →
        (∀ i < gmOff, wmem'[i]? = wmem[i]?) →
        (∀ i, gmOff + 4 * nBase ≤ i → i < memCap → wmem'[i]? = wmem[i]?) →
        (ok = true → GotMaskSound wmem' (vxgBaseOff outOff.toNat) gmOff nBase F_cur) →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (ok, ()) m'

/-- Verifies all `nSteps` GF(2) derivation steps via sparse `h->mark` parity toggling
(restoring `h->mark = 0` on both accept and reject) and establishes `XorRowPoolInv`. -/
@[expose] def vgCheckDerivStepsSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (hp, memBase, memBytes, outOff, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (wmem : List UInt8) (R : Mem 64 → Prop),
      let outLen := vxgOutLen wmem outOff.toNat
      let nb := vxgNBase wmem outOff.toNat
      let ns := vxgNSteps wmem outOff.toNat
      let roOff := vxgRowOkOff outOff.toNat outLen nb
      let soOff := vxgStepOffOff outOff.toNat outLen nb ns
      XgHdrInv F0 F_cur hp h ext vs ∧
      wmem.length < 2 ^ 32 ∧ Vxg1Layout wmem memBytes.toNat wmem.length outOff.toNat outLen ∧
      (∀ b < nb,
        (rdU8 wmem (roOff + b)).toNat = 1 →
        1 ≤ baseRecK wmem (vxgBaseOff outOff.toNat) b ∧
        baseRecK wmem (vxgBaseOff outOff.toNat) b ≤ 5 ∧
        (baseRecRhs wmem (vxgBaseOff outOff.toNat) b).toNat ≤ 1 ∧
        (∀ v ∈ baseRecVars wmem (vxgBaseOff outOff.toNat) b, v < h.cur_vars.toNat) ∧
        XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem (vxgBaseOff outOff.toNat) b)
          (baseRecRhs wmem (vxgBaseOff outOff.toNat) b == 1#8)) ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (res : BitVec 32) wmem' m', wmem'.length = wmem.length →
        (∀ i < roOff + nb, wmem'[i]? = wmem[i]?) →
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (res ≠ 0#32 →
          XorRowPoolInv wmem' (vxgBaseOff outOff.toNat) roOff soOff
            (outOff.toNat + outLen) h.cur_vars.toNat nb ns F_cur ∧
          (res = 2#32 → ∃ st < ns,
            let sc := (rdU32At wmem' (soOff + 4 * st)).toNat
            derivStepOutK wmem' sc = 0 ∧ derivStepRhs wmem' sc = 1#8 ∧
            (cnfOfClauses F_cur).Unsat)) →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (res, ()) m'

/-- Phase-3 read-only `VXG1` witness checker contract (`vibesat_verify_vxg1`):
returns `res = 0#32` (reject, `region` preserved), `1#32` (accept derivations), or `2#32`
(accept UNSAT derivation, certifying `(cnfOfClauses F_cur).Unsat`), with `CommitStepTableOk`. -/
@[expose] def vibesatVerifyVxg1Spec : Spec [i64, i64, i64, i64, i32] [i32, i64, i32] :=
  fun (hp, memBase, memBytes, outOff, _outLen, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (memCap : BitVec 64) (R : Mem 64 → Prop),
      XgHdrInv F0 F_cur hp h ext vs ∧
      memBytes.toNat ≤ memCap.toNat ∧ memBytes.toNat < 2 ^ 32 ∧ outOff.toNat < 2 ^ 32 ∧
      (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m ∧
      ∀ (res : BitVec 32) (stepOffAddr : BitVec 64) (nSteps : BitVec 32) m',
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (res = 0#32 → (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m') →
        (res ≠ 0#32 →
          ∃ wmem : List UInt8,
            wmem.length = memCap.toNat ∧
            (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m' ∧
            (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
            (nSteps.toNat = 0 ∨
              ∃ off : Nat,
                stepOffAddr = memBase + BitVec.ofNat 64 off ∧
                CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur h.cur_vars.toNat)) →
        Q (res, stepOffAddr, nSteps, ()) m'

/-- Phase-4 commit driver contract (`vibesat_commit_vxg1`): commits verified UNSAT, units,
binary clauses, and 3/4-var XOR clauses into the host solver and runs `kissat_search_propagate`. -/
@[expose] def vibesatCommitVxg1Spec : Spec [i64, i64, i64, i32, i32] [i64] :=
  fun (hp, memBase, stepOffAddr, nSteps, provenUnsat, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (wmem : List UInt8) (memCap : Nat) (R : Mem 64 → Prop),
      XgHdrInv F0 F_cur hp h ext vs ∧
      memCap < 2 ^ 64 ∧
      (provenUnsat ≠ 0#32 → (cnfOfClauses F_cur).Unsat) ∧
      (provenUnsat = 0#32 → nSteps.toNat = 0 ∨
        ∃ off : Nat, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
          CommitStepTableOk wmem memCap off nSteps.toNat F_cur h.cur_vars.toNat) ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' →
        Q (r, ()) m'

/-- Top-level fuel-parameterized Wasm XorGauss driver (`export_vin1` -> `vibesat_wasm_xorgauss` ->
`verify_vxg1` -> `commit_vxg1`) over `SearchPrepMem` and `WasmVmFrame`. -/
@[expose] def vibesatXorgaussWasmFuelSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, vmCtx, fuel, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      vmCtx ≠ 0#64 ∧ fuel ≠ 0#64 ∧
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      WasmVmFrame vmCtx memBase memLen memCap (fun hm => (SearchPrepMem hp h ext vs ⋆ R) hm) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (memLen' : BitVec 64) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        memLen.toNat ≤ memLen'.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        WasmVmFrame vmCtx memBase memLen' memCap
          (fun hm => (SearchPrepMem hp h' ext' vs' ⋆ R) hm) m' →
        Q (r, ()) m'

/-- Default-fuel (`200000000ULL`) Wasm XorGauss driver over `SearchPrepMem` and `WasmVmFrame`. -/
@[expose] def vibesatXorgaussWasmSpec : Spec [i64, i64] [i64] :=
  fun (hp, vmCtx, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      vmCtx ≠ 0#64 ∧
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      WasmVmFrame vmCtx memBase memLen memCap (fun hm => (SearchPrepMem hp h ext vs ⋆ R) hm) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (memLen' : BitVec 64) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        memLen.toNat ≤ memLen'.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        WasmVmFrame vmCtx memBase memLen' memCap
          (fun hm => (SearchPrepMem hp h' ext' vs' ⋆ R) hm) m' →
        Q (r, ()) m'

/-! ## 5. Canonical `SpecEntry` Table (`specs`) -/

/-- Canonical `18`-row `SpecEntry` table matching `Vibesat.Src.XorGaussWasm.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"vg_rd32",                    [i64, i64],                [i32],
      vgRd32Spec,                  true⟩
  , ⟨"vg_wr32",                    [i64, i64, i32],           [],
      vgWr32Spec,                  true⟩
  , ⟨"vg_rd16",                    [i64, i64],                [i32],
      vgRd16Spec,                  true⟩
  , ⟨"vg_wr16",                    [i64, i64, i32],           [],
      vgWr16Spec,                  true⟩
  , ⟨"vg_rd8",                     [i64, i64],                [i32],
      vgRd8Spec,                   true⟩
  , ⟨"vg_wr8",                     [i64, i64, i32],           [],
      vgWr8Spec,                   true⟩
  , ⟨"vg_popcnt32",                [i32],                     [i32],
      vgPopcnt32Spec,              true⟩
  , ⟨"vg_expected_mask",           [i32, i32],                [i32],
      vgExpectedMaskSpec,          true⟩
  , ⟨"vg_clear_marks",             [i64, i64, i64],           [],
      vgClearMarksSpec,            true⟩
  , ⟨"vibesat_export_vin1",        [i64, i64, i64],           [.bool, i32, i32],
      vibesatExportVin1Spec,       true⟩
  , ⟨"vg_check_base_recs",         [i64, i64, i64, i64, i64], [.bool],
      vgCheckBaseRecsSpec,         true⟩
  , ⟨"vg_check_clause_evs",        [i64, i64, i64, i64],      [.bool],
      vgCheckClauseEvsSpec,        true⟩
  , ⟨"vg_check_bin_evs",           [i64, i64, i64, i64],      [.bool],
      vgCheckBinEvsSpec,           true⟩
  , ⟨"vg_check_deriv_steps",       [i64, i64, i64, i64],      [i32],
      vgCheckDerivStepsSpec,       true⟩
  , ⟨"vibesat_verify_vxg1",        [i64, i64, i64, i64, i32], [i32, i64, i32],
      vibesatVerifyVxg1Spec,       true⟩
  , ⟨"vibesat_commit_vxg1",        [i64, i64, i64, i32, i32], [i64],
      vibesatCommitVxg1Spec,       true⟩
  , ⟨"vibesat_xorgauss_wasm_fuel", [i64, i64, i64],           [i64],
      vibesatXorgaussWasmFuelSpec, true⟩
  , ⟨"vibesat_xorgauss_wasm",      [i64, i64],                [i64],
      vibesatXorgaussWasmSpec,     true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only
  · unfold vgRd32Spec; xfree
  · unfold vgWr32Spec; xfree
  · unfold vgRd16Spec; xfree
  · unfold vgWr16Spec; xfree
  · unfold vgRd8Spec; xfree
  · unfold vgWr8Spec; xfree
  · unfold vgPopcnt32Spec; xfree
  · unfold vgExpectedMaskSpec; xfree
  · unfold vgClearMarksSpec; xfree
  · unfold vibesatExportVin1Spec; xfree
  · unfold vgCheckBaseRecsSpec; xfree
  · unfold vgCheckClauseEvsSpec; xfree
  · unfold vgCheckBinEvsSpec; xfree
  · unfold vgCheckDerivStepsSpec; xfree
  · unfold vibesatVerifyVxg1Spec; xfree
  · unfold vibesatCommitVxg1Spec; xfree
  · unfold vibesatXorgaussWasmFuelSpec; xfree
  · unfold vibesatXorgaussWasmSpec; xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
