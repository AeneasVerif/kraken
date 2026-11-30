/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Ref.XorF2
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Header
public import LeanQbe.T.Wasm.BulkSafety
public import LeanQbe.T.Logic.CanonicalEnv
public import Kraken.Mem
public import Kraken.Separation
import LeanQbe.T.Examples.Vibesat.Proof.XorF2
import LeanQbe.T.Examples.Kissat.Proof.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proof.Ref.Base

/-!
# Canonical Specifications & `VXG1` Witness Invariants (`Vibesat.Proof.XorGaussSpec`)

Pure `VXG1` witness definitions, host/guest VM memory framing (`WasmVmFrame`,
`vibesatWasmExternSpec`), per-function `Spec` contracts (`xorGaussSpecs` matching
`Vibesat.Src.XorGaussWasm.fns` `1:1`), and F2 soundness bridges (`entailsClause_filter_vals_false`,
`xorVarsSound_of_mrkToggle`, `xorVarsSound_of_gotMask`) connecting verified C0 witnesses to
`Vibesat.Proof.XorF2`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open Kraken.Bedrock2.Test

public section

/-! ## 1. Host-Guest VM Memory Frame & Wasm Extern Contract -/

/-- Host-guest linear-memory separation invariant for `WasmMemInv true`:
`vmCtx` stores `[memBase, memLen, memCap]` (`cell64` at `+0`, `+8`, `+16`),
`memLen ≤ memCap`, and `region memBase memCap.toNat` is separated (`⋆`) from host `R`. -/
@[expose] def WasmVmFrame (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  WasmMemInv true vmCtx memBase memLen memCap R m

/-- Canonical `XFree` contract for the external lowered Wasm guest entrypoint
`vibesat_wasm_xorgauss(vm_ctx, fuel, vin_off, out_off, max_out) -> (status, rem_fuel, out_len)`.
Preserves arbitrary host frame `R`, advances `memLen ≤ memLen'`, and bounds `rem_fuel ≤ fuel`. -/
@[expose] def vibesatWasmExternSpec : Spec [i64, i64, i32, i32, i32] [i32, i64, i32] :=
  fun (vmCtx, fuel, _, _, _, ()) m Q _ =>
    ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmVmFrame vmCtx memBase memLen memCap R m ∧
      ∀ ys m', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys m' → Q ys m'

/-! ## 2. Pure Byte-Buffer Decoders & SWAR / Expected-Mask Mirrors -/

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

/-- `BitVec` witness-entry representation of Wasm linear memory `region memBase memCap.toNat`. -/
@[expose] def wasmMemBytes (memBase : BitVec 64) (wmem : List UInt8) : Mem 64 → Prop :=
  bytes memBase wmem

/-! ## 3. Pure `VXG1` Header, Base Row, Evidence, & Derivation Step Predicates -/

/-- Decoded `VXG1` section geometry and scratch sub-buffer bounds inside `wmem[0 ..< memCap)`. -/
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

/-! ## 4. Canonical `Spec` Table (`xorGaussSpecs`, `18` Functions) -/

@[expose] def vgRd32Spec : Spec [i64, i64] [i32] := fun (memBase, off, ()) m Q _ =>
  ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
    off.toNat + 4 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
    (wasmMemBytes memBase wmem ⋆ R) m ∧
    Q (rdU32At wmem off.toNat, ()) m

@[expose] def vgWr32Spec : Spec [i64, i64, i32] [] := fun (memBase, off, v, ()) m Q _ =>
  ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
    off.toNat + 4 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
    (wasmMemBytes memBase wmem ⋆ R) m ∧
    ∀ wmem' m', wmem'.length = wmem.length →
      rdU32At wmem' off.toNat = v →
      (∀ i < wmem.length, (i < off.toNat ∨ off.toNat + 4 ≤ i) → wmem'[i]? = wmem[i]?) →
      (wasmMemBytes memBase wmem' ⋆ R) m' → Q () m'

@[expose] def vgRd16Spec : Spec [i64, i64] [i32] := fun (memBase, off, ()) m Q _ =>
  ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
    off.toNat + 2 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
    (wasmMemBytes memBase wmem ⋆ R) m ∧
    Q (rdU16At wmem off.toNat, ()) m

@[expose] def vgWr16Spec : Spec [i64, i64, i32] [] := fun (memBase, off, v, ()) m Q _ =>
  ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
    off.toNat + 2 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
    (wasmMemBytes memBase wmem ⋆ R) m ∧
    ∀ wmem' m', wmem'.length = wmem.length →
      rdU16At wmem' off.toNat = (v &&& 0xFFFF#32) →
      (∀ i < wmem.length, (i < off.toNat ∨ off.toNat + 2 ≤ i) → wmem'[i]? = wmem[i]?) →
      (wasmMemBytes memBase wmem' ⋆ R) m' → Q () m'

@[expose] def vgRd8Spec : Spec [i64, i64] [i32] := fun (memBase, off, ()) m Q _ =>
  ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
    off.toNat + 1 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
    (wasmMemBytes memBase wmem ⋆ R) m ∧
    Q (BitVec.ofNat 32 (rdU8 wmem off.toNat).toNat, ()) m

@[expose] def vgWr8Spec : Spec [i64, i64, i32] [] := fun (memBase, off, v, ()) m Q _ =>
  ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
    off.toNat + 1 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
    (wasmMemBytes memBase wmem ⋆ R) m ∧
    ∀ wmem' m', wmem'.length = wmem.length →
      rdU8 wmem' off.toNat = UInt8.ofBitVec (v.truncate 8) →
      (∀ i < wmem.length, i ≠ off.toNat → wmem'[i]? = wmem[i]?) →
      (wasmMemBytes memBase wmem' ⋆ R) m' → Q () m'

@[expose] def vgPopcnt32Spec : Spec [i32] [i32] :=
  fun (x, ()) m Q _ => Q (swarPopcnt32 x, ()) m

@[expose] def vgExpectedMaskSpec : Spec [i32, i32] [i32] :=
  fun (k, rhs, ()) m Q _ => Q (vgExpectedMask k rhs, ()) m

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

@[expose] def vibesatExportVin1Spec : Spec [i64, i64, i64] [.bool, i32, i32] :=
  fun (h, memBase, memBytes, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (ext : List (BitVec 64)) (s : FullState)
      (memCap : BitVec 64) (R : Mem 64 → Prop),
      h = c.hdr ∧ FullM6HdrInv c F0 ext s ∧
      524288 ≤ memBytes.toNat ∧ memBytes.toNat ≤ memCap.toNat ∧ memBytes.toNat < 2 ^ 32 ∧
      (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m ∧
      ∀ (ok : Bool) (outOff outMax : BitVec 32) m',
        (ok = true → 16384 ≤ outOff.toNat ∧ 64 ≤ outMax.toNat ∧
          outOff.toNat + outMax.toNat ≤ memBytes.toNat) →
        (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m' →
        Q (ok, outOff, outMax, ()) m'

@[expose] def vgCheckBaseRecsSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (h, memBase, baseOff, nBase, rowOkAddr, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (s : FullState) (wmem : List UInt8) (memCap rowOkOff : Nat) (R : Mem 64 → Prop),
      h = c.hdr ∧ FullM6HdrInvW c F0 F_cur ext s ∧ s.core.cur_level = 0 ∧
      wmem.length = memCap ∧ memCap < 2 ^ 32 ∧
      rowOkAddr = memBase + BitVec.ofNat 64 rowOkOff ∧
      baseOff.toNat + 32 * nBase.toNat ≤ rowOkOff ∧
      rowOkOff + nBase.toNat ≤ memCap ∧
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (ok : Bool) wmem' m', wmem'.length = wmem.length →
        (∀ i < rowOkOff, wmem'[i]? = wmem[i]?) →
        (∀ i, rowOkOff + nBase.toNat ≤ i → i < memCap → wmem'[i]? = wmem[i]?) →
        (ok = true →
          BaseRecsChecked wmem' baseOff.toNat rowOkOff
            nBase.toNat F_cur s.core.cur_vars s.core.vals) →
        (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (ok, ()) m'

@[expose] def vgCheckClauseEvsSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (h, memBase, outOff, gotMaskAddr, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (s : FullState) (wmem : List UInt8) (memCap gmOff : Nat) (R : Mem 64 → Prop),
      h = c.hdr ∧ FullM6HdrInvW c F0 F_cur ext s ∧ s.core.cur_level = 0 ∧
      wmem.length = memCap ∧ memCap < 2 ^ 32 ∧
      let nBase := vxgNBase wmem outOff.toNat
      let nCev := vxgNCev wmem outOff.toNat
      gotMaskAddr = memBase + BitVec.ofNat 64 gmOff ∧
      vxgCevOff outOff.toNat nBase + 12 * nCev ≤ gmOff ∧
      gmOff + 4 * nBase ≤ memCap ∧
      (∀ b < nBase, BaseRecWf wmem (vxgBaseOff outOff.toNat) s.core.cur_vars s.core.vals b) ∧
      GotMaskSound wmem (vxgBaseOff outOff.toNat) gmOff nBase F_cur ∧
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (ok : Bool) wmem' m', wmem'.length = wmem.length →
        (∀ i < gmOff, wmem'[i]? = wmem[i]?) →
        (∀ i, gmOff + 4 * nBase ≤ i → i < memCap → wmem'[i]? = wmem[i]?) →
        (ok = true → GotMaskSound wmem' (vxgBaseOff outOff.toNat) gmOff nBase F_cur) →
        (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (ok, ()) m'

@[expose] def vgCheckBinEvsSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (h, memBase, outOff, gotMaskAddr, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (s : FullState) (wmem : List UInt8) (memCap gmOff : Nat) (R : Mem 64 → Prop),
      h = c.hdr ∧ FullM6HdrInvW c F0 F_cur ext s ∧ s.core.cur_level = 0 ∧
      wmem.length = memCap ∧ memCap < 2 ^ 32 ∧
      let nBase := vxgNBase wmem outOff.toNat
      let nCev := vxgNCev wmem outOff.toNat
      let nBev := vxgNBev wmem outOff.toNat
      gotMaskAddr = memBase + BitVec.ofNat 64 gmOff ∧
      vxgBevOff outOff.toNat nBase nCev + 16 * nBev ≤ gmOff ∧
      gmOff + 4 * nBase ≤ memCap ∧
      (∀ b < nBase, BaseRecWf wmem (vxgBaseOff outOff.toNat) s.core.cur_vars s.core.vals b) ∧
      GotMaskSound wmem (vxgBaseOff outOff.toNat) gmOff nBase F_cur ∧
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (ok : Bool) wmem' m', wmem'.length = wmem.length →
        (∀ i < gmOff, wmem'[i]? = wmem[i]?) →
        (∀ i, gmOff + 4 * nBase ≤ i → i < memCap → wmem'[i]? = wmem[i]?) →
        (ok = true → GotMaskSound wmem' (vxgBaseOff outOff.toNat) gmOff nBase F_cur) →
        (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (ok, ()) m'

@[expose] def vgCheckDerivStepsSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (h, memBase, memBytes, outOff, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (s : FullState) (wmem : List UInt8) (R : Mem 64 → Prop),
      let outLen := vxgOutLen wmem outOff.toNat
      let nb := vxgNBase wmem outOff.toNat
      let ns := vxgNSteps wmem outOff.toNat
      let roOff := vxgRowOkOff outOff.toNat outLen nb
      let soOff := vxgStepOffOff outOff.toNat outLen nb ns
      h = c.hdr ∧ FullM6HdrInvW c F0 F_cur ext s ∧ s.core.cur_level = 0 ∧
      wmem.length < 2 ^ 32 ∧ Vxg1Layout wmem memBytes.toNat wmem.length outOff.toNat outLen ∧
      (∀ b < nb,
        (rdU8 wmem (roOff + b)).toNat = 1 →
        1 ≤ baseRecK wmem (vxgBaseOff outOff.toNat) b ∧
        baseRecK wmem (vxgBaseOff outOff.toNat) b ≤ 5 ∧
        (baseRecRhs wmem (vxgBaseOff outOff.toNat) b).toNat ≤ 1 ∧
        (∀ v ∈ baseRecVars wmem (vxgBaseOff outOff.toNat) b, v < s.core.cur_vars) ∧
        XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem (vxgBaseOff outOff.toNat) b)
          (baseRecRhs wmem (vxgBaseOff outOff.toNat) b == 1#8)) ∧
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (res : BitVec 32) wmem' m', wmem'.length = wmem.length →
        (∀ i < roOff + nb, wmem'[i]? = wmem[i]?) →
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (res ≠ 0#32 →
          XorRowPoolInv wmem' (vxgBaseOff outOff.toNat) roOff soOff
            (outOff.toNat + outLen) s.core.cur_vars nb ns F_cur ∧
          (res = 2#32 → ∃ st < ns,
            let sc := (rdU32At wmem' (soOff + 4 * st)).toNat
            derivStepOutK wmem' sc = 0 ∧ derivStepRhs wmem' sc = 1#8 ∧
            (cnfOfClauses F_cur).Unsat)) →
        (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (res, ()) m'

@[expose] def vibesatVerifyVxg1Spec : Spec [i64, i64, i64, i64, i32] [i32, i64, i32] :=
  fun (h, memBase, memBytes, outOff, _outLen, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (s : FullState) (memCap : BitVec 64) (R : Mem 64 → Prop),
      h = c.hdr ∧ FullM6HdrInvW c F0 F_cur ext s ∧ s.core.cur_level = 0 ∧
      memBytes.toNat ≤ memCap.toNat ∧ memBytes.toNat < 2 ^ 32 ∧ outOff.toNat < 2 ^ 32 ∧
      (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m ∧
      ∀ (res : BitVec 32) (stepOffAddr : BitVec 64) (nSteps : BitVec 32) m',
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (res = 0#32 → (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m') →
        (res ≠ 0#32 →
          ∃ wmem : List UInt8,
            wmem.length = memCap.toNat ∧
            (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m' ∧
            (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
            (nSteps.toNat = 0 ∨
              ∃ off : Nat,
                stepOffAddr = memBase + BitVec.ofNat 64 off ∧
                CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur s.core.cur_vars)) →
        Q (res, stepOffAddr, nSteps, ()) m'

@[expose] def vibesatCommitVxg1Spec : Spec [i64, i64, i64, i32, i32] [i64] :=
  fun (h, memBase, stepOffAddr, nSteps, provenUnsat, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (s : FullState) (wmem : List UInt8) (memCap : Nat) (R : Mem 64 → Prop),
      h = c.hdr ∧ FullM6HdrInvW c F0 F_cur ext s ∧ s.core.cur_level = 0 ∧
      memCap < 2 ^ 64 ∧
      (provenUnsat ≠ 0#32 → (cnfOfClauses F_cur).Unsat) ∧
      (provenUnsat = 0#32 → nSteps.toNat = 0 ∨
        ∃ off : Nat, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
          CommitStepTableOk wmem memCap off nSteps.toNat F_cur s.core.cur_vars) ∧
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (r : BitVec 64) ext' s' m',
        FullM6HdrInv c F0 ext' s' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        s'.core.cur_level = 0 → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 10#64 → s'.scratch.extend_len ≤ c.extend_cap) →
        (FullM6HdrMem c ext' s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' →
        Q (r, ()) m'

@[expose] def vibesatXorgaussWasmFuelSpec : Spec [i64, i64, i64] [i64] :=
  fun (h, vmCtx, fuel, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (ext : List (BitVec 64)) (s : FullState)
      (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      h = c.hdr ∧ vmCtx ≠ 0#64 ∧ fuel ≠ 0#64 ∧
      FullM6HdrInv c F0 ext s ∧ s.core.cur_level = 0 ∧
      WasmVmFrame vmCtx memBase memLen memCap (fun hm => (FullM6HdrMem c ext s ⋆ R) hm) m ∧
      ∀ (r : BitVec 64) ext' s' memLen' m',
        FullM6HdrInv c F0 ext' s' → memLen.toNat ≤ memLen'.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        s'.core.cur_level = 0 → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 10#64 → s'.scratch.extend_len ≤ c.extend_cap) →
        WasmVmFrame vmCtx memBase memLen' memCap
          (fun hm => (FullM6HdrMem c ext' s' ⋆ R) hm) m' →
        Q (r, ()) m'

@[expose] def vibesatXorgaussWasmSpec : Spec [i64, i64] [i64] :=
  fun (h, vmCtx, ()) m Q _ =>
    ∃ (c : FullCfg) (F0 : CNF Nat) (ext : List (BitVec 64)) (s : FullState)
      (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      h = c.hdr ∧ vmCtx ≠ 0#64 ∧
      FullM6HdrInv c F0 ext s ∧ s.core.cur_level = 0 ∧
      WasmVmFrame vmCtx memBase memLen memCap (fun hm => (FullM6HdrMem c ext s ⋆ R) hm) m ∧
      ∀ (r : BitVec 64) ext' s' memLen' m',
        FullM6HdrInv c F0 ext' s' → memLen.toNat ≤ memLen'.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        s'.core.cur_level = 0 → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 10#64 → s'.scratch.extend_len ≤ c.extend_cap) →
        WasmVmFrame vmCtx memBase memLen' memCap
          (fun hm => (FullM6HdrMem c ext' s' ⋆ R) hm) m' →
        Q (r, ()) m'

/-- Upstream Kissat + Wasm dependencies for `Vibesat.Src.XorGaussWasm`. -/
@[expose] def xorGaussDeps : List SpecEntry :=
  [ ⟨"vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32],
      vibesatWasmExternSpec, true⟩ ] ++
  Arena.Spec.specs ++ Clause.Spec.specs ++ PropSearch.Spec.specs ++ Watch.Spec.specs

/-- Canonical `18`-row `SpecEntry` table matching `Vibesat.Src.XorGaussWasm.fns` `1:1`. -/
@[expose] def xorGaussSpecs : List SpecEntry :=
  [ ⟨"vg_rd32",                    [i64, i64],                     [i32],
      vgRd32Spec,                  true⟩
  , ⟨"vg_wr32",                    [i64, i64, i32],                [],
      vgWr32Spec,                  true⟩
  , ⟨"vg_rd16",                    [i64, i64],                     [i32],
      vgRd16Spec,                  true⟩
  , ⟨"vg_wr16",                    [i64, i64, i32],                [],
      vgWr16Spec,                  true⟩
  , ⟨"vg_rd8",                     [i64, i64],                     [i32],
      vgRd8Spec,                   true⟩
  , ⟨"vg_wr8",                     [i64, i64, i32],                [],
      vgWr8Spec,                   true⟩
  , ⟨"vg_popcnt32",                [i32],                          [i32],
      vgPopcnt32Spec,              true⟩
  , ⟨"vg_expected_mask",           [i32, i32],                     [i32],
      vgExpectedMaskSpec,          true⟩
  , ⟨"vg_clear_marks",             [i64, i64, i64],                [],
      vgClearMarksSpec,            true⟩
  , ⟨"vibesat_export_vin1",        [i64, i64, i64],                [.bool, i32, i32],
      vibesatExportVin1Spec,       true⟩
  , ⟨"vg_check_base_recs",         [i64, i64, i64, i64, i64],      [.bool],
      vgCheckBaseRecsSpec,         true⟩
  , ⟨"vg_check_clause_evs",        [i64, i64, i64, i64],           [.bool],
      vgCheckClauseEvsSpec,        true⟩
  , ⟨"vg_check_bin_evs",           [i64, i64, i64, i64],           [.bool],
      vgCheckBinEvsSpec,           true⟩
  , ⟨"vg_check_deriv_steps",       [i64, i64, i64, i64],           [i32],
      vgCheckDerivStepsSpec,       true⟩
  , ⟨"vibesat_verify_vxg1",        [i64, i64, i64, i64, i32],      [i32, i64, i32],
      vibesatVerifyVxg1Spec,       true⟩
  , ⟨"vibesat_commit_vxg1",        [i64, i64, i64, i32, i32],      [i64],
      vibesatCommitVxg1Spec,       true⟩
  , ⟨"vibesat_xorgauss_wasm_fuel", [i64, i64, i64],                [i64],
      vibesatXorgaussWasmFuelSpec, true⟩
  , ⟨"vibesat_xorgauss_wasm",      [i64, i64],                     [i64],
      vibesatXorgaussWasmSpec,     true⟩
  ]

theorem xorGaussSpecs_sigs : xorGaussSpecs.map SpecEntry.sig = fns.map Fn.sig := rfl

theorem xorGaussSpecs_nodup : (xorGaussSpecs.map SpecEntry.name).Nodup := by decide

theorem xorGaussSpecs_noExit : xorGaussSpecs.all SpecEntry.noExit = true := rfl

theorem vibesatWasmExternSpec_xfree : vibesatWasmExternSpec.XFree := by xfree

theorem xorGaussSpecs_xfree : ∀ e ∈ xorGaussSpecs, e.spec.XFree := by
  intro e he
  simp only [xorGaussSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> xfree

/-! ## 5. F2 Soundness Bridges (`Vibesat.Proof.XorF2`) -/

private theorem two_mul_xor_one (v : Nat) : (2 * v) ^^^ 1 = 2 * v + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp [Nat.mul_mod_right]
  | succ i =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (2 * v) / 2 = v by omega, show (2 * v + 1) / 2 = v by omega,
      show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit, Bool.xor_false]

private theorem two_mul_add_one_xor_one (v : Nat) : (2 * v + 1) ^^^ 1 = 2 * v := by
  rw [← two_mul_xor_one, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Filtering level-0 falsified literals (`vals[l] = 0xFF`) from an entailed arena clause
leaves an entailed subclause `kept`. -/
theorem entailsClause_filter_vals_false {F_cur : List (List Nat)} {c : FullCfg} {F0 : CNF Nat}
    {k : FullCoreState} (hw : FullWitnessInv c F0 F_cur k) (hl0 : k.cur_level = 0)
    {lits kept : List Nat} (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause lits))
    (hkept : ∀ l ∈ lits, l < 2 * k.cur_vars ∧
      ((k.vals[l]?.getD 0#8 = 0xFF#8) ∨ l ∈ kept)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause kept) := by
  refine entails_of_mem_or_false hent fun l hl => ?_
  rcases hkept l hl with ⟨hlt, hfl | hk⟩
  · right
    obtain ⟨idx, hidx, htrl⟩ := (hw.vals_false_iff l hlt).mp hfl
    have hlv := hw.lvl_le idx hidx
    rw [hl0, Nat.le_zero] at hlv
    have hs := hw.level0_sound idx hidx hlv
    rw [htrl] at hs
    simpa [litNeg, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hs
  · exact Or.inl hk

/-- Parity of `swarPopcnt32` on `m < 32` equals `maskParity 5 m`. -/
theorem swarPopcnt32_and1_eq_maskParity5 (m : Fin 32) :
    ((swarPopcnt32 (BitVec.ofNat 32 m.1) &&& 1#32) == 1#32) = maskParity 5 m.1 := by
  revert m; decide

theorem vgExpectedMask_eq_parityMask {k : Nat} (hk3 : 3 ≤ k) (hk5 : k ≤ 5)
    {rhs : BitVec 8} (hr : rhs.toNat ≤ 1) :
    vgExpectedMask (BitVec.ofNat 32 k) (BitVec.ofNat 32 rhs.toNat) =
      parityMask k (rhs != 1#8) := by
  have hr_eq : (rhs != 1#8) = decide (rhs.toNat = 0) := by
    rcases (show rhs.toNat = 0 ∨ rhs.toNat = 1 by omega) with h0 | h1
    · have : rhs = 0#8 := BitVec.eq_of_toNat_eq h0; simp [this]
    · have : rhs = 1#8 := BitVec.eq_of_toNat_eq h1; simp [this]
  rw [hr_eq]
  have hdec : ∀ (k0 : Fin 3) (r0 : Fin 2),
      vgExpectedMask (BitVec.ofNat 32 (k0.1 + 3)) (BitVec.ofNat 32 r0.1) =
        parityMask (k0.1 + 3) (decide (r0.1 = 0)) := by decide
  have := hdec ⟨k - 3, by omega⟩ ⟨rhs.toNat, by omega⟩
  simpa [Nat.sub_add_cancel hk3] using this

/-- Any verified `kind ∈ {2, 3}` base row whose `got_mask` contains `vgExpectedMask k rhs`
satisfies `XorVarsSound (cnfOfClauses F_cur) vs (rhs == 1#8)`. -/
theorem xorVarsSound_of_gotMask {F_cur : List (List Nat)} {k : Nat} (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    {vs : List Nat} (hlen : vs.length = k) {rhs : BitVec 8} (hr : rhs.toNat ≤ 1)
    {gm : BitVec 32}
    (hgm : (gm &&& vgExpectedMask (BitVec.ofNat 32 k) (BitVec.ofNat 32 rhs.toNat)) =
      vgExpectedMask (BitVec.ofNat 32 k) (BitVec.ofNat 32 rhs.toNat))
    (hsnd : ∀ midx < 2 ^ k, gm.getLsbD midx = true →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (xorMaskClause vs midx))) :
    XorVarsSound (cnfOfClauses F_cur) vs (rhs == 1#8) := by
  have hbit : ∀ m < 2 ^ k,
      (vgExpectedMask (BitVec.ofNat 32 k) (BitVec.ofNat 32 rhs.toNat)).getLsbD m = true →
      gm.getLsbD m = true := by
    intro m _ hm
    have heq : (gm &&& vgExpectedMask (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 rhs.toNat)).getLsbD m = true := by
      rw [hgm]; exact hm
    rw [BitVec.getLsbD_and] at heq
    exact (Bool.and_eq_true _ _ |>.mp heq).1
  by_cases hk2_eq : k = 2
  · subst hk2_eq
    match vs, hlen with
    | [v0, v1], _ =>
      have hr01 : rhs = 0#8 ∨ rhs = 1#8 := by
        rcases (show rhs.toNat = 0 ∨ rhs.toNat = 1 by omega) with h | h
        · exact Or.inl (BitVec.eq_of_toNat_eq h)
        · exact Or.inr (BitVec.eq_of_toNat_eq h)
      rcases hr01 with rfl | rfl
      · have hx1 : xorMaskClause [v0, v1] 1 = [2 * v0 + 1, 2 * v1] := by
          simp [xorMaskClause, mkLit, List.range_succ]
        have hx2 : xorMaskClause [v0, v1] 2 = [2 * v0, 2 * v1 + 1] := by
          simp [xorMaskClause, mkLit, List.range_succ]
        have hc1 := hsnd 1 (by decide) (hbit 1 (by decide) (by decide))
        have hc2 := hsnd 2 (by decide) (hbit 2 (by decide) (by decide))
        rw [hx1] at hc1
        rw [hx2] at hc2
        have hb := xorVarsSound_of_binPair hc1 (by
          simpa [litNeg, two_mul_xor_one, two_mul_add_one_xor_one] using hc2)
        simpa [litVar, litSign, show (2 * v0 + 1) / 2 = v0 by omega] using hb
      · have hx0 : xorMaskClause [v0, v1] 0 = [2 * v0, 2 * v1] := by
          simp [xorMaskClause, mkLit, List.range_succ]
        have hx3 : xorMaskClause [v0, v1] 3 = [2 * v0 + 1, 2 * v1 + 1] := by
          simp [xorMaskClause, mkLit, List.range_succ]
        have hc0 := hsnd 0 (by decide) (hbit 0 (by decide) (by decide))
        have hc3 := hsnd 3 (by decide) (hbit 3 (by decide) (by decide))
        rw [hx0] at hc0
        rw [hx3] at hc3
        have hb := xorVarsSound_of_binPair hc0 (by
          simpa [litNeg, two_mul_xor_one] using hc3)
        simpa [litVar, litSign, show (2 * v0 + 1) / 2 = v0 by omega] using hb
  · have hk3 : 3 ≤ k := by omega
    have hpm : gm &&& parityMask vs.length (rhs != 1#8) = parityMask vs.length (rhs != 1#8) := by
      rw [hlen, ← vgExpectedMask_eq_parityMask hk3 hk5 hr]
      exact hgm
    have hxs := xorVarsSound_of_parityMask (F := cnfOfClauses F_cur) (vs := vs) (seen := gm)
      (p := (rhs != 1#8)) (by omega) (by omega) hpm (fun m hm => hsnd m (hlen ▸ hm))
    simpa [bne] using hxs

/-- Functional XOR-sum of all variables `< mv` currently marked `mrk[v] = 1#8` under `α`. -/
@[expose] def xorMrkSum (mrk : List (BitVec 8)) (α : Nat → Bool) (mv : Nat) : Bool :=
  (List.range mv).foldl (fun acc v => if mrk[v]?.getD 0#8 = 1#8 then acc != α v else acc) false

private theorem foldl_xor_shift (init : Bool) (xs : List Nat) (f : Bool → Nat → Bool)
    (hstep : ∀ b x, f b x = (b != f false x)) :
    xs.foldl f init = (init != xs.foldl f false) := by
  induction xs generalizing init with
  | nil => cases init <;> rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (f init x), ih (f false x), hstep init x, Bool.bne_assoc]

theorem xorMrkSum_zero {mrk : List (BitVec 8)} (α : Nat → Bool) {mv : Nat}
    (hz : ∀ v < mv, mrk[v]?.getD 0#8 = 0#8) : xorMrkSum mrk α mv = false := by
  unfold xorMrkSum
  suffices h : ∀ (xs : List Nat) (acc : Bool), (∀ v ∈ xs, mrk[v]?.getD 0#8 = 0#8) →
      xs.foldl (fun a v => if mrk[v]?.getD 0#8 = 1#8 then a != α v else a) acc = acc from
    h _ false fun v hv => hz v (List.mem_range.mp hv)
  intro xs acc hxs
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx := hxs x List.mem_cons_self
    simp only [hx, show (0#8 = 1#8) ↔ False by decide, ↓reduceIte]
    exact ih acc fun v hv => hxs v (List.mem_cons_of_mem _ hv)

private theorem foldl_mrk_toggle_aux (mrk : List (BitVec 8)) (α : Nat → Bool)
    {bv : Nat} (hbv : bv < mrk.length) (hd : mrk[bv] = 0#8 ∨ mrk[bv] = 1#8) :
    ∀ xs : List Nat, xs.Nodup →
      let mrk' := mrk.set bv (mrk[bv] ^^^ 1#8)
      xs.foldl (fun a v => if mrk'[v]?.getD 0#8 = 1#8 then a != α v else a) false =
        ((xs.foldl (fun a v => if mrk[v]?.getD 0#8 = 1#8 then a != α v else a) false) !=
          (decide (bv ∈ xs) && α bv)) := by
  intro xs hnd mrk'
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [foldl_xor_shift (if mrk'[x]?.getD 0#8 = 1#8 then false != α x else false) xs _
        (fun b v => by by_cases h : mrk'[v]?.getD 0#8 = 1#8 <;> simp [h]),
      foldl_xor_shift (if mrk[x]?.getD 0#8 = 1#8 then false != α x else false) xs _
        (fun b v => by by_cases h : mrk[v]?.getD 0#8 = 1#8 <;> simp [h]),
      ih hnd.2]
    by_cases hbx : bv = x
    · subst hbx
      have hnot : bv ∉ xs := hnd.1
      have hget : mrk'[bv]?.getD 0#8 = 1#8 ↔ mrk[bv]?.getD 0#8 ≠ 1#8 := by
        have hm0 : mrk[bv]?.getD 0#8 = mrk[bv] := by
          rw [List.getElem?_eq_getElem hbv, Option.getD_some]
        have hm1 : mrk'[bv]?.getD 0#8 = mrk[bv] ^^^ 1#8 := by simp [mrk', hbv]
        rw [hm0, hm1]
        rcases hd with h0 | h0 <;> simp [h0]
      simp only [List.mem_cons, true_or, decide_true, Bool.true_and, hnot, decide_false,
        Bool.false_and, Bool.bne_false]
      by_cases h1 : mrk[bv]?.getD 0#8 = 1#8
      · have hn : ¬ mrk'[bv]?.getD 0#8 = 1#8 := by rw [hget]; exact fun c => c h1
        simp only [h1, hn, ↓reduceIte]
        cases α bv <;> cases xs.foldl _ false <;> rfl
      · have hp : mrk'[bv]?.getD 0#8 = 1#8 := hget.mpr h1
        simp only [h1, hp, ↓reduceIte]
        cases α bv <;> cases xs.foldl _ false <;> rfl
    · have hne : mrk'[x]?.getD 0#8 = mrk[x]?.getD 0#8 := by
        simp [mrk', List.getElem?_set_ne hbx]
      simp only [hne, List.mem_cons, hbx, false_or]
      cases (if mrk[x]?.getD 0#8 = 1#8 then false != α x else false) <;>
        cases (decide (bv ∈ xs) && α bv) <;> cases xs.foldl _ false <;> rfl

theorem xorMrkSum_toggle {mrk : List (BitVec 8)} (α : Nat → Bool) {mv bv : Nat}
    (hmv : mv ≤ mrk.length) (hbv : bv < mv)
    (hd : mrk[bv]'(by omega) = 0#8 ∨ mrk[bv]'(by omega) = 1#8) :
    xorMrkSum (mrk.set bv ((mrk[bv]'(by omega)) ^^^ 1#8)) α mv =
      (xorMrkSum mrk α mv != α bv) := by
  unfold xorMrkSum
  have h := foldl_mrk_toggle_aux mrk α (by omega) hd (List.range mv) List.nodup_range
  simpa [List.mem_range, hbv] using h

/-- Toggling all variables of an F2-sound source row `srcVars` (`< mv`) into `mrk` and XORing
`srcRhs` into `accRhs` preserves `xorMrkSum mrk α mv = (accRhs == 1#8)`. -/
theorem xorVarsSound_of_mrkToggle {F_cur : List (List Nat)} {mv : Nat}
    {srcVars : List Nat} {srcRhs : BitVec 8}
    (hsrc_rhs : srcRhs.toNat ≤ 1)
    (hsnd : XorVarsSound (cnfOfClauses F_cur) srcVars (srcRhs == 1#8))
    (hsrc_lt : ∀ v ∈ srcVars, v < mv) :
    ∀ (mrk : List (BitVec 8)) (accRhs : BitVec 8),
      accRhs.toNat ≤ 1 →
      mrk.length ≥ mv →
      (∀ v < mv, mrk[v]?.getD 0#8 = 0#8 ∨ mrk[v]?.getD 0#8 = 1#8) →
      (∀ α, (cnfOfClauses F_cur).Sat α → xorMrkSum mrk α mv = (accRhs == 1#8)) →
      let mrk' := srcVars.foldl (fun m v =>
        if h : v < m.length then m.set v (m[v] ^^^ 1#8) else m) mrk
      mrk'.length = mrk.length ∧
      (accRhs ^^^ srcRhs).toNat ≤ 1 ∧
      (∀ v < mv, mrk'[v]?.getD 0#8 = 0#8 ∨ mrk'[v]?.getD 0#8 = 1#8) ∧
      (∀ α, (cnfOfClauses F_cur).Sat α →
        xorMrkSum mrk' α mv = ((accRhs ^^^ srcRhs) == 1#8)) := by
  have fold_step : ∀ (xs : List Nat) (m0 : List (BitVec 8)),
      m0.length ≥ mv →
      (∀ v ∈ xs, v < mv) →
      (∀ v < mv, m0[v]?.getD 0#8 = 0#8 ∨ m0[v]?.getD 0#8 = 1#8) →
      let m1 := xs.foldl (fun m v => if h : v < m.length then m.set v (m[v] ^^^ 1#8) else m) m0
      m1.length = m0.length ∧
      (∀ v < mv, m1[v]?.getD 0#8 = 0#8 ∨ m1[v]?.getD 0#8 = 1#8) ∧
      (∀ α, xorMrkSum m1 α mv = (xorMrkSum m0 α mv != xorEvalVars α xs)) := by
    intro xs
    induction xs with
    | nil =>
      intro m0 hlen _ hdom
      refine ⟨rfl, hdom, fun α => ?_⟩
      simp [xorEvalVars_nil]
    | cons v vs ih =>
      intro m0 hlen hlt hdom
      have hv_lt : v < mv := hlt v List.mem_cons_self
      have hvl : v < m0.length := by omega
      have hdv : m0[v] = 0#8 ∨ m0[v] = 1#8 := by
        simpa [List.getElem?_eq_getElem hvl] using hdom v hv_lt
      let mMid := m0.set v (m0[v] ^^^ 1#8)
      have hmMid :
          (if h : v < m0.length then m0.set v (m0[v] ^^^ 1#8) else m0) = mMid := by
        simp [hvl, mMid]
      have hmMid_len : mMid.length = m0.length := List.length_set
      have hmMid_dom : ∀ u < mv, mMid[u]?.getD 0#8 = 0#8 ∨ mMid[u]?.getD 0#8 = 1#8 := by
        intro u hu
        by_cases huv : u = v
        · subst huv
          simp only [mMid, List.getElem?_set_self hvl, Option.getD_some]
          rcases hdv with h0 | h0 <;> simp [h0]
        · rw [show mMid[u]? = m0[u]? from List.getElem?_set_ne (Ne.symm huv)]
          exact hdom u hu
      obtain ⟨hl1, hd1, hx1⟩ :=
        ih mMid (by omega) (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hmMid_dom
      refine ⟨?_, ?_, ?_⟩
      · simpa only [List.foldl_cons, hmMid] using hl1.trans hmMid_len
      · simpa only [List.foldl_cons, hmMid] using hd1
      · intro α
        have hx := hx1 α
        have ht := xorMrkSum_toggle α (by omega : mv ≤ m0.length) hv_lt hdv
        rw [List.foldl_cons, hmMid, hx, ht, xorEvalVars_cons]
        cases xorMrkSum m0 α mv <;> cases α v <;> cases xorEvalVars α vs <;> rfl
  intro mrk accRhs hacc hlen hdom hinv
  obtain ⟨hl, hd, hsum⟩ := fold_step srcVars mrk hlen hsrc_lt hdom
  have ha01 : accRhs = 0#8 ∨ accRhs = 1#8 := by
    rcases (show accRhs.toNat = 0 ∨ accRhs.toNat = 1 by omega) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  have hs01 : srcRhs = 0#8 ∨ srcRhs = 1#8 := by
    rcases (show srcRhs.toNat = 0 ∨ srcRhs.toNat = 1 by omega) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  have hxor_le : (accRhs ^^^ srcRhs).toNat ≤ 1 := by
    rcases ha01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> decide
  refine ⟨hl, hxor_le, hd, fun α hα => ?_⟩
  rw [hsum α, hinv α hα, hsnd α hα]
  rcases ha01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> rfl

/-- Clearing all distinct output variables `ovs` from `mrk` until `mrk'` is identically `0` on
`0 ..< mv` proves `XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8)`. -/
theorem xorVarsSound_of_mrkClear {F_cur : List (List Nat)} {mv : Nat}
    {ovs : List Nat} {rhs : BitVec 8}
    (hnd : ovs.Nodup) (hlt : ∀ v ∈ ovs, v < mv)
    (mrk : List (BitVec 8)) (hlen : mv ≤ mrk.length)
    (hdom : ∀ v < mv, mrk[v]?.getD 0#8 = 0#8 ∨ mrk[v]?.getD 0#8 = 1#8)
    (hinv : ∀ α, (cnfOfClauses F_cur).Sat α → xorMrkSum mrk α mv = (rhs == 1#8)) :
    ∀ (mrk' : List (BitVec 8)),
      (∀ v < mv, mrk'[v]?.getD 0#8 = 0#8) →
      (∀ v < mv, v ∉ ovs → mrk'[v]? = mrk[v]?) →
      (∀ v ∈ ovs, mrk[v]?.getD 0#8 = 1#8) →
      XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8) := by
  have hclear : ∀ (xs : List Nat) (m0 : List (BitVec 8)),
      xs.Nodup → (∀ v ∈ xs, v < mv) → mv ≤ m0.length →
      (∀ v < mv, m0[v]?.getD 0#8 = 0#8 ∨ m0[v]?.getD 0#8 = 1#8) →
      (∀ v ∈ xs, m0[v]?.getD 0#8 = 1#8) →
      (∀ v < mv, m0[v]?.getD 0#8 = 1#8 → v ∈ xs) →
      ∀ α, xorMrkSum m0 α mv = xorEvalVars α xs := by
    intro xs
    induction xs with
    | nil =>
      intro m0 _ _ _ hdm _ hz α
      rw [xorEvalVars_nil]
      refine xorMrkSum_zero α fun v hv => ?_
      rcases hdm v hv with h0 | h1
      · exact h0
      · exact False.elim (List.not_mem_nil (hz v hv h1))
    | cons v vs ih =>
      intro m0 hnd' hlt' hlen' hdom' hall hz' α
      rw [List.nodup_cons] at hnd'
      have hv_lt : v < mv := hlt' v List.mem_cons_self
      have hvl : v < m0.length := by omega
      have hm0v : m0[v] = 1#8 := by
        simpa [List.getElem?_eq_getElem hvl] using hall v List.mem_cons_self
      let m1 := m0.set v 0#8
      have hm1_toggle : xorMrkSum m1 α mv = (xorMrkSum m0 α mv != α v) := by
        have hdv : m0[v] = 0#8 ∨ m0[v] = 1#8 := Or.inr hm0v
        have := xorMrkSum_toggle α (by omega : mv ≤ m0.length) hv_lt hdv
        simpa [m1, hm0v] using this
      have hm1_dom : ∀ u < mv, m1[u]?.getD 0#8 = 0#8 ∨ m1[u]?.getD 0#8 = 1#8 := by
        intro u hu
        by_cases huv : u = v
        · subst huv; simp [m1, hvl]
        · rw [show m1[u]? = m0[u]? from List.getElem?_set_ne (Ne.symm huv)]; exact hdom' u hu
      have hm1_all : ∀ u ∈ vs, m1[u]?.getD 0#8 = 1#8 := by
        intro u hu
        have hne : u ≠ v := fun h => hnd'.1 (h ▸ hu)
        rw [show m1[u]? = m0[u]? from List.getElem?_set_ne (Ne.symm hne)]
        exact hall u (List.mem_cons_of_mem _ hu)
      have hm1_z : ∀ u < mv, m1[u]?.getD 0#8 = 1#8 → u ∈ vs := by
        intro u hu h1
        by_cases huv : u = v
        · subst huv; simp [m1, hvl] at h1
        · rw [show m1[u]? = m0[u]? from List.getElem?_set_ne (Ne.symm huv)] at h1
          rcases List.mem_cons.mp (hz' u hu h1) with rfl | hmem
          · exact False.elim (huv rfl)
          · exact hmem
      have hih := ih m1 hnd'.2 (fun u hu => hlt' u (List.mem_cons_of_mem _ hu))
        (by simpa [m1] using hlen') hm1_dom hm1_all hm1_z α
      rw [xorEvalVars_cons, ← hih, hm1_toggle]
      cases xorMrkSum m0 α mv <;> cases α v <;> rfl
  intro mrk' hmrk0 hpres hall' α hα
  have hz' : ∀ v < mv, mrk[v]?.getD 0#8 = 1#8 → v ∈ ovs := by
    intro v hv h1
    by_cases hmem : v ∈ ovs
    · exact hmem
    · have hp := hpres v hv hmem
      have hz0 := hmrk0 v hv
      rw [hp, h1] at hz0
      cases hz0
  rw [← hinv α hα]
  exact (hclear ovs mrk hnd hlt hlen hdom hall' hz' α).symm

end

end LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
