/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.LimbGrind
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import Lean.Elab.Command
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# Shared `LeanLCNF.Runtime` `[grind]`, `c0_record_bytes!`, and `FrameCalcExt` Pack (`Lib.GrindAttr`)

Single prelude for `Runtime/Proofs/` and demo proofs providing:
1. Re-export of `FrameCalc`, `Std.C0`, `C0Stepper`, `FrameCalcExt.{SubExpr, LoopTactic, ListSimp}`,
   `FcFields`, `WnfTactics`, and `C0Grind`.
2. `[scoped grind]` packs for `RtC0State.PreservesMeta`, `LcnfObj.withRc`, machine-word scaling
   (`* 8`, `<<< 3`), UTF-8 byte-mask / multi-byte shifts, tagged pointers & boxed scalars,
   `List.getElem`/`getD`/`set` lookups, and `BitVec.setWidth`/`truncate`.
3. `c0_record_bytes!` byte views (`RtHdrRec`, `LcnfObj16Hdr`, `LcnfArrayHdr`, `LcnfStringHdr`) and
   scoped `FcRec` `@[scoped framecalc]` bridges for `LcnfC0Rt.At` and `lcnfObjMem`.
4. `[scoped framecalc]` unfolding hooks (`rtC0Inv`, `lcnfHeap`) and non-legacy loop combinators.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-! ## 1. `RtC0State.PreservesMeta` `[scoped grind]` Rules -/

public theorem preservesMeta_refl (st : RtC0State) : st.PreservesMeta st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[scoped grind →] public theorem preservesMeta_extraArgs {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.extraArgs = st.extraArgs := h.1.symm

@[scoped grind →] public theorem preservesMeta_globals {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.globals = st.globals := h.2.1.symm

@[scoped grind →] public theorem preservesMeta_ba_empty {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.hdr.s_ba_empty = st.hdr.s_ba_empty := h.2.2.1.symm

@[scoped grind →] public theorem preservesMeta_s_end {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.hdr.s_end = st.hdr.s_end := h.2.2.2.1.symm

@[scoped grind →] public theorem preservesMeta_s_work {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.hdr.s_work = st.hdr.s_work := h.2.2.2.2.1.symm

@[scoped grind →] public theorem preservesMeta_s_work_cap {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.hdr.s_work_cap = st.hdr.s_work_cap := h.2.2.2.2.2.1.symm

@[scoped grind →] public theorem preservesMeta_s_chunks {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.hdr.s_chunks = st.hdr.s_chunks := h.2.2.2.2.2.2.1.symm

@[scoped grind →] public theorem preservesMeta_s_nchunks {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.hdr.s_nchunks = st.hdr.s_nchunks := h.2.2.2.2.2.2.2.1.symm

@[scoped grind →] public theorem preservesMeta_s_chunks_cap {st st' : RtC0State}
    (h : st'.PreservesMeta st) :
    st'.hdr.s_chunks_cap = st.hdr.s_chunks_cap :=
  h.2.2.2.2.2.2.2.2.symm

@[scoped grind →] public theorem preservesMeta_workCap {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.workCap = st.workCap := by
  simp [RtC0State.workCap, preservesMeta_s_work_cap h]

public theorem preservesMeta_trans {st1 st2 st3 : RtC0State}
    (h12 : st2.PreservesMeta st1) (h23 : st3.PreservesMeta st2) :
    st3.PreservesMeta st1 := by
  simp only [RtC0State.PreservesMeta] at h12 h23 ⊢
  grind

/-! ## 2. `LcnfObj.withRc` `[scoped grind =]` Field Projections -/

@[scoped grind =] public theorem withRc_addr (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').addr = o.addr := rfl

@[scoped grind =] public theorem withRc_rc (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').rc = rc' := rfl

@[scoped grind =] public theorem withRc_csSz (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').csSz = o.csSz := rfl

@[scoped grind =] public theorem withRc_other (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').other = o.other := rfl

@[scoped grind =] public theorem withRc_tag (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').tag = o.tag := rfl

@[scoped grind =] public theorem withRc_fields (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').fields = o.fields := rfl

@[scoped grind =] public theorem withRc_childFields (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').childFields = o.childFields := rfl

@[scoped grind =] public theorem withRc_scalarData (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').scalarData = o.scalarData := rfl

@[scoped grind =] public theorem withRc_limbs (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').limbs = o.limbs := rfl

@[scoped grind =] public theorem withRc_cap (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').cap = o.cap := rfl

@[scoped grind =] public theorem withRc_arrSize (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').arrSize = o.arrSize := rfl

@[scoped grind =] public theorem withRc_strLen (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').strLen = o.strLen := rfl

/-! ## 3. Machine-Word Scaling, UTF-8 Byte-Mask & Tagged-Pointer `[scoped grind]` Pack -/

@[scoped grind hom] public theorem bv64_mul8_toNat' (x : BitVec 64) :
    (x * 8#64).toNat = (8 * x.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, Nat.mul_comm]; rfl

@[scoped grind hom] public theorem bv64_8mul_toNat' (x : BitVec 64) :
    (8#64 * x).toNat = (8 * x.toNat) % 2 ^ 64 :=
  BitVec.toNat_mul 8#64 x

@[scoped grind hom] public theorem bv64_shl3_toNat' (x : BitVec 64) :
    (x <<< 3#64).toNat = (8 * x.toNat) % 2 ^ 64 := by
  simp

@[scoped grind hom] public theorem bv64_toNat_setWidth_toNat {w : Nat} (x : BitVec w) :
    (BitVec.setWidth 64 x).toNat = x.toNat % 2 ^ 64 := by
  simp [BitVec.toNat_setWidth]

@[scoped grind hom] public theorem bv8_toNat_setWidth64_toNat (x : BitVec 8) :
    (BitVec.setWidth 64 x).toNat = x.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)

@[scoped grind hom] public theorem bv64_truncate8_toNat (x : BitVec 64) :
    (BitVec.truncate 8 x).toNat = x.toNat % 256 :=
  BitVec.toNat_setWidth 8 x

@[scoped grind =] public theorem bv8_zext_mask_nat
    (b : UInt8) (mask : Nat) (hmask : mask < 2 ^ 64) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) &&& BitVec.ofNat 64 mask).toNat =
      b.toNat &&& mask := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hmask]

public theorem bv8_zext_mask_iff (b : UInt8) (m v : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) &&& m) = v ↔
      (b.toNat &&& m.toNat) = v.toNat := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have h1 : (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) &&& m).toNat = b.toNat &&& m.toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]
  exact ⟨fun h => h1 ▸ congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq (h1.trans h)⟩

@[scoped grind =] public theorem bv8_zext_setWidth64 (b : UInt8) :
    BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 64 b.toNat := by
  wnf_omega

/- Tagged-pointer & boxed-scalar rules (`(idxV &&& 1#64) = 0#64`, `((x <<< 1) ||| 1#64)`): -/

@[scoped grind →] public theorem bv64_and1_eq_zero_of_mod8 {p : BitVec 64}
    (h : p.toNat % 8 = 0) : (p &&& 1#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (p.toNat &&& (2 ^ 1 - 1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]; omega

@[scoped grind =] public theorem bv64_and1_toNat (x : BitVec 64) :
    (x &&& 1#64).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and]; change (x.toNat &&& (2 ^ 1 - 1)) = x.toNat % 2
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]

@[scoped grind =] public theorem bv64_box_shl1_or1_toNat (x : BitVec 64) :
    (((x <<< 1) ||| 1#64)).toNat = (2 * x.toNat) % 2 ^ 64 + 1 := by
  have hand : ((x <<< 1) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i <;> simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have hlt : (x.toNat * 2) % 2 ^ 64 + 1 < 2 ^ 64 := by
    have := Nat.mod_lt (x.toNat * 2) (by decide : 0 < 2 ^ 64)
    omega
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt, Nat.mul_comm]

@[scoped grind =] public theorem bv64_box_ofNat_eq (n : Nat) :
    ((BitVec.ofNat 64 n <<< 1) ||| 1#64) = BitVec.ofNat 64 (2 * n + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_box_shl1_or1_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod]
  have hev : ((2 * n) % 2 ^ 64) % 2 = 0 := by omega
  have hlt : (2 * n) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  omega

@[scoped grind =] public theorem bv64_box_and1 (x : BitVec 64) :
    (((x <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases i <;> simp

@[scoped grind =] public theorem lcnfObj_header_and_mask32 (o : LcnfObj) :
    (o.header &&& 4294967295#64) = BitVec.ofNat 64 o.rc.toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  have hrc := o.rc.isLt
  simp only [LcnfObj.header, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases hi32 : i < 32
  · have h64 : i < 64 := by omega
    have hmask : (4294967295 : Nat).testBit i = true := by
      change (2 ^ 32 - 1 : Nat).testBit i = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi32
    simp [h64, hmask, hi32, show i < 48 by omega, show i < 56 by omega]
  · have hmask : (4294967295 : Nat).testBit i = false := by
      change (2 ^ 32 - 1 : Nat).testBit i = false
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hi32
    have hrcBit : o.rc.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrc
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hmask, hrcBit]

@[scoped grind =] public theorem bv64_and_mask32_toNat (x : BitVec 64) :
    (x &&& 4294967295#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and]; change (x.toNat &&& (2 ^ 32 - 1)) = x.toNat % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

/- C0 `sext 32 64` shift normalization: -/

@[scoped grind =] public theorem bv64_ushr_sext1 (v : BitVec 64) :
    v >>> BitVec.signExtend 64 1#32 = v >>> 1 := by
  rw [BitVec.ushiftRight_eq']; rfl

@[scoped grind =] public theorem bv64_ushr_1_64 (v : BitVec 64) :
    v >>> 1#64 = v >>> 1 := by
  rw [BitVec.ushiftRight_eq']; rfl

@[scoped grind =] public theorem bv64_shl_sext1 (v : BitVec 64) :
    v <<< BitVec.signExtend 64 1#32 = v <<< 1 := by
  rw [BitVec.shiftLeft_eq']; rfl

@[scoped grind =] public theorem bv64_shl_1_64 (v : BitVec 64) :
    v <<< 1#64 = v <<< 1 := by
  rw [BitVec.shiftLeft_eq']; rfl

@[scoped grind =] public theorem bv64_shl_sext6 (v : BitVec 64) :
    v <<< BitVec.signExtend 64 6#32 = v <<< 6 := by
  rw [BitVec.shiftLeft_eq']; rfl

@[scoped grind =] public theorem bv64_shl_sext12 (v : BitVec 64) :
    v <<< BitVec.signExtend 64 12#32 = v <<< 12 := by
  rw [BitVec.shiftLeft_eq']; rfl

@[scoped grind =] public theorem bv64_shl_sext18 (v : BitVec 64) :
    v <<< BitVec.signExtend 64 18#32 = v <<< 18 := by
  rw [BitVec.shiftLeft_eq']; rfl

@[scoped grind =] public theorem bv64_shl_sext32 (v : BitVec 64) :
    v <<< BitVec.signExtend 64 32#32 = v <<< 32 := by
  rw [BitVec.shiftLeft_eq']; rfl

/- UTF-8 byte-load, zero-extended mask & multi-byte assembly `[scoped grind =]` rules: -/

@[scoped grind =] public theorem fc_ofInt_ofBytes_take1_eq
    (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop i bs))) =
      BitVec.ofNat 8 (bs[i]'hi).toNat := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
  have h1 : BitVec.ofInt 8 (Int.ofBytes [bs[i]]) = (bs[i]).toBitVec :=
    FC.ofInt_ofBytes_singleton bs[i]
  rw [h1]; apply BitVec.eq_of_toNat_eq; simp

@[scoped grind =] public theorem bv8_zext_and_eq (b : UInt8) (m : BitVec 64) :
    (BitVec.ofNat 64 b.toNat &&& m) = BitVec.ofNat 64 (b.toNat &&& m.toNat) := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (by omega))]

@[scoped grind =] public theorem bv64_ofNat_and (a b : Nat) :
    (BitVec.ofNat 64 a &&& BitVec.ofNat 64 b) = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  by_cases hi : i < 64 <;> simp [hi]

@[scoped grind =] public theorem bv64_ofNat_or (a b : Nat) :
    (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b) = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  by_cases hi : i < 64 <;> simp [hi]

@[scoped grind =] public theorem bv64_utf8_shl6_31 (n : Nat) :
    (BitVec.ofNat 64 (n &&& 31) <<< 6) = BitVec.ofNat 64 ((n &&& 31) <<< 6) := by
  have hle : (n &&& 31) ≤ 31 := Nat.and_le_right
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

@[scoped grind =] public theorem bv64_utf8_shl12_15 (n : Nat) :
    (BitVec.ofNat 64 (n &&& 15) <<< 12) = BitVec.ofNat 64 ((n &&& 15) <<< 12) := by
  have hle : (n &&& 15) ≤ 15 := Nat.and_le_right
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

@[scoped grind =] public theorem bv64_utf8_shl18_7 (n : Nat) :
    (BitVec.ofNat 64 (n &&& 7) <<< 18) = BitVec.ofNat 64 ((n &&& 7) <<< 18) := by
  have hle : (n &&& 7) ≤ 7 := Nat.and_le_right
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

@[scoped grind =] public theorem bv64_utf8_shl6_63 (n : Nat) :
    (BitVec.ofNat 64 (n &&& 63) <<< 6) = BitVec.ofNat 64 ((n &&& 63) <<< 6) := by
  have hle : (n &&& 63) ≤ 63 := Nat.and_le_right
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

@[scoped grind =] public theorem bv64_utf8_shl12_63 (n : Nat) :
    (BitVec.ofNat 64 (n &&& 63) <<< 12) = BitVec.ofNat 64 ((n &&& 63) <<< 12) := by
  have hle : (n &&& 63) ≤ 63 := Nat.and_le_right
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

@[scoped grind =] public theorem uint8_ofNat_truncate8_eq (w : BitVec 64) :
    UInt8.ofNat (BitVec.truncate 8 w).toNat = UInt8.ofNat w.toNat := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]

@[scoped grind =] public theorem uint8_ofNat_setWidth8_eq (w : BitVec 64) :
    UInt8.ofNat (BitVec.setWidth 8 w).toNat = UInt8.ofNat w.toNat := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

/-! ## 4. Scoped `framecalc` Unfolding & `array64` Slicing Helpers -/

fc_unfold rtC0Inv

@[scoped framecalc] public theorem fc_lcnfHeap_nil : lcnfHeap [] = emp := rfl

@[scoped framecalc] public theorem fc_lcnfHeap_cons (o : LcnfObj) (os : List LcnfObj) :
    lcnfHeap (o :: os) = (lcnfObjMem o ⋆ lcnfHeap os) := rfl

public theorem array64_split_at (a : BitVec 64) (xs : List (BitVec 64)) {k : Nat}
    (hk : k ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (xs.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [array64_append, List.length_take_of_le hk]

public theorem bv64_8_mul_eq (x : BitVec 64) :
    8#64 * x = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod]

public theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

public theorem bv64_add_ofNat (x : BitVec 64) (b : Nat) :
    x + BitVec.ofNat 64 b = BitVec.ofNat 64 (x.toNat + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

public theorem bv64_sub_ofNat {x : BitVec 64} {c : Nat} (hle : c ≤ x.toNat) :
    x - BitVec.ofNat 64 c = BitVec.ofNat 64 (x.toNat - c) := by
  apply BitVec.eq_of_toNat_eq
  have hc : c < 2 ^ 64 := Nat.lt_of_le_of_lt hle x.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact hle)),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (by have := x.isLt; omega)]

public theorem bv64_add_sub_ofNat {x y : BitVec 64} {c : Nat}
    (hle : c ≤ x.toNat + y.toNat) (hlt : x.toNat + y.toNat < 2 ^ 64) :
    x + y - BitVec.ofNat 64 c = BitVec.ofNat 64 (x.toNat + y.toNat - c) := by
  have hxy : (x + y).toNat = x.toNat + y.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
  rw [bv64_sub_ofNat (by rw [hxy]; exact hle), hxy]

public theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hle ha
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]
      exact hle)),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]

public theorem bv64_ptr_step8 (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (8 * k) + 8#64 = base + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    bv64_ofNat_add, show 8 * k + 8 = 8 * (k + 1) by omega]

/-! ## 5. `c0_record_bytes!` Projections for `RtHdrRec` & `LcnfObj` / `Array` / `String` Headers -/

open Lean Elab Command LeanQbe.T.Frontend.C0 in
run_cmd
  withScope (fun sc => { sc with isPublic := true }) do
    elabC0RecordBytes
      (some ["RtHdrRec", "LcnfObj16Hdr", "LcnfArrayHdr", "LcnfStringHdr"]) "
typedef struct {
  u64 s_large_free;
  u64 s_ba_empty;
  u64 s_cur;
  u64 s_end;
  u64 s_work;
  u64 s_work_cap;
  u64 s_chunks;
  u64 s_nchunks;
  u64 s_chunks_cap;
  u64 s_st_allocs;
  u64 s_st_frees;
  u64 s_st_live;
  u64 s_st_peak_live;
  u64 s_st_persistent;
  u64 s_st_reused;
  u64 s_st_cold_decs;
  u64 s_st_bytes;
} RtHdrRec;

typedef struct {
  u64 hdr;
  u64 w8;
} LcnfObj16Hdr;

typedef struct {
  u64 hdr;
  u64 w8;
  u64 w16;
} LcnfArrayHdr;

typedef struct {
  u64 hdr;
  u64 size;
  u64 cap;
  u64 str_len;
} LcnfStringHdr;
"

@[expose, reducible] public def toRtHdrRec (h : LcnfC0Rt) : RtHdrRec :=
  ⟨h.s_large_free, h.s_ba_empty, h.s_cur, h.s_end, h.s_work, h.s_work_cap,
   h.s_chunks, h.s_nchunks, h.s_chunks_cap, h.s_st_allocs, h.s_st_frees,
   h.s_st_live, h.s_st_peak_live, h.s_st_persistent, h.s_st_reused,
   h.s_st_cold_decs, h.s_st_bytes⟩

@[expose, reducible] public def ofRtHdrRec (r : RtHdrRec) : LcnfC0Rt :=
  ⟨r.s_large_free, r.s_ba_empty, r.s_cur, r.s_end, r.s_work, r.s_work_cap,
   r.s_chunks, r.s_nchunks, r.s_chunks_cap, r.s_st_allocs, r.s_st_frees,
   r.s_st_live, r.s_st_peak_live, r.s_st_persistent, r.s_st_reused,
   r.s_st_cold_decs, r.s_st_bytes⟩

@[simp, scoped grind =] public theorem ofRtHdrRec_toRtHdrRec (h : LcnfC0Rt) :
    ofRtHdrRec (toRtHdrRec h) = h := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_ofRtHdrRec (r : RtHdrRec) :
    toRtHdrRec (ofRtHdrRec r) = r := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_large_free (h : LcnfC0Rt) (v : BitVec 64) :
    (toRtHdrRec h).set_s_large_free v = toRtHdrRec { h with s_large_free := v } := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_cur (h : LcnfC0Rt) (v : BitVec 64) :
    (toRtHdrRec h).set_s_cur v = toRtHdrRec { h with s_cur := v } := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_end (h : LcnfC0Rt) (v : BitVec 64) :
    (toRtHdrRec h).set_s_end v = toRtHdrRec { h with s_end := v } := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_st_allocs (h : LcnfC0Rt) (v : BitVec 64) :
    (toRtHdrRec h).set_s_st_allocs v = toRtHdrRec { h with s_st_allocs := v } := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_st_frees (h : LcnfC0Rt) (v : BitVec 64) :
    (toRtHdrRec h).set_s_st_frees v = toRtHdrRec { h with s_st_frees := v } := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_st_live (h : LcnfC0Rt) (v : BitVec 64) :
    (toRtHdrRec h).set_s_st_live v = toRtHdrRec { h with s_st_live := v } := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_st_peak_live (h : LcnfC0Rt)
    (v : BitVec 64) :
    (toRtHdrRec h).set_s_st_peak_live v = toRtHdrRec { h with s_st_peak_live := v } := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_st_persistent (h : LcnfC0Rt)
    (v : BitVec 64) :
    (toRtHdrRec h).set_s_st_persistent v = toRtHdrRec { h with s_st_persistent := v } := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_st_reused (h : LcnfC0Rt) (v : BitVec 64) :
    (toRtHdrRec h).set_s_st_reused v = toRtHdrRec { h with s_st_reused := v } := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_st_cold_decs (h : LcnfC0Rt)
    (v : BitVec 64) :
    (toRtHdrRec h).set_s_st_cold_decs v = toRtHdrRec { h with s_st_cold_decs := v } := rfl

@[simp, scoped grind =] public theorem toRtHdrRec_set_s_st_bytes (h : LcnfC0Rt) (v : BitVec 64) :
    (toRtHdrRec h).set_s_st_bytes v = toRtHdrRec { h with s_st_bytes := v } := rfl

public theorem LcnfC0Rt_At_eq_RtHdrRec_At (rt : BitVec 64) (h : LcnfC0Rt) :
    LcnfC0Rt.At rt h = Eq ((toRtHdrRec h).At (rt + 33536#64)) := by
  unfold LcnfC0Rt.At toRtHdrRec RtHdrRec.At RtHdrRec.toBytes
  simp only [cell, toBits, show Ty.bytes (.bits 64) = 8 from rfl]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [List.length_append, Int.toBytes_length, sep_assoc, BitVec.add_assoc]
  rfl

private theorem LcnfObj16Hdr_At_eq (a hdr w8 : BitVec 64) :
    (cell64 a hdr ⋆ cell64 (a + 8#64) w8) =
      Eq ((LcnfObj16Hdr.mk hdr w8).At a) := by
  unfold LcnfObj16Hdr.At LcnfObj16Hdr.toBytes
  simp only [cell64]
  rw [Mem.At_append_sep _ _ _ (by simp only [Int.toBytes_length]; decide)]
  simp only [Int.toBytes_length]

private theorem LcnfArrayHdr_At_eq (a hdr w8 w16 : BitVec 64) :
    (cell64 a hdr ⋆ cell64 (a + 8#64) w8 ⋆ cell64 (a + 16#64) w16) =
      Eq ((LcnfArrayHdr.mk hdr w8 w16).At a) := by
  unfold LcnfArrayHdr.At LcnfArrayHdr.toBytes
  simp only [cell64]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [Int.toBytes_length, sep_assoc, BitVec.add_assoc]
  rfl

private theorem LcnfStringHdr_At_eq (a hdr sz cap slen : BitVec 64) :
    (cell64 a hdr ⋆ cell64 (a + 8#64) sz ⋆ cell64 (a + 16#64) cap ⋆ cell64 (a + 24#64) slen) =
      Eq ((LcnfStringHdr.mk hdr sz cap slen).At a) := by
  unfold LcnfStringHdr.At LcnfStringHdr.toBytes
  simp only [cell64]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [List.length_append, Int.toBytes_length, sep_assoc, BitVec.add_assoc]
  rfl

/-! ### Opt-in Scoped `framecalc` Record-Bytes Pack (`FcRec`) -/

namespace FcRec

@[scoped framecalc] public theorem fc_LcnfC0Rt_At (rt : BitVec 64) (h : LcnfC0Rt) :
    LcnfC0Rt.At rt h = Eq ((toRtHdrRec h).At (rt + 33536#64)) :=
  LcnfC0Rt_At_eq_RtHdrRec_At rt h

@[scoped framecalc ←] public theorem fc_LcnfC0Rt_At_of_At (rt : BitVec 64) (r : RtHdrRec)
    (m : Mem 64) (hm : Eq (r.At (rt + 33536#64)) m) :
    LcnfC0Rt.At rt (ofRtHdrRec r) m := by
  rwa [LcnfC0Rt_At_eq_RtHdrRec_At, toRtHdrRec_ofRtHdrRec]

@[scoped framecalc ←] public theorem fc_LcnfC0Rt_At_repack (rt : BitVec 64) (h : LcnfC0Rt)
    (m : Mem 64) (hm : Eq ((toRtHdrRec h).At (rt + 33536#64)) m) :
    LcnfC0Rt.At rt h m :=
  (LcnfC0Rt_At_eq_RtHdrRec_At rt h).symm ▸ hm

@[scoped framecalc] public theorem fc_lcnfObjMem_closure (o : LcnfObj) (ht : o.tag = closureTag) :
    lcnfObjMem o =
      (Eq ((LcnfArrayHdr.mk o.header o.funId o.cloMeta).At o.addr) ⋆
        array64 (o.addr + 24#64) o.fields ⋆
        region (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length))
          (o.csSz - (24 + 8 * o.fields.length))) := by
  unfold lcnfObjMem; simp only [ht, ↓reduceIte, ← LcnfArrayHdr_At_eq, sep_assoc]

@[scoped framecalc] public theorem fc_lcnfObjMem_array (o : LcnfObj) (ht : o.tag = arrayTag) :
    lcnfObjMem o =
      (Eq ((LcnfArrayHdr.mk o.header (BitVec.ofNat 64 o.fields.length)
          (BitVec.ofNat 64 o.cap)).At o.addr) ⋆
        array64 (o.addr + 24#64) o.fields ⋆
        region (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length))
          (8 * (o.cap - o.fields.length))) := by
  unfold lcnfObjMem
  simp only [ht, show arrayTag ≠ closureTag by decide, ↓reduceIte, ← LcnfArrayHdr_At_eq, sep_assoc]

@[scoped framecalc] public theorem fc_lcnfObjMem_sarray (o : LcnfObj) (ht : o.tag = sarrayTag) :
    lcnfObjMem o =
      (Eq ((LcnfArrayHdr.mk o.header (BitVec.ofNat 64 o.arrSize)
          (BitVec.ofNat 64 o.cap)).At o.addr) ⋆
        bytes (o.addr + 24#64) o.scalarData ⋆
        region (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length))
          (o.totalBytes - (24 + o.scalarData.length))) := by
  unfold lcnfObjMem
  simp only [ht, show sarrayTag ≠ closureTag by decide, show sarrayTag ≠ arrayTag by decide,
    ↓reduceIte, ← LcnfArrayHdr_At_eq, sep_assoc]

@[scoped framecalc] public theorem fc_lcnfObjMem_string (o : LcnfObj) (ht : o.tag = stringTag) :
    lcnfObjMem o =
      (Eq ((LcnfStringHdr.mk o.header (BitVec.ofNat 64 o.arrSize)
          (BitVec.ofNat 64 o.cap) (BitVec.ofNat 64 o.strLen)).At o.addr) ⋆
        bytes (o.addr + 32#64) o.scalarData ⋆
        region (o.addr + BitVec.ofNat 64 (32 + o.scalarData.length))
          (o.totalBytes - (32 + o.scalarData.length))) := by
  unfold lcnfObjMem
  simp only [ht, show stringTag ≠ closureTag by decide, show stringTag ≠ arrayTag by decide,
    show stringTag ≠ sarrayTag by decide, ↓reduceIte, ← LcnfStringHdr_At_eq, sep_assoc]

@[scoped framecalc] public theorem fc_lcnfObjMem_mpz (o : LcnfObj) (ht : o.tag = mpzTag) :
    lcnfObjMem o =
      (Eq ((LcnfObj16Hdr.mk o.header o.mpzMeta).At o.addr) ⋆
        array64 (o.addr + 16#64) o.limbs) := by
  unfold lcnfObjMem
  simp only [ht, show mpzTag ≠ closureTag by decide, show mpzTag ≠ arrayTag by decide,
    show mpzTag ≠ sarrayTag by decide, show mpzTag ≠ stringTag by decide,
    ↓reduceIte, ← LcnfObj16Hdr_At_eq, sep_assoc]

end FcRec

/-! ## 6. Non-Legacy Loop Combinators (`FrameCalc.Std.Loop` & `Rules` Bridges) -/

public theorem rt_wp_loop_inv {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (μ : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs m, Inv xs m → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m, Inv xs m →
      (∀ ys m', μ ys m' < μ xs m → Inv ys m' → J ys m') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_group (fun n xs m => Inv xs m ∧ μ xs m = n)
    (fun J _ xs m hJ ⟨hi, hμ⟩ => hbody J xs m hi fun ys m' hlt hi' =>
      hJ _ ys m' (hμ ▸ hlt) ⟨hi', rfl⟩)
    (fun J hJ => hentry J fun xs m hi => hJ _ xs m ⟨hi, rfl⟩)

public theorem rt_wp_while_state {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ st m', Inv st m' → J (proj st) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (m' : Mem 64), Inv st m' →
      (∀ st' m'', μ st' < μ st → Inv st' m'' → J (proj st') m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_while_record_mem proj μ Inv hentry hbody

public theorem rt_wp_while_state1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs}
    {α : Type _} (proj : α → Val t) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ (J : Cont [t]), (∀ st m', Inv st m' → J (proj st, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t]) (st : α) (m' : Mem 64), Inv st m' →
      (∀ st' m'', μ st' < μ st → Inv st' m'' → J (proj st', ()) m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st, ())) m') :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_while_record_mem (fun st => (proj st, ())) μ Inv hentry hbody

private theorem rt_wp_while_state_pure {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Prop)
    (hentry : ∀ (J : Cont ts), (∀ st, Inv st → J (proj st) m) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α), Inv st →
      (∀ st', μ st' < μ st → Inv st' → J (proj st') m) →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_while_record_pure proj μ Inv hentry hbody

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
