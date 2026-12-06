/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Shared `LeanLCNF.Runtime` `[grind]`, `FrameCalcExt`, and Slicing Pack (`Lib.GrindAttr`)

Single prelude for `Runtime/Proofs/` and demo proofs providing:
1. Re-export of `FrameCalc`, `Std.C0`, `C0Stepper`, `FrameCalcExt.{SubExpr, LoopTactic, ListSimp}`,
   `FcFields`, `WnfTactics`, and `C0Grind`.
2. `[scoped grind]` packs for `RtC0State.PreservesMeta`, `LcnfObj.withRc`, machine-word scaling
   (`* 8`, `<<< 3`), `List.getElem`/`getD`/`set` lookups, and `BitVec.setWidth`/`truncate`.
3. `[scoped framecalc]` unfolding hooks (`rtC0Inv`, `lcnfHeap`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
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

/-! ## 3. Machine-Word Scaling & Conversion `[scoped grind hom]` Pack -/

@[scoped grind hom] public theorem bv64_mul8_toNat' (x : BitVec 64) :
    (x * 8#64).toNat = (8 * x.toNat) % 2 ^ 64 := by
  bv_omega

@[scoped grind hom] public theorem bv64_8mul_toNat' (x : BitVec 64) :
    (8#64 * x).toNat = (8 * x.toNat) % 2 ^ 64 := by
  bv_omega

@[scoped grind hom] public theorem bv64_shl3_toNat' (x : BitVec 64) :
    (x <<< 3#64).toNat = (8 * x.toNat) % 2 ^ 64 := by
  simp

@[scoped grind hom] public theorem bv64_toNat_setWidth_toNat {w : Nat} (x : BitVec w) :
    (BitVec.setWidth 64 x).toNat = x.toNat % 2 ^ 64 := by
  simp [BitVec.toNat_setWidth]

@[scoped grind hom] public theorem bv8_toNat_setWidth64_toNat (x : BitVec 8) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  bv_omega

@[scoped grind hom] public theorem bv64_truncate8_toNat (x : BitVec 64) :
    (BitVec.truncate 8 x).toNat = x.toNat % 256 := by
  bv_omega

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
  have hb : b.toNat < 256 := b.toBitVec.isLt
  bv_omega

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

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
