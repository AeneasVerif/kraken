/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_xor_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.c0_xor_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_wrap_ok
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_ptr
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_get_end
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_carve_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_restore_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FfiPilot
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.Basic
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `lcnf_c0_xor_nat` (`Runtime.Proofs.FfiPilot.lcnf_c0_xor_nat`)

Proves `lcnf_c0_xor_nat_wp` for `lcnf_c0_xor_nat.body` against `pilotXorNatSpec`
(`Γ`-parametric, `set_option framecalc.check true`, zero `public section`, zero legacy or hub
imports). Split into `xor_nat_tagged_wp` and `xor_nat_mpz_wp` to keep every declaration well
below `450` lines.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.ProofUtil

local macro "fp_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hfast))
local macro "fp_straight" : tactic =>
  `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hstraight))
local macro "fp_call " h:ident : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_))

private theorem xor_nat_tagged_wp {Γ : Env}
    (hNatWrapOk : Γ.Has "lcnf_ffi_nat_wrap_ok" ffiNatWrapOkSpec)
    (hGetEnd : Γ.Has "lcnf_ffi_get_end" ffiGetEndSpec)
    (hCarve : Γ.Has "lcnf_ffi_carve_scratch" ffiCarveScratchSpec)
    (hXor : Γ.Has "c0_xor_bytes" c0XorBytesSpec)
    (hRestore : Γ.Has "lcnf_ffi_restore_scratch" ffiRestoreScratchSpec)
    {rt a scr : BitVec 64} {key : BitVec 8} {st : RtC0State}
    {scrLimbs : List (BitVec 64)} {val : Nat} {objs : List LcnfObj}
    {bs : List UInt8} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrep : RtNatRep a val objs) (hbs : bytesOfNatS val = some bs)
    (hbsMax : bs.length ≤ ffiNatMaxBytes) (hlt56 : bs.length ≤ 0x00ffffffffffffff)
    (hzero : bs.length ≠ 0) (hodd : (a &&& 1#64) ≠ 0#64)
    (hnoScr : ¬ (scr = 0#64 ∨ scrLimbs.length = 0))
    (hscrFit : (a &&& 1#64) ≠ 0#64 → scr.toNat + 8 < 2 ^ 64)
    (hm1 : (cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr (scrLimbs.set 0 (a >>> 1)) ⋆
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R)) m1)
    (hXorPost :
      let outNat := natOfBytesS (bs.map (· ^^^ UInt8.ofNat key.toNat))
      if pilotXorNatOk st bs.length then
        if bs.length ≤ 7 then
          ∀ p st' scrLimbs' m',
            p ≠ 0#64 → p.toNat % 8 = 0 → scrLimbs'.length = scrLimbs.length →
            st'.PreservesMetaExceptEnd st → st'.hdr.s_end = st.hdr.s_end →
            st'.rem ≤ st.rem → st.rem - 16 ≤ st'.rem →
            FfiResOkCanon (mkFfiResOkObj p (boxNat outNat)) (boxNat outNat) →
            (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p (boxNat outNat)) ⋆
              cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
              array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
            Q (p, ()) m'
        else
          ∀ p natP st' newObj scrLimbs' m',
            p ≠ 0#64 → p.toNat % 8 = 0 → natP ≠ 0#64 → natP.toNat % 8 = 0 →
            (natP &&& 1#64) = 0#64 → scrLimbs'.length = scrLimbs.length →
            st'.PreservesMetaExceptEnd st → st'.hdr.s_end = st.hdr.s_end →
            st'.rem ≤ st.rem → st.rem - (natSAllocBytes bs.length + 16) ≤ st'.rem →
            RtMpzNatCanon newObj outNat → newObj.addr = natP → MpzCanon newObj →
            FfiResOkCanon (mkFfiResOkObj p natP) natP →
            (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p natP) ⋆
              lcnfObjMem newObj ⋆ cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
              array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
            Q (p, ()) m'
      else
        ∀ st' scrLimbs' m',
          scrLimbs'.length = scrLimbs.length → st'.PreservesMetaExceptEnd st →
          st'.hdr.s_end = st.hdr.s_end → st'.rem = st.rem →
          (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
            array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
          Q (ffiResOomWord, ()) m') :
    wp Γ Q X
      (Expr.let_ (LeanQbe.T.op2 (OpCode.cmp CmpOp.eq i64) (Arg.var scr) (Arg.imm 0#64)) fun p_5 =>
      Expr.jnz (Arg.var p_5.fst) (Expr.ret (Arg.imm 5#64, ()))
        (Expr.call (as := [i64]) (bs := [i64]) "lcnf_ffi_get_end" (Arg.var rt, ()) fun p_6 =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "lcnf_ffi_carve_scratch"
          (Arg.var rt, Arg.var (BitVec.ofNat 64 bs.length), ()) fun p_7 =>
        Expr.let_ (LeanQbe.T.op2 (OpCode.cmp CmpOp.eq i64) (Arg.var p_7.fst) (Arg.imm 0#64))
          fun p_8 =>
        Expr.jnz (Arg.var p_8.fst) (Expr.ret (Arg.imm 5#64, ()))
          (Expr.let_
            (LeanQbe.T.op2 (OpCode.add i64) (Arg.var (BitVec.ofNat 64 bs.length)) (Arg.imm 7))
            fun p_9 =>
          Expr.let_ (LeanQbe.T.op2 (OpCode.and i64) (Arg.var p_9.fst)
            (Arg.imm 18446744073709551608)) fun p_10 =>
          Expr.let_ (LeanQbe.T.op1 (OpCode.zext 8 64) (Arg.var key)) fun p_11 =>
          Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "c0_xor_bytes"
            (Arg.var scr, Arg.var (BitVec.ofNat 64 bs.length), Arg.var p_7.fst,
              Arg.var p_10.fst, Arg.var p_11.fst, Arg.imm 0#64, ()) fun p_12 =>
          Expr.let_ (LeanQbe.T.op2 (OpCode.lshr i64) (Arg.var p_12.fst) (Arg.imm 56#64))
            fun p_13 =>
          Expr.let_ (LeanQbe.T.op2 (OpCode.and i64) (Arg.var p_12.fst)
            (Arg.imm 0x00ffffffffffffff#64)) fun p_14 =>
          Expr.let_ (LeanQbe.T.op2 (OpCode.cmp CmpOp.ne i64) (Arg.var p_13.fst) (Arg.imm 0#64))
            fun p_15 =>
          Expr.jnz (Arg.var p_15.fst)
            (Expr.call (as := [i64, i64]) (bs := []) "lcnf_ffi_restore_scratch"
              (Arg.var rt, Arg.var p_6.fst, ()) fun _ => Expr.ret (Arg.imm 3#64, ()))
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lcnf_ffi_nat_wrap_ok"
              (Arg.var rt, Arg.var p_7.fst, Arg.var p_14.fst, ()) fun p_16 =>
            Expr.call (as := [i64, i64]) (bs := []) "lcnf_ffi_restore_scratch"
              (Arg.var rt, Arg.var p_6.fst, ()) fun _ => Expr.ret (Arg.var p_16.fst, ())))))
      m1 := by
  have hlenPos : 0 < bs.length := Nat.pos_of_ne_zero hzero
  have hscrNe : scr ≠ 0#64 := fun h => hnoScr (Or.inl h)
  have hscrPos : 0 < scrLimbs.length := Nat.pos_of_ne_zero fun h => hnoScr (Or.inr h)
  obtain ⟨hle7, hash⟩ := nat_tagged_props hrep hbs hodd
  let outBs := bs.map (· ^^^ UInt8.ofNat key.toNat)
  let scrLimbs' := scrLimbs.set 0 (a >>> 1)
  have hlenSet : scrLimbs'.length = scrLimbs.length := List.length_set
  have hsplitCons : scrLimbs' = (a >>> 1) :: scrLimbs'.tail := by
    cases hL : scrLimbs with
    | nil => simp [hL] at hscrPos
    | cons hd tl => simp [scrLimbs', hL]
  fp_steps
  · exfalso; exact hscrNe (by assumption)
  · fp_call hGetEnd
    dsimp only [ffiGetEndSpec, vals, Tup.map, Arg.val]
    refine ⟨st, cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R, sep_ac hm1, ?_⟩
    fp_steps
    fp_call hCarve
    dsimp only [ffiCarveScratchSpec, vals, Tup.map, Arg.val]
    refine ⟨st, cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R, sep_ac hm1, ?_⟩
    by_cases hcarve : ffiCarveOk st (BitVec.ofNat 64 bs.length)
    · rw [dite_eq_left hcarve]
      intro m2 hwptrNz hwptrMod hwcapGe hpresEnd hmidEnd hm2
      have hwprops := ffiCarveWptr_props hcarve
      let wptr := ffiCarveWptr st (BitVec.ofNat 64 bs.length)
      let wend := ffiCarveWend st.hdr.s_end
      let wcap := ffiCarveWcap (BitVec.ofNat 64 bs.length)
      let tailPad := st.hdr.s_end.toNat - wend.toNat
      let stCarved := st.withEnd wptr hwprops.2.2.2.2.1
      have hhi : (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 - 8 := hcarve.2.1
      have hwcapBv := ffiCarveWcap_bv_eq hhi
      have hwcapLt : wcap < 2 ^ 64 := hwprops.2.2.1
      have hlenLeWcap : bs.length ≤ wcap := by
        have hc := hwcapGe
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)] at hc
      have hwcapLeEnd : wcap ≤ wend.toNat := Nat.le_trans hcarve.2.2.2 (Nat.sub_le _ _)
      have hwptrNat : wptr.toNat = wend.toNat - wcap := hwprops.2.2.2.1
      have hwfit : wptr.toNat + wcap < 2 ^ 64 := by have := wend.isLt; omega
      have hscrBfit : scr.toNat + bs.length < 2 ^ 64 := by have := hscrFit hodd; omega
      have hKeyExt : (BitVec.setWidth 64 key).toNat = key.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans key.isLt (by decide))]
      fp_steps
      · exfalso; exact hwptrNz (by assumption)
      rw [show (7 : BitVec 64) = 7#64 from rfl,
        show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl, hwcapBv]
      fp_call hXor
      dsimp only [c0XorBytesSpec, vals, Tup.map, Arg.val]
      have hnotBad : ¬ ((BitVec.ofNat 64 bs.length).toNat > 0x00ffffffffffffff ∨
          (BitVec.ofNat 64 bs.length).toNat > (BitVec.ofNat 64 wcap).toNat ∨
          scr.toNat + (BitVec.ofNat 64 bs.length).toNat ≥ 2 ^ 64 ∨
          wptr.toNat + (BitVec.ofNat 64 wcap).toNat ≥ 2 ^ 64) := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
          Nat.mod_eq_of_lt hwcapLt]
        omega
      rw [ite_eq_right (by decide), ite_eq_right hnotBad]
      let scrMeta := cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length)
      let tailConst := scrMeta ⋆ lcnfHeap objs ⋆ R
      let xorTail := rtC0Inv rt stCarved ⋆ region wend tailPad ⋆
        taggedScrTail scr bs scrLimbs'.tail ⋆ tailConst
      have hm2Arr : (array64 scr (BitVec.ofNat 64 (natOfBytesS bs) :: scrLimbs'.tail) ⋆
          (rtC0Inv rt stCarved ⋆ region wptr wcap ⋆ region wend tailPad ⋆ tailConst)) m2 := by
        rw [← hash, ← hsplitCons]
        dsimp only [tailConst, scrMeta, wptr, wend, wcap, tailPad, stCarved]
        exact sep_ac hm2
      have hm2Split : (bytes scr bs ⋆
          region wptr (BitVec.ofNat 64 wcap).toNat ⋆ xorTail) m2 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt]
        dsimp only [xorTail]
        exact sep_ac (tagged_array64_split hle7 hm2Arr)
      refine ⟨bs, xorTail, by rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)],
        hm2Split, fun m3 hm3 => ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)] at hm3
      have hm3' : (bytes scr bs ⋆ bytes wptr outBs ⋆
          region (wptr + BitVec.ofNat 64 bs.length) (wcap - bs.length) ⋆
          xorTail) m3 := by
        dsimp only [wptr] at hm3 ⊢
        try rw [BitVec.add_comm (BitVec.ofNat 64 bs.length)
          (ffiCarveWptr st (BitVec.ofNat 64 bs.length))] at hm3
        simpa only [outBs, hKeyExt] using sep_ac hm3
      fp_straight
      rw [bv64_len_shr56_eq_zero bs.length hlt56,
        bv64_len_and_mask56_eq bs.length hlt56]
      dsimp only
      fp_steps
      · contradiction
      fp_call hNatWrapOk
      dsimp only [ffiNatWrapOkSpec, vals, Tup.map, Arg.val]
      let scratchRest := region (wptr + BitVec.ofNat 64 bs.length) (wcap - bs.length) ⋆
        region wend tailPad ⋆ bytes scr bs ⋆ taggedScrTail scr bs scrLimbs'.tail ⋆ tailConst
      have hm3Wrap : (rtC0Inv rt stCarved ⋆ bytes wptr outBs ⋆ scratchRest) m3 := by
        dsimp only [scratchRest, xorTail] at hm3' ⊢
        exact sep_ac hm3'
      refine ⟨stCarved, outBs, scratchRest,
        by rw [List.length_map, BitVec.toNat_ofNat,
             Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)],
        hm3Wrap, ?_⟩
      have hle7Bv : (BitVec.ofNat 64 bs.length).toNat ≤ 7 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
        exact hle7
      rw [ite_eq_left hle7Bv]
      have hokIff : 16 ≤ stCarved.rem ↔ pilotXorNatOk st bs.length := by
        rw [ffiCarve_stCarved_rem hcarve, pilotXorNatOk, ite_eq_right hzero]
        have hns : natSAllocBytes bs.length = 0 := by simp [natSAllocBytes, hle7]
        rw [hns]
        constructor
        · intro h; exact ⟨hbsMax, hcarve, by omega⟩
        · intro h; exact Nat.le_trans (Nat.le_of_eq (by omega)) h.2.2
      dsimp only at hXorPost
      rw [ite_eq_left hle7] at hXorPost
      by_cases hok : pilotXorNatOk st bs.length
      · rw [ite_eq_left (hokIff.mpr hok)]
        rw [ite_eq_left hok] at hXorPost
        intro p stMid m4 hp0 hp8 hpresM hleM hremM hokC hm4
        fp_steps
        let okObj := lcnfObjMem (mkFfiResOkObj p (boxNat (natOfBytesS outBs)))
        have hm4Scr : (rtC0Inv rt stMid ⋆ region wptr wcap ⋆ region wend tailPad ⋆ okObj ⋆
            cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
            array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m4 := by
          have h4a : (bytes wptr outBs ⋆
              region (wptr + BitVec.ofNat 64 bs.length) (wcap - bs.length) ⋆
              (rtC0Inv rt stMid ⋆ region wend tailPad ⋆ okObj ⋆
                bytes scr bs ⋆ taggedScrTail scr bs scrLimbs'.tail ⋆ tailConst)) m4 := by
            dsimp only [scratchRest, okObj] at hm4 ⊢
            exact sep_ac hm4
          have h4r := restore_xor_scratch_region
            (by rw [List.length_map]) hlenLeWcap (by omega) h4a
          have h4b : (bytes scr bs ⋆ (taggedScrTail scr bs scrLimbs'.tail ⋆
              (rtC0Inv rt stMid ⋆ region wptr wcap ⋆
                region wend tailPad ⋆ okObj ⋆ tailConst))) m4 := sep_ac h4r
          have h4m := tagged_array64_merge hle7 h4b
          rw [← hash, ← hsplitCons] at h4m
          dsimp only [tailConst, scrMeta] at h4m
          rw [← hlenSet] at h4m
          exact sep_ac h4m
        fp_call hRestore
        dsimp only [ffiRestoreScratchSpec, vals, Tup.map, Arg.val]
        have hmidEndM : stMid.hdr.s_end = wptr := by rw [← hpresM.2.2.2.1]; exact hmidEnd
        have hm4Scr' : (rtC0Inv rt stMid ⋆ region wptr wcap ⋆ region wend tailPad ⋆
            (okObj ⋆ cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
              array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R)) m4 := sep_ac hm4Scr
        refine ⟨stMid, wptr, wend, wcap, tailPad, _, hmidEndM, hwprops.2.2.2.2.2.2.2.2,
          ffiCarve_wptr_add_wcap hcarve, ffiCarve_wend_add_tail st,
          hm4Scr', fun stRestored m5 hpresR hendR hremR hm5 => ?_⟩
        fp_steps
        have hremC : stCarved.rem + wcap + tailPad = st.rem := ffiCarve_rem_reclaim hcarve
        have hremLe : stRestored.rem ≤ st.rem := by omega
        have hremLo : st.rem - 16 ≤ stRestored.rem := by omega
        have hm5' : (rtC0Inv rt stRestored ⋆
            lcnfObjMem (mkFfiResOkObj p (boxNat (natOfBytesS outBs))) ⋆
            cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
            array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m5 := by
          dsimp only [okObj, outBs] at hm5 ⊢
          exact sep_ac hm5
        exact hXorPost p stRestored scrLimbs' m5 hp0 hp8 hlenSet
          (hpresEnd.trans (hpresM.toExceptEnd.trans hpresR)) hendR hremLe hremLo hokC hm5'
      · rw [ite_eq_right (fun h => hok (hokIff.mp h))]
        rw [ite_eq_right hok] at hXorPost
        fp_steps
        have hm3Scr : (rtC0Inv rt stCarved ⋆ region wptr wcap ⋆ region wend tailPad ⋆
            cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
            array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m3 := by
          have h3a : (bytes wptr outBs ⋆
              region (wptr + BitVec.ofNat 64 bs.length) (wcap - bs.length) ⋆
              (rtC0Inv rt stCarved ⋆ region wend tailPad ⋆
                bytes scr bs ⋆ taggedScrTail scr bs scrLimbs'.tail ⋆ tailConst)) m3 := by
            dsimp only [scratchRest] at hm3Wrap
            exact sep_ac hm3Wrap
          have h3r := restore_xor_scratch_region
            (by rw [List.length_map]) hlenLeWcap (by omega) h3a
          have h3b : (bytes scr bs ⋆ (taggedScrTail scr bs scrLimbs'.tail ⋆
              (rtC0Inv rt stCarved ⋆ region wptr wcap ⋆
                region wend tailPad ⋆ tailConst))) m3 := sep_ac h3r
          have h3m := tagged_array64_merge hle7 h3b
          rw [← hash, ← hsplitCons] at h3m
          dsimp only [tailConst, scrMeta] at h3m
          rw [← hlenSet] at h3m
          exact sep_ac h3m
        fp_call hRestore
        dsimp only [ffiRestoreScratchSpec, vals, Tup.map, Arg.val]
        have hm3Scr' : (rtC0Inv rt stCarved ⋆ region wptr wcap ⋆ region wend tailPad ⋆
            (cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
              array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R)) m3 := sep_ac hm3Scr
        refine ⟨stCarved, wptr, wend, wcap, tailPad, _, hmidEnd, hwprops.2.2.2.2.2.2.2.2,
          ffiCarve_wptr_add_wcap hcarve, ffiCarve_wend_add_tail st,
          hm3Scr', fun stRestored m4 hpresR hendR hremR hm4 => ?_⟩
        fp_steps
        have hremC : stCarved.rem + wcap + tailPad = st.rem := ffiCarve_rem_reclaim hcarve
        have hremEq : stRestored.rem = st.rem := by omega
        exact hXorPost stRestored scrLimbs' m4 hlenSet
          (hpresEnd.trans hpresR) hendR hremEq (sep_ac hm4)
    · rw [dite_eq_right hcarve]
      have hnotOk : ¬ pilotXorNatOk st bs.length := fun h => by
        rw [pilotXorNatOk, ite_eq_right hzero] at h
        exact hcarve h.2.1
      rw [ite_eq_right hnotOk] at hXorPost
      fp_steps
      · exact hXorPost st scrLimbs' m1 hlenSet
          (RtC0State.PreservesMetaExceptEnd.refl st) rfl rfl (by
            dsimp only [scrLimbs']
            rw [hlenSet]
            exact sep_ac hm1)
      · contradiction

private theorem xor_nat_mpz_wp {Γ : Env}
    (hNatWrapOk : Γ.Has "lcnf_ffi_nat_wrap_ok" ffiNatWrapOkSpec)
    (hGetEnd : Γ.Has "lcnf_ffi_get_end" ffiGetEndSpec)
    (hCarve : Γ.Has "lcnf_ffi_carve_scratch" ffiCarveScratchSpec)
    (hXor : Γ.Has "c0_xor_bytes" c0XorBytesSpec)
    (hRestore : Γ.Has "lcnf_ffi_restore_scratch" ffiRestoreScratchSpec)
    {rt a scr : BitVec 64} {key : BitVec 8} {st : RtC0State}
    {scrLimbs : List (BitVec 64)} {val : Nat} {objs : List LcnfObj}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrep : RtNatRep a val objs) (hbs : bytesOfNatS val = some bs)
    (hlt56 : bs.length ≤ 0x00ffffffffffffff) (hzero : bs.length ≠ 0)
    (heven : (a &&& 1#64) = 0#64)
    (hmpzFit : (a &&& 1#64) = 0#64 → a.toNat + 16 + bs.length < 2 ^ 64)
    (hm : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hXorPost :
      let outNat := natOfBytesS (bs.map (· ^^^ UInt8.ofNat key.toNat))
      if pilotXorNatOk st bs.length then
        if bs.length ≤ 7 then
          ∀ p st' scrLimbs' m',
            p ≠ 0#64 → p.toNat % 8 = 0 → scrLimbs'.length = scrLimbs.length →
            st'.PreservesMetaExceptEnd st → st'.hdr.s_end = st.hdr.s_end →
            st'.rem ≤ st.rem → st.rem - 16 ≤ st'.rem →
            FfiResOkCanon (mkFfiResOkObj p (boxNat outNat)) (boxNat outNat) →
            (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p (boxNat outNat)) ⋆
              cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
              array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
            Q (p, ()) m'
        else
          ∀ p natP st' newObj scrLimbs' m',
            p ≠ 0#64 → p.toNat % 8 = 0 → natP ≠ 0#64 → natP.toNat % 8 = 0 →
            (natP &&& 1#64) = 0#64 → scrLimbs'.length = scrLimbs.length →
            st'.PreservesMetaExceptEnd st → st'.hdr.s_end = st.hdr.s_end →
            st'.rem ≤ st.rem → st.rem - (natSAllocBytes bs.length + 16) ≤ st'.rem →
            RtMpzNatCanon newObj outNat → newObj.addr = natP → MpzCanon newObj →
            FfiResOkCanon (mkFfiResOkObj p natP) natP →
            (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p natP) ⋆
              lcnfObjMem newObj ⋆ cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
              array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
            Q (p, ()) m'
      else
        ∀ st' scrLimbs' m',
          scrLimbs'.length = scrLimbs.length → st'.PreservesMetaExceptEnd st →
          st'.hdr.s_end = st.hdr.s_end → st'.rem = st.rem →
          (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
            array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
          Q (ffiResOomWord, ()) m') :
    wp Γ Q X
      (Expr.let_
        (LeanQbe.T.op2 (OpCode.cmp CmpOp.eq i64) (Arg.var (a + 16#64)) (Arg.imm 0#64)) fun p_5 =>
      Expr.jnz (Arg.var p_5.fst) (Expr.ret (Arg.imm 5#64, ()))
        (Expr.call (as := [i64]) (bs := [i64]) "lcnf_ffi_get_end" (Arg.var rt, ()) fun p_6 =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "lcnf_ffi_carve_scratch"
          (Arg.var rt, Arg.var (BitVec.ofNat 64 bs.length), ()) fun p_7 =>
        Expr.let_ (LeanQbe.T.op2 (OpCode.cmp CmpOp.eq i64) (Arg.var p_7.fst) (Arg.imm 0#64))
          fun p_8 =>
        Expr.jnz (Arg.var p_8.fst) (Expr.ret (Arg.imm 5#64, ()))
          (Expr.let_
            (LeanQbe.T.op2 (OpCode.add i64) (Arg.var (BitVec.ofNat 64 bs.length)) (Arg.imm 7))
            fun p_9 =>
          Expr.let_ (LeanQbe.T.op2 (OpCode.and i64) (Arg.var p_9.fst)
            (Arg.imm 18446744073709551608)) fun p_10 =>
          Expr.let_ (LeanQbe.T.op1 (OpCode.zext 8 64) (Arg.var key)) fun p_11 =>
          Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "c0_xor_bytes"
            (Arg.var (a + 16#64), Arg.var (BitVec.ofNat 64 bs.length), Arg.var p_7.fst,
              Arg.var p_10.fst, Arg.var p_11.fst, Arg.imm 0#64, ()) fun p_12 =>
          Expr.let_ (LeanQbe.T.op2 (OpCode.lshr i64) (Arg.var p_12.fst) (Arg.imm 56#64))
            fun p_13 =>
          Expr.let_ (LeanQbe.T.op2 (OpCode.and i64) (Arg.var p_12.fst)
            (Arg.imm 0x00ffffffffffffff#64)) fun p_14 =>
          Expr.let_ (LeanQbe.T.op2 (OpCode.cmp CmpOp.ne i64) (Arg.var p_13.fst) (Arg.imm 0#64))
            fun p_15 =>
          Expr.jnz (Arg.var p_15.fst)
            (Expr.call (as := [i64, i64]) (bs := []) "lcnf_ffi_restore_scratch"
              (Arg.var rt, Arg.var p_6.fst, ()) fun _ => Expr.ret (Arg.imm 3#64, ()))
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lcnf_ffi_nat_wrap_ok"
              (Arg.var rt, Arg.var p_7.fst, Arg.var p_14.fst, ()) fun p_16 =>
            Expr.call (as := [i64, i64]) (bs := []) "lcnf_ffi_restore_scratch"
              (Arg.var rt, Arg.var p_6.fst, ()) fun _ => Expr.ret (Arg.var p_16.fst, ())))))
      m := by
  let outBs := bs.map (· ^^^ UInt8.ofNat key.toNat)
  obtain ⟨idx, hidx, obj, hobjEq, hobjAddr, hcanonBs, ha16Nz, ha16Fit⟩ :=
    nat_mpz_props hrep hbs heven (hmpzFit heven)
  fp_steps
  · exfalso; exact ha16Nz (by assumption)
  · fp_call hGetEnd
    dsimp only [ffiGetEndSpec, vals, Tup.map, Arg.val]
    refine ⟨st, cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R, sep_ac hm, ?_⟩
    fp_steps
    fp_call hCarve
    dsimp only [ffiCarveScratchSpec, vals, Tup.map, Arg.val]
    refine ⟨st, cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R, sep_ac hm, ?_⟩
    by_cases hcarve : ffiCarveOk st (BitVec.ofNat 64 bs.length)
    · rw [dite_eq_left hcarve]
      intro m1 hwptrNz hwptrMod hwcapGe hpresEnd hmidEnd hm1
      have hwprops := ffiCarveWptr_props hcarve
      let wptr := ffiCarveWptr st (BitVec.ofNat 64 bs.length)
      let wend := ffiCarveWend st.hdr.s_end
      let wcap := ffiCarveWcap (BitVec.ofNat 64 bs.length)
      let tailPad := st.hdr.s_end.toNat - wend.toNat
      let stCarved := st.withEnd wptr hwprops.2.2.2.2.1
      have hhi : (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 - 8 := hcarve.2.1
      have hwcapBv := ffiCarveWcap_bv_eq hhi
      have hwcapLt : wcap < 2 ^ 64 := hwprops.2.2.1
      have hlenLeWcap : bs.length ≤ wcap := by
        have hc := hwcapGe
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)] at hc
      have hwcapLeEnd : wcap ≤ wend.toNat := Nat.le_trans hcarve.2.2.2 (Nat.sub_le _ _)
      have hwptrNat : wptr.toNat = wend.toNat - wcap := hwprops.2.2.2.1
      have hwfit : wptr.toNat + wcap < 2 ^ 64 := by have := wend.isLt; omega
      have hKeyExt : (BitVec.setWidth 64 key).toNat = key.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans key.isLt (by decide))]
      fp_steps
      · exfalso; exact hwptrNz (by assumption)
      · rw [show (7 : BitVec 64) = 7#64 from rfl,
          show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl, hwcapBv]
        fp_call hXor
        dsimp only [c0XorBytesSpec, vals, Tup.map, Arg.val]
        have hnotBad : ¬ ((BitVec.ofNat 64 bs.length).toNat > 0x00ffffffffffffff ∨
            (BitVec.ofNat 64 bs.length).toNat > (BitVec.ofNat 64 wcap).toNat ∨
            (a + 16#64).toNat + (BitVec.ofNat 64 bs.length).toNat ≥ 2 ^ 64 ∨
            wptr.toNat + (BitVec.ofNat 64 wcap).toNat ≥ 2 ^ 64) := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
            Nat.mod_eq_of_lt hwcapLt]
          omega
        rw [ite_eq_right (by decide), ite_eq_right hnotBad]
        let scrFull := cell64 (rt + 33672#64) scr ⋆
          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrLimbs
        let mpzRest := rtC0Inv rt stCarved ⋆ region wend tailPad ⋆ scrFull ⋆ R
        have hm1Heap : (lcnfHeap objs ⋆ (region wptr wcap ⋆ mpzRest)) m1 := by
          dsimp only [mpzRest, scrFull, wptr, wend, wcap, tailPad, stCarved]
          exact sep_ac hm1
        have hm1Split : (bytes (a + 16#64) bs ⋆
            region wptr (BitVec.ofNat 64 wcap).toNat ⋆
            (mpzHeapShell objs idx a obj bs ⋆ mpzRest)) m1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt]
          exact sep_ac (mpz_heap_split hidx hobjEq hobjAddr hcanonBs hm1Heap)
        refine ⟨bs, mpzHeapShell objs idx a obj bs ⋆ mpzRest,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)],
          hm1Split, fun m2 hm2 => ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)] at hm2
        have hm2Heap : (lcnfHeap objs ⋆ (bytes wptr outBs ⋆
            region (wptr + BitVec.ofNat 64 bs.length) (wcap - bs.length) ⋆ mpzRest)) m2 := by
          have hm2a : (bytes (a + 16#64) bs ⋆ (mpzHeapShell objs idx a obj bs ⋆
              (bytes wptr outBs ⋆
                region (wptr + BitVec.ofNat 64 bs.length) (wcap - bs.length) ⋆
                mpzRest))) m2 := by
            dsimp only [wptr] at hm2 ⊢
            try rw [BitVec.add_comm (BitVec.ofNat 64 bs.length)
              (ffiCarveWptr st (BitVec.ofNat 64 bs.length))] at hm2
            simpa only [outBs, hKeyExt] using sep_ac hm2
          exact mpz_heap_merge hidx hobjEq hobjAddr hcanonBs hm2a
        fp_straight
        rw [bv64_len_shr56_eq_zero bs.length hlt56,
          bv64_len_and_mask56_eq bs.length hlt56]
        dsimp only
        fp_steps
        · contradiction
        fp_call hNatWrapOk
        dsimp only [ffiNatWrapOkSpec, vals, Tup.map, Arg.val]
        let scratchRest := region (wptr + BitVec.ofNat 64 bs.length) (wcap - bs.length) ⋆
          region wend tailPad ⋆ scrFull ⋆ lcnfHeap objs ⋆ R
        have hm2Wrap : (rtC0Inv rt stCarved ⋆ bytes wptr outBs ⋆ scratchRest) m2 := by
          dsimp only [scratchRest, mpzRest] at hm2Heap ⊢
          exact sep_ac hm2Heap
        refine ⟨stCarved, outBs, scratchRest,
          by rw [List.length_map, BitVec.toNat_ofNat,
               Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)],
          hm2Wrap, ?_⟩
        have hnotLe7Bv : ¬ (BitVec.ofNat 64 bs.length).toNat ≤ 7 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
          have := (mpzNatCanon_natOfBytesS_bytesN8 hcanonBs).1; omega
        have hnotLe7 : ¬ bs.length ≤ 7 := by
          have := (mpzNatCanon_natOfBytesS_bytesN8 hcanonBs).1; omega
        rw [ite_eq_right hnotLe7Bv]
        have hokIff : ((BitVec.ofNat 64 bs.length).toNat ≤ ffiNatMaxBytes ∧
              natSAllocBytes (BitVec.ofNat 64 bs.length).toNat + 16 ≤ stCarved.rem) ↔
              pilotXorNatOk st bs.length := by
          have hlenEq : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
          rw [hlenEq, ffiCarve_stCarved_rem hcarve, pilotXorNatOk, ite_eq_right hzero]
          constructor
          · intro h; exact ⟨h.1, hcarve, h.2⟩
          · intro h; exact ⟨h.1, h.2.2⟩
        dsimp only at hXorPost
        rw [ite_eq_right hnotLe7] at hXorPost
        by_cases hok : pilotXorNatOk st bs.length
        · rw [ite_eq_left (hokIff.mpr hok)]
          rw [ite_eq_left hok] at hXorPost
          intro p natP stMid newObj m3 hp0 hp8 hn0 hn8 hnEven hpresM hleM hremM hnAddr
            hcanonOut hmpzOut hokC hm3
          fp_steps
          let okTail := lcnfObjMem (mkFfiResOkObj p natP) ⋆
            lcnfObjMem newObj ⋆ scrFull ⋆ lcnfHeap objs ⋆ R
          have hm3Reg : (rtC0Inv rt stMid ⋆ region wptr wcap ⋆
              region wend tailPad ⋆ okTail) m3 := by
            have h3a : (bytes wptr outBs ⋆
                region (wptr + BitVec.ofNat 64 bs.length) (wcap - bs.length) ⋆
                (rtC0Inv rt stMid ⋆ region wend tailPad ⋆ okTail)) m3 := by
              dsimp only [scratchRest, okTail] at hm3 ⊢
              exact sep_ac hm3
            exact sep_ac (restore_xor_scratch_region
              (by rw [List.length_map]) hlenLeWcap (by omega) h3a)
          fp_call hRestore
          dsimp only [ffiRestoreScratchSpec, vals, Tup.map, Arg.val]
          have hmidEndM : stMid.hdr.s_end = wptr := by rw [← hpresM.2.2.2.1]; exact hmidEnd
          have hm3Reg' : (rtC0Inv rt stMid ⋆ region wptr wcap ⋆
              region wend tailPad ⋆ okTail) m3 := hm3Reg
          refine ⟨stMid, wptr, wend, wcap, tailPad, okTail, hmidEndM, hwprops.2.2.2.2.2.2.2.2,
            ffiCarve_wptr_add_wcap hcarve, ffiCarve_wend_add_tail st,
            sep_cast hm3Reg' (by ac_rfl), fun stRestored m4 hpresR hendR hremR hm4 => ?_⟩
          fp_steps
          have hremC : stCarved.rem + wcap + tailPad = st.rem := ffiCarve_rem_reclaim hcarve
          have hlenEq : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
          have hremLe : stRestored.rem ≤ st.rem := by omega
          have hremLo : st.rem - (natSAllocBytes bs.length + 16) ≤ stRestored.rem := by
            rw [hlenEq] at hremM; omega
          have hm4Out : (rtC0Inv rt stRestored ⋆ lcnfObjMem (mkFfiResOkObj p natP) ⋆
              lcnfObjMem newObj ⋆ cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
              array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m4 := by
            dsimp only [okTail, scrFull] at hm4
            exact sep_ac hm4
          exact hXorPost p natP stRestored newObj scrLimbs m4 hp0 hp8 hn0 hn8 hnEven rfl
            (hpresEnd.trans (hpresM.toExceptEnd.trans hpresR)) hendR hremLe hremLo hcanonOut
            hnAddr hmpzOut hokC hm4Out
        · rw [ite_eq_right (fun h => hok (hokIff.mp h))]
          rw [ite_eq_right hok] at hXorPost
          fp_steps
          let failTail := scrFull ⋆ lcnfHeap objs ⋆ R
          have hm2Reg : (rtC0Inv rt stCarved ⋆ region wptr wcap ⋆
              region wend tailPad ⋆ failTail) m2 := by
            have h2a : (bytes wptr outBs ⋆
                region (wptr + BitVec.ofNat 64 bs.length) (wcap - bs.length) ⋆
                (rtC0Inv rt stCarved ⋆ region wend tailPad ⋆ failTail)) m2 := by
              dsimp only [scratchRest, failTail] at hm2Wrap ⊢
              exact sep_ac hm2Wrap
            exact sep_ac (restore_xor_scratch_region
              (by rw [List.length_map]) hlenLeWcap (by omega) h2a)
          fp_call hRestore
          dsimp only [ffiRestoreScratchSpec, vals, Tup.map, Arg.val]
          have hm2Reg' : (rtC0Inv rt stCarved ⋆ region wptr wcap ⋆
              region wend tailPad ⋆ failTail) m2 := hm2Reg
          refine ⟨stCarved, wptr, wend, wcap, tailPad, failTail, hmidEnd,
            hwprops.2.2.2.2.2.2.2.2, ffiCarve_wptr_add_wcap hcarve, ffiCarve_wend_add_tail st,
            sep_cast hm2Reg' (by ac_rfl), fun stRestored m3 hpresR hendR hremR hm3 => ?_⟩
          fp_steps
          have hremC : stCarved.rem + wcap + tailPad = st.rem := ffiCarve_rem_reclaim hcarve
          have hremEq : stRestored.rem = st.rem := by omega
          have hm3Out : (rtC0Inv rt stRestored ⋆ cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
              array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m3 := by
            dsimp only [failTail, scrFull] at hm3
            exact sep_ac hm3
          exact hXorPost stRestored scrLimbs m3 rfl (hpresEnd.trans hpresR) hendR hremEq hm3Out
    · rw [dite_eq_right hcarve]
      have hnotOk : ¬ pilotXorNatOk st bs.length := fun h => by
        rw [pilotXorNatOk, ite_eq_right hzero] at h
        exact hcarve h.2.1
      rw [ite_eq_right hnotOk] at hXorPost
      fp_steps
      · exact hXorPost st scrLimbs m rfl (RtC0State.PreservesMetaExceptEnd.refl st) rfl rfl hm
      · contradiction

/-- WP soundness proof for `lcnf_c0_xor_nat` against `pilotXorNatSpec`. -/
public theorem lcnf_c0_xor_nat_wp (Γ : Env)
    (hNatLen : Γ.Has "lcnf_ffi_nat_bytes_len" ffiNatBytesLenSpec)
    (hNatWrapOk : Γ.Has "lcnf_ffi_nat_wrap_ok" ffiNatWrapOkSpec)
    (hNatPtr : Γ.Has "lcnf_ffi_nat_bytes_ptr" ffiNatBytesPtrSpec)
    (hGetEnd : Γ.Has "lcnf_ffi_get_end" ffiGetEndSpec)
    (hCarve : Γ.Has "lcnf_ffi_carve_scratch" ffiCarveScratchSpec)
    (hXor : Γ.Has "c0_xor_bytes" c0XorBytesSpec)
    (hRestore : Γ.Has "lcnf_ffi_restore_scratch" ffiRestoreScratchSpec) :
    ∀ xs m Q X, pilotXorNatSpec xs m Q X → Func.wp Γ lcnf_c0_xor_nat.body xs m Q X := by
  intro ⟨rt, a, key, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, val, objs, R, hscrLt, hrep, hm, hPost⟩
  dsimp only [Func.wp, lcnf_c0_xor_nat, lcnf_c0_xor_nat_body]
  fp_steps
  fp_call hNatLen
  dsimp only [ffiNatBytesLenSpec, vals, Tup.map, Arg.val]
  refine ⟨val, objs, rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrLimbs ⋆ R,
    hrep, sep_ac hm, ?_⟩
  cases hbs : bytesOfNatS val with
  | none =>
    rw [hbs] at hPost
    dsimp only at hPost ⊢
    fp_steps <;> first
      | exact hPost
      | (exfalso; exact ‹ffiInvalidLen ≠ 18446744073709551615#64› rfl)
  | some bs =>
    rw [hbs] at hPost
    dsimp only at hPost ⊢
    have hbsMax := bytesOfNatS_len_le hrep hbs
    have hlt56 : bs.length ≤ 0x00ffffffffffffff := by unfold ffiNatMaxBytes at hbsMax; omega
    have hbsNeInv := natBytesLen_ne_invalid hbsMax
    let outBs := bs.map (· ^^^ UInt8.ofNat key.toNat)
    by_cases hzero : bs.length = 0
    · have hbsNil : bs = [] := List.eq_nil_of_length_eq_zero hzero
      have hlenBv0 : BitVec.ofNat 64 bs.length = 0#64 := by simp [hzero]
      have hnoScrF : ¬ ((a &&& 1#64) ≠ 0#64 ∧ 0 < bs.length ∧
          (scr = 0#64 ∨ scrLimbs.length = 0)) := fun h => by omega
      rw [ite_eq_right hnoScrF] at hPost
      rcases hPost with ⟨_, _, hPost0⟩
      rw [hlenBv0]
      fp_steps
      · exact absurd (by assumption : (0#64 : BitVec 64) = 18446744073709551615#64) (by decide)
      · fp_call hNatWrapOk
        dsimp only [ffiNatWrapOkSpec, vals, Tup.map, Arg.val]
        refine ⟨st, [], cell64 (rt + 33672#64) scr ⋆
          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
          array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R, rfl, ?_, ?_⟩
        · rw [bytes_nil_eq, Std.ExtHashMap.sep_emp]; exact sep_ac hm
        · rw [show (0 : BitVec 64).toNat = 0 from rfl]
          simp only [bytes_nil_eq, Std.ExtHashMap.sep_emp]
          have hokIff : 16 ≤ st.rem ↔ pilotXorNatOk st 0 := by
            simp [pilotXorNatOk, natSAllocBytes]
          rw [hzero] at hPost0
          rw [ite_eq_left (by decide : 0 ≤ 7)] at hPost0 ⊢
          by_cases hok : pilotXorNatOk st 0
          · rw [ite_eq_left (hokIff.mpr hok)]
            rw [ite_eq_left hok] at hPost0
            intro p st' m1 hp0 hp8 hpres hle hrem hokC hm1
            have hm1' : (rtC0Inv rt st' ⋆
                lcnfObjMem (mkFfiResOkObj p (boxNat (natOfBytesS outBs))) ⋆
                cell64 (rt + 33672#64) scr ⋆
                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m1 := by
              simpa [outBs, hbsNil, bytes] using sep_ac hm1
            have hokC' : FfiResOkCanon (mkFfiResOkObj p (boxNat (natOfBytesS outBs)))
                (boxNat (natOfBytesS outBs)) := by simpa [outBs, hbsNil] using hokC
            exact hPost0 p st' scrLimbs m1 hp0 hp8 rfl hpres.toExceptEnd hpres.2.2.2.1.symm
              hle hrem hokC' hm1'
          · rw [ite_eq_right (fun h => hok (hokIff.mp h))]
            rw [ite_eq_right hok] at hPost0
            exact hPost0 st scrLimbs m rfl (RtC0State.PreservesMetaExceptEnd.refl st) rfl rfl hm
      · exfalso; exact (by assumption : (0#64 : BitVec 64) ≠ 0#64) rfl
    · have hlenPos : 0 < bs.length := Nat.pos_of_ne_zero hzero
      have hlenBvNz : BitVec.ofNat 64 bs.length ≠ 0#64 := fun h => by
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
        omega
      fp_steps
      · exfalso; exact hbsNeInv (by assumption)
      · exfalso; exact hlenBvNz (by assumption)
      · fp_call hNatPtr
        dsimp only [ffiNatBytesPtrSpec, vals, Tup.map, Arg.val]
        by_cases hodd : (a &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hodd]
          refine ⟨scr, scrLimbs, rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R, hscrLt, sep_ac hm, ?_⟩
          by_cases hnoScr : scr = 0#64 ∨ scrLimbs.length = 0
          · rw [ite_eq_left hnoScr]
            rw [ite_eq_left ⟨hodd, hlenPos, hnoScr⟩] at hPost
            fp_steps
            · exact hPost
            · exfalso; exact (by assumption : (0#64 : BitVec 64) ≠ 0#64) rfl
          · rw [ite_eq_right hnoScr]
            rw [ite_eq_right (fun ⟨_, _, h⟩ => hnoScr h)] at hPost
            rcases hPost with ⟨hscrFit, _, hXorPost⟩
            intro m1 hm1
            exact xor_nat_tagged_wp hNatWrapOk hGetEnd hCarve hXor hRestore hrep hbs hbsMax
              hlt56 hzero hodd hnoScr hscrFit hm1 hXorPost
        · have heven : (a &&& 1#64) = 0#64 := Classical.not_not.mp hodd
          rw [ite_eq_right hodd]
          rw [ite_eq_right (fun ⟨h, _⟩ => hodd h)] at hPost
          rcases hPost with ⟨_, hmpzFit, hXorPost⟩
          exact xor_nat_mpz_wp hNatWrapOk hGetEnd hCarve hXor hRestore hrep hbs hlt56 hzero
            heven hmpzFit hm hXorPost

end LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot
