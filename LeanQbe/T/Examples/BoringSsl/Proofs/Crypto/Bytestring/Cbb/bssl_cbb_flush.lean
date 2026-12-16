/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `bssl_cbb_flush`

Proves `bssl_cbb_flush_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbFlushSpec` (root or child
`CBB`, null/detached/sticky-error/child-free fast paths, and arbitrary-depth nested
`CbbChildChainMem` backpatching bottom-up via `bsslCbbFlushChainPure`), plus
`bssl_cbb_flush_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

private theorem bv8_sext32_eq_zero_iff (x : BitVec 8) :
    (BitVec.signExtend 32 x = 0#32) ↔ x = 0#8 := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_signExtend, show i < 32 by omega, hi, decide_true, Bool.true_and,
      show (0#32).getLsbD i = false by simp] at h0
    simpa using h0
  · rintro rfl; decide

set_option maxHeartbeats 600000 in
/-- `bssl_cbb_flush(cbb)` backpatches arbitrary-depth nested child chains bottom-up via
`bsslCbbFlushChainPure` or latches `base.error = 1#1` and clears `cbb->child = 0#64` on error. -/
public theorem bssl_cbb_flush_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec)
    (hOnErr : Γ.Has "cbb_on_error" bsslCbbOnErrorSpec) :
    ∀ a m Q X, bsslCbbFlushSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbb_flush_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbb_flush_body
  by_cases hcNull : cbbPtr = 0#64
  · rw [bsslCbbFlushSpec, ite_eq_left hcNull] at hspec; subst hcNull; sym => fsteps
  rw [bsslCbbFlushSpec, ite_eq_right hcNull] at hspec
  rcases hspec with ⟨kind, children, R, hbody⟩
  let basePtr := kind.basePtr cbbPtr
  by_cases hbZ : basePtr = 0#64
  · rw [ite_eq_left hbZ] at hbody; rcases hbody with ⟨hm, hQ⟩
    sym => fsteps; fcall hGetBase; fsteps
  rw [ite_eq_right hbZ] at hbody; rcases hbody with ⟨base, hbody⟩
  by_cases herr : base.error ≠ 0#1
  · rw [ite_eq_left herr] at hbody; rcases hbody with ⟨hm, hQ⟩
    have hbfNe : (base._bf_24 >>> 1#32) &&& 1#32 ≠ 0#32 :=
      fun h => herr ((cbb_error_zero_iff base).mp h)
    sym => fsteps; fcall hGetBase; fsteps
  have herr0 : base.error = 0#1 := by
    cases hb : base.error == 0#1
    · exfalso; exact herr (by intro h0; simp [h0] at hb)
    · exact eq_of_beq hb
  have hbfEq : (base._bf_24 >>> 1#32) &&& 1#32 = 0#32 := (cbb_error_zero_iff base).mpr herr0
  rw [ite_eq_right herr] at hbody
  cases children with
  | nil =>
    rcases hbody with ⟨hm0, hQ⟩
    sym =>
      fsteps_nogrp; fcall hGetBase; fsteps_nogrp; ftactic =>
        refine wpRoInd_loop_group (ts := []) (fun n _ m' => n = 0 ∧ m' = m)
          (fun _ _ _ _ _ ⟨_, rfl⟩ => by
            rw [CbbHeadMem_eq cbbPtr 0#64 kind] at hm0; sym => fsteps)
          (fun J hJ => by sym => fsteps; tactic => exact hJ 0 () m ⟨rfl, rfl⟩)
  | cons c rest =>
    rcases hbody with ⟨bufBs, hbufL, hm0, hpost⟩
    let InvOut : Nat → Tup Val [] → Mem 64 → Prop := fun n _ m' =>
      ∃ (active detached : List BsslCbbChildLink) (curBuf : List UInt8),
        active ++ detached = c :: rest ∧ active.length = n ∧
        bsslCbbFlushRevPure bufBs basePtr base.len base.cap detached.reverse = some curBuf ∧
        curBuf.length = base.cap.toNat ∧
        (CbbHeadMem cbbPtr (cbbChainNext active) kind ⋆ CbbChildChainMem basePtr active ⋆
          CbbChildChainDetached detached ⋆ Eq (base.At basePtr) ⋆ Eq (curBuf.At base.buf) ⋆ R) m'
    sym =>
      fsteps_nogrp; fcall hGetBase using hm0; fsteps_nogrp; ftactic =>
        refine wpRoInd_loop_group (ts := []) InvOut (fun JO n _ m' ihO hInvO => ?_)
          (fun JO hJO => by
            sym => fsteps; tactic =>
              exact hJO (c :: rest).length () m
                ⟨c :: rest, [], bufBs, List.append_nil _, rfl, rfl, hbufL, by
                  simp only [CbbChildChainDetached, sep_emp, cbbChainNext]; fperm hm0⟩)
      · tactic =>
          rename_i active detached curBuf happ hlenA hflDet hcurBufL hmO
          have hfitBuf : curBuf.length ≤ 2 ^ 64 := hcurBufL ▸ Nat.le_of_lt base.cap.isLt
          cases active with
          | nil =>
            simp only [List.nil_append] at happ; subst happ
            simp only [cbbChainNext, CbbChildChainMem, sep_emp] at hmO
            have hflAll : bsslCbbFlushChainPure bufBs basePtr base.len base.cap (c :: rest) =
                some curBuf := hflDet
            rw [hflAll] at hpost
            have hmO' : (cell64 cbbPtr 0#64 ⋆ CbbHeadTail cbbPtr kind ⋆
                CbbChildChainDetached (c :: rest) ⋆ Eq (base.At basePtr) ⋆
                Eq (curBuf.At base.buf) ⋆ R) m' := by
              rw [← CbbHeadMem_eq cbbPtr 0#64 kind]; fperm hmO
            exact (by
              sym => fsteps; tactic => rw [CbbHeadMem_eq cbbPtr 0#64 kind]; fperm hmO')
          | cons a aRest =>
            have hunfA : CbbChildChainMem basePtr (a :: aRest) =
                fun mx => a.ptr ≠ 0#64 ∧
                  (bsslCbbChildSlotRaw a.ptr (cbbChainNext aRest) a.isChild
                    (a.effBase basePtr) a.offset a.pendLen a.asn1 ⋆
                    CbbChildChainMem basePtr aRest) mx := rfl
            have haNz : a.ptr ≠ 0#64 := by
              have htmp : (CbbChildChainMem basePtr (a :: aRest) ⋆
                  (CbbHeadMem cbbPtr a.ptr kind ⋆ CbbChildChainDetached detached ⋆
                    Eq (base.At basePtr) ⋆ Eq (curBuf.At base.buf) ⋆ R)) m' := by
                simp only [cbbChainNext] at hmO; fperm hmO
              rw [hunfA] at htmp; exact (sep_pure_l.mp htmp).1
            have hmOHead : (cell64 cbbPtr a.ptr ⋆ CbbHeadTail cbbPtr kind ⋆
                CbbChildChainMem basePtr (a :: aRest) ⋆ CbbChildChainDetached detached ⋆
                Eq (base.At basePtr) ⋆ Eq (curBuf.At base.buf) ⋆ R) m' := by
              simp only [cbbChainNext] at hmO
              rw [← CbbHeadMem_eq cbbPtr a.ptr kind]; fperm hmO
            let InvW : Nat → Tup Val [i64, i64] → Mem 64 → Prop :=
              fun rLen (parPtr, curPtr, ()) mw =>
                mw = m' ∧
                ∃ (walked : List BsslCbbChildLink) (curL : BsslCbbChildLink)
                  (rem : List BsslCbbChildLink),
                  a :: aRest = walked ++ curL :: rem ∧ rem.length = rLen ∧
                  curPtr = curL.ptr ∧ parPtr = cbbWalkParentPtr cbbPtr walked
            exact (by
              sym =>
                fsteps_nogrp; ftactic =>
                  refine wpRoInd_loop_group (ts := [i64, i64]) InvW
                    (fun JW rLen (parPtr, curPtr, ()) mw ihW hW => ?_)
                    (fun JW hJW => by
                      sym => fsteps; tactic =>
                        exact hJW aRest.length (cbbPtr, a.ptr, ()) m'
                          ⟨rfl, [], a, aRest, rfl, rfl, rfl, rfl⟩)
                · tactic =>
                    rename_i hmw walked curL rem hspA hremL hcurP hparP
                    subst hmw hcurP hparP
                    have hmOF : (CbbHeadMem cbbPtr (cbbChainNext (a :: aRest)) kind ⋆
                        CbbChildChainMem basePtr (a :: aRest) ⋆
                        (CbbChildChainDetached detached ⋆ Eq (base.At basePtr) ⋆
                          Eq (curBuf.At base.buf) ⋆ R)) mw := by fperm hmO
                    have hld := cbb_walk_to_leaf_load ro hspA hmOF
                    cases rem with
                    | cons nextL rem' =>
                      have hnextNz : nextL.ptr ≠ 0#64 := hld.2 nextL rem' rfl
                      have hldN : loadVal (roLoadMem ro.mem mw) i64 curL.ptr = some nextL.ptr :=
                        hld.1
                      simp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
                        liftCmp, CmpOp.evalBits, i64]
                      refine ⟨nextL.ptr, hldN, ?_, ?_⟩
                      · intro _
                        refine ⟨nextL.ptr, hldN, ?_⟩
                        refine ihW rem'.length (curL.ptr, nextL.ptr, ()) mw
                          (by simp at hremL; omega)
                          ⟨rfl, walked ++ [curL], nextL, rem', ?_, rfl, rfl, ?_⟩
                        · rw [List.append_assoc]; exact hspA
                        · simp [cbbWalkParentPtr]
                      · intro hf; simp [hnextNz] at hf
                    | nil =>
                      have hld0 : loadVal (roLoadMem ro.mem mw) i64 curL.ptr = some 0#64 := hld.1
                      have hlf := cbb_leaf_focus (hspA ▸ hmOF)
                      have hcurNz := hlf.1
                      have hChainSplit :
                          bsslCbbFlushChainPure bufBs basePtr base.len base.cap (c :: rest) =
                            bsslCbbFlushRevPure curBuf basePtr base.len base.cap
                              (curL :: walked.reverse) := by
                        unfold bsslCbbFlushChainPure
                        rw [← happ, hspA, List.append_assoc, List.reverse_append,
                          List.reverse_append, List.reverse_singleton, List.append_assoc,
                          bsslCbbFlushRevPure_append, hflDet]
                        rfl
                      have mkErr : ∀ (curB : List UInt8) mE, curB.length = base.cap.toNat →
                          bsslCbbFlushOnePure curBuf basePtr base.len base.cap curL = none →
                          (cell64 (cbbWalkParentPtr cbbPtr walked) curL.ptr ⋆
                            bsslCbbChildSlotRaw curL.ptr 0#64 curL.isChild (curL.effBase basePtr)
                              curL.offset curL.pendLen curL.asn1 ⋆
                            CbbPopCtx cbbPtr basePtr kind walked ⋆
                            CbbChildChainDetached detached ⋆ Eq (base.At basePtr) ⋆
                            Eq (curB.At base.buf) ⋆ R) mE →
                          wpRoInd ro Γ Ψ Q X (Expr.call "cbb_on_error" (as := [i64]) (bs := [])
                            (Arg.var cbbPtr, ()) fun _ =>
                              Expr.ret (rs := [i32]) (Arg.imm 0#32, PUnit.unit)) mE := by
                        intro curB mE hL hOneNone hmE
                        have hAllNone :
                            bsslCbbFlushChainPure bufBs basePtr base.len base.cap (c :: rest) =
                              none := by
                          rw [hChainSplit]; simp [bsslCbbFlushRevPure, hOneNone]
                        rw [hAllNone] at hpost
                        have hmRest := cbb_leaf_restore
                          (F := CbbChildChainDetached detached ⋆ Eq (base.At basePtr) ⋆
                            Eq (curB.At base.buf) ⋆ R) hcurNz (by fperm hmE)
                        refine FC.Head.head_wpRoInd_call rfl (hOnErr _ mE _ X
                          ⟨kind, cbbChainNext (walked ++ [curL]),
                            CbbChildChainMem basePtr (walked ++ [curL]) ⋆
                              CbbChildChainDetached detached ⋆ Eq (curB.At base.buf) ⋆ R, ?_⟩)
                        dsimp only [vals, Arg.val]; rw [ite_eq_right hbZ]
                        refine ⟨base, by fperm hmRest, fun mErr hmErr => ?_⟩
                        sym => fsteps; tactic =>
                          refine hpost curB mErr hL ?_
                          have hsp : ((CbbChildChainMem basePtr (walked ++ [curL]) ⋆
                              CbbChildChainDetached detached) ⋆
                              (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq ((base.set_error 1#1).At basePtr) ⋆
                                Eq (curB.At base.buf) ⋆ R)) mErr := by fperm hmErr
                          have hfail := sep_mono
                            (CbbChildChainMem_detached_to_fail basePtr (walked ++ [curL]) detached)
                            hsp
                          have happW : (walked ++ [curL]) ++ detached = c :: rest := by
                            rw [← hspA]; exact happ
                          rw [happW] at hfail; fperm hfail
                      have hUnp : (cell64 (cbbWalkParentPtr cbbPtr walked) curL.ptr ⋆
                          cell64 curL.ptr 0#64 ⋆
                          cell (t := i8) (curL.ptr + 8#64) curL.isChild ⋆
                          region (curL.ptr + 9#64) 7 ⋆
                          Eq (({ base := curL.effBase basePtr, offset := curL.offset,
                                 pending_len_len := curL.pendLen,
                                 _bf_17 := curL.asn1.setWidth 8, _pad0 := 0#48 } :
                            cbb_child_st).At (curL.ptr + 16#64)) ⋆
                          region (curL.ptr + 40#64) 8 ⋆
                          CbbPopCtx cbbPtr basePtr kind walked ⋆
                          CbbChildChainDetached detached ⋆ Eq (base.At (kind.basePtr cbbPtr)) ⋆
                          Eq (curBuf.At base.buf) ⋆ R) mw := by
                        unfold bsslCbbChildSlotRaw at hlf; fperm hlf.2
                      have hAsn1Bit := cbbChild_asn1_bit (curL.effBase basePtr) curL.offset
                        curL.pendLen curL.asn1
                      have hpendNat : (curL.pendLen.setWidth 64).toNat = curL.pendLen.toNat := by
                        rw [BitVec.toNat_setWidth,
                          Nat.mod_eq_of_lt (Nat.lt_trans curL.pendLen.isLt (by decide))]
                      have hlenDec : walked.length < n := by
                        have hlenS := congrArg List.length hspA
                        simp only [List.length_cons, List.length_append] at hlenS hlenA; omega
                      have happ' : walked ++ curL :: detached = c :: rest := by
                        rw [← happ, hspA, List.append_assoc]; rfl
                      clear hmO hmOF hmOHead hlf
                      by_cases hvalid :
                          curL.isChild ≠ 0#8 ∧ curL.effBase basePtr = basePtr ∧ curL.asn1 = 0#1
                      · rcases hvalid with ⟨hisc, hbe, hasn0⟩
                        have hsext : BitVec.signExtend 32 curL.isChild ≠ 0#32 :=
                          fun h => hisc ((bv8_sext32_eq_zero_iff curL.isChild).mp h)
                        have hAsn0 : (BitVec.ofInt 32 (Int.ofBytes
                            (((cbb_child_st.mk (curL.effBase basePtr) curL.offset
                              curL.pendLen (curL.asn1.setWidth 8) 0#48).toBytes.drop 16).take
                                4)) >>> 8) &&& 1#32 = 0#32 := by
                          rw [hAsn1Bit, hasn0]; rfl
                        by_cases hcond :
                            curL.offset.toNat + curL.pendLen.toNat < 2 ^ 64 ∧
                            curL.offset.toNat + curL.pendLen.toNat ≤ base.len.toNat ∧
                            base.len.toNat ≤ base.cap.toNat
                        · obtain ⟨hnot1, hnot2, hcsNat⟩ := cbb_add_bv_ok (len := curL.offset)
                            (cap := base.len) (d := curL.pendLen.setWidth 64)
                            (by rw [hpendNat]; exact hcond.2.1)
                          rw [hpendNat] at hcsNat
                          have hnot3 : ¬ (base.cap < base.len) := by
                            rw [BitVec.lt_def]; exact Nat.not_lt.mpr hcond.2.2
                          let origLen :=
                            base.len.toNat - (curL.offset.toNat + curL.pendLen.toNat)
                          let InvB : Tup Val [i64, i64] → Mem 64 → Prop :=
                            fun (vLen, remB, ()) mB =>
                              remB.toNat ≤ curL.pendLen.toNat ∧
                              vLen.toNat = origLen / 256 ^ (curL.pendLen.toNat - remB.toNat) ∧
                              let bNow := curBuf.take (curL.offset.toNat + remB.toNat) ++
                                encodeBE (curL.pendLen.toNat - remB.toNat) origLen ++
                                curBuf.drop (curL.offset.toNat + curL.pendLen.toNat)
                              bNow.length = base.cap.toNat ∧
                              (cell64 (cbbWalkParentPtr cbbPtr walked) curL.ptr ⋆
                                cell64 curL.ptr 0#64 ⋆
                                cell (t := i8) (curL.ptr + 8#64) curL.isChild ⋆
                                region (curL.ptr + 9#64) 7 ⋆
                                Eq (({ base := curL.effBase basePtr, offset := curL.offset,
                                       pending_len_len := curL.pendLen,
                                       _bf_17 := curL.asn1.setWidth 8, _pad0 := 0#48 } :
                                  cbb_child_st).At (curL.ptr + 16#64)) ⋆
                                region (curL.ptr + 40#64) 8 ⋆
                                CbbPopCtx cbbPtr basePtr kind walked ⋆
                                CbbChildChainDetached detached ⋆
                                Eq (base.At (kind.basePtr cbbPtr)) ⋆
                                Eq (bNow.At base.buf) ⋆ R) mB
                          exact (by
                            sym =>
                              fsteps; ftactic =>
                                refine wpRoInd_loop_inv (ts := [i64, i64]) InvB
                                  (fun (_, remB, ()) _ => remB.toNat)
                                  (fun JB hJB => ?_) (fun JB (vLen, remB, ()) mB hInvB ihB => ?_)
                              · fsteps; tactic =>
                                  refine ⟨Nat.le_of_eq hpendNat, ?_, ?_, ?_⟩
                                  · simp only [hpendNat, Nat.sub_self, Nat.pow_zero,
                                      Nat.div_one, origLen]
                                    rw [BitVec.toNat_sub_of_le
                                      (by rw [BitVec.le_def, hcsNat]; exact hcond.2.1),
                                      hcsNat]
                                  · simp only [hpendNat, Nat.sub_self, encodeBE,
                                      List.append_nil, List.take_append_drop, hcurBufL]
                                  · simp only [hpendNat, Nat.sub_self, encodeBE,
                                      List.append_nil, List.take_append_drop]; framecalc
                              · ftactic => rename_i hremLe hvLenEq hbNowL hmB
                                fsteps
                                · tactic =>
                                    obtain ⟨_, hrm1, _⟩ := bv64_dec_pos ‹0#64 < remB›; omega
                                · tactic =>
                                    obtain ⟨hremPos, hrm1, hrm1'⟩ :=
                                      bv64_dec_pos ‹0#64 < remB›
                                    have hoffRm : (curL.offset + (remB - 1#64)).toNat =
                                        curL.offset.toNat + (remB.toNat - 1) := by
                                      rw [(cbb_add_bv_ok (len := curL.offset)
                                        (cap := base.len) (d := remB - 1#64)
                                        (by rw [hrm1']; omega)).2.2, hrm1']
                                    have hkSucc : curL.pendLen.toNat - (remB - 1).toNat =
                                        (curL.pendLen.toNat - remB.toNat) + 1 := by omega
                                    have hbyte : ((vLen &&& 0xff#64).setWidth 8).toNat =
                                        (origLen / 256 ^ (curL.pendLen.toNat - remB.toNat)) %
                                          256 := by
                                      have hb := bv_low_byte vLen (by decide)
                                      rwa [hvLenEq] at hb
                                    refine ⟨by rw [hrm1]; omega, ?_, ?_, ?_⟩
                                    · rw [hkSucc, BitVec.toNat_ushiftRight,
                                        Nat.shiftRight_eq_div_pow,
                                        show 2 ^ ((BitVec.signExtend 64
                                          (8 : BitVec 32)).toNat % 64) = 256 by decide,
                                        hvLenEq, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                                    · rw [List.length_append, List.length_append,
                                        List.length_take_of_le (by omega),
                                        encodeBE_length, List.length_drop]; omega
                                    · refine sep_eq_target1 (by framecalc) ?_
                                      fold_pk
                                      rw [hoffRm, toBytes_1_bv8, hbyte, hkSucc, hrm1]
                                      have hPre :
                                          (curBuf.take (curL.offset.toNat + remB.toNat)).length
                                            = curL.offset.toNat + remB.toNat :=
                                        List.length_take_of_le (by omega)
                                      have htk : List.take
                                          (curL.offset.toNat + (remB.toNat - 1))
                                          (curBuf.take (curL.offset.toNat + remB.toNat) ++
                                          encodeBE (curL.pendLen.toNat - remB.toNat) origLen ++
                                          curBuf.drop (curL.offset.toNat + curL.pendLen.toNat))
                                          = curBuf.take
                                              (curL.offset.toNat + (remB.toNat - 1)) := by
                                        rw [List.append_assoc,
                                          List.take_append_of_le_length (by omega),
                                          List.take_take, Nat.min_eq_left (by omega)]
                                      have hdp : List.drop
                                          (curL.offset.toNat + (remB.toNat - 1) + 1)
                                          (curBuf.take (curL.offset.toNat + remB.toNat) ++
                                          encodeBE (curL.pendLen.toNat - remB.toNat) origLen ++
                                          curBuf.drop (curL.offset.toNat + curL.pendLen.toNat))
                                          = encodeBE (curL.pendLen.toNat - remB.toNat) origLen
                                              ++ curBuf.drop
                                                (curL.offset.toNat + curL.pendLen.toNat) := by
                                        rw [show curL.offset.toNat + (remB.toNat - 1) + 1 =
                                          curL.offset.toNat + remB.toNat by omega,
                                          List.append_assoc, List.drop_left' hPre]
                                      rw [htk, hdp, ← encodeBE_cons_step]
                                      simp only [List.append_assoc, List.cons_append,
                                        List.nil_append]
                                · tactic =>
                                    have hrem0 : remB.toNat = 0 := by
                                      have hnp : ¬ (0 < remB.toNat) := ‹¬ (0#64 < remB)›
                                      omega
                                    simp only [hrem0, Nat.add_zero, Nat.sub_zero]
                                      at hvLenEq hbNowL hmB
                                    have hgePow : ¬ (origLen < 256 ^ curL.pendLen.toNat) := by
                                      intro hlt; apply hc; apply BitVec.eq_of_toNat_eq
                                      rw [hvLenEq, Nat.div_eq_of_lt hlt]; rfl
                                    have hOneNone :
                                        bsslCbbFlushOnePure curBuf basePtr base.len base.cap
                                          curL = none := by
                                      unfold bsslCbbFlushOnePure; dsimp only
                                      rw [ite_eq_left ⟨hisc, hbe, hasn0⟩, ite_eq_left hcond,
                                        ite_eq_right hgePow]
                                    exact mkErr _ mB hbNowL hOneNone (by
                                      unfold bsslCbbChildSlotRaw; fperm hmB)
                                · tactic =>
                                    rename_i mFin hmFin
                                    have hrem0 : remB.toNat = 0 := by
                                      have hnp : ¬ (0 < remB.toNat) := ‹¬ (0#64 < remB)›
                                      omega
                                    simp only [hrem0, Nat.add_zero, Nat.sub_zero]
                                      at hvLenEq hbNowL hmFin
                                    have hltPow : origLen < 256 ^ curL.pendLen.toNat := by
                                      have hv0 : vLen = 0#64 := Classical.not_not.mp hc
                                      have h0 : origLen / 256 ^ curL.pendLen.toNat = 0 := by
                                        rw [← hvLenEq, hv0]; rfl
                                      exact (Nat.div_eq_zero_iff.mp h0).resolve_left
                                        (Nat.ne_of_gt (Nat.pow_pos (by decide)))
                                    let curBuf' := curBuf.take curL.offset.toNat ++
                                      encodeBE curL.pendLen.toNat origLen ++
                                      curBuf.drop (curL.offset.toNat + curL.pendLen.toNat)
                                    have hOneSome :
                                        bsslCbbFlushOnePure curBuf basePtr base.len base.cap
                                          curL = some curBuf' := by
                                      unfold bsslCbbFlushOnePure; dsimp only
                                      rw [ite_eq_left ⟨hisc, hbe, hasn0⟩, ite_eq_left hcond,
                                        ite_eq_left hltPow]
                                    have hDet' : bsslCbbFlushRevPure bufBs basePtr base.len
                                        base.cap (curL :: detached).reverse = some curBuf' := by
                                      rw [List.reverse_cons, bsslCbbFlushRevPure_append,
                                        hflDet]
                                      simp [bsslCbbFlushRevPure, hOneSome]
                                    refine ihO walked.length () mFin hlenDec
                                      ⟨walked, curL :: detached, curBuf', happ', rfl,
                                        hDet', hbNowL, ?_⟩
                                    have hdet := cbb_leaf_detach (cbbPtr := cbbPtr)
                                      (basePtr := basePtr) (kind := kind) (walked := walked)
                                      (m := mFin)
                                      (F := CbbChildChainDetached (curL :: detached) ⋆
                                        Eq (base.At basePtr) ⋆ Eq (curBuf'.At base.buf) ⋆ R)
                                      (by
                                        unfold CbbChildChainDetached bsslCbbChildSlotRaw
                                        dsimp only [curBuf', basePtr]
                                        framecalc using hmFin)
                                    fperm hdet)
                        · have hOneNone :
                              bsslCbbFlushOnePure curBuf basePtr base.len base.cap curL =
                                none := by
                            unfold bsslCbbFlushOnePure; dsimp only
                            rw [ite_eq_left ⟨hisc, hbe, hasn0⟩, ite_eq_right hcond]
                          have hdoErr := mkErr curBuf mw hcurBufL hOneNone (by
                            unfold bsslCbbChildSlotRaw; fperm hUnp)
                          by_cases h1 : curL.offset + curL.pendLen.setWidth 64 < curL.offset
                          · exact (by sym => fsteps; ftactic => exact hdoErr)
                          · by_cases h2 :
                                base.len < curL.offset + curL.pendLen.setWidth 64
                            · exact (by sym => fsteps; ftactic => exact hdoErr)
                            · have h3 : base.cap < base.len := by
                                by_cases hle :
                                    curL.offset.toNat + curL.pendLen.toNat ≤ base.len.toNat
                                · have := base.len.isLt; rw [BitVec.lt_def]; omega
                                · exact False.elim (h2 (cbb_add_bv_err (by rwa [hpendNat]) h1))
                              exact (by sym => fsteps; ftactic => exact hdoErr)
                      · have hOneNone :
                            bsslCbbFlushOnePure curBuf basePtr base.len base.cap curL = none := by
                          unfold bsslCbbFlushOnePure; dsimp only; rw [ite_eq_right hvalid]
                        have hdoErr := mkErr curBuf mw hcurBufL hOneNone (by
                          unfold bsslCbbChildSlotRaw; fperm hUnp)
                        by_cases hisc : curL.isChild = 0#8
                        · rw [hisc] at hUnp
                          exact (by sym => fsteps; ftactic => exact hdoErr)
                        · have hsext : BitVec.signExtend 32 curL.isChild ≠ 0#32 :=
                            fun h => hisc ((bv8_sext32_eq_zero_iff curL.isChild).mp h)
                          by_cases hbe : curL.effBase basePtr ≠ basePtr
                          · exact (by sym => fsteps; ftactic => exact hdoErr)
                          · have hbeEq : curL.effBase basePtr = basePtr :=
                              Classical.not_not.mp hbe
                            have hasnNe : curL.asn1 ≠ 0#1 :=
                              fun h => hvalid ⟨hisc, hbeEq, h⟩
                            have hAsnNe32 : (BitVec.ofInt 32 (Int.ofBytes
                                (((cbb_child_st.mk (curL.effBase basePtr) curL.offset
                                  curL.pendLen (curL.asn1.setWidth 8) 0#48).toBytes.drop
                                    16).take 4)) >>> 8) &&& 1#32 ≠ 0#32 := by
                              rw [hAsn1Bit]
                              exact fun h => hasnNe ((cbbChild_asn1_zero_iff curL.asn1).mp h)
                            exact (by sym => fsteps; ftactic => exact hdoErr))

/-- Non-vacuous witness: `bssl_cbb_flush` backpatches a 2-byte big-endian child length prefix
`0x0003` over `[0, 0, 0xca, 0xfe, 0xba]` -> `[0x00, 0x03, 0xca, 0xfe, 0xba]`. -/
public theorem bssl_cbb_flush_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec)
    (hOnErr : Γ.Has "cbb_on_error" bsslCbbOnErrorSpec) (m : Mem 64)
    (hm : (bsslCbbRootHdr 0x10000#64 0x20000#64 ⋆
      bsslCbbChildSlot 0x20000#64 0#64 0x10010#64 0#64 2#8 ⋆
      Eq (({ buf := 0x30000#64, len := 5#64, cap := 5#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).At 0x10010#64) ⋆
      Eq (([0x00, 0x00, 0xca, 0xfe, 0xba] : List UInt8).At 0x30000#64)) m) :
    Func.wpRoInd ro Γ Ψ bssl_cbb_flush_body (0x10000#64, ()) m
      (fun r m' => r.1 = 1#32 ∧
        (bsslCbbRootHdr 0x10000#64 0#64 ⋆
          bsslCbbChildSlot 0x20000#64 0#64 0#64 0#64 2#8 ⋆
          Eq (({ buf := 0x30000#64, len := 5#64, cap := 5#64, _bf_24 := 0#32, _pad0 := 0#32 } :
            cbb_buffer_st).At 0x10010#64) ⋆
          Eq (([0x00, 0x03, 0xca, 0xfe, 0xba] : List UInt8).At 0x30000#64)) m')
      (fun _ _ _ _ => False) := by
  refine bssl_cbb_flush_wp ro Γ Ψ hGetBase hOnErr _ _ _ _ ?_
  rw [bsslCbbFlushSpec, ite_eq_right (by decide)]
  let c0 : BsslCbbChildLink := { ptr := 0x20000#64, offset := 0#64, pendLen := 2#8 }
  refine ⟨.root, [c0], emp, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨{ buf := 0x30000#64, len := 5#64, cap := 5#64, _bf_24 := 0#32, _pad0 := 0#32 }, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨[0x00, 0x00, 0xca, 0xfe, 0xba], rfl, ?_, ?_⟩
  · have h1 : (CbbChildChainMem (0x10000#64 + 16#64) [c0] ⋆
        (bsslCbbRootHdr 0x10000#64 0x20000#64 ⋆
          Eq (({ buf := 0x30000#64, len := 5#64, cap := 5#64, _bf_24 := 0#32, _pad0 := 0#32 } :
            cbb_buffer_st).At (0x10000#64 + 16#64)) ⋆
          Eq (([0x00, 0x00, 0xca, 0xfe, 0xba] : List UInt8).At 0x30000#64))) m := by
      simp only [CbbChildChainMem, cbbChainNext, sep_emp, c0, BsslCbbChildLink.effBase,
        Option.getD_none]
      exact sep_pure_l.mpr ⟨by decide, by unfold bsslCbbChildSlot at hm; fperm hm⟩
    simp only [CbbHeadMem, CbbKind.basePtr, c0, sep_emp]; fperm h1
  · have hfl : bsslCbbFlushChainPure [0x00, 0x00, 0xca, 0xfe, 0xba] 0x10010#64 5#64 5#64 [c0] =
        some [0x00, 0x03, 0xca, 0xfe, 0xba] := by decide
    dsimp only [CbbKind.basePtr]
    rw [show (0x10000#64 + 16#64 : BitVec 64) = 0x10010#64 from rfl, hfl]
    intro m' hm'
    refine ⟨rfl, ?_⟩
    simp only [CbbHeadMem, CbbChildChainDetached, c0, sep_emp] at hm'
    unfold bsslCbbChildSlot; fperm hm'

#assert_std3 bssl_cbb_flush_wp
#assert_std3 bssl_cbb_flush_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
