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
# FrameCalc V2.9 Functional Proof for `bssl_cbb_discard_child`

Proves `bssl_cbb_discard_child_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbDiscardChildSpec`
(root or child `CBB`, arbitrary-depth `CbbChildChainMem` rewinding `base.len := c.offset` when
`c.isChild ≠ 0` and detaching all descendants without touching `base.buf`).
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

private theorem discard_outer_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {cbbPtr : BitVec 64} {kind : CbbKind} {c : BsslCbbChildLink}
    {rest : List BsslCbbChildLink} {base' : cbb_buffer_st}
    {R : Mem 64 → Prop} {Q : Post []} {X : XPost} {m1 : Mem 64}
    (hm1 : (CbbHeadMem cbbPtr c.ptr kind ⋆ CbbChildChainMem (kind.basePtr cbbPtr) (c :: rest) ⋆
      Eq (base'.At (kind.basePtr cbbPtr)) ⋆ R) m1)
    (hQ : ∀ m', (CbbHeadMem cbbPtr 0#64 kind ⋆
      CbbChildChainDiscarded (kind.basePtr cbbPtr) (c :: rest) ⋆
      Eq (base'.At (kind.basePtr cbbPtr)) ⋆ R) m' → Q () m') :
    wpRoInd ro Γ Ψ Q X
      (Expr.group (sig := [[]])
        (fun Js => Blocks.cons (fun _ =>
          Expr.load i64 (Arg.var cbbPtr) fun ld =>
          Expr.let_ (op2 (.ne i64) (Arg.var ld) (Arg.imm 0#64)) fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (Expr.load i64 (Arg.var cbbPtr) fun ld2 =>
              Expr.group (sig := [[i64, i64]])
                (fun Js1 => Blocks.cons (fun p =>
                  Expr.load i64 (Arg.var p.snd.fst) fun ld3 =>
                  Expr.let_ (op2 (.ne i64) (Arg.var ld3) (Arg.imm 0#64)) fun p2 =>
                  Expr.jnz (Arg.var p2.fst)
                    (Expr.load i64 (Arg.var p.snd.fst) fun ld4 =>
                      Expr.jump Js1.fst (Arg.var p.snd.fst, Arg.var ld4, ()))
                    (Expr.group (sig := [[]])
                      (fun _ => Blocks.cons (fun _ =>
                        Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p.fst) (Expr.jump Js.fst ()))
                        Blocks.nil)
                      fun Js2 =>
                        Expr.let_ (op2 (.add i64) (Arg.var p.snd.fst) (Arg.imm 8#64)) fun p3 =>
                        Expr.load i8 (Arg.var p3.fst) fun ld5 =>
                        Expr.let_ (op1 (.sext 8 32) (Arg.var ld5)) fun p4 =>
                        Expr.let_ (op2 (.ne i32) (Arg.var p4.fst) (Arg.imm 0#32)) fun p5 =>
                        Expr.jnz (Arg.var p5.fst)
                          (Expr.let_ (op2 (.add i64) (Arg.var p.snd.fst) (Arg.imm 16#64)) fun p6 =>
                            Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p6.fst)
                              (Expr.jump Js2.fst ()))
                          (Expr.jump Js2.fst ())))
                  Blocks.nil)
                fun Js1 => Expr.jump Js1.fst (Arg.var cbbPtr, Arg.var ld2, ()))
            (Expr.ret ()))
          Blocks.nil)
        fun Js => Expr.jump Js.fst ()) m1 := by
  let basePtr := kind.basePtr cbbPtr
  let InvOut : Nat → Tup Val [] → Mem 64 → Prop := fun n _ m' =>
    ∃ (active discarded : List BsslCbbChildLink),
      active ++ discarded = c :: rest ∧ active.length = n ∧
      (CbbHeadMem cbbPtr (cbbChainNext active) kind ⋆ CbbChildChainMem basePtr active ⋆
        CbbChildChainDiscarded basePtr discarded ⋆ Eq (base'.At basePtr) ⋆ R) m'
  refine wpRoInd_loop_group (ts := []) InvOut (fun JO n _ m' ihO hInvO => ?_)
    (fun JO hJO => by
      sym => fsteps; tactic =>
        exact hJO (c :: rest).length () m1 ⟨c :: rest, [], List.append_nil _, rfl, by
          simp only [CbbChildChainDiscarded, sep_emp, cbbChainNext]; fperm hm1⟩)
  rcases hInvO with ⟨active, discarded, happ, hlenA, hmO⟩
  cases active with
  | nil =>
    simp only [List.nil_append] at happ; subst happ
    simp only [cbbChainNext, CbbChildChainMem, sep_emp] at hmO
    have hmO' : (cell64 cbbPtr 0#64 ⋆ CbbHeadTail cbbPtr kind ⋆
        CbbChildChainDiscarded basePtr (c :: rest) ⋆ Eq (base'.At basePtr) ⋆ R) m' := by
      rw [← CbbHeadMem_eq cbbPtr 0#64 kind]; fperm hmO
    sym => fsteps; tactic => rw [CbbHeadMem_eq cbbPtr 0#64 kind]; fperm hmO'
  | cons a aRest =>
    have hunfA : CbbChildChainMem basePtr (a :: aRest) =
        fun mx => a.ptr ≠ 0#64 ∧
          (bsslCbbChildSlotRaw a.ptr (cbbChainNext aRest) a.isChild (a.effBase basePtr)
            a.offset a.pendLen a.asn1 ⋆ CbbChildChainMem basePtr aRest) mx := rfl
    have haNz : a.ptr ≠ 0#64 := by
      have htmp : (CbbChildChainMem basePtr (a :: aRest) ⋆
          (CbbHeadMem cbbPtr a.ptr kind ⋆ CbbChildChainDiscarded basePtr discarded ⋆
            Eq (base'.At basePtr) ⋆ R)) m' := by simp only [cbbChainNext] at hmO; fperm hmO
      rw [hunfA] at htmp; exact (sep_pure_l.mp htmp).1
    have hmOHead : (cell64 cbbPtr a.ptr ⋆ CbbHeadTail cbbPtr kind ⋆
        CbbChildChainMem basePtr (a :: aRest) ⋆ CbbChildChainDiscarded basePtr discarded ⋆
        Eq (base'.At basePtr) ⋆ R) m' := by
      simp only [cbbChainNext] at hmO; rw [← CbbHeadMem_eq cbbPtr a.ptr kind]; fperm hmO
    let InvW : Nat → Tup Val [i64, i64] → Mem 64 → Prop :=
      fun rLen (parPtr, curPtr, ()) mw =>
        mw = m' ∧
        ∃ (walked : List BsslCbbChildLink) (curL : BsslCbbChildLink)
          (rem : List BsslCbbChildLink),
          a :: aRest = walked ++ curL :: rem ∧ rem.length = rLen ∧
          curPtr = curL.ptr ∧ parPtr = cbbWalkParentPtr cbbPtr walked
    sym =>
      fsteps_nogrp; ftactic =>
        refine wpRoInd_loop_group (ts := [i64, i64]) InvW
          (fun JW rLen (parPtr, curPtr, ()) mw ihW hW => ?_)
          (fun JW hJW => by
            sym => fsteps; tactic =>
              exact hJW aRest.length (cbbPtr, a.ptr, ()) m' ⟨rfl, [], a, aRest, rfl, rfl, rfl, rfl⟩)
      · tactic =>
          rename_i hmw walked curL rem hspA hremL hcurP hparP
          subst hmw hcurP hparP
          have hmOF : (CbbHeadMem cbbPtr (cbbChainNext (a :: aRest)) kind ⋆
              CbbChildChainMem basePtr (a :: aRest) ⋆
              (CbbChildChainDiscarded basePtr discarded ⋆ Eq (base'.At basePtr) ⋆ R)) mw := by
            fperm hmO
          have hld := cbb_walk_to_leaf_load ro hspA hmOF
          cases rem with
          | nil =>
            have hlf := cbb_leaf_focus (hspA ▸ hmOF)
            have hmF : (cell64 (cbbWalkParentPtr cbbPtr walked) curL.ptr ⋆
                cell64 curL.ptr 0#64 ⋆
                cell (t := i8) (curL.ptr + 8#64) curL.isChild ⋆
                region (curL.ptr + 9#64) 7 ⋆
                Eq (({ base := curL.effBase basePtr, offset := curL.offset,
                       pending_len_len := curL.pendLen,
                       _bf_17 := curL.asn1.setWidth 8, _pad0 := 0#48 } :
                  cbb_child_st).At (curL.ptr + 16#64)) ⋆
                region (curL.ptr + 40#64) 8 ⋆
                CbbPopCtx cbbPtr basePtr kind walked ⋆
                CbbChildChainDiscarded basePtr discarded ⋆
                Eq (base'.At basePtr) ⋆ R) mw := by
              unfold bsslCbbChildSlotRaw at hlf; fperm hlf.2
            have hlenDec : walked.length < n := by
              have hlenS := congrArg List.length hspA
              simp only [List.length_cons, List.length_append] at hlenS hlenA; omega
            have happ' : walked ++ curL :: discarded = c :: rest := by
              rw [← happ, hspA, List.append_assoc]; rfl
            by_cases hisc : curL.isChild ≠ 0#8
            · have hsext : BitVec.signExtend 32 curL.isChild ≠ 0#32 :=
                fun h => hisc ((bv8_sext32_eq_zero_iff curL.isChild).mp h)
              exact (by
                sym => fsteps; tactic =>
                  rename_i mPop hmPop
                  refine ihO walked.length () mPop hlenDec
                    ⟨walked, curL :: discarded, happ', rfl, ?_⟩
                  have hdet := cbb_leaf_detach
                    (F := CbbChildChainDiscarded basePtr (curL :: discarded) ⋆
                      Eq (base'.At basePtr) ⋆ R)
                    (by
                      simp only [CbbChildChainDiscarded, ite_eq_left hisc, bsslCbbChildSlotRaw]
                      fperm hmPop)
                  fperm hdet)
            · have hisc0 : curL.isChild = 0#8 := Classical.not_not.mp hisc
              rw [hisc0] at hmF
              exact (by
                sym => fsteps; tactic =>
                  rename_i mPop hmPop
                  refine ihO walked.length () mPop hlenDec
                    ⟨walked, curL :: discarded, happ', rfl, ?_⟩
                  have hdet := cbb_leaf_detach
                    (F := CbbChildChainDiscarded basePtr (curL :: discarded) ⋆
                      Eq (base'.At basePtr) ⋆ R)
                    (by
                      simp only [CbbChildChainDiscarded, bsslCbbChildSlotRaw, hisc0]
                      fperm hmPop)
                  fperm hdet)
          | cons nextL rem' =>
            have hnextNz : nextL.ptr ≠ 0#64 := hld.2 nextL rem' rfl
            have hldN : loadVal (roLoadMem ro.mem mw) i64 curL.ptr = some nextL.ptr := hld.1
            simp only [Blocks.get, wpRoInd, Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp,
              CmpOp.evalBits, i64]
            refine ⟨nextL.ptr, hldN, ?_, ?_⟩
            · intro _
              refine ⟨nextL.ptr, hldN, ?_⟩
              refine ihW rem'.length (curL.ptr, nextL.ptr, ()) mw (by simp at hremL; omega)
                ⟨rfl, walked ++ [curL], nextL, rem', ?_, rfl, rfl, ?_⟩
              · rw [List.append_assoc]; exact hspA
              · simp [cbbWalkParentPtr]
            · intro hf; simp [hnextNz] at hf

set_option maxHeartbeats 400000 in
/-- `bssl_cbb_discard_child(cbb)` rewinds `base->len` to the outermost child's `offset` (when
`is_child ≠ 0`) and detaches arbitrary-depth descendant chains. -/
public theorem bssl_cbb_discard_child_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec) :
    ∀ a m Q X, bsslCbbDiscardChildSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_discard_child_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbb_discard_child_body
  by_cases hcNull : cbbPtr = 0#64
  · rw [bsslCbbDiscardChildSpec, ite_eq_left hcNull] at hspec; subst hcNull; sym => fsteps
  rw [bsslCbbDiscardChildSpec, ite_eq_right hcNull] at hspec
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
    rcases hbody with ⟨hm, hQ⟩
    sym =>
      fsteps; fcall hGetBase
      ftactic => rw [CbbHeadMem_eq cbbPtr 0#64 kind] at hm
      fsteps
  | cons c rest =>
    rcases hbody with ⟨hm0, hQ⟩
    let base' : cbb_buffer_st :=
      if c.isChild ≠ 0#8 then { base with len := c.offset } else base
    have hunfC : CbbChildChainMem basePtr (c :: rest) =
        fun m => c.ptr ≠ 0#64 ∧
          (bsslCbbChildSlotRaw c.ptr (cbbChainNext rest) c.isChild (c.effBase basePtr)
            c.offset c.pendLen c.asn1 ⋆ CbbChildChainMem basePtr rest) m := rfl
    have hpullC : (CbbChildChainMem basePtr (c :: rest) ⋆
        (CbbHeadMem cbbPtr c.ptr kind ⋆ Eq (base.At basePtr) ⋆ R)) m := by fperm hm0
    rw [hunfC] at hpullC
    obtain ⟨hcNz, hmC⟩ := sep_pure_l.mp hpullC
    clear hm0 hpullC
    by_cases hisc : c.isChild ≠ 0#8
    · have hsext : BitVec.signExtend 32 c.isChild ≠ 0#32 :=
        fun h => hisc ((bv8_sext32_eq_zero_iff c.isChild).mp h)
      sym =>
        fsteps_nogrp; fcall hGetBase using hmC
        ftactic =>
          have hmC' : (cell64 cbbPtr c.ptr ⋆ CbbHeadTail cbbPtr kind ⋆
              cell64 c.ptr (cbbChainNext rest) ⋆ cell (t := i8) (c.ptr + 8#64) c.isChild ⋆
              region (c.ptr + 9#64) 7 ⋆
              Eq (({ base := c.effBase basePtr, offset := c.offset, pending_len_len := c.pendLen,
                     _bf_17 := c.asn1.setWidth 8, _pad0 := 0#48 } : cbb_child_st).At
                (c.ptr + 16#64)) ⋆
              region (c.ptr + 40#64) 8 ⋆ CbbChildChainMem basePtr rest ⋆
              Eq (base.At basePtr) ⋆ R) m := by
            rw [← CbbHeadMem_eq cbbPtr c.ptr kind]; unfold bsslCbbChildSlotRaw at hmC; fperm hmC
          clear hmC
        fsteps_nogrp; tactic =>
          rename_i m1 hm1
          refine discard_outer_loop (c := c) (rest := rest) (base' := base') ?_ hQ
          have h1 : (CbbHeadMem cbbPtr c.ptr kind ⋆
              (bsslCbbChildSlotRaw c.ptr (cbbChainNext rest) c.isChild (c.effBase basePtr)
                c.offset c.pendLen c.asn1 ⋆ CbbChildChainMem basePtr rest) ⋆
              Eq (base'.At basePtr) ⋆ R) m1 := by
            rw [CbbHeadMem_eq cbbPtr c.ptr kind]
            unfold bsslCbbChildSlotRaw; dsimp only [base']; rw [ite_eq_left hisc]; fperm hm1
          have h2 : (CbbChildChainMem basePtr (c :: rest) ⋆
              (CbbHeadMem cbbPtr c.ptr kind ⋆ Eq (base'.At basePtr) ⋆ R)) m1 := by
            rw [hunfC]; exact sep_pure_l.mpr ⟨hcNz, by fperm h1⟩
          fperm h2
    · have hisc0 : c.isChild = 0#8 := Classical.not_not.mp hisc
      sym =>
        fsteps_nogrp; fcall hGetBase using hmC
        ftactic =>
          have hmC' : (cell64 cbbPtr c.ptr ⋆ CbbHeadTail cbbPtr kind ⋆
              cell64 c.ptr (cbbChainNext rest) ⋆ cell (t := i8) (c.ptr + 8#64) 0#8 ⋆
              region (c.ptr + 9#64) 7 ⋆
              Eq (({ base := c.effBase basePtr, offset := c.offset, pending_len_len := c.pendLen,
                     _bf_17 := c.asn1.setWidth 8, _pad0 := 0#48 } : cbb_child_st).At
                (c.ptr + 16#64)) ⋆
              region (c.ptr + 40#64) 8 ⋆ CbbChildChainMem basePtr rest ⋆
              Eq (base.At basePtr) ⋆ R) m := by
            rw [← CbbHeadMem_eq cbbPtr c.ptr kind]; unfold bsslCbbChildSlotRaw at hmC
            rw [hisc0] at hmC; fperm hmC
          clear hmC
        fsteps_nogrp; tactic =>
          refine discard_outer_loop (c := c) (rest := rest) (base' := base') ?_ hQ
          have h1 : (CbbHeadMem cbbPtr c.ptr kind ⋆
              (bsslCbbChildSlotRaw c.ptr (cbbChainNext rest) c.isChild (c.effBase basePtr)
                c.offset c.pendLen c.asn1 ⋆ CbbChildChainMem basePtr rest) ⋆
              Eq (base'.At basePtr) ⋆ R) m := by
            rw [CbbHeadMem_eq cbbPtr c.ptr kind]
            unfold bsslCbbChildSlotRaw; dsimp only [base']
            rw [ite_eq_right hisc, hisc0]; fperm hmC'
          have h2 : (CbbChildChainMem basePtr (c :: rest) ⋆
              (CbbHeadMem cbbPtr c.ptr kind ⋆ Eq (base'.At basePtr) ⋆ R)) m := by
            rw [hunfC]; exact sep_pure_l.mpr ⟨hcNz, by fperm h1⟩
          fperm h2

#assert_std3 bssl_cbb_discard_child_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
