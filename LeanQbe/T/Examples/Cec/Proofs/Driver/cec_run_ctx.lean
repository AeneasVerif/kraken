/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_run_ctx
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_empty_hints
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_exec_hint_op
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP proof of `cec_run_ctx` (`Proofs.Driver.cec_run_ctx`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Bitblast.Ref
open Std.ExtHashMap

private def rcCtxRest (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
    bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
    array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
    array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
    array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
    bytesMem s.dimacs_buf b.dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R

private theorem rc_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem rc_split_ctx {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hcx : cxPtr = s.work_base) (hm : (cecFullMem s b probBs hintsBs ⋆ R) m) :
    (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ rcCtxRest s b probBs hintsBs R) m := by
  unfold cecFullMem cecArenaMem at hm
  rw [← hcx, cecCtxMem_eq_At] at hm
  unfold rcCtxRest; exact rc_sep_of_eq hm (by ac_rfl)

private theorem rc_op_step {opI nOps : BitVec 32} (h : opI.toNat < nOps.toNat) :
    (opI + 1#32).toNat ≤ nOps.toNat ∧
      nOps.toNat - (opI + 1#32).toNat < nOps.toNat - opI.toNat := by
  have h1 : (opI + 1#32).toNat = opI.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) nOps.isLt)
  exact ⟨by omega, by omega⟩

private theorem cec_run_collapse_exit {s0 s' : CecCtxState} {b' : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng' : Aig} {outs : List (UInt32 × UInt32)}
    {R : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {m' : Mem 64}
    (hwb : s'.work_base = s0.work_base) (hwe : s'.work_end = s0.work_end)
    (hpp : s'.prob_ptr = s0.prob_ptr) (hhp : s'.hints_ptr = s0.hints_ptr)
    (_hle : s0.work_base.toNat ≤ s0.work_end.toNat)
    (hex' : CecExecInv s' b' probBs hintsBs orig ng' outs)
    (hm' : (cecFullMem s' b' probBs hintsBs ⋆ R) m')
    (res : BitVec 64)
    (hdom : res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64)
    (hacc : res = cecAccept64 → MiterEquiv ⟨orig, outs⟩)
    (hsat : res = cecSat64 → MiterNonEquiv ⟨orig, outs⟩)
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) m',
      workBs'.length = s0.work_end.toNat - s0.work_base.toNat →
      (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
      (res = cecAccept64 → MiterEquiv ⟨orig, outs⟩) →
      (res = cecSat64 → MiterNonEquiv ⟨orig, outs⟩) →
      (bytesMem s0.work_base workBs' ⋆ bytesMem s0.prob_ptr probBs ⋆
        bytesMem s0.hints_ptr hintsBs ⋆ R) m' →
      Q (res, ()) m') :
    Q (res, ()) m' := by
  dsimp only [cecFullMem] at hm'
  obtain ⟨workBs', hwl, hrm⟩ :
      ∃ workBs' : List UInt8,
        workBs'.length = s'.work_end.toNat - s'.work_base.toNat ∧
        (bytesMem s'.work_base workBs' ⋆
          (bytesMem s'.prob_ptr probBs ⋆ bytesMem s'.hints_ptr hintsBs ⋆ R)) m' :=
    cecArenaMem_collapse_toNat_frame hex'.1.1 (rc_sep_of_eq hm' (by ac_rfl))
  rw [hwb, hwe] at hwl
  rw [hwb, hpp, hhp] at hrm
  exact hQ res workBs' m' hwl hdom hacc hsat (rc_sep_of_eq hrm (by ac_rfl))

private theorem cec_run_ctx_loop_wp {Γ : Env}
    (hExec : ∀ xs m Q X, cecExecHintOpSpec xs m Q X →
      Γ "cec_exec_hint_op" [i64] [.bool] xs m Q X)
    {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hcx : cxPtr = s.work_base)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hle : s.work_base.toNat ≤ s.work_end.toNat)
    (hnEmp : ¬ hintsBs.isEmpty)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m)
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) m',
      workBs'.length = s.work_end.toNat - s.work_base.toNat →
      (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
      (res = cecAccept64 → MiterEquiv ⟨orig, outs⟩) →
      (res = cecSat64 → MiterNonEquiv ⟨orig, outs⟩) →
      (bytesMem s.work_base workBs' ⋆ bytesMem s.prob_ptr probBs ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m' →
      Q (res, ()) m') :
    wp Γ Q X
      (Expr.group (rs := [i64]) (sig := [[i32]])
        (fun Js => Blocks.cons (fun p_4 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var cxPtr, Arg.imm 200#64, ()) } fun p_5 =>
          Expr.load i32 (Arg.var p_5.fst) fun ld =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 .bool rfl,
              args := (Arg.var p_4.fst, Arg.var ld, ()) } fun p_6 =>
          Expr.jnz (Arg.var p_6.fst)
            (Expr.call (as := [i64]) (bs := [.bool]) "cec_exec_hint_op"
              (Arg.var cxPtr, ()) fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p_4.fst, Arg.imm 1#32, ()) } fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, ()))
                (Expr.ret (Arg.imm (t := i64) 0#64, ())))
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var cxPtr, Arg.imm 48#64, ()) } fun p_7 =>
              Expr.load i64 (Arg.var p_7.fst) fun ld =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var cxPtr, Arg.imm 56#64, ()) } fun p_8 =>
              Expr.load i64 (Arg.var p_8.fst) fun ld_2 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
                  args := (Arg.var ld, Arg.var ld_2, ()) } fun p_9 =>
              Expr.jnz (Arg.var p_9.fst)
                (Expr.ret (Arg.imm (t := i64) 0#64, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var cxPtr, Arg.imm 236#64, ()) } fun p_10 =>
                  Expr.load i32 (Arg.var p_10.fst) fun ld =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .ne i32 .bool rfl,
                      args := (Arg.var ld, Arg.imm 0#32, ()) } fun p_11 =>
                  Expr.jnz (Arg.var p_11.fst)
                    (Expr.ret (Arg.imm (t := i64) 10#64, ()))
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var cxPtr, Arg.imm 232#64, ()) } fun p =>
                      Expr.load i32 (Arg.var p.fst) fun ld =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp .ne i32 .bool rfl,
                          args := (Arg.var ld, Arg.imm 0#32, ()) } fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.ret (Arg.imm (t := i64) 20#64, ()))
                        (Expr.ret (Arg.imm (t := i64) 0#64, ())))))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0#32, ())) m := by
  let St := BitVec 32 × CecCtxState × CecBufs × Aig
  let proj : St → Tup Val [i32] := fun st => (st.1, ())
  let μ : St → Nat := fun st => s.n_ops.toNat - st.1.toNat
  let Inv : St → Mem 64 → Prop := fun st m' =>
    st.1.toNat ≤ s.n_ops.toNat ∧
    st.2.1.work_base = s.work_base ∧ st.2.1.work_end = s.work_end ∧
    st.2.1.prob_ptr = s.prob_ptr ∧ st.2.1.prob_end = s.prob_end ∧
    st.2.1.hints_ptr = s.hints_ptr ∧ st.2.1.hints_end = s.hints_end ∧
    st.2.1.n_ops = s.n_ops ∧
    CecExecInv st.2.1 st.2.2.1 probBs hintsBs orig st.2.2.2 outs ∧
    (cecFullMem st.2.1 st.2.2.1 probBs hintsBs ⋆ R) m'
  apply wp_while_state proj μ Inv
  · intro J hJ
    sym =>
      fsteps
      ftactic =>
        exact hJ (0#32, s, b, ng) m
          ⟨Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hex, hm⟩
  · intro J ⟨opI, sI, bI, ngI⟩ mI ⟨hiLe, hwbI, hweI, hppI, hpeI, hhpI, hheI, hnopsI, hexI, hmI⟩
      hStep
    dsimp only [Blocks.get, proj]
    have hmLoad := rc_split_ctx (hcx.trans hwbI.symm) hmI
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hiLt : opI.toNat < s.n_ops.toNat := hnopsI ▸ ‹opI.toNat < sI.n_ops.toNat›
          apply wp_call_of_spec
          apply hExec
          simp only [vals, Arg.val]
          refine ⟨sI, bI, probBs, hintsBs, orig, ngI, outs, R,
            by rw [hcx, hwbI], hexI, hnEmp, hmI, ?_⟩
          intro ok s' b' ng' m' hex' hfields' hm'
          have ⟨hi1Le, hiDec⟩ := rc_op_step hiLt
          sym =>
            fsteps_nogrp
            · ftactic =>
                apply hStep (opI + 1#32, s', b', ng') m' hiDec
                exact ⟨hi1Le,
                  by rw [hfields'.1, hwbI], by rw [hfields'.2.1, hweI],
                  by rw [hfields'.2.2.1, hppI], by rw [hfields'.2.2.2.1, hpeI],
                  by rw [hfields'.2.2.2.2.1, hhpI],
                  by rw [hfields'.2.2.2.2.2.1, hheI],
                  by rw [hfields'.2.2.2.2.2.2, hnopsI], hex', hm'⟩
            · ftactic =>
                exact cec_run_collapse_exit (by rw [hfields'.1, hwbI])
                  (by rw [hfields'.2.1, hweI]) (by rw [hfields'.2.2.1, hppI])
                  (by rw [hfields'.2.2.2.2.1, hhpI]) hle hex' hm' cecReject64
                  (Or.inr (Or.inr rfl)) (fun h => by cases h)
                  (fun h => by cases h) hQ
      · ftactic =>
          exact cec_run_collapse_exit hwbI hweI hppI hhpI hle hexI hmI cecReject64
            (Or.inr (Or.inr rfl)) (fun h => by cases h) (fun h => by cases h) hQ
      · ftactic =>
          have hcfNz : sI.cex_found ≠ 0#32 := by assumption
          exact cec_run_collapse_exit hwbI hweI hppI hhpI hle hexI hmI cecSat64
            (Or.inr (Or.inl rfl)) (fun h => by cases h)
            (fun _ => hexI.2.2.2.2.2.2.1 hcfNz) hQ
      · ftactic =>
          have hooNz : sI.out_ok ≠ 0#32 := by assumption
          exact cec_run_collapse_exit hwbI hweI hppI hhpI hle hexI hmI cecAccept64
            (Or.inl rfl) (fun _ => hexI.2.2.2.2.2.1 hooNz)
            (fun h => by cases h) hQ
      · ftactic =>
          exact cec_run_collapse_exit hwbI hweI hppI hhpI hle hexI hmI cecReject64
            (Or.inr (Or.inr rfl)) (fun h => by cases h) (fun h => by cases h) hQ

/-- WP soundness proof for `cec_run_ctx`. -/
public theorem cec_run_ctx_wp (Γ : Env)
    (hExec : ∀ xs m Q X, cecExecHintOpSpec xs m Q X →
      Γ "cec_exec_hint_op" [i64] [.bool] xs m Q X)
    (hEmpty : ∀ xs m Q X, cecCheckEmptyHintsSpec xs m Q X →
      Γ "cec_check_empty_hints" [i64] [.bool] xs m Q X) :
    ∀ xs m Q X, cecRunCtxSpec xs m Q X →
      Func.wp Γ cec_run_ctx_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X
    ⟨s, b, probBs, hintsBs, orig, ng, outs, R, hcx, hex, hle, hm, hQ⟩
  have hmLoad := rc_split_ctx hcx hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec
        apply hEmpty
        simp only [vals, Arg.val]
        refine ⟨s, b, probBs, hintsBs, orig, ng, outs, R, hcx, hex, hm, ?_⟩
        intro ok s1 b1 ng1 m1 hex1 hwb1 hwe1 hpp1 hhp1 htrue1 hm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact cec_run_collapse_exit hwb1 hwe1 hpp1 hhp1 hle hex1 hm1
                cecAccept64 (Or.inl rfl) (fun _ => (htrue1 (by assumption)).2)
                (fun h => by cases h) hQ
          · ftactic =>
              exact cec_run_collapse_exit hwb1 hwe1 hpp1 hhp1 hle hex1 hm1
                cecReject64 (Or.inr (Or.inr rfl)) (fun h => by cases h)
                (fun h => by cases h) hQ
    · ftactic =>
        have hne : s.hints_ptr ≠ s.hints_end := by assumption
        have hnEmp : ¬ hintsBs.isEmpty := by
          intro hemp
          have hh := hex.2.2.2.2.1
          simp only [hemp, ↓reduceIte] at hh
          rw [hh.1, hh.2] at hne
          exact hne rfl
        exact cec_run_ctx_loop_wp hExec hcx hex hle hnEmp hm hQ

end LeanQbe.T.Examples.Cec.Proofs.Driver
