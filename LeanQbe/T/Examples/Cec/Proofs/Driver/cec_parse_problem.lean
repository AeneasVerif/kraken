/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_problem
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_next_u32
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_compute_layout
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_init_tables
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_gates
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_outs
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Driver.ParseProblemHelpers
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# FrameCalc WP proof of `cec_parse_problem` (`Proofs.Driver.cec_parse_problem`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Bitblast.Ref


private theorem pp_cap_eq {wb we len : Nat} (h : wb + cecCtxBytesNat + len = we) :
    cecCtxBytesNat + len = we - wb := by omega

private theorem pp_orig_max {nPi nGates : BitVec 32} (hnPiLt : nPi.toNat < cecMaxNodesNat - 1)
    (hlt : decide ((67108864#32 - 1#32 - nPi).toNat ≤ nGates.toNat) = false) :
    nPi.toNat + 1 + nGates.toNat < cecMaxNodesNat := by
  have hlt2 := of_decide_eq_false hlt
  unfold cecMaxNodesNat at hnPiLt ⊢; wnf_omega

private theorem pp_out_bd {nOut : BitVec 32} (hnz : decide (nOut = 0#32) = false)
    (hle : decide ((1048576#32).toNat < nOut.toNat) = false) :
    1 ≤ nOut.toNat ∧ nOut.toNat ≤ cecMaxOutNat := by
  have hnz2 := of_decide_eq_false hnz
  have hle2 := of_decide_eq_false hle
  unfold cecMaxOutNat; wnf_omega

private theorem pp_newcap_facts {nPi nGates nOut : BitVec 32}
    (horigMax : nPi.toNat + 1 + nGates.toNat < cecMaxNodesNat)
    (houtBd : 1 ≤ nOut.toNat ∧ nOut.toNat ≤ cecMaxOutNat) :
    let origLen := nPi + 1#32 + nGates
    let newCap := (origLen + 4#32 * nOut + 1#32) &&& 4294967294#32
    nPi.toNat + 1 + nGates.toNat = origLen.toNat ∧
    ((origLen.toNat + 4 * nOut.toNat + 1) / 2) * 2 = newCap.toNat ∧
    newCap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat := by
  intro origLen newCap
  have horigSum : nPi.toNat + 1 + nGates.toNat = origLen.toNat := by
    dsimp only [origLen]; unfold cecMaxNodesNat at horigMax; wnf_omega
  have hncNat : (origLen + 4#32 * nOut + 1#32).toNat =
      origLen.toNat + 4 * nOut.toNat + 1 := by
    unfold cecMaxNodesNat cecMaxOutNat at *; wnf_omega
  have hncAlign : ((origLen.toNat + 4 * nOut.toNat + 1) / 2) * 2 = newCap.toNat := by
    dsimp only [newCap]
    rw [show (4294967294#32 : BitVec 32) = 0xFFFFFFFE#32 from rfl, bv32_align2_toNat, hncNat]
  have hncBd : newCap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat := by
    rw [← hncAlign]; unfold cecMaxNodesNat cecMaxOutNat at *; omega
  exact ⟨horigSum, hncAlign, hncBd⟩

private theorem pp_npi_lt {nPi : BitVec 32}
    (hnot : ¬ (67108864#32 - 1#32 : BitVec 32).toNat ≤ nPi.toNat) :
    nPi.toNat < cecMaxNodesNat - 1 := by
  unfold cecMaxNodesNat; wnf_omega

private theorem wp_parse_hdr_tail {Γ : Env}
    (hNext : ∀ xs m Q X, cecNextU32Spec xs m Q X →
      Γ "cec_next_u32" [i64] [.bool, i32] xs m Q X)
    (hLay : ∀ xs m Q X, cecComputeLayoutSpec xs m Q X →
      Γ "cec_compute_layout" [i64] [.bool] xs m Q X)
    (hTab : ∀ xs m Q X, cecInitTablesSpec xs m Q X →
      Γ "cec_init_tables" [i64] [] xs m Q X)
    (hGates : ∀ xs m Q X, cecParseGatesSpec xs m Q X →
      Γ "cec_parse_gates" [i64] [.bool] xs m Q X)
    (hOuts : ∀ xs m Q X, cecParseOutsSpec xs m Q X →
      Γ "cec_parse_outs" [i64] [.bool] xs m Q X)
    {cxPtr : BitVec 64} {s : CecCtxState} {tailBs probBs : List UInt8}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b : CecBufs) m',
      (ok = true →
        s' = { s with pos_ptr := s'.pos_ptr, orig_aig := s'.orig_aig,
                      new_aig := s'.new_aig, subst := s'.subst, ht := s'.ht,
                      out_pairs := s'.out_pairs, node_to_local := s'.node_to_local,
                      local_to_node := s'.local_to_node, cone_buf := s'.cone_buf,
                      lits_buf := s'.lits_buf, dimacs_buf := s'.dimacs_buf,
                      sub_work := s'.sub_work, n_pi := s'.n_pi, n_gates := s'.n_gates,
                      orig_len := s'.orig_len, n_out := s'.n_out,
                      cur := s'.cur, new_len := s'.new_len,
                      new_cap := s'.new_cap, ht_cap := s'.ht_cap,
                      dimacs_cap := s'.dimacs_cap,
                      out_ok := 0#32, cex_found := 0#32 } ∧
        ∃ (orig ng : Aig) (outs : List (UInt32 × UInt32)),
          CecModelInv s' b orig ng outs ∧
          SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s'.cur.toNat ∧
          parseCecProb probBs = some ⟨orig, outs⟩ ∧
          s'.orig_len.toNat ≤ s'.new_cap.toNat ∧
          (cecArenaMem s' b ⋆ bytesMem s.prob_ptr probBs ⋆ R) m') →
      (ok = false →
        s'.work_base = s.work_base ∧ s'.work_end = s.work_end ∧
        s'.prob_ptr = s.prob_ptr ∧ s'.prob_end = s.prob_end ∧
        s'.hints_ptr = s.hints_ptr ∧ s'.hints_end = s.hints_end ∧
        ∃ rawWork : List UInt8,
          rawWork.length = s.work_end.toNat - s.work_base.toNat ∧
          (bytesMem s.work_base rawWork ⋆ bytesMem s.prob_ptr probBs ⋆ R) m') →
      Q (ok, ()) m')
    (hcx : cxPtr = s.work_base) (hwb8 : s.work_base.toNat % 8 = 0)
    (htailLen : s.work_base.toNat + cecCtxBytesNat + tailBs.length = s.work_end.toNat)
    (hk0 : s.kitten_ok = 0#32)
    (hpend : s.prob_end.toNat = s.prob_ptr.toNat + probBs.length)
    (h12 : 12 ≤ probBs.length)
    (hmagic : (rd32At probBs 0).toBitVec = 843269443#32)
    (hver : (rd32At probBs 4).toBitVec = 2#32)
    (nPi : BitVec 32) (hnPiEq : nPi = (rd32At probBs 8).toBitVec)
    (hnPiLt : nPi.toNat < cecMaxNodesNat - 1)
    (hm3 : (cecCtxMem cxPtr { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 12 } ⋆
      bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
      bytesMem s.prob_ptr probBs ⋆ R) m3) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64]) (bs := [.bool, i32])
        "cec_next_u32" (Arg.var cxPtr, ()) fun p_3 =>
        Expr.jnz (Arg.var p_3.fst)
          (Expr.let_
            { sig := [i32, i32], code := OpCode.sub i32,
              args := (Arg.imm 67108864#32, Arg.imm 1#32, ()) }
            fun p_4 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.sub i32,
                args := (Arg.var p_4.fst, Arg.var nPi, ()) }
              fun p_5 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .uge i32 .bool rfl,
                  args := (Arg.var p_3.snd.fst, Arg.var p_5.fst, ()) }
                fun p_6 =>
                Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm (t := .bool) false, ()))
                  (Expr.call (rs := [.bool]) (as := [i64]) (bs := [.bool, i32])
                    "cec_next_u32" (Arg.var cxPtr, ()) fun p_7 =>
                    Expr.jnz (Arg.var p_7.fst)
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp .eq i32 .bool rfl,
                          args := (Arg.var p_7.snd.fst, Arg.imm 0#32, ()) }
                        fun p_8 =>
                        Expr.jnz (Arg.var p_8.fst) (Expr.ret (Arg.imm (t := .bool) false, ()))
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.cmp .ugt i32 .bool rfl,
                              args := (Arg.var p_7.snd.fst, Arg.imm 1048576#32, ()) }
                            fun p_9 =>
                            Expr.jnz (Arg.var p_9.fst)
                              (Expr.ret (Arg.imm (t := .bool) false, ()))
                              (Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var cxPtr, Arg.imm 184#64, ()) }
                                fun p_10 =>
                                Expr.store (t := i32) (Arg.var nPi) (Arg.var p_10.fst)
                                  (Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var cxPtr, Arg.imm 188#64, ()) }
                                    fun p_11 =>
                                    Expr.store (t := i32) (Arg.var p_3.snd.fst) (Arg.var p_11.fst)
                                      (Expr.let_
                                        { sig := [i32, i32], code := OpCode.add i32,
                                          args := (Arg.var nPi, Arg.imm 1#32, ()) }
                                        fun p_12 =>
                                        Expr.let_
                                          { sig := [i32, i32], code := OpCode.add i32,
                                            args := (Arg.var p_12.fst, Arg.var p_3.snd.fst, ()) }
                                          fun p_13 =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var cxPtr, Arg.imm 192#64, ()) }
                                            fun p_14 =>
                                            Expr.store (t := i32) (Arg.var p_13.fst)
                                              (Arg.var p_14.fst)
                                              (Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var cxPtr, Arg.imm 196#64, ()) }
                                                fun p_15 =>
                                                Expr.store (t := i32) (Arg.var p_7.snd.fst)
                                                  (Arg.var p_15.fst)
                                                  (Expr.let_
                                                    { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.var cxPtr, Arg.imm 192#64, ()) }
                                                    fun p_ld =>
                                                    Expr.load i32 (Arg.var p_ld.fst) fun ld =>
                                                      Expr.let_
                                                        { sig := [i32, i32], code := OpCode.mul i32,
                                                          args := (Arg.imm 4#32,
                                                            Arg.var p_7.snd.fst, ()) }
                                                        fun p_16 =>
                                                        Expr.let_
                                                          { sig := [i32, i32],
                                                            code := OpCode.add i32,
                                                            args :=
                                                              (Arg.var ld, Arg.var p_16.fst, ()) }
                                                          fun p_17 =>
                                                          Expr.let_
                                                            { sig := [i32, i32],
                                                              code := OpCode.add i32,
                                                              args := (Arg.var p_17.fst,
                                                                Arg.imm 1#32, ()) }
                                                            fun p_18 =>
                                                            Expr.let_
                                                              { sig := [i32, i32],
                                                                code := OpCode.and i32,
                                                                args := (Arg.var p_18.fst,
                                                                  Arg.imm 4294967294#32, ()) }
                                                              fun p_19 =>
                                                              Expr.let_
                                                                { sig := [i64, i64],
                                                                  code := OpCode.add i64,
                                                                  args := (Arg.var cxPtr,
                                                                    Arg.imm 212#64, ()) }
                                                                fun p_20 =>
                                                                Expr.store (t := i32)
                                                                  (Arg.var p_19.fst)
                                                                  (Arg.var p_20.fst)
                                                                  (Expr.call (as := [i64])
                                                                    (bs := [.bool])
                                                                    "cec_compute_layout"
                                                                    (Arg.var cxPtr, ()) fun p =>
                                                                    Expr.jnz (Arg.var p.fst)
                                                                      (Expr.call (as := [i64])
                                                                        (bs := []) "cec_init_tables"
                                                                        (Arg.var cxPtr, ()) fun _ =>
                                                                        Expr.call (as := [i64])
                                                                          (bs := [.bool])
                                                                          "cec_parse_gates"
                                                                          (Arg.var cxPtr, ())
                                                                          fun p_1 =>
                                                                          Expr.jnz (Arg.var p_1.fst)
                                                                            (Expr.call (as := [i64])
                                                                              (bs := [.bool])
                                                                              "cec_parse_outs"
                                                                              (Arg.var cxPtr, ())
                                                                              fun p_2 =>
                                                                              Expr.ret
                                                                                (Arg.var p_2.fst,
                                                                                  ()))
                                                                            (Expr.ret
                                                                              (Arg.imm (t := .bool)
                                                                                false, ())))
                                                                      (Expr.ret
                                                                        (Arg.imm (t := .bool) false,
                                                                          ()))))))))))
                      (Expr.ret (Arg.imm (t := .bool) false, ()))))
          (Expr.ret (Arg.imm (t := .bool) false, ()))) m3 := by
  have hcap : cecCtxBytesNat + tailBs.length = s.work_end.toNat - s.work_base.toNat :=
    pp_cap_eq htailLen
  let bDummy : CecBufs := ⟨[], [], [], [], [], [], [], [], [], [], []⟩
  have hfailRaw : ∀ (k' : Nat) m',
      (cecCtxMem cxPtr { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 k' } ⋆
        bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
        bytesMem s.prob_ptr probBs ⋆ R) m' →
      Q (false, ()) m' := by
    intro k' m' hm'
    rw [hcx] at hm'
    rw [show (cecCtxMem s.work_base { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 k' } ⋆
          bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
          bytesMem s.prob_ptr probBs ⋆ R) =
        (cecCtxMem s.work_base { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 k' } ⋆
          bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
          (bytesMem s.prob_ptr probBs ⋆ R)) by sep_perm] at hm'
    obtain ⟨rawW, hrl, hrm⟩ := cecCtx_tail_collapse hcap hm'
    exact hQ false { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 k' } bDummy m'
      (fun h => by cases h)
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rawW, hrl, by framecalc using hrm⟩)
  apply wp_next_u32_prob hNext _ 12 (by omega) hm3 hpend h12
  · intro hmF
    dsimp only [Prod.fst]
    rw [wp_jnz]; refine ⟨fun h => (by cases h), fun _ => ?_⟩
    rw [wp_ret]; exact hfailRaw 12 m3 hmF
  intro m4 h16 hm4
  dsimp only [Prod.fst, Prod.snd]
  rw [wp_jnz]; refine ⟨fun _ => ?_, fun h => (by cases h)⟩
  rw [wp_let]
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ite_false]
  rw [wp_let]
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ite_false]
  rw [wp_let]
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits,
    Ty.hasFloat, Bool.false_eq_true, ite_false]
  rw [wp_jnz]
  refine ⟨fun _ => (by rw [wp_ret]; exact hfailRaw 16 m4 hm4), fun hlt => ?_⟩
  generalize hnG_eq : (rd32At probBs 12).toBitVec = nGates
  have horigMax : nPi.toNat + 1 + nGates.toNat < cecMaxNodesNat := by
    rw [hnG_eq] at hlt
    exact pp_orig_max hnPiLt hlt
  apply wp_next_u32_prob hNext _ 16 (by decide) hm4 hpend h16
  · intro hmF
    dsimp only [Prod.fst]
    rw [wp_jnz]; refine ⟨fun h => (by cases h), fun _ => ?_⟩
    rw [wp_ret]; exact hfailRaw 16 m4 hmF
  intro m5 h20 hm5
  dsimp only [Prod.fst, Prod.snd]
  rw [wp_jnz]; refine ⟨fun _ => ?_, fun h => (by cases h)⟩
  rw [wp_let]
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits,
    Ty.hasFloat, Bool.false_eq_true, ite_false]
  rw [wp_jnz]
  refine ⟨fun _ => (by rw [wp_ret]; exact hfailRaw 20 m5 hm5), fun hnz => ?_⟩
  rw [wp_let]
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits,
    Ty.hasFloat, Bool.false_eq_true, ite_false]
  rw [wp_jnz]
  refine ⟨fun _ => (by rw [wp_ret]; exact hfailRaw 20 m5 hm5), fun hle => ?_⟩
  generalize hnO_eq : (rd32At probBs 16).toBitVec = nOut
  have houtBd : 1 ≤ nOut.toNat ∧ nOut.toNat ≤ cecMaxOutNat := by
    rw [hnO_eq] at hnz hle
    exact pp_out_bd hnz hle
  let origLen := nPi + 1#32 + nGates
  let newCap := (origLen + 4#32 * nOut + 1#32) &&& 4294967294#32
  let s5 : CecCtxState :=
    { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 (16 + 4) }
  let s5d : CecCtxState :=
    { s5 with n_pi := nPi, n_gates := nGates, orig_len := origLen, n_out := nOut }
  let s6 : CecCtxState := { s5d with new_cap := newCap }
  apply wp_parse_hdr_store4 nPi nGates nOut _ rfl hm5
  intro m5d hm5d
  rw [cecCtxMem_eq_At] at hm5d
  sym =>
    fsteps
    ftactic =>
      have ⟨horigSum, hncAlign, hncBd⟩ := pp_newcap_facts horigMax houtBd
      refine wp_parse_problem_after_hdr (s6 := s6) hLay hTab hGates hOuts hQ rfl
        hcx hwb8 htailLen hk0 hpend h20 ⟨hmagic, hver⟩ hnPiEq hnG_eq.symm hnO_eq.symm
        horigSum (by change origLen.toNat < cecMaxNodesNat; rw [← horigSum]; exact horigMax)
        hncAlign hncBd houtBd ?_
      rw [cecCtxMem_eq_At, ← toCecCtx_set_new_cap s5d newCap]
      dsimp only [s5d, s5]
      framecalc

/-- WP soundness proof for `cec_parse_problem`. -/
public theorem cec_parse_problem_wp (Γ : Env)
    (hNext : ∀ xs m Q X, cecNextU32Spec xs m Q X →
      Γ "cec_next_u32" [i64] [.bool, i32] xs m Q X)
    (hLay : ∀ xs m Q X, cecComputeLayoutSpec xs m Q X →
      Γ "cec_compute_layout" [i64] [.bool] xs m Q X)
    (hTab : ∀ xs m Q X, cecInitTablesSpec xs m Q X →
      Γ "cec_init_tables" [i64] [] xs m Q X)
    (hGates : ∀ xs m Q X, cecParseGatesSpec xs m Q X →
      Γ "cec_parse_gates" [i64] [.bool] xs m Q X)
    (hOuts : ∀ xs m Q X, cecParseOutsSpec xs m Q X →
      Γ "cec_parse_outs" [i64] [.bool] xs m Q X) :
    ∀ xs m Q X, cecParseProblemSpec xs m Q X →
      Func.wp Γ cec_parse_problem_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X
    ⟨s, tailBs, probBs, R, hcx, hwb8, htailLen, hstr0, hpos0, hk0, hm, hQ⟩
  have hcap : cecCtxBytesNat + tailBs.length = s.work_end.toNat - s.work_base.toNat :=
    pp_cap_eq htailLen
  let bDummy : CecBufs := ⟨[], [], [], [], [], [], [], [], [], [], []⟩
  have hfailRaw : ∀ (k' : Nat) m',
      (cecCtxMem cxPtr { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 k' } ⋆
        bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
        bytesMem s.prob_ptr probBs ⋆ R) m' →
      Q (false, ()) m' := by
    intro k' m' hm'
    rw [hcx] at hm'
    rw [show (cecCtxMem s.work_base { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 k' } ⋆
          bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
          bytesMem s.prob_ptr probBs ⋆ R) =
        (cecCtxMem s.work_base { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 k' } ⋆
          bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
          (bytesMem s.prob_ptr probBs ⋆ R)) by sep_perm] at hm'
    obtain ⟨rawW, hrl, hrm⟩ := cecCtx_tail_collapse hcap hm'
    exact hQ false { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 k' } bDummy m'
      (fun h => by cases h)
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rawW, hrl, by framecalc using hrm⟩)
  have hpend := hstr0.2.2
  have hm0 : (cecCtxMem cxPtr { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 0 } ⋆
      bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
      bytesMem s.prob_ptr probBs ⋆ R) m := by
    rw [show s.prob_ptr + BitVec.ofNat 64 0 = s.pos_ptr by simp [hpos0]]
    exact hm
  apply wp_next_u32_prob hNext _ 0 (by omega) hm0 hpend (Nat.zero_le _)
  · intro hmF
    sym =>
      fsteps
      ftactic => exact hfailRaw 0 m hmF
  intro m1 h4 hm1
  sym =>
    fsteps_nogrp
    · ftactic => exact hfailRaw 4 m1 hm1
    · ftactic =>
        have hmagic : (rd32At probBs 0).toBitVec = 843269443#32 := by assumption
        apply wp_next_u32_prob hNext _ 4 (by omega) hm1 hpend h4
        · intro hmF
          sym =>
            fsteps
            ftactic => exact hfailRaw 4 m1 hmF
        intro m2 h8 hm2
        sym =>
          fsteps_nogrp
          · ftactic => exact hfailRaw 8 m2 hm2
          · ftactic =>
              have hver : (rd32At probBs 4).toBitVec = 2#32 := by assumption
              apply wp_next_u32_prob hNext _ 8 (by omega) hm2 hpend h8
              · intro hmF
                sym =>
                  fsteps
                  ftactic => exact hfailRaw 8 m2 hmF
              intro m3 h12 hm3
              sym =>
                fsteps_nogrp
                · ftactic => exact hfailRaw 12 m3 hm3
                · ftactic =>
                    generalize hnPi_eq : (rd32At probBs 8).toBitVec = nPi
                    have hnPiLt : nPi.toNat < cecMaxNodesNat - 1 :=
                      pp_npi_lt (by rw [← hnPi_eq]; assumption)
                    rw [show BitVec.ofNat 64 (8 + 4) = BitVec.ofNat 64 12 from rfl] at hm3
                    dsimp only [Prod.fst, Prod.snd]
                    exact wp_parse_hdr_tail hNext hLay hTab hGates hOuts hQ hcx hwb8 htailLen hk0
                      hpend h12 hmagic hver nPi hnPi_eq.symm hnPiLt hm3
end LeanQbe.T.Examples.Cec.Proofs.Driver
