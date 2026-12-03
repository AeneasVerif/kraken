/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_empty_hints
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_strash_step
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_fold_miter_xor
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP proof of `cec_check_empty_hints` (`Proofs.Driver.cec_check_empty_hints`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Bitblast.Ref

private theorem emptyHints_miterEquiv {orig ng1 ng2 : Aig} {sub1 : Array UInt32}
    {cur : Nat} {outs : List (UInt32 × UInt32)} {acc : UInt32}
    (hok : SubstOk orig ng1 sub1 cur) (hc2 : 2 * cur < 2 ^ 32)
    (hout : ∀ p ∈ outs, p.1.toNat / 2 < cur ∧ p.2.toNat / 2 < cur)
    (heval : ∀ ρ : Nat → Bool, ng2.evalLit ρ acc =
      outs.any (fun p => xor
        (ng1.evalLit ρ (substLit sub1 p.1))
        (ng1.evalLit ρ (substLit sub1 p.2))))
    (href : ∀ ρ : Nat → Bool, ng2.evalLit ρ acc = ng2.evalLit ρ 0) :
    MiterEquiv ⟨orig, outs⟩ := by
  intro ρ p hpMem
  have h0 := href ρ
  rw [heval ρ, Aig.evalLit_zero] at h0
  rw [List.any_eq_false] at h0
  have hnone := h0 p hpMem
  have hxor : ng1.evalLit ρ (substLit sub1 p.1) = ng1.evalLit ρ (substLit sub1 p.2) := by
    cases h1 : ng1.evalLit ρ (substLit sub1 p.1) <;>
      cases h2 : ng1.evalLit ρ (substLit sub1 p.2) <;>
      simp_all
  have hbd := hout p hpMem
  rw [substLit_eval hok p.1 hbd.1 hc2 ρ, substLit_eval hok p.2 hbd.2 hc2 ρ] at hxor
  exact hxor

private structure ConeFillSt (nPi nCone cap : Nat) where
  i : BitVec 32
  cone : List (BitVec 32)
  hi_le : i.toNat ≤ nCone
  hlen : cone.length = cap
  hall : ∀ j, j < i.toNat → cone[j]? = some (BitVec.ofNat 32 (nPi + 1 + j))

private theorem coneFill_valid {nPi newLen nCone cap : Nat}
    (st : ConeFillSt nPi nCone cap) (hdone : st.i.toNat = nCone)
    (hle : nCone ≤ cap) (hncLe : nCone ≤ newLen - (nPi + 1)) (hnew32 : newLen < 2 ^ 32) :
    ConeBufValid nPi newLen nCone st.cone := by
  have := st.hlen
  refine ⟨by omega, by omega, fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j < st.i.toNat := by omega
    refine ⟨BitVec.ofNat 32 (nPi + 1 + j), st.hall j hj', ?_, ?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have hj0 : j < st.i.toNat := by omega
    have hj1 : j + 1 < st.i.toNat := by omega
    refine ⟨BitVec.ofNat 32 (nPi + 1 + j), BitVec.ofNat 32 (nPi + 1 + (j + 1)),
      st.hall j hj0, st.hall (j + 1) hj1, ?_⟩
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem cecArenaMem_to_strash (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (strashStepMem s.work_base s b.origW b.newW b.sub b.ht ⋆
        (bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
          array64 s.out_pairs b.outW ⋆ array (t := i32) s.node_to_local b.n2l ⋆
          array (t := i32) s.local_to_node b.l2n ⋆ array (t := i32) s.cone_buf b.cone ⋆
          array (t := i32) s.lits_buf b.lits ⋆ bytesMem s.dimacs_buf b.dimBs ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat)) := by
  unfold cecArenaMem strashStepMem; ac_rfl

private theorem cecArenaMem_to_coneSat (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (coneSatMem s b.newW b.n2l b.l2n b.cone b.lits b.dimBs ⋆
        (array64 s.orig_aig b.origW ⋆ array (t := i32) s.subst b.sub ⋆
          bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
          array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW)) := by
  unfold cecArenaMem coneSatMem; ac_rfl

private theorem hlay_with_cone {s : CecCtxState} {b : CecBufs} {c' : List (BitVec 32)}
    (h : CecLayoutInv s b) (hc : c'.length = s.new_cap.toNat) :
    CecLayoutInv s { b with cone := c' } := by
  have hcopy := h
  rcases hcopy with ⟨_, _, _, _, hlsp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hlo, hln, hls, hlh, hlout, hln2l, hll2n, _, hll, hld⟩
  exact cecLayoutInv_of_eq h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl hlo hln hls hlsp hlh hlout hln2l hll2n hc hll hld

private theorem hlay_with_out_ok {s : CecCtxState} {b : CecBufs} {v : BitVec 32}
    (h : CecLayoutInv s b) :
    CecLayoutInv { s with out_ok := v } b := by
  have hcopy := h
  rcases hcopy with ⟨_, _, _, _, hlsp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hlo, hln, hls, hlh, hlout, hln2l, hll2n, hlc, hll, hld⟩
  exact cecLayoutInv_of_eq h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl hlo hln hls hlsp hlh hlout hln2l hll2n hlc hll hld

private theorem cec_empty_refute_tail (Γ : Env)
    (hRefute : ∀ xs m Q X, cecConeRefuteSpec xs m Q X →
      Γ "cec_cone_refute" [i64, i32, i32, i32, i64] [.bool] xs m Q X)
    (s0 s2 : CecCtxState) (b3 : CecBufs) (probBs hintsBs : List UInt8)
    (orig ng1 ng2 : Aig) (outs : List (UInt32 × UInt32)) (sub1 : List (BitVec 32))
    (R : Mem 64 → Prop) (acc : BitVec 32) (nCone : BitVec 32) (ml : Mem 64)
    (Q : Post [.bool]) (X : Sym → ∀ as, Tup Val as → Mem 64 → Prop)
    (hwb0 : s2.work_base = s0.work_base) (hwe0 : s2.work_end = s0.work_end)
    (hpp0 : s2.prob_ptr = s0.prob_ptr) (hhp0 : s2.hints_ptr = s0.hints_ptr)
    (hExec3 : CecExecInv s2 b3 probBs hintsBs orig ng2 outs)
    (hSubOk1 : SubstOk orig ng1 (sub1.map UInt32.ofBitVec).toArray s2.orig_len.toNat)
    (hcurMax : 2 * s2.orig_len.toNat < 2 ^ 32)
    (houtBnd : ∀ p ∈ outs,
      p.1.toNat / 2 < s2.orig_len.toNat ∧ p.2.toNat / 2 < s2.orig_len.toNat)
    (hAccEval : ∀ ρ : Nat → Bool, ng2.evalLit ρ (UInt32.ofBitVec acc) =
      outs.any (fun p => xor
        (ng1.evalLit ρ (substLit (sub1.map UInt32.ofBitVec).toArray p.1))
        (ng1.evalLit ρ (substLit (sub1.map UInt32.ofBitVec).toArray p.2))))
    (hnConeDef : nCone = s2.new_len - (s2.n_pi + 1#32))
    (hcbv : ConeBufValid s2.n_pi.toNat s2.new_len.toNat nCone.toNat b3.cone)
    (hm3 : (cecArenaMem s2 b3 ⋆
      (bytesMem s0.prob_ptr probBs ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R)) ml)
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) (m' : Mem 64),
      CecExecInv s' b' probBs hintsBs orig ng' outs →
      s'.work_base = s0.work_base → s'.work_end = s0.work_end →
      s'.prob_ptr = s0.prob_ptr → s'.hints_ptr = s0.hints_ptr →
      (ok = true → s'.out_ok = 1#32 ∧ MiterEquiv ⟨orig, outs⟩) →
      (cecFullMem s' b' probBs hintsBs ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X
      (Expr.call "cec_cone_refute" (as := [i64, i32, i32, i32, i64]) (bs := [.bool])
        (Arg.var s0.work_base, Arg.var acc, Arg.imm 0#32, Arg.var nCone, Arg.imm 16384#64, ())
        fun (p, ()) =>
        Expr.jnz (Arg.var p)
          (Expr.let_ ⟨OpCode.add i64, (Arg.var s0.work_base, Arg.imm 232#64, ())⟩ fun (p, ()) =>
            Expr.store (t := i32) (Arg.imm 1#32) (Arg.var p) (Expr.ret (Arg.imm true, ())))
          (Expr.ret (Arg.imm false, ()))) ml := by
  have hMod3 := hExec3.1
  have hlay3 := hMod3.1
  have hNew2 := hMod3.2.2.1
  have hHt2 := hMod3.2.2.2.1
  have hSub2 := hMod3.2.2.2.2.1
  have hOrig2 := hMod3.2.1
  have hOut2 := hMod3.2.2.2.2.2.1
  have hClr2 := hMod3.2.2.2.2.2.2
  have hcs := cecModelInv_to_coneSatBufsOk hlay3
  let Rbytes := bytesMem s0.prob_ptr probBs ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R
  let Rsat := (array64 s2.orig_aig b3.origW ⋆ array (t := i32) s2.subst b3.sub ⋆
    bytesMem (s2.subst + BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b3.subPad ⋆
    array (t := i32) s2.ht b3.ht ⋆ array64 s2.out_pairs b3.outW) ⋆ Rbytes
  apply wp_call_of_spec
  apply hRefute
  refine ⟨s2, b3.newW, b3.n2l, b3.l2n, b3.cone, b3.lits, b3.dimBs, ng2, Rsat,
    hwb0.symm, hNew2, hClr2, hcs.1, hcs.2.2.1, hcs.2.2.2.1,
    hcs.2.2.2.2.1, hcs.2.2.2.2.2.1, hcs.2.2.2.2.2.2,
    hnConeDef ▸ hcbv, ?_, ?_⟩
  · rw [cecArenaMem_to_coneSat] at hm3
    dsimp only [coneSatMem] at hm3
    dsimp only [coneSatMem, Rsat, Rbytes]
    framecalc using hm3
  rintro ok3 s3 n2l3 l2n3 lits3 dimBs3 m3 hs3Eq hClr3 hl2n3 hlits3 hdimBs3 hm3' hRefOk
  have hs3Fields : s3.work_base = s2.work_base ∧ s3.work_end = s2.work_end ∧
      s3.prob_ptr = s2.prob_ptr ∧ s3.pos_ptr = s2.pos_ptr ∧ s3.prob_end = s2.prob_end ∧
      s3.hints_ptr = s2.hints_ptr ∧ s3.hints_pos = s2.hints_pos ∧
      s3.hints_end = s2.hints_end ∧ s3.orig_aig = s2.orig_aig ∧ s3.new_aig = s2.new_aig ∧
      s3.subst = s2.subst ∧ s3.ht = s2.ht ∧ s3.out_pairs = s2.out_pairs ∧
      s3.node_to_local = s2.node_to_local ∧ s3.local_to_node = s2.local_to_node ∧
      s3.cone_buf = s2.cone_buf ∧ s3.lits_buf = s2.lits_buf ∧
      s3.dimacs_buf = s2.dimacs_buf ∧ s3.sub_work = s2.sub_work ∧
      s3.n_pi = s2.n_pi ∧ s3.n_gates = s2.n_gates ∧ s3.orig_len = s2.orig_len ∧
      s3.n_out = s2.n_out ∧ s3.n_ops = s2.n_ops ∧ s3.cur = s2.cur ∧
      s3.new_len = s2.new_len ∧ s3.new_cap = s2.new_cap ∧ s3.ht_cap = s2.ht_cap ∧
      s3.dimacs_cap = s2.dimacs_cap ∧ s3.out_ok = s2.out_ok ∧
      s3.cex_found = s2.cex_found := by
    rw [hs3Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hs3Fields with ⟨kwb, kwe, kpp, _, kpe, khp, khpos, khe, koa, kna, ksub, kht, kout,
    kn2l, kl2n, kcb, klb, kdb, ksw, knpi, _, kol, kno, _, kcur, knl, knc, khc, kdc, kook, kcf⟩
  let b4 : CecBufs := { b3 with n2l := n2l3, l2n := l2n3, lits := lits3, dimBs := dimBs3 }
  have hlay4 : CecLayoutInv s3 b4 := by
    have hc := hlay3
    rcases hc with ⟨_, _, _, _, hlsp3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hlo3, hln3, hls3, hlh3, hlout3, _, _, hlc3, _, _⟩
    exact cecLayoutInv_of_eq hlay3 kwb kwe kol knc khc kdc kno koa kna ksub kht kout kn2l kl2n
      kcb klb kdb ksw (by rw [kol]; exact hlo3) (by rw [knc]; exact hln3) (by rw [kol]; exact hls3)
      (by rw [kol]; exact hlsp3) (by rw [khc]; exact hlh3) (by rw [kno]; exact hlout3)
      (by rw [knc]; exact hClr3.1) (by rw [knc]; exact hl2n3) (by rw [knc]; exact hlc3)
      hlits3 (by rw [kdc]; exact hdimBs3)
  have hNew3 : NewAigInv s3 b4.newW ng2 := by
    rcases hNew2 with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    exact ⟨a1, by rw [knpi, a2], by rw [knl, a3],
      by rw [knl, knc]; exact a4, by rw [knc]; exact a5,
      by rw [knc]; exact a6, by rw [knl]; exact a7⟩
  have hHt3 : HtInv s3 b4.newW b4.ht := by rw [hs3Eq]; exact hHt2
  have hSub3 : SubstInv s3 b4.sub := by rw [hs3Eq]; exact hSub2
  have hOrig3 : OrigAigInv s3 b4.origW orig := by
    rcases hOrig2 with ⟨w1, w2, w3, w4, w5, w6⟩
    exact ⟨w1, by rw [knpi, w2], by rw [kol, w3], by rw [kol]; exact w4,
      by rw [kol]; exact w5, fun i h1 h2 => by rw [kol] at h2; exact w6 i h1 h2⟩
  have hOut3 : OutPairsInv s3 b4.outW outs := by
    rcases hOut2 with ⟨o1, o2, o3, o4, o5⟩
    refine ⟨by rw [kno]; exact o1, by rw [kno]; exact o2, by rw [kno]; exact o3,
      by rw [kno]; exact o4, fun j hj => ?_⟩
    rw [kno] at hj; obtain ⟨p, hp1, hp2, hp3, hp4⟩ := o5 j hj
    exact ⟨p, hp1, hp2, by rw [kol]; exact hp3, by rw [kol]; exact hp4⟩
  have hClr3' : LocalClearInv s3.new_cap.toNat b4.n2l := by rw [knc]; exact hClr3
  have hMod4 : CecModelInv s3 b4 orig ng2 outs :=
    ⟨hlay4, hOrig3, hNew3, hHt3, hSub3, hOut3, hClr3'⟩
  have hExec4 : CecExecInv s3 b4 probBs hintsBs orig ng2 outs := by
    refine ⟨hMod4, by rw [kcur]; exact hExec3.2.1, hExec3.2.2.1,
      by rw [kpp, kpe]; exact hExec3.2.2.2.1, ?_,
      by rw [kook]; exact hExec3.2.2.2.2.2.1, by rw [kcf]; exact hExec3.2.2.2.2.2.2.1,
      by rw [kol, knc]; exact hExec3.2.2.2.2.2.2.2⟩
    have hhints := hExec3.2.2.2.2.1
    by_cases hemp : hintsBs.isEmpty
    · simp only [hemp, ↓reduceIte] at hhints ⊢; rw [khp, khe]; exact hhints
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hhints ⊢
      rw [khp, khpos, khe]; exact hhints
  have hmFull3 : (cecArenaMem s3 b4 ⋆ Rbytes) m3 := by
    rw [cecArenaMem_to_coneSat]
    dsimp only [coneSatMem, Rsat, Rbytes] at hm3'
    dsimp only [coneSatMem, Rbytes]
    rw [kwb, kwe, koa, kna, ksub, kol, kht, kout, kn2l, kl2n, kcb, klb, kdb, ksw]
    rw [kwb, kwe, kna, kn2l, kl2n, kcb, klb, kdb, ksw] at hm3'
    framecalc using hm3'
  have hmFull3At := hmFull3
  rw [cecArenaMem, cecCtxMem_eq_At] at hmFull3At
  dsimp only [Rbytes] at hmFull3At
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcOk : ok3 = true := by assumption
        sym =>
          fsteps
          ftactic =>
            have hMiter : MiterEquiv ⟨orig, outs⟩ :=
              emptyHints_miterEquiv hSubOk1 hcurMax houtBnd hAccEval
                (fun ρ => by exact hRefOk hcOk ρ)
            let s4 : CecCtxState := { s3 with out_ok := 1#32 }
            have hExec4' : CecExecInv s4 b4 probBs hintsBs orig ng2 outs :=
              ⟨⟨hlay_with_out_ok hlay4, hOrig3, hNew3, hHt3, hSub3, hOut3, hClr3'⟩,
                hExec4.2.1, hExec4.2.2.1, hExec4.2.2.2.1, hExec4.2.2.2.2.1,
                fun _ => hMiter, hExec4.2.2.2.2.2.2⟩
            refine hQ true s4 b4 ng2 _ hExec4'
              (by change s3.work_base = _; rw [kwb, hwb0])
              (by change s3.work_end = _; rw [kwe, hwe0])
              (by change s3.prob_ptr = _; rw [kpp, hpp0])
              (by change s3.hints_ptr = _; rw [khp, hhp0])
              (fun _ => ⟨rfl, hMiter⟩) ?_
            dsimp only [cecFullMem, cecArenaMem]
            rw [cecCtxMem_eq_At]
            dsimp only [s4]
            rw [← toCecCtx_set_out_ok, kpp, hpp0, khp, hhp0]
            framecalc
    · ftactic =>
        refine hQ false s3 b4 ng2 m3 hExec4
          (by rw [kwb, hwb0]) (by rw [kwe, hwe0]) (by rw [kpp, hpp0]) (by rw [khp, hhp0])
          (fun h => by cases h) ?_
        dsimp only [cecFullMem]; dsimp only [Rbytes] at hmFull3
        rw [kpp, hpp0, khp, hhp0]
        framecalc using hmFull3

private theorem cec_empty_cone_step (Γ : Env)
    (hRefute : ∀ xs m Q X, cecConeRefuteSpec xs m Q X →
      Γ "cec_cone_refute" [i64, i32, i32, i32, i64] [.bool] xs m Q X)
    (s0 s2 : CecCtxState) (b2 : CecBufs) (probBs hintsBs : List UInt8)
    (orig ng1 ng2 : Aig) (outs : List (UInt32 × UInt32)) (sub1 : List (BitVec 32))
    (R : Mem 64 → Prop) (acc : BitVec 32) (m2 : Mem 64)
    (Q : Post [.bool]) (X : Sym → ∀ as, Tup Val as → Mem 64 → Prop)
    (hwb0 : s2.work_base = s0.work_base) (hwe0 : s2.work_end = s0.work_end)
    (hpp0 : s2.prob_ptr = s0.prob_ptr) (hhp0 : s2.hints_ptr = s0.hints_ptr)
    (hExec2 : CecExecInv s2 b2 probBs hintsBs orig ng2 outs)
    (hSubOk1 : SubstOk orig ng1 (sub1.map UInt32.ofBitVec).toArray s2.orig_len.toNat)
    (hcurMax : 2 * s2.orig_len.toNat < 2 ^ 32)
    (houtBnd : ∀ p ∈ outs,
      p.1.toNat / 2 < s2.orig_len.toNat ∧ p.2.toNat / 2 < s2.orig_len.toNat)
    (hAccEval : ∀ ρ : Nat → Bool, ng2.evalLit ρ (UInt32.ofBitVec acc) =
      outs.any (fun p => xor
        (ng1.evalLit ρ (substLit (sub1.map UInt32.ofBitVec).toArray p.1))
        (ng1.evalLit ρ (substLit (sub1.map UInt32.ofBitVec).toArray p.2))))
    (hmFull2 : (cecArenaMem s2 b2 ⋆
      (bytesMem s0.prob_ptr probBs ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R)) m2)
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) (m' : Mem 64),
      CecExecInv s' b' probBs hintsBs orig ng' outs →
      s'.work_base = s0.work_base → s'.work_end = s0.work_end →
      s'.prob_ptr = s0.prob_ptr → s'.hints_ptr = s0.hints_ptr →
      (ok = true → s'.out_ok = 1#32 ∧ MiterEquiv ⟨orig, outs⟩) →
      (cecFullMem s' b' probBs hintsBs ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var s0.work_base, Arg.imm 120#64, ())⟩ fun p_2 =>
        Expr.load i64 (Arg.var p_2.fst) fun ld =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var s0.work_base, Arg.imm 208#64, ())⟩ fun p_3 =>
        Expr.load i32 (Arg.var p_3.fst) fun ld_1 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var s0.work_base, Arg.imm 184#64, ())⟩ fun p_4 =>
        Expr.load i32 (Arg.var p_4.fst) fun ld_2 =>
        Expr.let_ ⟨OpCode.add i32, (Arg.var ld_2, Arg.imm 1#32, ())⟩ fun p_5 =>
        Expr.let_ ⟨OpCode.sub i32, (Arg.var ld_1, Arg.var p_5.fst, ())⟩ fun p_6 =>
        Expr.group (sig := [[i32]]) (fun (J, ()) => Blocks.cons (fun (p_7, ()) =>
          Expr.let_ ⟨OpCode.cmp .ult i32, (Arg.var p_7, Arg.var p_6.fst, ())⟩ fun p_8 =>
          Expr.jnz (Arg.var p_8.fst)
            (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_7, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4#64, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var ld, Arg.var p.fst, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var s0.work_base, Arg.imm 184#64, ())⟩ fun p_9 =>
              Expr.load i32 (Arg.var p_9.fst) fun ld =>
              Expr.let_ ⟨OpCode.add i32, (Arg.var ld, Arg.imm 1#32, ())⟩ fun p_10 =>
              Expr.let_ ⟨OpCode.add i32, (Arg.var p_10.fst, Arg.var p_7, ())⟩ fun p_11 =>
              Expr.store (Arg.var p_11.fst) (Arg.var p.fst)
                (Expr.let_ ⟨OpCode.add i32, (Arg.var p_7, Arg.imm 1#32, ())⟩ fun p =>
                  Expr.jump J (Arg.var p.fst, ())))
            (Expr.call "cec_cone_refute" (as := [i64, i32, i32, i32, i64]) (bs := [.bool])
              (Arg.var s0.work_base, Arg.var acc, Arg.imm 0#32, Arg.var p_6.fst,
                Arg.imm 16384#64, ()) fun (p, ()) =>
              Expr.jnz (Arg.var p)
                (Expr.let_ ⟨OpCode.add i64, (Arg.var s0.work_base, Arg.imm 232#64, ())⟩
                    fun (p, ()) =>
                  Expr.store (t := i32) (Arg.imm 1#32) (Arg.var p)
                    (Expr.ret (Arg.imm true, ())))
                (Expr.ret (Arg.imm false, ())))) Blocks.nil)
          fun (J, ()) => Expr.jump J (Arg.imm 0#32, ())) m2 := by
  have hMod2 := hExec2.1
  have hlay2 := hMod2.1
  have hNew2 := hMod2.2.2.1
  have hnpi1Lt : s2.n_pi.toNat + 1 ≤ s2.new_len.toNat := by
    have ha := hNew2.2.1; have hb := hNew2.2.2.1; omega
  let nCone := s2.new_len - (s2.n_pi + 1#32)
  have hnConeEq : nCone.toNat = s2.new_len.toNat - (s2.n_pi.toNat + 1) := by
    dsimp only [nCone]; bv_omega
  have hcap : b2.cone.length = s2.new_cap.toNat := by
    have hc := hlay2
    rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hlc2, _, _⟩
    exact hlc2
  have hnlLeCap : s2.new_len.toNat ≤ s2.new_cap.toNat := hNew2.2.2.2.1
  let Rbytes := bytesMem s0.prob_ptr probBs ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R
  let Rcone := array64 s2.orig_aig b2.origW ⋆ array64 s2.new_aig b2.newW ⋆
    array (t := i32) s2.subst b2.sub ⋆
    bytesMem (s2.subst + BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b2.subPad ⋆
    array (t := i32) s2.ht b2.ht ⋆ array64 s2.out_pairs b2.outW ⋆
    array (t := i32) s2.node_to_local b2.n2l ⋆
    array (t := i32) s2.local_to_node b2.l2n ⋆
    array (t := i32) s2.lits_buf b2.lits ⋆
    bytesMem s2.dimacs_buf b2.dimBs ⋆
    cecSubWorkMem s2.sub_work (s2.work_end.toNat - s2.sub_work.toNat)
      (s2.kitten_ok != 0#32) s2.kissat_hdr s2.kitten_max_v.toNat ⋆ Rbytes
  have hmCone : (Eq ((toCecCtx s2).toBytes.At s0.work_base) ⋆
      array (t := i32) s2.cone_buf b2.cone ⋆ Rcone) m2 := by
    dsimp only [cecArenaMem] at hmFull2
    rw [cecCtxMem_eq_At, hwb0] at hmFull2
    dsimp only [Rcone, Rbytes]
    framecalc using hmFull2
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_record (ts := [i32])
          (proj := fun st : ConeFillSt s2.n_pi.toNat nCone.toNat s2.new_cap.toNat => (st.i, ()))
          (μ := fun st => nCone.toNat - st.i.toNat)
          (Inv := fun _ => True)
          (MemPred := fun st => Eq ((toCecCtx s2).toBytes.At s0.work_base) ⋆
            array (t := i32) s2.cone_buf st.cone)
          (R := Rcone) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              refine hJ ⟨0#32, b2.cone, Nat.zero_le _, hcap, fun _ hlt => by
                have h0 : (0#32 : BitVec 32).toNat = 0 := rfl; omega⟩
                _ trivial hmCone
        · rintro J st ml _ hmst ih
          dsimp only
          rw [Blocks.get_here]
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt : st.i.toNat < nCone.toNat := by bv_omega
                have hi1 : (st.i + 1#32).toNat = st.i.toNat + 1 := by bv_omega
                have hslen := st.hlen
                have hib : st.i.toNat < st.cone.length := by omega
                have hnew32 := s2.new_len.isLt
                have hval : s2.n_pi + 1#32 + st.i =
                    BitVec.ofNat 32 (s2.n_pi.toNat + 1 + st.i.toNat) := by
                  apply BitVec.eq_of_toNat_eq; bv_omega
                sym =>
                  fsteps
                  ftactic =>
                    refine ih ⟨st.i + 1#32,
                      st.cone.set st.i.toNat (s2.n_pi + 1#32 + st.i),
                      by rw [hi1]; omega, by simp [hslen], ?_⟩
                      _ (by rw [hi1]; omega) trivial (by dsimp only; framecalc)
                    intro j hj; rw [hi1] at hj
                    by_cases hje : j = st.i.toNat
                    · subst hje; rw [List.getElem?_set_self hib, hval]
                    · rw [List.getElem?_set_ne (Ne.symm hje)]
                      exact st.hall j (by omega)
            · ftactic =>
                have hle := st.hi_le
                have hdone : st.i.toNat = nCone.toNat := by bv_omega
                have hcbv := coneFill_valid st hdone (by omega) (by omega) s2.new_len.isLt
                let b3 : CecBufs := { b2 with cone := st.cone }
                have hExec3 : CecExecInv s2 b3 probBs hintsBs orig ng2 outs :=
                  ⟨⟨hlay_with_cone hlay2 st.hlen, hMod2.2.1, hMod2.2.2.1, hMod2.2.2.2.1,
                    hMod2.2.2.2.2.1, hMod2.2.2.2.2.2.1, hMod2.2.2.2.2.2.2⟩,
                    hExec2.2.1, hExec2.2.2.1, hExec2.2.2.2.1, hExec2.2.2.2.2.1,
                    hExec2.2.2.2.2.2.1, hExec2.2.2.2.2.2.2⟩
                have hm3 : (cecArenaMem s2 b3 ⋆ Rbytes) ml := by
                  dsimp only [cecArenaMem]; rw [cecCtxMem_eq_At, hwb0]
                  dsimp only [Rcone] at hmst
                  framecalc using hmst
                exact cec_empty_refute_tail Γ hRefute s0 s2 b3 probBs hintsBs orig ng1 ng2 outs
                  sub1 R acc nCone ml Q X hwb0 hwe0 hpp0 hhp0 hExec3 hSubOk1 hcurMax houtBnd
                  hAccEval rfl hcbv hm3 hQ

/-- WP soundness proof for `cec_check_empty_hints`. -/
public theorem cec_check_empty_hints_wp (Γ : Env)
    (hStrash : ∀ xs m Q X, cecStrashStepSpec xs m Q X →
      Γ "cec_strash_step" [i64, i32] [.bool] xs m Q X)
    (hFold : ∀ xs m Q X, cecFoldMiterXorSpec xs m Q X →
      Γ "cec_fold_miter_xor" [i64] [i32] xs m Q X)
    (hRefute : ∀ xs m Q X, cecConeRefuteSpec xs m Q X →
      Γ "cec_cone_refute" [i64, i32, i32, i32, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, cecCheckEmptyHintsSpec xs m Q X →
      Func.wp Γ cec_check_empty_hints_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X
    ⟨s, b, probBs, hintsBs, orig, ng, outs, R, hcx, hexec, hm, hQ⟩
  subst hcx
  rcases hexec with ⟨hmod, hsubok, hparse, hpend, hhints, houtok, hcexf⟩
  rcases hmod with ⟨hlay, hOrigInv, hNewInv, hHtInv, hSubstInv, hOutInv, hLocalClr⟩
  let Rbytes := bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R
  have hmArena : (cecArenaMem s b ⋆ Rbytes) m := by
    dsimp only [cecFullMem] at hm; dsimp only [Rbytes]; framecalc using hm
  rw [cecArenaMem_to_strash] at hmArena
  rw [strashStepMem, cecCtxMem_eq_At] at hmArena
  sym =>
    fsteps
    · ftactic =>
        apply wp_call_of_spec
        refine hStrash (s.work_base, s.orig_len, ()) m _ _
          ⟨s, b.origW, b.newW, b.sub, b.ht, orig, ng, _,
            hOrigInv, ⟨hNewInv, hHtInv⟩, hSubstInv, hsubok,
            by rw [← cecCtxMem_eq_At] at hmArena
               dsimp only [strashStepMem]
               framecalc using hmArena,
            ?_⟩
        rintro ok1 s1 newW1 sub1 ht1 ng1 m1 hStr1 hSub1 hs1Eq hSubOk1 hExt1 hm1 hOk1
        have hs1Fields : s1.work_base = s.work_base ∧ s1.work_end = s.work_end ∧
            s1.prob_ptr = s.prob_ptr ∧ s1.pos_ptr = s.pos_ptr ∧ s1.prob_end = s.prob_end ∧
            s1.hints_ptr = s.hints_ptr ∧ s1.hints_pos = s.hints_pos ∧
            s1.hints_end = s.hints_end ∧ s1.orig_aig = s.orig_aig ∧ s1.new_aig = s.new_aig ∧
            s1.subst = s.subst ∧ s1.ht = s.ht ∧ s1.out_pairs = s.out_pairs ∧
            s1.node_to_local = s.node_to_local ∧ s1.local_to_node = s.local_to_node ∧
            s1.cone_buf = s.cone_buf ∧ s1.lits_buf = s.lits_buf ∧
            s1.dimacs_buf = s.dimacs_buf ∧ s1.sub_work = s.sub_work ∧
            s1.kissat_hdr = s.kissat_hdr ∧ s1.n_pi = s.n_pi ∧ s1.n_gates = s.n_gates ∧
            s1.orig_len = s.orig_len ∧ s1.n_out = s.n_out ∧ s1.n_ops = s.n_ops ∧
            s1.new_cap = s.new_cap ∧ s1.ht_cap = s.ht_cap ∧
            s1.dimacs_cap = s.dimacs_cap ∧ s1.kitten_ok = s.kitten_ok ∧
            s1.kitten_max_v = s.kitten_max_v ∧ s1.out_ok = s.out_ok ∧
            s1.cex_found = s.cex_found := by
          rw [← hs1Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl⟩
        rcases hs1Fields with ⟨fwb, fwe, fpp, fpos, fpe, fhp, fhpos, fhe, foa, fna, fsub, fht, fout,
          fn2l, fl2n, fcb, flb, fdb, fsw, fkh, fnpi, fng, fol, fno, fnops, fnc, fhc, fdc, fkok,
          fkmv, fook, fcf⟩
        let b1 : CecBufs := { b with newW := newW1, sub := sub1, ht := ht1 }
        have hlay1 : CecLayoutInv s1 b1 := by
          have hc := hlay
          rcases hc with ⟨_, _, _, _, hlsp0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, hll2n0, hlc0, hll0, hld0⟩
          exact cecLayoutInv_of_eq hlay fwb fwe fol fnc fhc fdc fno foa fna fsub fht fout fn2l
            fl2n fcb flb fdb fsw (by rw [fol]; exact hOrigInv.2.2.2.2.1) hStr1.1.2.2.2.2.2.1
            hSub1.1 (by rw [fol]; exact hlsp0) hStr1.2.1 (by rw [fno]; exact hOutInv.2.2.2.1)
            (by rw [fnc]; exact hLocalClr.1) (by rw [fnc]; exact hll2n0)
            (by rw [fnc]; exact hlc0) hll0 (by rw [fdc]; exact hld0)
        have hOrig1 : OrigAigInv s1 b1.origW orig := by
          rcases hOrigInv with ⟨w1, w2, w3, w4, w5, w6⟩
          exact ⟨w1, by rw [fnpi, w2], by rw [fol, w3], by rw [fol]; exact w4,
            by rw [fol]; exact w5, fun i h1 h2 => by rw [fol] at h2; exact w6 i h1 h2⟩
        have hOut1 : OutPairsInv s1 b1.outW outs := by
          rcases hOutInv with ⟨o1, o2, o3, o4, o5⟩
          refine ⟨by rw [fno]; exact o1, by rw [fno]; exact o2, by rw [fno]; exact o3,
            by rw [fno]; exact o4, fun j hj => ?_⟩
          rw [fno] at hj; obtain ⟨p, hp1, hp2, hp3, hp4⟩ := o5 j hj
          exact ⟨p, hp1, hp2, by rw [fol]; exact hp3, by rw [fol]; exact hp4⟩
        have hClr1 : LocalClearInv s1.new_cap.toNat b1.n2l := by rw [fnc]; exact hLocalClr
        have hMod1 : CecModelInv s1 b1 orig ng1 outs :=
          ⟨hlay1, hOrig1, hStr1.1, hStr1.2, hSub1, hOut1, hClr1⟩
        have hExec1 : CecExecInv s1 b1 probBs hintsBs orig ng1 outs := by
          refine ⟨hMod1, hSubOk1, hparse, by rw [fpp, fpe]; exact hpend, ?_,
            by rw [fook]; exact houtok, by rw [fcf]; exact hcexf.1,
            by rw [fol, fnc]; exact hcexf.2⟩
          by_cases hemp : hintsBs.isEmpty
          · simp only [hemp, ↓reduceIte] at hhints ⊢; rw [fhp, fhe]; exact hhints
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hhints ⊢
            rw [fhp, fhpos, fhe]; exact hhints
        have hmFull1 : (cecArenaMem s1 b1 ⋆ Rbytes) m1 := by
          rw [cecArenaMem_to_strash]
          dsimp only [strashStepMem] at hm1 ⊢
          rw [fwb, foa, fna, fsub, fht, fol, fout, fn2l, fl2n, fcb, flb,
            fdb, fsw, fkok, fkh, fkmv, fwe]
          dsimp only [Rbytes]
          framecalc using hm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hs1cur : s1.cur = s1.orig_len := by
                rw [fol]; exact (hOk1 (by assumption)).1
              let Rfold := array64 s1.orig_aig b1.origW ⋆
                bytesMem (s1.subst + BitVec.ofNat 64 (4 * s1.orig_len.toNat)) b1.subPad ⋆
                array (t := i32) s1.node_to_local b1.n2l ⋆
                array (t := i32) s1.local_to_node b1.l2n ⋆ array (t := i32) s1.cone_buf b1.cone ⋆
                array (t := i32) s1.lits_buf b1.lits ⋆ bytesMem s1.dimacs_buf b1.dimBs ⋆
                cecSubWorkMem s1.sub_work (s1.work_end.toNat - s1.sub_work.toNat)
                  (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat ⋆ Rbytes
              have hmFold : (cecCtxMem s1.work_base s1 ⋆ array64 s1.new_aig b1.newW ⋆
                  array (t := i32) s1.ht b1.ht ⋆ array (t := i32) s1.subst b1.sub ⋆
                  array64 s1.out_pairs b1.outW ⋆ Rfold) m1 := by
                rw [cecArenaMem_to_foldMiterXor] at hmFull1
                dsimp only [Rfold]
                framecalc using hmFull1
              dsimp only
              apply wp_call_of_spec
              apply hFold
              refine ⟨s1, b1.newW, b1.outW, b1.sub, b1.ht, ng1, outs, Rfold,
                hMod1.2.2.1, hMod1.2.2.2.1, hMod1.2.2.2.2.1, hMod1.2.2.2.2.2.1, hs1cur,
                by rw [fwb] at hmFold; exact hmFold, ?_⟩
              rintro acc s2 newW2 ht2 ng2 m2 hNew2 hHt2 hExt2 hs2Eq hm2 hAccPost
              have hs2Fields : s2.work_base = s1.work_base ∧ s2.work_end = s1.work_end ∧
                  s2.prob_ptr = s1.prob_ptr ∧ s2.pos_ptr = s1.pos_ptr ∧
                  s2.prob_end = s1.prob_end ∧ s2.hints_ptr = s1.hints_ptr ∧
                  s2.hints_pos = s1.hints_pos ∧ s2.hints_end = s1.hints_end ∧
                  s2.orig_aig = s1.orig_aig ∧ s2.new_aig = s1.new_aig ∧
                  s2.subst = s1.subst ∧ s2.ht = s1.ht ∧ s2.out_pairs = s1.out_pairs ∧
                  s2.node_to_local = s1.node_to_local ∧ s2.local_to_node = s1.local_to_node ∧
                  s2.cone_buf = s1.cone_buf ∧ s2.lits_buf = s1.lits_buf ∧
                  s2.dimacs_buf = s1.dimacs_buf ∧ s2.sub_work = s1.sub_work ∧
                  s2.kissat_hdr = s1.kissat_hdr ∧ s2.n_pi = s1.n_pi ∧ s2.n_gates = s1.n_gates ∧
                  s2.orig_len = s1.orig_len ∧ s2.n_out = s1.n_out ∧ s2.n_ops = s1.n_ops ∧
                  s2.cur = s1.cur ∧ s2.new_cap = s1.new_cap ∧ s2.ht_cap = s1.ht_cap ∧
                  s2.dimacs_cap = s1.dimacs_cap ∧ s2.kitten_ok = s1.kitten_ok ∧
                  s2.kitten_max_v = s1.kitten_max_v ∧ s2.out_ok = s1.out_ok ∧
                  s2.cex_found = s1.cex_found := by
                rw [hs2Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl⟩
              rcases hs2Fields with ⟨gwb, gwe, gpp, _, gpe, ghp, ghpos, ghe, goa, gna, gsub, ght,
                gout, gn2l, gl2n, gcb, glb, gdb, gsw, gkh, gnpi, _, gol, gno, _, gcur, gnc, ghc,
                gdc, gkok, gkmv, gook, gcf⟩
              let b2 : CecBufs := { b1 with newW := newW2, ht := ht2 }
              have hlay2 : CecLayoutInv s2 b2 := by
                have hc := hlay1
                rcases hc with ⟨_, _, _, _, hlsp1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                  hlo1, _, hls1, _, hlout1, hln2l1, hll2n1, hlc1, hll1, hld1⟩
                exact cecLayoutInv_of_eq hlay1 gwb gwe gol gnc ghc gdc gno goa gna gsub ght gout
                  gn2l gl2n gcb glb gdb gsw (by rw [gol]; exact hlo1) hNew2.2.2.2.2.2.1
                  (by rw [gol]; exact hls1) (by rw [gol]; exact hlsp1) hHt2.1
                  (by rw [gno]; exact hlout1) (by rw [gnc]; exact hln2l1)
                  (by rw [gnc]; exact hll2n1) (by rw [gnc]; exact hlc1) hll1
                  (by rw [gdc]; exact hld1)
              have hnlLe : s1.new_len.toNat ≤ s2.new_len.toNat := by
                have ha := hMod1.2.2.1.2.2.1
                have hb := hNew2.2.2.1
                have he1 := hExt2.1
                have he2 := hExt2.2.1
                have hp1 := hMod1.2.2.1.2.1
                have hp2 := hNew2.2.1
                omega
              have hSub2 : SubstInv s2 b2.sub := substInv_of_newLen_le hSub1 gol gnpi gcur hnlLe
              have hSubOk2 :
                  SubstOk orig ng2 (b2.sub.map UInt32.ofBitVec).toArray s2.cur.toNat := by
                rw [gcur]; exact substOk_of_ngExtends hSubOk1 hExt2 hNew2.1
              have hOrig2 : OrigAigInv s2 b2.origW orig := by
                rcases hOrig1 with ⟨w1, w2, w3, w4, w5, w6⟩
                exact ⟨w1, by rw [gnpi, w2], by rw [gol, w3], by rw [gol]; exact w4,
                  by rw [gol]; exact w5, fun i h1 h2 => by rw [gol] at h2; exact w6 i h1 h2⟩
              have hOut2 : OutPairsInv s2 b2.outW outs := by
                rcases hOut1 with ⟨o1, o2, o3, o4, o5⟩
                refine ⟨by rw [gno]; exact o1, by rw [gno]; exact o2, by rw [gno]; exact o3,
                  by rw [gno]; exact o4, fun j hj => ?_⟩
                rw [gno] at hj; obtain ⟨p, hp1, hp2, hp3, hp4⟩ := o5 j hj
                exact ⟨p, hp1, hp2, by rw [gol]; exact hp3, by rw [gol]; exact hp4⟩
              have hClr2 : LocalClearInv s2.new_cap.toNat b2.n2l := by rw [gnc]; exact hClr1
              have hExec2 : CecExecInv s2 b2 probBs hintsBs orig ng2 outs := by
                refine ⟨⟨hlay2, hOrig2, hNew2, hHt2, hSub2, hOut2, hClr2⟩,
                  hSubOk2, hparse, by rw [gpp, gpe, fpp, fpe]; exact hpend, ?_,
                  by rw [gook]; exact hExec1.2.2.2.2.2.1, by rw [gcf]; exact hExec1.2.2.2.2.2.2.1,
                  by rw [gol, gnc]; exact hExec1.2.2.2.2.2.2.2⟩
                by_cases hemp : hintsBs.isEmpty
                · simp only [hemp, ↓reduceIte] at hhints ⊢
                  rw [ghp, ghe, fhp, fhe]; exact hhints
                · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hhints ⊢
                  rw [ghp, ghpos, ghe, fhp, fhpos, fhe]; exact hhints
              have hmFull2 : (cecArenaMem s2 b2 ⋆ Rbytes) m2 := by
                rw [cecArenaMem_to_foldMiterXor]
                rw [gwb, goa, gna, gsub, gol, ght, gout, gn2l, gl2n, gcb, glb, gdb, gsw, gwe,
                  gkok, gkh, gkmv]
                dsimp only [Rfold, Rbytes, Arg.val] at hm2
                dsimp only [Rbytes]
                framecalc using hm2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine hQ false s2 b2 ng2 m2 hExec2 (by rw [gwb, fwb]) (by rw [gwe, fwe])
                      (by rw [gpp, fpp]) (by rw [ghp, fhp]) (fun h => by cases h) ?_
                    dsimp only [cecFullMem]; dsimp only [Rbytes] at hmFull2
                    framecalc using hmFull2
                · ftactic =>
                    have hneNone : acc ≠ cecNone32 := by
                      intro heq; apply (by assumption : acc ≠ 4294967295#32); exact heq
                    have hAccPost' := hAccPost hneNone
                    have hAccEval : ∀ ρ : Nat → Bool, ng2.evalLit ρ (UInt32.ofBitVec acc) =
                        outs.any (fun p => xor
                          (ng1.evalLit ρ (substLit (b1.sub.map UInt32.ofBitVec).toArray p.1))
                          (ng1.evalLit ρ (substLit (b1.sub.map UInt32.ofBitVec).toArray p.2))) := by
                      intro ρ; grind
                    have hcurMax : 2 * s2.orig_len.toNat < 2 ^ 32 := by
                      have := hOrig1.2.2.2.1
                      unfold cecMaxNodesNat at *; rw [gol]; omega
                    have houtBnd : ∀ p ∈ outs,
                        p.1.toNat / 2 < s2.orig_len.toNat ∧ p.2.toNat / 2 < s2.orig_len.toNat := by
                      intro p hp
                      obtain ⟨idx, hidx, hmem⟩ := List.mem_iff_getElem.mp hp
                      obtain ⟨p', hp', _, hp1, hp2⟩ := hOut1.2.2.2.2 idx
                        (by rw [← hOut1.2.2.1]; exact hidx)
                      rw [List.getElem?_eq_getElem hidx] at hp'
                      cases hp'
                      rw [← gol] at hp1 hp2
                      rw [hmem] at hp1 hp2
                      exact ⟨hp1, hp2⟩
                    exact cec_empty_cone_step Γ hRefute s s2 b2 probBs hintsBs orig ng1 ng2 outs
                      b1.sub R acc m2 Q X (by rw [gwb, fwb]) (by rw [gwe, fwe])
                      (by rw [gpp, fpp]) (by rw [ghp, fhp]) hExec2
                      (by rw [gol, ← hs1cur]; exact hSubOk1) hcurMax houtBnd hAccEval hmFull2 hQ
          · ftactic =>
              refine hQ false s1 b1 ng1 m1 hExec1 fwb fwe fpp fhp (fun h => by cases h) ?_
              dsimp only [cecFullMem]; dsimp only [Rbytes] at hmFull1
              framecalc using hmFull1

end LeanQbe.T.Examples.Cec.Proofs.Driver
