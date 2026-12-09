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
import LeanQbe.T.Logic.FrameCalc.Std.Loop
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
  have hlc := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold CecLayoutInv at h ⊢
  dsimp only
  rw [hc.trans hlc.symm]
  exact h

private theorem hlay_with_out_ok {s : CecCtxState} {b : CecBufs} {v : BitVec 32}
    (h : CecLayoutInv s b) :
    CecLayoutInv { s with out_ok := v } b := h

private theorem eh_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem eh_cone_step_bounds {i nCone nPi newLen newCap : Nat}
    (hlt : i < nCone) (hnCone : nCone = newLen - (nPi + 1)) (hnlLe : newLen ≤ newCap)
    (hnew32 : newLen < 2 ^ 32) :
    i + 1 < 2 ^ 32 ∧ i < newCap ∧ nPi + 1 + i < 2 ^ 32 ∧
    i + 1 ≤ nCone ∧ nCone - (i + 1) < nCone - i := by omega

private theorem eh_cone_done_bounds {i nCone nPi newLen newCap : Nat}
    (hle : i ≤ nCone) (hnot : ¬ i < nCone) (hnCone : nCone = newLen - (nPi + 1))
    (hnpi1 : nPi + 1 ≤ newLen) (hnlLe : newLen ≤ newCap) :
    i = nCone ∧ nPi + 1 + nCone ≤ newLen ∧ nCone ≤ newCap := by omega

private theorem eh_lt_prev {j i : Nat} (h1 : j < i + 1) (h2 : j ≠ i) : j < i := by omega

private theorem eh_bv32_add1_lt {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem eh_bv32_val_eq {nPi i : BitVec 32} (h1 : (nPi + 1#32).toNat = nPi.toNat + 1)
    (h2 : nPi.toNat + 1 + i.toNat < 2 ^ 32) :
    nPi + 1#32 + i = BitVec.ofNat 32 (nPi.toNat + 1 + i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]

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
    exact eh_sep_of_eq hm3 (by ac_rfl)
  rintro ok3 s3 n2l3 l2n3 lits3 dimBs3 m3 hs3Eq hClr3 hl2n3 hlits3 hdimBs3 hm3' hRefOk
  have kwb : s3.work_base = s2.work_base := by rw [hs3Eq]
  have kwe : s3.work_end = s2.work_end := by rw [hs3Eq]
  have kpp : s3.prob_ptr = s2.prob_ptr := by rw [hs3Eq]
  have khp : s3.hints_ptr = s2.hints_ptr := by rw [hs3Eq]
  let b4 : CecBufs := { b3 with n2l := n2l3, l2n := l2n3, lits := lits3, dimBs := dimBs3 }
  have hlay4 : CecLayoutInv s3 b4 := by
    have hL := hlay3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hs3Eq]
    unfold CecLayoutInv at hlay3 ⊢
    dsimp only [b4]
    rw [hClr3.1.trans hL.2.2.2.2.2.1.symm, hl2n3.trans hL.2.2.2.2.2.2.1.symm,
      hlits3.trans hL.2.2.2.2.2.2.2.2.1.symm, hdimBs3.trans hL.2.2.2.2.2.2.2.2.2.symm]
    exact hlay3
  have hNew3 : NewAigInv s3 b4.newW ng2 := by rw [hs3Eq]; exact hNew2
  have hHt3 : HtInv s3 b4.newW b4.ht := by rw [hs3Eq]; exact hHt2
  have hSub3 : SubstInv s3 b4.sub := by rw [hs3Eq]; exact hSub2
  have hOrig3 : OrigAigInv s3 b4.origW orig := by rw [hs3Eq]; exact hOrig2
  have hOut3 : OutPairsInv s3 b4.outW outs := by rw [hs3Eq]; exact hOut2
  have hClr3' : LocalClearInv s3.new_cap.toNat b4.n2l := by rw [hs3Eq]; exact hClr3
  have hMod4 : CecModelInv s3 b4 orig ng2 outs :=
    ⟨hlay4, hOrig3, hNew3, hHt3, hSub3, hOut3, hClr3'⟩
  have hExec4 : CecExecInv s3 b4 probBs hintsBs orig ng2 outs := by
    refine ⟨hMod4, ?_⟩
    rw [hs3Eq]
    exact hExec3.2
  have hmFull3 : (cecArenaMem s3 b4 ⋆ Rbytes) m3 := by
    rw [cecArenaMem_to_coneSat]
    dsimp only [coneSatMem, Rsat, Rbytes, b4] at hm3' ⊢
    rw [hs3Eq] at hm3' ⊢
    dsimp only at hm3' ⊢
    exact eh_sep_of_eq hm3' (by ac_rfl)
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
        exact eh_sep_of_eq hmFull3 (by ac_rfl)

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
  have hnpi1Eq : (s2.n_pi + 1#32).toNat = s2.n_pi.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnpi1Lt s2.new_len.isLt)]
  let nCone := s2.new_len - (s2.n_pi + 1#32)
  have hnConeEq : nCone.toNat = s2.new_len.toNat - (s2.n_pi.toNat + 1) := by
    dsimp only [nCone]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hnpi1Eq.symm ▸ hnpi1Lt)), hnpi1Eq]
  have hcap : b2.cone.length = s2.new_cap.toNat :=
    hlay2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
    exact eh_sep_of_eq hmFull2 (by ac_rfl)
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
                have hlt : st.i.toNat < nCone.toNat := ‹st.i.toNat < nCone.toNat›
                have ⟨hi1Lt, hib0, hvalLt, hle', hdec'⟩ :=
                  eh_cone_step_bounds hlt hnConeEq hnlLeCap s2.new_len.isLt
                have hi1 : (st.i + 1#32).toNat = st.i.toNat + 1 := eh_bv32_add1_lt hi1Lt
                have hslen := st.hlen
                have hib : st.i.toNat < st.cone.length := hslen.symm ▸ hib0
                have hval : s2.n_pi + 1#32 + st.i =
                    BitVec.ofNat 32 (s2.n_pi.toNat + 1 + st.i.toNat) :=
                  eh_bv32_val_eq hnpi1Eq hvalLt
                sym =>
                  fsteps
                  ftactic =>
                    refine ih ⟨st.i + 1#32,
                      st.cone.set st.i.toNat (s2.n_pi + 1#32 + st.i),
                      hi1 ▸ hle', by simp [hslen], ?_⟩
                      _ (hi1 ▸ hdec') trivial (by dsimp only; framecalc)
                    intro j hj; rw [hi1] at hj
                    by_cases hje : j = st.i.toNat
                    · subst hje; rw [List.getElem?_set_self hib, hval]
                    · rw [List.getElem?_set_ne (Ne.symm hje)]
                      exact st.hall j (eh_lt_prev hj hje)
            · ftactic =>
                have ⟨hdone, _, hncLe⟩ :=
                  eh_cone_done_bounds st.hi_le ‹¬ st.i.toNat < nCone.toNat›
                    hnConeEq hnpi1Lt hnlLeCap
                have hcbv := coneFill_valid st hdone hncLe (Nat.le_of_eq hnConeEq) s2.new_len.isLt
                let b3 : CecBufs := { b2 with cone := st.cone }
                have hExec3 : CecExecInv s2 b3 probBs hintsBs orig ng2 outs :=
                  ⟨⟨hlay_with_cone hlay2 st.hlen, hMod2.2.1, hMod2.2.2.1, hMod2.2.2.2.1,
                    hMod2.2.2.2.2.1, hMod2.2.2.2.2.2.1, hMod2.2.2.2.2.2.2⟩,
                    hExec2.2.1, hExec2.2.2.1, hExec2.2.2.2.1, hExec2.2.2.2.2.1,
                    hExec2.2.2.2.2.2.1, hExec2.2.2.2.2.2.2⟩
                have hm3 : (cecArenaMem s2 b3 ⋆ Rbytes) ml := by
                  dsimp only [cecArenaMem]; rw [cecCtxMem_eq_At, hwb0]
                  dsimp only [Rcone] at hmst
                  exact eh_sep_of_eq hmst (by ac_rfl)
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
    dsimp only [cecFullMem] at hm; dsimp only [Rbytes]; exact eh_sep_of_eq hm (by ac_rfl)
  rw [cecArenaMem_to_strash] at hmArena
  rw [strashStepMem, cecCtxMem_eq_At] at hmArena
  sym =>
    fsteps
    · ftactic =>
        apply wp_call_of_spec
        refine hStrash (s.work_base, s.orig_len, ()) m _ _
          ⟨s, b.origW, b.newW, b.sub, b.ht, orig, ng,
            (bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
              array64 s.out_pairs b.outW ⋆ array (t := i32) s.node_to_local b.n2l ⋆
              array (t := i32) s.local_to_node b.l2n ⋆ array (t := i32) s.cone_buf b.cone ⋆
              array (t := i32) s.lits_buf b.lits ⋆ bytesMem s.dimacs_buf b.dimBs ⋆
              cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) ⋆ Rbytes,
            hOrigInv, ⟨hNewInv, hHtInv⟩, hSubstInv, hsubok,
            by rw [← cecCtxMem_eq_At] at hmArena
               dsimp only [strashStepMem]
               exact eh_sep_of_eq hmArena (by ac_rfl),
            ?_⟩
        rintro ok1 s1 newW1 sub1 ht1 ng1 m1 hStr1 hSub1 hs1Eq hSubOk1 hExt1 hm1 hOk1
        have fwb : s1.work_base = s.work_base := by rw [← hs1Eq]
        have fwe : s1.work_end = s.work_end := by rw [← hs1Eq]
        have fpp : s1.prob_ptr = s.prob_ptr := by rw [← hs1Eq]
        have fhp : s1.hints_ptr = s.hints_ptr := by rw [← hs1Eq]
        have fol : s1.orig_len = s.orig_len := by rw [← hs1Eq]
        let b1 : CecBufs := { b with newW := newW1, sub := sub1, ht := ht1 }
        have hlay1 : CecLayoutInv s1 b1 := by
          have hL := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hnw1 : newW1.length = s.new_cap.toNat := by
            have h := hStr1.1.2.2.2.2.2.1; rw [← hs1Eq] at h; exact h
          have hsub1L : sub1.length = s.orig_len.toNat := by
            have h := hSub1.1; rw [← hs1Eq] at h; exact h
          have hht1L : ht1.length = s.ht_cap.toNat := by
            have h := hStr1.2.1; rw [← hs1Eq] at h; exact h
          rw [← hs1Eq]
          unfold CecLayoutInv at hlay ⊢
          dsimp only [b1]
          rw [hnw1.trans hL.2.1.symm, hsub1L.trans hL.2.2.1.symm, hht1L.trans hL.2.2.2.1.symm]
          exact hlay
        have hOrig1 : OrigAigInv s1 b1.origW orig := by rw [← hs1Eq]; exact hOrigInv
        have hOut1 : OutPairsInv s1 b1.outW outs := by rw [← hs1Eq]; exact hOutInv
        have hClr1 : LocalClearInv s1.new_cap.toNat b1.n2l := by rw [← hs1Eq]; exact hLocalClr
        have hMod1 : CecModelInv s1 b1 orig ng1 outs :=
          ⟨hlay1, hOrig1, hStr1.1, hStr1.2, hSub1, hOut1, hClr1⟩
        have hExec1 : CecExecInv s1 b1 probBs hintsBs orig ng1 outs := by
          refine ⟨hMod1, hSubOk1, ?_⟩
          rw [← hs1Eq]
          exact ⟨hparse, hpend, hhints, houtok, hcexf⟩
        have hmFull1 : (cecArenaMem s1 b1 ⋆ Rbytes) m1 := by
          rw [cecArenaMem_to_strash]
          dsimp only [strashStepMem, Rbytes, b1] at hm1 ⊢
          rw [← hs1Eq] at hm1 ⊢
          dsimp only at hm1 ⊢
          exact eh_sep_of_eq hm1 (by ac_rfl)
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
                exact eh_sep_of_eq hmFull1 (by ac_rfl)
              dsimp only
              apply wp_call_of_spec
              apply hFold
              refine ⟨s1, b1.newW, b1.outW, b1.sub, b1.ht, ng1, outs, Rfold,
                hMod1.2.2.1, hMod1.2.2.2.1, hMod1.2.2.2.2.1, hMod1.2.2.2.2.2.1, hs1cur,
                by rw [fwb] at hmFold; exact hmFold, ?_⟩
              rintro acc s2 newW2 ht2 ng2 m2 hNew2 hHt2 hExt2 hs2Eq hm2 hAccPost
              have gwb : s2.work_base = s1.work_base := by rw [hs2Eq]
              have gwe : s2.work_end = s1.work_end := by rw [hs2Eq]
              have gpp : s2.prob_ptr = s1.prob_ptr := by rw [hs2Eq]
              have ghp : s2.hints_ptr = s1.hints_ptr := by rw [hs2Eq]
              have gnpi : s2.n_pi = s1.n_pi := by rw [hs2Eq]
              have gol : s2.orig_len = s1.orig_len := by rw [hs2Eq]
              have gcur : s2.cur = s1.cur := by rw [hs2Eq]
              let b2 : CecBufs := { b1 with newW := newW2, ht := ht2 }
              have hlay2 : CecLayoutInv s2 b2 := by
                have hL := hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                have hnw2 : newW2.length = s1.new_cap.toNat := by
                  have h := hNew2.2.2.2.2.2.1; rw [hs2Eq] at h; exact h
                have hht2L : ht2.length = s1.ht_cap.toNat := by
                  have h := hHt2.1; rw [hs2Eq] at h; exact h
                rw [hs2Eq]
                unfold CecLayoutInv at hlay1 ⊢
                dsimp only [b2]
                rw [hnw2.trans hL.2.1.symm, hht2L.trans hL.2.2.2.1.symm]
                exact hlay1
              have hnlLe : s1.new_len.toNat ≤ s2.new_len.toNat := by
                have ha := hMod1.2.2.1.2.2.1
                have hb := hNew2.2.2.1
                have he1 := hExt2.1
                have he2 := hExt2.2.1
                omega
              have hSub2 : SubstInv s2 b2.sub := substInv_of_newLen_le hSub1 gol gnpi gcur hnlLe
              have hSubOk2 :
                  SubstOk orig ng2 (b2.sub.map UInt32.ofBitVec).toArray s2.cur.toNat := by
                rw [gcur]; exact substOk_of_ngExtends hSubOk1 hExt2 hNew2.1
              have hOrig2 : OrigAigInv s2 b2.origW orig := by rw [hs2Eq]; exact hOrig1
              have hOut2 : OutPairsInv s2 b2.outW outs := by rw [hs2Eq]; exact hOut1
              have hClr2 : LocalClearInv s2.new_cap.toNat b2.n2l := by rw [hs2Eq]; exact hClr1
              have hExec2 : CecExecInv s2 b2 probBs hintsBs orig ng2 outs := by
                refine ⟨⟨hlay2, hOrig2, hNew2, hHt2, hSub2, hOut2, hClr2⟩, hSubOk2, ?_⟩
                rw [hs2Eq]
                exact hExec1.2.2
              have hmFull2 : (cecArenaMem s2 b2 ⋆ Rbytes) m2 := by
                rw [cecArenaMem_to_foldMiterXor]
                dsimp only [Rfold, Rbytes, b2, Arg.val] at hm2 ⊢
                rw [hs2Eq] at hm2 ⊢
                rw [← fwb] at hm2
                dsimp only at hm2 ⊢
                exact eh_sep_of_eq hm2 (by ac_rfl)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine hQ false s2 b2 ng2 m2 hExec2 (by rw [gwb, fwb]) (by rw [gwe, fwe])
                      (by rw [gpp, fpp]) (by rw [ghp, fhp]) (fun h => by cases h) ?_
                    dsimp only [cecFullMem]; dsimp only [Rbytes] at hmFull2
                    rw [gpp, fpp, ghp, fhp]
                    exact eh_sep_of_eq hmFull2 (by ac_rfl)
                · ftactic =>
                    have hneNone : acc ≠ cecNone32 := by
                      intro heq; apply (by assumption : acc ≠ 4294967295#32); exact heq
                    have hAccPost' := hAccPost hneNone
                    have hAccEval : ∀ ρ : Nat → Bool, ng2.evalLit ρ (UInt32.ofBitVec acc) =
                        outs.any (fun p => xor
                          (ng1.evalLit ρ (substLit (b1.sub.map UInt32.ofBitVec).toArray p.1))
                          (ng1.evalLit ρ (substLit (b1.sub.map UInt32.ofBitVec).toArray p.2))) :=
                      hAccPost'.2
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
              rw [fpp, fhp]
              exact eh_sep_of_eq hmFull1 (by ac_rfl)

end LeanQbe.T.Examples.Cec.Proofs.Driver
