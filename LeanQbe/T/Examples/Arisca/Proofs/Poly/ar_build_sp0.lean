/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_build_sp0
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_add_q
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_merge_products
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cneg
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cpow2
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Sp0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Sp0Loop
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `ar_build_sp0` (`Arisca.Proofs.Poly.ar_build_sp0`)

`XPost`-polymorphic (`noExit = true`, `<= std3`) `Γ`-parametric FrameCalc proof for
`ar_build_sp0_wp` against `arBuildSp0Spec`, covering both `SPEC_UMUL`/`SPEC_SMUL`
(`spec ∈ {0, 1}`) and `SPEC_MITER` (`spec = 2`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

/-! ## 1. `SPEC_UMUL` / `SPEC_SMUL` Loop (`sp0_mul_loop_wp`) -/

private theorem wp_replace_mem {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (P : Mem 64 → Prop)
    (hP : P m) (hk : ∀ m', P m' → wp Γ Q X e m') : wp Γ Q X e m := hk m hP

private abbrev Sp0MulOk (s : ArCtxState) (pool0 pool1 qm : List (BitVec 32))
    (qs ql qh : List (BitVec 64)) (pt qn : Nat)
    (pool0C pool1C qmC : List (BitVec 32)) (qsC qlC qhC : List (BitVec 64)) : Prop :=
  pt ≤ s.pcap.toNat ∧ qn ≤ s.qcap.toNat ∧
  pool0C.length = pool0.length ∧ pool1C.length = pool1.length ∧
  qmC.length = qm.length ∧ qsC.length = qs.length ∧
  qlC.length = ql.length ∧ qhC.length = qh.length ∧
  (∀ idx < qn,
    MonoSliceOk (if s.pc.toNat = 0 then pool0C else pool1C) (qmC.getD idx 0#32).toNat pt ∧
    ((if s.pc.toNat = 0 then pool0C else pool1C).getD
      (qmC.getD idx 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
  (∀ idx < qn,
    MonoSorted (if s.pc.toNat = 0 then pool0C else pool1C) (qmC.getD idx 0#32).toNat) ∧
  SigOk (if s.pc.toNat = 0 then pool0C else pool1C) qmC qsC qn ∧
  monoTotalWords (if s.pc.toNat = 0 then pool0C else pool1C) qmC qn ≤ pt

private abbrev Sp0MulHeap (cx : Val i64) (s : ArCtxState)
    (bindArr inNetArr outRefArr partnerArr tm0 tm1 : List (BitVec 32))
    (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pt qn : Nat)
    (pool0C pool1C qmC : List (BitVec 32)) (qsC qlC qhC : List (BitVec 64))
    (restQ R0 : Mem 64 → Prop) : Mem 64 → Prop :=
  arCtxMem cx (Sp0LoopState s pt qn) ⋆ array (t := i32) s.bind bindArr ⋆
    array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
    array (t := i32) s.partner partnerArr ⋆
    tMem (Sp0LoopState s pt qn) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0C pool1C ⋆
    array (t := i32) s.qm qmC ⋆ array64 s.qs qsC ⋆ array64 s.ql qlC ⋆
    array64 s.qh qhC ⋆ restQ ⋆ R0

private def sp0MulLoop2Expr (cx : Val i64) (nV : Val i32) : Expr Val Cont [.bool] :=
  match sp0FindElse 20 (ar_build_sp0_body Val Cont (cx, ())) with
  | @Expr.let_ _ _ _ [.bits 64] _ k1 => match k1 (cx + 640#64, ()) with
    | @Expr.load _ _ _ (.bits 32) _ k2 => match k2 nV with
      | @Expr.let_ _ _ _ [.bits 32] _ k3 => match k3 (nV, ()) with
        | @Expr.group _ _ _ [[.bits 32]] bsJ _ =>
          match bsJ (fun _ _ => False, ()) with
          | .cons bJ _ => match bJ (0#32, ()) with
            | @Expr.let_ _ _ _ [.bits 64] _ kj1 => match kj1 (cx + 616#64, ()) with
              | @Expr.load _ _ _ (.bits 32) _ kj2 => match kj2 0#32 with
                | @Expr.let_ _ _ _ [.bool] _ kj3 => match kj3 (false, ()) with
                  | .jnz _ _ eI => eI
                  | _ => .ret (Arg.imm false, ())
                | _ => .ret (Arg.imm false, ())
              | _ => .ret (Arg.imm false, ())
            | _ => .ret (Arg.imm false, ())
          | _ => .ret (Arg.imm false, ())
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

private theorem sp0_mul_loop2_wp (Γ : T.Env) (hAddQ : Γ.Has "ar_add_q" arAddQSpec)
    (hMerge : Γ.Has "ar_merge_products" arMergeProductsSpec)
    (hCneg : Γ.Has "ar_cneg" arCnegSpec) (hCpow2 : Γ.Has "ar_cpow2" arCpow2Spec)
    {cx : Val i64} {Q : Post [.bool]} {X : XPost} {w pt qn : Nat} {s : ArCtxState} {g : Aig}
    {bindArr inNetArr outRefArr partnerArr olit ruleN tm0 tm1 : List (BitVec 32)}
    {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)}
    {pool0 pool1 qm pool0C pool1C qmC : List (BitVec 32)}
    {qs ql qh qsC qlC qhC : List (BitVec 64)} {ix ix2 bx vqOff vq : List (BitVec 32)}
    {vqSkip : List (BitVec 8)} {restQ R : Mem 64 → Prop} {mL : Mem 64}
    (hw : w = s.modW) (hns : s.spec ≠ 2#32) (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2)
    (htcap30 : s.tcap.toNat < 2 ^ 30) (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32)
    (hpcap32 : s.pcap.toNat < 2 ^ 32) (hnnets : s.n_nets.toNat ≤ 0x3FFFFFFF)
    (hnn2 : 2 * s.n_nets.toNat < 2 ^ 32)
    (htm0_len : s.tcap.toNat ≤ tm0.length) (htm1_len : s.tcap.toNat ≤ tm1.length)
    (hts0_len : s.tcap.toNat ≤ ts0.length) (htl0_len : s.tcap.toNat ≤ tl0.length)
    (hth0_len : s.tcap.toNat ≤ th0.length) (hts1_len : s.tcap.toNat ≤ ts1.length)
    (htl1_len : s.tcap.toNat ≤ tl1.length) (hth1_len : s.tcap.toNat ≤ th1.length)
    (hp0_len : s.pcap.toNat ≤ pool0.length) (hp1_len : s.pcap.toNat ≤ pool1.length)
    (hqm_len : s.qcap.toNat ≤ qm.length) (hqs_len : s.qcap.toNat ≤ qs.length)
    (hql_len : s.qcap.toNat ≤ ql.length) (hqh_len : s.qcap.toNat ≤ qh.length)
    (hix_len : s.qcap.toNat ≤ ix.length) (hix2_len : s.qcap.toNat ≤ ix2.length)
    (hix_eq : ix.length = ix2.length) (hMasks : MasksOk s.modW s.mlo s.mhi)
    (hBind : BindRep s g bindArr inNetArr outRefArr)
    (hPart : ∀ ρ : Nat → Bool, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr)
    (hOk : Sp0MulOk s pool0 pool1 qm qs ql qh pt qn pool0C pool1C qmC qsC qlC qhC)
    (hEv : ∀ ρ : Nat → Bool,
      polyEval w (cSig g ρ bindArr) (if s.pc.toNat = 0 then pool0C else pool1C) qmC qlC qhC qn =
        outSum w (cSig g ρ bindArr) ((outRefArr.take w).map BitVec.toNat) 0)
    (hqBack : ∀ s' qm' qs' ql' qh', s'.qm = s.qm → s'.qs = s.qs → s'.ql = s.ql →
      s'.qh = s.qh → s'.ix = s.ix → s'.ix2 = s.ix2 → s'.bx = s.bx → s'.vq_off = s.vq_off →
      s'.vq = s.vq → s'.vq_skip = s.vq_skip → qm'.length = qm.length →
      qMem s' qm' qs' ql' qh' ix ix2 bx vqOff vq vqSkip =
        (array (t := i32) s'.qm qm' ⋆ array64 s'.qs qs' ⋆ array64 s'.ql ql' ⋆
          array64 s'.qh qh' ⋆ restQ))
    (hmL : Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
      pt qn pool0C pool1C qmC qsC qlC qhC restQ
      (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R) mL)
    (hFail : ∀ {ptF qnF : Nat} {pool0F pool1F qmF : List (BitVec 32)}
        {qsF qlF qhF : List (BitVec 64)} {mF : Mem 64},
      ptF ≤ s.pcap.toNat → qnF ≤ s.qcap.toNat → pool0F.length = pool0.length →
      pool1F.length = pool1.length → qmF.length = qm.length → qsF.length = qs.length →
      qlF.length = ql.length → qhF.length = qh.length →
      (arCtxMem cx (Sp0LoopState s ptF qnF) ⋆ array (t := i32) s.bind bindArr ⋆
        array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
        array (t := i32) s.partner partnerArr ⋆
        tMem (Sp0LoopState s ptF qnF) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0F pool1F ⋆
        array (t := i32) s.qm qmF ⋆ array64 s.qs qsF ⋆ array64 s.ql qlF ⋆ array64 s.qh qhF ⋆
        restQ ⋆ (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) mF →
      Q (false, ⟨⟩) mF)
    (hExitQ : ∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
        (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
        (pool0' pool1' qm' : List (BitVec 32)) (qs' ql' qh' : List (BitVec 64))
        (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
      s'.pc.toNat < 2 → s'.tc.toNat < 2 → s'.tn.toNat ≤ s.tcap.toNat →
      s'.ptop.toNat ≤ s.pcap.toNat → s'.qn.toNat ≤ s.qcap.toNat →
      s' = { s with
        tc := s'.tc, tn := s'.tn, ptop := s'.ptop, qn := s'.qn,
        ix := s'.ix, ix2 := s'.ix2 } →
      tm0'.length = tm0.length → tm1'.length = tm1.length → ts0'.length = ts0.length →
      tl0'.length = tl0.length → th0'.length = th0.length → ts1'.length = ts1.length →
      tl1'.length = tl1.length → th1'.length = th1.length → pool0'.length = pool0.length →
      pool1'.length = pool1.length → qm'.length = qm.length → qs'.length = qs.length →
      ql'.length = ql.length → qh'.length = qh.length →
      ((s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧ ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
       (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧ ix'.length = ix2.length ∧ ix2'.length = ix.length)) →
      (ok = true →
        (∀ i < s'.tn.toNat,
          MonoSliceOk (if s'.pc.toNat = 0 then pool0' else pool1')
              ((if s'.tc.toNat = 0 then tm0' else tm1').getD i 0#32).toNat s'.ptop.toNat ∧
          ((if s'.pc.toNat = 0 then pool0' else pool1').getD
            ((if s'.tc.toNat = 0 then tm0' else tm1').getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        (∀ i < s'.tn.toNat, MonoSorted (if s'.pc.toNat = 0 then pool0' else pool1')
            ((if s'.tc.toNat = 0 then tm0' else tm1').getD i 0#32).toNat) ∧
        SigOk (if s'.pc.toNat = 0 then pool0' else pool1')
          (if s'.tc.toNat = 0 then tm0' else tm1')
          (if s'.tc.toNat = 0 then ts0' else ts1') s'.tn.toNat ∧
        monoTotalWords (if s'.pc.toNat = 0 then pool0' else pool1')
          (if s'.tc.toNat = 0 then tm0' else tm1') s'.tn.toNat ≤ s'.ptop.toNat ∧
        ∀ ρ : Nat → Bool,
          polyEval s.modW (cSig g ρ bindArr) (if s'.pc.toNat = 0 then pool0' else pool1')
              (if s'.tc.toNat = 0 then tm0' else tm1') (if s'.tc.toNat = 0 then tl0' else tl1')
              (if s'.tc.toNat = 0 then th0' else th1') s'.tn.toNat =
            sp0TargetEval s.spec s.modW g ρ) →
      (arCtxMem cx s' ⋆ array (t := i32) s'.bind bindArr ⋆ array (t := i32) s'.in_net inNetArr ⋆
        array (t := i32) s'.out_ref outRefArr ⋆ array (t := i32) s'.partner partnerArr ⋆
        tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆
        qMem s' qm' qs' ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆
        (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) m' →
      Q (ok, ⟨⟩) m') :
    wp Γ Q X (sp0MulLoop2Expr cx (s.n_in >>> (1 : Nat))) mL := by
  let R0 := array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R
  have hnin_lt : s.n_in.toNat = g.I := hBind.in_eq
  have heven_I : g.I % 2 = 0 ∧ 2 ≤ g.I := hBind.i_even hns
  have hn_eq : (s.n_in >>> (1 : Nat)).toNat = g.I / 2 := by
    rw [BitVec.toNat_ushiftRight, hnin_lt, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  let n : Nat := g.I / 2
  have hn_ge1 : 1 ≤ n := by omega
  have h2n_eq : 2 * n = g.I := by omega
  have mkHmL : True → _ := fun _ => hmL; clear hmL
  dsimp only [sp0MulLoop2Expr, ar_build_sp0_body, sp0FindElse, sp0StepStraight]
  refine wp_loop_group (fun (remi : Nat) (args : Tup Val [i32]) (mO : Mem 64) =>
      let ⟨iV, ⟨⟩⟩ := args
      iV.toNat ≤ n ∧ remi = n - iV.toNat ∧
      ∃ (ptO qnO : Nat) (pool0O pool1O qmO : List (BitVec 32)) (qsO qlO qhO : List (BitVec 64)),
        Sp0MulOk s pool0 pool1 qm qs ql qh ptO qnO pool0O pool1O qmO qsO qlO qhO ∧
        (∀ ρ : Nat → Bool,
          polyEval w (cSig g ρ bindArr)
              (if s.pc.toNat = 0 then pool0O else pool1O) qmO qlO qhO qnO =
            outSum w (cSig g ρ bindArr) ((outRefArr.take w).map BitVec.toNat) 0 -
              inSum w (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
                ((inNetArr.take iV.toNat).map BitVec.toNat) 0 *
              inSum w (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
                (((inNetArr.drop n).take n).map BitVec.toNat) 0) ∧
        Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1 ts0 tl0 th0
          ts1 tl1 th1 ptO qnO pool0O pool1O qmO qsO qlO qhO restQ R0 mO) ?_ ?_
  · intro Ji remi ⟨iV, ⟨⟩⟩ mO hreci
      ⟨hi_le, _, ptO, qnO, pool0O, pool1O, qmO, qsO, qlO, qhO,
        ⟨hptO, hqnO, hp0O, hp1O, hqmO, hqsO, hqlO, hqhO, hSlO, hSortedO, hSigO, hWO⟩,
        hEvO, hmO⟩
    dsimp only [Sp0MulHeap] at hmO
    have mkHmO : True → _ := fun _ => hmO
    obtain ⟨RtO_opq, hmO_fast⟩ : ∃ RtO_opq : Mem 64 → Prop,
        (arCtxMem cx (Sp0LoopState s ptO qnO) ⋆ RtO_opq) mO := ⟨_, by framecalc using hmO⟩
    clear hmO
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : iV.toNat < n := by
            dsimp only [n]; rw [← hBind.in_eq]
            simpa [Sp0LoopState, Nat.shiftRight_eq_div_pow] using hc
          have hi_in : iV.toNat < inNetArr.length := by have := hBind.in_len; omega
          let kInv (kN pt qn : Nat) (p0 p1 qmC : List (BitVec 32))
              (qsC qlC qhC : List (BitVec 64)) (mK : Mem 64) : Prop :=
            Sp0MulOk s pool0 pool1 qm qs ql qh pt qn p0 p1 qmC qsC qlC qhC ∧
            (∀ ρ : Nat → Bool,
              polyEval w (cSig g ρ bindArr) (if s.pc.toNat = 0 then p0 else p1) qmC qlC qhC qn =
                outSum w (cSig g ρ bindArr) ((outRefArr.take w).map BitVec.toNat) 0 -
                  inSum w (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
                    ((inNetArr.take iV.toNat).map BitVec.toNat) 0 *
                  inSum w (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
                    (((inNetArr.drop n).take n).map BitVec.toNat) 0 -
                  inTerm w (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
                    (inNetArr.getD iV.toNat 0#32).toNat iV.toNat *
                  inSum w (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
                    (((inNetArr.drop n).take kN).map BitVec.toNat) 0) ∧
            Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1 ts0 tl0 th0
              ts1 tl1 th1 pt qn p0 p1 qmC qsC qlC qhC restQ R0 mK
          refine wp_loop_group (fun (remk : Nat) ⟨kV, ⟨⟩⟩ (mK : Mem 64) =>
              kV.toNat ≤ n ∧ remk = n - kV.toNat ∧
              ∃ pt qn p0 p1 qmC qsC qlC qhC, kInv kV.toNat pt qn p0 p1 qmC qsC qlC qhC mK) ?_ ?_
          · intro Jk remk ⟨kV, ⟨⟩⟩ mK hreck
              ⟨hk_le, _, ptK, qnK, pool0K, pool1K, qmK, qsK, qlK, qhK,
                ⟨hptK, hqnK, hp0K, hp1K, hqmK, hqsK, hqlK, hqhK, hSlK, hSortedK,
                  hSigK, hWK⟩, hEvK, hmK⟩
            dsimp only [Sp0MulHeap] at hmK
            have mkHmK : True → _ := fun _ => hmK; clear hmK
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hk_lt : kV.toNat < n := by
                    dsimp only [n]; rw [← hBind.in_eq]
                    simpa [Sp0LoopState, Nat.shiftRight_eq_div_pow] using hc
                  have hnk_in : n + kV.toNat < inNetArr.length := by have := hBind.in_len; omega
                  have hkp1 : (kV + 1#32).toNat = kV.toNat + 1 :=
                    bv32_succ_toNat (by have := s.n_in.isLt; omega)
                  refine wp_join_group (fun (_ : Tup Val []) mJ =>
                      ∃ pt' qn' pool0' pool1' qm' qs' ql' qh',
                        kInv (kV.toNat + 1) pt' qn' pool0' pool1' qm' qs' ql' qh' mJ) ?_ ?_
                  · rintro JJ ⟨⟩ mJ ⟨pt', qn', pool0', pool1', qm', qs', ql', qh',
                      ⟨hpt', hqn', hp0', hp1', hqm', hqs', hql', hqh', hSl', hSorted',
                        hSig', hW'⟩, hEv', hmJ⟩
                    have mkHmJ : True → _ := fun _ => hmJ; clear hmJ
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        try refine FC.Head.head_wp_jump rfl rfl ?_
                        refine hreck (n - (kV + 1#32).toNat) (kV + 1#32, ⟨⟩) mJ (by omega)
                          ⟨by omega, rfl, pt', qn', pool0', pool1', qm', qs', ql', qh',
                            ⟨hpt', hqn', hp0', hp1', hqm', hqs', hql', hqh', hSl', hSorted',
                              hSig', hW'⟩, ?_, mkHmJ trivial⟩
                        intro ρ; rw [hkp1]; exact hEv' ρ
                  · intro JJ hJJ
                    refine Eq.mp (by
                      dsimp +zetaDelta only [sp0KBodyExpr, ar_build_sp0_body,
                        sp0FindElse, sp0StepStraight]
                      rfl)
                      (sp0_k_body_wp Γ hAddQ hCneg hCpow2 rfl hn_eq hn_ge1 hi_lt
                        hk_lt hpc htc hptK hqnK hqcap32 hpcap32 hnnets hnn2 hp0K hp1K
                        hp0_len hp1_len hqmK hqsK hqlK hqhK hqm_len hqs_len hql_len
                        hqh_len hns hMasks hBind hPart h2n_eq hi_in hnk_in hSlK
                        hSortedK hSigK hWK (fun ρ => hw ▸ hEvK ρ) (mkHmK trivial) hFail
                        (fun ys m' ⟨pt', qn', pool0', pool1', qm', qs', ql', qh',
                          hpt', hqn', hp0', hp1', hqm', hqs', hql', hqh',
                          hSl', hSorted', hSig', hW', hEv', hm'⟩ =>
                          hJJ ys m' ⟨pt', qn', pool0', pool1', qm', qs', ql', qh',
                            ⟨hpt', hqn', hp0', hp1', hqm', hqs', hql', hqh',
                              hSl', hSorted', hSig', hW'⟩,
                            fun ρ => hw ▸ hEv' ρ, hm'⟩))
              · ftactic =>
                  have hk_done : kV.toNat = n := by
                    have hc' : ¬ kV.toNat < s.n_in.toNat / 2 := by
                      simpa [Sp0LoopState, Nat.shiftRight_eq_div_pow] using hc
                    have hn_eq' : s.n_in.toNat / 2 = n := by dsimp only [n]; rw [hBind.in_eq]
                    omega
                  rw [hk_done] at hEvK
                  have hip1 : (iV + 1#32).toNat = iV.toNat + 1 :=
                    bv32_succ_toNat (by have := s.n_in.isLt; omega)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      try refine FC.Head.head_wp_jump rfl rfl ?_
                      refine hreci (n - (iV + 1#32).toNat) (iV + 1#32, ⟨⟩) mK (by omega)
                        ⟨by omega, rfl, ptK, qnK, pool0K, pool1K, qmK, qsK, qlK, qhK,
                          ⟨hptK, hqnK, hp0K, hp1K, hqmK, hqsK, hqlK, hqhK, hSlK, hSortedK,
                            hSigK, hWK⟩, ?_, mkHmK trivial⟩
                      intro ρ; rw [hip1]
                      exact sp0_loop2_row_done (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
                        inNetArr hi_in _ _ _ (hEvK ρ)
          · intro Jk hJk
            refine FC.Head.head_wp_jump rfl rfl (hJk n (0#32, ⟨⟩) mO
              ⟨Nat.zero_le _, rfl, ptO, qnO, pool0O, pool1O, qmO, qsO, qlO, qhO,
                ⟨hptO, hqnO, hp0O, hp1O, hqmO, hqsO, hqlO, hqhO, hSlO, hSortedO, hSigO, hWO⟩,
                ?_, mkHmO trivial⟩)
            intro ρ
            rw [BitVec.toNat_zero, List.take_zero, List.map_nil, inSum,
              show (0 : BitVec w) = 0#w from rfl, BitVec.mul_zero, BitVec.sub_zero]
            exact hEvO ρ
      · ftactic =>
          exact hFail hptO hqnO hp0O hp1O hqmO hqsO hqlO hqhO (mkHmO trivial)
      · ftactic =>
          have hi_done : iV.toNat = n := by
            have hc' : ¬ iV.toNat < s.n_in.toNat / 2 := by
              simpa [Sp0LoopState, Nat.shiftRight_eq_div_pow] using ‹¬ iV.toNat < _›
            have hn_eq' : s.n_in.toNat / 2 = n := by dsimp only [n]; rw [hBind.in_eq]
            omega
          rw [hi_done] at hEvO
          have hqn_tcap : qnO ≤ s.tcap.toNat := by
            have hqn32 : (BitVec.ofNat 32 qnO).toNat = qnO := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : qnO < 2 ^ 32)]
            have hc' : ¬ s.tcap.toNat < (BitVec.ofNat 32 qnO).toNat := by
              simpa [Sp0LoopState] using hc
            omega
          exact sp0_merge_exit_ok Γ hMerge hpc htc htcap30 hqcap32 hptO hqnO hqn_tcap
            htm0_len htm1_len hts0_len htl0_len hth0_len hts1_len htl1_len hth1_len
            hp0O hp1O hqmO hqsO hqlO hqhO hp0_len hp1_len hqm_len hqs_len hql_len
            hqh_len hix_len hix2_len hix_eq (sp0TargetEval s.spec s.modW g) hMasks
            hBind hSlO hSortedO hSigO hWO
            (fun ρ => (hw ▸ hEvO ρ).trans (sp0_done_eval_eq hBind hns ρ))
            hqBack (mkHmO trivial) hExitQ
  · intro Ji hJi
    refine FC.Head.head_wp_jump rfl rfl (hJi n (0#32, ⟨⟩) mL
      ⟨Nat.zero_le _, rfl, pt, qn, pool0C, pool1C, qmC, qsC, qlC, qhC, hOk, ?_, mkHmL trivial⟩)
    intro ρ
    rw [BitVec.toNat_zero, List.take_zero, List.map_nil, inSum,
      show (0 : BitVec w) = 0#w from rfl, BitVec.zero_mul, BitVec.sub_zero]
    exact hEv ρ

private theorem sp0_mul_loop_wp (Γ : T.Env) (hAddQ : Γ.Has "ar_add_q" arAddQSpec)
    (hMerge : Γ.Has "ar_merge_products" arMergeProductsSpec)
    (hCneg : Γ.Has "ar_cneg" arCnegSpec) (hCpow2 : Γ.Has "ar_cpow2" arCpow2Spec)
    {cx : Val i64} {Q : Post [.bool]} {X : XPost} {w : Nat} {s : ArCtxState} {g : Aig}
    {bindArr inNetArr outRefArr partnerArr olit ruleN tm0 tm1 : List (BitVec 32)}
    {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)} {pool0 pool1 qm : List (BitVec 32)}
    {qs ql qh : List (BitVec 64)} {ix ix2 bx vqOff vq : List (BitVec 32)}
    {vqSkip : List (BitVec 8)} {restQ R : Mem 64 → Prop} {m : Mem 64}
    (hw : w = s.modW) (hns : s.spec ≠ 2#32) (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2)
    (htcap30 : s.tcap.toNat < 2 ^ 30) (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32)
    (hpcap32 : s.pcap.toNat < 2 ^ 32) (hnnets : s.n_nets.toNat ≤ 0x3FFFFFFF)
    (hnn2 : 2 * s.n_nets.toNat < 2 ^ 32)
    (htm0_len : s.tcap.toNat ≤ tm0.length) (htm1_len : s.tcap.toNat ≤ tm1.length)
    (hts0_len : s.tcap.toNat ≤ ts0.length) (htl0_len : s.tcap.toNat ≤ tl0.length)
    (hth0_len : s.tcap.toNat ≤ th0.length) (hts1_len : s.tcap.toNat ≤ ts1.length)
    (htl1_len : s.tcap.toNat ≤ tl1.length) (hth1_len : s.tcap.toNat ≤ th1.length)
    (hp0_len : s.pcap.toNat ≤ pool0.length) (hp1_len : s.pcap.toNat ≤ pool1.length)
    (hqm_len : s.qcap.toNat ≤ qm.length) (hqs_len : s.qcap.toNat ≤ qs.length)
    (hql_len : s.qcap.toNat ≤ ql.length) (hqh_len : s.qcap.toNat ≤ qh.length)
    (hix_len : s.qcap.toNat ≤ ix.length) (hix2_len : s.qcap.toNat ≤ ix2.length)
    (hix_eq : ix.length = ix2.length) (hMasks : MasksOk s.modW s.mlo s.mhi)
    (hBind : BindRep s g bindArr inNetArr outRefArr)
    (hPart : ∀ ρ : Nat → Bool, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr)
    (hqBack : ∀ s' qm' qs' ql' qh', s'.qm = s.qm → s'.qs = s.qs → s'.ql = s.ql →
      s'.qh = s.qh → s'.ix = s.ix → s'.ix2 = s.ix2 → s'.bx = s.bx → s'.vq_off = s.vq_off →
      s'.vq = s.vq → s'.vq_skip = s.vq_skip → qm'.length = qm.length →
      qMem s' qm' qs' ql' qh' ix ix2 bx vqOff vq vqSkip =
        (array (t := i32) s'.qm qm' ⋆ array64 s'.qs qs' ⋆ array64 s'.ql ql' ⋆
          array64 s'.qh qh' ⋆ restQ))
    (hm : (arCtxMem cx (Sp0LoopState s 0 0) ⋆ array (t := i32) s.bind bindArr ⋆
      array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
      array (t := i32) s.partner partnerArr ⋆
      tMem (Sp0LoopState s 0 0) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
      array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆ restQ ⋆
      (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) m)
    (hFail : ∀ {ptF qnF : Nat} {pool0F pool1F qmF : List (BitVec 32)}
        {qsF qlF qhF : List (BitVec 64)} {mF : Mem 64},
      ptF ≤ s.pcap.toNat → qnF ≤ s.qcap.toNat → pool0F.length = pool0.length →
      pool1F.length = pool1.length → qmF.length = qm.length → qsF.length = qs.length →
      qlF.length = ql.length → qhF.length = qh.length →
      (arCtxMem cx (Sp0LoopState s ptF qnF) ⋆ array (t := i32) s.bind bindArr ⋆
        array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
        array (t := i32) s.partner partnerArr ⋆
        tMem (Sp0LoopState s ptF qnF) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0F pool1F ⋆
        array (t := i32) s.qm qmF ⋆ array64 s.qs qsF ⋆ array64 s.ql qlF ⋆ array64 s.qh qhF ⋆
        restQ ⋆ (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) mF →
      Q (false, ⟨⟩) mF)
    (hExitQ : ∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
        (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
        (pool0' pool1' qm' : List (BitVec 32)) (qs' ql' qh' : List (BitVec 64))
        (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
      s'.pc.toNat < 2 → s'.tc.toNat < 2 → s'.tn.toNat ≤ s.tcap.toNat →
      s'.ptop.toNat ≤ s.pcap.toNat → s'.qn.toNat ≤ s.qcap.toNat →
      s' = { s with
        tc := s'.tc, tn := s'.tn, ptop := s'.ptop, qn := s'.qn,
        ix := s'.ix, ix2 := s'.ix2 } →
      tm0'.length = tm0.length → tm1'.length = tm1.length → ts0'.length = ts0.length →
      tl0'.length = tl0.length → th0'.length = th0.length → ts1'.length = ts1.length →
      tl1'.length = tl1.length → th1'.length = th1.length → pool0'.length = pool0.length →
      pool1'.length = pool1.length → qm'.length = qm.length → qs'.length = qs.length →
      ql'.length = ql.length → qh'.length = qh.length →
      ((s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧ ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
       (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧ ix'.length = ix2.length ∧ ix2'.length = ix.length)) →
      (ok = true →
        (∀ i < s'.tn.toNat,
          MonoSliceOk (if s'.pc.toNat = 0 then pool0' else pool1')
              ((if s'.tc.toNat = 0 then tm0' else tm1').getD i 0#32).toNat s'.ptop.toNat ∧
          ((if s'.pc.toNat = 0 then pool0' else pool1').getD
            ((if s'.tc.toNat = 0 then tm0' else tm1').getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        (∀ i < s'.tn.toNat, MonoSorted (if s'.pc.toNat = 0 then pool0' else pool1')
            ((if s'.tc.toNat = 0 then tm0' else tm1').getD i 0#32).toNat) ∧
        SigOk (if s'.pc.toNat = 0 then pool0' else pool1')
          (if s'.tc.toNat = 0 then tm0' else tm1')
          (if s'.tc.toNat = 0 then ts0' else ts1') s'.tn.toNat ∧
        monoTotalWords (if s'.pc.toNat = 0 then pool0' else pool1')
          (if s'.tc.toNat = 0 then tm0' else tm1') s'.tn.toNat ≤ s'.ptop.toNat ∧
        ∀ ρ : Nat → Bool,
          polyEval s.modW (cSig g ρ bindArr) (if s'.pc.toNat = 0 then pool0' else pool1')
              (if s'.tc.toNat = 0 then tm0' else tm1') (if s'.tc.toNat = 0 then tl0' else tl1')
              (if s'.tc.toNat = 0 then th0' else th1') s'.tn.toNat =
            sp0TargetEval s.spec s.modW g ρ) →
      (arCtxMem cx s' ⋆ array (t := i32) s'.bind bindArr ⋆ array (t := i32) s'.in_net inNetArr ⋆
        array (t := i32) s'.out_ref outRefArr ⋆ array (t := i32) s'.partner partnerArr ⋆
        tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆
        qMem s' qm' qs' ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆
        (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) m' →
      Q (ok, ⟨⟩) m') :
    wp Γ Q X (sp0FindElse 20 (ar_build_sp0_body Val Cont (cx, ()))) m := by
  let R0 := array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R
  have hs_modW : w = s.n_out.toNat := by rw [hw]; simp [ArCtxState.modW, hns]
  have hout_bd : 1 ≤ w ∧ w ≤ 128 := by rw [hw]; exact hBind.out_bounds
  have hnin_lt : s.n_in.toNat = g.I := hBind.in_eq
  have heven_I : g.I % 2 = 0 ∧ 2 ≤ g.I := hBind.i_even hns
  have hn_eq : (s.n_in >>> (1 : Nat)).toNat = g.I / 2 := by
    rw [BitVec.toNat_ushiftRight, hnin_lt, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  let nV : BitVec 32 := s.n_in >>> (1 : Nat); let n : Nat := g.I / 2
  have hn_ge1 : 1 ≤ n := by omega
  have h2n_eq : 2 * n = g.I := by omega
  have mkHm0 : True → _ := fun _ => hm
  obtain ⟨Rt0_opq, hm0_fast⟩ : ∃ Rt0_opq : Mem 64 → Prop,
      (arCtxMem cx (Sp0LoopState s 0 0) ⋆ Rt0_opq) m := ⟨_, by framecalc using hm⟩
  clear hm; dsimp only [ar_build_sp0_body]; simp only [sp0FindElse, sp0StepStraight]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i32]) (mL : Mem 64) =>
          let ⟨jV, ⟨⟩⟩ := args
          jV.toNat ≤ w ∧ rem = w - jV.toNat ∧
          ∃ (pt qn : Nat) (pool0C pool1C qmC : List (BitVec 32)) (qsC qlC qhC : List (BitVec 64)),
            Sp0MulOk s pool0 pool1 qm qs ql qh pt qn pool0C pool1C qmC qsC qlC qhC ∧
            (∀ ρ : Nat → Bool,
              polyEval w (cSig g ρ bindArr)
                  (if s.pc.toNat = 0 then pool0C else pool1C) qmC qlC qhC qn =
                outSum w (cSig g ρ bindArr)
                  ((outRefArr.take jV.toNat).map BitVec.toNat) 0) ∧
            Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
              pt qn pool0C pool1C qmC qsC qlC qhC restQ R0 mL) ?_ ?_
      · intro J1 rem ⟨jV, ⟨⟩⟩ mL hrec1
          ⟨hj_le, _, pt, qn, pool0C, pool1C, qmC, qsC, qlC, qhC,
            ⟨hpt, hqn, hp0C, hp1C, hqmC, hqsC, hqlC, hqhC, hSl, hSorted, hSig, hW⟩, hEv, hmL⟩
        dsimp only [Sp0MulHeap] at hmL
        have mkHmL : True → _ := fun _ => hmL
        obtain ⟨RtL_opq, hmL_fast⟩ : ∃ RtL_opq : Mem 64 → Prop,
            (arCtxMem cx (Sp0LoopState s pt qn) ⋆ array (t := i32) s.out_ref outRefArr ⋆
             RtL_opq) mL := ⟨_, by framecalc using hmL⟩
        clear hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : jV.toNat < w := by rw [hs_modW]; exact hc
              have hj_arr : jV.toNat < outRefArr.length := by have := hBind.out_len; omega
              let rf := outRefArr[jV.toNat]'hj_arr
              have hrf_eq : rf = outRefArr.getD jV.toNat 0#32 :=
                (getD_eq_getElem outRefArr 0#32 hj_arr).symm
              have hrf2 :
                  (2#32 * ((outRefArr[jV.toNat]'hj_arr) >>> (1 : Nat))).toNat =
                    2 * (rf >>> 1#32).toNat := by
                change (2#32 * (rf >>> (1 : Nat))).toNat = 2 * (rf >>> (1 : Nat)).toNat
                have := rf.isLt
                rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
                  BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
                  Nat.mod_eq_of_lt (by omega)]
              let Rcp1 := array (t := i32) s.bind bindArr ⋆ array (t := i32) s.in_net inNetArr ⋆
                array (t := i32) s.out_ref outRefArr ⋆ array (t := i32) s.partner partnerArr ⋆
                tMem (Sp0LoopState s pt qn) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0C pool1C ⋆
                array (t := i32) s.qm qmC ⋆ array64 s.qs qsC ⋆ array64 s.ql qlC ⋆
                array64 s.qh qhC ⋆ restQ ⋆ R0
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_of_spec _ _ (hCpow2 _ _ _ _
                    ⟨Sp0LoopState s pt qn, Rcp1, hMasks,
                      by have hm := mkHmL trivial; dsimp only [Arg.val, Rcp1]; framecalc using hm,
                      fun l0 h0 hlh0 => ?_⟩)
                  have hlh0' : coeff128 w l0 h0 = BitVec.ofNat w (2 ^ jV.toNat) := by
                    change coeff128 s.modW l0 h0 =
                      if jV.toNat < 128 then BitVec.ofNat s.modW (2 ^ jV.toNat)
                      else 0#(s.modW) at hlh0
                    simp only [show jV.toNat < 128 by omega, ite_true] at hlh0
                    rw [hw]; exact hlh0
                  refine wp_join_group (fun (_ : Tup Val [i64, i64]) mJ1 =>
                      ∃ (pt' qn' : Nat) (pool0' pool1' qm' : List (BitVec 32))
                        (qs' ql' qh' : List (BitVec 64)),
                        Sp0MulOk s pool0 pool1 qm qs ql qh pt' qn' pool0' pool1' qm' qs' ql' qh' ∧
                        (∀ ρ : Nat → Bool,
                          polyEval w (cSig g ρ bindArr)
                              (if s.pc.toNat = 0 then pool0' else pool1') qm' ql' qh' qn' =
                            outSum w (cSig g ρ bindArr)
                              ((outRefArr.take (jV.toNat + 1)).map BitVec.toNat) 0) ∧
                        Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1 ts0 tl0 th0
                          ts1 tl1 th1 pt' qn' pool0' pool1' qm' qs' ql' qh' restQ R0 mJ1) ?_ ?_
                  · rintro JJ1 ⟨_, _, ⟨⟩⟩ mJ1 ⟨pt', qn', pool0', pool1', qm', qs', ql', qh',
                      ⟨hpt', hqn', hp0', hp1', hqm', hqs', hql', hqh', hSl', hSorted', hSig',
                        hW'⟩, hEv', hmJ1⟩
                    have mkHmJ1 : True → _ := fun _ => hmJ1; clear hmJ1
                    have hjp1 : (jV + 1#32).toNat = jV.toNat + 1 := bv32_succ_toNat (by omega)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        try refine FC.Head.head_wp_jump rfl rfl ?_
                        refine hrec1 (w - (jV + 1#32).toNat) (jV + 1#32, ⟨⟩) mJ1 (by omega)
                          ⟨by omega, rfl, pt', qn', pool0', pool1', qm', qs', ql', qh',
                            ⟨hpt', hqn', hp0', hp1', hqm', hqs', hql', hqh', hSl', hSorted',
                              hSig', hW'⟩, ?_, mkHmJ1 trivial⟩
                        intro ρ; rw [hjp1]; exact hEv' ρ
                  · intro JJ1 hJJ1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hodd : (rf &&& 1#32) ≠ 0#32 := hc
                          refine sp0_call_addQ_wp Γ hAddQ 0 0 0 rfl rfl rfl rfl hpt hqn hpc htc
                            hqcap32 hpcap32 hnnets hnn2 hp0C hp1C hp0_len hp1_len hqmC hqsC hqlC
                            hqhC hqm_len hqs_len hql_len hqh_len hMasks hPart hSl hSorted hSig
                            (fun h => by cases h) hW (mkHmL trivial) hFail
                            (fun pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                              hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1 hSig1
                              hW1 hEv1 hm1 => by
                              let Rcn1 := array (t := i32) s.bind bindArr ⋆
                                array (t := i32) s.in_net inNetArr ⋆
                                array (t := i32) s.out_ref outRefArr ⋆
                                array (t := i32) s.partner partnerArr ⋆
                                tMem (Sp0LoopState s pt1 qn1) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
                                  pool0_1 pool1_1 ⋆
                                array (t := i32) s.qm qm1 ⋆ array64 s.qs qs1 ⋆ array64 s.ql ql1 ⋆
                                array64 s.qh qh1 ⋆ restQ ⋆ R0
                              have mkHm1 : True → _ := fun _ => hm1; clear hm1
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_call_of_spec _ _ (hCneg _ _ _ _
                                    ⟨Sp0LoopState s pt1 qn1, Rcn1, hMasks,
                                      by have hm := mkHm1 trivial
                                         dsimp only [Arg.val, Rcn1]; framecalc using hm,
                                      fun l1 h1 hlh1 => ?_⟩)
                                  have hlh1' : coeff128 w l1 h1 = -coeff128 w l0 h0 := by
                                    change coeff128 s.modW l1 h1 = -coeff128 s.modW l0 h0 at hlh1
                                    rw [hw]; exact hlh1
                                  refine sp0_call_addQ_wp Γ hAddQ 1 (2 * (rf >>> 1#32).toNat) 0 rfl
                                    (by dsimp only [Arg.val, lift2]; exact hrf2)
                                    rfl rfl hpt1 hqn1 hpc htc hqcap32 hpcap32
                                    hnnets hnn2 hp0_1 hp1_1 hp0_len hp1_len hqm1 hqs1 hql1 hqh1
                                    hqm_len hqs_len hql_len hqh_len hMasks hPart hSl1 hSorted1 hSig1
                                    (fun h => by cases h) hW1 (mkHm1 trivial) hFail
                                    (fun pt2 qn2 pool0_2 pool1_2 qm2 qs2 ql2 qh2 m2
                                      hpt2 hqn2 hp0_2 hp1_2 hqm2 hqs2 hql2 hqh2 hSl2 hSorted2
                                      hSig2 hW2 hEv2 hm2 => by
                                      refine FC.Head.head_wp_jump rfl rfl (hJJ1 (l1, h1, ⟨⟩) m2
                                        ⟨pt2, qn2, pool0_2, pool1_2, qm2, qs2, ql2, qh2,
                                          ⟨hpt2, hqn2, hp0_2, hp1_2, hqm2, hqs2, hql2, hqh2,
                                            hSl2, hSorted2, hSig2, hW2⟩, ?_, hm2⟩)
                                      intro ρ; have hEv2' := hw ▸ hEv2 ρ; have hEv1' := hw ▸ hEv1 ρ
                                      rw [hEv2', hEv1', hEv ρ, BitVec.add_assoc,
                                        sp0_outSum_take_succ w (cSig g ρ bindArr) outRefArr hj_arr,
                                        ← hrf_eq]
                                      exact congrArg (_ + ·) (sp0_out_step_odd w
                                        (cSig g ρ bindArr) rf hodd hlh0' hlh1')))
                      · ftactic =>
                          have heven : (rf &&& 1#32) = 0#32 := hc
                          refine sp0_call_addQ_wp Γ hAddQ 1 (2 * (rf >>> 1#32).toNat) 0 rfl
                            (by dsimp only [Arg.val, lift2]; exact hrf2)
                            rfl rfl hpt hqn hpc htc hqcap32 hpcap32
                            hnnets hnn2 hp0C hp1C hp0_len hp1_len hqmC hqsC hqlC hqhC
                            hqm_len hqs_len hql_len hqh_len hMasks hPart hSl hSorted hSig
                            (fun h => by cases h) hW (mkHmL trivial) hFail
                            (fun pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                              hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1 hSig1
                              hW1 hEv1 hm1 => by
                              refine FC.Head.head_wp_jump rfl rfl (hJJ1 (l0, h0, ⟨⟩) m1
                                ⟨pt1, qn1, pool0_1, pool1_1, qm1, qs1, ql1, qh1,
                                  ⟨hpt1, hqn1, hp0_1, hp1_1, hqm1, hqs1, hql1, hqh1,
                                    hSl1, hSorted1, hSig1, hW1⟩, ?_, hm1⟩)
                              intro ρ; have hEv1' := hw ▸ hEv1 ρ
                              rw [hEv1', hEv ρ,
                                sp0_outSum_take_succ w (cSig g ρ bindArr) outRefArr hj_arr,
                                ← hrf_eq]
                              exact congrArg (_ + ·)
                                (sp0_out_step_even w (cSig g ρ bindArr) rf heven hlh0'))
          · ftactic =>
              have hj_done : jV.toNat = w := by
                have hc' : ¬ jV.toNat < s.n_out.toNat := by simpa [Sp0LoopState] using hc
                omega
              rw [hj_done] at hEv
              exact Eq.mp (by
                dsimp +zetaDelta only [sp0MulLoop2Expr, ar_build_sp0_body,
                  sp0FindElse, sp0StepStraight]
                rfl)
                (sp0_mul_loop2_wp Γ hAddQ hMerge hCneg hCpow2 hw hns hpc htc htcap30 hqcap32
                  hpcap32 hnnets hnn2 htm0_len htm1_len hts0_len htl0_len hth0_len hts1_len
                  htl1_len hth1_len hp0_len hp1_len hqm_len hqs_len hql_len hqh_len hix_len
                  hix2_len hix_eq hMasks hBind hPart
                  ⟨hpt, hqn, hp0C, hp1C, hqmC, hqsC, hqlC, hqhC, hSl, hSorted, hSig, hW⟩ hEv
                  hqBack (mkHmL trivial) hFail hExitQ)
      · intro J1 hJ1
        refine FC.Head.head_wp_jump rfl rfl (hJ1 w (0#32, ⟨⟩) m
          ⟨Nat.zero_le _, rfl, 0, 0, pool0, pool1, qm, qs, ql, qh,
            ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, rfl,
              fun _ h0 => absurd h0 (Nat.not_lt_zero _),
              fun _ h0 => absurd h0 (Nat.not_lt_zero _), sigOk_empty _ _ _,
              by simp [monoTotalWords]⟩,
            fun _ => by rw [polyEval_zero]; simp [outSum], mkHm0 trivial⟩)

/-! ## 2. WP Proof: `ar_build_sp0_wp` -/

/-- WP soundness proof for `ar_build_sp0` against `arBuildSp0Spec`. -/
public theorem ar_build_sp0_wp (Γ : T.Env)
    (hAddQ : Γ.Has "ar_add_q" arAddQSpec)
    (hMerge : Γ.Has "ar_merge_products" arMergeProductsSpec)
    (hCneg : Γ.Has "ar_cneg" arCnegSpec)
    (hCpow2 : Γ.Has "ar_cpow2" arCpow2Spec) :
    ∀ xs m Q X, arBuildSp0Spec xs m Q X → Func.wp Γ ar_build_sp0_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, g, bindArr, inNetArr, outRefArr, partnerArr, olit, ruleN,
      tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1, qm, qs, ql, qh,
      ix, ix2, bx, vqOff, vq, vqSkip, R,
      hpc, htc, htcap30, _hqcap16, hqcap32, hpcap32, hnnets, hnn2, _hspec,
      holit_len, holit_eq, hruleN_len,
      htm0_len, htm1_len, hts0_len, htl0_len, hth0_len, hts1_len, htl1_len, hth1_len,
      hp0_len, hp1_len, hqm_len, hqs_len, hql_len, hqh_len, hix_len, hix2_len, hix_eq,
      hMasks, hBind, hPart, hm, hQ⟩
  let R0 : Mem 64 → Prop := array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R
  obtain ⟨restQ, hqEq, hqBack⟩ := qMem_focus_q s qm qs ql qh ix ix2 bx vqOff vq vqSkip
  have hFail : ∀ {ptF qnF : Nat} {pool0F pool1F qmF : List (BitVec 32)}
      {qsF qlF qhF : List (BitVec 64)} {mF : Mem 64},
      ptF ≤ s.pcap.toNat → qnF ≤ s.qcap.toNat →
      pool0F.length = pool0.length → pool1F.length = pool1.length →
      qmF.length = qm.length → qsF.length = qs.length →
      qlF.length = ql.length → qhF.length = qh.length →
      (arCtxMem cx (Sp0LoopState s ptF qnF) ⋆ array (t := i32) s.bind bindArr ⋆
        array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
        array (t := i32) s.partner partnerArr ⋆
        tMem (Sp0LoopState s ptF qnF) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0F pool1F ⋆
        array (t := i32) s.qm qmF ⋆ array64 s.qs qsF ⋆ array64 s.ql qlF ⋆
        array64 s.qh qhF ⋆ restQ ⋆ R0) mF →
      Q (false, ⟨⟩) mF := by
    intro ptF qnF pool0F pool1F qmF qsF qlF qhF mF hptF hqnF hp0F hp1F hqmF hqsF hqlF hqhF hmF
    have hptF_nat : (Sp0LoopState s ptF qnF).ptop.toNat = ptF := by
      dsimp only [Sp0LoopState]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptF < 2 ^ 64)]
    have hqnF_nat : (Sp0LoopState s ptF qnF).qn.toNat = qnF := by
      dsimp only [Sp0LoopState]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : qnF < 2 ^ 32)]
    refine hQ false (Sp0LoopState s ptF qnF) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
      pool0F pool1F qmF qsF qlF qhF ix ix2 mF hpc htc (by simp [Sp0LoopState])
      (by rw [hptF_nat]; exact hptF) (by rw [hqnF_nat]; exact hqnF) rfl
      rfl rfl rfl rfl rfl rfl rfl rfl hp0F hp1F hqmF hqsF hqlF hqhF
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (fun h => by cases h) ?_
    have hm_pk := buildSp0_pack_mem (cx := cx) (s := s) (s' := Sp0LoopState s ptF qnF)
      (bindArr := bindArr) (inNetArr := inNetArr) (outRefArr := outRefArr)
      (partnerArr := partnerArr) (tm0 := tm0) (tm1 := tm1) (ts0 := ts0) (tl0 := tl0)
      (th0 := th0) (ts1 := ts1) (tl1 := tl1) (th1 := th1) (pool0 := pool0F) (pool1 := pool1F)
      (qm := qmF) (qs := qsF) (ql := qlF) (qh := qhF) (ix := ix) (ix2 := ix2) (bx := bx)
      (vqOff := vqOff) (vq := vq) (vqSkip := vqSkip) (R := R0) (m := mF) rfl (by
        rw [hqBack (Sp0LoopState s ptF qnF) qmF qsF qlF qhF rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl hqmF]
        framecalc using hmF)
    have hol_pt : (Sp0LoopState s ptF qnF).olit = s.olit := rfl
    have hrn_pt : (Sp0LoopState s ptF qnF).rule_n = s.rule_n := rfl
    rw [hol_pt, hrn_pt]
    dsimp only [R0] at hm_pk; framecalc using hm_pk
  have hExitQ : ∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
      (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
      (pool0' pool1' qm' : List (BitVec 32)) (qs' ql' qh' : List (BitVec 64))
      (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
      s'.pc.toNat < 2 → s'.tc.toNat < 2 → s'.tn.toNat ≤ s.tcap.toNat →
      s'.ptop.toNat ≤ s.pcap.toNat → s'.qn.toNat ≤ s.qcap.toNat →
      s' = { s with
        tc := s'.tc, tn := s'.tn, ptop := s'.ptop, qn := s'.qn, ix := s'.ix, ix2 := s'.ix2 } →
      tm0'.length = tm0.length → tm1'.length = tm1.length →
      ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
      ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
      pool0'.length = pool0.length → pool1'.length = pool1.length →
      qm'.length = qm.length → qs'.length = qs.length →
      ql'.length = ql.length → qh'.length = qh.length →
      ((s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧ ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
       (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧ ix'.length = ix2.length ∧ ix2'.length = ix.length)) →
      (ok = true →
        (∀ i < s'.tn.toNat,
          MonoSliceOk (if s'.pc.toNat = 0 then pool0' else pool1')
              ((if s'.tc.toNat = 0 then tm0' else tm1').getD i 0#32).toNat s'.ptop.toNat ∧
          ((if s'.pc.toNat = 0 then pool0' else pool1').getD
            ((if s'.tc.toNat = 0 then tm0' else tm1').getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        (∀ i < s'.tn.toNat,
          MonoSorted (if s'.pc.toNat = 0 then pool0' else pool1')
            ((if s'.tc.toNat = 0 then tm0' else tm1').getD i 0#32).toNat) ∧
        SigOk (if s'.pc.toNat = 0 then pool0' else pool1')
          (if s'.tc.toNat = 0 then tm0' else tm1') (if s'.tc.toNat = 0 then ts0' else ts1')
          s'.tn.toNat ∧
        monoTotalWords (if s'.pc.toNat = 0 then pool0' else pool1')
          (if s'.tc.toNat = 0 then tm0' else tm1') s'.tn.toNat ≤ s'.ptop.toNat ∧
        ∀ ρ : Nat → Bool,
          polyEval s.modW (cSig g ρ bindArr) (if s'.pc.toNat = 0 then pool0' else pool1')
              (if s'.tc.toNat = 0 then tm0' else tm1') (if s'.tc.toNat = 0 then tl0' else tl1')
              (if s'.tc.toNat = 0 then th0' else th1') s'.tn.toNat =
            sp0TargetEval s.spec s.modW g ρ) →
      (arCtxMem cx s' ⋆ array (t := i32) s'.bind bindArr ⋆
        array (t := i32) s'.in_net inNetArr ⋆ array (t := i32) s'.out_ref outRefArr ⋆
        array (t := i32) s'.partner partnerArr ⋆
        tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆
        qMem s' qm' qs' ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆ R0) m' →
      Q (ok, ⟨⟩) m' := by
    intro ok s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' qm' qs' ql' qh' ix' ix2' m'
      hpc' htc' htn' hpt' hqn' hs' htm0' htm1' hts0' htl0' hth0' hts1' htl1' hth1'
      hp0' hp1' hqm' hqs' hql' hqh' hix' hok' hm'
    refine hQ ok s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' qm' qs' ql' qh'
      ix' ix2' m' hpc' htc' htn' hpt' hqn' hs' htm0' htm1' hts0' htl0' hth0' hts1' htl1' hth1'
      hp0' hp1' hqm' hqs' hql' hqh' hix' hok' ?_
    have hol' : s'.olit = s.olit := by rw [hs']
    have hrn' : s'.rule_n = s.rule_n := by rw [hs']
    rw [hol', hrn']
    dsimp only [R0] at hm'; framecalc using hm'
  rw [hqEq] at hm
  let R_sp0_rest : Mem 64 → Prop :=
    array (t := i32) s.bind bindArr ⋆ array (t := i32) s.in_net inNetArr ⋆
    array (t := i32) s.out_ref outRefArr ⋆ array (t := i32) s.partner partnerArr ⋆
    tMem (Sp0LoopState s 0 0) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
    array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
    array64 s.qh qh ⋆ restQ ⋆ R0
  obtain ⟨R_opq, hR_eq, hm_only⟩ : ∃ R_opq : Mem 64 → Prop,
      R_opq = R_sp0_rest ∧ (arCtxMem cx s ⋆ R_opq) m :=
    ⟨_, rfl, by
      change (arCtxMem cx s ⋆ R_sp0_rest) m
      dsimp only [R_sp0_rest, Sp0LoopState, R0]; framecalc using hm⟩
  clear hm
  unfold Func.wp; delta ar_build_sp0_body
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    · ftactic =>
        have hspec2 : s.spec = 2#32 := by simpa using hc
        refine wp_replace_mem (arCtxMem cx (Sp0LoopState s 0 0) ⋆ R_sp0_rest)
          (by subst hR_eq; dsimp only [R_sp0_rest, Sp0LoopState, R0] at *; framecalc)
          fun m2 hm2 => ?_
        refine Eq.mp (by
          dsimp only [ar_build_sp0_body]
          simp only [sp0FindTrue, sp0StepStraight])
          (sp0_miter_loop_wp (m := m2) (Q := Q) (X := X) Γ hAddQ hMerge hCneg hCpow2 rfl hspec2
            hpc htc htcap30 hqcap32 hpcap32 hnnets hnn2 holit_len holit_eq hruleN_len htm0_len
            htm1_len hts0_len htl0_len hth0_len hts1_len htl1_len hth1_len hp0_len hp1_len
            hqm_len hqs_len hql_len hqh_len hix_len hix2_len hix_eq hMasks hBind hPart hqBack
            (by dsimp only [R_sp0_rest, R0] at hm2; framecalc using hm2)
            hFail hExitQ)
    · ftactic =>
        have hns : s.spec ≠ 2#32 := by simpa using hc
        refine wp_replace_mem (arCtxMem cx (Sp0LoopState s 0 0) ⋆ R_sp0_rest)
          (by subst hR_eq; dsimp only [R_sp0_rest, Sp0LoopState, R0] at *; framecalc)
          fun m2 hm2 => ?_
        refine Eq.mp (by
          dsimp only [ar_build_sp0_body]
          simp only [sp0FindElse, sp0StepStraight])
          (sp0_mul_loop_wp (m := m2) (Q := Q) (X := X) Γ hAddQ hMerge hCneg hCpow2 rfl hns hpc
            htc htcap30 hqcap32 hpcap32 hnnets hnn2 htm0_len htm1_len hts0_len htl0_len hth0_len
            hts1_len htl1_len hth1_len hp0_len hp1_len hqm_len hqs_len hql_len hqh_len hix_len
            hix2_len hix_eq hMasks hBind hPart hqBack
            (by dsimp only [R_sp0_rest, R0] at hm2; framecalc using hm2)
            hFail hExitQ)

end LeanQbe.T.Examples.Arisca.Proofs.Poly
