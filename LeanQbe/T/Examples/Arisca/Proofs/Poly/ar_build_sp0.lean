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
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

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

private abbrev Sp0State :=
  Nat × Nat × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
  List (BitVec 64) × List (BitVec 64) × List (BitVec 64)

private def Sp0MulOk (s : ArCtxState) (pool0 pool1 qm : List (BitVec 32))
    (qs ql qh : List (BitVec 64)) (st : Sp0State) : Prop :=
  st.1 ≤ s.pcap.toNat ∧
  st.2.1 ≤ s.qcap.toNat ∧
  st.2.2.1.length = pool0.length ∧
  st.2.2.2.1.length = pool1.length ∧
  st.2.2.2.2.1.length = qm.length ∧
  st.2.2.2.2.2.1.length = qs.length ∧
  st.2.2.2.2.2.2.1.length = ql.length ∧
  st.2.2.2.2.2.2.2.length = qh.length ∧
  (∀ idx < st.2.1,
    MonoSliceOk (if s.pc.toNat = 0 then st.2.2.1 else st.2.2.2.1)
      (st.2.2.2.2.1.getD idx 0#32).toNat st.1 ∧
    ((if s.pc.toNat = 0 then st.2.2.1 else st.2.2.2.1).getD
      (st.2.2.2.2.1.getD idx 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
  (∀ idx < st.2.1,
    MonoSorted (if s.pc.toNat = 0 then st.2.2.1 else st.2.2.2.1)
      (st.2.2.2.2.1.getD idx 0#32).toNat) ∧
  SigOk (if s.pc.toNat = 0 then st.2.2.1 else st.2.2.2.1) st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.1 ∧
  monoTotalWords (if s.pc.toNat = 0 then st.2.2.1 else st.2.2.2.1) st.2.2.2.2.1 st.2.1 ≤ st.1

private def Sp0MulTail (s : ArCtxState)
    (bindArr inNetArr outRefArr partnerArr tm0 tm1 : List (BitVec 32))
    (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (st : Sp0State)
    (restQ R0 : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) s.bind bindArr ⋆ array (t := i32) s.in_net inNetArr ⋆
    array (t := i32) s.out_ref outRefArr ⋆ array (t := i32) s.partner partnerArr ⋆
    tMem (Sp0LoopState s st.1 st.2.1) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 st.2.2.1 st.2.2.2.1 ⋆
    array (t := i32) s.qm st.2.2.2.2.1 ⋆ array64 s.qs st.2.2.2.2.2.1 ⋆
    array64 s.ql st.2.2.2.2.2.2.1 ⋆ array64 s.qh st.2.2.2.2.2.2.2 ⋆ restQ ⋆ R0

private def Sp0MulHeap (cx : Val i64) (s : ArCtxState)
    (bindArr inNetArr outRefArr partnerArr tm0 tm1 : List (BitVec 32))
    (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (st : Sp0State)
    (restQ R0 : Mem 64 → Prop) : Mem 64 → Prop :=
  arCtxMem cx (Sp0LoopState s st.1 st.2.1) ⋆
    Sp0MulTail s bindArr inNetArr outRefArr partnerArr tm0 tm1
      ts0 tl0 th0 ts1 tl1 th1 st restQ R0

private theorem sp0MulHeap_toRaw {cx : Val i64} {s : ArCtxState}
    {bindArr inNetArr outRefArr partnerArr tm0 tm1 : List (BitVec 32)}
    {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)} {st : Sp0State}
    {restQ R0 : Mem 64 → Prop} {m : Mem 64}
    (h : Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1
      ts0 tl0 th0 ts1 tl1 th1 st restQ R0 m) :
    (arCtxMem cx (Sp0LoopState s st.1 st.2.1) ⋆ array (t := i32) s.bind bindArr ⋆
      array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
      array (t := i32) s.partner partnerArr ⋆
      tMem (Sp0LoopState s st.1 st.2.1) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 st.2.2.1 st.2.2.2.1 ⋆
      array (t := i32) s.qm st.2.2.2.2.1 ⋆ array64 s.qs st.2.2.2.2.2.1 ⋆
      array64 s.ql st.2.2.2.2.2.2.1 ⋆ array64 s.qh st.2.2.2.2.2.2.2 ⋆ restQ ⋆ R0) m := by
  dsimp only [Sp0MulHeap, Sp0MulTail] at h; exact sep_cast h (by ac_rfl)

private theorem sp0MulHeap_ofRaw {cx : Val i64} {s : ArCtxState}
    {bindArr inNetArr outRefArr partnerArr tm0 tm1 : List (BitVec 32)}
    {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)} (st : Sp0State)
    {restQ R0 : Mem 64 → Prop} {m : Mem 64}
    (h : (arCtxMem cx (Sp0LoopState s st.1 st.2.1) ⋆ array (t := i32) s.bind bindArr ⋆
      array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
      array (t := i32) s.partner partnerArr ⋆
      tMem (Sp0LoopState s st.1 st.2.1) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 st.2.2.1 st.2.2.2.1 ⋆
      array (t := i32) s.qm st.2.2.2.2.1 ⋆ array64 s.qs st.2.2.2.2.2.1 ⋆
      array64 s.ql st.2.2.2.2.2.2.1 ⋆ array64 s.qh st.2.2.2.2.2.2.2 ⋆ restQ ⋆ R0) m) :
    Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1
      ts0 tl0 th0 ts1 tl1 th1 st restQ R0 m := by
  dsimp only [Sp0MulHeap, Sp0MulTail]; exact sep_cast h (by ac_rfl)

private theorem sp0MulHeap_focus_ctx {cx : Val i64} {s : ArCtxState}
    {bindArr inNetArr outRefArr partnerArr tm0 tm1 : List (BitVec 32)}
    {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)} {st : Sp0State}
    {restQ R0 : Mem 64 → Prop} {m : Mem 64}
    (h : Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1
      ts0 tl0 th0 ts1 tl1 th1 st restQ R0 m) :
    (arCtxMem cx (Sp0LoopState s st.1 st.2.1) ⋆
      Sp0MulTail s bindArr inNetArr outRefArr partnerArr tm0 tm1
        ts0 tl0 th0 ts1 tl1 th1 st restQ R0) m :=
  h

private theorem sp0MulHeap_focus_out {cx : Val i64} {s : ArCtxState}
    {bindArr inNetArr outRefArr partnerArr tm0 tm1 : List (BitVec 32)}
    {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)} {st : Sp0State}
    {restQ R0 : Mem 64 → Prop} {m : Mem 64}
    (h : Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1
      ts0 tl0 th0 ts1 tl1 th1 st restQ R0 m) :
    (arCtxMem cx (Sp0LoopState s st.1 st.2.1) ⋆ array (t := i32) s.out_ref outRefArr ⋆
      (array (t := i32) s.bind bindArr ⋆ array (t := i32) s.in_net inNetArr ⋆
        array (t := i32) s.partner partnerArr ⋆
        tMem (Sp0LoopState s st.1 st.2.1) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 st.2.2.1 st.2.2.2.1 ⋆
        array (t := i32) s.qm st.2.2.2.2.1 ⋆ array64 s.qs st.2.2.2.2.2.1 ⋆
        array64 s.ql st.2.2.2.2.2.2.1 ⋆ array64 s.qh st.2.2.2.2.2.2.2 ⋆ restQ ⋆ R0)) m := by
  dsimp only [Sp0MulHeap, Sp0MulTail] at h; exact sep_cast h (by ac_rfl)

private def Sp0Inv (cx : Val i64) (w : Nat) (s : ArCtxState) (g : Aig)
    (bindArr inNetArr outRefArr partnerArr tm0 tm1 : List (BitVec 32))
    (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
    (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
    (restQ R0 : Mem 64 → Prop) (rhs : (Nat → Bool) → BitVec w)
    (st : Sp0State) (m : Mem 64) : Prop :=
  Sp0MulOk s pool0 pool1 qm qs ql qh st ∧
  (∀ ρ : Nat → Bool,
    polyEval w (cSig g ρ bindArr)
        (if s.pc.toNat = 0 then st.2.2.1 else st.2.2.2.1)
        st.2.2.2.2.1 st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2 st.2.1 =
      rhs ρ) ∧
  Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1
    ts0 tl0 th0 ts1 tl1 th1 st restQ R0 m

private noncomputable def sp0MulLoop2Expr (cx : Val i64) (nV : Val i32) :
    Expr Val Cont [.bool] :=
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
    {cx : Val i64} {Q : Post [.bool]} {X : XPost} {w : Nat} {s : ArCtxState} {g : Aig}
    {bindArr inNetArr outRefArr partnerArr olit ruleN tm0 tm1 : List (BitVec 32)}
    {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)}
    {pool0 pool1 qm : List (BitVec 32)} {qs ql qh : List (BitVec 64)}
    {st : Sp0State} {ix ix2 bx vqOff vq : List (BitVec 32)}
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
    (hOk : Sp0MulOk s pool0 pool1 qm qs ql qh st)
    (hEv : ∀ ρ : Nat → Bool,
      polyEval w (cSig g ρ bindArr)
          (if s.pc.toNat = 0 then st.2.2.1 else st.2.2.2.1)
          st.2.2.2.2.1 st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2 st.2.1 =
        outSum w (cSig g ρ bindArr) ((outRefArr.take w).map BitVec.toNat) 0)
    (hqBack : ∀ s' qm' qs' ql' qh', s'.qm = s.qm → s'.qs = s.qs → s'.ql = s.ql →
      s'.qh = s.qh → s'.ix = s.ix → s'.ix2 = s.ix2 → s'.bx = s.bx → s'.vq_off = s.vq_off →
      s'.vq = s.vq → s'.vq_skip = s.vq_skip → qm'.length = qm.length →
      qMem s' qm' qs' ql' qh' ix ix2 bx vqOff vq vqSkip =
        (array (t := i32) s'.qm qm' ⋆ array64 s'.qs qs' ⋆ array64 s'.ql ql' ⋆
          array64 s'.qh qh' ⋆ restQ))
    (hmL : Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
      st restQ (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R) mL)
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
  dsimp only [sp0MulLoop2Expr, ar_build_sp0_body, sp0FindElse, sp0StepStraight]
  let rowRhs (iN : Nat) (ρ : Nat → Bool) : BitVec w :=
    outSum w (cSig g ρ bindArr) ((outRefArr.take w).map BitVec.toNat) 0 -
      inSum w (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
        ((inNetArr.take iN).map BitVec.toNat) 0 *
      inSum w (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
        (((inNetArr.drop n).take n).map BitVec.toNat) 0
  refine wp_loop_group (fun (remi : Nat) (args : Tup Val [i32]) (mO : Mem 64) =>
      let ⟨iV, ⟨⟩⟩ := args
      iV.toNat ≤ n ∧ remi = n - iV.toNat ∧
      ∃ stO : Sp0State, Sp0Inv cx w s g bindArr inNetArr outRefArr partnerArr tm0 tm1
        ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 qm qs ql qh restQ R0 (rowRhs iV.toNat) stO mO) ?_ ?_
  · intro Ji remi ⟨iV, ⟨⟩⟩ mO hreci ⟨hi_le, _, stO, hO_ok, hO_ev, hO_hm⟩
    have hmO_fast := sp0MulHeap_focus_ctx hO_hm
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : iV.toNat < n := by
            dsimp only [n]; rw [← hBind.in_eq]
            simpa [Sp0LoopState, Nat.shiftRight_eq_div_pow] using hc
          have hi_in : iV.toNat < inNetArr.length := by have := hBind.in_len; omega
          let kRhs (kN : Nat) (ρ : Nat → Bool) : BitVec w :=
            rowRhs iV.toNat ρ -
              inTerm w (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
                (inNetArr.getD iV.toNat 0#32).toNat iV.toNat *
              inSum w (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
                (((inNetArr.drop n).take kN).map BitVec.toNat) 0
          refine wp_loop_group (fun (remk : Nat) ⟨kV, ⟨⟩⟩ (mK : Mem 64) =>
              kV.toNat ≤ n ∧ remk = n - kV.toNat ∧
              ∃ stK : Sp0State, Sp0Inv cx w s g bindArr inNetArr outRefArr partnerArr tm0 tm1
                ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 qm qs ql qh restQ R0
                (kRhs kV.toNat) stK mK) ?_ ?_
          · intro Jk remk ⟨kV, ⟨⟩⟩ mK hreck ⟨hk_le, _, stK, hK_ok, hK_ev, hK_hm⟩
            have hmK_fast := sp0MulHeap_focus_ctx hK_hm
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
                      ∃ stJ : Sp0State, Sp0Inv cx w s g bindArr inNetArr outRefArr partnerArr
                        tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 qm qs ql qh restQ R0
                        (kRhs (kV.toNat + 1)) stJ mJ) ?_ ?_
                  · intro JJ ⟨⟩ mJ ⟨stJ, hJ_ok, hJ_ev, hJ_hm⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        try refine FC.Head.head_wp_jump rfl rfl ?_
                        refine hreck (n - (kV + 1#32).toNat) (kV + 1#32, ⟨⟩) mJ (by omega)
                          ⟨by omega, rfl, stJ, hJ_ok, ?_, hJ_hm⟩
                        intro ρ; rw [hkp1]; exact hJ_ev ρ
                  · intro JJ hJJ
                    have hK_ok' := hK_ok; dsimp only [Sp0MulOk] at hK_ok'
                    rcases hK_ok' with ⟨hK_pt, hK_qn, hK_p0, hK_p1, hK_qm, hK_qs, hK_ql, hK_qh,
                      hK_sl, hK_sorted, hK_sig, hK_words⟩
                    refine Eq.mp (by
                      dsimp +zetaDelta only [sp0KBodyExpr, ar_build_sp0_body,
                        sp0FindElse, sp0StepStraight]
                      rfl)
                      (sp0_k_body_wp Γ hAddQ hCneg hCpow2 rfl hn_eq hn_ge1 hi_lt
                        hk_lt hpc htc hK_pt hK_qn hqcap32 hpcap32 hnnets hnn2
                        hK_p0 hK_p1 hp0_len hp1_len hK_qm hK_qs
                        hK_ql hK_qh hqm_len hqs_len hql_len hqh_len hns hMasks
                        hBind hPart h2n_eq hi_in hnk_in hK_sl hK_sorted hK_sig
                        hK_words (fun ρ => hw ▸ hK_ev ρ) (sp0MulHeap_toRaw hK_hm) hFail
                        (fun ys m' hK' =>
                          hK'.elim fun pt' ha => ha.elim fun qn' hb =>
                          hb.elim fun pool0' hc => hc.elim fun pool1' hd =>
                          hd.elim fun qm' he => he.elim fun qs' hf =>
                          hf.elim fun ql' hg => hg.elim fun qh' r0 =>
                          let r1 := r0.2; let r2 := r1.2; let r3 := r2.2; let r4 := r3.2
                          let r5 := r4.2; let r6 := r5.2; let r7 := r6.2; let r8 := r7.2
                          let r9 := r8.2; let r10 := r9.2; let r11 := r10.2; let r12 := r11.2
                          hJJ ys m' ⟨(pt', qn', pool0', pool1', qm', qs', ql', qh'),
                            ⟨r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1, r9.1,
                              r10.1, r11.1⟩,
                            fun ρ => by dsimp only [kRhs, rowRhs]; rw [hw]; exact r12.1 ρ,
                            sp0MulHeap_ofRaw _ r12.2⟩))
              · ftactic =>
                  have hk_done : kV.toNat = n := by
                    have hc' : ¬ kV.toNat < s.n_in.toNat / 2 := by
                      simpa [Sp0LoopState, Nat.shiftRight_eq_div_pow] using hc
                    have hn_eq' : s.n_in.toNat / 2 = n := by dsimp only [n]; rw [hBind.in_eq]
                    omega
                  have hEvK' := hK_ev
                  rw [hk_done] at hEvK'
                  have hip1 : (iV + 1#32).toNat = iV.toNat + 1 :=
                    bv32_succ_toNat (by have := s.n_in.isLt; omega)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      try refine FC.Head.head_wp_jump rfl rfl ?_
                      refine hreci (n - (iV + 1#32).toNat) (iV + 1#32, ⟨⟩) mK (by omega)
                        ⟨by omega, rfl, stK, hK_ok, ?_, hK_hm⟩
                      intro ρ; rw [hip1]
                      exact sp0_loop2_row_done (cSig g ρ bindArr) (decide (s.spec = 1#32)) n
                        inNetArr hi_in _ _ _ (hEvK' ρ)
          · intro Jk hJk
            refine FC.Head.head_wp_jump rfl rfl (hJk n (0#32, ⟨⟩) mO
              ⟨Nat.zero_le _, rfl, stO, hO_ok, ?_, hO_hm⟩)
            intro ρ
            dsimp only [kRhs]
            rw [BitVec.toNat_zero, List.take_zero, List.map_nil, inSum,
              show (0 : BitVec w) = 0#w from rfl, BitVec.mul_zero, BitVec.sub_zero]
            exact hO_ev ρ
      · ftactic =>
          have hO_ok' := hO_ok; dsimp only [Sp0MulOk] at hO_ok'
          rcases hO_ok' with ⟨hO_pt, hO_qn, hO_p0, hO_p1, hO_qm, hO_qs, hO_ql, hO_qh, _⟩
          exact hFail hO_pt hO_qn hO_p0 hO_p1 hO_qm hO_qs hO_ql hO_qh (sp0MulHeap_toRaw hO_hm)
      · ftactic =>
          have hi_done : iV.toNat = n := by
            have hc' : ¬ iV.toNat < s.n_in.toNat / 2 := by
              simpa [Sp0LoopState, Nat.shiftRight_eq_div_pow] using ‹¬ iV.toNat < _›
            have hn_eq' : s.n_in.toNat / 2 = n := by dsimp only [n]; rw [hBind.in_eq]
            omega
          have hO_ok' := hO_ok; dsimp only [Sp0MulOk] at hO_ok'
          rcases hO_ok' with ⟨hO_pt, hO_qn, hO_p0, hO_p1, hO_qm, hO_qs, hO_ql, hO_qh,
            hO_sl, hO_sorted, hO_sig, hO_words⟩
          have hEvO' := hO_ev
          dsimp only [rowRhs] at hEvO'
          rw [hi_done] at hEvO'
          have hqn_tcap : stO.2.1 ≤ s.tcap.toNat := by
            have hqn32 : (BitVec.ofNat 32 stO.2.1).toNat = stO.2.1 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stO.2.1 < 2 ^ 32)]
            have hc' : ¬ s.tcap.toNat < (BitVec.ofNat 32 stO.2.1).toNat := by
              simpa [Sp0LoopState] using hc
            omega
          exact sp0_merge_exit_ok Γ hMerge hpc htc htcap30 hqcap32 hO_pt hO_qn
            hqn_tcap htm0_len htm1_len hts0_len htl0_len hth0_len hts1_len htl1_len hth1_len
            hO_p0 hO_p1 hO_qm hO_qs hO_ql hO_qh
            hp0_len hp1_len hqm_len hqs_len hql_len hqh_len hix_len hix2_len hix_eq
            (sp0TargetEval s.spec s.modW g) hMasks hBind hO_sl hO_sorted hO_sig
            hO_words (fun ρ => by
              have h1 := hEvO' ρ; rw [hw] at h1
              exact h1.trans (sp0_done_eval_eq hBind hns ρ))
            hqBack (sp0MulHeap_toRaw hO_hm) hExitQ
  · intro Ji hJi
    refine FC.Head.head_wp_jump rfl rfl (hJi n (0#32, ⟨⟩) mL
      ⟨Nat.zero_le _, rfl, st, hOk, ?_, hmL⟩)
    intro ρ
    dsimp only [rowRhs]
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
  have hm_raw : Sp0MulHeap cx s bindArr inNetArr outRefArr partnerArr tm0 tm1
      ts0 tl0 th0 ts1 tl1 th1 (0, 0, pool0, pool1, qm, qs, ql, qh) restQ R0 m :=
    sp0MulHeap_ofRaw (0, 0, pool0, pool1, qm, qs, ql, qh) hm
  have hm0_fast := sp0MulHeap_focus_ctx hm_raw
  clear hm; dsimp only [ar_build_sp0_body]; simp only [sp0FindElse, sp0StepStraight]
  let outRhs (jN : Nat) (ρ : Nat → Bool) : BitVec w :=
    outSum w (cSig g ρ bindArr) ((outRefArr.take jN).map BitVec.toNat) 0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i32]) (mL : Mem 64) =>
          let ⟨jV, ⟨⟩⟩ := args
          jV.toNat ≤ w ∧ rem = w - jV.toNat ∧
          ∃ stL : Sp0State, Sp0Inv cx w s g bindArr inNetArr outRefArr partnerArr tm0 tm1
            ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 qm qs ql qh restQ R0
            (outRhs jV.toNat) stL mL) ?_ ?_
      · intro J1 rem ⟨jV, ⟨⟩⟩ mL hrec1 ⟨hj_le, _, stL, hL_ok, hL_ev, hL_hm⟩
        have hmL_fast := sp0MulHeap_focus_out hL_hm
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
              let Rcp1 := Sp0MulTail s bindArr inNetArr outRefArr partnerArr tm0 tm1
                ts0 tl0 th0 ts1 tl1 th1 stL restQ R0
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_of_spec _ _ (hCpow2 _ _ _ _
                    ⟨Sp0LoopState s stL.1 stL.2.1, Rcp1, hMasks, hL_hm,
                      fun l0 h0 hlh0 => ?_⟩)
                  have hlh0' : coeff128 w l0 h0 = BitVec.ofNat w (2 ^ jV.toNat) := by
                    change coeff128 s.modW l0 h0 =
                      if jV.toNat < 128 then BitVec.ofNat s.modW (2 ^ jV.toNat)
                      else 0#(s.modW) at hlh0
                    simp only [show jV.toNat < 128 by omega, ite_true] at hlh0
                    rw [hw]; exact hlh0
                  refine wp_join_group (fun (_ : Tup Val [i64, i64]) mJ1 =>
                      ∃ stJ1 : Sp0State, Sp0Inv cx w s g bindArr inNetArr outRefArr partnerArr
                        tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 qm qs ql qh restQ R0
                        (outRhs (jV.toNat + 1)) stJ1 mJ1) ?_ ?_
                  · intro JJ1 ⟨_, _, ⟨⟩⟩ mJ1 ⟨stJ1, hJ1_ok, hJ1_ev, hJ1_hm⟩
                    have hjp1 : (jV + 1#32).toNat = jV.toNat + 1 := bv32_succ_toNat (by omega)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        try refine FC.Head.head_wp_jump rfl rfl ?_
                        refine hrec1 (w - (jV + 1#32).toNat) (jV + 1#32, ⟨⟩) mJ1 (by omega)
                          ⟨by omega, rfl, stJ1, hJ1_ok, ?_, hJ1_hm⟩
                        intro ρ; rw [hjp1]; exact hJ1_ev ρ
                  · intro JJ1 hJJ1
                    have hL_ok' := hL_ok; dsimp only [Sp0MulOk] at hL_ok'
                    rcases hL_ok' with ⟨hL_pt, hL_qn, hL_p0, hL_p1, hL_qm, hL_qs, hL_ql, hL_qh,
                      hL_sl, hL_sorted, hL_sig, hL_words⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hodd : (rf &&& 1#32) ≠ 0#32 := hc
                          refine sp0_call_addQ_wp Γ hAddQ 0 0 0 rfl rfl rfl rfl
                            hL_pt hL_qn hpc htc hqcap32 hpcap32 hnnets hnn2
                            hL_p0 hL_p1 hp0_len hp1_len
                            hL_qm hL_qs hL_ql hL_qh
                            hqm_len hqs_len hql_len hqh_len hMasks hPart
                            hL_sl hL_sorted hL_sig
                            (fun h => by cases h) hL_words (sp0MulHeap_toRaw hL_hm) hFail
                            (fun pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                              hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1 hSig1
                              hW1 hEv1 hm1 => by
                              let Rcn1 := Sp0MulTail s bindArr inNetArr outRefArr partnerArr
                                tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
                                (pt1, qn1, pool0_1, pool1_1, qm1, qs1, ql1, qh1) restQ R0
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_call_of_spec _ _ (hCneg _ _ _ _
                                    ⟨Sp0LoopState s pt1 qn1, Rcn1, hMasks,
                                      sp0MulHeap_focus_ctx
                                        (sp0MulHeap_ofRaw (pt1, qn1, pool0_1, pool1_1,
                                          qm1, qs1, ql1, qh1) hm1),
                                      fun l1 h1 hlh1 => ?_⟩)
                                  have hlh1' : coeff128 w l1 h1 = -coeff128 w l0 h0 := by
                                    change coeff128 s.modW l1 h1 = -coeff128 s.modW l0 h0 at hlh1
                                    rw [hw]; exact hlh1
                                  refine sp0_call_addQ_wp Γ hAddQ 1 (2 * (rf >>> 1#32).toNat) 0 rfl
                                    (by dsimp only [Arg.val, lift2]; exact hrf2)
                                    rfl rfl hpt1 hqn1 hpc htc hqcap32 hpcap32
                                    hnnets hnn2 hp0_1 hp1_1 hp0_len hp1_len hqm1 hqs1 hql1 hqh1
                                    hqm_len hqs_len hql_len hqh_len hMasks hPart hSl1 hSorted1 hSig1
                                    (fun h => by cases h) hW1 hm1 hFail
                                    (fun pt2 qn2 pool0_2 pool1_2 qm2 qs2 ql2 qh2 m2
                                      hpt2 hqn2 hp0_2 hp1_2 hqm2 hqs2 hql2 hqh2 hSl2 hSorted2
                                      hSig2 hW2 hEv2 hm2 => by
                                      refine FC.Head.head_wp_jump rfl rfl (hJJ1 (l1, h1, ⟨⟩) m2
                                        ⟨(pt2, qn2, pool0_2, pool1_2, qm2, qs2, ql2, qh2),
                                          ⟨hpt2, hqn2, hp0_2, hp1_2, hqm2, hqs2, hql2, hqh2,
                                            hSl2, hSorted2, hSig2, hW2⟩, ?_,
                                          sp0MulHeap_ofRaw _ hm2⟩)
                                      intro ρ; have hEv2' := hw ▸ hEv2 ρ; have hEv1' := hw ▸ hEv1 ρ
                                      rw [hEv2', hEv1', hL_ev ρ]
                                      dsimp only [outRhs]
                                      rw [BitVec.add_assoc,
                                        sp0_outSum_take_succ w (cSig g ρ bindArr) outRefArr hj_arr,
                                        ← hrf_eq]
                                      exact congrArg (_ + ·) (sp0_out_step_odd w
                                        (cSig g ρ bindArr) rf hodd hlh0' hlh1')))
                      · ftactic =>
                          have heven : (rf &&& 1#32) = 0#32 := hc
                          refine sp0_call_addQ_wp Γ hAddQ 1 (2 * (rf >>> 1#32).toNat) 0 rfl
                            (by dsimp only [Arg.val, lift2]; exact hrf2)
                            rfl rfl hL_pt hL_qn hpc htc hqcap32 hpcap32
                            hnnets hnn2 hL_p0 hL_p1 hp0_len hp1_len
                            hL_qm hL_qs hL_ql hL_qh
                            hqm_len hqs_len hql_len hqh_len hMasks hPart
                            hL_sl hL_sorted hL_sig
                            (fun h => by cases h) hL_words (sp0MulHeap_toRaw hL_hm) hFail
                            (fun pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                              hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1 hSig1
                              hW1 hEv1 hm1 => by
                              refine FC.Head.head_wp_jump rfl rfl (hJJ1 (l0, h0, ⟨⟩) m1
                                ⟨(pt1, qn1, pool0_1, pool1_1, qm1, qs1, ql1, qh1),
                                  ⟨hpt1, hqn1, hp0_1, hp1_1, hqm1, hqs1, hql1, hqh1,
                                    hSl1, hSorted1, hSig1, hW1⟩, ?_, sp0MulHeap_ofRaw _ hm1⟩)
                              intro ρ; have hEv1' := hw ▸ hEv1 ρ
                              rw [hEv1', hL_ev ρ]
                              dsimp only [outRhs]
                              rw [sp0_outSum_take_succ w (cSig g ρ bindArr) outRefArr hj_arr,
                                ← hrf_eq]
                              exact congrArg (_ + ·)
                                (sp0_out_step_even w (cSig g ρ bindArr) rf heven hlh0'))
          · ftactic =>
              have hj_done : jV.toNat = w := by
                have hc' : ¬ jV.toNat < s.n_out.toNat := by simpa [Sp0LoopState] using hc
                omega
              have hEv' := hL_ev
              rw [hj_done] at hEv'
              refine Eq.mp ?_
                (sp0_mul_loop2_wp (X := X) Γ hAddQ hMerge hCneg hCpow2 hw hns hpc htc
                  htcap30 hqcap32 hpcap32 hnnets hnn2 htm0_len htm1_len hts0_len htl0_len
                  hth0_len hts1_len htl1_len hth1_len hp0_len hp1_len hqm_len hqs_len hql_len
                  hqh_len hix_len hix2_len hix_eq hMasks hBind hPart hL_ok hEv' hqBack hL_hm
                  hFail hExitQ)
              dsimp +zetaDelta only [sp0MulLoop2Expr, ar_build_sp0_body,
                sp0FindElse, sp0StepStraight]
              rfl
      · intro J1 hJ1
        refine FC.Head.head_wp_jump rfl rfl (hJ1 w (0#32, ⟨⟩) m
          ⟨Nat.zero_le _, rfl, (0, 0, pool0, pool1, qm, qs, ql, qh),
            ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, rfl,
              fun _ h0 => absurd h0 (Nat.not_lt_zero _),
              fun _ h0 => absurd h0 (Nat.not_lt_zero _), sigOk_empty _ _ _,
              by simp [monoTotalWords]⟩,
            fun _ => by
              dsimp only [outRhs]
              rw [polyEval_zero, BitVec.toNat_zero, List.take_zero, List.map_nil, outSum]
              rfl,
            hm_raw⟩)

/-! ## 2. WP Proof: `ar_build_sp0_wp` -/

private def Sp0RestMem (s : ArCtxState)
    (bindArr inNetArr outRefArr partnerArr tm0 tm1 : List (BitVec 32))
    (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
    (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
    (restQ R0 : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) s.bind bindArr ⋆ array (t := i32) s.in_net inNetArr ⋆
  array (t := i32) s.out_ref outRefArr ⋆ array (t := i32) s.partner partnerArr ⋆
  tMem (Sp0LoopState s 0 0) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
  array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
  array64 s.qh qh ⋆ restQ ⋆ R0

private theorem sp0_enter_mem {cx : BitVec 64} {s : ArCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hl : ArCtxLengthsOk s)
    (hm : (bytes cx (((s.toArCtx.set_tn 0#32).set_ptop 0#64).set_qn 0#32).toBytes ⋆ R) m) :
    (arCtxMem cx (Sp0LoopState s 0 0) ⋆ R) m := by
  have hl0 : ArCtxLengthsOk (Sp0LoopState s 0 0) :=
    ⟨hl.1, hl.2, hl.3, hl.4, hl.5, hl.6, hl.7, hl.8, hl.9, hl.10, hl.11, hl.12, hl.13⟩
  have heq :
      ((s.toArCtx.set_tn 0#32).set_ptop 0#64).set_qn 0#32 = (Sp0LoopState s 0 0).toArCtx := by
    simp only [toArCtx_set_tn, toArCtx_set_ptop, toArCtx_set_qn]; rfl
  rw [heq] at hm
  exact sep_mono (fun _ hb => arCtxMem_of_bytes_rule cx _ hl0 _ hb) hm

private theorem ar_build_sp0_wp_core (Γ : T.Env)
    (hAddQ : Γ.Has "ar_add_q" arAddQSpec)
    (hMerge : Γ.Has "ar_merge_products" arMergeProductsSpec)
    (hCneg : Γ.Has "ar_cneg" arCnegSpec)
    (hCpow2 : Γ.Has "ar_cpow2" arCpow2Spec)
    (cx : Val i64) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (s : ArCtxState) (g : Aig)
    (bindArr inNetArr outRefArr partnerArr olit ruleN : List (BitVec 32))
    (tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
    (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
    (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
    (R : Mem 64 → Prop)
    (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2)
    (htcap30 : s.tcap.toNat < 2 ^ 30) (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32)
    (hpcap32 : s.pcap.toNat < 2 ^ 32) (hnnets : s.n_nets.toNat ≤ 0x3FFFFFFF)
    (hnn2 : 2 * s.n_nets.toNat < 2 ^ 32)
    (holit_len : olit.length = g.outs.length)
    (holit_eq : ∀ j < g.outs.length, (olit.getD j 0#32).toNat = g.outs.getD j 0)
    (hruleN_len : s.n_nets.toNat ≤ ruleN.length)
    (htm0_len : s.tcap.toNat ≤ tm0.length) (htm1_len : s.tcap.toNat ≤ tm1.length)
    (hts0_len : s.tcap.toNat ≤ ts0.length) (htl0_len : s.tcap.toNat ≤ tl0.length)
    (hth0_len : s.tcap.toNat ≤ th0.length) (hts1_len : s.tcap.toNat ≤ ts1.length)
    (htl1_len : s.tcap.toNat ≤ tl1.length) (hth1_len : s.tcap.toNat ≤ th1.length)
    (hp0_len : s.pcap.toNat ≤ pool0.length) (hp1_len : s.pcap.toNat ≤ pool1.length)
    (hqm_len : s.qcap.toNat ≤ qm.length) (hqs_len : s.qcap.toNat ≤ qs.length)
    (hql_len : s.qcap.toNat ≤ ql.length) (hqh_len : s.qcap.toNat ≤ qh.length)
    (hix_len : s.qcap.toNat ≤ ix.length) (hix2_len : s.qcap.toNat ≤ ix2.length)
    (hix_eq : ix.length = ix2.length)
    (hMasks : MasksOk s.modW s.mlo s.mhi) (hBind : BindRep s g bindArr inNetArr outRefArr)
    (hPart : ∀ ρ : Nat → Bool, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr)
    (hm : (arCtxMem cx s ⋆ array (t := i32) s.bind bindArr ⋆ array (t := i32) s.in_net inNetArr ⋆
      array (t := i32) s.out_ref outRefArr ⋆ array (t := i32) s.partner partnerArr ⋆
      array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆
      tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
      qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m)
    (hQ : ∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
        (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
        (pool0' pool1' qm' : List (BitVec 32)) (qs' ql' qh' : List (BitVec 64))
        (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
      let dstPool := if s'.pc.toNat = 0 then pool0' else pool1'
      let dstTm := if s'.tc.toNat = 0 then tm0' else tm1'
      let dstTs := if s'.tc.toNat = 0 then ts0' else ts1'
      let dstTl := if s'.tc.toNat = 0 then tl0' else tl1'
      let dstTh := if s'.tc.toNat = 0 then th0' else th1'
      s'.pc.toNat < 2 → s'.tc.toNat < 2 →
      s'.tn.toNat ≤ s.tcap.toNat → s'.ptop.toNat ≤ s.pcap.toNat → s'.qn.toNat ≤ s.qcap.toNat →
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
          MonoSliceOk dstPool (dstTm.getD i 0#32).toNat s'.ptop.toNat ∧
          (dstPool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        (∀ i < s'.tn.toNat, MonoSorted dstPool (dstTm.getD i 0#32).toNat) ∧
        SigOk dstPool dstTm dstTs s'.tn.toNat ∧
        monoTotalWords dstPool dstTm s'.tn.toNat ≤ s'.ptop.toNat ∧
        (∀ ρ : Nat → Bool,
          polyEval s.modW (cSig g ρ bindArr) dstPool dstTm dstTl dstTh s'.tn.toNat =
            sp0TargetEval s.spec s.modW g ρ)) →
      (arCtxMem cx s' ⋆ array (t := i32) s'.bind bindArr ⋆ array (t := i32) s'.in_net inNetArr ⋆
        array (t := i32) s'.out_ref outRefArr ⋆ array (t := i32) s'.partner partnerArr ⋆
        array (t := i32) s'.olit olit ⋆ array (t := i32) s'.rule_n ruleN ⋆
        tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆
        qMem s' qm' qs' ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆ R) m' →
      Q (ok, ⟨⟩) m') :
    Func.wp Γ ar_build_sp0_body (cx, ⟨⟩) m Q X := by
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
        exact sep_cast hmF (by ac_rfl))
    have hol_pt : (Sp0LoopState s ptF qnF).olit = s.olit := rfl
    have hrn_pt : (Sp0LoopState s ptF qnF).rule_n = s.rule_n := rfl
    rw [hol_pt, hrn_pt]
    dsimp only [R0] at hm_pk; exact sep_cast hm_pk (by ac_rfl)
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
    dsimp only [R0] at hm'; exact sep_cast hm' (by ac_rfl)
  rw [hqEq] at hm
  have hm_only : (arCtxMem cx s ⋆ Sp0RestMem s bindArr inNetArr outRefArr partnerArr tm0 tm1
      ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 qm qs ql qh restQ R0) m := by
    dsimp only [Sp0RestMem, Sp0LoopState, R0]; exact sep_cast hm (by ac_rfl)
  clear hm
  unfold Func.wp; delta ar_build_sp0_body
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    · ftactic =>
        have hspec2 : s.spec = 2#32 := by simpa using hc
        refine wp_replace_mem
          (arCtxMem cx (Sp0LoopState s 0 0) ⋆ Sp0RestMem s bindArr inNetArr outRefArr partnerArr
            tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 qm qs ql qh restQ R0)
          (sp0_enter_mem (arCtxMem_lengths hm_only) (by assumption)) fun m2 hm2 => ?_
        refine Eq.mp (by
          dsimp only [ar_build_sp0_body]
          simp only [sp0FindTrue, sp0StepStraight])
          (sp0_miter_loop_wp (m := m2) (Q := Q) (X := X) Γ hAddQ hMerge hCneg hCpow2 rfl hspec2
            hpc htc htcap30 hqcap32 hpcap32 hnnets hnn2 holit_len holit_eq hruleN_len htm0_len
            htm1_len hts0_len htl0_len hth0_len hts1_len htl1_len hth1_len hp0_len hp1_len
            hqm_len hqs_len hql_len hqh_len hix_len hix2_len hix_eq hMasks hBind hPart hqBack
            (by dsimp only [Sp0RestMem, R0] at hm2; exact sep_cast hm2 (by ac_rfl))
            hFail hExitQ)
    · ftactic =>
        have hns : s.spec ≠ 2#32 := by simpa using hc
        refine wp_replace_mem
          (arCtxMem cx (Sp0LoopState s 0 0) ⋆ Sp0RestMem s bindArr inNetArr outRefArr partnerArr
            tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 qm qs ql qh restQ R0)
          (sp0_enter_mem (arCtxMem_lengths hm_only) (by assumption)) fun m2 hm2 => ?_
        refine Eq.mp (by
          dsimp only [ar_build_sp0_body]
          simp only [sp0FindElse, sp0StepStraight])
          (sp0_mul_loop_wp (m := m2) (Q := Q) (X := X) Γ hAddQ hMerge hCneg hCpow2 rfl hns hpc
            htc htcap30 hqcap32 hpcap32 hnnets hnn2 htm0_len htm1_len hts0_len htl0_len hth0_len
            hts1_len htl1_len hth1_len hp0_len hp1_len hqm_len hqs_len hql_len hqh_len hix_len
            hix2_len hix_eq hMasks hBind hPart hqBack
            (by dsimp only [Sp0RestMem, R0] at hm2; exact sep_cast hm2 (by ac_rfl))
            hFail hExitQ)

/-- WP soundness proof for `ar_build_sp0` against `arBuildSp0Spec`. -/
public theorem ar_build_sp0_wp (Γ : T.Env)
    (hAddQ : Γ.Has "ar_add_q" arAddQSpec)
    (hMerge : Γ.Has "ar_merge_products" arMergeProductsSpec)
    (hCneg : Γ.Has "ar_cneg" arCnegSpec)
    (hCpow2 : Γ.Has "ar_cpow2" arCpow2Spec) :
    ∀ xs m Q X, arBuildSp0Spec xs m Q X → Func.wp Γ ar_build_sp0_body xs m Q X := by
  intro xs m Q X hSpec
  have : xs = (xs.1, ()) := rfl
  rw [this]
  exact
    hSpec.elim fun s e1 => e1.elim fun g e2 => e2.elim fun bindArr e3 =>
    e3.elim fun inNetArr e4 => e4.elim fun outRefArr e5 => e5.elim fun partnerArr e6 =>
    e6.elim fun olit e7 => e7.elim fun ruleN e8 => e8.elim fun tm0 e9 =>
    e9.elim fun tm1 e10 => e10.elim fun ts0 e11 => e11.elim fun tl0 e12 =>
    e12.elim fun th0 e13 => e13.elim fun ts1 e14 => e14.elim fun tl1 e15 =>
    e15.elim fun th1 e16 => e16.elim fun pool0 e17 => e17.elim fun pool1 e18 =>
    e18.elim fun qm e19 => e19.elim fun qs e20 => e20.elim fun ql e21 =>
    e21.elim fun qh e22 => e22.elim fun ix e23 => e23.elim fun ix2 e24 =>
    e24.elim fun bx e25 => e25.elim fun vqOff e26 => e26.elim fun vq e27 =>
    e27.elim fun vqSkip e28 => e28.elim fun R r0 =>
    let r1 := r0.2; let r2 := r1.2; let r3 := r2.2.2; let r4 := r3.2
    let r5 := r4.2; let r6 := r5.2; let r7 := r6.2.2; let r8 := r7.2
    let r9 := r8.2; let r10 := r9.2; let r11 := r10.2; let r12 := r11.2
    let r13 := r12.2; let r14 := r13.2; let r15 := r14.2; let r16 := r15.2
    let r17 := r16.2; let r18 := r17.2; let r19 := r18.2; let r20 := r19.2
    let r21 := r20.2; let r22 := r21.2; let r23 := r22.2; let r24 := r23.2
    let r25 := r24.2; let r26 := r25.2; let r27 := r26.2; let r28 := r27.2
    let r29 := r28.2; let r30 := r29.2
    ar_build_sp0_wp_core Γ hAddQ hMerge hCneg hCpow2 xs.1 m Q X s g bindArr inNetArr outRefArr
      partnerArr olit ruleN tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 qm qs ql qh ix ix2 bx
      vqOff vq vqSkip R r0.1 r1.1 r2.1 r3.1 r4.1 r5.1 r6.1 r7.1 r8.1 r9.1 r10.1 r11.1 r12.1
      r13.1 r14.1 r15.1 r16.1 r17.1 r18.1 r19.1 r20.1 r21.1 r22.1 r23.1 r24.1 r25.1 r26.1
      r27.1 r28.1 r29.1 r30.1 r30.2

end LeanQbe.T.Examples.Arisca.Proofs.Poly
