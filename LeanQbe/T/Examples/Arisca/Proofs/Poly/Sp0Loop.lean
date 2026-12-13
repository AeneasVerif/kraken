/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_add_q
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_merge_products
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cneg
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cpow2
public import LeanQbe.T.Examples.Arisca.Src.Poly
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Sp0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
meta import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplyPhases

/-!
# SP0 Miter Loop WP (`Arisca.Proofs.Poly.Sp0Loop`)

`XPost`-polymorphic (`noExit = true`, `<= std3`) `Γ`-parametric FrameCalc proof for
the `SPEC_MITER` loop (`sp0_miter_loop_wp`) of `ar_build_sp0`.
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

/-! ## 1. Pure & AST Extraction Helpers for `SPEC_MITER` -/

private theorem miter_add_A {w j : Nat} {g : Aig} {ρ : Nat → Bool} {prev next : BitVec w}
    (hPrev : prev = BitVec.ofNat w (outSlice g ρ 0 j) - BitVec.ofNat w (outSlice g ρ w j))
    (hStep : next = prev + BitVec.ofNat w (2 ^ j) * bv w (g.litVal ρ (g.outs.getD j 0))) :
    next = BitVec.ofNat w (outSlice g ρ 0 (j + 1)) - BitVec.ofNat w (outSlice g ρ w j) := by
  rw [hStep, hPrev, show g.outs.getD j 0 = g.outs.getD (0 + j) 0 by rw [Nat.zero_add],
    sp0_outSlice_succ w g ρ 0 j]
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

private theorem miter_add_B {w j : Nat} {g : Aig} {ρ : Nat → Bool} {prev next : BitVec w}
    (hPrev : prev = BitVec.ofNat w (outSlice g ρ 0 (j + 1)) - BitVec.ofNat w (outSlice g ρ w j))
    (hStep : next =
      prev + (-BitVec.ofNat w (2 ^ j)) * bv w (g.litVal ρ (g.outs.getD (w + j) 0))) :
    next = BitVec.ofNat w (outSlice g ρ 0 (j + 1)) - BitVec.ofNat w (outSlice g ρ w (j + 1)) := by
  rw [hStep, hPrev, sp0_outSlice_succ w g ρ w j, BitVec.neg_mul]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]

@[expose] public noncomputable def sp0FindTrue : Nat → Expr Val Cont [.bool] → Expr Val Cont [.bool]
  | 0, e => e
  | _ + 1, .jnz _ eTrue _ => eTrue
  | n + 1, e => sp0FindTrue n (sp0StepStraight e)

private c0_subexpr! sp0MiterBExpr from ar_build_sp0_body at
  [letSkip, storeSkip, letSkip, storeSkip, letSkip, storeSkip,
   letSkip, loadSkip, letSkip, jnzT,
   letSkip, loadSkip, letSkip, body 0,
   letSkip, jnzT, callSkip 2, letSkip, loadSkip, letSkip 3, loadSkip, body 0]

private c0_subexpr! sp0MiterAExpr from ar_build_sp0_body at
  [letSkip, storeSkip, letSkip, storeSkip, letSkip, storeSkip,
   letSkip, loadSkip, letSkip, jnzT,
   letSkip, loadSkip, letSkip, body 0,
   letSkip, jnzT, callSkip 2, letSkip, loadSkip, letSkip 3, loadSkip, entry]

section
set_option allowUnsafeReducibility true
attribute [semireducible] sp0MiterBExpr sp0MiterAExpr
end

private theorem sp0_miter_B_wp (Γ : T.Env)
    (hAddQ : Γ.Has "ar_add_q" arAddQSpec)
    {cx : Val i64} {Q : Post [.bool]} {X : XPost} {w : Nat}
    {s : ArCtxState} {g : Aig}
    {bindArr inNetArr outRefArr partnerArr olit ruleN : List (BitVec 32)}
    {tm0 tm1 : List (BitVec 32)} {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)}
    {pool0 pool1 qm : List (BitVec 32)} {qs ql qh : List (BitVec 64)}
    {restQ R : Mem 64 → Prop}
    {wV jV : BitVec 32} {l0 h0 nl nh : BitVec 64} {J1 : Cont [i32]}
    {ptA qnA : Nat} {pool0A pool1A qmA : List (BitVec 32)}
    {qsA qlA qhA : List (BitVec 64)} {mA : Mem 64}
    (hw : w = s.modW) (hspec2 : s.spec = 2#32) (hs_modW : w = g.outs.length / 2)
    (hw_eq : wV.toNat = w) (hj_lt : jV.toNat < w)
    (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2)
    (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32) (hpcap32 : s.pcap.toNat < 2 ^ 32)
    (hnnets : s.n_nets.toNat ≤ 0x3FFFFFFF) (hnn2 : 2 * s.n_nets.toNat < 2 ^ 32)
    (holit_len : olit.length = g.outs.length)
    (holit_eq : ∀ j < g.outs.length, (olit.getD j 0#32).toNat = g.outs.getD j 0)
    (hruleN_len : s.n_nets.toNat ≤ ruleN.length)
    (hp0_len : s.pcap.toNat ≤ pool0.length) (hp1_len : s.pcap.toNat ≤ pool1.length)
    (hqm_len : s.qcap.toNat ≤ qm.length) (hqs_len : s.qcap.toNat ≤ qs.length)
    (hql_len : s.qcap.toNat ≤ ql.length) (hqh_len : s.qcap.toNat ≤ qh.length)
    (hMasks : MasksOk s.modW s.mlo s.mhi) (hBind : BindRep s g bindArr inNetArr outRefArr)
    (hPart : ∀ ρ : Nat → Bool, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr)
    (hlh0' : coeff128 w l0 h0 = BitVec.ofNat w (2 ^ jV.toNat))
    (hnlnh' : coeff128 w nl nh = -BitVec.ofNat w (2 ^ jV.toNat))
    (hptA : ptA ≤ s.pcap.toNat) (hqnA : qnA ≤ s.qcap.toNat)
    (hp0A : pool0A.length = pool0.length) (hp1A : pool1A.length = pool1.length)
    (hqmA : qmA.length = qm.length) (hqsA : qsA.length = qs.length)
    (hqlA : qlA.length = ql.length) (hqhA : qhA.length = qh.length)
    (hSlA : ∀ idx < qnA,
      MonoSliceOk (if s.pc.toNat = 0 then pool0A else pool1A)
          (qmA.getD idx 0#32).toNat ptA ∧
      ((if s.pc.toNat = 0 then pool0A else pool1A).getD
        (qmA.getD idx 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSortedA : ∀ idx < qnA,
      MonoSorted (if s.pc.toNat = 0 then pool0A else pool1A) (qmA.getD idx 0#32).toNat)
    (hSigA : SigOk (if s.pc.toNat = 0 then pool0A else pool1A) qmA qsA qnA)
    (hWA : monoTotalWords (if s.pc.toNat = 0 then pool0A else pool1A) qmA qnA ≤ ptA)
    (hEvA : ∀ ρ : Nat → Bool,
      polyEval w (cSig g ρ bindArr) (if s.pc.toNat = 0 then pool0A else pool1A)
          qmA qlA qhA qnA =
        BitVec.ofNat w (outSlice g ρ 0 (jV.toNat + 1)) -
          BitVec.ofNat w (outSlice g ρ w jV.toNat))
    (hmA : (arCtxMem cx (Sp0LoopState s ptA qnA) ⋆ array (t := i32) s.bind bindArr ⋆
      array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
      array (t := i32) s.partner partnerArr ⋆
      tMem (Sp0LoopState s ptA qnA) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0A pool1A ⋆
      array (t := i32) s.qm qmA ⋆ array64 s.qs qsA ⋆ array64 s.ql qlA ⋆
      array64 s.qh qhA ⋆ restQ ⋆
      (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) mA)
    (hFail : ∀ {ptF qnF : Nat} {pool0F pool1F qmF : List (BitVec 32)}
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
        array64 s.qh qhF ⋆ restQ ⋆
        (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) mF →
      Q (false, ⟨⟩) mF)
    (hRecStep : ∀ (j' : BitVec 32) (ptB qnB : Nat)
        (pool0B pool1B qmB : List (BitVec 32)) (qsB qlB qhB : List (BitVec 64)) (mB : Mem 64),
      j'.toNat = jV.toNat + 1 →
      ptB ≤ s.pcap.toNat → qnB ≤ s.qcap.toNat →
      pool0B.length = pool0.length → pool1B.length = pool1.length →
      qmB.length = qm.length → qsB.length = qs.length →
      qlB.length = ql.length → qhB.length = qh.length →
      (∀ idx < qnB,
        MonoSliceOk (if s.pc.toNat = 0 then pool0B else pool1B)
            (qmB.getD idx 0#32).toNat ptB ∧
        ((if s.pc.toNat = 0 then pool0B else pool1B).getD
          (qmB.getD idx 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) →
      (∀ idx < qnB,
        MonoSorted (if s.pc.toNat = 0 then pool0B else pool1B) (qmB.getD idx 0#32).toNat) →
      SigOk (if s.pc.toNat = 0 then pool0B else pool1B) qmB qsB qnB →
      monoTotalWords (if s.pc.toNat = 0 then pool0B else pool1B) qmB qnB ≤ ptB →
      (∀ ρ : Nat → Bool,
        polyEval w (cSig g ρ bindArr) (if s.pc.toNat = 0 then pool0B else pool1B)
            qmB qlB qhB qnB =
          BitVec.ofNat w (outSlice g ρ 0 (jV.toNat + 1)) -
            BitVec.ofNat w (outSlice g ρ w (jV.toNat + 1))) →
      (arCtxMem cx (Sp0LoopState s ptB qnB) ⋆ array (t := i32) s.bind bindArr ⋆
        array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
        array (t := i32) s.partner partnerArr ⋆
        tMem (Sp0LoopState s ptB qnB) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0B pool1B ⋆
        array (t := i32) s.qm qmB ⋆ array64 s.qs qsB ⋆ array64 s.ql qlB ⋆
        array64 s.qh qhB ⋆ restQ ⋆
        (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) mB →
      J1 (j', ⟨⟩) mB) :
    wp Γ Q X (sp0MiterBExpr cx wV (J1, ()) jV l0 h0 nl nh) mA := by
  have hnout_eq : s.n_out.toNat = g.outs.length := hBind.out_eq
  have hw_2 : 2 * w = g.outs.length := by have := hBind.out_even hspec2; omega
  have hbj_32 : wV.toNat + jV.toNat < 2 ^ 32 := by have := s.n_out.isLt; omega
  have hbj_toNat : (wV + jV).toNat = w + jV.toNat := by
    rw [BitVec.toNat_add, hw_eq, Nat.mod_eq_of_lt (by omega)]
  have hbj_out : (wV + jV).toNat < s.n_out.toNat := by omega
  have hbj_arr : (wV + jV).toNat < outRefArr.length := by have := hBind.out_len; omega
  have hbj_arr' : wV.toNat + jV.toNat < outRefArr.length := by
    rw [hw_eq]; simpa [hbj_toNat] using hbj_arr
  have hbj_ol : (wV + jV).toNat < olit.length := by omega
  have hbj_ol' : wV.toNat + jV.toNat < olit.length := by
    rw [hw_eq]; simpa [hbj_toNat] using hbj_ol
  have hjp1 : (jV + 1#32).toNat = jV.toNat + 1 := by
    have : jV.toNat + 1 < 2 ^ 32 := by have := wV.isLt; omega
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt this]
  let rfB := outRefArr[wV.toNat + jV.toNat]'hbj_arr'
  have hrfB_eq : rfB = outRefArr.getD (w + jV.toNat) 0#32 := by
    dsimp only [rfB]; rw [← getD_eq_getElem outRefArr 0#32 hbj_arr', hw_eq]
  have mkHmA : True → _ := fun _ => hmA
  obtain ⟨RtA_opq, hmA_fast⟩ : ∃ RtA_opq : Mem 64 → Prop,
      (arCtxMem cx (Sp0LoopState s ptA qnA) ⋆ array (t := i32) s.out_ref outRefArr ⋆
       array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ RtA_opq) mA :=
    ⟨_, by framecalc using hmA⟩
  clear hmA
  delta sp0MiterBExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_unroll_group fun J_endB hJ_endB => ?_
      refine wp_unroll_group fun J_thenB hJ_thenB => ?_
      have hToThenB :
          outRefArr.getD (w + jV.toNat) 0#32 = cNone32 ∨ g.outs.getD (w + jV.toNat) 0 ≤ 1 →
          J_thenB () mA := by
        intro hconstB
        refine hJ_thenB () mA ?_
        refine wp_unroll_group fun _ hEndB => ?_
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlit1 : g.litVal (fun _ => false) (g.outs.getD (w + jV.toNat) 0) = true := by
                rw [hBind.miterOut_bit (fun _ => false) (hbj_toNat ▸ hbj_out) hconstB]
                have hol := holit_eq (w + jV.toNat) (by omega)
                have helem : olit[wV.toNat + jV.toNat]'hbj_ol' =
                    olit.getD (w + jV.toNat) 0#32 := by
                  rw [← getD_eq_getElem olit 0#32 hbj_ol', hw_eq]
                have hc1 : (olit.getD (w + jV.toNat) 0#32).toNat = 1 := by
                  rw [← helem]; exact congrArg BitVec.toNat hc
                rw [← hol, hc1]; decide
              refine sp0_call_addQ_wp Γ hAddQ 0 0 0 rfl rfl rfl rfl hptA hqnA hpc htc hqcap32
                hpcap32 hnnets hnn2 hp0A hp1A hp0_len hp1_len hqmA hqsA hqlA hqhA hqm_len hqs_len
                hql_len hqh_len hMasks hPart hSlA hSortedA hSigA (fun h => by cases h) hWA
                (mkHmA trivial) hFail
                (fun pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                  hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1 hSig1 hW1 hEv1 hm1 => by
                  have mkHm1 : True → _ := fun _ => hm1; clear hm1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      try refine FC.Head.head_wp_jump rfl rfl ?_
                      refine hRecStep (jV + 1#32) pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                        hjp1 hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1 hSig1 hW1
                        ?_ (mkHm1 trivial)
                      intro ρ; refine miter_add_B (hEvA ρ) ?_
                      have hEv1' := hw ▸ hEv1 ρ
                      rw [hEv1', ← hnlnh']
                      have hlitρ : g.litVal ρ (g.outs.getD (w + jV.toNat) 0) = true := by
                        rw [hBind.miterOut_bit ρ (hbj_toNat ▸ hbj_out) hconstB,
                          ← hBind.miterOut_bit (fun _ => false) (hbj_toNat ▸ hbj_out) hconstB]
                        exact hlit1
                      rw [hlitρ]; simp [addQSyms, monoValL, bv])
          · ftactic =>
              try refine FC.Head.head_wp_jump rfl rfl ?_
              refine hRecStep (jV + 1#32) ptA qnA pool0A pool1A qmA qsA qlA qhA mA hjp1 hptA hqnA
                hp0A hp1A hqmA hqsA hqlA hqhA hSlA hSortedA hSigA hWA ?_ (mkHmA trivial)
              intro ρ; refine miter_add_B (hEvA ρ) ?_
              have hlit0 : g.litVal ρ (g.outs.getD (w + jV.toNat) 0) = false := by
                rw [hBind.miterOut_bit ρ (hbj_toNat ▸ hbj_out) hconstB]
                have hol := holit_eq (w + jV.toNat) (by omega)
                have helem : olit[wV.toNat + jV.toNat]'hbj_ol' =
                    olit.getD (w + jV.toNat) 0#32 := by
                  rw [← getD_eq_getElem olit 0#32 hbj_ol', hw_eq]
                have hne1 : (olit.getD (w + jV.toNat) 0#32).toNat ≠ 1 := by
                  intro h1; apply hc; rw [helem]; exact BitVec.eq_of_toNat_eq (by simpa using h1)
                have h01 : g.outs.getD (w + jV.toNat) 0 ≤ 1 := by
                  rcases hconstB with hnone | hle
                  · rcases hBind.out_ok (w + jV.toNat) (hbj_toNat ▸ hbj_out) with ⟨_, _, ha⟩ | hok
                    · exact ha
                    · have hlt := hok.1; rw [hnone] at hlt
                      have hcc : (cNone32 >>> 1).toNat = 0x7FFFFFFF := by decide
                      omega
                  · exact hle
                have h0 : g.outs.getD (w + jV.toNat) 0 = 0 := by omega
                rw [h0]; decide
              rw [hlit0]; simp [bv, BitVec.add_zero]
      clear hJ_thenB
      sym =>
        fstep; fstep
        · ftactic => exact hToThenB (Or.inl (hrfB_eq ▸ hc))
        · ftactic =>
            have hrfB_ne : outRefArr.getD (w + jV.toNat) 0#32 ≠ cNone32 := hrfB_eq ▸ hc
            have hrfB_lt :=
              ((hBind.out_ok (w + jV.toNat) (hbj_toNat ▸ hbj_out)).resolve_left
                (fun h => hrfB_ne h.2.1)).1
            refine wp_unroll_group fun J_elseB hJ_elseB => ?_
            have hToElseB : J_elseB () mA := by
              refine hJ_elseB () mA ?_
              refine wp_unroll_group fun _ hEndB => ?_
              have hshB : (rfB >>> (1 : Nat)).toNat = rfB.toNat / 2 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hodd : (rfB &&& 1#32) ≠ 0#32 := hc
                    refine sp0_call_addQ_wp Γ hAddQ 0 0 0 rfl rfl rfl rfl hptA hqnA hpc htc
                      hqcap32 hpcap32 hnnets hnn2 hp0A hp1A hp0_len hp1_len hqmA hqsA hqlA hqhA
                      hqm_len hqs_len hql_len hqh_len hMasks hPart hSlA hSortedA hSigA
                      (fun h => by cases h) hWA (mkHmA trivial) hFail
                      (fun pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                        hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1 hSig1
                        hW1 hEv1 hm1 => by
                        have mkHm1 : True → _ := fun _ => hm1; clear hm1
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine sp0_call_addQ_wp Γ hAddQ 1 (2 * (rfB >>> (1 : Nat)).toNat) 0
                              rfl
                              (by dsimp only [Arg.val, lift2]
                                  change (2#32 * (rfB >>> (1 : Nat))).toNat =
                                    2 * (rfB >>> (1 : Nat)).toNat
                                  rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
                                    Nat.mod_eq_of_lt (by rw [hshB]; omega)])
                              rfl rfl hpt1 hqn1 hpc htc hqcap32 hpcap32 hnnets hnn2 hp0_1 hp1_1
                              hp0_len hp1_len hqm1 hqs1 hql1 hqh1 hqm_len hqs_len hql_len hqh_len
                              hMasks hPart hSl1 hSorted1 hSig1 (fun h => by cases h) hW1
                              (mkHm1 trivial) hFail
                              (fun pt2 qn2 pool0_2 pool1_2 qm2 qs2 ql2 qh2 m2
                                hpt2 hqn2 hp0_2 hp1_2 hqm2 hqs2 hql2 hqh2 hSl2 hSorted2 hSig2
                                hW2 hEv2 hm2 => by
                                have mkHm2 : True → _ := fun _ => hm2; clear hm2
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    try refine FC.Head.head_wp_jump rfl rfl ?_
                                    refine hRecStep (jV + 1#32) pt2 qn2 pool0_2 pool1_2 qm2 qs2
                                      ql2 qh2 m2 hjp1 hpt2 hqn2 hp0_2 hp1_2 hqm2 hqs2 hql2 hqh2
                                      hSl2 hSorted2 hSig2 hW2 ?_ (mkHm2 trivial)
                                    intro ρ; refine miter_add_B (hEvA ρ) ?_
                                    have hEv2' := hw ▸ hEv2 ρ; have hEv1' := hw ▸ hEv1 ρ
                                    rw [hEv2', hEv1', BitVec.add_assoc]; congr 1
                                    rw [sp0_out_step_odd_gen (-BitVec.ofNat w (2 ^ jV.toNat))
                                      (cSig g ρ bindArr) rfB hodd hnlnh'
                                      (by rw [hlh0', BitVec.neg_neg]), hrfB_eq,
                                      hBind.out_sig ρ (hbj_toNat ▸ hbj_out) hrfB_ne]))
                · ftactic =>
                    have heven : (rfB &&& 1#32) = 0#32 := hc
                    refine sp0_call_addQ_wp Γ hAddQ 1 (2 * (rfB >>> (1 : Nat)).toNat) 0 rfl
                      (by dsimp only [Arg.val, lift2]
                          change (2#32 * (rfB >>> (1 : Nat))).toNat =
                            2 * (rfB >>> (1 : Nat)).toNat
                          rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
                            Nat.mod_eq_of_lt (by rw [hshB]; omega)])
                      rfl rfl hptA hqnA hpc htc hqcap32 hpcap32 hnnets hnn2 hp0A hp1A hp0_len
                      hp1_len hqmA hqsA hqlA hqhA hqm_len hqs_len hql_len hqh_len hMasks hPart
                      hSlA hSortedA hSigA (fun h => by cases h) hWA (mkHmA trivial) hFail
                      (fun pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                        hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1 hSig1
                        hW1 hEv1 hm1 => by
                        have mkHm1 : True → _ := fun _ => hm1; clear hm1
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            try refine FC.Head.head_wp_jump rfl rfl ?_
                            refine hRecStep (jV + 1#32) pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                              hjp1 hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1 hSig1
                              hW1 ?_ (mkHm1 trivial)
                            intro ρ; refine miter_add_B (hEvA ρ) ?_
                            have hEv1' := hw ▸ hEv1 ρ
                            rw [hEv1', sp0_out_step_even_gen (-BitVec.ofNat w (2 ^ jV.toNat))
                              (cSig g ρ bindArr) rfB heven hnlnh', hrfB_eq,
                              hBind.out_sig ρ (hbj_toNat ▸ hbj_out) hrfB_ne])
            clear hJ_elseB
            have hrfB_rn :
                ((outRefArr[wV.toNat + jV.toNat]'hbj_arr') >>> 1#32).toNat < ruleN.length := by
              rw [← hrfB_eq] at hrfB_lt
              exact Nat.lt_of_lt_of_le (by simpa [rfB] using hrfB_lt) hruleN_len
            have hrfB_rn' :
                ((outRefArr[wV.toNat + jV.toNat]'hbj_arr') >>> 1).toNat < ruleN.length := hrfB_rn
            sym =>
              fsteps_nogrp
              ftactic =>
                refine Or.inr ?_
                have hncB : (olit.getD (w + jV.toNat) 0#32).toNat ≤ 1 := by
                  rw [getD_eq_getElem olit 0#32 (by omega)]
                  have hle : (olit[wV.toNat + jV.toNat]'hbj_ol').toNat ≤ 1 := by assumption
                  simpa only [hw_eq] using hle
                have hol := holit_eq (w + jV.toNat) (by omega)
                omega

private theorem sp0_miter_A_wp (Γ : T.Env)
    (hAddQ : Γ.Has "ar_add_q" arAddQSpec)
    {cx : Val i64} {Q : Post [.bool]} {X : XPost} {w : Nat}
    {s : ArCtxState} {g : Aig}
    {bindArr inNetArr outRefArr partnerArr olit ruleN : List (BitVec 32)}
    {tm0 tm1 : List (BitVec 32)} {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)}
    {pool0 pool1 qm : List (BitVec 32)} {qs ql qh : List (BitVec 64)}
    {restQ R : Mem 64 → Prop} {jV : BitVec 32} {l0 h0 nl nh : BitVec 64} {JA : Cont []}
    {pt qn : Nat} {pool0C pool1C qmC : List (BitVec 32)}
    {qsC qlC qhC : List (BitVec 64)} {mL : Mem 64}
    (hw : w = s.modW) (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2)
    (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32) (hpcap32 : s.pcap.toNat < 2 ^ 32)
    (hnnets : s.n_nets.toNat ≤ 0x3FFFFFFF) (hnn2 : 2 * s.n_nets.toNat < 2 ^ 32)
    (holit_len : olit.length = g.outs.length)
    (holit_eq : ∀ j < g.outs.length, (olit.getD j 0#32).toNat = g.outs.getD j 0)
    (hruleN_len : s.n_nets.toNat ≤ ruleN.length)
    (hp0_len : s.pcap.toNat ≤ pool0.length) (hp1_len : s.pcap.toNat ≤ pool1.length)
    (hqm_len : s.qcap.toNat ≤ qm.length) (hqs_len : s.qcap.toNat ≤ qs.length)
    (hql_len : s.qcap.toNat ≤ ql.length) (hqh_len : s.qcap.toNat ≤ qh.length)
    (hMasks : MasksOk s.modW s.mlo s.mhi) (hBind : BindRep s g bindArr inNetArr outRefArr)
    (hPart : ∀ ρ : Nat → Bool, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr)
    (hj_out : jV.toNat < s.n_out.toNat)
    (hj_arr : jV.toNat < outRefArr.length) (hj_ol : jV.toNat < olit.length)
    (hlh0' : coeff128 w l0 h0 = BitVec.ofNat w (2 ^ jV.toNat))
    (hnlnh' : coeff128 w nl nh = -BitVec.ofNat w (2 ^ jV.toNat))
    (hpt : pt ≤ s.pcap.toNat) (hqn : qn ≤ s.qcap.toNat)
    (hp0C : pool0C.length = pool0.length) (hp1C : pool1C.length = pool1.length)
    (hqmC : qmC.length = qm.length) (hqsC : qsC.length = qs.length)
    (hqlC : qlC.length = ql.length) (hqhC : qhC.length = qh.length)
    (hSl : ∀ idx < qn,
      MonoSliceOk (if s.pc.toNat = 0 then pool0C else pool1C)
          (qmC.getD idx 0#32).toNat pt ∧
      ((if s.pc.toNat = 0 then pool0C else pool1C).getD
        (qmC.getD idx 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSorted : ∀ idx < qn,
      MonoSorted (if s.pc.toNat = 0 then pool0C else pool1C) (qmC.getD idx 0#32).toNat)
    (hSig : SigOk (if s.pc.toNat = 0 then pool0C else pool1C) qmC qsC qn)
    (hW : monoTotalWords (if s.pc.toNat = 0 then pool0C else pool1C) qmC qn ≤ pt)
    (hEv : ∀ ρ : Nat → Bool,
      polyEval w (cSig g ρ bindArr) (if s.pc.toNat = 0 then pool0C else pool1C) qmC qlC qhC qn =
        BitVec.ofNat w (outSlice g ρ 0 jV.toNat) - BitVec.ofNat w (outSlice g ρ w jV.toNat))
    (hmL : (arCtxMem cx (Sp0LoopState s pt qn) ⋆ array (t := i32) s.bind bindArr ⋆
      array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
      array (t := i32) s.partner partnerArr ⋆
      tMem (Sp0LoopState s pt qn) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0C pool1C ⋆
      array (t := i32) s.qm qmC ⋆ array64 s.qs qsC ⋆ array64 s.ql qlC ⋆
      array64 s.qh qhC ⋆ restQ ⋆
      (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) mL)
    (hFail : ∀ {ptF qnF : Nat} {pool0F pool1F qmF : List (BitVec 32)}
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
        array64 s.qh qhF ⋆ restQ ⋆
        (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) mF →
      Q (false, ⟨⟩) mF)
    (hJA : ∀ (xs : Tup Val []) (mA : Mem 64),
      (∃ (ptA qnA : Nat) (pool0A pool1A qmA : List (BitVec 32))
          (qsA qlA qhA : List (BitVec 64)),
        ptA ≤ s.pcap.toNat ∧ qnA ≤ s.qcap.toNat ∧
        pool0A.length = pool0.length ∧ pool1A.length = pool1.length ∧
        qmA.length = qm.length ∧ qsA.length = qs.length ∧
        qlA.length = ql.length ∧ qhA.length = qh.length ∧
        (∀ idx < qnA,
          MonoSliceOk (if s.pc.toNat = 0 then pool0A else pool1A)
              (qmA.getD idx 0#32).toNat ptA ∧
          ((if s.pc.toNat = 0 then pool0A else pool1A).getD
            (qmA.getD idx 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        (∀ idx < qnA,
          MonoSorted (if s.pc.toNat = 0 then pool0A else pool1A)
            (qmA.getD idx 0#32).toNat) ∧
        SigOk (if s.pc.toNat = 0 then pool0A else pool1A) qmA qsA qnA ∧
        monoTotalWords (if s.pc.toNat = 0 then pool0A else pool1A) qmA qnA ≤ ptA ∧
        (∀ ρ : Nat → Bool,
          polyEval w (cSig g ρ bindArr) (if s.pc.toNat = 0 then pool0A else pool1A)
              qmA qlA qhA qnA =
            BitVec.ofNat w (outSlice g ρ 0 (jV.toNat + 1)) -
              BitVec.ofNat w (outSlice g ρ w jV.toNat)) ∧
        (arCtxMem cx (Sp0LoopState s ptA qnA) ⋆ array (t := i32) s.bind bindArr ⋆
          array (t := i32) s.in_net inNetArr ⋆
          array (t := i32) s.out_ref outRefArr ⋆
          array (t := i32) s.partner partnerArr ⋆
          tMem (Sp0LoopState s ptA qnA) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0A pool1A ⋆
          array (t := i32) s.qm qmA ⋆ array64 s.qs qsA ⋆ array64 s.ql qlA ⋆
          array64 s.qh qhA ⋆ restQ ⋆
          (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) mA) →
      JA xs mA) :
    wp Γ Q X (sp0MiterAExpr cx jV l0 h0 nl nh (outRefArr[jV.toNat]'hj_arr) (JA, ())) mL := by
  let rfA := outRefArr[jV.toNat]'hj_arr
  have hrfA_eq : rfA = outRefArr.getD jV.toNat 0#32 :=
    (getD_eq_getElem outRefArr 0#32 hj_arr).symm
  have mkHmL : True → _ := fun _ => hmL
  obtain ⟨RtL_opq, hmL_fast⟩ : ∃ RtL_opq : Mem 64 → Prop,
      (arCtxMem cx (Sp0LoopState s pt qn) ⋆ array (t := i32) s.out_ref outRefArr ⋆
       array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ RtL_opq) mL :=
    ⟨_, by framecalc using hmL⟩
  clear hmL
  delta sp0MiterAExpr
  refine wp_unroll_group fun J_thenA hJ_thenA => ?_
  have hToThenA :
      outRefArr.getD jV.toNat 0#32 = cNone32 ∨ g.outs.getD jV.toNat 0 ≤ 1 →
      J_thenA () mL := by
    intro hconstA
    refine hJ_thenA () mL ?_
    refine wp_unroll_group fun _ hEndA => ?_
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlit1 : g.litVal (fun _ => false) (g.outs.getD jV.toNat 0) = true := by
            rw [hBind.miterOut_bit (fun _ => false) hj_out hconstA]
            have hol := holit_eq jV.toNat (by omega)
            have helem : olit[jV.toNat]'hj_ol = olit.getD jV.toNat 0#32 :=
              (getD_eq_getElem olit 0#32 hj_ol).symm
            have hc1 : (olit.getD jV.toNat 0#32).toNat = 1 := by
              rw [← helem]; exact congrArg BitVec.toNat hc
            rw [← hol, hc1]; decide
          refine sp0_call_addQ_wp Γ hAddQ 0 0 0 rfl rfl rfl rfl hpt hqn hpc htc
            hqcap32 hpcap32 hnnets hnn2 hp0C hp1C hp0_len hp1_len hqmC hqsC
            hqlC hqhC hqm_len hqs_len hql_len hqh_len hMasks hPart hSl hSorted
            hSig (fun h => by cases h) hW (mkHmL trivial) hFail
            (fun pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
              hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1 hSig1
              hW1 hEv1 hm1 => by
              have mkHm1 : True → _ := fun _ => hm1; clear hm1
              sym =>
                fsteps_nogrp
                ftactic =>
                  try apply hJA
                  refine ⟨pt1, qn1, pool0_1, pool1_1, qm1, qs1, ql1, qh1,
                    hpt1, hqn1, hp0_1, hp1_1, hqm1, hqs1, hql1, hqh1, hSl1,
                    hSorted1, hSig1, hW1, ?_, mkHm1 trivial⟩
                  intro ρ; refine miter_add_A (hEv ρ) ?_
                  have hEv1' := hw ▸ hEv1 ρ
                  rw [hEv1', ← hlh0']
                  have hlitρ : g.litVal ρ (g.outs.getD jV.toNat 0) = true := by
                    rw [hBind.miterOut_bit ρ hj_out hconstA,
                      ← hBind.miterOut_bit (fun _ => false) hj_out hconstA]
                    exact hlit1
                  rw [hlitρ]; simp [addQSyms, monoValL, bv])
      · ftactic =>
          try apply hJA
          refine ⟨pt, qn, pool0C, pool1C, qmC, qsC, qlC, qhC,
            hpt, hqn, hp0C, hp1C, hqmC, hqsC, hqlC, hqhC, hSl, hSorted, hSig,
            hW, ?_, mkHmL trivial⟩
          intro ρ; refine miter_add_A (hEv ρ) ?_
          have hlit0 : g.litVal ρ (g.outs.getD jV.toNat 0) = false := by
            rw [hBind.miterOut_bit ρ hj_out hconstA]
            have hol := holit_eq jV.toNat (by omega)
            have helem : olit[jV.toNat]'hj_ol = olit.getD jV.toNat 0#32 :=
              (getD_eq_getElem olit 0#32 hj_ol).symm
            have hne1 : (olit.getD jV.toNat 0#32).toNat ≠ 1 := by
              intro h1; apply hc; rw [helem]
              exact BitVec.eq_of_toNat_eq (by simpa using h1)
            have h01 : g.outs.getD jV.toNat 0 ≤ 1 := by
              rcases hconstA with hnone | hle
              · rcases hBind.out_ok jV.toNat hj_out with ⟨_, _, ha⟩ | hok
                · exact ha
                · have hlt := hok.1; rw [hnone] at hlt
                  have hcc : (cNone32 >>> 1).toNat = 0x7FFFFFFF := by decide
                  omega
              · exact hle
            have h0 : g.outs.getD jV.toNat 0 = 0 := by omega
            rw [h0]; decide
          rw [hlit0]; simp [bv, BitVec.add_zero]
  clear hJ_thenA
  sym =>
    fstep; fstep
    · ftactic => exact hToThenA (Or.inl (hrfA_eq ▸ hc))
    · ftactic =>
        have hrfA_ne : outRefArr.getD jV.toNat 0#32 ≠ cNone32 := hrfA_eq ▸ hc
        have hrfA_lt := ((hBind.out_ok jV.toNat hj_out).resolve_left
          (fun h => hrfA_ne h.2.1)).1
        refine wp_unroll_group fun J_elseA hJ_elseA => ?_
        have hToElseA : J_elseA () mL := by
          refine hJ_elseA () mL ?_
          refine wp_unroll_group fun _ hEndA => ?_
          have hshA : (rfA >>> (1 : Nat)).toNat = rfA.toNat / 2 := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hodd : (rfA &&& 1#32) ≠ 0#32 := hc
                refine sp0_call_addQ_wp Γ hAddQ 0 0 0 rfl rfl rfl rfl hpt hqn
                  hpc htc hqcap32 hpcap32 hnnets hnn2 hp0C hp1C hp0_len hp1_len
                  hqmC hqsC hqlC hqhC hqm_len hqs_len hql_len hqh_len hMasks
                  hPart hSl hSorted hSig (fun h => by cases h) hW
                  (mkHmL trivial) hFail
                  (fun pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                    hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1
                    hSig1 hW1 hEv1 hm1 => by
                    have mkHm1 : True → _ := fun _ => hm1; clear hm1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine sp0_call_addQ_wp Γ hAddQ 1
                          (2 * (rfA >>> (1 : Nat)).toNat) 0 rfl
                          (by dsimp only [Arg.val, lift2]
                              change (2#32 * (rfA >>> (1 : Nat))).toNat =
                                2 * (rfA >>> (1 : Nat)).toNat
                              rw [BitVec.toNat_mul,
                                show (2#32 : BitVec 32).toNat = 2 from rfl,
                                Nat.mod_eq_of_lt (by rw [hshA]; omega)])
                          rfl rfl hpt1 hqn1 hpc htc hqcap32 hpcap32
                          hnnets hnn2 hp0_1 hp1_1 hp0_len hp1_len hqm1 hqs1
                          hql1 hqh1 hqm_len hqs_len hql_len hqh_len hMasks
                          hPart hSl1 hSorted1 hSig1 (fun h => by cases h) hW1
                          (mkHm1 trivial) hFail
                          (fun pt2 qn2 pool0_2 pool1_2 qm2 qs2 ql2 qh2 m2
                            hpt2 hqn2 hp0_2 hp1_2 hqm2 hqs2 hql2 hqh2 hSl2
                            hSorted2 hSig2 hW2 hEv2 hm2 => by
                            have mkHm2 : True → _ := fun _ => hm2; clear hm2
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                try apply hJA
                                refine ⟨pt2, qn2, pool0_2, pool1_2, qm2, qs2,
                                  ql2, qh2, hpt2, hqn2, hp0_2, hp1_2, hqm2, hqs2,
                                  hql2, hqh2, hSl2, hSorted2, hSig2, hW2, ?_,
                                  mkHm2 trivial⟩
                                intro ρ; refine miter_add_A (hEv ρ) ?_
                                have hEv2' := hw ▸ hEv2 ρ
                                have hEv1' := hw ▸ hEv1 ρ
                                rw [hEv2', hEv1', BitVec.add_assoc]
                                congr 1
                                rw [sp0_out_step_odd_gen
                                  (BitVec.ofNat w (2 ^ jV.toNat))
                                  (cSig g ρ bindArr) rfA hodd hlh0' hnlnh',
                                  hrfA_eq, hBind.out_sig ρ hj_out hrfA_ne]))
            · ftactic =>
                have heven : (rfA &&& 1#32) = 0#32 := hc
                refine sp0_call_addQ_wp Γ hAddQ 1
                  (2 * (rfA >>> (1 : Nat)).toNat) 0 rfl
                  (by dsimp only [Arg.val, lift2]
                      change (2#32 * (rfA >>> (1 : Nat))).toNat =
                        2 * (rfA >>> (1 : Nat)).toNat
                      rw [BitVec.toNat_mul,
                        show (2#32 : BitVec 32).toNat = 2 from rfl,
                        Nat.mod_eq_of_lt (by rw [hshA]; omega)])
                  rfl rfl hpt hqn hpc htc hqcap32 hpcap32
                  hnnets hnn2 hp0C hp1C hp0_len hp1_len hqmC hqsC hqlC hqhC
                  hqm_len hqs_len hql_len hqh_len hMasks hPart hSl hSorted hSig
                  (fun h => by cases h) hW (mkHmL trivial) hFail
                  (fun pt1 qn1 pool0_1 pool1_1 qm1 qs1 ql1 qh1 m1
                    hpt1 hqn1 hp0_1 hp1_1 hqm1 hqs1 hql1 hqh1 hSl1 hSorted1
                    hSig1 hW1 hEv1 hm1 => by
                    have mkHm1 : True → _ := fun _ => hm1; clear hm1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        try apply hJA
                        refine ⟨pt1, qn1, pool0_1, pool1_1, qm1, qs1, ql1, qh1,
                          hpt1, hqn1, hp0_1, hp1_1, hqm1, hqs1, hql1, hqh1, hSl1,
                          hSorted1, hSig1, hW1, ?_, mkHm1 trivial⟩
                        intro ρ; refine miter_add_A (hEv ρ) ?_
                        have hEv1' := hw ▸ hEv1 ρ
                        rw [hEv1', sp0_out_step_even_gen
                          (BitVec.ofNat w (2 ^ jV.toNat))
                          (cSig g ρ bindArr) rfA heven hlh0', hrfA_eq,
                          hBind.out_sig ρ hj_out hrfA_ne])
        clear hJ_elseA
        have hrfA_rn :
            ((outRefArr[jV.toNat]'hj_arr) >>> 1#32).toNat < ruleN.length := by
          rw [← hrfA_eq] at hrfA_lt
          exact Nat.lt_of_lt_of_le (by simpa [rfA] using hrfA_lt) hruleN_len
        have hrfA_rn' :
            ((outRefArr[jV.toNat]'hj_arr) >>> 1).toNat < ruleN.length := hrfA_rn
        sym =>
          fsteps_nogrp
          ftactic =>
            refine Or.inr ?_
            have hncA : (olit[jV.toNat]'hj_ol).toNat ≤ 1 := by assumption
            have hol := holit_eq jV.toNat (by omega)
            have helem : olit[jV.toNat]'hj_ol = olit.getD jV.toNat 0#32 :=
              (getD_eq_getElem olit 0#32 hj_ol).symm
            have hle1 : (olit.getD jV.toNat 0#32).toNat ≤ 1 := by
              rw [← helem]; exact hncA
            omega

/-! ## 2. `SPEC_MITER` Loop (`sp0_miter_loop_wp`) -/

public theorem sp0_miter_loop_wp (Γ : T.Env)
    (hAddQ : Γ.Has "ar_add_q" arAddQSpec)
    (hMerge : Γ.Has "ar_merge_products" arMergeProductsSpec)
    (hCneg : Γ.Has "ar_cneg" arCnegSpec)
    (hCpow2 : Γ.Has "ar_cpow2" arCpow2Spec)
    {cx : Val i64} {Q : Post [.bool]} {X : XPost} {w : Nat}
    {s : ArCtxState} {g : Aig} {bindArr inNetArr outRefArr partnerArr olit ruleN : List (BitVec 32)}
    {tm0 tm1 : List (BitVec 32)} {ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)}
    {pool0 pool1 qm : List (BitVec 32)} {qs ql qh : List (BitVec 64)}
    {ix ix2 bx vqOff vq : List (BitVec 32)} {vqSkip : List (BitVec 8)}
    {restQ R : Mem 64 → Prop} {m : Mem 64}
    (hw : w = s.modW) (hspec2 : s.spec = 2#32)
    (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2) (htcap30 : s.tcap.toNat < 2 ^ 30)
    (hqcap32 : s.qcap.toNat + 16 < 2 ^ 32) (hpcap32 : s.pcap.toNat < 2 ^ 32)
    (hnnets : s.n_nets.toNat ≤ 0x3FFFFFFF) (hnn2 : 2 * s.n_nets.toNat < 2 ^ 32)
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
    (hqBack : ∀ s' qm' qs' ql' qh',
      s'.qm = s.qm → s'.qs = s.qs → s'.ql = s.ql → s'.qh = s.qh →
      s'.ix = s.ix → s'.ix2 = s.ix2 → s'.bx = s.bx →
      s'.vq_off = s.vq_off → s'.vq = s.vq → s'.vq_skip = s.vq_skip → qm'.length = qm.length →
      qMem s' qm' qs' ql' qh' ix ix2 bx vqOff vq vqSkip =
        (array (t := i32) s'.qm qm' ⋆ array64 s'.qs qs' ⋆ array64 s'.ql ql' ⋆
          array64 s'.qh qh' ⋆ restQ))
    (hm : (arCtxMem cx (Sp0LoopState s 0 0) ⋆ array (t := i32) s.bind bindArr ⋆
      array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
      array (t := i32) s.partner partnerArr ⋆
      tMem (Sp0LoopState s 0 0) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
      array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
      array64 s.qh qh ⋆ restQ ⋆
      (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) m)
    (hFail : ∀ {ptF qnF : Nat} {pool0F pool1F qmF : List (BitVec 32)}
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
        array64 s.qh qhF ⋆ restQ ⋆
        (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) mF →
      Q (false, ⟨⟩) mF)
    (hExitQ : ∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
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
        qMem s' qm' qs' ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆
        (array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R)) m' →
      Q (ok, ⟨⟩) m') :
    wp Γ Q X (sp0FindTrue 20 (ar_build_sp0_body Val Cont (cx, ()))) m := by
  let R0 := array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ R
  let wV : BitVec 32 := s.n_out >>> (1 : Nat)
  have hev_out : g.outs.length % 2 = 0 := hBind.out_even hspec2
  have hs_modW : w = g.outs.length / 2 := by
    rw [hw]; simp [ArCtxState.modW, hspec2, hBind.out_eq]
  have hw_eq : wV.toNat = w := by
    dsimp only [wV]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, hBind.out_eq, hs_modW]
  have hw_2 : 2 * w = g.outs.length := by omega
  have hw_bd : 1 ≤ w ∧ w ≤ 128 := by rw [hw]; exact hBind.out_bounds
  have hnout_eq : s.n_out.toNat = g.outs.length := hBind.out_eq
  have mkHm0 : True → _ := fun _ => hm
  obtain ⟨Rt0_opq, hm0_fast⟩ : ∃ Rt0_opq : Mem 64 → Prop,
      (arCtxMem cx (Sp0LoopState s 0 0) ⋆ Rt0_opq) m := ⟨_, by framecalc using hm⟩
  clear hm; dsimp only [ar_build_sp0_body]; simp only [sp0FindTrue, sp0StepStraight]
  sym => fsteps_nogrp; ftactic =>
      refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i32]) (mL : Mem 64) =>
          let ⟨jV, ⟨⟩⟩ := args
          jV.toNat ≤ w ∧ rem = w - jV.toNat ∧
          ∃ (pt qn : Nat) (pool0C pool1C qmC : List (BitVec 32)) (qsC qlC qhC : List (BitVec 64)),
            pt ≤ s.pcap.toNat ∧ qn ≤ s.qcap.toNat ∧
            pool0C.length = pool0.length ∧ pool1C.length = pool1.length ∧
            qmC.length = qm.length ∧ qsC.length = qs.length ∧
            qlC.length = ql.length ∧ qhC.length = qh.length ∧
            (∀ idx < qn,
              MonoSliceOk (if s.pc.toNat = 0 then pool0C else pool1C)
                  (qmC.getD idx 0#32).toNat pt ∧
              ((if s.pc.toNat = 0 then pool0C else pool1C).getD
                (qmC.getD idx 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
            (∀ idx < qn,
              MonoSorted (if s.pc.toNat = 0 then pool0C else pool1C)
                (qmC.getD idx 0#32).toNat) ∧
            SigOk (if s.pc.toNat = 0 then pool0C else pool1C) qmC qsC qn ∧
            monoTotalWords (if s.pc.toNat = 0 then pool0C else pool1C) qmC qn ≤ pt ∧
            (∀ ρ : Nat → Bool,
              polyEval w (cSig g ρ bindArr) (if s.pc.toNat = 0 then pool0C else pool1C)
                  qmC qlC qhC qn =
                BitVec.ofNat w (outSlice g ρ 0 jV.toNat) -
                  BitVec.ofNat w (outSlice g ρ w jV.toNat)) ∧
            (arCtxMem cx (Sp0LoopState s pt qn) ⋆ array (t := i32) s.bind bindArr ⋆
              array (t := i32) s.in_net inNetArr ⋆ array (t := i32) s.out_ref outRefArr ⋆
              array (t := i32) s.partner partnerArr ⋆
              tMem (Sp0LoopState s pt qn) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0C pool1C ⋆
              array (t := i32) s.qm qmC ⋆ array64 s.qs qsC ⋆ array64 s.ql qlC ⋆
              array64 s.qh qhC ⋆ restQ ⋆ R0) mL) ?_ ?_
      · intro J1 rem ⟨jV, ⟨⟩⟩ mL hrec1
          ⟨hj_le, _, pt, qn, pool0C, pool1C, qmC, qsC, qlC, qhC,
            hpt, hqn, hp0C, hp1C, hqmC, hqsC, hqlC, hqhC, hSl, hSorted, hSig, hW, hEv, hmL⟩
        have mkHmL : True → _ := fun _ => hmL
        obtain ⟨RtL_opq, hmL_fast⟩ : ∃ RtL_opq : Mem 64 → Prop,
            (arCtxMem cx (Sp0LoopState s pt qn) ⋆ array (t := i32) s.out_ref outRefArr ⋆
             array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆ RtL_opq) mL :=
          ⟨_, by dsimp only [R0] at hmL; framecalc using hmL⟩
        clear hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : jV.toNat < w := by
                rw [hs_modW, ← hBind.out_eq]
                simpa [Sp0LoopState, Nat.shiftRight_eq_div_pow] using hc
              have hj_out : jV.toNat < s.n_out.toNat := by omega
              have hj_arr : jV.toNat < outRefArr.length := by have := hBind.out_len; omega
              have hj_ol : jV.toNat < olit.length := by omega
              let Rcp := array (t := i32) s.bind bindArr ⋆ array (t := i32) s.in_net inNetArr ⋆
                array (t := i32) s.out_ref outRefArr ⋆ array (t := i32) s.partner partnerArr ⋆
                tMem (Sp0LoopState s pt qn) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0C pool1C ⋆
                array (t := i32) s.qm qmC ⋆ array64 s.qs qsC ⋆ array64 s.ql qlC ⋆
                array64 s.qh qhC ⋆ restQ ⋆ R0
              refine wp_call_of_spec _ _ (hCpow2 _ _ _ _
                ⟨Sp0LoopState s pt qn, Rcp, hMasks,
                  by have hm := mkHmL trivial; dsimp only [Arg.val, Rcp]; framecalc using hm,
                  fun l0 h0 hlh0 => ?_⟩)
              have hlh0' : coeff128 w l0 h0 = BitVec.ofNat w (2 ^ jV.toNat) := by
                change coeff128 s.modW l0 h0 =
                  if jV.toNat < 128 then BitVec.ofNat s.modW (2 ^ jV.toNat)
                  else 0#(s.modW) at hlh0
                simp only [show jV.toNat < 128 by omega, ite_true] at hlh0
                rw [hw]; exact hlh0
              refine wp_call_of_spec _ _ (hCneg _ _ _ _
                ⟨Sp0LoopState s pt qn, Rcp, hMasks,
                  by have hm := mkHmL trivial; dsimp only [Arg.val, Rcp]; framecalc using hm,
                  fun nl nh hnlnh => ?_⟩)
              have hnlnh' : coeff128 w nl nh = -BitVec.ofNat w (2 ^ jV.toNat) := by
                change coeff128 s.modW nl nh = -coeff128 s.modW l0 h0 at hnlnh
                rw [hw, hnlnh, ← hw, hlh0']
              let rfA := outRefArr[jV.toNat]'hj_arr
              have hrfA_eq : rfA = outRefArr.getD jV.toNat 0#32 :=
                (getD_eq_getElem outRefArr 0#32 hj_arr).symm
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (fun (_ : Tup Val []) mA =>
                      ∃ (ptA qnA : Nat) (pool0A pool1A qmA : List (BitVec 32))
                        (qsA qlA qhA : List (BitVec 64)),
                        ptA ≤ s.pcap.toNat ∧ qnA ≤ s.qcap.toNat ∧
                        pool0A.length = pool0.length ∧ pool1A.length = pool1.length ∧
                        qmA.length = qm.length ∧ qsA.length = qs.length ∧
                        qlA.length = ql.length ∧ qhA.length = qh.length ∧
                        (∀ idx < qnA,
                          MonoSliceOk (if s.pc.toNat = 0 then pool0A else pool1A)
                              (qmA.getD idx 0#32).toNat ptA ∧
                          ((if s.pc.toNat = 0 then pool0A else pool1A).getD
                            (qmA.getD idx 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
                        (∀ idx < qnA,
                          MonoSorted (if s.pc.toNat = 0 then pool0A else pool1A)
                            (qmA.getD idx 0#32).toNat) ∧
                        SigOk (if s.pc.toNat = 0 then pool0A else pool1A) qmA qsA qnA ∧
                        monoTotalWords (if s.pc.toNat = 0 then pool0A else pool1A) qmA qnA ≤ ptA ∧
                        (∀ ρ : Nat → Bool,
                          polyEval w (cSig g ρ bindArr) (if s.pc.toNat = 0 then pool0A else pool1A)
                              qmA qlA qhA qnA =
                            BitVec.ofNat w (outSlice g ρ 0 (jV.toNat + 1)) -
                              BitVec.ofNat w (outSlice g ρ w jV.toNat)) ∧
                        (arCtxMem cx (Sp0LoopState s ptA qnA) ⋆ array (t := i32) s.bind bindArr ⋆
                          array (t := i32) s.in_net inNetArr ⋆
                          array (t := i32) s.out_ref outRefArr ⋆
                          array (t := i32) s.partner partnerArr ⋆
                          tMem (Sp0LoopState s ptA qnA) tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
                            pool0A pool1A ⋆
                          array (t := i32) s.qm qmA ⋆ array64 s.qs qsA ⋆ array64 s.ql qlA ⋆
                          array64 s.qh qhA ⋆ restQ ⋆ R0) mA) ?_ ?_
                  · rintro JA ⟨⟩ mA ⟨ptA, qnA, pool0A, pool1A, qmA, qsA, qlA, qhA,
                      hptA, hqnA, hp0A, hp1A, hqmA, hqsA, hqlA, hqhA, hSlA, hSortedA, hSigA,
                      hWA, hEvA, hmA⟩
                    apply_kernel_wp_change (sp0MiterBExpr cx wV (J1, ()) jV l0 h0 nl nh)
                    exact sp0_miter_B_wp Γ hAddQ hw hspec2 hs_modW hw_eq hj_lt hpc htc hqcap32
                      hpcap32 hnnets hnn2 holit_len holit_eq hruleN_len hp0_len hp1_len hqm_len
                      hqs_len hql_len hqh_len hMasks hBind hPart hlh0' hnlnh' hptA hqnA hp0A hp1A
                      hqmA hqsA hqlA hqhA hSlA hSortedA hSigA hWA hEvA hmA hFail
                      (fun j' ptB qnB pool0B pool1B qmB qsB qlB qhB mB hj'
                        hptB hqnB hp0B hp1B hqmB hqsB hqlB hqhB hSlB hSortedB hSigB hWB hEvB hmB =>
                        hrec1 (w - j'.toNat) (j', ⟨⟩) mB (by omega)
                          ⟨by omega, rfl, ptB, qnB, pool0B, pool1B, qmB, qsB, qlB, qhB,
                            hptB, hqnB, hp0B, hp1B, hqmB, hqsB, hqlB, hqhB, hSlB, hSortedB, hSigB,
                            hWB, fun ρ => by rw [hj']; exact hEvB ρ, hmB⟩)
                  · intro JA hJA
                    apply_kernel_wp_change (sp0MiterAExpr cx jV l0 h0 nl nh rfA (JA, ()))
                    exact sp0_miter_A_wp Γ hAddQ hw hpc htc hqcap32 hpcap32 hnnets hnn2
                      holit_len holit_eq hruleN_len hp0_len hp1_len hqm_len hqs_len hql_len hqh_len
                      hMasks hBind hPart hj_out hj_arr hj_ol hlh0' hnlnh' hpt hqn hp0C hp1C
                      hqmC hqsC hqlC hqhC hSl hSorted hSig hW hEv (mkHmL trivial) hFail hJA
          · ftactic =>
              exact hFail hpt hqn hp0C hp1C hqmC hqsC hqlC hqhC (mkHmL trivial)
          · ftactic =>
              have hj_done : jV.toNat = w := by
                have hc' : ¬ jV.toNat < s.n_out.toNat / 2 := by
                  simpa [Sp0LoopState, Nat.shiftRight_eq_div_pow] using ‹¬ jV.toNat < _›
                rw [hs_modW, ← hBind.out_eq] at hj_le
                omega
              rw [hj_done] at hEv
              have hqn_tcap : qn ≤ s.tcap.toNat := by
                have hqn32 : (BitVec.ofNat 32 qn).toNat = qn := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : qn < 2 ^ 32)]
                have hc' : ¬ s.tcap.toNat < (BitVec.ofNat 32 qn).toNat := by
                  simpa [Sp0LoopState] using hc
                omega
              exact sp0_merge_exit_ok Γ hMerge hpc htc htcap30 hqcap32 hpt hqn hqn_tcap
                htm0_len htm1_len hts0_len htl0_len hth0_len hts1_len htl1_len hth1_len
                hp0C hp1C hqmC hqsC hqlC hqhC hp0_len hp1_len hqm_len hqs_len hql_len hqh_len
                hix_len hix2_len hix_eq (sp0TargetEval s.spec s.modW g) hMasks hBind hSl hSorted
                hSig hW (fun ρ => by
                  rw [← hw, hEv ρ]
                  simp only [sp0TargetEval, hspec2, ↓reduceIte])
                hqBack (mkHmL trivial) hExitQ
      · intro J1 hJ1
        refine FC.Head.head_wp_jump rfl rfl (hJ1 w (0#32, ⟨⟩) m
          ⟨Nat.zero_le _, rfl, 0, 0, pool0, pool1, qm, qs, ql, qh,
            Nat.zero_le _, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, rfl,
            fun _ h0 => absurd h0 (Nat.not_lt_zero _),
            fun _ h0 => absurd h0 (Nat.not_lt_zero _), sigOk_empty _ _ _, by simp [monoTotalWords],
            fun _ => by rw [polyEval_zero]; simp [outSlice, outSliceL], mkHm0 trivial⟩)

end LeanQbe.T.Examples.Arisca.Proofs.Poly
