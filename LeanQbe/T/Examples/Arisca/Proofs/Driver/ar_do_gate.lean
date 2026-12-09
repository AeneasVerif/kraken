/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_do_gate
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateBase
import LeanQbe.T.Examples.Arisca.Proofs.Driver.GatePhases
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
meta import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplyPhases

/-!
# WP Soundness Proof for `ar_do_gate` (`Arisca.Proofs.Driver.ar_do_gate`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca (Aig)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver

private theorem gate_wp_jnz_true {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz c t f) m :=
  ⟨fun _ => ht, fun hf => (by cases hc.symm.trans hf)⟩

private theorem gate_wp_jnz_false {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = false) (hf : wp Γ Q X f m) :
    wp Γ Q X (.jnz c t f) m :=
  ⟨fun ht => (by cases hc.symm.trans ht), fun _ => hf⟩

private theorem gate_wp_ult_branch {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a b : Arg Val i32} {va vb : BitVec 32} {t f : Expr Val Cont rs} {m : Mem 64}
    (ha : a.val = va) (hb : b.val = vb)
    (ht : va.toNat < vb.toNat → wp Γ Q X t m)
    (hf : ¬ va.toNat < vb.toNat → wp Γ Q X f m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.1) t f) m := by
  apply FC.Head.head_wp_cmp_bits ha hb
  by_cases h : va.toNat < vb.toNat
  · exact gate_wp_jnz_true (by simp only [Arg.val, evalBits_ult_eq_decide, h, decide_true]) (ht h)
  · exact gate_wp_jnz_false (by simp only [Arg.val, evalBits_ult_eq_decide, h, decide_false]) (hf h)

private theorem arCtxMem_iff_gate_upd {cx : BitVec 64} (s : ArCtxState) {s' : ArCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : ArCtxLengthsOk s')
    (hm : (array64 cx s.blk0 ⋆ array (t := i32) (cx + 616#64) s.u32Blk ⋆
      arCtxGateMem cx s' ⋆ arCtxNonGateEval cx s ⋆ R) m)
    (hblk0 : s'.blk0 = s.blk0 := by rfl)
    (hu32 : s'.u32Blk = s.u32Blk := by rfl)
    (hnon : arCtxNonGateEval cx s' = arCtxNonGateEval cx s := by rfl) :
    (arCtxMem cx s' ⋆ R) m := by
  rw [← hblk0, ← hu32, ← hnon] at hm
  exact arCtxMem_iff_gate.mpr ⟨hl, hm⟩

private theorem arCtxMem_gouts_upd {cx : BitVec 64} (s : ArCtxState) {j outj : BitVec 32}
    {pk : List (BitVec 32)} {A B C : Mem 64 → Prop} {m : Mem 64}
    (hl : ArCtxLengthsOk { s with g_outs := s.g_outs.set j.toNat outj })
    (hpk : pk = s.g_outs.set j.toNat outj)
    (hm : (array64 cx s.blk0 ⋆ (array (t := i32) (cx + 616#64) s.u32Blk ⋆
      (array64 (cx + 208#64) s.g_lmask ⋆ (array64 (cx + 256#64) s.g_tin ⋆
        (array64 (cx + 280#64) s.g_tto ⋆ (array (t := i32) (cx + 700#64) pk ⋆
          (array (t := i32) (cx + 708#64) s.g_innet ⋆
            (array (t := i32) (cx + 720#64) s.g_inneg ⋆
              (array (t := i32) (cx + 732#64) s.g_lnode ⋆
                (array (t := i32) (cx + 756#64) s.g_vs ⋆
                  (arCtxNonGateEval cx s ⋆ (A ⋆ (B ⋆ C))))))))))))) m) :
    (arCtxMem cx { s with g_outs := s.g_outs.set j.toNat outj } ⋆ (A ⋆ B ⋆ C)) m := by
  subst hpk
  refine arCtxMem_iff_gate_upd s hl ?_
  dsimp only [arCtxGateMem]
  simp only [Std.ExtHashMap.sep_assoc] at hm ⊢
  exact hm

private def gateOutExpr (cx : Val i64) (kraw nout nin : Val i32) :
    Expr Val Cont [.bool] :=
  runFastT [.jnzF, .jnzF, .jnzF, .grp32 nout, .grp32 nin] (gateAfterKind cx kraw)

private def gateOutUniqExpr (cx : Val i64) (okO : Val .bool) (kraw nout nin j : Val i32) :
    Expr Val Cont [.bool] :=
  runFastT [.jnzF, .jnzF, .jnzF, .grp32 nout, .grp32 nin, .grpB32 okO j, .jnzF]
    (gateAfterKind cx kraw)

private theorem ar_do_gate_out_uniq_wp {Γ : LeanQbe.T.Env}
    {cx : BitVec 64} {kraw nout nin j : BitVec 32} {sO : ArCtxState}
    {F : Mem 64 → Prop} {mO : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hmO : (arCtxMem cx sO ⋆ F) mO)
    (_hFail : (arCtxMem cx sO ⋆ F) mO → Q (false, ()) mO)
    (hCont : (nout.toNat = 2 → sO.g_outs.getD 0 0#32 ≠ sO.g_outs.getD 1 0#32) →
      wp Γ Q X (gateInExpr cx kraw nout nin) mO) :
    wp Γ Q X (gateOutUniqExpr cx true kraw nout nin j) mO := by
  refine wp_join_group (fun _ mU =>
    mU = mO ∧ (nout.toNat = 2 → sO.g_outs.getD 0 0#32 ≠ sO.g_outs.getD 1 0#32))
    ?_ (fun _Ju _hJu => by
      have hmp := arCtxMem_iff_gate.mp hmO
      have hsO_ok := hmp.1; have hmO_g := hmp.2; clear hmp hmO hCont
      dsimp only [arCtxGateMem] at hmO_g
      have hgo2 : sO.g_outs.length = 2 := hsO_ok.g_outs
      sym =>
        fsteps_nogrp
        · ftactic => exact arCtxMem_iff_gate.mpr ⟨hsO_ok, hmO_g⟩
        · ftactic =>
            refine ⟨rfl, fun _ => ?_⟩
            have hne01 :
                sO.g_outs[0]'(by rw [hgo2]; decide) ≠
                  sO.g_outs[1]'(by rw [hgo2]; decide) := ‹_›
            rwa [d_getD_eq_getElem _ _ (by rw [hgo2]; decide),
              d_getD_eq_getElem _ _ (by rw [hgo2]; decide)]
        · ftactic =>
            exact ⟨rfl, fun hn2 => absurd (BitVec.eq_of_toNat_eq hn2) ‹¬ nout = 2›⟩)
  intro _ _ mU hu
  rw [hu.1]
  apply_kernel_wp_change (gateInExpr cx kraw nout nin)
  exact hCont hu.2

private theorem ar_do_gate_out_wp {Γ : LeanQbe.T.Env}
    {cx : BitVec 64} {kraw nout nin : BitVec 32} {s s1 : ArCtxState} {g : Aig}
    {artBytes : List UInt8}
    {aig : List (BitVec 64)} {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy rsM rsPool : List (BitVec 32)}
    {gcl gch rsL rsH : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hcm : GateCommon Γ s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool)
    (hrn_len : s.n_nets.toNat ≤ ruleN.length)
    (hnout : nout = 1#32 ∨ nout = 2#32)
    (hs1_pos : s1.pos.toNat ≤ s.nw.toNat)
    (hs1_eq : s1 = { s with pos := s1.pos })
    (hm1 : (arCtxMem cx s1 ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
      ruleN partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch
      rsM rsL rsH rsPool R) m1)
    (failPre : GateFailPre cx s artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R Q)
    (hIn : ∀ sO mO,
      (∀ q < nout.toNat, (sO.g_outs.getD q 0#32).toNat < s.n_nets.toNat) →
      (nout.toNat = 2 → sO.g_outs.getD 0 0#32 ≠ sO.g_outs.getD 1 0#32) →
      (s.pos.toNat ≤ s.nw.toNat → sO.pos.toNat ≤ s.nw.toNat) →
      sO = { s with pos := sO.pos, g_outs := sO.g_outs } →
      (arCtxMem cx sO ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
        ruleN partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch
        rsM rsL rsH rsPool R) mO →
      wp Γ Q X (gateInExpr cx kraw nout nin) mO) :
    wp Γ Q X (gateOutExpr cx kraw nout nin) m1 := by
  have hNW := hcm.nw; have hart64 := hcm.art64; have hnw4 := hcm.nw4
  have hbind_len : s.n_nets.toNat ≤ bindArr.length := hcm.bind.bind_len
  have hrsn := hcm.rsn; have hrspt := hcm.rspt
  have ho2 : nout.toNat ≤ 2 := by rcases hnout with rfl | rfl <;> decide
  let Frest := gateBodyMem s aig olit bindArr ruleOff ruleN partnerArr flippedArr
    inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R
  let Fnb := gateFnbMem s artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
    inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R
  refine wp_loop_group (ts := [.bool, i32]) (fun kj p mO =>
    p.1 = true ∧ p.2.1.toNat ≤ nout.toNat ∧ kj = nout.toNat - p.2.1.toNat ∧ ∃ sO,
      (s.pos.toNat ≤ s.nw.toNat → sO.pos.toNat ≤ s.nw.toNat) ∧
      sO = { s with pos := sO.pos, g_outs := sO.g_outs } ∧
      (∀ q < p.2.1.toNat, (sO.g_outs.getD q 0#32).toNat < s.n_nets.toNat) ∧
      (arCtxMem cx sO ⋆ bytes s.art artBytes ⋆ Frest) mO)
    (fun J1 kj p mO hrec1 hinv => by
      rcases p with ⟨okO, j, ⟨⟩⟩
      have hokO : okO = true := hinv.1
      have hj_le : j.toNat ≤ nout.toNat := hinv.2.1
      have hk_1 : kj = nout.toNat - j.toNat := hinv.2.2.1
      refine hinv.2.2.2.elim fun sO hsO => ?_
      have hposO := hsO.1; have hsO_eq := hsO.2.1
      have hOutsO := hsO.2.2.1; have hmO := hsO.2.2.2
      clear hinv hsO
      subst hokO
      dsimp (config := { failIfUnchanged := false }) only at hrec1 hj_le hk_1 hposO hOutsO hmO ⊢
      apply gate_wp_ult_branch (va := j) (vb := nout) rfl rfl
      · intro hj_lt
        have hmO' : (arCtxMem cx sO ⋆ bytes sO.art artBytes ⋆ Frest) mO := by
          rw [show sO.art = s.art by rw [hsO_eq]]; exact hmO
        refine gate_nw_step (F := Frest) (cx := cx) hNW rfl
          (by rw [show sO.art = s.art by rw [hsO_eq]]; exact hart64)
          (by rw [show sO.nw = s.nw by rw [hsO_eq]]; exact hnw4) hmO' ?_ ?_
        · intro _ mO1 hmO1
          apply gate_wp_jnz_false rfl
          rw [show sO.art = s.art by rw [hsO_eq]] at hmO1
          exact failPre sO mO1 (by rw [hsO_eq]; exact hrsn)
            (by rw [hsO_eq]; exact hrspt) hposO (by rw [hsO_eq]; rfl) hmO1
        · intro outj sO1 mO1 hu1 hposO1 hu2 hsO1_eq hmO1
          apply gate_wp_jnz_true rfl
          have hposO1' : s.pos.toNat ≤ s.nw.toNat → sO1.pos.toNat ≤ s.nw.toNat :=
            fun _ => by rw [show sO.nw = s.nw by rw [hsO_eq]] at hposO1; exact hposO1
          rw [show sO.art = s.art by rw [hsO_eq]] at hmO1
          have hmO1u : (arCtxMem cx sO1 ⋆ (array (t := i32) sO1.bind bindArr ⋆
              array (t := i32) sO1.rule_n ruleN ⋆ Fnb)) mO1 := by
            have hmO1' : (arCtxMem cx sO1 ⋆ bytes s.art artBytes ⋆ Frest) mO1 := hmO1
            dsimp only [Frest, Fnb] at hmO1' ⊢
            rw [gate_fnb_pack] at hmO1'
            rw [show sO1.bind = s.bind by rw [hsO1_eq, hsO_eq],
              show sO1.rule_n = s.rule_n by rw [hsO1_eq, hsO_eq]]
            exact sep_cast hmO1' (by ac_rfl)
          have hsO1_ok : ArCtxLengthsOk sO1 := by ar_ctx_lengths
          have hblk0_l : sO1.blk0.length = 26 := rfl
          have hu32_l : sO1.u32Blk.length = 21 := rfl
          have hblk0_bind : sO1.blk0[11]'(by rw [hblk0_l]; decide) = sO1.bind := rfl
          have hblk0_rn : sO1.blk0[15]'(by rw [hblk0_l]; decide) = sO1.rule_n := rfl
          have hu32_I : sO1.u32Blk[2]'(by rw [hu32_l]; decide) = sO1.I := rfl
          have hu32_nn : sO1.u32Blk[7]'(by rw [hu32_l]; decide) = sO1.n_nets := rfl
          have hgo_len : j.toNat < sO1.g_outs.length := by have := hsO1_ok.g_outs; wnf_omega
          have hPackO : ∀ mF,
              (arCtxMem cx { sO1 with g_outs := sO1.g_outs.set j.toNat outj } ⋆
                (array (t := i32) sO1.bind bindArr ⋆
                  array (t := i32) sO1.rule_n ruleN ⋆ Fnb)) mF →
              (arCtxMem cx { sO1 with g_outs := sO1.g_outs.set j.toNat outj } ⋆
                bytes s.art artBytes ⋆ Frest) mF := by
            intro mF hmF
            have hbd_eq : array (t := i32) sO1.bind bindArr =
                array (t := i32) s.bind bindArr := by rw [hsO1_eq, hsO_eq]
            have hrn_eq : array (t := i32) sO1.rule_n ruleN =
                array (t := i32) s.rule_n ruleN := by rw [hsO1_eq, hsO_eq]
            have hmF' :
                (arCtxMem cx { sO1 with g_outs := sO1.g_outs.set j.toNat outj } ⋆
                  array (t := i32) s.bind bindArr ⋆
                  array (t := i32) s.rule_n ruleN ⋆ Fnb) mF := by
              rw [hbd_eq, hrn_eq] at hmF; exact sep_cast hmF (by ac_rfl)
            dsimp only [Frest, Fnb]; rw [← gate_fnb_pack] at hmF'; exact hmF'
          have hFailO2 : ∀ mF,
              (arCtxMem cx { sO1 with g_outs := sO1.g_outs.set j.toNat outj } ⋆
                (array (t := i32) sO1.bind bindArr ⋆
                  array (t := i32) sO1.rule_n ruleN ⋆ Fnb)) mF →
              Q (false, ⟨⟩) mF := fun mF hmF =>
            failPre { sO1 with g_outs := sO1.g_outs.set j.toNat outj } mF
              (by rw [hsO1_eq, hsO_eq]; exact hrsn)
              (by rw [hsO1_eq, hsO_eq]; exact hrspt) hposO1'
              (by rw [hsO1_eq, hsO_eq]; rfl) (hPackO mF hmF)
          have hsO1_nn : sO1.n_nets = s.n_nets := by rw [hsO1_eq, hsO_eq]
          have hStepNext : outj.toNat < sO1.n_nets.toNat → ∀ mF,
              (arCtxMem cx { sO1 with g_outs := sO1.g_outs.set j.toNat outj } ⋆
                (array (t := i32) sO1.bind bindArr ⋆
                  array (t := i32) sO1.rule_n ruleN ⋆ Fnb)) mF →
              J1 (true, j + 1#32, ()) mF := by
            intro houtj_lt0 mF hmF'
            have houtj_lt : outj.toNat < s.n_nets.toNat := hsO1_nn ▸ houtj_lt0
            have hjp1 : (j + 1).toNat = j.toNat + 1 :=
              bv32_add1_toNat (by wnf_omega : j.toNat + 1 < 2 ^ 32)
            refine hrec1 (nout.toNat - (j + 1).toNat)
              (true, j + 1, ()) mF (by wnf_omega)
              ⟨rfl, by dsimp only; wnf_omega, rfl,
               { sO1 with g_outs := sO1.g_outs.set j.toNat outj },
               hposO1', by rw [hsO1_eq, hsO_eq],
               fun q hq => ?_, hPackO mF hmF'⟩
            rw [hjp1] at hq
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hq) with rfl | hqlt
            · rw [d_getD_set_eq _ 0#32 _ hgo_len]; exact houtj_lt
            · rw [getD_set_ne _ 0#32 _ (by wnf_omega), hsO1_eq]; exact hOutsO q hqlt
          have hbind_len1 : sO1.n_nets.toNat ≤ bindArr.length := hsO1_nn.symm ▸ hbind_len
          have hrn_len1 : sO1.n_nets.toNat ≤ ruleN.length := hsO1_nn.symm ▸ hrn_len
          dsimp only [Fnb] at hmO1u hFailO2 hStepNext
          generalize hFnbO : gateFnbMem s artBytes aig olit bindArr ruleOff ruleN
            partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy
            gcl gch rsM rsL rsH rsPool R = FnbO at hmO1u hFailO2 hStepNext
          have hmg := arCtxMem_iff_gate.mp hmO1u
          have hmO1_g := hmg.2; clear hmg
          dsimp only [arCtxGateMem] at hmO1_g
          have hsO2_ok : ArCtxLengthsOk
              { sO1 with g_outs := sO1.g_outs.set j.toNat outj } := by
            simp only [arCtxLengthsOk_iff, List.length_set] at hsO1_ok ⊢
            exact hsO1_ok
          clear hm1 hmO hmO' hmO1 hmO1u hFnbO Fnb Frest failPre hcm hIn hrec1 hPackO
            hsO_eq hsO1_eq hs1_eq hs1_pos hposO hposO1 hposO1' hOutsO hrsn hrspt hu1 hu2
            hNW hart64 hnw4 hsO1_nn hbind_len hrn_len hj_le hk_1 ho2 hnout kj
            s g artBytes aig olit ruleOff partnerArr flippedArr inNetArr outRefArr
            stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R s1 sO
          sym =>
            fsteps_nogrp
            · ftactic => exact arCtxMem_gouts_upd sO1 hsO2_ok ‹_› ‹_›
            · ftactic => exact arCtxMem_gouts_upd sO1 hsO2_ok ‹_› ‹_›
            · ftactic => exact arCtxMem_gouts_upd sO1 hsO2_ok ‹_› ‹_›
            · ftactic =>
                have houtj_lt1 : outj.toNat < sO1.n_nets.toNat := by
                  have h1 : ¬ (sO1.u32Blk[7]'(by rw [hu32_l]; decide)).toNat ≤ outj.toNat := by
                    wnf_omega
                  rw [hu32_nn] at h1; wnf_omega
                refine wp_join_group (ts := []) (fun _ mF =>
                  (arCtxMem cx { sO1 with g_outs := sO1.g_outs.set j.toNat outj } ⋆
                    (array (t := i32) sO1.bind bindArr ⋆
                      array (t := i32) sO1.rule_n ruleN ⋆ FnbO)) mF) ?_ ?_
                · intro _ _ mF hmF'
                  apply FC.Head.head_wp_add rfl rfl
                  apply FC.Head.head_wp_jump rfl rfl
                  exact hStepNext houtj_lt1 mF hmF'
                · intro _Jm _hJm
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact arCtxMem_gouts_upd sO1 hsO2_ok ‹_› ‹_›
                    · ftactic => exact arCtxMem_gouts_upd sO1 hsO2_ok ‹_› ‹_›
                    · ftactic => exact arCtxMem_gouts_upd sO1 hsO2_ok ‹_› ‹_›
      · intro hj_nlt
        apply_kernel_wp_change (gateOutUniqExpr cx true kraw nout nin j)
        refine ar_do_gate_out_uniq_wp (F := bytes s.art artBytes ⋆ Frest)
          (sep_cast hmO (by ac_rfl))
          (fun hmO_r => failPre sO mO (by rw [hsO_eq]; exact hrsn)
            (by rw [hsO_eq]; exact hrspt) hposO (by rw [hsO_eq]; rfl)
            (by dsimp only [Frest] at hmO_r; exact sep_cast hmO_r (by ac_rfl)))
          (fun hneU => ?_)
        have houts : ∀ q < nout.toNat,
            (sO.g_outs.getD q 0#32).toNat < s.n_nets.toNat := by
          rw [Nat.le_antisymm (Nat.not_lt.mp hj_nlt) hj_le]; exact hOutsO
        exact hIn sO mO houts hneU hposO hsO_eq hmO)
    (fun J1 hJ1 => by
      have hJ1_0 := hJ1 nout.toNat (true, 0#32, ()) m1 ⟨rfl, Nat.zero_le _,
        Nat.sub_zero _, s1, fun _ => hs1_pos, by rw [hs1_eq],
        fun _ h => absurd h (Nat.not_lt_zero _), hm1⟩
      clear Frest Fnb failPre hcm hIn hm1 hJ1 hs1_eq
      sym => fsteps)

/-- WP soundness proof for `ar_do_gate` against `arDoGateSpec`. -/
public theorem ar_do_gate_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (hMask6 : Γ.Has "ar_mask6" arMask6Spec)
    (hTtsim : Γ.Has "ar_ttsim" arTtsimSpec)
    (hDzero : Γ.Has "ar_dzero" arDzeroSpec)
    (hDlit : Γ.Has "ar_dlit" arDlitSpec)
    (hDmul : Γ.Has "ar_dmul" arDmulSpec)
    (hDaxpy : Γ.Has "ar_daxpy" arDaxpySpec)
    (hDcanon : Γ.Has "ar_dcanon" arDcanonSpec)
    (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    (hInstall : Γ.Has "ar_install_rule" arInstallRuleSpec) :
    ∀ xs m Q X, arDoGateSpec xs m Q X → Func.wp Γ ar_do_gate_body xs m Q X := by
  intro xs m Q X h0
  rcases xs with ⟨cx, ⟨⟩⟩
  apply Exists.elim h0; clear h0; intro s h0
  apply Exists.elim h0; clear h0; intro g h0
  apply Exists.elim h0; clear h0; intro artBytes h0
  apply Exists.elim h0; clear h0; intro aig h0
  apply Exists.elim h0; clear h0; intro olit h0
  apply Exists.elim h0; clear h0; intro bindArr h0
  apply Exists.elim h0; clear h0; intro ruleOff h0
  apply Exists.elim h0; clear h0; intro ruleN h0
  apply Exists.elim h0; clear h0; intro partnerArr h0
  apply Exists.elim h0; clear h0; intro flippedArr h0
  apply Exists.elim h0; clear h0; intro inNetArr h0
  apply Exists.elim h0; clear h0; intro outRefArr h0
  apply Exists.elim h0; clear h0; intro stkN h0
  apply Exists.elim h0; clear h0; intro stkP h0
  apply Exists.elim h0; clear h0; intro memoN h0
  apply Exists.elim h0; clear h0; intro memoV h0
  apply Exists.elim h0; clear h0; intro dense h0
  apply Exists.elim h0; clear h0; intro gsy h0
  apply Exists.elim h0; clear h0; intro gcl h0
  apply Exists.elim h0; clear h0; intro gch h0
  apply Exists.elim h0; clear h0; intro rsM h0
  apply Exists.elim h0; clear h0; intro rsL h0
  apply Exists.elim h0; clear h0; intro rsH h0
  apply Exists.elim h0; clear h0; intro rsPool h0
  apply Exists.elim h0; clear h0; intro R h0
  have hsI := h0.1; have hsM := h0.2.1; have hnn30 := h0.2.2.2.1
  have h1 := h0.2.2.2.2; clear h0
  have hrcap30 := h1.1; have hrpcap32 := h1.2.1; have hart64 := h1.2.2.1; have hnw4 := h1.2.2.2.1
  have h2 := h1.2.2.2.2; clear h1
  have hsn := h2.1; have hsp := h2.2.1; have hmn := h2.2.2.1; have hmv := h2.2.2.2.1
  have h3 := h2.2.2.2.2; clear h2
  have hdense := h3.1; have hgsy := h3.2.1; have hgcl := h3.2.2.1; have hgch := h3.2.2.2.1
  have h4 := h3.2.2.2.2; clear h3
  have hmasks := h4.1; have hAig := h4.2.1; have hBind := h4.2.2.1; have hTot := h4.2.2.2.1
  have h5 := h4.2.2.2.2; clear h4
  have hRsOk := h5.1; have hRsSorted := h5.2.1; have hAllRep := h5.2.2.1
  have hm := h5.2.2.2.1; have hQ := h5.2.2.2.2; clear h5
  have hRep0 := hAllRep (fun _ => false); have hrn_len := hRep0.2.2.1
  have hrsn := hRep0.2.2.2.1; have hrspt := hRep0.2.2.2.2.1
  have hnout1 := hBind.out_bounds.1
  let hcm : GateCommon Γ s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool :=
    ⟨hNW, hMask6, hTtsim, hDzero, hDlit, hDmul, hDaxpy, hDcanon, hCadd, hInstall, hsI, hsM, hnn30,
     hrcap30, hrpcap32, hart64, hnw4, hsn, hsp, hmn, hmv, hdense, hgsy, hgcl, hgch, hmasks, hAig,
     hBind, hnout1, hrsn, hrspt, hTot, hRsOk, hRsSorted, hAllRep⟩
  let Frest := gateBodyMem s aig olit bindArr ruleOff ruleN partnerArr flippedArr
    inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R
  let failPre : GateFailPre cx s artBytes aig olit bindArr ruleOff ruleN partnerArr
      flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH
      rsPool R Q :=
    fun sC mC hsnC hsptC hpos hsC hmC =>
      hQ false sC ruleOff ruleN partnerArr stkN stkP memoN memoV dense gsy gcl gch
        rsM rsL rsH rsPool mC hsnC hsptC hpos hsC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (fun h => by cases h) (by
          dsimp only [gateBodyMem] at hmC
          rw [gate_mem_same_rw hsC]; exact sep_cast hmC (by ac_rfl))
  let failScratch : GateFailScratch cx s artBytes aig olit bindArr ruleOff ruleN partnerArr
      flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH
      rsPool R Q :=
    fun sC sN sP mN mV mC hsnC hsptC hpos hsC hsN hsP hmN hmV hmC =>
      hQ false sC ruleOff ruleN partnerArr sN sP mN mV dense gsy gcl gch rsM rsL rsH rsPool mC
        hsnC hsptC hpos hsC rfl rfl rfl hsN hsP hmN hmV rfl rfl rfl rfl rfl rfl rfl rfl
        (fun h => by cases h) (by
          dsimp only [gateBodyMem] at hmC
          rw [gate_mem_same_rw hsC]; exact sep_cast hmC (by ac_rfl))
  unfold Func.wp ar_do_gate_body
  have hm_s : Unit → _ := fun _ => hm; clear hm
  sym => fsteps_nogrp; ftactic =>
    have hm := hm_s (); clear hm_s
    refine gate_nw_step (F := Frest) (cx := cx) hNW rfl hart64 hnw4
      (by dsimp only [Frest, gateBodyMem]; exact sep_cast hm (by ac_rfl)) ?_ ?_
    · intro _ m1 hm1
      apply gate_wp_jnz_false rfl
      exact failPre s m1 hrsn hrspt id rfl hm1
    · intro kraw s1 m1 _ hs1_pos _ hs1_eq hm1
      have hs1_g : GateSame s s1 := by rw [hs1_eq]; rfl
      have hsn1 : s1.rs_n.toNat ≤ s.rs_cap.toNat := by rw [hs1_eq]; exact hrsn
      have hspt1 : s1.rs_ptop.toNat ≤ s.rs_pcap.toNat := by rw [hs1_eq]; exact hrspt
      have hFail1 : Q (false, ()) m1 := failPre s1 m1 hsn1 hspt1 (fun _ => hs1_pos) hs1_g hm1
      sym =>
        fsteps_nogrp
        · ftactic => exact hFail1
        · ftactic => exact hFail1
        · ftactic => exact hFail1
        · ftactic =>
            let kind := kraw &&& 255#32
            refine wp_join_group (ts := [i32]) (fun pn mn => mn = m1 ∧
              (pn.1 = 1#32 ∨ pn.1 = 2#32) ∧ (kind = 6#32 → pn.1 = 2#32)) ?_ ?_
            · intro _ pn mn hjn
              rcases pn with ⟨nout, ⟨⟩⟩
              have hnout : nout = 1#32 ∨ nout = 2#32 := hjn.2.1
              have hkind6 : kind = 6#32 → nout = 2#32 := hjn.2.2
              rw [hjn.1] at *
              clear hjn
              refine wp_join_group (ts := [i32]) (fun pni mni =>
                mni = m1 ∧ (pni.1 = 2#32 ∨ pni.1 = 3#32)) ?_ ?_
              · intro _ pni mni hjni
                rcases pni with ⟨nin, ⟨⟩⟩
                have hnin : nin = 2#32 ∨ nin = 3#32 := hjni.2
                rw [hjni.1] at *
                clear hjni
                apply_kernel_wp_change (gateOutExpr cx kraw nout nin)
                exact ar_do_gate_out_wp hcm hrn_len hnout hs1_pos (by rw [hs1_eq]) hm1 failPre
                  (fun sO mO houts hneU hposO hsO_eq hmO =>
                    ar_do_gate_in_wp hcm hnin hposO hsO_eq hmO failPre
                      (fun sI mI hins hvs hposI hsI_eq hmI =>
                        ar_do_gate_nl_wp hcm (fun hk => hkind6 hk) hnout hnin houts hneU hins
                          hvs hposI hsI_eq hmI failPre failScratch
                          (fun ok sC rO rN pa sN sP mN mV dn gy gl gh rM rL rH rP mC h1 h2 h3
                            h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 hmC =>
                            hQ ok sC rO rN pa sN sP mN mV dn gy gl gh rM rL rH rP mC h1 h2 h3
                              h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
                              (by dsimp only [gateBodyMem] at hmC
                                  exact sep_cast hmC (by ac_rfl)))))
              · intro _Jni _hJni
                clear Frest failPre failScratch hcm hQ hm1 hs1_eq hFail1
                sym =>
                  fsteps_nogrp
                  all_goals ftactic => first
                    | exact ⟨rfl, Or.inl rfl⟩
                    | exact ⟨rfl, Or.inr rfl⟩
            · intro _Jn _hJn
              clear Frest failPre failScratch hcm hQ hm1 hs1_eq hFail1
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, Or.inr rfl, fun _ => rfl⟩
                · ftactic =>
                    refine ⟨rfl, Or.inl rfl, fun h => ?_⟩
                    dsimp only [kind] at h; exfalso
                    have hnot : ¬ 6 ≤ (kraw &&& 255#32).toNat := by wnf_omega
                    rw [h] at hnot; exact hnot (by decide)

end LeanQbe.T.Examples.Arisca.Proofs.Driver
