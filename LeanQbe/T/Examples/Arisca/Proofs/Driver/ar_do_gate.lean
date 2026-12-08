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
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca (Aig)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver

local macro "c0_omega" : tactic =>
  `(tactic| c0_grind [FC.C0Stepper.normIdx_toNat_OfNat])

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
  · exact gate_wp_jnz_true (by simp [Arg.val, evalBits_ult_eq_decide, h]) (ht h)
  · exact gate_wp_jnz_false (by simp [Arg.val, evalBits_ult_eq_decide, h]) (hf h)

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

private def gateOutExpr (cx : Val i64) (kraw nout nin : Val i32) :
    Expr Val Cont [.bool] :=
  runFastT [.jnzF, .jnzF, .jnzF, .grp32 nout, .grp32 nin] (gateAfterKind cx kraw)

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
  refine wp_loop_group (ts := [.bool, i32]) (fun kj ⟨okO, j, _⟩ mO =>
    okO = true ∧ j.toNat ≤ nout.toNat ∧ kj = nout.toNat - j.toNat ∧ ∃ sO,
      (s.pos.toNat ≤ s.nw.toNat → sO.pos.toNat ≤ s.nw.toNat) ∧
      sO = { s with pos := sO.pos, g_outs := sO.g_outs } ∧
      (∀ q < j.toNat, (sO.g_outs.getD q 0#32).toNat < s.n_nets.toNat) ∧
      (arCtxMem cx sO ⋆ bytes s.art artBytes ⋆ Frest) mO)
    (fun J1 kj ⟨okO, j, _⟩ mO hrec1 ⟨hokO, hj_le, hk_1, sO, hposO, hsO_eq, hOutsO, hmO⟩ => by
      dsimp (config := { failIfUnchanged := false }) only at hrec1 hj_le hposO hOutsO hmO ⊢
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
        · intro outj sO1 mO1 _ hposO1 _ hsO1_eq hmO1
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
          have hblk0_bind : sO1.blk0[11]'(by omega) = sO1.bind := rfl
          have hblk0_rn : sO1.blk0[15]'(by omega) = sO1.rule_n := rfl
          have hu32_I : sO1.u32Blk[2]'(by omega) = sO1.I := rfl
          have hu32_nn : sO1.u32Blk[7]'(by omega) = sO1.n_nets := rfl
          have hgo_len : j.toNat < sO1.g_outs.length := by have := hsO1_ok.g_outs; omega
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
          dsimp only [Fnb] at hmO1u hPackO hFailO2
          generalize hFnbO : gateFnbMem s artBytes aig olit bindArr ruleOff ruleN
            partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy
            gcl gch rsM rsL rsH rsPool R = FnbO at hmO1u hPackO hFailO2
          have ⟨_, hmO1_g⟩ := arCtxMem_iff_gate.mp hmO1u
          dsimp only [arCtxGateMem] at hmO1_g
          have hsO2_ok : ArCtxLengthsOk
              { sO1 with g_outs := sO1.g_outs.set j.toNat outj } := by
            simp only [arCtxLengthsOk_iff, List.length_set] at hsO1_ok ⊢
            exact hsO1_ok
          have h_hideO : Unit → (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) :=
            fun _ => ⟨hsO_eq, hsO1_eq, hPackO, hFailO2, hrec1, hIn⟩
          clear hm1 hmO hmO' hmO1 hmO1u hFnbO Fnb failPre
            hsO_eq hsO1_eq hPackO hFailO2 hrec1 hIn
          sym =>
            fsteps_nogrp
            · ftactic =>
                have ⟨_, _, _, hFailO2, _, _⟩ := h_hideO (); clear h_hideO
                apply hFailO2
                exact arCtxMem_iff_gate_upd sO1 hsO2_ok
                  (by clear hokO
                      subst_vars
                      dsimp only [arCtxGateMem, vals, Arg.val, lift2] at *
                      repeat rw [bv64_sw_toNat] at *
                      framecalc)
            · ftactic =>
                have ⟨_, _, _, hFailO2, _, _⟩ := h_hideO (); clear h_hideO
                apply hFailO2
                exact arCtxMem_iff_gate_upd sO1 hsO2_ok
                  (by clear hokO
                      subst_vars
                      dsimp only [arCtxGateMem, vals, Arg.val, lift2] at *
                      repeat rw [bv64_sw_toNat] at *
                      framecalc)
            · ftactic =>
                have ⟨_, _, _, hFailO2, _, _⟩ := h_hideO (); clear h_hideO
                apply hFailO2
                exact arCtxMem_iff_gate_upd sO1 hsO2_ok
                  (by clear hokO
                      subst_vars
                      dsimp only [arCtxGateMem, vals, Arg.val, lift2] at *
                      repeat rw [bv64_sw_toNat] at *
                      framecalc)
            · ftactic =>
                have houtj_lt : outj.toNat < s.n_nets.toNat := by
                  have h1 : ¬ (sO1.u32Blk[7]'(by omega)).toNat ≤ outj.toNat := by c0_omega
                  rw [hu32_nn, hsO1_nn] at h1; omega
                refine wp_join_group (ts := []) (fun _ mF =>
                  (arCtxMem cx { sO1 with g_outs := sO1.g_outs.set j.toNat outj } ⋆
                    (array (t := i32) sO1.bind bindArr ⋆
                      array (t := i32) sO1.rule_n ruleN ⋆ FnbO)) mF) ?_ ?_
                · rintro _ ⟨⟩ mF hmF'
                  clear hmO1_g
                  have ⟨hsO_eq, hsO1_eq, hPackO, _, hrec1, _⟩ := h_hideO ()
                  clear h_hideO
                  apply FC.Head.head_wp_add rfl rfl
                  apply FC.Head.head_wp_jump rfl rfl
                  have hjp1 : (j + 1).toNat = j.toNat + 1 :=
                    bv32_add1_toNat (by omega : j.toNat + 1 < 2 ^ 32)
                  refine hrec1 (nout.toNat - (j + 1).toNat)
                    (true, j + 1, ()) mF (by omega)
                    ⟨rfl, by dsimp only; omega, rfl,
                     { sO1 with g_outs := sO1.g_outs.set j.toNat outj },
                     hposO1', by rw [hsO1_eq, hsO_eq],
                     fun q hq => ?_, hPackO mF hmF'⟩
                  rw [hjp1] at hq
                  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hq) with rfl | hqlt
                  · rw [d_getD_set_eq _ 0#32 _ hgo_len]; exact houtj_lt
                  · rw [getD_set_ne _ 0#32 _ (by omega), hsO1_eq]; exact hOutsO q hqlt
                · intro _Jm _hJm
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have ⟨_, _, _, hFailO2, _, _⟩ := h_hideO (); clear h_hideO
                        apply hFailO2
                        exact arCtxMem_iff_gate_upd sO1 hsO2_ok
                          (by clear hokO
                              subst_vars
                              dsimp only [arCtxGateMem, vals, Arg.val, lift2] at *
                              repeat rw [bv64_sw_toNat] at *
                              framecalc)
                    · ftactic =>
                        clear h_hideO
                        exact arCtxMem_iff_gate_upd sO1 hsO2_ok
                          (by clear hokO
                              subst_vars
                              dsimp only [arCtxGateMem, vals, Arg.val, lift2] at *
                              repeat rw [bv64_sw_toNat] at *
                              framecalc)
                    · ftactic =>
                        clear h_hideO
                        exact arCtxMem_iff_gate_upd sO1 hsO2_ok
                          (by clear hokO
                              subst_vars
                              dsimp only [arCtxGateMem, vals, Arg.val, lift2] at *
                              repeat rw [bv64_sw_toNat] at *
                              framecalc)
      · intro hj_nlt
        refine wp_join_group (fun _ mU =>
          mU = mO ∧ (nout.toNat = 2 → sO.g_outs.getD 0 0#32 ≠ sO.g_outs.getD 1 0#32))
          ?_ (fun _Ju _hJu => by
            have hmO_a : (arCtxMem cx sO ⋆ (bytes s.art artBytes ⋆ Frest)) mO :=
              sep_cast hmO (by ac_rfl)
            generalize hFrestO : Frest = FrestO at hmO_a
            have ⟨hsO_ok, hmO_g⟩ := arCtxMem_iff_gate.mp hmO_a
            dsimp only [arCtxGateMem] at hmO_g
            have hgo2 : sO.g_outs.length = 2 := hsO_ok.g_outs
            have h_failJu :
                (arCtxMem cx sO ⋆ (bytes s.art artBytes ⋆ FrestO)) mO →
                Q (false, ⟨⟩) mO := fun hmO_r => by
              rw [← hFrestO] at hmO_r
              exact failPre sO mO (by rw [hsO_eq]; exact hrsn)
                (by rw [hsO_eq]; exact hrspt) hposO (by rw [hsO_eq]; rfl)
                (by dsimp (config := { failIfUnchanged := false }) only [Frest] at hmO_r ⊢
                    exact sep_cast hmO_r (by ac_rfl))
            clear hm1 hmO hmO_a hFrestO Fnb failPre hcm hIn hrec1 hsO_eq hs1_eq
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact arCtxMem_iff_gate.mpr ⟨hsO_ok, hmO_g⟩
              · ftactic =>
                  refine ⟨rfl, fun _ => ?_⟩
                  have hne01 :
                      sO.g_outs[0]'(by rw [hgo2]; decide) ≠
                        sO.g_outs[1]'(by rw [hgo2]; decide) := ‹_›
                  rwa [d_getD_eq_getElem _ _ (by rw [hgo2]; decide),
                    d_getD_eq_getElem _ _ (by rw [hgo2]; decide)]
              · ftactic =>
                  refine ⟨rfl, fun hn2 => ?_⟩
                  exfalso
                  exact ‹¬ nout = 2› (BitVec.eq_of_toNat_eq hn2))
        rintro _ ⟨⟩ mU ⟨hm_u, hneU⟩; rw [hm_u] at *
        have houts : ∀ q < nout.toNat,
            (sO.g_outs.getD q 0#32).toNat < s.n_nets.toNat := by
          rw [Nat.le_antisymm (Nat.not_lt.mp hj_nlt) hj_le]; exact hOutsO
        subst hokO
        apply_kernel_wp_change (gateInExpr cx kraw nout nin)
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
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, g, artBytes, aig, olit, bindArr, ruleOff, ruleN, partnerArr, flippedArr,
     inNetArr, outRefArr, stkN, stkP, memoN, memoV, dense, gsy, gcl, gch, rsM, rsL, rsH, rsPool,
     R, hsI, hsM, _hgM, hnn30, hrcap30, hrpcap32, hart64, hnw4, hsn, hsp, hmn, hmv, hdense,
     hgsy, hgcl, hgch, hmasks, hAig, hBind, hTot, hRsOk, hRsSorted, hAllRep, hm, hQ⟩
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
      sym => fsteps; ftactic => exact failPre s m1 hrsn hrspt id rfl hm1
    · intro kraw s1 m1 _ hs1_pos _ hs1_eq hm1
      have hs1_g : GateSame s s1 := by rw [hs1_eq]; rfl
      have hsn1 : s1.rs_n.toNat ≤ s.rs_cap.toNat := by rw [hs1_eq]; exact hrsn
      have hspt1 : s1.rs_ptop.toNat ≤ s.rs_pcap.toNat := by rw [hs1_eq]; exact hrspt
      sym =>
        fsteps_nogrp
        · ftactic => exact failPre s1 m1 hsn1 hspt1 (fun _ => hs1_pos) hs1_g hm1
        · ftactic => exact failPre s1 m1 hsn1 hspt1 (fun _ => hs1_pos) hs1_g hm1
        · ftactic => exact failPre s1 m1 hsn1 hspt1 (fun _ => hs1_pos) hs1_g hm1
        · ftactic =>
            let kind := kraw &&& 255#32
            refine wp_join_group (ts := [i32]) (fun ⟨nout, _⟩ mn => mn = m1 ∧
              (nout = 1#32 ∨ nout = 2#32) ∧ (kind = 6#32 → nout = 2#32)) ?_ ?_
            · rintro _ ⟨nout, _⟩ mn ⟨hm_n, hnout, hkind6⟩
              rw [hm_n] at *
              refine wp_join_group (ts := [i32]) (fun ⟨nin, _⟩ mni =>
                mni = m1 ∧ (nin = 2#32 ∨ nin = 3#32)) ?_ ?_
              · rintro _ ⟨nin, _⟩ mni ⟨hm_ni, hnin⟩
                rw [hm_ni] at *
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
                clear Frest failPre failScratch hcm hQ hm1 hs1_eq
                sym =>
                  fsteps_nogrp
                  all_goals ftactic => first
                    | exact ⟨rfl, Or.inl rfl⟩
                    | exact ⟨rfl, Or.inr rfl⟩
            · intro _Jn _hJn
              clear Frest failPre failScratch hcm hQ hm1 hs1_eq
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, Or.inr rfl, fun _ => rfl⟩
                · ftactic =>
                    refine ⟨rfl, Or.inl rfl, fun h => ?_⟩
                    dsimp only [kind] at h; exfalso
                    have hnot : ¬ 6 ≤ (kraw &&& 255#32).toNat := by c0_omega
                    rw [h] at hnot; exact hnot (by decide)

end LeanQbe.T.Examples.Arisca.Proofs.Driver
