/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_do_gate
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateBase
import LeanQbe.T.Examples.Arisca.Proofs.Driver.GatePhases
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_do_gate` (`Arisca.Proofs.Driver.ar_do_gate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca (Aig)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver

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
     R, hsI, hsM, hgM, hnn30, hrcap30, hrpcap32, hart64, hnw4, hsn, hsp, hmn, hmv, hdense,
     hgsy, hgcl, hgch, hmasks, hAig, hBind, hTot, hRsOk, hRsSorted, hAllRep, hm, hQ⟩
  have hRep0 := hAllRep (fun _ => false); have hrn_len := hRep0.2.2.1
  have hrsn := hRep0.2.2.2.1; have hrspt := hRep0.2.2.2.2.1
  have hbind_len := hBind.bind_len; have hnout1 := hBind.out_bounds.1
  let hcm : GateCommon Γ s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool :=
    ⟨hNW, hMask6, hTtsim, hDzero, hDlit, hDmul, hDaxpy, hDcanon, hCadd, hInstall, hsI, hsM, hnn30,
     hrcap30, hrpcap32, hart64, hnw4, hsn, hsp, hmn, hmv, hdense, hgsy, hgcl, hgch, hmasks, hAig,
     hBind, hnout1, hrsn, hrspt, hTot, hRsOk, hRsSorted, hAllRep⟩
  let Frest := gateBodyMem s aig olit bindArr ruleOff ruleN partnerArr flippedArr
    inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R
  let Fnb := gateFnbMem s artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
    inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R
  let failPre : GateFailPre cx s artBytes aig olit bindArr ruleOff ruleN partnerArr
      flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH
      rsPool R Q :=
    fun sC mC hsnC hsptC hpos hsC hmC =>
      hQ false sC ruleOff ruleN partnerArr stkN stkP memoN memoV dense gsy gcl gch
        rsM rsL rsH rsPool mC hsnC hsptC hpos hsC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (fun h => by cases h) (by
          dsimp only [gateBodyMem] at hmC ⊢
          rw [gate_mem_same_rw hsC]; exact sep_cast hmC (by ac_rfl))
  let failScratch : GateFailScratch cx s artBytes aig olit bindArr ruleOff ruleN partnerArr
      flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH
      rsPool R Q :=
    fun sC sN sP mN mV mC hsnC hsptC hpos hsC hsN hsP hmN hmV hmC =>
      hQ false sC ruleOff ruleN partnerArr sN sP mN mV dense gsy gcl gch rsM rsL rsH rsPool mC
        hsnC hsptC hpos hsC rfl rfl rfl hsN hsP hmN hmV rfl rfl rfl rfl rfl rfl rfl rfl
        (fun h => by cases h) (by
          dsimp only [gateBodyMem] at hmC ⊢
          rw [gate_mem_same_rw hsC]; exact sep_cast hmC (by ac_rfl))
  c0_hsteps_nogrp; refine gate_nw_step (F := Frest) (cx := cx) hNW rfl hart64 hnw4
    (by dsimp only [Frest, gateBodyMem]; framecalc) ?_ ?_
  · intro _ m1 hm1
    c0_hstep <;> first | contradiction | (c0_hsteps_nogrp; exact failPre s m1 hrsn hrspt id rfl hm1)
  · intro kraw s1 m1 _ hs1_pos _ hs1_eq hm1
    have hs1_g : GateSame s s1 := by rw [hs1_eq]; rfl
    have hsn1 : s1.rs_n.toNat ≤ s.rs_cap.toNat := by rw [hs1_eq]; exact hrsn
    have hspt1 : s1.rs_ptop.toNat ≤ s.rs_pcap.toNat := by rw [hs1_eq]; exact hrspt
    (c0_hstep <;> first | contradiction | c0_hsteps_nogrp) <;>
      try exact failPre s1 m1 hsn1 hspt1 (fun _ => hs1_pos) hs1_g hm1
    · let kind := kraw &&& 255#32
      refine wp_join_group (ts := [i32]) (fun ⟨nout, _⟩ mn => mn = m1 ∧
        (nout = 1#32 ∨ nout = 2#32) ∧ (kind = 6#32 → nout = 2#32)) ?_ ?_
      · rintro _ ⟨nout, _⟩ mn ⟨hm_n, hnout, hkind6⟩
        rw [hm_n] at *
        refine wp_join_group (ts := [i32]) (fun ⟨nin, _⟩ mni =>
          mni = m1 ∧ (nin = 2#32 ∨ nin = 3#32)) ?_ ?_
        · rintro _ ⟨nin, _⟩ mni ⟨hm_ni, hnin⟩
          rw [hm_ni] at *
          have ho2 : nout.toNat ≤ 2 := by rcases hnout with rfl | rfl <;> decide
          refine wp_loop_group (ts := [.bool, i32]) (fun kj ⟨okO, j, _⟩ mO =>
            okO = true ∧ j.toNat ≤ nout.toNat ∧ kj = nout.toNat - j.toNat ∧ ∃ sO,
              (s.pos.toNat ≤ s.nw.toNat → sO.pos.toNat ≤ s.nw.toNat) ∧
              sO = { s with pos := sO.pos, g_outs := sO.g_outs } ∧
              (∀ q < j.toNat, (sO.g_outs.getD q 0#32).toNat < s.n_nets.toNat) ∧
              (arCtxMem cx sO ⋆ bytes s.art artBytes ⋆ Frest) mO)
            (fun J1 kj ⟨okO, j, _⟩ mO hrec1
                ⟨hokO, hj_le, hk_1, sO, hposO, hsO_eq, hOutsO, hmO⟩ => by
              dsimp only at hrec1 hj_le hposO hOutsO hmO ⊢
              c0_hsteps_nogrp
              · have hj_lt : j.toNat < nout.toNat := by simpa [BitVec.ult] using hc
                have hmO' : (arCtxMem cx sO ⋆ bytes sO.art artBytes ⋆ Frest) mO := by
                  rw [show sO.art = s.art by rw [hsO_eq]]; exact hmO
                refine gate_nw_step (F := Frest) (cx := cx) hNW rfl
                  (by rw [show sO.art = s.art by rw [hsO_eq]]; exact hart64)
                  (by rw [show sO.nw = s.nw by rw [hsO_eq]]; exact hnw4) hmO' ?_ ?_
                · intro _ mO1 hmO1
                  c0_hstep <;> first
                    | contradiction
                    | (c0_hsteps_nogrp; rw [show sO.art = s.art by rw [hsO_eq]] at hmO1
                       exact failPre sO mO1 (by rw [hsO_eq]; exact hrsn)
                         (by rw [hsO_eq]; exact hrspt) hposO (by rw [hsO_eq]; rfl) hmO1)
                · intro outj sO1 mO1 _ hposO1 _ hsO1_eq hmO1
                  have hposO1' : s.pos.toNat ≤ s.nw.toNat → sO1.pos.toNat ≤ s.nw.toNat :=
                    fun _ => by rw [show sO.nw = s.nw by rw [hsO_eq]] at hposO1; exact hposO1
                  have hgo_len : j.toNat < sO1.g_outs.length := by
                    have hgo := (gate_ctx_ok (cx := cx) (s := sO1)
                      (R := bytes sO.art artBytes ⋆ Frest) (sep_cast hmO1 (by ac_rfl))).g_outs
                    omega
                  have hgo_sw : (BitVec.setWidth 64 j).toNat < sO1.g_outs.length := by
                    rw [bv64_sw_toNat]; exact hgo_len
                  rw [show sO.art = s.art by rw [hsO_eq]] at hmO1
                  have hmO1u : (arCtxMem cx sO1 ⋆ array (t := i32) sO1.bind bindArr ⋆
                      array (t := i32) sO1.rule_n ruleN ⋆ Fnb) mO1 := by
                    dsimp only [Frest, Fnb] at hmO1 ⊢; rw [gate_fnb_pack] at hmO1
                    rw [show sO1.bind = s.bind by rw [hsO1_eq, hsO_eq],
                      show sO1.rule_n = s.rule_n by rw [hsO1_eq, hsO_eq]]
                    exact hmO1
                  let sO2 := { sO1 with g_outs := sO1.g_outs.set (BitVec.toNat j) outj }
                  have hsnO2 : sO2.rs_n.toNat ≤ s.rs_cap.toNat := by
                    dsimp [sO2]; rw [hsO1_eq, hsO_eq]; exact hrsn
                  have hsptO2 : sO2.rs_ptop.toNat ≤ s.rs_pcap.toNat := by
                    dsimp [sO2]; rw [hsO1_eq, hsO_eq]; exact hrspt
                  have hsO2_g : GateSame s sO2 := by dsimp only [sO2]; rw [hsO1_eq, hsO_eq]; rfl
                  let hPackO : ∀ (sX : ArCtxState) mF P, (arCtxMem cx sX ⋆ P) mF →
                      P = (array (t := i32) sO1.bind bindArr ⋆
                        array (t := i32) sO1.rule_n ruleN ⋆ Fnb) →
                      (arCtxMem cx sX ⋆ bytes s.art artBytes ⋆ Frest) mF := by
                    intro sX mF P hmF hP
                    have hmF' : (arCtxMem cx sX ⋆ array (t := i32) s.bind bindArr ⋆
                        array (t := i32) s.rule_n ruleN ⋆ Fnb) mF := by
                      subst hP; rw [show sO1.bind = s.bind by rw [hsO1_eq, hsO_eq],
                        show sO1.rule_n = s.rule_n by rw [hsO1_eq, hsO_eq]] at hmF
                      exact sep_cast hmF (by ac_rfl)
                    dsimp only [Frest, Fnb]; rw [← gate_fnb_pack] at hmF'; exact hmF'
                  let failO2 := fun {P} mF (hmF : (arCtxMem cx sO2 ⋆ P) mF)
                      (hP : P = (array (t := i32) sO1.bind bindArr ⋆
                        array (t := i32) sO1.rule_n ruleN ⋆ Fnb)) =>
                    failPre sO2 mF hsnO2 hsptO2 hposO1' hsO2_g (hPackO sO2 mF P hmF hP)
                  (c0_hstep <;> first | contradiction | c0_hsteps_nogrp)
                  · exact failO2 _ ‹_› (by try simp only [Std.ExtHashMap.sep_emp]; ac_rfl)
                  · have houtj_lt : outj.toNat < s.n_nets.toNat := by
                      have h1 : ¬ sO1.n_nets.toNat ≤ outj.toNat := hc
                      rw [show sO1.n_nets = s.n_nets by rw [hsO1_eq, hsO_eq]] at h1; omega
                    have hj_b : (BitVec.setWidth 64 outj).toNat < bindArr.length := by
                      rw [bv64_sw_toNat]; omega
                    have hj_rn : (BitVec.setWidth 64 outj).toNat < ruleN.length := by
                      rw [bv64_sw_toNat]; omega
                    c0_hsteps_nogrp <;> first
                      | exact failO2 _ ‹_› (by try simp only [Std.ExtHashMap.sep_emp]; ac_rfl)
                      | refine wp_join_group (ts := []) (fun _ mF => (arCtxMem cx sO2 ⋆
                          (array (t := i32) sO1.bind bindArr ⋆
                            array (t := i32) sO1.rule_n ruleN ⋆ Fnb)) mF) ?_ ?_
                    · rintro _ ⟨⟩ mF hmF; c0_hsteps_nogrp
                      refine hrec1 (nout.toNat - (j + 1).toNat) (true, j + 1, ()) _
                        (by rw [bv32_add1_toNat (by omega), hk_1]; omega)
                        ⟨rfl, by rw [bv32_add1_toNat (by omega)]; omega, rfl, sO2, hposO1',
                         by dsimp only [sO2]; rw [hsO1_eq, hsO_eq], fun q hq => ?_,
                         hPackO sO2 _ _ hmF rfl⟩
                      dsimp only [sO2]; rw [bv32_add1_toNat (by omega)] at hq
                      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hq) with rfl | hqlt
                      · rw [d_getD_set_eq _ 0#32 _ hgo_len]; exact houtj_lt
                      · rw [getD_set_ne _ 0#32 _ (by omega), hsO1_eq]; exact hOutsO q hqlt
                    · intro Jm hJm; c0_hsteps_nogrp <;> first
                        | exact hJm () _ (sep_cast ‹(arCtxMem cx sO2 ⋆ _) _› (by ac_rfl))
                        | exact failO2 _ ‹_› (by try simp only [Std.ExtHashMap.sep_emp]; ac_rfl)
              · refine wp_join_group (fun _ mU =>
                  mU = mO ∧ (nout.toNat = 2 → sO.g_outs.getD 0 0#32 ≠ sO.g_outs.getD 1 0#32))
                  ?_ (fun Ju hJu => by
                    have hsO_ok := gate_ctx_ok (cx := cx) (s := sO)
                      (R := bytes s.art artBytes ⋆ Frest) (sep_cast hmO (by ac_rfl))
                    have := hsO_ok.g_outs; c0_hsteps_nogrp
                    · exact failPre sO mO (by rw [hsO_eq]; exact hrsn)
                        (by rw [hsO_eq]; exact hrspt) hposO (by rw [hsO_eq]; rfl) hmO
                    · refine hJu () mO ⟨rfl, fun hnout2 => ?_⟩
                      have hne01 : sO.g_outs[0] ≠ sO.g_outs[1] := ‹_›
                      rwa [d_getD_eq_getElem _ _ (by omega), d_getD_eq_getElem _ _ (by omega)]
                    · exact hJu () mO ⟨rfl, fun hn2 =>
                        absurd (BitVec.eq_of_toNat_eq (by simpa using hn2)) hc⟩)
                rintro _ ⟨⟩ mU ⟨hm_u, hneU⟩; rw [hm_u] at *
                have hj_nlt : ¬ j.toNat < nout.toNat := by simpa [BitVec.ult] using hc
                have houts : ∀ q < nout.toNat, (sO.g_outs.getD q 0#32).toNat < s.n_nets.toNat := by
                  rw [show nout.toNat = j.toNat by omega]; exact hOutsO
                subst hokO; change wp Γ Q X (gateInExpr cx kraw nout nin) mO
                exact ar_do_gate_in_wp hcm hnin hposO hsO_eq hmO failPre
                  (fun sI mI hins hvs hposI hsI_eq hmI =>
                    ar_do_gate_nl_wp hcm (fun hk => hkind6 hk) hnout hnin houts hneU hins hvs
                      hposI hsI_eq hmI failPre failScratch
                      (fun ok sC rO rN pa sN sP mN mV dn gy gl gh rM rL rH rP mC h1 h2 h3 h4 h5 h6
                        h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 hmC =>
                        hQ ok sC rO rN pa sN sP mN mV dn gy gl gh rM rL rH rP mC h1 h2 h3 h4 h5 h6
                          h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
                          (sep_cast hmC (by dsimp only [gateBodyMem]; ac_rfl))))) ?_
          · intro J1 hJ1; c0_hsteps
            exact hJ1 nout.toNat (true, 0#32, ()) m1 ⟨rfl, Nat.zero_le _, Nat.sub_zero _, s1,
              fun _ => hs1_pos, by rw [hs1_eq], fun _ h => absurd h (Nat.not_lt_zero _), hm1⟩
        · intro Jni hJni; c0_hsteps_nogrp <;> first
            | exact hJni (2#32, ()) m1 ⟨rfl, Or.inl rfl⟩
            | exact hJni (3#32, ()) m1 ⟨rfl, Or.inr rfl⟩
      · intro Jn hJn; c0_hsteps_nogrp
        · exact hJn (2#32, ()) m1 ⟨rfl, Or.inr rfl, fun _ => rfl⟩
        · exact hJn (1#32, ()) m1 ⟨rfl, Or.inl rfl, fun h => by
            dsimp only [kind] at h; exfalso; apply hc
            change BitVec.toNat 6 ≤ (kraw &&& 255#32).toNat; rw [h]; decide⟩

end LeanQbe.T.Examples.Arisca.Proofs.Driver
