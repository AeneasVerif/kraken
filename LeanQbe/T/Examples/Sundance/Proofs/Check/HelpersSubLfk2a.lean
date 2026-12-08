/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLfk1
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLfk2aAux
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int

/-!
# FrameCalc WP Proofs: LFK Atom Matcher & Hypothesis Justifier (`HelpersSubLfk2a`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings):
- `sc_match_lfk_atom`
- `sc_justify_lfk_hyp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubCcLfk
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Helpers for `sc_match_lfk_atom` & `sc_justify_lfk_hyp` -/

theorem region_carve_acc_and_stk {p : BitVec 64} {nVars : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnvLe : nVars ≤ 4097)
    (hm : (region p (8 * nVars + 1024) ⋆ R) m) :
    ∃ accWs : List (BitVec 64), accWs.length = nVars ∧
      (array (t := i64) p accWs ⋆
        region (p + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m := by
  obtain ⟨accWs, hlen, hm1⟩ := region_carve_array64_frame (cnt := nVars)
    (by omega) (by omega) hm
  have hlen' : 8 * nVars + 1024 - 8 * nVars = 1024 := by omega
  rw [hlen'] at hm1
  exact ⟨accWs, hlen, by framecalc using hm1⟩

theorem acc_and_stk_to_region {p : BitVec 64} {nVars : Nat} {accWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnvLe : nVars ≤ 4097) (haccLen : accWs.length = nVars)
    (hm : (array (t := i64) p accWs ⋆
      region (p + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m) :
    (region p (8 * nVars + 1024) ⋆ R) m := by
  have hmA : (array64 p accWs ⋆ (region (p + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R)) m := by
    rw [array64_eq_array]; framecalc using hm
  have hreg : (region p (8 * nVars) ⋆
      (region (p + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R)) m :=
    sep_mono (P := array64 p accWs) (P' := region p (8 * nVars))
      (fun _ h => array64_to_region_len haccLen (by omega) h) hmA
  have h2 : ((region p (8 * nVars) ⋆
      region (p + BitVec.ofNat 64 (8 * nVars)) 1024) ⋆ R) m := by
    framecalc using hreg
  rwa [region_merge_of_sum rfl rfl (by omega : 8 * nVars + 1024 ≤ 2 ^ 64)] at h2


private theorem wp_match_lfk_atom_tail {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAcc : Γ.Has "sc_lin_accum_expr" scLinAccumExprSpec)
    {prob : SundanceProb} {probBytes vmapBytes hypBytes : List UInt8}
    {probPtr vmapPtr hypPtr scratchPtr atomTid relBv aBv bBv tightBv nvBv asBv : BitVec 64}
    {neg arithSort nVars : Nat} {isIntAtom : Bool} {R : Mem 64 → Prop}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnvPos : 0 < nVars) (hnvLe : nVars ≤ 4097) (hasLe : arithSort ≤ 1)
    (hnvEq : nvBv.toNat = nVars) (hasEq : asBv.toNat = arithSort)
    (has0_int : arithSort = 0 → isIntAtom = true)
    (hvmLen : vmapBytes.length = 4 * (1 + nVars))
    (htight01 : tightBv = 0#64 ∨ (tightBv = 1#64 ∧ isIntAtom = true))
    (hvmapOk : LfkVmapOk prob vmapBytes nVars arithSort)
    (hRelOk : MatchAtomRelOk prob atomTid neg isIntAtom (relBv, aBv, bBv, ()))
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      region scratchPtr (8 * nVars + 1024) ⋆ R) m)
    (hret0_arr : ∀ (accWs' : List (BitVec 64)) (m' : Mem 64), accWs'.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m' → Q (0#64, ()) m')
    {afterB : Expr Val Cont [i64]}
    (hAfterB : ∀ (acc3 : List (BitVec 64)) (ml3 : Mem 64),
      acc3.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr acc3 ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml3 →
      LfkAccBounds acc3 nVars →
      MatchAccEq prob vmapBytes acc3 nVars arithSort tightBv.toNat aBv bBv →
      wp Γ Q X afterB ml3) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun ⟨Jv0, ⟨⟩⟩ => .cons (fun ⟨v0, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var v0, Arg.var nvBv, ()))
            fun ⟨cv0, ⟨⟩⟩ =>
              .jnz (Arg.var cv0)
                (.let_ (Op.mk (.mul i64) (Arg.var v0, Arg.imm 8, ())) fun ⟨o0, ⟨⟩⟩ =>
                 .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o0, ())) fun ⟨p0, ⟨⟩⟩ =>
                 .store (t := i64) (Arg.imm 0) (Arg.var p0)
                   (.let_ (Op.mk (.add i64) (Arg.var v0, Arg.imm 1, ())) fun ⟨v0', ⟨⟩⟩ =>
                    .jump Jv0 (Arg.var v0', ())))
                (.group (sig := [[]])
                  (fun _ => .cons (fun _ =>
                    .let_ (Op.mk (.shl i64) (Arg.var asBv, Arg.imm 32, ())) fun ⟨ash, ⟨⟩⟩ =>
                    .let_ (Op.mk (.or i64) (Arg.var nvBv, Arg.var ash, ())) fun ⟨nvs, ⟨⟩⟩ =>
                    .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                      "sc_lin_accum_expr"
                      (Arg.var probPtr, Arg.var aBv, Arg.imm 1, Arg.var vmapPtr,
                       Arg.var nvs, Arg.var scratchPtr, ()) fun ⟨ra, ⟨⟩⟩ =>
                    .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ra, Arg.imm 0, ()))
                      fun ⟨cra, ⟨⟩⟩ =>
                    .jnz (Arg.var cra) (.ret (Arg.imm 0, ()))
                      (.let_ (Op.mk (.neg i64) (Arg.imm 1, ())) fun ⟨m1, ⟨⟩⟩ =>
                       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                         "sc_lin_accum_expr"
                         (Arg.var probPtr, Arg.var bBv, Arg.var m1, Arg.var vmapPtr,
                          Arg.var nvs, Arg.var scratchPtr, ()) fun ⟨rb, ⟨⟩⟩ =>
                       .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rb, Arg.imm 0, ()))
                         fun ⟨crb, ⟨⟩⟩ =>
                       .jnz (Arg.var crb) (.ret (Arg.imm 0, ())) afterB)) .nil)
                  fun ⟨Jt, ⟨⟩⟩ =>
                    .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                        (Arg.var tightBv, Arg.imm 1, ())) fun ⟨ct, ⟨⟩⟩ =>
                      .jnz (Arg.var ct)
                        (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun ⟨z64, ⟨⟩⟩ =>
                         .let_ (Op.mk (.mul i64) (Arg.var z64, Arg.imm 8, ())) fun ⟨oz, ⟨⟩⟩ =>
                         .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var oz, ()))
                           fun ⟨pz, ⟨⟩⟩ =>
                         .store (t := i64) (Arg.imm 1) (Arg.var pz) (.jump Jt ()))
                        (.jump Jt ()))) .nil)
        fun ⟨Jv0, ⟨⟩⟩ => .jump Jv0 (Arg.imm 0, ())) m := by
  have hcarve : ∃ accWs0 : List (BitVec 64), accWs0.length = nVars ∧
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr accWs0 ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m := by
    have hreg : (region scratchPtr (8 * nVars + 1024) ⋆
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆ R)) m := by
      framecalc using hm
    obtain ⟨accWs0, hlen, hm1⟩ := region_carve_acc_and_stk hnvLe hreg
    exact ⟨accWs0, hlen, by framecalc using hm1⟩
  obtain ⟨accWs0, hacc0Len, hm0⟩ := hcarve
  refine wp_loop_inv (ts := [i64])
    (MatchZeroInv probPtr vmapPtr hypPtr scratchPtr probBytes vmapBytes hypBytes nVars R)
    (fun (v, ()) _ => nVars - v.toNat) ?_ ?_
  · rintro Jv0 hJv0; simp only [wp]
    exact hJv0 (0#64, ()) m
      ⟨Nat.zero_le _, accWs0, hacc0Len, hm0, fun _ h => by change _ < 0 at h; omega⟩
  · rintro Jv0 ⟨v0, ⟨⟩⟩ mlZ ⟨hv0Le, accZ, haccZLen, hmZ, haccZZ⟩ ihZ
    try dsimp only [Blocks.get]
    refine wp_let_cmp_ult_split (fun hv0Lt => ?_) (fun hv0Ge => ?_)
    · dsimp only at hv0Lt
      sym =>
        fsteps_nogrp
        · tactic =>
            have hvn : (v0 + 1#64).toNat = v0.toNat + 1 := bv64_toNat_add_one (by omega)
            change nVars - (v0 + 1#64).toNat < nVars - v0.toNat; omega
        · tactic =>
            rename_i pk hpkEq hpkLen hm1
            have hvn : (v0 + 1#64).toNat = v0.toNat + 1 := bv64_toNat_add_one (by omega)
            have hvIdx : (v0 * 8#64).toNat / 8 = v0.toNat := by
              rw [bv64_mul8_toNat_fast (by omega)]; omega
            refine ⟨by change (v0 + 1#64).toNat ≤ nVars; omega, pk, by rw [hpkLen, haccZLen],
              by framecalc using hm1, fun i hi => ?_⟩
            have hi' : i < v0.toNat + 1 := by change i < (v0 + 1#64).toNat at hi; omega
            rw [hpkEq, hvIdx]
            by_cases hie : i = v0.toNat
            · subst hie
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_self (by omega : v0.toNat < accZ.length), Option.getD_some]
            · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hie),
                ← List.getD_eq_getElem?_getD]
              exact haccZZ i (by omega)
    · dsimp only at hv0Ge
      have hv0Eq : v0.toNat = nVars := by omega
      rw [hv0Eq] at haccZZ
      refine wp_join_grp (fun _ m1 =>
        ∃ acc1 : List (BitVec 64), acc1.length = nVars ∧
          (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
            array (t := i64) scratchPtr acc1 ⋆
            region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m1 ∧
          (∀ v < nVars, -0x10000000000000 < (acc1.getD v 0#64).toInt ∧
            (acc1.getD v 0#64).toInt < 0x10000000000000) ∧
          let vmap := vmapListFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let _ : RealField M.R := M.realField
            if arithSort = 0 then
              evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (acc1.map BitVec.toInt) nVars =
                if tightBv.toNat = 1 then 1 else 0
            else
              evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (acc1.map BitVec.toInt) nVars =
                if tightBv.toNat = 1 then 1 else 0)
        ?_ ?_
      · rintro ⟨⟩ ml1 ⟨acc1, hacc1Len, hm1, hacc1B, hacc1Ev⟩
        have hnvs := bv64_pack32_toNat (a := nvBv) (b := asBv) (by omega) (by omega)
        have hnvsLo : (nvBv ||| (asBv <<< (32 : BitVec 64))).toNat % 2 ^ 32 = nVars := by
          rw [← hnvEq]; exact hnvs.1
        have hnvsHi : (nvBv ||| (asBv <<< (32 : BitVec 64))).toNat / 2 ^ 32 = arithSort := by
          rw [← hasEq]; exact hnvs.2
        have mkArithK : ∀ {x : BitVec 64},
            (∃ nx, prob.nodes[x.toNat]? = some nx ∧
              ∃ srx, prob.sorts[nx.sortId.toNat]? = some srx ∧
                srx.kind = if isIntAtom then .int else .real) →
            ∃ nx, prob.nodes[x.toNat]? = some nx ∧
              ∃ srx, prob.sorts[nx.sortId.toNat]? = some srx ∧
                ArithSortKindOk arithSort srx.kind := by
          rintro x ⟨nx, hnx, srx, hsrx, hk⟩; refine ⟨nx, hnx, srx, hsrx, ?_⟩
          by_cases ha0 : arithSort = 0
          · have hi := has0_int ha0; simp [ArithSortKindOk, ha0, hi] at hk ⊢; exact hk
          · cases isIntAtom <;> simp [ArithSortKindOk, ha0] at hk ⊢ <;> simp [hk]
        have hka := mkArithK hRelOk.2.2.2.1; have hkb := mkArithK hRelOk.2.2.2.2.1
        sym =>
          fsteps_nogrp
          ftactic =>
            have hm1' : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                array (t := i64) scratchPtr acc1 ⋆
                region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆
                (bytes hypPtr hypBytes ⋆ R)) ml1 := by framecalc using hm1
            refine wp_lin_accum_at hAcc hm1' hprob hwf htyp hnvsLo hnvsHi hnvPos hnvLe hasLe
              hvmLen hacc1Len hRelOk.2.1 hka hvmapOk hacc1B
              fun ra acc2 ml2 hra01 hacc2Len hm2 hraOk => ?_
            have hm2' : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                bytes hypPtr hypBytes ⋆ array (t := i64) scratchPtr acc2 ⋆
                region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml2 := by
              framecalc using hm2
            refine wp_let_cmp_eq_imm_ret0 (hret0_arr acc2 ml2 hacc2Len hm2') fun hraNe => ?_
            have hra1 : ra = 1#64 := hra01.resolve_left hraNe
            obtain ⟨hacc2B, hacc2Ev⟩ := hraOk hra1
          fsteps_nogrp
          ftactic =>
            refine wp_lin_accum_at hAcc hm2 hprob hwf htyp hnvsLo hnvsHi hnvPos hnvLe hasLe
              hvmLen hacc2Len hRelOk.2.2.1 hkb hvmapOk hacc2B
              fun rb acc3 ml3 hrb01 hacc3Len hm3 hrbOk => ?_
            have hm3' : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                bytes hypPtr hypBytes ⋆ array (t := i64) scratchPtr acc3 ⋆
                region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml3 := by
              framecalc using hm3
            refine wp_let_cmp_eq_imm_ret0 (hret0_arr acc3 ml3 hacc3Len hm3') fun hrbNe => ?_
            have hrb1 : rb = 1#64 := hrb01.resolve_left hrbNe
            obtain ⟨hacc3B, hacc3Ev⟩ := hrbOk hrb1
            have hsum3 : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
                  let _ : RealField M.R := M.realField
                  let vmap := vmapListFromBytes vmapBytes nVars
                  if arithSort = 0 then
                    evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (acc3.map BitVec.toInt) nVars =
                      (if tightBv.toNat = 1 then (1 : Int) else 0) +
                        evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
                  else
                    evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (acc3.map BitVec.toInt) nVars =
                      (if tightBv.toNat = 1 then (1 : M.R) else 0) +
                        evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat := by
              intro M ρ
              have h1 := hacc1Ev M ρ; have h2 := hacc2Ev M ρ; have h3 := hacc3Ev M ρ
              dsimp only at h1 h2 h3 ⊢
              by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at h1 h2 h3 ⊢
              · rw [h3, h2, h1]; change _ + (1 : Int) * _ + (-1 : Int) * _ = _; omega
              · letI : RealField M.R := M.realField
                rw [h3, h2, h1,
                  show BitVec.toInt (1 : BitVec 64) = 1 from rfl,
                  show BitVec.toInt (-1 : BitVec 64) = -1 from rfl,
                  Lean.Grind.IntModule.one_zsmul, Lean.Grind.IntModule.neg_zsmul,
                  Lean.Grind.IntModule.one_zsmul, Lean.Grind.AddCommGroup.sub_eq_add_neg]
            exact hAfterB acc3 ml3 hacc3Len hm3' hacc3B hsum3
      · rintro Jt hJt
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i pk hpkEq hpkLen hm1
              have ht1 : tightBv = 1#64 := by assumption
              have hpkF : pk = accZ.set 0 1#64 := by rw [hpkEq]
              refine ⟨pk, by rw [hpkLen, haccZLen], by framecalc using hm1, ?_, ?_⟩
              · intro v hv; rw [hpkF]
                by_cases hv0 : v = 0
                · subst hv0
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_set_self (by omega : 0 < accZ.length), Option.getD_some]
                  decide
                · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hv0),
                    ← List.getD_eq_getElem?_getD, haccZZ v hv]
                  decide
              · intro M ρ; rw [hpkF, ht1]
                have hti : (1#64 : BitVec 64).toNat = 1 := rfl
                by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte, hti]
                · rw [evalLinAcc_set_tight _ hnvPos haccZLen haccZZ, lfk_ctx0_int]
                · letI : RealField M.R := M.realField
                  rw [evalLinAcc_set_tight _ hnvPos haccZLen haccZZ, lfk_ctx0_real]
          · tactic =>
              have htNe : tightBv ≠ 1#64 := by assumption
              have ht0 : tightBv.toNat = 0 := by
                rcases htight01 with rfl | ⟨h1, _⟩
                · rfl
                · exact absurd h1 htNe
              refine ⟨accZ, haccZLen, hmZ, ?_, ?_⟩
              · intro v hv; rw [haccZZ v hv]; decide
              · intro M ρ
                have hz : ∀ v < nVars, (accZ.map BitVec.toInt).getD v 0 = 0 := by
                  intro v hv
                  have hv0 := haccZZ v hv
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by omega : v < accZ.length),
                    Option.getD_some] at hv0
                  simp [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_eq_getElem (by omega : v < accZ.length), hv0]
                by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte, ht0]
                · exact evalLinAcc_zero _ _ _ hz
                · exact evalLinAcc_zero _ _ _ hz


theorem sc_match_lfk_atom_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hAcc : Γ.Has "sc_lin_accum_expr" scLinAccumExprSpec) :
    ∀ xs m Q X, scMatchLfkAtomSpec xs m Q X →
      Func.wp Γ sc_match_lfk_atom_body xs m Q X := by
  rintro ⟨probPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, vmapBytes, hypBytes, h, R, hm, hprob, hwf, htyp, hnvPos, hnvLe,
     hvmLen, hhLen8, hhLen60, hhLenEq, hntLt, hhDec, hatLt, hvmapOk, hQ⟩
  unfold Func.wp sc_match_lfk_atom_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hsortB := hpv.sort_bound; have hnodeB := hpv.node_bound
  have hsz32 : prob.nodes.size < 2 ^ 32 := hpv.nNodes_lt
  have hret0 : Q (0#64, ()) mem :=
    hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hret0_arr : ∀ (accWs' : List (BitVec 64)) (m' : Mem 64),
      accWs'.length = negAndSort.toNat / 2 ^ 32 →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * (negAndSort.toNat / 2 ^ 32))) 1024 ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro accWs' m' hlen hm'
    have hreg : (region scratchPtr (8 * (negAndSort.toNat / 2 ^ 32) + 1024) ⋆
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆ R)) m' :=
      acc_and_stk_to_region hnvLe hlen (by framecalc using hm')
    exact hQ 0#64 m' (Or.inl rfl) (by framecalc using hreg) (fun h => absurd h (by decide))
  obtain ⟨Rpb, hpbMem⟩ : ∃ Rpb, (bytes probPtr probBytes ⋆ Rpb) mem := ⟨_, by framecalc using hm⟩
  obtain ⟨Rhb, hhbMem⟩ : ∃ Rhb, (bytes hypPtr hypBytes ⋆ Rhb) mem := ⟨_, by framecalc using hm⟩
  let neg0 := negAndSort.toNat % 2; let arithSort := (negAndSort.toNat / 2) % 2
  let nVars := negAndSort.toNat / 2 ^ 32
  have ⟨hasLe, hneg0Le⟩ : arithSort ≤ 1 ∧ neg0 ≤ 1 := by omega
  obtain ⟨hkDec, hterms⟩ := linHypFromBytes_unpack hhDec hntLt
  have htermsLen : h.terms.length = (rd64Bs hypBytes 0).toNat / 256 := by
    rw [hterms, List.length_map, List.length_range]
  have hhLen' : hypBytes.length = 8 * (1 + 2 * h.terms.length) := by
    rw [hhLenEq, Nat.mod_eq_of_lt hntLt, htermsLen]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
      have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
        (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
      generalize hgno : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      rw [hgno] at hnoEq; clear hgno
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      refine wp_unwrap_not_at hUnwrap hpbMem hprob hwf htyp hsz32 hnoEq hatLt
        fun inner hinnerOk => ?_
      refine wp_join_grp_mem (fun (at', neg', ()) =>
        at'.toNat < prob.nodes.size ∧ neg'.toNat ≤ 1 ∧
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          (if neg0 = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)
           else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)) →
          (if neg'.toNat = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat at'.toNat)
           else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat at'.toNat))) ?_ ?_
    · ftactic =>
        rintro ⟨atBv, negBv, ⟨⟩⟩ ⟨hatLt', hnegLe', hnegImpl⟩
        obtain ⟨nd, hnd, hnd0, hnd1, hndop, hndar, _⟩ := hpv.node_get atBv.toNat hatLt'
        have hnr0 := bv64_add_mul16_toNat_fast (b := nodeOff) (i := atBv) (by bv_omega)
        have hnr4 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := atBv) (k := 4#64)
          (by bv_omega)
        have hnr8 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := atBv) (k := 8#64)
          (by bv_omega)
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (nodeOff + atBv * 16#64).toNat + 4 ≤ _; rw [hnr0]; omega) ?_
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (nodeOff + atBv * 16#64 + 4#64).toNat + 4 ≤ _
              rw [hnr4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (nodeOff + atBv * 16#64 + 8#64).toNat + 4 ≤ _
              rw [hnr8]; change _ + _ + 8 + 4 ≤ _; omega) ?_
        have hlhsE := rd32Bv64_u32_of_off (nodeOff + atBv * 16#64) (by rw [hnr0]; omega) hnd0
        have hrhsE := rd32Bv64_u32_of_off (nodeOff + atBv * 16#64 + 4#64)
          (by rw [hnr4]; change _ + _ + 4 = _; omega) hnd1
        have hopE := rd32Bv64_u16_of_off (nodeOff + atBv * 16#64 + 8#64)
          (by rw [hnr8]; change _ + _ + 8 = _; omega) hndop
        have harE := rd32Bv64_hi16_u16_of_off (nodeOff + atBv * 16#64 + 8#64)
          (by rw [hnr8]; change _ + _ + 8 = _; omega) hndar
        generalize hgl : rd32Bv64 probBytes (nodeOff + atBv * 16).toNat = lhsBv
        generalize hgr : rd32Bv64 probBytes (nodeOff + atBv * 16 + 4).toNat = rhsBv
        generalize hgw : rd32Bv64 probBytes (nodeOff + atBv * 16 + 8).toNat = w2Bv
        change (rd32Bv64 probBytes (nodeOff + atBv * 16).toNat).toNat = _ at hlhsE
        change (rd32Bv64 probBytes (nodeOff + atBv * 16 + 4).toNat).toNat = _ at hrhsE
        change (rd32Bv64 probBytes (nodeOff + atBv * 16 + 8).toNat &&& 65535#64).toNat = _ at hopE
        change (rd32Bv64 probBytes (nodeOff + atBv * 16 + 8).toNat >>> (16 : BitVec 64)).toNat = _
          at harE
        rw [hgl] at hlhsE; rw [hgr] at hrhsE; rw [hgw] at hopE harE; clear hgl hgr hgw
      fsteps_nogrp
      all_goals ftactic => try exact hret0
      ftactic =>
        have harI2 : nd.ar = .inline2 := by
          have har2 : w2Bv >>> (16 : BitVec 64) = 2#64 := by assumption
          exact (arityCode_eq_of_u16_eq (by rw [← harE, har2]; rfl)).2.1 rfl
        have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hatLt' hnd harI2
        obtain ⟨c0, hc0, _, _, _, _, hc0sid⟩ := hpv.node_get nd.a0.toNat (by omega)
        have hlsidLt : c0.sortId.toNat < prob.sorts.size :=
          (hwf.1.2 nd.a0.toNat (show nd.a0.toNat < prob.nodes.size by omega) c0 hc0).2.1
        obtain ⟨sk0, hsk0, hsk0k, _⟩ := hpv.sort_get c0.sortId.toNat hlsidLt
        refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
        have hsoEq := probSecOff_bv64_toNat hph (0 : BitVec 64)
          (by change prob.hdr.layout.sortOff < 2 ^ 64; omega)
        generalize hgso : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (0 : BitVec 64).toNat) = sortOff
        rw [hgso] at hsoEq; clear hgso
        change sortOff.toNat = prob.hdr.layout.sortOff at hsoEq
        have hl12 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := lhsBv) (k := 12#64)
          (by change nodeOff.toNat + 16 * lhsBv.toNat + 12 < 2 ^ 64
              rw [hnoEq, hlhsE]; omega)
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (nodeOff + lhsBv * 16#64 + 12#64).toNat + 4 ≤ _
              rw [hl12]; change _ + _ + 12 + 4 ≤ _; omega) ?_
        have hlsidE := rd32Bv64_u32_of_off (nodeOff + lhsBv * 16#64 + 12#64)
          (by rw [hl12]; change _ + _ + 12 = _; omega) hc0sid
        generalize hgsid : rd32Bv64 probBytes (nodeOff + lhsBv * 16 + 12).toNat = lsidBv
        change (rd32Bv64 probBytes (nodeOff + lhsBv * 16 + 12).toNat).toNat = _ at hlsidE
        rw [hgsid] at hlsidE; clear hgsid
        have hs4 := bv64_add_mul16_add_toNat_fast (b := sortOff) (i := lsidBv) (k := 4#64)
          (by change sortOff.toNat + 16 * lsidBv.toNat + 4 < 2 ^ 64
              rw [hsoEq, hlsidE]; omega)
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (sortOff + lsidBv * 16#64 + 4#64).toNat + 4 ≤ _
              rw [hs4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
        have hskE := rd32Bv64_u32_of_off (sortOff + lsidBv * 16#64 + 4#64)
          (by rw [hs4]; change _ + _ + 4 = _; omega) hsk0k
        generalize hgsk : rd32Bv64 probBytes (sortOff + lsidBv * 16 + 4).toNat = skBv
        change (rd32Bv64 probBytes (sortOff + lsidBv * 16 + 4).toNat).toNat = _ at hskE
        rw [hgsk] at hskE; clear hgsk
        have hasBvEq : ((negAndSort >>> (1 : BitVec 64)) &&& 1#64).toNat = arithSort :=
          bv64_shr1_and1_toNat negAndSort
        have hnvBvEq : (negAndSort >>> (32 : BitVec 64)).toNat = nVars :=
          bv64_shr32_toNat' negAndSort
        refine wp_join_grp_mem (fun _ =>
          ArithSortKindOk arithSort sk0.kind ∧ (skBv = 1#64 ∨ skBv = 2#64)) ?_ ?_
      · ftactic =>
          rintro _ ⟨hskOk, hsk12⟩
          refine wp_ternary_eq1_lfk (vT := 1#64) (vF := 0#64) ?_
          let isIntBv : BitVec 64 := if skBv = 1#64 then 1#64 else 0#64
          let isIntAtom : Bool := decide (skBv = 1#64)
          have hiiEq : isIntBv = 1#64 ↔ isIntAtom = true := by
            by_cases h1 : skBv = 1#64 <;> simp [isIntBv, isIntAtom, h1]
          have hsk0Eq : sk0.kind = if isIntAtom then .int else .real := by
            rcases hsk12 with h1 | h2
            · simp [isIntAtom, h1]
              exact (sortKind_eq_of_u32_eq (by rw [← hskE, h1]; rfl)).1 rfl
            · have hne : skBv ≠ 1#64 := by rw [h2]; decide
              simp [isIntAtom, hne]
              exact (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).2 rfl
          have has0_int : arithSort = 0 → isIntAtom = true := by
            intro ha0; simp [ArithSortKindOk, ha0] at hskOk
            have h1 : skBv = 1#64 := BitVec.eq_of_toNat_eq (by rw [hskE, hskOk]; rfl)
            simp [isIntAtom, h1]
          refine wp_rd64_imm hRd64 hhbMem hhLen60 (by change 0 + 8 ≤ _; omega) ?_
          have hhdrR := rd64Bv64_eq_rd64Bs_of_off hypBytes (0 : BitVec 64) 0 rfl
          generalize hghh : rd64Bv64 hypBytes (0 : BitVec 64).toNat = hhdrBv
          rw [hghh] at hhdrR; clear hghh
        fsteps_nogrp
        ftactic =>
          refine wp_ternary_eq1_lfk (vT := 41#64) (vF := 58#64) ?_
          refine wp_ternary_eq1_lfk (vT := 42#64) (vF := 59#64) ?_
          refine wp_ternary_eq1_lfk (vT := 43#64) (vF := 60#64) ?_
          refine wp_ternary_eq1_lfk (vT := 44#64) (vF := 61#64) ?_
          have hkindEq : (hhdrBv &&& 255#64).toNat = (rd64Bs hypBytes 0).toNat % 256 := by
            rw [bv64_and_ff_toNat, hhdrR]; rfl
          have hntEq : (hhdrBv >>> (8 : BitVec 64)).toNat = h.terms.length := by
            rw [bv64_shr8_toNat, hhdrR, htermsLen]; rfl
          refine wp_join_grp_mem
            (MatchAtomRelOk prob atBv negBv.toNat isIntAtom) ?_ ?_
        · tactic =>
            rintro ⟨relBv, aBv, bBv, ⟨⟩⟩ hRelOk
            have hkindC := decodeKind_cases hkDec
            refine wp_join_grp_mem
              (fun (tightBv, ()) => MatchTightOk h isIntAtom relBv tightBv) ?_ ?_
            · rintro ⟨tightBv, ⟨⟩⟩ htight
              refine wp_match_lfk_atom_tail hAcc hprob hwf htyp hnvPos hnvLe hasLe
                hnvBvEq hasBvEq has0_int hvmLen htight.1 hvmapOk hRelOk hm hret0_arr
                fun acc3 ml3 hacc3Len hm3' hacc3B hsum3 => ?_
              refine wp_match_lfk_atom_sub_loop hRd64 hnvLe hnvBvEq hacc3Len hhLen' hhLen60
                hntEq (by rw [htermsLen]; exact hntLt) (by rw [htermsLen]; exact hterms)
                hm3' hacc3B hsum3 hret0_arr fun acc4 ml4 hacc4Len hm4 hsum4 => ?_
              refine wp_match_lfk_atom_check_zero hnvLe hnvBvEq hacc4Len hm4 hsum4
                (hret0_arr acc4 ml4 hacc4Len hm4) fun hdenAll => ?_
              have hreg4 : (region scratchPtr (8 * nVars + 1024) ⋆
                  (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                    bytes hypPtr hypBytes ⋆ R)) ml4 :=
                acc_and_stk_to_region hnvLe hacc4Len (by framecalc using hm4)
              exact hQ 1#64 ml4 (Or.inr rfl) (by framecalc using hreg4) fun _ M ρ hAtom =>
                lfk_match_atom_finish hwf htyp has0_int hRelOk htight.1 htight hnegImpl hdenAll
                  M ρ hAtom
            · rintro Jt0 hJt0
              refine wp_let_cmp_eq_imm_split (fun hk0 => ?_) (fun _ => ?_)
              · have hkLe : h.kind = .le := hkindC.1 (by
                  have h0 := congrArg BitVec.toNat hk0; rw [← hkindEq]; exact h0)
                refine wp_join_grp_mem (fun (v, ()) => MatchTightOk h isIntAtom relBv v)
                  (fun xs h' => by simp only [wp]; exact hJt0 xs h') fun Jt0' hJt0' => ?_
                refine wp_join_grp_mem (fun _ => True) ?_ ?_
                · rintro ⟨⟩ _
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic => try exact hret0
                    · tactic =>
                        have h2 : relBv = 2#64 := by assumption
                        exact ⟨Or.inl rfl, Or.inl ⟨hkLe, Or.inr ⟨Or.inr (by rw [h2]; rfl), rfl⟩⟩⟩
                    · tactic =>
                        have h0 : relBv = 0#64 := by assumption
                        exact ⟨Or.inl rfl, Or.inl ⟨hkLe, Or.inr ⟨Or.inl (by rw [h0]; rfl), rfl⟩⟩⟩
                · rintro Je hJe
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have h1 : relBv = 1#64 := by assumption
                        exact ⟨Or.inr ⟨rfl, hiiEq.mp (by assumption)⟩,
                          Or.inl ⟨hkLe, Or.inl ⟨by rw [h1]; rfl, rfl⟩⟩⟩
                    · tactic => exact trivial
                    · tactic => exact trivial
              · refine wp_join_grp_mem (fun _ =>
                  (h.kind = .lt ∧ relBv.toNat = 1) ∨ (h.kind = .eq ∧ relBv.toNat = 2))
                  (fun _ h' => by
                    simp only [wp]
                    exact hJt0 (0#64, ()) ⟨Or.inl rfl, h'.elim
                      (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h1, h2, rfl⟩))
                      (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h1, h2, rfl⟩))⟩)
                  fun Jt1 hJt1 => ?_
                sym =>
                  fsteps_nogrp
                  all_goals ftactic => try exact hret0
                  · tactic =>
                      have h1 : hhdrBv &&& 255#64 = 1#64 := by assumption
                      have hr : relBv = 1#64 := by assumption
                      exact Or.inl ⟨hkindC.2.1 (by rw [← hkindEq, h1]; rfl), by rw [hr]; rfl⟩
                  · tactic =>
                      have h2 : hhdrBv &&& 255#64 = 2#64 := by assumption
                      have hr : relBv = 2#64 := by assumption
                      exact Or.inr ⟨hkindC.2.2 (by rw [← hkindEq, h2]; rfl), by rw [hr]; rfl⟩
        · tactic =>
            rintro Jo hJo
            have hCmp := cmp_branch_rel_ok (neg := negBv.toNat) hwf htyp hsz32 hatLt' hnd harI2
              hlhsE hrhsE hc0 hsk0 hsk0Eq
            refine wp_let_cmp_eq_split (fun hopLe => ?_) (fun _ => ?_)
            · refine wp_fwd_grp3 fun Jo1 hJo1 => ?_
              have hop' := op_eq_of_ternary_lfk (opI := .intLe) (opR := .realLe) hiiEq hopE hopLe
              exact wp_cmp_neg_jump
                (fun h0 => hJo1 _ _ (hJo _ ((hCmp.1 hop').1 (by rw [h0]; rfl))))
                (fun hne => hJo1 _ _ (hJo _ ((hCmp.1 hop').2
                  (fun h => hne (BitVec.eq_of_toNat_eq h)))))
            · refine wp_fwd_grp3 fun Jo2 hJo2 => ?_
              refine wp_let_cmp_eq_split (fun hopLt => ?_) (fun _ => ?_)
              · refine wp_fwd_grp3 fun Jo2' hJo2' => ?_
                have hop' := op_eq_of_ternary_lfk (opI := .intLt) (opR := .realLt) hiiEq hopE hopLt
                exact wp_cmp_neg_jump
                  (fun h0 => hJo2' _ _ (hJo2 _ _ (hJo _ ((hCmp.2.1 hop').1 (by rw [h0]; rfl)))))
                  (fun hne => hJo2' _ _ (hJo2 _ _ (hJo _ ((hCmp.2.1 hop').2
                    (fun h => hne (BitVec.eq_of_toNat_eq h))))))
              · refine wp_fwd_grp3 fun Jo3 hJo3 => ?_
                refine wp_let_cmp_eq_split (fun hopGe => ?_) (fun _ => ?_)
                · refine wp_fwd_grp3 fun Jo3' hJo3' => ?_
                  have hop' := op_eq_of_ternary_lfk (opI := .intGe) (opR := .realGe)
                    hiiEq hopE hopGe
                  exact wp_cmp_neg_jump
                    (fun h0 => hJo3' _ _ (hJo3 _ _ (hJo2 _ _ (hJo _
                      ((hCmp.2.2.1 hop').1 (by rw [h0]; rfl))))))
                    (fun hne => hJo3' _ _ (hJo3 _ _ (hJo2 _ _ (hJo _
                      ((hCmp.2.2.1 hop').2 (fun h => hne (BitVec.eq_of_toNat_eq h)))))))
                · refine wp_fwd_grp3 fun Jo4 hJo4 => ?_
                  refine wp_let_cmp_eq_split (fun hopGt => ?_) (fun _ => ?_)
                  · refine wp_fwd_grp3 fun Jo4' hJo4' => ?_
                    have hop' := op_eq_of_ternary_lfk (opI := .intGt) (opR := .realGt)
                      hiiEq hopE hopGt
                    exact wp_cmp_neg_jump
                      (fun h0 => hJo4' _ _ (hJo4 _ _ (hJo3 _ _ (hJo2 _ _ (hJo _
                        ((hCmp.2.2.2.1 hop').1 (by rw [h0]; rfl)))))))
                      (fun hne => hJo4' _ _ (hJo4 _ _ (hJo3 _ _ (hJo2 _ _ (hJo _
                        ((hCmp.2.2.2.1 hop').2 (fun h => hne (BitVec.eq_of_toNat_eq h))))))))
                  · refine wp_let_cmp_eq_imm_split (fun hopEq => ?_)
                      (fun _ => by simp only [wp]; exact hret0)
                    refine wp_let_cmp_eq_imm_split (fun hneg0' => ?_)
                      (fun _ => by simp only [wp]; exact hret0)
                    have hop' : nd.op = NodeOp.eq.toUInt16 := u16_eq_of_toNat
                      (by have h13 := congrArg BitVec.toNat hopEq; rw [← hopE]; exact h13)
                    simp only [wp]
                    exact hJo4 _ _ (hJo3 _ _ (hJo2 _ _ (hJo _
                      (hCmp.2.2.2.2 hop' (by rw [hneg0']; rfl)))))
      · ftactic => rintro Jsk hJsk
        fsteps_nogrp
        · tactic => exact hret0
        · tactic =>
            have h1 : ((negAndSort >>> (1 : BitVec 64)) &&& 1#64) = 0#64 := by assumption
            have h2 : skBv = 1#64 := by assumption
            have hk := (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).1 rfl
            exact ⟨by simp [ArithSortKindOk, show arithSort = 0 by rw [← hasBvEq, h1]; rfl, hk],
              Or.inl h2⟩
        · tactic => exact hret0
        · tactic =>
            have haNe : arithSort ≠ 0 := fun hz =>
              (by assumption : ¬ ((negAndSort >>> (1 : BitVec 64)) &&& 1#64) = 0#64)
                (BitVec.eq_of_toNat_eq (by rw [hasBvEq, hz]; rfl))
            have h2 : skBv = 2#64 := by assumption
            have hk := (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).2 rfl
            exact ⟨by simp [ArithSortKindOk, haNe, hk], Or.inr h2⟩
        · tactic =>
            have haNe : arithSort ≠ 0 := fun hz =>
              (by assumption : ¬ ((negAndSort >>> (1 : BitVec 64)) &&& 1#64) = 0#64)
                (BitVec.eq_of_toNat_eq (by rw [hasBvEq, hz]; rfl))
            have h2 : skBv = 1#64 := by assumption
            have hk := (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).1 rfl
            exact ⟨by simp [ArithSortKindOk, haNe, hk], Or.inl h2⟩
    · ftactic => rintro J0 hJ0
      fsteps_nogrp
      · tactic => exact lfk_match_unwrap_ok hinnerOk (by assumption)
      · tactic =>
          have hnegB := bv64_and1_toNat negAndSort
          exact ⟨hatLt, by change (negAndSort &&& 1#64).toNat ≤ 1; omega, fun M ρ hA => by
            change if (negAndSort &&& 1#64).toNat = 0 then _ else _; rwa [hnegB]⟩

/-! ## 3. `sc_justify_lfk_hyp_wp` -/

private theorem rd32Bs_take_eq {bs : List UInt8} {k off : Nat} (h : off + 4 ≤ k) :
    rd32Bs (bs.take k) off = rd32Bs bs off := by
  unfold rd32Bs
  have h1 : ∀ j < 4, (bs.take k).getD (off + j) 0 = bs.getD (off + j) 0 := by
    intro j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : off + j < k)]
  have h0 := h1 0 (by decide); simp only [Nat.add_zero] at h0
  simp only [h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]

private theorem wp_match_lfk_atom_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMatch : Γ.Has "sc_match_lfk_atom" scMatchLfkAtomSpec)
    {prob : SundanceProb} {probBytes vmapBytes hypBytes : List UInt8}
    {probPtr atomTid negAndSort vmapPtr hypPtr scratchPtr : BitVec 64}
    {neg arithSort nVars : Nat} {h : Linarith.LinHyp} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      region scratchPtr (8 * nVars + 1024) ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnegEq : negAndSort.toNat % 2 = neg)
    (hasEq : (negAndSort.toNat / 2) % 2 = arithSort)
    (hnvEq : negAndSort.toNat / 2 ^ 32 = nVars)
    (hnvPos : 0 < nVars) (hnvLe : nVars ≤ 4097)
    (hvmLen : vmapBytes.length = 4 * (1 + nVars))
    (hhLen8 : 8 ≤ hypBytes.length) (hhLen60 : hypBytes.length < 2 ^ 60)
    (hhLenEq : hypBytes.length = 8 * (1 + 2 * (((rd64Bs hypBytes 0).toNat / 256) % 2 ^ 24)))
    (hntLt : (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24)
    (hhDec : linHypFromBytes hypBytes = some h)
    (hatLt : atomTid.toNat < prob.nodes.size)
    (hvmapOk : ∀ v, 1 ≤ v → v < nVars →
      let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
      vt < prob.nodes.size ∧
      ∃ vn, prob.nodes[vt]? = some vn ∧
      ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        ArithSortKindOk arithSort vsr.kind)
    (hk : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        region scratchPtr (8 * nVars + 1024) ⋆ R) m' →
      (rc = 1#64 →
        let vmap := vmapListFromBytes vmapBytes nVars
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          let _ : RealField M.R := M.realField
          (if neg = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)
           else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)) →
          if arithSort = 0 then
            Linarith.LinHyp.holds (mkLfkIntCtx prob M ρ vmap nVars) h
          else
            Linarith.LinHyp.holds (mkLfkRealCtx prob M ρ vmap nVars) h) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_match_lfk_atom"
      (Arg.var probPtr, Arg.var atomTid, Arg.var negAndSort, Arg.var vmapPtr,
       Arg.var hypPtr, Arg.var scratchPtr, ()) k) m := by
  simp only [wp]
  refine ⟨fun r m' => wp Γ Q X (k r) m', X,
    hMatch (probPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ()) m _ X
      ⟨prob, probBytes, vmapBytes, hypBytes, h, R,
      by rw [hnvEq]; exact hm, hprob, hwf, htyp, by rw [hnvEq]; exact hnvPos,
      by rw [hnvEq]; exact hnvLe, by rw [hnvEq]; exact hvmLen,
      hhLen8, hhLen60, hhLenEq, hntLt, hhDec, hatLt, by rw [hnvEq, hasEq]; exact hvmapOk,
      fun rc m' h01 hm' hok => ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  rw [hnvEq] at hm' hok
  rw [hnegEq, hasEq] at hok
  exact hk rc m' h01 hm' hok

private def JustifyLfkPremInv (st : SundanceStateView) (cert : SundanceCert)
    (probBytes certBytes vmapBytes hypBytes : List UInt8) (factTerms : List (BitVec 32))
    (vmapPtr hypPtr scratchPtr : BitVec 64) (nVars np : Nat) (R : Mem 64 → Prop)
    (s : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (p, ()) := s
  p.toNat ≤ np ∧
  (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
    bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    region scratchPtr (8 * nVars + 1024) ⋆ R) ml

private def JustifyLfkOrInv (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
    (probBytes certBytes vmapBytes hypBytes : List UInt8) (factTerms : List (BitVec 32))
    (vmapPtr hypPtr scratchPtr : BitVec 64) (nVars : Nat) (concl : TermId) (R : Mem 64 → Prop)
    (s : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let (cur, _budget, ()) := s
  cur.toNat < prob.nodes.size ∧
  (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
    bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    region scratchPtr (8 * nVars + 1024) ⋆ R) ml ∧
  ∀ (M : Model (probToSig prob)),
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat cur.toNat)

private theorem wp_let_cmp_ne_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

private theorem wp_let_cmp_ugt_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : b.toNat < a.toNat → wp Γ Q X eT m)
    (hF : a.toNat ≤ b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

private theorem bv64_tag_pack_pos {asBv nvBv : BitVec 64} {arithSort nVars : Nat}
    (has : asBv.toNat = arithSort) (hnv : nvBv.toNat = nVars)
    (hasLe : arithSort ≤ 1) (hnvLe : nVars ≤ 4097) :
    let tag := (asBv <<< (1 : BitVec 64)) ||| (nvBv <<< (32 : BitVec 64))
    tag.toNat % 2 = 0 ∧ (tag.toNat / 2) % 2 = arithSort ∧ tag.toNat / 2 ^ 32 = nVars := by
  have ha : (asBv <<< (1 : BitVec 64)).toNat = 2 * arithSort := by
    change (asBv <<< (1 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, has,
      Nat.mod_eq_of_lt (by omega : arithSort * 2 ^ 1 < 2 ^ 64)]; omega
  have hp := bv64_pack32_toNat (a := asBv <<< (1 : BitVec 64)) (b := nvBv)
    (by omega) (by omega)
  refine ⟨?_, ?_, by rw [hp.2, hnv]⟩
  · have h1 : ((asBv <<< (1 : BitVec 64)) ||| (nvBv <<< (32 : BitVec 64))).toNat % 2 =
        (((asBv <<< (1 : BitVec 64)) ||| (nvBv <<< (32 : BitVec 64))).toNat % 2 ^ 32) % 2 := by
      omega
    rw [h1, hp.1, ha]; omega
  · have h1 : (((asBv <<< (1 : BitVec 64)) ||| (nvBv <<< (32 : BitVec 64))).toNat / 2) % 2 =
        ((((asBv <<< (1 : BitVec 64)) ||| (nvBv <<< (32 : BitVec 64))).toNat %
          2 ^ 32) / 2) % 2 := by omega
    rw [h1, hp.1, ha]; omega

private theorem bv64_tag_pack_neg {asBv nvBv : BitVec 64} {arithSort nVars : Nat}
    (has : asBv.toNat = arithSort) (hnv : nvBv.toNat = nVars)
    (hasLe : arithSort ≤ 1) (hnvLe : nVars ≤ 4097) :
    let tag := (1#64 ||| (asBv <<< (1 : BitVec 64))) ||| (nvBv <<< (32 : BitVec 64))
    tag.toNat % 2 = 1 ∧ (tag.toNat / 2) % 2 = arithSort ∧ tag.toNat / 2 ^ 32 = nVars := by
  have ha1 : (asBv <<< (1 : BitVec 64)).toNat = 2 * arithSort := by
    change (asBv <<< (1 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, has,
      Nat.mod_eq_of_lt (by omega : arithSort * 2 ^ 1 < 2 ^ 64)]; omega
  have ha : (1#64 ||| (asBv <<< (1 : BitVec 64))).toNat = 2 * arithSort + 1 := by
    rw [BitVec.toNat_or, ha1]
    rcases (by omega : arithSort = 0 ∨ arithSort = 1) with rfl | rfl <;> decide
  have hp := bv64_pack32_toNat (a := 1#64 ||| (asBv <<< (1 : BitVec 64))) (b := nvBv)
    (by omega) (by omega)
  refine ⟨?_, ?_, by rw [hp.2, hnv]⟩
  · have h1 : ((1#64 ||| (asBv <<< (1 : BitVec 64))) ||| (nvBv <<< (32 : BitVec 64))).toNat % 2 =
        (((1#64 ||| (asBv <<< (1 : BitVec 64))) |||
          (nvBv <<< (32 : BitVec 64))).toNat % 2 ^ 32) % 2 := by omega
    rw [h1, hp.1, ha]; omega
  · have h1 : (((1#64 ||| (asBv <<< (1 : BitVec 64))) |||
        (nvBv <<< (32 : BitVec 64))).toNat / 2) % 2 =
        ((((1#64 ||| (asBv <<< (1 : BitVec 64))) |||
          (nvBv <<< (32 : BitVec 64))).toNat % 2 ^ 32) / 2) % 2 := by omega
    rw [h1, hp.1, ha]; omega

theorem sundanceStateAt_cells {st : SundanceStateView} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SundanceStateAt st.workPtr st ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 st.workPtr st.probPtr ⋆
       cell64 (st.workPtr + 16#64) st.certPtr ⋆
       cell64 (st.workPtr + 32#64) st.workPtr ⋆
       cell64 (st.workPtr + 48#64) st.nProbNodes ⋆
       cell64 (st.workPtr + 80#64) st.factOff ⋆
       cell64 (st.workPtr + 104#64) st.subWorkOff ⋆
       cell64 (st.workPtr + 112#64) st.subWorkLen ⋆ R') m := by
  rw [SundanceStateAt_eq_array64] at hm
  dsimp only [SundanceStateView.toWords64] at hm
  repeat rw [array64_cons] at hm
  simp only [BitVec.add_assoc] at hm
  exact ⟨_, by framecalc using hm⟩

private theorem justify_lfk_const_taut_ok {prob : SundanceProb} {hypBytes vmapBytes : List UInt8}
    {hhdr0 tv0Bv tc0Bv : BitVec 64} {nVars arithSort : Nat} {h : Linarith.LinHyp}
    (hh0R : hhdr0 = (rd64Bs hypBytes 0).toBitVec)
    (htvR : tv0Bv = (rd64Bs hypBytes 8).toBitVec)
    (htcR : tc0Bv = (rd64Bs hypBytes 16).toBitVec)
    (hntLt : (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24)
    (hhDec : linHypFromBytes hypBytes = some h)
    (h1 : hhdr0 &&& 255#64 = 1#64) (h2 : hhdr0 >>> (8 : BitVec 64) = 1#64)
    (htv0 : tv0Bv = 0#64) (hslt : BitVec.slt tc0Bv 0#64 = true)
    (M : Model (probToSig prob)) :
    let _ : RealField M.R := M.realField
    let vmap := vmapListFromBytes vmapBytes nVars
    if arithSort = 0 then
      Linarith.LinHyp.holds (mkLfkIntCtx prob M (defaultVarEnv M) vmap nVars) h
    else
      Linarith.LinHyp.holds (mkLfkRealCtx prob M (defaultVarEnv M) vmap nVars) h := by
  have hnt1 : (rd64Bs hypBytes 0).toNat / 256 = 1 := by
    have : (hhdr0 >>> (8 : BitVec 64)).toNat = 1 := by rw [h2]; rfl
    rw [bv64_shr8_toNat, hh0R] at this; exact this
  have htcNeg : tc0Bv.toInt < 0 := BitVec.slt_iff_toInt_lt.mp hslt
  obtain ⟨hkDec, hterms⟩ := linHypFromBytes_unpack hhDec hntLt
  have hkLt : h.kind = .lt := (decodeKind_cases hkDec).2.1 (by
    have : (hhdr0 &&& 255#64).toNat = 1 := by rw [h1]; rfl
    rw [bv64_and_ff_toNat, hh0R] at this; exact this)
  have hts : h.terms = [⟨0, tc0Bv.toInt⟩] := by
    rw [hterms, hnt1]; simp only [List.range_one, List.map_cons, List.map_nil]
    congr 1; congr 1
    · change (rd64Bs hypBytes 8).toNat = 0
      exact congrArg BitVec.toNat (htvR.symm.trans htv0)
    · change (rd64Bs hypBytes 16).toBitVec.toInt = tc0Bv.toInt; rw [← htcR]
  have hhEq : h = ⟨.lt, [⟨0, tc0Bv.toInt⟩]⟩ := by
    cases h; simp only at hkLt hts; subst hkLt hts; rfl
  rw [hhEq]
  by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte]
  · exact lfk_const_taut_int (lfk_ctx0_int prob M (defaultVarEnv M) _ nVars) htcNeg
  · letI : RealField M.R := M.realField
    exact lfk_const_taut_real (lfk_ctx0_real prob M (defaultVarEnv M) _ nVars) htcNeg

private theorem justify_lfk_prem_holds {prob : SundanceProb} {factTerms : List (BitVec 32)}
    {pidBv : BitVec 64} {stepIdx : Nat} {M : Model (probToSig prob)}
    (hpidLt : pidBv.toNat < stepIdx) (hftLt : pidBv.toNat < factTerms.length)
    (hfi : (pidBv * 4#64).toNat / 4 = pidBv.toNat)
    (hneNone : BitVec.setWidth 64 (factTerms[(pidBv * 4#64).toNat / 4]'(by omega)) ≠
      0xFFFFFFFF#64)
    (hftLtN : (BitVec.setWidth 64 (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat <
      prob.nodes.size)
    (hFacts : ∀ k < stepIdx,
      let raw := factTerms.getD k 0xFFFFFFFF#32
      raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
      evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) :
    evalBoolNode (probToDag prob) M (defaultVarEnv M)
      (UInt32.ofNat (BitVec.setWidth 64
        (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat) := by
  have hgetD : factTerms.getD pidBv.toNat 0xFFFFFFFF#32 =
      factTerms[(pidBv * 4#64).toNat / 4]'(by omega) := by
    simp only [hfi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hftLt, Option.getD_some]
  have hrawNe : factTerms.getD pidBv.toNat 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
    rw [hgetD]; intro hE; apply hneNone; rw [hE]; rfl
  have hrawLt : (factTerms.getD pidBv.toNat 0xFFFFFFFF#32).toNat < prob.nodes.size := by
    rw [hgetD]
    have hsw : (BitVec.setWidth 64 (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat =
        (factTerms[(pidBv * 4#64).toNat / 4]'(by omega)).toNat := by
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
    omega
  have htidEq : UInt32.ofNat (BitVec.setWidth 64
      (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat =
      UInt32.ofBitVec (factTerms.getD pidBv.toNat 0xFFFFFFFF#32) := by
    rw [hgetD]; apply u32_eq_of_toNat
    rw [u32_ofNat_toNat (by
      have := (factTerms[(pidBv * 4#64).toNat / 4]'(by omega)).isLt
      rw [BitVec.toNat_setWidth]; omega)]
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
  rw [htidEq]; exact hFacts pidBv.toNat hpidLt hrawNe hrawLt

private theorem justify_lfk_or_inline2_not {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob))
    {cur l0Bv l1Bv : BitVec 64} {nc : NodeRec}
    (hsz : prob.nodes.size < 2 ^ 32) (hcurLt : cur.toNat < prob.nodes.size)
    (hnc : prob.nodes[cur.toNat]? = some nc) (hoOr : nc.op = NodeOp.or.toUInt16)
    (har2 : nc.ar = .inline2) (hl0E : l0Bv.toNat = nc.a0.toNat) (hl1E : l1Bv.toNat = nc.a1.toNat)
    (hnot : ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat cur.toNat)) :
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat l0Bv.toNat) ∧
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat l1Bv.toNat) := by
  have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hcurLt hnc har2
  have hcurU : (UInt32.ofNat cur.toNat).toNat = cur.toNat := u32_ofNat_toNat (by omega)
  have ⟨h0, h1⟩ := not_evalBoolNode_or_inline2 hwf htyp M (defaultVarEnv M)
    (by rwa [hcurU]) hoOr har2 hnot
  have hl0U : UInt32.ofNat l0Bv.toNat = nc.a0 :=
    u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hl0E])
  have hl1U : UInt32.ofNat l1Bv.toNat = nc.a1 :=
    u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hl1E])
  rw [hl0U, hl1U]; exact ⟨h0, h1⟩

private theorem justify_lfk_or_pooled_not {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) {probBytes : List UInt8}
    {cur lkBv : BitVec 64} {nc : NodeRec} {k : Nat}
    (hsz : prob.nodes.size < 2 ^ 32) (hcurLt : cur.toNat < prob.nodes.size)
    (hnc : prob.nodes[cur.toNat]? = some nc) (hoOr : nc.op = NodeOp.or.toUInt16)
    (harP : nc.ar = .pooled) (hkLt : k < nc.a1.toNat)
    (hpk : prob.pool[nc.a0.toNat + k]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k))))
    (hlkR : lkBv.toNat = (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k))).toNat)
    (hlkLt : lkBv.toNat < prob.nodes.size)
    (hnot : ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat cur.toNat)) :
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat lkBv.toNat) := by
  have hcurU : (UInt32.ofNat cur.toNat).toNat = cur.toNat := u32_ofNat_toNat (by omega)
  have hnpk := not_evalBoolNode_or_pooled hwf htyp M (defaultVarEnv M)
    (by rwa [hcurU]) hoOr harP hnot k hkLt _ hpk
  have hlkU : UInt32.ofNat lkBv.toNat =
      rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k)) :=
    u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hlkR])
  rwa [hlkU]

private theorem wp_justify_lfk_pooled_or {Γ : Env} {Q : Post [i64]} {X : XPost} {mlO1 : Mem 64}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes vmapBytes hypBytes : List UInt8}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep}
    {h : Linarith.LinHyp} {nc : NodeRec}
    {vmapPtr hypPtr scratchPtr nvAndSort poolOff cur poBv lenBv : BitVec 64}
    {R : Mem 64 → Prop}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hMatch : Γ.Has "sc_match_lfk_atom" scMatchLfkAtomSpec)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnvPos : 0 < nvAndSort.toNat % 2 ^ 32) (hnvLe : nvAndSort.toNat % 2 ^ 32 ≤ 4097)
    (hasLe : nvAndSort.toNat / 2 ^ 32 ≤ 1)
    (hvmLen : vmapBytes.length = 4 * (1 + nvAndSort.toNat % 2 ^ 32))
    (hhLen8 : 8 ≤ hypBytes.length) (hhLen60 : hypBytes.length < 2 ^ 60)
    (hhLenEq : hypBytes.length = 8 * (1 + 2 * ((rd64Bs hypBytes 0).toNat / 256 % 2 ^ 24)))
    (hntLt : (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24)
    (hhDec : linHypFromBytes hypBytes = some h)
    (hvmapOk : LfkVmapOk prob vmapBytes (nvAndSort.toNat % 2 ^ 32) (nvAndSort.toNat / 2 ^ 32))
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hcurLt : cur.toNat < prob.nodes.size)
    (hnc : prob.nodes[cur.toNat]? = some nc)
    (hoOr : nc.op = NodeOp.or.toUInt16) (harP : nc.ar = .pooled)
    (hpb : nc.a0.toNat + nc.a1.toNat ≤ prob.pool.size)
    (hpoE : poBv.toNat = nc.a0.toNat) (hlnE : lenBv.toNat = nc.a1.toNat)
    (hmO1 : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region scratchPtr (8 * (nvAndSort.toNat % 2 ^ 32) + 1024) ⋆ R) mlO1)
    (hcurNot : ∀ (M : Model (probToSig prob)),
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat cur.toNat))
    (hQ : ∀ rc m', rc = 0#64 ∨ rc = 1#64 →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region scratchPtr (8 * (nvAndSort.toNat % 2 ^ 32) + 1024) ⋆ R) m' →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)), evalProb prob M →
        (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
          raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
          evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
        ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
        let _ : RealField M.R := M.realField
        let vmap := vmapListFromBytes vmapBytes (nvAndSort.toNat % 2 ^ 32)
        if nvAndSort.toNat / 2 ^ 32 = 0 then
          Linarith.LinHyp.holds (mkLfkIntCtx prob M (defaultVarEnv M) vmap
            (nvAndSort.toNat % 2 ^ 32)) h
        else
          Linarith.LinHyp.holds (mkLfkRealCtx prob M (defaultVarEnv M) vmap
            (nvAndSort.toNat % 2 ^ 32)) h) →
      Q (rc, ()) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var p.fst, Arg.var lenBv, ())) fun p1 =>
      .jnz (Arg.var p1.fst)
        (.let_ (Op.mk (.add i64) (Arg.var poBv, Arg.var p.fst, ())) fun p2 =>
        .let_ (Op.mk (.mul i64) (Arg.var p2.fst, Arg.imm 4, ())) fun p3 =>
        .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p3.fst, ())) fun p4 =>
        .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
          (Arg.var st.probPtr, Arg.var p4.fst, ()) fun p5 =>
        .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_match_lfk_atom"
          (Arg.var st.probPtr, Arg.var p5.fst,
            Arg.var (1#64 ||| ((nvAndSort >>> (32 : BitVec 64)) <<< (1 : BitVec 64)) |||
              ((nvAndSort &&& 0xFFFFFFFF#64) <<< (32 : BitVec 64))),
            Arg.var vmapPtr, Arg.var hypPtr, Arg.var scratchPtr, ()) fun p6 =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p6.fst, Arg.imm 1, ())) fun p7 =>
        .jnz (Arg.var p7.fst) (.ret (Arg.imm 1, ()))
          (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p8 =>
          .jump Js.fst (Arg.var p8.fst, ())))
        (.ret (Arg.imm 0, ()))) .nil)
      (fun Js => .jump Js.fst (Arg.imm 0, ()))) mlO1 := by
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hpoolB := hpv.pool_bound
  have hnvBv := bv64_and_u32_toNat nvAndSort; have hasBv := bv64_shr32_toNat nvAndSort
  have htagNeg := bv64_tag_pack_neg hasBv hnvBv hasLe hnvLe
  let JMem := fun m' =>
    (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region scratchPtr (8 * (nvAndSort.toNat % 2 ^ 32) + 1024) ⋆ R) m'
  refine wp_loop_inv (ts := [i64]) (fun (k, ()) ml => k.toNat ≤ nc.a1.toNat ∧ JMem ml)
    (fun (k, ()) _ => nc.a1.toNat - k.toNat)
    (by rintro Jk hJk; simp only [wp]; exact hJk (0#64, ()) mlO1 ⟨Nat.zero_le _, hmO1⟩) ?_
  rintro Jk ⟨k, ⟨⟩⟩ mlK ⟨hkLe, hmK⟩ ihK
  try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hkLt => ?_) (fun _ => by
    simp only [wp]; exact hQ 0#64 mlK (Or.inl rfl) hmK (fun hc => absurd hc (by decide)))
  dsimp only at hkLt; change k.toNat < lenBv.toNat at hkLt
  have hkLt' : k.toNat < nc.a1.toNat := by omega
  have hpk := hpv.pool_get (nc.a0.toNat + k.toNat) (by omega)
  have hpbMemK : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region scratchPtr (8 * (nvAndSort.toNat % 2 ^ 32) + 1024) ⋆ R)) mlK := by
    dsimp only [JMem] at hmK; framecalc using hmK
  have hpO := bv64_add_add_mul4_toNat_fast (b := poolOff) (p := poBv) (k := k)
    (by change poolOff.toNat + 4 * (poBv.toNat + k.toNat) < 2 ^ 64; rw [hpoEq, hpoE]; omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hpbMemK hplen60
        (by change (poolOff + (poBv + k) * 4#64).toNat + 4 ≤ _; rw [hpO]; omega) ?_
      have hlkR := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (poBv + k) * 4#64)
        (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k.toNat)) (by rw [hpO]; omega)
      generalize hglk : rd32Bv64 probBytes (poolOff + (poBv + k) * 4).toNat = lkBv
      change (rd32Bv64 probBytes (poolOff + (poBv + k) * 4).toNat).toNat = _ at hlkR
      rw [hglk] at hlkR; clear hglk
      have hlkLt : lkBv.toNat < prob.nodes.size := by
        have hlt := pooled_child_lt hwf hcurLt hnc harP (by rw [hoOr]; decide)
          (by rw [hoOr]; decide) hpb hkLt' hpk
        omega
      have hmM : (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
          region scratchPtr (8 * (nvAndSort.toNat % 2 ^ 32) + 1024) ⋆
          (SundanceStateAt st.workPtr st ⋆
            bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
            array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R)) mlK := by
        dsimp only [JMem] at hmK; framecalc using hmK
      refine wp_match_lfk_atom_at hMatch hmM hprob hwf htyp htagNeg.1 htagNeg.2.1 htagNeg.2.2
        hnvPos hnvLe hvmLen hhLen8 hhLen60 hhLenEq hntLt hhDec hlkLt hvmapOk
        fun rcK mlK1 _ hmK1 hokK => ?_
      have hmK1' : JMem mlK1 := by dsimp only [JMem]; framecalc using hmK1
      refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => ?_)
      · simp only [wp]
        refine hQ 1#64 mlK1 (Or.inr rfl) hmK1' fun _ M _ _ hncM => ?_
        have hk := hokK hrc1 M (defaultVarEnv M)
        simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hk
        exact hk (justify_lfk_or_pooled_not hwf htyp M hpv.nNodes_lt hcurLt hnc hoOr harP hkLt'
          hpk hlkR hlkLt (hcurNot M hncM))
      · sym =>
          fsteps_nogrp
          · tactic =>
              have hkn := bv64_toNat_add_one (x := k) (by omega)
              change nc.a1.toNat - (k + 1#64).toNat < nc.a1.toNat - k.toNat; omega
          · tactic =>
              have hkn := bv64_toNat_add_one (x := k) (by omega)
              exact ⟨by change (k + 1#64).toNat ≤ _; omega, hmK1'⟩

private theorem wp_justify_lfk_read_hdr {Γ : Env} {Q : Post [i64]} {X : XPost} {mem : Mem 64}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {stepIdx : Nat} {step : DecodedStep}
    {soff : BitVec 64} {Rpb Rcp : Mem 64 → Prop}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hpv : ProbWireView probBytes prob) (hcv : CertWireView certBytes cert)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hwEnd : stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 +
      step.hdr.nPrem.toNat + step.hdr.nArg.toNat ≤ cert.hdr.stepWords.toNat)
    (hconclW : step.hdr.concl = rd32Bs certBytes (cert.hdr.layout.stepOff +
      (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 1) * 4))
    (hnpW : step.hdr.nPrem = rd32Bs certBytes (cert.hdr.layout.stepOff +
      (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 2) * 4))
    (hpbMem : (bytes st.probPtr probBytes ⋆ Rpb) mem)
    (hcpMem : (bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ Rcp) mem)
    (hk : ∀ nodeOff poolOff conclBv npBv : BitVec 64,
      nodeOff.toNat = prob.hdr.layout.nodeOff → poolOff.toNat = prob.hdr.layout.poolOff →
      conclBv.toNat = step.hdr.concl.toNat → npBv.toNat = step.hdr.nPrem.toNat →
      wp Γ Q X (k (nodeOff, ()) (poolOff, ()) (conclBv, ()) (npBv, ())) mem) :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
        (Arg.var st.probPtr, Arg.imm 2, ()) fun p0 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
        (Arg.var st.probPtr, Arg.imm 3, ()) fun p1 =>
       .let_ (Op.mk (.add i64) (Arg.var soff, Arg.imm 4, ())) fun p2 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var st.certPtr, Arg.var p2.fst, ()) fun p3 =>
       .let_ (Op.mk (.add i64) (Arg.var soff, Arg.imm 8, ())) fun p4 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var st.certPtr, Arg.var p4.fst, ()) fun p5 =>
       k p0 p1 p3 p5) mem := by
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound
  have hauxLe : cert.hdr.layout.auxOff ≤ certBytes.length := by have := hcv.aux_bound; omega
  have hcpLen : (certBytes.take cert.hdr.layout.auxOff).length = cert.hdr.layout.auxOff :=
    List.length_take_of_le hauxLe
  have hcpLen60 : (certBytes.take cert.hdr.layout.auxOff).length < 2 ^ 60 := by
    have := hcv.len_lt; omega
  have hstepOffAux : cert.hdr.layout.stepOff + 4 * cert.hdr.stepWords.toNat ≤
      cert.hdr.layout.auxOff := by have := (certLayout_bounds cert.hdr).2.2.2.2.2.2.1; omega
  have hso4 : (soff + 4#64).toNat = soff.toNat + 4 := by
    rw [BitVec.toNat_add]; change (soff.toNat + 4) % 2 ^ 64 = _; omega
  have hso8 : (soff + 8#64).toNat = soff.toNat + 8 := by
    rw [BitVec.toNat_add]; change (soff.toNat + 8) % 2 ^ 64 = _; omega
  sym =>
    ftactic =>
      refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
      refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hcpMem hcpLen60
        (by change (soff + 4#64).toNat + 4 ≤ _; rw [hso4, hcpLen]; omega) ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hcpMem hcpLen60
        (by change (soff + 8#64).toNat + 4 ≤ _; rw [hso8, hcpLen]; omega) ?_
      refine hk _ _ _ _
        (probSecOff_bv64_toNat hph (2 : BitVec 64) (by change prob.hdr.layout.nodeOff < _; omega))
        (probSecOff_bv64_toNat hph (3 : BitVec 64) (by change prob.hdr.layout.poolOff < _; omega))
        ?_ ?_
      · change (rd32Bv64 (certBytes.take cert.hdr.layout.auxOff) (soff + 4#64).toNat).toNat = _
        rw [hso4, rd32Bv64_toNat, rd32Bs_take_eq (by omega), hsoffEq,
          show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff
            stepIdx + 4 = cert.hdr.layout.stepOff + (stepWordOff certBytes
              cert.hdr.layout.stepOff stepIdx + 1) * 4 by omega, ← hconclW]
      · change (rd32Bv64 (certBytes.take cert.hdr.layout.auxOff) (soff + 8#64).toNat).toNat = _
        rw [hso8, rd32Bv64_toNat, rd32Bs_take_eq (by omega), hsoffEq,
          show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff
            stepIdx + 8 = cert.hdr.layout.stepOff + (stepWordOff certBytes
              cert.hdr.layout.stepOff stepIdx + 2) * 4 by omega, ← hnpW]

theorem sc_justify_lfk_hyp_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hMatch : Γ.Has "sc_match_lfk_atom" scMatchLfkAtomSpec) :
    ∀ xs m Q X, scJustifyLfkHypSpec xs m Q X →
      Func.wp Γ sc_justify_lfk_hyp_body xs m Q X := by
  rintro ⟨statePtr, soff, vmapPtr, nvAndSort, hypPtr, scratchPtr, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, vmapBytes, hypBytes, factTerms, stepIdx, step, h, R,
     hstPtr, hprob, hwf, htyp, hcert, hcdag, hnpn, hcs, hstepAt, hconclLt, hftLen, hsoffEq,
     hnvPos, hnvLe, hasLe, hvmLen, hhLen8, hhLen60, hhLenEq, hntLt, hhDec, hvmapOk, hm, hQ⟩
  subst hstPtr
  unfold Func.wp sc_justify_lfk_hyp_body
  have hpv := ProbWireView.of_decode hprob
  have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound
  have hauxLe : cert.hdr.layout.auxOff ≤ certBytes.length := by have := hcv.aux_bound; omega
  have hcpLen : (certBytes.take cert.hdr.layout.auxOff).length = cert.hdr.layout.auxOff :=
    List.length_take_of_le hauxLe
  have hcpLen60 : (certBytes.take cert.hdr.layout.auxOff).length < 2 ^ 60 := by
    have := hcv.len_lt; omega
  have hstepIdx : stepIdx < cert.steps.size := by
    cases Nat.lt_or_ge stepIdx cert.steps.size with
    | inl hlt => exact hlt | inr hge => rw [Array.getElem?_eq_none hge] at hstepAt; cases hstepAt
  obtain ⟨step', hstepE, hwEnd, _, _, hconclW, hnpW, _, hpremSz, _, hpremW, _, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepIdx
  rw [hstepAt, Option.some.injEq] at hstepE; subst step'
  have hstepB := hcv.step_bound
  have hstepOffAux : cert.hdr.layout.stepOff + 4 * cert.hdr.stepWords.toNat ≤
      cert.hdr.layout.auxOff := by have := (certLayout_bounds cert.hdr).2.2.2.2.2.2.1; omega
  let nVars := nvAndSort.toNat % 2 ^ 32
  let arithSort := nvAndSort.toNat / 2 ^ 32
  let JMem := fun m' =>
    (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region scratchPtr (8 * nVars + 1024) ⋆ R) m'
  have hret0 : ∀ m', JMem m' → Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hJ2M : ∀ {m'}, JMem m' → (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      bytes hypPtr hypBytes ⋆ region scratchPtr (8 * nVars + 1024) ⋆
      (SundanceStateAt st.workPtr st ⋆ bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R)) m' := fun hm' => by
    dsimp only [JMem] at hm'; framecalc using hm'
  have hJ2P : ∀ {m'}, JMem m' → ∃ Rp, (bytes st.probPtr probBytes ⋆ Rp) m' := fun hm' => by
    dsimp only [JMem] at hm'; exact ⟨_, by framecalc using hm'⟩
  have hhbEx : ∃ Rh, (bytes hypPtr hypBytes ⋆ Rh) mem := ⟨_, by framecalc using hm⟩
  obtain ⟨Rh, hhbMem⟩ := hhbEx
  sym =>
    ftactic =>
      refine wp_rd64_imm hRd64 hhbMem hhLen60 (by change 0 + 8 ≤ _; omega) ?_
      have hh0R := rd64Bv64_eq_rd64Bs_of_off hypBytes (0 : BitVec 64) 0 rfl
      generalize hgh0 : rd64Bv64 hypBytes (0 : BitVec 64).toNat = hhdr0
      rw [hgh0] at hh0R; clear hgh0
      refine wp_join_grp_mem (fun _ => True) ?_ ?_
    · -- After constant tautology check: load state, check premises, then check concl OR chain
      ftactic =>
        rintro ⟨⟩ _
        clear hhbMem Rh
        obtain ⟨Rst, hmC⟩ := sundanceStateAt_cells (m := mem) (by framecalc using hm)
        obtain ⟨Rpb, hpbMem⟩ := hJ2P hm
        have hcpEx : ∃ Rcp, (bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ Rcp) mem :=
          ⟨_, by framecalc using hm⟩
        obtain ⟨Rcp, hcpMem⟩ := hcpEx
      fsteps_nogrp
      ftactic =>
        refine wp_justify_lfk_read_hdr hProbSec hRd32 hpv hcv hsoffEq hwEnd hconclW hnpW hpbMem
          hcpMem fun nodeOff poolOff conclBv npBv hnoEq hpoEq hconclE hnpE => ?_
      fsteps_nogrp
      ftactic =>
        have hnvBv : (nvAndSort &&& 0xFFFFFFFF#64).toNat = nVars := bv64_and_u32_toNat nvAndSort
        have hasBv : (nvAndSort >>> (32 : BitVec 64)).toNat = arithSort :=
          bv64_shr32_toNat nvAndSort
        -- Premise loop `p = 0 .. np - 1`
        refine wp_loop_inv (ts := [i64])
          (JustifyLfkPremInv st cert probBytes certBytes vmapBytes hypBytes factTerms
            vmapPtr hypPtr scratchPtr nVars step.hdr.nPrem.toNat R)
          (fun (p, ()) _ => step.hdr.nPrem.toNat - p.toNat) ?_ ?_
      · ftactic => rintro Jp hJp; simp only [wp]
        exact hJp (0#64, ()) mem ⟨Nat.zero_le _, hm⟩
      · ftactic =>
          rintro Jp ⟨p, ⟨⟩⟩ mlP ⟨hpLe, hmP⟩ ihP
          try dsimp only [Blocks.get]
          refine wp_let_cmp_ult_split (fun hpLt => ?_) (fun hpGe => ?_)
        · tactic =>
            have hpLt' : p.toNat < step.hdr.nPrem.toNat := by omega
            have hpo : (soff + (4#64 + p) * 4#64).toNat = soff.toNat + 4 * (4 + p.toNat) := by
              bv_omega
            have hcpP : ∃ Rcp',
                (bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ Rcp') mlP :=
              ⟨_, by framecalc using hmP⟩
            obtain ⟨Rcp', hcpMemP⟩ := hcpP
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_rd32_at hRd32 hcpMemP hcpLen60
                  (by change (soff + (4#64 + p) * 4#64).toNat + 4 ≤ _
                      rw [hpo, hcpLen]; omega) ?_
                have hpidW := hpremW p.toNat hpLt'
                have hpidE : (rd32Bv64 (certBytes.take cert.hdr.layout.auxOff)
                    (soff + (4#64 + p) * 4#64).toNat).toNat =
                    (step.prems[p.toNat]'(by omega)).toNat := by
                  rw [hpo, rd32Bv64_toNat, rd32Bs_take_eq (by omega), hsoffEq,
                    show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes
                      cert.hdr.layout.stepOff stepIdx + 4 * (4 + p.toNat) =
                      cert.hdr.layout.stepOff + (stepWordOff certBytes cert.hdr.layout.stepOff
                        stepIdx + 4 + p.toNat) * 4 by omega]
                  rw [Array.getElem?_eq_getElem (by omega : p.toNat < step.prems.size),
                    Option.some.injEq] at hpidW
                  rw [hpidW]
                generalize hgpid : rd32Bv64 (certBytes.take cert.hdr.layout.auxOff)
                  (soff + (4 + p) * 4).toNat = pidBv
                change (rd32Bv64 (certBytes.take cert.hdr.layout.auxOff)
                  (soff + (4 + p) * 4).toNat).toNat = _ at hpidE
                rw [hgpid] at hpidE; clear hgpid
                have hpidLt : pidBv.toNat < stepIdx := by
                  have hmem : step.prems[p.toNat]'(by omega) ∈ step.prems.toList :=
                    Array.mem_toList_iff.mpr (Array.getElem_mem _)
                  have := (hcdag.2.2.1 stepIdx hstepIdx step hstepAt).2.2 _ hmem; omega
                have hftLt : pidBv.toNat < factTerms.length := by omega
                have hstLt30 := hcv.steps_size_lt
              fsteps_nogrp
              ftactic =>
                have hfi : (pidBv * 4#64).toNat / 4 = pidBv.toNat := by
                  rw [bv64_mul4_toNat_fast (by omega)]; omega
                refine wp_join_grp (fun _ m' => JMem m') ?_ ?_
              · ftactic => rintro ⟨⟩ m' hm'
                fsteps_nogrp
                · tactic =>
                    have hpn : (p + 1#64).toNat = p.toNat + 1 := bv64_toNat_add_one (by omega)
                    change step.hdr.nPrem.toNat - (p + 1#64).toNat <
                      step.hdr.nPrem.toNat - p.toNat; omega
                · tactic =>
                    have hpn : (p + 1#64).toNat = p.toNat + 1 := bv64_toNat_add_one (by omega)
                    exact ⟨by change (p + 1#64).toNat ≤ _; omega, hm'⟩
              · tactic =>
                  rintro Jf hJf
                  have htagPos := bv64_tag_pack_pos hasBv hnvBv hasLe hnvLe
                  refine wp_let_cmp_ne_imm_split (fun hneNone => ?_)
                    (fun _ => by simp only [wp]; exact hJf () mlP hmP)
                  obtain ⟨Rst', hmCP⟩ := sundanceStateAt_cells (m := mlP) (by framecalc using hmP)
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic => try exact hmP
                    ftactic =>
                      clear hmCP Rst'
                      have hftLtN : (BitVec.setWidth 64
                          (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat <
                          prob.nodes.size := by
                        have hlt :
                            (factTerms[pidBv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega)).toNat %
                            2 ^ 64 < st.nProbNodes.toNat := by assumption
                        have heqIdx : (pidBv * 4#64).toNat / 4 =
                            pidBv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 := by
                          rw [BitVec.toNat_mul]; rfl
                        simp only [BitVec.toNat_setWidth, heqIdx]; omega
                      refine wp_match_lfk_atom_at hMatch (hJ2M hmP) hprob hwf htyp htagPos.1
                        htagPos.2.1 htagPos.2.2 hnvPos hnvLe hvmLen hhLen8 hhLen60 hhLenEq hntLt
                        hhDec hftLtN hvmapOk fun rc m' h01 hm' hok => ?_
                      have hmP' : JMem m' := by dsimp only [JMem]; framecalc using hm'
                      refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_)
                        (fun _ => by simp only [wp]; exact hJf () m' hmP')
                      simp only [wp]
                      refine hQ 1#64 m' (Or.inr rfl) hmP' fun _ M _ hFacts _ => ?_
                      have hok' := hok hrc1 M (defaultVarEnv M)
                      simp only [↓reduceIte] at hok'
                      exact hok' (justify_lfk_prem_holds hpidLt hftLt hfi hneNone hftLtN hFacts)
        · tactic =>
            -- Conclusion OR-chain loop `budget = 1024`
            clear hcpMem hpbMem Rpb Rcp
            have htagNeg := bv64_tag_pack_neg hasBv hnvBv hasLe hnvLe
            refine wp_loop_inv (ts := [i64, i64])
              (JustifyLfkOrInv st prob cert probBytes certBytes vmapBytes hypBytes factTerms
                vmapPtr hypPtr scratchPtr nVars step.hdr.concl R)
              (fun (_, b, ()) _ => b.toNat) ?_ ?_
            · rintro Jo hJo; simp only [wp]
              refine hJo (conclBv, 1024#64, ()) mlP ⟨by omega, hmP, fun M hnc => ?_⟩
              have hcU : UInt32.ofNat conclBv.toNat = step.hdr.concl :=
                u32_eq_of_toNat (by rw [u32_ofNat_toNat (by have := hpv.nNodes_lt; omega), hconclE])
              rwa [hcU]
            · rintro Jo ⟨cur, budget, ⟨⟩⟩ mlO ⟨hcurLt, hmO, hcurNot⟩ ihO
              try dsimp only [Blocks.get]
              refine wp_let_cmp_ugt_imm_split (fun hbPos => ?_)
                (fun _ => by simp only [wp]; exact hret0 mlO hmO)
              have hbPos' : 0 < budget.toNat := by
                change (0#64).toNat < budget.toNat at hbPos; change 0 < budget.toNat at hbPos
                exact hbPos
              have hb1 : (budget - 1#64).toNat = budget.toNat - 1 := by
                rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + budget.toNat) % 2 ^ 64 = _; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  have htagN := bv64_tag_pack_neg hasBv hnvBv hasLe hnvLe
                  refine wp_match_lfk_atom_at hMatch (hJ2M hmO) hprob hwf htyp htagN.1 htagN.2.1
                    htagN.2.2 hnvPos hnvLe hvmLen hhLen8 hhLen60 hhLenEq hntLt hhDec hcurLt
                    hvmapOk fun rcC mlO1 h01 hm1 hokC => ?_
                  have hmO1 : JMem mlO1 := by dsimp only [JMem]; framecalc using hm1
                  refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => ?_)
                  · simp only [wp]
                    refine hQ 1#64 mlO1 (Or.inr rfl) hmO1 fun _ M _ _ hnc => ?_
                    have hk := hokC hrc1 M (defaultVarEnv M)
                    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hk
                    exact hk (hcurNot M hnc)
                  · obtain ⟨nc, hnc, hnc0, hnc1, hncop, hncar, _⟩ := hpv.node_get cur.toNat hcurLt
                    obtain ⟨R1, hpbMem1⟩ := hJ2P hmO1
                    have hnr8 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := cur) (k := 8#64)
                      (by bv_omega)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_rd32_at hRd32 hpbMem1 hplen60
                          (by change (nodeOff + cur * 16#64 + 8#64).toNat + 4 ≤ _
                              rw [hnr8]; change _ + _ + 8 + 4 ≤ _; omega) ?_
                        have hopE := rd32Bv64_u16_of_off (nodeOff + cur * 16#64 + 8#64)
                          (by rw [hnr8]; change _ + _ + 8 = _; omega) hncop
                        have harE := rd32Bv64_hi16_u16_of_off (nodeOff + cur * 16#64 + 8#64)
                          (by rw [hnr8]; change _ + _ + 8 = _; omega) hncar
                        generalize hgw : rd32Bv64 probBytes (nodeOff + cur * 16 + 8).toNat = w2Bv
                        change (rd32Bv64 probBytes
                          (nodeOff + cur * 16 + 8).toNat &&& 65535#64).toNat = _ at hopE
                        change (rd32Bv64 probBytes
                          (nodeOff + cur * 16 + 8).toNat >>> (16 : BitVec 64)).toNat = _ at harE
                        rw [hgw] at hopE harE; clear hgw
                      fsteps_nogrp
                      all_goals ftactic => try exact hret0 mlO1 hmO1
                      · -- inline2 OR
                        ftactic =>
                          have hoOr : nc.op = NodeOp.or.toUInt16 :=
                            u16_eq_of_toNat (by
                              have h10 : w2Bv &&& 65535#64 = 10#64 := by assumption
                              rw [← hopE, h10]; rfl)
                          have har2 : nc.ar = .inline2 :=
                            (arityCode_eq_of_u16_eq (by
                              have h2 : w2Bv >>> (16 : BitVec 64) = 2#64 := by assumption
                              rw [← harE, h2]; rfl)).2.1 rfl
                          have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hcurLt hnc har2
                          have hnr0 := bv64_add_mul16_toNat_fast (b := nodeOff) (i := cur)
                            (by bv_omega)
                          refine wp_rd32_at hRd32 hpbMem1 hplen60
                            (by change (nodeOff + cur * 16#64).toNat + 4 ≤ _
                                rw [hnr0]; omega) ?_
                          have hl0E := rd32Bv64_u32_of_off (nodeOff + cur * 16#64)
                            (by rw [hnr0]; omega) hnc0
                          generalize hgl0 : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = l0Bv
                          change (rd32Bv64 probBytes (nodeOff + cur * 16).toNat).toNat = _ at hl0E
                          rw [hgl0] at hl0E; clear hgl0
                          refine wp_match_lfk_atom_at hMatch (hJ2M hmO1) hprob hwf htyp htagNeg.1
                            htagNeg.2.1 htagNeg.2.2 hnvPos hnvLe hvmLen hhLen8 hhLen60 hhLenEq
                            hntLt hhDec (by rw [hl0E]; omega) hvmapOk
                            fun rc0 mlO2 h01 hm2 hok0 => ?_
                          have hmO2 : JMem mlO2 := by dsimp only [JMem]; framecalc using hm2
                          refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => ?_)
                          · simp only [wp]
                            refine hQ 1#64 mlO2 (Or.inr rfl) hmO2 fun _ M _ _ hncM => ?_
                            have ha1B : (BitVec.ofNat 64 nc.a1.toNat).toNat = nc.a1.toNat := by
                              rw [BitVec.toNat_ofNat]
                              exact Nat.mod_eq_of_lt (Nat.lt_trans nc.a1.toBitVec.isLt (by decide))
                            have hnl0 := (justify_lfk_or_inline2_not
                              (l1Bv := BitVec.ofNat 64 nc.a1.toNat) hwf htyp M hpv.nNodes_lt
                              hcurLt hnc hoOr har2 hl0E ha1B (hcurNot M hncM)).1
                            have hk := hok0 hrc1 M (defaultVarEnv M)
                            simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hk
                            exact hk hnl0
                          · obtain ⟨R2, hpbMem2⟩ := hJ2P hmO2
                            have hnr4 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := cur)
                              (k := 4#64) (by bv_omega)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_rd32_at hRd32 hpbMem2 hplen60
                                  (by change (nodeOff + cur * 16#64 + 4#64).toNat + 4 ≤ _
                                      rw [hnr4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
                                have hl1E := rd32Bv64_u32_of_off (nodeOff + cur * 16#64 + 4#64)
                                  (by rw [hnr4]; change _ + _ + 4 = _; omega) hnc1
                                generalize hgl1 :
                                  rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat = l1Bv
                                change (rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat).toNat = _
                                  at hl1E
                                rw [hgl1] at hl1E; clear hgl1
                              fsteps_nogrp
                              · tactic => change (budget - 1#64).toNat < budget.toNat; omega
                              · tactic =>
                                  exact ⟨by rw [hl1E]; omega, hmO2, fun M hncM =>
                                    (justify_lfk_or_inline2_not hwf htyp M hpv.nNodes_lt hcurLt
                                      hnc hoOr har2 hl0E hl1E (hcurNot M hncM)).2⟩
                      · -- pooled OR
                        ftactic =>
                          have hoOr : nc.op = NodeOp.or.toUInt16 :=
                            u16_eq_of_toNat (by
                              have h10 : w2Bv &&& 65535#64 = 10#64 := by assumption
                              rw [← hopE, h10]; rfl)
                          have harP : nc.ar = .pooled :=
                            (arityCode_eq_of_u16_eq (by
                              have h3 : w2Bv >>> (16 : BitVec 64) = 3#64 := by assumption
                              rw [← harE, h3]; rfl)).2.2.1 rfl
                          have hpb := pool_bound_of_typed_pooled htyp hcurLt hnc harP
                          have hnr0 := bv64_add_mul16_toNat_fast (b := nodeOff) (i := cur)
                            (by bv_omega)
                          have hnr4 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := cur)
                            (k := 4#64) (by bv_omega)
                          refine wp_rd32_at hRd32 hpbMem1 hplen60
                            (by change (nodeOff + cur * 16#64).toNat + 4 ≤ _
                                rw [hnr0]; omega) ?_
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_rd32_at hRd32 hpbMem1 hplen60
                                (by change (nodeOff + cur * 16#64 + 4#64).toNat + 4 ≤ _
                                    rw [hnr4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
                              have hpoE := rd32Bv64_u32_of_off (nodeOff + cur * 16#64)
                                (by rw [hnr0]; omega) hnc0
                              have hlnE := rd32Bv64_u32_of_off (nodeOff + cur * 16#64 + 4#64)
                                (by rw [hnr4]; change _ + _ + 4 = _; omega) hnc1
                              generalize hgpo : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = poBv
                              generalize hgln : rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat =
                                lenBv
                              change (rd32Bv64 probBytes (nodeOff + cur * 16).toNat).toNat = _
                                at hpoE
                              change (rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat).toNat = _
                                at hlnE
                              rw [hgpo] at hpoE; rw [hgln] at hlnE; clear hgpo hgln
                              exact wp_justify_lfk_pooled_or hRd32 hMatch hprob hwf htyp hnvPos
                                hnvLe hasLe hvmLen hhLen8 hhLen60 hhLenEq hntLt hhDec hvmapOk
                                hpoEq hcurLt hnc hoOr harP hpb hpoE hlnE hmO1 hcurNot hQ
    · -- Constant tautology check: `if ((hhdr0 & 0xFF) == 1 && (hhdr0 >> 8) == 1)`
      ftactic => rintro Jc0 hJc0
      fsteps_nogrp
      all_goals ftactic => try exact trivial
      ftactic =>
        have h1 : hhdr0 &&& 255#64 = 1#64 := by assumption
        have h2 : hhdr0 >>> (8 : BitVec 64) = 1#64 := by assumption
        have hnt1 : (rd64Bs hypBytes 0).toNat / 256 = 1 := by
          have : (hhdr0 >>> (8 : BitVec 64)).toNat = 1 := by rw [h2]; rfl
          rw [bv64_shr8_toNat, hh0R] at this; exact this
        have hhLen24 : hypBytes.length = 24 := by
          rw [hhLenEq, Nat.mod_eq_of_lt hntLt, hnt1]
        refine wp_rd64_imm hRd64 hhbMem hhLen60 (by change 8 + 8 ≤ _; omega) ?_
        refine wp_rd64_imm hRd64 hhbMem hhLen60 (by change 16 + 8 ≤ _; omega) ?_
        have htvR := rd64Bv64_eq_rd64Bs_of_off hypBytes (8 : BitVec 64) 8 rfl
        have htcR := rd64Bv64_eq_rd64Bs_of_off hypBytes (16 : BitVec 64) 16 rfl
        generalize hgtv : rd64Bv64 hypBytes (8 : BitVec 64).toNat = tv0Bv
        generalize hgtc : rd64Bv64 hypBytes (16 : BitVec 64).toNat = tc0Bv
        rw [hgtv] at htvR; rw [hgtc] at htcR; clear hgtv hgtc
      fsteps_nogrp
      all_goals ftactic => try exact trivial
      tactic =>
        exact hQ 1#64 mem (Or.inr rfl) hm fun _ M _ _ _ =>
          justify_lfk_const_taut_ok hh0R htvR htcR hntLt hhDec h1 h2
            (by assumption) (by assumption) M

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
