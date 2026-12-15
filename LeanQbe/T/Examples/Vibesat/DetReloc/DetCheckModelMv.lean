/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.DetSeededWP
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
import LeanQbe.T.Logic.Bytes

/-!
# Model-Checker `mv` Bound Adapter (`Vibesat.DetReloc.DetCheckModelMv`)

Strengthens `Kissat.DetReloc.detCheckModelSpec ρ₁` with `(r = 1#64 → d'.mv.toNat ≤ mv_max_v.toNat)`
so Vibesat can bound `extractSolverModel` offsets (`2 * mv`) strictly within the Kissat portion
of a carved work buffer (`≤ if carve then vibesatWasmMemOff wlen else wlen`) without modifying any
upstream `Kissat` file. Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Src.Dimacs
open LeanQbe.T.Examples.Kissat.Proofs.Dimacs
open LeanQbe.T.Examples.Kissat.DetReloc

local fc_simp_set! wpU := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_and_eq, wp_let_shl_eq,
  wp_let_lshr_eq, wp_let_ashr_eq, wp_let_cmp_eq, wp_let_sext_eq, wp_let_zext_eq, wp_let_trunc_eq,
  wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret, OpCode.eq, OpCode.ne, OpCode.ult,
  OpCode.ule, OpCode.ugt, OpCode.uge, OpCode.slt, OpCode.sle, OpCode.sgt, OpCode.sge, vals_nil,
  vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there, evalBits_eq_beq,
  evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq,
  evalBits_slt_eq, evalBits_sle_eq, evalBits_sgt_eq, evalBits_sge_eq, lift1, lift2, liftCmp,
  shl_three, bne, cast_eq, ite_self, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  FC.Wnf.not_bool_eq_true, FC.Wnf.not_bool_eq_false, FC.Wnf.beq_bv_eq_true, FC.Wnf.beq_bv_eq_false,
  true_and, and_true, false_implies, true_implies, decide_eq_true_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff]

/-- `detCheckModelSpec ρ₁` extended with the post-`kissat_parse_header` bound
`r = 1#64 → d'.mv.toNat ≤ mv_max_v.toNat`. -/
@[expose] public def detVibesatCheckModelSpec (ρ₁ : Placement) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, d_ptr, vals_ptr, mv_max_v, ()) m Q _ =>
    ∃ (d : KissatDimacs) (cnfBytes valsBytes : List UInt8) (R : Mem 64 → Prop),
      InRData ρ₁ vals_ptr valsBytes.length ∧
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      2 * mv_max_v.toNat ≤ valsBytes.length ∧
      valsBytes.length ≤ 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ Eq (d.At d_ptr) ⋆ bytes vals_ptr valsBytes ⋆ R) m ∧
      ∀ (r : BitVec 64) (d' : KissatDimacs) (m' : Mem 64),
        r = (if runKissatCheckModel cnfBytes valsBytes mv_max_v.toNat then 1#64 else 0#64) →
        (r = 1#64 → d'.mv.toNat ≤ mv_max_v.toNat) →
        (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At d_ptr) ⋆ bytes vals_ptr valsBytes ⋆ R) m' →
        Q (r, ()) m'

private theorem loadVal_dimacs_cur (d : KissatDimacs) (d_ptr : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (d.At d_ptr) ⋆ R) m) :
    loadVal m i64 (d_ptr + 16#64) = some d.cur := by
  have h1 := Mem.At_append_sep (d.toBytes.take 16) (d.toBytes.drop 16) d_ptr
    (by simp [KissatDimacs.toBytes_length])
  have h2 := Mem.At_append_sep ((d.toBytes.drop 16).take 8) ((d.toBytes.drop 16).drop 8)
    (d_ptr + 16#64) (by simp [KissatDimacs.toBytes_length])
  rw [List.take_append_drop,
    List.length_take_of_le (by rw [KissatDimacs.toBytes_length]; decide)] at h1
  rw [List.take_append_drop, KissatDimacs.slice_cur d] at h2
  rw [h1, h2] at hm
  exact loadVal_cell64 (by fperm [cell64] hm : (cell64 (d_ptr + 16#64) d.cur ⋆ _) m)

private theorem loadVal_dimacs_val (d : KissatDimacs) (d_ptr : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (d.At d_ptr) ⋆ R) m) :
    loadVal m i64 (d_ptr + 24#64) = some d.val := by
  have h1 := Mem.At_append_sep (d.toBytes.take 24) (d.toBytes.drop 24) d_ptr
    (by simp [KissatDimacs.toBytes_length])
  have h2 := Mem.At_append_sep ((d.toBytes.drop 24).take 8) ((d.toBytes.drop 24).drop 8)
    (d_ptr + 24#64) (by simp [KissatDimacs.toBytes_length])
  rw [List.take_append_drop,
    List.length_take_of_le (by rw [KissatDimacs.toBytes_length]; decide)] at h1
  rw [List.take_append_drop, KissatDimacs.slice_val d] at h2
  rw [h1, h2] at hm
  exact loadVal_cell64 (by fperm [cell64] hm : (cell64 (d_ptr + 24#64) d.val ⋆ _) m)

private theorem evalLitVals_eq_sgt (valsBytes : List UInt8) {l mv : Nat}
    (hl1 : l < 2 * mv) (hmv : mv < dimacsBound) (hvl : 2 * mv ≤ valsBytes.length)
    (hsign : BitVec.ofNat 64 l &&& 1#64 = 0#64) :
    let hvlt : 2 * litVar l < valsBytes.length := by
      have : 2 * litVar l ≤ l := by unfold litVar; omega
      omega
    evalLitVals valsBytes l =
      (0#32).slt ((BitVec.ofNat 8 (valsBytes[2 * litVar l]'hvlt).toNat).signExtend 32) := by
  intro hvlt
  let b : UInt8 := valsBytes[2 * litVar l]'hvlt
  have hl2 : l < 2 * dimacsBound := by omega
  have hls : litSign l = false := (bv_lit_sign_zero_iff hl2).mp hsign
  have hgd : valsBytes.getD (2 * litVar l) 0 = b := by
    simp only [List.getD, List.getElem?_eq_getElem hvlt, Option.getD_some, b]
  have hbv : b.toBitVec = BitVec.ofNat 8 b.toNat := BitVec.eq_of_toNat_eq (by simp)
  unfold evalLitVals
  rw [ite_eq_right (by simp [hls]), hgd, ← i8_sext32_sgt_zero, hbv]

private theorem evalLitVals_eq_slt (valsBytes : List UInt8) {l mv : Nat}
    (hl1 : l < 2 * mv) (hmv : mv < dimacsBound) (hvl : 2 * mv ≤ valsBytes.length)
    (hsign : ¬BitVec.ofNat 64 l &&& 1#64 = 0#64) :
    let hvlt : 2 * litVar l < valsBytes.length := by
      have : 2 * litVar l ≤ l := by unfold litVar; omega
      omega
    evalLitVals valsBytes l =
      ((BitVec.ofNat 8 (valsBytes[2 * litVar l]'hvlt).toNat).signExtend 32).slt 0#32 := by
  intro hvlt
  let b : UInt8 := valsBytes[2 * litVar l]'hvlt
  have hl2 : l < 2 * dimacsBound := by omega
  have hls : litSign l = true := Bool.eq_true_of_ne_false fun h =>
    hsign ((bv_lit_sign_zero_iff hl2).mpr h)
  have hgd : valsBytes.getD (2 * litVar l) 0 = b := by
    simp only [List.getD, List.getElem?_eq_getElem hvlt, Option.getD_some, b]
  have hbv : b.toBitVec = BitVec.ofNat 8 b.toNat := BitVec.eq_of_toNat_eq (by simp)
  unfold evalLitVals
  rw [ite_eq_left hls, hgd, ← i8_sext32_slt_zero, hbv]

private theorem sat_or_sgt (valsBytes : List UInt8) {l mv : Nat} (sat b : Bool)
    (hl1 : l < 2 * mv) (hmv : mv < dimacsBound) (hvl : 2 * mv ≤ valsBytes.length)
    (hsign : BitVec.ofNat 64 l &&& 1#64 = 0#64) (ld : BitVec 8)
    (hc : (BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0)).slt (BitVec.signExtend 32 ld) = b)
    (hld : ld = BitVec.ofNat 8 (valsBytes[2 * litVar l]'(by
      have : 2 * litVar l ≤ l := by unfold litVar; omega
      omega)).toNat) :
    (sat || b) = (sat || evalLitVals valsBytes l) := by
  subst hld
  rw [evalLitVals_eq_sgt valsBytes hl1 hmv hvl hsign]
  change (0#32).slt _ = b at hc
  rw [hc]

private theorem sat_or_slt (valsBytes : List UInt8) {l mv : Nat} (sat b : Bool)
    (hl1 : l < 2 * mv) (hmv : mv < dimacsBound) (hvl : 2 * mv ≤ valsBytes.length)
    (hsign : ¬BitVec.ofNat 64 l &&& 1#64 = 0#64) (ld : BitVec 8)
    (hc : (BitVec.signExtend 32 ld).slt (BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0)) = b)
    (hld : ld = BitVec.ofNat 8 (valsBytes[2 * litVar l]'(by
      have : 2 * litVar l ≤ l := by unfold litVar; omega
      omega)).toNat) :
    (sat || b) = (sat || evalLitVals valsBytes l) := by
  subst hld
  rw [evalLitVals_eq_slt valsBytes hl1 hmv hvl hsign]
  change (BitVec.signExtend 32 _).slt 0#32 = b at hc
  rw [hc]

/-- FrameCalc WP proof of `detVibesatCheckModelSpec ρ₁` over any environment satisfying the three
non-overridden DIMACS helpers (`kissat_parse_header`, `kissat_next_lit`, `kissat_skip_ws_comments`).
-/
public theorem detVibesatCheckModel_wp (Γ : Env) (ρ₁ : Placement)
    (hHdr : Γ.Has "kissat_parse_header" kissatParseHeaderSpec)
    (hNL : Γ.Has "kissat_next_lit" kissatNextLitSpec)
    (hSwc : Γ.Has "kissat_skip_ws_comments" kissatSkipWsCommentsSpec) :
    ∀ xs m Q X, detVibesatCheckModelSpec ρ₁ xs m Q X →
      Func.wp Γ kissat_check_model_body xs m Q X := by
  rintro ⟨cnf_ptr, cend, d_ptr, vals_ptr, mv_max_v, ⟨⟩⟩ m Q X
    ⟨d, bs, valsBytes, R, _, rfl, hbound, hmval, hvals_len, hm, hQ⟩
  unfold Func.wp kissat_check_model_body
  fsimp [wpU]
  c0_hcall hHdr
  · refine ⟨d, bs, bytes vals_ptr valsBytes ⋆ R, rfl, hbound, by fperm, ?_⟩
    cases hph : parseHeader bs with
    | none =>
      rw [show runKissatCheckModel bs valsBytes mv_max_v.toNat = false from by
        simp [runKissatCheckModel, hph]] at hQ
      intro d' m' hm'
      fsimp [wpU]
      refine hQ 0#64 d' m' rfl (fun h => absurd h (by decide)) ?_
      fperm hm'
    | some p =>
      rcases p with ⟨mv, nc, rest⟩
      intro j0 m0 hmv_b hnc_b hj0l hdrop0 hm0
      dsimp only
      let d0 : KissatDimacs :=
        { mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc,
          cur := cnf_ptr + BitVec.ofNat 64 j0, val := BitVec.ofNat 64 nc }
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hgt : mv_max_v.toNat < mv := by
              unfold dimacsBound at hmv_b; grind (instances := 0)
            rw [show runKissatCheckModel bs valsBytes mv_max_v.toNat = false from by
              simp [runKissatCheckModel, hph, hgt]] at hQ
            refine hQ 0#64 d0 m0 rfl (fun h => absurd h (by decide)) ?_
            fperm hm0
        · ftactic =>
            have hle : mv ≤ mv_max_v.toNat := by
              unfold dimacsBound at hmv_b; grind (instances := 0)
            have hrun :
                runKissatCheckModel bs valsBytes mv_max_v.toNat =
                  checkClausesVals mv valsBytes nc (bs.drop j0) := by
              simp [runKissatCheckModel, hph, Nat.not_lt_of_ge hle, hdrop0]
            rw [hrun] at hQ
            refine wp_loop_inv (ts := [i64])
              (fun (i_bv, ()) mL =>
                ∃ (k j : Nat) (curVal : BitVec 64),
                  k ≤ nc ∧ j ≤ bs.length ∧ i_bv = BitVec.ofNat 64 k ∧
                  checkClausesVals mv valsBytes nc (bs.drop j0) =
                    checkClausesVals mv valsBytes (nc - k) (bs.drop j) ∧
                  (bytes cnf_ptr bs ⋆
                    Eq ({ d0 with cur := cnf_ptr + BitVec.ofNat 64 j, val := curVal }.At
                      d_ptr) ⋆ bytes vals_ptr valsBytes ⋆ R) mL)
              (fun (i_bv, ()) _ => nc - i_bv.toNat)
              (fun Jouter hOuter => ?_)
              (fun Jouter (i_bv, ()) mL ⟨k, j, curVal, hk_le, hjl, hi_eq, hchk, hmL⟩ hOuter =>
                ?_)
            · exact hOuter (0#64, ()) m0 ⟨0, j0, d0.val, Nat.zero_le _, hj0l, rfl, by simp,
                by fperm hm0⟩
            ·
                  subst hi_eq
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hk_lt : k < nc := by
                          unfold dimacsBound at hnc_b
                          have hhc : k % 2 ^ 64 < nc % 2 ^ 64 := by assumption
                          omega
                        have hstep_chk :
                            checkClausesVals mv valsBytes nc (bs.drop j0) =
                              match checkClauseValsAux ((bs.drop j).length + 1)
                                mv valsBytes false (bs.drop j) with
                              | some (true, rest') =>
                                checkClausesVals mv valsBytes (nc - (k + 1)) rest'
                              | _ => false := by
                          rw [hchk, show nc - k = (nc - (k + 1)) + 1 from by omega]
                          rfl
                        refine wp_join_group (ts := [Ty.bool])
                          (fun (sat, ()) m_br =>
                            ∃ (j' : Nat) (curVal' : BitVec 64),
                              j' ≤ bs.length ∧
                              checkClausesVals mv valsBytes nc (bs.drop j0) =
                                (if sat then
                                  checkClausesVals mv valsBytes (nc - (k + 1)) (bs.drop j')
                                else false) ∧
                              (bytes cnf_ptr bs ⋆
                                Eq ({ d0 with
                                  cur := cnf_ptr + BitVec.ofNat 64 j',
                                  val := curVal' }.At d_ptr) ⋆
                                bytes vals_ptr valsBytes ⋆ R) m_br)
                          ?_ ?_
                        · rintro _ ⟨sat, ⟨⟩⟩ m_br ⟨j', curVal', hj'l, hbr, hm_br⟩
                          rw [Blocks.get_here]; dsimp only
                          cases sat with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                            rw [hbr] at hQ
                            sym =>
                              fsteps
                              ftactic =>
                                refine hQ 0#64
                                  { d0 with
                                    cur := cnf_ptr + BitVec.ofNat 64 j',
                                    val := curVal' } _ rfl (fun h => absurd h (by decide)) ?_
                                fperm hm_br
                          | true =>
                            simp only [↓reduceIte] at hbr
                            sym =>
                              fsteps
                              · ftactic =>
                                  unfold dimacsBound at hnc_b; grind (instances := 0)
                              · ftactic =>
                                  refine ⟨k + 1, j', curVal', by omega, hj'l, ?_, hbr, hm_br⟩
                                  bv_omega
                        · intro Jbreak hBreak
                          refine wp_loop_inv (ts := [Ty.bool])
                            (fun (sat, ()) mI =>
                              ∃ (j' : Nat) (curVal' : BitVec 64),
                                j ≤ j' ∧ j' ≤ bs.length ∧
                                checkClauseValsAux ((bs.drop j).length + 1)
                                  mv valsBytes false (bs.drop j) =
                                  checkClauseValsAux ((bs.drop j').length + 1)
                                    mv valsBytes sat (bs.drop j') ∧
                                (bytes cnf_ptr bs ⋆
                                  Eq ({ d0 with
                                    cur := cnf_ptr + BitVec.ofNat 64 j',
                                    val := curVal' }.At d_ptr) ⋆
                                  bytes vals_ptr valsBytes ⋆ R) mI)
                            (fun _ mI =>
                              ((cnf_ptr + BitVec.ofNat 64 bs.length) -
                                (loadVal mI i64 (d_ptr + 16#64)).getD 0#64).toNat)
                            (fun Jinner hInner => ?_)
                            (fun Jinner (sat, ()) mI ⟨j', curVal', hjj', hj'l, hic, hmI⟩ hInner =>
                              ?_)
                          · exact hInner (false, ()) mL ⟨j, curVal, Nat.le_refl _, hjl, rfl, hmL⟩
                          · rw [Blocks.get_here]; dsimp only
                            have hload_j' :
                                (loadVal mI i64 (d_ptr + 16#64)).getD 0#64 =
                                  cnf_ptr + BitVec.ofNat 64 j' := by
                              let dj : KissatDimacs :=
                                { d0 with
                                  cur := cnf_ptr + BitVec.ofNat 64 j',
                                  val := curVal' }
                              have hl := loadVal_dimacs_cur dj d_ptr
                                (bytes cnf_ptr bs ⋆ bytes vals_ptr valsBytes ⋆ R) mI
                                (by fperm)
                              rw [hl]; rfl
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                c0_hcall hNL
                                · refine ⟨{ d0 with
                                      cur := cnf_ptr + BitVec.ofNat 64 j',
                                      val := curVal' },
                                    cnf_ptr, bs, j', bytes vals_ptr valsBytes ⋆ R,
                                    rfl, rfl, hbound, hj'l, by fperm, ?_⟩
                                  have hcva :
                                      checkClauseValsAux ((bs.drop j').length + 1)
                                        mv valsBytes sat (bs.drop j') =
                                        match nextLitPure mv (bs.drop j') with
                                        | .err => none
                                        | .endClause rest' => some (sat, rest')
                                        | .lit l rest' =>
                                          checkClauseValsAux (bs.drop j').length
                                            mv valsBytes (sat || evalLitVals valsBytes l) rest' :=
                                    rfl
                                  have hmv_eq : d0.mv.toNat = mv := by
                                    unfold dimacsBound at hmv_b; dsimp only [d0]
                                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                  rw [hmv_eq]
                                  cases hn : nextLitPure mv (bs.drop j') with
                                  | err =>
                                    rw [hcva, hn] at hic; dsimp only at hic
                                    rw [hic] at hstep_chk
                                    rw [hstep_chk] at hQ
                                    intro cur' val' m' hm'
                                    fsimp [wpU]
                                    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                                    refine hQ 0#64
                                      { d0 with cur := cur', val := val' } m' rfl
                                      (fun h => absurd h (by decide)) ?_
                                    fperm hm'
                                  | endClause rest' =>
                                    rw [hcva, hn] at hic; dsimp only at hic
                                    rw [hic] at hstep_chk
                                    intro j'' m'' hjj'' hj''l hdrop'' hm''
                                    fsimp [wpU]
                                    refine ⟨fun h => absurd h (by decide), fun _ =>
                                      ⟨fun _ => hBreak (sat, ()) m'' ⟨j'', 0#64, hj''l,
                                        by cases sat <;> simp [hstep_chk, hdrop''],
                                        by fperm hm''⟩, fun h => absurd rfl h⟩⟩
                                  | lit l rest' =>
                                    rw [hcva, hn] at hic; dsimp only at hic
                                    intro j'' m'' hl1 hl2 hjj'' hj''l hdrop'' hm''
                                    fsimp [wpU]
                                    refine ⟨fun h => absurd h (by decide), fun _ =>
                                      ⟨fun h => absurd h (by decide), fun _ => ?_⟩⟩
                                    have hl2 : l < 2 * dimacsBound := by
                                      unfold dimacsBound at hmv_b; omega
                                    have hlv : 2 * litVar l ≤ l := by unfold litVar; omega
                                    have hvlt : 2 * litVar l < valsBytes.length := by omega
                                    have hm_d'' : (Eq ({ d0 with
                                        cur := cnf_ptr + BitVec.ofNat 64 j'',
                                        val := BitVec.ofNat 64 l }.At d_ptr) ⋆
                                        (bytes cnf_ptr bs ⋆ bytes vals_ptr valsBytes ⋆ R)) m'' := by
                                      fperm hm''
                                    have hm_v'' : (Eq (valsBytes.At vals_ptr) ⋆
                                        (bytes cnf_ptr bs ⋆
                                          Eq ({ d0 with
                                            cur := cnf_ptr + BitVec.ofNat 64 j'',
                                            val := BitVec.ofNat 64 l }.At d_ptr) ⋆ R)) m'' := by
                                      change (bytes vals_ptr valsBytes ⋆ _) m''
                                      fperm hm''
                                    have hsh1 :
                                        ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) = 1 :=
                                      rfl
                                    refine ⟨BitVec.ofNat 64 l,
                                      loadVal_dimacs_val _ _ _ m'' hm_d'', ?_⟩
                                    refine ⟨BitVec.ofNat 8 (valsBytes[2 * litVar l]'hvlt).toNat,
                                      ?_, ?_⟩
                                    · rw [hsh1, bv_lit_var_addr hl2]
                                      exact loadu8_At hvlt hvals_len hm_v''
                                    refine wp_join_group (ts := [Ty.bool])
                                      (fun (sat', ()) m_g =>
                                        sat' = (sat || evalLitVals valsBytes l) ∧ m_g = m'')
                                      ?_ ?_
                                    · rintro _ ⟨sat', ⟨⟩⟩ m_g ⟨rfl, rfl⟩
                                      rw [Blocks.get_here]
                                      refine hInner (sat || evalLitVals valsBytes l, ()) m_g ?_ ?_
                                      · let d'' : KissatDimacs :=
                                          { d0 with
                                            cur := cnf_ptr + BitVec.ofNat 64 j'',
                                            val := BitVec.ofNat 64 l }
                                        have hload_j'' :
                                            (loadVal m_g i64 (d_ptr + 16#64)).getD 0#64 =
                                              cnf_ptr + BitVec.ofNat 64 j'' := by
                                          have hl := loadVal_dimacs_cur d'' d_ptr
                                            (bytes cnf_ptr bs ⋆
                                              bytes vals_ptr valsBytes ⋆ R)
                                            m_g (by fperm hm'')
                                          rw [hl]; rfl
                                        rw [hload_j', hload_j'']
                                        have hadd_nat : ∀ x, x ≤ bs.length →
                                            (cnf_ptr + BitVec.ofNat 64 x).toNat =
                                              cnf_ptr.toNat + x := fun x hx => by
                                          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                            Nat.mod_eq_of_lt (by omega),
                                            Nat.mod_eq_of_lt (by omega)]
                                        have hle_j'' : cnf_ptr + BitVec.ofNat 64 j'' ≤
                                            cnf_ptr + BitVec.ofNat 64 bs.length := by
                                          rw [BitVec.le_def, hadd_nat j'' (by omega),
                                            hadd_nat bs.length (Nat.le_refl _)]
                                          omega
                                        have hle_j' : cnf_ptr + BitVec.ofNat 64 j' ≤
                                            cnf_ptr + BitVec.ofNat 64 bs.length := by
                                          rw [BitVec.le_def, hadd_nat j' hj'l,
                                            hadd_nat bs.length (Nat.le_refl _)]
                                          omega
                                        rw [BitVec.toNat_sub_of_le hle_j'',
                                          BitVec.toNat_sub_of_le hle_j',
                                          hadd_nat j'' (by omega), hadd_nat j' hj'l,
                                          hadd_nat bs.length (Nat.le_refl _)]
                                        omega
                                      · have hic' :
                                            checkClauseValsAux ((bs.drop j).length + 1)
                                              mv valsBytes false (bs.drop j) =
                                              checkClauseValsAux ((bs.drop j'').length + 1)
                                                mv valsBytes
                                                (sat || evalLitVals valsBytes l)
                                                (bs.drop j'') := by
                                          rw [hic, ← hdrop'']
                                          exact checkClauseValsAux_fuel_irrel
                                            (by simp only [List.length_drop]; omega)
                                            (by simp only [List.length_drop]; omega)
                                        refine ⟨j'', BitVec.ofNat 64 l, by omega, hj''l,
                                          hic', ?_⟩
                                        fperm hm''
                                    · intro Js hJs
                                      fsimp [wpU]
                                      refine ⟨fun hsign => ?_, fun hsign => ?_⟩
                                      · refine wp_join_group (ts := [Ty.bool])
                                          (fun (sat', ()) m_g =>
                                            sat' = (sat || evalLitVals valsBytes l) ∧
                                            m_g = m'')
                                          ?_ ?_
                                        · rintro _ ⟨sat', ⟨⟩⟩ m_g ⟨rfl, rfl⟩
                                          rw [Blocks.get_here]
                                          exact hJs _ _ ⟨rfl, rfl⟩
                                        · intro Js2 hJs2
                                          fsimp [wpU]
                                          refine ⟨fun hlt => hJs2 (true, ()) m''
                                              ⟨(Bool.or_true sat).symm.trans
                                                (sat_or_sgt valsBytes sat true hl1
                                                  hmv_b (by omega) hsign _ hlt rfl), rfl⟩,
                                            fun hlt => hJs2 (sat, ()) m''
                                              ⟨(Bool.or_false sat).symm.trans
                                                (sat_or_sgt valsBytes sat false hl1
                                                  hmv_b (by omega) hsign _ hlt rfl), rfl⟩⟩
                                      · refine wp_join_group (ts := [Ty.bool])
                                          (fun (sat', ()) m_g =>
                                            sat' = (sat || evalLitVals valsBytes l) ∧
                                            m_g = m'')
                                          ?_ ?_
                                        · rintro _ ⟨sat', ⟨⟩⟩ m_g ⟨rfl, rfl⟩
                                          rw [Blocks.get_here]
                                          exact hJs _ _ ⟨rfl, rfl⟩
                                        · intro Js2 hJs2
                                          fsimp [wpU]
                                          refine ⟨fun hlt => hJs2 (true, ()) m''
                                              ⟨(Bool.or_true sat).symm.trans
                                                (sat_or_slt valsBytes sat true hl1
                                                  hmv_b (by omega) hsign _ hlt rfl), rfl⟩,
                                            fun hlt => hJs2 (sat, ()) m''
                                              ⟨(Bool.or_false sat).symm.trans
                                                (sat_or_slt valsBytes sat false hl1
                                                  hmv_b (by omega) hsign _ hlt rfl), rfl⟩⟩
                    · ftactic =>
                        have hk_eq : k = nc := by
                          unfold dimacsBound at hnc_b
                          have hhc : ¬ k % 2 ^ 64 < nc % 2 ^ 64 := by assumption
                          omega
                        subst hk_eq
                        rw [Nat.sub_self, checkClausesVals] at hchk
                        c0_hcall hSwc
                        · refine ⟨cnf_ptr, bs, j,
                            Eq ({ d0 with
                              cur := cnf_ptr + BitVec.ofNat 64 j,
                              val := curVal }.At d_ptr) ⋆
                              bytes vals_ptr valsBytes ⋆ R,
                            rfl, rfl, hbound, hjl, by fperm, fun j_end hij' hj'l hdrop' => ?_⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt : j_end < bs.length := by
                                  have hne_bv :
                                      cnf_ptr + BitVec.ofNat 64 j_end ≠
                                        cnf_ptr + BitVec.ofNat 64 bs.length := by assumption
                                  exact Nat.lt_of_le_of_ne hj'l (fun heq => by
                                    subst heq; exact hne_bv rfl)
                                have hne : (skipWsComments (bs.drop j)).isEmpty = false := by
                                  rw [← hdrop', drop_eq_cons_of_lt hlt]; rfl
                                rw [hne] at hchk; rw [hchk] at hQ
                                refine hQ 0#64
                                  { d0 with
                                    cur := cnf_ptr + BitVec.ofNat 64 j_end,
                                    val := curVal } _ rfl (fun h => absurd h (by decide)) ?_
                                fperm
                            · ftactic =>
                                have heq : j_end = bs.length := by
                                  have heqbv :
                                      cnf_ptr + BitVec.ofNat 64 j_end =
                                        cnf_ptr + BitVec.ofNat 64 bs.length := by assumption
                                  have hn := congrArg BitVec.toNat heqbv
                                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt (by omega : j_end < 2 ^ 64),
                                    Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
                                    Nat.mod_eq_of_lt (by omega : cnf_ptr.toNat + j_end < 2 ^ 64),
                                    Nat.mod_eq_of_lt
                                      (by omega : cnf_ptr.toNat + bs.length < 2 ^ 64)] at hn
                                  omega
                                have hemp : (skipWsComments (bs.drop j)).isEmpty = true := by
                                  rw [← hdrop', heq, List.drop_length]; rfl
                                rw [hemp] at hchk; rw [hchk] at hQ
                                refine hQ 1#64
                                  { d0 with
                                    cur := cnf_ptr + BitVec.ofNat 64 j_end,
                                    val := curVal } _ rfl ?_ ?_
                                · intro _
                                  change (BitVec.ofNat 64 mv).toNat ≤ mv_max_v.toNat
                                  unfold dimacsBound at hmv_b
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                  exact hle
                                · fperm

end LeanQbe.T.Examples.Vibesat.DetReloc
