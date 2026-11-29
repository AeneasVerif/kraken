/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_check_model
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_parse_header
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_next_lit
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_ws_comments
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `kissat_check_model` (`Proofs.Dimacs.kissat_check_model`)
-/

set_option autoImplicit false
set_option framecalc.check false

public section

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Src.Dimacs

private theorem loadVal_dimacs_cur (d : KissatDimacs) (d_ptr : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (d.At d_ptr) ⋆ R) m) :
    loadVal m i64 (d_ptr + 16#64) = some d.cur := by
  have hcell : ∃ F : Mem 64 → Prop, (cell64 (d_ptr + 16#64) d.cur ⋆ F) m := by
    framecalc using hm
  obtain ⟨F, hF⟩ := hcell
  exact loadVal_cell64 hF

private theorem vals_load_eq {valsBytes : List UInt8} {l mv : Nat}
    (hl1 : l < 2 * mv) (hmv : mv < dimacsBound) (hvl : 2 * mv ≤ valsBytes.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1
      (List.drop (BitVec.ofNat 64 l >>> (1 : Nat) <<< (1 : Nat)).toNat valsBytes))) =
    (valsBytes.getD (2 * litVar l) 0).toBitVec := by
  have hl2 : l < 2 * dimacsBound := by omega
  have hvlt : 2 * litVar l < valsBytes.length := by
    have : 2 * litVar l ≤ l := by unfold litVar; omega
    omega
  have h2lt : 2 * litVar l < 2 ^ 64 := by
    unfold dimacsBound at hmv; unfold litVar; omega
  rw [bv_lit_var_addr hl2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt,
    ofInt_ofBytes_take1 valsBytes (2 * litVar l) hvlt]
  simp only [List.getD, List.getElem?_eq_getElem hvlt, Option.getD_some]

private theorem evalLitVals_eq_sgt (valsBytes : List UInt8) {l mv : Nat}
    (hl1 : l < 2 * mv) (hmv : mv < dimacsBound) (hvl : 2 * mv ≤ valsBytes.length)
    (hsign : BitVec.ofNat 64 l &&& 1#64 = 0#64) :
    evalLitVals valsBytes l =
      (0#32).slt ((BitVec.ofInt 8 (Int.ofBytes (List.take 1
        (List.drop (BitVec.ofNat 64 l >>> (1 : Nat) <<< (1 : Nat)).toNat
          valsBytes)))).signExtend 32) := by
  have hl2 : l < 2 * dimacsBound := by omega
  have hls : litSign l = false := (bv_lit_sign_zero_iff hl2).mp hsign
  unfold evalLitVals
  simp only [hls, Bool.false_eq_true, ↓reduceIte, vals_load_eq hl1 hmv hvl, i8_sext32_sgt_zero]

private theorem evalLitVals_eq_slt (valsBytes : List UInt8) {l mv : Nat}
    (hl1 : l < 2 * mv) (hmv : mv < dimacsBound) (hvl : 2 * mv ≤ valsBytes.length)
    (hsign : ¬BitVec.ofNat 64 l &&& 1#64 = 0#64) :
    evalLitVals valsBytes l =
      ((BitVec.ofInt 8 (Int.ofBytes (List.take 1
        (List.drop (BitVec.ofNat 64 l >>> (1 : Nat) <<< (1 : Nat)).toNat
          valsBytes)))).signExtend 32).slt 0#32 := by
  have hl2 : l < 2 * dimacsBound := by omega
  have hls : litSign l = true := Bool.eq_true_of_ne_false fun h =>
    hsign ((bv_lit_sign_zero_iff hl2).mpr h)
  unfold evalLitVals
  simp only [hls, ↓reduceIte, vals_load_eq hl1 hmv hvl, i8_sext32_slt_zero]

private theorem sat_or_sgt (valsBytes : List UInt8) {l mv : Nat} (sat b : Bool)
    (hl1 : l < 2 * mv) (hmv : mv < dimacsBound) (hvl : 2 * mv ≤ valsBytes.length)
    (hsign : BitVec.ofNat 64 l &&& 1#64 = 0#64) (ld : BitVec 8)
    (hc : (BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0)).slt (BitVec.signExtend 32 ld) = b)
    (hld : ld = BitVec.ofInt 8 (Int.ofBytes (List.take 1
      (List.drop (BitVec.ofNat 64 l >>> (1 : Nat) <<< (1 : Nat)).toNat valsBytes)))) :
    (sat || b) = (sat || evalLitVals valsBytes l) := by
  subst hld
  rw [evalLitVals_eq_sgt valsBytes hl1 hmv hvl hsign]
  change (0#32).slt _ = b at hc
  rw [hc]

private theorem sat_or_slt (valsBytes : List UInt8) {l mv : Nat} (sat b : Bool)
    (hl1 : l < 2 * mv) (hmv : mv < dimacsBound) (hvl : 2 * mv ≤ valsBytes.length)
    (hsign : ¬BitVec.ofNat 64 l &&& 1#64 = 0#64) (ld : BitVec 8)
    (hc : (BitVec.signExtend 32 ld).slt (BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0)) = b)
    (hld : ld = BitVec.ofInt 8 (Int.ofBytes (List.take 1
      (List.drop (BitVec.ofNat 64 l >>> (1 : Nat) <<< (1 : Nat)).toNat valsBytes)))) :
    (sat || b) = (sat || evalLitVals valsBytes l) := by
  subst hld
  rw [evalLitVals_eq_slt valsBytes hl1 hmv hvl hsign]
  change (BitVec.signExtend 32 _).slt 0#32 = b at hc
  rw [hc]

theorem kissat_check_model_wp (Γ : Env)
    (hHdr : Γ.Has "kissat_parse_header" kissatParseHeaderSpec)
    (hNL : Γ.Has "kissat_next_lit" kissatNextLitSpec)
    (hSwc : Γ.Has "kissat_skip_ws_comments" kissatSkipWsCommentsSpec) :
    ∀ xs m Q X, kissatCheckModelSpec xs m Q X →
      Func.wp Γ kissat_check_model_body xs m Q X := by
  rintro ⟨cnf_ptr, cend, d_ptr, vals_ptr, mv_max_v, ⟨⟩⟩ m Q X
    ⟨d, bs, valsBytes, R, rfl, hbound, hmval, hvals_len, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hHdr
      · refine ⟨d, bs, bytes vals_ptr valsBytes ⋆ R, rfl, hbound, by framecalc, ?_⟩
        cases hph : parseHeader bs with
        | none =>
          rw [show runKissatCheckModel bs valsBytes mv_max_v.toNat = false from by
            simp [runKissatCheckModel, hph]] at hQ
          intro d' m' hm'
          dsimp only
          sym =>
            fsteps
            ftactic =>
              refine hQ 0#64 d' m' rfl ?_
              framecalc using hm'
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
                  have hb : mv_max_v.toNat < (BitVec.ofNat 64 mv).toNat := by assumption
                  unfold dimacsBound at hmv_b
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
                  exact hb
                rw [show runKissatCheckModel bs valsBytes mv_max_v.toNat = false from by
                  simp [runKissatCheckModel, hph, hgt]] at hQ
                refine hQ 0#64 d0 m0 rfl ?_
                framecalc using hm0
            · ftactic =>
                have hle : mv ≤ mv_max_v.toNat := by
                  have hb : ¬mv_max_v.toNat < (BitVec.ofNat 64 mv).toNat := by assumption
                  unfold dimacsBound at hmv_b
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
                  omega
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
                · sym =>
                    fsteps
                    ftactic =>
                      refine ⟨0, j0, d0.val, Nat.zero_le _, hj0l, rfl, by simp, ?_⟩
                      framecalc using hm0
                · subst hi_eq
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hk_lt : k < nc := by
                          have hb : (BitVec.ofNat 64 k).toNat < d0.nc.toNat := by assumption
                          unfold dimacsBound at hnc_b
                          dsimp only [d0] at hb
                          simp only [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : nc < 2 ^ 64)] at hb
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
                                    val := curVal' } _ rfl ?_
                                framecalc using hm_br
                          | true =>
                            simp only [↓reduceIte] at hbr
                            sym =>
                              fsteps
                              · ftactic =>
                                  unfold dimacsBound at hnc_b
                                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
                                  rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
                                  omega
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
                          · sym =>
                              fsteps
                              ftactic => exact ⟨j, curVal, Nat.le_refl _, hjl, rfl, hmL⟩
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
                                (by framecalc)
                              rw [hl]; rfl
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                c0_hcall hNL
                                · refine ⟨{ d0 with
                                      cur := cnf_ptr + BitVec.ofNat 64 j',
                                      val := curVal' },
                                    cnf_ptr, bs, j', bytes vals_ptr valsBytes ⋆ R,
                                    rfl, rfl, hbound, hj'l, by framecalc, ?_⟩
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
                                  cases hn : nextLitPure d0.mv.toNat (bs.drop j') with
                                  | err =>
                                    have hmv_eq : d0.mv.toNat = mv := by
                                      unfold dimacsBound at hmv_b
                                      dsimp only [d0]
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                    rw [hmv_eq] at hn
                                    rw [hcva, hn] at hic; dsimp only at hic
                                    rw [hic] at hstep_chk
                                    rw [hstep_chk] at hQ
                                    intro cur' val' m' hm'
                                    dsimp only
                                    sym =>
                                      fsteps
                                      ftactic =>
                                        refine hQ 0#64
                                          { d0 with cur := cur', val := val' } m' rfl ?_
                                        framecalc using hm'
                                  | endClause rest' =>
                                    have hmv_eq : d0.mv.toNat = mv := by
                                      unfold dimacsBound at hmv_b
                                      dsimp only [d0]
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                    rw [hmv_eq] at hn
                                    rw [hcva, hn] at hic; dsimp only at hic
                                    rw [hic] at hstep_chk
                                    intro j'' m'' hjj'' hj''l hdrop'' hm''
                                    dsimp only
                                    sym =>
                                      fsteps
                                      ftactic =>
                                        refine ⟨j'', 0#64, hj''l, ?_, ?_⟩
                                        · cases sat <;> simp [hstep_chk, hdrop'']
                                        · framecalc using hm''
                                  | lit l rest' =>
                                    have hmv_eq : d0.mv.toNat = mv := by
                                      unfold dimacsBound at hmv_b
                                      dsimp only [d0]
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                    rw [hmv_eq] at hn
                                    rw [hcva, hn] at hic; dsimp only at hic
                                    intro j'' m'' hl1 hl2 hjj'' hj''l hdrop'' hm''
                                    dsimp only
                                    rw [hmv_eq] at hl1
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join_group (ts := [Ty.bool])
                                          (fun (sat', ()) m_g =>
                                            sat' = (sat || evalLitVals valsBytes l) ∧ m_g = m'')
                                          ?_ ?_
                                        · rintro _ ⟨sat', ⟨⟩⟩ m_g ⟨rfl, rfl⟩
                                          rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps
                                            · ftactic =>
                                                let d'' : KissatDimacs :=
                                                  { d0 with
                                                    cur := cnf_ptr + BitVec.ofNat 64 j'',
                                                    val := BitVec.ofNat 64 l }
                                                have hload_j'' :
                                                    (loadVal m_g i64 (d_ptr + 16#64)).getD 0#64 =
                                                      cnf_ptr + BitVec.ofNat 64 j'' := by
                                                  have hl := loadVal_dimacs_cur d'' d_ptr
                                                    (bytes cnf_ptr bs ⋆
                                                      bytes vals_ptr valsBytes ⋆ R)
                                                    m_g (by framecalc using hm'')
                                                  rw [hl]; rfl
                                                rw [hload_j', hload_j'', cursor_sub_eq hbound hj''l,
                                                  cursor_sub_eq hbound hj'l, BitVec.toNat_ofNat,
                                                  Nat.mod_eq_of_lt
                                                    (by omega : bs.length - j'' < 2 ^ 64),
                                                  BitVec.toNat_ofNat,
                                                  Nat.mod_eq_of_lt
                                                    (by omega : bs.length - j' < 2 ^ 64)]
                                                omega
                                            · ftactic =>
                                                have hic' :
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
                                                framecalc using hm''
                                        · intro Js hJs
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hsign : BitVec.ofNat 64 l &&& 1#64 = 0#64 := by
                                                  assumption
                                                refine wp_join_group (ts := [Ty.bool])
                                                  (fun (sat', ()) m_g =>
                                                    sat' = (sat || evalLitVals valsBytes l) ∧
                                                    m_g = m'')
                                                  ?_ ?_
                                                · rintro _ ⟨sat', ⟨⟩⟩ m_g ⟨rfl, rfl⟩
                                                  rw [Blocks.get_here]; dsimp only
                                                  exact hJs _ _ ⟨rfl, rfl⟩
                                                · intro Js2 hJs2
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact
                                                          ⟨(Bool.or_true sat).symm.trans
                                                            (sat_or_sgt valsBytes sat true hl1
                                                              hmv_b (by omega) hsign _
                                                              (by assumption) rfl), rfl⟩
                                                    · ftactic =>
                                                        exact
                                                          ⟨(Bool.or_false sat).symm.trans
                                                            (sat_or_sgt valsBytes sat false hl1
                                                              hmv_b (by omega) hsign _
                                                              (by assumption) rfl), rfl⟩
                                            · ftactic =>
                                                have hsign : ¬BitVec.ofNat 64 l &&& 1#64 = 0#64 :=
                                                  by assumption
                                                refine wp_join_group (ts := [Ty.bool])
                                                  (fun (sat', ()) m_g =>
                                                    sat' = (sat || evalLitVals valsBytes l) ∧
                                                    m_g = m'')
                                                  ?_ ?_
                                                · rintro _ ⟨sat', ⟨⟩⟩ m_g ⟨rfl, rfl⟩
                                                  rw [Blocks.get_here]; dsimp only
                                                  exact hJs _ _ ⟨rfl, rfl⟩
                                                · intro Js2 hJs2
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact
                                                          ⟨(Bool.or_true sat).symm.trans
                                                            (sat_or_slt valsBytes sat true hl1
                                                              hmv_b (by omega) hsign _
                                                              (by assumption) rfl), rfl⟩
                                                    · ftactic =>
                                                        exact
                                                          ⟨(Bool.or_false sat).symm.trans
                                                            (sat_or_slt valsBytes sat false hl1
                                                              hmv_b (by omega) hsign _
                                                              (by assumption) rfl), rfl⟩
                    · ftactic =>
                        have hk_eq : k = nc := by
                          have hb : ¬(BitVec.ofNat 64 k).toNat < d0.nc.toNat := by assumption
                          unfold dimacsBound at hnc_b
                          dsimp only [d0] at hb
                          simp only [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : nc < 2 ^ 64)] at hb
                          omega
                        subst hk_eq
                        rw [Nat.sub_self, checkClausesVals] at hchk
                        c0_hcall hSwc
                        · refine ⟨cnf_ptr, bs, j,
                            Eq ({ d0 with
                              cur := cnf_ptr + BitVec.ofNat 64 j,
                              val := curVal }.At d_ptr) ⋆
                              bytes vals_ptr valsBytes ⋆ R,
                            rfl, rfl, hbound, hjl, by framecalc, fun j_end hij' hj'l hdrop' => ?_⟩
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
                                    val := curVal } _ rfl ?_
                                framecalc
                            · ftactic =>
                                have heq : j_end = bs.length := by
                                  have heq_bv :
                                      cnf_ptr + BitVec.ofNat 64 j_end =
                                        cnf_ptr + BitVec.ofNat 64 bs.length := by assumption
                                  have htn := congrArg BitVec.toNat heq_bv
                                  rw [bv64_add_ofNat_toNat (by omega),
                                    bv64_add_ofNat_toNat hbound] at htn
                                  omega
                                have hemp : (skipWsComments (bs.drop j)).isEmpty = true := by
                                  rw [← hdrop', heq, List.drop_length]; rfl
                                rw [hemp] at hchk; rw [hchk] at hQ
                                refine hQ 1#64
                                  { d0 with
                                    cur := cnf_ptr + BitVec.ofNat 64 j_end,
                                    val := curVal } _ rfl ?_
                                framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
