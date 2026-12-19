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

private theorem dimacsBound_lt64 {n : Nat} (h : n < dimacsBound) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide : dimacsBound < 2 ^ 64)

private theorem litVar_lt_vals {l mv n : Nat} (hl : l < 2 * mv) (hvl : 2 * mv ≤ n) :
    2 * litVar l < n :=
  Nat.lt_of_le_of_lt (Nat.mul_div_le l 2) (Nat.lt_of_lt_of_le hl hvl)

private theorem bv64_toNat_add_ofNat {b : BitVec 64} {n : Nat} (h : b.toNat + n < 2 ^ 64) :
    (b + BitVec.ofNat 64 n).toNat = b.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n b.toNat) h), Nat.mod_eq_of_lt h]

private theorem bv64_ofNat_add1 (k : Nat) :
    BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_add_mod]

private theorem nat_sub_succ_eq {a b : Nat} (h : a < b) : b - a = (b - (a + 1)) + 1 := by
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]

private theorem cursor_rem_lt {base : BitVec 64} {j' j'' len : Nat}
    (hbound : base.toNat + len < 2 ^ 64) (hjj : j' < j'') (hj''l : j'' ≤ len) :
    ((base + BitVec.ofNat 64 len) - (base + BitVec.ofNat 64 j'')).toNat <
      ((base + BitVec.ofNat 64 len) - (base + BitVec.ofNat 64 j')).toNat := by
  have hj'l : j' ≤ len := Nat.le_of_lt (Nat.lt_of_lt_of_le hjj hj''l)
  have hadd : ∀ {x}, x ≤ len → (base + BitVec.ofNat 64 x).toNat = base.toNat + x := fun hx =>
    bv64_toNat_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hx _) hbound)
  have hle1 : base + BitVec.ofNat 64 j'' ≤ base + BitVec.ofNat 64 len := by
    rw [BitVec.le_def, hadd hj''l, hadd (Nat.le_refl _)]; exact Nat.add_le_add_left hj''l _
  have hle2 : base + BitVec.ofNat 64 j' ≤ base + BitVec.ofNat 64 len := by
    rw [BitVec.le_def, hadd hj'l, hadd (Nat.le_refl _)]; exact Nat.add_le_add_left hj'l _
  rw [BitVec.toNat_sub_of_le hle1, BitVec.toNat_sub_of_le hle2,
    hadd hj''l, hadd hj'l, hadd (Nat.le_refl _), Nat.add_sub_add_left, Nat.add_sub_add_left]
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hjj hj''l) hjj

private theorem loadVal_dimacs_off (d : KissatDimacs) (d_ptr v : BitVec 64) (off : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hoff : off ≤ 32)
    (hsl : (d.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hm : (Eq (d.At d_ptr) ⋆ R) m) :
    loadVal m i64 (d_ptr + BitVec.ofNat 64 off) = some v := by
  have hlen : d.toBytes.length = 32 := KissatDimacs.toBytes_length d
  have h1 := Mem.At_append_sep (d.toBytes.take off) (d.toBytes.drop off) d_ptr
    (by rw [← List.length_append, List.take_append_drop, hlen]; decide)
  have h2 := Mem.At_append_sep ((d.toBytes.drop off).take 8) ((d.toBytes.drop off).drop 8)
    (d_ptr + BitVec.ofNat 64 off)
    (by rw [← List.length_append, List.take_append_drop, List.length_drop, hlen]
        exact Nat.le_trans (Nat.sub_le _ _) (by decide))
  rw [List.take_append_drop, List.length_take_of_le (hlen.symm ▸ hoff)] at h1
  rw [List.take_append_drop, hsl] at h2
  rw [h1, h2] at hm
  exact loadVal_cell64 (by fperm [cell64] hm : (cell64 (d_ptr + BitVec.ofNat 64 off) v ⋆ _) m)

private theorem sat_or_sgt (valsBytes : List UInt8) {l mv : Nat} (sat b : Bool)
    (hl1 : l < 2 * mv) (hl2 : l < 2 * dimacsBound) (hvl : 2 * mv ≤ valsBytes.length)
    (hsign : BitVec.ofNat 64 l &&& 1#64 = 0#64) (ld : BitVec 8)
    (hc : (BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0)).slt (BitVec.signExtend 32 ld) = b)
    (hld : ld = BitVec.ofNat 8 (valsBytes[2 * litVar l]'(litVar_lt_vals hl1 hvl)).toNat) :
    (sat || b) = (sat || evalLitVals valsBytes l) := by
  have hvlt := litVar_lt_vals hl1 hvl
  let by8 : UInt8 := valsBytes[2 * litVar l]'hvlt
  have hls : litSign l = false := (bv_lit_sign_zero_iff hl2).mp hsign
  have hgd : valsBytes.getD (2 * litVar l) 0 = by8 := by
    simp only [List.getD, List.getElem?_eq_getElem hvlt, Option.getD_some, by8]
  have hbv : by8.toBitVec = BitVec.ofNat 8 by8.toNat := BitVec.eq_of_toNat_eq (by simp)
  subst hld; unfold evalLitVals
  rw [ite_eq_right (by rw [hls]; decide), hgd, ← i8_sext32_sgt_zero, hbv]
  change (sat || b) = (sat || (0#32).slt _); change (0#32).slt _ = b at hc; rw [hc]

private theorem sat_or_slt (valsBytes : List UInt8) {l mv : Nat} (sat b : Bool)
    (hl1 : l < 2 * mv) (hl2 : l < 2 * dimacsBound) (hvl : 2 * mv ≤ valsBytes.length)
    (hsign : ¬BitVec.ofNat 64 l &&& 1#64 = 0#64) (ld : BitVec 8)
    (hc : (BitVec.signExtend 32 ld).slt (BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0)) = b)
    (hld : ld = BitVec.ofNat 8 (valsBytes[2 * litVar l]'(litVar_lt_vals hl1 hvl)).toNat) :
    (sat || b) = (sat || evalLitVals valsBytes l) := by
  have hvlt := litVar_lt_vals hl1 hvl
  let by8 : UInt8 := valsBytes[2 * litVar l]'hvlt
  have hls : litSign l = true :=
    Bool.eq_true_of_ne_false fun h => hsign ((bv_lit_sign_zero_iff hl2).mpr h)
  have hgd : valsBytes.getD (2 * litVar l) 0 = by8 := by
    simp only [List.getD, List.getElem?_eq_getElem hvlt, Option.getD_some, by8]
  have hbv : by8.toBitVec = BitVec.ofNat 8 by8.toNat := BitVec.eq_of_toNat_eq (by simp)
  subst hld; unfold evalLitVals
  rw [ite_eq_left hls, hgd, ← i8_sext32_slt_zero, hbv]
  change (sat || b) = (sat || (BitVec.signExtend 32 _).slt 0#32)
  change (BitVec.signExtend 32 _).slt 0#32 = b at hc; rw [hc]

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
  dsimp only [Func.wp, kissat_check_model_body]
  c0_hcall hHdr
  · refine ⟨d, bs, bytes vals_ptr valsBytes ⋆ R, rfl, hbound, by fperm, ?_⟩
    cases hph : parseHeader bs with
    | none =>
      rw [show runKissatCheckModel bs valsBytes mv_max_v.toNat = false from by
        simp [runKissatCheckModel, hph]] at hQ
      intro d' m' hm'
      dsimp only
      sym =>
        fsteps
        ftactic =>
          refine hQ 0#64 d' m' rfl (fun h => absurd h (by decide)) ?_
          fperm hm'
    | some p =>
      rcases p with ⟨mv, nc, rest⟩
      intro j0 m0 hmv_b hnc_b hj0l hdrop0 hm0
      dsimp only
      let d0 : KissatDimacs :=
        { mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc,
          cur := cnf_ptr + BitVec.ofNat 64 j0, val := BitVec.ofNat 64 nc }
      have hmv_mod : mv % 2 ^ 64 = mv := Nat.mod_eq_of_lt (dimacsBound_lt64 hmv_b)
      have hnc_mod : nc % 2 ^ 64 = nc := Nat.mod_eq_of_lt (dimacsBound_lt64 hnc_b)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hgt : mv_max_v.toNat < mv := by
              have hcmp : mv_max_v.toNat < mv % 2 ^ 64 := by assumption
              rwa [hmv_mod] at hcmp
            rw [show runKissatCheckModel bs valsBytes mv_max_v.toNat = false from by
              simp [runKissatCheckModel, hph, hgt]] at hQ
            refine hQ 0#64 d0 m0 rfl (fun h => absurd h (by decide)) ?_
            fperm hm0
        · ftactic =>
            have hle : mv ≤ mv_max_v.toNat := by
              have hcmp : ¬ mv_max_v.toNat < mv % 2 ^ 64 := by assumption
              rw [hmv_mod] at hcmp
              exact Nat.le_of_not_lt hcmp
            have hvl : 2 * mv ≤ valsBytes.length :=
              Nat.le_trans (Nat.mul_le_mul_left 2 hle) hmval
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
            · subst hi_eq
              have hk_mod : k % 2 ^ 64 = k :=
                Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk_le (dimacsBound_lt64 hnc_b))
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hk_lt : k < nc := by
                      have hhc : k % 2 ^ 64 < nc % 2 ^ 64 := by assumption
                      rwa [hk_mod, hnc_mod] at hhc
                    have hstep_chk :
                        checkClausesVals mv valsBytes nc (bs.drop j0) =
                          match checkClauseValsAux ((bs.drop j).length + 1)
                            mv valsBytes false (bs.drop j) with
                          | some (true, rest') =>
                            checkClausesVals mv valsBytes (nc - (k + 1)) rest'
                          | _ => false := by
                      rw [hchk, nat_sub_succ_eq hk_lt]; rfl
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
                              rw [bv64_ofNat_add1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                hk_mod, Nat.mod_eq_of_lt
                                  (Nat.lt_of_le_of_lt hk_lt (dimacsBound_lt64 hnc_b))]
                              exact Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self k)
                          · ftactic =>
                              exact ⟨k + 1, j', curVal', hk_lt, hj'l, bv64_ofNat_add1 k, hbr, hm_br⟩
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
                        (fun Jinner (sat, ()) mI ⟨j', curVal', hjj', hj'l, hic, hmI⟩ hInner => ?_)
                      · exact hInner (false, ()) mL ⟨j, curVal, Nat.le_refl _, hjl, rfl, hmL⟩
                      · rw [Blocks.get_here]; dsimp only
                        have hload_j' :
                            (loadVal mI i64 (d_ptr + 16#64)).getD 0#64 =
                              cnf_ptr + BitVec.ofNat 64 j' := by
                          let dj : KissatDimacs :=
                            { d0 with cur := cnf_ptr + BitVec.ofNat 64 j', val := curVal' }
                          have hl := loadVal_dimacs_off dj d_ptr dj.cur 16
                            (bytes cnf_ptr bs ⋆ bytes vals_ptr valsBytes ⋆ R) mI
                            (by decide) (KissatDimacs.slice_cur dj) (by fperm)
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
                                dsimp only [d0]; rw [BitVec.toNat_ofNat, hmv_mod]
                              rw [hmv_eq]
                              cases hn : nextLitPure mv (bs.drop j') with
                              | err =>
                                rw [hcva, hn] at hic; dsimp only at hic
                                rw [hic] at hstep_chk; rw [hstep_chk] at hQ
                                intro cur' val' m' hm'
                                dsimp only
                                sym =>
                                  fsteps
                                  ftactic =>
                                    refine hQ 0#64
                                      { d0 with cur := cur', val := val' } m' rfl
                                      (fun h => absurd h (by decide)) ?_
                                    fperm hm'
                              | endClause rest' =>
                                rw [hcva, hn] at hic; dsimp only at hic
                                rw [hic] at hstep_chk
                                intro j'' m'' hjj'' hj''l hdrop'' hm''
                                dsimp only
                                sym =>
                                  fsteps
                                  ftactic =>
                                    refine ⟨j'', 0#64, hj''l,
                                      by cases sat <;> simp [hstep_chk, hdrop''], by fperm hm''⟩
                              | lit l rest' =>
                                rw [hcva, hn] at hic; dsimp only at hic
                                intro j'' m'' hl1 hl2 hjj'' hj''l hdrop'' hm''
                                have hvlt := litVar_lt_vals hl1 hvl
                                let d'' : KissatDimacs :=
                                  { d0 with
                                    cur := cnf_ptr + BitVec.ofNat 64 j''
                                    val := BitVec.ofNat 64 l }
                                have hm_d'' : (Eq (d''.At d_ptr) ⋆
                                    (bytes cnf_ptr bs ⋆ bytes vals_ptr valsBytes ⋆ R)) m'' := by
                                  fperm hm''
                                have hm_v'' : (Eq (valsBytes.At vals_ptr) ⋆
                                    (bytes cnf_ptr bs ⋆ Eq (d''.At d_ptr) ⋆ R)) m'' := by
                                  change (bytes vals_ptr valsBytes ⋆ _) m''; fperm hm''
                                dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rw [wp_load]
                                    refine ⟨BitVec.ofNat 64 l,
                                      loadVal_dimacs_off d'' d_ptr d''.val 24 _ m'' (by decide)
                                        (KissatDimacs.slice_val d'') hm_d'', ?_⟩
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        rw [wp_load]
                                        refine ⟨BitVec.ofNat 8 (valsBytes[2 * litVar l]'hvlt).toNat,
                                          ?_, ?_⟩
                                        · dsimp only [Arg.val]; rw [bv_lit_var_addr hl2]
                                          exact loadu8_At hvlt hvals_len hm_v''
                                        refine wp_join_group (ts := [Ty.bool])
                                          (fun (sat', ()) m_g =>
                                            sat' = (sat || evalLitVals valsBytes l) ∧ m_g = m'')
                                          ?_ ?_
                                        · rintro _ ⟨sat', ⟨⟩⟩ m_g ⟨rfl, rfl⟩
                                          rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps
                                            · ftactic =>
                                                have hload_j'' :
                                                    (loadVal m_g i64 (d_ptr + 16#64)).getD 0#64 =
                                                      cnf_ptr + BitVec.ofNat 64 j'' := by
                                                  have hl := loadVal_dimacs_off d'' d_ptr d''.cur 16
                                                    (bytes cnf_ptr bs ⋆ bytes vals_ptr valsBytes ⋆
                                                      R) m_g (by decide)
                                                    (KissatDimacs.slice_cur d'') (by fperm hm'')
                                                  rw [hl]; rfl
                                                rw [hload_j', hload_j'']
                                                exact cursor_rem_lt hbound hjj'' hj''l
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
                                                    (by rw [List.length_drop, List.length_drop]
                                                        exact Nat.sub_lt_sub_left
                                                          (Nat.lt_of_lt_of_le hjj'' hj''l) hjj'')
                                                    (Nat.lt_succ_self _)
                                                refine ⟨j'', BitVec.ofNat 64 l,
                                                  Nat.le_of_lt (Nat.lt_of_le_of_lt hjj' hjj''),
                                                  hj''l, hic', ?_⟩
                                                fperm hm''
                                        · intro Js hJs
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hsign : BitVec.ofNat 64 l &&& 1#64 = 0#64 :=
                                                  by assumption
                                                refine wp_join_group (ts := [Ty.bool])
                                                  (fun (sat', ()) m_g =>
                                                    sat' = (sat || evalLitVals valsBytes l) ∧
                                                    m_g = m'')
                                                  (by rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                                      rw [Blocks.get_here]; dsimp only
                                                      exact hJs _ _ ⟨rfl, rfl⟩)
                                                  fun Js2 hJs2 => by
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          exact ⟨(Bool.or_true sat).symm.trans
                                                            (sat_or_sgt valsBytes sat true hl1 hl2
                                                              hvl hsign _ (by assumption) rfl), rfl⟩
                                                      · ftactic =>
                                                          exact ⟨(Bool.or_false sat).symm.trans
                                                            (sat_or_sgt valsBytes sat false hl1 hl2
                                                              hvl hsign _ (by assumption) rfl), rfl⟩
                                            · ftactic =>
                                                have hsign : ¬BitVec.ofNat 64 l &&& 1#64 = 0#64 :=
                                                  by assumption
                                                refine wp_join_group (ts := [Ty.bool])
                                                  (fun (sat', ()) m_g =>
                                                    sat' = (sat || evalLitVals valsBytes l) ∧
                                                    m_g = m'')
                                                  (by rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                                      rw [Blocks.get_here]; dsimp only
                                                      exact hJs _ _ ⟨rfl, rfl⟩)
                                                  fun Js2 hJs2 => by
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          exact ⟨(Bool.or_true sat).symm.trans
                                                            (sat_or_slt valsBytes sat true hl1 hl2
                                                              hvl hsign _ (by assumption) rfl), rfl⟩
                                                      · ftactic =>
                                                          exact ⟨(Bool.or_false sat).symm.trans
                                                            (sat_or_slt valsBytes sat false hl1 hl2
                                                              hvl hsign _ (by assumption) rfl), rfl⟩
                · ftactic =>
                    have hk_eq : k = nc := by
                      have hhc : ¬ k % 2 ^ 64 < nc % 2 ^ 64 := by assumption
                      rw [hk_mod, hnc_mod] at hhc
                      exact Nat.le_antisymm hk_le (Nat.le_of_not_lt hhc)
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
                              rw [bv64_toNat_add_ofNat
                                    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj'l _) hbound),
                                  bv64_toNat_add_ofNat hbound] at hn
                              exact Nat.add_left_cancel hn
                            have hemp : (skipWsComments (bs.drop j)).isEmpty = true := by
                              rw [← hdrop', heq, List.drop_length]; rfl
                            rw [hemp] at hchk; rw [hchk] at hQ
                            refine hQ 1#64
                              { d0 with
                                cur := cnf_ptr + BitVec.ofNat 64 j_end,
                                val := curVal } _ rfl ?_ ?_
                            · intro _
                              change (BitVec.ofNat 64 mv).toNat ≤ mv_max_v.toNat
                              rw [BitVec.toNat_ofNat, hmv_mod]; exact hle
                            · fperm

end LeanQbe.T.Examples.Vibesat.DetReloc
