/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLfk2b
import LeanQbe.T.Examples.GrindCheckers.Linarith.Bytes
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes

/-!
# FrameCalc WP Proofs: LIA Branch-and-Bound Path Bound & Leaf Checker (`HelpersSubLiaBb1`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings):
- `sc_match_bb_path_bound`
- `sc_check_bb_leaf` (reusing `sc_justify_lfk_hyp`, `sc_match_bb_path_bound`, `lfk_check_bytes`)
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
open LeanQbe.T.Examples.GrindCheckers.Linarith
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Helpers for `sc_match_bb_path_bound` -/

private theorem bv64_toInt_gt_neg53 {x : BitVec 64}
    (h : BitVec.sle x (-9007199254740992#64) = false) :
    -0x20000000000000 < x.toInt := by
  have hlt := BitVec.sle_iff_toInt_le (x := x) (y := -9007199254740992#64)
  rw [show (-9007199254740992#64).toInt = -9007199254740992 by decide] at hlt
  exact Classical.byContradiction fun hle => absurd (hlt.mpr (by omega)) (by rw [h]; decide)

private theorem bv64_toInt_lt_pos53 {x : BitVec 64}
    (h : BitVec.sle 9007199254740992#64 x = false) :
    x.toInt < 0x20000000000000 := by
  have hlt := BitVec.sle_iff_toInt_le (x := 9007199254740992#64) (y := x)
  rw [show (9007199254740992#64).toInt = 9007199254740992 by decide] at hlt
  exact Classical.byContradiction fun hle => absurd (hlt.mpr (by omega)) (by rw [h]; decide)

private theorem bv64_neg_toInt_of_small {x : BitVec 64}
    (hlo : -0x20000000000000 < x.toInt) (hhi : x.toInt < 0x20000000000000) :
    (-x).toInt = -(x.toInt) := by
  rw [BitVec.toInt_neg]
  have hlt : -2 ^ 63 ≤ -(x.toInt) ∧ -(x.toInt) < 2 ^ 63 := by omega
  rw [Int.bmod_eq_of_le_mul_two (by omega) (by omega)]

private theorem linHypFromBytes_le2 {bs : List UInt8} {h : Linarith.LinHyp}
    (hdec : linHypFromBytes bs = some h)
    (hkind : (rd64Bs bs 0).toNat % 256 = 0)
    (hnt : (rd64Bs bs 0).toNat / 256 = 2) :
    h = ⟨.le,
      [⟨(rd64Bs bs 8).toNat, (rd64Bs bs 16).toBitVec.toInt⟩,
       ⟨(rd64Bs bs 24).toNat, (rd64Bs bs 32).toBitVec.toInt⟩]⟩ := by
  unfold linHypFromBytes at hdec
  simp only [hkind, hnt, Linarith.decodeKind, show (2 : Nat) % 2 ^ 24 = 2 from rfl,
    List.range_succ, List.range_zero, List.map_append, List.map_nil, List.map_cons,
    List.nil_append] at hdec
  simpa using hdec.symm

private theorem vmapListFromBytes_getD_eq {vmapBytes : List UInt8} {nVars v : Nat}
    (hv : v < nVars) :
    ((vmapListFromBytes vmapBytes nVars).getD v 0).toNat =
      (rd32Bs vmapBytes (4 * (1 + v))).toNat := by
  unfold vmapListFromBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
  rfl

private theorem bb_path_match_close {prob : SundanceProb} {vmapBytes : List UInt8}
    {pathWs : List (BitVec 64)} {nVars depth d : Nat} {varIdx varC cstC : BitVec 64}
    {h : Linarith.LinHyp}
    (h0 : 0 < nVars) (hv1 : 1 ≤ varIdx.toNat) (hvLt : varIdx.toNat < nVars)
    (hdLt : d < depth)
    (hh : h = ⟨.le, [⟨varIdx.toNat, varC.toInt⟩, ⟨0, cstC.toInt⟩]⟩ ∨
      h = ⟨.le, [⟨0, cstC.toInt⟩, ⟨varIdx.toNat, varC.toInt⟩]⟩)
    (hpv : (pathWs.getD (3 * d) 0#64).toNat = (rd32Bs vmapBytes (4 * (1 + varIdx.toNat))).toNat)
    (hpkLo : -0x20000000000000 < (pathWs.getD (3 * d + 1) 0#64).toInt)
    (hpkHi : (pathWs.getD (3 * d + 1) 0#64).toInt < 0x20000000000000)
    (hdir :
      (pathWs.getD (3 * d + 2) 0#64 = 0#64 ∧ varC = 1#64 ∧
        cstC = -(pathWs.getD (3 * d + 1) 0#64)) ∨
      (pathWs.getD (3 * d + 2) 0#64 = 1#64 ∧ varC = -1#64 ∧
        cstC = pathWs.getD (3 * d + 1) 0#64)) :
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      (∀ k < depth,
        bbPathEntryProp prob M ρ
          (pathWs.getD (3 * k) 0#64).toNat
          (pathWs.getD (3 * k + 1) 0#64).toInt
          (pathWs.getD (3 * k + 2) 0#64).toNat) →
      Linarith.LinHyp.holds (mkLfkIntCtx prob M ρ (vmapListFromBytes vmapBytes nVars) nVars) h := by
  intro M ρ hall
  have hp := hall d hdLt
  rw [hpv, ← vmapListFromBytes_getD_eq hvLt] at hp
  have hdir' :
      ((pathWs.getD (3 * d + 2) 0#64).toNat = 0 ∧ varC.toInt = 1 ∧
        cstC.toInt = -(pathWs.getD (3 * d + 1) 0#64).toInt) ∨
      ((pathWs.getD (3 * d + 2) 0#64).toNat = 1 ∧ varC.toInt = -1 ∧
        cstC.toInt = (pathWs.getD (3 * d + 1) 0#64).toInt) := by
    rcases hdir with ⟨hd0, hvc, hcc⟩ | ⟨hd1, hvc, hcc⟩
    · left
      refine ⟨by rw [hd0]; rfl, by rw [hvc]; decide, ?_⟩
      rw [hcc]; exact bv64_neg_toInt_of_small hpkLo hpkHi
    · right
      exact ⟨by rw [hd1]; rfl, by rw [hvc]; decide, by rw [hcc]⟩
  have hb := bb_path_bound_holds M ρ h0 hv1 hvLt hdir' hp
  rcases hh with rfl | rfl
  · exact hb.1
  · exact hb.2

private theorem pathWs_getElem_eq_getD {ws : List (BitVec 64)} {i j : Nat}
    (hi : i < ws.length) (hij : i = j) :
    ws[i] = ws.getD j 0#64 := by
  subst hij
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem wp_bb_dir0_check {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pdir varC cstC pk : BitVec 64} {J : Cont []}
    (hJ : J () m)
    (h1 : pdir = 0#64 → varC = 1#64 → cstC = -pk → Q (1#64, ()) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var pdir, Arg.imm 0, ())) fun r1 =>
      .jnz (Arg.var r1.fst)
        (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var varC, Arg.imm 1, ())) fun r2 =>
          .jnz (Arg.var r2.fst)
            (.let_ (Op.mk (.neg i64) (Arg.var pk, ())) fun npk =>
              .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var cstC, Arg.var npk.fst, ()))
                fun r3 => .jnz (Arg.var r3.fst) (.ret (Arg.imm 1, ())) (.jump J ()))
            (.jump J ()))
        (.jump J ())) m := by
  sym =>
    fsteps_nogrp
    all_goals tactic => assumption

private theorem wp_bb_dir1_check {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pdir varC cstC pk : BitVec 64} {J : Cont []}
    (hJ : J () m)
    (h1 : pdir = 1#64 → varC = -1#64 → cstC = pk → Q (1#64, ()) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var pdir, Arg.imm 1, ())) fun r1 =>
      .jnz (Arg.var r1.fst)
        (.let_ (Op.mk (.neg i64) (Arg.imm 1, ())) fun m1 =>
          .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var varC, Arg.var m1.fst, ()))
            fun r2 =>
            .jnz (Arg.var r2.fst)
              (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var cstC, Arg.var pk, ()))
                fun r3 => .jnz (Arg.var r3.fst) (.ret (Arg.imm 1, ())) (.jump J ()))
              (.jump J ()))
        (.jump J ())) m := by
  sym =>
    fsteps_nogrp
    all_goals tactic => assumption

theorem sc_match_bb_path_bound_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec) :
    ∀ xs m Q X, scMatchBbPathBoundSpec xs m Q X →
      Func.wp Γ sc_match_bb_path_bound_body xs m Q X := by
  rintro ⟨pathPtr, depthBv, vmapPtr, nVarsBv, hypPtr, ⟨⟩⟩ mem Q X
    ⟨prob, pathWs, vmapBytes, hypBytes, h, R, hm, hnvPos, hnvLe, hdepLe, h3dLe, hpwLe,
     hvmLen, hhyp8, hhyp60, hhypLen, hnt24, hdec, hQ⟩
  unfold Func.wp sc_match_bb_path_bound_body
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun hc => absurd hc (by decide))
  obtain ⟨Rhyp, hhypM⟩ : ∃ Rhyp, (bytes hypPtr hypBytes ⋆ Rhyp) mem := ⟨_, by framecalc using hm⟩
  obtain ⟨Rvm, hvmM⟩ : ∃ Rvm, (bytes vmapPtr vmapBytes ⋆ Rvm) mem := ⟨_, by framecalc using hm⟩
  dsimp only
  refine wp_rd64_imm hRd64 hhypM hhyp60 (by change 0 + 8 ≤ _; omega) ?_
  have hhhR := rd64Bv64_eq_rd64Bs_of_off hypBytes (0 : BitVec 64) 0 rfl
  generalize hghh : rd64Bv64 hypBytes (0 : BitVec 64).toNat = hhdrBv
  rw [hghh] at hhhR; clear hghh; dsimp only
  refine wp_let_and_ne0_ret0 hret0 fun hkind0 => ?_
  refine wp_let_lshr_imm (n := 8) rfl (by decide) ?_; dsimp only
  refine wp_let_cmp_ne_imm_ret0 hret0 fun hntEq2 => ?_
  have hkindN : (rd64Bs hypBytes 0).toNat % 256 = 0 := by
    have h1 : (hhdrBv &&& 255#64).toNat = (rd64Bs hypBytes 0).toNat % 256 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod _ 8, hhhR]; rfl
    have h2 : (hhdrBv &&& 255#64).toNat = 0 := by
      have := congrArg BitVec.toNat hkind0; simpa using this
    omega
  have hntN : (rd64Bs hypBytes 0).toNat / 256 = 2 := by
    have h1 : (hhdrBv >>> (8 : Nat)).toNat = (rd64Bs hypBytes 0).toNat / 256 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhhR]; rfl
    have h2 : (hhdrBv >>> (8 : Nat)).toNat = 2 := by
      have := congrArg BitVec.toNat hntEq2; simpa using this
    omega
  have hhyp40 : hypBytes.length = 40 := by rw [hhypLen, hntN]
  have hhEq := linHypFromBytes_le2 hdec hkindN hntN
  refine wp_rd64_imm hRd64 hhypM hhyp60 (by change 8 + 8 ≤ _; omega) ?_
  refine wp_rd64_imm hRd64 hhypM hhyp60 (by change 16 + 8 ≤ _; omega) ?_
  refine wp_rd64_imm hRd64 hhypM hhyp60 (by change 24 + 8 ≤ _; omega) ?_
  refine wp_rd64_imm hRd64 hhypM hhyp60 (by change 32 + 8 ≤ _; omega) ?_
  have hv0R := rd64Bv64_eq_rd64Bs_of_off hypBytes (8 : BitVec 64) 8 rfl
  have hc0R := rd64Bv64_eq_rd64Bs_of_off hypBytes (16 : BitVec 64) 16 rfl
  have hv1R := rd64Bv64_eq_rd64Bs_of_off hypBytes (24 : BitVec 64) 24 rfl
  have hc1R := rd64Bv64_eq_rd64Bs_of_off hypBytes (32 : BitVec 64) 32 rfl
  generalize hgv0 : rd64Bv64 hypBytes (8 : BitVec 64).toNat = v0Bv
  generalize hgc0 : rd64Bv64 hypBytes (16 : BitVec 64).toNat = c0Bv
  generalize hgv1 : rd64Bv64 hypBytes (24 : BitVec 64).toNat = v1Bv
  generalize hgc1 : rd64Bv64 hypBytes (32 : BitVec 64).toNat = c1Bv
  rw [hgv0] at hv0R; rw [hgc0] at hc0R; rw [hgv1] at hv1R; rw [hgc1] at hc1R
  clear hgv0 hgc0 hgv1 hgc1 hhypM Rhyp; dsimp only
  refine wp_join_grp_mem (fun (varIdx, varC, cstC, ()) =>
    1 ≤ varIdx.toNat ∧ varIdx.toNat < nVarsBv.toNat ∧
    (h = ⟨.le, [⟨varIdx.toNat, varC.toInt⟩, ⟨0, cstC.toInt⟩]⟩ ∨
     h = ⟨.le, [⟨0, cstC.toInt⟩, ⟨varIdx.toNat, varC.toInt⟩]⟩)) ?_ ?_
  · rintro ⟨varIdx, varC, cstC, ⟨⟩⟩ ⟨hvi1, hviLt, hhCase⟩
    have hvo : ((1#64 + varIdx) * 4#64).toNat = 4 * (1 + varIdx.toNat) := by
      have ha : (1#64 + varIdx).toNat = 1 + varIdx.toNat := by
        rw [bv64_add_toNat_eq (by change 1 + varIdx.toNat < 2 ^ 64; omega)]; rfl
      rw [bv64_mul4_toNat_fast (by rw [ha]; omega), ha]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hvmM (by omega)
          (by change ((1#64 + varIdx) * 4#64).toNat + 4 ≤ _; rw [hvo]; omega) ?_
        have hvtE := rd32Bv64_eq_rd32Bs_of_off vmapBytes ((1#64 + varIdx) * 4#64)
          (4 * (1 + varIdx.toNat)) hvo
        generalize hgvt : rd32Bv64 vmapBytes ((1 + varIdx) * 4).toNat = varTidBv
        change (rd32Bv64 vmapBytes ((1 + varIdx) * 4).toNat).toNat = _ at hvtE
        rw [hgvt] at hvtE; clear hgvt hvmM Rvm; dsimp only
        refine wp_loop_inv (ts := [i64]) (fun (d, ()) ml => ml = mem ∧ d.toNat ≤ depthBv.toNat)
          (fun (d, ()) _ => depthBv.toNat - d.toNat) ?_ ?_
        · rintro Jl hJl; simp only [wp]; exact hJl (0#64, ()) mem ⟨rfl, Nat.zero_le _⟩
        · rintro Jl ⟨dBv, ⟨⟩⟩ ml ⟨rfl, hdLe⟩ ihL
          try dsimp only [Blocks.get]
          refine wp_let_cmp_ult_split (fun hdLt => ?_) (fun _ => ?_)
          · have hdLt' : dBv.toNat < depthBv.toNat := hdLt
            have hd3 : (dBv * 3#64 * 8#64).toNat / 8 = 3 * dBv.toNat := by
              have h1 : (dBv * 3#64).toNat = 3 * dBv.toNat := by
                rw [bv64_mul_toNat_eq (by change dBv.toNat * 3 < 2 ^ 64; omega)]
                change _ * 3 = _; omega
              rw [bv64_mul8_toNat_fast (by rw [h1]; omega), h1]; omega
            have hd31 : ((dBv * 3#64 + 1#64) * 8#64).toNat / 8 = 3 * dBv.toNat + 1 := by
              have h1 : (dBv * 3#64).toNat = 3 * dBv.toNat := by
                rw [bv64_mul_toNat_eq (by change dBv.toNat * 3 < 2 ^ 64; omega)]
                change _ * 3 = _; omega
              have h2 : (dBv * 3#64 + 1#64).toNat = 3 * dBv.toNat + 1 := by
                rw [bv64_toNat_add_one (by rw [h1]; omega), h1]
              rw [bv64_mul8_toNat_fast (by rw [h2]; omega), h2]; omega
            have hd32 : ((dBv * 3#64 + 2#64) * 8#64).toNat / 8 = 3 * dBv.toNat + 2 := by
              have h1 : (dBv * 3#64).toNat = 3 * dBv.toNat := by
                rw [bv64_mul_toNat_eq (by change dBv.toNat * 3 < 2 ^ 64; omega)]
                change _ * 3 = _; omega
              have h2 : (dBv * 3#64 + 2#64).toNat = 3 * dBv.toNat + 2 := by
                rw [bv64_add_toNat_eq (by rw [h1]; change _ + 2 < 2 ^ 64; omega), h1]; rfl
              rw [bv64_mul8_toNat_fast (by rw [h2]; omega), h2]; omega
            have hd31' : (dBv.toNat * (3 % 2 ^ 64) + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                3 * dBv.toNat + 1 := by omega
            sym =>
              fsteps_nogrp
              all_goals ftactic => try exact hret0
              ftactic =>
                have hpkLo := bv64_toInt_gt_neg53 (by assumption)
                have hpkHi := bv64_toInt_lt_pos53 (by assumption)
                rw [pathWs_getElem_eq_getD (by omega) hd31'] at hpkLo hpkHi
                refine wp_join_grp_mem (fun () => True) ?_ ?_
              · ftactic =>
                  rintro ⟨⟩ _
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hdn := bv64_toNat_add_one (x := dBv) (by omega)
                        change depthBv.toNat - (dBv + 1#64).toNat < depthBv.toNat - dBv.toNat
                        omega
                    · tactic =>
                        have hdn := bv64_toNat_add_one (x := dBv) (by omega)
                        exact ⟨rfl, by change (dBv + 1#64).toNat ≤ _; omega⟩
              · ftactic =>
                  rintro Jnext hJnext
                  refine wp_let_cmp_eq_split (fun hpvEq => ?_) (fun _ => by
                    simp only [wp]; exact hJnext () trivial)
                  have hpvD : pathWs.getD (3 * dBv.toNat) 0#64 = varTidBv := by
                    rw [← pathWs_getElem_eq_getD (by omega) hd3]; exact hpvEq
                  refine wp_join_grp_mem (fun () => True) ?_ ?_
                · ftactic =>
                    rintro ⟨⟩ _
                    refine wp_bb_dir1_check (hJnext () trivial) fun hd1 hvc hcc => ?_
                    rw [pathWs_getElem_eq_getD (by omega) hd32] at hd1
                    rw [pathWs_getElem_eq_getD (by omega) hd31] at hcc
                    exact hQ 1#64 (Or.inr rfl) fun _ =>
                      bb_path_match_close hnvPos hvi1 hviLt hdLt' hhCase
                        (by rw [hpvD, hvtE]) hpkLo hpkHi (Or.inr ⟨hd1, hvc, hcc⟩)
                · ftactic =>
                    rintro Jp1 hJp1
                    refine wp_bb_dir0_check (hJp1 () trivial) fun hd0 hvc hneg => ?_
                    rw [pathWs_getElem_eq_getD (by omega) hd32] at hd0
                    rw [pathWs_getElem_eq_getD (by omega) hd31] at hneg
                    exact hQ 1#64 (Or.inr rfl) fun _ =>
                      bb_path_match_close hnvPos hvi1 hviLt hdLt' hhCase
                        (by rw [hpvD, hvtE]) hpkLo hpkHi (Or.inl ⟨hd0, hvc, hneg⟩)
          · exact hret0
  · rintro Jv hJv
    refine wp_join_grp_mem (fun () => True) ?_ ?_
    · rintro ⟨⟩ _
      sym =>
        fsteps_nogrp
        all_goals ftactic => try exact hret0
        · tactic =>
            have hv1 : 1 ≤ v1Bv.toNat := by bv_omega
            have hvLt : v1Bv.toNat < nVarsBv.toNat := by bv_omega
            have hv0z : v0Bv = 0#64 := by assumption
            have hv0n : (rd64Bs hypBytes 8).toNat = 0 := by
              have := congrArg BitVec.toNat (hv0R.symm.trans hv0z); simpa using this
            refine ⟨hv1, hvLt, Or.inr ?_⟩
            rw [hhEq, hv0n, congrArg BitVec.toNat hv1R, congrArg BitVec.toInt hc0R,
              congrArg BitVec.toInt hc1R]; rfl
    · rintro Je hJe
      sym =>
        fsteps_nogrp
        · tactic =>
            have hv1 : 1 ≤ v0Bv.toNat := by bv_omega
            have hvLt : v0Bv.toNat < nVarsBv.toNat := by bv_omega
            have hv1z : v1Bv = 0#64 := by assumption
            have hv1n : (rd64Bs hypBytes 24).toNat = 0 := by
              have := congrArg BitVec.toNat (hv1R.symm.trans hv1z); simpa using this
            refine ⟨hv1, hvLt, Or.inl ?_⟩
            rw [hhEq, hv1n, congrArg BitVec.toNat hv0R, congrArg BitVec.toInt hc0R,
              congrArg BitVec.toInt hc1R]; rfl
        · tactic => trivial
        · tactic => trivial
        · tactic => trivial

/-! ## 2. Pure & Memory Helpers for `sc_check_bb_leaf` -/

private theorem wp_match_bb_path_bound_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMatch : Γ.Has "sc_match_bb_path_bound" scMatchBbPathBoundSpec)
    {prob : SundanceProb} {pathWs : List (BitVec 64)} {vmapBytes hypBytes : List UInt8}
    {pathPtr depth vmapPtr nVars hypPtr : BitVec 64} {h : Linarith.LinHyp}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (array (t := i64) pathPtr pathWs ⋆ bytes vmapPtr vmapBytes ⋆
      bytes hypPtr hypBytes ⋆ R) m)
    (hnvPos : 0 < nVars.toNat) (hnvLe : nVars.toNat ≤ 4096)
    (hdepLe : depth.toNat ≤ 32) (h3dLe : 3 * depth.toNat ≤ pathWs.length)
    (hpwLe : pathWs.length ≤ 96) (hvmLen : vmapBytes.length = 4 * (1 + nVars.toNat))
    (hhyp8 : 8 ≤ hypBytes.length) (hhyp60 : hypBytes.length < 2 ^ 60)
    (hhypLen : hypBytes.length = 8 * (1 + 2 * (((rd64Bs hypBytes 0).toNat / 256) % 2 ^ 24)))
    (hnt24 : (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24)
    (hdec : linHypFromBytes hypBytes = some h)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        let vmap := vmapListFromBytes vmapBytes nVars.toNat
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          (∀ d < depth.toNat,
            bbPathEntryProp prob M ρ
              (pathWs.getD (3 * d) 0#64).toNat
              (pathWs.getD (3 * d + 1) 0#64).toInt
              (pathWs.getD (3 * d + 2) 0#64).toNat) →
          Linarith.LinHyp.holds (mkLfkIntCtx prob M ρ vmap nVars.toNat) h) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_match_bb_path_bound"
      (Arg.var pathPtr, Arg.var depth, Arg.var vmapPtr, Arg.var nVars, Arg.var hypPtr, ())
      k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hMatch (pathPtr, depth, vmapPtr, nVars, hypPtr, ()) m _ X
      ⟨prob, pathWs, vmapBytes, hypBytes, h, R, hm, hnvPos, hnvLe, hdepLe, h3dLe, hpwLe,
       hvmLen, hhyp8, hhyp60, hhypLen, hnt24, hdec, fun rc h01 hok => hk rc h01 hok⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_let_sub_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var a, Arg.var b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_leaf_wlen_check_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {lw nv lpLen : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m)
    (hk : (nv * 8#64 + 1024#64).toNat ≤ lw.toNat → lw.toNat < 2 ^ 32 →
      wp Γ Q X (k (lpLen >>> (3 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var nv, Arg.imm 8, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (Arg.var p3.fst, Arg.imm 1024, ())) fun p4 =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var lw, Arg.var p4.fst, ())) fun r1 =>
      .jnz (Arg.var r1.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide))
        (Arg.var lw, Arg.imm 0x100000000#64, ())) fun r2 =>
      .jnz (Arg.var r2.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.lshr i64) (Arg.var lpLen, Arg.imm 3, ())) k))) m := by
  sym => fsteps_nogrp; tactic => exact hk (by bv_omega) (by bv_omega)

private def bbLeafStart (hs : List (Nat × Nat)) (posW : Nat) : Prop :=
  match hs with | [] => posW = 2 | (p, _) :: _ => p = 2

private def bbLeafHeadEq (hs : List (Nat × Nat)) (off : Nat) : Prop :=
  match hs with | [] => True | (p, _) :: _ => p = off

private def BbLeafHypLoopInv (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
    (probBytes certBytes vmapBytes lpBytes : List UInt8) (factTerms : List (BitVec 32))
    (pathWs : List (BitVec 64)) (stepIdx : Nat) (concl : TermId)
    (vmapPtr lpPtr pathPtr leafWork : BitVec 64)
    (nVars nHyps plenW depth leafWLen : Nat) (F : Mem 64 → Prop)
    (s : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let (posW, hi, ()) := s
  hi.toNat ≤ nHyps ∧ posW.toNat ≤ plenW ∧
  (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
    bytes lpPtr lpBytes ⋆ bytes vmapPtr vmapBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i64) pathPtr pathWs ⋆
    region leafWork leafWLen ⋆ F) ml ∧
  ∃ hs : List (Nat × Nat), hs.length = hi.toNat ∧
    bbLeafStart hs posW.toNat ∧
    (match hs.getLast? with
      | none => posW.toNat = 2 | some (p, nt) => posW.toNat = p + 1 + 2 * nt) ∧
    (∀ idx, idx + 1 < hs.length →
      match hs[idx]?, hs[idx + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True) ∧
    (∀ (idx p nt : Nat), hs[idx]? = some (p, nt) →
      p < plenW ∧ nt < 2 ^ 24 ∧ nt = (rd64Bs lpBytes (8 * p)).toNat / 256 ∧
      p + 1 + 2 * nt ≤ plenW ∧
      ∃ h, linHypFromBytes (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) = some h ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
          (∀ d < depth,
            bbPathEntryProp prob M (defaultVarEnv M)
              (pathWs.getD (3 * d) 0#64).toNat
              (pathWs.getD (3 * d + 1) 0#64).toInt
              (pathWs.getD (3 * d + 2) 0#64).toNat) →
          Linarith.LinHyp.holds
            (mkLfkIntCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars) h)

private theorem bb_decodeTerms_eq {ws : List (BitVec 64)} {bs : List UInt8}
    (hbo : bytes64 ws = bs) {off : Nat} :
    ∀ (nt j : Nat), off + 1 + 2 * (j + nt) ≤ ws.length →
      Linarith.decodeTerms ws (off + 1 + 2 * j) nt =
        ((List.range nt).map fun i =>
          { var := (rd64Bs (sliceBytes bs (8 * off) (8 * (1 + 2 * (j + nt))))
              (8 * (1 + 2 * (j + i)))).toNat
            coeff := (rd64Bs (sliceBytes bs (8 * off) (8 * (1 + 2 * (j + nt))))
              (8 * (2 + 2 * (j + i)))).toBitVec.toInt })
  | 0, _, _ => rfl
  | nt + 1, j, hle => by
    unfold Linarith.decodeTerms
    have hrange : List.range (nt + 1) = 0 :: (List.range nt).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.map_cons, List.map_map]
    have hbo' : bytesOf (t := i64) ws = bs := hbo
    have hvar : (ws.getD (off + 1 + 2 * j) 0#64).toNat =
        (rd64Bs (sliceBytes bs (8 * off) (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (1 + 2 * (j + 0)))).toNat := by
      simp only [Nat.add_zero]
      rw [rd64Bs_sliceBytes_eq (by omega),
        show 8 * off + 8 * (1 + 2 * j) = 8 * (off + 1 + 2 * j) by omega]
      exact (congrArg BitVec.toNat (bytesOf_i64_getD_rd64Bs hbo' (by omega))).symm
    have hcoef : (ws.getD (off + 1 + 2 * j + 1) 0#64).toInt =
        (rd64Bs (sliceBytes bs (8 * off) (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (2 + 2 * (j + 0)))).toBitVec.toInt := by
      simp only [Nat.add_zero]
      rw [rd64Bs_sliceBytes_eq (by omega),
        show 8 * off + 8 * (2 + 2 * j) = 8 * (off + 1 + 2 * j + 1) by omega]
      exact (congrArg BitVec.toInt (bytesOf_i64_getD_rd64Bs hbo' (by omega))).symm
    dsimp only; rw [List.cons.injEq]; constructor
    · simp only [hvar, hcoef]
    · have ih := bb_decodeTerms_eq hbo (off := off) nt (j + 1) (by omega)
      rw [show j + 1 + nt = j + (nt + 1) by omega] at ih
      rw [show off + 1 + 2 * j + 2 = off + 1 + 2 * (j + 1) by omega, ih]
      apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]
      rw [show j + 1 + i = j + (i + 1) by omega]

private theorem bb_decodeHyps_of_loop {pws : List (BitVec 64)} {lpBytes : List UInt8}
    (hbo : bytes64 pws = lpBytes) (hs : List (Nat × Nat)) :
    ∀ (off : Nat),
      (∀ (idx : Nat) (p nt : Nat), hs[idx]? = some (p, nt) →
        p < pws.length ∧ nt < 2 ^ 24 ∧ nt = (pws.getD p 0#64).toNat / 256 ∧
        p + 1 + 2 * nt ≤ pws.length ∧
        ∃ k, Linarith.decodeKind ((pws.getD p 0#64).toNat % 256) = some k) →
      bbLeafHeadEq hs off →
      (∀ idx, idx + 1 < hs.length →
        match hs[idx]?, hs[idx + 1]? with
        | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
        | _, _ => True) →
      let endOff := match hs.getLast? with | none => off | some (p, nt) => p + 1 + 2 * nt
      ∃ (hyps : List Linarith.LinHyp),
        Linarith.decodeHyps pws hs.length off = some (hyps, endOff) ∧
        hyps.length = hs.length ∧
        ∀ (idx p nt : Nat) (h : Linarith.LinHyp),
          hs[idx]? = some (p, nt) → hyps[idx]? = some h →
          linHypFromBytes (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) = some h := by
  induction hs with
  | nil => intro off _ _ _; exact ⟨[], rfl, rfl, fun _ _ _ _ h => by cases h⟩
  | cons hd tl ih =>
    intro off hall hhd hchain
    rcases hd with ⟨p, nt⟩
    dsimp only [bbLeafHeadEq] at hhd; subst hhd
    obtain ⟨hpLt, hntLt, hntEq, hfit, hk, hkDec⟩ := hall 0 p nt rfl
    have hntMod : ((pws.getD p 0#64).toNat / 256) % 2 ^ 24 = nt := by
      rw [← hntEq, Nat.mod_eq_of_lt hntLt]
    have htl_hd : bbLeafHeadEq tl (p + 1 + 2 * nt) := by
      cases tl with | nil => trivial | cons hd2 _ => exact hchain 0 (by simp)
    obtain ⟨rest, hdecR, hlenR, hmemR⟩ := ih (p + 1 + 2 * nt)
      (fun idx p' nt' hg => hall (idx + 1) p' nt' hg) htl_hd
      (fun idx hi => hchain (idx + 1) (by simp at hi ⊢; omega))
    have hdec := lfk_decodeHyps_step hpLt hkDec (by rw [hntMod]; exact hfit)
      (by rw [hntMod]; exact hdecR)
    have hend : (match ((p, nt) :: tl).getLast? with
        | none => p | some (p', nt') => p' + 1 + 2 * nt') =
        (match tl.getLast? with
        | none => p + 1 + 2 * nt | some (p', nt') => p' + 1 + 2 * nt') := by cases tl <;> rfl
    rw [hend]
    refine ⟨⟨hk, Linarith.decodeTerms pws (p + 1) nt⟩ :: rest, ?_, by simp [hlenR], ?_⟩
    · simpa only [List.length_cons, hntMod] using hdec
    · intro idx p' nt' h' hget1 hget2
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget1 hget2
        obtain ⟨rfl, rfl⟩ := hget1; subst hget2
        have hbo' : bytesOf (t := i64) pws = lpBytes := hbo
        have hrd0 : (rd64Bs (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) 0).toNat =
            (pws.getD p 0#64).toNat := by
          rw [rd64Bs_sliceBytes_eq (by omega), Nat.add_zero]
          exact congrArg BitVec.toNat (bytesOf_i64_getD_rd64Bs hbo' hpLt)
        unfold linHypFromBytes; simp only [hrd0, hkDec, hntMod]; congr 1; congr 1
        have hdt := bb_decodeTerms_eq hbo (off := p) nt 0 (by omega)
        simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using hdt.symm
      | succ idx' => exact hmemR idx' p' nt' h' hget1 hget2

private theorem bb_leaf_assumps_iff {prob : SundanceProb} (M : Model (probToSig prob))
    (ρ : VarEnv M) {pathWs : List (BitVec 64)} {depth : Nat} :
    (∀ P ∈ ((List.range depth).reverse.map fun d =>
        bbPathEntryProp prob M ρ (pathWs.getD (3 * d) 0#64).toNat
          (pathWs.getD (3 * d + 1) 0#64).toInt (pathWs.getD (3 * d + 2) 0#64).toNat), P) →
    ∀ d < depth,
      bbPathEntryProp prob M ρ (pathWs.getD (3 * d) 0#64).toNat
        (pathWs.getD (3 * d + 1) 0#64).toInt (pathWs.getD (3 * d + 2) 0#64).toNat := by
  intro hall d hd
  apply hall
  refine List.mem_map.mpr ⟨d, List.mem_reverse.mpr (List.mem_range.mpr hd), rfl⟩

private theorem bb_leaf_hypsHold_of_idx {α : Type} [Lean.Grind.IntModule α] [LE α] [LT α]
    (ctx : Lean.Grind.Linarith.Context α) :
    ∀ (hs : List Linarith.LinHyp),
      (∀ (idx : Nat) (h : Linarith.LinHyp), hs[idx]? = some h → h.holds ctx) →
      Linarith.hypsHold ctx hs
  | [], _ => trivial
  | h :: rest, hall =>
    ⟨hall 0 h rfl, bb_leaf_hypsHold_of_idx ctx rest fun idx h' hg =>
      hall (idx + 1) h' (by simpa using hg)⟩

private theorem bb_leaf_valid_sound {prob : SundanceProb}
    {vmapBytes lpBytes : List UInt8} {factTerms : List (BitVec 32)} {pathWs : List (BitVec 64)}
    {nodes : Array BbTreeNode} {idx stepIdx nVars lpLen depth : Nat} {nd : BbTreeNode}
    {concl : TermId} {h1Bv : BitVec 64} {hs : List (Nat × Nat)} {pws : List (BitVec 64)}
    (hnd : nodes[idx]? = some nd) (htag : nd.tag = .leafLfk)
    (hlpBLen : lpBytes.length = lpLen) (hlpGe : 16 ≤ lpLen) (hlpMod8 : lpLen % 8 = 0)
    (hh1R : h1Bv = (rd64Bs lpBytes 8).toBitVec)
    (hhsLen : hs.length = (h1Bv &&& 0xFFFFFFFF#64).toNat)
    (hpwsBo : bytes64 pws = lpBytes)
    (hwit : Spec.LfkUnsatWitness pws)
    (hhsStart : bbLeafHeadEq hs 2)
    (hhsChain : ∀ i, i + 1 < hs.length →
      match hs[i]?, hs[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True)
    (hhsAll : ∀ (i p nt : Nat), hs[i]? = some (p, nt) →
      p < lpLen / 8 ∧ nt < 2 ^ 24 ∧ nt = (rd64Bs lpBytes (8 * p)).toNat / 256 ∧
      p + 1 + 2 * nt ≤ lpLen / 8 ∧
      ∃ h, linHypFromBytes (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) = some h ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
          (∀ d < depth,
            bbPathEntryProp prob M (defaultVarEnv M)
              (pathWs.getD (3 * d) 0#64).toNat
              (pathWs.getD (3 * d + 1) 0#64).toInt
              (pathWs.getD (3 * d + 2) 0#64).toNat) →
          Linarith.LinHyp.holds
            (mkLfkIntCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars) h) :
    ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes idx
        ((List.range depth).reverse.map fun d =>
          bbPathEntryProp prob M (defaultVarEnv M)
            (pathWs.getD (3 * d) 0#64).toNat
            (pathWs.getD (3 * d + 1) 0#64).toInt
            (pathWs.getD (3 * d + 2) 0#64).toNat) := by
  have hpwsLen : pws.length = lpLen / 8 := by
    have := bytes64_length_eq pws; rw [hpwsBo, hlpBLen] at this; omega
  have hnhEq : hs.length = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    rw [hhsLen]
    have h1 : (rd64Bs lpBytes 8).toNat = (pws.getD 1 0#64).toNat :=
      congrArg BitVec.toNat (bytesOf_i64_getD_rd64Bs (bs := lpBytes) hpwsBo (k := 1) (by omega))
    have h2 : (h1Bv &&& 0xFFFFFFFF#64).toNat = (rd64Bs lpBytes 8).toNat % 2 ^ 32 := by
      rw [bv64_and_u32_toNat, hh1R]; rfl
    rw [h2, h1]
  obtain ⟨hyps, hdec, hlenH, hlink⟩ := bb_decodeHyps_of_loop hpwsBo hs 2
    (fun i p nt hg => by
      obtain ⟨hp, hnt, hntE, hfi, hyp, hhd, _⟩ := hhsAll i p nt hg
      have hrpN : (rd64Bs lpBytes (8 * p)).toNat = (pws.getD p 0#64).toNat :=
        congrArg BitVec.toNat (bytesOf_i64_getD_rd64Bs hpwsBo (by omega : p < pws.length))
      have hkd : ∃ k, Linarith.decodeKind ((pws.getD p 0#64).toNat % 256) = some k := by
        unfold linHypFromBytes at hhd; dsimp only at hhd
        rw [rd64Bs_sliceBytes_eq (by omega), Nat.add_zero, hrpN] at hhd
        cases hdk : Linarith.decodeKind ((pws.getD p 0#64).toNat % 256) with
        | none => rw [hdk] at hhd; cases hhd
        | some k => exact ⟨k, rfl⟩
      exact ⟨by omega, hnt, by rw [← hrpN]; exact hntE, by omega, hkd⟩)
    hhsStart hhsChain
  intro M hM hF hnc
  refine bbTreeValid_leafInt M (defaultVarEnv M)
    (ctx := mkLfkIntCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars)
    hnd htag hwit (by rw [← hnhEq]; exact hdec) ?_
  intro hass
  have hpath := bb_leaf_assumps_iff M (defaultVarEnv M) hass
  refine bb_leaf_hypsHold_of_idx _ hyps fun i h hg => ?_
  have hiLt : i < hs.length := by
    have : i < hyps.length := by
      cases Nat.lt_or_ge i hyps.length with
      | inl hlt => exact hlt
      | inr hge => rw [List.getElem?_eq_none hge] at hg; cases hg
    omega
  obtain ⟨⟨p, nt⟩, hhs⟩ : ∃ pr, hs[i]? = some pr := ⟨hs[i], List.getElem?_eq_getElem hiLt⟩
  obtain ⟨_, _, _, _, h', hh', hhOk⟩ := hhsAll i p nt hhs
  have heq : h' = h := Option.some.inj (hh'.symm.trans (hlink i p nt h hhs hg))
  subst heq
  exact hhOk M hM hF hnc hpath

private theorem bb_bytes_split_prefix_aux_two {p : BitVec 64} {bs : List UInt8}
    {auxOff aOff aLen bOff bLen : Nat}
    (haEnd : auxOff + aOff + aLen ≤ bs.length) (hbEnd : auxOff + bOff + bLen ≤ bs.length)
    (hdisj : aOff + aLen ≤ bOff) (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes p bs =
        (bytes p (bs.take auxOff) ⋆
          bytes (p + BitVec.ofNat 64 (auxOff + aOff)) (sliceBytes bs (auxOff + aOff) aLen) ⋆
          bytes (p + BitVec.ofNat 64 (auxOff + bOff))
            (sliceBytes bs (auxOff + bOff) bLen) ⋆ F) := by
  have h1 := bytes_split_sliceBytes p bs 0 auxOff (by omega) hfit
  simp only [Nat.zero_add, List.take_zero, ptr_add_zero, sliceBytes, List.drop_zero] at h1
  have hdropLen : (bs.drop auxOff).length = bs.length - auxOff := by simp
  obtain ⟨F0, h2⟩ := bytes_split_two_disjoint (p + BitVec.ofNat 64 auxOff) (bs.drop auxOff)
    aOff aLen bOff bLen (by omega) (by omega) (Or.inl hdisj) (by omega)
  have hpa : p + BitVec.ofNat 64 auxOff + BitVec.ofNat 64 aOff =
      p + BitVec.ofNat 64 (auxOff + aOff) := ptr_add_ofNat_assoc p auxOff aOff
  have hpb : p + BitVec.ofNat 64 auxOff + BitVec.ofNat 64 bOff =
      p + BitVec.ofNat 64 (auxOff + bOff) := ptr_add_ofNat_assoc p auxOff bOff
  have hsa : sliceBytes (bs.drop auxOff) aOff aLen = sliceBytes bs (auxOff + aOff) aLen := by
    simp only [sliceBytes, List.drop_drop]
  have hsb : sliceBytes (bs.drop auxOff) bOff bLen = sliceBytes bs (auxOff + bOff) bLen := by
    simp only [sliceBytes, List.drop_drop]
  rw [hpa, hpb, hsa, hsb] at h2
  refine ⟨bytes p [] ⋆ F0, ?_⟩
  rw [h1, h2]; funext m; apply propext
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem wp_justify_lfk_hyp_bb {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hJust : Γ.Has "sc_justify_lfk_hyp" scJustifyLfkHypSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes vmapBytes hypBytes : List UInt8}
    {factTerms : List (BitVec 32)} {stepIdx nVars arithSort : Nat}
    {step : DecodedStep} {h : Linarith.LinHyp}
    {soff vmapPtr nvAndSort hypPtr scratchPtr : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (hcert : decodeCertBytes? certBytes = some cert)
    (hcdag : CertDagWf prob cert) (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hcs : st.curStep.toNat = stepIdx) (hstep : cert.steps[stepIdx]? = some step)
    (hconcl : step.hdr.concl.toNat < prob.nodes.size) (hft : factTerms.length = cert.steps.size)
    (hsoff : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hnvEq : nvAndSort.toNat % 2 ^ 32 = nVars) (hasEq : nvAndSort.toNat / 2 ^ 32 = arithSort)
    (hnvPos : 0 < nVars) (hnvLe : nVars ≤ 4097) (hasLe : arithSort ≤ 1)
    (hvmLen : vmapBytes.length = 4 * (1 + nVars))
    (hhyp8 : 8 ≤ hypBytes.length) (hhyp60 : hypBytes.length < 2 ^ 60)
    (hhypLen : hypBytes.length = 8 * (1 + 2 * (((rd64Bs hypBytes 0).toNat / 256) % 2 ^ 24)))
    (hnt24 : (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24)
    (hdec : linHypFromBytes hypBytes = some h)
    (hvmapOk : ∀ v, 1 ≤ v → v < nVars →
      let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
      vt < prob.nodes.size ∧ ∃ vn, prob.nodes[vt]? = some vn ∧
      ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        vsr.kind = if arithSort = 0 then .int else .real)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region scratchPtr (8 * nVars + 1024) ⋆ R) m)
    (hk : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region scratchPtr (8 * nVars + 1024) ⋆ R) m' →
      (rc = 1#64 →
        let vmap := vmapListFromBytes vmapBytes nVars
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          let _ : RealField M.R := M.realField
          if arithSort = 0 then
            Linarith.LinHyp.holds (mkLfkIntCtx prob M (defaultVarEnv M) vmap nVars) h
          else
            Linarith.LinHyp.holds (mkLfkRealCtx prob M (defaultVarEnv M) vmap nVars) h) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_justify_lfk_hyp"
      (Arg.var st.workPtr, Arg.var soff, Arg.var vmapPtr, Arg.var nvAndSort,
       Arg.var hypPtr, Arg.var scratchPtr, ()) k) m := by
  simp only [wp]
  refine ⟨fun r m' => wp Γ Q X (k r) m', X,
    hJust (st.workPtr, soff, vmapPtr, nvAndSort, hypPtr, scratchPtr, ()) m _ X ?_,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine ⟨st, prob, cert, probBytes, certBytes, vmapBytes, hypBytes, factTerms, stepIdx, step, h,
    R, rfl, hprob, hwf, htyp, hcert, hcdag, hnpn, hcs, hstep, hconcl, hft, hsoff,
    by rw [hnvEq]; exact hnvPos, by rw [hnvEq]; exact hnvLe, by rw [hasEq]; exact hasLe,
    by rw [hnvEq]; exact hvmLen, hhyp8, hhyp60, hhypLen, hnt24, hdec,
    by rw [hnvEq, hasEq]; exact hvmapOk, by rw [hnvEq]; exact hm,
    fun rc m' h01 hm' hok => hk rc m' h01 (by rw [← hnvEq]; exact hm')
      (by rw [← hnvEq, ← hasEq]; exact hok)⟩

private theorem bb_leaf_loop_mem_split {st : SundanceStateView}
    {probBytes certBytes : List UInt8} {factTerms : List (BitVec 32)} {pathWs : List (BitVec 64)}
    {auxBase lpOff vmapOff pathPtr leafWork : BitVec 64}
    {auxOff lpLen vmapLen leafWLen : Nat} {R : Mem 64 → Prop} {mem : Mem 64}
    (habEq : auxBase.toNat = auxOff)
    (hlpEnd : auxOff + lpOff.toNat + lpLen ≤ certBytes.length)
    (hvmEnd : auxOff + vmapOff.toNat + vmapLen ≤ certBytes.length)
    (hdisj : lpOff.toNat + lpLen ≤ vmapOff.toNat) (h60 : certBytes.length < 2 ^ 60)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ R) mem) :
    ∃ Floop : Mem 64 → Prop,
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take auxOff) ⋆
        bytes (st.certPtr + auxBase + lpOff)
          (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
        bytes (st.certPtr + auxBase + vmapOff)
          (sliceBytes certBytes (auxOff + vmapOff.toNat) vmapLen) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ Floop) mem ∧
      ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take auxOff) ⋆
        bytes (st.certPtr + auxBase + lpOff)
          (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
        bytes (st.certPtr + auxBase + vmapOff)
          (sliceBytes certBytes (auxOff + vmapOff.toNat) vmapLen) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ Floop) m' →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ R) m' := by
  have hlpPtr := bv64_add_ofNat2_fast st.certPtr auxBase lpOff habEq rfl (by omega)
  have hvmPtr := bv64_add_ofNat2_fast st.certPtr auxBase vmapOff habEq rfl (by omega)
  obtain ⟨Fcert, hsp⟩ := bb_bytes_split_prefix_aux_two (p := st.certPtr) (bs := certBytes)
    (auxOff := auxOff) (aOff := lpOff.toNat) (aLen := lpLen)
    (bOff := vmapOff.toNat) (bLen := vmapLen) (by omega) (by omega) hdisj (by omega)
  refine ⟨Fcert ⋆ R, ?_, ?_⟩
  · rw [hsp] at hm; rw [hlpPtr, hvmPtr]; framecalc using hm
  · intro m' hm'; rw [hsp]; rw [hlpPtr, hvmPtr] at hm'; framecalc using hm'

private theorem bb_leaf_hyp_step_mem {st : SundanceStateView}
    {probBytes certPrefix lpBytes vmapBytes : List UInt8}
    {factTerms : List (BitVec 32)} {pathWs : List (BitVec 64)}
    {lpPtr vmapPtr pathPtr leafWork posW : BitVec 64}
    {nVars nt leafWLen : Nat} {Floop : Mem 64 → Prop} {mlH : Mem 64}
    (hp8 : (posW * 8#64).toNat = 8 * posW.toNat)
    (hfit : 8 * posW.toNat + 8 * (1 + 2 * nt) ≤ lpBytes.length)
    (h60 : lpBytes.length < 2 ^ 60)
    (hswGe : 8 * nVars + 1024 ≤ leafWLen) (hswLt : leafWLen < 2 ^ 60)
    (hmH : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPrefix ⋆ bytes lpPtr lpBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ Floop) mlH) :
    ∃ Rj : Mem 64 → Prop,
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPrefix ⋆ bytes vmapPtr vmapBytes ⋆
        bytes (lpPtr + posW * 8#64) (sliceBytes lpBytes (8 * posW.toNat) (8 * (1 + 2 * nt))) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region leafWork (8 * nVars + 1024) ⋆ (array (t := i64) pathPtr pathWs ⋆ Rj)) mlH ∧
      ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPrefix ⋆ bytes vmapPtr vmapBytes ⋆
        bytes (lpPtr + posW * 8#64) (sliceBytes lpBytes (8 * posW.toNat) (8 * (1 + 2 * nt))) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region leafWork (8 * nVars + 1024) ⋆ (array (t := i64) pathPtr pathWs ⋆ Rj)) m' →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes st.certPtr certPrefix ⋆ bytes lpPtr lpBytes ⋆ bytes vmapPtr vmapBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ Floop) m' := by
  have hspH := bytes_split_sliceBytes lpPtr lpBytes (8 * posW.toNat) (8 * (1 + 2 * nt)) hfit
    (by omega)
  have hspW := region_split_eq (a := leafWork)
    (n1 := 8 * nVars + 1024) (n2 := leafWLen - (8 * nVars + 1024)) (n := leafWLen)
    (by omega) (by omega)
  have hptr : lpPtr + posW * 8#64 = lpPtr + BitVec.ofNat 64 (8 * posW.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [hp8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨bytes lpPtr (lpBytes.take (8 * posW.toNat)) ⋆
    bytes (lpPtr + BitVec.ofNat 64 (8 * posW.toNat + 8 * (1 + 2 * nt)))
      (lpBytes.drop (8 * posW.toNat + 8 * (1 + 2 * nt))) ⋆
    region (leafWork + BitVec.ofNat 64 (8 * nVars + 1024)) (leafWLen - (8 * nVars + 1024)) ⋆
    Floop, ?_, ?_⟩
  · rw [hspH, hspW] at hmH; rw [hptr]; framecalc using hmH
  · intro m' hm'; rw [hspH, hspW]; rw [hptr] at hm'; framecalc using hm'

private theorem bb_leaf_lfk_mem_pack {st : SundanceStateView}
    {probBytes certBytes : List UInt8} {factTerms : List (BitVec 32)} {pathWs : List (BitVec 64)}
    {auxBase lpOff lcOff pathPtr leafWork : BitVec 64}
    {auxOff lpLen lcLen leafWLen : Nat} {R : Mem 64 → Prop} {mlH : Mem 64}
    (habEq : auxBase.toNat = auxOff)
    (hlpEnd : auxOff + lpOff.toNat + lpLen ≤ certBytes.length)
    (hlcEnd : auxOff + lcOff.toNat + lcLen ≤ certBytes.length)
    (hdisj : lpOff.toNat + lpLen ≤ lcOff.toNat ∨ lcOff.toNat + lcLen ≤ lpOff.toNat)
    (h60 : certBytes.length < 2 ^ 60)
    (hmFull : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ R) mlH) :
    ∃ (wb : List UInt8) (Flk : Mem 64 → Prop),
      wb.length = leafWLen ∧
      (bytes (st.certPtr + auxBase + lpOff) (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
        bytes (st.certPtr + auxBase + lcOff) (sliceBytes certBytes (auxOff + lcOff.toNat) lcLen) ⋆
        bytes leafWork wb ⋆ Flk) mlH ∧
      ∀ wb' m', wb'.length = wb.length →
        (bytes (st.certPtr + auxBase + lpOff) (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
          bytes (st.certPtr + auxBase + lcOff) (sliceBytes certBytes (auxOff + lcOff.toNat) lcLen) ⋆
          bytes leafWork wb' ⋆ Flk) m' →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ R) m' := by
  obtain ⟨Flk0, hcbTwo⟩ := bytes_split_two_disjoint st.certPtr certBytes
    (auxOff + lpOff.toNat) lpLen (auxOff + lcOff.toNat) lcLen hlpEnd hlcEnd (by omega) (by omega)
  have hlpPtr := bv64_add_ofNat2_fast st.certPtr auxBase lpOff habEq rfl (by omega)
  have hlcPtr := bv64_add_ofNat2_fast st.certPtr auxBase lcOff habEq rfl (by omega)
  have hregW : (region leafWork leafWLen ⋆
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) pathPtr pathWs ⋆ R)) mlH := by framecalc using hmFull
  obtain ⟨wb, hwbLen, hmW⟩ := region_to_bytes_ex hregW
  refine ⟨wb, SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i64) pathPtr pathWs ⋆ Flk0 ⋆ R, hwbLen, ?_, ?_⟩
  · rw [hcbTwo] at hmW; rw [hlpPtr, hlcPtr]; framecalc using hmW
  · intro wb' m' hlen' hmF
    have hreg' : (region leafWork leafWLen ⋆
        (bytes (st.certPtr + auxBase + lpOff)
            (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
          bytes (st.certPtr + auxBase + lcOff)
            (sliceBytes certBytes (auxOff + lcOff.toNat) lcLen) ⋆
          SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          array (t := i64) pathPtr pathWs ⋆ Flk0 ⋆ R)) m' :=
      bytes_to_region_len (by rw [hlen', hwbLen]) (by framecalc using hmF)
    rw [hcbTwo]; rw [hlpPtr, hlcPtr] at hreg'; framecalc using hreg'

private theorem bbLeafHypLoopInv_snoc {st : SundanceStateView} {prob : SundanceProb}
    {cert : SundanceCert} {probBytes certBytes vmapBytes lpBytes : List UInt8}
    {factTerms : List (BitVec 32)} {pathWs : List (BitVec 64)} {stepIdx : Nat} {concl : TermId}
    {vmapPtr lpPtr pathPtr leafWork posW hi hhdrBv : BitVec 64}
    {nVars nHyps plenW depth leafWLen : Nat} {Floop : Mem 64 → Prop} {mlJ : Mem 64}
    {hs : List (Nat × Nat)} {hyp : Linarith.LinHyp}
    (hhiLt : hi.toNat < nHyps) (hhi64 : hi.toNat + 1 < 2 ^ 64)
    (hposLt : posW.toNat < plenW) (hntLt : (hhdrBv >>> (8 : Nat)).toNat < 2 ^ 24)
    (hntEq : (hhdrBv >>> (8 : Nat)).toNat = (rd64Bs lpBytes (8 * posW.toNat)).toNat / 256)
    (hfit : posW.toNat + 1 + 2 * (hhdrBv >>> (8 : Nat)).toNat ≤ plenW) (hplen64 : plenW < 2 ^ 60)
    (hmH' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes lpPtr lpBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ Floop) mlJ)
    (hhsLen : hs.length = hi.toNat) (hhsStart : bbLeafStart hs posW.toNat)
    (hhsEnd : match hs.getLast? with
      | none => posW.toNat = 2 | some (pl, ntl) => posW.toNat = pl + 1 + 2 * ntl)
    (hhsChain : ∀ i, i + 1 < hs.length →
      match hs[i]?, hs[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True)
    (hhsAll : ∀ (i p nt : Nat), hs[i]? = some (p, nt) →
      p < plenW ∧ nt < 2 ^ 24 ∧ nt = (rd64Bs lpBytes (8 * p)).toNat / 256 ∧
      p + 1 + 2 * nt ≤ plenW ∧
      ∃ h, linHypFromBytes (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) = some h ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
          (∀ d < depth,
            bbPathEntryProp prob M (defaultVarEnv M)
              (pathWs.getD (3 * d) 0#64).toNat
              (pathWs.getD (3 * d + 1) 0#64).toInt
              (pathWs.getD (3 * d + 2) 0#64).toNat) →
          Linarith.LinHyp.holds
            (mkLfkIntCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars) h)
    (hhypDec : linHypFromBytes
      (sliceBytes lpBytes (8 * posW.toNat) (8 * (1 + 2 * (hhdrBv >>> (8 : Nat)).toNat))) =
      some hyp)
    (hhypHolds : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      (∀ d < depth,
        bbPathEntryProp prob M (defaultVarEnv M)
          (pathWs.getD (3 * d) 0#64).toNat
          (pathWs.getD (3 * d + 1) 0#64).toInt
          (pathWs.getD (3 * d + 2) 0#64).toNat) →
      Linarith.LinHyp.holds
        (mkLfkIntCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars) hyp) :
    BbLeafHypLoopInv st prob cert probBytes certBytes vmapBytes lpBytes factTerms pathWs
      stepIdx concl vmapPtr lpPtr pathPtr leafWork nVars nHyps plenW depth leafWLen Floop
      (posW + 1#64 + 2#64 * (hhdrBv >>> (8 : Nat)), hi + 1#64, ()) mlJ := by
  let nt := (hhdrBv >>> (8 : Nat)).toNat
  have hhn := bv64_toNat_add_one hhi64
  have h2nt : (2#64 * (hhdrBv >>> (8 : Nat))).toNat = 2 * nt := by
    rw [bv64_mul_toNat_eq (by change 2 * nt < 2 ^ 64; omega)]; rfl
  have hpn : (posW + 1#64 + 2#64 * (hhdrBv >>> (8 : Nat))).toNat = posW.toNat + 1 + 2 * nt := by
    rw [bv64_add_toNat_eq, bv64_add_toNat_eq (by change posW.toNat + 1 < 2 ^ 64; omega), h2nt]; rfl
    rw [bv64_add_toNat_eq (by change posW.toNat + 1 < 2 ^ 64; omega), h2nt]
    change posW.toNat + 1 + 2 * nt < 2 ^ 64; omega
  obtain ⟨hs1, hs2, hs3⟩ := lfk_hyp_list_snoc (by cases hs <;> exact hhsStart)
    (by cases hgl : hs.getLast? with
        | none => rw [hgl] at hhsEnd; exact hhsEnd
        | some p => rw [hgl] at hhsEnd; exact hhsEnd) hhsChain
  refine ⟨by change (hi + 1#64).toNat ≤ nHyps; omega,
    by change (posW + 1#64 + 2#64 * _).toNat ≤ _; rw [hpn]; omega,
    hmH', hs ++ [(posW.toNat, nt)], by simp [hhsLen, hhn],
    by rw [hpn]; exact hs1, by rw [hpn]; exact hs2, hs3, fun i p' nt' hget => ?_⟩
  by_cases hlt : i < hs.length
  · rw [List.getElem?_append_left hlt] at hget; exact hhsAll i p' nt' hget
  · have heq : i = hs.length := by
      have hlen' : i < (hs ++ [(posW.toNat, nt)]).length := by
        cases Nat.lt_or_ge i (hs ++ [(posW.toNat, nt)]).length with
        | inl h => exact h
        | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
      simp at hlen'; omega
    rw [List.getElem?_append_right (by omega), heq, Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    exact ⟨hposLt, hntLt, hntEq, hfit, hyp, hhypDec, hhypHolds⟩

theorem sc_check_bb_leaf_wp (Γ : Env)
    (hAlign8 : Γ.Has "sc_align8" scAlign8Spec)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hVmap : Γ.Has "sc_validate_vmap" scValidateVmapSpec)
    (hJust : Γ.Has "sc_justify_lfk_hyp" scJustifyLfkHypSpec)
    (hPath : Γ.Has "sc_match_bb_path_bound" scMatchBbPathBoundSpec)
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec) :
    ∀ xs m Q X, scCheckBbLeafSpec xs m Q X →
      Func.wp Γ sc_check_bb_leaf_body xs m Q X := by
  rintro ⟨statePtr, soff, nodePtr, pathPtr, depthBv, leafWork, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, pathWs, stepIdx, step, nodes, idx, nd,
     leafWLen, R, hstPtr, hprob, hwf, htyp, hcert, hcdag, hnpn, hcs, hstepAt, hconclLt, hftLen,
     hsoffStep, hndAt, hndTag, ⟨nodeOff, hnodePtr, hnodeEnd, _, _, _, _⟩, hdepLe, h3dLe, hpwLe,
     hlwAdd, hlwLe, hsw32, hm, hQ⟩
  subst hstPtr; unfold Func.wp sc_check_bb_leaf_body
  have hcv := CertWireView.of_decode hcert
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64
  have hch := hcv.hdr_eq; have hauxB := hcv.aux_bound
  have hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ R) m' →
      Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hret0M : Q (0#64, ()) mem := hret0 mem hm
  obtain ⟨⟨_, hcell0⟩, ⟨_, hcell16⟩, ⟨_, hcell32⟩, _, ⟨_, hcell104⟩, ⟨_, hcell112⟩⟩ :=
    sundanceStateAt_fields (m := mem) (by framecalc using hm)
  obtain ⟨Rcb, hcbMem⟩ : ∃ Rcb, (bytes st.certPtr certBytes ⋆ Rcb) mem :=
    ⟨_, by framecalc using hm⟩
  have hndSp := bytes_split_sliceBytes st.certPtr certBytes nodeOff 24 hnodeEnd (by omega)
  let ndBytes := sliceBytes certBytes nodeOff 24
  have hndBLen : ndBytes.length = 24 := by
    simp only [ndBytes, sliceBytes, List.length_take, List.length_drop]; omega
  obtain ⟨Rnd, hndMem⟩ : ∃ Rnd, (bytes nodePtr ndBytes ⋆ Rnd) mem := by
    rw [hndSp] at hcbMem; rw [hnodePtr]; exact ⟨_, by framecalc using hcbMem⟩
  dsimp only
  refine wp_load_cell64_0 hcell0 ?_; refine wp_load_cell64_off hcell16 ?_
  refine wp_certSec_imm hCertSec hcbMem hclen64 hclen60 ?_
  refine wp_rd32_imm hRd32 hcbMem hclen60 (by change 32 + 12 + 4 ≤ _; omega) ?_
  have habEq := certSecOff_bv64_toNat hch (6 : BitVec 64)
    (by change cert.hdr.layout.auxOff < 2 ^ 64; omega)
  have haxEq := rd32Bv64_eq_of_off (44 : BitVec 64) rfl hcv.auxBytes_eq
  generalize hgab : BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout
    (6 : BitVec 64).toNat) = auxBase
  generalize hgax : rd32Bv64 certBytes (44 : BitVec 64).toNat = auxBytes
  rw [hgab] at habEq; rw [hgax] at haxEq; clear hgab hgax; dsimp only
  change auxBase.toNat = cert.hdr.layout.auxOff at habEq
  refine wp_rd32_imm hRd32 hndMem (by omega) (by change 4 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hndMem (by omega) (by change 8 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hndMem (by omega) (by change 12 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hndMem (by omega) (by change 16 + 4 ≤ _; omega) ?_
  generalize hglpo : rd32Bv64 ndBytes (4 : BitVec 64).toNat = lpOff
  generalize hglpl : rd32Bv64 ndBytes (8 : BitVec 64).toNat = lpLen
  generalize hglco : rd32Bv64 ndBytes (12 : BitVec 64).toNat = lcOff
  generalize hglcl : rd32Bv64 ndBytes (16 : BitVec 64).toNat = lcLen
  clear hglpo hglpl hglco hglcl hndMem Rnd; dsimp only
  refine wp_let_cmp_ugt_ret0 hret0M fun hlpOffLe => ?_
  refine wp_let_sub_ugt_ret0 hret0M fun hlpLenLe' => ?_
  refine wp_let_cmp_ugt_ret0 hret0M fun hlcOffLe => ?_
  refine wp_let_sub_ugt_ret0 hret0M fun hlcLenLe' => ?_
  refine wp_let_and_ne0_ret0 hret0M fun hlpAnd0 => ?_
  refine wp_let_cmp_ult_imm_ret0 hret0M fun hlpGe16 => ?_; change 16 ≤ lpLen.toNat at hlpGe16
  refine wp_let_and_ne0_ret0 hret0M fun hlcAnd0 => ?_
  refine wp_let_cmp_ult_imm_ret0 hret0M fun hlcGe16 => ?_; change 16 ≤ lcLen.toNat at hlcGe16
  have hlpOffLe' : lpOff.toNat ≤ cert.hdr.auxBytes.toNat := by omega
  have hlpLenLe : lpLen.toNat ≤ cert.hdr.auxBytes.toNat - lpOff.toNat := by
    rw [bv64_sub_toNat_eq (by omega)] at hlpLenLe'; omega
  have hlcOffLe' : lcOff.toNat ≤ cert.hdr.auxBytes.toNat := by omega
  have hlcLenLe : lcLen.toNat ≤ cert.hdr.auxBytes.toNat - lcOff.toNat := by
    rw [bv64_sub_toNat_eq (by omega)] at hlcLenLe'; omega
  have hlpMod8 : lpLen.toNat % 8 = 0 := bv64_and7_eq0_mod8 hlpAnd0
  have hlcMod8 : lcLen.toNat % 8 = 0 := bv64_and7_eq0_mod8 hlcAnd0
  have hlpPtrEq : st.certPtr + auxBase + lpOff =
      st.certPtr + BitVec.ofNat 64 (cert.hdr.layout.auxOff + lpOff.toNat) :=
    bv64_add_ofNat2_fast st.certPtr auxBase lpOff habEq rfl (by omega)
  refine wp_join_grp_mem (fun () =>
    lpOff.toNat + lpLen.toNat ≤ lcOff.toNat ∨ lcOff.toNat + lcLen.toNat ≤ lpOff.toNat) ?_ ?_
  · rintro ⟨⟩ hdisj
    refine wp_let_add2 ?_; dsimp only
    have hlpSlice := bytes_split_sliceBytes st.certPtr certBytes
      (cert.hdr.layout.auxOff + lpOff.toNat) lpLen.toNat (by omega) (by omega)
    let lpBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + lpOff.toNat) lpLen.toNat
    have hlpBLen : lpBytes.length = lpLen.toNat := by
      simp only [lpBytes, sliceBytes, List.length_take, List.length_drop]; omega
    obtain ⟨Rlp, hlpBMem⟩ : ∃ Rlp, (bytes (st.certPtr + auxBase + lpOff) lpBytes ⋆ Rlp) mem := by
      rw [hlpSlice] at hcbMem; rw [hlpPtrEq]; exact ⟨_, by framecalc using hcbMem⟩
    refine wp_rd64_imm hRd64 hlpBMem (by omega) (by change 0 + 8 ≤ _; omega) ?_
    refine wp_rd64_imm hRd64 hlpBMem (by omega) (by change 8 + 8 ≤ _; omega) ?_
    have hh0R := rd64Bv64_eq_rd64Bs_of_off lpBytes (0 : BitVec 64) 0 rfl
    have hh1R := rd64Bv64_eq_rd64Bs_of_off lpBytes (8 : BitVec 64) 8 rfl
    generalize hgh0 : rd64Bv64 lpBytes (0 : BitVec 64).toNat = h0Bv
    generalize hgh1 : rd64Bv64 lpBytes (8 : BitVec 64).toNat = h1Bv
    rw [hgh0] at hh0R; rw [hgh1] at hh1R; clear hgh0 hgh1 hlpBMem Rlp; dsimp only
    refine wp_let_and_ne_imm_ret0 hret0M fun _ => ?_
    refine wp_let_lshr_imm (n := 32) rfl (by decide) ?_
    refine wp_let_and_imm ?_; dsimp only
    refine wp_let_cmp_eq_imm_ret0 hret0M fun hnvNe0 => ?_
    refine wp_let_cmp_ugt_imm_ret0 hret0M fun hnvLe' => ?_
    change (h0Bv >>> (32 : Nat)).toNat ≤ 4096 at hnvLe'
    refine wp_let_cmp_eq_imm_ret0 hret0M fun hnhNe0 => ?_
    have hnvPos : 0 < (h0Bv >>> (32 : Nat)).toNat := bv64_ne0_toNat_pos hnvNe0
    have hnhPos : 0 < (h1Bv &&& 0xFFFFFFFF#64).toNat := bv64_ne0_toNat_pos hnhNe0
    refine wp_join_grp_mem (fun (endAb, ()) =>
      lpOff.toNat + lpLen.toNat ≤ endAb.toNat ∧
      lcOff.toNat + lcLen.toNat ≤ endAb.toNat ∧
      endAb.toNat ≤ cert.hdr.auxBytes.toNat) ?_ ?_
    · rintro ⟨endAb, ⟨⟩⟩ ⟨hendLp, hendLc, hendLe⟩
      refine wp_align8_at hAlign8 ?_; dsimp only
      have hvaEq : (scAlign8Bv endAb).toNat = align8 endAb.toNat := scAlign8Bv_toNat (by omega)
      generalize hgvo : scAlign8Bv endAb = vmapOff
      rw [hgvo] at hvaEq; clear hgvo
      refine wp_let_vmap_bounds_ret0 hret0M fun hvoLe hvmLenB => ?_; dsimp only
      let nVars := (h0Bv >>> (32 : Nat)).toNat
      let nHyps := (h1Bv &&& 0xFFFFFFFF#64).toNat
      let vmapLen := 4 * (1 + nVars)
      have hvoGe : endAb.toNat ≤ vmapOff.toNat := by unfold align8 at hvaEq; omega
      have hvoLe' : vmapOff.toNat ≤ cert.hdr.auxBytes.toNat := by omega
      have hvmLenLe : (nVars + 1) * 4 ≤ cert.hdr.auxBytes.toNat - vmapOff.toNat := by
        change (((h0Bv >>> (32 : Nat)) + 1#64) * 4#64).toNat ≤ (auxBytes - vmapOff).toNat at hvmLenB
        rw [bv64_sub_toNat_eq (by omega),
          bv64_mul_toNat_eq (by rw [bv64_toNat_add_one (by omega)]; change _ * 4 < 2 ^ 64; omega),
          bv64_toNat_add_one (by omega)] at hvmLenB
        change (nVars + 1) * 4 ≤ _ at hvmLenB; omega
      let vmapBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + vmapOff.toNat) vmapLen
      have hvmBLen : vmapBytes.length = vmapLen := by
        simp only [vmapBytes, sliceBytes, List.length_take, List.length_drop]
        dsimp only [vmapLen, nVars] at hvmLenLe ⊢; omega
      have hvmPtrEq := bv64_add_ofNat2_fast st.certPtr auxBase vmapOff habEq rfl (by omega)
      have hvmSp := bytes_split_sliceBytes st.certPtr certBytes
        (cert.hdr.layout.auxOff + vmapOff.toNat) vmapLen
        (by dsimp only [vmapLen, nVars] at hvmLenLe ⊢; omega) (by omega)
      obtain ⟨Rvm, hvmBMem⟩ : ∃ Rvm,
          (bytes (st.certPtr + auxBase + vmapOff) vmapBytes ⋆ Rvm) mem := by
        rw [hvmSp] at hcbMem; rw [hvmPtrEq]; exact ⟨_, by framecalc using hcbMem⟩
      obtain ⟨R1, hpbVmMem⟩ : ∃ R1, (bytes st.probPtr probBytes ⋆
          bytes (st.certPtr + auxBase + vmapOff) vmapBytes ⋆ R1) mem := by
        rw [hvmSp] at hm; rw [hvmPtrEq]; exact ⟨_, by framecalc using hm⟩
      refine wp_rd32_imm hRd32 hvmBMem (by omega) (by change 0 + 4 ≤ _; omega) ?_
      generalize hgas : rd32Bv64 vmapBytes (0 : BitVec 64).toNat = arithSortBv
      clear hgas hvmBMem Rvm; dsimp only
      refine wp_let_cmp_ne_imm_ret0 hret0M fun has0 => ?_
      refine wp_validate_vmap_at hVmap hpbVmMem hprob hwf (by omega) (by change 1 ≤ _; omega)
        (by change 0 ≤ 1; omega) (by omega) fun rVm hrVm01 hrVmOk => ?_
      refine wp_let_cmp_eq_imm_ret0 hret0M fun hrVmNe => ?_
      have hvmapOk : ∀ v, 1 ≤ v → v < nVars →
          let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
          vt < prob.nodes.size ∧ ∃ vn, prob.nodes[vt]? = some vn ∧
          ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
            vsr.kind = if (0 : Nat) = 0 then .int else .real := by
        intro v hv1 hvLt
        simpa using hrVmOk (hrVm01.resolve_left hrVmNe) v hv1 hvLt
      clear hpbVmMem R1 hcell0 hcell16
      refine wp_load_cell64_off hcell32 ?_; refine wp_load_cell64_off hcell104 ?_
      refine wp_let_add_var ?_; dsimp only; refine wp_load_cell64_off hcell112 ?_
      refine wp_let_add_var ?_; dsimp only; refine wp_let_sub_var ?_; dsimp only
      refine wp_let_leaf_wlen_check_ret0 hret0M fun hlwGe _ => ?_; dsimp only
      have hlwEq : st.workPtr + st.subWorkOff + st.subWorkLen - leafWork =
          BitVec.ofNat 64 leafWLen := by
        rw [← hlwAdd, BitVec.add_comm leafWork, BitVec.add_sub_cancel]
      have hlwToNat : (st.workPtr + st.subWorkOff + st.subWorkLen - leafWork).toNat = leafWLen := by
        rw [hlwEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hswGe : 8 * nVars + 1024 ≤ leafWLen := by
        rw [hlwToNat, bv64_add_toNat_eq (by
          rw [bv64_mul8_toNat_fast (by omega)]; change _ + 1024 < 2 ^ 64; omega),
          bv64_mul8_toNat_fast (by omega)] at hlwGe
        change 8 * nVars + 1024 ≤ _ at hlwGe; omega
      have hplenW : (lpLen >>> (3 : Nat)).toNat = lpLen.toNat / 8 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      obtain ⟨Floop, hmLoop0, hback⟩ := bb_leaf_loop_mem_split habEq (lpOff := lpOff)
        (vmapOff := vmapOff) (lpLen := lpLen.toNat) (vmapLen := vmapLen)
        (by omega) (by dsimp only [vmapLen, nVars] at hvmLenLe ⊢; omega) (by omega) hclen60 hm
      refine wp_loop_inv (ts := [i64, i64])
        (BbLeafHypLoopInv st prob cert probBytes certBytes vmapBytes lpBytes factTerms pathWs
          stepIdx step.hdr.concl (st.certPtr + auxBase + vmapOff) (st.certPtr + auxBase + lpOff)
          pathPtr leafWork nVars nHyps (lpLen.toNat / 8) depthBv.toNat leafWLen Floop)
        (fun (_, hi, ()) _ => nHyps - hi.toNat) ?_ ?_
      · rintro Jh hJh; simp only [wp]
        exact hJh (2#64, 0#64, ()) mem ⟨Nat.zero_le _, by change 2 ≤ _; omega, hmLoop0,
          [], rfl, rfl, rfl, fun _ h => by simp at h, fun _ _ _ h => by cases h⟩
      · rintro Jh ⟨posW, hi, ⟨⟩⟩ mlH ⟨hhiLe, hposLe, hmH, hs, hhsLen, hhsStart, hhsEnd,
          hhsChain, hhsAll⟩ ihH
        try dsimp only [Blocks.get]
        refine wp_let_cmp_ult_split (fun hhiLt => ?_) (fun hhiGe => ?_)
        · have hret0H : Q (0#64, ()) mlH := hret0 mlH (hback mlH hmH)
          refine wp_let_cmp_uge_ret0 hret0H fun hposLt' => ?_
          have hposLt : posW.toNat < lpLen.toNat / 8 := by rw [← hplenW]; exact hposLt'
          obtain ⟨R', hlpBMemH⟩ : ∃ R', (bytes (st.certPtr + auxBase + lpOff) lpBytes ⋆ R') mlH :=
            ⟨_, by framecalc using hmH⟩
          have hp8 : (posW * 8#64).toNat = 8 * posW.toNat := bv64_mul8_toNat_fast (by omega)
          refine wp_let_mul_imm ?_; dsimp only
          refine wp_rd64_at hRd64 hlpBMemH (by omega)
            (by change (posW * 8#64).toNat + 8 ≤ _; rw [hp8]; omega) ?_
          have hhhR := rd64Bv64_eq_rd64Bs_of_off lpBytes (posW * 8#64) (8 * posW.toNat) hp8
          generalize hghh : rd64Bv64 lpBytes (posW * 8#64).toNat = hhdrBv
          rw [hghh] at hhhR; clear hghh hlpBMemH R'; dsimp only
          refine wp_let_lshr_imm (n := 8) rfl (by decide) ?_; dsimp only
          refine wp_let_hhdr_guards_ret0 hret0H fun hkindB hntB hfitB => ?_
          obtain ⟨hntEq, hntLt, hfit, hkindOk⟩ :=
            lfk_parse_hhdr_bounds hhhR hplenW hposLt (by omega) hntB hfitB hkindB
          let nt := (hhdrBv >>> (8 : Nat)).toNat
          obtain ⟨hyp, hhypDec, hhypLen, hhypNt⟩ := subLfk_hyp_decode_from_just
            (by omega) hposLt hntLt hntEq hfit hkindOk
          obtain ⟨Rj, hmJ, hJback⟩ := bb_leaf_hyp_step_mem hp8 (nVars := nVars) (nt := nt)
            (by rw [hlpBLen]; dsimp only [nt]; omega) (by rw [hlpBLen]; omega)
            (by dsimp only [nVars] at hswGe ⊢; omega) (by omega) hmH
          refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
          have hnvMod : (h0Bv >>> (32 : Nat)).toNat % 2 ^ 32 = nVars := Nat.mod_eq_of_lt (by omega)
          have hnvDiv : (h0Bv >>> (32 : Nat)).toNat / 2 ^ 32 = 0 := Nat.div_eq_of_lt (by omega)
          refine wp_join_grp (fun () mlJ =>
            (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
              bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
              bytes (st.certPtr + auxBase + lpOff) lpBytes ⋆
              bytes (st.certPtr + auxBase + vmapOff) vmapBytes ⋆
              array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
              array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ Floop) mlJ ∧
            ∀ (M : Model (probToSig prob)), evalProb prob M →
              (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
                raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
                evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
              ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
              (∀ d < depthBv.toNat,
                bbPathEntryProp prob M (defaultVarEnv M) (pathWs.getD (3 * d) 0#64).toNat
                  (pathWs.getD (3 * d + 1) 0#64).toInt (pathWs.getD (3 * d + 2) 0#64).toNat) →
              Linarith.LinHyp.holds
                (mkLfkIntCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars)
                hyp) ?_ ?_
          · rintro ⟨⟩ mlJ ⟨hmH', hhypHolds⟩
            have hhiLt' : hi.toNat < nHyps := hhiLt
            have hnh32 : nHyps < 2 ^ 32 := by
              dsimp only [nHyps]; rw [bv64_and_u32_toNat]; exact Nat.mod_lt _ (by decide)
            refine wp_let_hyp_loop_jump (ihH _ mlJ ?_ ?_)
            · have hhn := bv64_toNat_add_one (x := hi) (by omega)
              change nHyps - (hi + 1#64).toNat < nHyps - hi.toNat; omega
            · exact bbLeafHypLoopInv_snoc hhiLt' (by omega) hposLt hntLt hntEq hfit (by omega)
                hmH' hhsLen hhsStart hhsEnd hhsChain hhsAll hhypDec hhypHolds
          · rintro Jk hJk
            refine wp_justify_lfk_hyp_bb hJust hprob hwf htyp hcert hcdag hnpn
              hcs hstepAt hconclLt hftLen hsoffStep hnvMod hnvDiv hnvPos (by omega) (by omega)
              hvmBLen (by omega) (by omega) (by rw [hhypLen, hhypNt, Nat.mod_eq_of_lt hntLt])
              (by rw [hhypNt]; exact hntLt) hhypDec hvmapOk hmJ fun rcJ mlJ h01 hmJ' hokJ => ?_
            have hmH' := hJback mlJ hmJ'
            refine wp_let_cmp_eq_imm_split (fun hrc0 => ?_) (fun hrcNe => ?_)
            · have hmP : (array (t := i64) pathPtr pathWs ⋆
                  bytes (st.certPtr + auxBase + vmapOff) vmapBytes ⋆
                  bytes (st.certPtr + auxBase + lpOff + posW * 8#64)
                    (sliceBytes lpBytes (8 * posW.toNat) (8 * (1 + 2 * nt))) ⋆
                  (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
                    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
                    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
                    region leafWork (8 * nVars + 1024) ⋆ Rj)) mlJ := by framecalc using hmJ'
              refine wp_match_bb_path_bound_at (prob := prob) hPath hmP hnvPos
                (by omega) hdepLe h3dLe hpwLe
                hvmBLen (by rw [hhypLen]; omega) (by rw [hhypLen]; omega)
                (by rw [hhypLen, hhypNt, Nat.mod_eq_of_lt hntLt])
                (by rw [hhypNt]; exact hntLt) hhypDec fun rcP h01P hokP => ?_
              refine wp_let_cmp_eq_imm_ret0 (hret0 mlJ (hback mlJ hmH')) fun hrcPNe => ?_
              have hrcP1 : rcP = 1#64 := h01P.resolve_left hrcPNe
              simp only [wp]
              exact hJk () mlJ ⟨hmH', fun M _ _ _ hpa => hokP hrcP1 M (defaultVarEnv M) hpa⟩
            · have hrc1 : rcJ = 1#64 := h01.resolve_left hrcNe
              simp only [wp]
              exact hJk () mlJ ⟨hmH', fun M hM hF hnc _ => by
                simpa only [↓reduceIte] using hokJ hrc1 M hM hF hnc⟩
        · have hhiEq : hi.toNat = nHyps := by change nHyps ≤ hi.toNat at hhiGe; omega
          have hret0H : Q (0#64, ()) mlH := hret0 mlH (hback mlH hmH)
          refine wp_let_cmp_ne_ret0 hret0H fun _ => ?_
          obtain ⟨wb, Flk, hwbLen, hmLfk, hFlkBack⟩ := bb_leaf_lfk_mem_pack habEq (lpOff := lpOff)
            (lcOff := lcOff) (lpLen := lpLen.toNat) (lcLen := lcLen.toNat) (by omega) (by omega)
            hdisj hclen60 (hback mlH hmH)
          have hlcBLen : (sliceBytes certBytes (cert.hdr.layout.auxOff + lcOff.toNat)
              lcLen.toNat).length = lcLen.toNat := by
            simp only [sliceBytes, List.length_take, List.length_drop]; omega
          refine wp_let_add2 ?_; dsimp only
          refine wp_lfk_check_bytes_at hLfk hmLfk hlpBLen.symm hlcBLen.symm
            (by rw [hwbLen, hlwToNat]) (by rw [hlpBLen]; omega) (by rw [hlcBLen]; omega)
            (by rw [hwbLen]; omega) fun lfkR wb' mlF hwb'Len hmF hlfkOk => ?_
          have hmF' := hFlkBack wb' mlF hwb'Len hmF
          refine wp_ret_val_grp fun Jr hJr => ?_
          exact wp_let_eq1_jump hJr (fun hl1 => by
            obtain ⟨pws, hpwsBo, hwit⟩ := hlfkOk hl1
            exact hQ 1#64 mlF (Or.inr rfl) hmF' fun _ =>
              bb_leaf_valid_sound hndAt hndTag hlpBLen hlpGe16 hlpMod8 hh1R
                (by rw [hhsLen, hhiEq]) hpwsBo hwit
                (by cases hs with | nil => trivial | cons hd tl => exact hhsStart)
                hhsChain hhsAll) (fun _ => hret0 mlF hmF')
    · rintro Je hJe
      have hpA := bv64_add_toNat_eq (a := lpOff) (b := lpLen) (by omega)
      have hcA := bv64_add_toNat_eq (a := lcOff) (b := lcLen) (by omega)
      exact wp_let_max_jump hJe (fun _ => ⟨by omega, by omega, by omega⟩)
        (fun _ => ⟨by omega, by omega, by omega⟩)
  · rintro Jd hJd
    have hpA := bv64_add_toNat_eq (a := lpOff) (b := lpLen) (by omega)
    have hcA := bv64_add_toNat_eq (a := lcOff) (b := lcLen) (by omega)
    exact wp_let_disj_jump hret0M hJd (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega))

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
