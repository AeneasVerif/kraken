/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa2CorePhases
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_core`
(`Proofs.Definition.kissat_def_kitten_core`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

@[reducible] private def coreGetAt {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (i : Nat) (hi : i < n) : BitVec 32 :=
  xs[i]'(hlen ▸ hi)

/-- Inner literal-marking loop for the `inc` clause in Phase 2b. -/
private def coreIncMarkExpr (pScr : BitVec 64)
    (mv nv off_i sz_i : BitVec 32) (Jm : Cont []) : Expr Val Cont [] :=
  let o_flags : BitVec 32 := 4224 + 6 * mv
  let o_arena : BitVec 32 := 4224 + 45 * mv
  Expr.group (sig := [[i32]]) (fun Js_5 =>
    Blocks.cons (fun p_76 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_76.fst, Arg.var sz_i, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_arena, Arg.var off_i, ()) } fun pa =>
         fa2ScrOffPtr pScr pa.fst p_76.fst fun pa2 =>
         Expr.load i32 (Arg.var pa2) fun ld_17 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld_17, Arg.imm 1, ()) } fun p =>
         Expr.group (sig := [[]]) (fun _ =>
           Blocks.cons (fun _ =>
             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p_76.fst, Arg.imm 1, ()) } fun p =>
             Expr.jump Js_5.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var p.fst, Arg.var nv, ()) } fun p_77 =>
         Expr.jnz (Arg.var p_77.fst)
           (fa2ScrOffPtr pScr o_flags p.fst fun p_82 =>
            fa2ScrOffPtr pScr o_flags p.fst fun p_83 =>
            Expr.load i32 (Arg.var p_83) fun ld =>
            Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                        args := (Arg.var ld, Arg.imm 2, ()) } fun p =>
            Expr.store (Arg.var p.fst) (Arg.var p_82) (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ()))
        (Expr.jump Jm ())) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.imm 0, ())

private theorem core_inc_mark_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrb : List (BitVec 32)} {mv nc nv acap off_i sz_i : BitVec 32}
    {Jm : Cont []} {mb : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 45 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hszi_le : sz_i.toNat ≤ 65535) (hbnd : off_i.toNat + sz_i.toNat ≤ acap.toNat)
    (hikb : FidCoreInv scr0 mv.toNat nc.toNat scrb)
    (hmb : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
    (hJm : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Jm () m') :
    wp Γ Q X (coreIncMarkExpr h.scratch_buf mv nv off_i sz_i Jm) mb := by
  let CoreMem : List (BitVec 32) → Mem 64 → Prop := fun scr m =>
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  dsimp only [coreIncMarkExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => sz_i.toNat - st.1.toNat)
    (fun st mj => st.1.toNat ≤ sz_i.toNat ∧ CoreMem st.2 mj) ?_ ?_
  · intro _ hLj
    sym =>
      fsteps_nogrp
      ftactic => exact hLj (0#32, scrb) mb ⟨Nat.zero_le _, hikb, hmb⟩
  · rintro _ ⟨k, scrk⟩ mk ⟨hk_le, hikk, hmk⟩ hLj
    dsimp only at hk_le hikk hmk hLj
    rw [Blocks.get_here]
    have hlk : scrk.length = scr0.length := hikk.2.1
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hk_lt : k.toNat < sz_i.toNat := hc
        have hk1 : (k + 1#32).toNat = k.toNat + 1 := fa2_bv32_add1_toNat (by omega)
        have har_off : (4224#32 + 45#32 * mv + off_i + k).toNat =
            4224 + 45 * mv.toNat + off_i.toNat + k.toNat := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.reduceToNat]; omega
        refine wp_join0 (fun ms => ∃ scrs, CoreMem scrs ms) ?_ ?_
        · rintro _ ms ⟨scrs, hiks, hms⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hLj (k + 1#32, scrs) ms (by dsimp only; rw [hk1]; omega)
                ⟨by dsimp only; rw [hk1]; omega, hiks, hms⟩
        · intro _ hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
              let lv := scrk[(4224#32 + 45#32 * mv + off_i + k).toNat]'(by omega) >>> 1#32
              have hlv_lt : lv.toNat < nv.toNat := by
                have h1 : (4224 + 45 % 2 ^ 32 * mv.toNat + off_i.toNat + k.toNat) % 2 ^ 32 =
                    (4224#32 + 45#32 * mv + off_i + k).toNat := by omega
                grind
              have hidx_f := bv32_off_toNat 6 (mv := mv) (x := lv) (by omega)
              have hstep_f := core_step_flags hmv_n hikk (by omega) hidx_f
                (by assumption) (by assumption)
              exact ⟨_, hstep_f⟩
            · ftactic => exact ⟨scrk, hikk, hmk⟩
      · ftactic => exact hJm scrk mk hikk hmk

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_core`. -/
public theorem kissat_def_kitten_core_wp (_Γ : Env) :
    ∀ a m Q X, defKittenCoreSpec a m Q X →
      Func.wp _Γ kissat_def_kitten_core_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, scr0, R, hok0, hm0, hQ⟩
  have hmv_lo := fidK6BufOk_mv_lo hok0
  have hmv_hi := fidK6BufOk_mv_hi hok0
  have hfit := fidK6BufOk_fit hok0
  have hmin := fidK6BufOk_min_len hok0
  have hlt_cap := fidK6BufOk_len_lt hok0
  have hnc_le0 := fidK6BufOk_nc_le hok0
  have h4214 : 4214 < scr0.length := by unfold fidK6MinLen at hmin; omega
  have h4193 : 4193 < scr0.length := by omega
  have h4192 : 4192 < scr0.length := by omega
  have h4207 : 4207 < scr0.length := by omega
  have hmv_eq : scr0[fkhMaxV]?.getD 0#32 = scr0[4214]'h4214 := fa2_list_getElem?_getD_eq h4214
  have hnc_eq : scr0[fkhNc]?.getD 0#32 = scr0[4193]'h4193 := fa2_list_getElem?_getD_eq h4193
  have hac_eq : scr0[fkhAcap]?.getD 0#32 = scr0[4207]'h4207 := fa2_list_getElem?_getD_eq h4207
  let mv := scr0[4214]'h4214
  let nc := scr0[4193]'h4193
  let nv := scr0[4192]'h4192
  let acap := scr0[4207]'h4207
  have hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by rw [hmv_eq]
  have hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc.toNat := by rw [hnc_eq]
  have hac_n : (scr0[fkhAcap]?.getD 0#32).toNat = acap.toNat := by rw [hac_eq]
  have hmv_lo' : 256 ≤ mv.toNat := by simpa only [hmv_eq] using hmv_lo
  have hmv_hi' : mv.toNat ≤ 8192 := by simpa only [hmv_eq] using hmv_hi
  have hnc_le : nc.toNat ≤ 4 * mv.toNat := by simpa only [hnc_eq, hmv_eq] using hnc_le0
  have hfit' : 4224 + 45 * mv.toNat + acap.toNat ≤ scr0.length := by
    simpa only [hmv_eq, hac_eq] using hfit
  have hret0 : Q () m0 := hQ scr0 m0 rfl (fun _ _ _ => rfl) hok0 hm0
  let CoreMem : List (BitVec 32) → Mem 64 → Prop := fun scr m =>
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  unfold Func.wp kissat_def_kitten_core_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic =>
      have hnv_le : nv.toNat ≤ mv.toNat := by
        change ¬ mv.toNat < nv.toNat at hc; omega
      refine wp_while_state1 (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
        (fun st => nc.toNat - st.1.toNat)
        (fun st ml => st.1.toNat ≤ nc.toNat ∧ CoreMem st.2 ml) ?_ ?_
      · intro _ hL1
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hL1 (0#32, scr0) m0 ⟨Nat.zero_le _, fidCoreInv_refl hok0 _ _, hm0⟩
      · rintro _ ⟨i, scrl⟩ ml ⟨hi_le, hikl, hml⟩ hL1
        dsimp only at hi_le hikl hml hL1
        rw [Blocks.get_here]
        have hll : scrl.length = scr0.length := hikl.2.1
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hi_lt : i.toNat < nc.toNat := hc
            have hi1 : (i + 1#32).toNat = i.toNat + 1 := fa2_bv32_add1_toNat (by omega)
            have hidx := bv32_off_toNat 33 (mv := mv) (x := i) (by omega)
            have hstep := core_step_meta_clear hmv_n hnc_le hikl hi_lt hidx (by omega)
              (by assumption) (by assumption)
            exact hL1 (i + 1#32, _) _ (by dsimp only; rw [hi1]; omega)
              ⟨by dsimp only; rw [hi1]; omega, hstep⟩
          · ftactic =>
            refine wp_join_state1 (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
              (fun st m2 => CoreMem st.2 m2) ?_ ?_
            · rintro _ ⟨_, scr2⟩ m2 ⟨hik2, hm2⟩
              dsimp only at hik2 hm2
              rw [Blocks.get_here]
              -- Phase 3: Fixpoint core closure loop
              refine wp_while_state (ts := [i32, .bool])
                (α := BitVec 32 × Bool × List (BitVec 32))
                (fun st => (st.1, st.2.1, ()))
                (fun st => if st.2.1 then nc.toNat - st.1.toNat else 0)
                (fun st mp => st.1.toNat ≤ nc.toNat ∧ CoreMem st.2.2 mp) ?_ ?_
              · intro _ hLp
                sym =>
                  fsteps_nogrp
                  ftactic => exact hLp (0#32, true, scr2) m2 ⟨Nat.zero_le _, hik2, hm2⟩
              · rintro _ ⟨pass, chg, scrp⟩ mp ⟨hpass_le, hikp, hmp⟩ hLp
                dsimp only at hpass_le hikp hmp hLp
                rw [Blocks.get_here]
                have hfin : Q () mp :=
                  hQ scrp mp hikp.2.1 (fun idx hi hor => by
                    rw [hmv_n] at hor; exact hikp.2.2.1 idx hi hor) hikp.1 hmp
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hpass_lt : pass.toNat < nc.toNat := hc
                    have hchg_t : chg = true := by assumption
                    have hp1 : (pass + 1#32).toNat = pass.toNat + 1 :=
                      fa2_bv32_add1_toNat (by omega)
                    refine wp_while_state (ts := [.bool, i32])
                      (α := Bool × BitVec 32 × List (BitVec 32))
                      (fun st => (st.1, st.2.1, ()))
                      (fun st => st.2.1.toNat)
                      (fun st mc => st.2.1.toNat ≤ nc.toNat ∧ CoreMem st.2.2 mc) ?_ ?_
                    · intro _ hLc
                      sym =>
                        fsteps_nogrp
                        ftactic => exact hLc (false, nc, scrp) mp ⟨Nat.le_refl _, hikp, hmp⟩
                    · rintro _ ⟨chg_c, cid, scrc⟩ mc ⟨hcid_le, hikc, hmc⟩ hLc
                      dsimp only at hcid_le hikc hmc hLc
                      rw [Blocks.get_here]
                      have hlc : scrc.length = scr0.length := hikc.2.1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hcid_pos : 0 < cid.toNat := hc
                          have hcid1 : (cid - 1#32).toNat = cid.toNat - 1 :=
                            fa2_bv32_sub1_toNat hcid_pos
                          let cid' := cid - 1#32
                          have hcid'_lt : cid'.toNat < nc.toNat := by dsimp only [cid']; omega
                          refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
                            (fun st mj => CoreMem st.2 mj) ?_ ?_
                          · rintro _ ⟨chg_k, scrk⟩ mk ⟨hikk, hmk⟩
                            dsimp only at hikk hmk
                            rw [Blocks.get_here]
                            exact hLc (chg_k, cid', scrk) mk (by dsimp only [cid']; omega)
                              ⟨by dsimp only [cid']; omega, hikk, hmk⟩
                          · intro _ hJc
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hcm_e := bv32_off_toNat 33 (mv := mv) (x := cid') (by omega)
                                have hco_e := bv32_off_toNat 29 (mv := mv) (x := cid') (by omega)
                                let cmeta := scrc[(4224#32 + 33#32 * mv + cid').toNat]'(by omega)
                                let off := scrc[(4224#32 + 29#32 * mv + cid').toNat]'(by omega)
                                let sz := cmeta &&& 0xFFFF#32
                                have hsz_le : sz.toNat ≤ 65535 := fa2_bv32_and_ffff_le _
                                have hcl := fidCoreInv_clause_ok hmv_n hnc_n hikc hcid'_lt
                                rw [hac_n] at hcl
                                have hco_eq : scrc[4224 + 29 * mv.toNat + cid'.toNat]?.getD 0#32 =
                                    off := by
                                  rw [fa2_list_getElem?_getD_eq (by omega)]; dsimp only [off]
                                  congr 1; exact hco_e.symm
                                have hcm_eq : scrc[4224 + 33 * mv.toNat + cid'.toNat]?.getD 0#32 =
                                    cmeta := by
                                  rw [fa2_list_getElem?_getD_eq (by omega)]; dsimp only [cmeta]
                                  congr 1; exact hcm_e.symm
                                rw [hco_eq, hcm_eq] at hcl
                                exact core_phase3_clause_wp hmv_n hmv_lo' hmv_hi' hnc_le hnv_le
                                  hfit' hlt_cap hcid'_lt hsz_le hcl.1 hcl.2 hikc hmc
                                  (fun ch scr' m' h1 h2 => hJc (ch, scr') m' ⟨h1, h2⟩)
                              · ftactic => exact hJc (chg_c, scrc) mc ⟨hikc, hmc⟩
                        · ftactic =>
                          exact hLp (pass + 1#32, chg_c, scrc) mc
                            (by dsimp only; cases chg_c <;> simp [hchg_t, hp1] <;> omega)
                            ⟨by dsimp only; rw [hp1]; omega, hikc, hmc⟩
                  · ftactic => exact hfin
                  · ftactic => exact hfin
            · intro _ hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                  let inc := scrl[4199]'(by omega)
                  have hinc_lt : inc.toNat < nc.toNat := hc
                  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
                    (fun st => nv.toNat - st.1.toNat)
                    (fun st ma => st.1.toNat ≤ nv.toNat ∧ CoreMem st.2 ma) ?_ ?_
                  · intro _ hLa
                    sym =>
                      fsteps_nogrp
                      ftactic => exact hLa (0#32, scrl) ml ⟨Nat.zero_le _, hikl, hml⟩
                  · rintro _ ⟨j, scra⟩ ma ⟨hj_le, hika, hma⟩ hLa
                    dsimp only at hj_le hika hma hLa
                    rw [Blocks.get_here]
                    have hla : scra.length = scr0.length := hika.2.1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hj_lt : j.toNat < nv.toNat := hc
                        have hj1 : (j + 1#32).toNat = j.toNat + 1 := fa2_bv32_add1_toNat (by omega)
                        have hidx := bv32_off_toNat 6 (mv := mv) (x := j) (by omega)
                        have hstep := core_step_flags hmv_n hika (by omega) hidx
                          (by assumption) (by assumption)
                        exact hLa (j + 1#32, _) _ (by dsimp only; rw [hj1]; omega)
                          ⟨by dsimp only; rw [hj1]; omega, hstep⟩
                      · ftactic =>
                        have hidx_i := bv32_off_toNat 33 (mv := mv) (x := inc) (by omega)
                        have hstep_b := core_step_meta_or hmv_n hnc_le hika hinc_lt hidx_i
                          (by omega) (by assumption) (by assumption)
                        refine wp_join0 (fun mm => ∃ scrm, CoreMem scrm mm) ?_ ?_
                        · rintro _ mm ⟨scrm, hikm, hmm⟩
                          rw [Blocks.get_here]
                          have hlm : scrm.length = scr0.length := hikm.2.1
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state_pure (α := BitVec 32) (fun ti => (ti, ()))
                                (fun ti => ti.toNat ≤ mv.toNat) ?_ ?_
                              · intro _ ti0 hti0
                                rw [Blocks.get_here]
                                exact core_phase2_trace_wp hmv_n hnc_n hac_n hmv_lo' hmv_hi'
                                  hnc_le hnv_le hfit' hlt_cap hti0 hikm hmm
                                  (fun x scrf mf h1 h2 => hJ2 (x, scrf) mf ⟨h1, h2⟩)
                              · intro _ hJti
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Nat.le_refl _
                                  · ftactic => exact Nat.le_of_not_lt hc
                        · intro _ hJm
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hcl := fidCoreInv_clause_ok hmv_n hnc_n hstep_b.1 hinc_lt
                              rw [hac_n] at hcl
                              have ho_e := bv32_off_toNat 29 (mv := mv) (x := inc) (by omega)
                              let off_i := coreGetAt hstep_b.1.2.1
                                (4224#32 + 29#32 * mv + inc).toNat (by omega)
                              let meta_i := coreGetAt hstep_b.1.2.1
                                (4224#32 + 33#32 * mv + inc).toNat (by omega)
                              let sz_i := meta_i &&& 0xFFFF#32
                              have hszi_le : sz_i.toNat ≤ 65535 := fa2_bv32_and_ffff_le _
                              have hszi_bnd : off_i.toNat + sz_i.toNat ≤ acap.toNat := by
                                have h1 := hcl.1
                                have hlb := hstep_b.1.2.1
                                rw [fa2_list_getElem?_getD_eq (by omega),
                                  fa2_list_getElem?_getD_eq (by omega)] at h1
                                have ho_eq : coreGetAt hstep_b.1.2.1
                                    (4224 + 29 * mv.toNat + inc.toNat) (by omega) = off_i := by
                                  dsimp only [off_i, coreGetAt]; congr 1; exact ho_e.symm
                                have hm_eq : coreGetAt hstep_b.1.2.1
                                    (4224 + 33 * mv.toNat + inc.toNat) (by omega) = meta_i := by
                                  dsimp only [meta_i, coreGetAt]; congr 1; exact hidx_i.symm
                                change (coreGetAt hstep_b.1.2.1
                                    (4224 + 29 * mv.toNat + inc.toNat) (by omega)).toNat +
                                  (coreGetAt hstep_b.1.2.1
                                    (4224 + 33 * mv.toNat + inc.toNat) (by omega) &&&
                                    0xFFFF#32).toNat ≤ acap.toNat at h1
                                rw [ho_eq, hm_eq] at h1; exact h1
                              exact core_inc_mark_wp hmv_n hmv_lo' hmv_hi' hnv_le hfit' hlt_cap
                                hszi_le hszi_bnd hstep_b.1 hstep_b.2
                                (fun scr' m' h1 h2 => hJm m' ⟨scr', h1, h2⟩)
                            · ftactic => exact ⟨_, hstep_b⟩
                · ftactic =>
                  exact hJ2 (i, scrl) ml ⟨hikl, hml⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
