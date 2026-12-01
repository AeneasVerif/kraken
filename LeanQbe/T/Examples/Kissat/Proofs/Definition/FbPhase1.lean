/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proofs for `kissat_def_certify_unit` Clear, Commit, & Phase 1
(`Proofs.Definition.FbPhase1`)

Small-footprint FrameCalc WP proofs for:
1. `fb_tmk_clear_wp`: `for (ci = 0; ci < nv; ci++) tmk[exp[ci]] = 0;`
2. `fb_unit_commit_wp`: final `vals[unit]` check → `set_inconsistent` or `kissat_assign_at_level`
3. `fb_phase1_large_wp` & `fb_phase1_wp`: Phase 1 literal/variable registration scan.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. `tarjan_mark` Clear Loop -/

public abbrev fbTmkClearExpr (wsortPtr tmkPtr : BitVec 64) (nv : BitVec 32)
    (K_after : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun L : Tup Cont [[i32]] =>
    Blocks.cons (fun p : Tup Val [i32] =>
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p.fst, Arg.var nv, ()))
        fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p.fst, ())) fun p_2 =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 4, ())) fun p_3 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var wsortPtr, Arg.var p_3.fst, ())) fun p_4 =>
         Expr.load i32 (Arg.var p_4.fst) fun wv =>
         Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var wv, ())) fun p_5 =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p_6.fst, ())) fun p_7 =>
         Expr.store (t := i32) (Arg.imm 0) (Arg.var p_7.fst)
           (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ())) fun p_8 =>
            Expr.jump L.fst (Arg.var p_8.fst, ())))
        K_after)
      Blocks.nil)
    fun L => Expr.jump L.fst (Arg.imm 0, ())

public theorem fb_tmk_clear_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {wsortPtr tmkPtr : BitVec 64} {wsort tmk : List (BitVec 32)}
    {cur_vars max_vars : Nat} {nv : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {K_after : Expr Val Cont [Ty.bool]}
    (hcv_le : cur_vars ≤ max_vars) (_hmv_lt : max_vars < 2 * dimacsBound)
    (hws : wsort.length = 2 * max_vars) (htm : tmk.length = 2 * max_vars)
    (hnv_cv : nv.toNat ≤ cur_vars)
    (htreg : FbTmkReg nv.toNat cur_vars wsort tmk)
    (hm : (array (t := i32) wsortPtr wsort ⋆ array (t := i32) tmkPtr tmk ⋆ R) m)
    (hK : ∀ tmk' : List (BitVec 32), ∀ m' : Mem 64,
      tmk'.length = 2 * max_vars → TmkZeroArr tmk' cur_vars →
      (array (t := i32) wsortPtr wsort ⋆ array (t := i32) tmkPtr tmk' ⋆ R) m' →
      wp Γ Q X K_after m') :
    wp Γ Q X (fbTmkClearExpr wsortPtr tmkPtr nv K_after) m := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  refine wp_loop_inv
    (Inv := fun (p : Tup Val [i32]) m1 => ∃ tmk1 : List (BitVec 32),
      p.fst.toNat ≤ nv.toNat ∧ tmk1.length = 2 * max_vars ∧
      FbTmkClearInv p.fst.toNat nv.toNat cur_vars wsort tmk1 ∧
      (array (t := i32) wsortPtr wsort ⋆ array (t := i32) tmkPtr tmk1 ⋆ R) m1)
    (μ := fun (p : Tup Val [i32]) _ => nv.toNat - p.fst.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨tmk, Nat.zero_le _, htm, fb_tmkClear_init htreg, hm⟩
  · rintro J ⟨k, ⟨⟩⟩ m1 ⟨tmk1, hk_le, htm1, hcinv, hm1⟩ hcont
    dsimp only at hk_le hcinv
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < nv.toNat := by assumption
          have hk1 : (k + 1#32).toNat = k.toNat + 1 := fb_add1_toNat hk_lt (by omega)
          have hk_idx : (BitVec.setWidth 64 k * 4#64).toNat / 4 = k.toNat := by
            rw [fb_mul4_div4 _ (by rw [fb_zext32_toNat]; omega), fb_zext32_toNat]
          have hwk_lt : k.toNat < wsort.length := by omega
          have hw_info := hcinv.2.1 k.toNat (Nat.le_refl _) hk_lt
          have hwk_get : wsort[k.toNat]?.getD 0#32 = wsort[k.toNat]'hwk_lt := by
            rw [List.getElem?_eq_getElem hwk_lt, Option.getD_some]
          rw [hwk_get] at hw_info
          have hwv_lt : (wsort[k.toNat]'hwk_lt).toNat < cur_vars := hw_info.1
          have hwv_idx :
              (BitVec.setWidth 64 (wsort[k.toNat]'hwk_lt) * 4#64).toNat / 4 =
                (wsort[k.toNat]'hwk_lt).toNat := by
            rw [fb_mul4_div4 _ (by rw [fb_zext32_toNat]; omega), fb_zext32_toNat]
          have htm_lt : (wsort[k.toNat]'hwk_lt).toNat < tmk1.length := by omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                change nv.toNat - (k + 1#32).toNat < nv.toNat - k.toNat
                rw [hk1]; omega
            · ftactic =>
                let tmk2 := tmk1.set (wsort[k.toNat]'hwk_lt).toNat 0#32
                have hcinv' : FbTmkClearInv (k + 1#32).toNat nv.toNat cur_vars wsort tmk2 := by
                  rw [hk1]
                  exact fb_tmkClear_step hcinv hk_lt hwk_lt (by omega)
                refine ⟨tmk2, by change (k + 1#32).toNat ≤ nv.toNat; rw [hk1]; omega,
                  by simp [tmk2, htm1], hcinv', ?_⟩
                dsimp only [tmk2]
                have hget_eq :
                    wsort[(BitVec.setWidth 64 k * 4#64).toNat / 4]'(by rw [hk_idx]; exact hwk_lt) =
                      wsort[k.toNat]'hwk_lt := by
                  congr 1
                have hidx2 :
                    (BitVec.setWidth 64
                      (wsort[(BitVec.setWidth 64 k * 4#64).toNat / 4]'(by
                        rw [hk_idx]; exact hwk_lt)) * 4#64).toNat / 4 =
                      (wsort[k.toNat]'hwk_lt).toNat := by
                  rw [hget_eq, hwv_idx]
                rw [← hidx2]
                framecalc
      · ftactic =>
          have hnot_lt : ¬ (k.toNat < nv.toNat) := by assumption
          have hk_eq : k.toNat = nv.toNat := by omega
          exact hK tmk1 m1 htm1 (fb_tmkClear_done (hk_eq ▸ hcinv)) hm1

/-! ## 2. Unit Commit Tail (`vals[unit]` → `set_inconsistent` or `kissat_assign_at_level`) -/

public abbrev fbUnitCommitExpr (hp valsPtr : BitVec 64) (unit : BitVec 32) :
    Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var unit, ())) fun p_1 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var valsPtr, Arg.var p_1.fst, ())) fun p_2 =>
  Expr.load i8 (Arg.var p_2.fst) fun uv =>
  Expr.group (fun _ : Tup Cont [[]] =>
    Blocks.cons (fun _ : Tup Val [] => Expr.ret (Arg.imm (t := Ty.bool) true, ())) Blocks.nil)
  fun Js_38 =>
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_3 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var uv, ())) fun p_4 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_3.fst, ())) fun p_5 =>
  Expr.let_ (Op.mk (OpCode.cmp .slt i32 .bool rfl) (Arg.var p_4.fst, Arg.var p_5.fst, ()))
    fun p_6 =>
  Expr.jnz (Arg.var p_6.fst)
    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p_7 =>
     Expr.store (t := i64) (Arg.imm 1) (Arg.var p_7.fst) (Expr.jump Js_38.fst ()))
    (Expr.group (fun _ : Tup Cont [[]] =>
       Blocks.cons (fun _ : Tup Val [] => Expr.jump Js_38.fst ()) Blocks.nil)
     fun Js_242 =>
     Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_7 =>
     Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var uv, ())) fun p_8 =>
     Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_7.fst, ())) fun p_9 =>
     Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_8.fst, Arg.var p_9.fst, ()))
       fun p_10 =>
     Expr.jnz (Arg.var p_10.fst)
       (Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
         (Arg.var hp, Arg.var unit, Arg.imm 4294967295, Arg.imm 0, ())
         (fun _ => Expr.jump Js_242.fst ()))
       (Expr.jump Js_242.fst ()))

public theorem fb_unit_commit_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hOps : FbFrameOps F)
    (hAssign : Γ.Has "kissat_assign_at_level" (fbAssignUnitSpecWith F))
    {hp : BitVec 64} {Fg : List (List Nat)} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {unit : BitVec 32}
    (hb1 : DefHdrBounds h1) (hlen1 : DefArrLensOk h1 defUnitArrs vs1)
    (hvals1 : DefValsOk Fg h1.cur_vars.toNat h1.trail_end.toNat vs1.values)
    (hext1 : DefUnitExt Fg false (h0, vs0) (h1, vs1))
    (htmk1 : TmkZeroArr vs1.tarjan_mark h0.cur_vars.toNat)
    (hpre1 : ∀ i < fidK6Base, vs1.scratch_buf[i]? = vs0.scratch_buf[i]?)
    (hunit : unit.toNat < 2 * h1.cur_vars.toNat)
    (hent : (cnfOfClauses Fg).EntailsClause (cnfClause [unit.toNat]))
    (hm : (Eq (h1.At hp) ⋆ ArrSet h1 defUnitArrs vs1 ⋆ F hp h1 ⋆ R) m)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DefUnitExt Fg false (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (fbUnitCommitExpr hp h1.values unit) m := by
  have hvl_len : vs1.values.length = 2 * h1.max_vars.toNat := hlen1 .values (by decide)
  have hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat := hb1.cur_vars_le
  have hu_lt : unit.toNat < vs1.values.length := by omega
  have hu_zext : (BitVec.setWidth 64 unit).toNat = unit.toNat := fb_zext32_toNat unit
  have huv_get : vs1.values[unit.toNat]'hu_lt = vs1.values[unit.toNat]?.getD 0#8 := by
    rw [List.getElem?_eq_getElem hu_lt, Option.getD_some]
  have hdom : vs1.values[unit.toNat]'hu_lt = 0#8 ∨ vs1.values[unit.toNat]'hu_lt = 1#8 ∨
      vs1.values[unit.toNat]'hu_lt = 0xFF#8 := by
    rw [huv_get]; exact hvals1.1 unit.toNat hunit
  have hm_w : (Eq (h1.At hp) ⋆ array (t := i8) h1.values vs1.values ⋆
      (array (t := i32) h1.tmp_lits vs1.tmp_lits ⋆ array (t := i32) h1.arena vs1.arena ⋆
       array (t := i32) h1.wsort vs1.wsort ⋆ array (t := i32) h1.tarjan_mark vs1.tarjan_mark ⋆
       array (t := i32) h1.glue_used vs1.glue_used ⋆
       array (t := i32) h1.scratch_buf vs1.scratch_buf ⋆
       ArrSet h1 fbUnitNonWorkArrs vs1 ⋆ F hp h1 ⋆ R)) m := by
    rw [arrSet_carve_unit_work, arrSet_fbWork_unfold] at hm
    simpa only [sep_assoc] using hm
  unfold fbUnitCommitExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [])
        (fun _ m' => ∃ (h' : FullHdr) (vs' : ArrVals),
          DefUnitExt Fg false (h0, vs0) (h', vs') ∧
          TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat ∧
          (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
          (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' ⋆ R) m')
        (fun _ _ m' ⟨h', vs', hext', htmk', hpre', hm'⟩ => by
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact hQ true h' vs' m' hext' htmk' hpre' hm')
        ?_
      intro Js_38 hJs_38
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hslt : BitVec.slt (BitVec.signExtend 32 (vs1.values[unit.toNat]'hu_lt))
                (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = true := by
              assumption
            have hv255 : vs1.values[unit.toNat]?.getD 0#8 = 0xFF#8 := by
              rw [← huv_get]; exact (fb_bv8_slt_iff hdom).mp hslt
            have hstep : DefUnitStep Fg false (h1, vs1) (h1.set_inconsistent 1#64, vs1) :=
              DefUnitStep.setInconsistent unit hunit hv255 hent
            refine ⟨h1.set_inconsistent 1#64, vs1, DefUnitExt.tail hext1 hstep, htmk1, hpre1, ?_⟩
            rw [ArrSet.congr_hdr (h := h1.set_inconsistent 1#64) (h' := h1) rfl]
            refine sep_mono (P := Eq ((h1.set_inconsistent 1#64).At hp) ⋆
                ArrSet h1 defUnitArrs vs1 ⋆ F hp h1)
              (fun _ => sep_mono_r (fun _ hf => hOps.pres_inconsistent hf)) ?_
            rw [arrSet_carve_unit_work, arrSet_fbWork_unfold]
            framecalc
        · ftactic =>
            refine wp_join_group (ts := [])
              (fun _ m' => ∃ (h' : FullHdr) (vs' : ArrVals),
                DefUnitExt Fg false (h0, vs0) (h', vs') ∧
                TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat ∧
                (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
                (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' ⋆ R) m')
              (fun _ _ m' hinv => by
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic => exact hinv)
              ?_
            intro Js_242 hJs_242
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have heq0 : BitVec.signExtend 32 (vs1.values[unit.toNat]'hu_lt) =
                      BitVec.signExtend 32 (BitVec.truncate 8 0#32) := by
                    simpa only [hu_zext] using (by assumption : BitVec.signExtend 32 _ = _)
                  have hv0 : vs1.values[unit.toNat]?.getD 0#8 = 0#8 := by
                    rw [← huv_get]; exact (fb_bv8_eq0_iff hdom).mp heq0
                  have hte_lt : h1.trail_end.toNat < h1.cur_vars.toNat :=
                    hvals1.2.2.2 unit.toNat hunit hv0
                  refine wp_call_of_spec _ _ (hAssign _ _ _ X ?_)
                  dsimp only [fbAssignUnitSpecWith, vals, Arg.val]
                  refine ⟨h1, vs1, R, hb1, hlen1, hunit, hte_lt, hv0, rfl, hm, ?_⟩
                  intro flags' phases' unass' unfl' m' hfl hph hm'
                  let h' := ((h1.set_trail_end (h1.trail_end + 1#64)).set_unassigned
                    unass').set_unflushed unfl'
                  let vs' : ArrVals :=
                    { vs1 with
                      values := (vs1.values.set unit.toNat 1#8).set (unit.toNat ^^^ 1) 0xFF#8
                      flags := flags', level := vs1.level.set (unit.toNat / 2) 0#32
                      reason := vs1.reason.set (unit.toNat / 2) 0xFFFFFFFF#32
                      trail := vs1.trail.set h1.trail_end.toNat unit
                      trail_pos :=
                        vs1.trail_pos.set (unit.toNat / 2) (BitVec.ofNat 32 h1.trail_end.toNat)
                      phases := phases' }
                  have hstep : DefUnitStep Fg false (h1, vs1) (h', vs') :=
                    DefUnitStep.assignL0 unit flags' phases' unass' unfl' hunit hv0 hent hfl hph
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨h', vs', DefUnitExt.tail hext1 hstep, htmk1, hpre1, hm'⟩
              · ftactic => exact ⟨h1, vs1, hext1, htmk1, hpre1, hm⟩

/-! ## 3. Phase 1 Large Clause Loop (`@L853`) -/

@[expose] public def fbPhase1LargeExpr (hp valsPtr arPtr wsortPtr tmkPtr : BitVec 64)
    (mv_s unit nv_in : BitVec 32) (ab_in : Bool) (w sz : BitVec 32)
    (L653 : Cont [i32, Ty.bool, Ty.bool, i32, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun L853 : Tup Cont [[i32, i32, i32]] =>
    Blocks.cons (fun pl : Tup Val [i32, i32, i32] =>
      let v855 := pl.fst; let v856 := pl.snd.fst; let v857 := pl.snd.snd.fst
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var v857, Arg.var sz, ())) fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p_2 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_2.fst, Arg.imm 3, ())) fun p_3 =>
         Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var v857, ())) fun p_4 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_3.fst, Arg.var p_4.fst, ())) fun p_5 =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arPtr, Arg.var p_6.fst, ())) fun p_7 =>
         Expr.load i32 (Arg.var p_7.fst) fun lit_k =>
         Expr.group (fun _ : Tup Cont [[i32, Ty.bool, Ty.bool, i32]] =>
           Blocks.cons (fun pl2 : Tup Val [i32, Ty.bool, Ty.bool, i32] =>
             Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v857, Arg.imm 1, ())) fun k1 =>
             Expr.jump L853.fst (Arg.var pl2.fst, Arg.var pl2.snd.snd.snd.fst, Arg.var k1.fst, ()))
           Blocks.nil)
         fun Js_866 =>
         Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var lit_k, Arg.var unit, ()))
           fun p_8 =>
         Expr.jnz (Arg.var p_8.fst)
           (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lit_k, ())) fun p_9 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var valsPtr, Arg.var p_9.fst, ())) fun p_10 =>
            Expr.load i8 (Arg.var p_10.fst) fun kv =>
            Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_11 =>
            Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var kv, ())) fun p_12 =>
            Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_11.fst, ())) fun p_13 =>
            Expr.let_ (Op.mk (OpCode.cmp .sgt i32 .bool rfl)
              (Arg.var p_12.fst, Arg.var p_13.fst, ())) fun p_14 =>
            Expr.jnz (Arg.var p_14.fst)
              (Expr.jump L653 (Arg.var v855, Arg.imm ab_in, Arg.imm true,
                Arg.var v856, Arg.var v857, ()))
              (Expr.group (fun _ : Tup Cont [[i32, Ty.bool, i32]] =>
                 Blocks.cons (fun pl3 : Tup Val [i32, Ty.bool, i32] =>
                   Expr.jump Js_866.fst (Arg.var pl3.fst, Arg.var pl3.snd.fst,
                     Arg.imm (t := Ty.bool) false, Arg.var pl3.snd.snd.fst, ()))
                 Blocks.nil)
               fun Js_1074 =>
               Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_15 =>
               Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var kv, ())) fun p_16 =>
               Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_15.fst, ())) fun p_17 =>
               Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl)
                 (Arg.var p_16.fst, Arg.var p_17.fst, ())) fun p_18 =>
               Expr.jnz (Arg.var p_18.fst)
                 (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var lit_k, Arg.imm 1, ())) fun lv =>
                  Expr.group (fun _ : Tup Cont [[i32, Ty.bool]] =>
                    Blocks.cons (fun pl4 : Tup Val [i32, Ty.bool] =>
                      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v856, Arg.imm 1, ())) fun u1 =>
                      Expr.jump Js_1074.fst
                        (Arg.var pl4.fst, Arg.var pl4.snd.fst, Arg.var u1.fst, ()))
                    Blocks.nil)
                  fun Js_1279 =>
                  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv.fst, ())) fun pt1 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pt1.fst, Arg.imm 4, ())) fun pt2 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var pt2.fst, ()))
                    fun pt3 =>
                  Expr.load i32 (Arg.var pt3.fst) fun tmkv =>
                  Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var tmkv, Arg.imm 0, ()))
                    fun p_19 =>
                  Expr.jnz (Arg.var p_19.fst)
                    (Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl)
                       (Arg.var v855, Arg.var mv_s, ())) fun p_20 =>
                     Expr.jnz (Arg.var p_20.fst)
                       (Expr.jump L653 (Arg.var v855, Arg.imm true, Arg.imm false,
                         Arg.var v856, Arg.var v857, ()))
                       (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var v855, ())) fun pn1 =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ()))
                          fun pn2 =>
                        Expr.load i64 (Arg.var pn2.fst) fun lcv =>
                        Expr.let_ (Op.mk (OpCode.cmp .uge i64 .bool rfl)
                          (Arg.var pn1.fst, Arg.var lcv, ())) fun pn3 =>
                        Expr.jnz (Arg.var pn3.fst)
                          (Expr.jump L653 (Arg.var v855, Arg.imm true, Arg.imm false,
                            Arg.var v856, Arg.var v857, ()))
                          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var v855, ())) fun pw1 =>
                           Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pw1.fst, Arg.imm 4, ()))
                             fun pw2 =>
                           Expr.let_
                             (Op.mk (OpCode.add i64) (Arg.var wsortPtr, Arg.var pw2.fst, ()))
                             fun pw3 =>
                           Expr.store (t := i32) (Arg.var lv.fst) (Arg.var pw3.fst)
                             (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v855, Arg.imm 1, ()))
                                fun nv1 =>
                              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv.fst, ())) fun pm1 =>
                              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pm1.fst, Arg.imm 4, ()))
                                fun pm2 =>
                              Expr.let_ (Op.mk (OpCode.add i64)
                                (Arg.var tmkPtr, Arg.var pm2.fst, ())) fun pm3 =>
                              Expr.store (t := i32) (Arg.var nv1.fst) (Arg.var pm3.fst)
                                (Expr.jump Js_1279.fst (Arg.var nv1.fst, Arg.imm ab_in, ()))))))
                    (Expr.jump Js_1279.fst (Arg.var v855, Arg.imm ab_in, ())))
                 (Expr.jump Js_1074.fst (Arg.var v855, Arg.imm ab_in, Arg.var v856, ()))))
           (Expr.jump Js_866.fst
             (Arg.var v855, Arg.imm ab_in, Arg.imm false, Arg.var v856, ())))
        (Expr.jump L653
          (Arg.var v855, Arg.imm ab_in, Arg.imm false, Arg.var v856, Arg.var v857, ())))
      Blocks.nil)
    fun L853 => Expr.jump L853.fst (Arg.var nv_in, Arg.imm 0, Arg.imm 0, ())

public theorem fb_phase1_large_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {L653 : Cont [i32, Ty.bool, Ty.bool, i32, i32]}
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vals : List (BitVec 8)} {ar wsort tmk : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s unit nv_in w sz : BitVec 32} {ab_in : Bool}
    (hb : DefHdrBounds h) (hab : ab_in = false)
    (hvl : vals.length = 2 * h.max_vars.toNat) (har : ar.length = h.arena_cap.toNat)
    (hws : wsort.length = 2 * h.max_vars.toNat) (htm : tmk.length = 2 * h.max_vars.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vals)
    (hnv_mv : nv_in.toNat ≤ mv_s.toNat) (hnv_cv : nv_in.toNat ≤ h.cur_vars.toNat)
    (hcl : GateClauseOk ar h.cur_vars.toNat w.toNat)
    (hsz : sz = ar[w.toNat + 2]?.getD 0#32)
    (htreg : FbTmkReg nv_in.toNat h.cur_vars.toNat wsort tmk)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆ R) m)
    (hL653 : ∀ (nv' u' k' : BitVec 32) (ab' sat' : Bool) (wsort' tmk' : List (BitVec 32))
      (m' : Mem 64),
      wsort'.length = 2 * h.max_vars.toNat → tmk'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' →
      (ab' = false → sat' = false → u'.toNat = 0 →
        ∀ q < sz.toNat,
          let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
          ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8) →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m' →
      L653 (nv', ab', sat', u', k', ()) m') :
    wp Γ Q X (fbPhase1LargeExpr hp h.values h.arena h.wsort h.tarjan_mark mv_s unit nv_in ab_in
      w sz L653) m := by
  subst hab
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have har_lt : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hmax_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  have hsz_end : w.toNat + 3 + sz.toNat ≤ ar.length := by rw [hsz]; exact hcl.1
  have hlits_lt : ∀ q < sz.toNat, (ar[w.toNat + 3 + q]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
    fun q hq => hcl.2 q (by rw [← hsz]; exact hq)
  unfold fbPhase1LargeExpr
  refine wp_loop_inv
    (Inv := fun (pl : Tup Val [i32, i32, i32]) m1 => ∃ wsort1 tmk1 : List (BitVec 32),
      let nv1 := pl.fst; let u1 := pl.snd.fst; let k1 := pl.snd.snd.fst
      k1.toNat ≤ sz.toNat ∧ u1.toNat ≤ k1.toNat ∧
      nv1.toNat ≤ mv_s.toNat ∧ nv1.toNat ≤ h.cur_vars.toNat ∧
      wsort1.length = 2 * h.max_vars.toNat ∧ tmk1.length = 2 * h.max_vars.toNat ∧
      FbTmkReg nv1.toNat h.cur_vars.toNat wsort1 tmk1 ∧
      (u1.toNat = 0 → ∀ q < k1.toNat,
        let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
        ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.tarjan_mark tmk1 ⋆ R) m1)
    (μ := fun (pl : Tup Val [i32, i32, i32]) _ => sz.toNat - pl.snd.snd.fst.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨wsort, tmk, Nat.zero_le _, Nat.zero_le _, hnv_mv, hnv_cv, hws, htm, htreg,
          fun _ _ hq => absurd hq (Nat.not_lt_zero _), hm⟩
  · rintro J ⟨nv1, u1, k1, ⟨⟩⟩ m1
      ⟨wsort1, tmk1, hk_le, hu_le, h1, h2, hws1, htm1, hreg1, hu0, hm1⟩ hcont
    dsimp only at hk_le hu_le h1 h2 hreg1 hu0
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k1.toNat < sz.toNat := by assumption
          have hk1 : (k1 + 1#32).toNat = k1.toNat + 1 := fb_add1_toNat hk_lt (by omega)
          have ha_add : (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k1).toNat =
              w.toNat + 3 + k1.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_add, fb_zext32_toNat, fb_zext32_toNat,
              show (3#64 : BitVec 64).toNat = 3 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have ha_idx : ((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k1) * 4#64).toNat / 4 =
              w.toNat + 3 + k1.toNat := by
            rw [fb_mul4_div4 _ (by rw [ha_add]; omega), ha_add]
          have ha_lt : w.toNat + 3 + k1.toNat < ar.length := by omega
          let lit_k := ar[w.toNat + 3 + k1.toNat]'ha_lt
          have hlit_get : ar[w.toNat + 3 + k1.toNat]?.getD 0#32 = lit_k := by
            rw [List.getElem?_eq_getElem ha_lt, Option.getD_some]
          have hlit_lt : lit_k.toNat < 2 * h.cur_vars.toNat := by
            rw [← hlit_get]; exact hlits_lt k1.toNat hk_lt
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i32, Ty.bool, Ty.bool, i32])
                (fun pl2 m' => ∃ wsort' tmk' : List (BitVec 32),
                  let nv' := pl2.fst; let u' := pl2.snd.snd.snd.fst
                  wsort'.length = 2 * h.max_vars.toNat ∧ tmk'.length = 2 * h.max_vars.toNat ∧
                  nv'.toNat ≤ mv_s.toNat ∧ nv'.toNat ≤ h.cur_vars.toNat ∧
                  u'.toNat ≤ k1.toNat + 1 ∧ FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' ∧
                  (u'.toNat = 0 → ∀ q < k1.toNat + 1,
                    let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
                    ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8) ∧
                  (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
                    array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m')
                (fun _ ⟨nv', _, _, u', ⟨⟩⟩ m'
                    ⟨wsort', tmk', hw', ht', hn1, hn2, hu', hr', hu0', hm'⟩ => by
                  dsimp only at hn1 hn2 hu' hr' hu0'
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change sz.toNat - (k1 + 1#32).toNat < sz.toNat - k1.toNat
                        rw [hk1]; omega
                    · ftactic =>
                        exact ⟨wsort', tmk',
                          by change (k1 + 1#32).toNat ≤ sz.toNat; rw [hk1]; omega,
                          by change u'.toNat ≤ (k1 + 1#32).toNat; rw [hk1]; exact hu',
                          hn1, hn2, hw', ht', hr', by simpa [hk1] using hu0', hm'⟩)
                ?_
              intro Js_866 hJs_866
              have hlit_ar_eq :
                  ar[(w.toNat + 3 + k1.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                    rw [Nat.mod_eq_of_lt (by omega : w.toNat + 3 + k1.toNat < 2 ^ 64),
                      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : (w.toNat + 3 + k1.toNat) * 4 < 2 ^ 64),
                      Nat.mul_div_cancel _ (by decide)]
                    exact ha_lt) = lit_k := by
                dsimp only [lit_k]; congr 1
                rw [Nat.mod_eq_of_lt (by omega : w.toNat + 3 + k1.toNat < 2 ^ 64),
                  Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : (w.toNat + 3 + k1.toNat) * 4 < 2 ^ 64),
                  Nat.mul_div_cancel _ (by decide)]
              have hvl_lt : lit_k.toNat < vals.length := by omega
              have hval_get : vals[lit_k.toNat]'hvl_lt = vals[lit_k.toNat]?.getD 0#8 := by
                rw [List.getElem?_eq_getElem hvl_lt, Option.getD_some]
              have hdom : vals[lit_k.toNat]'hvl_lt = 0#8 ∨ vals[lit_k.toNat]'hvl_lt = 1#8 ∨
                  vals[lit_k.toNat]'hvl_lt = 0xFF#8 := by
                rw [hval_get]; exact hvals.1 lit_k.toNat hlit_lt
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hL653 nv1 u1 k1 false true wsort1 tmk1 m1 hws1 htm1 h1 h2 hreg1
                      (fun _ hs _ _ _ => False.elim (Bool.false_ne_true hs.symm)) hm1
                · ftactic =>
                    have hnot_gt :
                        ¬ (BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32))
                          (BitVec.signExtend 32 (vals[lit_k.toNat]'hvl_lt)) = true) := by
                      have hc0 : (0#32 : BitVec 32).slt
                          (BitVec.signExtend 32 (vals[lit_k.toNat]'hvl_lt)) = false := by
                        simpa only [hlit_ar_eq] using hc
                      change (0#32 : BitVec 32).slt _ = true → False
                      rw [hc0]; exact Bool.false_ne_true
                    refine wp_join_group (ts := [i32, Ty.bool, i32])
                      (fun pl3 m' => ∃ wsort' tmk' : List (BitVec 32),
                        let nv' := pl3.fst; let u' := pl3.snd.snd.fst
                        wsort'.length = 2 * h.max_vars.toNat ∧
                        tmk'.length = 2 * h.max_vars.toNat ∧
                        nv'.toNat ≤ mv_s.toNat ∧ nv'.toNat ≤ h.cur_vars.toNat ∧
                        u'.toNat ≤ k1.toNat + 1 ∧
                        FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' ∧
                        (u'.toNat = 0 → ∀ q < k1.toNat + 1,
                          let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
                          ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8) ∧
                        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                          array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort' ⋆
                          array (t := i32) h.tarjan_mark tmk' ⋆ R) m')
                      (fun _ ⟨nv', _, u', ⟨⟩⟩ m' hinv => by
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => exact hinv)
                      ?_
                    intro Js_1074 hJs_1074
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hu1 : (u1 + 1#32).toNat = u1.toNat + 1 :=
                            fb_add1_toNat (by omega : u1.toNat < sz.toNat) (by omega)
                          have hlv : (lit_k >>> 1#32).toNat = lit_k.toNat / 2 := by
                            change (lit_k >>> 1).toNat = lit_k.toNat / 2
                            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                          have htm_lk : lit_k.toNat / 2 < tmk1.length := by omega
                          refine wp_join_group (ts := [i32, Ty.bool])
                            (fun pl4 m' => ∃ wsort' tmk' : List (BitVec 32),
                              let nv' := pl4.fst
                              wsort'.length = 2 * h.max_vars.toNat ∧
                              tmk'.length = 2 * h.max_vars.toNat ∧
                              nv'.toNat ≤ mv_s.toNat ∧ nv'.toNat ≤ h.cur_vars.toNat ∧
                              FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' ∧
                              (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                array (t := i32) h.arena ar ⋆
                                array (t := i32) h.wsort wsort' ⋆
                                array (t := i32) h.tarjan_mark tmk' ⋆ R) m')
                            (fun _ ⟨nv', _, ⟨⟩⟩ m'
                                ⟨wsort', tmk', hw', ht', hn1, hn2, hr', hm'⟩ => by
                              dsimp only at hn1 hn2 hr'
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨wsort', tmk', hw', ht', hn1, hn2,
                                    by change (u1 + 1#32).toNat ≤ k1.toNat + 1; rw [hu1]; omega,
                                    hr',
                                    fun hz => by
                                      change (u1 + 1#32).toNat = 0 at hz; rw [hu1] at hz; omega,
                                    hm'⟩)
                            ?_
                          intro Js_1279 hJs_1279
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hL653 nv1 u1 k1 true false wsort1 tmk1 m1 hws1 htm1
                                  h1 h2 hreg1
                                  (fun ha _ _ _ _ => False.elim (Bool.false_ne_true ha.symm))
                                  hm1
                            · ftactic =>
                                exact hL653 nv1 u1 k1 true false wsort1 tmk1 m1 hws1 htm1
                                  h1 h2 hreg1
                                  (fun ha _ _ _ _ => False.elim (Bool.false_ne_true ha.symm))
                                  hm1
                            · ftactic =>
                                rename_i htm_raw hnv_mv_not m_s1 pk1 hpk1 hlen_pk1 hm_s1
                                  m_s2 pk2 hpk2 hlen_pk2 hm_s2
                                have hnv_cv_not : ¬ h.cur_vars.toNat ≤ nv1.toNat % 2 ^ 64 := hc
                                have hnv_lt_mv : nv1.toNat < mv_s.toNat := by omega
                                have hnv_lt_cv : nv1.toNat < h.cur_vars.toNat := by omega
                                have hnv1 : (nv1 + 1#32).toNat = nv1.toNat + 1 :=
                                  fb_add1_toNat hnv_lt_cv (by omega)
                                have hws_nv : nv1.toNat < wsort1.length := by omega
                                have hlv_eq : (lit_k >>> 1).toNat = lit_k.toNat / 2 := hlv
                                have htmk_z : tmk1[lit_k.toNat / 2]?.getD 0#32 = 0#32 := by
                                  have hraw : tmk1[lit_k.toNat / 2]'htm_lk = 0#32 := by
                                    have htm_raw' := htm_raw
                                    simp only [hlit_ar_eq, hlv_eq] at htm_raw'
                                    exact htm_raw'
                                  rw [List.getElem?_eq_getElem htm_lk, Option.getD_some]
                                  exact hraw
                                have hstep := fb_tmkReg_step hreg1
                                  (by omega : nv1.toNat < 2 * h.cur_vars.toNat)
                                  (by omega : lit_k.toNat / 2 < h.cur_vars.toNat)
                                  htmk_z hws_nv htm_lk (by omega)
                                have hbv1 : BitVec.ofNat 32 (lit_k.toNat / 2) = lit_k >>> 1 := by
                                  apply BitVec.eq_of_toNat_eq
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlv_eq]
                                have hbv2 : BitVec.ofNat 32 (nv1.toNat + 1) = nv1 + 1#32 := by
                                  apply BitVec.eq_of_toNat_eq
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hnv1]
                                rw [hbv1, hbv2] at hstep
                                have hlit_ar_eq2 :
                                    ar[((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k1) *
                                      4#64).toNat / 4]'(by rw [ha_idx]; exact ha_lt) = lit_k := by
                                  dsimp only [lit_k]; congr 1
                                have hpk1' : pk1 = wsort1.set nv1.toNat (lit_k >>> 1) := by
                                  simpa only [hlit_ar_eq2] using hpk1
                                have hpk2' : pk2 = tmk1.set (lit_k.toNat / 2) (nv1 + 1#32) := by
                                  simpa only [hlit_ar_eq2, hlv_eq] using hpk2
                                refine ⟨pk1, pk2, hlen_pk1.trans hws1, hlen_pk2.trans htm1,
                                  by change (nv1 + 1#32).toNat ≤ mv_s.toNat; rw [hnv1]; omega,
                                  by change (nv1 + 1#32).toNat ≤ h.cur_vars.toNat; rw [hnv1]; omega,
                                  by change FbTmkReg (nv1 + 1#32).toNat h.cur_vars.toNat pk1 pk2
                                     rw [hnv1, hpk1', hpk2']; exact hstep, ?_⟩
                                framecalc
                            · ftactic =>
                                exact ⟨wsort1, tmk1, hws1, htm1, h1, h2, hreg1, hm1⟩
                      · ftactic =>
                          have hnot_eq0 :
                              ¬ (BitVec.signExtend 32 (vals[lit_k.toNat]'hvl_lt) =
                                BitVec.signExtend 32 (BitVec.truncate 8 0#32)) := by
                            change ¬ (BitVec.signExtend 32 (vals[lit_k.toNat]'hvl_lt) = 0#32)
                            simpa only [hlit_ar_eq] using hc
                          have hv255 : vals[lit_k.toNat]?.getD 0#8 = 0xFF#8 := by
                            rw [← hval_get]
                            rcases id hdom with h0 | h1v | h255
                            · exact absurd ((fb_bv8_eq0_iff hdom).mpr h0) hnot_eq0
                            · exact absurd ((fb_bv8_sgt_iff hdom).mpr h1v) hnot_gt
                            · exact h255
                          refine ⟨wsort1, tmk1, hws1, htm1, h1, h2, by omega, hreg1, ?_, hm1⟩
                          intro hu1_z q hq
                          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
                          · exact hu0 hu1_z q hq'
                          · exact Or.inr (by rw [hlit_get, hv255])
                · ftactic =>
                    have hlit_eq : lit_k = unit := by
                      simpa only [hlit_ar_eq] using hc
                    refine ⟨wsort1, tmk1, hws1, htm1, h1, h2, by omega, hreg1, ?_, hm1⟩
                    intro hu1_z q hq
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
                    · exact hu0 hu1_z q hq'
                    · exact Or.inl (by rw [hlit_get, hlit_eq])
      · ftactic =>
          have hnot_lt : ¬ (k1.toNat < sz.toNat) := by assumption
          have hk_eq : k1.toNat = sz.toNat := by omega
          exact hL653 nv1 u1 k1 false false wsort1 tmk1 m1 hws1 htm1 h1 h2 hreg1
            (fun _ _ hz q hq => hu0 hz q (by rw [hk_eq]; exact hq)) hm1

/-! ## 4. Phase 1 Binary Entry Helper & Outer Scan Loop (`@L225`) -/

@[expose] public def fbPhase1BinExpr (hp valsPtr wsortPtr tmkPtr : BitVec 64)
    (mv_s nv_in j_in w : BitVec 32) (ab_in : Bool)
    (L25 : Cont [i32, Ty.bool, Ty.bool, i32]) (Js_446 : Cont [i32, Ty.bool, Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w, Arg.imm 2147483647, ())) fun bl =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var bl.fst, ())) fun p_17 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var valsPtr, Arg.var p_17.fst, ())) fun p_18 =>
  Expr.load i8 (Arg.var p_18.fst) fun bv =>
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_19 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var bv, ())) fun p_20 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_19.fst, ())) fun p_21 =>
  Expr.let_ (Op.mk (OpCode.cmp .slt i32 .bool rfl) (Arg.var p_20.fst, Arg.var p_21.fst, ()))
    fun p_22 =>
  Expr.jnz (Arg.var p_22.fst)
    (Expr.jump L25 (Arg.var nv_in, Arg.imm true, Arg.var ab_in, Arg.var j_in, ()))
    (Expr.group (fun _ : Tup Cont [[i32, Ty.bool]] =>
       Blocks.cons (fun pl3 : Tup Val [i32, Ty.bool] =>
         Expr.jump Js_446 (Arg.var pl3.fst, Arg.imm false, Arg.var pl3.snd.fst, ()))
       Blocks.nil)
     fun Js_656 =>
     Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_23 =>
     Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var bv, ())) fun p_24 =>
     Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_23.fst, ())) fun p_25 =>
     Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_24.fst, Arg.var p_25.fst, ()))
       fun p_26 =>
     Expr.jnz (Arg.var p_26.fst)
       (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var bl.fst, Arg.imm 1, ())) fun lv =>
        Expr.group (fun _ : Tup Cont [[i32, Ty.bool]] =>
          Blocks.cons (fun pl4 : Tup Val [i32, Ty.bool] =>
            Expr.jump Js_656.fst (Arg.var pl4.fst, Arg.var pl4.snd.fst, ()))
          Blocks.nil)
        fun Js_861 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv.fst, ())) fun pt1 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pt1.fst, Arg.imm 4, ())) fun pt2 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var pt2.fst, ())) fun pt3 =>
        Expr.load i32 (Arg.var pt3.fst) fun tmkv =>
        Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var tmkv, Arg.imm 0, ())) fun p_27 =>
        Expr.jnz (Arg.var p_27.fst)
          (Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl) (Arg.var nv_in, Arg.var mv_s, ()))
             fun p_28 =>
           Expr.jnz (Arg.var p_28.fst)
             (Expr.jump L25 (Arg.var nv_in, Arg.imm false, Arg.imm true, Arg.var j_in, ()))
             (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var nv_in, ())) fun pn1 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun pn2 =>
              Expr.load i64 (Arg.var pn2.fst) fun lcv =>
              Expr.let_ (Op.mk (OpCode.cmp .uge i64 .bool rfl) (Arg.var pn1.fst, Arg.var lcv, ()))
                fun pn3 =>
              Expr.jnz (Arg.var pn3.fst)
                (Expr.jump L25 (Arg.var nv_in, Arg.imm false, Arg.imm true, Arg.var j_in, ()))
                (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var nv_in, ())) fun pw1 =>
                 Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pw1.fst, Arg.imm 4, ())) fun pw2 =>
                 Expr.let_ (Op.mk (OpCode.add i64) (Arg.var wsortPtr, Arg.var pw2.fst, ()))
                   fun pw3 =>
                 Expr.store (t := i32) (Arg.var lv.fst) (Arg.var pw3.fst)
                   (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nv_in, Arg.imm 1, ())) fun nv1 =>
                    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv.fst, ())) fun pm1 =>
                    Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pm1.fst, Arg.imm 4, ())) fun pm2 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var pm2.fst, ()))
                      fun pm3 =>
                    Expr.store (t := i32) (Arg.var nv1.fst) (Arg.var pm3.fst)
                      (Expr.jump Js_861.fst (Arg.var nv1.fst, Arg.var ab_in, ()))))))
          (Expr.jump Js_861.fst (Arg.var nv_in, Arg.var ab_in, ())))
       (Expr.jump Js_656.fst (Arg.var nv_in, Arg.var ab_in, ())))

private theorem fb_phase1_bin_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {L25 : Cont [i32, Ty.bool, Ty.bool, i32]} {Js_446 : Cont [i32, Ty.bool, Ty.bool]}
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vals : List (BitVec 8)} {wsort tmk : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s unit nv1 j1 w : BitVec 32}
    (hb : DefHdrBounds h)
    (hvl : vals.length = 2 * h.max_vars.toNat)
    (hws : wsort.length = 2 * h.max_vars.toNat) (htm : tmk.length = 2 * h.max_vars.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vals)
    (hnv_mv : nv1.toNat ≤ mv_s.toNat) (hnv_cv : nv1.toNat ≤ h.cur_vars.toNat)
    (htreg : FbTmkReg nv1.toNat h.cur_vars.toNat wsort tmk)
    (hbl_lt : (w &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses Fg).EntailsClause
      (cnfClause [unit.toNat, (w &&& 0x7FFFFFFF#32).toNat]))
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆ R) m)
    (hL25 : ∀ (nv' : BitVec 32) (ok' ab' : Bool) (wsort' tmk' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = 2 * h.max_vars.toNat → tmk'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' →
      (ok' = true → (cnfOfClauses Fg).EntailsClause (cnfClause [unit.toNat])) →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m' →
      L25 (nv', ok', ab', j1, ()) m')
    (hJ446 : ∀ (nv' : BitVec 32) (ab' : Bool) (wsort' tmk' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = 2 * h.max_vars.toNat → tmk'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m' →
      Js_446 (nv', false, ab', ()) m') :
    wp Γ Q X (fbPhase1BinExpr hp h.values h.wsort h.tarjan_mark
      mv_s nv1 j1 w false L25 Js_446) m := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hmax_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  let bl := w &&& 0x7FFFFFFF#32
  have hbl_lt' : bl.toNat < 2 * h.cur_vars.toNat := hbl_lt
  have hvl_lt : bl.toNat < vals.length := by omega
  have hval_get : vals[bl.toNat]'hvl_lt = vals[bl.toNat]?.getD 0#8 := by
    rw [List.getElem?_eq_getElem hvl_lt, Option.getD_some]
  have hdom : vals[bl.toNat]'hvl_lt = 0#8 ∨ vals[bl.toNat]'hvl_lt = 1#8 ∨
      vals[bl.toNat]'hvl_lt = 0xFF#8 := by
    rw [hval_get]; exact hvals.1 bl.toNat hbl_lt'
  unfold fbPhase1BinExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hslt : BitVec.slt (BitVec.signExtend 32 (vals[bl.toNat]'hvl_lt))
            (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = true := by
          assumption
        have hv255 : vals[bl.toNat]?.getD 0#8 = 0xFF#8 := by
          rw [← hval_get]; exact (fb_bv8_slt_iff hdom).mp hslt
        exact hL25 nv1 true false wsort tmk m hws htm hnv_mv hnv_cv htreg
          (fun _ => fb_entails_resolve_bin hent (hvals.2.2.1 bl.toNat hbl_lt' hv255)) hm
    · ftactic =>
        refine wp_join_group (ts := [i32, Ty.bool])
          (fun pl3 m' => ∃ wsort' tmk' : List (BitVec 32),
            let nv' := pl3.fst
            wsort'.length = 2 * h.max_vars.toNat ∧ tmk'.length = 2 * h.max_vars.toNat ∧
            nv'.toNat ≤ mv_s.toNat ∧ nv'.toNat ≤ h.cur_vars.toNat ∧
            FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' ∧
            (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
              array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m')
          (fun _ ⟨nv', ab', ⟨⟩⟩ m' ⟨ws', tm', hw', ht', hn1, hn2, hr', hm'⟩ => by
            dsimp only at hn1 hn2 hr'
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic => exact hJ446 nv' ab' ws' tm' m' hw' ht' hn1 hn2 hr' hm')
          ?_
        intro Js_656 hJs_656
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlv : (bl >>> 1#32).toNat = bl.toNat / 2 := by
                change (bl >>> 1).toNat = bl.toNat / 2
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              have htm_bl : bl.toNat / 2 < tmk.length := by omega
              refine wp_join_group (ts := [i32, Ty.bool])
                (fun pl4 m' => ∃ wsort' tmk' : List (BitVec 32),
                  let nv' := pl4.fst
                  wsort'.length = 2 * h.max_vars.toNat ∧ tmk'.length = 2 * h.max_vars.toNat ∧
                  nv'.toNat ≤ mv_s.toNat ∧ nv'.toNat ≤ h.cur_vars.toNat ∧
                  FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' ∧
                  (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                    array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m')
                (fun _ ⟨nv', ab', ⟨⟩⟩ m' hinv => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic => exact hinv)
                ?_
              intro Js_861 hJs_861
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hL25 nv1 false true wsort tmk m hws htm hnv_mv hnv_cv htreg
                      (fun h0 => False.elim (Bool.false_ne_true h0)) hm
                · ftactic =>
                    exact hL25 nv1 false true wsort tmk m hws htm hnv_mv hnv_cv htreg
                      (fun h0 => False.elim (Bool.false_ne_true h0)) hm
                · ftactic =>
                    rename_i htm_raw hnv_mv_not m_s1 pk1 hpk1 hlen_pk1 hm_s1
                      m_s2 pk2 hpk2 hlen_pk2 hm_s2
                    have hnv_cv_not : ¬ h.cur_vars.toNat ≤ nv1.toNat % 2 ^ 64 := hc
                    have hnv_lt_mv : nv1.toNat < mv_s.toNat := by omega
                    have hnv_lt_cv : nv1.toNat < h.cur_vars.toNat := by omega
                    have hnv1 : (nv1 + 1#32).toNat = nv1.toNat + 1 :=
                      fb_add1_toNat hnv_lt_cv (by omega)
                    have hws_nv : nv1.toNat < wsort.length := by omega
                    have hlv_eq : (bl >>> 1).toNat = bl.toNat / 2 := hlv
                    have htmk_z : tmk[bl.toNat / 2]?.getD 0#32 = 0#32 := by
                      have htm_raw' : tmk[(bl >>> 1).toNat]'(by rw [hlv_eq]; exact htm_bl) = 0#32 :=
                        htm_raw
                      have hraw : tmk[bl.toNat / 2]'htm_bl = 0#32 := by
                        simpa only [hlv_eq] using htm_raw'
                      rw [List.getElem?_eq_getElem htm_bl, Option.getD_some]
                      exact hraw
                    have hstep := fb_tmkReg_step htreg
                      (by omega : nv1.toNat < 2 * h.cur_vars.toNat)
                      (by omega : bl.toNat / 2 < h.cur_vars.toNat)
                      htmk_z hws_nv htm_bl (by omega)
                    have hbv1 : BitVec.ofNat 32 (bl.toNat / 2) = bl >>> 1 := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlv_eq]
                    have hbv2 : BitVec.ofNat 32 (nv1.toNat + 1) = nv1 + 1#32 := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hnv1]
                    rw [hbv1, hbv2] at hstep
                    have hpk1' : pk1 = wsort.set nv1.toNat (bl >>> 1) := hpk1
                    have hpk2' : pk2 = tmk.set (bl.toNat / 2) (nv1 + 1#32) := by
                      have hpk2_c : pk2 = tmk.set (bl >>> 1).toNat (nv1 + 1#32) := hpk2
                      simpa only [hlv_eq] using hpk2_c
                    refine ⟨pk1, pk2, hlen_pk1.trans hws, hlen_pk2.trans htm,
                      by change (nv1 + 1#32).toNat ≤ mv_s.toNat; rw [hnv1]; omega,
                      by change (nv1 + 1#32).toNat ≤ h.cur_vars.toNat; rw [hnv1]; omega,
                      by change FbTmkReg (nv1 + 1#32).toNat h.cur_vars.toNat pk1 pk2
                         rw [hnv1, hpk1', hpk2']; exact hstep, ?_⟩
                    framecalc
                · ftactic => exact ⟨wsort, tmk, hws, htm, hnv_mv, hnv_cv, htreg, hm⟩
          · ftactic => exact ⟨wsort, tmk, hws, htm, hnv_mv, hnv_cv, htreg, hm⟩

@[expose] public def fbPhase1LargeBranchExpr
    (hp valsPtr arPtr wsortPtr tmkPtr : BitVec 64)
    (mv_s unit v24 nv_in j_in w : BitVec 32) (ab_in : Bool)
    (L25 : Cont [i32, Ty.bool, Ty.bool, i32]) (Js_446 : Cont [i32, Ty.bool, Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p_17 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_17.fst, Arg.imm 2, ())) fun p_18 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_18.fst, Arg.imm 4, ())) fun p_19 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arPtr, Arg.var p_19.fst, ())) fun p_20 =>
  Expr.load i32 (Arg.var p_20.fst) fun sz =>
  Expr.group (fun _ : Tup Cont [[i32, Ty.bool, Ty.bool, i32, i32]] =>
    Blocks.cons (fun p653 : Tup Val [i32, Ty.bool, Ty.bool, i32, i32] =>
      Expr.jnz (Arg.var p653.snd.fst)
        (Expr.jump L25 (Arg.var p653.fst, Arg.imm false,
          Arg.var p653.snd.fst, Arg.var j_in, ()))
        (Expr.group (fun _ : Tup Cont [[Ty.bool, Ty.bool]] =>
           Blocks.cons (fun p660 : Tup Val [Ty.bool, Ty.bool] =>
             Expr.jump Js_446
               (Arg.var p653.fst, Arg.var p660.fst, Arg.var p660.snd.fst, ()))
           Blocks.nil)
         fun Js_660 =>
         Expr.jnz (Arg.var p653.snd.snd.fst)
           (Expr.jump Js_660.fst (Arg.imm false, Arg.var p653.snd.fst, ()))
           (Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl)
              (Arg.var p653.snd.snd.snd.fst, Arg.imm 0, ())) fun p_21 =>
            Expr.jnz (Arg.var p_21.fst)
              (Expr.jump L25 (Arg.var p653.fst, Arg.imm true,
                Arg.var p653.snd.fst, Arg.var j_in, ()))
              (Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl)
                 (Arg.var p653.snd.snd.snd.fst, Arg.var v24, ())) fun p_22 =>
               Expr.jnz (Arg.var p_22.fst)
                 (Expr.jump L25 (Arg.var p653.fst, Arg.imm false,
                   Arg.imm true, Arg.var j_in, ()))
                 (Expr.jump Js_660.fst
                   (Arg.imm false, Arg.var p653.snd.fst, ()))))))
    Blocks.nil)
  fun L653 =>
  fbPhase1LargeExpr hp valsPtr arPtr wsortPtr tmkPtr mv_s unit nv_in ab_in w sz L653.fst

private theorem fb_phase1_large_branch_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {L25 : Cont [i32, Ty.bool, Ty.bool, i32]} {Js_446 : Cont [i32, Ty.bool, Ty.bool]}
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vals : List (BitVec 8)} {ar wsort tmk : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s unit v24 nv1 j1 w : BitVec 32}
    (hb : DefHdrBounds h)
    (hvl : vals.length = 2 * h.max_vars.toNat) (har : ar.length = h.arena_cap.toNat)
    (hws : wsort.length = 2 * h.max_vars.toNat) (htm : tmk.length = 2 * h.max_vars.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vals)
    (hnv_mv : nv1.toNat ≤ mv_s.toNat) (hnv_cv : nv1.toNat ≤ h.cur_vars.toNat)
    (htreg : FbTmkReg nv1.toNat h.cur_vars.toNat wsort tmk)
    (hcl : GateClauseOk ar h.cur_vars.toNat w.toNat)
    (hlg : (cnfOfClauses Fg).EntailsClause (cnfClause (defArenaClauseLits ar w.toNat)))
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆ R) m)
    (hL25 : ∀ (nv' : BitVec 32) (ok' ab' : Bool) (ws' tm' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = 2 * h.max_vars.toNat → tm'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat ws' tm' →
      (ok' = true → (cnfOfClauses Fg).EntailsClause (cnfClause [unit.toNat])) →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort ws' ⋆ array (t := i32) h.tarjan_mark tm' ⋆ R) m' →
      L25 (nv', ok', ab', j1, ()) m')
    (hJs : ∀ (nv' : BitVec 32) (ab' : Bool) (ws' tm' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = 2 * h.max_vars.toNat → tm'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat ws' tm' →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort ws' ⋆ array (t := i32) h.tarjan_mark tm' ⋆ R) m' →
      Js_446 (nv', false, ab', ()) m') :
    wp Γ Q X (fbPhase1LargeBranchExpr hp h.values h.arena h.wsort h.tarjan_mark
      mv_s unit v24 nv1 j1 w false L25 Js_446) m := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have har_lt : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hw2_add : (BitVec.setWidth 64 w + 2#64).toNat = w.toNat + 2 := by
    have := hcl.1
    rw [BitVec.toNat_add, fb_zext32_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hw2_idx : ((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4 = w.toNat + 2 := by
    have := hcl.1
    rw [fb_mul4_div4 _ (by rw [hw2_add]; omega), hw2_add]
  have hw2_lt : w.toNat + 2 < ar.length := by have := hcl.1; omega
  unfold fbPhase1LargeBranchExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_unroll_group
      intro L653 hL653_raw
      have hL653 : ∀ (nv' u' k' : BitVec 32) (ab' sat' : Bool)
          (ws' tm' : List (BitVec 32)) (m' : Mem 64),
          ws'.length = 2 * h.max_vars.toNat → tm'.length = 2 * h.max_vars.toNat →
          nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
          FbTmkReg nv'.toNat h.cur_vars.toNat ws' tm' →
          (ab' = false → sat' = false → u'.toNat = 0 →
            ∀ q < (ar[w.toNat + 2]?.getD 0#32).toNat,
              let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
              ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8) →
          (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
            array (t := i32) h.wsort ws' ⋆ array (t := i32) h.tarjan_mark tm' ⋆ R) m' →
          L653 (nv', ab', sat', u', k', ()) m' := by
        intro nv' u' k' ab' sat' ws' tm' m' hws' htm' hn1 hn2 hr' hcov' hm'
        apply hL653_raw; rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hL25 nv' false ab' ws' tm' m' hws' htm' hn1 hn2 hr'
                (fun h0 => False.elim (Bool.false_ne_true h0)) hm'
          · ftactic =>
              have hab'_f : ab' = false := hc
              refine wp_join_group (ts := [Ty.bool, Ty.bool])
                (fun pl m'' => ∃ ws'' tm'' : List (BitVec 32),
                  ws''.length = 2 * h.max_vars.toNat ∧ tm''.length = 2 * h.max_vars.toNat ∧
                  nv'.toNat ≤ mv_s.toNat ∧ nv'.toNat ≤ h.cur_vars.toNat ∧
                  FbTmkReg nv'.toNat h.cur_vars.toNat ws'' tm'' ∧ pl.fst = false ∧
                  (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
                    array (t := i32) h.wsort ws'' ⋆ array (t := i32) h.tarjan_mark tm'' ⋆ R) m'')
                (fun _ ⟨ok'', ab'', ⟨⟩⟩ m''
                    ⟨ws'', tm'', hw'', ht'', h1', h2', hr'', hok, hm''⟩ => by
                  dsimp only at hok; subst hok
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic => exact hJs nv' ab'' ws'' tm'' m'' hw'' ht'' h1' h2' hr'' hm'')
                ?_
              intro Js_660 hJs_660
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨ws', tm', hws', htm', hn1, hn2, hr', rfl, hm'⟩
                · ftactic =>
                    have hsat'_f : sat' = false := by assumption
                    have hu'_z : u'.toNat = 0 := by
                      have heq : u' = 0#32 := hc
                      simp [heq]
                    exact hL25 nv' true ab' ws' tm' m' hws' htm' hn1 hn2 hr'
                      (fun _ => fb_entails_large_all_false hvals hcl hlg
                        (hcov' hab'_f hsat'_f hu'_z)) hm'
                · ftactic =>
                    exact hL25 nv' false true ws' tm' m' hws' htm' hn1 hn2 hr'
                      (fun h0 => False.elim (Bool.false_ne_true h0)) hm'
                · ftactic => exact ⟨ws', tm', hws', htm', hn1, hn2, hr', rfl, hm'⟩
      clear hL653_raw
      have hsz_eq :
          ar[((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4]'(by
            rw [hw2_idx]; exact hw2_lt) = ar[w.toNat + 2]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem hw2_lt, Option.getD_some]; congr 1
      exact fb_phase1_large_wp (L653 := L653) (R := R)
        (mv_s := mv_s) (unit := unit) (nv_in := nv1) (ab_in := false) (w := w)
        (sz := ar[((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4]'(by
          rw [hw2_idx]; exact hw2_lt))
        hb rfl hvl har hws htm hvals hnv_mv hnv_cv hcl hsz_eq htreg hm
        (fun nv' u' k' ab' sat' ws' tm' m' hws' htm' hn1 hn2 hr' hcov' hm' =>
          hL653 nv' u' k' ab' sat' ws' tm' m' hws' htm' hn1 hn2 hr'
            (fun ha hs hu q hq => hcov' ha hs hu q (by rw [hsz_eq]; exact hq)) hm')

@[expose] public def fbPhase1Expr (hp valsPtr arPtr wsortPtr tmkPtr scrPtr : BitVec 64)
    (mv_s unit side_off side_cnt side_mask v24 : BitVec 32)
    (L25 : Cont [i32, Ty.bool, Ty.bool, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun L225 : Tup Cont [[i32, Ty.bool, i32]] =>
    Blocks.cons (fun pl : Tup Val [i32, Ty.bool, i32] =>
      let v227 := pl.fst; let v228 := pl.snd.fst; let v229 := pl.snd.snd.fst
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var v229, Arg.var side_cnt, ()))
        fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.jnz (Arg.imm (t := Ty.bool) false)
          (Expr.jump L25 (Arg.var v227, Arg.imm false, Arg.var v228, Arg.var v229, ()))
          (Expr.jnz (Arg.var v228)
            (Expr.jump L25 (Arg.var v227, Arg.imm false, Arg.var v228, Arg.var v229, ()))
            (Expr.group (fun _ : Tup Cont [[i32, Ty.bool, Ty.bool]] =>
               Blocks.cons (fun pl1 : Tup Val [i32, Ty.bool, Ty.bool] =>
                 Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v229, Arg.imm 1, ())) fun j1 =>
                 Expr.jump L225.fst (Arg.var pl1.fst, Arg.var pl1.snd.snd.fst, Arg.var j1.fst, ()))
               Blocks.nil)
             fun Js_231 =>
             Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var v229, Arg.imm 5, ())) fun p_2 =>
             Expr.let_ (Op.mk (OpCode.add i32) (Arg.var side_mask, Arg.var p_2.fst, ())) fun p_3 =>
             Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_3.fst, ())) fun p_4 =>
             Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_5.fst, ())) fun p_6 =>
             Expr.load i32 (Arg.var p_6.fst) fun ld =>
             Expr.let_ (Op.mk (OpCode.and i32) (Arg.var v229, Arg.imm 31, ())) fun p_7 =>
             Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld, Arg.var p_7.fst, ())) fun p_8 =>
             Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p_8.fst, Arg.imm 1, ())) fun p_9 =>
             Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p_9.fst, Arg.imm 0, ()))
               fun p_10 =>
             Expr.jnz (Arg.var p_10.fst)
               (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var side_off, Arg.var v229, ())) fun p_11 =>
                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_11.fst, ())) fun p_12 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_12.fst, Arg.imm 4, ())) fun p_13 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_13.fst, ()))
                  fun p_14 =>
                Expr.load i32 (Arg.var p_14.fst) fun w =>
                Expr.group (fun _ : Tup Cont [[i32, Ty.bool, Ty.bool]] =>
                  Blocks.cons (fun pl2 : Tup Val [i32, Ty.bool, Ty.bool] =>
                    Expr.jump Js_231.fst
                      (Arg.var pl2.fst, Arg.var pl2.snd.fst, Arg.var pl2.snd.snd.fst, ()))
                  Blocks.nil)
                fun Js_446 =>
                Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w, Arg.imm 2147483648, ())) fun p_15 =>
                Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl)
                  (Arg.var p_15.fst, Arg.imm 0, ())) fun p_16 =>
                Expr.jnz (Arg.var p_16.fst)
                  (fbPhase1BinExpr hp valsPtr wsortPtr tmkPtr mv_s v227 v229 w v228 L25 Js_446.fst)
                  (fbPhase1LargeBranchExpr hp valsPtr arPtr wsortPtr tmkPtr mv_s unit v24
                    v227 v229 w v228 L25 Js_446.fst))
               (Expr.jump Js_231.fst (Arg.var v227, Arg.imm false, Arg.var v228, ())))))
        (Expr.jump L25 (Arg.var v227, Arg.imm false, Arg.var v228, Arg.var v229, ())))
      Blocks.nil)
    fun L225 => Expr.jump L225.fst (Arg.imm 0, Arg.imm false, Arg.imm 0, ())

public theorem fb_phase1_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {L25 : Cont [i32, Ty.bool, Ty.bool, i32]}
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vals : List (BitVec 8)} {ar wsort tmk scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s unit side_off side_cnt side_mask v24 : BitVec 32}
    (hb : DefHdrBounds h)
    (hvl : vals.length = 2 * h.max_vars.toNat) (har : ar.length = h.arena_cap.toNat)
    (hws : wsort.length = 2 * h.max_vars.toNat) (htm : tmk.length = 2 * h.max_vars.toNat)
    (hscr : scr.length = h.scratch_cap.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vals)
    (htmk0 : TmkZeroArr tmk h.cur_vars.toNat) (h8k : m7DefMinCap ≤ h.scratch_cap.toNat)
    (hcnt : side_cnt.toNat ≤ m8NegOff) (hoff : side_off.toNat + side_cnt.toNat ≤ m8PosMask)
    (hmask : side_mask = 1024#32 ∨ side_mask = 1040#32 ∨
      side_mask = 4002#32 ∨ side_mask = 4066#32)
    (hcnt_m7 : (side_mask = 1024#32 ∨ side_mask = 1040#32) → side_cnt.toNat ≤ m7NegOff)
    (hent : ∀ i < side_cnt.toNat,
      DefEntryOk Fg ar h.cur_vars.toNat unit.toNat (scr[side_off.toNat + i]?.getD 0#32))
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hL25 : ∀ (nv' j' : BitVec 32) (ok' ab' : Bool) (wsort' tmk' : List (BitVec 32))
      (m' : Mem 64),
      wsort'.length = 2 * h.max_vars.toNat → tmk'.length = 2 * h.max_vars.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h.cur_vars.toNat →
      FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' →
      (ok' = true → (cnfOfClauses Fg).EntailsClause (cnfClause [unit.toNat])) →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m' →
      L25 (nv', ok', ab', j', ()) m') :
    wp Γ Q X (fbPhase1Expr hp h.values h.arena h.wsort h.tarjan_mark h.scratch_buf
      mv_s unit side_off side_cnt side_mask v24 L25) m := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have har_lt : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hmax_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  have h8k' : 8192 ≤ h.scratch_cap.toNat := h8k
  have hcnt' : side_cnt.toNat ≤ 2001 := hcnt
  have hoff' : side_off.toNat + side_cnt.toNat ≤ 4002 := hoff
  unfold fbPhase1Expr
  refine wp_loop_inv
    (Inv := fun (pl : Tup Val [i32, Ty.bool, i32]) m1 => ∃ wsort1 tmk1 : List (BitVec 32),
      let nv1 := pl.fst; let j1 := pl.snd.snd.fst
      j1.toNat ≤ side_cnt.toNat ∧ nv1.toNat ≤ mv_s.toNat ∧ nv1.toNat ≤ h.cur_vars.toNat ∧
      wsort1.length = 2 * h.max_vars.toNat ∧ tmk1.length = 2 * h.max_vars.toNat ∧
      FbTmkReg nv1.toNat h.cur_vars.toNat wsort1 tmk1 ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.tarjan_mark tmk1 ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m1)
    (μ := fun (pl : Tup Val [i32, Ty.bool, i32]) _ => side_cnt.toNat - pl.snd.snd.fst.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨wsort, tmk, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hws, htm,
          fb_tmkReg_init h.cur_vars.toNat wsort tmk htmk0, hm⟩
  · rintro J ⟨nv1, ab1, j1, ⟨⟩⟩ m1 ⟨wsort1, tmk1, hj_le, h1, h2, hws1, htm1, hreg1, hm1⟩ hcont
    dsimp only at hj_le h1 h2 hreg1
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hL25 nv1 j1 false ab1 wsort1 tmk1 m1 hws1 htm1 h1 h2 hreg1
            (fun h0 => False.elim (Bool.false_ne_true h0)) hm1
      · ftactic =>
          have hj_lt : j1.toNat < side_cnt.toNat := by assumption
          have hab_f : ab1 = false := hc
          subst hab_f
          have hj1 : (j1 + 1#32).toNat = j1.toNat + 1 := fb_add1_toNat hj_lt (by omega)
          have hm_idx := fb_mask_widx (j := j1) hmask
            (fun hm => by have := hcnt_m7 hm; unfold m7NegOff at *; omega)
            (by unfold m8NegOff; omega)
          have hm_lt : (side_mask + (j1 >>> 5#32)).toNat < 4192 := hm_idx
          have hscr_m : (BitVec.setWidth 64 (side_mask + (j1 >>> 5#32)) * 4#64).toNat / 4 <
              scr.length := by
            rw [fb_mul4_div4 _ (by rw [fb_zext32_toNat]; omega), fb_zext32_toNat]; omega
          refine wp_join_group (ts := [i32, Ty.bool, Ty.bool])
            (fun pl1 m' => ∃ wsort' tmk' : List (BitVec 32),
              let nv' := pl1.fst
              wsort'.length = 2 * h.max_vars.toNat ∧ tmk'.length = 2 * h.max_vars.toNat ∧
              nv'.toNat ≤ mv_s.toNat ∧ nv'.toNat ≤ h.cur_vars.toNat ∧
              FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' ∧
              (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
                array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
                array (t := i32) h.scratch_buf scr ⋆ R) m')
            (fun _ ⟨nv', _, ab', ⟨⟩⟩ m' ⟨wsort', tmk', hw', ht', hn1, hn2, hr', hm'⟩ => by
              dsimp only at hn1 hn2 hr'
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    change side_cnt.toNat - (j1 + 1#32).toNat < side_cnt.toNat - j1.toNat
                    rw [hj1]; omega
                · ftactic =>
                    exact ⟨wsort', tmk',
                      by change (j1 + 1#32).toNat ≤ side_cnt.toNat; rw [hj1]; omega,
                      hn1, hn2, hw', ht', hr', hm'⟩)
            ?_
          intro Js_231 hJs_231
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hoff_add : (side_off + j1).toNat = side_off.toNat + j1.toNat := by
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                have hoff_idx : (BitVec.setWidth 64 (side_off + j1) * 4#64).toNat / 4 =
                    side_off.toNat + j1.toNat := by
                  rw [fb_mul4_div4 _ (by rw [fb_zext32_toNat, hoff_add]; omega),
                    fb_zext32_toNat, hoff_add]
                have hscr_o : side_off.toNat + j1.toNat < scr.length := by omega
                let w := scr[side_off.toNat + j1.toNat]'hscr_o
                have hw_get : scr[side_off.toNat + j1.toNat]?.getD 0#32 = w := by
                  rw [List.getElem?_eq_getElem hscr_o, Option.getD_some]
                have hent_w : DefEntryOk Fg ar h.cur_vars.toNat unit.toNat w := by
                  rw [← hw_get]; exact hent j1.toNat hj_lt
                have hw_eq_scr :
                    scr[(BitVec.setWidth 64 (side_off + j1) * 4#64).toNat / 4]'(by
                      rw [hoff_idx]; exact hscr_o) = w := by
                  dsimp only [w]; congr 1
                have hw_eq_scr2 :
                    scr[(side_off.toNat + j1.toNat) % 2 ^ 32]'(by
                      rw [Nat.mod_eq_of_lt (by omega)]; exact hscr_o) = w := by
                  dsimp only [w]; congr 1
                have hw_eq_scr3 :
                    scr[(side_off + j1).toNat]'(by rw [hoff_add]; exact hscr_o) = w := by
                  dsimp only [w]; congr 1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [i32, Ty.bool, Ty.bool])
                      (fun pl2 m' => ∃ wsort' tmk' : List (BitVec 32),
                        let nv' := pl2.fst
                        wsort'.length = 2 * h.max_vars.toNat ∧ tmk'.length = 2 * h.max_vars.toNat ∧
                        nv'.toNat ≤ mv_s.toNat ∧ nv'.toNat ≤ h.cur_vars.toNat ∧
                        FbTmkReg nv'.toNat h.cur_vars.toNat wsort' tmk' ∧
                        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                          array (t := i32) h.arena ar ⋆
                          array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
                          array (t := i32) h.scratch_buf scr ⋆ R) m')
                      (fun _ ⟨nv', ok', ab', ⟨⟩⟩ m' hinv => by
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => exact hinv)
                      ?_
                    intro Js_446 hJs_446
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hw_bin : (w &&& 0x80000000#32) ≠ 0#32 := by
                            rw [← hw_eq_scr2]; exact hc
                          unfold DefEntryOk GateEntryOk at hent_w
                          rw [ite_eq_left hw_bin, ite_eq_left hw_bin] at hent_w
                          have hm1_b : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                              array (t := i32) h.wsort wsort1 ⋆
                              array (t := i32) h.tarjan_mark tmk1 ⋆
                              (array (t := i32) h.arena ar ⋆
                               array (t := i32) h.scratch_buf scr ⋆ R)) m1 := by
                            framecalc
                          have hsub := fb_phase1_bin_wp (Γ := Γ) (Q := Q) (X := X)
                            (L25 := L25) (Js_446 := Js_446)
                            (R := array (t := i32) h.arena ar ⋆
                              array (t := i32) h.scratch_buf scr ⋆ R)
                            (mv_s := mv_s) (unit := unit) (nv1 := nv1) (j1 := j1) (w := w)
                            hb hvl hws1 htm1 hvals h1 h2 hreg1 hent_w.1 hent_w.2 hm1_b
                            (fun nv' ok' ab' ws' tm' m' hw' ht' hn1 hn2 hr' he' hm' =>
                              hL25 nv' j1 ok' ab' ws' tm' m' hw' ht' hn1 hn2 hr' he'
                                (by framecalc))
                            (fun nv' ab' ws' tm' m' hw' ht' hn1 hn2 hr' hm' =>
                              hJs_446 (nv', false, ab', ()) m'
                                ⟨ws', tm', hw', ht', hn1, hn2, hr', by framecalc⟩)
                          simpa only [hw_eq_scr3] using hsub
                      · ftactic =>
                          have hw_nbin : ¬ ((w &&& 0x80000000#32) ≠ 0#32) := by
                            rw [← hw_eq_scr2]; exact fun h => h hc
                          unfold DefEntryOk GateEntryOk at hent_w
                          rw [ite_eq_right hw_nbin, ite_eq_right hw_nbin] at hent_w
                          have hm1_a : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                              array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort1 ⋆
                              array (t := i32) h.tarjan_mark tmk1 ⋆
                              (array (t := i32) h.scratch_buf scr ⋆ R)) m1 := by
                            simpa only [sep_assoc] using hm1
                          have hsub := fb_phase1_large_branch_wp (Γ := Γ) (Q := Q) (X := X)
                            (L25 := L25) (Js_446 := Js_446)
                            (R := array (t := i32) h.scratch_buf scr ⋆ R)
                            (mv_s := mv_s) (unit := unit) (v24 := v24) (nv1 := nv1) (j1 := j1)
                            (w := w) hb hvl har hws1 htm1 hvals h1 h2 hreg1 hent_w.1 hent_w.2 hm1_a
                            (fun nv' ok' ab' ws' tm' m' hw' ht' hn1 hn2 hr' he' hm' =>
                              hL25 nv' j1 ok' ab' ws' tm' m' hw' ht' hn1 hn2 hr' he'
                                (by simpa only [sep_assoc] using hm'))
                            (fun nv' ab' ws' tm' m' hw' ht' hn1 hn2 hr' hm' =>
                              hJs_446 (nv', false, ab', ()) m'
                                ⟨ws', tm', hw', ht', hn1, hn2, hr',
                                  by simpa only [sep_assoc] using hm'⟩)
                          simpa only [hw_eq_scr3] using hsub
            · ftactic => exact ⟨wsort1, tmk1, hws1, htm1, h1, h2, hreg1, hm1⟩
      · ftactic =>
          exact hL25 nv1 j1 false ab1 wsort1 tmk1 m1 hws1 htm1 h1 h2 hreg1
            (fun h0 => False.elim (Bool.false_ne_true h0)) hm1

end LeanQbe.T.Examples.Kissat.Proofs.Definition
