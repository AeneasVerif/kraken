/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBuild
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Recursor Declare & Check WPs (`30..31/32`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled `Func.wp`
proofs for functions `30..31/32` of `lkSfV2SimpleIndMod`:

- `30/32`: `lk_v2_ind_declare_rec_wp` (`SimpleInductV2.lean:1411-1578`) — explicitly covering BOTH
  `has_large_elim != 0` (builds all iota rules via `lk_v2_ind_build_rule`) AND `has_large_elim == 0`
  (`rules = lk_list_nil()`, `rec_lps = lparams`, `elim_level = Level.zero`)!
- `31/32`: `lk_v2_ind_check_rec_wp` (`SimpleInductV2.lean:1581-1673`) — checks `rec_ci.type`,
  returns `0` immediately when `has_large_elim == 0`, checks every ctor iota reduction when
  `has_large_elim != 0`!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.X86" ||
    s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2SimpleIndSoundRec: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundRec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.Wp SingleFile.FullWpCanon
open SingleFile.UnivV2SimpleIndSoundBase SingleFile.UnivV2SimpleIndSoundHelpers
open SingleFile.UnivV2SimpleIndSoundChecks SingleFile.UnivV2SimpleIndSoundCtors
open SingleFile.UnivV2SimpleIndSoundBuild
open scoped LeanQbe.T.FC

public section

/-! ## 1. `lk_v2_ind_declare_rec` (`30/32`) -/

/-- Pass 5a index-extraction loop in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecIdxLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, _, idx_k, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        tag ≠ 7#32 ∧ onDone cur idx_k 0#32 m1) m
  | k + 1, cur, i, idx_k, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        if tag ≠ 7#32 then onDone cur idx_k 0#32 m1
        else
          let afterArg : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun idx_k' arg_fv m2 =>
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
              v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, arg_fv, ())
                (fun inst m4 =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5 =>
                    if inst = 0#64 then onDone 0#64 idx_k' 15#32 m5
                    else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                      (fun cur2 m6 =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7 =>
                        if cur2 = 0#64 then
                          v2Rd32 (st + 164#64) (fun te => onDone 0#64 idx_k' te) m7
                        else v2IndDeclRecIdxLoop Γc st rt onDone k cur2 (i + 1#64) idx_k' m7) m6)
                      m5) m4) m3) m2
          v2Rd64 (st + 48#64) (fun np m2 =>
            if i.ult np = true then
              v2Rd64 (st + 272#64 + i * 8#64) (fun pi => afterArg idx_k pi) m2
            else v2Rd64 (st + 216#64) (fun ni m3 =>
              if idx_k.ult ni = false then onDone cur idx_k 13#32 m3
              else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun ifv m4 =>
                if ifv = 0#64 then onDone cur idx_k 15#32 m4
                else v2Wr64 (st + 400#64 + idx_k * 8#64) ifv
                  (v2Wr64 (st + 224#64) (idx_k + 1#64) (afterArg (idx_k + 1#64) ifv)) m4) m3) m2)
            m1) m

/-- Pass 5b minor-premise builder loop in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecMinorsLoop (Γc : Env) (st rt ih_str : BitVec 64)
    (onDone : Mem 64 → Prop) (Q : Post [i32]) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, cs, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 => sc ≠ 0#32 ∧ onDone m1) m
  | k + 1, cs, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone m1
        else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun cnstr m2 =>
          v2Call1 Γc "lk_v2_ind_build_minor" [i64, i64, i64] i64 (st, cnstr, ih_str, ())
            (fun mfv m3 =>
              if mfv = 0#64 then
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ih_str, ()) (fun _ =>
                  v2Rd32 (st + 164#64) (fun te => Q (te, ()))) m3
              else v2Rd64 (st + 248#64) (fun nm1 =>
                v2Wr64 (st + 528#64 + nm1 * 8#64) mfv (fun m4 =>
                  v2Rd64 (st + 248#64) (fun nm2 =>
                    v2Wr64 (st + 248#64) (nm2 + 1#64) (fun m5 =>
                      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl m6 =>
                        v2IndDeclRecMinorsLoop Γc st rt ih_str onDone Q k tl m6) m5)) m4)) m3)
            m2) m1) m

/-- Pass 5c forward rule-builder loop (only when `has_large_elim != 0`). -/
@[expose] def v2IndDeclRecRulesBuildLoop (Γc : Env) (st rt rec_ty rec_lps rec_lvls : BitVec 64)
    (onDone : BitVec 64 → Mem 64 → Prop) (Q : Post [i32]) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cs, cidx, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 => sc ≠ 0#32 ∧ onDone cidx m1) m
  | k + 1, cs, cidx, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone cidx m1
        else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun cnstr m2 =>
          v2Call1 Γc "lk_v2_ind_build_rule" [i64, i64, i64, i64] i64
            (st, cnstr, cidx, rec_lvls, ()) (fun rule m3 =>
              if rule = 0#64 then
                v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 4400#64, cidx, ())
                  (fun _ => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_ty, ()) fun _ =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_lps, ()) fun _ =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_lvls, ()) fun _ =>
                        v2Rd32 (st + 164#64) (fun te => Q (te, ()))) m3
              else v2Wr64 (st + 4400#64 + cidx * 8#64) rule (fun m4 =>
                v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl m5 =>
                  v2IndDeclRecRulesBuildLoop Γc st rt rec_ty rec_lps rec_lvls onDone Q k tl
                    (cidx + 1#64) m5) m4) m3) m2) m1) m

/-- Pass 5c reverse `rules` cons-list loop (only when `has_large_elim != 0`). -/
@[expose] def v2IndDeclRecRulesConsLoop (Γc : Env) (st rt rec_ty rec_lps : BitVec 64)
    (onDone : BitVec 64 → Mem 64 → Prop) (Q : Post [i32]) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, rj, rules, m => ¬ ((0#64 : BitVec 64).ult rj = true) ∧ onDone rules m
  | k + 1, rj, rules, m =>
      if (0#64 : BitVec 64).ult rj = true then
        let j := rj - 1#64
        v2Rd64 (st + 4400#64 + j * 8#64) (fun rj_v =>
          v2Call1 Γc "lk_list_cons" [i64, i64, i64] i64 (rt, rj_v, rules, ()) (fun node m1 =>
            v2Wr64 (st + 4400#64 + j * 8#64) 0#64 (fun m2 =>
              if node = 0#64 then
                v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 4400#64, j, ())
                  (fun _ => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_ty, ()) fun _ =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_lps, ()) fun _ =>
                      Q (15#32, ())) m2
              else v2IndDeclRecRulesConsLoop Γc st rt rec_ty rec_lps onDone Q k j node m2) m1)) m
      else onDone rules m

/-- Final `.recInfo` construction & `lk_v2_ind_add_const` in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecFinish (Γc : Env) (st rt rec_ty rec_lps : BitVec 64)
    (Q : Post [i32]) (rules : BitVec 64) (m : Mem 64) : Prop :=
  v2Rd64 (st + 64#64) (fun inm1 =>
    v2Call0 Γc "lk_inc" [i64] (inm1, ()) <|
      v2Rd64 (st + 64#64) fun inm2 =>
        v2Call1 Γc "lk_list_nil" [] i64 () fun nil0 =>
          v2Call1 Γc "lk_list_cons" [i64, i64, i64] i64 (rt, inm2, nil0, ()) fun all m3 =>
            if all = 0#64 then
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rules, ()) (fun _ =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_ty, ()) fun _ =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_lps, ()) fun _ =>
                    Q (15#32, ())) m3
            else v2Rd64 (st + 128#64) (fun rnm1 =>
              v2Call0 Γc "lk_inc" [i64] (rnm1, ()) <|
                v2Rd64 (st + 128#64) fun rnm2 =>
                  v2Call1 Γc "lk_cval_mk" [i64, i64, i64, i64] i64 (rt, rnm2, rec_lps, rec_ty, ())
                    fun rcval m5 =>
                      if rcval = 0#64 then
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, all, ()) (fun _ =>
                          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rules, ()) fun _ =>
                            Q (15#32, ())) m5
                      else v2Rd64 (st + 48#64) (fun np =>
                        v2Call1 Γc "lk_box" [i64] i64 (np, ()) fun bnp =>
                          v2Rd64 (st + 216#64) fun ni =>
                            v2Call1 Γc "lk_box" [i64] i64 (ni, ()) fun bni =>
                              v2Call1 Γc "lk_box" [i64] i64 (1#64, ()) fun b1 =>
                                v2Call1 Γc "lk_rec_val_mk" [i64, i64, i64, i64, i64, i64] i64
                                  (rt, rcval, all, bnp, bni, b1, ()) fun rv0 =>
                                  v2Rd64 (st + 248#64) fun nm =>
                                    v2Call1 Γc "lk_box" [i64] i64 (nm, ()) fun bnm =>
                                      v2Rd32 (st + 144#64) fun isk =>
                                        v2Call1 Γc "lk_rec_val_finish" [i64, i64, i64, i64, i32] i64
                                          (rt, rv0, bnm, rules, isk &&& 1#32, ()) fun rval m11 =>
                                            if rval = 0#64 then Q (15#32, ()) m11
                                            else v2Call1 Γc "lk_cinfo_mk_rec" [i64, i64] i64
                                              (rt, rval, ()) (fun rci m12 =>
                                                if rci = 0#64 then Q (15#32, ()) m12
                                                else v2Rd64 (st + 128#64) (fun rnm3 =>
                                                  v2Call1 Γc "lk_v2_ind_add_const"
                                                    [i64, i64, i64] i32 (st, rci, rnm3, ())
                                                    fun rc =>
                                                    v2Call Γc "lk_dec" [i64, i64] [i32]
                                                      (rt, rci, ()) fun _ => Q (rc, ())) m12)
                                              m11) m5) m3) m

/-- Post-`rec_lps`/`rec_lvls` branch (large-elim vs empty-rules) in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecOnLps (Γc : Env) (st rt rec_ty : BitVec 64) (Q : Post [i32])
    (rec_lps rec_lvls : BitVec 64) (mL : Mem 64) : Prop :=
  if rec_lps = 0#64 ∨ rec_lvls = 0#64 then
    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_ty, ()) (fun _ =>
      v2IndDecOpt Γc rt rec_lps (v2IndDecOpt Γc rt rec_lvls (Q (15#32, ())))) mL
  else v2Call1 Γc "lk_list_nil" [] i64 () (fun rules0 m1 =>
    v2Rd32 (st + 156#64) (fun hle m2 =>
      if hle ≠ 0#32 then
        v2Rd64 (st + 80#64) (fun cs0 m3 =>
          ∃ kb, v2IndDeclRecRulesBuildLoop Γc st rt rec_ty rec_lps rec_lvls
            (fun cidx m4 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_lvls, ()) (fun _ m5 =>
                ∃ kc, v2IndDeclRecRulesConsLoop Γc st rt rec_ty rec_lps
                  (v2IndDeclRecFinish Γc st rt rec_ty rec_lps Q) Q kc cidx rules0 m5) m4)
            Q kb cs0 0#64 m3) m2
      else v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_lvls, ())
        (fun _ => v2IndDeclRecFinish Γc st rt rec_ty rec_lps Q rules0) m2) m1) mL

/-- Post-`rec_ty` rules + `rec_lps`/`rec_lvls` construction in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecAfterRecTy (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (rec_ty : BitVec 64) (m : Mem 64) : Prop :=
  let onLps := v2IndDeclRecOnLps Γc st rt rec_ty Q
  let onNonParam : Mem 64 → Prop := fun mN =>
    v2Rd64 (st + 40#64) (fun lps1 =>
      v2Call0 Γc "lk_inc" [i64] (lps1, ()) fun m1 =>
        v2Rd64 (st + 40#64) (fun lps2 =>
          v2Rd64 (st + 96#64) (fun lvls1 =>
            v2Call0 Γc "lk_inc" [i64] (lvls1, ()) fun m2 =>
              v2Rd64 (st + 96#64) (fun lvls2 => onLps lps2 lvls2) m2)) m1) mN
  v2Rd64 (st + 120#64) (fun el1 =>
    v2Call1 Γc "lk_is_scalar" [i64] i32 (el1, ()) fun sc m1 =>
      if sc ≠ 0#32 then onNonParam m1
      else v2Rd64 (st + 120#64) (fun el2 =>
        v2Call1 Γc "lk_obj_tag" [i64] i32 (el2, ()) fun tag m2 =>
          if tag ≠ 4#32 then onNonParam m2
          else v2Rd64 (st + 120#64) (fun el3 =>
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (el3, 0#32, ()) fun pid =>
              v2Call0 Γc "lk_inc" [i64] (pid, ()) <|
                v2Rd64 (st + 40#64) fun lps1 =>
                  v2Call0 Γc "lk_inc" [i64] (lps1, ()) <|
                    v2Rd64 (st + 40#64) fun lps2 =>
                      v2Call1 Γc "lk_list_cons" [i64, i64, i64] i64 (rt, pid, lps2, ())
                        fun rlps =>
                        v2Rd64 (st + 120#64) fun el4 =>
                          v2Call0 Γc "lk_inc" [i64] (el4, ()) <|
                            v2Rd64 (st + 96#64) fun lvls1 =>
                              v2Call0 Γc "lk_inc" [i64] (lvls1, ()) <|
                                v2Rd64 (st + 120#64) fun el5 =>
                                  v2Rd64 (st + 96#64) fun lvls2 =>
                                    v2Call1 Γc "lk_list_cons" [i64, i64, i64] i64
                                      (rt, el5, lvls2, ()) (onLps rlps)) m2) m1) m

/-- Pass 5c `rec_ty` pi-telescope stages (`rt5`..`capp`) in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecOnRecTy (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (rt5 rec_ty : BitVec 64) (m16 : Mem 64) : Prop :=
  v2IndDecOpt Γc rt rt5 (fun m17 =>
    if rec_ty = 0#64 then Q (15#32, ()) m17
    else v2IndDeclRecAfterRecTy Γc st rt Q rec_ty m17) m16

/-- Pass 5c `rt5 → infer_implicit` stage in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecOnRt5 (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (rt4 rt5 : BitVec 64) (m15 : Mem 64) : Prop :=
  v2IndDecOpt Γc rt rt4 (fun m15a =>
    if rt5 ≠ 0#64 then v2Call1 Γc "lk_expr_infer_implicit" [i64, i64, i32] i64
      (rt, rt5, 1#32, ()) (v2IndDeclRecOnRecTy Γc st rt Q rt5) m15a
    else v2IndDeclRecOnRecTy Γc st rt Q rt5 0#64 m15a) m15

/-- Pass 5c `rt4 → params pi` stage in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecOnRt4 (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (rt3 rt4 : BitVec 64) (m13 : Mem 64) : Prop :=
  v2IndDecOpt Γc rt rt3 (fun m14 =>
    if rt4 ≠ 0#64 then v2Rd64 (st + 48#64) (fun np =>
      v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
        (rt, st + 168#64, np, st + 272#64, rt4, 0#32, ())
        (v2IndDeclRecOnRt5 Γc st rt Q rt4)) m14
    else v2IndDeclRecOnRt5 Γc st rt Q rt4 0#64 m14) m13

/-- Pass 5c `rt3 → m_C pi` stage in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecOnRt3 (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (rt2 rt3 : BitVec 64) (m10 : Mem 64) : Prop :=
  v2IndDecOpt Γc rt rt2 (fun m11 =>
    v2Rd64 (st + 240#64) (fun mC2 => v2Wr64 (st + 264#64) mC2 (fun m12 =>
      if rt3 ≠ 0#64 then v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
        (rt, st + 168#64, 1#64, st + 264#64, rt3, 0#32, ())
        (v2IndDeclRecOnRt4 Γc st rt Q rt3) m12
      else v2IndDeclRecOnRt4 Γc st rt Q rt3 0#64 m12)) m11) m10

/-- Pass 5c `rt2 → minors pi` stage in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecOnRt2 (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (rt1 rt2 : BitVec 64) (m8 : Mem 64) : Prop :=
  v2IndDecOpt Γc rt rt1 (fun m9 =>
    if rt2 ≠ 0#64 then v2Rd64 (st + 248#64) (fun nm =>
      v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
        (rt, st + 168#64, nm, st + 528#64, rt2, 0#32, ())
        (v2IndDeclRecOnRt3 Γc st rt Q rt2)) m9
    else v2IndDeclRecOnRt3 Γc st rt Q rt2 0#64 m9) m8

/-- Pass 5c `capp → rt1` stage in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecOnCapp (Γc : Env) (st rt ca0 : BitVec 64) (Q : Post [i32])
    (capp : BitVec 64) (m4 : Mem 64) : Prop :=
  if capp = 0#64 then
    (if ca0 = 0#64 then v2Rd64 (st + 232#64) (fun maj2 =>
      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, maj2, ()) fun _ => Q (15#32, ())) m4
    else Q (15#32, ()) m4)
  else v2Rd64 (st + 232#64) (fun maj3 => v2Wr64 (st + 264#64) maj3 (fun m5 =>
    v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
      (rt, st + 168#64, 1#64, st + 264#64, capp, 0#32, ()) (fun rt1 m6 =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, capp, ()) (fun _ m7 =>
          if rt1 ≠ 0#64 then v2Rd64 (st + 216#64) (fun ni2 =>
            v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
              (rt, st + 168#64, ni2, st + 400#64, rt1, 0#32, ())
              (v2IndDeclRecOnRt2 Γc st rt Q rt1)) m7
          else v2IndDeclRecOnRt2 Γc st rt Q rt1 0#64 m7) m6) m5)) m4

/-- Pass 5c `rec_ty` pi-telescope builder in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecPass5c (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (m : Mem 64) : Prop :=
  v2Rd64 (st + 240#64) (fun mC0 =>
    v2Call0 Γc "lk_inc" [i64] (mC0, ()) fun m1 =>
      v2Rd64 (st + 240#64) (fun mC1 =>
        v2Rd64 (st + 216#64) fun ni =>
          v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
            (rt, mC1, ni, st + 400#64, ()) (fun ca0 m2 =>
              v2Rd64 (st + 232#64) (fun maj1 =>
                v2Call0 Γc "lk_inc" [i64] (maj1, ()) fun m3 =>
                  if ca0 ≠ 0#64 then
                    v2Rd64 (st + 232#64) (fun maj2 =>
                      v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, maj2, ())
                        (v2IndDeclRecOnCapp Γc st rt ca0 Q)) m3
                  else v2IndDeclRecOnCapp Γc st rt ca0 Q 0#64 m3) m2)) m1) m

/-- Motive `cty2` continuation (fresh `m_C`, `ih_str`, minors loop, Pass 5c). -/
@[expose] def v2IndDeclRecOnCty2 (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (cty1 cty2 : BitVec 64) (m15 : Mem 64) : Prop :=
  v2IndDecOpt Γc rt cty1 (fun m16 =>
    if cty2 = 0#64 then Q (15#32, ()) m16
    else v2Call1 Γc "lk_v2_ind_mk_short_name" [i64, i64, i64] i64
      (rt, 0x0000657669746F6D#64, 6#64, ()) (fun nmm m17 =>
        if nmm = 0#64 then
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cty2, ()) (fun _ => Q (15#32, ())) m17
        else v2Call1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
          (rt, st + 168#64, st + 192#64, nmm, cty2, 0#32, ()) (fun cfv m18 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, nmm, ()) (fun _ m19 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cty2, ()) (fun _ m20 =>
                if cfv = 0#64 then Q (15#32, ()) m20
                else v2Wr64 (st + 240#64) cfv (fun m21 =>
                  v2Call1 Γc "lk_v2_ind_mk_short_str" [i64, i64, i64] i64
                    (rt, 0x68695F#64, 3#64, ()) (fun ihs m22 =>
                      if ihs = 0#64 then Q (15#32, ()) m22
                      else v2Rd64 (st + 80#64) (fun cs0 m23 =>
                        ∃ km, v2IndDeclRecMinorsLoop Γc st rt ihs
                          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ihs, ())
                            (fun _ => v2IndDeclRecPass5c Γc st rt Q))
                          Q km cs0 m23) m22) m21) m20) m19) m18) m17) m16) m15

/-- Motive & major-premise setup after `mty` in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecMotive (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (mty : BitVec 64) (m4 : Mem 64) : Prop :=
  if mty = 0#64 then Q (15#32, ()) m4
  else v2Call1 Γc "lk_v2_ind_mk_short_name" [i64, i64, i64] i64 (rt, 0x74#64, 1#64, ())
    (fun nmt m5 =>
      if nmt = 0#64 then
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, mty, ()) (fun _ => Q (15#32, ())) m5
      else v2Call1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
        (rt, st + 168#64, st + 192#64, nmt, mty, 0#32, ()) (fun maj m6 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, nmt, ()) (fun _ m7 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, mty, ()) (fun _ m8 =>
              if maj = 0#64 then Q (15#32, ()) m8
              else v2Wr64 (st + 232#64) maj (fun m9 =>
                v2Rd64 (st + 120#64) (fun el1 =>
                  v2Call0 Γc "lk_inc" [i64] (el1, ()) <|
                    v2Rd64 (st + 120#64) fun el2 =>
                      v2Call1 Γc "lk_expr_mk_sort" [i64, i64] i64 (rt, el2, ()) fun cty0 m11 =>
                        v2Rd64 (st + 232#64) (fun maj2 =>
                          v2Wr64 (st + 264#64) maj2 (fun m12 =>
                            let onCty1 : BitVec 64 → Mem 64 → Prop := fun cty1 m13 =>
                              v2IndDecOpt Γc rt cty0 (fun m14 =>
                                if cty1 ≠ 0#64 then v2Rd64 (st + 216#64) (fun ni =>
                                  v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
                                    (rt, st + 168#64, ni, st + 400#64, cty1, 0#32, ())
                                    (v2IndDeclRecOnCty2 Γc st rt Q cty1)) m14
                                else v2IndDeclRecOnCty2 Γc st rt Q cty1 0#64 m14) m13
                            if cty0 ≠ 0#64 then
                              v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
                                (rt, st + 168#64, 1#64, st + 264#64, cty0, 0#32, ()) onCty1 m12
                            else onCty1 0#64 m12)) m11) m9) m8) m7) m6) m5) m4

/-- Post-Pass-5a motive & minors setup in `lk_v2_ind_declare_rec`. -/
@[expose] def v2IndDeclRecAfterIdx (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (cur idx_k : BitVec 64) (rc : BitVec 32) (m : Mem 64) : Prop :=
  v2IndDecOpt Γc rt cur (fun m1 =>
    if rc ≠ 0#32 then Q (rc, ()) m1
    else v2Rd64 (st + 216#64) (fun ni m1' =>
      if idx_k ≠ ni then Q (13#32, ()) m1'
      else v2Rd64 (st + 104#64) (fun ic1 =>
        v2Call0 Γc "lk_inc" [i64] (ic1, ()) fun m2 =>
          v2Rd64 (st + 104#64) (fun ic2 =>
            v2Rd64 (st + 48#64) fun np =>
              v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                (rt, ic2, np, st + 272#64, ()) (fun mty0 m3 =>
                  let onMty := v2IndDeclRecMotive Γc st rt Q
                  if mty0 ≠ 0#64 then
                    v2Rd64 (st + 216#64) (fun ni =>
                      v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                        (rt, mty0, ni, st + 400#64, ()) onMty) m3
                  else onMty 0#64 m3)) m2) m1') m1) m

/-- CPS spec for `lk_v2_ind_declare_rec(st)`. -/
@[expose] def v2IndDeclareRecSpec (Γc : Env) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2Rd64 (st + 72#64) (fun oty =>
        v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, oty, ()) (fun cur0 m1 =>
          if cur0 = 0#64 then v2Rd32 (st + 164#64) (fun te => Q (te, ())) m1
          else ∃ ki, v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q)
            ki cur0 0#64 0#64 m1))) m

/-! ## 2. `lk_v2_ind_check_rec` (`31/32`) -/

/-- Constructor telescope loop inside `lk_v2_ind_check_rec`. -/
@[expose] def v2IndCheckRecTeleLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, n_bu, _, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        tag ≠ 7#32 ∧ onDone cur n_bu 0#32 m1) m
  | k + 1, cur, n_bu, i, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        if tag ≠ 7#32 then onDone cur n_bu 0#32 m1
        else v2Rd64 (st + 48#64) (fun np m2 =>
          if i.ult np = true then
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
              v2Rd64 (st + 272#64 + i * 8#64) (fun pi m4 =>
                v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pi, ())
                  (fun nxt m5 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m6 =>
                      if nxt = 0#64 then onDone 0#64 n_bu 15#32 m6
                      else v2IndCheckRecTeleLoop Γc st rt onDone k nxt n_bu (i + 1#64) m6) m5)
                  m4) m3) m2
          else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun loc m3 =>
            if loc = 0#64 then onDone cur n_bu 15#32 m3
            else v2Wr64 (st + 2608#64 + n_bu * 8#64) loc (fun m4 =>
              v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
                v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ())
                  (fun nxt m6 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m7 =>
                      if nxt = 0#64 then onDone 0#64 (n_bu + 1#64) 15#32 m7
                      else v2IndCheckRecTeleLoop Γc st rt onDone k nxt (n_bu + 1#64) (i + 1#64) m7)
                      m6) m5) m4) m3) m2) m1) m

/-- Post-telescope iota reduction check & cleanup for one ctor in `lk_v2_ind_check_rec`. -/
@[expose] def v2IndCheckRecAfterTele (Γc : Env) (st rt rec_pre cnm saved_h saved_n : BitVec 64)
    (onNext : BitVec 32 → Mem 64 → Prop) (cur n_bu : BitVec 64) (rc0 : BitVec 32)
    (m : Mem 64) : Prop :=
  let afterCln : BitVec 32 → Mem 64 → Prop := fun rc2 mC =>
    v2IndDecOpt Γc rt cur (fun mC1 =>
      v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 2608#64, n_bu, ()) (fun _ mC2 =>
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) saved_h (v2Wr64 (st + 176#64) saved_n (fun mC3 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onNext rc2) mC3))) mC2)
        mC1) mC
  let afterVid : BitVec 32 → Mem 64 → Prop := fun rc1 mV =>
    if rc1 = 0#32 then
      v2Call0 Γc "lk_inc" [i64] (cnm, ()) (fun mV1 =>
        v2Rd64 (st + 96#64) (fun lvls1 =>
          v2Call0 Γc "lk_inc" [i64] (lvls1, ()) fun mV2 =>
            v2Rd64 (st + 96#64) (fun lvls2 =>
              v2Call1 Γc "lk_expr_mk_const" [i64, i64, i64] i64 (rt, cnm, lvls2, ())
                (fun in0 mV3 =>
                  let onIn1 : BitVec 64 → Mem 64 → Prop := fun in1 mV4 =>
                    let onIntro : BitVec 64 → Mem 64 → Prop := fun intro mV5 =>
                      v2Call0 Γc "lk_inc" [i64] (rec_pre, ()) (fun mV6 =>
                        v2Rd64 (st + 216#64) (fun ni =>
                          v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                            (rt, rec_pre, ni, st + 2352#64, ()) (fun l0 mV7 =>
                              let onLhs : BitVec 64 → Mem 64 → Prop := fun lhs mV8 =>
                                if lhs = 0#64 then
                                  v2IndDecHalves Γc rt l0 intro (afterCln 15#32) mV8
                                else v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, lhs, ())
                                  (fun exp_ty mV9 =>
                                    let onRed : BitVec 64 → Mem 64 → Prop := fun red mV10 =>
                                      let onAct : BitVec 64 → Mem 64 → Prop := fun act_ty mV11 =>
                                        let finishIota : BitVec 32 → Mem 64 → Prop := fun rcI mI =>
                                          v2IndDecOpt Γc rt act_ty (v2IndDecOpt Γc rt red
                                            (v2IndDecOpt Γc rt exp_ty (fun mI3 =>
                                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lhs, ())
                                                (fun _ => afterCln rcI) mI3))) mI
                                        if exp_ty = 0#64 ∨ red = 0#64 ∨ act_ty = 0#64 then
                                          v2Rd32 (st + 164#64) finishIota mV11
                                        else v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32
                                          (st, act_ty, exp_ty, ()) (fun eq mV12 =>
                                            v2Rd32 (st + 164#64) (fun te mV13 =>
                                              if te ≠ 0#32 then finishIota te mV13
                                              else if eq = 0#32 then finishIota 13#32 mV13
                                              else finishIota 0#32 mV13) mV12) mV11
                                      if red ≠ 0#64 then
                                        v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64
                                          (st, red, ()) onAct mV10
                                      else onAct 0#64 mV10
                                    if exp_ty ≠ 0#64 then
                                      v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64
                                        (st, lhs, ()) onRed mV9
                                    else onRed 0#64 mV9) mV8
                              if l0 ≠ 0#64 ∧ intro ≠ 0#64 then
                                v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64
                                  (rt, l0, intro, ()) onLhs mV7
                              else onLhs 0#64 mV7)) mV6) mV5
                    if in1 ≠ 0#64 then
                      v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                        (rt, in1, n_bu, st + 2608#64, ()) onIntro mV4
                    else onIntro 0#64 mV4
                  if in0 ≠ 0#64 then
                    v2Rd64 (st + 48#64) (fun np =>
                      v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                        (rt, in0, np, st + 272#64, ()) onIn1) mV3
                  else onIn1 0#64 mV3)) mV2) mV1) mV
    else afterCln rc1 mV
  if rc0 = 0#32 then
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, cur, st + 2352#64, ())
      (fun vid m1 =>
        if vid ≠ 1#32 then afterVid (if vid = 2#32 then 15#32 else 13#32) m1
        else afterVid 0#32 m1) m
  else afterVid rc0 m

/-- Constructor iota-check loop in `lk_v2_ind_check_rec`. -/
@[expose] def v2IndCheckRecLoop (Γc : Env) (st rt rec_pre : BitVec 64)
    (Q : Post [i32]) : Nat → BitVec 64 → BitVec 32 → Mem 64 → Prop
  | 0, cs, rc, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
        (¬ (sc = 0#32 ∧ rc = 0#32)) ∧
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_pre, ()) (fun _ => Q (rc, ())) m1) m
  | k + 1, cs, rc, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
        if sc = 0#32 ∧ rc = 0#32 then
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun cnstr m2 =>
            v2Call1 Γc "lk_ctor_decl_name" [i64] i64 (cnstr, ()) (fun cnm m3 =>
              v2Rd64 (st + 168#64) (fun saved_h =>
                v2Rd64 (st + 176#64) fun saved_n =>
                  v2Call0 Γc "lk_inc" [i64] (saved_h, ()) fun m4 =>
                    v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (cnstr, ()) (fun cur0 m5 =>
                      v2Call0 Γc "lk_inc" [i64] (cur0, ()) (fun m6 =>
                        ∃ kt, v2IndCheckRecTeleLoop Γc st rt
                          (v2IndCheckRecAfterTele Γc st rt rec_pre cnm saved_h saved_n fun rc' m7 =>
                            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ())
                              (fun tl m8 => v2IndCheckRecLoop Γc st rt rec_pre Q k tl rc' m8) m7)
                          kt cur0 0#64 0#64 m6) m5) m4) m3) m2) m1
        else v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_pre, ()) (fun _ => Q (rc, ())) m1) m

/-- CPS spec for `lk_v2_ind_check_rec(st)`. -/
@[expose] def v2IndCheckRecSpec (Γc : Env) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2Rd64 (st + 8#64) (fun pool =>
        v2Rd64 (st + 16#64) (fun env =>
          v2Rd64 (st + 128#64) (fun rnm =>
            v2Call1 Γc "lk_env_find_rt" [i64, i64, i64, i64] i64 (rt, pool, env, rnm, ())
              (fun rci m1 =>
                if rci = 0#64 then Q (13#32, ()) m1
                else v2Call1 Γc "lk_cinfo_lparams" [i64] i64 (rci, ()) (fun rlps m2 =>
                  v2Call1 Γc "lk_cinfo_type" [i64] i64 (rci, ()) (fun rty m3 =>
                    v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, rty, rlps, ())
                      (fun chk m4 =>
                        if chk = 0#64 then v2Rd32 (st + 164#64) (fun te => Q (te, ())) m4
                        else v2Call Γc "lk_dec" [i64, i64] [i32] (rt, chk, ()) (fun _ m5 =>
                          v2Rd32 (st + 156#64) (fun hle m6 =>
                            if hle = 0#32 then Q (0#32, ()) m6
                            else v2Call1 Γc "lk_level_lparams_to_levels" [i64, i64] i64
                              (rt, rlps, ()) (fun rlvls m7 =>
                                if rlvls = 0#64 then Q (15#32, ()) m7
                                else v2Rd64 (st + 128#64) (fun rnm1 =>
                                  v2Call0 Γc "lk_inc" [i64] (rnm1, ()) fun m8 =>
                                    v2Rd64 (st + 128#64) (fun rnm2 =>
                                      v2Call1 Γc "lk_expr_mk_const" [i64, i64, i64] i64
                                        (rt, rnm2, rlvls, ()) (fun rp0 m9 =>
                                          let onRp1 : BitVec 64 → Mem 64 → Prop := fun rp1 m10 =>
                                            let onRp2 : BitVec 64 → Mem 64 → Prop := fun rp2 m11 =>
                                              let onPre : BitVec 64 → Mem 64 → Prop :=
                                                fun pre m12 =>
                                                  if pre = 0#64 then Q (15#32, ()) m12
                                                  else v2Rd64 (st + 80#64) (fun cs0 m13 =>
                                                    ∃ k, v2IndCheckRecLoop Γc st rt pre Q
                                                      k cs0 0#32 m13) m12
                                              if rp2 ≠ 0#64 then
                                                v2Rd64 (st + 248#64) (fun nm =>
                                                  v2Call1 Γc "lk_v2_ind_mk_app_n"
                                                    [i64, i64, i64, i64] i64
                                                    (rt, rp2, nm, st + 528#64, ()) onPre) m11
                                              else onPre 0#64 m11
                                            if rp1 ≠ 0#64 then
                                              v2Rd64 (st + 240#64) (fun mC0 =>
                                                v2Call0 Γc "lk_inc" [i64] (mC0, ()) fun m10a =>
                                                  v2Rd64 (st + 240#64) (fun mC1 =>
                                                    v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64
                                                      (rt, rp1, mC1, ()) onRp2) m10a) m10
                                            else onRp2 0#64 m10
                                          if rp0 ≠ 0#64 then
                                            v2Rd64 (st + 48#64) (fun np =>
                                              v2Call1 Γc "lk_v2_ind_mk_app_n"
                                                [i64, i64, i64, i64] i64
                                                (rt, rp0, np, st + 272#64, ()) onRp1) m9
                                          else onRp1 0#64 m9)) m8) m7) m6) m5) m4) m3) m2) m1))))) m

end

/-! ## 3. Private Direct-Stepper Helpers -/

private theorem wp_v2And32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a &&& b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (Arg.var a, Arg.imm b, ())) k) m := by
  rw [wp_let_and_eq]; exact hk

private theorem wp_v2DecOpt {Γ Γc : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt x : BitVec 64} {K : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hsub : v2EnvSub Γc Γ) (h : v2IndDecOpt Γc rt x K m)
    (hk : ∀ m', K m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.group (fun _ => .cons k .nil) fun Js =>
      .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var x, Arg.imm 0#64, ())) fun p =>
        .jnz (Arg.var p.1)
          (@Expr.call Val Cont rs "lk_dec" [i64, i64] [i32] (Arg.var rt, Arg.var x, ())
            (fun _ => .jump Js.1 ()) .auto)
          (.jump Js.1 ())) m := by
  refine wp_join_group (ts := []) (fun _ m' => K m') (fun _ _ m' hK => hk m' hK) fun _ hJ =>
    wp_v2Ne64 (fun hxn => by
        have hxn' : x ≠ 0#64 := hxn; dsimp only [v2IndDecOpt] at h; rw [ite_eq_left hxn'] at h
        exact wp_v2Call hsub h fun _ m' hK => hJ () m' hK)
      (fun hx0 => by
        have hx0' : x = 0#64 := hx0; dsimp only [v2IndDecOpt] at h
        rw [ite_eq_right (Classical.not_not.mpr hx0')] at h; exact hJ () m h)

private theorem wp_v2DecHalves {Γ Γc : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt a b : BitVec 64} {K : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hsub : v2EnvSub Γc Γ) (h : v2IndDecHalves Γc rt a b K m)
    (hk : ∀ m', K m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.group (fun _ => .cons (fun (_ : Tup Val []) =>
      .group (fun _ => .cons k .nil) fun Js2 =>
        .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var b, Arg.imm 0#64, ())) fun p1 =>
          .jnz (Arg.var p1.1)
            (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var a, Arg.imm 0#64, ())) fun p2 =>
              .jnz (Arg.var p2.1)
                (@Expr.call Val Cont rs "lk_dec" [i64, i64] [i32] (Arg.var rt, Arg.var b, ())
                  (fun _ => .jump Js2.1 ()) .auto)
                (.jump Js2.1 ()))
            (.jump Js2.1 ())) .nil) fun Js1 =>
      .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var a, Arg.imm 0#64, ())) fun p1 =>
        .jnz (Arg.var p1.1)
          (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var b, Arg.imm 0#64, ())) fun p2 =>
            .jnz (Arg.var p2.1)
              (@Expr.call Val Cont rs "lk_dec" [i64, i64] [i32] (Arg.var rt, Arg.var a, ())
                (fun _ => .jump Js1.1 ()) .auto)
              (.jump Js1.1 ()))
          (.jump Js1.1 ())) m := by
  dsimp only [v2IndDecHalves] at h
  let dec2 : Mem 64 → Prop := fun m1 =>
    if b ≠ 0#64 ∧ a = 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, b, ()) (fun _ => K) m1
    else K m1
  refine wp_join_group (ts := []) (fun _ m1 => dec2 m1) ?_ ?_
  · rintro _ ⟨⟩ m1 hd1
    refine wp_join_group (ts := []) (fun _ m2 => K m2) (fun _ _ m2 hK => hk m2 hK) fun _ hD2 =>
      wp_v2Ne64 (fun hb => wp_v2Eq64 (fun ha => by
          have hboth : b ≠ 0#64 ∧ a = 0#64 := ⟨hb, ha⟩
          dsimp only [dec2] at hd1; rw [ite_eq_left hboth] at hd1
          exact wp_v2Call hsub hd1 fun _ m2 hK => hD2 () m2 hK) (fun han => by
          have hnb : ¬ (b ≠ 0#64 ∧ a = 0#64) := fun h => han h.2
          dsimp only [dec2] at hd1; rw [ite_eq_right hnb] at hd1; exact hD2 () m1 hd1))
        (fun hb0 => by
          have hnb : ¬ (b ≠ 0#64 ∧ a = 0#64) := fun h => h.1 hb0
          dsimp only [dec2] at hd1; rw [ite_eq_right hnb] at hd1; exact hD2 () m1 hd1)
  · intro _ hD1
    exact wp_v2Ne64 (fun ha => wp_v2Eq64 (fun hb => by
        have hboth : a ≠ 0#64 ∧ b = 0#64 := ⟨ha, hb⟩; rw [ite_eq_left hboth] at h
        exact wp_v2Call hsub h fun _ m1 hd1 => hD1 () m1 hd1) (fun hbn => by
        have hnb : ¬ (a ≠ 0#64 ∧ b = 0#64) := fun h => hbn h.2
        rw [ite_eq_right hnb] at h; exact hD1 () m h))
      (fun ha0 => by
        have hnb : ¬ (a ≠ 0#64 ∧ b = 0#64) := fun h => h.1 ha0
        rw [ite_eq_right hnb] at h; exact hD1 () m h)

private theorem v2IndDeclRecIdxLoop_step {Γc : Env} {st rt : BitVec 64}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop} {k : Nat}
    {cur i idx_k : BitVec 64}
    {m : Mem 64} (h : v2IndDeclRecIdxLoop Γc st rt onDone k cur i idx_k m) :
    v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
      (tag ≠ 7#32 ∧ onDone cur idx_k 0#32 m1) ∨
      (∃ k', k' < k ∧ tag = 7#32 ∧
        let afterArg : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun idx_k' arg_fv m2 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, arg_fv, ())
              (fun inst m4 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5 =>
                  if inst = 0#64 then onDone 0#64 idx_k' 15#32 m5
                  else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur2 m6 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7 =>
                      if cur2 = 0#64 then
                        v2Rd32 (st + 164#64) (fun te => onDone 0#64 idx_k' te) m7
                      else v2IndDeclRecIdxLoop Γc st rt onDone k' cur2 (i + 1#64) idx_k' m7) m6)
                    m5) m4) m3) m2
        v2Rd64 (st + 48#64) (fun np m2 =>
          if i.ult np = true then
            v2Rd64 (st + 272#64 + i * 8#64) (fun pi => afterArg idx_k pi) m2
          else v2Rd64 (st + 216#64) (fun ni m3 =>
            if idx_k.ult ni = false then onDone cur idx_k 13#32 m3
            else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun ifv m4 =>
              if ifv = 0#64 then onDone cur idx_k 15#32 m4
              else v2Wr64 (st + 400#64 + idx_k * 8#64) ifv
                (v2Wr64 (st + 224#64) (idx_k + 1#64) (afterArg (idx_k + 1#64) ifv)) m4) m3) m2)
          m1)) m := by
  cases k with
  | zero => exact v2Call1_mono h fun _ _ h1 => Or.inl h1
  | succ k' =>
    dsimp only [v2IndDeclRecIdxLoop] at h
    refine v2Call1_mono h fun tag m1 h1 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h1; exact Or.inl ⟨ht, h1⟩
    · rw [ite_eq_right ht] at h1
      exact Or.inr ⟨k', Nat.lt_succ_self k', Classical.not_not.mp ht, h1⟩

private theorem v2IndDeclRecMinorsLoop_step {Γc : Env} {st rt ih_str : BitVec 64}
    {onDone : Mem 64 → Prop} {Q : Post [i32]} {k : Nat} {cs : BitVec 64} {m : Mem 64}
    (h : v2IndDeclRecMinorsLoop Γc st rt ih_str onDone Q k cs m) :
    v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
      (sc ≠ 0#32 ∧ onDone m1) ∨
      (∃ k', k' < k ∧ sc = 0#32 ∧
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun cnstr m2 =>
          v2Call1 Γc "lk_v2_ind_build_minor" [i64, i64, i64] i64 (st, cnstr, ih_str, ())
            (fun mfv m3 =>
              if mfv = 0#64 then
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ih_str, ()) (fun _ =>
                  v2Rd32 (st + 164#64) (fun te => Q (te, ()))) m3
              else v2Rd64 (st + 248#64) (fun nm1 =>
                v2Wr64 (st + 528#64 + nm1 * 8#64) mfv (fun m4 =>
                  v2Rd64 (st + 248#64) (fun nm2 =>
                    v2Wr64 (st + 248#64) (nm2 + 1#64) (fun m5 =>
                      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl m6 =>
                        v2IndDeclRecMinorsLoop Γc st rt ih_str onDone Q k' tl m6) m5)) m4)) m3)
            m2) m1)) m := by
  cases k with
  | zero => exact v2Call1_mono h fun _ _ h1 => Or.inl h1
  | succ k' =>
    dsimp only [v2IndDeclRecMinorsLoop] at h
    refine v2Call1_mono h fun sc m1 h1 => ?_
    by_cases hsc : sc ≠ 0#32
    · rw [ite_eq_left hsc] at h1; exact Or.inl ⟨hsc, h1⟩
    · rw [ite_eq_right hsc] at h1
      exact Or.inr ⟨k', Nat.lt_succ_self k', Classical.not_not.mp hsc, h1⟩

private theorem v2IndDeclRecRulesBuildLoop_step {Γc : Env}
    {st rt rec_ty rec_lps rec_lvls : BitVec 64} {onDone : BitVec 64 → Mem 64 → Prop}
    {Q : Post [i32]} {k : Nat} {cs cidx : BitVec 64} {m : Mem 64}
    (h : v2IndDeclRecRulesBuildLoop Γc st rt rec_ty rec_lps rec_lvls onDone Q k cs cidx m) :
    v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
      (sc ≠ 0#32 ∧ onDone cidx m1) ∨
      (∃ k', k' < k ∧ sc = 0#32 ∧
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun cnstr m2 =>
          v2Call1 Γc "lk_v2_ind_build_rule" [i64, i64, i64, i64] i64
            (st, cnstr, cidx, rec_lvls, ()) (fun rule m3 =>
              if rule = 0#64 then
                v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 4400#64, cidx, ())
                  (fun _ => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_ty, ()) fun _ =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_lps, ()) fun _ =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_lvls, ()) fun _ =>
                        v2Rd32 (st + 164#64) (fun te => Q (te, ()))) m3
              else v2Wr64 (st + 4400#64 + cidx * 8#64) rule (fun m4 =>
                v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl m5 =>
                  v2IndDeclRecRulesBuildLoop Γc st rt rec_ty rec_lps rec_lvls onDone Q k' tl
                    (cidx + 1#64) m5) m4) m3) m2) m1)) m := by
  cases k with
  | zero => exact v2Call1_mono h fun _ _ h1 => Or.inl h1
  | succ k' =>
    dsimp only [v2IndDeclRecRulesBuildLoop] at h
    refine v2Call1_mono h fun sc m1 h1 => ?_
    by_cases hsc : sc ≠ 0#32
    · rw [ite_eq_left hsc] at h1; exact Or.inl ⟨hsc, h1⟩
    · rw [ite_eq_right hsc] at h1
      exact Or.inr ⟨k', Nat.lt_succ_self k', Classical.not_not.mp hsc, h1⟩

private theorem v2IndDeclRecRulesConsLoop_step {Γc : Env} {st rt rec_ty rec_lps : BitVec 64}
    {onDone : BitVec 64 → Mem 64 → Prop} {Q : Post [i32]} {kc' : Nat} {rj rules : BitVec 64}
    {mc : Mem 64}
    (hCL : v2IndDeclRecRulesConsLoop Γc st rt rec_ty rec_lps onDone Q kc' rj rules mc) :
    (∃ kc'', kc'' < kc' ∧ (0#64 : BitVec 64).ult rj = true ∧
      let j := rj - 1#64
      v2Rd64 (st + 4400#64 + j * 8#64) (fun rj_v =>
        v2Call1 Γc "lk_list_cons" [i64, i64, i64] i64 (rt, rj_v, rules, ()) (fun node m1 =>
          v2Wr64 (st + 4400#64 + j * 8#64) 0#64 (fun m2 =>
            if node = 0#64 then
              v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 4400#64, j, ())
                (fun _ => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_ty, ()) fun _ =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_lps, ()) fun _ => Q (15#32, ())) m2
            else v2IndDeclRecRulesConsLoop Γc st rt rec_ty rec_lps onDone Q kc'' j node m2) m1))
        mc) ∨
    (¬ ((0#64 : BitVec 64).ult rj = true) ∧ onDone rules mc) := by
  cases kc' with
  | zero => exact Or.inr hCL
  | succ kc'' =>
    dsimp only [v2IndDeclRecRulesConsLoop] at hCL
    by_cases hgt : (0#64 : BitVec 64).ult rj = true
    · rw [ite_eq_left hgt] at hCL; exact Or.inl ⟨kc'', Nat.lt_succ_self kc'', hgt, hCL⟩
    · rw [ite_eq_right hgt] at hCL; exact Or.inr ⟨hgt, hCL⟩

private theorem v2IndCheckRecTeleLoop_step {Γc : Env} {st rt : BitVec 64}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop} {k : Nat}
    {cur n_bu i : BitVec 64} {m : Mem 64}
    (h : v2IndCheckRecTeleLoop Γc st rt onDone k cur n_bu i m) :
    v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
      (tag ≠ 7#32 ∧ onDone cur n_bu 0#32 m1) ∨
      (∃ k', k' < k ∧ tag = 7#32 ∧ v2Rd64 (st + 48#64) (fun np m2 =>
        if i.ult np = true then
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
            v2Rd64 (st + 272#64 + i * 8#64) (fun pi m4 =>
              v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pi, ())
                (fun nxt m5 =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m6 =>
                    if nxt = 0#64 then onDone 0#64 n_bu 15#32 m6
                    else v2IndCheckRecTeleLoop Γc st rt onDone k' nxt n_bu (i + 1#64) m6) m5)
                m4) m3) m2
        else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun loc m3 =>
          if loc = 0#64 then onDone cur n_bu 15#32 m3
          else v2Wr64 (st + 2608#64 + n_bu * 8#64) loc (fun m4 =>
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
              v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ())
                (fun nxt m6 =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m7 =>
                    if nxt = 0#64 then onDone 0#64 (n_bu + 1#64) 15#32 m7
                    else v2IndCheckRecTeleLoop Γc st rt onDone k' nxt (n_bu + 1#64) (i + 1#64) m7)
                    m6) m5) m4) m3) m2) m1)) m := by
  cases k with
  | zero => exact v2Call1_mono h fun _ _ h1 => Or.inl h1
  | succ k' =>
    dsimp only [v2IndCheckRecTeleLoop] at h
    refine v2Call1_mono h fun tag m1 h1 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h1; exact Or.inl ⟨ht, h1⟩
    · rw [ite_eq_right ht] at h1
      exact Or.inr ⟨k', Nat.lt_succ_self k', Classical.not_not.mp ht, h1⟩

private theorem v2IndCheckRecLoop_step {Γc : Env} {st rt rec_pre : BitVec 64}
    {Q : Post [i32]} {k : Nat} {cs : BitVec 64} {rc : BitVec 32} {m : Mem 64}
    (h : v2IndCheckRecLoop Γc st rt rec_pre Q k cs rc m) :
    v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
      (¬ (sc = 0#32 ∧ rc = 0#32) ∧
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_pre, ()) (fun _ => Q (rc, ())) m1) ∨
      (∃ k', k' < k ∧ sc = 0#32 ∧ rc = 0#32 ∧
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun cnstr m2 =>
          v2Call1 Γc "lk_ctor_decl_name" [i64] i64 (cnstr, ()) (fun cnm m3 =>
            v2Rd64 (st + 168#64) (fun saved_h =>
              v2Rd64 (st + 176#64) fun saved_n =>
                v2Call0 Γc "lk_inc" [i64] (saved_h, ()) fun m4 =>
                  v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (cnstr, ()) (fun cur0 m5 =>
                    v2Call0 Γc "lk_inc" [i64] (cur0, ()) (fun m6 =>
                      ∃ kt, v2IndCheckRecTeleLoop Γc st rt
                        (v2IndCheckRecAfterTele Γc st rt rec_pre cnm saved_h saved_n fun rc' m7 =>
                          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ())
                            (fun tl m8 => v2IndCheckRecLoop Γc st rt rec_pre Q k' tl rc' m8) m7)
                        kt cur0 0#64 0#64 m6) m5) m4) m3) m2) m1)) m := by
  cases k with
  | zero => exact v2Call1_mono h fun _ _ h1 => Or.inl h1
  | succ k' =>
    dsimp only [v2IndCheckRecLoop] at h
    refine v2Call1_mono h fun sc m1 h1 => ?_
    by_cases hc : sc = 0#32 ∧ rc = 0#32
    · rw [ite_eq_left hc] at h1; exact Or.inr ⟨k', Nat.lt_succ_self k', hc.1, hc.2, h1⟩
    · rw [ite_eq_right hc] at h1; exact Or.inl ⟨hc, h1⟩

private def v2IndDeclRecNonParam (Γc : Env) (st : BitVec 64)
    (onLps : BitVec 64 → BitVec 64 → Mem 64 → Prop) (mN : Mem 64) : Prop :=
  v2Rd64 (st + 40#64) (fun lps1 => v2Call0 Γc "lk_inc" [i64] (lps1, ()) fun m1 =>
    v2Rd64 (st + 40#64) (fun lps2 => v2Rd64 (st + 96#64) (fun lvls1 =>
      v2Call0 Γc "lk_inc" [i64] (lvls1, ()) fun m2 =>
        v2Rd64 (st + 96#64) (fun lvls2 => onLps lps2 lvls2) m2)) m1) mN

private def v2IndDeclRecIdxAfterArg (Γc : Env) (st rt cur i : BitVec 64)
    (onAfterIdx : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop) (ki'' : Nat)
    (idx_k' arg_fv : BitVec 64) (m2' : Mem 64) : Prop :=
  v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3' =>
    v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, arg_fv, ()) (fun inst m4' =>
      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5' =>
        if inst = 0#64 then onAfterIdx 0#64 idx_k' 15#32 m5'
        else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur2 m6' =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7' =>
            if cur2 = 0#64 then v2Rd32 (st + 164#64) (fun te => onAfterIdx 0#64 idx_k' te) m7'
            else v2IndDeclRecIdxLoop Γc st rt onAfterIdx ki'' cur2 (i + 1#64) idx_k' m7') m6')
          m5') m4') m3') m2'

/-! ## 4. Compiled `Func.wp` Proofs (`30..31/32`) -/

/-- Function `30/32`: `lk_v2_ind_declare_rec` WP (zero-grind direct stepper). -/
public theorem lk_v2_ind_declare_rec_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndDeclareRecSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_declare_rec.body xs m Q X := by
  dsimp [lk_v2_ind_declare_rec]; rintro ⟨st, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_declare_rec_body; dsimp only [v2IndDeclareRecSpec] at h
  refine wp_v2Rd64 h fun rt h0 => wp_v2Rd64_off h0 fun oty h1 =>
    wp_v2Call1 hsub h1 fun cur0 m1 hcur0 =>
      wp_v2Eq64 (fun hc0 => by
          have hc0' : cur0 = 0#64 := hc0; rw [ite_eq_left hc0'] at hcur0
          exact wp_v2Rd32_off hcur0 fun _ hQ => hQ) fun hcn => ?_
  have hcn' : cur0 ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at hcur0
  rcases hcur0 with ⟨ki, hki⟩
  let onAfterIdx := v2IndDeclRecAfterIdx Γc st rt Q
  refine wp_join_group (ts := [i64, i64, i64, i32])
    (fun r m2 => onAfterIdx r.1 r.2.2.1 r.2.2.2.1 m2) ?_ ?_
  · rintro _ ⟨cur, _, idx_k, rc, ⟨⟩⟩ m2 hAI
    dsimp only [onAfterIdx, v2IndDeclRecAfterIdx] at hAI
    refine wp_v2DecOpt hsub hAI fun m3 h3 => wp_v2Ne32 (fun hrn => by
        have hrn' : rc ≠ 0#32 := hrn; rw [ite_eq_left hrn'] at h3; exact h3) fun hr0 => ?_
    have hr0' : rc = 0#32 := hr0; rw [ite_eq_right (Classical.not_not.mpr hr0')] at h3
    refine wp_v2Rd64_off h3 fun ni hni => wp_v2Ne64v (fun hkn => by
        have hkn' : idx_k ≠ ni := hkn; rw [ite_eq_left hkn'] at hni; exact hni) fun hke => ?_
    have hke' : idx_k = ni := hke; rw [ite_eq_right (Classical.not_not.mpr hke')] at hni
    refine wp_v2Rd64_off hni fun ic1 h4 => wp_v2Call0 hsub h4 fun m4 h5 =>
      wp_v2Rd64_off h5 fun ic2 h6 => wp_v2Rd64_off h6 fun np h7 =>
        wp_v2Add <| wp_v2Call1 hsub h7 fun mty0 m5 hmty0 => ?_
    refine wp_join_group (ts := [i64]) (fun r m6 => v2IndDeclRecMotive Γc st rt Q r.1 m6) ?_ ?_
    · rintro _ ⟨mty, ⟨⟩⟩ m6 hmty
      dsimp only [v2IndDeclRecMotive] at hmty
      refine wp_v2Eq64 (fun hm0 => by
          have hm0' : mty = 0#64 := hm0; rw [ite_eq_left hm0'] at hmty; exact hmty) fun hmn => ?_
      have hmn' : mty ≠ 0#64 := hmn; rw [ite_eq_right hmn'] at hmty
      refine wp_v2Call1 hsub hmty fun nmt m7 hnmt => wp_v2Eq64 (fun hn0 => by
          have hn0' : nmt = 0#64 := hn0; rw [ite_eq_left hn0'] at hnmt
          exact wp_v2Call hsub hnmt fun _ _ hQ => hQ) fun hnn => ?_
      have hnn' : nmt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at hnmt
      refine wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub hnmt fun maj m8 h8 =>
        wp_v2Call hsub h8 fun _ m9 h9 => wp_v2Call hsub h9 fun _ m10 hmaj =>
          wp_v2Eq64 (fun hm0 => by
              have hm0' : maj = 0#64 := hm0; rw [ite_eq_left hm0'] at hmaj; exact hmaj)
            fun hmn => ?_
      have hmn' : maj ≠ 0#64 := hmn; rw [ite_eq_right hmn'] at hmaj
      refine wp_v2Wr64_off hmaj fun m11 h11 => wp_v2Rd64_off h11 fun el1 h12 =>
        wp_v2Call0 hsub h12 fun m12 h13 => wp_v2Rd64_off h13 fun el2 h14 =>
          wp_v2Call1 hsub h14 fun cty0 m13 h15 => wp_v2Rd64_off h15 fun maj2 h16 =>
            wp_v2Wr64_off h16 fun m14 hcty0 => ?_
      let onCty2 := v2IndDeclRecOnCty2 Γc st rt Q
      let onCty1 : BitVec 64 → Mem 64 → Prop := fun cty1 m15 =>
        v2IndDecOpt Γc rt cty0 (fun m16 =>
          if cty1 ≠ 0#64 then v2Rd64 (st + 216#64) (fun ni =>
            v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
              (rt, st + 168#64, ni, st + 400#64, cty1, 0#32, ()) (onCty2 cty1)) m16
          else onCty2 cty1 0#64 m16) m15
      refine wp_join_group (ts := [i64]) (fun r m15 => onCty1 r.1 m15) ?_ ?_
      · rintro _ ⟨cty1, ⟨⟩⟩ m15 hcty1
        dsimp only [onCty1] at hcty1
        refine wp_v2DecOpt hsub hcty1 fun m16 h16' =>
          wp_join_group (ts := [i64]) (fun r m17 => onCty2 cty1 r.1 m17) ?_ ?_
        · rintro _ ⟨cty2, ⟨⟩⟩ m17 hcty2
          dsimp only [onCty2, v2IndDeclRecOnCty2] at hcty2
          refine wp_v2DecOpt hsub hcty2 fun m18 h18' => wp_v2Eq64 (fun h20 => by
              have h20' : cty2 = 0#64 := h20; rw [ite_eq_left h20'] at h18'; exact h18')
            fun h2n => ?_
          have h2n' : cty2 ≠ 0#64 := h2n; rw [ite_eq_right h2n'] at h18'
          refine wp_v2Call1 hsub h18' fun nmm m19 hnmm => wp_v2Eq64 (fun hn0 => by
              have hn0' : nmm = 0#64 := hn0; rw [ite_eq_left hn0'] at hnmm
              exact wp_v2Call hsub hnmm fun _ _ hQ => hQ) fun hnn => ?_
          have hnn' : nmm ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at hnmm
          refine wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub hnmm fun cfv m20 h20 =>
            wp_v2Call hsub h20 fun _ m21 h21 => wp_v2Call hsub h21 fun _ m22 hcfv =>
              wp_v2Eq64 (fun hc0 => by
                  have hc0' : cfv = 0#64 := hc0; rw [ite_eq_left hc0'] at hcfv; exact hcfv)
                fun hcn => ?_
          have hcn' : cfv ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at hcfv
          refine wp_v2Wr64_off hcfv fun m23 h23 => wp_v2Call1 hsub h23 fun ihs m24 hihs =>
            wp_v2Eq64 (fun hi0 => by
                have hi0' : ihs = 0#64 := hi0; rw [ite_eq_left hi0'] at hihs; exact hihs)
              fun hin => ?_
          have hin' : ihs ≠ 0#64 := hin; rw [ite_eq_right hin'] at hihs
          refine wp_v2Rd64_off hihs fun cs0 ⟨km, hkm⟩ => ?_
          let afterMinors : Mem 64 → Prop :=
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ihs, ()) fun _ => v2IndDeclRecPass5c Γc st rt Q
          refine wp_loop_group (ts := [i64])
            (fun km' xs ml => v2IndDeclRecMinorsLoop Γc st rt ihs afterMinors Q km' xs.1 ml)
            ?_ (fun _ hJ => hJ km (cs0, ()) m24 hkm)
          intro _ km' ⟨cs, ⟨⟩⟩ ml ihm hML
          refine wp_v2Call1 hsub (v2IndDeclRecMinorsLoop_step hML) fun sc m1' hsc =>
            wp_v2Eq32 (fun hsc0 => ?_) fun hscn => ?_
          · have hsc0' : sc = 0#32 := hsc0
            rcases hsc with ⟨hbad, _⟩ | ⟨km'', hlt'', _, hMBody⟩
            · exact (hbad hsc0').elim
            refine wp_v2Call1 hsub hMBody fun cnstr m2' h2' =>
              wp_v2Call1 hsub h2' fun mfv m3' hmfv => wp_v2Eq64 (fun hf0 => by
                  have hf0' : mfv = 0#64 := hf0; rw [ite_eq_left hf0'] at hmfv
                  exact wp_v2Call hsub hmfv fun _ _ hte => wp_v2Rd32_off hte fun _ hQ => hQ)
                fun hfn => ?_
            have hfn' : mfv ≠ 0#64 := hfn; rw [ite_eq_right hfn'] at hmfv
            exact wp_v2Add <| wp_v2Rd64_off hmfv fun nm1 h3' => wp_v2Mul <| wp_v2Add <|
              wp_v2Wr64 h3' fun m4' h4' => wp_v2Rd64_off h4' fun nm2 h5' =>
                wp_v2Add <| wp_v2Wr64_off h5' fun m5' h6' =>
                  wp_v2Call1 hsub h6' fun tl m6' htl => ihm km'' (tl, ()) m6' hlt'' htl
          · have hscn' : sc ≠ 0#32 := hscn
            rcases hsc with ⟨_, hAM⟩ | ⟨_, _, h0, _⟩
            · dsimp only [afterMinors] at hAM
              refine wp_v2Call hsub hAM fun _ m2' h5c => ?_
              dsimp only [v2IndDeclRecPass5c] at h5c
              refine wp_v2Rd64_off h5c fun mC0 h1' => wp_v2Call0 hsub h1' fun m3' h2' =>
                wp_v2Rd64_off h2' fun mC1 h3' => wp_v2Rd64_off h3' fun ni h4' =>
                  wp_v2Add <| wp_v2Call1 hsub h4' fun ca0 m4' h5' =>
                    wp_v2Rd64_off h5' fun maj1 h6' => wp_v2Call0 hsub h6' fun m5' hca0 => ?_
              refine wp_join_group (ts := [i64])
                (fun r m6' => v2IndDeclRecOnCapp Γc st rt ca0 Q r.1 m6') ?_ ?_
              · rintro _ ⟨capp, ⟨⟩⟩ m6' hcapp
                dsimp only [v2IndDeclRecOnCapp] at hcapp
                refine wp_v2Eq64 (fun hc0 => by
                    have hc0' : capp = 0#64 := hc0; rw [ite_eq_left hc0'] at hcapp
                    exact wp_join_group (ts := []) (fun _ m7' => Q (15#32, ()) m7')
                      (fun _ _ _ hQ => hQ) fun _ hJ => wp_v2Eq64 (fun ha0 => by
                          have ha0' : ca0 = 0#64 := ha0; rw [ite_eq_left ha0'] at hcapp
                          exact wp_v2Rd64_off hcapp fun maj2 h7' =>
                            wp_v2Call hsub h7' fun _ m7' hQ => hJ () m7' hQ) (fun han => by
                          have han' : ca0 ≠ 0#64 := han; rw [ite_eq_right han'] at hcapp
                          exact hJ () m6' hcapp)) fun hcn => ?_
                have hcn' : capp ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at hcapp
                refine wp_v2Rd64_off hcapp fun maj3 h7' => wp_v2Wr64_off h7' fun m7' h8' =>
                  wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub h8' fun rt1 m8' h9' =>
                    wp_v2Call hsub h9' fun _ m9' hrt1 =>
                      wp_join_group (ts := [i64])
                        (fun r m10' => v2IndDeclRecOnRt2 Γc st rt Q rt1 r.1 m10') ?_ ?_
                · rintro _ ⟨rt2, ⟨⟩⟩ m10' hrt2
                  dsimp only [v2IndDeclRecOnRt2] at hrt2
                  refine wp_v2DecOpt hsub hrt2 fun m11' h11' =>
                    wp_join_group (ts := [i64])
                      (fun r m12' => v2IndDeclRecOnRt3 Γc st rt Q rt2 r.1 m12') ?_ ?_
                  · rintro _ ⟨rt3, ⟨⟩⟩ m12' hrt3
                    dsimp only [v2IndDeclRecOnRt3] at hrt3
                    refine wp_v2DecOpt hsub hrt3 fun m13' h13' =>
                      wp_v2Rd64_off h13' fun mC2 h14' => wp_v2Wr64_off h14' fun m14' h15' =>
                        wp_join_group (ts := [i64])
                          (fun r m15' => v2IndDeclRecOnRt4 Γc st rt Q rt3 r.1 m15') ?_ ?_
                    · rintro _ ⟨rt4, ⟨⟩⟩ m15' hrt4
                      dsimp only [v2IndDeclRecOnRt4] at hrt4
                      refine wp_v2DecOpt hsub hrt4 fun m16' h16' =>
                        wp_join_group (ts := [i64])
                          (fun r m17' => v2IndDeclRecOnRt5 Γc st rt Q rt4 r.1 m17') ?_ ?_
                      · rintro _ ⟨rt5, ⟨⟩⟩ m17' hrt5
                        dsimp only [v2IndDeclRecOnRt5] at hrt5
                        refine wp_v2DecOpt hsub hrt5 fun m18' h18' =>
                          wp_join_group (ts := [i64])
                            (fun r m19' => v2IndDeclRecOnRecTy Γc st rt Q rt5 r.1 m19') ?_ ?_
                        · rintro _ ⟨rec_ty, ⟨⟩⟩ m19' hrt
                          dsimp only [v2IndDeclRecOnRecTy] at hrt
                          refine wp_v2DecOpt hsub hrt fun m20' h20' => wp_v2Eq64 (fun hr0 => by
                              have hr0' : rec_ty = 0#64 := hr0; rw [ite_eq_left hr0'] at h20'
                              exact h20') fun hrn => ?_
                          have hrn' : rec_ty ≠ 0#64 := hrn; rw [ite_eq_right hrn'] at h20'
                          dsimp only [v2IndDeclRecAfterRecTy] at h20'
                          let onLps := v2IndDeclRecOnLps Γc st rt rec_ty Q
                          refine wp_join_group (ts := [i64, i64])
                            (fun r mL => onLps r.1 r.2.1 mL) ?_ ?_
                          · rintro _ ⟨rec_lps, rec_lvls, ⟨⟩⟩ mL hL
                            refine wp_join_group (ts := [])
                              (fun _ mE => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_ty, ())
                                (fun _ => v2IndDecOpt Γc rt rec_lps
                                  (v2IndDecOpt Γc rt rec_lvls (Q (15#32, ())))) mE)
                              (by rintro _ ⟨⟩ mE hE
                                  exact wp_v2Call hsub hE fun _ _ h1 =>
                                    wp_v2DecOpt hsub h1 fun _ h2 =>
                                      wp_v2DecOpt hsub h2 fun _ hQ => hQ)
                              fun _ hOr => wp_v2Eq64 (fun hl0 => by
                                  have hl0' : rec_lps = 0#64 := hl0
                                  dsimp only [onLps, v2IndDeclRecOnLps] at hL
                                  rw [ite_eq_left (Or.inl hl0')] at hL
                                  exact hOr () mL hL) fun hln => wp_v2Eq64 (fun hv0 => by
                                  have hv0' : rec_lvls = 0#64 := hv0
                                  dsimp only [onLps, v2IndDeclRecOnLps] at hL
                                  rw [ite_eq_left (Or.inr hv0')] at hL
                                  exact hOr () mL hL) fun hvn => ?_
                            have hnb : ¬ (rec_lps = 0#64 ∨ rec_lvls = 0#64) :=
                              fun h => h.elim hln hvn
                            dsimp only [onLps, v2IndDeclRecOnLps] at hL
                            rw [ite_eq_right hnb] at hL
                            refine wp_v2Call1 hsub hL fun rules0 m1' h1 =>
                              wp_join_group (ts := [i64, i64])
                                (fun r mF => v2IndDeclRecFinish Γc st rt rec_ty rec_lps Q r.2.1 mF)
                                ?_ ?_
                            · rintro _ ⟨_, rules, ⟨⟩⟩ mF hF
                              dsimp only [v2IndDeclRecFinish] at hF
                              refine wp_v2Rd64_off hF fun inm1 h1 => wp_v2Call0 hsub h1 fun _ h2 =>
                                wp_v2Rd64_off h2 fun inm2 h3 => wp_v2Call1 hsub h3 fun nil0 _ h4 =>
                                  wp_v2Call1 hsub h4 fun all _ hall => wp_v2Eq64 (fun ha0 => by
                                      have ha0' : all = 0#64 := ha0; rw [ite_eq_left ha0'] at hall
                                      exact wp_v2Call hsub hall fun _ _ h5 =>
                                        wp_v2Call hsub h5 fun _ _ h6 =>
                                          wp_v2Call hsub h6 fun _ _ hQ => hQ) fun han => ?_
                              have han' : all ≠ 0#64 := han; rw [ite_eq_right han'] at hall
                              refine wp_v2Rd64_off hall fun rnm1 h5 =>
                                wp_v2Call0 hsub h5 fun _ h6 => wp_v2Rd64_off h6 fun rnm2 h7 =>
                                  wp_v2Call1 hsub h7 fun rcval _ hrv => wp_v2Eq64 (fun hr0 => by
                                      have hr0' : rcval = 0#64 := hr0; rw [ite_eq_left hr0'] at hrv
                                      exact wp_v2Call hsub hrv fun _ _ h8 =>
                                        wp_v2Call hsub h8 fun _ _ hQ => hQ) fun hrn => ?_
                              have hrn' : rcval ≠ 0#64 := hrn; rw [ite_eq_right hrn'] at hrv
                              refine wp_v2Rd64_off hrv fun np h8 =>
                                wp_v2Call1 hsub h8 fun bnp _ h9 =>
                                wp_v2Rd64_off h9 fun ni h10 => wp_v2Call1 hsub h10 fun bni _ h11 =>
                                  wp_v2Call1 hsub h11 fun b1 _ h12 =>
                                    wp_v2Call1 hsub h12 fun rv0 _ h13 =>
                                      wp_v2Rd64_off h13 fun nm h14 =>
                                        wp_v2Call1 hsub h14 fun bnm _ h15 =>
                                          wp_v2Rd32_off h15 fun isk h16 => wp_v2And32 <|
                                            wp_v2Call1 hsub h16 fun rval _ hrval =>
                                              wp_v2Eq64 (fun hv0 => by
                                                  have hv0' : rval = 0#64 := hv0
                                                  rw [ite_eq_left hv0'] at hrval; exact hrval)
                                                fun hvn => ?_
                              have hvn' : rval ≠ 0#64 := hvn; rw [ite_eq_right hvn'] at hrval
                              refine wp_v2Call1 hsub hrval fun rci _ hrci =>
                                wp_v2Eq64 (fun hc0 => by
                                  have hc0' : rci = 0#64 := hc0; rw [ite_eq_left hc0'] at hrci
                                  exact hrci) fun hcn => ?_
                              have hcn' : rci ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at hrci
                              exact wp_v2Rd64_off hrci fun rnm3 h17 =>
                                wp_v2Call1 hsub h17 fun rc2 _ h18 =>
                                  wp_v2Call hsub h18 fun _ _ hQ => hQ
                            · intro _ hFin
                              refine wp_v2Rd32_off h1 fun hle hhle => wp_v2Ne32 (fun hlen => ?_)
                                fun hle0 => by
                                  have hle0' : hle = 0#32 := hle0
                                  rw [ite_eq_right (Classical.not_not.mpr hle0')] at hhle
                                  exact wp_v2Call hsub hhle fun _ m2' hF =>
                                    hFin (cs, rules0, ()) m2' hF
                              have hlen' : hle ≠ 0#32 := hlen; rw [ite_eq_left hlen'] at hhle
                              refine wp_v2Rd64_off hhle fun cs0 ⟨kb, hkb⟩ => ?_
                              let onBuilt : BitVec 64 → Mem 64 → Prop := fun cidx m4 =>
                                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_lvls, ()) (fun _ m5 =>
                                  ∃ kc, v2IndDeclRecRulesConsLoop Γc st rt rec_ty rec_lps
                                    (v2IndDeclRecFinish Γc st rt rec_ty rec_lps Q) Q
                                    kc cidx rules0 m5) m4
                              refine wp_loop_group (ts := [i64, i64])
                                (fun kb' xs mb => v2IndDeclRecRulesBuildLoop Γc st rt rec_ty rec_lps
                                  rec_lvls onBuilt Q kb' xs.1 xs.2.1 mb)
                                ?_ (fun _ hJ => hJ kb (cs0, 0#64, ()) m1' hkb)
                              intro _ kb' ⟨cs, cidx, ⟨⟩⟩ mb ihb hBL
                              refine wp_v2Call1 hsub (v2IndDeclRecRulesBuildLoop_step hBL)
                                fun sc m2' hsc => wp_v2Eq32 (fun hsc0 => ?_) fun hscn => ?_
                              · have hsc0' : sc = 0#32 := hsc0
                                rcases hsc with ⟨hbad, _⟩ | ⟨kb'', hlt'', _, hB⟩
                                · exact (hbad hsc0').elim
                                refine wp_v2Call1 hsub hB fun cnstr _ h2 =>
                                  wp_v2Call1 hsub h2 fun rule _ hrule => wp_v2Eq64 (fun hr0 => by
                                      have hr0' : rule = 0#64 := hr0; rw [ite_eq_left hr0'] at hrule
                                      exact wp_v2Add <| wp_v2Call hsub hrule fun _ _ h3 =>
                                        wp_v2Call hsub h3 fun _ _ h4 =>
                                          wp_v2Call hsub h4 fun _ _ h5 =>
                                            wp_v2Call hsub h5 fun _ _ h6 =>
                                              wp_v2Rd32_off h6 fun _ hQ => hQ) fun hrn => ?_
                                have hrn' : rule ≠ 0#64 := hrn; rw [ite_eq_right hrn'] at hrule
                                exact wp_v2Wr64_arr hrule fun _ h3 => wp_v2Add <|
                                  wp_v2Call1 hsub h3 fun tl m5' htl =>
                                    ihb kb'' (tl, cidx + 1#64, ()) m5' hlt'' htl
                              · have hscn' : sc ≠ 0#32 := hscn
                                rcases hsc with ⟨_, hOB⟩ | ⟨_, _, h0, _⟩
                                · dsimp only [onBuilt] at hOB
                                  refine wp_v2Call hsub hOB fun _ m5' ⟨kc, hkc⟩ =>
                                    wp_loop_group (ts := [i64, i64])
                                      (fun kc' xs mc => v2IndDeclRecRulesConsLoop Γc st rt rec_ty
                                        rec_lps (v2IndDeclRecFinish Γc st rt rec_ty rec_lps Q) Q
                                        kc' xs.2.1 xs.1 mc)
                                      ?_ (fun _ hJ => hJ kc (rules0, cidx, ()) m5' hkc)
                                  intro _ kc' ⟨rules, rj, ⟨⟩⟩ mc ihc hCL
                                  have hCStep := v2IndDeclRecRulesConsLoop_step hCL
                                  refine wp_v2Ugt64 (fun hgt => ?_) fun hle => ?_
                                  · rcases hCStep with ⟨kc'', hlt'', _, hC⟩ | ⟨hbad, _⟩
                                    · exact wp_v2Sub <| wp_v2Rd64_arr hC fun rj_v h2 =>
                                        wp_v2Call1 hsub h2 fun node _ h3 =>
                                          wp_v2Wr64_arr h3 fun m2' hnode => wp_v2Eq64 (fun hn0 => by
                                              have hn0' : node = 0#64 := hn0
                                              rw [ite_eq_left hn0'] at hnode
                                              exact wp_v2Add <| wp_v2Call hsub hnode fun _ _ h4 =>
                                                wp_v2Call hsub h4 fun _ _ h5 =>
                                                  wp_v2Call hsub h5 fun _ _ hQ => hQ) fun hnn => by
                                            have hnn' : node ≠ 0#64 := hnn
                                            rw [ite_eq_right hnn'] at hnode
                                            exact ihc kc'' (node, rj - 1#64, ()) m2' hlt'' hnode
                                    · exact (hbad hgt).elim
                                  · rcases hCStep with ⟨_, _, hbad, _⟩ | ⟨_, hDone⟩
                                    · have hle' : (0#64 : BitVec 64).ult rj = false := hle
                                      rw [hbad] at hle'; cases hle'
                                    · exact hFin (cs, rules, ()) mc hDone
                                · exact (hscn' h0).elim
                          · intro _ hOnLps
                            refine wp_join_group (ts := [])
                              (fun _ mN => v2IndDeclRecNonParam Γc st onLps mN)
                              (by rintro _ ⟨⟩ mN hN
                                  dsimp only [v2IndDeclRecNonParam] at hN
                                  exact wp_v2Rd64_off hN fun lps1 h1 =>
                                    wp_v2Call0 hsub h1 fun _ h2 => wp_v2Rd64_off h2 fun lps2 h3 =>
                                      wp_v2Rd64_off h3 fun lvls1 h4 =>
                                        wp_v2Call0 hsub h4 fun _ h5 =>
                                          wp_v2Rd64_off h5 fun lvls2 h6 =>
                                            hOnLps (lps2, lvls2, ()) _ h6) fun _ hNP =>
                              wp_v2Rd64_off h20' fun el1 h1 => wp_v2Call1 hsub h1 fun sc m1 hsc =>
                                wp_v2Eq32 (fun hsc0 => ?_) (fun hscn => by
                                    have hscn' : sc ≠ 0#32 := hscn; rw [ite_eq_left hscn'] at hsc
                                    exact hNP () m1 hsc)
                            have hsc0' : sc = 0#32 := hsc0
                            rw [ite_eq_right (Classical.not_not.mpr hsc0')] at hsc
                            refine wp_v2Rd64_off hsc fun el2 h2 =>
                              wp_v2Call1 hsub h2 fun tag m2 htag => wp_v2Eq32 (fun ht4 => ?_)
                                (fun htn => by
                                    have htn' : tag ≠ 4#32 := htn; rw [ite_eq_left htn'] at htag
                                    exact hNP () m2 htag)
                            have ht4' : tag = 4#32 := ht4
                            rw [ite_eq_right (Classical.not_not.mpr ht4')] at htag
                            exact wp_v2Rd64_off htag fun el3 h3 =>
                              wp_v2Call1 hsub h3 fun pid _ h4 =>
                              wp_v2Call0 hsub h4 fun _ h5 => wp_v2Rd64_off h5 fun lps1 h6 =>
                                wp_v2Call0 hsub h6 fun _ h7 => wp_v2Rd64_off h7 fun lps2 h8 =>
                                  wp_v2Call1 hsub h8 fun rlps _ h9 =>
                                    wp_v2Rd64_off h9 fun el4 h10 =>
                                    wp_v2Call0 hsub h10 fun _ h11 =>
                                      wp_v2Rd64_off h11 fun lvls1 h12 =>
                                        wp_v2Call0 hsub h12 fun _ h13 =>
                                          wp_v2Rd64_off h13 fun el5 h14 =>
                                            wp_v2Rd64_off h14 fun lvls2 h15 =>
                                              wp_v2Call1 hsub h15 fun rlvls m9 h =>
                                                hOnLps (rlps, rlvls, ()) m9 h
                        · intro _ hRT
                          exact wp_v2Ne64 (fun h5n => by
                              have h5n' : rt5 ≠ 0#64 := h5n; rw [ite_eq_left h5n'] at h18'
                              exact wp_v2Call1 hsub h18' fun r m h => hRT (r, ()) m h)
                            (fun h50 => by
                              have h50' : rt5 = 0#64 := h50
                              rw [ite_eq_right (Classical.not_not.mpr h50')] at h18'
                              exact hRT (0#64, ()) m18' h18')
                      · intro _ hR5
                        exact wp_v2Ne64 (fun h4n => by
                            have h4n' : rt4 ≠ 0#64 := h4n; rw [ite_eq_left h4n'] at h16'
                            exact wp_v2Add <| wp_v2Rd64_off h16' fun np h => wp_v2Add <|
                              wp_v2Call1 hsub h fun r m h' => hR5 (r, ()) m h') (fun h40 => by
                            have h40' : rt4 = 0#64 := h40
                            rw [ite_eq_right (Classical.not_not.mpr h40')] at h16'
                            exact hR5 (0#64, ()) m16' h16')
                    · intro _ hR4
                      exact wp_v2Ne64 (fun h3n => by
                          have h3n' : rt3 ≠ 0#64 := h3n; rw [ite_eq_left h3n'] at h15'
                          exact wp_v2Add <| wp_v2Add <|
                            wp_v2Call1 hsub h15' fun r m h' => hR4 (r, ()) m h') (fun h30 => by
                          have h30' : rt3 = 0#64 := h30
                          rw [ite_eq_right (Classical.not_not.mpr h30')] at h15'
                          exact hR4 (0#64, ()) m14' h15')
                  · intro _ hR3
                    exact wp_v2Ne64 (fun h2n => by
                        have h2n' : rt2 ≠ 0#64 := h2n; rw [ite_eq_left h2n'] at h11'
                        exact wp_v2Add <| wp_v2Rd64_off h11' fun nm h => wp_v2Add <|
                          wp_v2Call1 hsub h fun r m h' => hR3 (r, ()) m h') (fun h20 => by
                        have h20' : rt2 = 0#64 := h20
                        rw [ite_eq_right (Classical.not_not.mpr h20')] at h11'
                        exact hR3 (0#64, ()) m11' h11')
                · intro _ hR2
                  exact wp_v2Ne64 (fun h1n => by
                      have h1n' : rt1 ≠ 0#64 := h1n; rw [ite_eq_left h1n'] at hrt1
                      exact wp_v2Add <| wp_v2Rd64_off hrt1 fun ni2 h => wp_v2Add <|
                        wp_v2Call1 hsub h fun r m h' => hR2 (r, ()) m h') (fun h10 => by
                      have h10' : rt1 = 0#64 := h10
                      rw [ite_eq_right (Classical.not_not.mpr h10')] at hrt1
                      exact hR2 (0#64, ()) m9' hrt1)
              · intro _ hCapp
                exact wp_v2Ne64 (fun ha0n => by
                    have ha0n' : ca0 ≠ 0#64 := ha0n; rw [ite_eq_left ha0n'] at hca0
                    exact wp_v2Rd64_off hca0 fun maj2 h =>
                      wp_v2Call1 hsub h fun capp m h' => hCapp (capp, ()) m h') (fun ha00 => by
                    have ha00' : ca0 = 0#64 := ha00
                    rw [ite_eq_right (Classical.not_not.mpr ha00')] at hca0
                    exact hCapp (0#64, ()) m5' hca0)
            · exact (hscn' h0).elim
        · intro _ hCty2
          exact wp_v2Ne64 (fun h1n => by
              have h1n' : cty1 ≠ 0#64 := h1n; rw [ite_eq_left h1n'] at h16'
              exact wp_v2Add <| wp_v2Rd64_off h16' fun ni h => wp_v2Add <|
                wp_v2Call1 hsub h fun c2 m h' => hCty2 (c2, ()) m h') (fun h10 => by
              have h10' : cty1 = 0#64 := h10
              rw [ite_eq_right (Classical.not_not.mpr h10')] at h16'
              exact hCty2 (0#64, ()) m16 h16')
      · intro _ hCty1
        exact wp_v2Ne64 (fun h0n => by
            have h0n' : cty0 ≠ 0#64 := h0n; rw [ite_eq_left h0n'] at hcty0
            exact wp_v2Add <| wp_v2Add <|
              wp_v2Call1 hsub hcty0 fun c1 m h' => hCty1 (c1, ()) m h') (fun h00 => by
            have h00' : cty0 = 0#64 := h00
            rw [ite_eq_right (Classical.not_not.mpr h00')] at hcty0
            exact hCty1 (0#64, ()) m14 hcty0)
    · intro _ hMty
      exact wp_v2Ne64 (fun h0n => by
          have h0n' : mty0 ≠ 0#64 := h0n; rw [ite_eq_left h0n'] at hmty0
          exact wp_v2Rd64_off hmty0 fun ni h => wp_v2Add <|
            wp_v2Call1 hsub h fun mty m h' => hMty (mty, ()) m h') (fun h00 => by
          have h00' : mty0 = 0#64 := h00
          rw [ite_eq_right (Classical.not_not.mpr h00')] at hmty0
          exact hMty (0#64, ()) m5 hmty0)
  · intro _ hIdxDone
    refine wp_loop_group (ts := [i64, i64, i64])
      (fun ki' xs ml => v2IndDeclRecIdxLoop Γc st rt onAfterIdx ki' xs.1 xs.2.1 xs.2.2.1 ml)
      ?_ (fun _ hJ => hJ ki (cur0, 0#64, 0#64, ()) m1 hki)
    intro _ ki' ⟨cur, i, idx_k, ⟨⟩⟩ ml ihi hIL
    refine wp_v2Call1 hsub (v2IndDeclRecIdxLoop_step hIL) fun tag m1' htag =>
      wp_v2Eq32 (fun ht7 => ?_) fun htn => by
        have htn' : tag ≠ 7#32 := htn
        rcases htag with ⟨_, hA⟩ | ⟨_, _, h7, _⟩
        · exact hIdxDone (cur, i, idx_k, 0#32, ()) m1' hA
        · exact (htn' h7).elim
    have ht7' : tag = 7#32 := ht7
    rcases htag with ⟨hbad, _⟩ | ⟨ki'', hlt'', _, hIBody⟩
    · exact (hbad ht7').elim
    let afterArg := v2IndDeclRecIdxAfterArg Γc st rt cur i onAfterIdx ki''
    refine wp_join_group (ts := [i64, i32, i64]) (fun r m2' => afterArg r.1 r.2.2.1 m2') ?_ ?_
    · rintro _ ⟨idx_k', _, arg_fv, ⟨⟩⟩ m2' hAA
      dsimp only [afterArg, v2IndDeclRecIdxAfterArg] at hAA
      refine wp_v2Call1 hsub hAA fun bd m3' h3' => wp_v2Call1 hsub h3' fun inst m4' h4' =>
        wp_v2Call hsub h4' fun _ m5' hinst => wp_v2Eq64 (fun hi0 => by
            have hi0' : inst = 0#64 := hi0; rw [ite_eq_left hi0'] at hinst
            exact hIdxDone (0#64, i, idx_k', 15#32, ()) m5' hinst) fun hin => ?_
      have hin' : inst ≠ 0#64 := hin; rw [ite_eq_right hin'] at hinst
      refine wp_v2Call1 hsub hinst fun cur2 m6' h6' => wp_v2Call hsub h6' fun _ m7' hcur2 =>
        wp_v2Eq64 (fun hc0 => by
            have hc0' : cur2 = 0#64 := hc0; rw [ite_eq_left hc0'] at hcur2
            exact wp_v2Rd32_off hcur2 fun te hte =>
              hc0'.symm ▸ hIdxDone (0#64, i, idx_k', te, ()) m7' hte) fun hcn => by
          have hcn' : cur2 ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at hcur2
          exact wp_v2Add <| ihi ki'' (cur2, i + 1#64, idx_k', ()) m7' hlt'' hcur2
    · intro _ hAA
      refine wp_v2Rd64_off hIBody fun np hnp => wp_v2Ult64 (fun hltp => by
          have hltp' : i.ult np = true := hltp; rw [ite_eq_left hltp'] at hnp
          exact wp_v2Rd64_arr hnp fun pi h => hAA (idx_k, 0#32, pi, ()) m1' h) fun hgep => ?_
      have hgep' : i.ult np = false := hgep; rw [ite_eq_right (by simp [hgep'])] at hnp
      refine wp_v2Rd64_off hnp fun ni hni => wp_v2Uge64 (fun hgei => by
          have hgei' : idx_k.ult ni = false := hgei; rw [ite_eq_left hgei'] at hni
          exact hIdxDone (cur, i, idx_k, 13#32, ()) m1' hni) fun hlti => ?_
      have hlti' : idx_k.ult ni = true := hlti; rw [ite_eq_right (by simp [hlti'])] at hni
      refine wp_v2Call1 hsub hni fun ifv m4' hifv => wp_v2Eq64 (fun hf0 => by
          have hf0' : ifv = 0#64 := hf0; rw [ite_eq_left hf0'] at hifv
          exact hIdxDone (cur, i, idx_k, 15#32, ()) m4' hifv) fun hfn => ?_
      have hfn' : ifv ≠ 0#64 := hfn; rw [ite_eq_right hfn'] at hifv
      exact wp_v2Wr64_arr hifv fun _ h5' => wp_v2Add <| wp_v2Wr64_off h5' fun m5' h6' =>
        hAA (idx_k + 1#64, 0#32, ifv, ()) m5' h6'

section
/-- Function `31/32`: `lk_v2_ind_check_rec` WP (zero-grind direct stepper). -/
public theorem lk_v2_ind_check_rec_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndCheckRecSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_check_rec.body xs m Q X := by
  dsimp [lk_v2_ind_check_rec]; rintro ⟨st, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_check_rec_body; dsimp only [v2IndCheckRecSpec] at h
  refine wp_v2Rd64 h fun rt h0 => wp_v2Rd64_off h0 fun pool h1 => wp_v2Rd64_off h1 fun env h2 =>
    wp_v2Rd64_off h2 fun rnm h3 => wp_v2Call1 hsub h3 fun rci m1 hrci =>
      wp_v2Eq64 (fun hr0 => by
          have hr0' : rci = 0#64 := hr0; rw [ite_eq_left hr0'] at hrci; exact hrci) fun hrn => ?_
  have hrn' : rci ≠ 0#64 := hrn; rw [ite_eq_right hrn'] at hrci
  refine wp_v2Call1 hsub hrci fun rlps m2 h4 => wp_v2Call1 hsub h4 fun rty m3 h5 =>
    wp_v2Call1 hsub h5 fun chk m4 hchk => wp_v2Eq64 (fun hc0 => by
        have hc0' : chk = 0#64 := hc0; rw [ite_eq_left hc0'] at hchk
        exact wp_v2Rd32_off hchk fun _ hQ => hQ) fun hcn => ?_
  have hcn' : chk ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at hchk
  refine wp_v2Call hsub hchk fun _ m5 h6 => wp_v2Rd32_off h6 fun hle hhle =>
    wp_v2Eq32 (fun hl0 => by
        have hl0' : hle = 0#32 := hl0; rw [ite_eq_left hl0'] at hhle; exact hhle) fun hln => ?_
  have hln' : hle ≠ 0#32 := hln; rw [ite_eq_right hln'] at hhle
  refine wp_v2Call1 hsub hhle fun rlvls m7 hrl => wp_v2Eq64 (fun hv0 => by
      have hv0' : rlvls = 0#64 := hv0; rw [ite_eq_left hv0'] at hrl; exact hrl) fun hvn => ?_
  have hvn' : rlvls ≠ 0#64 := hvn; rw [ite_eq_right hvn'] at hrl
  refine wp_v2Rd64_off hrl fun rnm1 h7 => wp_v2Call0 hsub h7 fun m8 h8 =>
    wp_v2Rd64_off h8 fun rnm2 h9 => wp_v2Call1 hsub h9 fun rp0 m9 hrp0 => ?_
  let onPre : BitVec 64 → Mem 64 → Prop := fun pre m12 =>
    if pre = 0#64 then Q (15#32, ()) m12
    else v2Rd64 (st + 80#64) (fun cs0 m13 => ∃ k, v2IndCheckRecLoop Γc st rt pre Q k cs0 0#32 m13)
      m12
  let onRp2 : BitVec 64 → Mem 64 → Prop := fun rp2 m11 =>
    if rp2 ≠ 0#64 then v2Rd64 (st + 248#64) (fun nm =>
      v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64 (rt, rp2, nm, st + 528#64, ())
        onPre) m11 else onPre 0#64 m11
  let onRp1 : BitVec 64 → Mem 64 → Prop := fun rp1 m10 =>
    if rp1 ≠ 0#64 then v2Rd64 (st + 240#64) (fun mC0 => v2Call0 Γc "lk_inc" [i64] (mC0, ())
      fun m10a => v2Rd64 (st + 240#64) (fun mC1 =>
        v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, rp1, mC1, ()) onRp2) m10a) m10
    else onRp2 0#64 m10
  refine wp_join_group (ts := [i64]) (fun r m10 => onRp1 r.1 m10) ?_ ?_
  · rintro _ ⟨rp1, ⟨⟩⟩ m10 hrp1
    refine wp_join_group (ts := [i64]) (fun r m11 => onRp2 r.1 m11) ?_ ?_
    · rintro _ ⟨rp2, ⟨⟩⟩ m11 hrp2
      refine wp_join_group (ts := [i64]) (fun r m12 => onPre r.1 m12) ?_ ?_
      · rintro _ ⟨rec_pre, ⟨⟩⟩ m12 hpre
        dsimp only [onPre] at hpre
        refine wp_v2Eq64 (fun hp0 => by
            have hp0' : rec_pre = 0#64 := hp0; rw [ite_eq_left hp0'] at hpre; exact hpre)
          fun hpn => ?_
        have hpn' : rec_pre ≠ 0#64 := hpn; rw [ite_eq_right hpn'] at hpre
        refine wp_v2Rd64_off hpre fun cs0 ⟨k0, hk0⟩ =>
          wp_loop_group (ts := [i32, i64])
            (fun k' xs ml => v2IndCheckRecLoop Γc st rt rec_pre Q k' xs.2.1 xs.1 ml)
            ?_ (fun _ hJ => hJ k0 (0#32, cs0, ()) m12 hk0)
        intro _ k' ⟨rc, cs, ⟨⟩⟩ ml ihc hCL
        refine wp_join_group (ts := []) (fun _ mE =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rec_pre, ()) (fun _ => Q (rc, ())) mE)
          (by rintro _ ⟨⟩ mE hE; exact wp_v2Call hsub hE fun _ _ hQ => hQ) fun _ hExit => ?_
        refine wp_v2Call1 hsub (v2IndCheckRecLoop_step hCL) fun sc m1' hsc =>
          wp_v2Eq32 (fun hsc0 => ?_) fun hscn => by
            have hscn' : sc ≠ 0#32 := hscn
            rcases hsc with ⟨_, hE⟩ | ⟨_, _, h0, _, _⟩
            · exact hExit () m1' hE
            · exact (hscn' h0).elim
        refine wp_v2Eq32 (fun hrc0 => ?_) fun hrcn => by
          have hrcn' : rc ≠ 0#32 := hrcn
          rcases hsc with ⟨_, hE⟩ | ⟨_, _, _, h0, _⟩
          · exact hExit () m1' hE
          · exact (hrcn' h0).elim
        rcases hsc with ⟨hbad, _⟩ | ⟨k'', hlt'', _, _, hBody⟩
        · exact (hbad ⟨hsc0, hrc0⟩).elim
        refine wp_v2Call1 hsub hBody fun cnstr m2' h1 => wp_v2Call1 hsub h1 fun cnm m3' h2 =>
          wp_v2Rd64_off h2 fun saved_h h3 => wp_v2Rd64_off h3 fun saved_n h4 =>
            wp_v2Call0 hsub h4 fun m4' h5 => wp_v2Call1 hsub h5 fun cur0 m5' h6 =>
              wp_v2Call0 hsub h6 fun m6' ⟨kt, hkt⟩ => ?_
        let onNext : BitVec 32 → Mem 64 → Prop := fun rc' m7' =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ())
            (fun tl m8' => v2IndCheckRecLoop Γc st rt rec_pre Q k'' tl rc' m8') m7'
        let onAfterTele := v2IndCheckRecAfterTele Γc st rt rec_pre cnm saved_h saved_n onNext
        refine wp_join_group (ts := [i32, i64, i64, i64])
          (fun r m7' => onAfterTele r.2.1 r.2.2.1 r.1 m7') ?_ ?_
        · rintro _ ⟨rc0, cur, n_bu, _, ⟨⟩⟩ m7' hAT
          dsimp only [onAfterTele, v2IndCheckRecAfterTele] at hAT
          let afterCln : BitVec 32 → Mem 64 → Prop := fun rc2 mC =>
            v2IndDecOpt Γc rt cur (fun mC1 =>
              v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 2608#64, n_bu, ())
                (fun _ mC2 => v2Rd64 (st + 168#64) (fun oldH =>
                  v2Wr64 (st + 168#64) saved_h (v2Wr64 (st + 176#64) saved_n (fun mC3 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onNext rc2) mC3)))
                  mC2) mC1) mC
          let afterVid : BitVec 32 → Mem 64 → Prop := fun rc1 mV =>
            if rc1 = 0#32 then
              v2Call0 Γc "lk_inc" [i64] (cnm, ()) (fun mV1 =>
                v2Rd64 (st + 96#64) (fun lvls1 => v2Call0 Γc "lk_inc" [i64] (lvls1, ()) fun mV2 =>
                  v2Rd64 (st + 96#64) (fun lvls2 =>
                    v2Call1 Γc "lk_expr_mk_const" [i64, i64, i64] i64 (rt, cnm, lvls2, ())
                      (fun in0 mV3 =>
                        let onIn1 : BitVec 64 → Mem 64 → Prop := fun in1 mV4 =>
                          let onIntro : BitVec 64 → Mem 64 → Prop := fun intro mV5 =>
                            v2Call0 Γc "lk_inc" [i64] (rec_pre, ()) (fun mV6 =>
                              v2Rd64 (st + 216#64) (fun ni =>
                                v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                                  (rt, rec_pre, ni, st + 2352#64, ()) (fun l0 mV7 =>
                                    let onLhs : BitVec 64 → Mem 64 → Prop := fun lhs mV8 =>
                                      if lhs = 0#64 then
                                        v2IndDecHalves Γc rt l0 intro (afterCln 15#32) mV8
                                      else v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64
                                        (st, lhs, ()) (fun exp_ty mV9 =>
                                          let onRed : BitVec 64 → Mem 64 → Prop := fun red mV10 =>
                                            let onAct : BitVec 64 → Mem 64 → Prop :=
                                              fun act_ty mV11 =>
                                                let fin : BitVec 32 → Mem 64 → Prop := fun rcI mI =>
                                                  v2IndDecOpt Γc rt act_ty (v2IndDecOpt Γc rt red
                                                    (v2IndDecOpt Γc rt exp_ty (fun mI3 =>
                                                      v2Call Γc "lk_dec" [i64, i64] [i32]
                                                        (rt, lhs, ()) (fun _ => afterCln rcI) mI3)))
                                                    mI
                                                if exp_ty = 0#64 ∨ red = 0#64 ∨ act_ty = 0#64 then
                                                  v2Rd32 (st + 164#64) fin mV11
                                                else v2Call1 Γc "lk_v2_ind_tc_is_def_eq"
                                                  [i64, i64, i64] i32 (st, act_ty, exp_ty, ())
                                                  (fun eq mV12 => v2Rd32 (st + 164#64)
                                                    (fun te mV13 =>
                                                    if te ≠ 0#32 then fin te mV13
                                                    else if eq = 0#32 then fin 13#32 mV13
                                                    else fin 0#32 mV13) mV12) mV11
                                            if red ≠ 0#64 then
                                              v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64
                                                (st, red, ()) onAct mV10 else onAct 0#64 mV10
                                          if exp_ty ≠ 0#64 then
                                            v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64
                                              (st, lhs, ()) onRed mV9 else onRed 0#64 mV9) mV8
                                    if l0 ≠ 0#64 ∧ intro ≠ 0#64 then
                                      v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64
                                        (rt, l0, intro, ()) onLhs mV7 else onLhs 0#64 mV7)) mV6) mV5
                          if in1 ≠ 0#64 then v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64]
                            i64 (rt, in1, n_bu, st + 2608#64, ()) onIntro mV4 else onIntro 0#64 mV4
                        if in0 ≠ 0#64 then v2Rd64 (st + 48#64) (fun np =>
                          v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                            (rt, in0, np, st + 272#64, ()) onIn1) mV3
                          else onIn1 0#64 mV3)) mV2) mV1)
                mV
            else afterCln rc1 mV
          refine wp_join_group (ts := [i32]) (fun r mV => afterVid r.1 mV) ?_ ?_
          · rintro _ ⟨rc1, ⟨⟩⟩ mV hV
            refine wp_join_group (ts := [i32]) (fun r mC => afterCln r.1 mC) ?_ ?_
            · rintro _ ⟨rc2, ⟨⟩⟩ mC hC
              exact wp_v2DecOpt hsub hC fun _ h1 => wp_v2Add <| wp_v2Call hsub h1 fun _ _ h2 =>
                wp_v2Rd64_off h2 fun oldH h3 => wp_v2Wr64_off h3 fun _ h4 =>
                  wp_v2Wr64_off h4 fun _ h5 => wp_v2Call hsub h5 fun _ _ h6 =>
                    wp_v2Call1 hsub h6 fun tl m8' htl => ihc k'' (rc2, tl, ()) m8' hlt'' htl
            · intro _ hACln
              dsimp only [afterVid] at hV
              refine wp_v2Eq32 (fun hr0 => ?_) fun hrn => by
                have hrn' : rc1 ≠ 0#32 := hrn; rw [ite_eq_right hrn'] at hV
                exact hACln (rc1, ()) mV hV
              have hr0' : rc1 = 0#32 := hr0; rw [ite_eq_left hr0'] at hV
              refine wp_v2Call0 hsub hV fun _ h1 => wp_v2Rd64_off h1 fun lvls1 h2 =>
                wp_v2Call0 hsub h2 fun _ h3 => wp_v2Rd64_off h3 fun lvls2 h4 =>
                  wp_v2Call1 hsub h4 fun in0 mV3 hin0 => ?_
              let onIntro : BitVec 64 → Mem 64 → Prop := fun intro mV5 =>
                v2Call0 Γc "lk_inc" [i64] (rec_pre, ()) (fun mV6 =>
                  v2Rd64 (st + 216#64) (fun ni =>
                    v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                      (rt, rec_pre, ni, st + 2352#64, ()) (fun l0 mV7 =>
                        let onLhs : BitVec 64 → Mem 64 → Prop := fun lhs mV8 =>
                          if lhs = 0#64 then v2IndDecHalves Γc rt l0 intro (afterCln 15#32) mV8
                          else v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, lhs, ())
                            (fun exp_ty mV9 =>
                              let onRed : BitVec 64 → Mem 64 → Prop := fun red mV10 =>
                                let onAct : BitVec 64 → Mem 64 → Prop := fun act_ty mV11 =>
                                  let fin : BitVec 32 → Mem 64 → Prop := fun rcI mI =>
                                    v2IndDecOpt Γc rt act_ty (v2IndDecOpt Γc rt red
                                      (v2IndDecOpt Γc rt exp_ty (fun mI3 =>
                                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lhs, ())
                                          (fun _ => afterCln rcI) mI3))) mI
                                  if exp_ty = 0#64 ∨ red = 0#64 ∨ act_ty = 0#64 then
                                    v2Rd32 (st + 164#64) fin mV11
                                  else v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32
                                    (st, act_ty, exp_ty, ()) (fun eq mV12 =>
                                      v2Rd32 (st + 164#64) (fun te mV13 =>
                                        if te ≠ 0#32 then fin te mV13
                                        else if eq = 0#32 then fin 13#32 mV13
                                        else fin 0#32 mV13) mV12) mV11
                                if red ≠ 0#64 then v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64
                                  (st, red, ()) onAct mV10 else onAct 0#64 mV10
                              if exp_ty ≠ 0#64 then v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64
                                (st, lhs, ()) onRed mV9 else onRed 0#64 mV9) mV8
                        if l0 ≠ 0#64 ∧ intro ≠ 0#64 then
                          v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, l0, intro, ())
                            onLhs mV7 else onLhs 0#64 mV7)) mV6) mV5
              let onIn1 : BitVec 64 → Mem 64 → Prop := fun in1 mV4 =>
                if in1 ≠ 0#64 then v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                  (rt, in1, n_bu, st + 2608#64, ()) onIntro mV4 else onIntro 0#64 mV4
              refine wp_join_group (ts := [i64]) (fun r mV4 => onIn1 r.1 mV4) ?_ ?_
              · rintro _ ⟨in1, ⟨⟩⟩ mV4 hin1
                refine wp_join_group (ts := [i64]) (fun r mV5 => onIntro r.1 mV5) ?_ ?_
                · rintro _ ⟨intro, ⟨⟩⟩ mV5 hintro
                  dsimp only [onIntro] at hintro
                  refine wp_v2Call0 hsub hintro fun _ h5 => wp_v2Rd64_off h5 fun ni h6 =>
                    wp_v2Add <| wp_v2Call1 hsub h6 fun l0 mV7 hl0 => ?_
                  let onLhs : BitVec 64 → Mem 64 → Prop := fun lhs mV8 =>
                    if lhs = 0#64 then v2IndDecHalves Γc rt l0 intro (afterCln 15#32) mV8
                    else v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, lhs, ())
                      (fun exp_ty mV9 =>
                        let onRed : BitVec 64 → Mem 64 → Prop := fun red mV10 =>
                          let onAct : BitVec 64 → Mem 64 → Prop := fun act_ty mV11 =>
                            let fin : BitVec 32 → Mem 64 → Prop := fun rcI mI =>
                              v2IndDecOpt Γc rt act_ty (v2IndDecOpt Γc rt red
                                (v2IndDecOpt Γc rt exp_ty (fun mI3 =>
                                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lhs, ())
                                    (fun _ => afterCln rcI) mI3))) mI
                            if exp_ty = 0#64 ∨ red = 0#64 ∨ act_ty = 0#64 then
                              v2Rd32 (st + 164#64) fin mV11
                            else v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32
                              (st, act_ty, exp_ty, ()) (fun eq mV12 =>
                                v2Rd32 (st + 164#64) (fun te mV13 =>
                                  if te ≠ 0#32 then fin te mV13
                                  else if eq = 0#32 then fin 13#32 mV13 else fin 0#32 mV13) mV12)
                              mV11
                          if red ≠ 0#64 then v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64
                            (st, red, ()) onAct mV10 else onAct 0#64 mV10
                        if exp_ty ≠ 0#64 then v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64
                          (st, lhs, ()) onRed mV9 else onRed 0#64 mV9) mV8
                  refine wp_join_group (ts := [i64]) (fun r mV8 => onLhs r.1 mV8) ?_ ?_
                  · rintro _ ⟨lhs, ⟨⟩⟩ mV8 hlhs
                    dsimp only [onLhs] at hlhs
                    refine wp_join_group (ts := [i32]) (fun r m' => afterCln r.1 m')
                      (by rintro _ ⟨rc2, ⟨⟩⟩ m' h; exact hACln (rc2, ()) m' h) fun _ hAC2 =>
                      wp_v2Eq64 (fun hl0 => by
                          have hl0' : lhs = 0#64 := hl0; rw [ite_eq_left hl0'] at hlhs
                          exact wp_v2DecHalves hsub hlhs fun m' h => hAC2 (15#32, ()) m' h)
                        fun hln => ?_
                    have hln' : lhs ≠ 0#64 := hln; rw [ite_eq_right hln'] at hlhs
                    refine wp_v2Call1 hsub hlhs fun exp_ty mV9 hexp => ?_
                    let onAct : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun red act_ty mV11 =>
                      let fin : BitVec 32 → Mem 64 → Prop := fun rcI mI =>
                        v2IndDecOpt Γc rt act_ty (v2IndDecOpt Γc rt red (v2IndDecOpt Γc rt exp_ty
                          (fun mI3 => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lhs, ())
                            (fun _ => afterCln rcI) mI3))) mI
                      if exp_ty = 0#64 ∨ red = 0#64 ∨ act_ty = 0#64 then
                        v2Rd32 (st + 164#64) fin mV11
                      else v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32
                        (st, act_ty, exp_ty, ()) (fun eq mV12 => v2Rd32 (st + 164#64)
                          (fun te mV13 =>
                          if te ≠ 0#32 then fin te mV13
                          else if eq = 0#32 then fin 13#32 mV13 else fin 0#32 mV13) mV12) mV11
                    let onRed : BitVec 64 → Mem 64 → Prop := fun red mV10 =>
                      if red ≠ 0#64 then v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64
                        (st, red, ()) (onAct red) mV10 else onAct red 0#64 mV10
                    refine wp_join_group (ts := [i64]) (fun r mV10 => onRed r.1 mV10) ?_ ?_
                    · rintro _ ⟨red, ⟨⟩⟩ mV10 hred
                      dsimp only [onRed] at hred
                      refine wp_join_group (ts := [i64]) (fun r mV11 => onAct red r.1 mV11) ?_ ?_
                      · rintro _ ⟨act_ty, ⟨⟩⟩ mV11 hact
                        dsimp only [onAct] at hact
                        let fin : BitVec 32 → Mem 64 → Prop := fun rcI mI =>
                          v2IndDecOpt Γc rt act_ty (v2IndDecOpt Γc rt red (v2IndDecOpt Γc rt exp_ty
                            (fun mI3 => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lhs, ())
                              (fun _ => afterCln rcI) mI3))) mI
                        refine wp_join_group (ts := [i32]) (fun r mI => fin r.1 mI) ?_ ?_
                        · rintro _ ⟨rcI, ⟨⟩⟩ mI hI
                          exact wp_v2DecOpt hsub hI fun _ h1 => wp_v2DecOpt hsub h1 fun _ h2 =>
                            wp_v2DecOpt hsub h2 fun _ h3 =>
                              wp_v2Call hsub h3 fun _ m' h => hAC2 (rcI, ()) m' h
                        · intro _ hFin
                          refine wp_join_group (ts := [])
                            (fun _ mE => v2Rd32 (st + 164#64) fin mE)
                            (by rintro _ ⟨⟩ mE hE
                                exact wp_v2Rd32_off hE fun te h => hFin (te, ()) mE h) fun _ hOr =>
                            wp_v2Eq64 (fun he0 => by
                                have he0' : exp_ty = 0#64 := he0
                                rw [ite_eq_left (Or.inl he0')] at hact; exact hOr () mV11 hact)
                              fun hen => wp_v2Eq64 (fun hr0 => by
                                  have hr0' : red = 0#64 := hr0
                                  rw [ite_eq_left (Or.inr (Or.inl hr0'))] at hact
                                  exact hOr () mV11 hact) fun hrn => wp_v2Eq64 (fun ha0 => by
                                  have ha0' : act_ty = 0#64 := ha0
                                  rw [ite_eq_left (Or.inr (Or.inr ha0'))] at hact
                                  exact hOr () mV11 hact) fun han => ?_
                          have hnb : ¬ (exp_ty = 0#64 ∨ red = 0#64 ∨ act_ty = 0#64) := by
                            rintro (h | h | h); exact hen h; exact hrn h; exact han h
                          rw [ite_eq_right hnb] at hact
                          refine wp_v2Call1 hsub hact fun eq mV12 h12 => ?_
                          rcases h12 with ⟨te, R, hm, hte⟩
                          refine wp_join_group (ts := [i32]) (fun r mI => fin r.1 mI)
                            (by rintro _ ⟨rcI, ⟨⟩⟩ mI h; exact hFin (rcI, ()) mI h) fun _ hFin2 =>
                            wp_v2Add <| wp_load_cell (by decide) hm <|
                              wp_v2Ne32 (fun hten => by
                                  have hten' : te ≠ 0#32 := hten; rw [ite_eq_left hten'] at hte
                                  exact wp_v2Add <| wp_load_cell (by decide) hm <|
                                    hFin2 (te, ()) mV12 hte) fun hte0 => ?_
                          have hte0' : te = 0#32 := hte0
                          rw [ite_eq_right (Classical.not_not.mpr hte0')] at hte
                          exact wp_join_group (ts := [i32]) (fun r mI => fin r.1 mI)
                            (by rintro _ ⟨rcI, ⟨⟩⟩ mI h; exact hFin2 (rcI, ()) mI h) fun _ hFin3 =>
                            wp_v2Eq32 (fun heq0 => by
                                have heq0' : eq = 0#32 := heq0; rw [ite_eq_left heq0'] at hte
                                exact hFin3 (13#32, ()) mV12 hte) (fun heqn => by
                                have heqn' : eq ≠ 0#32 := heqn; rw [ite_eq_right heqn'] at hte
                                exact hr0'.symm ▸ hFin3 (0#32, ()) mV12 hte)
                      · intro _ hAct
                        exact wp_v2Ne64 (fun hrn => by
                            have hrn' : red ≠ 0#64 := hrn; rw [ite_eq_left hrn'] at hred
                            exact wp_v2Call1 hsub hred fun a m h => hAct (a, ()) m h) (fun hr0 => by
                            have hr0' : red = 0#64 := hr0
                            rw [ite_eq_right (Classical.not_not.mpr hr0')] at hred
                            exact hAct (0#64, ()) mV10 hred)
                    · intro _ hRed
                      exact wp_v2Ne64 (fun hen => by
                          have hen' : exp_ty ≠ 0#64 := hen; rw [ite_eq_left hen'] at hexp
                          exact wp_v2Call1 hsub hexp fun r m h => hRed (r, ()) m h) (fun he0 => by
                          have he0' : exp_ty = 0#64 := he0
                          rw [ite_eq_right (Classical.not_not.mpr he0')] at hexp
                          exact hRed (0#64, ()) mV9 hexp)
                  · intro _ hLhs
                    exact wp_v2Ne64 (fun h0n => wp_v2Ne64 (fun hin => by
                          have hboth : l0 ≠ 0#64 ∧ intro ≠ 0#64 := ⟨h0n, hin⟩
                          rw [ite_eq_left hboth] at hl0
                          exact wp_v2Call1 hsub hl0 fun l m h => hLhs (l, ()) m h) (fun hi0 => by
                          have hnb : ¬ (l0 ≠ 0#64 ∧ intro ≠ 0#64) := fun h => h.2 hi0
                          rw [ite_eq_right hnb] at hl0; exact hLhs (0#64, ()) mV7 hl0))
                      (fun h00 => by
                        have hnb : ¬ (l0 ≠ 0#64 ∧ intro ≠ 0#64) := fun h => h.1 h00
                        rw [ite_eq_right hnb] at hl0; exact hLhs (0#64, ()) mV7 hl0)
                · intro _ hIntro
                  exact wp_v2Ne64 (fun h1n => by
                      have h1n' : in1 ≠ 0#64 := h1n; dsimp only [onIn1] at hin1
                      rw [ite_eq_left h1n'] at hin1
                      exact wp_v2Add <| wp_v2Call1 hsub hin1 fun i m h => hIntro (i, ()) m h)
                    (fun h10 => by
                      have h10' : in1 = 0#64 := h10; dsimp only [onIn1] at hin1
                      rw [ite_eq_right (Classical.not_not.mpr h10')] at hin1
                      exact hIntro (0#64, ()) mV4 hin1)
              · intro _ hIn1
                exact wp_v2Ne64 (fun h0n => by
                    have h0n' : in0 ≠ 0#64 := h0n; rw [ite_eq_left h0n'] at hin0
                    exact wp_v2Rd64_off hin0 fun np h => wp_v2Add <|
                      wp_v2Call1 hsub h fun i1 m h' => hIn1 (i1, ()) m h') (fun h00 => by
                    have h00' : in0 = 0#64 := h00
                    rw [ite_eq_right (Classical.not_not.mpr h00')] at hin0
                    exact hIn1 (0#64, ()) mV3 hin0)
          · intro _ hAVid
            refine wp_v2Eq32 (fun hr0 => ?_) fun hrn => by
              have hrn' : rc0 ≠ 0#32 := hrn; rw [ite_eq_right hrn'] at hAT
              exact hAVid (rc0, ()) m7' hAT
            have hr0' : rc0 = 0#32 := hr0; rw [ite_eq_left hr0'] at hAT
            refine wp_v2Add <| wp_v2Call1 hsub hAT fun vid m1'' hvid =>
              wp_join_group (ts := [i32]) (fun r m' => afterVid r.1 m')
                (by rintro _ ⟨v, ⟨⟩⟩ m' h; exact hAVid (v, ()) m' h) fun _ hAVid2 =>
              wp_v2Ne32 (fun hvn => by
                  have hvn' : vid ≠ 1#32 := hvn; rw [ite_eq_left hvn'] at hvid
                  exact wp_join_group (ts := [i32])
                    (fun r m' => r.1 = (if vid = 2#32 then 15#32 else 13#32) ∧ m' = m1'')
                    (by rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hAVid2 (_, ()) _ hvid)
                    fun _ hJ => wp_v2Eq32 (fun h2 => by
                          have h2' : vid = 2#32 := h2
                          exact hJ (15#32, ()) m1'' ⟨by simp [h2'], rfl⟩)
                      (fun h2n => by
                          have h2n' : vid ≠ 2#32 := h2n
                          exact hJ (13#32, ()) m1'' ⟨by simp [h2n'], rfl⟩))
                (fun hv1 => by
                  have hv1' : vid = 1#32 := hv1
                  rw [ite_eq_right (Classical.not_not.mpr hv1')] at hvid
                  exact hr0'.symm ▸ hAVid2 (0#32, ()) m1'' hvid)
        · intro _ hTeleDone
          refine wp_loop_group (ts := [i64, i64, i64])
            (fun kt' xs mt => v2IndCheckRecTeleLoop Γc st rt onAfterTele kt'
              xs.1 xs.2.1 xs.2.2.1 mt)
            ?_ (fun _ hJ => hJ kt (cur0, 0#64, 0#64, ()) m6' hkt)
          intro _ kt' ⟨cur, n_bu, i, ⟨⟩⟩ mt iht hTL
          refine wp_v2Call1 hsub (v2IndCheckRecTeleLoop_step hTL) fun tag m1'' htag =>
            wp_v2Eq32 (fun ht7 => ?_) fun htn => by
              have htn' : tag ≠ 7#32 := htn
              rcases htag with ⟨_, hA⟩ | ⟨_, _, h7, _⟩
              · exact hrc0.symm ▸ hTeleDone (0#32, cur, n_bu, i, ()) m1'' hA
              · exact (htn' h7).elim
          have ht7' : tag = 7#32 := ht7
          rcases htag with ⟨hbad, _⟩ | ⟨kt'', hlt'', _, hTBody⟩
          · exact (hbad ht7').elim
          refine wp_v2Eq32 (fun _ => ?_) (fun h0n => (h0n hrc0).elim)
          refine wp_join_group (ts := [i32, i64, i64])
            (fun r mN => v2IndCheckRecTeleLoop Γc st rt onAfterTele kt''
              r.2.1 r.2.2.1 (i + 1#64) mN)
            ?_ ?_
          · rintro _ ⟨_, curN, nbuN, ⟨⟩⟩ mN hN
            exact wp_v2Add <| iht kt'' (curN, nbuN, i + 1#64, ()) mN hlt'' hN
          · intro _ hNext
            refine wp_v2Rd64_off hTBody fun np hnp => wp_v2Ult64 (fun hltp => ?_) fun hgep => ?_
            · have hltp' : i.ult np = true := hltp; rw [ite_eq_left hltp'] at hnp
              refine wp_v2Call1 hsub hnp fun bd _ h3 => wp_v2Rd64_arr h3 fun pi h4 =>
                wp_v2Call1 hsub h4 fun nxt _ h5 => wp_v2Call hsub h5 fun _ m6'' hnxt =>
                  wp_v2Eq64 (fun hn0 => by
                      have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at hnxt
                      exact hTeleDone (15#32, 0#64, n_bu, i, ()) m6'' hnxt) fun hnn => by
                    have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at hnxt
                    exact hrc0.symm ▸ hNext (0#32, nxt, n_bu, ()) m6'' hnxt
            · have hgep' : i.ult np = false := hgep; rw [ite_eq_right (by simp [hgep'])] at hnp
              refine wp_v2Call1 hsub hnp fun loc m3'' hloc => wp_v2Eq64 (fun hl0 => by
                  have hl0' : loc = 0#64 := hl0; rw [ite_eq_left hl0'] at hloc
                  exact hTeleDone (15#32, cur, n_bu, i, ()) m3'' hloc) fun hln => ?_
              have hln' : loc ≠ 0#64 := hln; rw [ite_eq_right hln'] at hloc
              exact wp_v2Wr64_arr hloc fun _ h4 => wp_v2Add <|
                wp_v2Call1 hsub h4 fun bd _ h5 => wp_v2Call1 hsub h5 fun nxt _ h6 =>
                  wp_v2Call hsub h6 fun _ m7'' hnxt => wp_v2Eq64 (fun hn0 => by
                      have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at hnxt
                      exact hTeleDone (15#32, 0#64, n_bu + 1#64, i, ()) m7'' hnxt) fun hnn => by
                    have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at hnxt
                    exact hrc0.symm ▸ hNext (0#32, nxt, n_bu + 1#64, ()) m7'' hnxt
      · intro _ hPre
        exact wp_v2Ne64 (fun h2n => by
            have h2n' : rp2 ≠ 0#64 := h2n; dsimp only [onRp2] at hrp2; rw [ite_eq_left h2n'] at hrp2
            exact wp_v2Rd64_off hrp2 fun nm h => wp_v2Add <|
              wp_v2Call1 hsub h fun p m h' => hPre (p, ()) m h') (fun h20 => by
            have h20' : rp2 = 0#64 := h20; dsimp only [onRp2] at hrp2
            rw [ite_eq_right (Classical.not_not.mpr h20')] at hrp2; exact hPre (0#64, ()) m11 hrp2)
    · intro _ hRp2
      exact wp_v2Ne64 (fun h1n => by
          have h1n' : rp1 ≠ 0#64 := h1n; dsimp only [onRp1] at hrp1; rw [ite_eq_left h1n'] at hrp1
          exact wp_v2Rd64_off hrp1 fun mC0 h => wp_v2Call0 hsub h fun _ h2 =>
            wp_v2Rd64_off h2 fun mC1 h3 => wp_v2Call1 hsub h3 fun r2 m h' => hRp2 (r2, ()) m h')
        (fun h10 => by
          have h10' : rp1 = 0#64 := h10; dsimp only [onRp1] at hrp1
          rw [ite_eq_right (Classical.not_not.mpr h10')] at hrp1; exact hRp2 (0#64, ()) m10 hrp1)
  · intro _ hRp1
    exact wp_v2Ne64 (fun h0n => by
        have h0n' : rp0 ≠ 0#64 := h0n; rw [ite_eq_left h0n'] at hrp0
        exact wp_v2Rd64_off hrp0 fun np h => wp_v2Add <|
          wp_v2Call1 hsub h fun r1 m h' => hRp1 (r1, ()) m h') (fun h00 => by
        have h00' : rp0 = 0#64 := h00; rw [ite_eq_right (Classical.not_not.mpr h00')] at hrp0
        exact hRp1 (0#64, ()) m9 hrp0)

end

#assert_std3 v2IndDeclRecIdxLoop
#assert_std3 v2IndDeclRecMinorsLoop
#assert_std3 v2IndDeclRecRulesBuildLoop
#assert_std3 v2IndDeclRecRulesConsLoop
#assert_std3 v2IndDeclRecFinish
#assert_std3 v2IndDeclRecOnLps
#assert_std3 v2IndDeclRecAfterRecTy
#assert_std3 v2IndDeclRecOnRecTy
#assert_std3 v2IndDeclRecOnRt5
#assert_std3 v2IndDeclRecOnRt4
#assert_std3 v2IndDeclRecOnRt3
#assert_std3 v2IndDeclRecOnRt2
#assert_std3 v2IndDeclRecOnCapp
#assert_std3 v2IndDeclRecPass5c
#assert_std3 v2IndDeclRecOnCty2
#assert_std3 v2IndDeclRecMotive
#assert_std3 v2IndDeclRecAfterIdx
#assert_std3 v2IndDeclareRecSpec
#assert_std3 v2IndCheckRecTeleLoop
#assert_std3 v2IndCheckRecAfterTele
#assert_std3 v2IndCheckRecLoop
#assert_std3 v2IndCheckRecSpec
#assert_std3 lk_v2_ind_declare_rec_wp
#assert_std3 lk_v2_ind_check_rec_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundRec
