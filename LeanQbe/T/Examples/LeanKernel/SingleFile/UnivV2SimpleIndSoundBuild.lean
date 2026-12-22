/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundCtors
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Recursor Minor & Rule Builder WPs (`28..29/32`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled `Func.wp`
proofs for functions `28..29/32` of `lkSfV2SimpleIndMod`:

- `28/32`: `lk_v2_ind_build_minor_wp` (`SimpleInductV2.lean:1084-1239`)
- `29/32`: `lk_v2_ind_build_rule_wp` (`SimpleInductV2.lean:1242-1380`)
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
    throwError "architecture-specific import leaked into UnivV2SimpleIndSoundBuild: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBuild

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.Wp SingleFile.FullWpCanon
open SingleFile.UnivV2SimpleIndSoundBase SingleFile.UnivV2SimpleIndSoundHelpers
open SingleFile.UnivV2SimpleIndSoundChecks SingleFile.UnivV2SimpleIndSoundCtors
open scoped LeanQbe.T.FC

public section

/-! ## 1. Shared Building Blocks (`lk_v2_ind_build_minor` & `lk_v2_ind_build_rule`) -/

/-- Optional `if (x != 0) lk_dec(rt, x)` CPS combinator. -/
@[expose] def v2IndDecOpt (Γc : Env) (rt x : BitVec 64) (K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  if x ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, x, ()) (fun _ => K) m else K m

/-- Shared constructor telescope loop in `lk_v2_ind_build_minor` and `lk_v2_ind_build_rule`. -/
@[expose] def v2IndBuildTeleLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, n_bu, n_u, _, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        tag ≠ 7#32 ∧ onDone cur n_bu n_u 0#32 m1) m
  | k + 1, cur, n_bu, n_u, i, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        if tag ≠ 7#32 then onDone cur n_bu n_u 0#32 m1
        else v2Rd64 (st + 48#64) (fun np m2 =>
          if i.ult np = true then
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
              v2Rd64 (st + 272#64 + i * 8#64) (fun pi m4 =>
                v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pi, ())
                  (fun nxt m5 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m6 =>
                      if nxt = 0#64 then onDone 0#64 n_bu n_u 15#32 m6
                      else v2IndBuildTeleLoop Γc st rt onDone k nxt n_bu n_u (i + 1#64) m6) m5)
                  m4) m3) m2
          else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun loc m3 =>
            if loc = 0#64 then onDone cur n_bu n_u 15#32 m3
            else v2Wr64 (st + 2608#64 + n_bu * 8#64) loc (fun m4 =>
              v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun dom m5 =>
                v2Call1 Γc "lk_v2_ind_is_rec_arg" [i64, i64] i32 (st, dom, ()) (fun isr m6 =>
                  v2Rd32 (st + 164#64) (fun te m7 =>
                    if te ≠ 0#32 then onDone cur (n_bu + 1#64) n_u te m7
                    else
                      let afterRec : BitVec 64 → Mem 64 → Prop := fun n_u' m8 =>
                        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m9 =>
                          v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ())
                            (fun nxt m10 =>
                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m11 =>
                                if nxt = 0#64 then onDone 0#64 (n_bu + 1#64) n_u' 15#32 m11
                                else v2IndBuildTeleLoop Γc st rt onDone k nxt (n_bu + 1#64) n_u'
                                  (i + 1#64) m11) m10) m9) m8
                      if isr ≠ 0#32 then
                        v2Wr64 (st + 3120#64 + n_u * 8#64) loc (afterRec (n_u + 1#64)) m7
                      else afterRec n_u m7) m6) m5) m4) m3) m2) m1) m

/-- Shared recursive-arg `xs` WHNF telescope loop in `build_minor` and `build_rule`. -/
@[expose] def v2IndBuildXsLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, u_ty, n_xs, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (u_ty, ()) (fun tag m1 =>
        tag ≠ 7#32 ∧ onDone u_ty n_xs 0#32 m1) m
  | k + 1, u_ty, n_xs, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (u_ty, ()) (fun tag m1 =>
        if tag ≠ 7#32 then onDone u_ty n_xs 0#32 m1
        else if n_xs.ult 32#64 = false then onDone u_ty n_xs 13#32 m1
        else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, u_ty, ()) (fun xfv m2 =>
          if xfv = 0#64 then onDone u_ty n_xs 15#32 m2
          else v2Wr64 (st + 4144#64 + n_xs * 8#64) xfv (fun m3 =>
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (u_ty, 2#32, ()) (fun bd m4 =>
              v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, xfv, ())
                (fun inst m5 =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, u_ty, ()) (fun _ m6 =>
                    if inst = 0#64 then onDone 0#64 (n_xs + 1#64) 15#32 m6
                    else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                      (fun u2 m7 =>
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m8 =>
                          if u2 = 0#64 then
                            v2Rd32 (st + 164#64) (fun te => onDone 0#64 (n_xs + 1#64) te) m8
                          else v2IndBuildXsLoop Γc st rt onDone k u2 (n_xs + 1#64) m8) m7) m6)
                  m5) m4) m3) m2) m1) m

/-- Free whichever half of `(a, b)` succeeded when `mk_app` wasn't called. -/
@[expose] def v2IndDecHalves (Γc : Env) (rt a b : BitVec 64) (K : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  let dec2 : Mem 64 → Prop := fun m1 =>
    if b ≠ 0#64 ∧ a = 0#64 then
      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, b, ()) (fun _ => K) m1
    else K m1
  if a ≠ 0#64 ∧ b = 0#64 then
    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, a, ()) (fun _ => dec2) m
  else dec2 m

/-! ## 2. `lk_v2_ind_build_minor` (`28/32`) -/

/-- IH cleanup & `v_i` fresh cdecl addition in `lk_v2_ind_build_minor`. -/
@[expose] def v2IndBuildMinorIhCln (Γc : Env)
    (st rt ih_str u_i xs_h xs_num n_v u_ty n_xs : BitVec 64)
    (onNext onBreak : BitVec 64 → BitVec 32 → Mem 64 → Prop)
    (vi_ty : BitVec 64) (rc2 : BitVec 32) (mC : Mem 64) : Prop :=
  v2IndDecOpt Γc rt u_ty (fun mC1 =>
    v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 4144#64, n_xs, ()) (fun _ mC2 =>
      v2Rd64 (st + 168#64) (fun oldXh =>
        v2Wr64 (st + 168#64) xs_h (v2Wr64 (st + 176#64) xs_num (fun mC3 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldXh, ()) (fun _ mC4 =>
            if rc2 = 0#32 then
              v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (u_i, 0#32, ()) (fun uid mC5 =>
                v2Call1 Γc "lk_lctx_find_decl" [i64, i64] i64 (st + 168#64, uid, ())
                  (fun udecl mC6 =>
                    v2Call1 Γc "lk_ldecl_user_name" [i64] i64 (udecl, ()) (fun unm mC7 =>
                      v2Call1 Γc "lk_name_append_after" [i64, i64, i64] i64 (rt, unm, ih_str, ())
                        (fun vnm mC8 =>
                          if vnm = 0#64 then
                            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, vi_ty, ())
                              (fun _ => onBreak n_v 15#32) mC8
                          else v2Call1 Γc "lk_lctx_mk_cdecl_fresh"
                            [i64, i64, i64, i64, i64, i32] i64
                            (rt, st + 168#64, st + 192#64, vnm, vi_ty, 0#32, ()) (fun vi mC9 =>
                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, vnm, ()) (fun _ mC10 =>
                                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, vi_ty, ()) (fun _ mC11 =>
                                  if vi = 0#64 then onBreak n_v 15#32 mC11
                                  else v2Wr64 (st + 3632#64 + n_v * 8#64) vi
                                    (onNext (n_v + 1#64) 0#32) mC11) mC10) mC9) mC8)
                        mC7) mC6) mC5) mC4
            else onNext n_v rc2 mC4) mC3))) mC2) mC1) mC

/-- IH `vi_ty` construction after `is_valid_app` in `lk_v2_ind_build_minor`. -/
@[expose] def v2IndBuildMinorIhVal (Γc : Env) (st rt u_i n_xs : BitVec 64)
    (afterCln : BitVec 64 → BitVec 32 → Mem 64 → Prop) (rc1 : BitVec 32) (mV : Mem 64) : Prop :=
  if rc1 = 0#32 then
    v2Rd64 (st + 240#64) (fun mC0 =>
      v2Call0 Γc "lk_inc" [i64] (mC0, ()) fun mV1 =>
        v2Rd64 (st + 240#64) (fun mC1 =>
          v2Rd64 (st + 216#64) fun ni =>
            v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
              (rt, mC1, ni, st + 2480#64, ()) (fun uc0 mV2 =>
                v2Call0 Γc "lk_inc" [i64] (u_i, ()) (fun mV3 =>
                  v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                    (rt, u_i, n_xs, st + 4144#64, ()) (fun ua mV4 =>
                      let onUc2 : BitVec 64 → Mem 64 → Prop := fun uc2 mV5 =>
                        if uc2 = 0#64 then v2IndDecHalves Γc rt uc0 ua (afterCln 0#64 15#32) mV5
                        else v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
                          (rt, st + 168#64, n_xs, st + 4144#64, uc2, 0#32, ()) (fun vi_ty mV6 =>
                            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, uc2, ()) (fun _ mV7 =>
                              afterCln vi_ty (if vi_ty = 0#64 then 15#32 else 0#32) mV7) mV6) mV5
                      if uc0 ≠ 0#64 ∧ ua ≠ 0#64 then
                        v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, uc0, ua, ())
                          onUc2 mV4
                      else onUc2 0#64 mV4) mV3) mV2)) mV1) mV
  else afterCln 0#64 rc1 mV

/-- Post-`xs` body of one IH iteration in `lk_v2_ind_build_minor`. -/
@[expose] def v2IndBuildMinorIhAfterXs (Γc : Env) (st rt ih_str u_i xs_h xs_num n_v : BitVec 64)
    (onNext onBreak : BitVec 64 → BitVec 32 → Mem 64 → Prop)
    (u_ty n_xs : BitVec 64) (rc0 : BitVec 32) (m : Mem 64) : Prop :=
  let afterVal := v2IndBuildMinorIhVal Γc st rt u_i n_xs
    (v2IndBuildMinorIhCln Γc st rt ih_str u_i xs_h xs_num n_v u_ty n_xs onNext onBreak)
  if rc0 = 0#32 then
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, u_ty, st + 2480#64, ())
      (fun uv m1 =>
        if uv ≠ 1#32 then afterVal (if uv = 2#32 then 15#32 else 13#32) m1
        else afterVal 0#32 m1) m
  else afterVal rc0 m

/-- IH loop over `ui < n_u` in `lk_v2_ind_build_minor`. -/
@[expose] def v2IndBuildMinorIhLoop (Γc : Env) (st rt ih_str n_u : BitVec 64)
    (onDone : BitVec 64 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop
  | 0, ui, n_v, rc, m => (¬ (ui.ult n_u = true ∧ rc = 0#32)) ∧ onDone n_v rc m
  | k + 1, ui, n_v, rc, m =>
      if ui.ult n_u = true ∧ rc = 0#32 then
        v2Rd64 (st + 3120#64 + ui * 8#64) (fun u_i =>
          v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, u_i, ()) (fun u_inf m1 =>
            if u_inf = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone n_v te) m1
            else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, u_inf, ()) (fun u_ty m2 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, u_inf, ()) (fun _ m3 =>
                if u_ty = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone n_v te) m3
                else v2Rd64 (st + 168#64) (fun xs_h =>
                  v2Rd64 (st + 176#64) fun xs_num =>
                    v2Call0 Γc "lk_inc" [i64] (xs_h, ()) fun m4 =>
                      ∃ kxs, v2IndBuildXsLoop Γc st rt
                        (v2IndBuildMinorIhAfterXs Γc st rt ih_str u_i xs_h xs_num n_v
                          (fun n_v' rc' =>
                            v2IndBuildMinorIhLoop Γc st rt ih_str n_u onDone k (ui + 1#64) n_v' rc')
                          onDone)
                        kxs u_ty 0#64 m4) m3) m2) m1)) m
      else onDone n_v rc m

/-- Final cleanup & fresh minor fvar creation in `lk_v2_ind_build_minor`. -/
@[expose] def v2IndBuildMinorFinish (Γc : Env)
    (st rt cnm saved_h saved_n cur n_bu c_app n_v : BitVec 64)
    (Q : Post [i64]) (minor_ty : BitVec 64) (rc1 : BitVec 32) (m1 : Mem 64) : Prop :=
  v2IndDecOpt Γc rt c_app (fun m2 =>
    v2IndDecOpt Γc rt cur (fun m3 =>
      v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 3632#64, n_v, ()) (fun _ m4 =>
        v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 2608#64, n_bu, ()) (fun _ m5 =>
          v2Rd64 (st + 168#64) (fun oldH =>
            v2Wr64 (st + 168#64) saved_h (v2Wr64 (st + 176#64) saved_n (fun m6 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ m7 =>
                if rc1 ≠ 0#32 then
                  v2IndDecOpt Γc rt minor_ty (v2Wr32 (st + 164#64) rc1 (Q (0#64, ()))) m7
                else v2Rd64 (st + 8#64) (fun pool =>
                  v2Rd64 (st + 64#64) (fun inm =>
                    v2Call1 Γc "lk_name_anon" [] i64 () (fun anon m8 =>
                      v2Call1 Γc "lk_name_replace_prefix" [i64, i64, i64, i64, i64] i64
                        (rt, pool, cnm, inm, anon, ()) (fun mnm m9 =>
                          if mnm = 0#64 then
                            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, minor_ty, ())
                              (fun _ => v2Wr32 (st + 164#64) 15#32 (Q (0#64, ()))) m9
                          else v2Call1 Γc "lk_lctx_mk_cdecl_fresh"
                            [i64, i64, i64, i64, i64, i32] i64
                            (rt, st + 168#64, st + 192#64, mnm, minor_ty, 0#32, ()) (fun mfv m10 =>
                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, mnm, ()) (fun _ m11 =>
                                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, minor_ty, ()) (fun _ m12 =>
                                  if mfv = 0#64 then v2Wr32 (st + 164#64) 15#32 (Q (0#64, ())) m12
                                  else Q (mfv, ()) m12) m11) m10) m9) m8))) m7) m6))) m5) m4) m3)
    m2) m1

/-- Post-IH epilogue of `lk_v2_ind_build_minor`. -/
@[expose] def v2IndBuildMinorTail (Γc : Env) (st rt cnm saved_h saved_n cur n_bu c_app : BitVec 64)
    (Q : Post [i64]) (n_v : BitVec 64) (rc0 : BitVec 32) (m : Mem 64) : Prop :=
  let afterMinorTy := v2IndBuildMinorFinish Γc st rt cnm saved_h saved_n cur n_bu c_app n_v Q
  if rc0 = 0#32 then
    v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
      (rt, st + 168#64, n_v, st + 3632#64, c_app, 0#32, ()) (fun mt1 m1 =>
        if mt1 = 0#64 then afterMinorTy 0#64 15#32 m1
        else v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
          (rt, st + 168#64, n_bu, st + 2608#64, mt1, 0#32, ()) (fun mty m2 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, mt1, ()) (fun _ m3 =>
              afterMinorTy mty (if mty = 0#64 then 15#32 else 0#32) m3) m2) m1) m
  else afterMinorTy 0#64 rc0 m

/-- `c_app` builder after `is_valid_app` in `lk_v2_ind_build_minor`. -/
@[expose] def v2IndBuildMinorAfterVid (Γc : Env) (st rt cnm n_bu : BitVec 64)
    (afterCApp : BitVec 64 → BitVec 32 → Mem 64 → Prop) (rc1 : BitVec 32) (mV : Mem 64) : Prop :=
  if rc1 = 0#32 then
    v2Rd64 (st + 240#64) (fun mC0 =>
      v2Call0 Γc "lk_inc" [i64] (mC0, ()) fun mV1 =>
        v2Rd64 (st + 240#64) (fun mC1 =>
          v2Rd64 (st + 216#64) fun ni =>
            v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
              (rt, mC1, ni, st + 2352#64, ()) (fun ca0 mV2 =>
                v2Call0 Γc "lk_inc" [i64] (cnm, ()) (fun mV3 =>
                  v2Rd64 (st + 96#64) (fun lvls1 =>
                    v2Call0 Γc "lk_inc" [i64] (lvls1, ()) fun mV4 =>
                      v2Rd64 (st + 96#64) (fun lvls2 =>
                        v2Call1 Γc "lk_expr_mk_const" [i64, i64, i64] i64 (rt, cnm, lvls2, ())
                          fun in0 mV5 =>
                            let onIn1 : BitVec 64 → Mem 64 → Prop := fun in1 mV6 =>
                              let onIntro : BitVec 64 → Mem 64 → Prop := fun intro mV7 =>
                                if ca0 = 0#64 ∨ intro = 0#64 then
                                  v2IndDecOpt Γc rt ca0
                                    (v2IndDecOpt Γc rt intro (afterCApp 0#64 15#32)) mV7
                                else v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64
                                  (rt, ca0, intro, ()) (fun cap mV8 =>
                                    afterCApp cap (if cap = 0#64 then 15#32 else 0#32) mV8) mV7
                              if in1 ≠ 0#64 then
                                v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                                  (rt, in1, n_bu, st + 2608#64, ()) onIntro mV6
                              else onIntro 0#64 mV6
                            if in0 ≠ 0#64 then
                              v2Rd64 (st + 48#64) (fun np =>
                                v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                                  (rt, in0, np, st + 272#64, ()) onIn1) mV5
                            else onIn1 0#64 mV5) mV4) mV3) mV2)) mV1) mV
  else afterCApp 0#64 rc1 mV

/-- Post-telescope continuation of `lk_v2_ind_build_minor`. -/
@[expose] def v2IndBuildMinorAfterTele (Γc : Env) (st rt cnm ih_str saved_h saved_n : BitVec 64)
    (Q : Post [i64]) (cur n_bu n_u : BitVec 64) (rc0 : BitVec 32) (m : Mem 64) : Prop :=
  let afterVid := v2IndBuildMinorAfterVid Γc st rt cnm n_bu fun c_app rc2 mC =>
    ∃ kih, v2IndBuildMinorIhLoop Γc st rt ih_str n_u
      (v2IndBuildMinorTail Γc st rt cnm saved_h saved_n cur n_bu c_app Q) kih 0#64 0#64 rc2 mC
  if rc0 = 0#32 then
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, cur, st + 2352#64, ())
      (fun vid m1 =>
        if vid ≠ 1#32 then afterVid (if vid = 2#32 then 15#32 else 13#32) m1
        else afterVid 0#32 m1) m
  else afterVid rc0 m

/-- CPS spec for `lk_v2_ind_build_minor(st, cnstr, ih_str)`. -/
@[expose] def v2IndBuildMinorSpec (Γc : Env) : Spec [i64, i64, i64] [i64] :=
  fun (st, cnstr, ih_str, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2Wr32 (st + 164#64) 0#32 (fun m0 =>
        v2Call1 Γc "lk_ctor_decl_name" [i64] i64 (cnstr, ()) (fun cnm m1 =>
          v2Rd64 (st + 168#64) (fun saved_h =>
            v2Rd64 (st + 176#64) (fun saved_n =>
              v2Call0 Γc "lk_inc" [i64] (saved_h, ()) (fun m2 =>
                v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (cnstr, ()) (fun cur0 m3 =>
                  v2Call0 Γc "lk_inc" [i64] (cur0, ()) (fun m4 =>
                    ∃ kt, v2IndBuildTeleLoop Γc st rt
                      (v2IndBuildMinorAfterTele Γc st rt cnm ih_str saved_h saved_n Q)
                      kt cur0 0#64 0#64 0#64 m4) m3) m2))) m1) m0)) m

/-! ## 3. `lk_v2_ind_build_rule` (`29/32`) -/

/-- IH cleanup & `v_vec[n_v] = v_lam` store in `lk_v2_ind_build_rule`. -/
@[expose] def v2IndBuildRuleIhCln (Γc : Env) (st rt xs_h xs_num n_v u_ty n_xs : BitVec 64)
    (onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop)
    (v_lam : BitVec 64) (rc2 : BitVec 32) (mC : Mem 64) : Prop :=
  v2IndDecOpt Γc rt u_ty (fun mC1 =>
    v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 4144#64, n_xs, ()) (fun _ mC2 =>
      v2Rd64 (st + 168#64) (fun oldXh =>
        v2Wr64 (st + 168#64) xs_h (v2Wr64 (st + 176#64) xs_num (fun mC3 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldXh, ()) (fun _ mC4 =>
            if rc2 = 0#32 then
              v2Wr64 (st + 3632#64 + n_v * 8#64) v_lam (onNext (n_v + 1#64) 0#32) mC4
            else onNext n_v rc2 mC4) mC3))) mC2) mC1) mC

/-- IH `v_lam` recursive-call builder after `is_valid_app` in `lk_v2_ind_build_rule`. -/
@[expose] def v2IndBuildRuleIhVal (Γc : Env) (st rt rec_lvls u_i n_xs : BitVec 64)
    (afterCln : BitVec 64 → BitVec 32 → Mem 64 → Prop) (rc1 : BitVec 32) (mV : Mem 64) : Prop :=
  if rc1 = 0#32 then
    v2Rd64 (st + 128#64) (fun rnm1 =>
      v2Call0 Γc "lk_inc" [i64] (rnm1, ()) fun mV1 =>
        v2Call0 Γc "lk_inc" [i64] (rec_lvls, ()) (fun mV2 =>
          v2Rd64 (st + 128#64) (fun rnm2 =>
            v2Call1 Γc "lk_expr_mk_const" [i64, i64, i64] i64 (rt, rnm2, rec_lvls, ())
              fun r0 mV3 =>
                let onR1 : BitVec 64 → Mem 64 → Prop := fun r1 mV4 =>
                  let onR2 : BitVec 64 → Mem 64 → Prop := fun r2 mV5 =>
                    let onR3 : BitVec 64 → Mem 64 → Prop := fun r3 mV6 =>
                      let onR4 : BitVec 64 → Mem 64 → Prop := fun r4 mV7 =>
                        v2Call0 Γc "lk_inc" [i64] (u_i, ()) (fun mV8 =>
                          v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                            (rt, u_i, n_xs, st + 4144#64, ()) (fun ua mV9 =>
                              let onRf : BitVec 64 → Mem 64 → Prop := fun rf mV10 =>
                                if rf = 0#64 then
                                  v2IndDecHalves Γc rt r4 ua (afterCln 0#64 15#32) mV10
                                else v2Call1 Γc "lk_lctx_mk_lambda"
                                  [i64, i64, i64, i64, i64, i32] i64
                                  (rt, st + 168#64, n_xs, st + 4144#64, rf, 0#32, ())
                                  (fun v_lam mV11 =>
                                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rf, ()) (fun _ mV12 =>
                                      afterCln v_lam (if v_lam = 0#64 then 15#32 else 0#32) mV12)
                                      mV11) mV10
                              if r4 ≠ 0#64 ∧ ua ≠ 0#64 then
                                v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, r4, ua, ())
                                  onRf mV9
                              else onRf 0#64 mV9) mV8) mV7
                      if r3 ≠ 0#64 then
                        v2Rd64 (st + 216#64) (fun ni =>
                          v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                            (rt, r3, ni, st + 2480#64, ()) onR4) mV6
                      else onR4 0#64 mV6
                    if r2 ≠ 0#64 then
                      v2Rd64 (st + 248#64) (fun nm =>
                        v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                          (rt, r2, nm, st + 528#64, ()) onR3) mV5
                    else onR3 0#64 mV5
                  if r1 ≠ 0#64 then
                    v2Rd64 (st + 240#64) (fun mC0 =>
                      v2Call0 Γc "lk_inc" [i64] (mC0, ()) fun mV4a =>
                        v2Rd64 (st + 240#64) (fun mC1 =>
                          v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, r1, mC1, ())
                            onR2) mV4a) mV4
                  else onR2 0#64 mV4
                if r0 ≠ 0#64 then
                  v2Rd64 (st + 48#64) (fun np =>
                    v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                      (rt, r0, np, st + 272#64, ()) onR1) mV3
                else onR1 0#64 mV3) mV2) mV1) mV
  else afterCln 0#64 rc1 mV

/-- Post-`xs` body of one IH iteration in `lk_v2_ind_build_rule`. -/
@[expose] def v2IndBuildRuleIhAfterXs (Γc : Env) (st rt rec_lvls u_i xs_h xs_num n_v : BitVec 64)
    (onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop)
    (u_ty n_xs : BitVec 64) (rc0 : BitVec 32) (m : Mem 64) : Prop :=
  let afterVal := v2IndBuildRuleIhVal Γc st rt rec_lvls u_i n_xs
    (v2IndBuildRuleIhCln Γc st rt xs_h xs_num n_v u_ty n_xs onNext)
  if rc0 = 0#32 then
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, u_ty, st + 2480#64, ())
      (fun uv m1 =>
        if uv ≠ 1#32 then afterVal (if uv = 2#32 then 15#32 else 13#32) m1
        else afterVal 0#32 m1) m
  else afterVal rc0 m

/-- IH loop over `ui < n_u` in `lk_v2_ind_build_rule`. -/
@[expose] def v2IndBuildRuleIhLoop (Γc : Env) (st rt rec_lvls n_u : BitVec 64)
    (onDone : BitVec 64 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop
  | 0, ui, n_v, rc, m => (¬ (ui.ult n_u = true ∧ rc = 0#32)) ∧ onDone n_v rc m
  | k + 1, ui, n_v, rc, m =>
      if ui.ult n_u = true ∧ rc = 0#32 then
        v2Rd64 (st + 3120#64 + ui * 8#64) (fun u_i =>
          v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, u_i, ()) (fun u_inf m1 =>
            if u_inf = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone n_v te) m1
            else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, u_inf, ()) (fun u_ty m2 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, u_inf, ()) (fun _ m3 =>
                if u_ty = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone n_v te) m3
                else v2Rd64 (st + 168#64) (fun xs_h =>
                  v2Rd64 (st + 176#64) fun xs_num =>
                    v2Call0 Γc "lk_inc" [i64] (xs_h, ()) fun m4 =>
                      ∃ kxs, v2IndBuildXsLoop Γc st rt
                        (v2IndBuildRuleIhAfterXs Γc st rt rec_lvls u_i xs_h xs_num n_v
                          (fun n_v' rc' =>
                            v2IndBuildRuleIhLoop Γc st rt rec_lvls n_u onDone k
                              (ui + 1#64) n_v' rc'))
                        kxs u_ty 0#64 m4) m3) m2) m1)) m
      else onDone n_v rc m

/-- Final cleanup & `lk_rec_rule_mk` in `lk_v2_ind_build_rule`. -/
@[expose] def v2IndBuildRuleFinish (Γc : Env)
    (st rt cnm saved_h saved_n cur n_bu n_v : BitVec 64)
    (Q : Post [i64]) (rhs : BitVec 64) (rc1 : BitVec 32) (m1 : Mem 64) : Prop :=
  v2IndDecOpt Γc rt cur (fun m2 =>
    v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 3632#64, n_v, ()) (fun _ m3 =>
      v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, st + 2608#64, n_bu, ()) (fun _ m4 =>
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) saved_h (v2Wr64 (st + 176#64) saved_n (fun m5 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ m6 =>
              if rc1 ≠ 0#32 then v2Wr32 (st + 164#64) rc1 (Q (0#64, ())) m6
              else v2Call0 Γc "lk_inc" [i64] (cnm, ()) (fun m7 =>
                v2Call1 Γc "lk_box" [i64] i64 (n_bu, ()) (fun bnbu m8 =>
                  v2Call1 Γc "lk_rec_rule_mk" [i64, i64, i64, i64] i64 (rt, cnm, bnbu, rhs, ())
                    (fun rule m9 =>
                      if rule = 0#64 then v2Wr32 (st + 164#64) 15#32 (Q (0#64, ())) m9
                      else Q (rule, ()) m9) m8) m7) m6) m5))) m4) m3) m2) m1

/-- Post-IH epilogue of `lk_v2_ind_build_rule`. -/
@[expose] def v2IndBuildRuleTail (Γc : Env) (st rt cnm cidx saved_h saved_n cur n_bu : BitVec 64)
    (Q : Post [i64]) (n_v : BitVec 64) (rc0 : BitVec 32) (m : Mem 64) : Prop :=
  let afterRhs := v2IndBuildRuleFinish Γc st rt cnm saved_h saved_n cur n_bu n_v Q
  if rc0 = 0#32 then
    v2Rd64 (st + 528#64 + cidx * 8#64) (fun mc1 =>
      v2Call0 Γc "lk_inc" [i64] (mc1, ()) (fun m1 =>
        v2Rd64 (st + 528#64 + cidx * 8#64) (fun mc2 =>
          v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
            (rt, mc2, n_bu, st + 2608#64, ()) (fun e0 m2 =>
              let onEa : BitVec 64 → Mem 64 → Prop := fun ea m3 =>
                if ea = 0#64 then afterRhs 0#64 15#32 m3
                else v2Call1 Γc "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] i64
                  (rt, st + 168#64, n_bu, st + 2608#64, ea, 0#32, ()) (fun l1 m4 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ea, ()) (fun _ m5 =>
                      let onL2 : BitVec 64 → Mem 64 → Prop := fun l2 m6 =>
                        v2IndDecOpt Γc rt l1 (fun m7 =>
                          v2Rd64 (st + 240#64) (fun mC0 =>
                            v2Wr64 (st + 264#64) mC0 (fun m8 =>
                              let onL3 : BitVec 64 → Mem 64 → Prop := fun l3 m9 =>
                                v2IndDecOpt Γc rt l2 (fun m10 =>
                                  let onRhs : BitVec 64 → Mem 64 → Prop := fun rhs m11 =>
                                    v2IndDecOpt Γc rt l3 (fun m12 =>
                                      afterRhs rhs (if rhs = 0#64 then 15#32 else 0#32) m12) m11
                                  if l3 ≠ 0#64 then
                                    v2Rd64 (st + 48#64) (fun np =>
                                      v2Call1 Γc "lk_lctx_mk_lambda"
                                        [i64, i64, i64, i64, i64, i32] i64
                                        (rt, st + 168#64, np, st + 272#64, l3, 0#32, ()) onRhs) m10
                                  else onRhs 0#64 m10) m9
                              if l2 ≠ 0#64 then
                                v2Call1 Γc "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] i64
                                  (rt, st + 168#64, 1#64, st + 264#64, l2, 0#32, ()) onL3 m8
                              else onL3 0#64 m8)) m7) m6
                      if l1 ≠ 0#64 then
                        v2Rd64 (st + 248#64) (fun nm =>
                          v2Call1 Γc "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] i64
                            (rt, st + 168#64, nm, st + 528#64, l1, 0#32, ()) onL2) m5
                      else onL2 0#64 m5) m4) m3
              if e0 ≠ 0#64 then
                v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                  (rt, e0, n_v, st + 3632#64, ()) onEa m2
              else onEa 0#64 m2)) m1)) m
  else afterRhs 0#64 rc0 m

/-- CPS spec for `lk_v2_ind_build_rule(st, cnstr, cidx, rec_lvls)`. -/
@[expose] def v2IndBuildRuleSpec (Γc : Env) : Spec [i64, i64, i64, i64] [i64] :=
  fun (st, cnstr, cidx, rec_lvls, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2Wr32 (st + 164#64) 0#32 (fun m0 =>
        v2Call1 Γc "lk_ctor_decl_name" [i64] i64 (cnstr, ()) (fun cnm m1 =>
          v2Rd64 (st + 168#64) (fun saved_h =>
            v2Rd64 (st + 176#64) (fun saved_n =>
              v2Call0 Γc "lk_inc" [i64] (saved_h, ()) (fun m2 =>
                v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (cnstr, ()) (fun cur0 m3 =>
                  v2Call0 Γc "lk_inc" [i64] (cur0, ()) (fun m4 =>
                    ∃ kt, v2IndBuildTeleLoop Γc st rt
                      (fun cur n_bu n_u rc0 m5 =>
                        ∃ kih, v2IndBuildRuleIhLoop Γc st rt rec_lvls n_u
                          (v2IndBuildRuleTail Γc st rt cnm cidx saved_h saved_n cur n_bu Q)
                          kih 0#64 0#64 rc0 m5)
                      kt cur0 0#64 0#64 0#64 m4) m3) m2))) m1) m0)) m

end

/-! ## 4. Private Direct-Stepper Helpers -/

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

private theorem v2IndBuildTeleLoop_step {Γc : Env} {st rt : BitVec 64}
    {onDone : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {k : Nat} {cur n_bu n_u i : BitVec 64} {m : Mem 64}
    (h : v2IndBuildTeleLoop Γc st rt onDone k cur n_bu n_u i m) :
    v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
      (tag ≠ 7#32 ∧ onDone cur n_bu n_u 0#32 m1) ∨
      (∃ k', k' < k ∧ tag = 7#32 ∧ v2Rd64 (st + 48#64) (fun np m2 =>
        if i.ult np = true then
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
            v2Rd64 (st + 272#64 + i * 8#64) (fun pi m4 =>
              v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pi, ())
                (fun nxt m5 =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m6 =>
                    if nxt = 0#64 then onDone 0#64 n_bu n_u 15#32 m6
                    else v2IndBuildTeleLoop Γc st rt onDone k' nxt n_bu n_u (i + 1#64) m6) m5)
                m4) m3) m2
        else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun loc m3 =>
          if loc = 0#64 then onDone cur n_bu n_u 15#32 m3
          else v2Wr64 (st + 2608#64 + n_bu * 8#64) loc (fun m4 =>
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun dom m5 =>
              v2Call1 Γc "lk_v2_ind_is_rec_arg" [i64, i64] i32 (st, dom, ()) (fun isr m6 =>
                v2Rd32 (st + 164#64) (fun te m7 =>
                  if te ≠ 0#32 then onDone cur (n_bu + 1#64) n_u te m7
                  else
                    let afterRec : BitVec 64 → Mem 64 → Prop := fun n_u' m8 =>
                      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m9 =>
                        v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ())
                          (fun nxt m10 =>
                            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m11 =>
                              if nxt = 0#64 then onDone 0#64 (n_bu + 1#64) n_u' 15#32 m11
                              else v2IndBuildTeleLoop Γc st rt onDone k' nxt (n_bu + 1#64) n_u'
                                (i + 1#64) m11) m10) m9) m8
                    if isr ≠ 0#32 then
                      v2Wr64 (st + 3120#64 + n_u * 8#64) loc (afterRec (n_u + 1#64)) m7
                    else afterRec n_u m7) m6) m5) m4) m3) m2) m1)) m := by
  cases k with
  | zero => exact v2Call1_mono h fun _ _ h1 => Or.inl h1
  | succ k' =>
    dsimp only [v2IndBuildTeleLoop] at h
    refine v2Call1_mono h fun tag m1 h1 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h1; exact Or.inl ⟨ht, h1⟩
    · rw [ite_eq_right ht] at h1
      exact Or.inr ⟨k', Nat.lt_succ_self k', Classical.not_not.mp ht, h1⟩

private theorem v2IndBuildXsLoop_step {Γc : Env} {st rt : BitVec 64}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {k : Nat} {u_ty n_xs : BitVec 64} {m : Mem 64}
    (h : v2IndBuildXsLoop Γc st rt onDone k u_ty n_xs m) :
    v2Call1 Γc "lk_obj_tag" [i64] i32 (u_ty, ()) (fun tag m1 =>
      (tag ≠ 7#32 ∧ onDone u_ty n_xs 0#32 m1) ∨
      (∃ k', k' < k ∧ tag = 7#32 ∧
        (if n_xs.ult 32#64 = false then onDone u_ty n_xs 13#32 m1
        else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, u_ty, ()) (fun xfv m2 =>
          if xfv = 0#64 then onDone u_ty n_xs 15#32 m2
          else v2Wr64 (st + 4144#64 + n_xs * 8#64) xfv (fun m3 =>
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (u_ty, 2#32, ()) (fun bd m4 =>
              v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, xfv, ())
                (fun inst m5 =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, u_ty, ()) (fun _ m6 =>
                    if inst = 0#64 then onDone 0#64 (n_xs + 1#64) 15#32 m6
                    else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                      (fun u2 m7 =>
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m8 =>
                          if u2 = 0#64 then
                            v2Rd32 (st + 164#64) (fun te => onDone 0#64 (n_xs + 1#64) te) m8
                          else v2IndBuildXsLoop Γc st rt onDone k' u2 (n_xs + 1#64) m8) m7) m6)
                  m5) m4) m3) m2) m1))) m := by
  cases k with
  | zero => exact v2Call1_mono h fun _ _ h1 => Or.inl h1
  | succ k' =>
    dsimp only [v2IndBuildXsLoop] at h
    refine v2Call1_mono h fun tag m1 h1 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h1; exact Or.inl ⟨ht, h1⟩
    · rw [ite_eq_right ht] at h1
      exact Or.inr ⟨k', Nat.lt_succ_self k', Classical.not_not.mp ht, h1⟩

private theorem v2IndBuildMinorIhLoop_step {Γc : Env} {st rt ih_str n_u : BitVec 64}
    {onTail : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {k' : Nat} {n_v ui : BitVec 64} {rcL : BitVec 32} {ml : Mem 64}
    (hIL : v2IndBuildMinorIhLoop Γc st rt ih_str n_u onTail k' ui n_v rcL ml) :
    (∃ k'', k'' < k' ∧ ui.ult n_u = true ∧ rcL = 0#32 ∧
      v2Rd64 (st + 3120#64 + ui * 8#64) (fun u_i =>
        v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, u_i, ()) (fun u_inf m1 =>
          if u_inf = 0#64 then v2Rd32 (st + 164#64) (fun te => onTail n_v te) m1
          else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, u_inf, ()) (fun u_ty m2 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, u_inf, ()) (fun _ m3 =>
              if u_ty = 0#64 then v2Rd32 (st + 164#64) (fun te => onTail n_v te) m3
              else v2Rd64 (st + 168#64) (fun xs_h =>
                v2Rd64 (st + 176#64) fun xs_num =>
                  v2Call0 Γc "lk_inc" [i64] (xs_h, ()) fun m4 =>
                    ∃ kxs, v2IndBuildXsLoop Γc st rt
                      (v2IndBuildMinorIhAfterXs Γc st rt ih_str u_i xs_h xs_num n_v
                        (fun n_v' rc' => v2IndBuildMinorIhLoop Γc st rt ih_str n_u
                          onTail k'' (ui + 1#64) n_v' rc') onTail)
                      kxs u_ty 0#64 m4) m3) m2) m1)) ml) ∨
    (¬ (ui.ult n_u = true ∧ rcL = 0#32) ∧ onTail n_v rcL ml) := by
  cases k' with
  | zero => exact Or.inr hIL
  | succ k'' =>
    dsimp only [v2IndBuildMinorIhLoop] at hIL
    by_cases hc : ui.ult n_u = true ∧ rcL = 0#32
    · rw [ite_eq_left hc] at hIL; exact Or.inl ⟨k'', Nat.lt_succ_self k'', hc.1, hc.2, hIL⟩
    · rw [ite_eq_right hc] at hIL; exact Or.inr ⟨hc, hIL⟩

private theorem v2IndBuildRuleIhLoop_step {Γc : Env} {st rt rec_lvls n_u : BitVec 64}
    {onTail : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {k' : Nat} {n_v ui : BitVec 64} {rcL : BitVec 32} {ml : Mem 64}
    (hIL : v2IndBuildRuleIhLoop Γc st rt rec_lvls n_u onTail k' ui n_v rcL ml) :
    (∃ k'', k'' < k' ∧ ui.ult n_u = true ∧ rcL = 0#32 ∧
      v2Rd64 (st + 3120#64 + ui * 8#64) (fun u_i =>
        v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, u_i, ()) (fun u_inf m1 =>
          if u_inf = 0#64 then v2Rd32 (st + 164#64) (fun te => onTail n_v te) m1
          else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, u_inf, ()) (fun u_ty m2 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, u_inf, ()) (fun _ m3 =>
              if u_ty = 0#64 then v2Rd32 (st + 164#64) (fun te => onTail n_v te) m3
              else v2Rd64 (st + 168#64) (fun xs_h =>
                v2Rd64 (st + 176#64) fun xs_num =>
                  v2Call0 Γc "lk_inc" [i64] (xs_h, ()) fun m4 =>
                    ∃ kxs, v2IndBuildXsLoop Γc st rt
                      (v2IndBuildRuleIhAfterXs Γc st rt rec_lvls u_i xs_h xs_num n_v
                        (fun n_v' rc' => v2IndBuildRuleIhLoop Γc st rt rec_lvls n_u
                          onTail k'' (ui + 1#64) n_v' rc'))
                      kxs u_ty 0#64 m4) m3) m2) m1)) ml) ∨
    (¬ (ui.ult n_u = true ∧ rcL = 0#32) ∧ onTail n_v rcL ml) := by
  cases k' with
  | zero => exact Or.inr hIL
  | succ k'' =>
    dsimp only [v2IndBuildRuleIhLoop] at hIL
    by_cases hc : ui.ult n_u = true ∧ rcL = 0#32
    · rw [ite_eq_left hc] at hIL; exact Or.inl ⟨k'', Nat.lt_succ_self k'', hc.1, hc.2, hIL⟩
    · rw [ite_eq_right hc] at hIL; exact Or.inr ⟨hc, hIL⟩

/-! ## 5. Compiled `Func.wp` Proofs (`28..29/32`) -/

/-- Function `28/32`: `lk_v2_ind_build_minor` WP (zero-grind direct stepper). -/
public theorem lk_v2_ind_build_minor_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndBuildMinorSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_build_minor.body xs m Q X := by
  dsimp [lk_v2_ind_build_minor]; rintro ⟨st, cnstr, ih_str, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_build_minor_body; dsimp only [v2IndBuildMinorSpec] at h
  refine wp_v2Rd64 h fun rt h0 => wp_v2Wr32_off h0 fun m0 h1 =>
    wp_v2Call1 hsub h1 fun cnm m1 h2 => wp_v2Rd64_off h2 fun saved_h h3 =>
      wp_v2Rd64_off h3 fun saved_n h4 => wp_v2Call0 hsub h4 fun m2 h5 =>
        wp_v2Call1 hsub h5 fun cur0 m3 h6 => wp_v2Call0 hsub h6 fun m4 ⟨kt, hkt⟩ => ?_
  let onAfterTele := v2IndBuildMinorAfterTele Γc st rt cnm ih_str saved_h saved_n Q
  refine wp_join_group (ts := [i64, i64, i64, i64, i32])
    (fun r m5 => onAfterTele r.1 r.2.1 r.2.2.1 r.2.2.2.2.1 m5) ?_ ?_
  · rintro _ ⟨cur, n_bu, n_u, _, rc0, ⟨⟩⟩ m5 hAT
    dsimp only [onAfterTele, v2IndBuildMinorAfterTele] at hAT
    let afterCApp : BitVec 64 → BitVec 32 → Mem 64 → Prop := fun c_app rc2 mC =>
      ∃ kih, v2IndBuildMinorIhLoop Γc st rt ih_str n_u
        (v2IndBuildMinorTail Γc st rt cnm saved_h saved_n cur n_bu c_app Q) kih 0#64 0#64 rc2 mC
    let afterVid := v2IndBuildMinorAfterVid Γc st rt cnm n_bu afterCApp
    refine wp_join_group (ts := [i32]) (fun r mV => afterVid r.1 mV) ?_ ?_
    · rintro _ ⟨rc1, ⟨⟩⟩ mV hV
      refine wp_join_group (ts := [i32, i64]) (fun r mC => afterCApp r.2.1 r.1 mC) ?_ ?_
      · rintro _ ⟨rc2, c_app, ⟨⟩⟩ mC ⟨kih, hkih⟩
        let onTail := v2IndBuildMinorTail Γc st rt cnm saved_h saved_n cur n_bu c_app Q
        refine wp_join_group (ts := [i64, i32, i64]) (fun r mT => onTail r.1 r.2.1 mT) ?_ ?_
        · rintro _ ⟨n_v, rc3, _, ⟨⟩⟩ mT hTail
          dsimp only [onTail, v2IndBuildMinorTail] at hTail
          let afterMinorTy :=
            v2IndBuildMinorFinish Γc st rt cnm saved_h saved_n cur n_bu c_app n_v Q
          refine wp_join_group (ts := [i32, i64]) (fun r m1 => afterMinorTy r.2.1 r.1 m1) ?_ ?_
          · rintro _ ⟨rc4, minor_ty, ⟨⟩⟩ m1 hMT
            dsimp only [afterMinorTy, v2IndBuildMinorFinish] at hMT
            refine wp_v2DecOpt hsub hMT fun m2 h2 => wp_v2DecOpt hsub h2 fun m3 h3 =>
              wp_v2Add <| wp_v2Call hsub h3 fun _ m4 h4 =>
                wp_v2Add <| wp_v2Call hsub h4 fun _ m5 h5 =>
                  wp_v2Rd64_off h5 fun oldH h6 => wp_v2Wr64_off h6 fun _ h7 =>
                    wp_v2Wr64_off h7 fun m6 h8 => wp_v2Call hsub h8 fun _ m7 h9 =>
                      wp_v2Ne32 (fun hrn => by
                          have hrn' : rc4 ≠ 0#32 := hrn; rw [ite_eq_left hrn'] at h9
                          exact wp_v2DecOpt hsub h9 fun _ h10 => wp_v2Wr32_off h10 fun _ hQ => hQ)
                        fun hr0 => ?_
            have hr0' : rc4 = 0#32 := hr0; rw [ite_eq_right (Classical.not_not.mpr hr0')] at h9
            refine wp_v2Rd64_off h9 fun pool h10 => wp_v2Rd64_off h10 fun inm h11 =>
              wp_v2Call1 hsub h11 fun anon m8 h12 => wp_v2Call1 hsub h12 fun mnm m9 hmnm =>
                wp_v2Eq64 (fun hm0 => by
                    have hm0' : mnm = 0#64 := hm0; rw [ite_eq_left hm0'] at hmnm
                    exact wp_v2Call hsub hmnm fun _ _ h13 => wp_v2Wr32_off h13 fun _ hQ => hQ)
                  fun hmn => ?_
            have hmn' : mnm ≠ 0#64 := hmn; rw [ite_eq_right hmn'] at hmnm
            refine wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub hmnm fun mfv m10 h13 =>
              wp_v2Call hsub h13 fun _ m11 h14 => wp_v2Call hsub h14 fun _ m12 hmfv =>
                wp_v2Eq64 (fun hf0 => by
                    have hf0' : mfv = 0#64 := hf0; rw [ite_eq_left hf0'] at hmfv
                    exact wp_v2Wr32_off hmfv fun _ hQ => hQ) fun hfn => by
                  have hfn' : mfv ≠ 0#64 := hfn; rw [ite_eq_right hfn'] at hmfv; exact hmfv
          · intro _ hAMT
            refine wp_v2Eq32 (fun hr0 => ?_) fun hrn => by
              have hrn' : rc3 ≠ 0#32 := hrn; rw [ite_eq_right hrn'] at hTail
              exact hAMT (rc3, 0#64, ()) mT hTail
            have hr0' : rc3 = 0#32 := hr0; rw [ite_eq_left hr0'] at hTail
            refine wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub hTail fun mt1 m1 hmt1 =>
              wp_join_group (ts := [i32, i64]) (fun r m3 => afterMinorTy r.2.1 r.1 m3)
                (by rintro _ ⟨rc4, mt, ⟨⟩⟩ m3 h; exact hAMT (rc4, mt, ()) m3 h) fun _ hAMT2 =>
              wp_v2Eq64 (fun h10 => by
                  have h10' : mt1 = 0#64 := h10; rw [ite_eq_left h10'] at hmt1
                  exact hAMT2 (15#32, 0#64, ()) m1 hmt1) fun h1n => ?_
            have h1n' : mt1 ≠ 0#64 := h1n; rw [ite_eq_right h1n'] at hmt1
            refine wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub hmt1 fun mty m2 h2 =>
              wp_v2Call hsub h2 fun _ m3 hmty =>
                wp_join_group (ts := [i32]) (fun r m3' => afterMinorTy mty r.1 m3')
                  (by rintro _ ⟨rc4, ⟨⟩⟩ m3' h; exact hAMT2 (rc4, mty, ()) m3' h) fun _ hAMT3 =>
                  wp_v2Eq64 (fun hm0 => by
                      have hm0' : mty = 0#64 := hm0; rw [ite_eq_left hm0'] at hmty
                      exact hAMT3 (15#32, ()) m3 hmty) fun hmn => by
                    have hmn' : mty ≠ 0#64 := hmn; rw [ite_eq_right hmn'] at hmty
                    exact hr0'.symm ▸ hAMT3 (0#32, ()) m3 hmty
        · intro _ hIhDone
          refine wp_loop_group (ts := [i64, i32, i64])
            (fun k' xs ml => v2IndBuildMinorIhLoop Γc st rt ih_str n_u onTail k'
              xs.2.2.1 xs.1 xs.2.1 ml)
            ?_ (fun _ hJ => hJ kih (0#64, rc2, 0#64, ()) mC hkih)
          intro _ k' ⟨n_v, rcL, ui, ⟨⟩⟩ ml ihI hIL
          have hIStep := v2IndBuildMinorIhLoop_step hIL
          refine wp_v2Ult64 (fun hltu => ?_) fun hgeu => by
            rcases hIStep with ⟨_, _, hbad, _, _⟩ | ⟨_, hD⟩
            · have hgeu' : ui.ult n_u = false := hgeu; rw [hbad] at hgeu'; cases hgeu'
            · exact hIhDone (n_v, rcL, ui, ()) ml hD
          refine wp_v2Eq32 (fun hr0 => ?_) fun hrn => by
            rcases hIStep with ⟨_, _, _, hbad, _⟩ | ⟨_, hD⟩
            · exact (hrn hbad).elim
            · exact hIhDone (n_v, rcL, ui, ()) ml hD
          rcases hIStep with ⟨k'', hlt'', _, _, hBody⟩ | ⟨hbad, _⟩
          · refine wp_v2Rd64_arr hBody fun u_i h1 => wp_v2Call1 hsub h1 fun u_inf m1 huinf =>
              wp_v2Eq64 (fun hu0 => by
                  have hu0' : u_inf = 0#64 := hu0; rw [ite_eq_left hu0'] at huinf
                  exact wp_v2Rd32_off huinf fun te hte => hIhDone (n_v, te, ui, ()) m1 hte)
                fun hun => ?_
            have hun' : u_inf ≠ 0#64 := hun; rw [ite_eq_right hun'] at huinf
            refine wp_v2Call1 hsub huinf fun u_ty0 m2 h2 => wp_v2Call hsub h2 fun _ m3 huty =>
              wp_v2Eq64 (fun ht0 => by
                  have ht0' : u_ty0 = 0#64 := ht0; rw [ite_eq_left ht0'] at huty
                  exact wp_v2Rd32_off huty fun te hte => hIhDone (n_v, te, ui, ()) m3 hte)
                fun htn => ?_
            have htn' : u_ty0 ≠ 0#64 := htn; rw [ite_eq_right htn'] at huty
            refine wp_v2Rd64_off huty fun xs_h h3 => wp_v2Rd64_off h3 fun xs_num h4 =>
              wp_v2Call0 hsub h4 fun m4 ⟨kxs, hkxs⟩ => ?_
            let onNext := fun n_v' rc' =>
              v2IndBuildMinorIhLoop Γc st rt ih_str n_u onTail k'' (ui + 1#64) n_v' rc'
            let onAfterXs := v2IndBuildMinorIhAfterXs Γc st rt ih_str u_i xs_h xs_num n_v
              onNext onTail
            refine wp_join_group (ts := [i32, i64, i64])
              (fun r m5' => onAfterXs r.2.1 r.2.2.1 r.1 m5') ?_ ?_
            · rintro _ ⟨rcX, u_ty, n_xs, ⟨⟩⟩ m5' hAX
              dsimp only [onAfterXs, v2IndBuildMinorIhAfterXs] at hAX
              let afterCln := v2IndBuildMinorIhCln Γc st rt ih_str u_i xs_h xs_num n_v u_ty n_xs
                onNext onTail
              let afterVal := v2IndBuildMinorIhVal Γc st rt u_i n_xs afterCln
              refine wp_join_group (ts := [i32]) (fun r mV' => afterVal r.1 mV') ?_ ?_
              · rintro _ ⟨rcV, ⟨⟩⟩ mV' hV'
                refine wp_join_group (ts := [i32, i64]) (fun r mCl => afterCln r.2.1 r.1 mCl) ?_ ?_
                · rintro _ ⟨rcY, vi_ty, ⟨⟩⟩ mCl hCl
                  dsimp only [afterCln, v2IndBuildMinorIhCln] at hCl
                  refine wp_v2DecOpt hsub hCl fun mC1 h1' =>
                    wp_v2Add <| wp_v2Call hsub h1' fun _ mC2 h2' =>
                      wp_v2Rd64_off h2' fun oldXh h3' => wp_v2Wr64_off h3' fun _ h4' =>
                        wp_v2Wr64_off h4' fun mC3 h5' => wp_v2Call hsub h5' fun _ mC4 h6' =>
                          wp_join_group (ts := [i64, i32]) (fun r mN => onNext r.1 r.2.1 mN)
                            (by rintro _ ⟨nv', rcN, ⟨⟩⟩ mN hN
                                exact wp_v2Add <| ihI k'' (nv', rcN, ui + 1#64, ()) mN hlt'' hN)
                            fun _ hJN => wp_v2Eq32 (fun hy0 => ?_) (fun hyn => by
                                have hyn' : rcY ≠ 0#32 := hyn; rw [ite_eq_right hyn'] at h6'
                                exact hJN (n_v, rcY, ()) mC4 h6')
                  have hy0' : rcY = 0#32 := hy0; rw [ite_eq_left hy0'] at h6'
                  refine wp_v2Add <| wp_v2Call1 hsub h6' fun uid mC5 h7' =>
                    wp_v2Call1 hsub h7' fun udecl mC6 h8' =>
                      wp_v2Call1 hsub h8' fun unm mC7 h9' =>
                        wp_v2Call1 hsub h9' fun vnm mC8 hvnm =>
                          wp_v2Eq64 (fun hv0 => by
                              have hv0' : vnm = 0#64 := hv0; rw [ite_eq_left hv0'] at hvnm
                              exact wp_v2Call hsub hvnm fun _ mC9 hT =>
                                hIhDone (n_v, 15#32, ui, ()) mC9 hT) fun hvn => ?_
                  have hvn' : vnm ≠ 0#64 := hvn; rw [ite_eq_right hvn'] at hvnm
                  refine wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub hvnm fun vi mC9 h10' =>
                    wp_v2Call hsub h10' fun _ mC10 h11' =>
                      wp_v2Call hsub h11' fun _ mC11 hvi =>
                        wp_v2Eq64 (fun hi0 => by
                            have hi0' : vi = 0#64 := hi0; rw [ite_eq_left hi0'] at hvi
                            exact hIhDone (n_v, 15#32, ui, ()) mC11 hvi) fun hin => by
                          have hin' : vi ≠ 0#64 := hin; rw [ite_eq_right hin'] at hvi
                          exact wp_v2Wr64_arr hvi fun mC12 h12' => wp_v2Add <|
                            hy0'.symm ▸ hJN (n_v + 1#64, 0#32, ()) mC12 h12'
                · intro _ hACln
                  dsimp only [afterVal, v2IndBuildMinorIhVal] at hV'
                  refine wp_v2Eq32 (fun hv0 => ?_) fun hvn => by
                    have hvn' : rcV ≠ 0#32 := hvn; rw [ite_eq_right hvn'] at hV'
                    exact hACln (rcV, 0#64, ()) mV' hV'
                  have hv0' : rcV = 0#32 := hv0; rw [ite_eq_left hv0'] at hV'
                  refine wp_v2Rd64_off hV' fun mC0 h1' => wp_v2Call0 hsub h1' fun mV1 h2' =>
                    wp_v2Rd64_off h2' fun mC1 h3' => wp_v2Rd64_off h3' fun ni h4' =>
                      wp_v2Add <| wp_v2Call1 hsub h4' fun uc0 mV2 h5' =>
                        wp_v2Call0 hsub h5' fun mV3 h6' =>
                          wp_v2Add <| wp_v2Call1 hsub h6' fun ua mV4 h7' => ?_
                  let onUc2 : BitVec 64 → Mem 64 → Prop := fun uc2 mV5 =>
                    if uc2 = 0#64 then v2IndDecHalves Γc rt uc0 ua (afterCln 0#64 15#32) mV5
                    else v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
                      (rt, st + 168#64, n_xs, st + 4144#64, uc2, 0#32, ()) (fun vi_ty mV6 =>
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, uc2, ()) (fun _ mV7 =>
                          afterCln vi_ty (if vi_ty = 0#64 then 15#32 else 0#32) mV7) mV6) mV5
                  refine wp_join_group (ts := [i64]) (fun r mV5 => onUc2 r.1 mV5) ?_ ?_
                  · rintro _ ⟨uc2, ⟨⟩⟩ mV5 huc2
                    dsimp only [onUc2] at huc2
                    refine wp_join_group (ts := [i32, i64]) (fun r m' => afterCln r.2.1 r.1 m')
                      (by rintro _ ⟨rcY, vt, ⟨⟩⟩ m' h; exact hACln (rcY, vt, ()) m' h) fun _ hAC2 =>
                      wp_v2Eq64 (fun hu0 => by
                          have hu0' : uc2 = 0#64 := hu0; rw [ite_eq_left hu0'] at huc2
                          exact wp_v2DecHalves hsub huc2 fun mV7 hc =>
                            hAC2 (15#32, 0#64, ()) mV7 hc)
                        fun hun => ?_
                    have hun' : uc2 ≠ 0#64 := hun; rw [ite_eq_right hun'] at huc2
                    refine wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub huc2 fun vi_ty mV6 h8' =>
                      wp_v2Call hsub h8' fun _ mV7 hvi =>
                        wp_join_group (ts := [i32]) (fun r m' => afterCln vi_ty r.1 m')
                          (by rintro _ ⟨rcY, ⟨⟩⟩ m' h; exact hAC2 (rcY, vi_ty, ()) m' h)
                          fun _ hAC3 => wp_v2Eq64 (fun hv0' => by
                              have hv0'' : vi_ty = 0#64 := hv0'; rw [ite_eq_left hv0''] at hvi
                              exact hAC3 (15#32, ()) mV7 hvi) fun hvn' => by
                            have hvn'' : vi_ty ≠ 0#64 := hvn'; rw [ite_eq_right hvn''] at hvi
                            exact hv0'.symm ▸ hAC3 (0#32, ()) mV7 hvi
                  · intro _ hUc2
                    exact wp_v2Ne64 (fun huc => wp_v2Ne64 (fun hua => by
                          have hboth : uc0 ≠ 0#64 ∧ ua ≠ 0#64 := ⟨huc, hua⟩
                          rw [ite_eq_left hboth] at h7'
                          exact wp_v2Call1 hsub h7' fun uc2 mV5 huc2 => hUc2 (uc2, ()) mV5 huc2)
                        (fun hua0 => by
                          have hnb : ¬ (uc0 ≠ 0#64 ∧ ua ≠ 0#64) := fun h => h.2 hua0
                          rw [ite_eq_right hnb] at h7'; exact hUc2 (0#64, ()) mV4 h7'))
                      (fun huc0 => by
                        have hnb : ¬ (uc0 ≠ 0#64 ∧ ua ≠ 0#64) := fun h => h.1 huc0
                        rw [ite_eq_right hnb] at h7'; exact hUc2 (0#64, ()) mV4 h7')
              · intro _ hAVal
                refine wp_v2Eq32 (fun hx0 => ?_) fun hxn => by
                  have hxn' : rcX ≠ 0#32 := hxn; rw [ite_eq_right hxn'] at hAX
                  exact hAVal (rcX, ()) m5' hAX
                have hx0' : rcX = 0#32 := hx0; rw [ite_eq_left hx0'] at hAX
                refine wp_v2Add <| wp_v2Call1 hsub hAX fun uv m1' huv =>
                  wp_join_group (ts := [i32]) (fun r m' => afterVal r.1 m')
                    (by rintro _ ⟨v, ⟨⟩⟩ m' h; exact hAVal (v, ()) m' h) fun _ hAVal2 =>
                  wp_v2Ne32 (fun hun => by
                      have hun' : uv ≠ 1#32 := hun; rw [ite_eq_left hun'] at huv
                      exact wp_join_group (ts := [i32])
                        (fun r m' => r.1 = (if uv = 2#32 then 15#32 else 13#32) ∧ m' = m1')
                        (by rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hAVal2 (_, ()) _ huv)
                        fun _ hJ => wp_v2Eq32 (fun h2 => by
                              have h2' : uv = 2#32 := h2
                              exact hJ (15#32, ()) m1' ⟨by simp [h2'], rfl⟩)
                          (fun h2n => by
                              have h2n' : uv ≠ 2#32 := h2n
                              exact hJ (13#32, ()) m1' ⟨by simp [h2n'], rfl⟩))
                    (fun hu1 => by
                      have hu1' : uv = 1#32 := hu1
                      rw [ite_eq_right (Classical.not_not.mpr hu1')] at huv
                      exact hx0'.symm ▸ hAVal2 (0#32, ()) m1' huv)
            · intro _ hXsDone
              refine wp_loop_group (ts := [i64, i64])
                (fun kx' xs mx => v2IndBuildXsLoop Γc st rt onAfterXs kx' xs.1 xs.2.1 mx)
                ?_ (fun _ hJ => hJ kxs (u_ty0, 0#64, ()) m4 hkxs)
              intro _ kx' ⟨u_ty, n_xs, ⟨⟩⟩ mx ihx hXL
              refine wp_v2Call1 hsub (v2IndBuildXsLoop_step hXL) fun tag m1' htag =>
                wp_v2Eq32 (fun ht7 => ?_) fun htn => by
                  have htn' : tag ≠ 7#32 := htn
                  rcases htag with ⟨_, hA⟩ | ⟨_, _, h7, _⟩
                  · exact hr0.symm ▸ hXsDone (0#32, u_ty, n_xs, ()) m1' hA
                  · exact (htn' h7).elim
              have ht7' : tag = 7#32 := ht7
              rcases htag with ⟨hbad, _⟩ | ⟨kx'', hlt'', _, hXBody⟩
              · exact (hbad ht7').elim
              refine wp_v2Eq32 (fun _ => ?_) (fun h0n => (h0n hr0).elim)
              refine wp_v2Uge64 (fun hge => by
                  have hge' : n_xs.ult 32#64 = false := hge; rw [ite_eq_left hge'] at hXBody
                  exact hXsDone (13#32, u_ty, n_xs, ()) m1' hXBody) fun hlt32 => ?_
              have hlt32' : n_xs.ult 32#64 = true := hlt32
              rw [ite_eq_right (by simp [hlt32'])] at hXBody
              refine wp_v2Call1 hsub hXBody fun xfv m2' hxfv =>
                wp_v2Eq64 (fun hx0 => by
                    have hx0' : xfv = 0#64 := hx0; rw [ite_eq_left hx0'] at hxfv
                    exact hXsDone (15#32, u_ty, n_xs, ()) m2' hxfv) fun hxn => ?_
              have hxn' : xfv ≠ 0#64 := hxn; rw [ite_eq_right hxn'] at hxfv
              refine wp_v2Wr64_arr hxfv fun m3' h5' => wp_v2Add <|
                wp_v2Call1 hsub h5' fun bd m4' h6' => wp_v2Call1 hsub h6' fun inst m5' h7' =>
                  wp_v2Call hsub h7' fun _ m6' hinst =>
                    wp_v2Eq64 (fun hi0 => by
                        have hi0' : inst = 0#64 := hi0; rw [ite_eq_left hi0'] at hinst
                        exact hXsDone (15#32, 0#64, n_xs + 1#64, ()) m6' hinst) fun hin => ?_
              have hin' : inst ≠ 0#64 := hin; rw [ite_eq_right hin'] at hinst
              refine wp_v2Call1 hsub hinst fun u2 m7' h8' => wp_v2Call hsub h8' fun _ m8' hu2 =>
                wp_v2Eq64 (fun hu0 => by
                    have hu0' : u2 = 0#64 := hu0; rw [ite_eq_left hu0'] at hu2
                    exact wp_v2Rd32_off hu2 fun te hte =>
                      hu0'.symm ▸ hXsDone (te, 0#64, n_xs + 1#64, ()) m8' hte) fun hun => by
                  have hun' : u2 ≠ 0#64 := hun; rw [ite_eq_right hun'] at hu2
                  exact ihx kx'' (u2, n_xs + 1#64, ()) m8' hlt'' hu2
          · exact (hbad ⟨hltu, hr0⟩).elim
      · intro _ hACApp
        dsimp only [afterVid, v2IndBuildMinorAfterVid] at hV
        refine wp_v2Eq32 (fun hr0 => ?_) fun hrn => by
          have hrn' : rc1 ≠ 0#32 := hrn; rw [ite_eq_right hrn'] at hV
          exact hACApp (rc1, 0#64, ()) mV hV
        have hr0' : rc1 = 0#32 := hr0; rw [ite_eq_left hr0'] at hV
        refine wp_v2Rd64_off hV fun mC0 h1 => wp_v2Call0 hsub h1 fun mV1 h2 =>
          wp_v2Rd64_off h2 fun mC1 h3 => wp_v2Rd64_off h3 fun ni h4 =>
            wp_v2Add <| wp_v2Call1 hsub h4 fun ca0 mV2 h5 =>
              wp_v2Call0 hsub h5 fun mV3 h6 => wp_v2Rd64_off h6 fun lvls1 h7 =>
                wp_v2Call0 hsub h7 fun mV4 h8 => wp_v2Rd64_off h8 fun lvls2 h9 =>
                  wp_v2Call1 hsub h9 fun in0 mV5 hin0 => ?_
        let onIntro : BitVec 64 → Mem 64 → Prop := fun intro mV7 =>
          if ca0 = 0#64 ∨ intro = 0#64 then
            v2IndDecOpt Γc rt ca0 (v2IndDecOpt Γc rt intro (afterCApp 0#64 15#32)) mV7
          else v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, intro, ())
            (fun cap mV8 => afterCApp cap (if cap = 0#64 then 15#32 else 0#32) mV8) mV7
        let onIn1 : BitVec 64 → Mem 64 → Prop := fun in1 mV6 =>
          if in1 ≠ 0#64 then v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
            (rt, in1, n_bu, st + 2608#64, ()) onIntro mV6 else onIntro 0#64 mV6
        refine wp_join_group (ts := [i64]) (fun r mV6 => onIn1 r.1 mV6) ?_ ?_
        · rintro _ ⟨in1, ⟨⟩⟩ mV6 hin1
          refine wp_join_group (ts := [i64]) (fun r mV7 => onIntro r.1 mV7) ?_ ?_
          · rintro _ ⟨intro, ⟨⟩⟩ mV7 hintro
            dsimp only [onIntro] at hintro
            refine wp_join_group (ts := [i32, i64]) (fun r m' => afterCApp r.2.1 r.1 m')
              (by rintro _ ⟨rc2, cap, ⟨⟩⟩ m' h; exact hACApp (rc2, cap, ()) m' h) fun _ hAC2 =>
              wp_join_group (ts := [])
                (fun _ mV7a => v2IndDecOpt Γc rt ca0
                  (v2IndDecOpt Γc rt intro (afterCApp 0#64 15#32)) mV7a)
                (by rintro _ ⟨⟩ mV7a hOom
                    exact wp_v2DecOpt hsub hOom fun mV7b hO2 =>
                      wp_v2DecOpt hsub hO2 fun mV7c hAC => hAC2 (15#32, 0#64, ()) mV7c hAC)
                fun _ hOr => wp_v2Eq64 (fun hc0 => by
                    have hc0' : ca0 = 0#64 := hc0
                    rw [ite_eq_left (Or.inl hc0')] at hintro; exact hOr () mV7 hintro)
                  fun hcn => wp_v2Eq64 (fun hi0 => by
                      have hi0' : intro = 0#64 := hi0
                      rw [ite_eq_left (Or.inr hi0')] at hintro; exact hOr () mV7 hintro)
                    fun hin => by
                      have hnb : ¬ (ca0 = 0#64 ∨ intro = 0#64) := fun h => h.elim hcn hin
                      rw [ite_eq_right hnb] at hintro
                      exact wp_v2Call1 hsub hintro fun cap mV8 hcap =>
                        wp_join_group (ts := [i32]) (fun r m' => afterCApp cap r.1 m')
                          (by rintro _ ⟨rc2, ⟨⟩⟩ m' h; exact hAC2 (rc2, cap, ()) m' h)
                          fun _ hAC3 => wp_v2Eq64 (fun hp0 => by
                              have hp0' : cap = 0#64 := hp0; rw [ite_eq_left hp0'] at hcap
                              exact hAC3 (15#32, ()) mV8 hcap) fun hpn => by
                            have hpn' : cap ≠ 0#64 := hpn; rw [ite_eq_right hpn'] at hcap
                            exact hr0'.symm ▸ hAC3 (0#32, ()) mV8 hcap
          · intro _ hIntro
            exact wp_v2Ne64 (fun h1n => by
                have h1n' : in1 ≠ 0#64 := h1n; dsimp only [onIn1] at hin1
                rw [ite_eq_left h1n'] at hin1
                exact wp_v2Add <| wp_v2Call1 hsub hin1 fun intro mV7 hi =>
                  hIntro (intro, ()) mV7 hi)
              (fun h10 => by
                have h10' : in1 = 0#64 := h10; dsimp only [onIn1] at hin1
                rw [ite_eq_right (Classical.not_not.mpr h10')] at hin1
                exact hIntro (0#64, ()) mV6 hin1)
        · intro _ hIn1
          exact wp_v2Ne64 (fun h0n => by
              have h0n' : in0 ≠ 0#64 := h0n; rw [ite_eq_left h0n'] at hin0
              exact wp_v2Rd64_off hin0 fun np h10 => wp_v2Add <|
                wp_v2Call1 hsub h10 fun in1 mV6 hi1 => hIn1 (in1, ()) mV6 hi1)
            (fun h00 => by
              have h00' : in0 = 0#64 := h00; rw [ite_eq_right (Classical.not_not.mpr h00')] at hin0
              exact hIn1 (0#64, ()) mV5 hin0)
    · intro _ hAVid
      refine wp_v2Eq32 (fun hr0 => ?_) fun hrn => by
        have hrn' : rc0 ≠ 0#32 := hrn; rw [ite_eq_right hrn'] at hAT
        exact hAVid (rc0, ()) m5 hAT
      have hr0' : rc0 = 0#32 := hr0; rw [ite_eq_left hr0'] at hAT
      refine wp_v2Add <| wp_v2Call1 hsub hAT fun vid m1 hvid =>
        wp_join_group (ts := [i32]) (fun r m' => afterVid r.1 m')
          (by rintro _ ⟨v, ⟨⟩⟩ m' h; exact hAVid (v, ()) m' h) fun _ hAVid2 =>
        wp_v2Ne32 (fun hvn => by
            have hvn' : vid ≠ 1#32 := hvn; rw [ite_eq_left hvn'] at hvid
            exact wp_join_group (ts := [i32])
              (fun r m' => r.1 = (if vid = 2#32 then 15#32 else 13#32) ∧ m' = m1)
              (by rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hAVid2 (_, ()) _ hvid)
              fun _ hJ => wp_v2Eq32 (fun h2 => by
                    have h2' : vid = 2#32 := h2; exact hJ (15#32, ()) m1 ⟨by simp [h2'], rfl⟩)
                (fun h2n => by
                    have h2n' : vid ≠ 2#32 := h2n; exact hJ (13#32, ()) m1 ⟨by simp [h2n'], rfl⟩))
          (fun hv1 => by
            have hv1' : vid = 1#32 := hv1; rw [ite_eq_right (Classical.not_not.mpr hv1')] at hvid
            exact hr0'.symm ▸ hAVid2 (0#32, ()) m1 hvid)
  · intro _ hTeleDone
    refine wp_loop_group (ts := [i64, i64, i64, i64])
      (fun kt' xs ml => v2IndBuildTeleLoop Γc st rt onAfterTele kt'
        xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 ml)
      ?_ (fun _ hJ => hJ kt (cur0, 0#64, 0#64, 0#64, ()) m4 hkt)
    intro _ kt' ⟨cur, n_bu, n_u, i, ⟨⟩⟩ ml iht hTL
    refine wp_v2Call1 hsub (v2IndBuildTeleLoop_step hTL) fun tag m1 htag =>
      wp_v2Eq32 (fun ht7 => ?_) fun htn => by
        have htn' : tag ≠ 7#32 := htn
        rcases htag with ⟨_, hA⟩ | ⟨_, _, h7, _⟩
        · exact hTeleDone (cur, n_bu, n_u, i, 0#32, ()) m1 hA
        · exact (htn' h7).elim
    have ht7' : tag = 7#32 := ht7
    rcases htag with ⟨hbad, _⟩ | ⟨kt'', hlt'', _, hTBody⟩
    · exact (hbad ht7').elim
    refine wp_v2Eq32 (fun _ => ?_) (fun h0n => (h0n rfl).elim)
    refine wp_join_group (ts := [i64, i64, i64, i32])
      (fun r mN => v2IndBuildTeleLoop Γc st rt onAfterTele kt'' r.1 r.2.1 r.2.2.1 (i + 1#64) mN)
      ?_ ?_
    · rintro _ ⟨curN, nbuN, nuN, _, ⟨⟩⟩ mN hN
      exact wp_v2Add <| iht kt'' (curN, nbuN, nuN, i + 1#64, ()) mN hlt'' hN
    · intro _ hNext
      refine wp_v2Rd64_off hTBody fun np hnp => wp_v2Ult64 (fun hltp => ?_) fun hgep => ?_
      · have hltp' : i.ult np = true := hltp; rw [ite_eq_left hltp'] at hnp
        refine wp_v2Call1 hsub hnp fun bd m3 h3 => wp_v2Rd64_arr h3 fun pi h4 =>
          wp_v2Call1 hsub h4 fun nxt m5 h5 => wp_v2Call hsub h5 fun _ m6 hnxt =>
            wp_v2Eq64 (fun hn0 => by
                have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at hnxt
                exact hTeleDone (0#64, n_bu, n_u, i, 15#32, ()) m6 hnxt) fun hnn => by
              have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at hnxt
              exact hNext (nxt, n_bu, n_u, 0#32, ()) m6 hnxt
      · have hgep' : i.ult np = false := hgep; rw [ite_eq_right (by simp [hgep'])] at hnp
        refine wp_v2Call1 hsub hnp fun loc m3 hloc =>
          wp_v2Eq64 (fun hl0 => by
              have hl0' : loc = 0#64 := hl0; rw [ite_eq_left hl0'] at hloc
              exact hTeleDone (cur, n_bu, n_u, i, 15#32, ()) m3 hloc) fun hln => ?_
        have hln' : loc ≠ 0#64 := hln; rw [ite_eq_right hln'] at hloc
        refine wp_v2Wr64_arr hloc fun m4 h4 => wp_v2Add <|
          wp_v2Call1 hsub h4 fun dom m5 h5 => wp_v2Call1 hsub h5 fun isr m6 h6 => ?_
        rcases h6 with ⟨te, R, hm, hte⟩
        refine wp_v2Add <| wp_load_cell (by decide) hm <|
          wp_v2Ne32 (fun hten => by
              have hten' : te ≠ 0#32 := hten; rw [ite_eq_left hten'] at hte
              exact wp_v2Add <| wp_load_cell (by decide) hm <|
                hTeleDone (cur, n_bu + 1#64, n_u, i, te, ()) m6 hte) fun hte0 => ?_
        have hte0' : te = 0#32 := hte0; rw [ite_eq_right (Classical.not_not.mpr hte0')] at hte
        let afterRec : BitVec 64 → Mem 64 → Prop := fun n_u' m8 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m9 =>
            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ()) (fun nxt m10 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m11 =>
                if nxt = 0#64 then onAfterTele 0#64 (n_bu + 1#64) n_u' 15#32 m11
                else v2IndBuildTeleLoop Γc st rt onAfterTele kt'' nxt (n_bu + 1#64) n_u'
                  (i + 1#64) m11) m10) m9) m8
        refine wp_join_group (ts := [i64]) (fun r m8 => afterRec r.1 m8) ?_ ?_
        · rintro _ ⟨n_u', ⟨⟩⟩ m8 hAR
          refine wp_v2Call1 hsub hAR fun bd m9 h9 => wp_v2Call1 hsub h9 fun nxt m10 h10 =>
            wp_v2Call hsub h10 fun _ m11 hnxt =>
              wp_v2Eq64 (fun hn0 => by
                  have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at hnxt
                  exact hTeleDone (0#64, n_bu + 1#64, n_u', i, 15#32, ()) m11 hnxt) fun hnn => by
                have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at hnxt
                exact hNext (nxt, n_bu + 1#64, n_u', 0#32, ()) m11 hnxt
        · intro _ hAR
          exact wp_v2Ne32 (fun hir => by
              have hir' : isr ≠ 0#32 := hir; rw [ite_eq_left hir'] at hte
              exact wp_v2Wr64_arr hte fun m8 h8 => wp_v2Add <| hAR (n_u + 1#64, ()) m8 h8)
            (fun hir0 => by
              have hir0' : isr = 0#32 := hir0
              rw [ite_eq_right (Classical.not_not.mpr hir0')] at hte; exact hAR (n_u, ()) m6 hte)

section
/-- Function `29/32`: `lk_v2_ind_build_rule` WP (zero-grind direct stepper). -/
public theorem lk_v2_ind_build_rule_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndBuildRuleSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_build_rule.body xs m Q X := by
  dsimp [lk_v2_ind_build_rule]; rintro ⟨st, cnstr, cidx, rec_lvls, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_build_rule_body; dsimp only [v2IndBuildRuleSpec] at h
  refine wp_v2Rd64 h fun rt h0 => wp_v2Wr32_off h0 fun m0 h1 =>
    wp_v2Call1 hsub h1 fun cnm m1 h2 => wp_v2Rd64_off h2 fun saved_h h3 =>
      wp_v2Rd64_off h3 fun saved_n h4 => wp_v2Call0 hsub h4 fun m2 h5 =>
        wp_v2Call1 hsub h5 fun cur0 m3 h6 => wp_v2Call0 hsub h6 fun m4 ⟨kt, hkt⟩ => ?_
  let onAfterTele : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop :=
    fun cur n_bu n_u rc0 m5 =>
      ∃ kih, v2IndBuildRuleIhLoop Γc st rt rec_lvls n_u
        (v2IndBuildRuleTail Γc st rt cnm cidx saved_h saved_n cur n_bu Q) kih 0#64 0#64 rc0 m5
  refine wp_join_group (ts := [i64, i64, i64, i64, i32])
    (fun r m5 => onAfterTele r.1 r.2.1 r.2.2.1 r.2.2.2.2.1 m5) ?_ ?_
  · rintro _ ⟨cur, n_bu, n_u, _, rc0, ⟨⟩⟩ m5 ⟨kih, hkih⟩
    let onTail := v2IndBuildRuleTail Γc st rt cnm cidx saved_h saved_n cur n_bu Q
    refine wp_join_group (ts := [i64, i32, i64]) (fun r mT => onTail r.1 r.2.1 mT) ?_ ?_
    · rintro _ ⟨n_v, rc3, _, ⟨⟩⟩ mT hTail
      dsimp only [onTail, v2IndBuildRuleTail] at hTail
      let afterRhs := v2IndBuildRuleFinish Γc st rt cnm saved_h saved_n cur n_bu n_v Q
      refine wp_join_group (ts := [i32, i64]) (fun r m1 => afterRhs r.2.1 r.1 m1) ?_ ?_
      · rintro _ ⟨rc4, rhs, ⟨⟩⟩ m1 hR
        dsimp only [afterRhs, v2IndBuildRuleFinish] at hR
        refine wp_v2DecOpt hsub hR fun m2 h2 => wp_v2Add <| wp_v2Call hsub h2 fun _ m3 h3 =>
          wp_v2Add <| wp_v2Call hsub h3 fun _ m4 h4 => wp_v2Rd64_off h4 fun oldH h5 =>
            wp_v2Wr64_off h5 fun _ h6 => wp_v2Wr64_off h6 fun m5 h7 =>
              wp_v2Call hsub h7 fun _ m6 h8 => wp_v2Ne32 (fun hrn => by
                  have hrn' : rc4 ≠ 0#32 := hrn; rw [ite_eq_left hrn'] at h8
                  exact wp_v2Wr32_off h8 fun _ hQ => hQ) fun hr0 => ?_
        have hr0' : rc4 = 0#32 := hr0; rw [ite_eq_right (Classical.not_not.mpr hr0')] at h8
        refine wp_v2Call0 hsub h8 fun m7 h9 => wp_v2Call1 hsub h9 fun bnbu m8 h10 =>
          wp_v2Call1 hsub h10 fun rule m9 hrule => wp_v2Eq64 (fun hr0' => by
              have hr0'' : rule = 0#64 := hr0'; rw [ite_eq_left hr0''] at hrule
              exact wp_v2Wr32_off hrule fun _ hQ => hQ) fun hrn' => by
            have hrn'' : rule ≠ 0#64 := hrn'; rw [ite_eq_right hrn''] at hrule; exact hrule
      · intro _ hARhs
        refine wp_v2Eq32 (fun hr0 => ?_) fun hrn => by
          have hrn' : rc3 ≠ 0#32 := hrn; rw [ite_eq_right hrn'] at hTail
          exact hARhs (rc3, 0#64, ()) mT hTail
        have hr0' : rc3 = 0#32 := hr0; rw [ite_eq_left hr0'] at hTail
        refine wp_v2Rd64_arr hTail fun mc1 h1 => wp_v2Call0 hsub h1 fun m1 h2 =>
          wp_v2Rd64_arr h2 fun mc2 h3 => wp_v2Add <| wp_v2Call1 hsub h3 fun e0 m2 he0 => ?_
        let onRhs : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun l3 rhs m11 =>
          v2IndDecOpt Γc rt l3 (fun m12 =>
            afterRhs rhs (if rhs = 0#64 then 15#32 else 0#32) m12) m11
        let onL3 : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun l2 l3 m9 =>
          v2IndDecOpt Γc rt l2 (fun m10 =>
            if l3 ≠ 0#64 then v2Rd64 (st + 48#64) (fun np =>
              v2Call1 Γc "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] i64
                (rt, st + 168#64, np, st + 272#64, l3, 0#32, ()) (onRhs l3)) m10
            else onRhs l3 0#64 m10) m9
        let onL2 : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun l1 l2 m6 =>
          v2IndDecOpt Γc rt l1 (fun m7 =>
            v2Rd64 (st + 240#64) (fun mC0 =>
              v2Wr64 (st + 264#64) mC0 (fun m8 =>
                if l2 ≠ 0#64 then
                  v2Call1 Γc "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] i64
                    (rt, st + 168#64, 1#64, st + 264#64, l2, 0#32, ()) (onL3 l2) m8
                else onL3 l2 0#64 m8)) m7) m6
        let onEa : BitVec 64 → Mem 64 → Prop := fun ea m3 =>
          if ea = 0#64 then afterRhs 0#64 15#32 m3
          else v2Call1 Γc "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] i64
            (rt, st + 168#64, n_bu, st + 2608#64, ea, 0#32, ()) (fun l1 m4 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ea, ()) (fun _ m5 =>
                if l1 ≠ 0#64 then v2Rd64 (st + 248#64) (fun nm =>
                  v2Call1 Γc "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] i64
                    (rt, st + 168#64, nm, st + 528#64, l1, 0#32, ()) (onL2 l1)) m5
                else onL2 l1 0#64 m5) m4) m3
        refine wp_join_group (ts := [i64]) (fun r m3 => onEa r.1 m3) ?_ ?_
        · rintro _ ⟨ea, ⟨⟩⟩ m3 hea
          dsimp only [onEa] at hea
          refine wp_join_group (ts := [i32, i64]) (fun r m' => afterRhs r.2.1 r.1 m')
            (by rintro _ ⟨rc4, rhs, ⟨⟩⟩ m' h; exact hARhs (rc4, rhs, ()) m' h) fun _ hAR2 =>
            wp_v2Eq64 (fun hea0 => by
                have hea0' : ea = 0#64 := hea0; rw [ite_eq_left hea0'] at hea
                exact hAR2 (15#32, 0#64, ()) m3 hea) fun hean => ?_
          have hean' : ea ≠ 0#64 := hean; rw [ite_eq_right hean'] at hea
          refine wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub hea fun l1 m4 h4 =>
            wp_v2Call hsub h4 fun _ m5 hl1 =>
              wp_join_group (ts := [i64]) (fun r m6 => onL2 l1 r.1 m6) ?_ ?_
          · rintro _ ⟨l2, ⟨⟩⟩ m6 hl2
            dsimp only [onL2] at hl2
            refine wp_v2DecOpt hsub hl2 fun m7 h7 => wp_v2Rd64_off h7 fun mC0 h8 =>
              wp_v2Wr64_off h8 fun m8 h9 =>
                wp_join_group (ts := [i64]) (fun r m9 => onL3 l2 r.1 m9) ?_ ?_
            · rintro _ ⟨l3, ⟨⟩⟩ m9 hl3
              dsimp only [onL3] at hl3
              refine wp_v2DecOpt hsub hl3 fun m10 h10 =>
                wp_join_group (ts := [i64]) (fun r m11 => onRhs l3 r.1 m11) ?_ ?_
              · rintro _ ⟨rhs, ⟨⟩⟩ m11 hrhs
                dsimp only [onRhs] at hrhs
                exact wp_v2DecOpt hsub hrhs fun m12 h12 =>
                  wp_join_group (ts := [i32]) (fun r m' => afterRhs rhs r.1 m')
                    (by rintro _ ⟨rc4, ⟨⟩⟩ m' h; exact hAR2 (rc4, rhs, ()) m' h) fun _ hAR3 =>
                    wp_v2Eq64 (fun hr0' => by
                        have hr0'' : rhs = 0#64 := hr0'; rw [ite_eq_left hr0''] at h12
                        exact hAR3 (15#32, ()) m12 h12) fun hrn' => by
                      have hrn'' : rhs ≠ 0#64 := hrn'; rw [ite_eq_right hrn''] at h12
                      exact hr0'.symm ▸ hAR3 (0#32, ()) m12 h12
              · intro _ hRhs
                exact wp_v2Ne64 (fun h3n => by
                    have h3n' : l3 ≠ 0#64 := h3n; rw [ite_eq_left h3n'] at h10
                    exact wp_v2Add <| wp_v2Rd64_off h10 fun np h11 => wp_v2Add <|
                      wp_v2Call1 hsub h11 fun rhs m11 hr => hRhs (rhs, ()) m11 hr)
                  (fun h30 => by
                    have h30' : l3 = 0#64 := h30
                    rw [ite_eq_right (Classical.not_not.mpr h30')] at h10
                    exact hRhs (0#64, ()) m10 h10)
            · intro _ hL3
              exact wp_v2Ne64 (fun h2n => by
                  have h2n' : l2 ≠ 0#64 := h2n; rw [ite_eq_left h2n'] at h9
                  exact wp_v2Add <| wp_v2Add <|
                    wp_v2Call1 hsub h9 fun l3 m9 hl3 => hL3 (l3, ()) m9 hl3)
                (fun h20 => by
                  have h20' : l2 = 0#64 := h20
                  rw [ite_eq_right (Classical.not_not.mpr h20')] at h9
                  exact hL3 (0#64, ()) m8 h9)
          · intro _ hL2
            exact wp_v2Ne64 (fun h1n => by
                have h1n' : l1 ≠ 0#64 := h1n; rw [ite_eq_left h1n'] at hl1
                exact wp_v2Add <| wp_v2Rd64_off hl1 fun nm h5 => wp_v2Add <|
                  wp_v2Call1 hsub h5 fun l2 m6 hl2 => hL2 (l2, ()) m6 hl2)
              (fun h10 => by
                have h10' : l1 = 0#64 := h10
                rw [ite_eq_right (Classical.not_not.mpr h10')] at hl1
                exact hL2 (0#64, ()) m5 hl1)
        · intro _ hEa
          exact wp_v2Ne64 (fun h0n => by
              have h0n' : e0 ≠ 0#64 := h0n; rw [ite_eq_left h0n'] at he0
              exact wp_v2Add <| wp_v2Call1 hsub he0 fun ea m3 hea => hEa (ea, ()) m3 hea)
            (fun h00 => by
              have h00' : e0 = 0#64 := h00; rw [ite_eq_right (Classical.not_not.mpr h00')] at he0
              exact hEa (0#64, ()) m2 he0)
    · intro _ hIhDone
      refine wp_loop_group (ts := [i64, i32, i64])
        (fun k' xs ml => v2IndBuildRuleIhLoop Γc st rt rec_lvls n_u onTail k'
          xs.2.2.1 xs.1 xs.2.1 ml)
        ?_ (fun _ hJ => hJ kih (0#64, rc0, 0#64, ()) m5 hkih)
      intro _ k' ⟨n_v, rcL, ui, ⟨⟩⟩ ml ihI hIL
      have hIStep := v2IndBuildRuleIhLoop_step hIL
      refine wp_v2Ult64 (fun hltu => ?_) fun hgeu => by
        rcases hIStep with ⟨_, _, hbad, _, _⟩ | ⟨_, hD⟩
        · have hgeu' : ui.ult n_u = false := hgeu; rw [hbad] at hgeu'; cases hgeu'
        · exact hIhDone (n_v, rcL, ui, ()) ml hD
      refine wp_v2Eq32 (fun hr0 => ?_) fun hrn => by
        rcases hIStep with ⟨_, _, _, hbad, _⟩ | ⟨_, hD⟩
        · exact (hrn hbad).elim
        · exact hIhDone (n_v, rcL, ui, ()) ml hD
      rcases hIStep with ⟨k'', hlt'', _, _, hBody⟩ | ⟨hbad, _⟩
      · refine wp_v2Rd64_arr hBody fun u_i h1 => wp_v2Call1 hsub h1 fun u_inf m1 huinf =>
          wp_v2Eq64 (fun hu0 => by
              have hu0' : u_inf = 0#64 := hu0; rw [ite_eq_left hu0'] at huinf
              exact wp_v2Rd32_off huinf fun te hte => hIhDone (n_v, te, ui, ()) m1 hte)
            fun hun => ?_
        have hun' : u_inf ≠ 0#64 := hun; rw [ite_eq_right hun'] at huinf
        refine wp_v2Call1 hsub huinf fun u_ty0 m2 h2 => wp_v2Call hsub h2 fun _ m3 huty =>
          wp_v2Eq64 (fun ht0 => by
              have ht0' : u_ty0 = 0#64 := ht0; rw [ite_eq_left ht0'] at huty
              exact wp_v2Rd32_off huty fun te hte => hIhDone (n_v, te, ui, ()) m3 hte)
            fun htn => ?_
        have htn' : u_ty0 ≠ 0#64 := htn; rw [ite_eq_right htn'] at huty
        refine wp_v2Rd64_off huty fun xs_h h3 => wp_v2Rd64_off h3 fun xs_num h4 =>
          wp_v2Call0 hsub h4 fun m4 ⟨kxs, hkxs⟩ => ?_
        let onNext := fun n_v' rc' =>
          v2IndBuildRuleIhLoop Γc st rt rec_lvls n_u onTail k'' (ui + 1#64) n_v' rc'
        let onAfterXs := v2IndBuildRuleIhAfterXs Γc st rt rec_lvls u_i xs_h xs_num n_v onNext
        refine wp_join_group (ts := [i32, i64, i64])
          (fun r m5' => onAfterXs r.2.1 r.2.2.1 r.1 m5') ?_ ?_
        · rintro _ ⟨rcX, u_ty, n_xs, ⟨⟩⟩ m5' hAX
          dsimp only [onAfterXs, v2IndBuildRuleIhAfterXs] at hAX
          let afterCln := v2IndBuildRuleIhCln Γc st rt xs_h xs_num n_v u_ty n_xs onNext
          let afterVal := v2IndBuildRuleIhVal Γc st rt rec_lvls u_i n_xs afterCln
          refine wp_join_group (ts := [i32]) (fun r mV' => afterVal r.1 mV') ?_ ?_
          · rintro _ ⟨rcV, ⟨⟩⟩ mV' hV'
            refine wp_join_group (ts := [i32, i64]) (fun r mCl => afterCln r.2.1 r.1 mCl) ?_ ?_
            · rintro _ ⟨rcY, v_lam, ⟨⟩⟩ mCl hCl
              dsimp only [afterCln, v2IndBuildRuleIhCln] at hCl
              refine wp_v2DecOpt hsub hCl fun mC1 h1' =>
                wp_v2Add <| wp_v2Call hsub h1' fun _ mC2 h2' =>
                  wp_v2Rd64_off h2' fun oldXh h3' => wp_v2Wr64_off h3' fun _ h4' =>
                    wp_v2Wr64_off h4' fun mC3 h5' => wp_v2Call hsub h5' fun _ mC4 h6' =>
                      wp_join_group (ts := [i64]) (fun r mN => onNext r.1 rcY mN)
                        (by rintro _ ⟨nv', ⟨⟩⟩ mN hN
                            exact wp_v2Add <| ihI k'' (nv', rcY, ui + 1#64, ()) mN hlt'' hN)
                        fun _ hJN => wp_v2Eq32 (fun hy0 => by
                            have hy0' : rcY = 0#32 := hy0; rw [ite_eq_left hy0'] at h6'
                            exact wp_v2Wr64_arr h6' fun mC5 h7' => wp_v2Add <|
                              hJN (n_v + 1#64, ()) mC5 (hy0'.symm ▸ h7')) (fun hyn => by
                            have hyn' : rcY ≠ 0#32 := hyn; rw [ite_eq_right hyn'] at h6'
                            exact hJN (n_v, ()) mC4 h6')
            · intro _ hACln
              dsimp only [afterVal, v2IndBuildRuleIhVal] at hV'
              refine wp_v2Eq32 (fun hv0 => ?_) fun hvn => by
                have hvn' : rcV ≠ 0#32 := hvn; rw [ite_eq_right hvn'] at hV'
                exact hACln (rcV, 0#64, ()) mV' hV'
              have hv0' : rcV = 0#32 := hv0; rw [ite_eq_left hv0'] at hV'
              refine wp_v2Rd64_off hV' fun rnm1 h1' => wp_v2Call0 hsub h1' fun mV1 h2' =>
                wp_v2Call0 hsub h2' fun mV2 h3' => wp_v2Rd64_off h3' fun rnm2 h4' =>
                  wp_v2Call1 hsub h4' fun r0 mV3 hr0' => ?_
              let onRf : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop := fun r4 ua rf mV10 =>
                if rf = 0#64 then v2IndDecHalves Γc rt r4 ua (afterCln 0#64 15#32) mV10
                else v2Call1 Γc "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] i64
                  (rt, st + 168#64, n_xs, st + 4144#64, rf, 0#32, ()) (fun v_lam mV11 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, rf, ()) (fun _ mV12 =>
                      afterCln v_lam (if v_lam = 0#64 then 15#32 else 0#32) mV12) mV11) mV10
              let onR4 : BitVec 64 → Mem 64 → Prop := fun r4 mV7 =>
                v2Call0 Γc "lk_inc" [i64] (u_i, ()) (fun mV8 =>
                  v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                    (rt, u_i, n_xs, st + 4144#64, ()) (fun ua mV9 =>
                      if r4 ≠ 0#64 ∧ ua ≠ 0#64 then
                        v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, r4, ua, ())
                          (onRf r4 ua) mV9
                      else onRf r4 ua 0#64 mV9) mV8) mV7
              let onR3 : BitVec 64 → Mem 64 → Prop := fun r3 mV6 =>
                if r3 ≠ 0#64 then v2Rd64 (st + 216#64) (fun ni =>
                  v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                    (rt, r3, ni, st + 2480#64, ()) onR4) mV6 else onR4 0#64 mV6
              let onR2 : BitVec 64 → Mem 64 → Prop := fun r2 mV5 =>
                if r2 ≠ 0#64 then v2Rd64 (st + 248#64) (fun nm =>
                  v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
                    (rt, r2, nm, st + 528#64, ()) onR3) mV5 else onR3 0#64 mV5
              let onR1 : BitVec 64 → Mem 64 → Prop := fun r1 mV4 =>
                if r1 ≠ 0#64 then v2Rd64 (st + 240#64) (fun mC0 =>
                  v2Call0 Γc "lk_inc" [i64] (mC0, ()) fun mV4a =>
                    v2Rd64 (st + 240#64) (fun mC1 =>
                      v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, r1, mC1, ()) onR2) mV4a)
                  mV4 else onR2 0#64 mV4
              refine wp_join_group (ts := [i64]) (fun r mV4 => onR1 r.1 mV4) ?_ ?_
              · rintro _ ⟨r1, ⟨⟩⟩ mV4 hr1
                refine wp_join_group (ts := [i64]) (fun r mV5 => onR2 r.1 mV5) ?_ ?_
                · rintro _ ⟨r2, ⟨⟩⟩ mV5 hr2
                  refine wp_join_group (ts := [i64]) (fun r mV6 => onR3 r.1 mV6) ?_ ?_
                  · rintro _ ⟨r3, ⟨⟩⟩ mV6 hr3
                    refine wp_join_group (ts := [i64]) (fun r mV7 => onR4 r.1 mV7) ?_ ?_
                    · rintro _ ⟨r4, ⟨⟩⟩ mV7 hr4
                      dsimp only [onR4] at hr4
                      refine wp_v2Call0 hsub hr4 fun mV8 h8' =>
                        wp_v2Add <| wp_v2Call1 hsub h8' fun ua mV9 hua =>
                          wp_join_group (ts := [i64]) (fun r mV10 => onRf r4 ua r.1 mV10) ?_ ?_
                      · rintro _ ⟨rf, ⟨⟩⟩ mV10 hrf
                        dsimp only [onRf] at hrf
                        refine wp_join_group (ts := [i32, i64]) (fun r m' => afterCln r.2.1 r.1 m')
                          (by rintro _ ⟨rcY, vl, ⟨⟩⟩ m' h; exact hACln (rcY, vl, ()) m' h)
                          fun _ hAC2 => wp_v2Eq64 (fun hf0 => by
                              have hf0' : rf = 0#64 := hf0; rw [ite_eq_left hf0'] at hrf
                              exact wp_v2DecHalves hsub hrf fun mV11 hc =>
                                hAC2 (15#32, 0#64, ()) mV11 hc) fun hfn => ?_
                        have hfn' : rf ≠ 0#64 := hfn; rw [ite_eq_right hfn'] at hrf
                        refine wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub hrf fun v_lam mV11 h11' =>
                          wp_v2Call hsub h11' fun _ mV12 hvl =>
                            wp_join_group (ts := [i32]) (fun r m' => afterCln v_lam r.1 m')
                              (by rintro _ ⟨rcY, ⟨⟩⟩ m' h; exact hAC2 (rcY, v_lam, ()) m' h)
                              fun _ hAC3 => wp_v2Eq64 (fun hv0' => by
                                  have hv0'' : v_lam = 0#64 := hv0'; rw [ite_eq_left hv0''] at hvl
                                  exact hAC3 (15#32, ()) mV12 hvl) fun hvn' => by
                                have hvn'' : v_lam ≠ 0#64 := hvn'; rw [ite_eq_right hvn''] at hvl
                                exact hv0'.symm ▸ hAC3 (0#32, ()) mV12 hvl
                      · intro _ hRf
                        exact wp_v2Ne64 (fun hr4n => wp_v2Ne64 (fun huan => by
                              have hboth : r4 ≠ 0#64 ∧ ua ≠ 0#64 := ⟨hr4n, huan⟩
                              rw [ite_eq_left hboth] at hua
                              exact wp_v2Call1 hsub hua fun rf mV10 hrf => hRf (rf, ()) mV10 hrf)
                            (fun hua0 => by
                              have hnb : ¬ (r4 ≠ 0#64 ∧ ua ≠ 0#64) := fun h => h.2 hua0
                              rw [ite_eq_right hnb] at hua; exact hRf (0#64, ()) mV9 hua))
                          (fun hr40 => by
                            have hnb : ¬ (r4 ≠ 0#64 ∧ ua ≠ 0#64) := fun h => h.1 hr40
                            rw [ite_eq_right hnb] at hua; exact hRf (0#64, ()) mV9 hua)
                    · intro _ hR4
                      exact wp_v2Ne64 (fun hr3n => by
                          have hr3n' : r3 ≠ 0#64 := hr3n; dsimp only [onR3] at hr3
                          rw [ite_eq_left hr3n'] at hr3
                          exact wp_v2Rd64_off hr3 fun ni h7' => wp_v2Add <|
                            wp_v2Call1 hsub h7' fun r4 mV7 h => hR4 (r4, ()) mV7 h)
                        (fun hr30 => by
                          have hr30' : r3 = 0#64 := hr30; dsimp only [onR3] at hr3
                          rw [ite_eq_right (Classical.not_not.mpr hr30')] at hr3
                          exact hR4 (0#64, ()) mV6 hr3)
                  · intro _ hR3
                    exact wp_v2Ne64 (fun hr2n => by
                        have hr2n' : r2 ≠ 0#64 := hr2n; dsimp only [onR2] at hr2
                        rw [ite_eq_left hr2n'] at hr2
                        exact wp_v2Rd64_off hr2 fun nm h6' => wp_v2Add <|
                          wp_v2Call1 hsub h6' fun r3 mV6 h => hR3 (r3, ()) mV6 h)
                      (fun hr20 => by
                        have hr20' : r2 = 0#64 := hr20; dsimp only [onR2] at hr2
                        rw [ite_eq_right (Classical.not_not.mpr hr20')] at hr2
                        exact hR3 (0#64, ()) mV5 hr2)
                · intro _ hR2
                  exact wp_v2Ne64 (fun hr1n => by
                      have hr1n' : r1 ≠ 0#64 := hr1n; dsimp only [onR1] at hr1
                      rw [ite_eq_left hr1n'] at hr1
                      exact wp_v2Rd64_off hr1 fun mC0 h5' => wp_v2Call0 hsub h5' fun mV4a h6' =>
                        wp_v2Rd64_off h6' fun mC1 h7' =>
                          wp_v2Call1 hsub h7' fun r2 mV5 h => hR2 (r2, ()) mV5 h)
                    (fun hr10 => by
                      have hr10' : r1 = 0#64 := hr10; dsimp only [onR1] at hr1
                      rw [ite_eq_right (Classical.not_not.mpr hr10')] at hr1
                      exact hR2 (0#64, ()) mV4 hr1)
              · intro _ hR1
                exact wp_v2Ne64 (fun hr0n => by
                    have hr0n' : r0 ≠ 0#64 := hr0n; rw [ite_eq_left hr0n'] at hr0'
                    exact wp_v2Rd64_off hr0' fun np h5' => wp_v2Add <|
                      wp_v2Call1 hsub h5' fun r1 mV4 h => hR1 (r1, ()) mV4 h)
                  (fun hr00 => by
                    have hr00' : r0 = 0#64 := hr00
                    rw [ite_eq_right (Classical.not_not.mpr hr00')] at hr0'
                    exact hR1 (0#64, ()) mV3 hr0')
          · intro _ hAVal
            refine wp_v2Eq32 (fun hx0 => ?_) fun hxn => by
              have hxn' : rcX ≠ 0#32 := hxn; rw [ite_eq_right hxn'] at hAX
              exact hAVal (rcX, ()) m5' hAX
            have hx0' : rcX = 0#32 := hx0; rw [ite_eq_left hx0'] at hAX
            refine wp_v2Add <| wp_v2Call1 hsub hAX fun uv m1' huv =>
              wp_join_group (ts := [i32]) (fun r m' => afterVal r.1 m')
                (by rintro _ ⟨v, ⟨⟩⟩ m' h; exact hAVal (v, ()) m' h) fun _ hAVal2 =>
              wp_v2Ne32 (fun hun => by
                  have hun' : uv ≠ 1#32 := hun; rw [ite_eq_left hun'] at huv
                  exact wp_join_group (ts := [i32])
                    (fun r m' => r.1 = (if uv = 2#32 then 15#32 else 13#32) ∧ m' = m1')
                    (by rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hAVal2 (_, ()) _ huv)
                    fun _ hJ => wp_v2Eq32 (fun h2 => by
                          have h2' : uv = 2#32 := h2; exact hJ (15#32, ()) m1' ⟨by simp [h2'], rfl⟩)
                      (fun h2n => by
                          have h2n' : uv ≠ 2#32 := h2n
                          exact hJ (13#32, ()) m1' ⟨by simp [h2n'], rfl⟩))
                (fun hu1 => by
                  have hu1' : uv = 1#32 := hu1
                  rw [ite_eq_right (Classical.not_not.mpr hu1')] at huv
                  exact hx0'.symm ▸ hAVal2 (0#32, ()) m1' huv)
        · intro _ hXsDone
          refine wp_loop_group (ts := [i64, i64])
            (fun kx' xs mx => v2IndBuildXsLoop Γc st rt onAfterXs kx' xs.1 xs.2.1 mx)
            ?_ (fun _ hJ => hJ kxs (u_ty0, 0#64, ()) m4 hkxs)
          intro _ kx' ⟨u_ty, n_xs, ⟨⟩⟩ mx ihx hXL
          refine wp_v2Call1 hsub (v2IndBuildXsLoop_step hXL) fun tag m1' htag =>
            wp_v2Eq32 (fun ht7 => ?_) fun htn => by
              have htn' : tag ≠ 7#32 := htn
              rcases htag with ⟨_, hA⟩ | ⟨_, _, h7, _⟩
              · exact hr0.symm ▸ hXsDone (0#32, u_ty, n_xs, ()) m1' hA
              · exact (htn' h7).elim
          have ht7' : tag = 7#32 := ht7
          rcases htag with ⟨hbad, _⟩ | ⟨kx'', hlt'', _, hXBody⟩
          · exact (hbad ht7').elim
          refine wp_v2Eq32 (fun _ => ?_) (fun h0n => (h0n hr0).elim)
          refine wp_v2Uge64 (fun hge => by
              have hge' : n_xs.ult 32#64 = false := hge; rw [ite_eq_left hge'] at hXBody
              exact hXsDone (13#32, u_ty, n_xs, ()) m1' hXBody) fun hlt32 => ?_
          have hlt32' : n_xs.ult 32#64 = true := hlt32
          rw [ite_eq_right (by simp [hlt32'])] at hXBody
          refine wp_v2Call1 hsub hXBody fun xfv m2' hxfv =>
            wp_v2Eq64 (fun hx0 => by
                have hx0' : xfv = 0#64 := hx0; rw [ite_eq_left hx0'] at hxfv
                exact hXsDone (15#32, u_ty, n_xs, ()) m2' hxfv) fun hxn => ?_
          have hxn' : xfv ≠ 0#64 := hxn; rw [ite_eq_right hxn'] at hxfv
          refine wp_v2Wr64_arr hxfv fun m3' h5' => wp_v2Add <|
            wp_v2Call1 hsub h5' fun bd m4' h6' => wp_v2Call1 hsub h6' fun inst m5' h7' =>
              wp_v2Call hsub h7' fun _ m6' hinst =>
                wp_v2Eq64 (fun hi0 => by
                    have hi0' : inst = 0#64 := hi0; rw [ite_eq_left hi0'] at hinst
                    exact hXsDone (15#32, 0#64, n_xs + 1#64, ()) m6' hinst) fun hin => ?_
          have hin' : inst ≠ 0#64 := hin; rw [ite_eq_right hin'] at hinst
          refine wp_v2Call1 hsub hinst fun u2 m7' h8' => wp_v2Call hsub h8' fun _ m8' hu2 =>
            wp_v2Eq64 (fun hu0 => by
                have hu0' : u2 = 0#64 := hu0; rw [ite_eq_left hu0'] at hu2
                exact wp_v2Rd32_off hu2 fun te hte =>
                  hu0'.symm ▸ hXsDone (te, 0#64, n_xs + 1#64, ()) m8' hte) fun hun => by
              have hun' : u2 ≠ 0#64 := hun; rw [ite_eq_right hun'] at hu2
              exact ihx kx'' (u2, n_xs + 1#64, ()) m8' hlt'' hu2
      · exact (hbad ⟨hltu, hr0⟩).elim
  · intro _ hTeleDone
    refine wp_loop_group (ts := [i64, i64, i64, i64])
      (fun kt' xs ml => v2IndBuildTeleLoop Γc st rt onAfterTele kt'
        xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 ml)
      ?_ (fun _ hJ => hJ kt (cur0, 0#64, 0#64, 0#64, ()) m4 hkt)
    intro _ kt' ⟨cur, n_bu, n_u, i, ⟨⟩⟩ ml iht hTL
    refine wp_v2Call1 hsub (v2IndBuildTeleLoop_step hTL) fun tag m1 htag =>
      wp_v2Eq32 (fun ht7 => ?_) fun htn => by
        have htn' : tag ≠ 7#32 := htn
        rcases htag with ⟨_, hA⟩ | ⟨_, _, h7, _⟩
        · exact hTeleDone (cur, n_bu, n_u, i, 0#32, ()) m1 hA
        · exact (htn' h7).elim
    have ht7' : tag = 7#32 := ht7
    rcases htag with ⟨hbad, _⟩ | ⟨kt'', hlt'', _, hTBody⟩
    · exact (hbad ht7').elim
    refine wp_v2Eq32 (fun _ => ?_) (fun h0n => (h0n rfl).elim)
    refine wp_join_group (ts := [i64, i64, i64, i32])
      (fun r mN => v2IndBuildTeleLoop Γc st rt onAfterTele kt'' r.1 r.2.1 r.2.2.1 (i + 1#64) mN)
      ?_ ?_
    · rintro _ ⟨curN, nbuN, nuN, _, ⟨⟩⟩ mN hN
      exact wp_v2Add <| iht kt'' (curN, nbuN, nuN, i + 1#64, ()) mN hlt'' hN
    · intro _ hNext
      refine wp_v2Rd64_off hTBody fun np hnp => wp_v2Ult64 (fun hltp => ?_) fun hgep => ?_
      · have hltp' : i.ult np = true := hltp; rw [ite_eq_left hltp'] at hnp
        refine wp_v2Call1 hsub hnp fun bd m3 h3 => wp_v2Rd64_arr h3 fun pi h4 =>
          wp_v2Call1 hsub h4 fun nxt m5 h5 => wp_v2Call hsub h5 fun _ m6 hnxt =>
            wp_v2Eq64 (fun hn0 => by
                have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at hnxt
                exact hTeleDone (0#64, n_bu, n_u, i, 15#32, ()) m6 hnxt) fun hnn => by
              have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at hnxt
              exact hNext (nxt, n_bu, n_u, 0#32, ()) m6 hnxt
      · have hgep' : i.ult np = false := hgep; rw [ite_eq_right (by simp [hgep'])] at hnp
        refine wp_v2Call1 hsub hnp fun loc m3 hloc =>
          wp_v2Eq64 (fun hl0 => by
              have hl0' : loc = 0#64 := hl0; rw [ite_eq_left hl0'] at hloc
              exact hTeleDone (cur, n_bu, n_u, i, 15#32, ()) m3 hloc) fun hln => ?_
        have hln' : loc ≠ 0#64 := hln; rw [ite_eq_right hln'] at hloc
        refine wp_v2Wr64_arr hloc fun m4 h4 => wp_v2Add <|
          wp_v2Call1 hsub h4 fun dom m5 h5 => wp_v2Call1 hsub h5 fun isr m6 h6 => ?_
        rcases h6 with ⟨te, R, hm, hte⟩
        refine wp_v2Add <| wp_load_cell (by decide) hm <|
          wp_v2Ne32 (fun hten => by
              have hten' : te ≠ 0#32 := hten; rw [ite_eq_left hten'] at hte
              exact wp_v2Add <| wp_load_cell (by decide) hm <|
                hTeleDone (cur, n_bu + 1#64, n_u, i, te, ()) m6 hte) fun hte0 => ?_
        have hte0' : te = 0#32 := hte0; rw [ite_eq_right (Classical.not_not.mpr hte0')] at hte
        let afterRec : BitVec 64 → Mem 64 → Prop := fun n_u' m8 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m9 =>
            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ()) (fun nxt m10 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m11 =>
                if nxt = 0#64 then onAfterTele 0#64 (n_bu + 1#64) n_u' 15#32 m11
                else v2IndBuildTeleLoop Γc st rt onAfterTele kt'' nxt (n_bu + 1#64) n_u'
                  (i + 1#64) m11) m10) m9) m8
        refine wp_join_group (ts := [i64]) (fun r m8 => afterRec r.1 m8) ?_ ?_
        · rintro _ ⟨n_u', ⟨⟩⟩ m8 hAR
          refine wp_v2Call1 hsub hAR fun bd m9 h9 => wp_v2Call1 hsub h9 fun nxt m10 h10 =>
            wp_v2Call hsub h10 fun _ m11 hnxt =>
              wp_v2Eq64 (fun hn0 => by
                  have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at hnxt
                  exact hTeleDone (0#64, n_bu + 1#64, n_u', i, 15#32, ()) m11 hnxt) fun hnn => by
                have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at hnxt
                exact hNext (nxt, n_bu + 1#64, n_u', 0#32, ()) m11 hnxt
        · intro _ hAR
          exact wp_v2Ne32 (fun hir => by
              have hir' : isr ≠ 0#32 := hir; rw [ite_eq_left hir'] at hte
              exact wp_v2Wr64_arr hte fun m8 h8 => wp_v2Add <| hAR (n_u + 1#64, ()) m8 h8)
            (fun hir0 => by
              have hir0' : isr = 0#32 := hir0
              rw [ite_eq_right (Classical.not_not.mpr hir0')] at hte; exact hAR (n_u, ()) m6 hte)

end

#assert_std3 v2IndDecOpt
#assert_std3 v2IndBuildTeleLoop
#assert_std3 v2IndBuildXsLoop
#assert_std3 v2IndDecHalves
#assert_std3 v2IndBuildMinorIhCln
#assert_std3 v2IndBuildMinorIhVal
#assert_std3 v2IndBuildMinorIhAfterXs
#assert_std3 v2IndBuildMinorIhLoop
#assert_std3 v2IndBuildMinorFinish
#assert_std3 v2IndBuildMinorTail
#assert_std3 v2IndBuildMinorAfterVid
#assert_std3 v2IndBuildMinorAfterTele
#assert_std3 v2IndBuildMinorSpec
#assert_std3 v2IndBuildRuleIhCln
#assert_std3 v2IndBuildRuleIhVal
#assert_std3 v2IndBuildRuleIhAfterXs
#assert_std3 v2IndBuildRuleIhLoop
#assert_std3 v2IndBuildRuleFinish
#assert_std3 v2IndBuildRuleTail
#assert_std3 v2IndBuildRuleSpec
#assert_std3 lk_v2_ind_build_minor_wp
#assert_std3 lk_v2_ind_build_rule_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBuild
