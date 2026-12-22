/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundChecks
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Constructor Checks & Induct/Ctor Declaration
(`SingleFile/UnivV2SimpleIndSoundCtors`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled `Func.wp`
proofs for functions `26..27` of `32` (`lkSfV2IndCheckSrc_fns` part 2):
- `26/32`: `lk_v2_ind_check_ctors` (temp axiom `I` add+erase, distinct fresh ctors, param defEq,
  field universe check incl. BOTH `result_level ≥ ds` AND `Prop`-impredicative
  `has_large_elim == 0 && has_projs == 0 && result_level = 0`, strict positivity, valid return app),
- `27/32`: `lk_v2_ind_declare_ind_ctors` (Lean 4.38.0 `.inductInfo` + every `.ctorInfo` with
  `numNested = 0`, `isUnsafe = false`, exact `cidx`, `numParams`, `numFields`, and flags).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundCtors

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Core.Spec Env.Spec Env.QuotProofs
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.Wp SingleFile.FullWpCanon
open SingleFile.UnivV2SimpleIndSoundBase SingleFile.UnivV2SimpleIndSoundHelpers
open SingleFile.UnivV2SimpleIndSoundChecks
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSoundCtors leaked arch imports: {arch.toList}"

public section

/-! ## 1. `lk_v2_ind_check_ctors` (`26/32`) -/

/-- Duplicate constructor-name scan loop over `st->seen_ctors[0..seen_n)`. -/
@[expose] def v2IndCtorDupLoop (Γc : Env) (st seen_n cnm : BitVec 64)
    (onDone : BitVec 32 → Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, sj, m => ¬ (sj.ult seen_n = true) ∧ onDone 0#32 m
  | k + 1, sj, m =>
      if sj.ult seen_n = true then
        v2Rd64 (st + 8#64) (fun pool =>
          v2Rd64 (st + 1584#64 + sj * 8#64) (fun sc =>
            v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, sc, cnm, ()) (fun eq m1 =>
              if eq ≠ 0#32 then onDone 13#32 m1
              else v2IndCtorDupLoop Γc st seen_n cnm onDone k (sj + 1#64) m1))) m
      else onDone 0#32 m

/-- Field universe check inside `lk_v2_ind_check_ctors`:
accepts `is_impred != 0`, OR `result_level ≥ ds`, OR
`has_large_elim == 0 && has_projs == 0 && normalizes_to_zero(result_level)`. -/
@[expose] def v2IndCtorFieldUniv (Γc : Env) (st rt ds : BitVec 64)
    (onOk : Mem 64 → Prop) (onErr : BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  v2Rd32 (st + 140#64) (fun imp m1 =>
    if imp = 0#32 then
      v2Rd64 (st + 8#64) (fun pool =>
        v2Rd64 (st + 112#64) (fun rl =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (ds, 0#32, ()) (fun dsl m2 =>
            v2Call1 Γc "lk_level_is_geq" [i64, i64, i64, i64] i32 (rt, pool, rl, dsl, ())
              (fun geq m3 =>
                if geq = 2#32 then
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ()) (fun _ => onErr 15#32) m3
                else if geq = 0#32 then
                  let afterProp : BitVec 32 → Mem 64 → Prop := fun pok m4 =>
                    if pok = 0#32 then
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ()) (fun _ => onErr 13#32) m4
                    else onOk m4
                  v2Rd32 (st + 156#64) (fun hle m4 =>
                    if hle = 0#32 then
                      v2Rd32 (st + 148#64) (fun hp m5 =>
                        if hp = 0#32 then
                          v2Rd64 (st + 112#64) (fun rl2 =>
                            v2Call1 Γc "lk_level_normalizes_to_zero" [i64, i64] i32 (rt, rl2, ())
                              (fun z0 m6 =>
                                if z0 = 2#32 then
                                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ())
                                    (fun _ => onErr 15#32) m6
                                else afterProp z0 m6)) m5
                        else afterProp 0#32 m5) m4
                    else afterProp 0#32 m4) m3
                else onOk m3) m2))) m1
    else onOk m1) m

/-- Single field-check continuation after `v2IndCtorFieldUniv` in `lk_v2_ind_check_ctors`. -/
@[expose] def v2IndCtorAfterUniv (Γc : Env) (st rt cur i dom ds : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop)
    (onNext : BitVec 64 → Mem 64 → Prop) (m8 : Mem 64) : Prop :=
  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ()) (fun _ =>
    v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (st, dom, ()) fun prc m10 =>
      if prc ≠ 0#32 then onDone cur i prc m10
      else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun loc m11 =>
        if loc = 0#64 then onDone cur i 15#32 m11
        else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd =>
          v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ()) fun nxt =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ()) fun _ =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) fun _ m15 =>
                if nxt = 0#64 then onDone 0#64 i 15#32 m15 else onNext nxt m15) m11) m10) m8

/-- Single `FORALLE` binder step (param defEq or field univ/pos) in `lk_v2_ind_check_ctors`. -/
@[expose] def v2IndCtorTeleStep (Γc : Env) (st rt cur i : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop)
    (onNext : BitVec 64 → Mem 64 → Prop) (m1 : Mem 64) : Prop :=
  v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun dom =>
    v2Rd64 (st + 48#64) fun np m3 =>
      if i.ult np = true then
        v2Rd64 (st + 272#64 + i * 8#64) (fun pi =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (pi, 0#32, ()) fun pnm =>
            v2Call1 Γc "lk_lctx_get_type" [i64, i64] i64 (st + 168#64, pnm, ()) fun pty =>
              v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32 (st, dom, pty, ()) fun deq =>
                v2Rd32 (st + 164#64) fun te m7 =>
                  if te ≠ 0#32 then onDone cur i te m7
                  else if deq = 0#32 then onDone cur i 13#32 m7
                  else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd =>
                    v2Rd64 (st + 272#64 + i * 8#64) fun pi2 =>
                      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pi2, ())
                        fun nxt =>
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) fun _ m10 =>
                          if nxt = 0#64 then onDone 0#64 i 15#32 m10 else onNext nxt m10) m7) m3
      else v2Rd64 (st + 48#64) (fun np2 m4 =>
        if ¬ ((i - np2).ult 64#64 = true) then onDone cur i 13#32 m4
        else v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, dom, ()) (fun dty m5 =>
          if dty = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone cur i te) m5
          else v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ()) (fun ds =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, dty, ()) fun _ m7 =>
              if ds = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone cur i te) m7
              else v2IndCtorFieldUniv Γc st rt ds
                (v2IndCtorAfterUniv Γc st rt cur i dom ds onDone onNext)
                (fun rcE => onDone cur i rcE) m7) m5) m4) m3) m1

/-- Inner `FORALLE` telescope loop in `lk_v2_ind_check_ctors` (params defEq + fields univ/pos). -/
@[expose] def v2IndCtorTeleLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, i, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        tag ≠ 7#32 ∧ onDone cur i 0#32 m1) m
  | k + 1, cur, i, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        if tag = 7#32 then
          v2IndCtorTeleStep Γc st rt cur i onDone
            (fun nxt => v2IndCtorTeleLoop Γc st rt onDone k nxt (i + 1#64)) m1
        else onDone cur i 0#32 m1) m

/-- Post-telescope return-app check and lctx restore for one ctor in `lk_v2_ind_check_ctors`. -/
@[expose] def v2IndCtorAfterTele (Γc : Env) (st rt sh sn : BitVec 64)
    (onCont : BitVec 32 → Mem 64 → Prop) (cur i : BitVec 64) (rc0 : BitVec 32)
    (m : Mem 64) : Prop :=
  let afterNp : BitVec 32 → Mem 64 → Prop := fun rc1 m1 =>
    let afterVid : BitVec 32 → Mem 64 → Prop := fun rc2 m2 =>
      let afterDec : Mem 64 → Prop := fun m3 =>
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc2)))) m3
      if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m2
      else afterDec m2
    if rc1 = 0#32 then
      v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, cur, 0#64, ()) (fun vid m2 =>
        afterVid (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32) m2) m1
    else afterVid rc1 m1
  if rc0 = 0#32 then
    v2Rd64 (st + 48#64) (fun np m1 => if i.ult np = true then afterNp 13#32 m1 else afterNp 0#32 m1)
      m
  else afterNp rc0 m

/-- Fresh-constructor type/telescope/return check tail in `lk_v2_ind_check_ctors`. -/
@[expose] def v2IndCtorOnFresh (Γc : Env) (st rt cs seen_n cnm t0 : BitVec 64)
    (onDone : BitVec 32 → Mem 64 → Prop)
    (onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop) (m7 : Mem 64) : Prop :=
  v2Wr64 (st + 1584#64 + seen_n * 8#64) cnm (
    v2Call1 Γc "lk_expr_check_structural" [i64, i64] i32 (rt, t0, ()) fun sr m9 =>
      if sr ≠ 0#32 then onDone (if sr = 15#32 then 15#32 else 13#32) m9
      else v2Call1 Γc "lk_expr_has_loose_bvars" [i64] i32 (t0, ()) (fun lb m10 =>
        if lb ≠ 0#32 then onDone 13#32 m10
        else v2Call1 Γc "lk_v2_ind_check_no_mvar_fvar" [i64] i32 (t0, ()) (fun nf m11 =>
          if nf ≠ 0#32 then onDone nf m11
          else v2Rd64 (st + 40#64) (fun lps =>
            v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, t0, lps, ()) fun chk m12 =>
              if chk = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone te) m12
              else v2Call Γc "lk_dec" [i64, i64] [i32] (rt, chk, ()) (fun _ =>
                v2Rd64 (st + 168#64) fun sh =>
                  v2Rd64 (st + 176#64) fun sn =>
                    v2Call0 Γc "lk_inc" [i64] (sh, ()) <|
                      v2Call0 Γc "lk_inc" [i64] (t0, ()) fun m15 =>
                        ∃ kt, v2IndCtorTeleLoop Γc st rt
                          (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
                            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
                              onNext tl rc2)
                          kt t0 0#64 m15) m12) m11) m10) m9) m7

/-- Post-dup-check freshness & body check for one constructor in `lk_v2_ind_check_ctors`. -/
@[expose] def v2IndCtorAfterDup (Γc : Env) (st rt cs seen_n cnm t0 : BitVec 64)
    (onDone : BitVec 32 → Mem 64 → Prop) (onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop)
    (drc : BitVec 32) (m5 : Mem 64) : Prop :=
  if drc ≠ 0#32 then onDone drc m5
  else v2Rd64 (st + 8#64) (fun pool1 =>
    v2Rd64 (st + 16#64) fun env1 =>
      v2Call1 Γc "lk_env_contains" [i64, i64, i64] i32 (pool1, env1, cnm, ()) fun ec m6 =>
        if ec ≠ 0#32 then onDone 2#32 m6
        else v2Rd64 (st + 8#64) (fun pool2 =>
          v2Rd64 (st + 128#64) fun rnm =>
            v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool2, cnm, rnm, ()) fun eqr m7 =>
              if eqr ≠ 0#32 then onDone 2#32 m7
              else v2IndCtorOnFresh Γc st rt cs seen_n cnm t0 onDone onNext m7) m6) m5

/-- Outer constructor checking loop in `lk_v2_ind_check_ctors(st)`. -/
@[expose] def v2IndCheckCtorsLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : BitVec 32 → Mem 64 → Prop) : Nat → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop
  | 0, cs, _, rc, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
        (sc ≠ 0#32 ∨ rc ≠ 0#32) ∧ onDone rc m1) m
  | k + 1, cs, seen_n, rc, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
        if sc = 0#32 ∧ rc = 0#32 then
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun cnstr =>
            v2Call1 Γc "lk_ctor_decl_name" [i64] i64 (cnstr, ()) fun cnm =>
              v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (cnstr, ()) fun t0 m4 =>
                ∃ kd, v2IndCtorDupLoop Γc st seen_n cnm
                  (v2IndCtorAfterDup Γc st rt cs seen_n cnm t0 onDone
                    (fun tl rc2 => v2IndCheckCtorsLoop Γc st rt onDone k tl (seen_n + 1#64) rc2))
                  kd 0#64 m4) m1
        else onDone rc m1) m

/-- Temporary axiom erase + return tail for `lk_v2_ind_check_ctors(st)`. -/
@[expose] def v2IndCheckCtorsEnd (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m10 : Mem 64) : Prop :=
  v2Rd64 (st + 8#64) (fun poolE =>
    v2Rd64 (st + 16#64) fun envE =>
      v2Rd64 (st + 64#64) fun inmE =>
        v2Call Γc "lk_env_erase" [i64, i64, i64, i64] [i32] (rt, poolE, envE, inmE, ())
          fun _ => Q (rc, ())) m10

/-- CPS spec for `lk_v2_ind_check_ctors(st)`. -/
@[expose] def v2IndCheckCtorsSpec (Γc : Env) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2Rd64 (st + 64#64) fun inm1 =>
        v2Call0 Γc "lk_inc" [i64] (inm1, ()) <|
          v2Rd64 (st + 40#64) fun lps1 =>
            v2Call0 Γc "lk_inc" [i64] (lps1, ()) <|
              v2Rd64 (st + 72#64) fun oty1 =>
                v2Call0 Γc "lk_inc" [i64] (oty1, ()) <|
                  v2Rd64 (st + 64#64) fun inm2 =>
                    v2Rd64 (st + 40#64) fun lps2 =>
                      v2Rd64 (st + 72#64) fun oty2 =>
                        v2Call1 Γc "lk_cval_mk" [i64, i64, i64, i64] i64
                          (rt, inm2, lps2, oty2, ()) fun cval m4 =>
                          if cval = 0#64 then Q (15#32, ()) m4
                          else v2Call1 Γc "lk_ax_val_mk" [i64, i64, i32] i64 (rt, cval, 0#32, ())
                            (fun aval m5 =>
                              if aval = 0#64 then Q (15#32, ()) m5
                              else v2Call1 Γc "lk_cinfo_mk_ax" [i64, i64] i64 (rt, aval, ())
                                (fun aci m6 =>
                                  if aci = 0#64 then Q (15#32, ()) m6
                                  else v2Rd64 (st + 8#64) (fun pool0 =>
                                    v2Rd64 (st + 16#64) fun env0 =>
                                      v2Call1 Γc "lk_env_add_const" [i64, i64, i64, i64] i32
                                        (rt, pool0, env0, aci, ()) fun arc =>
                                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, aci, ())
                                          fun _ m8 =>
                                            if arc ≠ 0#32 then
                                              Q (if arc = 1#32 then 2#32 else 15#32, ()) m8
                                            else v2Rd64 (st + 80#64) (fun cs0 m9 =>
                                              ∃ k, v2IndCheckCtorsLoop Γc st rt
                                                (v2IndCheckCtorsEnd Γc st rt Q)
                                                k cs0 0#64 0#32 m9) m8) m6) m5) m4) m

/-- Function `26/32`: `lk_v2_ind_check_ctors` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_check_ctors_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndCheckCtorsSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_check_ctors.body xs m Q X := by
  dsimp [lk_v2_ind_check_ctors]; rintro ⟨st, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_check_ctors_body; dsimp only [v2IndCheckCtorsSpec] at h
  refine wp_v2Rd64 h fun rt h0 => wp_v2Rd64_off h0 fun inm1 h1 => wp_v2Call0 hsub h1 fun m1 h2 =>
    wp_v2Rd64_off h2 fun lps1 h3 => wp_v2Call0 hsub h3 fun m2 h4 =>
      wp_v2Rd64_off h4 fun oty1 h5 => wp_v2Call0 hsub h5 fun m3 h6 =>
        wp_v2Rd64_off h6 fun inm2 h7 => wp_v2Rd64_off h7 fun lps2 h8 =>
          wp_v2Rd64_off h8 fun oty2 h9 => wp_v2Call1 hsub h9 fun cval m4 hcval =>
            wp_v2Eq64 (fun hc0 => by
                have hc0' : cval = 0#64 := hc0; rw [ite_eq_left hc0'] at hcval; exact hcval)
              fun hcn => ?_
  have hcn' : cval ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at hcval
  refine wp_v2Call1 hsub hcval fun aval m5 haval =>
    wp_v2Eq64 (fun ha0 => by
        have ha0' : aval = 0#64 := ha0; rw [ite_eq_left ha0'] at haval; exact haval) fun han => ?_
  have han' : aval ≠ 0#64 := han; rw [ite_eq_right han'] at haval
  refine wp_v2Call1 hsub haval fun aci m6 haci =>
    wp_v2Eq64 (fun ha0 => by
        have ha0' : aci = 0#64 := ha0; rw [ite_eq_left ha0'] at haci; exact haci) fun han => ?_
  have han' : aci ≠ 0#64 := han; rw [ite_eq_right han'] at haci
  refine wp_v2Rd64_off haci fun pool0 h10 => wp_v2Rd64_off h10 fun env0 h11 =>
    wp_v2Call1 hsub h11 fun arc m7 harc => wp_v2Call hsub harc fun _ m8 h8 =>
      wp_v2Ne32 (fun hne => by
          have hne' : arc ≠ 0#32 := hne; rw [ite_eq_left hne'] at h8
          exact wp_join_group (ts := [i32])
            (fun r m' => r.1 = (if arc = 1#32 then 2#32 else 15#32) ∧ m' = m8)
            (by rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact h8)
            fun _ hJ => wp_v2Eq32 (fun h1' => by
                  have h1'' : arc = 1#32 := h1'; exact hJ (2#32, ()) m8 ⟨by simp [h1''], rfl⟩)
              (fun h1n => by
                  have h1n' : arc ≠ 1#32 := h1n; exact hJ (15#32, ()) m8 ⟨by simp [h1n'], rfl⟩))
        fun ha0 => ?_
  have ha0' : arc = 0#32 := ha0; rw [ite_eq_right (Classical.not_not.mpr ha0')] at h8
  refine wp_v2Rd64_off h8 fun cs0 ⟨k0, hk0⟩ => ?_
  let onEnd := v2IndCheckCtorsEnd Γc st rt Q
  refine wp_join_group (ts := [i32, i64, i64]) (fun r m10 => onEnd r.1 m10) ?_ ?_
  · rintro _ ⟨rc, _, _, ⟨⟩⟩ m10 he
    dsimp only [onEnd, v2IndCheckCtorsEnd] at he
    exact wp_v2Rd64_off he fun poolE h1 => wp_v2Rd64_off h1 fun envE h2 =>
      wp_v2Rd64_off h2 fun inmE h3 => wp_v2Call hsub h3 fun _ _ hq => hq
  · intro _ hEnd
    refine wp_loop_group (ts := [i32, i64, i64])
      (fun k xs ml => v2IndCheckCtorsLoop Γc st rt onEnd k xs.2.2.1 xs.2.1 xs.1 ml)
      ?_ (fun _ hJ => hJ k0 (0#32, 0#64, cs0, ()) m8 hk0)
    intro _ k ⟨rc, seen_n, cs, ⟨⟩⟩ ml ih hL
    have hOStep : v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1' =>
        ((sc ≠ 0#32 ∨ rc ≠ 0#32) ∧ onEnd rc m1') ∨
        (∃ k', k' < k ∧ sc = 0#32 ∧ rc = 0#32 ∧
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun cnstr m2' =>
            v2Call1 Γc "lk_ctor_decl_name" [i64] i64 (cnstr, ()) (fun cnm m3' =>
              v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (cnstr, ()) (fun t0 m4' =>
                ∃ kd, v2IndCtorDupLoop Γc st seen_n cnm
                  (v2IndCtorAfterDup Γc st rt cs seen_n cnm t0 onEnd
                    (fun tl rc2 m17' => v2IndCheckCtorsLoop Γc st rt onEnd k' tl (seen_n + 1#64)
                      rc2 m17')) kd 0#64 m4') m3') m2') m1')) ml := by
      cases k with
      | zero =>
        dsimp only [v2IndCheckCtorsLoop] at hL
        exact v2Call1_mono hL fun _ _ h => Or.inl h
      | succ k' =>
        dsimp only [v2IndCheckCtorsLoop] at hL
        refine v2Call1_mono hL fun sc m1' hsc => ?_
        by_cases hc : sc = 0#32 ∧ rc = 0#32
        · rw [ite_eq_left hc] at hsc; exact Or.inr ⟨k', Nat.lt_succ_self _, hc.1, hc.2, hsc⟩
        · rw [ite_eq_right hc] at hsc
          refine Or.inl ⟨?_, hsc⟩
          by_cases hs : sc = 0#32
          · exact Or.inr fun hr => hc ⟨hs, hr⟩
          · exact Or.inl hs
    refine wp_v2Call1 hsub hOStep fun sc m1' hsc =>
      wp_v2Eq32 (fun hs0 =>
        wp_v2Eq32 (fun hrc0 => ?_) fun hrcn => by
          have hrcn' : rc ≠ 0#32 := hrcn
          rcases hsc with ⟨_, he⟩ | ⟨_, _, _, h0, _⟩
          · exact hEnd (rc, seen_n, cs, ()) m1' he
          · exact (hrcn' h0).elim) fun hsn => by
        have hsn' : sc ≠ 0#32 := hsn
        rcases hsc with ⟨_, he⟩ | ⟨_, _, h0, _, _⟩
        · exact hEnd (rc, seen_n, cs, ()) m1' he
        · exact (hsn' h0).elim
    have hs0' : sc = 0#32 := hs0; have hrc0' : rc = 0#32 := hrc0
    rcases hsc with ⟨hbad, _⟩ | ⟨k', hlt', _, _, hB⟩
    · rcases hbad with h | h; exact (h hs0').elim; exact (h hrc0').elim
    refine wp_v2Call1 hsub hB fun cnstr m2' h1 => wp_v2Call1 hsub h1 fun cnm m3' h2 =>
      wp_v2Call1 hsub h2 fun t0 m4' ⟨kd, hkd⟩ => ?_
    let onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop := fun tl rc2 m17' =>
      v2IndCheckCtorsLoop Γc st rt onEnd k' tl (seen_n + 1#64) rc2 m17'
    let afterDup := v2IndCtorAfterDup Γc st rt cs seen_n cnm t0 onEnd onNext
    refine wp_join_group (ts := [i32, i64]) (fun r m5' => afterDup r.1 m5') ?_ ?_
    · rintro _ ⟨drc, _, ⟨⟩⟩ m5' hd
      dsimp only [afterDup, v2IndCtorAfterDup] at hd
      refine wp_v2Ne32 (fun hdn => by
          have hdn' : drc ≠ 0#32 := hdn; rw [ite_eq_left hdn'] at hd
          exact hEnd (drc, seen_n, cs, ()) m5' hd) fun hd0 => ?_
      have hd0' : drc = 0#32 := hd0; rw [ite_eq_right (Classical.not_not.mpr hd0')] at hd
      refine wp_v2Rd64_off hd fun pool1 h3 => wp_v2Rd64_off h3 fun env1 h4 =>
        wp_v2Call1 hsub h4 fun ec m6' hec =>
          wp_v2Ne32 (fun hecn => by
              have hecn' : ec ≠ 0#32 := hecn; rw [ite_eq_left hecn'] at hec
              exact hEnd (2#32, seen_n, cs, ()) m6' hec) fun hec0 => ?_
      have hec0' : ec = 0#32 := hec0
      rw [ite_eq_right (Classical.not_not.mpr hec0')] at hec
      refine wp_v2Rd64_off hec fun pool2 h5 => wp_v2Rd64_off h5 fun rnm h6 =>
        wp_v2Call1 hsub h6 fun eqr m7' heqr =>
          wp_v2Ne32 (fun heqn => by
              have heqn' : eqr ≠ 0#32 := heqn; rw [ite_eq_left heqn'] at heqr
              exact hEnd (2#32, seen_n, cs, ()) m7' heqr) fun heq0 => ?_
      have heq0' : eqr = 0#32 := heq0
      rw [ite_eq_right (Classical.not_not.mpr heq0')] at heqr
      dsimp only [v2IndCtorOnFresh] at heqr
      refine wp_v2Wr64_arr heqr fun m8' h5 => wp_v2Add <| wp_v2Call1 hsub h5 fun sr m9' hsr =>
        wp_v2Ne32 (fun hsrn => by
            have hsrn' : sr ≠ 0#32 := hsrn; rw [ite_eq_left hsrn'] at hsr
            exact wp_join_group (ts := [i32])
              (fun r m' => r.1 = (if sr = 15#32 then 15#32 else 13#32) ∧ m' = m9')
              (by rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hEnd (_, seen_n + 1#64, cs, ()) _ hsr)
              fun _ hJ => wp_v2Eq32 (fun h15 => by
                    have h15' : sr = 15#32 := h15; exact hJ (15#32, ()) m9' ⟨by simp [h15'], rfl⟩)
                (fun h15n => by
                    have h15n' : sr ≠ 15#32 := h15n
                    exact hJ (13#32, ()) m9' ⟨by simp [h15n'], rfl⟩)) fun hsr0 => ?_
      have hsr0' : sr = 0#32 := hsr0; rw [ite_eq_right (Classical.not_not.mpr hsr0')] at hsr
      refine wp_v2Call1 hsub hsr fun lb m10' hlb =>
        wp_v2Ne32 (fun hlbn => by
            have hlbn' : lb ≠ 0#32 := hlbn; rw [ite_eq_left hlbn'] at hlb
            exact hEnd (13#32, seen_n + 1#64, cs, ()) m10' hlb) fun hlb0 => ?_
      have hlb0' : lb = 0#32 := hlb0; rw [ite_eq_right (Classical.not_not.mpr hlb0')] at hlb
      refine wp_v2Call1 hsub hlb fun nf m11' hnf =>
        wp_v2Ne32 (fun hnfn => by
            have hnfn' : nf ≠ 0#32 := hnfn; rw [ite_eq_left hnfn'] at hnf
            exact hEnd (nf, seen_n + 1#64, cs, ()) m11' hnf) fun hnf0 => ?_
      have hnf0' : nf = 0#32 := hnf0; rw [ite_eq_right (Classical.not_not.mpr hnf0')] at hnf
      refine wp_v2Rd64_off hnf fun lps h6 => wp_v2Call1 hsub h6 fun chk m12' hchk =>
        wp_v2Eq64 (fun hc0 => by
            have hc0' : chk = 0#64 := hc0; rw [ite_eq_left hc0'] at hchk
            exact wp_v2Rd32_off hchk fun te hte => hEnd (te, seen_n + 1#64, cs, ()) m12' hte)
          fun hcn => ?_
      have hcn' : chk ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at hchk
      refine wp_v2Call hsub hchk fun _ m13' h7 => wp_v2Rd64_off h7 fun sh h8 =>
        wp_v2Rd64_off h8 fun sn h9 => wp_v2Call0 hsub h9 fun m14' h10 =>
          wp_v2Call0 hsub h10 fun m15' ⟨kt, hkt⟩ => ?_
      let onCont : BitVec 32 → Mem 64 → Prop := fun rc2 m16' =>
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl m17' =>
          v2IndCheckCtorsLoop Γc st rt onEnd k' tl (seen_n + 1#64) rc2 m17') m16'
      let Pafter := v2IndCtorAfterTele Γc st rt sh sn onCont
      refine wp_join_group (ts := [i32, i64, i64])
        (fun r m16' => Pafter r.2.1 r.2.2.1 r.1 m16') ?_ ?_
      · rintro _ ⟨rcT, cur, i, ⟨⟩⟩ m16' hT
        dsimp only [Pafter, v2IndCtorAfterTele] at hT
        let afterVid : BitVec 32 → Mem 64 → Prop := fun rc2 m2'' =>
          let afterDec : Mem 64 → Prop := fun m3'' =>
            v2Rd64 (st + 168#64) (fun oldH =>
              v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
                (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onCont rc2)))) m3''
          if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec)
            m2''
          else afterDec m2''
        let afterNp : BitVec 32 → Mem 64 → Prop := fun rc1 m1'' =>
          if rc1 = 0#32 then
            v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, cur, 0#64, ())
              (fun vid m2'' =>
                afterVid (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32) m2'')
              m1''
          else afterVid rc1 m1''
        refine wp_join_group (ts := [i32]) (fun r m1'' => afterNp r.1 m1'') ?_ ?_
        · rintro _ ⟨rc1, ⟨⟩⟩ m1'' hnp1
          refine wp_join_group (ts := [i32]) (fun r m2'' => afterVid r.1 m2'') ?_ ?_
          · rintro _ ⟨rc2, ⟨⟩⟩ m2'' hv2
            dsimp only [afterVid] at hv2
            refine wp_join_group (ts := []) (fun _ m3'' =>
                v2Rd64 (st + 168#64) (fun oldH =>
                  v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
                    (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                      (fun _ => onCont rc2)))) m3'')
              (by rintro _ ⟨⟩ m3'' hr
                  exact wp_v2Rd64_off hr fun oldH h11 => wp_v2Wr64_off h11 fun _ h12 =>
                    wp_v2Wr64_off h12 fun _ h13 => wp_v2Call hsub h13 fun _ m17' hc =>
                      wp_v2Call1 hsub hc fun tl m18' htl =>
                        ih k' (rc2, seen_n + 1#64, tl, ()) m18' hlt' htl)
              fun _ hJd => wp_v2Ne64 (fun hcn => by
                  have hcn' : cur ≠ 0#64 := hcn; rw [ite_eq_left hcn'] at hv2
                  exact wp_v2Call hsub hv2 fun _ m3'' hr => hJd () m3'' hr)
                (fun hc0 => by
                  have hc0' : cur = 0#64 := hc0
                  rw [ite_eq_right (Classical.not_not.mpr hc0')] at hv2; exact hJd () m2'' hv2)
          · intro _ hJv
            dsimp only [afterNp] at hnp1
            exact wp_v2Eq32 (fun h10 => by
                have h10' : rc1 = 0#32 := h10; rw [ite_eq_left h10'] at hnp1
                exact wp_v2Call1 hsub hnp1 fun vid m2'' hvid =>
                  wp_join_group (ts := [i32]) (fun r m' => afterVid r.1 m')
                    (fun _ r m' ha => hJv r m' ha)
                    fun _ hJv1 => wp_v2Eq32 (fun hv2 => by
                        have hv2' : vid = 2#32 := hv2; rw [ite_eq_left hv2'] at hvid
                        exact hJv1 (15#32, ()) m2'' hvid)
                      (fun hv2 => by
                        have hv2' : vid ≠ 2#32 := hv2; rw [ite_eq_right hv2'] at hvid
                        exact wp_join_group (ts := [i32]) (fun r m' => afterVid r.1 m')
                          (fun _ r m' ha => hJv1 r m' ha)
                          fun _ hJv2 => wp_v2Eq32 (fun hv0 => by
                              have hv0' : vid = 0#32 := hv0; rw [ite_eq_left hv0'] at hvid
                              exact hJv2 (13#32, ()) m2'' hvid)
                            (fun hvn => by
                              have hvn' : vid ≠ 0#32 := hvn; rw [ite_eq_right hvn'] at hvid
                              exact h10'.symm ▸ hJv2 (0#32, ()) m2'' hvid)))
              (fun h1n => by
                have h1n' : rc1 ≠ 0#32 := h1n; rw [ite_eq_right h1n'] at hnp1
                exact hJv (rc1, ()) m1'' hnp1)
        · intro _ hJnp
          exact wp_v2Eq32 (fun ht0 => by
              have ht0' : rcT = 0#32 := ht0; rw [ite_eq_left ht0'] at hT
              exact wp_v2Rd64_off hT fun np hnp =>
                wp_v2Ult64 (fun hlti => by
                    have hlti' : i.ult np = true := hlti; rw [ite_eq_left hlti'] at hnp
                    exact hJnp (13#32, ()) m16' hnp)
                  (fun hgei => by
                    have hgei' : i.ult np = false := hgei
                    rw [ite_eq_right (by simp [hgei'])] at hnp
                    exact ht0'.symm ▸ hJnp (0#32, ()) m16' hnp))
            (fun htn => by
              have htn' : rcT ≠ 0#32 := htn; rw [ite_eq_right htn'] at hT
              exact hJnp (rcT, ()) m16' hT)
      · intro _ hTeleDone
        refine wp_loop_group (ts := [i32, i64, i64])
          (fun kt' xs ml => xs.1 = 0#32 ∧ v2IndCtorTeleLoop Γc st rt Pafter kt' xs.2.1 xs.2.2.1 ml)
          ?_ (fun _ hJ => hnf0'.symm ▸ hJ kt (0#32, t0, 0#64, ()) m15' ⟨rfl, hkt⟩)
        intro _ kt' ⟨rcT, cur, i, ⟨⟩⟩ mlt iht ⟨hrcT0, hTL⟩
        subst hrcT0
        have hTStep : v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1'' =>
            (tag ≠ 7#32 ∧ Pafter cur i 0#32 m1'') ∨
            (∃ kt'', kt'' < kt' ∧ tag = 7#32 ∧
              v2IndCtorTeleStep Γc st rt cur i Pafter
                (fun nxt => v2IndCtorTeleLoop Γc st rt Pafter kt'' nxt (i + 1#64)) m1'')) mlt := by
          cases kt' with
          | zero =>
            dsimp only [v2IndCtorTeleLoop] at hTL
            exact v2Call1_mono hTL fun _ _ h => Or.inl h
          | succ kt'' =>
            dsimp only [v2IndCtorTeleLoop] at hTL
            refine v2Call1_mono hTL fun tag m1'' htag => ?_
            by_cases ht7 : tag = 7#32
            · rw [ite_eq_left ht7] at htag; exact Or.inr ⟨kt'', Nat.lt_succ_self _, ht7, htag⟩
            · rw [ite_eq_right ht7] at htag; exact Or.inl ⟨ht7, htag⟩
        refine wp_v2Call1 hsub hTStep fun tag m1'' htag =>
          wp_v2Eq32 (fun ht7 => wp_v2Eq32 (fun _ => ?_) (fun hne => (hne rfl).elim))
            fun htn => by
              have htn' : tag ≠ 7#32 := htn
              rcases htag with ⟨_, hp⟩ | ⟨_, _, ht7, _⟩
              · exact hTeleDone (0#32, cur, i, ()) m1'' hp
              · exact (htn' ht7).elim
        have ht7' : tag = 7#32 := ht7
        rcases htag with ⟨hbad, _⟩ | ⟨kt'', hlt'', _, hBT⟩
        · exact (hbad ht7').elim
        dsimp only [v2IndCtorTeleStep] at hBT
        refine wp_v2Call1 hsub hBT fun dom m2'' hdom =>
          wp_join_group (ts := [i32, i64])
            (fun r mN => r.1 = 0#32 ∧ v2IndCtorTeleLoop Γc st rt Pafter kt'' r.2.1 (i + 1#64) mN)
            ?_ (fun _ hNext => ?_)
        · rintro _ ⟨rcN, curN, ⟨⟩⟩ mN ⟨hrcN, hN⟩
          exact wp_v2Add <| iht kt'' (rcN, curN, i + 1#64, ()) mN hlt'' ⟨hrcN, hN⟩
        refine wp_v2Rd64_off hdom fun np hnp => wp_v2Ult64 (fun hltp => ?_) fun hgep => ?_
        · have hltp' : i.ult np = true := hltp; rw [ite_eq_left hltp'] at hnp
          refine wp_v2Add <| wp_v2Rd64_arr hnp fun pi h11 =>
            wp_v2Call1 hsub h11 fun pnm m4'' h12 => wp_v2Call1 hsub h12 fun pty m5'' h13 =>
              wp_v2Call1 hsub h13 fun deq m6'' h14 => ?_
          rcases h14 with ⟨te, R, hm, hte⟩
          refine wp_v2Add <| wp_load_cell (by decide) hm <|
            wp_v2Ne32 (fun hten => by
                have hten' : te ≠ 0#32 := hten; rw [ite_eq_left hten'] at hte
                exact wp_v2Add <| wp_load_cell (by decide) hm <|
                  hTeleDone (te, cur, i, ()) m6'' hte) fun hte0 => ?_
          have hte0' : te = 0#32 := hte0
          rw [ite_eq_right (Classical.not_not.mpr hte0')] at hte
          refine wp_v2Eq32 (fun hd0 => by
              have hd0' : deq = 0#32 := hd0; rw [ite_eq_left hd0'] at hte
              exact hTeleDone (13#32, cur, i, ()) m6'' hte) fun hdn => ?_
          have hdn' : deq ≠ 0#32 := hdn; rw [ite_eq_right hdn'] at hte
          refine wp_v2Call1 hsub hte fun bd m8'' h15 => wp_v2Rd64_arr h15 fun pi2 h16 =>
            wp_v2Call1 hsub h16 fun nxt m9'' h17 => wp_v2Call hsub h17 fun _ m10'' h18 =>
              wp_v2Eq64 (fun hn0 => by
                  have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at h18
                  exact hTeleDone (15#32, 0#64, i, ()) m10'' h18) fun hnn => ?_
          have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at h18
          exact hNext (0#32, nxt, ()) m10'' ⟨rfl, h18⟩
        · have hgep' : i.ult np = false := hgep
          rw [ite_eq_right (by simp [hgep'])] at hnp
          refine wp_v2Rd64_off hnp fun np2 h11 => wp_v2Sub <|
            wp_v2Uge64 (fun hge => by
                have hge' : (i - np2).ult 64#64 = false := hge
                rw [ite_eq_left (by simp [hge'])] at h11
                exact hTeleDone (13#32, cur, i, ()) m2'' h11) fun hlt64 => ?_
          have hlt64' : (i - np2).ult 64#64 = true := hlt64
          rw [ite_eq_right (by simp [hlt64'])] at h11
          refine wp_v2Call1 hsub h11 fun dty m5'' hdty =>
            wp_v2Eq64 (fun hd0 => by
                have hd0' : dty = 0#64 := hd0; rw [ite_eq_left hd0'] at hdty
                exact wp_v2Rd32_off hdty fun te hte => hTeleDone (te, cur, i, ()) m5'' hte)
              fun hdn => ?_
          have hdn' : dty ≠ 0#64 := hdn; rw [ite_eq_right hdn'] at hdty
          refine wp_v2Call1 hsub hdty fun ds m6'' hds => wp_v2Call hsub hds fun _ m7'' h12 =>
            wp_v2Eq64 (fun hds0 => by
                have hds0' : ds = 0#64 := hds0; rw [ite_eq_left hds0'] at h12
                exact wp_v2Rd32_off h12 fun te hte => hTeleDone (te, cur, i, ()) m7'' hte)
              fun hdsn => ?_
          have hdsn' : ds ≠ 0#64 := hdsn; rw [ite_eq_right hdsn'] at h12
          dsimp only [v2IndCtorFieldUniv] at h12
          let afterUniv := v2IndCtorAfterUniv Γc st rt cur i dom ds Pafter
            (fun nxt => v2IndCtorTeleLoop Γc st rt Pafter kt'' nxt (i + 1#64))
          refine wp_join_group (ts := [i32]) (fun r m8'' => r.1 = 0#32 ∧ afterUniv m8'') ?_ ?_
          · rintro _ ⟨rcu, ⟨⟩⟩ m8'' ⟨hrcu, hu⟩
            subst hrcu
            dsimp only [afterUniv, v2IndCtorAfterUniv] at hu
            refine wp_v2Call hsub hu fun _ m9'' h13 =>
              wp_v2Call1 hsub h13 fun prc m10'' hprc =>
                wp_v2Ne32 (fun hpn => by
                    have hpn' : prc ≠ 0#32 := hpn; rw [ite_eq_left hpn'] at hprc
                    exact hTeleDone (prc, cur, i, ()) m10'' hprc) fun hp0 => ?_
            have hp0' : prc = 0#32 := hp0
            rw [ite_eq_right (Classical.not_not.mpr hp0')] at hprc
            refine wp_v2Call1 hsub hprc fun loc m11'' hloc =>
              wp_v2Eq64 (fun hl0 => by
                  have hl0' : loc = 0#64 := hl0; rw [ite_eq_left hl0'] at hloc
                  exact hTeleDone (15#32, cur, i, ()) m11'' hloc) fun hln => ?_
            have hln' : loc ≠ 0#64 := hln; rw [ite_eq_right hln'] at hloc
            refine wp_v2Call1 hsub hloc fun bd m12'' hbd =>
              wp_v2Call1 hsub hbd fun nxt m13'' hnxt =>
                wp_v2Call hsub hnxt fun _ m14'' h14 => wp_v2Call hsub h14 fun _ m15'' h15 =>
                  wp_v2Eq64 (fun hn0 => by
                      have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at h15
                      exact hTeleDone (15#32, 0#64, i, ()) m15'' h15) fun hnn => ?_
            have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at h15
            exact hp0'.symm ▸ hNext (0#32, nxt, ()) m15'' ⟨rfl, h15⟩
          · intro _ hAfterU
            refine wp_v2Rd32_off h12 fun imp himp =>
              wp_v2Eq32 (fun hi0 => ?_) fun hin => by
                have hin' : imp ≠ 0#32 := hin; rw [ite_eq_right hin'] at himp
                exact hAfterU (0#32, ()) m7'' ⟨rfl, himp⟩
            have hi0' : imp = 0#32 := hi0; rw [ite_eq_left hi0'] at himp
            refine wp_v2Rd64_off himp fun pool h13 => wp_v2Rd64_off h13 fun rl h14 =>
              wp_v2Call1 hsub h14 fun dsl m8'' h15 => wp_v2Call1 hsub h15 fun geq m9'' hgeq =>
                wp_v2Eq32 (fun hg2 => by
                    have hg2' : geq = 2#32 := hg2; rw [ite_eq_left hg2'] at hgeq
                    exact wp_v2Call hsub hgeq fun _ m10'' hp =>
                      hTeleDone (15#32, cur, i, ()) m10'' hp) fun hg2 => ?_
            have hg2' : geq ≠ 2#32 := hg2; rw [ite_eq_right hg2'] at hgeq
            refine wp_join_group (ts := [i32]) (fun r m9a => r.1 = 0#32 ∧ afterUniv m9a)
              (by rintro _ ⟨rcu, ⟨⟩⟩ m9a h; exact hAfterU (rcu, ()) m9a h) fun _ hAfterU2 =>
              wp_v2Eq32 (fun hg0 => ?_) (fun hgn => by
                  have hgn' : geq ≠ 0#32 := hgn; rw [ite_eq_right hgn'] at hgeq
                  exact hAfterU2 (0#32, ()) m9'' ⟨rfl, hgeq⟩)
            have hg0' : geq = 0#32 := hg0; rw [ite_eq_left hg0'] at hgeq
            refine wp_join_group (ts := [i32, i32]) (fun r m10'' =>
                r.1 = 0#32 ∧ (if r.2.1 = 0#32 then
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ())
                    (fun _ => Pafter cur i 13#32) m10''
                else afterUniv m10'')) ?_ ?_
            · rintro _ ⟨rcu, pok, ⟨⟩⟩ m10'' ⟨hrcu, hpok⟩
              subst hrcu
              exact wp_v2Eq32 (fun hp0 => by
                  have hp0' : pok = 0#32 := hp0; rw [ite_eq_left hp0'] at hpok
                  exact wp_v2Call hsub hpok fun _ m11'' hp =>
                    hTeleDone (13#32, cur, i, ()) m11'' hp)
                (fun hpn => by
                  have hpn' : pok ≠ 0#32 := hpn; rw [ite_eq_right hpn'] at hpok
                  exact hAfterU2 (0#32, ()) m10'' ⟨rfl, hpok⟩)
            · intro _ hPok
              exact wp_v2Rd32_off hgeq fun hle hhle =>
                wp_v2Eq32 (fun hle0 => by
                    have hle0' : hle = 0#32 := hle0; rw [ite_eq_left hle0'] at hhle
                    exact wp_v2Rd32_off hhle fun hp hhp =>
                      wp_v2Eq32 (fun hp0 => by
                          have hp0' : hp = 0#32 := hp0; rw [ite_eq_left hp0'] at hhp
                          exact wp_v2Rd64_off hhp fun rl2 hrl2 =>
                            wp_v2Call1 hsub hrl2 fun z0 m10'' hz0 =>
                              wp_v2Eq32 (fun hz2 => by
                                  have hz2' : z0 = 2#32 := hz2; rw [ite_eq_left hz2'] at hz0
                                  exact wp_v2Call hsub hz0 fun _ m11'' hp =>
                                    hTeleDone (15#32, cur, i, ()) m11'' hp)
                                (fun hz2n => by
                                  have hz2n' : z0 ≠ 2#32 := hz2n; rw [ite_eq_right hz2n'] at hz0
                                  exact hPok (0#32, z0, ()) m10'' ⟨rfl, hz0⟩))
                        (fun hpn => by
                          have hpn' : hp ≠ 0#32 := hpn; rw [ite_eq_right hpn'] at hhp
                          exact hPok (0#32, 0#32, ()) m9'' ⟨rfl, hhp⟩))
                  (fun hlen => by
                    have hlen' : hle ≠ 0#32 := hlen; rw [ite_eq_right hlen'] at hhle
                    exact hPok (0#32, 0#32, ()) m9'' ⟨rfl, hhle⟩)
    · intro _ hDupDone
      refine wp_loop_group (ts := [i64])
        (fun kd' xs mld => v2IndCtorDupLoop Γc st seen_n cnm afterDup kd' xs.1 mld)
        ?_ (fun _ hJ => hJ kd (0#64, ()) m4' hkd)
      intro _ kd' ⟨sj, ⟨⟩⟩ mld ihd hD
      have hDStep :
          (∃ kd'', kd'' < kd' ∧ sj.ult seen_n = true ∧
            v2Rd64 (st + 8#64) (fun pool =>
              v2Rd64 (st + 1584#64 + sj * 8#64) (fun sc =>
                v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, sc, cnm, ()) (fun eq m1'' =>
                  if eq ≠ 0#32 then afterDup 13#32 m1''
                  else v2IndCtorDupLoop Γc st seen_n cnm afterDup kd'' (sj + 1#64) m1''))) mld) ∨
          (sj.ult seen_n = false ∧ afterDup 0#32 mld) := by
        cases kd' with
        | zero => exact Or.inr ⟨Bool.eq_false_iff.mpr hD.1, hD.2⟩
        | succ kd'' =>
          dsimp only [v2IndCtorDupLoop] at hD
          by_cases hc : sj.ult seen_n = true
          · rw [ite_eq_left hc] at hD; exact Or.inl ⟨kd'', Nat.lt_succ_self _, hc, hD⟩
          · rw [ite_eq_right hc] at hD; exact Or.inr ⟨Bool.eq_false_iff.mpr hc, hD⟩
      refine wp_v2Ult64 (fun hltj => ?_) fun hgej => ?_
      · rcases hDStep with ⟨kd'', hlt'', _, hBD⟩ | ⟨hbad, _⟩
        · exact wp_v2Rd64_off hBD fun pool h1 => wp_v2Rd64_arr h1 fun sc h2 =>
            wp_v2Call1 hsub h2 fun eq m1'' heq =>
              wp_v2Ne32 (fun heqn => by
                  have heqn' : eq ≠ 0#32 := heqn; rw [ite_eq_left heqn'] at heq
                  exact hDupDone (13#32, sj, ()) m1'' heq)
                (fun heq0 => by
                  have heq0' : eq = 0#32 := heq0
                  rw [ite_eq_right (Classical.not_not.mpr heq0')] at heq
                  exact wp_v2Add <| ihd kd'' (sj + 1#64, ()) m1'' hlt'' heq)
        · have hltj' : sj.ult seen_n = true := hltj; rw [hltj'] at hbad; cases hbad
      · rcases hDStep with ⟨_, _, hbad, _⟩ | ⟨_, h0⟩
        · have hgej' : sj.ult seen_n = false := hgej; rw [hbad] at hgej'; cases hgej'
        · exact hrc0'.symm ▸ hDupDone (0#32, sj, ()) mld h0

/-! ## 2. `lk_v2_ind_declare_ind_ctors` (`27/32`) -/

/-- Reverse-order constructor-name list builder in `lk_v2_ind_declare_ind_ctors`. -/
@[expose] def v2IndBuildCnListLoop (Γc : Env) (st rt all : BitVec 64)
    (onDone : BitVec 64 → Mem 64 → Prop) (onOom : Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, ci_idx, cn_list, m => ¬ ((0#64 : BitVec 64).ult ci_idx = true) ∧ onDone cn_list m
  | k + 1, ci_idx, cn_list, m =>
      if (0#64 : BitVec 64).ult ci_idx = true then
        let j := ci_idx - 1#64
        v2Rd64 (st + 1584#64 + j * 8#64) (fun cnm =>
          v2Call0 Γc "lk_inc" [i64] (cnm, ()) fun m1 =>
            v2Call1 Γc "lk_list_cons" [i64, i64, i64] i64 (rt, cnm, cn_list, ()) (fun node m2 =>
              if node = 0#64 then
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, all, ()) (fun _ => onOom) m2
              else v2IndBuildCnListLoop Γc st rt all onDone onOom k j node m2) m1) m
      else onDone cn_list m

/-- Syntactic `FORALLE` arity counter loop in `lk_v2_ind_declare_ind_ctors`. -/
@[expose] def v2IndCtorArityLoop (Γc : Env) (onDone : BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, t, arity, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (t, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone arity m1
        else v2Call1 Γc "lk_obj_tag" [i64] i32 (t, ()) (fun tag m2 =>
          tag ≠ 7#32 ∧ onDone arity m2) m1) m
  | k + 1, t, arity, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (t, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone arity m1
        else v2Call1 Γc "lk_obj_tag" [i64] i32 (t, ()) (fun tag m2 =>
          if tag ≠ 7#32 then onDone arity m2
          else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (t, 2#32, ()) (fun bd m3 =>
            v2IndCtorArityLoop Γc onDone k bd (arity + 1#64) m3) m2) m1) m

/-- Single constructor `.ctorInfo` declaration step in `lk_v2_ind_declare_ind_ctors`. -/
@[expose] def v2IndDeclOneCtor (Γc : Env) (st rt cs cidx cnm cty arity : BitVec 64)
    (Q : Post [i32]) (onNext : BitVec 64 → Mem 64 → Prop) (m5 : Mem 64) : Prop :=
  v2Rd64 (st + 48#64) (fun np m6 =>
    if arity.ult np = true then Q (13#32, ()) m6
    else v2Call0 Γc "lk_inc" [i64] (cnm, ()) (fun m7 =>
      v2Rd64 (st + 40#64) (fun lps1 =>
        v2Call0 Γc "lk_inc" [i64] (lps1, ()) (fun m8 =>
          v2Call0 Γc "lk_inc" [i64] (cty, ()) (fun m9 =>
            v2Rd64 (st + 40#64) (fun lps2 =>
              v2Call1 Γc "lk_cval_mk" [i64, i64, i64, i64] i64 (rt, cnm, lps2, cty, ())
                (fun ccval m10 =>
                  if ccval = 0#64 then Q (15#32, ()) m10
                  else v2Rd64 (st + 64#64) (fun inm1 =>
                    v2Call0 Γc "lk_inc" [i64] (inm1, ()) (fun m11 =>
                      v2Rd64 (st + 64#64) (fun inm2 =>
                        v2Call1 Γc "lk_box" [i64] i64 (cidx, ()) (fun bc m12 =>
                          v2Rd64 (st + 48#64) (fun np1 =>
                            v2Call1 Γc "lk_box" [i64] i64 (np1, ()) (fun bnp m13 =>
                              v2Rd64 (st + 48#64) (fun np2 =>
                                v2Call1 Γc "lk_box" [i64] i64 (arity - np2, ()) (fun bnf m14 =>
                                  v2Call1 Γc "lk_ctor_val_mk" [i64, i64, i64, i64, i64, i64] i64
                                    (rt, ccval, inm2, bc, bnp, bnf, ()) (fun cv0 m15 =>
                                      v2Call1 Γc "lk_ctor_val_set_unsafe" [i64, i32] i64
                                        (cv0, 0#32, ()) (fun cv1 m16 =>
                                          if cv1 = 0#64 then Q (15#32, ()) m16
                                          else v2Call1 Γc "lk_cinfo_mk_ctor" [i64, i64] i64
                                            (rt, cv1, ()) (fun cci m17 =>
                                              if cci = 0#64 then Q (15#32, ()) m17
                                              else v2Call1 Γc "lk_v2_ind_add_const"
                                                [i64, i64, i64] i32 (st, cci, cnm, ())
                                                (fun rc m18 =>
                                                  v2Call Γc "lk_dec" [i64, i64] [i32]
                                                    (rt, cci, ()) (fun _ m19 =>
                                                      if rc ≠ 0#32 then Q (rc, ()) m19
                                                      else v2Call1 Γc "lk_ctor_get" [i64, i32] i64
                                                        (cs, 1#32, ()) onNext m19) m18) m17) m16)
                                        m15) m14)) m13)) m12)) m11)) m10)) m9) m8)) m7) m6) m5

/-- Constructor `.ctorInfo` declaration loop in `lk_v2_ind_declare_ind_ctors`. -/
@[expose] def v2IndDeclareCtorsLoop (Γc : Env) (st rt : BitVec 64) (Q : Post [i32]) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cs, _, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 => sc ≠ 0#32 ∧ Q (0#32, ()) m1) m
  | k + 1, cs, cidx, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
        if sc ≠ 0#32 then Q (0#32, ()) m1
        else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun cnstr m2 =>
          v2Call1 Γc "lk_ctor_decl_name" [i64] i64 (cnstr, ()) (fun cnm m3 =>
            v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (cnstr, ()) (fun cty m4 =>
              ∃ ka, v2IndCtorArityLoop Γc (fun arity m5 =>
                v2IndDeclOneCtor Γc st rt cs cidx cnm cty arity Q
                  (fun tl m20 => v2IndDeclareCtorsLoop Γc st rt Q k tl (cidx + 1#64) m20) m5)
                ka cty 0#64 m4) m3) m2) m1) m

/-- Lean 4.38.0 `InductVal` flags packing bitmask matching `SimpleInductV2.lean:1022-1023`. -/
@[expose] def v2IndPackFlags (isRec isImp isK hasProjs hasEta hasLE : BitVec 32) : BitVec 32 :=
  (isRec &&& 1#32) ||| ((isImp &&& 1#32) <<< 2) ||| ((isK &&& 1#32) <<< 3) |||
    ((hasProjs &&& 1#32) <<< 4) ||| ((hasEta &&& 1#32) <<< 5) ||| ((hasLE &&& 1#32) <<< 6)

/-- Post-`cn_list` `.inductInfo` declaration + ctor loop in `lk_v2_ind_declare_ind_ctors`. -/
@[expose] def v2IndDeclIndTail (Γc : Env) (st rt all : BitVec 64) (Q : Post [i32])
    (cnList : BitVec 64) (m6 : Mem 64) : Prop :=
  v2Rd64 (st + 64#64) (fun inm3 =>
    v2Call0 Γc "lk_inc" [i64] (inm3, ()) <|
      v2Rd64 (st + 40#64) fun lps1 =>
        v2Call0 Γc "lk_inc" [i64] (lps1, ()) <|
          v2Rd64 (st + 72#64) fun oty1 =>
            v2Call0 Γc "lk_inc" [i64] (oty1, ()) <|
              v2Rd64 (st + 64#64) fun inm4 =>
                v2Rd64 (st + 40#64) fun lps2 =>
                  v2Rd64 (st + 72#64) fun oty2 =>
                    v2Call1 Γc "lk_cval_mk" [i64, i64, i64, i64] i64 (rt, inm4, lps2, oty2, ())
                      fun cval m10 =>
                        if cval = 0#64 then
                          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, all, ()) (fun _ =>
                            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cnList, ()) fun _ =>
                              Q (15#32, ())) m10
                        else v2Rd32 (st + 160#64) (fun isRec =>
                          v2Rd32 (st + 140#64) fun isImp =>
                            v2Rd32 (st + 144#64) fun isK =>
                              v2Rd32 (st + 148#64) fun hasProjs =>
                                v2Rd32 (st + 152#64) fun hasEta =>
                                  v2Rd32 (st + 156#64) fun hasLE =>
                                    v2Rd64 (st + 48#64) fun np =>
                                      v2Call1 Γc "lk_box" [i64] i64 (np, ()) fun bnp =>
                                        v2Rd64 (st + 216#64) fun ni =>
                                          v2Call1 Γc "lk_box" [i64] i64 (ni, ()) fun bni =>
                                            v2Call1 Γc "lk_induct_val_mk"
                                              [i64, i64, i64, i64, i64, i64] i64
                                              (rt, cval, bnp, bni, all, cnList, ()) fun iv0 =>
                                              v2Call1 Γc "lk_box" [i64] i64 (0#64, ()) fun b0 =>
                                                v2Call1 Γc "lk_induct_val_finish"
                                                  [i64, i64, i64, i32] i64
                                                  (rt, iv0, b0,
                                                    v2IndPackFlags isRec isImp isK
                                                      hasProjs hasEta hasLE, ()) fun iv1 m15 =>
                                                  if iv1 = 0#64 then Q (15#32, ()) m15
                                                  else v2Call1 Γc "lk_cinfo_mk_induct"
                                                    [i64, i64] i64 (rt, iv1, ()) (fun ici m16 =>
                                                      if ici = 0#64 then Q (15#32, ()) m16
                                                      else v2Rd64 (st + 64#64) (fun inm5 =>
                                                        v2Call1 Γc "lk_v2_ind_add_const"
                                                          [i64, i64, i64] i32 (st, ici, inm5, ())
                                                          fun rc =>
                                                          v2Call Γc "lk_dec" [i64, i64] [i32]
                                                            (rt, ici, ()) fun _ m18 =>
                                                            if rc ≠ 0#32 then Q (rc, ()) m18
                                                            else v2Rd64 (st + 80#64) (fun cs0 m19 =>
                                                              ∃ kc, v2IndDeclareCtorsLoop Γc st rt
                                                                Q kc cs0 0#64 m19) m18) m16) m15)
                          m10) m6

/-- CPS spec for `lk_v2_ind_declare_ind_ctors(st)`. -/
@[expose] def v2IndDeclareIndCtorsSpec (Γc : Env) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2Rd64 (st + 64#64) (fun inm1 =>
        v2Call0 Γc "lk_inc" [i64] (inm1, ()) (fun m1 =>
          v2Rd64 (st + 64#64) (fun inm2 =>
            v2Call1 Γc "lk_list_nil" [] i64 () (fun nil0 m2 =>
              v2Call1 Γc "lk_list_cons" [i64, i64, i64] i64 (rt, inm2, nil0, ()) (fun all m3 =>
                if all = 0#64 then Q (15#32, ()) m3
                else v2Call1 Γc "lk_list_nil" [] i64 () (fun nil1 m4 =>
                  v2Rd64 (st + 88#64) (fun nc m5 =>
                    ∃ kb, v2IndBuildCnListLoop Γc st rt all (v2IndDeclIndTail Γc st rt all Q)
                      (Q (15#32, ())) kb nc nil1 m5) m4) m3) m2)) m1))) m

private theorem wp_v2And32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a &&& b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (Arg.var a, Arg.imm b, ())) k) m := by
  rw [wp_let_and_eq]; exact hk

private theorem wp_v2Or32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a ||| b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i32) (Arg.var a, Arg.var b, ())) k) m := by
  rw [wp_let_or_eq]; exact hk

private theorem wp_v2Shl32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a <<< (b.toNat % 32), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i32) (Arg.var a, Arg.imm b, ())) k) m := by
  rw [wp_let_shl_eq]; exact hk

/-- Function `27/32`: `lk_v2_ind_declare_ind_ctors` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_declare_ind_ctors_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndDeclareIndCtorsSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_declare_ind_ctors.body xs m Q X := by
  dsimp [lk_v2_ind_declare_ind_ctors]; rintro ⟨st, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_declare_ind_ctors_body; dsimp only [v2IndDeclareIndCtorsSpec] at h
  refine wp_v2Rd64 h fun rt h0 => wp_v2Rd64_off h0 fun inm1 h1 =>
    wp_v2Call0 hsub h1 fun m1 h2 => wp_v2Rd64_off h2 fun inm2 h3 =>
      wp_v2Call1 hsub h3 fun nil0 m2 h4 => wp_v2Call1 hsub h4 fun all m3 hall =>
        wp_v2Eq64 (fun ha0 => by
            have ha0' : all = 0#64 := ha0; rw [ite_eq_left ha0'] at hall; exact hall)
          fun han => ?_
  have han' : all ≠ 0#64 := han; rw [ite_eq_right han'] at hall
  refine wp_v2Call1 hsub hall fun nil1 m4 h5 => wp_v2Rd64_off h5 fun nc ⟨kb, hkb⟩ => ?_
  let onTail := v2IndDeclIndTail Γc st rt all Q
  refine wp_loop_group (ts := [i64, i64])
    (fun kb' xs ml => v2IndBuildCnListLoop Γc st rt all onTail (Q (15#32, ())) kb'
      xs.2.1 xs.1 ml)
    ?_ (fun _ hJ => hJ kb (nil1, nc, ()) m4 hkb)
  intro _ kb' ⟨cnList, ciIdx, ⟨⟩⟩ ml ihb hBL
  have hBStep :
      (∃ kb'', kb'' < kb' ∧ (0#64 : BitVec 64).ult ciIdx = true ∧
        let j := ciIdx - 1#64
        v2Rd64 (st + 1584#64 + j * 8#64) (fun cnm =>
          v2Call0 Γc "lk_inc" [i64] (cnm, ()) fun m1' =>
            v2Call1 Γc "lk_list_cons" [i64, i64, i64] i64 (rt, cnm, cnList, ()) (fun node m2' =>
              if node = 0#64 then
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, all, ()) (fun _ => Q (15#32, ())) m2'
              else v2IndBuildCnListLoop Γc st rt all onTail (Q (15#32, ())) kb'' j node m2')
              m1') ml) ∨
      (¬ ((0#64 : BitVec 64).ult ciIdx = true) ∧ onTail cnList ml) := by
    cases kb' with
    | zero => exact Or.inr hBL
    | succ kb'' =>
      dsimp only [v2IndBuildCnListLoop] at hBL
      by_cases hgt : (0#64 : BitVec 64).ult ciIdx = true
      · rw [ite_eq_left hgt] at hBL; exact Or.inl ⟨kb'', Nat.lt_succ_self kb'', hgt, hBL⟩
      · rw [ite_eq_right hgt] at hBL; exact Or.inr ⟨hgt, hBL⟩
  refine wp_v2Ugt64 (fun hgt => ?_) fun hle => ?_
  · rcases hBStep with ⟨kb'', hlt'', _, hBody⟩ | ⟨hbad, _⟩
    · exact wp_v2Sub <| wp_v2Rd64_arr hBody fun cnm h4 =>
        wp_v2Call0 hsub h4 fun m1' h5 => wp_v2Call1 hsub h5 fun node m2' hnode =>
          wp_v2Eq64 (fun hn0 => by
              have hn0' : node = 0#64 := hn0; rw [ite_eq_left hn0'] at hnode
              exact wp_v2Call hsub hnode fun _ m3' hQ => hQ)
            (fun hnn => by
              have hnn' : node ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at hnode
              exact ihb kb'' (node, ciIdx - 1#64, ()) m2' hlt'' hnode)
    · exact (hbad hgt).elim
  · rcases hBStep with ⟨_, _, hbad, _⟩ | ⟨_, hT⟩
    · have hle' : (0#64 : BitVec 64).ult ciIdx = false := hle; rw [hbad] at hle'; cases hle'
    dsimp only [onTail, v2IndDeclIndTail] at hT
    refine wp_v2Rd64_off hT fun inm3 h6 => wp_v2Call0 hsub h6 fun m7 h7 =>
      wp_v2Rd64_off h7 fun lps1 h8 => wp_v2Call0 hsub h8 fun m8 h9 =>
        wp_v2Rd64_off h9 fun oty1 h10 => wp_v2Call0 hsub h10 fun m9 h11 =>
          wp_v2Rd64_off h11 fun inm4 h12 => wp_v2Rd64_off h12 fun lps2 h13 =>
            wp_v2Rd64_off h13 fun oty2 h14 => wp_v2Call1 hsub h14 fun cval m10 hcval =>
              wp_v2Eq64 (fun hc0 => by
                  have hc0' : cval = 0#64 := hc0; rw [ite_eq_left hc0'] at hcval
                  exact wp_v2Call hsub hcval fun _ m11 h15 =>
                    wp_v2Call hsub h15 fun _ m12 h16 => h16) fun hcn => ?_
    have hcn' : cval ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at hcval
    refine wp_v2Rd32_off hcval fun isRec h15 => wp_v2And32 <|
      wp_v2Rd32_off h15 fun isImp h16 => wp_v2And32 <| wp_v2Shl32 <| wp_v2Or32 <|
        wp_v2Rd32_off h16 fun isK h17 => wp_v2And32 <| wp_v2Shl32 <| wp_v2Or32 <|
          wp_v2Rd32_off h17 fun hasProjs h18 => wp_v2And32 <| wp_v2Shl32 <| wp_v2Or32 <|
            wp_v2Rd32_off h18 fun hasEta h19 => wp_v2And32 <| wp_v2Shl32 <| wp_v2Or32 <|
              wp_v2Rd32_off h19 fun hasLE h20 => wp_v2And32 <| wp_v2Shl32 <| wp_v2Or32 <|
                wp_v2Rd64_off h20 fun np h21 => wp_v2Call1 hsub h21 fun bnp m11 h22 =>
                  wp_v2Rd64_off h22 fun ni h23 => wp_v2Call1 hsub h23 fun bni m12 h24 =>
                    wp_v2Call1 hsub h24 fun iv0 m13 h25 =>
                      wp_v2Call1 hsub h25 fun b0 m14 h26 =>
                        wp_v2Call1 hsub h26 fun iv1 m15 hiv1 =>
                          wp_v2Eq64 (fun hv0 => by
                              have hv0' : iv1 = 0#64 := hv0; rw [ite_eq_left hv0'] at hiv1
                              exact hiv1) fun hvn => ?_
    have hvn' : iv1 ≠ 0#64 := hvn; rw [ite_eq_right hvn'] at hiv1
    refine wp_v2Call1 hsub hiv1 fun ici m16 hici =>
      wp_v2Eq64 (fun hi0 => by
          have hi0' : ici = 0#64 := hi0; rw [ite_eq_left hi0'] at hici; exact hici) fun hin => ?_
    have hin' : ici ≠ 0#64 := hin; rw [ite_eq_right hin'] at hici
    refine wp_v2Rd64_off hici fun inm5 h27 => wp_v2Call1 hsub h27 fun rc m17 h28 =>
      wp_v2Call hsub h28 fun _ m18 hrc =>
        wp_v2Ne32 (fun hrcn => by
            have hrcn' : rc ≠ 0#32 := hrcn; rw [ite_eq_left hrcn'] at hrc; exact hrc)
          fun hrc0 => ?_
    have hrc0' : rc = 0#32 := hrc0; rw [ite_eq_right (Classical.not_not.mpr hrc0')] at hrc
    refine wp_v2Rd64_off hrc fun cs0 ⟨kc, hkc⟩ =>
      wp_loop_group (ts := [i32, i64, i64])
        (fun kc' xs ml2 => v2IndDeclareCtorsLoop Γc st rt Q kc' xs.2.2.1 xs.2.1 ml2)
        ?_ (fun _ hJ => hJ kc (rc, 0#64, cs0, ()) m18 hkc)
    intro _ kc' ⟨rcL, cidx, cs, ⟨⟩⟩ ml2 ihc hCL
    have hCStep : v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1' =>
        (sc ≠ 0#32 ∧ Q (0#32, ()) m1') ∨
        (∃ kc'', kc'' < kc' ∧ sc = 0#32 ∧
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun cnstr m2' =>
            v2Call1 Γc "lk_ctor_decl_name" [i64] i64 (cnstr, ()) (fun cnm m3' =>
              v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (cnstr, ()) (fun cty m4' =>
                ∃ ka, v2IndCtorArityLoop Γc (fun arity m5' =>
                  v2IndDeclOneCtor Γc st rt cs cidx cnm cty arity Q
                    (fun tl m20' => v2IndDeclareCtorsLoop Γc st rt Q kc'' tl (cidx + 1#64) m20')
                    m5') ka cty 0#64 m4') m3') m2') m1')) ml2 := by
      cases kc' with
      | zero =>
        dsimp only [v2IndDeclareCtorsLoop] at hCL
        exact v2Call1_mono hCL fun _ _ h => Or.inl h
      | succ kc'' =>
        dsimp only [v2IndDeclareCtorsLoop] at hCL
        refine v2Call1_mono hCL fun sc m1' h1 => ?_
        by_cases hsc : sc ≠ 0#32
        · rw [ite_eq_left hsc] at h1; exact Or.inl ⟨hsc, h1⟩
        · rw [ite_eq_right hsc] at h1
          exact Or.inr ⟨kc'', Nat.lt_succ_self kc'', Classical.not_not.mp hsc, h1⟩
    refine wp_v2Call1 hsub hCStep fun sc m1' hsc =>
      wp_v2Eq32 (fun hsc0 => ?_) fun hscn => by
        have hscn' : sc ≠ 0#32 := hscn
        rcases hsc with ⟨_, hQ⟩ | ⟨_, _, h0, _⟩
        · exact hQ
        · exact (hscn' h0).elim
    have hsc0' : sc = 0#32 := hsc0
    rcases hsc with ⟨hbad, _⟩ | ⟨kc'', hlt'', _, hBody⟩
    · exact (hbad hsc0').elim
    refine wp_v2Call1 hsub hBody fun cnstr m2' h2 =>
      wp_v2Call1 hsub h2 fun cnm m3' h3 => wp_v2Call1 hsub h3 fun cty m4' ⟨ka, hka⟩ => ?_
    let onArity : BitVec 64 → Mem 64 → Prop := fun arity m5' =>
      v2IndDeclOneCtor Γc st rt cs cidx cnm cty arity Q
        (fun tl m20' => v2IndDeclareCtorsLoop Γc st rt Q kc'' tl (cidx + 1#64) m20') m5'
    refine wp_loop_group (ts := [i64, i64])
      (fun ka' xs ma => v2IndCtorArityLoop Γc onArity ka' xs.2.1 xs.1 ma)
      ?_ (fun _ hJ => hJ ka (0#64, cty, ()) m4' hka)
    intro _ ka' ⟨arity, t, ⟨⟩⟩ ma iha hAL
    refine wp_join_group (ts := []) (fun _ m5' => onArity arity m5') ?_ ?_
    · rintro _ ⟨⟩ m5' hA
      dsimp only [onArity, v2IndDeclOneCtor] at hA
      refine wp_v2Rd64_off hA fun np hnp =>
        wp_v2Ult64 (fun hlta => by
            have hlta' : arity.ult np = true := hlta; rw [ite_eq_left hlta'] at hnp; exact hnp)
          fun hgea => ?_
      have hgea' : arity.ult np = false := hgea
      rw [ite_eq_right (by simp [hgea'])] at hnp
      refine wp_v2Call0 hsub hnp fun m7' h4 => wp_v2Rd64_off h4 fun lps1 h5 =>
        wp_v2Call0 hsub h5 fun m8' h6 => wp_v2Call0 hsub h6 fun m9' h7 =>
          wp_v2Rd64_off h7 fun lps2 h8 => wp_v2Call1 hsub h8 fun ccval m10' hcc =>
            wp_v2Eq64 (fun hcc0 => by
                have hcc0' : ccval = 0#64 := hcc0; rw [ite_eq_left hcc0'] at hcc; exact hcc)
              fun hccn => ?_
      have hccn' : ccval ≠ 0#64 := hccn; rw [ite_eq_right hccn'] at hcc
      refine wp_v2Rd64_off hcc fun inm1 h9 => wp_v2Call0 hsub h9 fun m11' h10 =>
        wp_v2Rd64_off h10 fun inm2 h11 => wp_v2Call1 hsub h11 fun bc m12' h12 =>
          wp_v2Rd64_off h12 fun np1 h13 => wp_v2Call1 hsub h13 fun bnp m13' h14 =>
            wp_v2Rd64_off h14 fun np2 h15 => wp_v2Sub <|
              wp_v2Call1 hsub h15 fun bnf m14' h16 =>
                wp_v2Call1 hsub h16 fun cv0 m15' h17 =>
                  wp_v2Call1 hsub h17 fun cv1 m16' hcv1 =>
                    wp_v2Eq64 (fun hcv0 => by
                        have hcv0' : cv1 = 0#64 := hcv0; rw [ite_eq_left hcv0'] at hcv1
                        exact hcv1) fun hcvn => ?_
      have hcvn' : cv1 ≠ 0#64 := hcvn; rw [ite_eq_right hcvn'] at hcv1
      refine wp_v2Call1 hsub hcv1 fun cci m17' hcci =>
        wp_v2Eq64 (fun hci0 => by
            have hci0' : cci = 0#64 := hci0; rw [ite_eq_left hci0'] at hcci; exact hcci)
          fun hcin => ?_
      have hcin' : cci ≠ 0#64 := hcin; rw [ite_eq_right hcin'] at hcci
      refine wp_v2Call1 hsub hcci fun rc2 m18' h18 =>
        wp_v2Call hsub h18 fun _ m19' hrc2 =>
          wp_v2Ne32 (fun hr2n => by
              have hr2n' : rc2 ≠ 0#32 := hr2n; rw [ite_eq_left hr2n'] at hrc2; exact hrc2)
            fun hr20 => ?_
      have hr20' : rc2 = 0#32 := hr20
      rw [ite_eq_right (Classical.not_not.mpr hr20')] at hrc2
      exact wp_v2Add <| wp_v2Call1 hsub hrc2 fun tl m20' htl =>
        ihc kc'' (rc2, cidx + 1#64, tl, ()) m20' hlt'' htl
    · intro _ hArDone
      have hAStep : v2Call1 Γc "lk_is_scalar" [i64] i32 (t, ()) (fun sc m1'' =>
          (sc ≠ 0#32 ∧ onArity arity m1'') ∨
          (sc = 0#32 ∧ v2Call1 Γc "lk_obj_tag" [i64] i32 (t, ()) (fun tag m2'' =>
            (tag ≠ 7#32 ∧ onArity arity m2'') ∨
            (∃ ka'', ka'' < ka' ∧ tag = 7#32 ∧
              v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (t, 2#32, ()) (fun bd m3'' =>
                v2IndCtorArityLoop Γc onArity ka'' bd (arity + 1#64) m3'') m2'')) m1'')) ma := by
        cases ka' with
        | zero =>
          dsimp only [v2IndCtorArityLoop] at hAL
          refine v2Call1_mono hAL fun sc m1'' h1 => ?_
          by_cases hsc : sc ≠ 0#32
          · rw [ite_eq_left hsc] at h1; exact Or.inl ⟨hsc, h1⟩
          · rw [ite_eq_right hsc] at h1
            exact Or.inr ⟨Classical.not_not.mp hsc, v2Call1_mono h1 fun _ _ h2 => Or.inl h2⟩
        | succ ka'' =>
          dsimp only [v2IndCtorArityLoop] at hAL
          refine v2Call1_mono hAL fun sc m1'' h1 => ?_
          by_cases hsc : sc ≠ 0#32
          · rw [ite_eq_left hsc] at h1; exact Or.inl ⟨hsc, h1⟩
          · rw [ite_eq_right hsc] at h1
            refine Or.inr ⟨Classical.not_not.mp hsc, v2Call1_mono h1 fun tag m2'' h2 => ?_⟩
            by_cases htn : tag ≠ 7#32
            · rw [ite_eq_left htn] at h2; exact Or.inl ⟨htn, h2⟩
            · rw [ite_eq_right htn] at h2
              exact Or.inr ⟨ka'', Nat.lt_succ_self ka'', Classical.not_not.mp htn, h2⟩
      refine wp_v2Call1 hsub hAStep fun sc m1'' hsc =>
        wp_v2Eq32 (fun hsc0 => ?_) fun hscn => by
          have hscn' : sc ≠ 0#32 := hscn
          rcases hsc with ⟨_, hA⟩ | ⟨h0, _⟩
          · exact hArDone () m1'' hA
          · exact (hscn' h0).elim
      have hsc0' : sc = 0#32 := hsc0
      rcases hsc with ⟨hbad, _⟩ | ⟨_, hTag⟩
      · exact (hbad hsc0').elim
      refine wp_v2Call1 hsub hTag fun tag m2'' htag =>
        wp_v2Eq32 (fun ht7 => ?_) fun htn => by
          have htn' : tag ≠ 7#32 := htn
          rcases htag with ⟨_, hA⟩ | ⟨_, _, h7, _⟩
          · exact hArDone () m2'' hA
          · exact (htn' h7).elim
      have ht7' : tag = 7#32 := ht7
      rcases htag with ⟨hbad, _⟩ | ⟨ka'', hlt'', _, hNext⟩
      · exact (hbad ht7').elim
      exact wp_v2Call1 hsub hNext fun bd m3'' hbd =>
        wp_v2Add <| iha ka'' (arity + 1#64, bd, ()) m3'' hlt'' hbd

end

#assert_std3 v2IndCtorDupLoop
#assert_std3 v2IndCtorFieldUniv
#assert_std3 v2IndCtorAfterUniv
#assert_std3 v2IndCtorTeleStep
#assert_std3 v2IndCtorTeleLoop
#assert_std3 v2IndCtorAfterTele
#assert_std3 v2IndCtorOnFresh
#assert_std3 v2IndCtorAfterDup
#assert_std3 v2IndCheckCtorsLoop
#assert_std3 v2IndCheckCtorsEnd
#assert_std3 v2IndCheckCtorsSpec
#assert_std3 lk_v2_ind_check_ctors_wp
#assert_std3 v2IndBuildCnListLoop
#assert_std3 v2IndCtorArityLoop
#assert_std3 v2IndDeclOneCtor
#assert_std3 v2IndDeclareCtorsLoop
#assert_std3 v2IndPackFlags
#assert_std3 v2IndDeclIndTail
#assert_std3 v2IndDeclareIndCtorsSpec
#assert_std3 lk_v2_ind_declare_ind_ctors_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundCtors
