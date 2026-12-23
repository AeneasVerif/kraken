/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Destroy, AddConst, Type & Flag Checks
(`SingleFile/UnivV2SimpleIndSoundChecks`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled `Func.wp`
proofs for functions `22..25` of `32` (`lkSfV2IndCheckSrc_fns` part 1):
- `22/32`: `lk_v2_ind_destroy` (atomic rollback via `lk_env_erase` + full cleanup),
- `23/32`: `lk_v2_ind_add_const` (bounded `n_added < 68` insertion & rollback logging),
- `24/32`: `lk_v2_ind_check_type` (fresh `I`/`I.rec`, `orig_ty` check, `params`/`indices`/sort),
- `25/32`: `lk_v2_ind_check_flags_and_elim` (Lean 4.38.0 `is_rec`, `is_impred`, `is_k`,
  `has_projs`, `has_eta`, `has_large_elim`, and fresh `elim_level`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundChecks

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Core.Spec Env.Spec Env.QuotProofs
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.Wp SingleFile.FullWpCanon
open SingleFile.UnivV2SimpleIndSoundBase SingleFile.UnivV2SimpleIndSoundHelpers
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSoundChecks leaked arch imports: {arch.toList}"

public section

/-! ## 1. `lk_v2_ind_destroy` & `lk_v2_ind_add_const` (`22..23` of `32`) -/

/-- Reverse-order rollback erasure loop in `lk_v2_ind_destroy`. -/
@[expose] def v2IndDestroyRollbackLoop (Γc : Env) (st rt : BitVec 64) (Q : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, k, m => ¬ ((0#64 : BitVec 64).ult k = true) ∧ Q m
  | n + 1, k, m =>
      if (0#64 : BitVec 64).ult k = true then
        let k1 := k - 1#64
        v2Rd64 (st + 8#64) (fun pool =>
          v2Rd64 (st + 16#64) (fun env =>
            v2Rd64 (st + 1040#64 + k1 * 8#64) (fun nm =>
              v2Call Γc "lk_env_erase" [i64, i64, i64, i64] [i32] (rt, pool, env, nm, ())
                (fun _ => v2IndDestroyRollbackLoop Γc st rt Q n k1)))) m
      else Q m

/-- Conditional `lk_dec` of a nullable pointer field at `st + off`. -/
@[expose] def v2IndDecOptField (Γc : Env) (st rt off : BitVec 64) (Q : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  v2Rd64 (st + off) (fun v m1 =>
    if v ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, v, ()) (fun _ => Q) m1
    else Q m1) m

/-- Post-rollback cleanup tail for `lk_v2_ind_destroy(st, do_rollback)`. -/
@[expose] def v2IndDestroyAfterRb (Γc : Env) (st rt : BitVec 64) (Q : Post []) (m1 : Mem 64) :
    Prop :=
  v2Rd64 (st + 248#64) (fun nmin =>
    v2Call0 Γc "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 528#64, nmin, ()) (fun m2 =>
      v2Rd64 (st + 224#64) (fun nidx =>
        v2Call0 Γc "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 400#64, nidx, ()) (fun m3 =>
          v2Rd64 (st + 208#64) (fun npi =>
            v2Call0 Γc "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 272#64, npi, ()) <|
              v2IndDecOptField Γc st rt 240#64 <|
              v2IndDecOptField Γc st rt 232#64 <|
              v2IndDecOptField Γc st rt 128#64 <|
              v2IndDecOptField Γc st rt 120#64 <|
              v2IndDecOptField Γc st rt 112#64 <|
              v2IndDecOptField Γc st rt 104#64 <|
              v2IndDecOptField Γc st rt 96#64 <|
              v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 168#64, ()) <|
              v2Call0 Γc "lk_ngen_destroy" [i64, i64] (rt, st + 192#64, ()) <|
              v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ()) (Q ())) m3)) m2)) m1

/-- CPS spec for `lk_v2_ind_destroy(st, do_rollback)`. -/
@[expose] def v2IndDestroySpec (Γc : Env) : Spec [i64, i32] [] :=
  fun (st, do_rb, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      let afterRb := v2IndDestroyAfterRb Γc st rt Q
      if do_rb ≠ 0#32 then
        v2Rd64 (st + 256#64) (fun na m0 => ∃ n, v2IndDestroyRollbackLoop Γc st rt afterRb n na m0)
      else afterRb) m

private theorem wp_v2DecOptField {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) {rs : List Ty}
    {st rt off : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {k' : Mem 64 → Prop}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    (hpre : v2IndDecOptField Γc st rt off k' m)
    (hcont : ∀ (J : Cont []) m1, k' m1 → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m1) :
    wp Γ Q X (.group (sig := [[]]) bodies fun Js =>
      v2Add (.var st) (.imm off) fun p => .load i64 (.var p.1) fun v =>
        v2Cmp .ne (.var v) (.imm 0#64)
          (v2Add (.var st) (.imm off) fun p2 => .load i64 (.var p2.1) fun v2 =>
            .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var v2, ()) fun _ =>
              .jump Js.1 ())
          (.jump Js.1 ())) m := by
  rcases hpre with ⟨v, R, hm, hv⟩
  refine wp_join_group (ts := []) (fun _ m1 => k' m1) (fun J _ m1 hm1 => hcont J m1 hm1)
    fun _ hJ => wp_v2Add <| wp_load_cell64 hm <|
      wp_v2Ne64 (fun hne => by
          have hne' : v ≠ 0#64 := hne; rw [ite_eq_left hne'] at hv
          exact wp_v2Add <| wp_load_cell64 hm <| wp_v2Call hsub hv fun _ m1 hm1 => hJ () m1 hm1)
        (fun h0 => by
          have h0' : v = 0#64 := h0
          rw [ite_eq_right (Classical.not_not.mpr h0')] at hv; exact hJ () m hv)

/-- Function `22/32`: `lk_v2_ind_destroy` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_destroy_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndDestroySpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_destroy.body xs m Q X := by
  dsimp [lk_v2_ind_destroy]; rintro ⟨st, do_rb, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_destroy_body; dsimp only [v2IndDestroySpec] at h
  refine wp_v2Rd64 h fun rt h0 => ?_
  let afterRb := v2IndDestroyAfterRb Γc st rt Q
  refine wp_join_group (ts := []) (fun _ m1 => afterRb m1) ?_ ?_
  · rintro _ ⟨⟩ m1 ha
    dsimp only [afterRb, v2IndDestroyAfterRb] at ha
    exact wp_v2Add <| wp_v2Rd64_off ha fun nmin h1 => wp_v2Call0 hsub h1 fun m2 h2 =>
      wp_v2Add <| wp_v2Rd64_off h2 fun nidx h3 => wp_v2Call0 hsub h3 fun m3 h4 =>
        wp_v2Add <| wp_v2Rd64_off h4 fun npi h5 => wp_v2Call0 hsub h5 fun m4 h6 =>
          wp_v2DecOptField hsub h6 fun _ m5 h7 =>
            wp_v2DecOptField hsub h7 fun _ m6 h8 =>
              wp_v2DecOptField hsub h8 fun _ m7 h9 =>
                wp_v2DecOptField hsub h9 fun _ m8 h10 =>
                  wp_v2DecOptField hsub h10 fun _ m9 h11 =>
                    wp_v2DecOptField hsub h11 fun _ m10 h12 =>
                      wp_v2DecOptField hsub h12 fun _ m11 h13 =>
                        wp_v2Add <| wp_v2Call0 hsub h13 fun m12 h14 =>
                          wp_v2Add <| wp_v2Call0 hsub h14 fun m13 h15 =>
                            wp_v2Call0 hsub h15 fun _ hq => hq
  · intro _ hAfter
    refine wp_v2Ne32 (fun hrb => ?_) (fun hrb0 => by
        have hrb0' : do_rb = 0#32 := hrb0
        rw [ite_eq_right (Classical.not_not.mpr hrb0')] at h0; exact hAfter () m h0)
    have hrb' : do_rb ≠ 0#32 := hrb; rw [ite_eq_left hrb'] at h0
    refine wp_v2Rd64_off h0 fun na ⟨n0, hn0⟩ =>
      wp_loop_group (ts := [i64])
        (fun n xs ml => v2IndDestroyRollbackLoop Γc st rt afterRb n xs.1 ml)
        ?_ (fun _ hJ => hJ n0 (na, ()) m hn0)
    intro _ n ⟨k, ⟨⟩⟩ ml ih hL
    have hStep :
        (∃ n', n' < n ∧ (0#64 : BitVec 64).ult k = true ∧
          v2Rd64 (st + 8#64) (fun pool =>
            v2Rd64 (st + 16#64) (fun env =>
              v2Rd64 (st + 1040#64 + (k - 1#64) * 8#64) (fun nm =>
                v2Call Γc "lk_env_erase" [i64, i64, i64, i64] [i32] (rt, pool, env, nm, ())
                  (fun _ => v2IndDestroyRollbackLoop Γc st rt afterRb n' (k - 1#64))))) ml) ∨
        ((0#64 : BitVec 64).ult k = false ∧ afterRb ml) := by
      cases n with
      | zero => exact Or.inr ⟨Bool.eq_false_iff.mpr hL.1, hL.2⟩
      | succ n' =>
        dsimp only [v2IndDestroyRollbackLoop] at hL
        by_cases hc : (0#64 : BitVec 64).ult k = true
        · rw [ite_eq_left hc] at hL; exact Or.inl ⟨n', Nat.lt_succ_self _, hc, hL⟩
        · rw [ite_eq_right hc] at hL; exact Or.inr ⟨Bool.eq_false_iff.mpr hc, hL⟩
    refine wp_v2Ugt64 (fun hgt => ?_) (fun hle => ?_)
    · rcases hStep with ⟨n', hlt, _, hB⟩ | ⟨hbad, _⟩
      · exact wp_v2Sub <| wp_v2Rd64_off hB fun pool h1 => wp_v2Rd64_off h1 fun env h2 =>
          wp_v2Rd64_arr h2 fun nm h3 => wp_v2Call hsub h3 fun _ ml' hN =>
            ih n' (k - 1#64, ()) ml' hlt hN
      · have hgt' : (0#64 : BitVec 64).ult k = true := hgt; rw [hgt'] at hbad; cases hbad
    · rcases hStep with ⟨_, _, hbad, _⟩ | ⟨_, ha⟩
      · have hle' : (0#64 : BitVec 64).ult k = false := hle; rw [hbad] at hle'; cases hle'
      · exact hAfter () ml ha

/-- CPS spec for `lk_v2_ind_add_const(st, ci, nm)`. -/
@[expose] def v2IndAddConstSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (st, ci, nm, ()) m Q _ =>
    v2Rd64 (st + 256#64) (fun na m0 =>
      if ¬ (na.ult 68#64 = true) then Q (13#32, ()) m0
      else v2Rd64 st (fun rt =>
        v2Rd64 (st + 8#64) (fun pool =>
          v2Rd64 (st + 16#64) (fun env =>
            v2Call1 Γc "lk_env_add_const" [i64, i64, i64, i64] i32 (rt, pool, env, ci, ())
              (fun arc m1 =>
                if arc = 1#32 then Q (2#32, ()) m1
                else if arc ≠ 0#32 then Q (15#32, ()) m1
                else v2Rd64 (st + 256#64) (fun na1 =>
                  v2Wr64 (st + 1040#64 + na1 * 8#64) nm (
                    v2Rd64 (st + 256#64) (fun na2 =>
                      v2Wr64 (st + 256#64) (na2 + 1#64) (Q (0#32, ()))))) m1)))) m0) m

/-- Function `23/32`: `lk_v2_ind_add_const` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_add_const_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndAddConstSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_add_const.body xs m Q X := by
  dsimp [lk_v2_ind_add_const]; rintro ⟨st, ci, nm, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_add_const_body; dsimp only [v2IndAddConstSpec] at h
  refine wp_v2Rd64_off h fun na h0 =>
    wp_v2Uge64 (fun hge => by
        have hge' : na.ult 68#64 = false := hge
        rw [ite_eq_left (by simp [hge'])] at h0; exact h0) fun hlt => ?_
  have hlt' : na.ult 68#64 = true := hlt; rw [ite_eq_right (by simp [hlt'])] at h0
  refine wp_v2Rd64 h0 fun rt h1 => wp_v2Rd64_off h1 fun pool h2 =>
    wp_v2Rd64_off h2 fun env h3 => wp_v2Call1 hsub h3 fun arc m1 harc =>
      wp_v2Eq32 (fun h1' => by
          have h1'' : arc = 1#32 := h1'; rw [ite_eq_left h1''] at harc; exact harc) fun h1' => ?_
  have h1'' : arc ≠ 1#32 := h1'; rw [ite_eq_right h1''] at harc
  refine wp_v2Ne32 (fun hne => by
      have hne' : arc ≠ 0#32 := hne; rw [ite_eq_left hne'] at harc; exact harc) fun h0' => ?_
  have h0'' : arc = 0#32 := h0'; rw [ite_eq_right (Classical.not_not.mpr h0'')] at harc
  exact wp_v2Add <| wp_v2Rd64_off harc fun na1 h4 =>
    wp_v2Mul <| wp_v2Add <| wp_v2Wr64 h4 fun _ h5 =>
      wp_v2Rd64_off h5 fun na2 h6 => wp_v2Add <| wp_v2Wr64_off h6 fun _ hq => hq

/-! ## 2. `lk_v2_ind_check_type` (`24/32`) -/

/-- Final `nindices` + `ind_const` builder in `lk_v2_ind_check_type`. -/
@[expose] def v2IndCheckTypeFinish (Γc : Env) (st rt nidx : BitVec 64) (rc2 : BitVec 32)
    (Q : Post [i32]) (m4 : Mem 64) : Prop :=
  if rc2 ≠ 0#32 then Q (rc2, ()) m4
  else v2Wr64 (st + 216#64) nidx (fun m5 =>
    v2Rd64 (st + 64#64) (fun inm1 =>
      v2Call0 Γc "lk_inc" [i64] (inm1, ()) fun m6 =>
        v2Rd64 (st + 96#64) (fun lv1 =>
          v2Call0 Γc "lk_inc" [i64] (lv1, ()) fun m7 =>
            v2Rd64 (st + 64#64) (fun inm2 =>
              v2Rd64 (st + 96#64) (fun lv2 =>
                v2Call1 Γc "lk_expr_mk_const" [i64, i64, i64] i64 (rt, inm2, lv2, ()) fun ic m8 =>
                  if ic = 0#64 then Q (15#32, ()) m8
                  else v2Wr64 (st + 104#64) ic (Q (0#32, ())) m8)) m7) m6) m5) m4

/-- Post-loop sort check, lctx cleanup, and `ind_const` builder in `lk_v2_ind_check_type`. -/
@[expose] def v2IndCheckTypeTail (Γc : Env) (st rt : BitVec 64) (Q : Post [i32])
    (cur i nidx sh sn : BitVec 64) (have_saved rc0 : BitVec 32) (m : Mem 64) : Prop :=
  let afterRc : BitVec 32 → Mem 64 → Prop := fun rc1 m1 =>
    let afterSort : BitVec 32 → Mem 64 → Prop := fun rc2 m2 =>
      let afterRest := v2IndCheckTypeFinish Γc st rt nidx rc2 Q
      let afterDec : Mem 64 → Prop := fun m3 =>
        if have_saved ≠ 0#32 then
          v2Rd64 (st + 168#64) (fun oldH =>
            v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
              (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => afterRest)))) m3
        else afterRest m3
      if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m2
      else afterDec m2
    if rc1 = 0#32 then
      v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur, ()) (fun se m2 =>
        if se = 0#64 then v2Rd32 (st + 164#64) (fun te => afterSort te) m2
        else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (se, 0#32, ()) (fun rl m3 =>
          v2Call0 Γc "lk_inc" [i64] (rl, ()) (fun m4 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, se, ()) (fun _ m5 =>
              v2Wr64 (st + 112#64) rl (fun m6 =>
                v2Call1 Γc "lk_level_is_never_zero" [i64, i64] i32 (rt, rl, ()) (fun nz m7 =>
                  if nz = 2#32 then afterSort 15#32 m7
                  else v2Wr32 (st + 136#64) nz (afterSort 0#32) m7) m6) m5) m4) m3) m2) m1
    else afterSort rc1 m1
  if rc0 = 0#32 then
    v2Rd64 (st + 48#64) (fun np m1 => if i ≠ np then afterRc 13#32 m1 else afterRc 0#32 m1) m
  else afterRc rc0 m

/-- Parameter & index WHNF-peeling loop CPS spec in `lk_v2_ind_check_type(st)`. -/
@[expose] def v2IndCheckTypeLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 32 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 32 → Mem 64 → Prop
  | 0, cur, i, nidx, sh, sn, hs, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        tag ≠ 7#32 ∧ onDone cur i nidx sh sn hs 0#32 m1) m
  | k + 1, cur, i, nidx, sh, sn, hs, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        if tag = 7#32 then
          v2Rd64 (st + 48#64) (fun np m2 =>
            if i.ult np = true then
              v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun pfv m3 =>
                if pfv = 0#64 then onDone cur i nidx sh sn hs 15#32 m3
                else v2Wr64 (st + 272#64 + i * 8#64) pfv (fun m4 =>
                  v2Wr64 (st + 208#64) (i + 1#64) (fun m5 =>
                    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m6 =>
                      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pfv, ())
                        (fun inst m7 =>
                          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
                            if inst = 0#64 then onDone 0#64 i nidx sh sn hs 15#32 m8
                            else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                              (fun cur' m9 =>
                                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                                  if cur' = 0#64 then
                                    v2Rd32 (st + 164#64) (fun te =>
                                      onDone 0#64 i nidx sh sn hs te) m10
                                  else v2IndCheckTypeLoop Γc st rt onDone k cur' (i + 1#64)
                                    nidx sh sn hs m10) m9) m8) m7) m6) m5) m4) m3) m2
            else
              let afterSave : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop :=
                fun sh1 sn1 hs1 m3 =>
                  if ¬ (nidx.ult 16#64 = true) then onDone cur i nidx sh1 sn1 hs1 13#32 m3
                  else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ())
                    (fun lfv m4 =>
                      if lfv = 0#64 then onDone cur i nidx sh1 sn1 hs1 15#32 m4
                      else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
                        v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ())
                          (fun inst m6 =>
                            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lfv, ()) (fun _ m7 =>
                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
                                if inst = 0#64 then onDone 0#64 i nidx sh1 sn1 hs1 15#32 m8
                                else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                                  (fun cur' m9 =>
                                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                                      if cur' = 0#64 then
                                        v2Rd32 (st + 164#64) (fun te =>
                                          onDone 0#64 i nidx sh1 sn1 hs1 te) m10
                                      else v2IndCheckTypeLoop Γc st rt onDone k cur' i
                                        (nidx + 1#64) sh1 sn1 hs1 m10) m9) m8) m7) m6) m5) m4) m3
              if hs = 0#32 then
                v2Rd64 (st + 168#64) (fun sh1 =>
                  v2Rd64 (st + 176#64) (fun sn1 =>
                    v2Call0 Γc "lk_inc" [i64] (sh1, ()) (afterSave sh1 sn1 1#32))) m2
              else afterSave sh sn hs m2) m1
        else onDone cur i nidx sh sn hs 0#32 m1) m

/-- CPS spec for `lk_v2_ind_check_type(st)`. -/
@[expose] def v2IndCheckTypeSpec (Γc : Env) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2Rd64 (st + 8#64) (fun pool0 =>
        v2Rd64 (st + 16#64) (fun env0 =>
          v2Rd64 (st + 64#64) (fun inm0 =>
            v2Call1 Γc "lk_env_contains" [i64, i64, i64] i32 (pool0, env0, inm0, ()) fun c0 m1 =>
              if c0 ≠ 0#32 then Q (2#32, ()) m1
              else v2Rd64 (st + 64#64) (fun inm1 =>
                v2Call1 Γc "lk_mk_rec_name" [i64, i64] i64 (rt, inm1, ()) fun rnm m2 =>
                  if rnm = 0#64 then Q (15#32, ()) m2
                  else v2Wr64 (st + 128#64) rnm (fun m3 =>
                    v2Rd64 (st + 8#64) (fun pool1 =>
                      v2Rd64 (st + 16#64) (fun env1 =>
                        v2Call1 Γc "lk_env_contains" [i64, i64, i64] i32 (pool1, env1, rnm, ())
                          fun c1 m4 =>
                            if c1 ≠ 0#32 then Q (2#32, ()) m4
                            else v2Rd64 (st + 72#64) (fun oty0 =>
                              v2Call1 Γc "lk_expr_check_structural" [i64, i64] i32 (rt, oty0, ())
                                fun sr m5 =>
                                  if sr ≠ 0#32 then Q (if sr = 15#32 then 15#32 else 13#32, ()) m5
                                  else v2Rd64 (st + 72#64) (fun oty1 =>
                                    v2Call1 Γc "lk_expr_has_loose_bvars" [i64] i32 (oty1, ())
                                      fun lb m6 =>
                                        if lb ≠ 0#32 then Q (13#32, ()) m6
                                        else v2Rd64 (st + 72#64) (fun oty2 =>
                                          v2Call1 Γc "lk_v2_ind_check_no_mvar_fvar" [i64] i32
                                            (oty2, ()) fun nf m7 =>
                                              if nf ≠ 0#32 then Q (nf, ()) m7
                                              else v2Rd64 (st + 72#64) (fun oty3 =>
                                                v2Rd64 (st + 40#64) (fun lps0 =>
                                                  v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64]
                                                    i64 (st, oty3, lps0, ()) fun chk m8 =>
                                                      if chk = 0#64 then
                                                        v2Rd32 (st + 164#64) (fun te => Q (te, ()))
                                                          m8
                                                      else v2Call Γc "lk_dec" [i64, i64] [i32]
                                                        (rt, chk, ()) (fun _ m9 =>
                                                          v2Rd64 (st + 40#64) (fun lps1 =>
                                                            v2Call1 Γc "lk_level_lparams_to_levels"
                                                              [i64, i64] i64 (rt, lps1, ())
                                                              fun lvls m10 =>
                                                                if lvls = 0#64 then
                                                                  Q (15#32, ()) m10
                                                                else v2Wr64 (st + 96#64) lvls
                                                                  (fun m11 =>
                                                                    v2Rd64 (st + 72#64) (fun oty4 =>
                                                                      v2Call1 Γc "lk_v2_ind_tc_whnf"
                                                                        [i64, i64] i64
                                                                        (st, oty4, ())
                                                                        fun cur0 m12 =>
                                                                          if cur0 = 0#64 then
                                                                            v2Rd32 (st + 164#64)
                                                                              (fun te => Q (te, ()))
                                                                              m12
                                                                          else ∃ k,
                                                                            v2IndCheckTypeLoop Γc st
                                                                              rt
                                                                              (v2IndCheckTypeTail Γc
                                                                                st rt Q)
                                                                              k cur0 0#64 0#64 0#64
                                                                              0#64 0#32 m12) m11)
                                                                  m10) m9) m8)) m7) m6) m5) m4))
                      m3) m2) m1)))) m

/-- Function `24/32`: `lk_v2_ind_check_type` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_check_type_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndCheckTypeSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_check_type.body xs m Q X := by
  dsimp [lk_v2_ind_check_type]; rintro ⟨st, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_check_type_body; dsimp only [v2IndCheckTypeSpec] at h
  refine wp_v2Rd64 h fun rt h0 => wp_v2Rd64_off h0 fun pool0 h1 =>
    wp_v2Rd64_off h1 fun env0 h2 => wp_v2Rd64_off h2 fun inm0 h3 =>
      wp_v2Call1 hsub h3 fun c0 m1 hc0 =>
        wp_v2Ne32 (fun hc0n => by
            have hc0n' : c0 ≠ 0#32 := hc0n; rw [ite_eq_left hc0n'] at hc0; exact hc0) fun hc00 => ?_
  have hc00' : c0 = 0#32 := hc00; rw [ite_eq_right (Classical.not_not.mpr hc00')] at hc0
  refine wp_v2Rd64_off hc0 fun inm1 h4 => wp_v2Call1 hsub h4 fun rnm m2 hrnm =>
    wp_v2Eq64 (fun hr0 => by
        have hr0' : rnm = 0#64 := hr0; rw [ite_eq_left hr0'] at hrnm; exact hrnm) fun hrn => ?_
  have hrn' : rnm ≠ 0#64 := hrn; rw [ite_eq_right hrn'] at hrnm
  refine wp_v2Wr64_off hrnm fun m3 h5 => wp_v2Rd64_off h5 fun pool1 h6 =>
    wp_v2Rd64_off h6 fun env1 h7 => wp_v2Call1 hsub h7 fun c1 m4 hc1 =>
      wp_v2Ne32 (fun hc1n => by
          have hc1n' : c1 ≠ 0#32 := hc1n; rw [ite_eq_left hc1n'] at hc1; exact hc1) fun hc10 => ?_
  have hc10' : c1 = 0#32 := hc10; rw [ite_eq_right (Classical.not_not.mpr hc10')] at hc1
  refine wp_v2Rd64_off hc1 fun oty0 h8 => wp_v2Call1 hsub h8 fun sr m5 hsr =>
    wp_v2Ne32 (fun hsrn => by
        have hsrn' : sr ≠ 0#32 := hsrn; rw [ite_eq_left hsrn'] at hsr
        exact wp_join_group (ts := [i32])
          (fun r m' => r.1 = (if sr = 15#32 then 15#32 else 13#32) ∧ m' = m5)
          (by rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hsr)
          fun _ hJ => wp_v2Eq32 (fun h15 => by
                have h15' : sr = 15#32 := h15; exact hJ (15#32, ()) m5 ⟨by simp [h15'], rfl⟩)
            (fun h15n => by
                have h15n' : sr ≠ 15#32 := h15n; exact hJ (13#32, ()) m5 ⟨by simp [h15n'], rfl⟩))
      fun hsr0 => ?_
  have hsr0' : sr = 0#32 := hsr0; rw [ite_eq_right (Classical.not_not.mpr hsr0')] at hsr
  refine wp_v2Rd64_off hsr fun oty1 h9 => wp_v2Call1 hsub h9 fun lb m6 hlb =>
    wp_v2Ne32 (fun hlbn => by
        have hlbn' : lb ≠ 0#32 := hlbn; rw [ite_eq_left hlbn'] at hlb; exact hlb) fun hlb0 => ?_
  have hlb0' : lb = 0#32 := hlb0; rw [ite_eq_right (Classical.not_not.mpr hlb0')] at hlb
  refine wp_v2Rd64_off hlb fun oty2 h10 => wp_v2Call1 hsub h10 fun nf m7 hnf =>
    wp_v2Ne32 (fun hnfn => by
        have hnfn' : nf ≠ 0#32 := hnfn; rw [ite_eq_left hnfn'] at hnf; exact hnf) fun hnf0 => ?_
  have hnf0' : nf = 0#32 := hnf0; rw [ite_eq_right (Classical.not_not.mpr hnf0')] at hnf
  refine wp_v2Rd64_off hnf fun oty3 h11 => wp_v2Rd64_off h11 fun lps0 h12 =>
    wp_v2Call1 hsub h12 fun chk m8 hchk =>
      wp_v2Eq64 (fun hc0' => by
          have hc0'' : chk = 0#64 := hc0'; rw [ite_eq_left hc0''] at hchk
          exact wp_v2Rd32_off hchk fun _ hq => hq) fun hcn' => ?_
  have hcn'' : chk ≠ 0#64 := hcn'; rw [ite_eq_right hcn''] at hchk
  refine wp_v2Call hsub hchk fun _ m9 h13 => wp_v2Rd64_off h13 fun lps1 h14 =>
    wp_v2Call1 hsub h14 fun lvls m10 hlv =>
      wp_v2Eq64 (fun hlv0 => by
          have hlv0' : lvls = 0#64 := hlv0; rw [ite_eq_left hlv0'] at hlv; exact hlv) fun hlvn => ?_
  have hlvn' : lvls ≠ 0#64 := hlvn; rw [ite_eq_right hlvn'] at hlv
  refine wp_v2Wr64_off hlv fun m11 h15 => wp_v2Rd64_off h15 fun oty4 h16 =>
    wp_v2Call1 hsub h16 fun cur0 m12 hcur0 =>
      wp_v2Eq64 (fun hc0' => by
          have hc0'' : cur0 = 0#64 := hc0'; rw [ite_eq_left hc0''] at hcur0
          exact wp_v2Rd32_off hcur0 fun _ hq => hq) fun hcn' => ?_
  have hcn'' : cur0 ≠ 0#64 := hcn'; rw [ite_eq_right hcn''] at hcur0
  rcases hcur0 with ⟨k0, hk0⟩
  let Ptail := v2IndCheckTypeTail Γc st rt Q
  refine wp_join_group (ts := [i64, i64, i64, i64, i64, i32, i32])
    (fun r m13 => Ptail r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 m13)
    ?_ fun _ hDone => ?_
  · rintro _ ⟨cur, i, nidx, sh, sn, have_saved, rc0, ⟨⟩⟩ m13 ht
    dsimp only [Ptail, v2IndCheckTypeTail] at ht
    let afterSort : BitVec 32 → Mem 64 → Prop := fun rc2 m2 =>
      let afterRest := v2IndCheckTypeFinish Γc st rt nidx rc2 Q
      let afterDec : Mem 64 → Prop := fun m3 =>
        if have_saved ≠ 0#32 then
          v2Rd64 (st + 168#64) (fun oldH =>
            v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
              (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => afterRest)))) m3
        else afterRest m3
      if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m2
      else afterDec m2
    let afterRc : BitVec 32 → Mem 64 → Prop := fun rc1 m1 =>
      if rc1 = 0#32 then
        v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur, ()) (fun se m2 =>
          if se = 0#64 then v2Rd32 (st + 164#64) (fun te => afterSort te) m2
          else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (se, 0#32, ()) (fun rl m3 =>
            v2Call0 Γc "lk_inc" [i64] (rl, ()) (fun m4 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, se, ()) (fun _ m5 =>
                v2Wr64 (st + 112#64) rl (fun m6 =>
                  v2Call1 Γc "lk_level_is_never_zero" [i64, i64] i32 (rt, rl, ()) (fun nz m7 =>
                    if nz = 2#32 then afterSort 15#32 m7
                    else v2Wr32 (st + 136#64) nz (afterSort 0#32) m7) m6) m5) m4) m3) m2) m1
      else afterSort rc1 m1
    refine wp_join_group (ts := [i32]) (fun r m1 => afterRc r.1 m1) ?_ ?_
    · rintro _ ⟨rc1, ⟨⟩⟩ m1 hr1
      refine wp_join_group (ts := [i32]) (fun r m2 => afterSort r.1 m2) ?_ ?_
      · rintro _ ⟨rc2, ⟨⟩⟩ m2 hs2
        dsimp only [afterSort] at hs2
        let afterRest := v2IndCheckTypeFinish Γc st rt nidx rc2 Q
        refine wp_join_group (ts := []) (fun _ m3 =>
          if have_saved ≠ 0#32 then
            v2Rd64 (st + 168#64) (fun oldH =>
              v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
                (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => afterRest)))) m3
          else afterRest m3) ?_ ?_
        · rintro _ ⟨⟩ m3 h3
          refine wp_join_group (ts := []) (fun _ m4 => afterRest m4) ?_ ?_
          · rintro _ ⟨⟩ m4 h4
            dsimp only [afterRest, v2IndCheckTypeFinish] at h4
            refine wp_v2Ne32 (fun hn => by
                have hn' : rc2 ≠ 0#32 := hn; rw [ite_eq_left hn'] at h4; exact h4) fun h0 => ?_
            have h0' : rc2 = 0#32 := h0; rw [ite_eq_right (Classical.not_not.mpr h0')] at h4
            exact wp_v2Wr64_off h4 fun m5 h5 => wp_v2Rd64_off h5 fun inm1 h6 =>
              wp_v2Call0 hsub h6 fun m6 h7 => wp_v2Rd64_off h7 fun lv1 h8 =>
                wp_v2Call0 hsub h8 fun m7 h9 => wp_v2Rd64_off h9 fun inm2 h10 =>
                  wp_v2Rd64_off h10 fun lv2 h11 => wp_v2Call1 hsub h11 fun ic m8 hic =>
                    wp_v2Eq64 (fun hic0 => by
                        have hic0' : ic = 0#64 := hic0; rw [ite_eq_left hic0'] at hic; exact hic)
                      (fun hicn => by
                        have hicn' : ic ≠ 0#64 := hicn; rw [ite_eq_right hicn'] at hic
                        exact wp_v2Wr64_off hic fun _ hq => hq)
          · intro _ hJrs
            exact wp_v2Ne32 (fun hhs => by
                have hhs' : have_saved ≠ 0#32 := hhs; rw [ite_eq_left hhs'] at h3
                exact wp_v2Rd64_off h3 fun oldH h4 => wp_v2Wr64_off h4 fun _ h5 =>
                  wp_v2Wr64_off h5 fun _ h6 => wp_v2Call hsub h6 fun _ m4 h7 => hJrs () m4 h7)
              (fun hhs0 => by
                have hhs0' : have_saved = 0#32 := hhs0
                rw [ite_eq_right (Classical.not_not.mpr hhs0')] at h3; exact hJrs () m3 h3)
        · intro _ hJdc
          exact wp_v2Ne64 (fun hcn => by
              have hcn' : cur ≠ 0#64 := hcn; rw [ite_eq_left hcn'] at hs2
              exact wp_v2Call hsub hs2 fun _ m3 h3 => hJdc () m3 h3)
            (fun hc0 => by
              have hc0' : cur = 0#64 := hc0
              rw [ite_eq_right (Classical.not_not.mpr hc0')] at hs2; exact hJdc () m2 hs2)
      · intro _ hJso
        dsimp only [afterRc] at hr1
        exact wp_v2Eq32 (fun h10 => by
            have h10' : rc1 = 0#32 := h10; rw [ite_eq_left h10'] at hr1
            exact wp_v2Call1 hsub hr1 fun se m2 hse =>
              wp_join_group (ts := [i32]) (fun r m' => afterSort r.1 m')
                (fun _ r m' ha => hJso r m' ha)
                fun _ hJs1 => wp_v2Eq64 (fun hse0 => by
                    have hse0' : se = 0#64 := hse0; rw [ite_eq_left hse0'] at hse
                    exact wp_v2Rd32_off hse fun te hte => hJs1 (te, ()) m2 hte)
                  (fun hsen => by
                    have hsen' : se ≠ 0#64 := hsen; rw [ite_eq_right hsen'] at hse
                    exact wp_v2Call1 hsub hse fun rl m3 hrl => wp_v2Call0 hsub hrl fun m4 h4 =>
                      wp_v2Call hsub h4 fun _ m5 h5 => wp_v2Wr64_off h5 fun m6 h6 =>
                        wp_v2Call1 hsub h6 fun nz m7 hnz =>
                          wp_join_group (ts := [i32]) (fun r m' => afterSort r.1 m')
                            (fun _ r m' ha => hJs1 r m' ha)
                            fun _ hJs2 => wp_v2Eq32 (fun hnz2 => by
                                have hnz2' : nz = 2#32 := hnz2; rw [ite_eq_left hnz2'] at hnz
                                exact hJs2 (15#32, ()) m7 hnz)
                              (fun hnzn => by
                                have hnzn' : nz ≠ 2#32 := hnzn; rw [ite_eq_right hnzn'] at hnz
                                exact wp_v2Wr32_off hnz fun m8 h8 =>
                                  h10'.symm ▸ hJs2 (0#32, ()) m8 h8)))
          (fun h1n => by
            have h1n' : rc1 ≠ 0#32 := h1n; rw [ite_eq_right h1n'] at hr1
            exact hJso (rc1, ()) m1 hr1)
    · intro _ hJrc
      exact wp_v2Eq32 (fun h00 => by
          have h00' : rc0 = 0#32 := h00; rw [ite_eq_left h00'] at ht
          exact wp_v2Rd64_off ht fun np hnp =>
            wp_v2Ne64v (fun hne => by
                have hne' : i ≠ np := hne; rw [ite_eq_left hne'] at hnp
                exact hJrc (13#32, ()) m13 hnp)
              (fun heq => by
                have heq' : i = np := heq; rw [ite_eq_right (Classical.not_not.mpr heq')] at hnp
                exact h00'.symm ▸ hJrc (0#32, ()) m13 hnp))
        (fun h0n => by
          have h0n' : rc0 ≠ 0#32 := h0n; rw [ite_eq_right h0n'] at ht; exact hJrc (rc0, ()) m13 ht)
  refine wp_loop_group (ts := [i64, i64, i64, i64, i64, i32])
    (fun k xs ml => v2IndCheckTypeLoop Γc st rt Ptail k
      xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1 xs.2.2.2.2.2.1 ml)
    ?_ (fun _ hJ => hJ k0 (cur0, 0#64, 0#64, 0#64, 0#64, 0#32, ()) m12 hk0)
  intro _ k ⟨cur, i, nidx, sh, sn, hs, ⟨⟩⟩ ml ih hL
  have hStep : v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1' =>
      (tag ≠ 7#32 ∧ Ptail cur i nidx sh sn hs 0#32 m1') ∨
      (∃ k', k' < k ∧ tag = 7#32 ∧
        v2Rd64 (st + 48#64) (fun np m2' =>
          if i.ult np = true then
            v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun pfv m3' =>
              if pfv = 0#64 then Ptail cur i nidx sh sn hs 15#32 m3'
              else v2Wr64 (st + 272#64 + i * 8#64) pfv (fun m4' =>
                v2Wr64 (st + 208#64) (i + 1#64) (fun m5' =>
                  v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m6' =>
                    v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pfv, ())
                      (fun inst m7' =>
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8' =>
                          if inst = 0#64 then Ptail 0#64 i nidx sh sn hs 15#32 m8'
                          else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                            (fun cur' m9' =>
                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10' =>
                                if cur' = 0#64 then
                                  v2Rd32 (st + 164#64) (fun te =>
                                    Ptail 0#64 i nidx sh sn hs te) m10'
                                else v2IndCheckTypeLoop Γc st rt Ptail k' cur' (i + 1#64)
                                  nidx sh sn hs m10') m9') m8') m7') m6') m5') m4') m3') m2'
          else
            let afterSave : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop :=
              fun sh1 sn1 hs1 m3' =>
                if ¬ (nidx.ult 16#64 = true) then Ptail cur i nidx sh1 sn1 hs1 13#32 m3'
                else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ())
                  (fun lfv m4' =>
                    if lfv = 0#64 then Ptail cur i nidx sh1 sn1 hs1 15#32 m4'
                    else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5' =>
                      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ())
                        (fun inst m6' =>
                          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lfv, ()) (fun _ m7' =>
                            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8' =>
                              if inst = 0#64 then Ptail 0#64 i nidx sh1 sn1 hs1 15#32 m8'
                              else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                                (fun cur' m9' =>
                                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10' =>
                                    if cur' = 0#64 then
                                      v2Rd32 (st + 164#64) (fun te =>
                                        Ptail 0#64 i nidx sh1 sn1 hs1 te) m10'
                                    else v2IndCheckTypeLoop Γc st rt Ptail k' cur' i
                                      (nidx + 1#64) sh1 sn1 hs1 m10') m9') m8') m7') m6') m5') m4')
                  m3'
            if hs = 0#32 then
              v2Rd64 (st + 168#64) (fun sh1 =>
                v2Rd64 (st + 176#64) (fun sn1 =>
                  v2Call0 Γc "lk_inc" [i64] (sh1, ()) (afterSave sh1 sn1 1#32))) m2'
            else afterSave sh sn hs m2') m1')) ml := by
    cases k with
    | zero =>
      dsimp only [v2IndCheckTypeLoop] at hL
      exact v2Call1_mono hL fun _ _ h => Or.inl h
    | succ k' =>
      dsimp only [v2IndCheckTypeLoop] at hL
      refine v2Call1_mono hL fun tag m1' htag => ?_
      by_cases ht7 : tag = 7#32
      · rw [ite_eq_left ht7] at htag; exact Or.inr ⟨k', Nat.lt_succ_self _, ht7, htag⟩
      · rw [ite_eq_right ht7] at htag; exact Or.inl ⟨ht7, htag⟩
  refine wp_v2Call1 hsub hStep fun tag m1' htag => wp_v2Eq32 (fun ht7 => ?_) fun htn => ?_
  · have ht7' : tag = 7#32 := ht7
    rcases htag with ⟨hbad, _⟩ | ⟨k', hlt, _, hB⟩
    · exact (hbad ht7').elim
    · refine wp_join_group (ts := [i64, i64, i64, i64, i64, i32, i32])
        (fun xs ml' => xs.2.2.2.2.2.2.1 = 0#32 ∧ v2IndCheckTypeLoop Γc st rt Ptail k'
          xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1 xs.2.2.2.2.2.1 ml')
        ?_ (fun _ hNext => ?_)
      · rintro _ ⟨cur', i', nidx', sh', sn', hs', _, ⟨⟩⟩ ml' ⟨_, hn⟩
        exact ih k' (cur', i', nidx', sh', sn', hs', ()) ml' hlt hn
      refine wp_v2Rd64_off hB fun np hnp => wp_v2Ult64 (fun hltp => ?_) fun hgep => ?_
      · have hltp' : i.ult np = true := hltp; rw [ite_eq_left hltp'] at hnp
        refine wp_v2Call1 hsub hnp fun pfv m3' hpfv =>
          wp_v2Eq64 (fun hp0 => by
              have hp0' : pfv = 0#64 := hp0; rw [ite_eq_left hp0'] at hpfv
              exact hDone (cur, i, nidx, sh, sn, hs, 15#32, ()) m3' hpfv) fun hpn => ?_
        have hpn' : pfv ≠ 0#64 := hpn; rw [ite_eq_right hpn'] at hpfv
        refine wp_v2Wr64_arr hpfv fun m4' h4' => wp_v2Add <| wp_v2Wr64_off h4' fun m5' h5' =>
          wp_v2Call1 hsub h5' fun bd m6' hbd => wp_v2Call1 hsub hbd fun inst m7' hinst =>
            wp_v2Call hsub hinst fun _ m8' h8' =>
              wp_v2Eq64 (fun hi0 => by
                  have hi0' : inst = 0#64 := hi0; rw [ite_eq_left hi0'] at h8'
                  exact hDone (0#64, i, nidx, sh, sn, hs, 15#32, ()) m8' h8') fun hin => ?_
        have hin' : inst ≠ 0#64 := hin; rw [ite_eq_right hin'] at h8'
        refine wp_v2Call1 hsub h8' fun cur' m9' hcur' => wp_v2Call hsub hcur' fun _ m10' h10' =>
          wp_v2Eq64 (fun hc0 => by
              have hc0' : cur' = 0#64 := hc0; rw [ite_eq_left hc0'] at h10'
              exact wp_v2Rd32_off h10' fun te hte =>
                hc0'.symm ▸ hDone (0#64, i, nidx, sh, sn, hs, te, ()) m10' hte) fun hcn => ?_
        have hcn' : cur' ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at h10'
        exact wp_v2Add <| hNext (cur', i + 1#64, nidx, sh, sn, hs, 0#32, ()) m10' ⟨rfl, h10'⟩
      · have hgep' : i.ult np = false := hgep
        rw [ite_eq_right (by simp [hgep'])] at hnp
        let afterSave : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop :=
          fun sh1 sn1 hs1 m3' =>
            if ¬ (nidx.ult 16#64 = true) then Ptail cur i nidx sh1 sn1 hs1 13#32 m3'
            else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ())
              (fun lfv m4' =>
                if lfv = 0#64 then Ptail cur i nidx sh1 sn1 hs1 15#32 m4'
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5' =>
                  v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ())
                    (fun inst m6' =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lfv, ()) (fun _ m7' =>
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8' =>
                          if inst = 0#64 then Ptail 0#64 i nidx sh1 sn1 hs1 15#32 m8'
                          else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                            (fun cur' m9' =>
                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10' =>
                                if cur' = 0#64 then
                                  v2Rd32 (st + 164#64) (fun te =>
                                    Ptail 0#64 i nidx sh1 sn1 hs1 te) m10'
                                else v2IndCheckTypeLoop Γc st rt Ptail k' cur' i
                                  (nidx + 1#64) sh1 sn1 hs1 m10') m9') m8') m7') m6') m5') m4') m3'
        refine wp_join_group (ts := [i64, i64, i32])
          (fun r m3' => afterSave r.1 r.2.1 r.2.2.1 m3') ?_ ?_
        · rintro _ ⟨sh1, sn1, hs1, ⟨⟩⟩ m3' has
          dsimp only [afterSave] at has
          refine wp_v2Uge64 (fun hge => by
              have hge' : nidx.ult 16#64 = false := hge
              rw [ite_eq_left (by simp [hge'])] at has
              exact hDone (cur, i, nidx, sh1, sn1, hs1, 13#32, ()) m3' has) fun hltn => ?_
          have hltn' : nidx.ult 16#64 = true := hltn
          rw [ite_eq_right (by simp [hltn'])] at has
          refine wp_v2Call1 hsub has fun lfv m4' hlfv =>
            wp_v2Eq64 (fun hl0 => by
                have hl0' : lfv = 0#64 := hl0; rw [ite_eq_left hl0'] at hlfv
                exact hDone (cur, i, nidx, sh1, sn1, hs1, 15#32, ()) m4' hlfv) fun hln => ?_
          have hln' : lfv ≠ 0#64 := hln; rw [ite_eq_right hln'] at hlfv
          refine wp_v2Call1 hsub hlfv fun bd m5' hbd => wp_v2Call1 hsub hbd fun inst m6' hinst =>
            wp_v2Call hsub hinst fun _ m7' h7' => wp_v2Call hsub h7' fun _ m8' h8' =>
              wp_v2Eq64 (fun hi0 => by
                  have hi0' : inst = 0#64 := hi0; rw [ite_eq_left hi0'] at h8'
                  exact hDone (0#64, i, nidx, sh1, sn1, hs1, 15#32, ()) m8' h8') fun hin => ?_
          have hin' : inst ≠ 0#64 := hin; rw [ite_eq_right hin'] at h8'
          refine wp_v2Call1 hsub h8' fun cur' m9' hcur' => wp_v2Call hsub hcur' fun _ m10' h10' =>
            wp_v2Eq64 (fun hc0 => by
                have hc0' : cur' = 0#64 := hc0; rw [ite_eq_left hc0'] at h10'
                exact wp_v2Rd32_off h10' fun te hte =>
                  hc0'.symm ▸ hDone (0#64, i, nidx, sh1, sn1, hs1, te, ()) m10' hte) fun hcn => ?_
          have hcn' : cur' ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at h10'
          exact wp_v2Add <| hNext (cur', i, nidx + 1#64, sh1, sn1, hs1, 0#32, ()) m10' ⟨rfl, h10'⟩
        · intro _ hJs
          exact wp_v2Eq32 (fun hhs0 => by
              have hhs0' : hs = 0#32 := hhs0; rw [ite_eq_left hhs0'] at hnp
              exact wp_v2Rd64_off hnp fun sh1 h1' => wp_v2Rd64_off h1' fun sn1 h2' =>
                wp_v2Call0 hsub h2' fun m3' h3' => hJs (sh1, sn1, 1#32, ()) m3' h3')
            (fun hhsn => by
              have hhsn' : hs ≠ 0#32 := hhsn; rw [ite_eq_right hhsn'] at hnp
              exact hJs (sh, sn, hs, ()) m1' hnp)
  · have htn' : tag ≠ 7#32 := htn
    rcases htag with ⟨_, hfin⟩ | ⟨_, _, ht7, _⟩
    · exact hDone (cur, i, nidx, sh, sn, hs, 0#32, ()) m1' hfin
    · exact (htn' ht7).elim

/-! ## 3. `lk_v2_ind_check_flags_and_elim` (`25/32`) -/

/-- Read `st->ind_type`, call `fn`, normalize `!= 0` to `0/1`, and store at `st + off`. -/
@[expose] def v2IndLoadFlag (Γc : Env) (st off : BitVec 64) (fn : Sym) (k : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  v2Rd64 (st + 56#64) (fun it =>
    v2Call1 Γc fn [i64] i32 (it, ()) (fun fv =>
      v2Wr32 (st + off) (if fv ≠ 0#32 then 1#32 else 0#32) k)) m

/-- Inner syntactic `FORALLE` scan checking `has_occ(ind_name, dom)` for `is_rec`. -/
@[expose] def v2IndIsRecInnerLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : Mem 64 → Prop) (onOom : Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, t, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (t, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone m1
        else v2Call1 Γc "lk_obj_tag" [i64] i32 (t, ()) (fun tag m2 =>
          tag ≠ 7#32 ∧ onDone m2) m1) m
  | k + 1, t, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (t, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone m1
        else v2Call1 Γc "lk_obj_tag" [i64] i32 (t, ()) (fun tag m2 =>
          if tag ≠ 7#32 then onDone m2
          else v2Rd64 (st + 8#64) (fun pool =>
            v2Rd64 (st + 64#64) (fun inm =>
              v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (t, 1#32, ()) (fun dom m3 =>
                v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool, inm, dom, ())
                  (fun ho m4 =>
                    if ho = 2#32 then onOom m4
                    else if ho ≠ 0#32 then v2Wr32 (st + 160#64) 1#32 onDone m4
                    else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (t, 2#32, ()) (fun bd m5 =>
                      v2IndIsRecInnerLoop Γc st rt onDone onOom k bd m5) m4) m3))) m2) m1) m

/-- Outer constructor list scan for `is_rec` in `lk_v2_ind_check_flags_and_elim`. -/
@[expose] def v2IndIsRecOuterLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : Mem 64 → Prop) (onOom : Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, cs, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 => sc ≠ 0#32 ∧ onDone m1) m
  | k + 1, cs, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone m1
        else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun c0 m2 =>
          v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (c0, ()) (fun t0 m3 =>
            ∃ ki, v2IndIsRecInnerLoop Γc st rt (fun m4 =>
              v2Rd32 (st + 160#64) (fun ir m5 =>
                if ir ≠ 0#32 then onDone m5
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl m6 =>
                  v2IndIsRecOuterLoop Γc st rt onDone onOom k tl m6) m5) m4)
              onOom ki t0 m3) m2) m1) m

/-- `is_k` 0-field arity check loop over ctor 0's syntactic `FORALLE`s. -/
@[expose] def v2IndIsKArityLoop (Γc : Env) (st : BitVec 64) (onDone : Mem 64 → Prop)
    (onErr : Mem 64 → Prop) : Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, ct, _, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (ct, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone m1
        else v2Call1 Γc "lk_obj_tag" [i64] i32 (ct, ()) (fun tag m2 =>
          tag ≠ 7#32 ∧ onDone m2) m1) m
  | n + 1, ct, k, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (ct, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone m1
        else v2Call1 Γc "lk_obj_tag" [i64] i32 (ct, ()) (fun tag m2 =>
          if tag ≠ 7#32 then onDone m2
          else v2Rd64 (st + 48#64) (fun np m3 =>
            if ¬ (k.ult np = true) then onErr m3
            else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (ct, 2#32, ()) (fun bd m4 =>
              v2IndIsKArityLoop Γc st onDone onErr n bd (k + 1#64) m4) m3) m2) m1) m

/-- Fresh elimination universe-param search loop (`u`, `u_1`, `u_2`, ... ∉ `lparams`). -/
@[expose] def v2IndFreshElimLoop (Γc : Env) (st rt u_base : BitVec 64)
    (onDone : BitVec 64 → Mem 64 → Prop) (onOom : Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, u_cur, _, m =>
      v2Rd64 (st + 8#64) (fun pool =>
        v2Rd64 (st + 40#64) (fun lps =>
          v2Call1 Γc "lk_v2_ind_name_in_list" [i64, i64, i64] i32 (pool, lps, u_cur, ())
            (fun hit m1 => hit = 0#32 ∧ onDone u_cur m1))) m
  | n + 1, u_cur, idx, m =>
      v2Rd64 (st + 8#64) (fun pool =>
        v2Rd64 (st + 40#64) (fun lps =>
          v2Call1 Γc "lk_v2_ind_name_in_list" [i64, i64, i64] i32 (pool, lps, u_cur, ())
            (fun hit m1 =>
              if hit ≠ 0#32 then
                v2Call1 Γc "lk_name_append_index_after" [i64, i64, i64] i64 (rt, u_base, idx, ())
                  (fun nu m2 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, u_cur, ()) (fun _ m3 =>
                      if nu = 0#64 then
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, u_base, ()) (fun _ => onOom) m3
                      else v2IndFreshElimLoop Γc st rt u_base onDone onOom n nu (idx + 1#64) m3)
                      m2) m1
              else onDone u_cur m1))) m

/-- Fresh elimination universe-level allocator tail in `lk_v2_ind_check_flags_and_elim`. -/
@[expose] def v2IndFlagsPickElim (Γc : Env) (st rt : BitVec 64) (Q : Post [i32]) (m3 : Mem 64) :
    Prop :=
  v2Call1 Γc "lk_v2_ind_mk_short_name" [i64, i64, i64] i64 (rt, 0x75#64, 1#64, ()) (fun ub m4 =>
    if ub = 0#64 then Q (15#32, ()) m4
    else v2Call0 Γc "lk_inc" [i64] (ub, ()) (fun m5 =>
      ∃ n, v2IndFreshElimLoop Γc st rt ub (fun ucur m6 =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7 =>
          v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur, ()) (fun el m8 =>
            if el = 0#64 then Q (15#32, ()) m8
            else v2Wr64 (st + 120#64) el (Q (0#32, ())) m8) m7) m6)
        (Q (15#32, ())) n ub 1#64 m5) m4) m3

/-- Post-`is_k` large-elim & `elim_level` tail in `lk_v2_ind_check_flags_and_elim`. -/
@[expose] def v2IndFlagsAfterK (Γc : Env) (st rt : BitVec 64) (Q : Post [i32]) (mK : Mem 64) :
    Prop :=
  v2Rd32 (st + 156#64) (fun hle m1 =>
    if hle ≠ 0#32 then
      v2Rd32 (st + 140#64) (fun imp m2 =>
        if imp ≠ 0#32 then Q (13#32, ()) m2
        else
          let pickElim := v2IndFlagsPickElim Γc st rt Q
          v2Rd32 (st + 136#64) (fun nz m3 =>
            if nz = 0#32 then
              v2Rd64 (st + 88#64) (fun nc m4 =>
                if (1#64 : BitVec 64).ult nc = true then Q (13#32, ()) m4
                else v2Rd64 (st + 88#64) (fun nc2 m5 =>
                  if nc2 = 1#64 then
                    v2Rd32 (st + 152#64) (fun he m6 =>
                      if he = 0#32 then
                        v2Rd32 (st + 144#64) (fun ik m7 =>
                          if ik = 0#32 then Q (13#32, ()) m7 else pickElim m7) m6
                      else pickElim m6) m5
                  else pickElim m5) m4) m3
            else pickElim m3) m2) m1
    else v2Rd32 (st + 144#64) (fun ik m2 =>
      if ik ≠ 0#32 then Q (13#32, ()) m2
      else v2Call1 Γc "lk_level_zero" [] i64 () (fun lz =>
        v2Wr64 (st + 120#64) lz (Q (0#32, ()))) m2) m1) mK

/-- Post-projection `is_k` validation tail in `lk_v2_ind_check_flags_and_elim`. -/
@[expose] def v2IndFlagsAfterProj (Γc : Env) (st rt : BitVec 64) (Q : Post [i32]) (mP : Mem 64) :
    Prop :=
  v2Rd32 (st + 144#64) (fun ik m1 =>
    if ik ≠ 0#32 then
      v2Rd64 (st + 112#64) (fun rl =>
        v2Call1 Γc "lk_level_normalizes_to_zero" [i64, i64] i32 (rt, rl, ()) (fun nz m2 =>
          if nz = 2#32 then Q (15#32, ()) m2
          else if nz = 0#32 then Q (13#32, ()) m2
          else v2Rd64 (st + 88#64) (fun nc m3 =>
            if nc ≠ 1#64 then Q (13#32, ()) m3
            else v2Rd64 (st + 80#64) (fun cs0 =>
              v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs0, 0#32, ()) (fun c0 m4 =>
                v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (c0, ()) (fun ct0 m5 =>
                  ∃ n, v2IndIsKArityLoop Γc st (v2IndFlagsAfterK Γc st rt Q) (Q (13#32, ()))
                    n ct0 0#64 m5) m4)) m3) m2)) m1
    else v2IndFlagsAfterK Γc st rt Q m1) mP

/-- Post-`is_rec` validation tail (`has_projs`, `has_eta`, `is_k`, `has_large_elim`). -/
@[expose] def v2IndFlagsElimTail (Γc : Env) (st rt : BitVec 64) (Q : Post [i32]) (m : Mem 64) :
    Prop :=
  let afterProj := v2IndFlagsAfterProj Γc st rt Q
  v2Rd32 (st + 148#64) (fun hp m1 =>
    if hp = 0#32 then
      v2Rd32 (st + 152#64) (fun he m2 => if he ≠ 0#32 then Q (13#32, ()) m2 else afterProj m2) m1
    else v2Rd64 (st + 88#64) (fun nc m2 =>
      if nc ≠ 1#64 then Q (13#32, ()) m2
      else v2Rd64 (st + 216#64) (fun ni m3 =>
        if ni ≠ 0#64 then Q (13#32, ()) m3
        else v2Rd32 (st + 140#64) (fun imp m4 =>
          if imp ≠ 0#32 then Q (13#32, ()) m4
          else v2Rd32 (st + 152#64) (fun he m5 =>
            if he ≠ 0#32 then
              v2Rd32 (st + 160#64) (fun ir m6 =>
                if ir ≠ 0#32 then Q (13#32, ()) m6 else afterProj m6) m5
            else afterProj m5) m4) m3) m2) m1) m

/-- CPS spec for `lk_v2_ind_check_flags_and_elim(st)`. -/
@[expose] def v2IndCheckFlagsAndElimSpec (Γc : Env) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2IndLoadFlag Γc st 140#64 "lk_indtype_is_impredicative" <|
      v2IndLoadFlag Γc st 144#64 "lk_indtype_is_k" <|
      v2IndLoadFlag Γc st 148#64 "lk_indtype_has_projections" <|
      v2IndLoadFlag Γc st 152#64 "lk_indtype_has_eta" <|
      v2IndLoadFlag Γc st 156#64 "lk_indtype_has_large_elim" <|
      fun m1 =>
        let afterImp : Mem 64 → Prop := fun m2 =>
          v2Rd64 (st + 80#64) (fun cs0 m3 =>
            ∃ n, v2IndIsRecOuterLoop Γc st rt (v2IndFlagsElimTail Γc st rt Q) (Q (15#32, ()))
              n cs0 m3) m2
        v2Rd32 (st + 140#64) (fun imp m2 =>
          if imp ≠ 0#32 then
            v2Rd64 (st + 112#64) (fun rl =>
              v2Call1 Γc "lk_level_normalizes_to_zero" [i64, i64] i32 (rt, rl, ()) (fun z m3 =>
                if z = 2#32 then Q (15#32, ()) m3
                else if z = 0#32 then Q (13#32, ()) m3
                else afterImp m3)) m2
          else afterImp m2) m1) m

private theorem wp_v2LoadFlag {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) {rs : List Ty}
    {st off : BitVec 64} {fn : Sym} {m : Mem 64} {Q : Post rs} {X : XPost} {k' : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hpre : v2IndLoadFlag Γc st off fn k' m) (hcont : ∀ m1, k' m1 → wp Γ Q X k m1) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p3 =>
        v2Add (.var st) (.imm off) fun p0 => .store (t := i32) (.var p3.1) (.var p0.1) k)
      Blocks.nil)
      fun Js => v2Add (.var st) (.imm 56#64) fun p1 => .load i64 (.var p1.1) fun it =>
        .call (as := [i64]) (bs := [i32]) fn (.var it, ()) fun p2 =>
          v2Cmp .ne (.var p2.1) (.imm 0#32)
            (.jump Js.1 (.imm 1#32, ())) (.jump Js.1 (.imm 0#32, ()))) m :=
  wp_join_group (ts := [i32]) (fun r m1 => v2Wr32 (st + off) r.1 k' m1)
    (by rintro _ ⟨v, ⟨⟩⟩ m1 hw; exact wp_v2Wr32_off hw hcont)
    fun _ hJ => wp_v2Rd64_off hpre fun _ h1 => wp_v2Call1 hsub h1 fun fv m1 h2 =>
      wp_v2Ne32 (fun hn => by
          have hn' : fv ≠ 0#32 := hn; rw [ite_eq_left hn'] at h2; exact hJ (1#32, ()) m1 h2)
        (fun h0 => by
          have h0' : fv = 0#32 := h0
          rw [ite_eq_right (Classical.not_not.mpr h0')] at h2; exact hJ (0#32, ()) m1 h2)

/-- Function `25/32`: `lk_v2_ind_check_flags_and_elim` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_check_flags_and_elim_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndCheckFlagsAndElimSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_check_flags_and_elim.body xs m Q X := by
  dsimp [lk_v2_ind_check_flags_and_elim]; rintro ⟨st, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_check_flags_and_elim_body; dsimp only [v2IndCheckFlagsAndElimSpec] at h
  refine wp_v2Rd64 h fun rt h0 => wp_v2LoadFlag hsub h0 fun _ h1 =>
    wp_v2LoadFlag hsub h1 fun _ h2 => wp_v2LoadFlag hsub h2 fun _ h3 =>
      wp_v2LoadFlag hsub h3 fun _ h4 => wp_v2LoadFlag hsub h4 fun m1 h5 => ?_
  let afterImp : Mem 64 → Prop := fun m2 =>
    v2Rd64 (st + 80#64) (fun cs0 m3 =>
      ∃ n, v2IndIsRecOuterLoop Γc st rt (v2IndFlagsElimTail Γc st rt Q) (Q (15#32, ())) n cs0 m3)
      m2
  refine wp_join_group (ts := []) (fun _ m2 => afterImp m2) ?_ ?_
  · rintro _ ⟨⟩ m2 ha
    dsimp only [afterImp] at ha
    refine wp_v2Rd64_off ha fun cs0 ⟨n0, hn0⟩ => ?_
    refine wp_join_group (ts := [i64]) (fun _ m3 => v2IndFlagsElimTail Γc st rt Q m3) ?_ ?_
    · rintro _ ⟨_, ⟨⟩⟩ m3 htail
      dsimp only [v2IndFlagsElimTail] at htail
      let afterK := v2IndFlagsAfterK Γc st rt Q
      let afterProj := v2IndFlagsAfterProj Γc st rt Q
      refine wp_join_group (ts := []) (fun _ mP => afterProj mP) ?_ ?_
      · rintro _ ⟨⟩ mP hP
        dsimp only [afterProj, v2IndFlagsAfterProj] at hP
        refine wp_join_group (ts := []) (fun _ mK => afterK mK) ?_ ?_
        · rintro _ ⟨⟩ mK hK
          dsimp only [afterK, v2IndFlagsAfterK] at hK
          refine wp_join_group (ts := []) (fun _ mEnd => Q (0#32, ()) mEnd)
            (fun _ _ _ hq => hq) fun _ hRet0 => ?_
          refine wp_v2Rd32_off hK fun hle hhle => wp_v2Ne32 (fun hlen => ?_) fun hle0 => ?_
          · have hlen' : hle ≠ 0#32 := hlen; rw [ite_eq_left hlen'] at hhle
            refine wp_v2Rd32_off hhle fun imp himp =>
              wp_v2Ne32 (fun himpn => by
                  have himpn' : imp ≠ 0#32 := himpn; rw [ite_eq_left himpn'] at himp; exact himp)
                fun himp0 => ?_
            have himp0' : imp = 0#32 := himp0
            rw [ite_eq_right (Classical.not_not.mpr himp0')] at himp
            let pickElim := v2IndFlagsPickElim Γc st rt Q
            refine wp_join_group (ts := []) (fun _ m3' => pickElim m3') ?_ ?_
            · rintro _ ⟨⟩ m3' hpe
              dsimp only [pickElim, v2IndFlagsPickElim] at hpe
              refine wp_v2Call1 hsub hpe fun ub m4' hub =>
                wp_v2Eq64 (fun hub0 => by
                    have hub0' : ub = 0#64 := hub0; rw [ite_eq_left hub0'] at hub; exact hub)
                  fun hubn => ?_
              have hubn' : ub ≠ 0#64 := hubn; rw [ite_eq_right hubn'] at hub
              refine wp_v2Call0 hsub hub fun m5' ⟨nf, hnf⟩ =>
                wp_loop_group (ts := [i64, i64])
                  (fun n xs ml => v2IndFreshElimLoop Γc st rt ub (fun ucur m6' =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7' =>
                      v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur, ()) (fun el m8' =>
                        if el = 0#64 then Q (15#32, ()) m8'
                        else v2Wr64 (st + 120#64) el (Q (0#32, ())) m8') m7') m6')
                    (Q (15#32, ())) n xs.1 xs.2.1 ml)
                  ?_ (fun _ hJ => hJ nf (ub, 1#64, ()) m5' hnf)
              intro _ n ⟨ucur, idx, ⟨⟩⟩ ml ih hL
              have hFStep : v2Rd64 (st + 8#64) (fun pool =>
                  v2Rd64 (st + 40#64) (fun lps =>
                    v2Call1 Γc "lk_v2_ind_name_in_list" [i64, i64, i64] i32 (pool, lps, ucur, ())
                      (fun hit m6' =>
                        (hit = 0#32 ∧ v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7' =>
                          v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur, ())
                            (fun el m8' =>
                              if el = 0#64 then Q (15#32, ()) m8'
                              else v2Wr64 (st + 120#64) el (Q (0#32, ())) m8') m7') m6') ∨
                        (∃ n', n' < n ∧ hit ≠ 0#32 ∧
                          v2Call1 Γc "lk_name_append_index_after" [i64, i64, i64] i64
                            (rt, ub, idx, ()) (fun nu m7' =>
                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ucur, ()) (fun _ m8' =>
                                if nu = 0#64 then
                                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ())
                                    (fun _ => Q (15#32, ())) m8'
                                else v2IndFreshElimLoop Γc st rt ub (fun ucur' m9' =>
                                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m10' =>
                                    v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur', ())
                                      (fun el m11' =>
                                        if el = 0#64 then Q (15#32, ()) m11'
                                        else v2Wr64 (st + 120#64) el (Q (0#32, ())) m11') m10') m9')
                                  (Q (15#32, ())) n' nu (idx + 1#64) m8') m7') m6')))) ml := by
                cases n with
                | zero =>
                  dsimp only [v2IndFreshElimLoop] at hL
                  exact v2Rd64_mono hL fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
                    v2Call1_mono h2 fun _ _ h3 => Or.inl h3
                | succ n' =>
                  dsimp only [v2IndFreshElimLoop] at hL
                  refine v2Rd64_mono hL fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
                    v2Call1_mono h2 fun hit m6' h3 => ?_
                  by_cases hh : hit ≠ 0#32
                  · rw [ite_eq_left hh] at h3; exact Or.inr ⟨n', Nat.lt_succ_self _, hh, h3⟩
                  · rw [ite_eq_right hh] at h3; exact Or.inl ⟨Classical.not_not.mp hh, h3⟩
              refine wp_v2Rd64_off hFStep fun pool h1' => wp_v2Rd64_off h1' fun lps h2' =>
                wp_v2Call1 hsub h2' fun hit m6' hhit => wp_v2Ne32 (fun hhn => ?_) fun hh0 => ?_
              · have hhn' : hit ≠ 0#32 := hhn
                rcases hhit with ⟨hbad, _⟩ | ⟨n', hlt', _, hB⟩
                · exact (hhn' hbad).elim
                · refine wp_v2Call1 hsub hB fun nu m7' hnu => wp_v2Call hsub hnu fun _ m8' h8' =>
                    wp_v2Eq64 (fun hnu0 => by
                        have hnu0' : nu = 0#64 := hnu0; rw [ite_eq_left hnu0'] at h8'
                        exact wp_v2Call hsub h8' fun _ _ hq => hq) fun hnun => ?_
                  have hnun' : nu ≠ 0#64 := hnun; rw [ite_eq_right hnun'] at h8'
                  exact wp_v2Add <| ih n' (nu, idx + 1#64, ()) m8' hlt' h8'
              · have hh0' : hit = 0#32 := hh0
                rcases hhit with ⟨_, hfin⟩ | ⟨_, _, hbad, _⟩
                · exact wp_v2Call hsub hfin fun _ m7' h7' =>
                    wp_v2Call1 hsub h7' fun el m8' hel =>
                      wp_v2Eq64 (fun hel0 => by
                          have hel0' : el = 0#64 := hel0; rw [ite_eq_left hel0'] at hel; exact hel)
                        (fun heln => by
                          have heln' : el ≠ 0#64 := heln; rw [ite_eq_right heln'] at hel
                          exact wp_v2Wr64_off hel fun m9' hq => hRet0 () m9' hq)
                · exact (hbad hh0').elim
            · intro _ hPick
              refine wp_v2Rd32_off himp fun nz hnz =>
                wp_v2Eq32 (fun hnz0 => ?_) (fun hnzn => by
                    have hnzn' : nz ≠ 0#32 := hnzn; rw [ite_eq_right hnzn'] at hnz
                    exact hPick () mK hnz)
              have hnz0' : nz = 0#32 := hnz0; rw [ite_eq_left hnz0'] at hnz
              refine wp_v2Rd64_off hnz fun nc hnc =>
                wp_v2Ugt64 (fun hgt => by
                    have hgt' : (1#64 : BitVec 64).ult nc = true := hgt
                    rw [ite_eq_left hgt'] at hnc; exact hnc) fun hle1 => ?_
              have hle1' : (1#64 : BitVec 64).ult nc = false := hle1
              rw [ite_eq_right (by simp [hle1'])] at hnc
              refine wp_v2Rd64_off hnc fun nc2 hnc2 =>
                wp_v2Eq64 (fun hnc1 => ?_) (fun hncn => by
                    have hncn' : nc2 ≠ 1#64 := hncn; rw [ite_eq_right hncn'] at hnc2
                    exact hPick () mK hnc2)
              have hnc1' : nc2 = 1#64 := hnc1; rw [ite_eq_left hnc1'] at hnc2
              refine wp_v2Rd32_off hnc2 fun he hhe =>
                wp_v2Eq32 (fun hhe0 => ?_) (fun hhen => by
                    have hhen' : he ≠ 0#32 := hhen; rw [ite_eq_right hhen'] at hhe
                    exact hPick () mK hhe)
              have hhe0' : he = 0#32 := hhe0; rw [ite_eq_left hhe0'] at hhe
              exact wp_v2Rd32_off hhe fun ik hik =>
                wp_v2Eq32 (fun hik0 => by
                    have hik0' : ik = 0#32 := hik0; rw [ite_eq_left hik0'] at hik; exact hik)
                  (fun hikn => by
                    have hikn' : ik ≠ 0#32 := hikn; rw [ite_eq_right hikn'] at hik
                    exact hPick () mK hik)
          · have hle0' : hle = 0#32 := hle0
            rw [ite_eq_right (Classical.not_not.mpr hle0')] at hhle
            exact wp_v2Rd32_off hhle fun ik hik =>
              wp_v2Ne32 (fun hikn => by
                  have hikn' : ik ≠ 0#32 := hikn; rw [ite_eq_left hikn'] at hik; exact hik)
                fun hik0 => by
                  have hik0' : ik = 0#32 := hik0
                  rw [ite_eq_right (Classical.not_not.mpr hik0')] at hik
                  exact wp_v2Call1 hsub hik fun lz m1' hlz =>
                    wp_v2Wr64_off hlz fun m2' hq => hRet0 () m2' hq
        · intro _ hAfterK
          refine wp_v2Rd32_off hP fun ik hik =>
            wp_v2Ne32 (fun hikn => ?_) (fun hik0 => by
                have hik0' : ik = 0#32 := hik0
                rw [ite_eq_right (Classical.not_not.mpr hik0')] at hik; exact hAfterK () mP hik)
          have hikn' : ik ≠ 0#32 := hikn; rw [ite_eq_left hikn'] at hik
          refine wp_v2Rd64_off hik fun rl hrl => wp_v2Call1 hsub hrl fun nz m2' hnz =>
            wp_v2Eq32 (fun hnz2 => by
                have hnz2' : nz = 2#32 := hnz2; rw [ite_eq_left hnz2'] at hnz; exact hnz)
              fun hnz2 => ?_
          have hnz2' : nz ≠ 2#32 := hnz2; rw [ite_eq_right hnz2'] at hnz
          refine wp_v2Eq32 (fun hnz0 => by
              have hnz0' : nz = 0#32 := hnz0; rw [ite_eq_left hnz0'] at hnz; exact hnz)
            fun hnz0 => ?_
          have hnz0' : nz ≠ 0#32 := hnz0; rw [ite_eq_right hnz0'] at hnz
          refine wp_v2Rd64_off hnz fun nc hnc =>
            wp_v2Ne64 (fun hncn => by
                have hncn' : nc ≠ 1#64 := hncn; rw [ite_eq_left hncn'] at hnc; exact hnc)
              fun hnc1 => ?_
          have hnc1' : nc = 1#64 := hnc1
          rw [ite_eq_right (Classical.not_not.mpr hnc1')] at hnc
          refine wp_v2Rd64_off hnc fun cs0' hcs0 => wp_v2Call1 hsub hcs0 fun c0 m4' hc0 =>
            wp_v2Call1 hsub hc0 fun ct0 m5' ⟨nk, hnk⟩ =>
              wp_loop_group (ts := [i64, i64])
                (fun n xs ml => v2IndIsKArityLoop Γc st afterK (Q (13#32, ())) n xs.1 xs.2.1 ml)
                ?_ (fun _ hJ => hJ nk (ct0, 0#64, ()) m5' hnk)
          intro _ n ⟨ct, kv, ⟨⟩⟩ ml ih hL
          have hKStep : v2Call1 Γc "lk_is_scalar" [i64] i32 (ct, ()) (fun sc m1' =>
              if sc ≠ 0#32 then afterK m1'
              else v2Call1 Γc "lk_obj_tag" [i64] i32 (ct, ()) (fun tag m2'' =>
                (tag ≠ 7#32 ∧ afterK m2'') ∨
                (∃ n', n' < n ∧ tag = 7#32 ∧
                  v2Rd64 (st + 48#64) (fun np m3'' =>
                    if ¬ (kv.ult np = true) then Q (13#32, ()) m3''
                    else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (ct, 2#32, ()) (fun bd m4'' =>
                      v2IndIsKArityLoop Γc st afterK (Q (13#32, ())) n' bd (kv + 1#64) m4'') m3'')
                    m2'')) m1') ml := by
            cases n with
            | zero =>
              dsimp only [v2IndIsKArityLoop] at hL
              refine v2Call1_mono hL fun sc m1' hsc => ?_
              by_cases hsn : sc ≠ 0#32
              · rw [ite_eq_left hsn] at hsc ⊢; exact hsc
              · rw [ite_eq_right hsn] at hsc ⊢; exact v2Call1_mono hsc fun _ _ h => Or.inl h
            | succ n' =>
              dsimp only [v2IndIsKArityLoop] at hL
              refine v2Call1_mono hL fun sc m1' hsc => ?_
              by_cases hsn : sc ≠ 0#32
              · rw [ite_eq_left hsn] at hsc ⊢; exact hsc
              · rw [ite_eq_right hsn] at hsc ⊢
                refine v2Call1_mono hsc fun tag m2'' htag => ?_
                by_cases htn : tag ≠ 7#32
                · rw [ite_eq_left htn] at htag; exact Or.inl ⟨htn, htag⟩
                · rw [ite_eq_right htn] at htag
                  exact Or.inr ⟨n', Nat.lt_succ_self _, Classical.not_not.mp htn, htag⟩
          exact wp_v2Call1 hsub hKStep fun sc m1' hsc =>
            wp_v2Eq32 (fun hs0 => by
                have hs0' : sc = 0#32 := hs0
                rw [ite_eq_right (Classical.not_not.mpr hs0')] at hsc
                exact wp_v2Call1 hsub hsc fun tag m2'' htag =>
                  wp_v2Eq32 (fun ht7 => by
                      have ht7' : tag = 7#32 := ht7
                      rcases htag with ⟨hbad, _⟩ | ⟨n', hlt', _, hB⟩
                      · exact (hbad ht7').elim
                      · exact wp_v2Rd64_off hB fun np hnp =>
                          wp_v2CmpBits (fun hge => by
                              have hge' : kv.ult np = false := by
                                simp only [CmpOp.evalBits, BitVec.ule, BitVec.ult,
                                  decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hge ⊢
                                exact hge
                              rw [ite_eq_left (by simp [hge'])] at hnp; exact hnp)
                            (fun hltv => by
                              have hltv' : kv.ult np = true := by
                                simp only [CmpOp.evalBits, BitVec.ule, BitVec.ult,
                                  decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_le] at hltv ⊢
                                exact hltv
                              rw [ite_eq_right (by simp [hltv'])] at hnp
                              exact wp_v2Call1 hsub hnp fun bd m4'' hbd =>
                                wp_v2Add <| ih n' (bd, kv + 1#64, ()) m4'' hlt' hbd))
                    (fun htn => by
                      have htn' : tag ≠ 7#32 := htn
                      rcases htag with ⟨_, hk⟩ | ⟨_, _, ht7, _⟩
                      · exact hAfterK () m2'' hk
                      · exact (htn' ht7).elim))
              (fun hsn => by
                have hsn' : sc ≠ 0#32 := hsn; rw [ite_eq_left hsn'] at hsc
                exact hAfterK () m1' hsc)
      · intro _ hAfterProj
        refine wp_v2Rd32_off htail fun hp hhp => wp_v2Eq32 (fun hhp0 => ?_) fun hhpn => ?_
        · have hhp0' : hp = 0#32 := hhp0; rw [ite_eq_left hhp0'] at hhp
          exact wp_v2Rd32_off hhp fun he hhe =>
            wp_v2Ne32 (fun hhen => by
                have hhen' : he ≠ 0#32 := hhen; rw [ite_eq_left hhen'] at hhe; exact hhe)
              (fun hhe0 => by
                have hhe0' : he = 0#32 := hhe0
                rw [ite_eq_right (Classical.not_not.mpr hhe0')] at hhe; exact hAfterProj () m3 hhe)
        · have hhpn' : hp ≠ 0#32 := hhpn; rw [ite_eq_right hhpn'] at hhp
          refine wp_v2Rd64_off hhp fun nc hnc =>
            wp_v2Ne64 (fun hncn => by
                have hncn' : nc ≠ 1#64 := hncn; rw [ite_eq_left hncn'] at hnc; exact hnc)
              fun hnc1 => ?_
          have hnc1' : nc = 1#64 := hnc1
          rw [ite_eq_right (Classical.not_not.mpr hnc1')] at hnc
          refine wp_v2Rd64_off hnc fun ni hni =>
            wp_v2Ne64 (fun hnin => by
                have hnin' : ni ≠ 0#64 := hnin; rw [ite_eq_left hnin'] at hni; exact hni)
              fun hni0 => ?_
          have hni0' : ni = 0#64 := hni0
          rw [ite_eq_right (Classical.not_not.mpr hni0')] at hni
          refine wp_v2Rd32_off hni fun imp himp =>
            wp_v2Ne32 (fun himpn => by
                have himpn' : imp ≠ 0#32 := himpn; rw [ite_eq_left himpn'] at himp; exact himp)
              fun himp0 => ?_
          have himp0' : imp = 0#32 := himp0
          rw [ite_eq_right (Classical.not_not.mpr himp0')] at himp
          exact wp_v2Rd32_off himp fun he hhe =>
            wp_v2Ne32 (fun hhen => by
                have hhen' : he ≠ 0#32 := hhen; rw [ite_eq_left hhen'] at hhe
                exact wp_v2Rd32_off hhe fun ir hir =>
                  wp_v2Ne32 (fun hirn => by
                      have hirn' : ir ≠ 0#32 := hirn; rw [ite_eq_left hirn'] at hir; exact hir)
                    (fun hir0 => by
                      have hir0' : ir = 0#32 := hir0
                      rw [ite_eq_right (Classical.not_not.mpr hir0')] at hir
                      exact hAfterProj () m3 hir))
              (fun hhe0 => by
                have hhe0' : he = 0#32 := hhe0
                rw [ite_eq_right (Classical.not_not.mpr hhe0')] at hhe
                exact hAfterProj () m3 hhe)
    · intro _ hAfterRec
      refine wp_loop_group (ts := [i64])
        (fun n xs ml => v2IndIsRecOuterLoop Γc st rt (v2IndFlagsElimTail Γc st rt Q) (Q (15#32, ()))
          n xs.1 ml) ?_ (fun _ hJ => hJ n0 (cs0, ()) m2 hn0)
      intro _ n ⟨cs, ⟨⟩⟩ ml ih hL
      have hOStep : v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun sc m1' =>
          (sc ≠ 0#32 ∧ v2IndFlagsElimTail Γc st rt Q m1') ∨
          (∃ n', n' < n ∧ sc = 0#32 ∧
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 0#32, ()) (fun c0 m2' =>
              v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (c0, ()) (fun t0 m3' =>
                ∃ ki, v2IndIsRecInnerLoop Γc st rt (fun m4' =>
                  v2Rd32 (st + 160#64) (fun ir m5' =>
                    if ir ≠ 0#32 then v2IndFlagsElimTail Γc st rt Q m5'
                    else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl m6' =>
                      v2IndIsRecOuterLoop Γc st rt (v2IndFlagsElimTail Γc st rt Q) (Q (15#32, ()))
                        n' tl m6') m5') m4') (Q (15#32, ())) ki t0 m3') m2') m1')) ml := by
        cases n with
        | zero =>
          dsimp only [v2IndIsRecOuterLoop] at hL
          exact v2Call1_mono hL fun _ _ h => Or.inl h
        | succ n' =>
          dsimp only [v2IndIsRecOuterLoop] at hL
          refine v2Call1_mono hL fun sc m1' hsc => ?_
          by_cases hsn : sc ≠ 0#32
          · rw [ite_eq_left hsn] at hsc; exact Or.inl ⟨hsn, hsc⟩
          · rw [ite_eq_right hsn] at hsc
            exact Or.inr ⟨n', Nat.lt_succ_self _, Classical.not_not.mp hsn, hsc⟩
      refine wp_v2Call1 hsub hOStep fun sc m1' hsc => wp_v2Eq32 (fun hs0 => ?_) fun hsn => ?_
      · have hs0' : sc = 0#32 := hs0
        rcases hsc with ⟨hbad, _⟩ | ⟨n', hlt', _, hB⟩
        · exact (hbad hs0').elim
        · refine wp_v2Call1 hsub hB fun c0 m2' hc0 => wp_v2Call1 hsub hc0 fun t0 m3' ⟨ki, hki⟩ => ?_
          let Pinner : Mem 64 → Prop := fun m4' =>
            v2Rd32 (st + 160#64) (fun ir m5' =>
              if ir ≠ 0#32 then v2IndFlagsElimTail Γc st rt Q m5'
              else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) (fun tl m6' =>
                v2IndIsRecOuterLoop Γc st rt (v2IndFlagsElimTail Γc st rt Q) (Q (15#32, ()))
                  n' tl m6') m5') m4'
          refine wp_join_group (ts := [i64]) (fun _ m4' => Pinner m4') ?_ ?_
          · rintro _ ⟨_, ⟨⟩⟩ m4' hp
            dsimp only [Pinner] at hp
            exact wp_v2Rd32_off hp fun ir hir =>
              wp_v2Ne32 (fun hirn => by
                  have hirn' : ir ≠ 0#32 := hirn; rw [ite_eq_left hirn'] at hir
                  exact hAfterRec (cs, ()) m4' hir)
                (fun hir0 => by
                  have hir0' : ir = 0#32 := hir0
                  rw [ite_eq_right (Classical.not_not.mpr hir0')] at hir
                  exact wp_v2Call1 hsub hir fun tl m6' htl => ih n' (tl, ()) m6' hlt' htl)
          · intro _ hInDone
            refine wp_loop_group (ts := [i64])
              (fun k xs mli => v2IndIsRecInnerLoop Γc st rt Pinner (Q (15#32, ())) k xs.1 mli)
              ?_ (fun _ hJ => hJ ki (t0, ()) m3' hki)
            intro _ k ⟨tv, ⟨⟩⟩ mli ihi hI
            have hIStep : v2Call1 Γc "lk_is_scalar" [i64] i32 (tv, ()) (fun sci m4' =>
                if sci ≠ 0#32 then Pinner m4'
                else v2Call1 Γc "lk_obj_tag" [i64] i32 (tv, ()) (fun tag m5' =>
                  (tag ≠ 7#32 ∧ Pinner m5') ∨
                  (∃ k', k' < k ∧ tag = 7#32 ∧
                    v2Rd64 (st + 8#64) (fun pool =>
                      v2Rd64 (st + 64#64) (fun inm =>
                        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tv, 1#32, ()) (fun dom m6' =>
                          v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32
                            (rt, pool, inm, dom, ()) (fun ho m7' =>
                              if ho = 2#32 then Q (15#32, ()) m7'
                              else if ho ≠ 0#32 then v2Wr32 (st + 160#64) 1#32 Pinner m7'
                              else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tv, 2#32, ())
                                (fun bd m8' =>
                                  v2IndIsRecInnerLoop Γc st rt Pinner (Q (15#32, ())) k' bd m8')
                                m7') m6'))) m5')) m4') mli := by
              cases k with
              | zero =>
                dsimp only [v2IndIsRecInnerLoop] at hI
                refine v2Call1_mono hI fun sci m4' hsci => ?_
                by_cases hsn' : sci ≠ 0#32
                · rw [ite_eq_left hsn'] at hsci ⊢; exact hsci
                · rw [ite_eq_right hsn'] at hsci ⊢; exact v2Call1_mono hsci fun _ _ h => Or.inl h
              | succ k' =>
                dsimp only [v2IndIsRecInnerLoop] at hI
                refine v2Call1_mono hI fun sci m4' hsci => ?_
                by_cases hsn' : sci ≠ 0#32
                · rw [ite_eq_left hsn'] at hsci ⊢; exact hsci
                · rw [ite_eq_right hsn'] at hsci ⊢
                  refine v2Call1_mono hsci fun tag m5' htag => ?_
                  by_cases htn' : tag ≠ 7#32
                  · rw [ite_eq_left htn'] at htag; exact Or.inl ⟨htn', htag⟩
                  · rw [ite_eq_right htn'] at htag
                    exact Or.inr ⟨k', Nat.lt_succ_self _, Classical.not_not.mp htn', htag⟩
            exact wp_v2Call1 hsub hIStep fun sci m4' hsci =>
              wp_v2Eq32 (fun hs0i => by
                  have hs0i' : sci = 0#32 := hs0i
                  rw [ite_eq_right (Classical.not_not.mpr hs0i')] at hsci
                  exact wp_v2Call1 hsub hsci fun tag m5' htag =>
                    wp_v2Eq32 (fun ht7 => by
                        have ht7' : tag = 7#32 := ht7
                        rcases htag with ⟨hbad, _⟩ | ⟨k', hlti, _, hBI⟩
                        · exact (hbad ht7').elim
                        · exact wp_v2Rd64_off hBI fun pool h1' => wp_v2Rd64_off h1' fun inm h2' =>
                            wp_v2Call1 hsub h2' fun dom m6' hdom =>
                              wp_v2Call1 hsub hdom fun ho m7' hho =>
                                wp_v2Eq32 (fun hho2 => by
                                    have hho2' : ho = 2#32 := hho2; rw [ite_eq_left hho2'] at hho
                                    exact hho)
                                  (fun hho2 => by
                                    have hho2' : ho ≠ 2#32 := hho2; rw [ite_eq_right hho2'] at hho
                                    exact wp_v2Ne32 (fun hhon => by
                                        have hhon' : ho ≠ 0#32 := hhon
                                        rw [ite_eq_left hhon'] at hho
                                        exact wp_v2Wr32_off hho fun m8' hp =>
                                          hInDone (tv, ()) m8' hp)
                                      (fun hho0 => by
                                        have hho0' : ho = 0#32 := hho0
                                        rw [ite_eq_right (Classical.not_not.mpr hho0')] at hho
                                        exact wp_v2Call1 hsub hho fun bd m8' hbd =>
                                          ihi k' (bd, ()) m8' hlti hbd)))
                      (fun htn => by
                        have htn' : tag ≠ 7#32 := htn
                        rcases htag with ⟨_, hp⟩ | ⟨_, _, ht7, _⟩
                        · exact hInDone (tv, ()) m5' hp
                        · exact (htn' ht7).elim))
                (fun hsni => by
                  have hsni' : sci ≠ 0#32 := hsni; rw [ite_eq_left hsni'] at hsci
                  exact hInDone (tv, ()) m4' hsci)
      · have hsn' : sc ≠ 0#32 := hsn
        rcases hsc with ⟨_, hfin⟩ | ⟨_, _, hs0, _⟩
        · exact hAfterRec (cs, ()) m1' hfin
        · exact (hsn' hs0).elim
  · intro _ hAfterImp
    refine wp_v2Rd32_off h5 fun imp himp =>
      wp_v2Ne32 (fun himpn => ?_) (fun himp0 => by
          have himp0' : imp = 0#32 := himp0
          rw [ite_eq_right (Classical.not_not.mpr himp0')] at himp; exact hAfterImp () m1 himp)
    have himpn' : imp ≠ 0#32 := himpn; rw [ite_eq_left himpn'] at himp
    refine wp_v2Rd64_off himp fun rl hrl => wp_v2Call1 hsub hrl fun z m2 hz =>
      wp_v2Eq32 (fun hz2 => by
          have hz2' : z = 2#32 := hz2; rw [ite_eq_left hz2'] at hz; exact hz) fun hz2 => ?_
    have hz2' : z ≠ 2#32 := hz2; rw [ite_eq_right hz2'] at hz
    exact wp_v2Eq32 (fun hz0 => by
        have hz0' : z = 0#32 := hz0; rw [ite_eq_left hz0'] at hz; exact hz)
      (fun hzn => by
        have hzn' : z ≠ 0#32 := hzn; rw [ite_eq_right hzn'] at hz; exact hAfterImp () m2 hz)

end

#assert_std3 v2IndDestroyRollbackLoop
#assert_std3 v2IndDecOptField
#assert_std3 v2IndDestroyAfterRb
#assert_std3 v2IndDestroySpec
#assert_std3 lk_v2_ind_destroy_wp
#assert_std3 v2IndAddConstSpec
#assert_std3 lk_v2_ind_add_const_wp
#assert_std3 v2IndCheckTypeFinish
#assert_std3 v2IndCheckTypeTail
#assert_std3 v2IndCheckTypeLoop
#assert_std3 v2IndCheckTypeSpec
#assert_std3 lk_v2_ind_check_type_wp
#assert_std3 v2IndLoadFlag
#assert_std3 v2IndIsRecInnerLoop
#assert_std3 v2IndIsRecOuterLoop
#assert_std3 v2IndIsKArityLoop
#assert_std3 v2IndFreshElimLoop
#assert_std3 v2IndFlagsPickElim
#assert_std3 v2IndFlagsAfterK
#assert_std3 v2IndFlagsAfterProj
#assert_std3 v2IndFlagsElimTail
#assert_std3 v2IndCheckFlagsAndElimSpec
#assert_std3 lk_v2_ind_check_flags_and_elim_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundChecks
