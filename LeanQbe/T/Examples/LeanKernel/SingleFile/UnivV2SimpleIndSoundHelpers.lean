/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Helper, TC-Wrapper, & Positivity WPs
(`SingleFile/UnivV2SimpleIndSoundHelpers`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled `Func.wp`
proofs for the remaining `10` helper functions of `lkSfV2IndHelperSrc_fns` (`12..21` of `32`):
- `lk_v2_ind_has_occ`, `lk_v2_ind_tc_{whnf,infer,check,ensure_sort,is_def_eq}`,
- `lk_v2_ind_mk_local_for`, `lk_v2_ind_is_valid_app`,
- `lk_v2_ind_check_positivity`, `lk_v2_ind_is_rec_arg`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundHelpers

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Core.Spec Core.ProofsTwoZone Env.Spec Env.QuotProofs
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.Wp SingleFile.FullWpCanon
open SingleFile.UnivV2SimpleIndSoundBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSoundHelpers leaked arch imports: {arch.toList}"

public section

@[expose] def v2IndHasOccLoop (Γc : Env) (pool ind_name stk : BitVec 64)
    (Q : BitVec 32 → Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, sp, m => sp = 0#64 ∧ Q 0#32 m
  | k + 1, sp, m =>
      if (0#64 : BitVec 64).ult sp = true then
        v2Rd64 (stk + (sp - 1#64) * 8#64) (fun cur =>
          if cur = 0#64 then v2IndHasOccLoop Γc pool ind_name stk Q k (sp - 1#64)
          else v2Call1 Γc "lk_is_scalar" [i64] i32 (cur, ()) (fun sc m1 =>
            if sc ≠ 0#32 then v2IndHasOccLoop Γc pool ind_name stk Q k (sp - 1#64) m1
            else v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m2 =>
              if tag = 4#32 then
                v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 0#32, ()) (fun cn m3 =>
                  v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, cn, ind_name, ())
                    (fun eq m4 =>
                      if eq ≠ 0#32 then Q 1#32 m4
                      else v2IndHasOccLoop Γc pool ind_name stk Q k (sp - 1#64) m4) m3) m2
              else if tag = 5#32 then
                if (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true then Q 2#32 m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 0#32, ()) (fun f m3 =>
                  v2Wr64 (stk + (sp - 1#64) * 8#64) f (fun m4 =>
                    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun a m5 =>
                      v2Wr64 (stk + ((sp - 1#64) + 1#64) * 8#64) a
                        (v2IndHasOccLoop Γc pool ind_name stk Q k ((sp - 1#64) + 2#64)) m5)
                      m4) m3) m2
              else if tag = 6#32 ∨ tag = 7#32 then
                if (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true then Q 2#32 m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun d m3 =>
                  v2Wr64 (stk + (sp - 1#64) * 8#64) d (fun m4 =>
                    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun b m5 =>
                      v2Wr64 (stk + ((sp - 1#64) + 1#64) * 8#64) b
                        (v2IndHasOccLoop Γc pool ind_name stk Q k ((sp - 1#64) + 2#64)) m5)
                      m4) m3) m2
              else if tag = 8#32 then
                if (512#64 : BitVec 64).ult ((sp - 1#64) + 3#64) = true then Q 2#32 m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun t m3 =>
                  v2Wr64 (stk + (sp - 1#64) * 8#64) t (fun m4 =>
                    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun v m5 =>
                      v2Wr64 (stk + ((sp - 1#64) + 1#64) * 8#64) v (fun m6 =>
                        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 3#32, ()) (fun b m7 =>
                          v2Wr64 (stk + ((sp - 1#64) + 2#64) * 8#64) b
                            (v2IndHasOccLoop Γc pool ind_name stk Q k ((sp - 1#64) + 3#64)) m7)
                          m6) m5) m4) m3) m2
              else if tag = 10#32 then
                if (512#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true then Q 2#32 m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun ch m3 =>
                  v2Wr64 (stk + (sp - 1#64) * 8#64) ch
                    (v2IndHasOccLoop Γc pool ind_name stk Q k ((sp - 1#64) + 1#64)) m3) m2
              else if tag = 11#32 then
                if (512#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true then Q 2#32 m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun ch m3 =>
                  v2Wr64 (stk + (sp - 1#64) * 8#64) ch
                    (v2IndHasOccLoop Γc pool ind_name stk Q k ((sp - 1#64) + 1#64)) m3) m2
              else v2IndHasOccLoop Γc pool ind_name stk Q k (sp - 1#64) m2) m1)) m
      else Q 0#32 m

/-- CPS spec for `lk_v2_ind_has_occ(rt, pool, ind_name, e)`. -/
@[expose] def v2IndHasOccSpec (Γc : Env) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, ind_name, e, ()) m Q _ =>
    if e = 0#64 then Q (0#32, ()) m
    else v2Call1 Γc "lk_is_scalar" [i64] i32 (e, ()) (fun sc m1 =>
      if sc ≠ 0#32 then Q (0#32, ()) m1
      else v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64 (rt, 4096#64, ()) (fun raw m2 =>
        if raw = 0#64 then Q (2#32, ()) m2
        else v2Wr64 raw e (fun m3 =>
          ∃ k, v2IndHasOccLoop Γc pool ind_name raw
            (fun res m4 =>
              v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, raw, ()) (Q (res, ())) m4)
            k 1#64 m3) m2) m1) m

/-- Function `12/32`: `lk_v2_ind_has_occ` WP. -/
theorem lk_v2_ind_has_occ_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndHasOccSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_has_occ.body xs m Q X := by
  dsimp [lk_v2_ind_has_occ]; rintro ⟨rt, pool, ind_name, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_has_occ_body; dsimp only [v2IndHasOccSpec] at h
  by_cases he0 : e = 0#64
  · subst he0; rw [ite_eq_left rfl] at h; sym => fsteps
  · rw [ite_eq_right he0] at h
    sym => fsteps; ftactic =>
      refine wp_v2Call1 hsub h fun sc m1 hsc => ?_
      by_cases hsn : sc ≠ 0#32
      · rw [ite_eq_left hsn] at hsc; sym => fsteps
      · rw [ite_eq_right hsn] at hsc
        have hs0 : sc = 0#32 := Classical.not_not.mp hsn; subst hs0
        sym => fsteps; ftactic =>
          refine wp_v2Call1 hsub hsc fun raw m2 hraw => ?_
          by_cases hr0 : raw = 0#64
          · subst hr0; rw [ite_eq_left rfl] at hraw; sym => fsteps
          · rw [ite_eq_right hr0] at hraw
            have hraw0 : raw + 0#64 * 8#64 = raw := by bv_omega
            rw [← hraw0] at hraw
            sym => fsteps; ftactic =>
              refine wp_v2Wr64 hraw fun m3 ⟨k0, hk0⟩ => ?_
              rw [hraw0] at hk0
              refine wp_join_group (ts := [i64, i32])
                (fun r m4 => v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, raw, ())
                  (Q (r.2.1, ())) m4) ?_ ?_
              · rintro _ ⟨_, res, ⟨⟩⟩ m4 hfr
                sym => fsteps; ftactic =>
                  exact wp_v2Call0 hsub hfr fun m5 hq => by sym => fsteps
              · intro Jend hEnd
                refine wp_loop_group (ts := [i64])
                  (fun k xs ml => v2IndHasOccLoop Γc pool ind_name raw
                    (fun res m4 => v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, raw, ())
                      (Q (res, ())) m4) k xs.1 ml) ?_ ?_
                · intro J k ⟨sp, ⟨⟩⟩ ml ih hL
                  cases k with
                  | zero =>
                    rcases hL with ⟨rfl, hfr⟩
                    sym => fsteps; ftactic => exact hfr
                  | succ k' =>
                    dsimp only [v2IndHasOccLoop] at hL
                    by_cases hgt : (0#64 : BitVec 64).ult sp = true
                    · rw [ite_eq_left hgt] at hL
                      sym => fsteps; ftactic =>
                        refine wp_v2Rd64 hL fun cur hcur => ?_
                        by_cases hc0 : cur = 0#64
                        · subst hc0; rw [ite_eq_left rfl] at hcur
                          sym => fsteps; ftactic =>
                            exact ih k' (sp - 1#64, ()) ml (Nat.lt_succ_self _) hcur
                        · rw [ite_eq_right hc0] at hcur
                          sym => fsteps; ftactic =>
                            refine wp_v2Call1 hsub hcur fun csc m4 hcsc => ?_
                            by_cases hcsn : csc ≠ 0#32
                            · rw [ite_eq_left hcsn] at hcsc
                              sym => fsteps; ftactic =>
                                exact ih k' (sp - 1#64, ()) m4 (Nat.lt_succ_self _) hcsc
                            · rw [ite_eq_right hcsn] at hcsc
                              have hcs0 : csc = 0#32 := Classical.not_not.mp hcsn; subst hcs0
                              sym => fsteps; ftactic =>
                                refine wp_v2Call1 hsub hcsc fun tag m5 htag => ?_
                                by_cases ht4 : tag = 4#32
                                · subst ht4; rw [ite_eq_left rfl] at htag
                                  sym => fsteps; ftactic =>
                                    refine wp_v2Call1 hsub htag fun cn m6 hcn => ?_
                                    sym => fsteps; ftactic =>
                                      refine wp_v2Call1 hsub hcn fun eq m7 heq => ?_
                                      by_cases eqn : eq ≠ 0#32
                                      · rw [ite_eq_left eqn] at heq
                                        sym => fsteps; ftactic => exact heq
                                      · rw [ite_eq_right eqn] at heq
                                        have eq0 : eq = 0#32 := Classical.not_not.mp eqn
                                        subst eq0
                                        sym => fsteps; ftactic =>
                                          exact ih k' (sp - 1#64, ()) m7
                                            (Nat.lt_succ_self _) heq
                                · rw [ite_eq_right ht4] at htag
                                  by_cases ht5 : tag = 5#32
                                  · subst ht5; rw [ite_eq_left rfl] at htag
                                    by_cases hc5 :
                                        (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
                                    · rw [ite_eq_left hc5] at htag
                                      sym => fsteps; ftactic => exact htag
                                    · have hc5f := Bool.eq_false_iff.mpr hc5
                                      rw [ite_eq_right hc5] at htag
                                      sym => fsteps; ftactic =>
                                        refine wp_v2Call1 hsub htag fun f m6 hf => ?_
                                        sym => fsteps; ftactic =>
                                          refine wp_v2Wr64 hf fun m7 ha => ?_
                                          sym => fsteps; ftactic =>
                                            refine wp_v2Call1 hsub ha fun a m8 ha2 => ?_
                                            sym => fsteps; ftactic =>
                                              refine wp_v2Wr64 ha2 fun m9 hN => ?_
                                              sym => fsteps; ftactic =>
                                                exact ih k' ((sp - 1#64) + 2#64, ()) m9
                                                  (Nat.lt_succ_self _) hN
                                  · rw [ite_eq_right ht5] at htag
                                    by_cases ht67 : tag = 6#32 ∨ tag = 7#32
                                    · rw [ite_eq_left ht67] at htag
                                      rcases ht67 with rfl | rfl
                                      all_goals (
                                        by_cases hc6 :
                                            (512#64 : BitVec 64).ult
                                              ((sp - 1#64) + 2#64) = true
                                        · rw [ite_eq_left hc6] at htag
                                          sym => fsteps; ftactic => exact htag
                                        · have hc6f := Bool.eq_false_iff.mpr hc6
                                          rw [ite_eq_right hc6] at htag
                                          sym => fsteps; ftactic =>
                                            refine wp_v2Call1 hsub htag fun d m6 hd => ?_
                                            sym => fsteps; ftactic =>
                                              refine wp_v2Wr64 hd fun m7 hb => ?_
                                              sym => fsteps; ftactic =>
                                                refine wp_v2Call1 hsub hb fun b m8 hb2 => ?_
                                                sym => fsteps; ftactic =>
                                                  refine wp_v2Wr64 hb2 fun m9 hN => ?_
                                                  sym => fsteps; ftactic =>
                                                    exact ih k' ((sp - 1#64) + 2#64, ()) m9
                                                      (Nat.lt_succ_self _) hN)
                                    · have ht6 : tag ≠ 6#32 := fun hx => ht67 (Or.inl hx)
                                      have ht7 : tag ≠ 7#32 := fun hx => ht67 (Or.inr hx)
                                      rw [ite_eq_right ht67] at htag
                                      by_cases ht8 : tag = 8#32
                                      · subst ht8; rw [ite_eq_left rfl] at htag
                                        by_cases hc8 :
                                            (512#64 : BitVec 64).ult
                                              ((sp - 1#64) + 3#64) = true
                                        · rw [ite_eq_left hc8] at htag
                                          sym => fsteps; ftactic => exact htag
                                        · have hc8f := Bool.eq_false_iff.mpr hc8
                                          rw [ite_eq_right hc8] at htag
                                          sym => fsteps; ftactic =>
                                            refine wp_v2Call1 hsub htag fun t m6 ht => ?_
                                            sym => fsteps; ftactic =>
                                              refine wp_v2Wr64 ht fun m7 hv => ?_
                                              sym => fsteps; ftactic =>
                                                refine wp_v2Call1 hsub hv fun v m8 hv2 => ?_
                                                sym => fsteps; ftactic =>
                                                  refine wp_v2Wr64 hv2 fun m9 hb => ?_
                                                  sym => fsteps; ftactic =>
                                                    refine wp_v2Call1 hsub hb
                                                      fun b m10 hb2 => ?_
                                                    sym => fsteps; ftactic =>
                                                      refine wp_v2Wr64 hb2 fun m11 hN => ?_
                                                      sym => fsteps; ftactic =>
                                                        exact ih k' ((sp - 1#64) + 3#64, ())
                                                          m11 (Nat.lt_succ_self _) hN
                                      · rw [ite_eq_right ht8] at htag
                                        by_cases ht10 : tag = 10#32
                                        · subst ht10; rw [ite_eq_left rfl] at htag
                                          by_cases hc10 :
                                              (512#64 : BitVec 64).ult
                                                ((sp - 1#64) + 1#64) = true
                                          · rw [ite_eq_left hc10] at htag
                                            sym => fsteps; ftactic => exact htag
                                          · have hc10f := Bool.eq_false_iff.mpr hc10
                                            rw [ite_eq_right hc10] at htag
                                            sym => fsteps; ftactic =>
                                              refine wp_v2Call1 hsub htag fun ch m6 hch => ?_
                                              sym => fsteps; ftactic =>
                                                refine wp_v2Wr64 hch fun m7 hN => ?_
                                                sym => fsteps; ftactic =>
                                                  exact ih k' ((sp - 1#64) + 1#64, ()) m7
                                                    (Nat.lt_succ_self _) hN
                                        · rw [ite_eq_right ht10] at htag
                                          by_cases ht11 : tag = 11#32
                                          · subst ht11; rw [ite_eq_left rfl] at htag
                                            by_cases hc11 :
                                                (512#64 : BitVec 64).ult
                                                  ((sp - 1#64) + 1#64) = true
                                            · rw [ite_eq_left hc11] at htag
                                              sym => fsteps; ftactic => exact htag
                                            · have hc11f := Bool.eq_false_iff.mpr hc11
                                              rw [ite_eq_right hc11] at htag
                                              sym => fsteps; ftactic =>
                                                refine wp_v2Call1 hsub htag fun ch m6 hch => ?_
                                                sym => fsteps; ftactic =>
                                                  refine wp_v2Wr64 hch fun m7 hN => ?_
                                                  sym => fsteps; ftactic =>
                                                    exact ih k' ((sp - 1#64) + 1#64, ()) m7
                                                      (Nat.lt_succ_self _) hN
                                          · rw [ite_eq_right ht11] at htag
                                            sym => fsteps; ftactic =>
                                              exact ih k' (sp - 1#64, ()) m5
                                                (Nat.lt_succ_self _) htag
                    · rw [ite_eq_right hgt] at hL
                      have hgtf : (0#64 : BitVec 64).ult sp = false := Bool.eq_false_iff.mpr hgt
                      sym => fsteps; ftactic => exact hL
                · intro J hJ; exact hJ k0 (1#64, ()) m3 hk0

/-! ## 6. Group 2 TC Wrappers & Positivity/ValidApp WPs (`13..21` of `32`) -/

/-- Shared CPS post-handler for `lk_v2_ind_tc_{whnf,infer,check,ensure_sort}` error/ok dispatch. -/
@[expose] def v2IndTcExprTail (Γc : Env) (st r : BitVec 64) (te errFallback : BitVec 32)
    (Q : Post [i64]) (m : Mem 64) : Prop :=
  if r = 0#64 ∨ te ≠ 0#32 then
    let afterDec : Mem 64 → Prop := fun m1 =>
      if te ≠ 0#32 then
        v2Call1 Γc "lk_sf_v2_tc_err_to_ad_err" [i32] i32 (te, ())
          (fun ae m2 => v2Wr32 (st + 164#64) ae (Q (0#64, ())) m2) m1
      else v2Wr32 (st + 164#64) errFallback (Q (0#64, ())) m1
    if r = 0#64 then afterDec m
    else v2Rd64 st (fun rt => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, r, ()) (fun _ => afterDec)) m
  else Q (r, ()) m

/-- Shared CPS wrapper spec for `lk_v2_ind_tc_{whnf,infer,check,ensure_sort}`. -/
@[expose] def v2IndTcExprWrapSpec (Γc : Env) {as : List Ty} (tcFn : Sym)
    (mkArgs : BitVec 64 → Tup Val as) (errFallback : BitVec 32)
    (st : BitVec 64) (Q : Post [i64]) (m : Mem 64) : Prop :=
  v2Wr32 (st + 164#64) 0#32 (fun m0 =>
    v2Rd64 (st + 16#64) (fun env =>
      v2Call1 Γc "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] i64
        (st + 4912#64, env, st + 168#64, 1#32, ()) (fun tc m1 =>
          if tc = 0#64 then v2Wr32 (st + 164#64) 15#32 (Q (0#64, ())) m1
          else v2Call1 Γc tcFn as i64 (mkArgs tc) (fun r m2 =>
            v2Rd32 (tc + 72#64) (fun te =>
              v2Call0 Γc "lk_sf_v2_free_tc" [i64] (tc, ())
                (v2IndTcExprTail Γc st r te errFallback Q)) m2) m1)) m0) m

/-- CPS spec for `lk_v2_ind_tc_whnf(st, e)`. -/
@[expose] def v2IndTcWhnfSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    v2IndTcExprWrapSpec Γc (as := [i64, i64]) "lk_tc_whnf" (fun tc => (tc, e, ())) 13#32 st Q m

/-- CPS spec for `lk_v2_ind_tc_infer(st, e)`. -/
@[expose] def v2IndTcInferSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    v2IndTcExprWrapSpec Γc (as := [i64, i64]) "lk_tc_infer" (fun tc => (tc, e, ())) 13#32 st Q m

/-- CPS spec for `lk_v2_ind_tc_check(st, e, lparams)`. -/
@[expose] def v2IndTcCheckSpec (Γc : Env) : Spec [i64, i64, i64] [i64] :=
  fun (st, e, lp, ()) m Q _ =>
    v2IndTcExprWrapSpec Γc (as := [i64, i64, i64]) "lk_tc_check" (fun tc => (tc, e, lp, ()))
      13#32 st Q m

/-- CPS spec for `lk_v2_ind_tc_ensure_sort(st, e)`. -/
@[expose] def v2IndTcEnsureSortSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    v2IndTcExprWrapSpec Γc (as := [i64, i64, i64]) "lk_tc_ensure_sort" (fun tc => (tc, e, e, ()))
      7#32 st Q m

/-- CPS spec for `lk_v2_ind_tc_is_def_eq(st, t, s)`. -/
@[expose] def v2IndTcIsDefEqSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (st, t, s, ()) m Q _ =>
    v2Wr32 (st + 164#64) 0#32 (fun m0 =>
      v2Rd64 (st + 16#64) (fun env =>
        v2Call1 Γc "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] i64
          (st + 4912#64, env, st + 168#64, 1#32, ()) (fun tc m1 =>
            if tc = 0#64 then v2Wr32 (st + 164#64) 15#32 (Q (0#32, ())) m1
            else v2Call1 Γc "lk_tc_is_def_eq" [i64, i64, i64] i32 (tc, t, s, ()) (fun r m2 =>
              v2Rd32 (tc + 72#64) (fun te =>
                v2Call0 Γc "lk_sf_v2_free_tc" [i64] (tc, ()) (fun m3 =>
                  if r = 2#32 ∨ te ≠ 0#32 then
                    if te ≠ 0#32 then
                      v2Call1 Γc "lk_sf_v2_tc_err_to_ad_err" [i32] i32 (te, ())
                        (fun ae m4 => v2Wr32 (st + 164#64) ae (Q (0#32, ())) m4) m3
                    else v2Wr32 (st + 164#64) 13#32 (Q (0#32, ())) m3
                  else Q (if r = 1#32 then 1#32 else 0#32, ()) m3)) m2) m1)) m0) m

/-- Shared zero-grind WP prover for the identical post-call error/ok tail of
`lk_v2_ind_tc_{whnf,infer,check,ensure_sort}` (`0` `sym`, `0` `grind`!). -/
private theorem wp_v2IndTcExprTail {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {st r : BitVec 64} {te errFallback : BitVec 32} {m3 : Mem 64} {Q : Post [i64]} {X : XPost}
    (htail : v2IndTcExprTail Γc st r te errFallback Q m3) :
    wp Γ Q X
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          .group (sig := [[i32]]) (fun _ => Blocks.cons (fun p2 =>
            v2Add (.var st) (.imm 164#64) fun p3 => .store (.var p2.1) (.var p3.1)
              (.ret (.imm 0#64, ()))) Blocks.nil)
          fun Js2 => v2Cmp .ne (.var te) (.imm 0#32)
            (.call (as := [i32]) (bs := [i32]) "lk_sf_v2_tc_err_to_ad_err" (.var te, ())
              fun p3 => .jump Js2.1 (.var p3.1, ()))
            (.jump Js2.1 (.imm errFallback, ()))) Blocks.nil)
        fun Js1 => v2Cmp .ne (.var r) (.imm 0#64)
          (.load i64 (.var st) fun rt =>
            .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var r, ()) fun _ =>
              .jump Js1.1 ())
          (.jump Js1.1 ())) Blocks.nil)
      fun Js0 => v2Cmp .eq (.var r) (.imm 0#64) (.jump Js0.1 ())
        (v2Cmp .ne (.var te) (.imm 0#32) (.jump Js0.1 ()) (.ret (.var r, ())))) m3 := by
  dsimp only [v2IndTcExprTail] at htail
  refine wp_join_group (ts := []) (fun _ m' => m' = m3 ∧ (r = 0#64 ∨ te ≠ 0#32)) ?_ ?_
  · rintro _ ⟨⟩ _ ⟨rfl, hyes⟩
    rw [ite_eq_left hyes] at htail
    refine wp_join_group (ts := []) (fun _ m1 =>
      if te ≠ 0#32 then
        v2Call1 Γc "lk_sf_v2_tc_err_to_ad_err" [i32] i32 (te, ())
          (fun ae m2 => v2Wr32 (st + 164#64) ae (Q (0#64, ())) m2) m1
      else v2Wr32 (st + 164#64) errFallback (Q (0#64, ())) m1) ?_ ?_
    · rintro _ ⟨⟩ m1 h1
      refine wp_join_group (ts := [i32])
        (fun ae m2 => v2Wr32 (st + 164#64) ae.1 (Q (0#64, ())) m2) ?_ ?_
      · rintro _ ⟨ae, ⟨⟩⟩ m2 h2
        exact wp_v2Wr32_off h2 fun _ hq => hq
      · intro _ hJ2
        exact wp_v2Ne32 (fun hte => by
            have hte' : te ≠ 0#32 := hte; rw [ite_eq_left hte'] at h1
            exact wp_v2Call1 hsub h1 fun ae m2 h2 => hJ2 (ae, ()) m2 h2)
          (fun hte0 => by
            have hte0' : te = 0#32 := hte0
            rw [ite_eq_right (Classical.not_not.mpr hte0')] at h1
            exact hJ2 (errFallback, ()) m1 h1)
    · intro _ hJ1
      exact wp_v2Ne64 (fun hrn => by
          have hrn' : r ≠ 0#64 := hrn; rw [ite_eq_right hrn'] at htail
          exact wp_v2Rd64 htail fun rt hrt =>
            wp_v2Call hsub hrt fun _ m1 h1 => hJ1 () m1 h1)
        (fun hr0 => by
          have hr0' : r = 0#64 := hr0; rw [ite_eq_left hr0'] at htail
          exact hJ1 () _ htail)
  · intro _ hJ0
    exact wp_v2Eq64 (fun hr0 => by
        have hr0' : r = 0#64 := hr0; exact hJ0 () m3 ⟨rfl, Or.inl hr0'⟩)
      (fun hrn => wp_v2Ne32 (fun hte => by
          have hte' : te ≠ 0#32 := hte; exact hJ0 () m3 ⟨rfl, Or.inr hte'⟩)
        (fun hte0 => by
          have hrn' : r ≠ 0#64 := hrn; have hte0' : te = 0#32 := hte0
          rw [ite_eq_right (by rintro (h | h); exact hrn' h; exact h hte0')] at htail
          exact htail))

/-- Function `13/32`: `lk_v2_ind_tc_whnf` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_tc_whnf_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndTcWhnfSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_tc_whnf.body xs m Q X := by
  dsimp [lk_v2_ind_tc_whnf]; rintro ⟨st, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_tc_whnf_body; dsimp only [v2IndTcWhnfSpec, v2IndTcExprWrapSpec] at h
  exact wp_v2Wr32_off h fun m0 h0 => wp_v2Add <| wp_v2Rd64_off h0 fun env h1 =>
    wp_v2Add <| wp_v2Call1 hsub h1 fun tc m1 h2 =>
      wp_v2Eq64 (fun htc => by
          have htc' : tc = 0#64 := htc; rw [ite_eq_left htc'] at h2
          exact wp_v2Wr32_off h2 fun _ hq => hq)
        (fun htc => by
          have htc' : tc ≠ 0#64 := htc; rw [ite_eq_right htc'] at h2
          exact wp_v2Call1 hsub h2 fun r m2 h3 => wp_v2Rd32_off h3 fun te h4 =>
            wp_v2Call0 hsub h4 fun m3 htail => wp_v2IndTcExprTail hsub htail)

/-- Function `14/32`: `lk_v2_ind_tc_infer` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_tc_infer_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndTcInferSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_tc_infer.body xs m Q X := by
  dsimp [lk_v2_ind_tc_infer]; rintro ⟨st, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_tc_infer_body; dsimp only [v2IndTcInferSpec, v2IndTcExprWrapSpec] at h
  exact wp_v2Wr32_off h fun m0 h0 => wp_v2Add <| wp_v2Rd64_off h0 fun env h1 =>
    wp_v2Add <| wp_v2Call1 hsub h1 fun tc m1 h2 =>
      wp_v2Eq64 (fun htc => by
          have htc' : tc = 0#64 := htc; rw [ite_eq_left htc'] at h2
          exact wp_v2Wr32_off h2 fun _ hq => hq)
        (fun htc => by
          have htc' : tc ≠ 0#64 := htc; rw [ite_eq_right htc'] at h2
          exact wp_v2Call1 hsub h2 fun r m2 h3 => wp_v2Rd32_off h3 fun te h4 =>
            wp_v2Call0 hsub h4 fun m3 htail => wp_v2IndTcExprTail hsub htail)

/-- Function `15/32`: `lk_v2_ind_tc_check` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_tc_check_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndTcCheckSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_tc_check.body xs m Q X := by
  dsimp [lk_v2_ind_tc_check]; rintro ⟨st, e, lp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_tc_check_body; dsimp only [v2IndTcCheckSpec, v2IndTcExprWrapSpec] at h
  exact wp_v2Wr32_off h fun m0 h0 => wp_v2Add <| wp_v2Rd64_off h0 fun env h1 =>
    wp_v2Add <| wp_v2Call1 hsub h1 fun tc m1 h2 =>
      wp_v2Eq64 (fun htc => by
          have htc' : tc = 0#64 := htc; rw [ite_eq_left htc'] at h2
          exact wp_v2Wr32_off h2 fun _ hq => hq)
        (fun htc => by
          have htc' : tc ≠ 0#64 := htc; rw [ite_eq_right htc'] at h2
          exact wp_v2Call1 hsub h2 fun r m2 h3 => wp_v2Rd32_off h3 fun te h4 =>
            wp_v2Call0 hsub h4 fun m3 htail => wp_v2IndTcExprTail hsub htail)

/-- Function `16/32`: `lk_v2_ind_tc_ensure_sort` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_tc_ensure_sort_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndTcEnsureSortSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_tc_ensure_sort.body xs m Q X := by
  dsimp [lk_v2_ind_tc_ensure_sort]; rintro ⟨st, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_tc_ensure_sort_body
  dsimp only [v2IndTcEnsureSortSpec, v2IndTcExprWrapSpec] at h
  exact wp_v2Wr32_off h fun m0 h0 => wp_v2Add <| wp_v2Rd64_off h0 fun env h1 =>
    wp_v2Add <| wp_v2Call1 hsub h1 fun tc m1 h2 =>
      wp_v2Eq64 (fun htc => by
          have htc' : tc = 0#64 := htc; rw [ite_eq_left htc'] at h2
          exact wp_v2Wr32_off h2 fun _ hq => hq)
        (fun htc => by
          have htc' : tc ≠ 0#64 := htc; rw [ite_eq_right htc'] at h2
          exact wp_v2Call1 hsub h2 fun r m2 h3 => wp_v2Rd32_off h3 fun te h4 =>
            wp_v2Call0 hsub h4 fun m3 htail => wp_v2IndTcExprTail hsub htail)

/-- Function `17/32`: `lk_v2_ind_tc_is_def_eq` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_tc_is_def_eq_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndTcIsDefEqSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_tc_is_def_eq.body xs m Q X := by
  dsimp [lk_v2_ind_tc_is_def_eq]; rintro ⟨st, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_tc_is_def_eq_body; dsimp only [v2IndTcIsDefEqSpec] at h
  exact wp_v2Wr32_off h fun m0 h0 => wp_v2Add <| wp_v2Rd64_off h0 fun env h1 =>
    wp_v2Add <| wp_v2Call1 hsub h1 fun tc m1 h2 =>
      wp_v2Eq64 (fun htc => by
          have htc' : tc = 0#64 := htc; rw [ite_eq_left htc'] at h2
          exact wp_v2Wr32_off h2 fun _ hq => hq)
        (fun htc => by
          have htc' : tc ≠ 0#64 := htc; rw [ite_eq_right htc'] at h2
          exact wp_v2Call1 hsub h2 fun r m2 h3 => wp_v2Rd32_off h3 fun te h4 =>
            wp_v2Call0 hsub h4 fun m3 htail =>
              wp_join_group (ts := []) (fun _ m' => m' = m3 ∧ (r = 2#32 ∨ te ≠ 0#32))
                (by
                  rintro _ ⟨⟩ _ ⟨rfl, hyes⟩
                  rw [ite_eq_left hyes] at htail
                  exact wp_join_group (ts := [i32])
                    (fun ae m4 => v2Wr32 (st + 164#64) ae.1 (Q (0#32, ())) m4)
                    (by rintro _ ⟨ae, ⟨⟩⟩ m4 h4'; exact wp_v2Wr32_off h4' fun _ hq => hq)
                    (fun _ hJ => wp_v2Ne32 (fun hte => by
                        have hte' : te ≠ 0#32 := hte; rw [ite_eq_left hte'] at htail
                        exact wp_v2Call1 hsub htail fun ae m4 h4' => hJ (ae, ()) m4 h4')
                      (fun hte0 => by
                        have hte0' : te = 0#32 := hte0
                        rw [ite_eq_right (Classical.not_not.mpr hte0')] at htail
                        exact hJ (13#32, ()) _ htail)))
                (fun _ hJ0 => wp_v2Eq32 (fun hr2 => by
                      have hr2' : r = 2#32 := hr2; exact hJ0 () m3 ⟨rfl, Or.inl hr2'⟩)
                  (fun hrn => wp_v2Ne32 (fun hte => by
                        have hte' : te ≠ 0#32 := hte; exact hJ0 () m3 ⟨rfl, Or.inr hte'⟩)
                    (fun hte0 => by
                        have hrn' : r ≠ 2#32 := hrn; have hte0' : te = 0#32 := hte0
                        rw [ite_eq_right (by rintro (h | h); exact hrn' h; exact h hte0')] at htail
                        exact wp_join_group (ts := [i32])
                          (fun v m' => v.1 = (if r = 1#32 then 1#32 else 0#32) ∧ m' = m3)
                          (by rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact htail)
                          (fun _ hJ => wp_v2Eq32 (fun h1 => by
                                have h1' : r = 1#32 := h1
                                exact hJ (1#32, ()) m3 ⟨by simp [h1'], rfl⟩)
                            (fun hn => by
                                have hn' : r ≠ 1#32 := hn
                                exact hJ (0#32, ()) m3 ⟨by simp [hn'], rfl⟩))))))

/-- CPS spec for `lk_v2_ind_mk_local_for(st, pi_expr)`. -/
@[expose] def v2IndMkLocalForSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (st, pi, ()) m Q _ =>
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (pi, 0#32, ()) (fun unm m1 =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (pi, 1#32, ()) (fun dom m2 =>
        v2Call1 Γc "lk_expr_binder_info" [i64] i32 (pi, ()) (fun bi m3 =>
          v2Rd64 st (fun rt =>
            v2Call1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
              (rt, st + 168#64, st + 192#64, unm, dom, bi, ())
              (fun r m4 => Q (r, ()) m4)) m3) m2) m1) m

/-- Function `18/32`: `lk_v2_ind_mk_local_for` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_mk_local_for_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndMkLocalForSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_mk_local_for.body xs m Q X := by
  dsimp [lk_v2_ind_mk_local_for]; rintro ⟨st, pi, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_mk_local_for_body; dsimp only [v2IndMkLocalForSpec] at h
  exact wp_v2Call1 hsub h fun unm m1 h1 => wp_v2Call1 hsub h1 fun dom m2 h2 =>
    wp_v2Call1 hsub h2 fun bi m3 h3 => wp_v2Rd64 h3 fun rt h4 =>
      wp_v2Add <| wp_v2Add <| wp_v2Call1 hsub h4 fun r m4 hr => hr

/-- App-unwinding loop CPS spec for `lk_v2_ind_is_valid_app`. -/
@[expose] def v2IndValidAppUnwind (Γc : Env) (st : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → Mem 64 → Prop) (onFail : Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, cnt, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cur, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone cur cnt m1
        else v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m2 =>
          tag ≠ 5#32 ∧ onDone cur cnt m2) m1) m
  | k + 1, cur, cnt, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cur, ()) (fun sc m1 =>
        if sc ≠ 0#32 then onDone cur cnt m1
        else v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m2 =>
          if tag ≠ 5#32 then onDone cur cnt m2
          else if ¬ (cnt.ult 32#64 = true) then onFail m2
          else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun arg m3 =>
            v2Wr64 (st + 2096#64 + cnt * 8#64) arg (fun m4 =>
              v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 0#32, ()) (fun fn m5 =>
                v2IndValidAppUnwind Γc st onDone onFail k fn (cnt + 1#64) m5) m4) m3) m2) m1) m

/-- In-place reversal loop CPS spec for `st->tmp_args[0..cnt)`. -/
@[expose] def v2IndValidAppRev (st : BitVec 64) (Q : Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, lo, hi, m => ¬ ((lo + 1#64).ult hi = true) ∧ Q m
  | k + 1, lo, hi, m =>
      if (lo + 1#64).ult hi = true then
        v2Rd64 (st + 2096#64 + lo * 8#64) (fun sw =>
          v2Rd64 (st + 2096#64 + (hi - 1#64) * 8#64) (fun hv =>
            v2Wr64 (st + 2096#64 + lo * 8#64) hv (
              v2Wr64 (st + 2096#64 + (hi - 1#64) * 8#64) sw
                (v2IndValidAppRev st Q k (lo + 1#64) (hi - 1#64))))) m
      else Q m

/-- Param-equality loop CPS spec in `lk_v2_ind_is_valid_app`. -/
@[expose] def v2IndValidAppParams (Γc : Env) (st : BitVec 64)
    (onDone : BitVec 64 → Mem 64 → Prop) (onRet : BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m => v2Rd64 (st + 48#64) (fun np m1 => ¬ (i.ult np = true) ∧ onDone i m1) m
  | k + 1, i, m =>
      v2Rd64 (st + 48#64) (fun np m1 =>
        if i.ult np = true then
          v2Rd64 st (fun rt =>
            v2Rd64 (st + 8#64) (fun pool =>
              v2Rd64 (st + 272#64 + i * 8#64) (fun pi =>
                v2Rd64 (st + 2096#64 + i * 8#64) (fun ai =>
                  v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, pi, ai, ())
                    (fun peq m2 =>
                      if peq = 2#32 then onRet 2#32 m2
                      else if peq = 0#32 then onRet 0#32 m2
                      else v2IndValidAppParams Γc st onDone onRet k (i + 1#64) m2))))) m1
        else onDone i m1) m

/-- Index non-occurrence & copy loop CPS spec in `lk_v2_ind_is_valid_app`. -/
@[expose] def v2IndValidAppIdxs (Γc : Env) (st cnt out_idxs : BitVec 64)
    (Q : Post [i32]) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m => ¬ (i.ult cnt = true) ∧ Q (1#32, ()) m
  | k + 1, i, m =>
      if i.ult cnt = true then
        v2Rd64 st (fun rt =>
          v2Rd64 (st + 8#64) (fun pool =>
            v2Rd64 (st + 64#64) (fun ind_nm =>
              v2Rd64 (st + 2096#64 + i * 8#64) (fun ai =>
                v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool, ind_nm, ai, ())
                  (fun ho m1 =>
                    if ho = 2#32 then Q (2#32, ()) m1
                    else if ho ≠ 0#32 then Q (0#32, ()) m1
                    else if out_idxs = 0#64 then
                      v2IndValidAppIdxs Γc st cnt out_idxs Q k (i + 1#64) m1
                    else
                      v2Rd64 (st + 48#64) (fun np =>
                        v2Rd64 (st + 2096#64 + i * 8#64) (fun ai2 =>
                          v2Wr64 (out_idxs + (i - np) * 8#64) ai2
                            (v2IndValidAppIdxs Γc st cnt out_idxs Q k (i + 1#64)))) m1))))) m
      else Q (1#32, ()) m

/-- CPS spec for `lk_v2_ind_is_valid_app(st, t, out_idxs)`. -/
@[expose] def v2IndIsValidAppSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (st, t, out_idxs, ()) m Q _ =>
    v2Rd64 (st + 48#64) (fun np0 =>
      v2Rd64 (st + 216#64) (fun ni0 m0 =>
        ∃ k1, v2IndValidAppUnwind Γc st
          (fun cur cnt m1 =>
            if cnt ≠ np0 + ni0 then Q (0#32, ()) m1
            else ∃ k2, v2IndValidAppRev st (fun m2 =>
              v2Rd64 st (fun rt =>
                v2Rd64 (st + 8#64) (fun pool =>
                  v2Rd64 (st + 104#64) (fun ic =>
                    v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, cur, ic, ())
                      (fun heq m3 =>
                        if heq = 2#32 then Q (2#32, ()) m3
                        else if heq = 0#32 then Q (0#32, ()) m3
                        else ∃ k3, v2IndValidAppParams Γc st
                          (fun iEnd m4 =>
                            ∃ k4, v2IndValidAppIdxs Γc st cnt out_idxs Q k4 iEnd m4)
                          (fun r m4 => Q (r, ()) m4) k3 0#64 m3)))) m2) k2 0#64 cnt m1)
          (Q (0#32, ())) k1 t 0#64 m0)) m

/-- Function `19/32`: `lk_v2_ind_is_valid_app` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_is_valid_app_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndIsValidAppSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_is_valid_app.body xs m Q X := by
  dsimp [lk_v2_ind_is_valid_app]; rintro ⟨st, t, out_idxs, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_is_valid_app_body; dsimp only [v2IndIsValidAppSpec] at h
  refine wp_v2Rd64_off h fun np0 h0 => wp_v2Rd64_off h0 fun ni0 ⟨k1, hk1⟩ => ?_
  let Pdone : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun cur cnt m1 =>
    if cnt ≠ np0 + ni0 then Q (0#32, ()) m1
    else ∃ k2, v2IndValidAppRev st (fun m2 =>
      v2Rd64 st (fun rt =>
        v2Rd64 (st + 8#64) (fun pool =>
          v2Rd64 (st + 104#64) (fun ic =>
            v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, cur, ic, ())
              (fun heq m3 =>
                if heq = 2#32 then Q (2#32, ()) m3
                else if heq = 0#32 then Q (0#32, ()) m3
                else ∃ k3, v2IndValidAppParams Γc st
                  (fun iEnd m4 => ∃ k4, v2IndValidAppIdxs Γc st cnt out_idxs Q k4 iEnd m4)
                  (fun rc m4 => Q (rc, ()) m4) k3 0#64 m3)))) m2) k2 0#64 cnt m1
  refine wp_v2Add <| wp_loop_group (ts := [i64, i64])
    (fun k xs ml => v2IndValidAppUnwind Γc st Pdone (Q (0#32, ())) k xs.1 xs.2.1 ml)
    ?_ (fun _ hJ => hJ k1 (t, 0#64, ()) m hk1)
  intro _ k ⟨cur, cnt, ⟨⟩⟩ ml ih hU
  have hUStep : v2Call1 Γc "lk_is_scalar" [i64] i32 (cur, ()) (fun sc m1 =>
      if sc ≠ 0#32 then Pdone cur cnt m1
      else v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m2 =>
        (tag ≠ 5#32 ∧ Pdone cur cnt m2) ∨
        (∃ k', k' < k ∧ tag = 5#32 ∧
          (if ¬ (cnt.ult 32#64 = true) then Q (0#32, ()) m2
           else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ()) (fun arg m3 =>
             v2Wr64 (st + 2096#64 + cnt * 8#64) arg (fun m4 =>
               v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 0#32, ()) (fun fn m5 =>
                 v2IndValidAppUnwind Γc st Pdone (Q (0#32, ())) k' fn (cnt + 1#64) m5) m4)
               m3) m2))) m1) ml := by
    cases k with
    | zero =>
      dsimp only [v2IndValidAppUnwind] at hU
      refine v2Call1_mono hU fun sc m1 hsc => ?_
      by_cases hsn : sc ≠ 0#32
      · rw [ite_eq_left hsn] at hsc ⊢; exact hsc
      · rw [ite_eq_right hsn] at hsc ⊢
        exact v2Call1_mono hsc fun tag m2 ht => Or.inl ht
    | succ k' =>
      dsimp only [v2IndValidAppUnwind] at hU
      refine v2Call1_mono hU fun sc m1 hsc => ?_
      by_cases hsn : sc ≠ 0#32
      · rw [ite_eq_left hsn] at hsc ⊢; exact hsc
      · rw [ite_eq_right hsn] at hsc ⊢
        refine v2Call1_mono hsc fun tag m2 htag => ?_
        by_cases htn : tag ≠ 5#32
        · rw [ite_eq_left htn] at htag; exact Or.inl ⟨htn, htag⟩
        · rw [ite_eq_right htn] at htag
          exact Or.inr ⟨k', Nat.lt_succ_self _, Classical.not_not.mp htn, htag⟩
  refine wp_join_group (ts := []) (fun _ m1 => Pdone cur cnt m1) ?_ ?_
  · rintro _ ⟨⟩ m1 h1
    dsimp only [Pdone] at h1
    refine wp_v2Ne64v (fun hne => by
        have hne' : cnt ≠ np0 + ni0 := hne; rw [ite_eq_left hne'] at h1; exact h1)
      fun hEq => ?_
    have hEq' : cnt = np0 + ni0 := hEq
    rw [ite_eq_right (Classical.not_not.mpr hEq')] at h1; rcases h1 with ⟨k2, hk2⟩
    let PpostRev : Mem 64 → Prop := fun m2 =>
      v2Rd64 st (fun rt =>
        v2Rd64 (st + 8#64) (fun pool =>
          v2Rd64 (st + 104#64) (fun ic =>
            v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, cur, ic, ())
              (fun heq m3 =>
                if heq = 2#32 then Q (2#32, ()) m3
                else if heq = 0#32 then Q (0#32, ()) m3
                else ∃ k3, v2IndValidAppParams Γc st
                  (fun iEnd m4 => ∃ k4, v2IndValidAppIdxs Γc st cnt out_idxs Q k4 iEnd m4)
                  (fun rc m4 => Q (rc, ()) m4) k3 0#64 m3)))) m2
    refine wp_loop_group (ts := [i64, i64])
      (fun k xs ml => v2IndValidAppRev st PpostRev k xs.1 xs.2.1 ml)
      ?_ (fun _ hJ => hJ k2 (0#64, cnt, ()) m1 hk2)
    intro _ kr ⟨lo, hi, ⟨⟩⟩ mlr ihr hR
    have hRevStep :
        (∃ k', k' < kr ∧ (lo + 1#64).ult hi = true ∧
          v2Rd64 (st + 2096#64 + lo * 8#64) (fun sw =>
            v2Rd64 (st + 2096#64 + (hi - 1#64) * 8#64) (fun hv =>
              v2Wr64 (st + 2096#64 + lo * 8#64) hv (
                v2Wr64 (st + 2096#64 + (hi - 1#64) * 8#64) sw
                  (v2IndValidAppRev st PpostRev k' (lo + 1#64) (hi - 1#64))))) mlr) ∨
        ((lo + 1#64).ult hi = false ∧ PpostRev mlr) := by
      cases kr with
      | zero => exact Or.inr ⟨Bool.eq_false_iff.mpr hR.1, hR.2⟩
      | succ k' =>
        dsimp only [v2IndValidAppRev] at hR
        by_cases hc : (lo + 1#64).ult hi = true
        · rw [ite_eq_left hc] at hR; exact Or.inl ⟨k', Nat.lt_succ_self _, hc, hR⟩
        · rw [ite_eq_right hc] at hR; exact Or.inr ⟨Bool.eq_false_iff.mpr hc, hR⟩
    refine wp_v2Add <| wp_v2Ult64 (fun hltr => ?_) (fun hgf => ?_)
    · rcases hRevStep with ⟨k', hlt, _, hBody⟩ | ⟨hbad, _⟩
      · exact wp_v2Sub <| wp_v2Rd64_arr hBody fun sw h1' =>
          wp_v2Add <| wp_v2Mul <| wp_v2Add <| wp_v2Rd64_arr h1' fun hv h2' =>
            wp_v2Wr64 h2' fun m2' h3' => wp_v2Wr64_arr h3' fun m3' hN =>
              wp_v2Add <| ihr k' (lo + 1#64, hi - 1#64, ()) m3' hlt hN
      · have hltr' : (lo + 1#64).ult hi = true := hltr; rw [hltr'] at hbad; cases hbad
    · rcases hRevStep with ⟨_, _, hbad, _⟩ | ⟨_, hpost⟩
      · have hgf' : (lo + 1#64).ult hi = false := hgf; rw [hbad] at hgf'; cases hgf'
      · dsimp only [PpostRev] at hpost
        refine wp_v2Rd64 hpost fun rt hrt => wp_v2Rd64_off hrt fun pool hp =>
          wp_v2Rd64_off hp fun ic hic => wp_v2Call1 hsub hic fun heq m3 hheq =>
            wp_v2Eq32 (fun h2 => by
                have h2' : heq = 2#32 := h2; rw [ite_eq_left h2'] at hheq; exact hheq)
              fun h2 => ?_
        have h2' : heq ≠ 2#32 := h2; rw [ite_eq_right h2'] at hheq
        refine wp_v2Eq32 (fun h0 => by
            have h0' : heq = 0#32 := h0; rw [ite_eq_left h0'] at hheq; exact hheq)
          fun h0 => ?_
        have h0' : heq ≠ 0#32 := h0; rw [ite_eq_right h0'] at hheq; rcases hheq with ⟨k3, hk3⟩
        let PafterP : BitVec 64 → Mem 64 → Prop := fun iEnd m4 =>
          ∃ k4, v2IndValidAppIdxs Γc st cnt out_idxs Q k4 iEnd m4
        refine wp_loop_group (ts := [i64])
          (fun k xs ml3 => v2IndValidAppParams Γc st PafterP (fun rc m4 => Q (rc, ()) m4) k
            xs.1 ml3) ?_ (fun _ hJp => hJp k3 (0#64, ()) m3 hk3)
        intro _ kp ⟨i, ⟨⟩⟩ mlp ihp hP
        have hPStep : v2Rd64 (st + 48#64) (fun np m1' =>
            (∃ kp', kp' < kp ∧ i.ult np = true ∧
              v2Rd64 st (fun rt1 =>
                v2Rd64 (st + 8#64) (fun pool1 =>
                  v2Rd64 (st + 272#64 + i * 8#64) (fun pi =>
                    v2Rd64 (st + 2096#64 + i * 8#64) (fun ai =>
                      v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32
                        (rt1, pool1, pi, ai, ()) (fun peq m2' =>
                          if peq = 2#32 then Q (2#32, ()) m2'
                          else if peq = 0#32 then Q (0#32, ()) m2'
                          else v2IndValidAppParams Γc st PafterP (fun rc m4 => Q (rc, ()) m4)
                            kp' (i + 1#64) m2'))))) m1') ∨
            (i.ult np = false ∧ PafterP i m1')) mlp := by
          cases kp with
          | zero =>
            dsimp only [v2IndValidAppParams] at hP
            exact v2Rd64_mono hP fun np _ ⟨hge, h4⟩ => Or.inr ⟨Bool.eq_false_iff.mpr hge, h4⟩
          | succ kp' =>
            dsimp only [v2IndValidAppParams] at hP
            refine v2Rd64_mono hP fun np m1' hnp => ?_
            by_cases hc : i.ult np = true
            · rw [ite_eq_left hc] at hnp; exact Or.inl ⟨kp', Nat.lt_succ_self _, hc, hnp⟩
            · rw [ite_eq_right hc] at hnp; exact Or.inr ⟨Bool.eq_false_iff.mpr hc, hnp⟩
        refine wp_v2Rd64_off hPStep fun np hnp => wp_v2Ult64 (fun hltp => ?_) (fun hgepf => ?_)
        · rcases hnp with ⟨kp', hltp', _, hPB⟩ | ⟨hbad, _⟩
          · refine wp_v2Rd64 hPB fun rt1 h1' => wp_v2Rd64_off h1' fun pool1 h2' =>
              wp_v2Rd64_arr h2' fun pi h3' => wp_v2Rd64_arr h3' fun ai h4' =>
                wp_v2Call1 hsub h4' fun peq m4 hpeq =>
                  wp_v2Eq32 (fun hp2 => by
                      have hp2' : peq = 2#32 := hp2; rw [ite_eq_left hp2'] at hpeq; exact hpeq)
                    fun hp2 => ?_
            have hp2' : peq ≠ 2#32 := hp2; rw [ite_eq_right hp2'] at hpeq
            refine wp_v2Eq32 (fun hp0 => by
                have hp0' : peq = 0#32 := hp0; rw [ite_eq_left hp0'] at hpeq; exact hpeq)
              fun hp0 => ?_
            have hp0' : peq ≠ 0#32 := hp0; rw [ite_eq_right hp0'] at hpeq
            exact wp_v2Add <| ihp kp' (i + 1#64, ()) m4 hltp' hpeq
          · have hltp' : i.ult np = true := hltp; rw [hltp'] at hbad; cases hbad
        · rcases hnp with ⟨_, _, hbad, _⟩ | ⟨_, ⟨k4, hk4⟩⟩
          · have hgepf' : i.ult np = false := hgepf; rw [hbad] at hgepf'; cases hgepf'
          · refine wp_loop_group (ts := [i64])
              (fun k xs mli => v2IndValidAppIdxs Γc st cnt out_idxs Q k xs.1 mli)
              ?_ (fun _ hJi => hJi k4 (i, ()) mlp hk4)
            intro _ ki ⟨ii, ⟨⟩⟩ mli ihi hI
            have hIStep :
                (∃ ki', ki' < ki ∧ ii.ult cnt = true ∧
                  v2Rd64 st (fun rt1 =>
                    v2Rd64 (st + 8#64) (fun pool1 =>
                      v2Rd64 (st + 64#64) (fun inm =>
                        v2Rd64 (st + 2096#64 + ii * 8#64) (fun ai =>
                          v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32
                            (rt1, pool1, inm, ai, ()) (fun ho m5 =>
                              if ho = 2#32 then Q (2#32, ()) m5
                              else if ho ≠ 0#32 then Q (0#32, ()) m5
                              else if out_idxs = 0#64 then
                                v2IndValidAppIdxs Γc st cnt out_idxs Q ki' (ii + 1#64) m5
                              else v2Rd64 (st + 48#64) (fun np2 =>
                                v2Rd64 (st + 2096#64 + ii * 8#64) (fun ai2 =>
                                  v2Wr64 (out_idxs + (ii - np2) * 8#64) ai2
                                    (v2IndValidAppIdxs Γc st cnt out_idxs Q ki' (ii + 1#64))))
                                m5))))) mli) ∨
                (ii.ult cnt = false ∧ Q (1#32, ()) mli) := by
              cases ki with
              | zero => exact Or.inr ⟨Bool.eq_false_iff.mpr hI.1, hI.2⟩
              | succ ki' =>
                dsimp only [v2IndValidAppIdxs] at hI
                by_cases hc : ii.ult cnt = true
                · rw [ite_eq_left hc] at hI; exact Or.inl ⟨ki', Nat.lt_succ_self _, hc, hI⟩
                · rw [ite_eq_right hc] at hI; exact Or.inr ⟨Bool.eq_false_iff.mpr hc, hI⟩
            refine wp_v2Ult64 (fun hlti => ?_) (fun hgeif => ?_)
            · rcases hIStep with ⟨ki', hlti', _, hIB⟩ | ⟨hbad, _⟩
              · refine wp_v2Rd64 hIB fun rt1 h1' => wp_v2Rd64_off h1' fun pool1 h2' =>
                  wp_v2Rd64_off h2' fun inm h3' => wp_v2Rd64_arr h3' fun ai h4' =>
                    wp_v2Call1 hsub h4' fun ho m5 hho =>
                      wp_v2Eq32 (fun hho2 => by
                          have hho2' : ho = 2#32 := hho2; rw [ite_eq_left hho2'] at hho; exact hho)
                        fun hho2 => ?_
                have hho2' : ho ≠ 2#32 := hho2; rw [ite_eq_right hho2'] at hho
                refine wp_v2Ne32 (fun hhon => by
                    have hhon' : ho ≠ 0#32 := hhon; rw [ite_eq_left hhon'] at hho; exact hho)
                  fun hho0 => ?_
                have hho0' : ho = 0#32 := hho0
                rw [ite_eq_right (Classical.not_not.mpr hho0')] at hho
                refine wp_join_group (ts := [])
                  (fun _ m6 => v2IndValidAppIdxs Γc st cnt out_idxs Q ki' (ii + 1#64) m6)
                  (by rintro _ ⟨⟩ m6 hN; exact wp_v2Add <| ihi ki' (ii + 1#64, ()) m6 hlti' hN)
                  fun _ hJ => wp_v2Ne64 (fun hout => by
                      have hout' : out_idxs ≠ 0#64 := hout; rw [ite_eq_right hout'] at hho
                      exact wp_v2Rd64_off hho fun np2 h5' =>
                        wp_v2Sub <| wp_v2Mul <| wp_v2Add <| wp_v2Rd64_arr h5' fun ai2 h6' =>
                          wp_v2Wr64 h6' fun m6 hN => hJ () m6 hN)
                    (fun hout => by
                      have hout' : out_idxs = 0#64 := hout; rw [ite_eq_left hout'] at hho
                      exact hJ () m5 hho)
              · have hlti' : ii.ult cnt = true := hlti; rw [hlti'] at hbad; cases hbad
            · rcases hIStep with ⟨_, _, hbad, _⟩ | ⟨_, hq⟩
              · have hgeif' : ii.ult cnt = false := hgeif; rw [hbad] at hgeif'; cases hgeif'
              · exact hq
  · intro _ hDone
    exact wp_v2Call1 hsub hUStep fun sc m1 hsc =>
      wp_v2Eq32 (fun hs0 => by
          have hs0' : sc = 0#32 := hs0; rw [ite_eq_right (Classical.not_not.mpr hs0')] at hsc
          exact wp_v2Call1 hsub hsc fun tag m2 htag =>
            wp_v2Eq32 (fun ht5 => by
                have ht5' : tag = 5#32 := ht5
                rcases htag with ⟨htn, _⟩ | ⟨k', hlt, _, hbody⟩
                · exact (htn ht5').elim
                · exact wp_v2Uge64 (fun hge => by
                      have hge' : cnt.ult 32#64 = false := hge
                      rw [ite_eq_left (by simp [hge'])] at hbody; exact hbody)
                    (fun hlt32 => by
                      have hlt32' : cnt.ult 32#64 = true := hlt32
                      rw [ite_eq_right (by simp [hlt32'])] at hbody
                      exact wp_v2Add <| wp_v2Mul <| wp_v2Add <|
                        wp_v2Call1 hsub hbody fun arg m3 harg => wp_v2Wr64 harg fun m4 hfn =>
                          wp_v2Add <| wp_v2Call1 hsub hfn fun fn m5 hN =>
                            ih k' (fn, cnt + 1#64, ()) m5 hlt hN))
              (fun htn => by
                have htn' : tag ≠ 5#32 := htn
                rcases htag with ⟨_, hfin⟩ | ⟨_, _, ht5, _⟩
                · exact hDone () m2 hfin
                · exact (htn' ht5).elim))
        (fun hsn => by
          have hsn' : sc ≠ 0#32 := hsn; rw [ite_eq_left hsn'] at hsc
          exact hDone () m1 hsc)

/-! ## 2. Strict Positivity & Recursive-Arg Recognizer WPs (`20..21` of `32`) -/

/-- Shared lctx-restore + `cur` cleanup tail for `lk_v2_ind_check_positivity`. -/
@[expose] def v2IndPosTail (Γc : Env) (st rt sh sn : BitVec 64) (Q : Post [i32])
    (cur steps : BitVec 64) (rc : BitVec 32) (m : Mem 64) : Prop :=
  let rc1 : BitVec 32 := if ¬ (steps.ult 256#64 = true) ∧ rc = 0#32 then 13#32 else rc
  let restore : Mem 64 → Prop := fun m1 =>
    v2Rd64 (st + 168#64) (fun oldH =>
      v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
        (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (rc1, ()))))) m1
  if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => restore) m
  else restore m

/-- Loop CPS spec for `lk_v2_ind_check_positivity(st, t)`. -/
@[expose] def v2IndPosLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop
  | 0, cur, steps, rc, m => ¬ (steps.ult 256#64 = true) ∧ onDone cur steps rc m
  | k + 1, cur, steps, rc, m =>
      if steps.ult 256#64 = true then
        v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, cur, ()) (fun w m1 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m2 =>
            if w = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone 0#64 steps te) m2
            else v2Rd64 (st + 8#64) (fun pool =>
              v2Rd64 (st + 64#64) (fun inm =>
                v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool, inm, w, ())
                  (fun ho m3 =>
                    if ho = 2#32 then onDone w steps 15#32 m3
                    else if ho = 0#32 then onDone w steps 0#32 m3
                    else v2Call1 Γc "lk_obj_tag" [i64] i32 (w, ()) (fun tag m4 =>
                      if tag = 7#32 then
                        v2Rd64 (st + 8#64) (fun pool2 =>
                          v2Rd64 (st + 64#64) (fun inm2 =>
                            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 1#32, ()) (fun dom m5 =>
                              v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32
                                (rt, pool2, inm2, dom, ()) (fun dho m6 =>
                                  if dho = 2#32 then onDone w steps 15#32 m6
                                  else if dho ≠ 0#32 then onDone w steps 13#32 m6
                                  else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64
                                    (st, w, ()) (fun loc m7 =>
                                      if loc = 0#64 then onDone w steps 15#32 m7
                                      else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 2#32, ())
                                        (fun bd m8 =>
                                          v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64
                                            (rt, bd, loc, ()) (fun nxt m9 =>
                                              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ())
                                                (fun _ m10 =>
                                                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ())
                                                    (fun _ m11 =>
                                                      if nxt = 0#64 then onDone 0#64 steps 15#32 m11
                                                      else v2IndPosLoop Γc st rt onDone k nxt
                                                        (steps + 1#64) rc m11) m10) m9) m8) m7) m6)
                                m5))) m4
                      else v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32
                        (st, w, 0#64, ()) (fun vid m5 =>
                          onDone w steps
                            (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else rc) m5)
                        m4) m3))) m2) m1) m
      else onDone cur steps rc m

/-- CPS spec for `lk_v2_ind_check_positivity(st, t)`. -/
@[expose] def v2IndCheckPositivitySpec (Γc : Env) : Spec [i64, i64] [i32] :=
  fun (st, t, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2Rd64 (st + 168#64) (fun sh =>
        v2Rd64 (st + 176#64) (fun sn =>
          v2Call0 Γc "lk_inc" [i64] (sh, ()) (fun m1 =>
            v2Call0 Γc "lk_inc" [i64] (t, ()) (fun m2 =>
              ∃ k, v2IndPosLoop Γc st rt (v2IndPosTail Γc st rt sh sn Q) k t 0#64 0#32 m2) m1)))) m

/-- Function `20/32`: `lk_v2_ind_check_positivity` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_check_positivity_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndCheckPositivitySpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_check_positivity.body xs m Q X := by
  dsimp [lk_v2_ind_check_positivity]; rintro ⟨st, t, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_check_positivity_body; dsimp only [v2IndCheckPositivitySpec] at h
  refine wp_v2Rd64 h fun rt h1 => wp_v2Rd64_off h1 fun sh h2 => wp_v2Rd64_off h2 fun sn h3 =>
    wp_v2Call0 hsub h3 fun m1 h4 => wp_v2Call0 hsub h4 fun m2 ⟨k0, hk0⟩ => ?_
  let Ptail := v2IndPosTail Γc st rt sh sn Q
  refine wp_join_group (ts := [i64, i32, i64]) (fun r m3 => Ptail r.1 r.2.2.1 r.2.1 m3) ?_ ?_
  · rintro _ ⟨cur, rc, steps, ⟨⟩⟩ m3 ht
    dsimp only [Ptail, v2IndPosTail] at ht
    let rc1 : BitVec 32 := if ¬ (steps.ult 256#64 = true) ∧ rc = 0#32 then 13#32 else rc
    refine wp_join_group (ts := [i32]) (fun r m4 => r.1 = rc1 ∧ m4 = m3) ?_ ?_
    · rintro _ ⟨rcf, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      refine wp_join_group (ts := []) (fun _ m4 =>
          v2Rd64 (st + 168#64) (fun oldH =>
            v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
              (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (rc1, ()))))) m4)
        (by rintro _ ⟨⟩ m4 hr
            exact wp_v2Rd64_off hr fun oldH h5 => wp_v2Wr64_off h5 fun _ h6 =>
              wp_v2Wr64_off h6 fun _ h7 => wp_v2Call hsub h7 fun _ _ hq => hq)
        fun _ hJ => wp_v2Ne64 (fun hcn => by
            have hcn' : cur ≠ 0#64 := hcn; rw [ite_eq_left hcn'] at ht
            exact wp_v2Call hsub ht fun _ m4 hr => hJ () m4 hr)
          (fun hc0 => by
            have hc0' : cur = 0#64 := hc0
            rw [ite_eq_right (Classical.not_not.mpr hc0')] at ht; exact hJ () _ ht)
    · intro _ hJ
      exact wp_v2Uge64 (fun hge =>
          wp_v2Eq32 (fun hrc0 => by
              have hge' : steps.ult 256#64 = false := hge; have hrc0' : rc = 0#32 := hrc0
              exact hJ (13#32, ()) m3 ⟨by simp [rc1, hge', hrc0'], rfl⟩)
            (fun hrcn => by
              have hrcn' : rc ≠ 0#32 := hrcn
              exact hJ (rc, ()) m3 ⟨by simp [rc1, hrcn'], rfl⟩))
        (fun hlt => by
          have hlt' : steps.ult 256#64 = true := hlt
          exact hJ (rc, ()) m3 ⟨by simp [rc1, hlt'], rfl⟩)
  · intro _ hDone
    refine wp_loop_group (ts := [i64, i64])
      (fun k xs ml => v2IndPosLoop Γc st rt Ptail k xs.1 xs.2.1 0#32 ml)
      ?_ (fun _ hJ => hJ k0 (t, 0#64, ()) m2 hk0)
    intro _ k ⟨cur, steps, ⟨⟩⟩ ml ih hL
    have hStep :
        (∃ k', k' < k ∧ steps.ult 256#64 = true ∧
          v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, cur, ()) (fun w m1' =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m2' =>
              if w = 0#64 then v2Rd32 (st + 164#64) (fun te => Ptail 0#64 steps te) m2'
              else v2Rd64 (st + 8#64) (fun pool =>
                v2Rd64 (st + 64#64) (fun inm =>
                  v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool, inm, w, ())
                    (fun ho m3' =>
                      if ho = 2#32 then Ptail w steps 15#32 m3'
                      else if ho = 0#32 then Ptail w steps 0#32 m3'
                      else v2Call1 Γc "lk_obj_tag" [i64] i32 (w, ()) (fun tag m4' =>
                        if tag = 7#32 then
                          v2Rd64 (st + 8#64) (fun pool2 =>
                            v2Rd64 (st + 64#64) (fun inm2 =>
                              v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 1#32, ()) (fun dom m5' =>
                                v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32
                                  (rt, pool2, inm2, dom, ()) (fun dho m6' =>
                                    if dho = 2#32 then Ptail w steps 15#32 m6'
                                    else if dho ≠ 0#32 then Ptail w steps 13#32 m6'
                                    else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64
                                      (st, w, ()) (fun loc m7' =>
                                        if loc = 0#64 then Ptail w steps 15#32 m7'
                                        else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 2#32, ())
                                          (fun bd m8' =>
                                            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64
                                              (rt, bd, loc, ()) (fun nxt m9' =>
                                                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ())
                                                  (fun _ m10' =>
                                                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ())
                                                      (fun _ m11' =>
                                                        if nxt = 0#64 then
                                                          Ptail 0#64 steps 15#32 m11'
                                                        else v2IndPosLoop Γc st rt Ptail k' nxt
                                                          (steps + 1#64) 0#32 m11') m10') m9') m8')
                                      m7') m6') m5'))) m4'
                        else v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32
                          (st, w, 0#64, ()) (fun vid m5' =>
                            Ptail w steps
                              (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32)
                              m5')
                          m4') m3'))) m2') m1') ml) ∨
        (steps.ult 256#64 = false ∧ Ptail cur steps 0#32 ml) := by
      cases k with
      | zero => exact Or.inr ⟨Bool.eq_false_iff.mpr hL.1, hL.2⟩
      | succ k' =>
        dsimp only [v2IndPosLoop] at hL
        by_cases hc : steps.ult 256#64 = true
        · rw [ite_eq_left hc] at hL; exact Or.inl ⟨k', Nat.lt_succ_self _, hc, hL⟩
        · rw [ite_eq_right hc] at hL; exact Or.inr ⟨Bool.eq_false_iff.mpr hc, hL⟩
    refine wp_v2Ult64i (fun hlts => ?_) (fun hges => ?_)
    · rcases hStep with ⟨k', hlt, _, hB⟩ | ⟨hbad, _⟩
      · refine wp_v2Call1 hsub hB fun w m1' h1' => wp_v2Call hsub h1' fun _ m2' h2' =>
          wp_v2Eq64 (fun hw0 => by
              have hw0' : w = 0#64 := hw0; rw [ite_eq_left hw0'] at h2'
              exact wp_v2Rd32_off h2' fun te hte => hDone (0#64, te, steps, ()) m2' hte)
            fun hwn => ?_
        have hwn' : w ≠ 0#64 := hwn; rw [ite_eq_right hwn'] at h2'
        refine wp_v2Rd64_off h2' fun pool h3' => wp_v2Rd64_off h3' fun inm h4' =>
          wp_v2Call1 hsub h4' fun ho m3' hho =>
            wp_v2Eq32 (fun h2 => by
                have h2' : ho = 2#32 := h2; rw [ite_eq_left h2'] at hho
                exact hDone (w, 15#32, steps, ()) m3' hho) fun h2 => ?_
        have h2' : ho ≠ 2#32 := h2; rw [ite_eq_right h2'] at hho
        refine wp_v2Eq32 (fun h0 => by
            have h0' : ho = 0#32 := h0; rw [ite_eq_left h0'] at hho
            exact hDone (w, 0#32, steps, ()) m3' hho) fun h0 => ?_
        have h0' : ho ≠ 0#32 := h0; rw [ite_eq_right h0'] at hho
        refine wp_v2Call1 hsub hho fun tag m4' htag =>
          wp_v2Eq32 (fun ht7 => ?_) (fun htn => ?_)
        · have ht7' : tag = 7#32 := ht7; rw [ite_eq_left ht7'] at htag
          refine wp_v2Rd64_off htag fun pool2 h5' => wp_v2Rd64_off h5' fun inm2 h6' =>
            wp_v2Call1 hsub h6' fun dom m5' hdom =>
              wp_v2Call1 hsub hdom fun dho m6' hdho =>
                wp_v2Eq32 (fun hd2 => by
                    have hd2' : dho = 2#32 := hd2; rw [ite_eq_left hd2'] at hdho
                    exact hDone (w, 15#32, steps, ()) m6' hdho) fun hd2 => ?_
          have hd2' : dho ≠ 2#32 := hd2; rw [ite_eq_right hd2'] at hdho
          refine wp_v2Ne32 (fun hdn => by
              have hdn' : dho ≠ 0#32 := hdn; rw [ite_eq_left hdn'] at hdho
              exact hDone (w, 13#32, steps, ()) m6' hdho) fun hd0 => ?_
          have hd0' : dho = 0#32 := hd0
          rw [ite_eq_right (Classical.not_not.mpr hd0')] at hdho
          refine wp_v2Call1 hsub hdho fun loc m7' hloc =>
            wp_v2Eq64 (fun hl0 => by
                have hl0' : loc = 0#64 := hl0; rw [ite_eq_left hl0'] at hloc
                exact hDone (w, 15#32, steps, ()) m7' hloc) fun hln => ?_
          have hln' : loc ≠ 0#64 := hln; rw [ite_eq_right hln'] at hloc
          refine wp_v2Call1 hsub hloc fun bd m8' hbd =>
            wp_v2Call1 hsub hbd fun nxt m9' hnxt =>
              wp_v2Call hsub hnxt fun _ m10' h10' =>
                wp_v2Call hsub h10' fun _ m11' h11' =>
                  wp_v2Eq64 (fun hn0 => by
                      have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at h11'
                      exact hDone (0#64, 15#32, steps, ()) m11' h11') fun hnn => ?_
          have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at h11'
          exact wp_v2Add <| ih k' (nxt, steps + 1#64, ()) m11' hlt h11'
        · have htn' : tag ≠ 7#32 := htn; rw [ite_eq_right htn'] at htag
          refine wp_v2Call1 hsub htag fun vid m5' hvid =>
            wp_join_group (ts := [i32]) (fun r m6' => Ptail w steps r.1 m6')
              (fun _ r m6' hp => hDone (w, r.1, steps, ()) m6' hp)
              fun _ hJ => wp_v2Eq32 (fun hv2 => by
                  have hv2' : vid = 2#32 := hv2; rw [ite_eq_left hv2'] at hvid
                  exact hJ (15#32, ()) m5' hvid)
                (fun hv2 => by
                  have hv2' : vid ≠ 2#32 := hv2; rw [ite_eq_right hv2'] at hvid
                  exact wp_join_group (ts := [i32]) (fun r m6' => Ptail w steps r.1 m6')
                    (fun _ r m6' hp => hJ r m6' hp)
                    fun _ hJ2 => wp_v2Eq32 (fun hv0 => by
                        have hv0' : vid = 0#32 := hv0; rw [ite_eq_left hv0'] at hvid
                        exact hJ2 (13#32, ()) m5' hvid)
                      (fun hvn => by
                        have hvn' : vid ≠ 0#32 := hvn; rw [ite_eq_right hvn'] at hvid
                        exact hJ2 (0#32, ()) m5' hvid))
      · have hlts' : steps.ult 256#64 = true := hlts; rw [hlts'] at hbad; cases hbad
    · rcases hStep with ⟨_, _, hbad, _⟩ | ⟨_, hfin⟩
      · have hges' : steps.ult 256#64 = false := hges; rw [hbad] at hges'; cases hges'
      · exact hDone (cur, 0#32, steps, ()) ml hfin

/-- Shared exit tail for `lk_v2_ind_is_rec_arg(st, t)`. -/
@[expose] def v2IndIsRecTail (Γc : Env) (st rt sh sn : BitVec 64) (Q : Post [i32])
    (cur steps : BitVec 64) (m : Mem 64) : Prop :=
  let finish : BitVec 32 → Mem 64 → Prop := fun ret m1 =>
    let restore : Mem 64 → Prop := fun m2 =>
      v2Rd64 (st + 168#64) (fun oldH =>
        v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (ret, ()))))) m2
    if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => restore) m1
    else restore m1
  v2Rd32 (st + 164#64) (fun te m1 =>
    if te = 0#32 ∧ cur ≠ 0#64 ∧ steps.ult 256#64 = true then
      v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, cur, 0#64, ()) (fun vid m2 =>
        if vid = 2#32 then v2Wr32 (st + 164#64) 15#32 (finish 0#32) m2
        else finish vid m2) m1
    else finish 0#32 m1) m

/-- Loop CPS spec for `lk_v2_ind_is_rec_arg(st, t)`. -/
@[expose] def v2IndIsRecLoop (Γc : Env) (st rt : BitVec 64)
    (onDone : BitVec 64 → BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, steps, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        (tag ≠ 7#32 ∨ ¬ (steps.ult 256#64 = true)) ∧ onDone cur steps m1) m
  | k + 1, cur, steps, m =>
      v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1 =>
        if tag = 7#32 ∧ steps.ult 256#64 = true then
          v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun loc m2 =>
            if loc = 0#64 then v2Wr32 (st + 164#64) 15#32 (onDone cur steps) m2
            else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
              v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ())
                (fun inst m4 =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ()) (fun _ m5 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m6 =>
                      if inst = 0#64 then v2Wr32 (st + 164#64) 15#32 (onDone 0#64 steps) m6
                      else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                        (fun nxt m7 =>
                          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m8 =>
                            if nxt = 0#64 then onDone 0#64 steps m8
                            else v2IndIsRecLoop Γc st rt onDone k nxt (steps + 1#64) m8) m7)
                        m6) m5) m4) m3) m2) m1
        else onDone cur steps m1) m

/-- CPS spec for `lk_v2_ind_is_rec_arg(st, t)`. -/
@[expose] def v2IndIsRecArgSpec (Γc : Env) : Spec [i64, i64] [i32] :=
  fun (st, t, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      v2Wr32 (st + 164#64) 0#32 (fun m0 =>
        v2Rd64 (st + 168#64) (fun sh =>
          v2Rd64 (st + 176#64) (fun sn =>
            v2Call0 Γc "lk_inc" [i64] (sh, ()) (fun m1 =>
              v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, t, ()) (fun cur0 m2 =>
                if cur0 = 0#64 then
                  v2Rd64 (st + 168#64) (fun oldH =>
                    v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
                      (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                        (fun _ => Q (0#32, ()))))) m2
                else ∃ k, v2IndIsRecLoop Γc st rt (v2IndIsRecTail Γc st rt sh sn Q) k
                  cur0 0#64 m2) m1))) m0)) m

/-- Function `21/32`: `lk_v2_ind_is_rec_arg` WP (zero-grind direct stepper). -/
theorem lk_v2_ind_is_rec_arg_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndIsRecArgSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_is_rec_arg.body xs m Q X := by
  dsimp [lk_v2_ind_is_rec_arg]; rintro ⟨st, t, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_is_rec_arg_body; dsimp only [v2IndIsRecArgSpec] at h
  refine wp_v2Rd64 h fun rt h0 => wp_v2Wr32_off h0 fun m0 h1 =>
    wp_v2Rd64_off h1 fun sh h2 => wp_v2Rd64_off h2 fun sn h3 =>
      wp_v2Call0 hsub h3 fun m1 h4 => wp_v2Call1 hsub h4 fun cur0 m2 h5 =>
        wp_v2Eq64 (fun hc0 => by
            have hc0' : cur0 = 0#64 := hc0; rw [ite_eq_left hc0'] at h5
            exact wp_v2Rd64_off h5 fun oldH h6 => wp_v2Wr64_off h6 fun _ h7 =>
              wp_v2Wr64_off h7 fun _ h8 => wp_v2Call hsub h8 fun _ _ hq => hq)
          fun hcn => ?_
  have hcn' : cur0 ≠ 0#64 := hcn; rw [ite_eq_right hcn'] at h5; rcases h5 with ⟨k0, hk0⟩
  let Ptail := v2IndIsRecTail Γc st rt sh sn Q
  refine wp_join_group (ts := [i64, i64]) (fun r m3 => Ptail r.1 r.2.1 m3) ?_ ?_
  · rintro _ ⟨cur, steps, ⟨⟩⟩ m3 ht
    dsimp only [Ptail, v2IndIsRecTail] at ht
    let finish : BitVec 32 → Mem 64 → Prop := fun ret m4 =>
      let restore : Mem 64 → Prop := fun m5 =>
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (ret, ()))))) m5
      if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => restore) m4
      else restore m4
    refine wp_join_group (ts := [i32]) (fun r m4 => finish r.1 m4) ?_ ?_
    · rintro _ ⟨ret, ⟨⟩⟩ m4 hf
      dsimp only [finish] at hf
      refine wp_join_group (ts := []) (fun _ m5 =>
          v2Rd64 (st + 168#64) (fun oldH =>
            v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
              (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (ret, ()))))) m5)
        (by rintro _ ⟨⟩ m5 hr
            exact wp_v2Rd64_off hr fun oldH h6 => wp_v2Wr64_off h6 fun _ h7 =>
              wp_v2Wr64_off h7 fun _ h8 => wp_v2Call hsub h8 fun _ _ hq => hq)
        fun _ hJ => wp_v2Ne64 (fun hc1 => by
            have hc1' : cur ≠ 0#64 := hc1; rw [ite_eq_left hc1'] at hf
            exact wp_v2Call hsub hf fun _ m5 hr => hJ () m5 hr)
          (fun hc0 => by
            have hc0' : cur = 0#64 := hc0
            rw [ite_eq_right (Classical.not_not.mpr hc0')] at hf; exact hJ () m4 hf)
    · intro _ hRet
      exact wp_v2Rd32_off ht fun te hte =>
        wp_v2Eq32 (fun hte0 =>
          wp_v2Ne64 (fun hcur =>
            wp_v2Ult64i (fun hlt => by
                have hte0' : te = 0#32 := hte0; have hcur' : cur ≠ 0#64 := hcur
                have hlt' : steps.ult 256#64 = true := hlt
                rw [ite_eq_left ⟨hte0', hcur', hlt'⟩] at hte
                exact wp_v2Call1 hsub hte fun vid m4 hvid =>
                  wp_join_group (ts := [i32]) (fun r m5 => finish r.1 m5)
                    (fun _ r m5 hf => hRet r m5 hf)
                    fun _ hJ => wp_v2Eq32 (fun hv2 => by
                        have hv2' : vid = 2#32 := hv2; rw [ite_eq_left hv2'] at hvid
                        exact wp_v2Wr32_off hvid fun m5 hf => hJ (0#32, ()) m5 hf)
                      (fun hvn => by
                        have hvn' : vid ≠ 2#32 := hvn; rw [ite_eq_right hvn'] at hvid
                        exact hJ (vid, ()) m4 hvid))
              (fun hge => by
                have hge' : steps.ult 256#64 = false := hge
                rw [ite_eq_right (fun hx => by rw [hge'] at hx; cases hx.2.2)] at hte
                exact hRet (0#32, ()) m3 hte))
            (fun hc0 => by
              have hc0' : cur = 0#64 := hc0
              rw [ite_eq_right (fun hx => hx.2.1 hc0')] at hte
              exact hRet (0#32, ()) m3 hte))
          (fun hten => by
            have hten' : te ≠ 0#32 := hten
            rw [ite_eq_right (fun hx => hten' hx.1)] at hte
            exact hRet (0#32, ()) m3 hte)
  · intro _ hDone
    refine wp_loop_group (ts := [i64, i64])
      (fun k xs ml => v2IndIsRecLoop Γc st rt Ptail k xs.1 xs.2.1 ml)
      ?_ (fun _ hJ => hJ k0 (cur0, 0#64, ()) m2 hk0)
    intro _ k ⟨cur, steps, ⟨⟩⟩ ml ih hL
    have hStep : v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ()) (fun tag m1' =>
        ((tag ≠ 7#32 ∨ steps.ult 256#64 = false) ∧ Ptail cur steps m1') ∨
        (∃ k', k' < k ∧ tag = 7#32 ∧ steps.ult 256#64 = true ∧
          v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun loc m2' =>
            if loc = 0#64 then v2Wr32 (st + 164#64) 15#32 (Ptail cur steps) m2'
            else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3' =>
              v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ())
                (fun inst m4' =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ()) (fun _ m5' =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m6' =>
                      if inst = 0#64 then v2Wr32 (st + 164#64) 15#32 (Ptail 0#64 steps) m6'
                      else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                        (fun nxt m7' =>
                          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m8' =>
                            if nxt = 0#64 then Ptail 0#64 steps m8'
                            else v2IndIsRecLoop Γc st rt Ptail k' nxt (steps + 1#64) m8') m7')
                        m6') m5') m4') m3') m2') m1')) ml := by
      cases k with
      | zero =>
        dsimp only [v2IndIsRecLoop] at hL
        refine v2Call1_mono hL fun tag m1' ⟨hno, hp⟩ => Or.inl ⟨?_, hp⟩
        rcases hno with h | h; · exact Or.inl h
        exact Or.inr (Bool.eq_false_iff.mpr h)
      | succ k' =>
        dsimp only [v2IndIsRecLoop] at hL
        refine v2Call1_mono hL fun tag m1' htag => ?_
        by_cases hc : tag = 7#32 ∧ steps.ult 256#64 = true
        · rw [ite_eq_left hc] at htag; exact Or.inr ⟨k', Nat.lt_succ_self _, hc.1, hc.2, htag⟩
        · rw [ite_eq_right hc] at htag
          refine Or.inl ⟨?_, htag⟩
          by_cases ht : tag = 7#32
          · exact Or.inr (Bool.eq_false_iff.mpr fun hs => hc ⟨ht, hs⟩)
          · exact Or.inl ht
    exact wp_v2Call1 hsub hStep fun tag m1' htag =>
      wp_v2Eq32 (fun ht7 =>
        wp_v2Ult64i (fun hlt => by
            have ht7' : tag = 7#32 := ht7; have hlt' : steps.ult 256#64 = true := hlt
            rcases htag with ⟨hbad, _⟩ | ⟨k', hlt', _, _, hB⟩
            · rcases hbad with hn | hf; exact (hn ht7').elim; rw [hlt'] at hf; cases hf
            · refine wp_v2Call1 hsub hB fun loc m2' hloc =>
                wp_v2Eq64 (fun hl0 => by
                    have hl0' : loc = 0#64 := hl0; rw [ite_eq_left hl0'] at hloc
                    exact wp_v2Wr32_off hloc fun m3' hp => hDone (cur, steps, ()) m3' hp)
                  fun hln => ?_
              have hln' : loc ≠ 0#64 := hln; rw [ite_eq_right hln'] at hloc
              refine wp_v2Call1 hsub hloc fun bd m3' hbd =>
                wp_v2Call1 hsub hbd fun inst m4' hinst =>
                  wp_v2Call hsub hinst fun _ m5' h5' =>
                    wp_v2Call hsub h5' fun _ m6' h6' =>
                      wp_v2Eq64 (fun hi0 => by
                          have hi0' : inst = 0#64 := hi0; rw [ite_eq_left hi0'] at h6'
                          exact wp_v2Wr32_off h6' fun m7' hp => hDone (0#64, steps, ()) m7' hp)
                        fun hin => ?_
              have hin' : inst ≠ 0#64 := hin; rw [ite_eq_right hin'] at h6'
              refine wp_v2Call1 hsub h6' fun nxt m7' hnxt =>
                wp_v2Call hsub hnxt fun _ m8' h8' =>
                  wp_v2Eq64 (fun hn0 => by
                      have hn0' : nxt = 0#64 := hn0; rw [ite_eq_left hn0'] at h8'
                      exact hn0'.symm ▸ hDone (0#64, steps, ()) m8' h8')
                    fun hnn => ?_
              have hnn' : nxt ≠ 0#64 := hnn; rw [ite_eq_right hnn'] at h8'
              exact wp_v2Add <| ih k' (nxt, steps + 1#64, ()) m8' hlt' h8')
          (fun hge => by
            have hge' : steps.ult 256#64 = false := hge
            rcases htag with ⟨_, hp⟩ | ⟨_, _, _, hbad, _⟩
            · exact hDone (cur, steps, ()) m1' hp
            · rw [hbad] at hge'; cases hge'))
        (fun htn => by
          have htn' : tag ≠ 7#32 := htn
          rcases htag with ⟨_, hp⟩ | ⟨_, _, ht7, _, _⟩
          · exact hDone (cur, steps, ()) m1' hp
          · exact (htn' ht7).elim)


end

#assert_std3 v2IndHasOccLoop
#assert_std3 v2IndHasOccSpec
#assert_std3 lk_v2_ind_has_occ_wp
#assert_std3 v2IndTcExprTail
#assert_std3 v2IndTcExprWrapSpec
#assert_std3 v2IndTcWhnfSpec
#assert_std3 v2IndTcInferSpec
#assert_std3 v2IndTcCheckSpec
#assert_std3 v2IndTcEnsureSortSpec
#assert_std3 v2IndTcIsDefEqSpec
#assert_std3 lk_v2_ind_tc_whnf_wp
#assert_std3 lk_v2_ind_tc_infer_wp
#assert_std3 lk_v2_ind_tc_check_wp
#assert_std3 lk_v2_ind_tc_ensure_sort_wp
#assert_std3 lk_v2_ind_tc_is_def_eq_wp
#assert_std3 v2IndMkLocalForSpec
#assert_std3 lk_v2_ind_mk_local_for_wp
#assert_std3 v2IndValidAppUnwind
#assert_std3 v2IndValidAppRev
#assert_std3 v2IndValidAppParams
#assert_std3 v2IndValidAppIdxs
#assert_std3 v2IndIsValidAppSpec
#assert_std3 lk_v2_ind_is_valid_app_wp
#assert_std3 v2IndPosTail
#assert_std3 v2IndPosLoop
#assert_std3 v2IndCheckPositivitySpec
#assert_std3 lk_v2_ind_check_positivity_wp
#assert_std3 v2IndIsRecTail
#assert_std3 v2IndIsRecLoop
#assert_std3 v2IndIsRecArgSpec
#assert_std3 lk_v2_ind_is_rec_arg_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundHelpers
