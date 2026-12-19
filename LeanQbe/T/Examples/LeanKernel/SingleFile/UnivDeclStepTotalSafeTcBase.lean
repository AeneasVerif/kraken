/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Real-C0 TC State/Lifecycle Lifters & Stage-3a/3b Callback Lifters
(`SingleFile/UnivDeclStepTotalSafeTcBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` Layer-1/Layer-2/Stage-3 lifters for `LkTcState`, `LkTypeChecker`, and all 5 `lk_sf_ad_*`
callbacks using real compiled C0 bodies and full-freeing `lkDecExtOrDecodeSpec`:

1. **Layer-1 (`sfCanonΓL1`):**
   - `sfCanonΓL1_has_expr_map_clear_ext`, `sfCanonΓL1_has_expr_pset_clear_ext`,
   - `lkLctxDestroyExtSpec` + `lk_lctx_destroy_ext_wp` + `sfCanonΓL1_has_lctx_destroy_ext`.
2. **Layer-2 (`SfL2BudgetApi`):**
   - `lkTcStateClearCachesExtSpec` + `sfL2_has_tc_state_clear_caches_ext`,
   - `lkTcClearErrExtSpec` + `sfL2_has_tc_clear_err_ext`,
   - `lkTcDestroyExtSpec` + `sfL2_has_tc_destroy_ext`.
3. **Stage-3a/3b (`sfCanonΓ3aPre`, `sfCanonΓ3a`, `sfCanonΓ3bPre`, `sf3bAdCode`):**
   - Full OOM + error + cache-clearing lifters for `lk_sf_tc_err_to_ad_err`,
     `lk_sf_ind_err_to_ad_err`, `lk_sf_resolve_ind_err`, `lk_sf_sync_ctx_env`, `lk_sf_alloc_tc`,
     `lk_sf_free_tc`, `lk_sf_ad_add_inductive_run`, `lk_sf_ad_add_inductive`,
     `lk_sf_ad_{check,ensure_sort,is_prop,is_def_eq}`, and `sf3bAdCode_of_add_inductive`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTcBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec
open Core.Abstract Core.ExprMap Core.Spec Core.FullCert
open Env.Decl Env.Quot Env.Std3CleanCacheC0 Env.Inductive Env.InductiveNested
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs
open TypeChecker.State TypeChecker.Engine TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Check FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeTcBase leaked arch imports: {arch.toList}"

private theorem list_sublist_of_filter_eq_tc {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem lk_dec_sub_core_tc : List.Sublist [lk_dec] lkCoreFullMod.fns := by
  have hO : List.Sublist [lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_tc (·.name == "lk_dec") rfl
  have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  simpa only [List.nil_append, List.append_nil] using h

private theorem not_mem_of_contains_false_tc {a : Sym} {l : List Sym}
    (h : l.contains a = false) : a ∉ l := fun hm => by
  have ht : l.contains a = true := List.contains_iff_mem.mpr hm
  rw [ht] at h; cases h

private theorem mem_l2_of_state_tc {f : Fn} (hf : f ∈ lkTcStateSrc_fns)
    (h1 : (f.name != "lk_tc_set_err") = true)
    (h2 : (f.name == "lk_tc_unfold_definition") = false) :
    f ∈ lkSfTcEngineSccMod.fns := by
  have hmem : f ∈ lkTcEngineOwn_fns := by simp [lkTcEngineOwn_fns, lkTcState_fns, hf]
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hmem, h1⟩, ?_⟩)
  simp [h2]

private theorem mem_l2_sig_tc {f : Fn} (hf : f ∈ lkSfTcEngineSccMod.fns) :
    f.name ∈ lkSfTcEngineSccMod.fns.map Fn.name := List.mem_map_of_mem hf

private theorem sfCanonΓ2_xFree_tc {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    EnvXFree (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _

private theorem sfCanonΓ3aPre_xFree_tc {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    EnvXFree (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  unfold sfCanonΓ3aPre; exact foldFnEnv_xFree _ _ _ _

private theorem sfCanonΓ3a_xFree_tc {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    EnvXFree (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  unfold sfCanonΓ3a; exact foldFnEnv_xFree _ _ _ _

private theorem sfCanonΓ3aIndPre_xFree_tc {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    EnvXFree (foldFnEnv ro (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2
        modeV) ro)
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (lkInd_fns ++ lkIndNested_fns)) :=
  foldFnEnv_xFree _ _ _ _

private theorem bv64_mul_eq_tc (i : BitVec 64) (c : Nat) (hc : c < 2 ^ 64)
    (hfit : i.toNat * c < 2 ^ 64) : i * BitVec.ofNat 64 c = BitVec.ofNat 64 (i.toNat * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hfit]

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

/-! ## 1. Reachability-Preserving Layer-1 Lifters
(`lk_expr_map_clear`, `lk_expr_pset_clear`, `lk_lctx_destroy`) -/

@[expose] def lkExprMapClearReachLoop (rt es : BitVec 64) :
    Nat → List LkExprMapSlot → (Mem 64 → Prop) → Mem 64 → Prop
  | _, [], K, m => K m
  | i, s :: rest, K, m =>
    (∃ R, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R) m) ∧
    if s.st = 1#32 then
      lkCps lkDecReachSpec (rt, s.key, ()) (fun _ m1 =>
        (∃ R1, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R1) m1) ∧
        lkCps lkDecReachSpec (rt, s.val, ()) (fun _ m2 =>
          ∃ R2, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R2) m2 ∧
            ∀ m3, (LkExprMapSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R2) m3 →
              lkExprMapClearReachLoop rt es (i + 1) rest K m3) m1) m
    else lkExprMapClearReachLoop rt es (i + 1) rest K m

@[expose] def lkExprMapClearReachSpec : Spec [i64, i64] [] :=
  fun (rt, mp, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      (lkExprMapMem mp es cap len ⋆ R) m ∧
      if es = 0#64 then ∀ m', (lkExprMapMem mp 0#64 cap 0#64 ⋆ R) m' → Q () m'
      else ∃ slots : List LkExprMapSlot,
        slots.length = cap.toNat ∧ cap.toNat * 24 < 2 ^ 64 ∧
        lkExprMapClearReachLoop rt es 0 slots (fun m1 =>
          ∃ (oldLen : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (mp + 16#64) oldLen ⋆ R1) m1 ∧
            ∀ m2, (cell64 (mp + 16#64) 0#64 ⋆ R1) m2 → Q () m2) m

theorem lkExprMapClearReachLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprMapSlot} {m : Mem 64},
      lkExprMapClearReachLoop rt es i ss k1 m → lkExprMapClearReachLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecReachSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecReachSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprMapClearReachLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprMapClearReachLoop_mono hi hbr

theorem lkExprMapClearReachSpec_mono : SpecMono lkExprMapClearReachSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨es, cap, len, R, hm, hbr⟩ hi; refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m' hm' => hi _ _ (hbr m' hm')
  · rw [ite_eq_right he] at hbr ⊢; rcases hbr with ⟨sl, hsl, hfit, hlp⟩
    exact ⟨sl, hsl, hfit, lkExprMapClearReachLoop_mono
      (fun _ ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩) hlp⟩

theorem lk_expr_map_clear_reach_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecReachSpec) :
    ∀ xs m Q X, lkExprMapClearReachSpec xs m Q X → Func.wp Γ lk_expr_map_clear.body xs m Q X := by
  dsimp [lk_expr_map_clear]; rintro ⟨rt, mp, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hm, hbr⟩
  unfold lkExprMapMem at hm; unfold Func.wp lk_expr_map_clear_body
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; subst hes; sym => fsteps; ftactic => unfold lkExprMapMem; framecalc
  · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨slots, hslen, hfit, hLoop⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => cap.toNat - i.toNat) (fun i => i.toNat ≤ cap.toNat)
          (fun i m1 => lkExprMapClearReachLoop rt es i.toNat (slots.drop i.toNat) (fun m2 =>
            ∃ (ol : BitVec 64) (R1 : Mem 64 → Prop), (cell64 (mp + 16#64) ol ⋆ R1) m2 ∧
              ∀ m3, (cell64 (mp + 16#64) 0#64 ⋆ R1) m3 → Q () m3) m1)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hLoop))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rw [List.drop_eq_getElem_cons (by omega)] at hInv; unfold lkExprMapClearReachLoop at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm24 := bv64_mul_eq_tc i 24 (by decide) (by omega)
          rw [← hm24] at hmK; unfold LkExprMapSlot.atPtr at hmK
          by_cases h1 : (slots[i.toNat]'(by omega)).st = 1#32
          · rw [ite_eq_left h1] at hStep; sym => fsteps; ftactic =>
              refine wp_call_m hDec lkDecReachSpec_mono hStep fun _ _ => ?_
              rintro ⟨⟨R1, hm1⟩, hStep2⟩
              rw [← hm24] at hm1; unfold LkExprMapSlot.atPtr at hm1; sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecReachSpec_mono hStep2 fun _ _ ⟨R2, hm2, hk2⟩ => ?_
                rw [← hm24] at hm2; unfold LkExprMapSlot.atPtr at hm2
                sym =>
                  fsteps
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic =>
                      rename_i hm4
                      rw [sep_emp, show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]
                      apply hk2; unfold LkExprMapSlot.empty LkExprMapSlot.atPtr
                      rw [← hm24]; framecalc using hm4
          · rw [ite_eq_right h1] at hStep
            have hgo := ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hStep)
            clear ih; sym => fsteps
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          rw [List.drop_eq_nil_of_le (by omega)] at hInv; rcases hInv with ⟨ol, R1, hm1, hk1⟩
          have hgo : _J () m1 := by apply hJ; sym => fsteps; ftactic => framecalc
          clear ih hJ; sym => fsteps

theorem sfCanonΓL1_has_expr_map_clear_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_clear" lkExprMapClearReachSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_expr_map_clear)
    (lkExprMap_sub_rtCoreEnv_d2 lk_dec_sub_core_tc
      (list_sublist_of_filter_eq_tc (·.name == "lk_expr_map_clear") rfl))
    (by t_kernel_rfl) lk_expr_map_clear_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_expr_map_clear_reach_wp _ (sfCanonΓL1_has_dec_reach ro hnd) xs m Q _ hs)

@[expose] def lkExprPsetClearReachLoop (rt es : BitVec 64) :
    Nat → List LkExprPsetSlot → (Mem 64 → Prop) → Mem 64 → Prop
  | _, [], K, m => K m
  | i, s :: rest, K, m =>
    (∃ R, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R) m) ∧
    if s.st = 1#64 then
      lkCps lkDecReachSpec (rt, s.a, ()) (fun _ m1 =>
        (∃ R1, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R1) m1) ∧
        lkCps lkDecReachSpec (rt, s.b, ()) (fun _ m2 =>
          ∃ R2, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R2) m2 ∧
            ∀ m3, (LkExprPsetSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R2) m3 →
              lkExprPsetClearReachLoop rt es (i + 1) rest K m3) m1) m
    else lkExprPsetClearReachLoop rt es (i + 1) rest K m

@[expose] def lkExprPsetClearReachSpec : Spec [i64, i64] [] :=
  fun (rt, sp, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      (lkExprPsetMem sp es cap len ⋆ R) m ∧
      if es = 0#64 then ∀ m', (lkExprPsetMem sp 0#64 cap 0#64 ⋆ R) m' → Q () m'
      else ∃ slots : List LkExprPsetSlot,
        slots.length = cap.toNat ∧ cap.toNat * 32 < 2 ^ 64 ∧
        lkExprPsetClearReachLoop rt es 0 slots (fun m1 =>
          ∃ (oldLen : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (sp + 16#64) oldLen ⋆ R1) m1 ∧
            ∀ m2, (cell64 (sp + 16#64) 0#64 ⋆ R1) m2 → Q () m2) m

theorem lkExprPsetClearReachLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprPsetSlot} {m : Mem 64},
      lkExprPsetClearReachLoop rt es i ss k1 m → lkExprPsetClearReachLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecReachSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecReachSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprPsetClearReachLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprPsetClearReachLoop_mono hi hbr

theorem lkExprPsetClearReachSpec_mono : SpecMono lkExprPsetClearReachSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨es, cap, len, R, hm, hbr⟩ hi; refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m' hm' => hi _ _ (hbr m' hm')
  · rw [ite_eq_right he] at hbr ⊢; rcases hbr with ⟨sl, hsl, hfit, hlp⟩
    exact ⟨sl, hsl, hfit, lkExprPsetClearReachLoop_mono
      (fun _ ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩) hlp⟩

theorem lk_expr_pset_clear_reach_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecReachSpec) :
    ∀ xs m Q X, lkExprPsetClearReachSpec xs m Q X → Func.wp Γ lk_expr_pset_clear.body xs m Q X := by
  dsimp [lk_expr_pset_clear]; rintro ⟨rt, sp, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hm, hbr⟩
  unfold lkExprPsetMem at hm; unfold Func.wp lk_expr_pset_clear_body
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; subst hes
    sym => fsteps; ftactic => unfold lkExprPsetMem; framecalc
  · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨slots, hslen, hfit, hLoop⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => cap.toNat - i.toNat) (fun i => i.toNat ≤ cap.toNat)
          (fun i m1 => lkExprPsetClearReachLoop rt es i.toNat (slots.drop i.toNat) (fun m2 =>
            ∃ (ol : BitVec 64) (R1 : Mem 64 → Prop), (cell64 (sp + 16#64) ol ⋆ R1) m2 ∧
              ∀ m3, (cell64 (sp + 16#64) 0#64 ⋆ R1) m3 → Q () m3) m1)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hLoop))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rw [List.drop_eq_getElem_cons (by omega)] at hInv; unfold lkExprPsetClearReachLoop at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm32 := bv64_mul_eq_tc i 32 (by decide) (by omega)
          rw [← hm32] at hmK; unfold LkExprPsetSlot.atPtr at hmK
          by_cases h1 : (slots[i.toNat]'(by omega)).st = 1#64
          · rw [ite_eq_left h1] at hStep; sym => fsteps; ftactic =>
              refine wp_call_m hDec lkDecReachSpec_mono hStep fun _ _ => ?_
              rintro ⟨⟨R1, hm1⟩, hStep2⟩
              rw [← hm32] at hm1; unfold LkExprPsetSlot.atPtr at hm1; sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecReachSpec_mono hStep2 fun _ _ ⟨R2, hm2, hk2⟩ => ?_
                rw [← hm32] at hm2; unfold LkExprPsetSlot.atPtr at hm2
                sym =>
                  fsteps
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic =>
                      rename_i hm4
                      rw [sep_emp, show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]
                      apply hk2; unfold LkExprPsetSlot.empty LkExprPsetSlot.atPtr
                      rw [← hm32]; framecalc using hm4
          · rw [ite_eq_right h1] at hStep
            have hgo := ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hStep)
            clear ih; sym => fsteps
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          rw [List.drop_eq_nil_of_le (by omega)] at hInv; rcases hInv with ⟨ol, R1, hm1, hk1⟩
          have hgo : _J () m1 := by apply hJ; sym => fsteps; ftactic => framecalc
          clear ih hJ; sym => fsteps

theorem sfCanonΓL1_has_expr_pset_clear_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_clear" lkExprPsetClearReachSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_expr_pset_clear)
    (lkExprMap_sub_rtCoreEnv_d2 lk_dec_sub_core_tc
      (list_sublist_of_filter_eq_tc (·.name == "lk_expr_pset_clear") rfl))
    (by t_kernel_rfl) lk_expr_pset_clear_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_expr_pset_clear_reach_wp _ (sfCanonΓL1_has_dec_reach ro hnd) xs m Q _ hs)

/-- Full-freeing `lk_lctx_destroy(rt, lctx)` spec backed by `lkDecReachSpec`. -/
@[expose] def lkLctxDestroyExtSpec : Spec [i64, i64] [] :=
  fun (rt, lctx, ()) m Q _ =>
    ∃ (head numIdx pool : BitVec 64) (R : Mem 64 → Prop),
      (lkLocalCtxMem lctx head numIdx pool ⋆ R) m ∧
      ∀ m1, (lkLocalCtxMem lctx 1#64 0#64 pool ⋆ R) m1 →
        lkCps lkDecReachSpec (rt, head, ()) (fun _ m2 => Q () m2) m1

theorem lkLctxDestroyExtSpec_mono : SpecMono lkLctxDestroyExtSpec := by
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h, n, p, R, hm, hk⟩ hi
  exact ⟨h, n, p, R, hm, fun m1 hm1 =>
    lkCps_mono lkDecReachSpec_mono (hk m1 hm1) fun _ _ hq => hi _ _ hq⟩

theorem lk_lctx_destroy_ext_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecReachSpec) :
    ∀ xs m Q X, lkLctxDestroyExtSpec xs m Q X → Func.wp Γ lk_lctx_destroy.body xs m Q X := by
  dsimp [lk_lctx_destroy]; rintro ⟨rt, lctx, ⟨⟩⟩ m Q X ⟨head, numIdx, pool, R, hm, hk⟩
  unfold lkLocalCtxMem at hm; unfold Func.wp lk_lctx_destroy_body
  sym => fsteps_nogrp; ftactic =>
    rename_i m1 hm1
    have h1 := hk m1 (by unfold lkLocalCtxMem; framecalc using hm1)
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    exact lkDecReachSpec_mono _ _ _ _ _ _ h1 fun _ _ hq => hq

theorem sfCanonΓL1_has_lctx_destroy_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_destroy" lkLctxDestroyExtSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_lctx_destroy)
    (lkLocalCtx_sub_rtCoreEnv_d2 lk_dec_sub_core_tc
      (list_sublist_of_filter_eq_tc (·.name == "lk_lctx_destroy") rfl))
    (by t_kernel_rfl) lk_lctx_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_lctx_destroy_ext_wp _ (sfCanonΓL1_has_dec_reach ro hnd) xs m Q _ hs)

/-! ## 2. Layer-2 Lifters (`lk_tc_state_clear_caches`, `lk_tc_clear_err`, `lk_tc_destroy`) -/

@[expose] def lkTcStateClearCachesExtSpec : Spec [i64] [] :=
  fun (st, ()) m Q _ =>
    ∃ (rt : BitVec 64) (R : Mem 64 → Prop),
      (cell64 st rt ⋆ R) m ∧
      lkCps lkExprMapClearReachSpec (rt, st + 40#64, ()) (fun () =>
      lkCps lkExprMapClearReachSpec (rt, st + 64#64, ()) (fun () =>
      lkCps lkExprMapClearReachSpec (rt, st + 88#64, ()) (fun () =>
      lkCps lkExprMapClearReachSpec (rt, st + 112#64, ()) (fun () =>
      lkCps lkExprMapClearReachSpec (rt, st + 136#64, ()) (fun () =>
      lkCps lkExprPsetClearReachSpec (rt, st + 160#64, ()) (fun () =>
      lkCps lkExprPsetClearReachSpec (rt, st + 184#64, ()) Q)))))) m

theorem lkTcStateClearCachesExtSpec_mono : SpecMono lkTcStateClearCachesExtSpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, h⟩ hi
  refine ⟨rt, R, hm, ?_⟩
  exact lkCps_mono lkExprMapClearReachSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearReachSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearReachSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearReachSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearReachSpec_mono h fun () _ h =>
    lkCps_mono lkExprPsetClearReachSpec_mono h fun () _ h =>
    lkCps_mono lkExprPsetClearReachSpec_mono h hi

theorem lk_tc_state_clear_caches_ext_wp (Γ : Env)
    (hMapC : Γ.Has "lk_expr_map_clear" lkExprMapClearReachSpec)
    (hPsetC : Γ.Has "lk_expr_pset_clear" lkExprPsetClearReachSpec) :
    ∀ xs m Q X, lkTcStateClearCachesExtSpec xs m Q X →
      Func.wp Γ lk_tc_state_clear_caches.body xs m Q X := by
  dsimp [lk_tc_state_clear_caches]; rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, R, hm, h⟩
  unfold Func.wp lk_tc_state_clear_caches_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hMapC lkExprMapClearReachSpec_mono h fun () _ h => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hMapC lkExprMapClearReachSpec_mono h fun () _ h => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hMapC lkExprMapClearReachSpec_mono h fun () _ h => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hMapC lkExprMapClearReachSpec_mono h fun () _ h => ?_
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hMapC lkExprMapClearReachSpec_mono h fun () _ h => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hPsetC lkExprPsetClearReachSpec_mono h fun () _ h => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hPsetC; exact h

theorem sfL2_has_tc_state_clear_caches_ext {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec :=
  fun xs m Q X hs =>
    api.hstep Γ₀ k lk_tc_state_clear_caches
      (mem_l2_of_state_tc (by simp [lkTcStateSrc_fns]) rfl rfl) hfl hsc hmb xs m Q X
      (lk_tc_state_clear_caches_ext_wp _
        (sfL2_has_l1_d2 api hL1 (by decide) (by decide)
          (sfCanonΓL1_has_expr_map_clear_ext ro hnd) (k - stepCost))
        (sfL2_has_l1_d2 api hL1 (by decide) (by decide)
          (sfCanonΓL1_has_expr_pset_clear_ext ro hnd) (k - stepCost)) xs m Q X hs)

/-- Full-freeing `lk_tc_clear_err(tc)` spec for ARBITRARY diagnostic payloads `(de1, de2, dnm)`,
calling `lkDecExtOrDecodeSpec` on each non-zero payload! -/
@[expose] def lkTcClearErrExtSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    ∃ (st rt : BitVec 64) (err pad : BitVec 32) (de1 de2 dnm : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ sfKernelDiagMem (tc + 72#64) err pad de1 de2 dnm ⋆ R) m ∧
      ∀ m1, (cell64 tc st ⋆ cell64 st rt ⋆
          sfKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆ R) m1 →
        (if de1 ≠ 0#64 then lkCps lkDecReachSpec (rt, de1, ()) else fun K mx => K (0#32, ()) mx)
          (fun _ m2 =>
            (if de2 ≠ 0#64 then lkCps lkDecReachSpec (rt, de2, ()) else fun K mx => K (0#32, ()) mx)
              (fun _ m3 =>
                (if dnm ≠ 0#64 then lkCps lkDecReachSpec (rt, dnm, ())
                 else fun K mx => K (0#32, ()) mx)
                  (fun _ m4 => Q () m4) m3) m2) m1

theorem lkTcClearErrExtSpec_mono : SpecMono lkTcClearErrExtSpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rt, err, pad, d1, d2, dn, R, hm, hk⟩ hi
  refine ⟨st, rt, err, pad, d1, d2, dn, R, hm, fun m1 hm1 => ?_⟩
  have h := hk m1 hm1
  have step : ∀ (p : BitVec 64) (K1 K2 : Post [i32]) (mx : Mem 64),
      (∀ r my, K1 r my → K2 r my) →
      (if p ≠ 0#64 then lkCps lkDecReachSpec (rt, p, ()) else fun K my => K (0#32, ()) my) K1 mx →
      (if p ≠ 0#64 then lkCps lkDecReachSpec (rt, p, ()) else fun K my => K (0#32, ()) my) K2 mx :=
    fun p K1 K2 mx hI hP => by
      by_cases hp : p ≠ 0#64
      · rw [ite_eq_left hp] at hP ⊢; exact lkCps_mono lkDecReachSpec_mono hP hI
      · rw [ite_eq_right hp] at hP ⊢; exact hI _ _ hP
  exact step d1 _ _ m1
    (fun _ m2 => step d2 _ _ m2 (fun _ m3 => step dn _ _ m3 fun _ m4 hq => hi _ _ hq)) h

theorem lk_tc_clear_err_ext_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecReachSpec) :
    ∀ xs m Q X, lkTcClearErrExtSpec xs m Q X → Func.wp Γ lk_tc_clear_err.body xs m Q X := by
  dsimp [lk_tc_clear_err]
  rintro ⟨tc, ⟨⟩⟩ m Q X ⟨st, rt, err, pad, d1, d2, dn, R, hm, hk⟩
  unfold Func.wp lk_tc_clear_err_body
  unfold sfKernelDiagMem at hm; simp only [BitVec.add_assoc] at hm
  sym => fsteps_nogrp; ftactic =>
    rename_i m1 hm1
    have h1 := hk m1 (by unfold sfKernelDiagMem; simp only [BitVec.add_assoc]; framecalc using hm1)
    clear hm hm1 hk
    -- Dispatch cleanly over d1, d2, dn = 0 vs ≠ 0:
    by_cases h1n : d1 ≠ 0#64
    · rw [ite_eq_left h1n] at h1
      sym => fsteps; ftactic =>
        refine wp_call_m hDec lkDecReachSpec_mono h1 fun _ m2 h2 => ?_
        by_cases h2n : d2 ≠ 0#64
        · rw [ite_eq_left h2n] at h2
          sym => fsteps; ftactic =>
            refine wp_call_m hDec lkDecReachSpec_mono h2 fun _ m3 h3 => ?_
            by_cases h3n : dn ≠ 0#64
            · rw [ite_eq_left h3n] at h3
              sym => fsteps; ftactic =>
                exact wp_call_m hDec lkDecReachSpec_mono h3 fun _ _ hq => by sym => fsteps
            · have h30 : dn = 0#64 := Classical.not_not.mp h3n; subst h30
              rw [ite_eq_right h3n] at h3; sym => fsteps
        · have h20 : d2 = 0#64 := Classical.not_not.mp h2n; subst h20
          rw [ite_eq_right h2n] at h2
          by_cases h3n : dn ≠ 0#64
          · rw [ite_eq_left h3n] at h2
            sym => fsteps; ftactic =>
              exact wp_call_m hDec lkDecReachSpec_mono h2 fun _ _ hq => by sym => fsteps
          · have h30 : dn = 0#64 := Classical.not_not.mp h3n; subst h30
            rw [ite_eq_right h3n] at h2; sym => fsteps
    · have h10 : d1 = 0#64 := Classical.not_not.mp h1n; subst h10
      rw [ite_eq_right h1n] at h1
      by_cases h2n : d2 ≠ 0#64
      · rw [ite_eq_left h2n] at h1
        sym => fsteps; ftactic =>
          refine wp_call_m hDec lkDecReachSpec_mono h1 fun _ m3 h3 => ?_
          by_cases h3n : dn ≠ 0#64
          · rw [ite_eq_left h3n] at h3
            sym => fsteps; ftactic =>
              exact wp_call_m hDec lkDecReachSpec_mono h3 fun _ _ hq => by sym => fsteps
          · have h30 : dn = 0#64 := Classical.not_not.mp h3n; subst h30
            rw [ite_eq_right h3n] at h3; sym => fsteps
      · have h20 : d2 = 0#64 := Classical.not_not.mp h2n; subst h20
        rw [ite_eq_right h2n] at h1
        by_cases h3n : dn ≠ 0#64
        · rw [ite_eq_left h3n] at h1
          sym => fsteps; ftactic =>
            exact wp_call_m hDec lkDecReachSpec_mono h1 fun _ _ hq => by sym => fsteps
        · have h30 : dn = 0#64 := Classical.not_not.mp h3n; subst h30
          rw [ite_eq_right h3n] at h1; sym => fsteps

theorem sfL2_has_tc_clear_err_ext {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_clear_err" lkTcClearErrExtSpec :=
  fun xs m Q X hs =>
    api.hstep Γ₀ k lk_tc_clear_err
      (mem_l2_of_state_tc (by simp [lkTcStateSrc_fns]) rfl rfl) hfl hsc hmb xs m Q X
      (lk_tc_clear_err_ext_wp _
        (sfL2_has_l1_d2 api hL1 (by decide) (by decide)
          (sfCanonΓL1_has_dec_reach ro hnd) (k - stepCost)) xs m Q X hs)

/-- Full-freeing `lk_tc_destroy(tc)` spec for ARBITRARY `lctx.head` and diagnostic payloads
`(de1, de2, dnm)`, backed by `lkTcClearErrExtSpec` + `lkLctxDestroyExtSpec`! -/
@[expose] def lkTcDestroyExtSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    lkCps lkTcClearErrExtSpec (tc, ()) (fun () m1 =>
      ∃ (st rt : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 tc st ⋆ cell64 st rt ⋆ R1) m1 ∧
        lkCps lkLctxDestroyExtSpec (rt, tc + 8#64, ()) (fun () m2 =>
          ∃ (olps ohooks : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (tc + 40#64) olps ⋆ cell64 (tc + 104#64) ohooks ⋆ R2) m2 ∧
            ∀ m3, (cell64 (tc + 40#64) 0#64 ⋆ cell64 (tc + 104#64) 0#64 ⋆ R2) m3 →
              Q () m3) m1) m

theorem lkTcDestroyExtSpec_mono : SpecMono lkTcDestroyExtSpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  exact lkCps_mono lkTcClearErrExtSpec_mono h fun () m1 ⟨st, rt, R1, hm1, hd⟩ =>
    ⟨st, rt, R1, hm1, lkCps_mono lkLctxDestroyExtSpec_mono hd fun () m2 ⟨ol, oh, R2, hm2, hk⟩ =>
      ⟨ol, oh, R2, hm2, fun m3 hm3 => hi _ _ (hk m3 hm3)⟩⟩

theorem lk_tc_destroy_ext_wp (Γ : Env)
    (hClr : Γ.Has "lk_tc_clear_err" lkTcClearErrExtSpec)
    (hLcD : Γ.Has "lk_lctx_destroy" lkLctxDestroyExtSpec) :
    ∀ xs m Q X, lkTcDestroyExtSpec xs m Q X → Func.wp Γ lk_tc_destroy.body xs m Q X := by
  dsimp [lk_tc_destroy]; rintro ⟨tc, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_destroy_body; dsimp only [lkTcDestroyExtSpec] at h
  refine wp_call_m hClr lkTcClearErrExtSpec_mono h fun () m1 ⟨st, rt, R1, hm1, hd⟩ => ?_
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hLcD lkLctxDestroyExtSpec_mono hd fun () m2 ⟨ol, oh, R2, hm2, hk⟩ => ?_
    sym => fsteps; ftactic => framecalc

theorem sfL2_has_tc_destroy_ext {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor + stepCost ≤ k) (hsc : 2 * stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_destroy" lkTcDestroyExtSpec :=
  fun xs m Q X hs =>
    api.hstep Γ₀ k lk_tc_destroy
      (mem_l2_of_state_tc (by simp [lkTcStateSrc_fns]) rfl rfl)
      (by omega) (by omega) hmb xs m Q X
      (lk_tc_destroy_ext_wp _
        (sfL2_has_tc_clear_err_ext api hL1 hnd (by omega) (by omega) (by omega))
        (sfL2_has_l1_d2 api hL1 (by decide) (by decide)
          (sfCanonΓL1_has_lctx_destroy_ext ro hnd) (k - stepCost)) xs m Q X hs)

/-! ## 3. Stage-3a & Stage-3b Lifters (`sfCanonΓ3aPre`, `sfCanonΓ3a`, `sfCanonΓ3bPre`) -/

theorem sfTcInitSpec_mono : SpecMono sfTcInitSpec := by
  rintro ⟨tc, st, saf, mrd, fl, hks, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, R, hm, hk⟩ hi
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, R, hm,
    fun m' hm' => hi _ _ (hk m' hm')⟩

theorem sfCanonΓ3aPre_has_tc_err_to_ad_err_full {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _ ([] ++ lk_sf_tc_err_to_ad_err ::
    [lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc,
     lk_sf_free_tc, lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort,
     lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq])).Has
    "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree_tc modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs => lk_sf_tc_err_to_ad_err_wp _ xs m Q _ hs

theorem sfCanonΓ3aPre_has_ind_err_to_ad_err_full {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ind_err_to_ad_err" lkSfIndErrToAdErrSpec := by
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _ ([lk_sf_tc_err_to_ad_err] ++ lk_sf_ind_err_to_ad_err ::
    [lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc, lk_sf_ind_whnf,
     lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type,
     lk_sf_ind_is_def_eq])).Has "lk_sf_ind_err_to_ad_err" lkSfIndErrToAdErrSpec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree_tc modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs => lk_sf_ind_err_to_ad_err_wp _ xs m Q _ hs

theorem sfCanonΓ3aPre_has_resolve_ind_err_full {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec := by
  have hMap : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err]).Has
      "lk_sf_ind_err_to_ad_err" lkSfIndErrToAdErrSpec := by
    change (foldFnEnv ro sfBotCodeSpec _ ([lk_sf_tc_err_to_ad_err] ++ lk_sf_ind_err_to_ad_err ::
      [])).Has "lk_sf_ind_err_to_ad_err" lkSfIndErrToAdErrSpec
    refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree_tc modeV ro) (by decide) ?_
      (fun _ _ _ _ _ h => h)
    exact fun xs m Q hs => lk_sf_ind_err_to_ad_err_wp _ xs m Q _ hs
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _
    ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err] ++ lk_sf_resolve_ind_err ::
     [lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc, lk_sf_ind_whnf, lk_sf_ind_infer,
      lk_sf_ind_check, lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq])).Has
    "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec
  refine foldFnEnv_has_of_wpRoInd_split (sfCanonΓ2_xFree_tc modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs => lk_sf_resolve_ind_err_wp ro _ sfBotCodeSpec hMap xs m Q _ hs

theorem sfCanonΓ3aPre_has_sync_ctx_env_ext {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) := by
  let pre := [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err]
  have hClr : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_state_clear_caches" ∉ pre.map Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (mem_l2_of_state_tc (f := lk_tc_state_clear_caches)
        (by simp [lkTcStateSrc_fns]) rfl rfl)
      (sfL2_has_tc_state_clear_caches_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc
        (Nat.le_refl _) xs m Q (fun _ _ _ _ => False)
        (lkTcStateClearCachesExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h)))
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _ (pre ++ lk_sf_sync_ctx_env ::
    [lk_sf_alloc_tc, lk_sf_free_tc, lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check,
     lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq])).Has
    "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree_tc modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs => lk_sf_sync_ctx_env_wp _ lkTcStateClearCachesExtSpec_mono hClr xs m Q _ hs

/-- Complete OOM + cache-clearing `lk_sf_alloc_tc` spec over `lkTcStateClearCachesExtSpec` +
`c0MheapMallocSpec` + `sfTcInitSpec`. -/
abbrev lkSfAllocTcExtSpec : Spec [i64, i64, i64, i32] [i64] :=
  lkSfAllocTcSpec (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) c0MheapMallocSpec sfTcInitSpec

theorem lkSfAllocTcExtSpec_mono : SpecMono lkSfAllocTcExtSpec :=
  lkSfAllocTcSpec_mono (lkSfSyncCtxEnvSpec_mono lkTcStateClearCachesExtSpec_mono)
    c0MheapMallocSpec_mono sfTcInitSpec_mono

theorem sfCanonΓ3aPre_has_alloc_tc_ext {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_alloc_tc" lkSfAllocTcExtSpec := by
  let pre0 := [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err]
  let pre := pre0 ++ [lk_sf_sync_ctx_env]
  have hClr : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre0).Has
      "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_state_clear_caches" ∉ pre0.map Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (mem_l2_of_state_tc (f := lk_tc_state_clear_caches)
        (by simp [lkTcStateSrc_fns]) rfl rfl)
      (sfL2_has_tc_state_clear_caches_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc
        (Nat.le_refl _) xs m Q (fun _ _ _ _ => False)
        (lkTcStateClearCachesExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h)))
  have hSync : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) := by
    change (foldFnEnv ro sfBotCodeSpec _ (pre0 ++ lk_sf_sync_ctx_env :: [])).Has
      "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
    refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree_tc modeV ro) (by decide) ?_
      (fun _ _ _ _ _ h => h)
    exact fun xs m Q hs =>
      lk_sf_sync_ctx_env_wp _ lkTcStateClearCachesExtSpec_mono hClr xs m Q _ hs
  have hMal : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "c0_mheap_malloc" c0MheapMallocSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "c0_mheap_malloc" ∉ pre.map Fn.name)]
    exact sfCanonΓ2_xFree_tc modeV ro _ _ _ xs m Q X _
      (sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ xs m Q X
        (sfCanonΓL1_has_mheap_malloc ro hndRt xs m Q X hs))
  have hInc : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_inc" lkIncSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_inc" ∉ pre.map Fn.name)]
    exact sfCanonΓ2_xFree_tc modeV ro _ _ _ xs m Q X _
      (sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ xs m Q X
        (sfCanonΓL1_has_inc ro hndRt xs m Q X hs))
  have hTcI : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_tc_init" sfTcInitSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_init" ∉ pre.map Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (mem_l2_of_state_tc (f := lk_tc_init) (by simp [lkTcStateSrc_fns]) rfl rfl)
      (sfL2_has_tc_init api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc (Nat.le_refl _)
        xs m Q (fun _ _ _ _ => False) (sfTcInitSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h)))
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _ (pre ++ lk_sf_alloc_tc ::
    [lk_sf_free_tc, lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort,
     lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq])).Has "lk_sf_alloc_tc" lkSfAllocTcExtSpec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree_tc modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs =>
    lk_sf_alloc_tc_wp _ (lkSfSyncCtxEnvSpec_mono lkTcStateClearCachesExtSpec_mono)
      c0MheapMallocSpec_mono sfTcInitSpec_mono hSync hMal hTcI hInc xs m Q _ hs

/-- Complete full-freeing `lk_sf_free_tc` spec over `lkTcDestroyExtSpec` + `c0MheapFreeSpec`. -/
abbrev lkSfFreeTcExtSpec : Spec [i64] [] :=
  lkSfFreeTcSpec lkTcDestroyExtSpec c0MheapFreeSpec

theorem lkSfFreeTcExtSpec_mono : SpecMono lkSfFreeTcExtSpec :=
  lkSfFreeTcSpec_mono lkTcDestroyExtSpec_mono c0MheapFreeSpec_mono

theorem sfCanonΓ3aPre_has_free_tc_ext {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_free_tc" lkSfFreeTcExtSpec := by
  let pre := [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err,
    lk_sf_sync_ctx_env, lk_sf_alloc_tc]
  have hFr : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "c0_mheap_free" c0MheapFreeSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "c0_mheap_free" ∉ pre.map Fn.name)]
    exact sfCanonΓ2_xFree_tc modeV ro _ _ _ xs m Q X _
      (sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ xs m Q X
        (sfCanonΓL1_has_mheap_free ro hndRt xs m Q X hs))
  have hTcD : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_tc_destroy" lkTcDestroyExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_destroy" ∉ pre.map Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (mem_l2_of_state_tc (f := lk_tc_destroy) (by simp [lkTcStateSrc_fns]) rfl rfl)
      (sfL2_has_tc_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc
        (Nat.le_refl _) xs m Q (fun _ _ _ _ => False)
        (lkTcDestroyExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h)))
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _ (pre ++ lk_sf_free_tc ::
    [lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort,
     lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq])).Has "lk_sf_free_tc" lkSfFreeTcExtSpec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree_tc modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs =>
    lk_sf_free_tc_wp _ lkTcDestroyExtSpec_mono c0MheapFreeSpec_mono hTcD hFr xs m Q _ hs

/-- The exact Stage-3a environment immediately after `lkInd_fns ++ lkIndNested_fns` (holding
`lk_env_add_inductive`, right before `lk_sf_ad_add_inductive_run` & `lk_sf_ad_add_inductive`). -/
abbrev sfCanonΓ3aIndPre (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) : Env :=
  foldFnEnv ro
    (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    (lkInd_fns ++ lkIndNested_fns)

theorem lkSfAdAddInductiveRunSpec_mono {ro : RoState}
    {S_stDest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hSd : SpecMono S_stDest) (hFr : SpecMono S_free) (hAi : SpecMono S_addInd) :
    SpecMono (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd) := by
  rintro ⟨pa, is, ic, io, dc, oe, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨rt, pl, ev, pH, pM, pF, pW, pI, pC, pS, pT, pD, c0, c1, c2, c3, c4, c5,
     o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0, hk1⟩ hi
  refine ⟨rt, pl, ev, pH, pM, pF, pW, pI, pC, pS, pT, pD, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0, fun m1 hm1 => ?_⟩
  refine lkCps_mono hAi (hk1 m1 hm1) fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ => ⟨inE, Ri, hm2, ?_⟩
  refine lkCps_mono hSd hd2 fun () m3 h3 =>
    lkCps_mono hFr h3 fun () m4 h4 =>
    lkCps_mono hFr h4 fun () m5 h5 =>
    lkCps_mono hFr h5 fun () m6 h6 => ?_
  dsimp only [sfWriteOptU32] at h6 ⊢
  by_cases hoe : oe = 0#64
  · rw [ite_eq_left hoe] at h6 ⊢; exact hi _ _ h6
  · rw [ite_eq_right hoe] at h6 ⊢
    rcases h6 with ⟨old, Ro, hmo, hko⟩; exact ⟨old, Ro, hmo, fun m7 hm7 => hi _ _ (hko m7 hm7)⟩

theorem lkSfAdAddInductiveSpec_mono
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]}
    {S_run : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hSi : SpecMono S_stInit)
    (hRn : SpecMono S_run) :
    SpecMono (lkSfAdAddInductiveSpec S_mal S_free S_stInit S_run) := by
  rintro ⟨tc, rt, pl, ev, dc, oe, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  have wM : ∀ (v : BitVec 32) (mx : Mem 64) {K1 K2 : Mem 64 → Prop},
      (∀ m', K1 m' → K2 m') → sfWriteOptU32 oe v mx K1 → sfWriteOptU32 oe v mx K2 := by
    intro v mx K1 K2 hI hW
    dsimp only [sfWriteOptU32] at hW ⊢
    by_cases hoe : oe = 0#64
    · rw [ite_eq_left hoe] at hW ⊢; exact hI _ hW
    · rw [ite_eq_right hoe] at hW ⊢
      rcases hW with ⟨old, Ro, hmo, hko⟩; exact ⟨old, Ro, hmo, fun m' hm' => hI _ (hko m' hm')⟩
  dsimp only [lkSfAdAddInductiveSpec] at h ⊢
  by_cases hbad : tc = 0#64 ∨ rt = 0#64 ∨ ev = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact wM 13#32 m (fun _ hq => hi _ _ hq) h
  · rw [ite_eq_right hbad] at h ⊢
    refine lkCps_mono hMa h fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_
    by_cases hst : stRaw = 0#64
    · rw [ite_eq_left hst] at h1 ⊢; exact wM 15#32 m1 (fun _ hq => hi _ _ hq) h1
    · rw [ite_eq_right hst] at h1 ⊢
      refine lkCps_mono hMa h1 fun ⟨ctxRaw, ⟨⟩⟩ m2 h2 => ?_
      by_cases hcx : ctxRaw = 0#64
      · rw [ite_eq_left hcx] at h2 ⊢
        exact lkCps_mono hFr h2 fun () m3 h3 => wM 15#32 m3 (fun _ hq => hi _ _ hq) h3
      · rw [ite_eq_right hcx] at h2 ⊢
        refine lkCps_mono hMa h2 fun ⟨opsRaw, ⟨⟩⟩ m3 h3 => ?_
        by_cases hop : opsRaw = 0#64
        · rw [ite_eq_left hop] at h3 ⊢
          exact lkCps_mono hFr h3 fun () m4 h4 =>
            lkCps_mono hFr h4 fun () m5 h5 => wM 15#32 m5 (fun _ hq => hi _ _ hq) h5
        · rw [ite_eq_right hop] at h3 ⊢
          refine lkCps_mono hSi h3 fun ⟨ok, ⟨⟩⟩ m4 h4 => ?_
          by_cases hok : ok = 0#32
          · rw [ite_eq_left hok] at h4 ⊢
            exact lkCps_mono hFr h4 fun () m5 h5 =>
              lkCps_mono hFr h5 fun () m6 h6 =>
              lkCps_mono hFr h6 fun () m7 h7 => wM 15#32 m7 (fun _ hq => hi _ _ hq) h7
          · rw [ite_eq_right hok] at h4 ⊢; exact lkCps_mono hRn h4 hi

/-- Lift real compiled `lk_sf_ad_add_inductive` (covering null-guard, ALL 4 OOM rollbacks,
`lkTcStateInitExtSpec`, `lkTcStateDestroyExtSpec`, 3x `c0MheapFreeSpec`, and `lkSfResolveIndErr`)
into `sfCanonΓ3a` and `sfCanonΓ3bPre` for ANY `SpecMono S_addInd` held by `sfCanonΓ3aIndPre`! -/
theorem sfCanonΓ3bPre_has_ad_add_inductive_ext {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]} (hAiM : SpecMono S_addInd)
    (hAddInd : (sfCanonΓ3aIndPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_env_add_inductive" S_addInd) :
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_add_inductive"
      (lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd)) := by
  let Ψi := sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
  let Γind := sfCanonΓ3aIndPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  have hStD : Γind.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec := fun xs m Q X hs => by
    dsimp only [Γind, sfCanonΓ3aIndPre]
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    unfold sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem
      (by decide : "lk_tc_state_destroy" ∉ lkSfIndHelperSrc_fns.map Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (mem_l2_of_state_tc (f := lk_tc_state_destroy)
        (by simp [lkTcStateSrc_fns]) rfl rfl)
      (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc
        (Nat.le_refl _) xs m Q (fun _ _ _ _ => False)
        (lkTcStateDestroyExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h)))
  have hFrInd : Γind.Has "c0_mheap_free" c0MheapFreeSpec := fun xs m Q X hs => by
    dsimp only [Γind, sfCanonΓ3aIndPre]
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    unfold sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem (by decide : "c0_mheap_free" ∉ lkSfIndHelperSrc_fns.map Fn.name)]
    exact sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ xs m Q _
      (sfCanonΓL1_has_mheap_free ro hndRt xs m Q _
        (c0MheapFreeSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h)))
  have hResInd : Γind.Has "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec := fun xs m Q X hs => by
    dsimp only [Γind, sfCanonΓ3aIndPre]
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_resolve_ind_err_full modeV ro xs m Q _ hs
  let S_run := lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd
  have hRunM : SpecMono S_run :=
    lkSfAdAddInductiveRunSpec_mono lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono hAiM
  have hRun : (foldFnEnv ro Ψi Γind [lk_sf_ad_add_inductive_run]).Has
      "lk_sf_ad_add_inductive_run" S_run := by
    change (foldFnEnv ro Ψi Γind ([] ++ lk_sf_ad_add_inductive_run :: [])).Has
      "lk_sf_ad_add_inductive_run" S_run
    refine foldFnEnv_has_of_wpRoInd_split (sfCanonΓ3aIndPre_xFree_tc modeV ro) (by decide) ?_
      (fun _ _ _ _ _ h => h)
    have hLift : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs}, SpecMono S → Γind.Has nm S →
        (foldFnEnv ro Ψi Γind []).Has nm S := by
      intro nm as bs S hM hH xs m Q X hs
      rw [foldFnEnv_eq_of_not_mem (by simp : nm ∉ ([] : List Fn).map Fn.name)]
      exact hH xs m Q _ (hM _ _ _ _ _ _ hs fun _ _ h => h)
    exact fun xs m Q hs => lk_sf_ad_add_inductive_run_wp ro _ Ψi
      lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono hAiM
      (hLift lkTcStateDestroyExtSpec_mono hStD) (hLift c0MheapFreeSpec_mono hFrInd)
      (hLift hAiM hAddInd) (hLift lkSfResolveIndErrSpec_mono hResInd) xs m Q _ hs
  have hMal2 : (foldFnEnv ro Ψi Γind [lk_sf_ad_add_inductive_run]).Has
      "c0_mheap_malloc" c0MheapMallocSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem
      (by decide : "c0_mheap_malloc" ∉ [lk_sf_ad_add_inductive_run].map Fn.name)]
    dsimp only [Γind, sfCanonΓ3aIndPre]
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    unfold sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem (by decide : "c0_mheap_malloc" ∉ lkSfIndHelperSrc_fns.map Fn.name)]
    exact sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ xs m Q _
      (sfCanonΓL1_has_mheap_malloc ro hndRt xs m Q _
        (c0MheapMallocSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h)))
  have hFr2 : (foldFnEnv ro Ψi Γind [lk_sf_ad_add_inductive_run]).Has
      "c0_mheap_free" c0MheapFreeSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem
      (by decide : "c0_mheap_free" ∉ [lk_sf_ad_add_inductive_run].map Fn.name)]
    exact hFrInd xs m Q _ (c0MheapFreeSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h))
  have hStI2 : (foldFnEnv ro Ψi Γind [lk_sf_ad_add_inductive_run]).Has
      "lk_tc_state_init" lkTcStateInitExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem
      (by decide : "lk_tc_state_init" ∉ [lk_sf_ad_add_inductive_run].map Fn.name)]
    dsimp only [Γind, sfCanonΓ3aIndPre]
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    unfold sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_state_init" ∉ lkSfIndHelperSrc_fns.map Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (mem_l2_of_state_tc (f := lk_tc_state_init)
        (by simp [lkTcStateSrc_fns]) rfl rfl)
      (sfL2_has_tc_state_init_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc
        (Nat.le_refl _) xs m Q (fun _ _ _ _ => False)
        (lkTcStateInitExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h)))
  have h3a : (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_add_inductive"
      (lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_run) := by
    unfold sfCanonΓ3a
    have hsplit : sf3aPostFns = (lkInd_fns ++ lkIndNested_fns) ++
        [lk_sf_ad_add_inductive_run, lk_sf_ad_add_inductive] := rfl
    rw [hsplit, foldFnEnv_append _ _ (sfCanonΓ3aPre_xFree_tc modeV ro)]
    change (foldFnEnv ro Ψi Γind ([lk_sf_ad_add_inductive_run] ++ lk_sf_ad_add_inductive :: [])).Has
      "lk_sf_ad_add_inductive" _
    refine foldFnEnv_has_of_wpRoInd_split (sfCanonΓ3aIndPre_xFree_tc modeV ro) (by decide) ?_
      (fun _ _ _ _ _ h => h)
    exact fun xs m Q hs => lk_sf_ad_add_inductive_wp ro _ Ψi
      c0MheapMallocSpec_mono c0MheapFreeSpec_mono lkTcStateInitExtSpec_mono hRunM
      hMal2 hFr2 hStI2 hRun xs m Q _ hs
  intro xs m Q X hs
  unfold sfCanonΓ3bPre
  rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_ad_add_inductive" ∉ lkSfAdCbSrc_fns.map Fn.name)]
  exact h3a xs m Q _ (lkSfAdAddInductiveSpec_mono c0MheapMallocSpec_mono c0MheapFreeSpec_mono
    lkTcStateInitExtSpec_mono hRunM _ _ _ _ _ _ hs (fun _ _ h => h))

/-- Lift a `sfCanonΓ3bPre` `Has` fact for `lk_sf_ad_add_inductive` into `sfAdCodeSpec` at
`ro.codeAddr "lk_sf_ad_add_inductive"`. -/
theorem sf3bAdCode_of_add_inductive {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) {p : BitVec 64}
    (haddr : ro.codeAddr "lk_sf_ad_add_inductive" = some p)
    {S : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hhas : (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_add_inductive" S)
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hs : S xs m Q X) :
    sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
      p [i64, i64, i64, i64, i64, i64] [i32] xs m Q X :=
  Or.inr (Or.inl ⟨rfl, rfl, haddr, hhas xs m Q X hs⟩)

theorem sfCanonΓ3bPre_has_ad_check_ext {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    {S_chk : Spec [i64, i64, i64] [i64]} (hChkM : SpecMono S_chk)
    (hChk : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_check" S_chk) :
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_check" (lkSfAdExprCbSpec lkSfAllocTcExtSpec S_chk lkSfFreeTcExtSpec 13#32) := by
  let pre : List Fn := []
  have hAlloc : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_alloc_tc" lkSfAllocTcExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_alloc_tc" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_alloc_tc_ext deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by omega)
      xs m Q _ (lkSfAllocTcExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h))
  have hFree : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_free_tc" lkSfFreeTcExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_free_tc" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_free_tc_ext deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      xs m Q _ (lkSfFreeTcExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h))
  have hMap : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_tc_err_to_ad_err" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_tc_err_to_ad_err_full modeV ro xs m Q _ hs
  have hOp : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_tc_check" S_chk := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_check" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl)),
        foldFnEnv_eq_of_not_mem (by decide : "lk_tc_check" ∉ lkSfIndHelperSrc_fns.map Fn.name)]
    exact hChk xs m Q _ (hChkM _ _ _ _ _ _ hs (fun _ _ h => h))
  unfold sfCanonΓ3bPre
  change (foldFnEnv ro sfBotCodeSpec _ (pre ++ lk_sf_ad_check ::
    [lk_sf_ad_ensure_sort, lk_sf_ad_is_prop, lk_sf_ad_is_def_eq])).Has
    "lk_sf_ad_check" _
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ3a_xFree_tc modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs => lk_sf_ad_check_wp _ lkSfAllocTcExtSpec_mono hChkM lkSfFreeTcExtSpec_mono
    hAlloc hOp hMap hFree xs m Q _ hs

theorem sfCanonΓ3bPre_has_ad_ensure_sort_ext {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    {S_es : Spec [i64, i64, i64] [i64]} (hEsM : SpecMono S_es)
    (hEs : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_ensure_sort" S_es) :
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_ensure_sort" (lkSfAdExprCbSpec lkSfAllocTcExtSpec S_es lkSfFreeTcExtSpec 7#32) := by
  let pre := [lk_sf_ad_check]
  have hAlloc : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_alloc_tc" lkSfAllocTcExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_alloc_tc" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_alloc_tc_ext deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by omega)
      xs m Q _ (lkSfAllocTcExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h))
  have hFree : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_free_tc" lkSfFreeTcExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_free_tc" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_free_tc_ext deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      xs m Q _ (lkSfFreeTcExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h))
  have hMap : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_tc_err_to_ad_err" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_tc_err_to_ad_err_full modeV ro xs m Q _ hs
  have hOp : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_tc_ensure_sort" S_es := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_ensure_sort" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl)),
        foldFnEnv_eq_of_not_mem
          (by decide : "lk_tc_ensure_sort" ∉ lkSfIndHelperSrc_fns.map Fn.name)]
    exact hEs xs m Q _ (hEsM _ _ _ _ _ _ hs (fun _ _ h => h))
  unfold sfCanonΓ3bPre
  change (foldFnEnv ro sfBotCodeSpec _ (pre ++ lk_sf_ad_ensure_sort ::
    [lk_sf_ad_is_prop, lk_sf_ad_is_def_eq])).Has "lk_sf_ad_ensure_sort" _
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ3a_xFree_tc modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs => lk_sf_ad_ensure_sort_wp _ lkSfAllocTcExtSpec_mono hEsM
    lkSfFreeTcExtSpec_mono hAlloc hOp hMap hFree xs m Q _ hs

theorem sfCanonΓ3bPre_has_ad_is_prop_ext {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    {S_ip : Spec [i64, i64] [i32]} (hIpM : SpecMono S_ip)
    (hIp : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_is_prop" S_ip) :
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_is_prop" (lkSfAdIsPropSpec lkSfAllocTcExtSpec S_ip lkSfFreeTcExtSpec) := by
  let pre := [lk_sf_ad_check, lk_sf_ad_ensure_sort]
  have hAlloc : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_alloc_tc" lkSfAllocTcExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_alloc_tc" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_alloc_tc_ext deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by omega)
      xs m Q _ (lkSfAllocTcExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h))
  have hFree : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_free_tc" lkSfFreeTcExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_free_tc" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_free_tc_ext deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      xs m Q _ (lkSfFreeTcExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h))
  have hMap : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_tc_err_to_ad_err" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_tc_err_to_ad_err_full modeV ro xs m Q _ hs
  have hOp : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_tc_is_prop" S_ip := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_is_prop" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl)),
        foldFnEnv_eq_of_not_mem (by decide : "lk_tc_is_prop" ∉ lkSfIndHelperSrc_fns.map Fn.name)]
    exact hIp xs m Q _ (hIpM _ _ _ _ _ _ hs (fun _ _ h => h))
  unfold sfCanonΓ3bPre
  change (foldFnEnv ro sfBotCodeSpec _ (pre ++ lk_sf_ad_is_prop :: [lk_sf_ad_is_def_eq])).Has
    "lk_sf_ad_is_prop" _
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ3a_xFree_tc modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs => lk_sf_ad_is_prop_wp _ lkSfAllocTcExtSpec_mono hIpM
    lkSfFreeTcExtSpec_mono hAlloc hOp hMap hFree xs m Q _ hs

theorem sfCanonΓ3bPre_has_ad_is_def_eq_ext {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    {S_deq : Spec [i64, i64, i64] [i32]} (hDeqM : SpecMono S_deq)
    (hDeq : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_is_def_eq" S_deq) :
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_is_def_eq" (lkSfAdIsDefEqSpec lkSfAllocTcExtSpec S_deq lkSfFreeTcExtSpec) := by
  let pre := [lk_sf_ad_check, lk_sf_ad_ensure_sort, lk_sf_ad_is_prop]
  have hAlloc : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_alloc_tc" lkSfAllocTcExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_alloc_tc" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_alloc_tc_ext deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by omega)
      xs m Q _ (lkSfAllocTcExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h))
  have hFree : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_free_tc" lkSfFreeTcExtSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_free_tc" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_free_tc_ext deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      xs m Q _ (lkSfFreeTcExtSpec_mono _ _ _ _ _ _ hs (fun _ _ h => h))
  have hMap : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_tc_err_to_ad_err" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl))]
    exact sfCanonΓ3aPre_has_tc_err_to_ad_err_full modeV ro xs m Q _ hs
  have hOp : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_tc_is_def_eq" S_deq := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_is_def_eq" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_tc (by t_kernel_rfl)),
        foldFnEnv_eq_of_not_mem (by decide : "lk_tc_is_def_eq" ∉ lkSfIndHelperSrc_fns.map Fn.name)]
    exact hDeq xs m Q _ (hDeqM _ _ _ _ _ _ hs (fun _ _ h => h))
  unfold sfCanonΓ3bPre
  change (foldFnEnv ro sfBotCodeSpec _ (pre ++ lk_sf_ad_is_def_eq :: [])).Has
    "lk_sf_ad_is_def_eq" _
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ3a_xFree_tc modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs => lk_sf_ad_is_def_eq_wp _ lkSfAllocTcExtSpec_mono hDeqM
    lkSfFreeTcExtSpec_mono hAlloc hOp hMap hFree xs m Q _ hs

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkExprMapClearReachLoop
#assert_std3 lkExprMapClearReachSpec
#assert_std3 lkExprMapClearReachLoop_mono
#assert_std3 lkExprMapClearReachSpec_mono
#assert_std3 lk_expr_map_clear_reach_wp
#assert_std3 sfCanonΓL1_has_expr_map_clear_ext
#assert_std3 lkExprPsetClearReachLoop
#assert_std3 lkExprPsetClearReachSpec
#assert_std3 lkExprPsetClearReachLoop_mono
#assert_std3 lkExprPsetClearReachSpec_mono
#assert_std3 lk_expr_pset_clear_reach_wp
#assert_std3 sfCanonΓL1_has_expr_pset_clear_ext
#assert_std3 lkLctxDestroyExtSpec
#assert_std3 lkLctxDestroyExtSpec_mono
#assert_std3 lk_lctx_destroy_ext_wp
#assert_std3 sfCanonΓL1_has_lctx_destroy_ext
#assert_std3 lkTcStateClearCachesExtSpec
#assert_std3 lkTcStateClearCachesExtSpec_mono
#assert_std3 lk_tc_state_clear_caches_ext_wp
#assert_std3 sfL2_has_tc_state_clear_caches_ext
#assert_std3 lkTcClearErrExtSpec
#assert_std3 lkTcClearErrExtSpec_mono
#assert_std3 lk_tc_clear_err_ext_wp
#assert_std3 sfL2_has_tc_clear_err_ext
#assert_std3 lkTcDestroyExtSpec
#assert_std3 lkTcDestroyExtSpec_mono
#assert_std3 lk_tc_destroy_ext_wp
#assert_std3 sfL2_has_tc_destroy_ext
#assert_std3 sfTcInitSpec_mono
#assert_std3 sfCanonΓ3aPre_has_tc_err_to_ad_err_full
#assert_std3 sfCanonΓ3aPre_has_ind_err_to_ad_err_full
#assert_std3 sfCanonΓ3aPre_has_resolve_ind_err_full
#assert_std3 sfCanonΓ3aPre_has_sync_ctx_env_ext
#assert_std3 lkSfAllocTcExtSpec
#assert_std3 lkSfAllocTcExtSpec_mono
#assert_std3 sfCanonΓ3aPre_has_alloc_tc_ext
#assert_std3 lkSfFreeTcExtSpec
#assert_std3 lkSfFreeTcExtSpec_mono
#assert_std3 sfCanonΓ3aPre_has_free_tc_ext
#assert_std3 sfCanonΓ3aIndPre
#assert_std3 lkSfAdAddInductiveRunSpec_mono
#assert_std3 lkSfAdAddInductiveSpec_mono
#assert_std3 sfCanonΓ3bPre_has_ad_add_inductive_ext
#assert_std3 sf3bAdCode_of_add_inductive
#assert_std3 sfCanonΓ3bPre_has_ad_check_ext
#assert_std3 sfCanonΓ3bPre_has_ad_ensure_sort_ext
#assert_std3 sfCanonΓ3bPre_has_ad_is_prop_ext
#assert_std3 sfCanonΓ3bPre_has_ad_is_def_eq_ext

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTcBase
