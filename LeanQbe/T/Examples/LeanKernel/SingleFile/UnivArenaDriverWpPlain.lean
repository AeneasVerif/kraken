/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mock Plain SingleFile Arena Driver WPs & Concrete Witness (`UnivArenaDriverWpPlain`)

Architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`/`axiom`/`unsafe`/`maxHeartbeats`,
`<= std3`, `100%` `#assert_std3`) Wave-D Track `SF-D2` Plain driver discharging
`lk_sf_check_arena_native` directly against compiled `lkSfFullMod` (`899` fns) + `SF-C1` + `SF-3b`
+ `SF-3a`, eliminating `hRun`, `hFileHeap`, `hTcSt`, `hRtInitFile`, `hAddRegFile`, `hMalAbPres`,
`hDecC`, and `hFileBuf0`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt Core.Name Core.ExprMap Core.Spec Core.ProofsTwoZone
open Core.ProofsNameLevel Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.EngineWpState
open Decode Kernel Wp Wp2 ByteSemBridge FullWpCanon FullWpEmbed FullWpPlain FullWpBadHdr
open FullWpL1Env FullWpL1Env2 FullWpL1Check FullWpL1Dec FullWpL2Api FullWpL2Plain FullWpL3Plain
open FullWpDefP0Helpers FullWpDefP0 FullWpTop UnivDecodeSpec UnivDecodeHelpersWp
open UnivDecodeHelpersWp2 UnivDecodeHelpersWp6 UnivDecodeHelpersWp7 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivAddDeclIndWpBase UnivAddDeclIndWp UnivTcCicEnvWpZoneEx UnivArenaDriverWpBase
open UnivHeapDen hiding LkHeapDen
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaDriverWpPlain leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

private theorem list_sublist_of_filter_eq_p {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist
private theorem lkDecExtCoreSpec_mono_p : SpecMono lkDecExtCoreSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ h hi => lkDecExtCoreSpec_mono h hi
private theorem tcStateInit_mem_l2_p : lk_tc_state_init ∈ lkSfTcEngineSccMod.fns :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_init, List.mem_filter.mpr
    ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)
private theorem tcStateDestroy_mem_l2_p : lk_tc_state_destroy ∈ lkSfTcEngineSccMod.fns :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_destroy, List.mem_filter.mpr
    ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)

/-! ## 1. Full-Freeing `LkTcState` Teardown over `lkDecExtCoreSpec` & L1/L2 Lifters -/

/-- Full-freeing `lk_ngen_destroy(rt, ng)` spec backed by `lkDecExtCoreSpec` (`lkDecCoreSpec ∨
lkDecExtUncondSpec`), freeing `rc = 1` `"_kernel_fresh"` even with live caller `ext` buffers! -/
@[expose] def lkNgenDestroyExtSpec : Spec [i64, i64] [] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (pfx idx : BitVec 64) (R : Mem 64 → Prop),
      (lkNameGenMem ng pfx idx ⋆ R) m ∧
      ∀ m1, (lkNameGenMem ng 1#64 0#64 ⋆ R) m1 →
        lkDecExtCoreSpec (rt, pfx, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

theorem lkNgenDestroyExtSpec_mono : SpecMono lkNgenDestroyExtSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨p, i, R, hm, hk⟩ hi
  exact ⟨p, i, R, hm, fun m1 hm1 => lkDecExtCoreSpec_mono (hk m1 hm1) fun _ m2 hq => hi () m2 hq⟩

theorem lk_ngen_destroy_ext_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, lkNgenDestroyExtSpec xs m Q X → Func.wp Γ lk_ngen_destroy.body xs m Q X := by
  dsimp [lk_ngen_destroy]; rintro ⟨_, _, ⟨⟩⟩ _ _ _ ⟨_, _, _, hm, hk⟩
  unfold lkNameGenMem at hm; unfold Func.wp lk_ngen_destroy_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    exact lkDecExtCoreSpec_mono (hk _ (by unfold lkNameGenMem; framecalc)) fun _ _ hq => by
      sym => fsteps

/-- Full-freeing `lk_expr_map_clear` loop spec over `lkDecExtCoreSpec`. -/
@[expose] def lkExprMapClearExtLoop (rt es : BitVec 64) :
    Nat → List LkExprMapSlot → (Mem 64 → Prop) → Mem 64 → Prop
  | _, [], K, m => K m
  | i, s :: rest, K, m =>
    (∃ R, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R) m) ∧
    if s.st = 1#32 then
      lkCps lkDecExtCoreSpec (rt, s.key, ()) (fun _ m1 =>
        (∃ R1, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R1) m1) ∧
        lkCps lkDecExtCoreSpec (rt, s.val, ()) (fun _ m2 =>
          ∃ R2, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R2) m2 ∧
            ∀ m3, (LkExprMapSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R2) m3 →
              lkExprMapClearExtLoop rt es (i + 1) rest K m3) m1) m
    else lkExprMapClearExtLoop rt es (i + 1) rest K m

/-- Full-freeing `lk_expr_map_clear` spec over `lkDecExtCoreSpec`. -/
@[expose] def lkExprMapClearExtSpec : Spec [i64, i64] [] :=
  fun (rt, mp, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      (lkExprMapMem mp es cap len ⋆ R) m ∧
      if es = 0#64 then ∀ m', (lkExprMapMem mp 0#64 cap 0#64 ⋆ R) m' → Q () m'
      else ∃ slots : List LkExprMapSlot,
        slots.length = cap.toNat ∧ cap.toNat * 24 < 2 ^ 64 ∧
        lkExprMapClearExtLoop rt es 0 slots (fun m1 =>
          ∃ (oldLen : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (mp + 16#64) oldLen ⋆ R1) m1 ∧
            ∀ m2, (cell64 (mp + 16#64) 0#64 ⋆ R1) m2 → Q () m2) m

/-- Full-freeing `lk_expr_map_destroy` spec over `lkDecExtCoreSpec` + `c0MheapFreeSpec`. -/
@[expose] def lkExprMapDestroyExtSpec : Spec [i64, i64] [] :=
  fun (rt, mp, ()) m Q _ =>
    lkCps lkExprMapClearExtSpec (rt, mp, ()) (fun () m1 =>
      ∃ (es cap len : BitVec 64) (R1 : Mem 64 → Prop),
        (lkExprMapMem mp es cap len ⋆ R1) m1 ∧
        if es = 0#64 then ∀ m2, (lkExprMapMem mp 0#64 0#64 0#64 ⋆ R1) m2 → Q () m2
        else lkCps c0MheapFreeSpec (rt, es, ()) (fun () m2 =>
          ∃ (e2 c2 l2 : BitVec 64) (R2 : Mem 64 → Prop),
            (lkExprMapMem mp e2 c2 l2 ⋆ R2) m2 ∧
            ∀ m3, (lkExprMapMem mp 0#64 0#64 0#64 ⋆ R2) m3 → Q () m3) m1) m

theorem lkExprMapClearExtLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprMapSlot} {m : Mem 64},
      lkExprMapClearExtLoop rt es i ss k1 m → lkExprMapClearExtLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecExtCoreSpec_mono_p hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecExtCoreSpec_mono_p hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprMapClearExtLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprMapClearExtLoop_mono hi hbr

theorem lkExprMapClearExtSpec_mono : SpecMono lkExprMapClearExtSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨es, cap, len, R, hm, hbr⟩ hi; refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m' hm' => hi _ _ (hbr m' hm')
  · rw [ite_eq_right he] at hbr ⊢; rcases hbr with ⟨sl, hsl, hfit, hlp⟩
    exact ⟨sl, hsl, hfit, lkExprMapClearExtLoop_mono
      (fun _ ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩) hlp⟩
theorem lkExprMapDestroyExtSpec_mono : SpecMono lkExprMapDestroyExtSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ h hi
  refine lkCps_mono lkExprMapClearExtSpec_mono h fun () _ ⟨es, cap, len, R1, hm1, hbr⟩ =>
    ⟨es, cap, len, R1, hm1, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m2 hm2 => hi _ _ (hbr m2 hm2)
  · rw [ite_eq_right he] at hbr ⊢
    exact lkCps_mono c0MheapFreeSpec_mono_d2 hbr fun () _ ⟨e2, c2, l2, R2, hm2, hk2⟩ =>
      ⟨e2, c2, l2, R2, hm2, fun m3 hm3 => hi _ _ (hk2 m3 hm3)⟩

private theorem bv64_mul_eq_p (i : BitVec 64) (c : Nat) (hc : c < 2 ^ 64)
    (hfit : i.toNat * c < 2 ^ 64) : i * BitVec.ofNat 64 c = BitVec.ofNat 64 (i.toNat * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hfit]

theorem lk_expr_map_clear_ext_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, lkExprMapClearExtSpec xs m Q X → Func.wp Γ lk_expr_map_clear.body xs m Q X := by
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
          (fun i m1 => lkExprMapClearExtLoop rt es i.toNat (slots.drop i.toNat) (fun m2 =>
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
          rw [List.drop_eq_getElem_cons (by omega)] at hInv; unfold lkExprMapClearExtLoop at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm24 := bv64_mul_eq_p i 24 (by decide) (by omega)
          rw [← hm24] at hmK; unfold LkExprMapSlot.atPtr at hmK
          by_cases h1 : (slots[i.toNat]'(by omega)).st = 1#32
          · rw [ite_eq_left h1] at hStep; sym => fsteps; ftactic =>
              refine wp_call_m hDec lkDecExtCoreSpec_mono_p hStep fun _ _ ⟨⟨R1, hm1⟩, hStep2⟩ => ?_
              rw [← hm24] at hm1; unfold LkExprMapSlot.atPtr at hm1; sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecExtCoreSpec_mono_p hStep2 fun _ _ ⟨R2, hm2, hk2⟩ => ?_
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

theorem lk_expr_map_destroy_ext_wp (Γ : Env)
    (hClr : Γ.Has "lk_expr_map_clear" lkExprMapClearExtSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkExprMapDestroyExtSpec xs m Q X → Func.wp Γ lk_expr_map_destroy.body xs m Q X := by
  dsimp [lk_expr_map_destroy]; rintro ⟨rt, mp, ⟨⟩⟩ m Q X hpre
  unfold Func.wp lk_expr_map_destroy_body; dsimp only [lkExprMapDestroyExtSpec] at hpre
  refine wp_call_m hClr lkExprMapClearExtSpec_mono hpre fun () m1 ⟨es, cap, len, R1, hm1, hbr⟩ => ?_
  unfold lkExprMapMem at hm1; by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; subst hes; sym => fsteps; ftactic => unfold lkExprMapMem; framecalc
  · rw [ite_eq_right hes] at hbr; sym => fsteps; ftactic =>
      refine wp_call_m hFree c0MheapFreeSpec_mono_d2 hbr fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ => ?_
      unfold lkExprMapMem at hm2; clear hm1 R1
      sym => fsteps; ftactic => unfold lkExprMapMem; framecalc

/-- Full-freeing `lk_expr_pset_clear` loop spec over `lkDecExtCoreSpec`. -/
@[expose] def lkExprPsetClearExtLoop (rt es : BitVec 64) :
    Nat → List LkExprPsetSlot → (Mem 64 → Prop) → Mem 64 → Prop
  | _, [], K, m => K m
  | i, s :: rest, K, m =>
    (∃ R, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R) m) ∧
    if s.st = 1#64 then
      lkCps lkDecExtCoreSpec (rt, s.a, ()) (fun _ m1 =>
        (∃ R1, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R1) m1) ∧
        lkCps lkDecExtCoreSpec (rt, s.b, ()) (fun _ m2 =>
          ∃ R2, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R2) m2 ∧
            ∀ m3, (LkExprPsetSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R2) m3 →
              lkExprPsetClearExtLoop rt es (i + 1) rest K m3) m1) m
    else lkExprPsetClearExtLoop rt es (i + 1) rest K m

/-- Full-freeing `lk_expr_pset_clear` spec over `lkDecExtCoreSpec`. -/
@[expose] def lkExprPsetClearExtSpec : Spec [i64, i64] [] :=
  fun (rt, sp, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      (lkExprPsetMem sp es cap len ⋆ R) m ∧
      if es = 0#64 then ∀ m', (lkExprPsetMem sp 0#64 cap 0#64 ⋆ R) m' → Q () m'
      else ∃ slots : List LkExprPsetSlot,
        slots.length = cap.toNat ∧ cap.toNat * 32 < 2 ^ 64 ∧
        lkExprPsetClearExtLoop rt es 0 slots (fun m1 =>
          ∃ (oldLen : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (sp + 16#64) oldLen ⋆ R1) m1 ∧
            ∀ m2, (cell64 (sp + 16#64) 0#64 ⋆ R1) m2 → Q () m2) m

/-- Full-freeing `lk_expr_pset_destroy` spec over `lkDecExtCoreSpec` + `c0MheapFreeSpec`. -/
@[expose] def lkExprPsetDestroyExtSpec : Spec [i64, i64] [] :=
  fun (rt, sp, ()) m Q _ =>
    lkCps lkExprPsetClearExtSpec (rt, sp, ()) (fun () m1 =>
      ∃ (es cap len : BitVec 64) (R1 : Mem 64 → Prop),
        (lkExprPsetMem sp es cap len ⋆ R1) m1 ∧
        if es = 0#64 then ∀ m2, (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ R1) m2 → Q () m2
        else lkCps c0MheapFreeSpec (rt, es, ()) (fun () m2 =>
          ∃ (e2 c2 l2 : BitVec 64) (R2 : Mem 64 → Prop),
            (lkExprPsetMem sp e2 c2 l2 ⋆ R2) m2 ∧
            ∀ m3, (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ R2) m3 → Q () m3) m1) m

theorem lkExprPsetClearExtLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprPsetSlot} {m : Mem 64},
      lkExprPsetClearExtLoop rt es i ss k1 m → lkExprPsetClearExtLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecExtCoreSpec_mono_p hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecExtCoreSpec_mono_p hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprPsetClearExtLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprPsetClearExtLoop_mono hi hbr

theorem lkExprPsetClearExtSpec_mono : SpecMono lkExprPsetClearExtSpec := by
  rintro ⟨rt, sp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ hi
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m' hm' => hi _ _ (hbr m' hm')
  · rw [ite_eq_right he] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, lkExprPsetClearExtLoop_mono
      (fun m1 ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩) hlp⟩

theorem lkExprPsetDestroyExtSpec_mono : SpecMono lkExprPsetDestroyExtSpec := by
  rintro ⟨rt, sp, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono lkExprPsetClearExtSpec_mono h fun () m1 ⟨es, cap, len, R1, hm1, hbr⟩ =>
    ⟨es, cap, len, R1, hm1, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m2 hm2 => hi _ _ (hbr m2 hm2)
  · rw [ite_eq_right he] at hbr ⊢
    exact lkCps_mono c0MheapFreeSpec_mono_d2 hbr fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ =>
      ⟨e2, c2, l2, R2, hm2, fun m3 hm3 => hi _ _ (hk2 m3 hm3)⟩

theorem lk_expr_pset_clear_ext_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, lkExprPsetClearExtSpec xs m Q X → Func.wp Γ lk_expr_pset_clear.body xs m Q X := by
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
          (fun i m1 => lkExprPsetClearExtLoop rt es i.toNat (slots.drop i.toNat) (fun m2 =>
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
          rw [List.drop_eq_getElem_cons (by omega)] at hInv; unfold lkExprPsetClearExtLoop at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm32 := bv64_mul_eq_p i 32 (by decide) (by omega)
          rw [← hm32] at hmK; unfold LkExprPsetSlot.atPtr at hmK
          by_cases h1 : (slots[i.toNat]'(by omega)).st = 1#64
          · rw [ite_eq_left h1] at hStep; sym => fsteps; ftactic =>
              refine wp_call_m hDec lkDecExtCoreSpec_mono_p hStep fun _ _ ⟨⟨R1, hm1⟩, hStep2⟩ => ?_
              rw [← hm32] at hm1; unfold LkExprPsetSlot.atPtr at hm1; sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecExtCoreSpec_mono_p hStep2 fun _ _ ⟨R2, hm2, hk2⟩ => ?_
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

theorem lk_expr_pset_destroy_ext_wp (Γ : Env)
    (hClr : Γ.Has "lk_expr_pset_clear" lkExprPsetClearExtSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkExprPsetDestroyExtSpec xs m Q X →
      Func.wp Γ lk_expr_pset_destroy.body xs m Q X := by
  dsimp [lk_expr_pset_destroy]; rintro ⟨rt, sp, ⟨⟩⟩ m Q X hpre
  unfold Func.wp lk_expr_pset_destroy_body; dsimp only [lkExprPsetDestroyExtSpec] at hpre
  refine wp_call_m hClr lkExprPsetClearExtSpec_mono hpre fun () m1 => ?_
  rintro ⟨es, cap, len, R1, hm1, hbr⟩
  unfold lkExprPsetMem at hm1; by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; subst hes
    sym => fsteps; ftactic => unfold lkExprPsetMem; framecalc
  · rw [ite_eq_right hes] at hbr; sym => fsteps; ftactic =>
      refine wp_call_m hFree c0MheapFreeSpec_mono_d2 hbr fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ => ?_
      unfold lkExprPsetMem at hm2; clear hm1 R1
      sym => fsteps; ftactic => unfold lkExprPsetMem; framecalc

/-- Parametric `lk_tc_state_destroy(st)` spec over `(S_ng, S_mp, S_ps)`. -/
@[expose] def lkTcStateDestroyGenSpec (S_ng S_mp S_ps : Spec [i64, i64] []) : Spec [i64] [] :=
  fun (st, ()) m Q _ =>
    ∃ (rt : BitVec 64) (R : Mem 64 → Prop),
      (cell64 st rt ⋆ R) m ∧
      lkCps S_ng (rt, st + 24#64, ()) (fun () =>
      lkCps S_mp (rt, st + 40#64, ()) (fun () =>
      lkCps S_mp (rt, st + 64#64, ()) (fun () =>
      lkCps S_mp (rt, st + 88#64, ()) (fun () =>
      lkCps S_mp (rt, st + 112#64, ()) (fun () =>
      lkCps S_mp (rt, st + 136#64, ()) (fun () =>
      lkCps S_ps (rt, st + 160#64, ()) (fun () =>
      lkCps S_ps (rt, st + 184#64, ()) (fun () m1 =>
        ∃ (oe ov : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (st + 16#64) oe ⋆ cell64 (st + 208#64) ov ⋆ R1) m1 ∧
          ∀ m2, (cell64 (st + 16#64) 0#64 ⋆ cell64 (st + 208#64) 0#64 ⋆ R1) m2 →
            Q () m2)))))))) m

theorem lkTcStateDestroyGenSpec_mono {S_ng S_mp S_ps : Spec [i64, i64] []}
    (hNg : SpecMono S_ng) (hMp : SpecMono S_mp) (hPs : SpecMono S_ps) :
    SpecMono (lkTcStateDestroyGenSpec S_ng S_mp S_ps) := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, h⟩ hi
  refine ⟨rt, R, hm,
    lkCps_mono hNg h fun () _ h => lkCps_mono hMp h fun () _ h =>
    lkCps_mono hMp h fun () _ h => lkCps_mono hMp h fun () _ h =>
    lkCps_mono hMp h fun () _ h => lkCps_mono hMp h fun () _ h =>
    lkCps_mono hPs h fun () _ h => lkCps_mono hPs h fun () m1 ⟨oe, ov, R1, hm1, hk1⟩ =>
      ⟨oe, ov, R1, hm1, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩⟩

theorem lk_tc_state_destroy_gen_wp (Γ : Env) {S_ng S_mp S_ps : Spec [i64, i64] []}
    (hNgM : SpecMono S_ng) (hMpM : SpecMono S_mp) (hPsM : SpecMono S_ps)
    (hNgD : Γ.Has "lk_ngen_destroy" S_ng) (hMapD : Γ.Has "lk_expr_map_destroy" S_mp)
    (hPsetD : Γ.Has "lk_expr_pset_destroy" S_ps) :
    ∀ xs m Q X, lkTcStateDestroyGenSpec S_ng S_mp S_ps xs m Q X →
      Func.wp Γ lk_tc_state_destroy.body xs m Q X := by
  dsimp [lk_tc_state_destroy]; rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, R, hm, h⟩
  unfold Func.wp lk_tc_state_destroy_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hNgD hNgM h fun () _ h => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hMapD hMpM h fun () _ h => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hMapD hMpM h fun () _ h => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hMapD hMpM h fun () _ h => ?_
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hMapD hMpM h fun () _ h => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hMapD hMpM h fun () _ h => ?_
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hPsetD hPsM h fun () _ h => ?_
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hPsetD hPsM h fun () _ ⟨oe, ov, R1, hm1, hk1⟩ => ?_
                  clear hm R; sym => fsteps; ftactic => framecalc

/-- **Full-Freeing `lk_tc_state_destroy(st)` Spec (`lkTcStateDestroyExtSpec`)**:
generalizes `lkTcStateDestroySpec` (`EngineWpState.lean:1487`) to `lkDecExtCoreSpec`! -/
@[expose] def lkTcStateDestroyExtSpec : Spec [i64] [] :=
  lkTcStateDestroyGenSpec lkNgenDestroyExtSpec lkExprMapDestroyExtSpec lkExprPsetDestroyExtSpec

theorem lkTcStateDestroyExtSpec_mono : SpecMono lkTcStateDestroyExtSpec :=
  lkTcStateDestroyGenSpec_mono lkNgenDestroyExtSpec_mono lkExprMapDestroyExtSpec_mono
    lkExprPsetDestroyExtSpec_mono
private theorem lk_dec_sub_core_p : List.Sublist [lk_dec] Core.Abstract.lkCoreFullMod.fns := by
  have hO : List.Sublist [lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_p (fun f => f.name == "lk_dec") rfl
  have hC := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  simpa [List.append_nil] using hC
private theorem c0_mheap_free_sub_core_p :
    List.Sublist [c0_mheap_free] Core.Abstract.lkCoreFullMod.fns := by
  have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_p (fun f => f.name == "c0_mheap_free") rfl
  have hC := lkCore_sub_of_parts hM (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  simpa [List.append_nil] using hC

theorem sfCanonΓL1_has_ngen_destroy_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_destroy" lkNgenDestroyExtSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_ngen_destroy)
    (lkLocalCtx_sub_rtCoreEnv_d2 lk_dec_sub_core_p
      (list_sublist_of_filter_eq_p (fun f => f.name == "lk_ngen_destroy") rfl))
    (by t_kernel_rfl) lk_ngen_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ngen_destroy_ext_wp _ (sfCanonΓL1_has_dec_ext_core ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_expr_map_destroy_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_destroy" lkExprMapDestroyExtSpec := by
  have hClr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_clear" lkExprMapClearExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_expr_map_clear)
      (lkExprMap_sub_rtCoreEnv_d2 lk_dec_sub_core_p
        (list_sublist_of_filter_eq_p (fun f => f.name == "lk_expr_map_clear") rfl))
      (by t_kernel_rfl) lk_expr_map_clear_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_expr_map_clear_ext_wp _ (sfCanonΓL1_has_dec_ext_core ro hnd) xs m Q _ hs)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_expr_map_clear])
    (f := lk_expr_map_destroy)
    (lkExprMap_sub_rtCoreEnv_d2 (fs := [c0_mheap_free])
      (em := [lk_expr_map_clear, lk_expr_map_destroy]) c0_mheap_free_sub_core_p
      (list_sublist_of_filter_eq_p (fun f =>
        f.name == "lk_expr_map_clear" || f.name == "lk_expr_map_destroy") rfl))
    (by t_kernel_rfl) lk_expr_map_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_expr_map_destroy_ext_wp _ hClr (sfCanonΓL1_has_mheap_free ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_expr_pset_destroy_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_destroy" lkExprPsetDestroyExtSpec := by
  have hClr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_clear" lkExprPsetClearExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_expr_pset_clear)
      (lkExprMap_sub_rtCoreEnv_d2 lk_dec_sub_core_p
        (list_sublist_of_filter_eq_p (fun f => f.name == "lk_expr_pset_clear") rfl))
      (by t_kernel_rfl) lk_expr_pset_clear_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs =>
        lk_expr_pset_clear_ext_wp _ (sfCanonΓL1_has_dec_ext_core ro hnd) xs m Q _ hs)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_expr_pset_clear])
    (f := lk_expr_pset_destroy)
    (lkExprMap_sub_rtCoreEnv_d2 (fs := [c0_mheap_free])
      (em := [lk_expr_pset_clear, lk_expr_pset_destroy]) c0_mheap_free_sub_core_p
      (list_sublist_of_filter_eq_p (fun f =>
        f.name == "lk_expr_pset_clear" || f.name == "lk_expr_pset_destroy") rfl))
    (by t_kernel_rfl) lk_expr_pset_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_expr_pset_destroy_ext_wp _ hClr (sfCanonΓL1_has_mheap_free ro hnd) xs m Q _ hs)

theorem sfL2_has_tc_state_destroy_gen_d2 {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB)
    {S_ng S_mp S_ps : Spec [i64, i64] []}
    (hNgM : SpecMono S_ng) (hMpM : SpecMono S_mp) (hPsM : SpecMono S_ps)
    (hNg : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_destroy" S_ng)
    (hMp : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_destroy" S_mp)
    (hPs : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_destroy" S_ps) :
    (semAt Γ₀ k).Has "lk_tc_state_destroy" (lkTcStateDestroyGenSpec S_ng S_mp S_ps) :=
  fun xs m Q X hs => api.hstep Γ₀ k lk_tc_state_destroy tcStateDestroy_mem_l2_p hfl hsc hmb xs m Q X
    (lk_tc_state_destroy_gen_wp _ hNgM hMpM hPsM
      (sfL2_has_l1_d2 api hL1 (by decide) (by decide) hNg (k - stepCost))
      (sfL2_has_l1_d2 api hL1 (by decide) (by decide) hMp (k - stepCost))
      (sfL2_has_l1_d2 api hL1 (by decide) (by decide) hPs (k - stepCost)) xs m Q X hs)

theorem sfL2_has_tc_state_destroy_ext {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec :=
  sfL2_has_tc_state_destroy_gen_d2 api hL1 hfl hsc hmb lkNgenDestroyExtSpec_mono
    lkExprMapDestroyExtSpec_mono lkExprPsetDestroyExtSpec_mono
    (sfCanonΓL1_has_ngen_destroy_ext ro hnd) (sfCanonΓL1_has_expr_map_destroy_ext ro hnd)
    (sfCanonΓL1_has_expr_pset_destroy_ext ro hnd)

theorem sfL2_has_tc_state_destroy_real {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_destroy" lkTcStateDestroySpec := by
  have hExt := sfL2_has_tc_state_destroy_ext api hL1 hnd hfl hsc hmb
  have hNgSub : ∀ xs m Q X, lkNgenDestroySpec xs m Q X → lkNgenDestroyExtSpec xs m Q X :=
    fun _ _ _ _ ⟨p, i, R, hm, hk⟩ => ⟨p, i, R, hm, fun m1 hm1 => Or.inl (hk m1 hm1)⟩
  have hMapL : ∀ rt es i ss K m, lkExprMapClearLoop rt es i ss K m →
      lkExprMapClearExtLoop rt es i ss K m := fun rt es i ss => by
    induction ss generalizing i with
    | nil => exact fun _ _ h => h
    | cons s _ ih =>
      intro K m ⟨hR, hbr⟩; refine ⟨hR, ?_⟩; by_cases h1 : s.st = 1#32
      · rw [ite_eq_left h1] at hbr ⊢
        exact Or.inl (lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, h2⟩ => ⟨hR1, Or.inl (lkDecCoreSpec_mono
          h2 fun _ _ ⟨R2, hm2, hk2⟩ => ⟨R2, hm2, fun m3 hm3 => ih (i + 1) _ m3 (hk2 m3 hm3)⟩)⟩)
      · rw [ite_eq_right h1] at hbr ⊢; exact ih (i + 1) _ m hbr
  have hPsetL : ∀ rt es i ss K m, lkExprPsetClearLoop rt es i ss K m →
      lkExprPsetClearExtLoop rt es i ss K m := fun rt es i ss => by
    induction ss generalizing i with
    | nil => exact fun _ _ h => h
    | cons s _ ih =>
      intro K m ⟨hR, hbr⟩; refine ⟨hR, ?_⟩; by_cases h1 : s.st = 1#64
      · rw [ite_eq_left h1] at hbr ⊢
        exact Or.inl (lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, h2⟩ => ⟨hR1, Or.inl (lkDecCoreSpec_mono
          h2 fun _ _ ⟨R2, hm2, hk2⟩ => ⟨R2, hm2, fun m3 hm3 => ih (i + 1) _ m3 (hk2 m3 hm3)⟩)⟩)
      · rw [ite_eq_right h1] at hbr ⊢; exact ih (i + 1) _ m hbr
  have hMapSub : ∀ xs m Q X, TypeChecker.EngineWpState.lkExprMapDestroySpec xs m Q X →
      lkExprMapDestroyExtSpec xs m Q X := by
    rintro ⟨rt, mp, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hm, hbr⟩; refine ⟨es, cap, len, R, hm, ?_⟩
    by_cases he : es = 0#64
    · rw [ite_eq_left he] at hbr ⊢; subst he; exact hbr
    · rw [ite_eq_right he] at hbr ⊢; rcases hbr with ⟨sl, hsl, hf, hl⟩
      exact ⟨sl, hsl, hf, hMapL _ _ 0 sl _ m hl⟩
  have hPsetSub : ∀ xs m Q X, TypeChecker.EngineWpState.lkExprPsetDestroySpec xs m Q X →
      lkExprPsetDestroyExtSpec xs m Q X := by
    rintro ⟨rt, sp, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hm, hbr⟩; refine ⟨es, cap, len, R, hm, ?_⟩
    by_cases he : es = 0#64
    · rw [ite_eq_left he] at hbr ⊢; subst he; exact hbr
    · rw [ite_eq_right he] at hbr ⊢; rcases hbr with ⟨sl, hsl, hf, hl⟩
      exact ⟨sl, hsl, hf, hPsetL _ _ 0 sl _ m hl⟩
  rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, R, hm, h⟩
  exact hExt (st, ()) m Q X ⟨rt, R, hm,
    lkCps_mono lkNgenDestroyExtSpec_mono (hNgSub _ _ _ _ h) fun () _ h =>
    lkCps_mono lkExprMapDestroyExtSpec_mono (hMapSub _ _ _ _ h) fun () _ h =>
    lkCps_mono lkExprMapDestroyExtSpec_mono (hMapSub _ _ _ _ h) fun () _ h =>
    lkCps_mono lkExprMapDestroyExtSpec_mono (hMapSub _ _ _ _ h) fun () _ h =>
    lkCps_mono lkExprMapDestroyExtSpec_mono (hMapSub _ _ _ _ h) fun () _ h =>
    lkCps_mono lkExprMapDestroyExtSpec_mono (hMapSub _ _ _ _ h) fun () _ h =>
    lkCps_mono lkExprPsetDestroyExtSpec_mono (hPsetSub _ _ _ _ h) fun () _ h => hPsetSub _ _ _ _ h⟩

theorem sfL2_has_tc_state_destroy_nonFree {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) (rt : BitVec 64) :
    (semAt Γ₀ k).Has "lk_tc_state_destroy" (sfTcStateDestroyNonFreeSpec rt) :=
  fun xs m Q X hs =>
    sfL2_has_tc_state_destroy_real api hL1 hnd hfl hsc hmb xs m Q X
      (sfTcStateDestroyNonFreeSpec_to_destroySpec xs m Q X hs)

/-! ## 2. General `sfCanonΓ` Driver Lifters (Eliminating `hRun`!) -/

@[expose] def sf3bPreDeclHooks : List Fn := lkAddDecl_fns ++ lkSfModeVSrc_fns
@[expose] def sf3bPreDeclsHooks : List Fn :=
  sf3bPreDeclHooks ++ [lk_sf_check_decl_hooks, lk_sf_check_decl]
@[expose] def sf3bPreCheckFile : List Fn :=
  sf3bPreDeclsHooks ++ [lk_sf_check_decls_hooks, lk_sf_check_decls]
@[expose] def sf3bPreModeV : List Fn :=
  sf3bPreCheckFile ++ [lk_sf_check_file_from_empty, lk_sf_check_decls_native,
    lk_sf_check_file_native]
@[expose] def sf3bPreRunArena : List Fn := sf3bPreModeV ++ [lk_sf_check_file_mode_v]
theorem sf3bPostFns_eq_preRun :
    sf3bPostFns = sf3bPreRunArena ++ lk_sf_run_arena_decoded :: [lk_sf_check_arena_native] := rfl

/-- Shorthand for `sfAdCodeSpec (sfCanonΓplain ...) (sfCanonΓ3bPre ...) ro`. -/
abbrev sf3bAdCode (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) : CodeSpecEnv :=
  sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro

/-- Shorthand for `foldFnEnv ro (sf3bAdCode ...) (sfCanonΓ3bPre ... ro) fns`. -/
abbrev sf3bEnvAt (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (fns : List Fn) : Env :=
  foldFnEnv ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) fns

/-- Lift any `sfCanonΓL1 lkSfRtLiveMod ro` capability into `sf3bEnvAt ... pre`. -/
theorem sf3b_prefix_of_L1 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b}
    (h1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has g S)
    (hnin3aH : g ∉ lkSfIndHelperSrc_fns.map Fn.name)
    (hnin3aP : g ∉ sf3aPostFns.map Fn.name)
    (hnin3bp : g ∉ lkSfAdCbSrc_fns.map Fn.name)
    (hninPre : g ∉ pre.map Fn.name) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro pre).Has g S :=
  fun xs m Q X hs => by
    dsimp only [sf3bEnvAt]; rw [foldFnEnv_eq_of_not_mem hninPre]
    have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
      unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
    exact hxb g a b xs m Q X _
      (sfCanonΓ3bPre_of_Γ2 modeV ro hnin3aH hnin3aP hnin3bp
        (sfCanonΓ2_of_L1 deps modeV ro hL1Le g a b xs m Q X (h1 xs m Q X hs)))

/-- Lift any `sfCanonΓL1 lkSfRtLiveMod ro` capability directly into full `sfCanonΓ`! -/
theorem sfCanonΓ_of_L1 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {g : Sym} {a b : List Ty} {S : Spec a b}
    (h1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has g S)
    (hnin3aH : g ∉ lkSfIndHelperSrc_fns.map Fn.name)
    (hnin3aP : g ∉ sf3aPostFns.map Fn.name)
    (hnin3bp : g ∉ lkSfAdCbSrc_fns.map Fn.name)
    (hnin3bP : g ∉ sf3bPostFns.map Fn.name) :
    (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has g S := by
  unfold sfCanonΓ
  exact sf3b_prefix_of_L1 deps modeV ro hL1Le h1 hnin3aH hnin3aP hnin3bp hnin3bP

/-- Lift any Layer-2 `SfL2BudgetApi` capability into any prefix of `sf3bPostFns`. -/
theorem sf3b_prefix_of_L2 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState) {pre : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hf : f ∈ lkSfTcEngineSccMod.fns)
    (h2 : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has f.name S)
    (hxf : S.XFree)
    (hnin3aH : f.name ∉ lkSfIndHelperSrc_fns.map Fn.name)
    (hnin3aP : f.name ∉ sf3aPostFns.map Fn.name)
    (hnin3bp : f.name ∉ lkSfAdCbSrc_fns.map Fn.name)
    (hninPre : f.name ∉ pre.map Fn.name) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro pre).Has f.name S :=
  fun xs m Q X hs => by
    dsimp only [sf3bEnvAt]; rw [foldFnEnv_eq_of_not_mem hninPre]
    have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
      unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
    exact hxb f.name f.as f.rs xs m Q X _
      (sfCanonΓ3bPre_of_Γ2 modeV ro hnin3aH hnin3aP hnin3bp
        (sfCanonΓ2_of_l2Api api hL2Sub modeV ro hf
          (h2 xs m Q _ (hxf xs m Q X (fun _ _ _ _ => False) hs))))

section Sf3bGen
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
  {S_stInit : Spec [i64, i64, i64, i64] [i32]} (hStIM : SpecMono S_stInit) (hStIXf : S_stInit.XFree)
  (hStI : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
    "lk_tc_state_init" S_stInit)
  {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
  (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
    "lk_tc_state_destroy" S_stDest)
  {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hDcM : SpecMono S_decl)
  (hDecl : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
    "lk_sf_check_decl_hooks" S_decl)
include deps api hL2Sub hL1Le hndRt hStIM hStIXf hStI hStDM hStDXf hStD hDcM hDecl

/-- Lift `lk_sf_check_decls_hooks` (`lkSfCheckDeclsHooksSpec`) directly into any `sf3bPostFns`
extension over `sfCanonΓ3bPre` (parametric in BOTH `S_stInit` and `S_stDest`)! -/
theorem sf3b_has_check_decls_hooks_gen
    {rest : List Fn} (hnotRest : "lk_sf_check_decls_hooks" ∉ rest.map Fn.name) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      (sf3bPreDeclsHooks ++ lk_sf_check_decls_hooks :: rest)).Has "lk_sf_check_decls_hooks"
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec S_stInit S_stDest S_decl) := by
  have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  exact foldFnEnv_has_of_wpRoInd_split hxb hnotRest (fun xs m Q hs =>
    lk_sf_check_decls_hooks_wp ro _ _ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      hStIM hStDM hDcM
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_malloc ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_free ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L2 api hL2Sub modeV ro tcStateInit_mem_l2_p hStI hStIXf
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L2 api hL2Sub modeV ro tcStateDestroy_mem_l2_p hStD hStDXf
        (by decide) (by decide) (by decide) (by decide))
      hDecl xs m Q _ hs) (fun _ _ _ _ _ h => h)

/-- Lift `lk_sf_check_file_from_empty` (`lkSfCheckFileFromEmptySpec`) directly into any
`sf3bPostFns` extension over `sfCanonΓ3bPre`! -/
theorem sf3b_has_check_file_from_empty_gen
    {rest : List Fn} (hnotRest : "lk_sf_check_file_from_empty" ∉ rest.map Fn.name) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      (sf3bPreCheckFile ++ lk_sf_check_file_from_empty :: rest)).Has "lk_sf_check_file_from_empty"
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec S_stInit S_stDest S_decl)) := by
  have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  have hDeclsH := sf3b_has_check_decls_hooks_gen deps api hL2Sub modeV ro hL1Le hndRt
    hStIM hStIXf hStI hStDM hStDXf hStD hDcM hDecl (rest := [lk_sf_check_decls]) (by decide)
  exact foldFnEnv_has_of_wpRoInd_split hxb hnotRest (fun xs m Q hs =>
    lk_sf_check_file_from_empty_wp ro _ _ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      sfEnvInitSpec_mono_d2 lkEnvDestroySpec_mono_d2
      (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        hStIM hStDM hDcM)
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_malloc ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_free ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_env_init ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_env_destroy ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      hDeclsH xs m Q _ hs) (fun _ _ _ _ _ h => h)

/-- **Master `sfCanonΓ` Lifter for `lk_sf_run_arena_decoded`** (COMPLETELY ELIMINATING `hRun`!):
works uniformly for X64 & SWAR Arm64, Plain & Mode-V, wired directly to `SF-C1`! -/
theorem sfCanonΓ_has_run_arena_decoded_gen
    {S_modeV : Spec [i64, i64, i64, i64, i64] [i32]} (hMvM : SpecMono S_modeV)
    (hModeV : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreRunArena).Has
      "lk_sf_check_file_mode_v" S_modeV) :
    (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_run_arena_decoded"
      (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
        (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
        S_modeV
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
          (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec S_stInit S_stDest S_decl))
        (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)) := by
  have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  have hL1 := fun {g a b S} h h1 h2 h3 h4 =>
    sf3b_prefix_of_L1 deps modeV ro hL1Le (pre := sf3bPreRunArena) (g := g) (a := a) (b := b)
      (S := S) h h1 h2 h3 h4
  have hFile := sf3b_has_check_file_from_empty_gen deps api hL2Sub modeV ro hL1Le hndRt
    hStIM hStIXf hStI hStDM hStDXf hStD hDcM hDecl
    (rest := [lk_sf_check_decls_native, lk_sf_check_file_native, lk_sf_check_file_mode_v])
    (by decide)
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroySpec_mono_d2
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      hStIM hStDM hDcM)
  unfold sfCanonΓ; rw [sf3bPostFns_eq_preRun]
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
    lk_sf_run_arena_decoded_wp ro _ _
      c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      (univDecodeFileSpec_mono lkDecodeModel) (univDecodeModeVBlobSpec_mono lkDecodeModel)
      hMvM hFileM
      (univFreeModeVSpecSpec_mono lkDecodeModel) (univFreeObjArraySpec_mono lkDecodeModel)
      (hL1 (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide) (by decide) (by decide) (by decide))
      (hL1 (sfCanonΓL1_has_mheap_free ro hndRt) (by decide) (by decide) (by decide) (by decide))
      (hL1 (sfCanonΓL1_has_decode_file_univ ro hndRt) (by decide) (by decide) (by decide)
        (by decide))
      (hL1 (sfCanonΓL1_has_decode_mode_v_blob_univ ro hndRt) (by decide) (by decide) (by decide)
        (by decide))
      hModeV (by simpa [sf3bPreRunArena, sf3bPreModeV, List.append_assoc] using hFile)
      (hL1 (sfCanonΓL1_has_free_mode_v_spec_univ ro hndRt) (by decide) (by decide) (by decide)
        (by decide))
      (hL1 (sfCanonΓL1_has_free_obj_array_univ ro hndRt) (by decide) (by decide) (by decide)
        (by decide))
      xs m Q _ hs) (fun _ _ _ _ _ h => h)

end Sf3bGen

/-- Trivial bottom Mode-V spec (`False`) for Plain-mode (`trusted_mv_ptr = 0#64`) invocations of
`sfCanonΓ_has_run_arena_decoded_gen` (never called when `trusted_mv_ptr = 0#64`). -/
@[expose] def sfModeVBotSpec : Spec [i64, i64, i64, i64, i64] [i32] := fun _ _ _ _ => False
theorem sfModeVBotSpec_mono : SpecMono sfModeVBotSpec := fun _ _ _ _ _ _ h _ => False.elim h
theorem sf3b_has_modeV_bot {Γ : Env} :
    Γ.Has "lk_sf_check_file_mode_v" sfModeVBotSpec := fun _ _ _ _ h => False.elim h

/-! ### 2b. `lkDecodeModel.inv` Runtime & `LkTcState` Lifecycle Bridge (Shared by Plain & Mode-V) -/

private theorem lkDecodeBridgeExtraFns_len_p : lkDecodeBridgeExtraFns.length = 141 := by
  t_kernel_rfl

private theorem mem_db_p (k : Nat) (hk : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(lkDecodeBridgeExtraFns_len_p.symm ▸ hk) = f) :
    f ∈ lkDecodeBridgeMod.fns :=
  List.mem_append_right _ (hf ▸ List.getElem_mem (lkDecodeBridgeExtraFns_len_p.symm ▸ hk))

/-- Lift any `lkDecodeBridgeEnv.Has` directly into `sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_has_of_decodeBridge (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {f : Fn} (hf : f ∈ lkDecodeBridgeMod.fns) (hlive : sfIsLiveName f.name = true)
    {S : Spec f.as f.rs} (hHas : lkDecodeBridgeEnv.Has f.name S) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  fun xs m Q X hs =>
    sfCanonΓL1_embeds_decodeBridge ro hnd f hf hlive xs m Q X X (hHas xs m Q X hs)

theorem sfCanonΓL1_has_dec_obj (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" (lkDecObjSpec lkDecodeModel) :=
  sfCanonΓL1_has_of_decodeBridge ro hnd (mem_db_p 8 (by decide) lk_dec rfl)
    (by t_kernel_rfl) lkDecodeBaseSpecs.hDec
theorem sfCanonΓL1_has_alloc_str_obj (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_alloc_string" (lkAllocStringObjSpec lkDecodeModel) :=
  sfCanonΓL1_has_of_decodeBridge ro hnd (mem_db_p 20 (by decide) lk_alloc_string rfl)
    (by t_kernel_rfl) lkDecodeBaseSpecs.hAllocStr
theorem sfCanonΓL1_has_name_anon_obj (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_anon" (lkConstScalarSpec 1#64) :=
  sfCanonΓL1_has_of_decodeBridge ro hnd (mem_db_p 28 (by decide) lk_name_anon rfl)
    (by t_kernel_rfl) lkDecodeBaseSpecs.hNameAnon
theorem sfCanonΓL1_has_name_mk_str_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_str"
      (lkCtor2ObjSpec lkDecodeModel fun a b c =>
        ∃ nm s, a = .name nm ∧ b = .str s ∧ c = .name (.str nm s)) :=
  sfCanonΓL1_has_of_decodeBridge ro hnd (mem_db_p 47 (by decide) lk_name_mk_str rfl)
    (by t_kernel_rfl) lkDecodeBaseSpecs.hNameStr

/-- Direct `lkRtDestroySpec` discharge from any `lkDecodeModel.inv rt st roots ⋆ R`! -/
theorem lkDecodeInv_rt_destroy {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    lkRtDestroySpec (rt, ()) m (fun () _ => True) (fun _ _ _ _ => False) := by
  dsimp only [lkDecodeModel, lkDecodeInv] at hm
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp hm
  have hmAll : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      (lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
    have t : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    unfold LkDecodeZoneData.mem at t; fperm t
  by_cases hds0 : w.rm.delStack = 0#64
  · refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R, ?_⟩
    rw [ite_eq_left hds0]; exact ⟨by fperm hmAll, fun _ _ => trivial⟩
  · have hcapPos : 0 < w.rm.delCap := by
      cases hc : w.rm.delCap with
      | zero => exact absurd (w.cap0 hc).1 hds0
      | succ _ => exact Nat.zero_lt_succ _
    obtain ⟨_, hlvDs, hleDs, hfitDs, hlenDs⟩ := w.capPos hcapPos
    have hdsReg : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        region w.rm.delStack w.dsCapBytes ⋆
        (lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
      unfold lkDelStackMem at hmAll
      rw [ite_eq_right (by omega : w.rm.delCap ≠ 0)] at hmAll
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at hmAll hlenDs
      have ha : (region w.rm.delStack (w.rm.delCap * 8) ⋆
          (region (w.rm.delStack + BitVec.ofNat 64 (w.rm.delCap * 8))
            (w.dsCapBytes - w.rm.delCap * 8) ⋆
           MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
           lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m :=
        sep_mono (P := array64 w.rm.delStack w.dsRest) (fun _ ha => by
          have h := sf_array64_to_region (vs := w.dsRest) (m := _) (R := emp)
            (by rw [hlenDs]; omega) (by rw [sep_emp]; exact ha)
          rw [hlenDs, sep_emp] at h; exact h) (by fperm hmAll)
      have hmg := sf_region_merge (a := w.rm.delStack) (n₁ := w.rm.delCap * 8)
        (n₂ := w.dsCapBytes - w.rm.delCap * 8) (by omega) (m := m) (by framecalc using ha)
      rw [show w.rm.delCap * 8 + (w.dsCapBytes - w.rm.delCap * 8) = w.dsCapBytes by omega] at hmg
      fperm hmg
    refine ⟨w.regs, w.live, w.rm,
      lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R, ?_⟩
    rw [ite_eq_right hds0]
    exact ⟨w.dsCapBytes, hlvDs, by fperm hdsReg, fun _ _ _ _ => trivial⟩

/-- `lk_ngen_init_kernel_fresh(rt, ng)` spec directly over `SF-C1`'s `lkDecodeModel.inv`! -/
@[expose] def lkNgenInitKernelFreshDecodeSpec : Spec [i64, i64] [i32] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (st : DecodeSt) (roots : Bag) (R : Mem 64 → Prop),
      (lkDecodeModel.inv rt st roots ⋆ region ng 16 ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' roots →
        (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆ lkNameGenMem ng 1#64 0#64 ⋆ R) m' →
        Q (0#32, ()) m') ∧
      (∀ (nm : BitVec 64) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        nm ≠ 0#64 → lkDecodeModel.PreservesRoots st st' roots →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle nm) (bagAdd extra roots)) ⋆
         lkNameGenMem ng nm 0#64 ⋆ R) m' →
        Q (1#32, ()) m')

theorem lkNgenInitKernelFreshDecodeSpec_mono : SpecMono lkNgenInitKernelFreshDecodeSpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, roots, R, hm, hOom, hOk⟩ hi
  exact ⟨st, roots, R, hm, fun st' ex m' hp hm' => hi _ _ (hOom st' ex m' hp hm'),
    fun nm st' ex m' hne hp hm' => hi _ _ (hOk nm st' ex m' hne hp hm')⟩

private theorem region16_to_cells64_p {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) :
    ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m := by
  obtain ⟨ws, hl, ha⟩ := sf_region_split_u64s (base := p) (n := 2) (m := m) (by decide) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try (simp at hl)
  refine ⟨w0, w1, ?_⟩; simp only [array64, sep_emp] at ha; framecalc using ha

private theorem bytes_nil_eq_emp_p (a : BitVec 64) : bytes a [] = emp := by
  funext x; apply propext; unfold bytes; rw [emp_iff, list_At_nil_eq_empty]; exact eq_comm

private theorem bytes_cons_cell_p {a : BitVec 64} {u : UInt8} {bs : List UInt8}
    (hfit : bs.length + 1 ≤ 2 ^ 64) :
    bytes a (u :: bs) = (cell (t := i8) a u.toBitVec ⋆ bytes (a + 1#64) bs) := by
  have c2b : cell (t := i8) a u.toBitVec = bytes a [u] := by
    rw [LeanQbe.T.FC.cell_i8_eq_bytes]; congr 1; dsimp only [Int.toBytes]
    cases u with
    | ofBitVec bv =>
      show [UInt8.ofNat (bv.toInt.take 8).toNat] = [UInt8.ofBitVec bv]
      congr 1; rw [UInt8.ofNat]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]; unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]
      have := bv.isLt; split <;> omega
  rw [c2b]; unfold bytes; exact Mem.At_append_sep [u] bs a (by simp; omega)

private theorem region14_to_i8s_p {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region base 14 ⋆ R) m) :
    ∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : BitVec 8),
      (cell (t := i8) base b0 ⋆ cell (t := i8) (base + 1#64) b1 ⋆
       cell (t := i8) (base + 2#64) b2 ⋆ cell (t := i8) (base + 3#64) b3 ⋆
       cell (t := i8) (base + 4#64) b4 ⋆ cell (t := i8) (base + 5#64) b5 ⋆
       cell (t := i8) (base + 6#64) b6 ⋆ cell (t := i8) (base + 7#64) b7 ⋆
       cell (t := i8) (base + 8#64) b8 ⋆ cell (t := i8) (base + 9#64) b9 ⋆
       cell (t := i8) (base + 10#64) b10 ⋆ cell (t := i8) (base + 11#64) b11 ⋆
       cell (t := i8) (base + 12#64) b12 ⋆ cell (t := i8) (base + 13#64) b13 ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨bs, hl, hbs0⟩, hR⟩
  have hbs : (bytes base bs ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hbs0.symm, hR⟩
  rcases bs with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ |
    ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | ⟨u13, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | (simp at hl) | skip
  simp (discharger := (simp only [List.length_cons, List.length_nil]; decide)) only
    [bytes_cons_cell_p, bytes_nil_eq_emp_p, BitVec.add_assoc] at hbs
  exact ⟨u0.toBitVec, u1.toBitVec, u2.toBitVec, u3.toBitVec, u4.toBitVec, u5.toBitVec, u6.toBitVec,
    u7.toBitVec, u8.toBitVec, u9.toBitVec, u10.toBitVec, u11.toBitVec, u12.toBitVec, u13.toBitVec,
    by framecalc using hbs⟩

private theorem cells_to_kernelFresh14 {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i8) base 0x5F#8 ⋆ cell (t := i8) (base + 1#64) 0x6B#8 ⋆
      cell (t := i8) (base + 2#64) 0x65#8 ⋆ cell (t := i8) (base + 3#64) 0x72#8 ⋆
      cell (t := i8) (base + 4#64) 0x6E#8 ⋆ cell (t := i8) (base + 5#64) 0x65#8 ⋆
      cell (t := i8) (base + 6#64) 0x6C#8 ⋆ cell (t := i8) (base + 7#64) 0x5F#8 ⋆
      cell (t := i8) (base + 8#64) 0x66#8 ⋆ cell (t := i8) (base + 9#64) 0x72#8 ⋆
      cell (t := i8) (base + 10#64) 0x65#8 ⋆ cell (t := i8) (base + 11#64) 0x73#8 ⋆
      cell (t := i8) (base + 12#64) 0x68#8 ⋆ cell (t := i8) (base + 13#64) 0#8 ⋆ R) m) :
    (bytes base (sfKernelFreshBytes ++ [0]) ⋆ R) m := by
  rw [show sfKernelFreshBytes ++ [0] =
    [0x5F, 0x6B, 0x65, 0x72, 0x6E, 0x65, 0x6C, 0x5F, 0x66, 0x72, 0x65, 0x73, 0x68, 0] by decide]
  simp (discharger := decide) only [bytes_cons_cell_p, bytes_nil_eq_emp_p, BitVec.add_assoc]
  framecalc using hm

theorem lk_ngen_init_kernel_fresh_decode_wp (Γ : Env)
    (hAllocStr : Γ.Has "lk_alloc_string" (lkAllocStringObjSpec lkDecodeModel))
    (hAnon : Γ.Has "lk_name_anon" (lkConstScalarSpec 1#64))
    (hMkStr : Γ.Has "lk_name_mk_str" (lkCtor2ObjSpec lkDecodeModel fun a b c =>
      ∃ nm s, a = .name nm ∧ b = .str s ∧ c = .name (.str nm s))) :
    ∀ xs m Q X, lkNgenInitKernelFreshDecodeSpec xs m Q X →
      Func.wp Γ lk_ngen_init_kernel_fresh.body xs m Q X := by
  dsimp [lk_ngen_init_kernel_fresh]
  rintro ⟨rt, ng, ⟨⟩⟩ m Q X ⟨st, roots, R, hm, hOom, hOk⟩
  unfold Func.wp lk_ngen_init_kernel_fresh_body
  apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringObjSpec]
  refine ⟨sfKernelFreshBytes, st, roots, region ng 16 ⋆ R,
    by decide, by decide, by decide, by decide, by framecalc using hm,
    fun st' ex m1 hp hm1 => ?_, fun s P m1 hsNe hm1 hFinish => ?_⟩
  · obtain ⟨w0, w1, hm1c⟩ := region16_to_cells64_p (p := ng) (m := m1) (by framecalc using hm1)
    sym => fsteps; ftactic => exact hOom st' ex _ hp (by unfold lkNameGenMem; framecalc)
  · have hm1' : (region (s + 32#64) 14 ⋆ (P ⋆ region ng 16 ⋆ R)) m1 := by
      rw [show sfKernelFreshBytes.length + 1 = 14 from rfl] at hm1; framecalc using hm1
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, hm1c⟩ :=
      region14_to_i8s_p hm1'
    clear hm hm1 hm1'
    sym => fsteps; ftactic =>
      rename_i m1b hm1b
      have hBytes := cells_to_kernelFresh14 (base := s + 32#64) (m := m1b) (by framecalc using hm1b)
      obtain ⟨st1, hp1, hdenS, hm1d⟩ := hFinish (region ng 16 ⋆ R) m1b (by framecalc using hBytes)
      obtain ⟨st1a, hp1a, hdenA, hm1e⟩ := lkDecodeModel.scalar_intro rt st1
        (bagAdd (bagSingle s) roots) 1#64 (.name .anonymous) (region ng 16 ⋆ R) m1b
        .nameAnon (by framecalc using hm1d)
      have hp01a : lkDecodeModel.PreservesRoots st st1a roots :=
        hp1.trans ⟨fun q v hq hd => hp1a.1 q v (bagAdd_pos_right hq) hd, hp1a.2⟩
      have hdenS1 : lkDecodeModel.den st1a s (.str sfKernelFreshBytes) :=
        hp1a.1 s _ (by dsimp only [bagAdd, bagSingle]; rw [ite_eq_left rfl]; omega) hdenS
      clear hm1c hm1b hBytes hFinish hm1d
      apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkConstScalarSpec]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val, lkCtor2ObjSpec]
        refine ⟨st1a, roots, .name .anonymous, .str sfKernelFreshBytes,
          .name (.str .anonymous sfKernelFreshBytes), region ng 16 ⋆ R,
          ⟨.anonymous, sfKernelFreshBytes, rfl, rfl, rfl⟩, hdenA, hdenS1, by framecalc using hm1e,
          fun st2 ex2 m2 hp2 hm2 => ?_, fun nm st2 m2 hnmNe hp2 _ hm2 => ?_⟩
        · have hm2' : (region ng 16 ⋆ (lkDecodeModel.inv rt st2 (bagAdd ex2 roots) ⋆ R)) m2 := by
            framecalc using hm2
          obtain ⟨w0, w1, hm2c⟩ := region16_to_cells64_p hm2'
          clear hm2 hm2'; sym => fsteps; ftactic =>
            exact hOom st2 ex2 _ (hp01a.trans hp2) (by unfold lkNameGenMem; framecalc)
        · have hm2' : (region ng 16 ⋆
              (lkDecodeModel.inv rt st2 (bagAdd (bagSingle nm) roots) ⋆ R)) m2 := by
            framecalc using hm2
          obtain ⟨w0, w1, hm2c⟩ := region16_to_cells64_p hm2'
          clear hm2 hm2'; sym => fsteps; ftactic =>
            have hbag : bagAdd (bagSingle nm) (bagAdd bagEmpty roots) = bagAdd (bagSingle nm) roots
              := by rw [bagAdd_empty_left]
            exact hOk nm st2 bagEmpty _ hnmNe (hp01a.trans hp2)
              (by rw [hbag]; unfold lkNameGenMem; framecalc)

theorem sfCanonΓL1_has_ngen_init_kernel_fresh_decode (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_init_kernel_fresh"
      lkNgenInitKernelFreshDecodeSpec := by
  have hStr := sfCanonΓL1_has_alloc_str_obj ro hnd
  have hAnon := sfCanonΓL1_has_name_anon_obj ro hnd
  have hMkStr := sfCanonΓL1_has_name_mk_str_obj ro hnd
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_alloc_string, lk_name_anon, lk_name_mk_str]) (f := lk_ngen_init_kernel_fresh)
    (lkLocalCtx_sub_rtCoreEnv_d2 (by
      have hO : List.Sublist [lk_alloc_string] lkObj_fns :=
        list_sublist_of_filter_eq_p (fun f => f.name == "lk_alloc_string") rfl
      have hN : List.Sublist [lk_name_anon, lk_name_mk_str] lkName_fns :=
        list_sublist_of_filter_eq_p (fun f =>
          f.name == "lk_name_anon" || f.name == "lk_name_mk_str") rfl
      simpa [List.append_assoc] using lkCore_sub_of_parts (List.nil_sublist _) hO hN
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _))
      (list_sublist_of_filter_eq_p (fun f => f.name == "lk_ngen_init_kernel_fresh") rfl))
    (by t_kernel_rfl) lk_ngen_init_kernel_fresh_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ngen_init_kernel_fresh_decode_wp _ hStr hAnon hMkStr xs m Q _ hs)

/-- `lk_tc_state_init(st, rt, pool, env)` spec directly over `SF-C1`'s `lkDecodeModel.inv`! -/
@[expose] def lkTcStateInitDecodeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (st, rt, pool, env, ()) m Q _ =>
    ∃ (ver : BitVec 64) (R : Mem 64 → Prop),
      (if env = 0#64 then ver = 0#64 ∧ (region st 216 ⋆ R) m
       else (cell64 (env + 40#64) ver ⋆ region st 216 ⋆ R) m) ∧
      ∀ m1,
        (if env = 0#64 then (lkTcStateInitPreNgen st rt pool env 0#64 ⋆ R) m1
         else (cell64 (env + 40#64) ver ⋆
               lkTcStateInitPreNgen st rt pool env (lkTcEnvVerTag env ver) ⋆ R) m1) →
        lkCps lkNgenInitKernelFreshDecodeSpec (rt, st + 24#64, ()) (fun (ok, ()) m2 =>
          Q (if ok = 0#32 then 0#32 else 1#32, ()) m2) m1

theorem lkTcStateInitDecodeSpec_mono : SpecMono lkTcStateInitDecodeSpec := by
  rintro ⟨st, rt, pool, env, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ver, R, hm, hk⟩ hi
  exact ⟨ver, R, hm, fun m1 hm1 =>
    lkCps_mono lkNgenInitKernelFreshDecodeSpec_mono (hk m1 hm1) fun ⟨ok, ⟨⟩⟩ m2 hq => hi _ _ hq⟩

private theorem region216_split_p {st : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region st 216 ⋆ R) m) :
    ∃ w0 w8 w16 w208 : BitVec 64,
      (cell64 st w0 ⋆ cell64 (st + 8#64) w8 ⋆ cell64 (st + 16#64) w16 ⋆
       region (st + 24#64) 16 ⋆ region (st + 40#64) 24 ⋆ region (st + 64#64) 24 ⋆
       region (st + 88#64) 24 ⋆ region (st + 112#64) 24 ⋆ region (st + 136#64) 24 ⋆
       region (st + 160#64) 24 ⋆ region (st + 184#64) 24 ⋆ cell64 (st + 208#64) w208 ⋆ R) m := by
  have sp := fun (a : BitVec 64) (n1 n2 : Nat) (h : n1 + n2 ≤ 2 ^ 64) {F : Mem 64 → Prop}
      (hx : (region a (n1 + n2) ⋆ F) m) => sf_region_split (a := a) (n₁ := n1) (n₂ := n2) h hx
  have s0 := sp st 24 192 (by decide) hm
  obtain ⟨vs, hl, ha⟩ := sf_region_split_u64s (base := st) (n := 3) (m := m) (by decide)
    (by framecalc using s0)
  rcases vs with _ | ⟨w0, _ | ⟨w8, _ | ⟨w16, _ | _⟩⟩⟩ <;> try (simp at hl)
  have sp2 := fun (k : BitVec 64) (n2 : Nat) (h : 24 + n2 ≤ 2 ^ 64) {F : Mem 64 → Prop}
      (hx : (region (st + k) (24 + n2) ⋆ F) m) =>
    by have s := sp (st + k) 24 n2 h hx; simp only [BitVec.add_assoc] at s; exact s
  have s1 := sp (st + 24#64) 16 176 (by decide) (by framecalc using ha)
  simp only [BitVec.add_assoc] at s1
  have s2 := sp2 40#64 152 (by decide) (by framecalc using s1)
  have s3 := sp2 64#64 128 (by decide) (by framecalc using s2)
  have s4 := sp2 88#64 104 (by decide) (by framecalc using s3)
  have s5 := sp2 112#64 80 (by decide) (by framecalc using s4)
  have s6 := sp2 136#64 56 (by decide) (by framecalc using s5)
  have s7 := sp2 160#64 32 (by decide) (by framecalc using s6)
  have s8 := sp2 184#64 8 (by decide) (by framecalc using s7)
  obtain ⟨vs2, hl2, ha2⟩ := sf_region_split_u64s (base := st + 208#64) (n := 1) (m := m) (by decide)
    (by framecalc using s8)
  rcases vs2 with _ | ⟨w208, _ | _⟩ <;> try (simp at hl2)
  simp only [array64, sep_emp, BitVec.add_assoc] at ha2
  exact ⟨w0, w8, w16, w208, by framecalc using ha2⟩

theorem lk_tc_state_init_decode_wp (Γ : Env)
    (hMapI : Γ.Has "lk_expr_map_init" TypeChecker.EngineWpState.lkExprMapInitSpec)
    (hPsetI : Γ.Has "lk_expr_pset_init" TypeChecker.EngineWpState.lkExprPsetInitSpec)
    (hNgI : Γ.Has "lk_ngen_init_kernel_fresh" lkNgenInitKernelFreshDecodeSpec) :
    ∀ xs m Q X, lkTcStateInitDecodeSpec xs m Q X → Func.wp Γ lk_tc_state_init.body xs m Q X := by
  dsimp [lk_tc_state_init]; rintro ⟨st, rt, pool, env, ⟨⟩⟩ m Q X ⟨ver, R, hm, hk⟩
  unfold Func.wp lk_tc_state_init_body
  by_cases he : env = 0#64
  · simp only [ite_eq_left he] at hm hk; rcases hm with ⟨rfl, hm0⟩; subst he
    obtain ⟨w0, w8, w16, w208, hc⟩ := region216_split_p hm0; clear hm0
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMapI; refine ⟨_, by framecalc, fun _ hm1 => ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMapI; refine ⟨_, by framecalc using hm1, fun _ hm2 => ?_⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMapI; refine ⟨_, by framecalc using hm2, fun _ hm3 => ?_⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMapI; refine ⟨_, by framecalc using hm3, fun _ hm4 => ?_⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMapI
              refine ⟨_, by framecalc using hm4, fun _ hm5 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hPsetI
                refine ⟨_, by framecalc using hm5, fun _ hm6 => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hPsetI
                  refine ⟨_, by framecalc using hm6, fun _ hm7 => ?_⟩
                  sym => fsteps; ftactic =>
                    rename_i m8 hm8
                    refine wp_call_m hNgI lkNgenInitKernelFreshDecodeSpec_mono
                      (hk m8 (by unfold lkTcStateInitPreNgen; framecalc using hm8))
                      fun (ok, ()) _ hq => ?_
                    dsimp only at hq; by_cases h0 : ok = 0#32
                    · rw [ite_eq_left h0] at hq; subst h0; sym => fsteps
                    · rw [ite_eq_right h0] at hq; sym => fsteps
  · simp only [ite_eq_right he] at hm hk
    have hm0 : (region st 216 ⋆ (cell64 (env + 40#64) ver ⋆ R)) m := by framecalc using hm
    obtain ⟨w0, w8, w16, w208, hc⟩ := region216_split_p hm0; clear hm hm0
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMapI; refine ⟨_, by framecalc, fun _ hm1 => ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMapI; refine ⟨_, by framecalc using hm1, fun _ hm2 => ?_⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMapI; refine ⟨_, by framecalc using hm2, fun _ hm3 => ?_⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMapI; refine ⟨_, by framecalc using hm3, fun _ hm4 => ?_⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMapI
              refine ⟨_, by framecalc using hm4, fun _ hm5 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hPsetI
                refine ⟨_, by framecalc using hm5, fun _ hm6 => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hPsetI
                  refine ⟨_, by framecalc using hm6, fun _ hm7 => ?_⟩
                  sym => fsteps; ftactic =>
                    rename_i m8 hm8
                    refine wp_call_m hNgI lkNgenInitKernelFreshDecodeSpec_mono (hk m8 (by
                      unfold lkTcStateInitPreNgen lkTcEnvVerTag; rw [ite_eq_right he]
                      framecalc using hm8)) fun (ok, ()) _ hq => ?_
                    dsimp only at hq; by_cases h0 : ok = 0#32
                    · rw [ite_eq_left h0] at hq; subst h0; sym => fsteps
                    · rw [ite_eq_right h0] at hq; sym => fsteps

theorem sfL2_has_tc_state_init_decode {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_init" lkTcStateInitDecodeSpec :=
  fun xs m Q X hs => api.hstep Γ₀ k lk_tc_state_init tcStateInit_mem_l2_p hfl hsc hmb xs m Q X
    (lk_tc_state_init_decode_wp _
      (sfL2_has_l1_d2 api hL1 (by decide) (by decide) (sfCanonΓL1_has_expr_map_init_real ro hnd)
        (k - stepCost))
      (sfL2_has_l1_d2 api hL1 (by decide) (by decide) (sfCanonΓL1_has_expr_pset_init_real ro hnd)
        (k - stepCost))
      (sfL2_has_l1_d2 api hL1 (by decide) (by decide)
        (sfCanonΓL1_has_ngen_init_kernel_fresh_decode ro hnd) (k - stepCost)) xs m Q X hs)

/-- `lk_ngen_destroy(rt, ng)` spec directly over `SF-C1`'s `lkDecObjSpec lkDecodeModel`! -/
@[expose] def lkNgenDestroyDecodeSpec : Spec [i64, i64] [] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (pfx idx : BitVec 64) (R : Mem 64 → Prop),
      (lkNameGenMem ng pfx idx ⋆ R) m ∧
      ∀ m1, (lkNameGenMem ng 1#64 0#64 ⋆ R) m1 →
        lkDecObjSpec lkDecodeModel (rt, pfx, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

theorem lkNgenDestroyDecodeSpec_mono : SpecMono lkNgenDestroyDecodeSpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pfx, idx, R, hm, hk⟩ hi
  refine ⟨pfx, idx, R, hm, fun m1 hm1 => ?_⟩
  rcases hk m1 hm1 with ⟨st, rest, Rd, hmd, hkd⟩
  exact ⟨st, rest, Rd, hmd, fun rc st' ex m2 hp hm2 => hi () m2 (hkd rc st' ex m2 hp hm2)⟩

theorem lk_ngen_destroy_decode_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel)) :
    ∀ xs m Q X, lkNgenDestroyDecodeSpec xs m Q X → Func.wp Γ lk_ngen_destroy.body xs m Q X := by
  dsimp [lk_ngen_destroy]; rintro ⟨rt, ng, ⟨⟩⟩ m Q X ⟨pfx, idx, R, hm, hk⟩
  unfold lkNameGenMem at hm; unfold Func.wp lk_ngen_destroy_body
  have hDecM : SpecMono (lkDecObjSpec lkDecodeModel) :=
    fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨st, rest, Rd, hmd, hkd⟩ hi =>
      ⟨st, rest, Rd, hmd, fun rc st' ex m2 hp hm2 => hi _ _ (hkd rc st' ex m2 hp hm2)⟩
  sym => fsteps_nogrp; ftactic =>
    rename_i m1 hm1
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    exact hDecM _ _ _ _ _ _ (hk m1 (by unfold lkNameGenMem; framecalc using hm1))
      fun _ _ hq => by sym => fsteps

theorem sfCanonΓL1_has_ngen_destroy_decode (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_destroy" lkNgenDestroyDecodeSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_ngen_destroy)
    (lkLocalCtx_sub_rtCoreEnv_d2 lk_dec_sub_core_p
      (list_sublist_of_filter_eq_p (fun f => f.name == "lk_ngen_destroy") rfl))
    (by t_kernel_rfl) lk_ngen_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ngen_destroy_decode_wp _ (sfCanonΓL1_has_dec_obj ro hnd) xs m Q _ hs)

/-- `lk_tc_state_destroy(st)` spec over `SF-C1`'s `lkDecodeModel.inv`! -/
@[expose] def lkTcStateDestroyDecodeSpec : Spec [i64] [] :=
  lkTcStateDestroyGenSpec lkNgenDestroyDecodeSpec lkExprMapDestroyExtSpec lkExprPsetDestroyExtSpec

theorem lkTcStateDestroyDecodeSpec_mono : SpecMono lkTcStateDestroyDecodeSpec :=
  lkTcStateDestroyGenSpec_mono lkNgenDestroyDecodeSpec_mono lkExprMapDestroyExtSpec_mono
    lkExprPsetDestroyExtSpec_mono

theorem sfL2_has_tc_state_destroy_decode {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_destroy" lkTcStateDestroyDecodeSpec :=
  sfL2_has_tc_state_destroy_gen_d2 api hL1 hfl hsc hmb lkNgenDestroyDecodeSpec_mono
    lkExprMapDestroyExtSpec_mono lkExprPsetDestroyExtSpec_mono
    (sfCanonΓL1_has_ngen_destroy_decode ro hnd) (sfCanonΓL1_has_expr_map_destroy_ext ro hnd)
    (sfCanonΓL1_has_expr_pset_destroy_ext ro hnd)

private theorem lkTcStateMem_to_region216_p {st rt pool env pfx nxt : BitVec 64}
    {m0e m0c m0l m1e m1c m1l m2e m2c m2l m3e m3c m3l m4e m4c m4l
     s0e s0c s0l s1e s1c s1l ev : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkTcStateMem st rt pool env pfx nxt m0e m0c m0l m1e m1c m1l m2e m2c m2l
      m3e m3c m3l m4e m4c m4l s0e s0c s0l s1e s1c s1l ev ⋆ R) m) :
    (region st 216 ⋆ R) m := by
  have h27 : (array64 st [rt, pool, env, pfx, nxt, m0e, m0c, m0l, m1e, m1c, m1l, m2e, m2c, m2l,
      m3e, m3c, m3l, m4e, m4c, m4l, s0e, s0c, s0l, s1e, s1c, s1l, ev] ⋆ R) m := by
    unfold lkTcStateMem lkNameGenMem lkExprMapMem lkExprPsetMem at hm
    simp only [array64, BitVec.add_assoc] at hm ⊢; framecalc using hm
  exact sf_array64_to_region (by simp) h27

/-- Helper discharging `lkTcStateDestroyDecodeSpec` when all 7 caches are empty (`0#64`) and
`ngPfx` is rooted in `lkDecodeModel.inv`! Returns `region st 216` AND `lkDecodeModel.inv`! -/
theorem lkTcStateDestroyDecode_emptyCaches {rt st pool env ngPfx envVer : BitVec 64}
    {st0 : DecodeSt} {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (lkDecodeModel.inv rt st0 (bagAdd (bagSingle ngPfx) roots) ⋆
      lkTcStateMem st rt pool env ngPfx 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆ R) m)
    (hQ : ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st0 st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆ region st 216 ⋆ R) m' → Q () m') :
    lkTcStateDestroyDecodeSpec (st, ()) m Q (fun _ _ _ _ => False) := by
  have hMap0 : ∀ (mp : BitVec 64) (Rm : Mem 64 → Prop) (mx : Mem 64) (K : Post []),
      (lkExprMapMem mp 0#64 0#64 0#64 ⋆ Rm) mx →
      (∀ mx', (lkExprMapMem mp 0#64 0#64 0#64 ⋆ Rm) mx' → K () mx') →
      lkCps lkExprMapDestroyExtSpec (rt, mp, ()) K mx := fun mp Rm mx K hmx hKx =>
    ⟨0#64, 0#64, 0#64, Rm, hmx, by simp only [↓reduceIte]; exact fun mx1 hmx1 =>
      ⟨0#64, 0#64, 0#64, Rm, hmx1, by simp only [↓reduceIte]; exact hKx⟩⟩
  have hPset0 : ∀ (sp : BitVec 64) (Rm : Mem 64 → Prop) (mx : Mem 64) (K : Post []),
      (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ Rm) mx →
      (∀ mx', (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ Rm) mx' → K () mx') →
      lkCps lkExprPsetDestroyExtSpec (rt, sp, ()) K mx := fun sp Rm mx K hmx hKx =>
    ⟨0#64, 0#64, 0#64, Rm, hmx, by simp only [↓reduceIte]; exact fun mx1 hmx1 =>
      ⟨0#64, 0#64, 0#64, Rm, hmx1, by simp only [↓reduceIte]; exact hKx⟩⟩
  unfold lkTcStateMem at hm
  refine ⟨rt, _, by framecalc using hm, ngPfx, 0#64, _, by framecalc using hm, fun m1 hm1 => ?_⟩
  refine ⟨st0, roots, _, by framecalc using hm1, fun _ st' ex m2 hp hm2 => ?_⟩
  let Rcore := lkDecodeModel.inv rt st' (bagAdd ex roots) ⋆ R
  let M0 := lkExprMapMem (st + 40#64) 0#64 0#64 0#64
  let M1 := lkExprMapMem (st + 64#64) 0#64 0#64 0#64
  let M2 := lkExprMapMem (st + 88#64) 0#64 0#64 0#64
  let M3 := lkExprMapMem (st + 112#64) 0#64 0#64 0#64
  let M4 := lkExprMapMem (st + 136#64) 0#64 0#64 0#64
  let S0 := lkExprPsetMem (st + 160#64) 0#64 0#64 0#64
  let S1 := lkExprPsetMem (st + 184#64) 0#64 0#64 0#64
  let Rf0 := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
    lkNameGenMem (st + 24#64) 1#64 0#64 ⋆ cell64 (st + 208#64) envVer ⋆ Rcore
  refine hMap0 (st + 40#64) (M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m2 _ (by fperm hm2) fun m3 hm3 =>
    hMap0 (st + 64#64) (M0 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m3 _ (by fperm hm3) fun m4 hm4 =>
    hMap0 (st + 88#64) (M0 ⋆ M1 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m4 _ (by fperm hm4) fun m5 hm5 =>
    hMap0 (st + 112#64) (M0 ⋆ M1 ⋆ M2 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m5 _ (by fperm hm5) fun m6 hm6 =>
    hMap0 (st + 136#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ S0 ⋆ S1 ⋆ Rf0) m6 _ (by fperm hm6) fun m7 hm7 =>
    hPset0 (st + 160#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S1 ⋆ Rf0) m7 _ (by fperm hm7) fun m8 hm8 =>
    hPset0 (st + 184#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ Rf0) m8 _ (by fperm hm8) fun m9 hm9 =>
      ⟨env, envVer, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ lkNameGenMem (st + 24#64) 1#64 0#64 ⋆
        M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rcore, by dsimp only [Rf0] at hm9; fperm hm9,
        fun m10 hm10 => hQ st' ex m10 hp (by
          have hst := lkTcStateMem_to_region216_p (st := st) (m := m10) (R := Rcore)
            (by unfold lkTcStateMem; dsimp only [M0, M1, M2, M3, M4, S0, S1] at hm10; fperm hm10)
          dsimp only [Rcore] at hst; fperm hst)⟩

/-! ## 3. Direct Upstream `SF-3b` Instantiation & Full-Freeing Plain Driver WPs -/

/-- Bounded-8 CIC soundness + False-consistency witness for a decoded declaration stream `ds`. -/
@[expose] def SfStreamSoundB8 (ds : List LkDecl) : Prop :=
  ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
    WFStd3B (fun k => k ≤ 8) bud' env' ∧ WFStd3StdHooks env' ∧ TrEnvStd3 lkenv' env' ∧
    EnvFreshAligned lkenv' env' ∧ LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
    (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (¬ ∃ (e : LkExpr) (t : VExpr), TrExpr env' lkenv' [] .empty e t ∧
        HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t (.const stdFalseName [])))

/-- Bounded-8 CIC soundness + False-consistency witness for raw `LKSF` input bytes `bs`. -/
@[expose] def SfBytesSoundB8 (bs : List UInt8) : Prop :=
  ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundB8 ds

private theorem sfWriteOptU64_mono_p {a v : BitVec 64} {m : Mem 64} {K1 K2 : Mem 64 → Prop}
    (hi : ∀ m', K1 m' → K2 m') (h : sfWriteOptU64 a v m K1) : sfWriteOptU64 a v m K2 := by
  dsimp only [sfWriteOptU64] at h ⊢
  by_cases ha : a = 0#64
  · rw [ite_eq_left ha] at h ⊢; exact hi _ h
  · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩

/-- **Full-Freeing CPS Soundness for `lkSfCheckDeclsHooksSpec` (ANY `SpecMono S_stDest`, including
full-freeing `lkTcStateDestroyExtSpec` & `sfTcStateDestroyGenSpec`!)**:
eliminates `SfTcStateFrameOk.stDest_pres` completely because CIC soundness (`WFStd3B`,
`WFStd3StdHooks`, `TrEnvStd3`, `EnvFreshAligned`, `LkSingleFileSeqStd3`, consistency) is already
established before `lk_tc_state_destroy` runs! -/
theorem lkSfCheckDeclsHooksSpec_sound_bounded_ext {CanonAxOk : LkAxiomVal → Prop}
    {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
      S_declIn (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest S_declOut
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundB8 ds))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundB8 ds) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨upEnv, R0, hm0, hbr⟩
  refine ⟨upEnv, R0, hm0, ?_⟩
  by_cases hu : upEnv ≠ 0#64
  · rw [ite_eq_left hu] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hu] at hbr ⊢
  by_cases hnd : BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hnd] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hnd] at hbr ⊢
  have hmCore0 : (LkLiveHeapInvCore rt H0 ⋆
      (lkEnvLiveMem H0 envPtr {} ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0 := by fperm hEmptyMem
  refine hMh.mal_mono _ _ _ _ _ _
    (hMh.mal_pres (kept := []) (by decide) hmCore0 (fun _ h => by cases h) hbr)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hs : stRaw = 0#64
  · rw [ite_eq_left hs] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hs] at h1 ⊢
  obtain ⟨hm1a, hOwnSt1, _, _⟩ := hSt1 hs
  have hOwn1 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1 := fun bp hbp => by
    simp only [List.mem_singleton] at hbp; subst hbp; exact hOwnSt1
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆
      (sfScratchPad 216#64 stRaw ⋆ lkEnvLiveMem H0 envPtr {} ⋆
       SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine lkTcStateInitSpec_mono _ _ _ _ _ _ (lkTcStateInitSpec_pres hm1 hOwn1 h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢
  obtain ⟨hm2a, hOwn2⟩ := hOk2 hok
  have hm2 : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr {} ⋆
      sfTcStateInitMem stRaw rt pool envPtr ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      sfScratchPad 216#64 stRaw ⋆ F0) m2 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm2a
  rcases h2 with ⟨dsP, hlenP, hfitP, hlp2⟩
  have hdsLen : (BitVec.ofNat 64 ds.length).toNat = ds.length := by
    have hle := (sfDecodeFilePure_supported hDec).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold sfMaxTableItems at hle; omega)]
  have hlenP' : dsP.length = ds.length := hlenP.trans hdsLen
  refine ⟨dsP, hlenP, hfitP, ?_⟩
  have hLpOut := lkSfDeclLoopSpec_sound_bounded hOutM hDec hPol hlenP' (hStep stRaw)
    hLive0 hOwn2 hm2 hlp2
  refine lkSfDeclLoopSpec_mono hOutM hLpOut fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  refine hStDM _ _ _ _ _ _ h3 fun () _ h4 =>
    hMh.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩
  obtain ⟨bud', lkenv', env', _, _, _, _, _, _, _, hwfB', hsh', htr', hal', hSeq', hCons'⟩ :=
    hRes3 hrc0
  exact ⟨bud', lkenv', env', hwfB', hsh', htr', hal', hSeq', hCons'⟩

/-- **Full-Freeing CPS Soundness for `lkSfCheckFileFromEmptySpec`** (ANY `SpecMono S_stDest`,
shared by BOTH Plain and Mode-V drivers!). -/
theorem lkSfCheckFileFromEmptySpec_sound_bounded_ext {CanonAxOk : LkAxiomVal → Prop}
    {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
      lkEnvDestroySpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
        S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
        S_declOut)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundB8 ds))
      (fun _ _ _ _ => False) := by
  have hFileHeap := sfCheckFileEmptyHeapOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundB8 ds) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps] at hPre ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right hrt] at hPre ⊢
  have hm0 : (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0 := by fperm hArr0
  refine hFileHeap.mheap.mal_mono _ _ _ _ _ _
    (hFileHeap.mheap.mal_pres (kept := []) (by decide) hm0 (fun _ h => by cases h) hPre)
    fun ⟨envRaw, ⟨⟩⟩ m1 ⟨h1, hE1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases henv : envRaw = 0#64
  · rw [ite_eq_left henv] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right henv] at h1 ⊢
  obtain ⟨hm1a, _, _, _⟩ := hE1 henv
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region envRaw 64 ⋆
      (sfScratchPad 64#64 envRaw ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine hFileHeap.envInit_mono _ _ _ _ _ _ (hFileHeap.envInit_empty henv hm1 h1)
    fun () m2 ⟨h2, hm2⟩ => ?_
  have hm2' : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envRaw {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ (sfScratchPad 64#64 envRaw ⋆ F0)) m2 := by fperm hm2
  have hDcl := lkSfCheckDeclsHooksSpec_sound_bounded_ext hDec hPol hStDM hOutM (hStep envRaw)
    hLive0 hm2' h2
  refine lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitSpec_mono hStDM hOutM _ _ _ _ _ _ hDcl fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  exact hFileHeap.envDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
    hFileHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, hRes3⟩

theorem lkSfArenaBuf_to_region88 {ab d0 d1 m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64}
    {m8 m9 : BitVec 32} {m : Mem 64}
    (h : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) m0 m1 m2 m3 m4 m5 m6 m7 m8 m9) m) :
    region ab 88 m := by
  have h80 : (region ab 80 ⋆ (cell (t := i32) (ab + 80#64) m8 ⋆
      cell (t := i32) (ab + 84#64) m9)) m :=
    sf_array64_to_region (vs := [d0, d1, m0, m1, m2, m3, m4, m5, m6, m7]) (by simp) (by
      unfold lkSfModeVSpecMem at h; simp only [array64, BitVec.add_assoc] at h ⊢; framecalc using h)
  have h4a : (region (ab + 80#64) 4 ⋆ (region ab 80 ⋆ cell (t := i32) (ab + 84#64) m9)) m :=
    sep_mono (fun _ => cell_to_region (b := 4)) (by fperm h80)
  have h4b : (region (ab + 84#64) 4 ⋆ (region ab 80 ⋆ region (ab + 80#64) 4)) m :=
    sep_mono (fun _ => cell_to_region (b := 4)) (by fperm h4a)
  have h84 : (region ab 84 ⋆ region (ab + 84#64) 4) m :=
    sf_region_merge (a := ab) (n₁ := 80) (n₂ := 4) (by decide) (by fperm h4b)
  have h88 : (region ab 88 ⋆ emp) m :=
    sf_region_merge (a := ab) (n₁ := 84) (n₂ := 4) (by decide) (by rw [sep_emp]; exact h84)
  rwa [sep_emp] at h88

theorem sfWriteOptU64_preserves_frame {outPtr v : BitVec 64} {G F : Mem 64 → Prop} {m : Mem 64}
    {K : Mem 64 → Prop}
    (hBuf : (G ⋆ (if outPtr = 0#64 then emp else fun m' => ∃ old : BitVec 64, cell64 outPtr old m')
      ⋆ F) m) (hW : sfWriteOptU64 outPtr v m K) :
    sfWriteOptU64 outPtr v m (fun m' => K m' ∧ ∃ Rf, (G ⋆ Rf) m') := by
  dsimp only [sfWriteOptU64] at hW ⊢
  by_cases h0 : outPtr = 0#64
  · rw [ite_eq_left h0] at hW hBuf ⊢; exact ⟨hW, F, by fperm hBuf⟩
  · rw [ite_eq_right h0] at hW hBuf ⊢
    rcases hW with ⟨old, R, hm, hk⟩; obtain ⟨mC, mR, hu, hd, hC, hR⟩ := sep_iff.mp hm
    refine ⟨old, Eq mR, sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩, fun m' hm' => ?_⟩
    obtain ⟨mC', mR', hu', hd', hC', hR'⟩ := sep_iff.mp hm'; subst hR'
    have hP0 : ((G ⋆ F) ⋆ region outPtr 8) m := by
      have t2 := sep_mono (P' := region outPtr 8) (fun _ ⟨_, hc⟩ => cell_to_region (b := 8) hc)
        (by fperm hBuf : ((fun m1 => ∃ old0 : BitVec 64, cell64 outPtr old0 m1) ⋆ (G ⋆ F)) m)
      fperm t2
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i : Nat, i < 8 ∧ k = outPtr + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff) (fun _ hc => region_mem_iff (cell_to_region (b := 8) hc))
      hP0 (sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩) (sep_iff.mpr ⟨mC', mR, hu', hd', hC', rfl⟩)
    exact ⟨hk m' (sep_iff.mpr ⟨mC', mR, hu', hd', hC', hR⟩), F ⋆ cell64 outPtr v, by fperm hRep⟩

theorem lkSfRunArenaDecodedSpec_mono_p
    {S_modeV S_plain : Spec [i64, i64, i64, i64, i64] [i32]}
    (hMvM : SpecMono S_modeV) (hPlM : SpecMono S_plain) :
    SpecMono (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
      S_modeV S_plain
      (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)) := by
  rintro ⟨rt0, fp, fl, mv, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfRunArenaDecodedSpec, lkCps] at h ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hab : ab = 0#64
  · rw [ite_eq_left hab] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hab] at h1 ⊢
  rcases h1 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, hk2⟩
  refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, fun m2 hm2 => ?_⟩
  refine univDecodeFileSpec_mono lkDecodeModel _ _ _ _ _ _ (hk2 m2 hm2) fun ⟨drc, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢
  by_cases hdrc : drc ≠ 0#32
  · rw [ite_eq_left hdrc] at h3 ⊢; exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 => hi _ m4
  rw [ite_eq_right hdrc] at h3 ⊢
  let Ktail (Q : Post [i64]) (rc : BitVec 32) (m4 : Mem 64) : Prop :=
    lkCps (univFreeModeVSpecSpec lkDecodeModel) (rt0, ab + 16#64, ()) (fun () m5 =>
      ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) m5 ∧
        lkCps (univFreeObjArraySpec lkDecodeModel) (rt0, d5, n5, ()) (fun () m6 =>
          lkCps c0MheapFreeSpec (rt0, ab, ()) (fun () m7 => Q (rc.setWidth 64, ()) m7) m6) m5) m4
  have hTail : ∀ rc m4, Ktail Q1 rc m4 → Ktail Q2 rc m4 := fun rc m4 h4 =>
    univFreeModeVSpecSpec_mono lkDecodeModel _ _ _ _ _ _ h4 fun () _ ⟨d5, n5, Rd5, hm5, h5⟩ =>
      ⟨d5, n5, Rd5, hm5, univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ h5 fun () _ h6 =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h6 fun () m7 => hi _ m7⟩
  by_cases hmv : mv ≠ 0#64
  · rw [ite_eq_left hmv] at h3 ⊢
    refine univDecodeModeVBlobSpec_mono lkDecodeModel _ _ _ _ _ _ h3
      fun ⟨mrc, ⟨⟩⟩ m3b ⟨decls, nDecls, Rd, hm3b, h3b⟩ => ⟨decls, nDecls, Rd, hm3b, ?_⟩
    dsimp only at h3b ⊢
    by_cases hmrc : mrc ≠ 0#32
    · rw [ite_eq_left hmrc] at h3b ⊢
      exact univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ h3b fun () _ h4 =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 => hi _ m5
    · rw [ite_eq_right hmrc] at h3b ⊢; exact hMvM _ _ _ _ _ _ h3b fun ⟨rc, ⟨⟩⟩ m4 => hTail rc m4
  · rw [ite_eq_right hmv] at h3 ⊢; rcases h3 with ⟨decls, nDecls, Rd, hm3, hPl⟩
    exact ⟨decls, nDecls, Rd, hm3, hPlM _ _ _ _ _ _ hPl fun ⟨rc, ⟨⟩⟩ m4 => hTail rc m4⟩

/-- Shorthand for Plain-mode `lkSfCheckArenaNativeSpec` parameterized by `(S_stDest, S_declIn)`. -/
abbrev lkSfPlainArenaSpec (S_stDest : Spec [i64] [])
    (S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  lkSfCheckArenaNativeSpec lkRtInitSpec lkRtAddRegionSpec
    (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel) sfModeVBotSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
          S_declIn))
      (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
    lkRtDestroySpec

section PlainDrivers
variable {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
  {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
  (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
include deps api hL2Sub hL1Le hndRt hfl hsc

/-- **Top-Level Zero-Bridge Full-Freeing Plain Arena Driver WP
(`lk_sf_check_arena_native_plain_driver_wp`)**:
executes compiled `lk_sf_check_arena_native.body` directly in `sfCanonΓ` (`lkSfFullMod` AND SWAR
`lkSfFullSwarMod`) with ANY `SpecMono S_stDest` and ZERO `hRun`/`hFileHeap`/`hTcSt`/`hRtInitFile`/
`hAddRegFile`/`hMalAbPres`/`hDecC`! -/
theorem lk_sf_check_arena_native_plain_driver_wp
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : ∀ ds, sfDecodeFilePure bs = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundB8 bs))
      (fun _ _ _ _ => False) := by
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroySpec_mono_d2
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitSpec_mono hStDM hOutM)
  have hRunM := lkSfRunArenaDecodedSpec_mono_p sfModeVBotSpec_mono hFileM
  refine lk_sf_check_arena_native_wp ro _ _
    lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2 hRunM lkRtDestroySpec_mono_d2
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    (sfCanonΓ_has_run_arena_decoded_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_init_real api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        hfl hsc (Nat.le_refl _))
      hStDM hStDXf hStD hOutM hDeclOut sfModeVBotSpec_mono sf3b_has_modeV_bot)
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
      (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ ?_
  dsimp only [lkSfPlainArenaSpec, lkSfCheckArenaNativeSpec, lkCps] at hPre ⊢
  refine sfWriteOptU64_mono_p (fun m1 ⟨h1, Rf1, hm1⟩ => ?_)
    (sfWriteOptU64_preserves_frame (G := bytes filePtr bs ⋆ region slabPtr slabLen.toNat)
      (by fperm hFileBuf0) hPre)
  by_cases hsp : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
  · rw [ite_eq_left hsp] at h1 ⊢; exact ⟨h1, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hsp] at h1 ⊢
  have ⟨hspNe, hultF⟩ := not_or.mp hsp
  have hultF' : slabLen.ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
  refine lkRtInitSpec_mono_d2 _ _ _ _ _ _
    (sf_rtInit_file_pres (filePtr := filePtr) (bs := bs) hspNe hultF' ⟨Rf1, by fperm hm1⟩ h1)
    fun () m2 ⟨h2, hFile2⟩ =>
    lkRtAddRegionSpec_mono_d2 _ _ _ _ _ _
      (sf_addReg_file_pres (filePtr := filePtr) (bs := bs) hultF' hFile2 h2)
      fun ⟨ok, ⟨⟩⟩ m3 ⟨h3, hOk3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hok : ok = 0#64
  · rw [ite_eq_left hok] at h3 ⊢
    exact lkRtDestroySpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 hq =>
      ⟨hq, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hok] at h3 ⊢
  have hRunS : lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
      sfModeVBotSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitSpec S_stDest
          S_declOut))
      (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)
      (slabPtr, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m3
      (fun (rc64, ()) m4 =>
        (∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m4 ∧
          lkCps lkRtDestroySpec (slabPtr, ()) (fun () m5 =>
            Q (if rc64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc64, ()) m5) m4) ∧
        (rc64 = 0#64 → SfBytesSoundB8 bs))
      (fun _ _ _ _ => False) := by
    dsimp only [lkSfRunArenaDecodedSpec, lkCps] at h3 ⊢
    refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ (sf_malAb_file_pres (hOk3 hok) h3)
      fun ⟨ab, ⟨⟩⟩ mA ⟨hA, hAb⟩ => ?_
    dsimp only at hA ⊢
    by_cases hab : ab = 0#64
    · rw [ite_eq_left hab] at hA ⊢; exact ⟨hA, fun h0 => absurd h0 (by decide)⟩
    rw [ite_eq_right hab] at hA ⊢
    obtain ⟨RfA, hmFileA⟩ := hAb hab
    rcases hA with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hmA, hkB⟩
    obtain ⟨mBlkA, mRabA, huA, hdA, hBlkA, hRabA⟩ := sep_iff.mp hmA
    have hmAEq : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
        lkSfModeVSpecMem (ab + 16#64) m0v m1v m2v m3v m4v m5v m6v m7v m8v m9v ⋆ Eq mRabA) mA :=
      sep_iff.mpr ⟨mBlkA, mRabA, huA, hdA, hBlkA, rfl⟩
    refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Eq mRabA, hmAEq,
      fun mB hmB => ?_⟩
    have hmBRab : (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
        lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ Rab)
        mB := sep_mono_r (fun _ h => h ▸ hRabA) hmB
    have hFileB : ∃ RfB, (bytes filePtr bs ⋆ RfB) mB := by
      have hRep := sep_sameDom_replace
        (dom := fun k => ∃ i : Nat, i < 88 ∧ k = ab + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff) (fun _ hb => region_mem_iff (lkSfArenaBuf_to_region88 hb))
        (by fperm hmFileA : ((bytes filePtr bs ⋆ RfA) ⋆ region ab 88) mA) hmAEq hmB
      exact ⟨RfA ⋆ (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
        lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32),
        by fperm hRep⟩
    have hDC := (lk_sf_decode_file_contract slabPtr filePtr ab (ab + 8#64) bs).dec_sound
      hBsFit hFileB (hkB mB hmBRab)
    refine univDecodeFileSpec_mono lkDecodeModel _ _ _ _ _ _ hDC fun ⟨drc, ⟨⟩⟩ mC ⟨hC, hDecR⟩ => ?_
    dsimp only at hC ⊢
    by_cases hdrc : drc ≠ 0#32
    · rw [ite_eq_left hdrc] at hC ⊢
      exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hC fun () mD hD =>
        ⟨hD, fun h0 => absurd ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff drc).mp h0) hdrc⟩
    rw [ite_eq_right hdrc] at hC ⊢
    obtain ⟨ds, declsPtr, ptrs, H0, F0, hPure, _, ⟨RdA, hmA'⟩, hLive0, hArr0⟩ :=
      hDecR (Classical.not_not.mp hdrc)
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)] at hC ⊢
    rcases hC with ⟨decls, nDecls, Rd, hmC, hPlain⟩
    have hdeclsEq : decls = declsPtr :=
      Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmC⟩ ⟨_, by fperm hmA'⟩
    have hnEq : nDecls = BitVec.ofNat 64 ds.length :=
      Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmC⟩ ⟨_, by fperm hmA'⟩
    subst hdeclsEq; subst hnEq
    refine ⟨decls, BitVec.ofNat 64 ds.length, Rd, hmC, ?_⟩
    have hFileOut := lkSfCheckFileFromEmptySpec_sound_bounded_ext hPure (hStreamPol ds hPure)
      hStDM hOutM (fun eR sR => hStep eR sR decls) hLive0 hArr0 hPlain
    refine hFileM _ _ _ _ _ _ hFileOut fun ⟨rc, ⟨⟩⟩ mD ⟨hD, hResD⟩ => ?_
    refine univFreeModeVSpecSpec_mono lkDecodeModel _ _ _ _ _ _ hD
      fun () mE ⟨d5, n5, Rd5, hmE, hE⟩ =>
      ⟨d5, n5, Rd5, hmE, univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ hE fun () _ hF =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hF fun () mG hqG =>
          ⟨hqG, fun hrc64 =>
            ⟨ds, hPure, hResD ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff rc).mp hrc64)⟩⟩⟩
  refine hRunM _ _ _ _ _ _ hRunS fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨leaked, Rl, hm4, hdest⟩, hRes4⟩ =>
    ⟨leaked, Rl, hm4, lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hdest fun () m5 hq5 =>
      ⟨hq5, fun hrc0 => ?_⟩⟩
  by_cases hlk : rc = 0#64 ∧ leaked ≠ 0#64
  · rw [ite_eq_left hlk] at hrc0; exact absurd hrc0 (by decide)
  · rw [ite_eq_right hlk] at hrc0; exact hRes4 hrc0

/-- Specialization of `lk_sf_check_arena_native_plain_driver_wp` with full-freeing
`S_stDest := lkTcStateDestroyExtSpec` (backed by `lkDecExtCoreSpec` / `lk_dec_ext_uncond_wp`)! -/
theorem lk_sf_check_arena_native_plain_driver_ext_wp
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : ∀ ds, sfDecodeFilePure bs = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec lkTcStateDestroyExtSpec S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundB8 bs))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_driver_wp deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _))
    hOutM hDeclOut hBsFit hFileBuf0 hStreamPol hStep hPre

/-- **Direct Upstream `SF-3b` Instantiation (`lk_sf_check_arena_native_plain_sf3b_wp`)**:
instantiates `UnivAddDeclIndWp.lk_sf_check_arena_native_decoded_sound_bounded` directly against
real compiled `sfCanonΓ` (`lkSfFullMod` AND SWAR `lkSfFullSwarMod`)! -/
theorem lk_sf_check_arena_native_plain_sf3b_wp
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : ∀ ds, sfDecodeFilePure bs = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec (sfTcStateDestroyNonFreeSpec slabPtr) S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundB8 bs))
      (fun _ _ _ _ => False) := by
  cases hge : slabLen.ult 4096#64
  · refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m0
      (lk_sf_check_arena_native_decoded_sound_bounded ro
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
        (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
        lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2 lkRtDestroySpec_mono_d2
        (univDecodeModeVBlobSpec_mono lkDecodeModel) sfModeVBotSpec_mono
        (univFreeModeVSpecSpec_mono lkDecodeModel) (univFreeObjArraySpec_mono lkDecodeModel) hOutM
        (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
          (by decide) (by decide) (by decide) (by decide))
        (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
          (by decide) (by decide) (by decide) (by decide))
        (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
          (by decide) (by decide) (by decide) (by decide))
        (sfCanonΓ_has_run_arena_decoded_gen deps api hL2Sub modeV ro hL1Le hndRt
          lkTcStateInitSpec_mono (fun _ _ _ _ _ h => h)
          (sfL2_has_tc_state_init_real api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
            hfl hsc (Nat.le_refl _))
          (sfTcStateDestroyNonFreeSpec_mono slabPtr) (fun _ _ _ _ _ h => h)
          (sfL2_has_tc_state_destroy_nonFree api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
            hfl hsc (Nat.le_refl _) slabPtr)
          hOutM hDeclOut sfModeVBotSpec_mono sf3b_has_modeV_bot)
        hBsFit hFileBuf0 (fun hsp hge' => sf_rtInit_file_pres hsp hge')
        (sf_addReg_file_pres hge) sf_malAb_file_pres hStreamPol
        (fun ab => lk_sf_decode_file_contract slabPtr filePtr ab (ab + 8#64) bs)
        (sfCheckFileEmptyHeapOk_real slabPtr) (sfTcStateFrameOk_real slabPtr) hStep hPre)
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨hq, hres⟩
    refine ⟨hq, fun h0 => ?_⟩
    obtain ⟨ds, bud', lkenv', env', h1, h2, h3, h4, h5, h6, h7⟩ := hres h0
    exact ⟨ds, h1, bud', lkenv', env', h2, h3, h4, h5, h6, h7⟩
  · exact lk_sf_check_arena_native_plain_driver_wp deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      (sfTcStateDestroyNonFreeSpec_mono slabPtr) (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_destroy_nonFree api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        hfl hsc (Nat.le_refl _) slabPtr)
      hOutM hDeclOut hBsFit hFileBuf0 hStreamPol hStep hPre

/-- **`lkSfArenaAbi` `hbodySpec` Bridge (Eliminating `hFileBuf0`!)**:
unpacks `arenaMem inBufs ⋆ arenaMem scrBufs` directly from `lkSfArenaAbi slabLen` into
`lk_sf_check_arena_native_plain_driver_wp` and delivers BOTH `LkSingleFileNativePostStd3` and
`SfBytesSoundB8 ins[0]!`! -/
theorem lk_sf_check_arena_native_plain_hbody_bridge
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStreamPol : ∀ ds, sfDecodeFilePure ins[0]! = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec S_stDest S_declIn
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun _ _ => True) (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : Array (List UInt8),
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          LkSingleFileNativePostStd3 (fun xs => (sfDecodeFilePure xs[0]!).getD []) ins
            ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundB8 ins[0]!))
      (fun _ _ _ _ => False) := by
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | _⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by
    have h0 := hgi 0 (by omega); rw [getElem!_pos ins 0 (by omega)]; exact h0
  have hsb : sb = List.replicate slabLen 0 := by
    have h0 := hgs 0 (by simp [lkSfArenaAbi, NativeAbi.ofArgs])
    simpa [lkSfArenaAbi, NativeAbi.ofArgs] using h0
  subst hfb; subst hsb
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    have h := hnwi (filePtr, ins[0]!) (by simp); dsimp only at h; omega
  have hArgs : nativeArgs [(filePtr, ins[0]!)] [(slabPtr, List.replicate slabLen 0)]
      (lkSfArenaAbi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length,
        0#64, 0#64, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbi, NativeAbi.ofArgs, List.length_replicate]; rfl
  rw [hArgs] at hPre ⊢
  have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  have hFileBuf0 : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp
       else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆ emp) m0 := by
    rw [hSlabTn, ite_eq_left rfl, sep_emp, sep_emp]
    dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp] at hm
    exact sep_mono_r (fun _ hr => ⟨List.replicate slabLen 0, List.length_replicate, hr.symm⟩) hm
  have hDrv := lk_sf_check_arena_native_plain_driver_wp deps api hL2Sub modeV ro hL1Le
    hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0 hStreamPol (hStep slabPtr) hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m0 hDrv
  rintro ⟨rc64, ⟨⟩⟩ m' ⟨_, hRes⟩
  refine ⟨#[], ArenaReadsOuts.empty, lkSingleFileNativePostStd3_of_seq fun hrc0 => ?_, hRes⟩
  obtain ⟨ds, hPure, _, lkenv', env', _, _, _, _, hSeq', _⟩ := hRes hrc0
  exact ⟨lkenv', env', by simpa [hPure] using hSeq'⟩

end PlainDrivers

/-! ## 4. Genuine Positive Concrete Finite-`Mem 64` Non-Vacuity Witnesses -/

/-- Concrete finite `Mem 64` holding a `262144`-byte zeroed slab at `0x100000` followed immediately
by `bs` at `0x140000` (contiguous, non-wrapping, zero host pointers!). -/
@[expose] def nvPlainArenaMem (bs : List UInt8) : Mem 64 :=
  (List.replicate sfSlabLen 0 ++ bs).At 0x100000#64

theorem nvPlainArenaMem_split {bs : List UInt8} (hfit : sfSlabLen + bs.length ≤ 2 ^ 64) :
    (region 0x100000#64 sfSlabLen ⋆ bytes 0x140000#64 bs) (nvPlainArenaMem bs) := by
  have hsp := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8)) bs 0x100000#64
    (by simpa [List.length_replicate] using hfit)
  rw [List.length_replicate, show (0x100000#64 : BitVec 64) + BitVec.ofNat 64 sfSlabLen =
    0x140000#64 by decide] at hsp
  have hEq : (Eq ((List.replicate sfSlabLen (0 : UInt8)).At 0x100000#64) ⋆
      bytes 0x140000#64 bs) (nvPlainArenaMem bs) := by
    unfold nvPlainArenaMem bytes; exact hsp ▸ rfl
  exact sep_mono (fun _ hr => ⟨List.replicate sfSlabLen 0, List.length_replicate, hr.symm⟩) hEq

/-- Bracket a fresh `mheapMallocObjSpec` + inner step + `mheapFreeObjSpec` into
`lkDecodeModel.PreservesRoots` for all pre-existing roots AND raw allocations. -/
theorem lkDecode_preservesRoots_malloc_free {st0 st1 st2 st3 : DecodeSt} {roots : Bag}
    {p : BitVec 64}
    (h1 : lkDecodeModel.PreservesRoots st0 st1 roots)
    (hFresh : ∀ q sz tk, lkDecodeModel.rawLive st0 q sz tk → q ≠ p)
    (h2 : lkDecodeModel.PreservesRoots st1 st2 roots)
    (h3 : lkDecodeModel.PreservesRootsExcept st2 st3 roots p) :
    lkDecodeModel.PreservesRoots st0 st3 roots :=
  ⟨fun q v hq hd => h3.1 q v hq (h2.1 q v hq (h1.1 q v hq hd)),
   fun q sz tk hl => h3.2 q sz tk (hFresh q sz tk hl) (h2.2 q sz tk (h1.2 q sz tk hl))⟩

/-- Reusable witness discharging `lkSfCheckFileFromEmptySpec` over `SF-C1`'s `lkDecodeModel.inv`
on empty declarations (`decls = 0#64`, `nDecls = 0#64`) for ANY `pool`, `hooks`, and framed `R`
(shared by Plain and Mode-V concrete witnesses!). -/
theorem lkSfCheckFileEmpty_decode_witness {rt pool hooks : BitVec 64}
    {st0 : DecodeSt} {roots : Bag} {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64)
    (hm0 : (lkDecodeModel.inv rt st0 roots ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st0 st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆ R) m' → Q (rc, ()) m') :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitDecodeSpec
        lkTcStateDestroyDecodeSpec (fun _ _ _ _ => False))
      (rt, pool, 0#64, 0#64, hooks, ()) m0 Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps]
  rw [ite_eq_right hrtNe]
  refine lkDecodeInv_mheap_malloc ⟨by decide, st0, roots, R, hm0,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      exact hQ 15#32 stO bagEmpty mO hpO (by rw [bagAdd_empty_left]; exact hmO),
    fun envRaw st1 tokE m1 henvNe hp1 hEnvLive hEnvFresh hm1 => ?_⟩
  dsimp only; rw [ite_eq_right henvNe]
  have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
  rw [h64] at hEnvLive hm1
  obtain ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, hm1E⟩ :=
    sf_region64_to_env (env := envRaw) (m := m1) (by fperm hm1)
  refine ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, _, by fperm hm1E, fun m2 hm2 => ?_⟩
  have hEnvDone : ∀ (rc : BitVec 32) (stD : DecodeSt) (exD : Bag) (mD : Mem 64),
      lkDecodeModel.PreservesRoots st1 stD roots →
      lkDecodeModel.rawLive stD envRaw 64 tokE →
      (lkDecodeModel.inv rt stD (bagAdd exD roots) ⋆
       lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
       lkDecodeModel.rawSlack envRaw 64 tokE ⋆ R) mD →
      lkCps lkEnvDestroySpec (rt, envRaw, ()) (fun () mE =>
        lkCps c0MheapFreeSpec (rt, envRaw, ()) (fun () mF => Q (rc, ()) mF) mE) mD := by
    intro rc stD exD mD hpD henvD hmD
    refine ⟨0#64, 0#64, 0#64, 0#64, 256#32, 0#32, 0#64, 0#64, 0#64,
      lkDecodeModel.inv rt stD (bagAdd exD roots) ⋆ lkDecodeModel.rawSlack envRaw 64 tokE ⋆ R,
      by fperm hmD, fun mE hmE => ?_⟩
    have hmEReg := sf_env_to_region64 (m := mE) (by fperm hmE)
    exact lkDecodeInv_mheap_free ⟨stD, bagAdd exD roots, 64, tokE, R, henvD, by fperm hmEReg,
      fun stF mF hpF hmF => hQ rc stF exD mF
        (lkDecode_preservesRoots_malloc_free hp1 hEnvFresh hpD
          (hpF.mono fun _ hq => bagAdd_pos_right hq)) hmF⟩
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, henvNe⟩)]
  refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hm2; fperm hm2, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
    ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∧ (0#64 : BitVec 64) = 0#64))]
  refine lkDecodeInv_mheap_malloc ⟨by decide, st1, roots,
    lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
    lkDecodeModel.rawSlack envRaw 64 tokE ⋆ R, by fperm hm2,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      exact hEnvDone 15#32 stO bagEmpty mO hpO (hpO.2 envRaw 64 tokE hEnvLive)
        (by rw [bagAdd_empty_left]; fperm hmO),
    fun stRaw st2 tokS m3 hstNe hp2 hStLive hStFresh hm3 => ?_⟩
  dsimp only; rw [ite_eq_right hstNe]
  have h216 : (216#64 : BitVec 64).toNat = 216 := rfl
  rw [h216] at hStLive hm3
  refine ⟨0#64, lkDecodeModel.inv rt st2 roots ⋆
    lkEnvStructMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 ⋆
    cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) 0#64 ⋆
    lkDecodeModel.rawSlack envRaw 64 tokE ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆ R,
    by rw [ite_eq_right henvNe]; unfold lkEnvFullMem at hm3; fperm hm3, fun m4 hm4 => ?_⟩
  rw [ite_eq_right henvNe] at hm4
  refine ⟨st2, roots, _, by unfold lkTcStateInitPreNgen at hm4; fperm hm4,
    fun stO exO m5 hpO hm5 => ?_, fun nm st3 ex3 m5 _ hp3 hm5 => ?_⟩
  · dsimp only; simp only [↓reduceIte]
    have hm5Reg : (lkDecodeModel.inv rt stO (bagAdd exO roots) ⋆ region stRaw 216 ⋆
        lkDecodeModel.rawSlack stRaw 216 tokS ⋆
        (lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
         lkDecodeModel.rawSlack envRaw 64 tokE ⋆ R)) m5 := by
      have hst := lkTcStateMem_to_region216_p (st := stRaw) (m := m5)
        (R := lkDecodeModel.inv rt stO (bagAdd exO roots) ⋆
          lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
          lkDecodeModel.rawSlack envRaw 64 tokE ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆ R)
        (by unfold lkTcStateMem lkEnvFullMem; fperm hm5)
      fperm hst
    exact lkDecodeInv_mheap_free ⟨stO, bagAdd exO roots, 216, tokS, _,
      hpO.2 stRaw 216 tokS hStLive, hm5Reg, fun stF mF hpF hmF =>
        have hpS := lkDecode_preservesRoots_malloc_free hp2 hStFresh hpO
          (hpF.mono fun _ hq => bagAdd_pos_right hq)
        hEnvDone 15#32 stF exO mF hpS (hpS.2 envRaw 64 tokE hEnvLive) (by fperm hmF)⟩
  · dsimp only; simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    refine ⟨[], rfl, by decide, ?_⟩
    dsimp only [lkSfDeclLoopSpec]
    refine lkTcStateDestroyDecode_emptyCaches (st0 := st3) (roots := bagAdd ex3 roots)
      (by unfold lkTcStateMem; fperm hm5) fun st4 ex4 m6 hp4 hm6 => ?_
    exact lkDecodeInv_mheap_free ⟨st4, bagAdd ex4 (bagAdd ex3 roots), 216, tokS,
      lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
      lkDecodeModel.rawSlack envRaw 64 tokE ⋆ R,
      hp4.2 stRaw 216 tokS (hp3.2 stRaw 216 tokS hStLive),
      by unfold lkEnvFullMem; fperm hm6,
      fun stF mF hpF hmF => by
        have hpS := lkDecode_preservesRoots_malloc_free hp2 hStFresh
          (hp3.trans hp4.of_add_right)
          (hpF.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
        rw [← bagAdd_assoc] at hmF
        exact hEnvDone 0#32 stF (bagAdd ex4 ex3) mF hpS (hpS.2 envRaw 64 tokE hEnvLive)
          (by fperm hmF)⟩

section PlainWitnesses
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
include deps api hL2Sub hL1Le hndRt

/-- **Genuine Positive Concrete Finite-`Mem 64` Non-Vacuity Witness (1/2 — Full Driver Chain):**
steps compiled `lk_sf_check_arena_native.body` in `sfCanonΓ` on `nvPlainArenaMem nvEmptyLksfBytes`
through `lk_rt_init` → `lk_rt_add_region` → `SF-C1`'s `univDecodeFileSpec` →
`lk_sf_check_file_from_empty` → `lk_env_init` → `lk_tc_state_init` → `lk_tc_state_destroy` →
`lk_env_destroy` → `univFreeModeVSpecSpec` → `univFreeObjArraySpec` → `lk_rt_destroy`! -/
theorem nv_plain_arena_driver_concrete_mem (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) :
    let m0 := nvPlainArenaMem nvEmptyLksfBytes
    (bytes 0x140000#64 nvEmptyLksfBytes ⋆ region 0x100000#64 sfSlabLen) m0 ∧
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140000#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0#64, 0#64, ()) m0
      (fun (rc64, ()) _ =>
        rc64 = 0#64 →
          ∃ (ds : List LkDecl) (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
            sfDecodeFilePure nvEmptyLksfBytes = some ds ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧
            WFStd3StdHooks env' ∧ TrEnvStd3 lkenv' env' ∧ EnvFreshAligned lkenv' env' ∧
            LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env')
      (fun _ _ _ _ => False) := by
  let slabPtr : BitVec 64 := 0x100000#64
  let filePtr : BitVec 64 := 0x140000#64
  let m0 := nvPlainArenaMem nvEmptyLksfBytes
  have hm0 : (bytes filePtr nvEmptyLksfBytes ⋆ region slabPtr sfSlabLen) m0 := by
    have h := nvPlainArenaMem_split (bs := nvEmptyLksfBytes) (by decide); fperm h
  let S_declBot : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun _ _ _ _ => False
  have hDeclBotM : SpecMono S_declBot := fun _ _ _ _ _ _ h _ => False.elim h
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroySpec_mono_d2
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitDecodeSpec_mono lkTcStateDestroyDecodeSpec_mono hDeclBotM)
  have hRun := sfCanonΓ_has_run_arena_decoded_gen deps api hL2Sub modeV ro hL1Le hndRt
    lkTcStateInitDecodeSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_init_decode api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _))
    lkTcStateDestroyDecodeSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_decode api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _))
    hDeclBotM (fun _ _ _ _ h => False.elim h) sfModeVBotSpec_mono sf3b_has_modeV_bot
  let Qpost : BitVec 64 → Mem 64 → Prop := fun rc _ =>
    rc = 0#64 →
      ∃ (ds : List LkDecl) (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
        sfDecodeFilePure nvEmptyLksfBytes = some ds ∧
        WFStd3B (fun k => k ≤ 8) bud' env' ∧
        WFStd3StdHooks env' ∧ TrEnvStd3 lkenv' env' ∧ EnvFreshAligned lkenv' env' ∧
        LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env'
  have hQTrue : ∀ rc m', Qpost rc m' := fun _ _ _ =>
    ⟨[], VBudget.empty, {}, Spec.VEnv.empty, nvEmptyLksfBytes_decode, .empty, .empty,
      trEnvStd3_empty, envFreshAligned_empty, .nil⟩
  refine ⟨hm0, lk_sf_check_arena_native_wp ro _ _
    lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2
    (lkSfRunArenaDecodedSpec_mono_p sfModeVBotSpec_mono hFileM) lkRtDestroySpec_mono_d2
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    hRun
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
      (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ ?_⟩
  have hAfterRun : ∀ (rc : BitVec 64) (st : DecodeSt) (roots : Bag) (R : Mem 64 → Prop)
      (mR : Mem 64), (lkDecodeModel.inv slabPtr st roots ⋆ R) mR →
      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mR ∧
        lkCps lkRtDestroySpec (slabPtr, ()) (fun () m5 =>
          Qpost (if rc = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc) m5) mR := by
    intro rc st roots R mR hmR
    obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp hmR
    have hm1 : ∃ Rl, (cell64 (slabPtr + 1576#64) (BitVec.ofNat 64 w.rm.liveObjs) ⋆ Rl) mR := by
      have t : (w.mem ⋆ R) mR := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      unfold LkDecodeZoneData.mem lkRtMetaMem at t; exact ⟨_, by fperm t⟩
    obtain ⟨Rl, hml⟩ := hm1
    exact ⟨BitVec.ofNat 64 w.rm.liveObjs, Rl, hml,
      lkRtDestroySpec_mono_d2 _ _ _ _ _ _ (lkDecodeInv_rt_destroy hmR) fun () m5 _ =>
        hQTrue (if rc = 0#64 ∧ BitVec.ofNat 64 w.rm.liveObjs ≠ 0#64 then 13#64 else rc) m5⟩
  dsimp only [lkSfCheckArenaNativeSpec, sfWriteOptU64, lkCps]
  rw [ite_eq_left rfl, ite_eq_right (by decide)]
  have hSp0 : region slabPtr sfSlabLen =
      (region slabPtr 1600 ⋆ region (slabPtr + 1600#64) (sfSlabLen - 1600)) :=
    (region_merge_eq (by decide) (by decide)).symm
  have hmInit : (lkRtSlot slabPtr ⋆
      (region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆ bytes filePtr nvEmptyLksfBytes)) m0 := by
    rw [hSp0] at hm0; exact sep_mono (fun _ hr => region_to_lkRtSlot hr) (by fperm hm0)
  refine ⟨_, hmInit, fun m1 hm1 => ?_⟩
  have hSubLen : (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat = sfSlabLen - 1600 := by decide
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }
  refine ⟨[], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr nvEmptyLksfBytes,
    by rw [hSubLen]; fperm hm1, fun ok m2 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm2⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
  · refine ⟨[], AllocMap.empty, rm0, region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆
      bytes filePtr nvEmptyLksfBytes, ?_⟩
    rw [ite_eq_left rfl]; exact ⟨by rw [hSubLen] at hm2; fperm hm2, fun m' _ => hQTrue 15#64 m'⟩
  · simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    dsimp only [lkSfRunArenaDecodedSpec, lkCps]
    refine ⟨_, AllocMap.empty, _, by fperm hm2, fun ab m3 hmal => ?_⟩
    rcases hmal with ⟨rfl, _, hm3⟩ |
      ⟨regs3, abCap, _, habNe, _, hge88, _, hge16, _, hnwAb, _, hm3⟩
    · refine ⟨0#64, _, by unfold lkRtMetaMem at hm3; fperm hm3,
        [{ h := slabPtr + 1600#64 + BitVec.ofNat 64 (initPad (slabPtr + 1600#64)),
           base := slabPtr + 1600#64, cap := (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat,
           live := AllocMap.empty }],
        AllocMap.empty, rm0, bytes filePtr nvEmptyLksfBytes, ?_⟩
      rw [ite_eq_left rfl]; exact ⟨by simp only [List.nil_append] at hm3; fperm hm3,
        fun m' _ => hQTrue 15#64 m'⟩
    · rw [ite_eq_right habNe]
      have hge88' : 88 ≤ abCap := hge88
      have hSpAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega) (m := m3)
        (by rw [show 88 + (abCap - 88) = abCap by omega]; framecalc using hm3)
      obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Ab⟩ :=
        region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hSpAb)
      refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1,
        region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
          (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆
          bytes filePtr nvEmptyLksfBytes,
        by unfold sfArenaBufMem FullWpDecode.sfModeVSpecMem at hm3Ab; unfold lkSfModeVSpecMem
           framecalc using hm3Ab,
        fun m4 hm4 => ?_⟩
      have habOffNe : ∀ k : Nat, 1 ≤ k → k ≤ 16 → ab + BitVec.ofNat 64 k ≠ 0#64 :=
        fun k hk1 hk2 hz => by
          have h := congrArg BitVec.toNat hz
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty.insert ab abCap)
      have habLive0 : lkDecodeModel.rawLive st0 ab 88 abCap :=
        ⟨AllocMap.insert_self _ _ _, habNe, hge88, hge16, hnwAb⟩
      let zeroMv := lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32
      have hFreeAb : ∀ (rc : BitVec 64) (stX : DecodeSt) (rtsX : Bag) (mX : Mem 64),
          lkDecodeModel.rawLive stX ab 88 abCap →
          (lkDecodeModel.inv slabPtr stX rtsX ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv ⋆
           lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr nvEmptyLksfBytes) mX →
          lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mF =>
            ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mF ∧
              lkCps lkRtDestroySpec (slabPtr, ()) (fun () mG =>
                Qpost (if rc = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc) mG) mF) mX := by
        intro rc stX rtsX mX habX hmX
        have hreg := sep_mono (P' := region ab 88) (fun _ h => lkSfArenaBuf_to_region88 h)
          (by fperm hmX : ((cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv) ⋆
            (lkDecodeModel.inv slabPtr stX rtsX ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
             bytes filePtr nvEmptyLksfBytes)) mX)
        exact lkDecodeInv_mheap_free ⟨stX, rtsX, 88, abCap, bytes filePtr nvEmptyLksfBytes, habX,
          by fperm hreg, fun stF mF _ hmF => hAfterRun rc stF _ _ mF hmF⟩
      have hInv4 : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ bytes filePtr nvEmptyLksfBytes ⋆
          cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ (zeroMv ⋆ lkDecodeModel.rawSlack ab 88 abCap))
          m4 := by
        have t' : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆
            (bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
             zeroMv ⋆ lkDecodeModel.rawSlack ab 88 abCap)) m4 :=
          sep_mono (fun _ h => lkDecodeInv_of_single_raw h)
            (by fperm hm4 : ((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
              lkRtMetaMem slabPtr rm0) ⋆ (bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆
              cell64 (ab + 8#64) 0#64 ⋆ zeroMv ⋆ region (ab + 88#64) (abCap - 88))) m4)
        fperm t'
      refine ⟨by decide, by decide, habNe, habOffNe 8 (by decide) (by decide), nvEmptyLksfBytes,
        st0, bagEmpty, 0#64, 0#64, _, by decide, rfl, hInv4, fun rcE stE exE m5 hrcNe hpE hm5 => ?_,
        fun st5 ex5 declsPtr dPtrs tokD declsM m5 hp5 hdec5 hdLen _ _ hm5 => ?_⟩
      · dsimp only; rw [ite_eq_left hrcNe]
        exact hFreeAb _ stE (bagAdd exE bagEmpty) m5 (hpE.2 ab 88 abCap habLive0) (by fperm hm5)
      · dsimp only
        rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
          ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
        have hEmptyDs : declsM = [] := by
          have he := (univDecodeFilePure_eq_sfDecodeFilePure nvEmptyLksfBytes).trans
            nvEmptyLksfBytes_decode
          rw [he] at hdec5; exact (Option.some.inj hdec5).symm
        subst hEmptyDs
        have hdNil := List.eq_nil_of_length_eq_zero hdLen; subst hdNil
        let rts5 := bagAdd ex5 (bagAdd (bagOfNzList []) bagEmpty)
        let R_ab := bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
          zeroMv ⋆ lkDecodeModel.rawSlack ab 88 abCap
        obtain ⟨hdp0, hm5'⟩ : declsPtr = 0#64 ∧ (lkDecodeModel.inv slabPtr st5 rts5 ⋆ R_ab) m5 := by
          obtain ⟨mA, mB, huA, hdA, hA, hB⟩ := sep_iff.mp (by fperm hm5 :
            (optRawArray64 lkDecodeModel st5 declsPtr [] tokD ⋆
              (lkDecodeModel.inv slabPtr st5 rts5 ⋆ bytes filePtr nvEmptyLksfBytes ⋆
               cell64 ab declsPtr ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv ⋆
               lkDecodeModel.rawSlack ab 88 abCap)) m5)
          dsimp only [optRawArray64] at hA
          simp only [List.length_nil, ↓reduceIte] at hA; rcases hA with ⟨rfl, hEmpA⟩
          have hmEq : mB = m5 := by
            have h1 := sep_iff.mpr ⟨mA, mB, huA, hdA, hEmpA, rfl⟩; rwa [emp_sep] at h1
          exact ⟨rfl, hmEq ▸ by dsimp only [R_ab]; fperm hB⟩
        subst hdp0
        have hab5 : lkDecodeModel.rawLive st5 ab 88 abCap := hp5.2 ab 88 abCap habLive0
        refine ⟨0#64, 0#64, _, by dsimp only [R_ab] at hm5'; fperm hm5',
          lkSfCheckFileEmpty_decode_witness (by decide) (R := R_ab) hm5'
            fun rc stC exC mC hpC hmC => ?_⟩
        dsimp only [lkCps, univFreeModeVSpecSpec]
        rw [ite_eq_right (not_or.mpr ⟨by decide, habOffNe 16 (by decide) (by decide)⟩)]
        refine ⟨stC, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [], none,
          bagAdd exC rts5, bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆
          cell64 (ab + 8#64) 0#64 ⋆ lkDecodeModel.rawSlack ab 88 abCap, by simp,
          by
            have hb : bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
                (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
                  (bagAdd (bagOfPins []) (bagAdd exC rts5))))))) = bagAdd exC rts5 := by
              simp [bagOfOpt, bagOfPins, bagAdd_empty_left]
            dsimp only [List.map, Option.elim]; rw [hb]; dsimp only [R_ab, zeroMv] at hmC
            unfold univPinArrayMem FullWpDecode.sfModeVSpecMem
            unfold lkSfModeVSpecMem at hmC; framecalc using hmC,
          fun stD exD mD hpD hmD => ?_⟩
        refine ⟨0#64, 0#64, _, by fperm hmD, ?_⟩
        refine ⟨by decide, by decide, stD, [], none, bagAdd exD (bagAdd exC rts5),
          bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
          FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap, rfl,
          by
            have hEmp : optRawArray64 lkDecodeModel stD 0#64 [] none = emp := by
              funext x; apply propext; simp [optRawArray64]
            rw [hEmp, show bagOfNzList [] = bagEmpty from rfl, bagAdd_empty_left]
            framecalc using hmD,
          fun stE exE mE _ hstEq hmE => by
            rw [hstEq rfl] at hmE
            exact hFreeAb _ stD _ mE (hpD.2 ab 88 abCap (hpC.2 ab 88 abCap hab5)) (by
              dsimp only [zeroMv]; unfold FullWpDecode.sfModeVSpecMem at hmE
              unfold lkSfModeVSpecMem; fperm hmE)⟩

/-- **Genuine Positive Concrete Finite-`Mem 64` Non-Vacuity Witness (2/2 — Exact `rc = 0#64` on
`def P0 : Sort 1 := Sort 0`):** executes compiled `lk_sf_check_arena_native.body` in `sfCanonΓ` on
`nvPlainArenaMem FullWpPlain.sfStreamDefP0` returning **exact `rc = 0#64`**! -/
theorem nv_plain_arena_exact_rc0_defP0_concrete_mem
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB)
    (hAddrs : ∀ s ∈ ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop",
      "lk_sf_ad_is_def_eq", "lk_sf_ad_add_inductive"], ∃ p : BitVec 64,
        ro.codeAddr s = some p ∧ p ≠ 0#64) :
    let m0 := nvPlainArenaMem FullWpPlain.sfStreamDefP0
    (region 0x100000#64 sfSlabLen ⋆ bytes 0x140000#64 FullWpPlain.sfStreamDefP0) m0 ∧
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140000#64,
        BitVec.ofNat 64 FullWpPlain.sfStreamDefP0.length, 0#64, 0#64, ()) m0
      (fun rets _ => rets.1 = 0#64) (fun _ _ _ _ => False) := by
  have hm0 := nvPlainArenaMem_split (bs := FullWpPlain.sfStreamDefP0) (by decide)
  refine ⟨hm0, wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) (fun ⟨_, ⟨⟩⟩ _ ⟨h0, _, _⟩ => h0 (by decide) (by decide))
    (fun _ _ _ _ h => h) _ _
    (sfCanonΓ_check_arena_native_defP0 deps api hL2Sub modeV ro hL1Le hndRt hfl hsc hAddrs
      (slabPtr := 0x100000#64) (filePtr := 0x140000#64) (R := emp)
      (by decide) (by decide) (by rw [sep_emp]; exact hm0))⟩

end PlainWitnesses

end

#assert_std3 lkNgenDestroyExtSpec
#assert_std3 lkNgenDestroyExtSpec_mono
#assert_std3 lk_ngen_destroy_ext_wp
#assert_std3 lkExprMapClearExtLoop
#assert_std3 lkExprMapClearExtSpec
#assert_std3 lkExprMapDestroyExtSpec
#assert_std3 lkExprMapClearExtLoop_mono
#assert_std3 lkExprMapClearExtSpec_mono
#assert_std3 lkExprMapDestroyExtSpec_mono
#assert_std3 lk_expr_map_clear_ext_wp
#assert_std3 lk_expr_map_destroy_ext_wp
#assert_std3 lkExprPsetClearExtLoop
#assert_std3 lkExprPsetClearExtSpec
#assert_std3 lkExprPsetDestroyExtSpec
#assert_std3 lkExprPsetClearExtLoop_mono
#assert_std3 lkExprPsetClearExtSpec_mono
#assert_std3 lkExprPsetDestroyExtSpec_mono
#assert_std3 lk_expr_pset_clear_ext_wp
#assert_std3 lk_expr_pset_destroy_ext_wp
#assert_std3 lkTcStateDestroyGenSpec
#assert_std3 lkTcStateDestroyGenSpec_mono
#assert_std3 lk_tc_state_destroy_gen_wp
#assert_std3 lkTcStateDestroyExtSpec
#assert_std3 lkTcStateDestroyExtSpec_mono
#assert_std3 sfCanonΓL1_has_ngen_destroy_ext
#assert_std3 sfCanonΓL1_has_expr_map_destroy_ext
#assert_std3 sfCanonΓL1_has_expr_pset_destroy_ext
#assert_std3 sfL2_has_tc_state_destroy_gen_d2
#assert_std3 sfL2_has_tc_state_destroy_ext
#assert_std3 sfL2_has_tc_state_destroy_real
#assert_std3 sfL2_has_tc_state_destroy_nonFree
#assert_std3 sf3bPreDeclHooks
#assert_std3 sf3bPreDeclsHooks
#assert_std3 sf3bPreCheckFile
#assert_std3 sf3bPreModeV
#assert_std3 sf3bPreRunArena
#assert_std3 sf3bPostFns_eq_preRun
#assert_std3 sf3bAdCode
#assert_std3 sf3bEnvAt
#assert_std3 sf3b_prefix_of_L1
#assert_std3 sfCanonΓ_of_L1
#assert_std3 sf3b_prefix_of_L2
#assert_std3 sf3b_has_check_decls_hooks_gen
#assert_std3 sf3b_has_check_file_from_empty_gen
#assert_std3 sfCanonΓ_has_run_arena_decoded_gen
#assert_std3 sfModeVBotSpec
#assert_std3 sfModeVBotSpec_mono
#assert_std3 sf3b_has_modeV_bot
#assert_std3 sfCanonΓL1_has_of_decodeBridge
#assert_std3 sfCanonΓL1_has_dec_obj
#assert_std3 sfCanonΓL1_has_alloc_str_obj
#assert_std3 sfCanonΓL1_has_name_anon_obj
#assert_std3 sfCanonΓL1_has_name_mk_str_obj
#assert_std3 lkDecodeInv_rt_destroy
#assert_std3 lkNgenInitKernelFreshDecodeSpec
#assert_std3 lkNgenInitKernelFreshDecodeSpec_mono
#assert_std3 lk_ngen_init_kernel_fresh_decode_wp
#assert_std3 sfCanonΓL1_has_ngen_init_kernel_fresh_decode
#assert_std3 lkTcStateInitDecodeSpec
#assert_std3 lkTcStateInitDecodeSpec_mono
#assert_std3 lk_tc_state_init_decode_wp
#assert_std3 sfL2_has_tc_state_init_decode
#assert_std3 lkNgenDestroyDecodeSpec
#assert_std3 lkNgenDestroyDecodeSpec_mono
#assert_std3 lk_ngen_destroy_decode_wp
#assert_std3 sfCanonΓL1_has_ngen_destroy_decode
#assert_std3 lkTcStateDestroyDecodeSpec
#assert_std3 lkTcStateDestroyDecodeSpec_mono
#assert_std3 sfL2_has_tc_state_destroy_decode
#assert_std3 lkTcStateDestroyDecode_emptyCaches
#assert_std3 SfStreamSoundB8
#assert_std3 SfBytesSoundB8
#assert_std3 lkSfCheckDeclsHooksSpec_sound_bounded_ext
#assert_std3 lkSfCheckFileFromEmptySpec_sound_bounded_ext
#assert_std3 lkSfArenaBuf_to_region88
#assert_std3 sfWriteOptU64_preserves_frame
#assert_std3 lkSfRunArenaDecodedSpec_mono_p
#assert_std3 lkSfPlainArenaSpec
#assert_std3 lk_sf_check_arena_native_plain_driver_wp
#assert_std3 lk_sf_check_arena_native_plain_driver_ext_wp
#assert_std3 lk_sf_check_arena_native_plain_sf3b_wp
#assert_std3 lk_sf_check_arena_native_plain_hbody_bridge
#assert_std3 nvPlainArenaMem
#assert_std3 nvPlainArenaMem_split
#assert_std3 lkDecode_preservesRoots_malloc_free
#assert_std3 lkSfCheckFileEmpty_decode_witness
#assert_std3 nv_plain_arena_driver_concrete_mem
#assert_std3 nv_plain_arena_exact_rc0_defP0_concrete_mem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
