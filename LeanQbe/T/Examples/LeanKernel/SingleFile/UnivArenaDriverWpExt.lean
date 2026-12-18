/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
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
# Unconditional `lkDecExtCoreSpec` Runtime Drivers, `CastB` CPS Soundness & `LkTwoZoneExtInv` Bridge

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`/`axiom`/`unsafe`/
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-D Track `SF-D2` shard:

1. **`[P0-1]` Unconditional `lkEnvDestroyExtSpec` (`0` legacy `LkTwoZoneInv`):**
   `lkEnvDestroySlotsExtSpec`, `lkEnvDestroyExtSpec`, `lk_env_destroy_ext_wp`,
   `sfCanonΓL1_has_env_destroy_ext`, and zero-mock `sfCheckFileEmptyHeapOk_real`!
2. **Full-Freeing `lkTcStateDestroyExtSpec` (`0` legacy `LkTwoZoneInv`):**
   `lkNgenDestroyExtSpec`, `lkExprMapDestroyExtSpec`, `lkExprPsetDestroyExtSpec`,
   `lkTcStateDestroyExtSpec`, and `sfL2_has_tc_state_destroy_ext`!
3. **`sf3b` / `sfCanonΓ` Lifters & `sf3bAdCode → sfAdCodeSpec Γplain Γ` Weakening (`[P1-3]`):**
   `sf3b_has_check_{decls_hooks,file_from_empty}_gen`, `sfCanonΓ_has_run_arena_decoded_gen`,
   `sf3bAdCode_le_sfAdCodeSpec`, `wpRoInd_sf3bAdCode_to_sfAdCodeSpec`!
4. **`[P1-3]` 19-Rule `CastB` CPS Soundness (`0` `SfTcStateFrameOk.stDest_pres`):**
   `SfStreamSoundCastB8`, `SfBytesSoundCastB8`, `lkSfCheckDeclsHooksSpec_castB_sound_bounded_ext`,
   `lkSfCheckFileFromEmptySpec_castB_sound_bounded_ext`!
5. **`[P1-2]` `lkDecodeInv ↔ LkTwoZoneExtInv` Bridge & Non-Empty `rc = 1` `LkEnv` Witness:**
   `lkDecodeInv_to_twoZoneExt`, `lkTwoZoneExt_to_decodeInv`, `lkTcStateInitDestExt_twoZoneExt_step`,
   `lkSfCheckFileEmptyExt_decode_witness`, and `nv_env_destroy_ext_rc1_entry_concrete_mem`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsLeanObjDecOom Runtime.ProofsTwoZoneExt
open Core.Name Core.ExprMap Core.Spec Core.ProofsTwoZone Core.ProofsNameLevel
open Core.ProofsNameLevelCtors Env.Environment Env.ProofsDeclCtors
open Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.EngineWpState
open Decode Kernel Wp Wp2 ByteSemBridge FullWpCanon FullWpEmbed FullWpPlain FullWpBadHdr
open FullWpL1Env FullWpL1Env2 FullWpL1Check FullWpL1Dec FullWpL2Api FullWpL2Plain FullWpL3Plain
open FullWpTop UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp9 UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp UnivAddDeclCoreWpBase UnivAddDeclIndWpBase
open UnivAddDeclIndWp UnivSingleFileDeclLoop UnivTcCicEnvWpZoneEx UnivTcCicEnvWpCtors
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivArenaDriverWpBase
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
    throwError "SingleFile.UnivArenaDriverWpExt leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

private theorem list_sublist_of_filter_eq_e {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist
private theorem tcStateInit_mem_l2_e : lk_tc_state_init ∈ lkSfTcEngineSccMod.fns :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_init, List.mem_filter.mpr
    ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)
private theorem tcStateDestroy_mem_l2_e : lk_tc_state_destroy ∈ lkSfTcEngineSccMod.fns :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_destroy, List.mem_filter.mpr
    ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)
private theorem lk_dec_sub_core_e : List.Sublist [lk_dec] Core.Abstract.lkCoreFullMod.fns := by
  have hO : List.Sublist [lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_e (fun f => f.name == "lk_dec") rfl
  have hC := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  simpa [List.append_nil] using hC
private theorem c0_mheap_free_sub_core_e :
    List.Sublist [c0_mheap_free] Core.Abstract.lkCoreFullMod.fns := by
  have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_e (fun f => f.name == "c0_mheap_free") rfl
  have hC := lkCore_sub_of_parts hM (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  simpa [List.append_nil] using hC

/-! ## 1. `[P0-1]` Unconditional `lk_env_destroy` over `lkDecExtCoreSpec` (`0` `LkTwoZoneInv`) -/

/-- Slot-by-slot CPS teardown contract for `lk_env_destroy` backed by `lkDecExtCoreSpec`
(supports freeing `rc = 1` entries even with coexisting live `ext` raw blocks `ab`, `declsPtr`,
`envRaw`, `es`, `blk`, `pins`!). -/
@[expose] def lkEnvDestroySlotsExtSpec (rt : BitVec 64) (Keep : Mem 64 → Prop) :
    List LkEnvSlot → Mem 64 → (Mem 64 → Prop) → Prop
  | [], m, K => Keep m ∧ K m
  | s :: ss, m, K =>
    Keep m ∧
    if (s.state &&& 3#64) = 1#64 then
      lkDecExtOrDecodeSpec (rt, s.name, ()) m
        (fun _ m1 =>
          Keep m1 ∧
          lkDecExtOrDecodeSpec (rt, s.cinfo, ()) m1
            (fun _ m2 => lkEnvDestroySlotsExtSpec rt Keep ss m2 K)
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)
    else
      lkEnvDestroySlotsExtSpec rt Keep ss m K

/-- Unconditional OOM-safe `lk_env_destroy(rt, env)` contract backed by `lkDecExtCoreSpec`
(`0` `LkTwoZoneInv`!). -/
@[expose] def lkEnvDestroyExtSpec : Spec [i64, i64] [] :=
  fun (rt, env, ()) m Q _ =>
    ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
      (R : Mem 64 → Prop),
      if es = 0#64 then
        (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m ∧
        ∀ m', (lkEnvFullMem env 0#64 0#64 0#64 0#64 0#32 tl (ver + 1#64) 0#64 0#64 ⋆ R) m' →
          Q () m'
      else
        ∃ (slots : List LkEnvSlot) (allocSz : Nat),
          slots.length = cap.toNat ∧ cap.toNat * 32 ≤ allocSz ∧ allocSz ≤ 2 ^ 64 ∧
          let Keep : Mem 64 → Prop := fun m' =>
            ∃ Rk : Mem 64 → Prop,
              (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
               lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆ Rk) m'
          lkEnvDestroySlotsExtSpec rt Keep slots m fun m1 =>
            ∃ (regs : List RegionEntry) (live : AllocMap) (R1 : Mem 64 → Prop),
              live es = some allocSz ∧
              (MultiHeapInv rt regs live ⋆
               lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
               lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆ R1) m1 ∧
              ∀ regs' m2, SameRegionsGeom regs regs' →
                (MultiHeapInv rt regs' (live.erase es) ⋆
                 lkEnvFullMem env 0#64 0#64 0#64 0#64 0#32 tl (ver + 1#64) 0#64 0#64 ⋆ R1) m2 →
                Q () m2

theorem lkEnvDestroySlotsExtSpec_mono {rt : BitVec 64} {Keep : Mem 64 → Prop}
    {K1 K2 : Mem 64 → Prop} (hi : ∀ m, K1 m → K2 m) :
    ∀ {ss : List LkEnvSlot} {m : Mem 64},
      lkEnvDestroySlotsExtSpec rt Keep ss m K1 → lkEnvDestroySlotsExtSpec rt Keep ss m K2
  | [], _, ⟨hK, hk⟩ => ⟨hK, hi _ hk⟩
  | s :: _, _, ⟨hK, hbr⟩ => by
    refine ⟨hK, ?_⟩
    by_cases h1 : (s.state &&& 3#64) = 1#64
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ hbr fun _ m1 ⟨hK1, hd2⟩ =>
        ⟨hK1, lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ hd2 fun _ m2 hr =>
          lkEnvDestroySlotsExtSpec_mono hi hr⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkEnvDestroySlotsExtSpec_mono hi hbr

theorem lkEnvDestroyExtSpec_mono : SpecMono lkEnvDestroyExtSpec := by
  rintro ⟨rt, env, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩ hi
  refine ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => hi _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, asz, h1, h2, h3, hlp⟩
    exact ⟨slots, asz, h1, h2, h3, lkEnvDestroySlotsExtSpec_mono
      (fun m1 ⟨regs, live, R1, hlv, hm1, hk2⟩ => ⟨regs, live, R1, hlv, hm1,
        fun regs' m2 hg hm2 => hi _ _ (hk2 regs' m2 hg hm2)⟩) hlp⟩

theorem lk_env_destroy_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtOrDecodeSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkEnvDestroyExtSpec xs m Q X → Func.wp Γ lk_env_destroy.body xs m Q X := by
  dsimp [lk_env_destroy]
  rintro ⟨rt, env, ⟨⟩⟩ m Q X ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
  unfold Func.wp lk_env_destroy_body
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; rcases hbr with ⟨hm, hQ⟩
    subst hes; unfold lkEnvFullMem lkEnvStructMem at hm hQ
    sym => fsteps; tactic => rename_i hm'; framecalc using hm'
  · rw [ite_eq_right hes] at hbr
    rcases hbr with ⟨slots, allocSz, hslen, hale, hafit, hChain⟩
    have hKeep0 : ∃ Rk : Mem 64 → Prop,
        (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ lkEnvSlots es slots ⋆
         region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆ Rk) m := by
      cases slots with | nil => exact hChain.1 | cons _ _ => exact hChain.1
    rcases hKeep0 with ⟨Rk0, hm0⟩
    unfold lkEnvFullMem lkEnvStructMem at hm0
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => cap.toNat - i.toNat) (fun i => i.toNat ≤ cap.toNat)
          (fun i m1 =>
            lkEnvDestroySlotsExtSpec rt
              (fun m' => ∃ Rk, (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆ Rk) m')
              (slots.drop i.toNat) m1 fun m2 =>
                ∃ regs live R1, live es = some allocSz ∧
                  (MultiHeapInv rt regs live ⋆
                   lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                   lkEnvSlots es slots ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32))
                     (allocSz - cap.toNat * 32) ⋆ R1) m2 ∧
                  ∀ regs' m3, SameRegionsGeom regs regs' →
                    (MultiHeapInv rt regs' (live.erase es) ⋆
                     lkEnvFullMem env 0#64 0#64 0#64 0#64 0#32 tl (ver + 1#64) 0#64 0#64 ⋆ R1) m3 →
                    Q () m3)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hChain))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rw [List.drop_eq_getElem_cons (by omega)] at hInv
          unfold lkEnvDestroySlotsExtSpec at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := bv64_mul32_eq i (by omega)
          have hsp := lkEnvSlots_split es slots i.toNat (by omega)
          have hmSlot : ((slots[i.toNat]'(by omega)).atPtr (es + i * 32#64) ⋆
              (lkEnvSlots es (slots.take i.toNat) ⋆
               lkEnvSlots (es + BitVec.ofNat 64 ((i.toNat + 1) * 32))
                 (slots.drop (i.toNat + 1)) ⋆
               lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆
               Rk)) m1 := by
            rw [hm32]; rw [hsp] at hmK; framecalc using hmK
          unfold LkEnvSlot.atPtr at hmSlot
          let curS := slots[i.toNat]'(by omega)
          by_cases h1 : (curS.state &&& 3#64) = 1#64
          · rw [ite_eq_left h1] at hStep
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ hStep fun _ m2 => ?_
              rintro ⟨⟨Rk2, hmK2⟩, hStep2⟩
              have hmSlot2 : (curS.atPtr (es + i * 32#64) ⋆
                  (lkEnvSlots es (slots.take i.toNat) ⋆
                   lkEnvSlots (es + BitVec.ofNat 64 ((i.toNat + 1) * 32))
                     (slots.drop (i.toNat + 1)) ⋆
                   lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32))
                     (allocSz - cap.toNat * 32) ⋆ Rk2)) m2 := by
                rw [hm32]; rw [hsp] at hmK2; framecalc using hmK2
              unfold LkEnvSlot.atPtr at hmSlot2
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ hStep2 fun _ m3 hNext => ?_
                have hgo := ih (i + 1#64) m3 (by rw [hi1]; omega) (by rw [hi1]; omega)
                  (by rw [sep_emp, hi1]; exact hNext)
                clear ih; sym => fsteps
          · rw [ite_eq_right h1] at hStep
            have hgo := ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hStep)
            clear ih; sym => fsteps
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          rw [List.drop_eq_nil_of_le (by omega)] at hInv
          rcases hInv with ⟨_, regs, live, R1, hlive, hm1, hPost⟩
          have hsReg := sep_mono (P := lkEnvSlots es slots) (P' := region es (slots.length * 32))
            (fun _ hs => lkEnvSlots_to_region es slots (by omega) hs)
            (show (lkEnvSlots es slots ⋆
              (region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32) ⋆
               MultiHeapInv rt regs live ⋆
               lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R1)) m1 by
              framecalc using hm1)
          rw [hslen] at hsReg
          have hmerge : (region es (cap.toNat * 32) ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32)) =
              region es allocSz :=
            (region_split_at' (p := es) (a := cap.toNat * 32) (b := allocSz) hale hafit).symm
          have hreg : (MultiHeapInv rt regs live ⋆ region es allocSz ⋆
              (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R1)) m1 := by
            have hreg2 : ((region es (cap.toNat * 32) ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocSz - cap.toNat * 32)) ⋆
                (MultiHeapInv rt regs live ⋆
                 lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R1)) m1 := by
              framecalc using hsReg
            rw [hmerge] at hreg2; framecalc using hreg2
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
            refine ⟨regs, live, lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R1, ?_⟩
            rw [ite_eq_right hes]
            refine ⟨allocSz, hlive, hreg, fun regs' m2 hgeom hm2 => ?_⟩
            have hgo : _J () m2 := by
              apply hJ; unfold lkEnvFullMem lkEnvStructMem at hm2 hPost
              sym => fsteps; tactic =>
                rename_i m3 hm3
                apply hPost regs' m3 hgeom; framecalc using hm3
            clear hJ; sym => fsteps

private theorem lkEnvLocalCore_sub_rtCoreEnv_e {c e : List Fn}
    (hC : List.Sublist c Core.Abstract.lkCoreFullMod.fns)
    (hE : List.Sublist e lkSfEnvLocalCore_fns) :
    List.Sublist (c ++ e) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h1 := (hC.append (List.nil_sublist Env.Decl.lkDecl_fns)).append hE
  rw [List.append_nil] at h1
  exact h1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))))))

/-- Lifts unconditional `lkEnvDestroyExtSpec` (`[P0-1]`) into `sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_has_env_destroy_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_destroy" lkEnvDestroyExtSpec := by
  have hDec := sfCanonΓL1_has_dec_ext_or_decode ro hnd
  have hFree := sfCanonΓL1_has_mheap_free ro hnd
  have hCore : List.Sublist [c0_mheap_free, lk_dec] Core.Abstract.lkCoreFullMod.fns := by
    have hMh : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq_e (fun f => f.name == "c0_mheap_free") rfl
    have hObj : List.Sublist [lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq_e (fun f => f.name == "lk_dec") rfl
    have hC := lkCore_sub_of_parts hMh hObj (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa [List.append_nil] using hC
  have hE : List.Sublist [lk_env_destroy] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_e (fun f => f.name == "lk_env_destroy") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_dec]) (f := lk_env_destroy)
    (lkEnvLocalCore_sub_rtCoreEnv_e hCore hE)
    (by t_kernel_rfl) lk_env_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_destroy_ext_wp _ hDec hFree xs m Q _ hs)

private theorem sep_tighten_r_e {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ mR, (A ⋆ Eq mR) m ∧ B mR :=
  let ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp h; ⟨mB, sep_iff.mpr ⟨mA, mB, hu, hd, hA, rfl⟩, hB⟩

/-- **Concrete Zero-Mock `SfCheckFileEmptyHeapOk` (`[P0-1]`):**
instantiated directly from `c0MheapMallocSpec`, `c0MheapFreeSpec`, `sfEnvInitSpec`, and
unconditional `lkEnvDestroyExtSpec` (ZERO legacy `LkTwoZoneInv`!). -/
theorem sfCheckFileEmptyHeapOk_real (rt : BitVec 64) :
    SfCheckFileEmptyHeapOk rt c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      sfScratchPad (sfScratchOwn rt) where
  mheap := sfMHeapFrameOk_real rt
  envInit_mono := sfEnvInitSpec_mono_d2
  envDest_mono := lkEnvDestroyExtSpec_mono
  envInit_empty := by
    intro H0 envRaw P m1 Q henv hCore ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, R, hmR, hk⟩
    obtain ⟨mR, hmREq, hR⟩ := sep_tighten_r_e hmR
    refine ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, Eq mR, hmREq, fun m2 hm2 => ?_⟩
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i < 64, k = envRaw + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff)
      (fun _ h => region_mem_iff (lkEnvFullMem_to_region64_d2 h))
      (by fperm hCore : ((LkLiveHeapInvCore rt H0 ⋆ P) ⋆ region envRaw 64) m1) hmREq hm2
    have hLive : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envRaw {} ⋆ P) m2 := by
      have t := sep_mono (P' := lkEnvLiveMem H0 envRaw {})
        (fun _ h => lkEnvFullMem_empty_to_liveMem henv h) (by fperm hRep)
      fperm t
    exact ⟨hk m2 (sep_mono_r (fun _ h => h ▸ hR) hm2), hLive⟩

/-! ## 2. Full-Freeing `LkTcState` Teardown over `lkDecExtCoreSpec` & L1/L2 Lifters -/

/-- Full-freeing `lk_ngen_destroy(rt, ng)` spec backed by `lkDecExtOrDecodeSpec`. -/
@[expose] def lkNgenDestroyExtSpec : Spec [i64, i64] [] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (pfx idx : BitVec 64) (R : Mem 64 → Prop),
      (lkNameGenMem ng pfx idx ⋆ R) m ∧
      ∀ m1, (lkNameGenMem ng 1#64 0#64 ⋆ R) m1 →
        lkDecExtOrDecodeSpec (rt, pfx, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

theorem lkNgenDestroyExtSpec_mono : SpecMono lkNgenDestroyExtSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨p, i, R, hm, hk⟩ hi
  exact ⟨p, i, R, hm, fun m1 hm1 =>
    lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ m2 hq => hi () m2 hq⟩

theorem lk_ngen_destroy_ext_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecExtOrDecodeSpec) :
    ∀ xs m Q X, lkNgenDestroyExtSpec xs m Q X → Func.wp Γ lk_ngen_destroy.body xs m Q X := by
  dsimp [lk_ngen_destroy]; rintro ⟨_, _, ⟨⟩⟩ _ _ _ ⟨_, _, _, hm, hk⟩
  unfold lkNameGenMem at hm; unfold Func.wp lk_ngen_destroy_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    exact lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ (hk _ (by unfold lkNameGenMem; framecalc))
      fun _ _ hq => by sym => fsteps

/-- Full-freeing `lk_expr_map_clear` loop spec over `lkDecExtOrDecodeSpec`. -/
@[expose] def lkExprMapClearExtLoop (rt es : BitVec 64) :
    Nat → List LkExprMapSlot → (Mem 64 → Prop) → Mem 64 → Prop
  | _, [], K, m => K m
  | i, s :: rest, K, m =>
    (∃ R, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R) m) ∧
    if s.st = 1#32 then
      lkCps lkDecExtOrDecodeSpec (rt, s.key, ()) (fun _ m1 =>
        (∃ R1, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R1) m1) ∧
        lkCps lkDecExtOrDecodeSpec (rt, s.val, ()) (fun _ m2 =>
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
      exact lkCps_mono lkDecExtOrDecodeSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecExtOrDecodeSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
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

private theorem bv64_mul_eq_e (i : BitVec 64) (c : Nat) (hc : c < 2 ^ 64)
    (hfit : i.toNat * c < 2 ^ 64) : i * BitVec.ofNat 64 c = BitVec.ofNat 64 (i.toNat * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hfit]

theorem lk_expr_map_clear_ext_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecExtOrDecodeSpec) :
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
          have hm24 := bv64_mul_eq_e i 24 (by decide) (by omega)
          rw [← hm24] at hmK; unfold LkExprMapSlot.atPtr at hmK
          by_cases h1 : (slots[i.toNat]'(by omega)).st = 1#32
          · rw [ite_eq_left h1] at hStep; sym => fsteps; ftactic =>
              refine wp_call_m hDec lkDecExtOrDecodeSpec_mono hStep fun _ _ => ?_
              rintro ⟨⟨R1, hm1⟩, hStep2⟩
              rw [← hm24] at hm1; unfold LkExprMapSlot.atPtr at hm1; sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecExtOrDecodeSpec_mono hStep2 fun _ _ ⟨R2, hm2, hk2⟩ => ?_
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

/-- Full-freeing `lk_expr_pset_clear` loop spec over `lkDecExtOrDecodeSpec`. -/
@[expose] def lkExprPsetClearExtLoop (rt es : BitVec 64) :
    Nat → List LkExprPsetSlot → (Mem 64 → Prop) → Mem 64 → Prop
  | _, [], K, m => K m
  | i, s :: rest, K, m =>
    (∃ R, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R) m) ∧
    if s.st = 1#64 then
      lkCps lkDecExtOrDecodeSpec (rt, s.a, ()) (fun _ m1 =>
        (∃ R1, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R1) m1) ∧
        lkCps lkDecExtOrDecodeSpec (rt, s.b, ()) (fun _ m2 =>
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
      exact lkCps_mono lkDecExtOrDecodeSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecExtOrDecodeSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprPsetClearExtLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprPsetClearExtLoop_mono hi hbr

theorem lkExprPsetClearExtSpec_mono : SpecMono lkExprPsetClearExtSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨es, cap, len, R, hm, hbr⟩ hi; refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m' hm' => hi _ _ (hbr m' hm')
  · rw [ite_eq_right he] at hbr ⊢; rcases hbr with ⟨sl, hsl, hfit, hlp⟩
    exact ⟨sl, hsl, hfit, lkExprPsetClearExtLoop_mono
      (fun _ ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩) hlp⟩

theorem lkExprPsetDestroyExtSpec_mono : SpecMono lkExprPsetDestroyExtSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ h hi
  refine lkCps_mono lkExprPsetClearExtSpec_mono h fun () _ ⟨es, cap, len, R1, hm1, hbr⟩ =>
    ⟨es, cap, len, R1, hm1, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m2 hm2 => hi _ _ (hbr m2 hm2)
  · rw [ite_eq_right he] at hbr ⊢
    exact lkCps_mono c0MheapFreeSpec_mono_d2 hbr fun () _ ⟨e2, c2, l2, R2, hm2, hk2⟩ =>
      ⟨e2, c2, l2, R2, hm2, fun m3 hm3 => hi _ _ (hk2 m3 hm3)⟩

theorem lk_expr_pset_clear_ext_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecExtOrDecodeSpec) :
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
          have hm32 := bv64_mul_eq_e i 32 (by decide) (by omega)
          rw [← hm32] at hmK; unfold LkExprPsetSlot.atPtr at hmK
          by_cases h1 : (slots[i.toNat]'(by omega)).st = 1#64
          · rw [ite_eq_left h1] at hStep; sym => fsteps; ftactic =>
              refine wp_call_m hDec lkDecExtOrDecodeSpec_mono hStep fun _ _ => ?_
              rintro ⟨⟨R1, hm1⟩, hStep2⟩
              rw [← hm32] at hm1; unfold LkExprPsetSlot.atPtr at hm1; sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecExtOrDecodeSpec_mono hStep2 fun _ _ ⟨R2, hm2, hk2⟩ => ?_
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

theorem sfCanonΓL1_has_ngen_destroy_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_destroy" lkNgenDestroyExtSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_ngen_destroy)
    (lkLocalCtx_sub_rtCoreEnv_d2 lk_dec_sub_core_e
      (list_sublist_of_filter_eq_e (fun f => f.name == "lk_ngen_destroy") rfl))
    (by t_kernel_rfl) lk_ngen_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_ngen_destroy_ext_wp _ (sfCanonΓL1_has_dec_ext_or_decode ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_expr_map_destroy_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_destroy" lkExprMapDestroyExtSpec := by
  have hClr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_clear" lkExprMapClearExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_expr_map_clear)
      (lkExprMap_sub_rtCoreEnv_d2 lk_dec_sub_core_e
        (list_sublist_of_filter_eq_e (fun f => f.name == "lk_expr_map_clear") rfl))
      (by t_kernel_rfl) lk_expr_map_clear_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs =>
        lk_expr_map_clear_ext_wp _ (sfCanonΓL1_has_dec_ext_or_decode ro hnd) xs m Q _ hs)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_expr_map_clear])
    (f := lk_expr_map_destroy)
    (lkExprMap_sub_rtCoreEnv_d2 (fs := [c0_mheap_free])
      (em := [lk_expr_map_clear, lk_expr_map_destroy]) c0_mheap_free_sub_core_e
      (list_sublist_of_filter_eq_e (fun f =>
        f.name == "lk_expr_map_clear" || f.name == "lk_expr_map_destroy") rfl))
    (by t_kernel_rfl) lk_expr_map_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_expr_map_destroy_ext_wp _ hClr (sfCanonΓL1_has_mheap_free ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_expr_pset_destroy_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_destroy" lkExprPsetDestroyExtSpec := by
  have hClr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_clear" lkExprPsetClearExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_expr_pset_clear)
      (lkExprMap_sub_rtCoreEnv_d2 lk_dec_sub_core_e
        (list_sublist_of_filter_eq_e (fun f => f.name == "lk_expr_pset_clear") rfl))
      (by t_kernel_rfl) lk_expr_pset_clear_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs =>
        lk_expr_pset_clear_ext_wp _ (sfCanonΓL1_has_dec_ext_or_decode ro hnd) xs m Q _ hs)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_expr_pset_clear])
    (f := lk_expr_pset_destroy)
    (lkExprMap_sub_rtCoreEnv_d2 (fs := [c0_mheap_free])
      (em := [lk_expr_pset_clear, lk_expr_pset_destroy]) c0_mheap_free_sub_core_e
      (list_sublist_of_filter_eq_e (fun f =>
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
  fun xs m Q X hs => api.hstep Γ₀ k lk_tc_state_destroy tcStateDestroy_mem_l2_e hfl hsc hmb xs m Q X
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

/-! ## 3. General `sfCanonΓ` Lifters & `sf3bAdCode → sfAdCodeSpec Γplain Γ` Weakening -/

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

/-- **`[P1-3]` `sf3bAdCode → sfAdCodeSpec Γplain Γ` Weakening:**
weakens `sf3bAdCode` (using `sfCanonΓ3bPre`) directly to the exact `Ψ3b = sfAdCodeSpec Γplain Γ`
consumed by `FullWpCanon.sf5StageCanonOk_of_deps` and `Lk4fSingleFile*X64Emit`! -/
theorem sf3bAdCode_le_sfAdCodeSpec {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    {p : BitVec 64} {a b : List Ty} {xs : Tup Val a} {m : Mem 64} {P : Post b} {E : XPost}
    (h : sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro p a b xs m P E) :
    sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro p a b xs m P E := by
  have hLe := FullWpCanon.sfCanonΓ_of_L3bPre deps modeV ro
  rcases h with ⟨f, hf, ha, hb, hca, hΓ⟩ | (⟨ha, hb, hca, hΓ⟩ | (⟨ha, hb, hca, hΓ⟩ | hMv))
  · exact Or.inl ⟨f, hf, ha, hb, hca, hLe _ _ _ _ _ _ _ hΓ⟩
  · exact Or.inr (Or.inl ⟨ha, hb, hca, hLe _ _ _ _ _ _ _ hΓ⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hca, hLe _ _ _ _ _ _ _ hΓ⟩))
  · exact Or.inr (Or.inr (Or.inr hMv))

theorem wpRoInd_sf3bAdCode_to_sfAdCodeSpec {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    {as rs : List Ty} {body : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) body xs m Q X) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro) body xs m Q X :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ hp => sf3bAdCode_le_sfAdCodeSpec deps modeV ro hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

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

/-- Lift `lk_sf_check_decls_hooks` into any `sf3bPostFns` extension over `sfCanonΓ3bPre`. -/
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
      (sf3b_prefix_of_L2 api hL2Sub modeV ro tcStateInit_mem_l2_e hStI hStIXf
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L2 api hL2Sub modeV ro tcStateDestroy_mem_l2_e hStD hStDXf
        (by decide) (by decide) (by decide) (by decide))
      hDecl xs m Q _ hs) (fun _ _ _ _ _ h => h)

/-- Lift `lk_sf_check_file_from_empty` wired to unconditional `lkEnvDestroyExtSpec` (`[P0-1]`)! -/
theorem sf3b_has_check_file_from_empty_gen
    {rest : List Fn} (hnotRest : "lk_sf_check_file_from_empty" ∉ rest.map Fn.name) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      (sf3bPreCheckFile ++ lk_sf_check_file_from_empty :: rest)).Has "lk_sf_check_file_from_empty"
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec S_stInit S_stDest S_decl)) := by
  have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  have hDeclsH := sf3b_has_check_decls_hooks_gen deps api hL2Sub modeV ro hL1Le hndRt
    hStIM hStIXf hStI hStDM hStDXf hStD hDcM hDecl (rest := [lk_sf_check_decls]) (by decide)
  exact foldFnEnv_has_of_wpRoInd_split hxb hnotRest (fun xs m Q hs =>
    lk_sf_check_file_from_empty_wp ro _ _ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
      (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        hStIM hStDM hDcM)
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_malloc ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_free ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_env_init ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_env_destroy_ext ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      hDeclsH xs m Q _ hs) (fun _ _ _ _ _ h => h)

/-- **Master `sfCanonΓ` Lifter for `lk_sf_run_arena_decoded`** over `lkEnvDestroyExtSpec`
(`[P0-1]`, eliminating `hRun` uniformly across X64 & SWAR Arm64, Plain & Mode-V)! -/
theorem sfCanonΓ_has_run_arena_decoded_gen
    {S_modeV : Spec [i64, i64, i64, i64, i64] [i32]} (hMvM : SpecMono S_modeV)
    (hModeV : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreRunArena).Has
      "lk_sf_check_file_mode_v" S_modeV) :
    (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_run_arena_decoded"
      (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
        (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
        S_modeV
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
          lkEnvDestroyExtSpec
          (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec S_stInit S_stDest S_decl))
        (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)) := by
  have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  have hL1 : ∀ {g : Sym} {a b : List Ty} {S : Spec a b},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ lkSfIndHelperSrc_fns.map Fn.name →
      g ∉ sf3aPostFns.map Fn.name → g ∉ lkSfAdCbSrc_fns.map Fn.name →
      g ∉ sf3bPreRunArena.map Fn.name →
      (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreRunArena).Has g S :=
    fun h h1 h2 h3 h4 => sf3b_prefix_of_L1 deps modeV ro hL1Le h h1 h2 h3 h4
  have hFile := sf3b_has_check_file_from_empty_gen deps api hL2Sub modeV ro hL1Le hndRt
    hStIM hStIXf hStI hStDM hStDXf hStD hDcM hDecl
    (rest := [lk_sf_check_decls_native, lk_sf_check_file_native, lk_sf_check_file_mode_v])
    (by decide)
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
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

/-- Trivial bottom Mode-V spec (`False`) for Plain-mode (`trusted_mv_ptr = 0#64`) invocations. -/
@[expose] def sfModeVBotSpec : Spec [i64, i64, i64, i64, i64] [i32] := fun _ _ _ _ => False
theorem sfModeVBotSpec_mono : SpecMono sfModeVBotSpec := fun _ _ _ _ _ _ h _ => False.elim h
theorem sf3b_has_modeV_bot {Γ : Env} :
    Γ.Has "lk_sf_check_file_mode_v" sfModeVBotSpec := fun _ _ _ _ h => False.elim h

/-! ## 4. `[P1-3]` 19-Rule `CastB` CPS Soundness (`lkTcStateInitExtSpec` + `lkEnvDestroyExtSpec`) -/

/-- Bounded 19-rule `CastB` soundness postcondition on a decoded stream `ds : List LkDecl`,
matching `UnivSingleFileTopWp.sfUnivNativePostCastB` 1-to-1! -/
@[expose] def SfStreamSoundCastB8 : Prop :=
  ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv' : LkEnv) (env' : Spec.VEnv),
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
    EnvFreshAligned lkenv' env' ∧
    Spec.VEnv.empty.LE env' ∧
    (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
        (.const stdFalseName []))

/-- Byte-level 19-rule `CastB` soundness postcondition (`sfDecodeFilePure bs = some ds ∧ ...`). -/
@[expose] def SfBytesSoundCastB8 (bs : List UInt8) : Prop :=
  ∃ ds, sfDecodeFilePure bs = some ds ∧ SfStreamSoundCastB8

private theorem lkSfDeclLoopSpec_castB_ext_aux {CanonAxOk : LkAxiomVal → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hStep : SfLoopStepSoundCastB CanonAxOk StInitMem KeepFrame KeepMeta S_declIn S_declOut
      rt pool st envPtr declsPtr hooks) :
    ∀ (idx : Nat) (dsP ptrs : List (BitVec 64)) (ds : List LkDecl)
      (budSub0 bud0 : VBudget) (oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv0 : LkEnv) (env0 : Spec.VEnv) (H0 : LkHeapMap)
      (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
      dsP.length = ds.length → (∀ d ∈ ds, SfSupportedDecl d) →
      (∀ d ∈ ds, ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d) →
      SfDeclLoopInvCastB rt envPtr budSub0 bud0 oc0 lkenv0 env0 H0 m →
      SfDeclsLiveIn ptrs ds H0 → KeepMeta m →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆ StInitMem st rt pool envPtr ⋆
       SfDeclsArrayMem declsPtr idx ptrs ⋆ KeepFrame ⋆ F_used) m →
      lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks idx dsP m Q →
      lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks idx dsP m
        (fun (rc, ()) m' => Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_end : Mem 64 → Prop),
              SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
              KeepMeta m' ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
               StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_end) m' ∧
              env0.LE env' ∧
              (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
                ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
                  (.const stdFalseName []))))
  | idx, [], ptrs, ds, budSub0, bud0, oc0, lkenv0, env0, H0, F_used, m, Q,
      hlen, _, _, hInv, hLive, hMeta, hMem, hPre => by
    cases ds with
    | cons _ _ => simp at hlen
    | nil =>
      cases ptrs with
      | cons _ _ => exact absurd hLive.1 (by simp)
      | nil =>
        dsimp only [lkSfDeclLoopSpec] at hPre ⊢
        refine ⟨hPre, fun _ => ⟨budSub0, bud0, oc0, lkenv0, env0, H0,
          SfDeclsArrayMem declsPtr idx [] ⋆ F_used, hInv, hMeta, by fperm hMem,
          Spec.VEnv.le_refl _, fun hF => sfDeclLoopInvCastB_consistent_bounded hInv hF⟩⟩
  | idx, p0 :: restP, ptrs, ds, budSub0, bud0, oc0, lkenv0, env0, H0, F_used, m, Q,
      hlen, hSup, hPolAll, hInv, hLive, hMeta, hMem, hPre => by
    cases ds with
    | nil => simp at hlen
    | cons d restD =>
      cases ptrs with
      | nil => exact absurd hLive.1 (by simp)
      | cons p restPtr =>
        dsimp only [lkSfDeclLoopSpec] at hPre ⊢
        rcases hPre with ⟨⟨Rp, hmCell⟩, hStepPre⟩
        have hEqP : p0 = p := by
          have t1 : (SfDeclsArrayMem declsPtr idx (p :: restPtr) ⋆
              (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
               StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by fperm hMem
          have t2 := sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
              SfDeclsArrayMem declsPtr (idx + 1) restPtr)
            (fun _ ha => sfDeclsArrayMem_cons_split ha) t1
          have h1 := loadVal_cell64 hmCell
          have h2 := loadVal_cell64 (by fperm t2 : (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8))
            p ⋆ _) m)
          rw [h1] at h2; exact Option.some.inj h2
        subst hEqP; refine ⟨⟨Rp, hmCell⟩, ?_⟩
        have hStepOut := hStep idx p0 restPtr d restD budSub0 bud0 oc0 lkenv0 env0 H0 F_used m _
          hInv (hSup d List.mem_cons_self) (hPolAll d List.mem_cons_self env0 lkenv0)
          hLive hMeta hMem hStepPre
        refine hOutM _ _ _ _ _ _ hStepOut fun ⟨rc, ⟨⟩⟩ m1 ⟨hNext, hRes1⟩ => ?_
        dsimp only at hNext ⊢; by_cases hrc : rc ≠ 0#32
        · rw [ite_eq_left hrc] at hNext ⊢; exact ⟨hNext, fun h0 => absurd h0 hrc⟩
        · rw [ite_eq_right hrc] at hNext ⊢
          obtain ⟨budSub1, bud1, oc1, lkenv1, env1, H1, F1, hInv1, hMeta1, hLe1, hLive1, hMem1⟩ :=
            hRes1 (Decidable.of_not_not hrc)
          have hih := lkSfDeclLoopSpec_castB_ext_aux hOutM hStep (idx + 1) restP restPtr restD
            budSub1 bud1 oc1 lkenv1 env1 H1 F1 m1 Q (by simpa using hlen)
            (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
            (fun x hx => hPolAll x (List.mem_cons_of_mem _ hx))
            hInv1 hLive1 hMeta1 hMem1 hNext
          refine lkSfDeclLoopSpec_mono hOutM hih fun ⟨rcF, ⟨⟩⟩ mF ⟨hqF, hResF⟩ =>
            ⟨hqF, fun hrcF => ?_⟩
          obtain ⟨budSub', bud', oc', lkenv', env', H', F_end, hInv', hMeta', hCore', hLe',
            hCons'⟩ := hResF hrcF
          exact ⟨budSub', bud', oc', lkenv', env', H', F_end, hInv', hMeta', hCore',
            Spec.VEnv.le_trans hLe1 hLe', hCons'⟩

/-- **19-Rule `CastB` Full-Freeing CPS Soundness for `lkSfCheckDeclsHooksSpec`**
(over `lkTcStateInitExtSpec` + ANY `SpecMono S_stDest`, ZERO `SfTcStateFrameOk.stDest_pres`!). -/
theorem lkSfCheckDeclsHooksSpec_castB_sound_bounded_ext {CanonAxOk : LkAxiomVal → Prop}
    {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPolAll : ∀ d ∈ ds, ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declIn (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declOut (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundCastB8) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢; rcases hPre with ⟨upEnv, R0, hm0, hbr⟩
  refine ⟨upEnv, R0, hm0, ?_⟩
  by_cases hu : upEnv ≠ 0#64; · rw [ite_eq_left hu] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hu] at hbr ⊢
  by_cases hnd : BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hnd] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hnd] at hbr ⊢
  refine hMh.mal_mono _ _ _ _ _ _
    (hMh.mal_pres (kept := []) (by decide) (by fperm hEmptyMem :
      (LkLiveHeapInvCore rt H0 ⋆ (lkEnvLiveMem H0 envPtr {} ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        F0)) m0) (fun _ h => by cases h) hbr) fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hs : stRaw = 0#64; · rw [ite_eq_left hs] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hs] at h1 ⊢; obtain ⟨hm1a, hOwnSt1, _, _⟩ := hSt1 hs
  have hOwn1 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1 := fun bp hbp => by
    simp only [List.mem_singleton] at hbp; subst hbp; exact hOwnSt1
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆
      (sfScratchPad 216#64 stRaw ⋆ lkEnvLiveMem H0 envPtr {} ⋆
       SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine lkTcStateInitExtSpec_mono _ _ _ _ _ _ (lkTcStateInitExtSpec_pres hm1 hOwn1 h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_; dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢; obtain ⟨hm2a, hOwn2⟩ := hOk2 hok
  have hm2 : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr {} ⋆
      sfTcStateInitMem stRaw rt pool envPtr ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      sfScratchPad 216#64 stRaw ⋆ F0) m2 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm2a
  rcases h2 with ⟨dsP, hlenP, hfitP, hlp2⟩
  have hdsLen : (BitVec.ofNat 64 ds.length).toNat = ds.length := by
    have hle := (sfDecodeFilePure_supported hDec).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold sfMaxTableItems at hle; omega)]
  refine ⟨dsP, hlenP, hfitP, ?_⟩
  have hInv2 : SfDeclLoopInvCastB rt envPtr VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m2 :=
    sfDeclLoopInvCastB_empty (by dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hm2; fperm hm2)
  have hLpOut := lkSfDeclLoopSpec_castB_ext_aux hOutM (hStep stRaw) 0 dsP ptrs ds
    VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 F0 m2
    (fun (rc, ()) m3 => lkCps S_stDest (stRaw, ()) (fun () m4 =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3)
    (hlenP.trans hdsLen) (sfDecodeFilePure_supported hDec).2 hPolAll hInv2 hLive0 hOwn2 hm2 hlp2
  refine lkSfDeclLoopSpec_mono hOutM hLpOut fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  refine hStDM _ _ _ _ _ _ h3 fun () _ h4 =>
    hMh.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', _, _, hInv3, _, _, hLe', hCons'⟩ := hRes3 hrc0
  exact ⟨budSub', bud', oc', lkenv', env', hInv3.1, hInv3.2.1, hInv3.2.2.1, hLe', hCons'⟩

/-- **19-Rule `CastB` Full-Freeing CPS Soundness for `lkSfCheckFileFromEmptySpec`**
(over `lkEnvDestroyExtSpec` + `lkTcStateInitExtSpec` + ANY `SpecMono S_stDest`, shared by BOTH
Plain and Mode-V `CastB` drivers!). -/
theorem lkSfCheckFileFromEmptySpec_castB_sound_bounded_ext {CanonAxOk : LkAxiomVal → Prop}
    {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPolAll : ∀ d ∈ ds, ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
      lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        S_declOut)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  have hFileHeap := sfCheckFileEmptyHeapOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundCastB8) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps] at hPre ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right hrt] at hPre ⊢
  refine hFileHeap.mheap.mal_mono _ _ _ _ _ _
    (hFileHeap.mheap.mal_pres (kept := []) (by decide) (by fperm hArr0 :
      (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0)
      (fun _ h => by cases h) hPre) fun ⟨envRaw, ⟨⟩⟩ m1 ⟨h1, hE1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases henv : envRaw = 0#64
  · rw [ite_eq_left henv] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right henv] at h1 ⊢; obtain ⟨hm1a, _, _, _⟩ := hE1 henv
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region envRaw 64 ⋆
      (sfScratchPad 64#64 envRaw ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine hFileHeap.envInit_mono _ _ _ _ _ _ (hFileHeap.envInit_empty henv hm1 h1)
    fun () m2 ⟨h2, hm2⟩ => ?_
  have hm2' : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envRaw {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ (sfScratchPad 64#64 envRaw ⋆ F0)) m2 := by fperm hm2
  have hDcl := lkSfCheckDeclsHooksSpec_castB_sound_bounded_ext hDec hPolAll hStDM hOutM
    (hStep envRaw) hLive0 hm2' h2
  refine lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono hStDM hOutM _ _ _ _ _ _ hDcl fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  exact hFileHeap.envDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
    hFileHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, hRes3⟩

/-! ## 5. `[P1-2]` Zero-`LkExtFramed` `Ext` Lifecycle Witnesses & Non-Empty `LkEnv` Teardown -/

/-- Bracket a fresh `mheapMallocObjSpec` + inner step + `mheapFreeObjSpec` into
`lkDecodeModel.PreservesRoots` for all pre-existing roots AND raw allocations. -/
theorem lkDecode_preservesRoots_malloc_free_e {st0 st1 st2 st3 : DecodeSt} {roots : Bag}
    {p : BitVec 64}
    (h1 : lkDecodeModel.PreservesRoots st0 st1 roots)
    (hFresh : ∀ q sz tk, lkDecodeModel.rawLive st0 q sz tk → q ≠ p)
    (h2 : lkDecodeModel.PreservesRoots st1 st2 roots)
    (h3 : lkDecodeModel.PreservesRootsExcept st2 st3 roots p) :
    lkDecodeModel.PreservesRoots st0 st3 roots :=
  ⟨fun q v hq hd => h3.1 q v hq (h2.1 q v hq (h1.1 q v hq hd)),
   fun q sz tk hl => h3.2 q sz tk (hFresh q sz tk hl) (h2.2 q sz tk (h1.2 q sz tk hl))⟩

private theorem lkKernelFresh_strObj_atPtr_e {s : BitVec 64} {cap1 : Nat} (h46 : 46 ≤ cap1)
    (hfit : cap1 ≤ 2 ^ 64) :
    let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
    sObj.pay.Wf sObj.hdr sObj.cap ∧ LkObjCsSzWf sObj ∧
    sObj.atPtr s =
      (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
       cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46)) := by
  intro sObj; have hlen : lkKernelFreshBytes.length = 14 := rfl
  refine ⟨⟨by simp [sObj, lkStrHdr, lkTagString], by decide, by decide, hlen, by omega, hfit⟩,
    (fun _ _ hc => by cases hc), ?_⟩
  dsimp only [sObj, LkHeapObj.atPtr, LkObjPayload.atPtr]; simp only [hlen]
  change (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
      (cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46))) = _
  ac_rfl

private theorem lkNameMkStr_ctorObj_atPtr_e {p pre s hash : BitVec 64} {cap2 : Nat}
    (h32 : 32 ≤ cap2) (hfit : cap2 ≤ 2 ^ 64) :
    let nmObj : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := cap2, pay := .ctor [pre, s] (scalarToBytes i64 hash) }
    nmObj.pay.Wf nmObj.hdr nmObj.cap ∧ LkObjCsSzWf nmObj ∧
    nmObj.atPtr p =
      (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
       cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆ cell64 (p + 24#64) hash ⋆
       region (p + 32#64) (cap2 - 32)) := by
  intro nmObj; have hscLen : (scalarToBytes i64 hash).length = 8 := scalarToBytes_length i64 hash
  have hwf : nmObj.pay.Wf nmObj.hdr nmObj.cap :=
    ⟨by simp [nmObj, lkMkCtorHdr, lkMaxCtorTag], by simp [nmObj, lkMkCtorHdr],
     by simp [lkMaxCtorNumObjs], by simp [hscLen]; omega, hfit⟩
  have hcs : LkObjCsSzWf nmObj :=
    lkObjCsSzWf_mkCtor (tag := 1) (objs := [pre, s]) (sc := scalarToBytes i64 hash) (cap := cap2)
      (by unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; simp [hscLen])
      (by unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; simp [hscLen]; omega)
  refine ⟨hwf, hcs, ?_⟩
  dsimp only [nmObj, LkHeapObj.atPtr, LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, sep_emp, hscLen]
  simp only [List.length_cons, List.length_nil]
  have ha16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hcell24 : bytes (p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8)) (scalarToBytes i64 hash) =
      cell64 (p + 24#64) hash := rfl
  rw [ha16, hcell24]
  change (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
      ((cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s) ⋆
       cell64 (p + 24#64) hash ⋆ region (p + 32#64) (cap2 - 32))) = _
  ac_rfl

private theorem lkKernelFresh_strMemAt_e {s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (s + 8#64) 14#64 ⋆ bytes (s + 32#64) lkKernelFreshBytes ⋆ R) m) :
    lkStringMemAt s (lkKernelFreshBytes.take 13) m := by
  have hsp : bytes (s + 32#64) lkKernelFreshBytes =
      (bytes (s + 32#64) (lkKernelFreshBytes.take 13) ⋆
       bytes (s + 32#64 + BitVec.ofNat 64 (lkKernelFreshBytes.take 13).length) [0]) := by
    have hlen : lkKernelFreshBytes = lkKernelFreshBytes.take 13 ++ [0] := by decide
    rw [hlen]; unfold bytes; exact Mem.At_append_sep _ _ _ (by decide)
  rw [hsp] at hm
  refine ⟨by decide,
    bytes (s + 32#64 + BitVec.ofNat 64 (lkKernelFreshBytes.take 13).length) [0] ⋆ R, ?_⟩
  rw [show BitVec.ofNat 64 ((lkKernelFreshBytes.take 13).length + 1) = 14#64 by decide]; fperm hm

private theorem lkTcStateMem_emptyCaches_to_region216_e {st rt pool env ngP ngI ev : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkTcStateMem st rt pool env ngP ngI 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ev ⋆ R) m) :
    (region st 216 ⋆ R) m := by
  have h27 : (array64 st [rt, pool, env, ngP, ngI, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, ev] ⋆ R) m := by
    unfold lkTcStateMem lkNameGenMem lkExprMapMem lkExprPsetMem at hm
    simp only [array64, BitVec.add_assoc] at hm ⊢; framecalc using hm
  exact sf_array64_to_region (by simp) h27

/-- **Reusable Unconditional `lkTcStateDestroyExtSpec` Witness** over `lkDecodeModel.inv` (ZERO
`LkExtFramed` precondition!) when all 7 caches are empty (`0#64`) and `ngPfx` is rooted! -/
theorem lkTcStateDestroyExt_decode_emptyCaches {rt st pool env ngPfx envVer : BitVec 64}
    {st0 : DecodeSt} {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (lkDecodeModel.inv rt st0 (bagAdd (bagSingle ngPfx) roots) ⋆
      lkTcStateMem st rt pool env ngPfx 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆ R) m)
    (hQ : ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st0 st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆ region st 216 ⋆ R) m' → Q () m') :
    lkTcStateDestroyExtSpec (st, ()) m Q (fun _ _ _ _ => False) := by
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
  refine ⟨rt, _, by fperm hm, ngPfx, 0#64, _, by fperm hm, fun m1 hm1 => ?_⟩
  refine Or.inr ⟨st0, roots, _, by fperm hm1, fun _ st' ex m2 hp hm2 => ?_⟩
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
          have hst := lkTcStateMem_emptyCaches_to_region216_e (st := st) (m := m10) (R := Rcore)
            (by unfold lkTcStateMem; dsimp only [M0, M1, M2, M3, M4, S0, S1] at hm10; fperm hm10)
          dsimp only [Rcore] at hst; fperm hst)⟩

/-- **Reusable Unconditional `lkTcStateInitExtSpec` Witness** directly over `lkDecodeModel.inv`
(ZERO `LkExtFramed` precondition!), handling BOTH `MultiMayOom regs 46` / `MultiMayOom regs 32`
OOM cleanup paths AND full success! Shared by BOTH Plain (`envPtr ≠ 0`) & Mode-V (`envPtr = 0`)! -/
theorem lkTcStateInitExt_decode_witness {rt stRaw pool envPtr : BitVec 64}
    {st0 : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hEnv : envPtr = 0#64 ∨ ∃ ver F', F = (cell64 (envPtr + 40#64) ver ⋆ F'))
    (hm0 : (lkDecodeModel.inv rt st0 roots ⋆ region stRaw 216 ⋆ F) m0)
    (hOom : ∀ (st' : DecodeSt) (extra : Bag) (m1 : Mem 64),
      lkDecodeModel.PreservesRoots st0 st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆ region stRaw 216 ⋆ F) m1 → Q (0#32, ()) m1)
    (hOk : ∀ (nm : BitVec 64) (st2 : DecodeSt) (ver : BitVec 64) (m1 : Mem 64),
      lkDecodeModel.PreservesRoots st0 st2 roots →
      (lkDecodeModel.inv rt st2 (bagAdd (bagSingle nm) roots) ⋆
       lkTcStateMem stRaw rt pool envPtr nm 0#64
         0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         0#64 0#64 0#64 0#64 0#64 0#64 (lkTcEnvVerTag envPtr ver) ⋆ F) m1 →
      Q (1#32, ()) m1) :
    lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ()) m0 Q (fun _ _ _ _ => False) := by
  have hAfterPre : ∀ (ver : BitVec 64) (m1 : Mem 64),
      (lkDecodeModel.inv rt st0 roots ⋆
       lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ F) m1 →
      lkCps lkNgenInitKernelFreshExtSpec (rt, stRaw + 24#64, ()) (fun (ok, ()) m2 =>
        Q (if ok = 0#32 then 0#32 else 1#32, ()) m2) m1 := by
    intro ver m1 hm1
    let stNoNg : Mem 64 → Prop :=
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
      lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver)
    have hPreEq : lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) =
        (region (stRaw + 24#64) 16 ⋆ stNoNg) := by
      funext x; apply propext; unfold lkTcStateInitPreNgen; dsimp only [stNoNg]
      constructor <;> intro hx <;> fperm hx
    rw [hPreEq] at hm1
    obtain ⟨mI, mR, huI, hdI, ⟨w0, hrl0, hnd0, hrc0, hwmem0⟩, hmR⟩ := sep_iff.mp (by fperm hm1 :
      (lkDecodeModel.inv rt st0 roots ⋆ (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F)) m1)
    let Rw0 := lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem st0.1 w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []
    have hm1Flat : (MultiHeapInv rt w0.regs w0.live ⋆ lkRtMetaMem rt w0.rm ⋆
        region (stRaw + 24#64) 16 ⋆ (Rw0 ⋆ stNoNg ⋆ F)) m1 := by
      have t := sep_iff.mpr ⟨mI, mR, huI, hdI, hwmem0, hmR⟩
      unfold LkDecodeZoneData.mem at t; dsimp only [Rw0]; fperm t
    refine ⟨w0.regs, w0.live, w0.rm, Rw0 ⋆ stNoNg ⋆ F, hm1Flat,
      fun mOom _ hmOom => ?_, fun s m2 hs => ?_⟩
    · simp only [↓reduceIte]
      have hInvOom : (lkDecodeModel.inv rt st0 (bagAdd bagEmpty roots) ⋆
          (lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stNoNg ⋆ F)) mOom := by
        rw [bagAdd_empty_left]
        have t : (w0.mem ⋆ (lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stNoNg ⋆ F)) mOom := by
          unfold LkDecodeZoneData.mem; dsimp only [Rw0] at hmOom; fperm hmOom
        exact sep_mono (fun _ hw => ⟨w0, hrl0, hnd0, hrc0, hw⟩) t
      have hRegOom := lkTcStateMem_emptyCaches_to_region216_e (st := stRaw) (m := mOom)
        (R := lkDecodeModel.inv rt st0 (bagAdd bagEmpty roots) ⋆ F)
        (by unfold lkTcStateMem; dsimp only [stNoNg] at hInvOom; fperm hInvOom)
      exact hOom st0 bagEmpty mOom ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩ (by fperm hRegOom)
    · rcases hs with ⟨regs1, cap1, _, hsNe, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2⟩
      have hcap1Fit : cap1 ≤ 2 ^ 64 := by rw [hcap1]; decide
      obtain ⟨hSWf, hSCs, hSAtEq⟩ := lkKernelFresh_strObj_atPtr_e (s := s) h46 hcap1Fit
      let sObj : LkHeapObj :=
        { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
      have hSMem : lkStringMemAt s (lkKernelFreshBytes.take 13) m2 :=
        lkKernelFresh_strMemAt_e (by fperm hm2)
      have hBagNil : bagAdd (bagOfPtrList []) roots = roots := by
        funext q; simp [bagOfPtrList, bagAdd, bagEmpty]
      have hIns1 := lkDecodeInv_insert_fresh (consumed := []) (rest := roots)
        (eo := sObj) (extraLive := AllocMap.insert w0.live s cap1) (liveMpz' := w0.rm.liveMpzLimbs)
        w0 (by rw [hBagNil]; exact hrl0) hnd0 (by rw [hBagNil]; exact hrc0)
        hsNe hsNs hsAl rfl hSWf hSCs (fun _ _ _ _ _ h => by cases h) hlvNoneS
        (fun _ _ _ => rfl) (fun _ h => by cases h) (Or.inl ⟨rfl, rfl⟩)
        (by dsimp only [Rw0] at hm2; rw [hSAtEq]; fperm hm2)
      obtain ⟨_, hLe01, hm2Inv⟩ := hIns1
      let st1 : DecodeSt := (st0.1.insert s sObj, st0.2)
      have hp01 : lkDecodeModel.PreservesRoots st0 st1 roots :=
        ⟨fun _ _ _ hd => lkDecodeDenNz_mono hLe01 hd, fun _ _ _ hl => hl⟩
      obtain ⟨mI1, mR1, huI1, hdI1, ⟨w1, hrl1, hnd1, hrc1, hwmem1⟩, hmR1⟩ := sep_iff.mp hm2Inv
      let Rw1 := lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
        lkHeapObjsMem st1.1 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []
      have hm2Flat : (MultiHeapInv rt w1.regs w1.live ⋆ lkRtMetaMem rt w1.rm ⋆
          (Rw1 ⋆ region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F)) m2 := by
        have t := sep_iff.mpr ⟨mI1, mR1, huI1, hdI1, hwmem1, hmR1⟩
        unfold LkDecodeZoneData.mem at t; dsimp only [Rw1]; fperm t
      refine ⟨1723#64, lkKernelFreshBytes.take 13, w1.regs, w1.live, w1.rm,
        Rw1 ⋆ region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F,
        by simp [lkNameHashAt, isTaggedScalar], hSMem, hm2Flat,
        fun mOom _ hmOom => ?_, fun nm m3 hnm => ?_⟩
      · -- OOM branch (`MultiMayOom regs 32`): dec `1#64` + dec `s` via `lkDecObjSpec lkDecodeModel`
        have hmOomInv : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle s) roots) ⋆
            (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F)) mOom := by
          have t : (w1.mem ⋆ (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F)) mOom := by
            unfold LkDecodeZoneData.mem; dsimp only [Rw1] at hmOom; fperm hmOom
          exact sep_mono (fun _ hw => ⟨w1, hrl1, hnd1, hrc1, hw⟩) t
        obtain ⟨st1a, hp1a, _, hm1a⟩ := lkDecodeModel.scalar_intro rt st1
          (bagAdd (bagSingle s) roots) 1#64 (.name .anonymous)
          (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F) mOom .nameAnon hmOomInv
        refine Or.inr ⟨st1a, bagAdd (bagSingle s) roots, region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F,
          hm1a, fun _ st2a ex2a m2a hp2a hm2a => ?_⟩
        have hBagSw : bagAdd ex2a (bagAdd (bagSingle s) roots) =
            bagAdd (bagSingle s) (bagAdd ex2a roots) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hBagSw] at hm2a
        refine Or.inr ⟨st2a, bagAdd ex2a roots, region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F,
          hm2a, fun _ st3a ex3a m3a hp3a hm3a => ?_⟩
        refine ⟨lkDecodeModel.inv rt st3a (bagAdd ex3a (bagAdd ex2a roots)) ⋆ stNoNg ⋆ F,
          by fperm hm3a, ?_⟩
        rw [ite_eq_left rfl]; intro m4a hm4a; simp only [↓reduceIte]
        have hReg4 := lkTcStateMem_emptyCaches_to_region216_e (st := stRaw) (m := m4a)
          (R := lkDecodeModel.inv rt st3a (bagAdd (bagAdd ex3a ex2a) roots) ⋆ F)
          (by rw [bagAdd_assoc]; unfold lkTcStateMem; dsimp only [stNoNg] at hm4a; fperm hm4a)
        have hp1a' : lkDecodeModel.PreservesRoots st1 st1a roots :=
          ⟨fun q v hq hd => hp1a.1 q v (bagAdd_pos_right hq) hd, hp1a.2⟩
        have hpAll : lkDecodeModel.PreservesRoots st0 st3a roots :=
          hp01.trans (hp1a'.trans
            ((hp2a.mono fun _ hq => bagAdd_pos_right hq).trans
              (hp3a.mono fun _ hq => bagAdd_pos_right hq)))
        exact hOom st3a (bagAdd ex3a ex2a) m4a hpAll (by fperm hReg4)
      · -- Success branch: insert `nmObj` consuming `bagSingle s`!
        rcases hnm with ⟨regs2, cap2, _, hnmNe, hnmAl, hnmNs, h32, hcap2, hlvNoneNm, hm3⟩
        have hcap2Fit : cap2 ≤ 2 ^ 64 := by rw [hcap2]; decide
        let hashV := lkMixHash 1723#64 (lkHashStrBytes (lkKernelFreshBytes.take 13) 11#64)
        obtain ⟨hNWf, hNCs, hNAtEq⟩ := lkNameMkStr_ctorObj_atPtr_e
          (p := nm) (pre := 1#64) (s := s) (hash := hashV) h32 hcap2Fit
        let nmObj : LkHeapObj :=
          { hdr := lkMkCtorHdr 1 2 8, cap := cap2
          , pay := .ctor [1#64, s] (scalarToBytes i64 hashV) }
        have hBagS : bagAdd (bagOfPtrList [s]) roots = bagAdd (bagSingle s) roots := by
          funext q; simp [bagOfPtrList, bagAdd, bagEmpty]
        have hIns2 := lkDecodeInv_insert_fresh (consumed := [s]) (rest := roots)
          (eo := nmObj) (extraLive := AllocMap.insert w1.live nm cap2)
          (liveMpz' := w1.rm.liveMpzLimbs)
          w1 (by rw [hBagS]; exact hrl1) hnd1 (by rw [hBagS]; exact hrc1)
          hnmNe hnmNs hnmAl rfl hNWf hNCs (fun _ _ _ _ _ h => by cases h) hlvNoneNm
          (fun q _ hns => by
            have hq1 : q ≠ 1#64 := fun h => by rw [h] at hns; cases hns
            simp [nmObj, LkObjPayload.children, countPtr]; exact hq1.symm)
          (fun c hc => by
            simp only [nmObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
              or_false] at hc
            rcases hc with rfl | rfl
            · exact Or.inr (Or.inl (by decide))
            · exact Or.inr (Or.inr ⟨sObj, lkHeapMap_insert_self _ _ _⟩))
          (Or.inl ⟨rfl, rfl⟩)
          (by dsimp only [Rw1] at hm3; rw [hNAtEq]; fperm hm3)
        obtain ⟨_, hLe12, hm3Inv⟩ := hIns2
        let st2 : DecodeSt := (st1.1.insert nm nmObj, st0.2)
        have hp02 : lkDecodeModel.PreservesRoots st0 st2 roots :=
          hp01.trans ⟨fun _ _ _ hd => lkDecodeDenNz_mono hLe12 hd, fun _ _ _ hl => hl⟩
        refine ⟨lkDecodeModel.inv rt st2 (bagAdd (bagSingle nm) roots) ⋆ stNoNg ⋆ F,
          by change (lkDecodeModel.inv rt st2 (bagAdd (bagSingle nm) roots) ⋆ _) m3 at hm3Inv
             fperm hm3Inv, ?_⟩
        rw [ite_eq_right hnmNe]; intro m4 hm4
        simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
        exact hOk nm st2 ver m4 hp02
          (by unfold lkTcStateMem; dsimp only [stNoNg] at hm4; fperm hm4)
  rcases hEnv with rfl | ⟨ver, F', rfl⟩
  · refine ⟨0#64, lkDecodeModel.inv rt st0 roots ⋆ F,
      by simp only [↓reduceIte]; exact ⟨trivial, by fperm hm0⟩, fun m1 hm1 => ?_⟩
    simp only [↓reduceIte] at hm1
    exact hAfterPre 0#64 m1 (by rw [lkTcEnvVerTag, ite_eq_left rfl]; fperm hm1)
  · by_cases he : envPtr = 0#64
    · subst he
      refine ⟨0#64, lkDecodeModel.inv rt st0 roots ⋆ cell64 (0#64 + 40#64) ver ⋆ F',
        by simp only [↓reduceIte]; exact ⟨trivial, by fperm hm0⟩, fun m1 hm1 => ?_⟩
      simp only [↓reduceIte] at hm1
      exact hAfterPre 0#64 m1 (by rw [lkTcEnvVerTag, ite_eq_left rfl]; fperm hm1)
    · refine ⟨ver, lkDecodeModel.inv rt st0 roots ⋆ F',
        by rw [ite_eq_right he]; fperm hm0, fun m1 hm1 => ?_⟩
      rw [ite_eq_right he] at hm1
      exact hAfterPre ver m1 (by fperm hm1)

private theorem region64_to_env_e {env : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region env 64 ⋆ R) m) :
    ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64),
      (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m := by
  have s1 := sf_region_split (a := env) (n₁ := 32) (n₂ := 32) (by decide) hm
  have s2 := sf_region_split (a := env + 32#64) (n₁ := 4) (n₂ := 28) (by decide) (m := m)
    (by fperm s1)
  have s3 := sf_region_split (a := env + 36#64) (n₁ := 4) (n₂ := 24) (by decide) (m := m)
    (by simp only [BitVec.add_assoc] at s2; fperm s2)
  obtain ⟨qi, hq⟩ := sep_ex_l.mp (sep_mono (P := region (env + 32#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by simp only [BitVec.add_assoc] at s3; fperm s3))
  obtain ⟨tl, ht⟩ := sep_ex_l.mp (sep_mono (P := region (env + 36#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm hq))
  obtain ⟨a, ha, ham⟩ := sf_region_split_u64s (base := env) (n := 4) (m := m) (by decide)
    (by fperm ht)
  rcases a with _ | ⟨es, _ | ⟨cap, _ | ⟨len, _ | ⟨tombs, _ | _⟩⟩⟩⟩ <;> try (simp at ha)
  obtain ⟨b, hb, hbm⟩ := sf_region_split_u64s (base := env + 40#64) (n := 3) (m := m) (by decide)
    (by fperm ham)
  rcases b with _ | ⟨ver, _ | ⟨upEnv, _ | ⟨upGen, _ | _⟩⟩⟩ <;> try (simp at hb)
  refine ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, ?_⟩
  unfold lkEnvFullMem lkEnvStructMem; simp only [array64, sep_emp, BitVec.add_assoc] at hbm ⊢
  framecalc using hbm

/-- **Reusable Unconditional `Ext` Witness for `lkSfCheckFileFromEmptySpec`** on `ds = []`
directly over `SF-C1`'s `lkDecodeModel.inv` (ZERO `LkExtFramed` precondition!): discharges
`lkEnvDestroyExtSpec` + `lkTcStateInitExtSpec` + `lkTcStateDestroyExtSpec` for BOTH Plain and
Mode-V direct concrete driver witnesses (`[P1-2]`)! -/
theorem lkSfCheckFileEmptyExt_decode_witness {rt pool hooks : BitVec 64}
    {st0 : DecodeSt} {roots : Bag} {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64)
    (hm0 : (lkDecodeModel.inv rt st0 roots ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st0 st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆ R) m' → Q (rc, ()) m') :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        lkTcStateDestroyExtSpec (fun _ _ _ _ => False))
      (rt, pool, 0#64, 0#64, hooks, ()) m0 Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps]; rw [ite_eq_right hrtNe]
  refine lkDecodeInv_mheap_malloc ⟨by decide, st0, roots, R, hm0,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      exact hQ 15#32 stO bagEmpty mO hpO (by rw [bagAdd_empty_left]; exact hmO),
    fun envRaw st1 tokE m1 henvNe hp1 hEnvLive hEnvFresh hm1 => ?_⟩
  dsimp only; rw [ite_eq_right henvNe]
  have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
  rw [h64] at hEnvLive hm1
  obtain ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, hm1E⟩ :=
    region64_to_env_e (env := envRaw) (m := m1) (by fperm hm1)
  refine ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, _, by fperm hm1E, fun m2 hm2 => ?_⟩
  have hEnvDone : ∀ (rc : BitVec 32) (stD : DecodeSt) (exD : Bag) (mD : Mem 64),
      lkDecodeModel.PreservesRoots st1 stD roots →
      lkDecodeModel.rawLive stD envRaw 64 tokE →
      (lkDecodeModel.inv rt stD (bagAdd exD roots) ⋆
       lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
       lkDecodeModel.rawSlack envRaw 64 tokE ⋆ R) mD →
      lkCps lkEnvDestroyExtSpec (rt, envRaw, ()) (fun () mE =>
        lkCps c0MheapFreeSpec (rt, envRaw, ()) (fun () mF => Q (rc, ()) mF) mE) mD := by
    intro rc stD exD mD hpD henvD hmD
    refine ⟨0#64, 0#64, 0#64, 0#64, 256#32, 0#32, 0#64, 0#64, 0#64,
      lkDecodeModel.inv rt stD (bagAdd exD roots) ⋆ lkDecodeModel.rawSlack envRaw 64 tokE ⋆ R, ?_⟩
    simp only [↓reduceIte]; refine ⟨by fperm hmD, fun mE hmE => ?_⟩
    have hmEReg := sep_mono
      (P := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 0#32 0#32 (0#64 + 1#64) 0#64 0#64)
      (fun _ h => lkEnvFullMem_to_region64_d2 h) hmE
    exact lkDecodeInv_mheap_free ⟨stD, bagAdd exD roots, 64, tokE, R, henvD, by fperm hmEReg,
      fun stF mF hpF hmF => hQ rc stF exD mF
        (lkDecode_preservesRoots_malloc_free_e hp1 hEnvFresh hpD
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
  let Rst := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
    lkDecodeModel.rawSlack envRaw 64 tokE ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆ R
  have hCellVer : Rst = (cell64 (envRaw + 40#64) 0#64 ⋆
      (cell64 envRaw 0#64 ⋆ cell64 (envRaw + 8#64) 0#64 ⋆ cell64 (envRaw + 16#64) 0#64 ⋆
       cell64 (envRaw + 24#64) 0#64 ⋆ cell (t := i32) (envRaw + 32#64) 256#32 ⋆
       cell (t := i32) (envRaw + 36#64) 0#32 ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
       cell64 (envRaw + 56#64) 0#64 ⋆ lkDecodeModel.rawSlack envRaw 64 tokE ⋆
       lkDecodeModel.rawSlack stRaw 216 tokS ⋆ R)) := by
    funext x; apply propext; dsimp only [Rst]; unfold lkEnvFullMem lkEnvStructMem
    constructor <;> intro hx <;> fperm hx
  refine lkTcStateInitExt_decode_witness (st0 := st2) (roots := roots) (F := Rst)
    (Or.inr ⟨0#64, _, hCellVer⟩) (by dsimp only [Rst]; fperm hm3)
    (fun stO exO m4 hpO hm4 => by
      dsimp only; rw [ite_eq_left rfl]
      exact lkDecodeInv_mheap_free ⟨stO, bagAdd exO roots, 216, tokS,
        lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
        lkDecodeModel.rawSlack envRaw 64 tokE ⋆ R,
        hpO.2 stRaw 216 tokS hStLive, by dsimp only [Rst] at hm4; fperm hm4,
        fun stF mF hpF hmF =>
          have hpS := lkDecode_preservesRoots_malloc_free_e hp2 hStFresh hpO
            (hpF.mono fun _ hq => bagAdd_pos_right hq)
          hEnvDone 15#32 stF exO mF hpS (hpS.2 envRaw 64 tokE hEnvLive) (by fperm hmF)⟩)
    (fun nm st3 ver m4 hp3 hm4 => by
      dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      refine ⟨[], rfl, by decide, ?_⟩
      dsimp only [lkSfDeclLoopSpec]
      refine lkTcStateDestroyExt_decode_emptyCaches (st0 := st3) (roots := roots)
        hm4 fun st4 ex4 m5 hp4 hm5 =>
        lkDecodeInv_mheap_free ⟨st4, bagAdd ex4 roots, 216, tokS,
          lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
          lkDecodeModel.rawSlack envRaw 64 tokE ⋆ R,
          hp4.2 stRaw 216 tokS (hp3.2 stRaw 216 tokS hStLive),
          by dsimp only [Rst] at hm5; fperm hm5,
          fun stF mF hpF hmF =>
            have hpS := lkDecode_preservesRoots_malloc_free_e hp2 hStFresh (hp3.trans hp4)
              (hpF.mono fun _ hq => bagAdd_pos_right hq)
            hEnvDone 0#32 stF ex4 mF hpS (hpS.2 envRaw 64 tokE hEnvLive) (by fperm hmF)⟩)

/-- **`[P1-2]` Non-Empty `rc = 1` `LkEnv` Teardown Witness:**
proves on a concrete finite `Mem 64` that `lkEnvDestroyExtSpec` tears down a **NON-EMPTY `LkEnv`**
(`es ≠ 0#64`, `cap = 1`, slot `0` occupied with `state = 1#64` pointing to live `rc = 1#32` key `k`
and live `rc = 1#32` value `v`) WHILE a live `88`-byte raw block `ab` coexists in `ext`
(`MultiHeapInv`), preserving `ab` untouched and freeing `k`, `v`, and `es`! -/
theorem nv_env_destroy_ext_rc1_entry_concrete_mem
    {rt envRaw es ab k v : BitVec 64} {capAb capEs : Nat}
    {kObj vObj : LkHeapObj} {m : Mem 64}
    (hesNe : es ≠ 0#64) (hesNeAb : es ≠ ab) (hkNeV : k ≠ v)
    (hgeAb : 88 ≤ capAb) (hgeEs : 32 ≤ capEs) (hfitEs : capEs ≤ 2 ^ 64)
    (hkLast : lkRcIsLastRef kObj.hdr.rc = true) (hvLast : lkRcIsLastRef vObj.hdr.rc = true)
    (hkCh : kObj.pay.children = []) (hvCh : vObj.pay.children = [])
    (hExt0 : (LkTwoZoneExtInv rt ((LkHeapMap.empty.insert k kObj).insert v vObj)
       LkPersistMap.empty ((AllocMap.empty.insert ab capAb).insert es capEs) ⋆
       lkEnvFullMem envRaw es 1#64 1#64 0#64 256#32 0#32 1#64 0#64 0#64 ⋆
       lkEnvSlots es [{ hash := 1723#64, name := k, cinfo := v, state := 1#64 }] ⋆
       region (es + 32#64) (capEs - 32) ⋆ region ab capAb) m) :
    lkEnvDestroyExtSpec (rt, envRaw, ()) m
      (fun () m' =>
        (LkTwoZoneExtInv rt LkHeapMap.empty LkPersistMap.empty (AllocMap.empty.insert ab capAb) ⋆
         lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 0#32 0#32 2#64 0#64 0#64 ⋆
         region ab capAb) m')
      (fun _ _ _ _ => False) := by
  let ext := (AllocMap.empty.insert ab capAb).insert es capEs
  let H1 := LkHeapMap.empty.insert v vObj
  let H := H1.insert k kObj
  have hHcomm : (LkHeapMap.empty.insert k kObj).insert v vObj = H := by
    funext q; by_cases hqv : q = v
    · subst hqv; simp [H, H1, lkHeapMap_insert_self, lkHeapMap_insert_ne _ hkNeV.symm]
    · by_cases hqk : q = k
      · subst hqk; simp [H, H1, lkHeapMap_insert_self, lkHeapMap_insert_ne _ hqv]
      · simp [H, H1, lkHeapMap_insert_ne _ hqv, lkHeapMap_insert_ne _ hqk]
  rw [hHcomm] at hExt0
  let Renv := lkEnvFullMem envRaw es 1#64 1#64 0#64 256#32 0#32 1#64 0#64 0#64 ⋆
    lkEnvSlots es [{ hash := 1723#64, name := k, cinfo := v, state := 1#64 }] ⋆
    region (es + 32#64) (capEs - 32) ⋆ region ab capAb
  have hFrExt : LkExtFramed ext Renv := by
    have hFrAb : LkExtFramed (AllocMap.empty.insert ab capAb) (region ab capAb) :=
      fun q c hqc m' hm' => by
        simp [AllocMap.insert, AllocMap.empty] at hqc; rcases hqc with ⟨rfl, rfl⟩
        exact region_mem_base (by omega) hm'
    have hEsDom : ∀ m', lkEnvSlots es [{ hash := 1723#64, name := k, cinfo := v, state := 1#64 }]
        m' → es ∈ m' := fun _ hs =>
      region_mem_base (by simp) (lkEnvSlots_to_region es _ (by simp) hs)
    have hFr2 := lkExtFramed_insert (ext := AllocMap.empty.insert ab capAb) (p := es) (cap := capEs)
      hEsDom (lkExtFramed_sep_right (P := region (es + 32#64) (capEs - 32)) hFrAb)
    exact fun q c hqc m' hm' =>
      lkExtFramed_sep_right (P := lkEnvFullMem envRaw es 1#64 1#64 0#64 256#32 0#32 1#64 0#64 0#64)
        hFr2 q c hqc m' (by dsimp only [Renv] at hm'; fperm hm')
  refine ⟨es, 1#64, 1#64, 0#64, 256#32, 0#32, 1#64, 0#64, 0#64, emp, ?_⟩
  rw [ite_eq_right hesNe]
  refine ⟨[{ hash := 1723#64, name := k, cinfo := v, state := 1#64 }], capEs, rfl, hgeEs, hfitEs,
    ?_⟩
  dsimp only [lkEnvDestroySlotsExtSpec]
  refine ⟨⟨LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region ab capAb, by fperm hExt0⟩, ?_⟩
  rw [ite_eq_left (by decide : (1#64 &&& 3#64 : BitVec 64) = 1#64)]
  -- Step 1: free `rc = 1` key `k` via `Or.inl` (`lkDecExtCoreSpec` / `lkTwoZoneExt_dec_free_step`)
  have hDropK : LkWorklistDropOomSafe LkPersistMap.empty (Eq H1) 0 k kObj (H.erase k) []
      LkHeapMap.empty := by
    simp only [LkWorklistDropOomSafe, hkCh, LkDecChildrenOomPost]; refine ⟨trivial, trivial, ?_⟩
    funext q; by_cases hqk : q = k
    · subst hqk; rw [lkHeapMap_erase_self]; simp [H1, lkHeapMap_insert_ne _ hkNeV, LkHeapMap.empty]
    · dsimp only [H]; rw [lkHeapMap_erase_ne _ hqk, lkHeapMap_insert_ne _ hqk]
  refine Or.inl (lkTwoZoneExt_dec_free_step hFrExt (by dsimp only [Renv]; fperm hExt0)
    (lkHeapMap_insert_self H1 k kObj) hkLast hDropK fun Hk m1 hHk hm1 => ?_)
  subst hHk
  refine ⟨⟨LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ region ab capAb,
    by dsimp only [Renv] at hm1; fperm hm1⟩, ?_⟩
  -- Step 2: free `rc = 1` value `v` via `Or.inl` (`lkDecExtCoreSpec` / `lkTwoZoneExt`)
  have hDropV : LkWorklistDropOomSafe LkPersistMap.empty (Eq LkHeapMap.empty) 0 v vObj (H1.erase v)
      [] LkHeapMap.empty := by
    simp only [LkWorklistDropOomSafe, hvCh, LkDecChildrenOomPost]; refine ⟨trivial, trivial, ?_⟩
    funext q; by_cases hqv : q = v
    · subst hqv; rw [lkHeapMap_erase_self]; rfl
    · dsimp only [H1]; rw [lkHeapMap_erase_ne _ hqv, lkHeapMap_insert_ne _ hqv]
  refine Or.inl (lkTwoZoneExt_dec_free_step hFrExt hm1 (lkHeapMap_insert_self _ v vObj)
    hvLast hDropV fun Hv m2 hHv hm2 => ?_)
  subst hHv
  refine ⟨⟨LkTwoZoneExtInv rt LkHeapMap.empty LkPersistMap.empty ext ⋆ region ab capAb,
    by dsimp only [Renv] at hm2; fperm hm2⟩, ?_⟩
  -- Step 3: free slot array `es` via `lkZoneCore_erase_extra`!
  have hErEs : ext.erase es = AllocMap.empty.insert ab capAb := by
    funext q; by_cases hq : q = es
    · subst hq; simp [ext, AllocMap.erase, AllocMap.insert, hesNeAb, AllocMap.empty]
    · simp [ext, AllocMap.erase, AllocMap.insert, hq]
  rcases sep_pure_l.mp (by fperm hm2 :
    (LkTwoZoneExtInv rt LkHeapMap.empty LkPersistMap.empty ext ⋆ Renv) m2) with ⟨_, hZone2⟩
  obtain ⟨w2, hmW2⟩ := lkZoneCore_unpack (by fperm hZone2 :
    (LkZoneCoreInv rt LkHeapMap.empty [] LkHeapMap.empty 0 ext 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ Renv)) m2)
  have hdisj := lkZoneCore_disjoint_of_region (p := es) (cap := capEs)
    (F := LkPersistMem LkPersistMap.empty ⋆
      lkEnvFullMem envRaw es 1#64 1#64 0#64 256#32 0#32 1#64 0#64 0#64 ⋆ region ab capAb)
    w2 (by omega) (by
      have hs := sep_mono
        (P := lkEnvSlots es [{ hash := 1723#64, name := k, cinfo := v, state := 1#64 }])
        (fun _ h => lkEnvSlots_to_region es _ (by simp) h)
        (by dsimp only [Renv] at hmW2; fperm hmW2)
      have hm := sf_region_merge (a := es) (n₁ := 32) (n₂ := capEs - 32) (by omega)
        (by simp at hs; fperm hs)
      rw [show 32 + (capEs - 32) = capEs by omega] at hm; fperm hm)
  refine ⟨w2.regs, w2.live, lkRtMetaMem rt w2.rm ⋆ lkDelStackMem w2.rm [] w2.dsRest w2.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty w2.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ region ab capAb,
    w2.extra es capEs (AllocMap.insert_self _ _ _),
    by dsimp only [LkZoneCoreData.mem, Renv] at hmW2; fperm hmW2, fun regs' m3 _ hm3 => ?_⟩
  have hcore := lkZoneCore_erase_extra (rm' := w2.rm) (extraLive' := AllocMap.empty.insert ab capAb)
    w2 w2.delLen w2.delLe w2.hMinCap w2.liveObjs ⟨rfl, rfl⟩
    (fun q c hqc => by
      have hqne : q ≠ es := fun h => by
        rw [h, ← hErEs, AllocMap.erase_self] at hqc; cases hqc
      exact ⟨hqne, w2.extra q c (by rw [← hErEs, AllocMap.erase_ne _ hqne] at hqc; exact hqc)⟩)
    hdisj (by fperm hm3)
  have hReg3 : (LkTwoZoneExtInv rt LkHeapMap.empty LkPersistMap.empty
      (AllocMap.empty.insert ab capAb) ⋆
      (lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 0#32 0#32 (1#64 + 1#64) 0#64 0#64 ⋆
       region ab capAb)) m3 :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore⟩
  have h2 : (1#64 : BitVec 64) + 1#64 = 2#64 := rfl
  rw [h2] at hReg3; fperm hReg3

end

/-! ## 6. Direct `#assert_std3` Hygiene Guards -/

#assert_std3 lkEnvDestroySlotsExtSpec
#assert_std3 lkEnvDestroyExtSpec
#assert_std3 lkEnvDestroySlotsExtSpec_mono
#assert_std3 lkEnvDestroyExtSpec_mono
#assert_std3 lk_env_destroy_ext_wp
#assert_std3 sfCanonΓL1_has_env_destroy_ext
#assert_std3 sfCheckFileEmptyHeapOk_real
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
#assert_std3 sf3bAdCode_le_sfAdCodeSpec
#assert_std3 wpRoInd_sf3bAdCode_to_sfAdCodeSpec
#assert_std3 sf3b_has_check_decls_hooks_gen
#assert_std3 sf3b_has_check_file_from_empty_gen
#assert_std3 sfCanonΓ_has_run_arena_decoded_gen
#assert_std3 sfModeVBotSpec
#assert_std3 sfModeVBotSpec_mono
#assert_std3 sf3b_has_modeV_bot
#assert_std3 SfStreamSoundCastB8
#assert_std3 SfBytesSoundCastB8
#assert_std3 lkSfCheckDeclsHooksSpec_castB_sound_bounded_ext
#assert_std3 lkSfCheckFileFromEmptySpec_castB_sound_bounded_ext
#assert_std3 lkDecode_preservesRoots_malloc_free_e
#assert_std3 lkTcStateDestroyExt_decode_emptyCaches
#assert_std3 lkTcStateInitExt_decode_witness
#assert_std3 lkSfCheckFileEmptyExt_decode_witness
#assert_std3 nv_env_destroy_ext_rc1_entry_concrete_mem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
