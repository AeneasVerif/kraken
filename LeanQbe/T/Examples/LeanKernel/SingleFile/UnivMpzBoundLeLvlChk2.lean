/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# General DAG `lk_level_check_with_vis` Compiled WP (`SingleFile/UnivTcCicEnvWpLvlChk2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) real compiled FrameCalc WP
for `Env/Environment.lean:785`'s `lk_level_check_with_vis.body` over ANY live level DAG
`LiveLevelIn H l uE`, ANY finite `LiveLpsIn H lpsP lps`, and ANY
`LkTwoZoneExtInv rt H LkPersistMap.empty ext` (completing `[P0-6]` WP #1!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlChk2 leaked arch imports: {arch.toList}"

public section

@[expose] def lkLevelCheckWithVisLeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, vis, l, lpsP, ()) m Q _ =>
    rt ≠ 0#64 ∧ vis ≠ 0#64 ∧
    ∃ (H : LkHeapMap) (uE : LkLevel) (lps : List LkName) (ext : AllocMap)
      (visE visCap visLen visTombs : BitVec 64)
      (visEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC : Nat) (F : Mem 64 → Prop),
      LkHeapMpzBoundLe H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      LiveLevelIn H l uE ∧ LiveLpsIn H lpsP lps ∧
      LkLevelNatsBound uE ∧ (∀ nm ∈ lps, LkNameNatsBound nm) ∧
      LkExtFramed ext (lkHmapHdrMem vis visE visCap visLen visTombs ⋆
        lkSlot24BufFoot visE visCap visEs visAC ⋆ F) ∧
      visTombs = 0#64 ∧
      (visE = 0#64 ↔ visCap = 0#64) ∧
      (visE = 0#64 → visLen = 0#64) ∧
      (visE ≠ 0#64 → ext visE = some visAC ∧
        visEs.length = visCap.toNat ∧ visCap.toNat ≤ 0x08000000 ∧
        visLen.toNat ≤ visCap.toNat ∧ lkHmapCountUsed visEs ≤ visLen.toNat ∧
        visCap.toNat * 24 ≤ visAC ∧ visAC ≤ 2 ^ 64 ∧
        (∀ e ∈ visEs, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
        ∀ e ∈ visEs, e.2.2 = 1#64 → LkVisLvlSem H lps e.1 e.2.1) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       lkHmapHdrMem vis visE visCap visLen visTombs ⋆
       lkSlot24BufFoot visE visCap visEs visAC ⋆ F) m ∧
      ∀ (undef : BitVec 64) (ext' : AllocMap)
        (visE' visCap' visLen' visTombs' : BitVec 64)
        (visEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC' : Nat) (m' : Mem 64),
        (visE' = 0#64 → ext' = (if visE = 0#64 then ext else AllocMap.erase ext visE)) →
        (visE' ≠ 0#64 → visCap' ≠ 0#64 ∧ ext' visE' = some visAC' ∧
          AllocMap.erase ext' visE' = (if visE = 0#64 then ext else AllocMap.erase ext visE) ∧
          visEs'.length = visCap'.toNat ∧ visCap'.toNat ≤ 0x08000000 ∧
          visCap'.toNat * 24 ≤ visAC' ∧ visAC' ≤ 2 ^ 64) →
        (undef = 0#64 → LkLevelParamsIn lps uE) →
        (undef ≠ 0#64 → undef = 2#64 ∨ undef = 4#64 ∨ undef = 6#64 ∨
          isTaggedScalar undef = true ∨
          (LkLiveObjAt H undef ∧ ∃ nm, LiveNameIn H undef nm ∧ LkNameNatsBound nm)) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆
         lkHmapHdrMem vis visE' visCap' visLen' visTombs' ⋆
         lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ F) m' →
        Q (undef, ()) m'

/-- Inclusive-MPZ specification of `lk_level_check_structural(rt, pool, l, lparams)`. -/
@[expose] def lkLevelCheckStructuralLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, l, lpsP, ()) m Q _ =>
    rt ≠ 0#64 ∧
    ∃ (H : LkHeapMap) (uE : LkLevel) (lps : List LkName) (ext : AllocMap) (F : Mem 64 → Prop),
      LkHeapMpzBoundLe H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      LiveLevelIn H l uE ∧ LiveLpsIn H lpsP lps ∧
      LkLevelNatsBound uE ∧ (∀ nm ∈ lps, LkNameNatsBound nm) ∧
      LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (undef : BitVec 64) (m' : Mem 64),
        (undef = 0#64 → LkLevelParamsIn lps uE) →
        (undef ≠ 0#64 → undef = 2#64 ∨ undef = 4#64 ∨ undef = 6#64 ∨
          isTaggedScalar undef = true ∨
          (LkLiveObjAt H undef ∧ ∃ nm, LiveNameIn H undef nm ∧ LkNameNatsBound nm)) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
        Q (undef, ()) m'

/-- Compiled FrameCalc WP for `lk_level_check_structural.body` (`Env/Environment.lean:998`,
`[P0-6]` WP #1) over ANY live level DAG and `LkTwoZoneExtInv rt H LkPersistMap.empty ext`! -/
theorem lk_level_check_structural_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γ.Has "lk_hmap_init" lkHmapInitSpec)
    (hDestroy : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hWithVis : Γ.Has "lk_level_check_with_vis" lkLevelCheckWithVisLeSpec) :
    ∀ xs m Q X, lkLevelCheckStructuralLeSpec xs m Q X →
      Func.wp Γ lk_level_check_structural.body xs m Q X := by
  dsimp [lk_level_check_structural]
  rintro ⟨rt, pool, l, lpsP, ⟨⟩⟩ m Q X
    ⟨hrt0, H, uE, lps, ext, F, hmpz, hcs, huE, hlps, huNb, hlpsNb, hExtFr, hm, hQ⟩
  unfold Func.wp lk_level_check_structural_body
  by_cases hl1 : l = 1#64
  · subst hl1
    have hu0 : uE = .zero := by
      cases uE with
      | zero => rfl
      | succ _ | param _ | mvar _ =>
        rcases huE with ⟨_, hc, _⟩; exact absurd hc.2.1 (by decide)
      | max _ _ | imax _ _ =>
        rcases huE with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
    subst hu0
    have hret0 := hQ 0#64 m (fun _ => trivial) (fun h => absurd rfl h) hm
    clear hQ; sym => fsteps
  · have ⟨hl0, hlns⟩ : l ≠ 0#64 ∧ isTaggedScalar l = false := by
      cases uE with
      | zero => exact absurd huE hl1
      | succ _ | param _ | mvar _ => rcases huE with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
      | max _ _ | imax _ _ => rcases huE with ⟨_, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
    have hand0 := (isTaggedScalar_false_iff_and1_eq l).mp hlns
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_malloc_buf hm fun mraw m1 hres => ?_
      rcases hres with ⟨rfl, hm1⟩ |
        ⟨mCap, hmraw0, _, hm32, _, _, _, hmFit, hmExtNone, _, hm1⟩
      · have hret2 := hQ 2#64 m1 (fun h => by cases h) (fun _ => Or.inl rfl) hm1
        clear hQ; sym => fsteps
      · have hm32' : 32 ≤ mCap := by simpa using hm32
        have hsp : (region mraw 32 ⋆ region (mraw + 32#64) (mCap - 32) ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆ F)) m1 := by
          have h1 := sep_mono (P' := region mraw 32 ⋆ region (mraw + 32#64) (mCap - 32))
            (fun _ hr => by
              rw [← region_merge_eq (a := mraw) (n1 := 32) (n2 := mCap - 32) (n := mCap)
                (by omega) (by omega)] at hr; exact hr)
            (by fperm hm1 : (region mraw mCap ⋆
              (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆ F)) m1)
          fperm h1
        obtain ⟨mArr, mRest, hu1, hd1, hmReg, hmRest⟩ := sep_iff.mp (by fperm hsp :
          (region mraw 32 ⋆ (region (mraw + 32#64) (mCap - 32) ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆ F))) m1)
        obtain ⟨vs, hvLen, hmArr⟩ := region_to_array64 4 (by omega) hmReg
        rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> try (simp at hvLen)
        have hmVis : (lkHmapHdrMem mraw v0 v1 v2 v3 ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
             region (mraw + 32#64) (mCap - 32) ⋆ F)) m1 := by
          have h0 : (lkHmapHdrMem mraw v0 v1 v2 v3) mArr := by
            unfold lkHmapHdrMem
            simp only [array64, sep_emp, BitVec.add_assoc] at hmArr
            fperm hmArr
          have h1 := sep_iff.mpr ⟨mArr, mRest, hu1, hd1, h0, hmRest⟩; fperm h1
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, lkHmapInitSpec]
          refine ⟨v0, v1, v2, v3, _, hmVis, fun m2 hm2 => ?_⟩
          apply wp_call_of_spec; apply hWithVis
          dsimp only [vals, Arg.val, lkLevelCheckWithVisLeSpec]
          have hExtFr1 : LkExtFramed (AllocMap.insert ext mraw mCap)
              (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
               lkSlot24BufFoot 0#64 0#64 [] 0 ⋆ (region (mraw + 32#64) (mCap - 32) ⋆ F)) := by
            refine lkExtFramed_insert (P := lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                lkSlot24BufFoot 0#64 0#64 [] 0)
              (fun _ hx => sep_mem_of_left hx (fun _ hy => by
                unfold lkHmapHdrMem at hy
                exact sep_mem_of_left hy (fun _ hz => sep_mem_of_left hz
                  (fun _ hw => sep_mem_of_left hw (fun _ => cell64_mem_base)))))
              (lkExtFramed_sep_right hExtFr)
          refine ⟨hrt0, hmraw0, H, uE, lps, AllocMap.insert ext mraw mCap,
            0#64, 0#64, 0#64, 0#64, [], 0,
            region (mraw + 32#64) (mCap - 32) ⋆ F, hmpz, hcs, huE, hlps, huNb, hlpsNb, hExtFr1,
            rfl, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun h => absurd rfl h,
            by unfold lkSlot24BufFoot; simp only [↓reduceIte, sep_emp]; fperm hm2,
            fun res ext' visE' visCap' visLen' visTombs' visEs' visAC' m3
              hE0 hEne hRes0 hResNe hm3 => ?_⟩
          have hFinish : ∀ (m4 : Mem 64),
              (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
               lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
               region (mraw + 32#64) (mCap - 32) ⋆ F) m4 →
              wp Γ Q X (Expr.call "c0_mheap_free" (as := [i64, i64]) (bs := [])
                (Arg.var rt, Arg.var mraw, PUnit.unit) fun _ =>
                Expr.ret (rs := [i64]) (Arg.var res, PUnit.unit)) m4 := by
            intro m4 hm4
            have hreg4 : (region mraw mCap ⋆
                (LkTwoZoneExtInv rt H LkPersistMap.empty
                  (AllocMap.insert ext mraw mCap) ⋆ F)) m4 := by
              have hA : (array64 mraw [0#64, 0#64, 0#64, 0#64] ⋆
                  (region (mraw + 32#64) (mCap - 32) ⋆
                   LkTwoZoneExtInv rt H LkPersistMap.empty
                     (AllocMap.insert ext mraw mCap) ⋆ F)) m4 := by
                unfold lkHmapHdrMem at hm4
                simp only [array64, sep_emp, BitVec.add_assoc]
                fperm hm4
              have hR32 := sep_mono (P' := region mraw 32)
                (fun _ ha => array64_to_region (by decide) ha) hA
              have hMrg : ((region mraw 32 ⋆ region (mraw + 32#64) (mCap - 32)) ⋆
                  (LkTwoZoneExtInv rt H LkPersistMap.empty
                    (AllocMap.insert ext mraw mCap) ⋆ F)) m4 := by
                fperm hR32
              rw [region_merge_eq (a := mraw) (n1 := 32) (n2 := mCap - 32) (n := mCap)
                (by omega) (by omega)] at hMrg; exact hMrg
            have hEraseEq : AllocMap.erase (AllocMap.insert ext mraw mCap) mraw = ext := by
              funext q; by_cases hq : q = mraw
              · subst hq; simp [AllocMap.erase, hmExtNone]
              · simp [AllocMap.erase, AllocMap.insert, hq]
            apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
            refine lkTwoZoneExt_free_buf hmraw0 (by omega) (AllocMap.insert_self ext mraw mCap)
              (by rw [hEraseEq]; exact hExtFr) (by fperm hreg4) fun m5 hm5 => ?_
            rw [hEraseEq] at hm5
            have hret := hQ res m5 hRes0 hResNe hm5; clear hQ; sym => fsteps
          apply wp_call_of_spec; apply hDestroy; dsimp only [vals, Arg.val, lkHmapDestroySpec]
          by_cases hvE0 : visE' = 0#64
          · subst hvE0
            have hext'Eq : ext' = AllocMap.insert ext mraw mCap := by
              have h := hE0 rfl; simp only [↓reduceIte] at h; exact h
            subst hext'Eq
            have hm3a : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
                (lkHmapHdrMem mraw 0#64 visCap' visLen' visTombs' ⋆
                 region (mraw + 32#64) (mCap - 32) ⋆ F)) m3 := by
              unfold lkSlot24BufFoot at hm3; simp only [↓reduceIte, sep_emp] at hm3; fperm hm3
            obtain ⟨regs3, live3, rm3, R3, hmMH3, _, hRep3, _⟩ := lkTwoZoneExt_unpack_mh hm3a
            rcases sep_pure_l.mp hm3a with ⟨_, hm3b⟩
            obtain ⟨w3, hmW3⟩ := lkZoneCore_unpack (by fperm hm3b :
              (LkZoneCoreInv rt H [] LkHeapMap.empty 0 (AllocMap.insert ext mraw mCap) 0 ⋆
                (LkPersistMem LkPersistMap.empty ⋆
                 lkHmapHdrMem mraw 0#64 visCap' visLen' visTombs' ⋆
                 region (mraw + 32#64) (mCap - 32) ⋆ F)) m3)
            refine ⟨w3.regs, w3.live, 0#64, visCap', visLen', visTombs',
              lkRtMetaMem rt w3.rm ⋆ lkDelStackMem w3.rm [] w3.dsRest w3.dsCapBytes ⋆
              lkHeapObjsMem H w3.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
              LkPersistMem LkPersistMap.empty ⋆ region (mraw + 32#64) (mCap - 32) ⋆ F, ?_⟩
            rw [ite_eq_left rfl]
            refine ⟨by dsimp only [LkZoneCoreData.mem] at hmW3; fperm hmW3, fun m4 hm4 => ?_⟩
            have hcore4 := lkZoneCore_pack (m := m4) w3
              (F := LkPersistMem LkPersistMap.empty ⋆
                lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                region (mraw + 32#64) (mCap - 32) ⋆ F)
              (by dsimp only [LkZoneCoreData.mem]; fperm hm4)
            have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
                lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                region (mraw + 32#64) (mCap - 32) ⋆ F) m4 := by
              have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0
                  (AllocMap.insert ext mraw mCap) 0 ⋆
                  LkPersistMem LkPersistMap.empty) ⋆
                  (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                   region (mraw + 32#64) (mCap - 32) ⋆ F)) m4 := by fperm hcore4
              have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
                  (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                   region (mraw + 32#64) (mCap - 32) ⋆ F)) m4 :=
                sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
              fperm h1
            exact hFinish m4 hm4'
          · obtain ⟨hcNe, hExtVis, hExtErase, hEsLen', hCapLe', hACLe', hACFit'⟩ := hEne hvE0
            simp only [↓reduceIte] at hExtErase
            have hBufReg : ∀ mb, lkSlot24BufFoot visE' visCap' visEs' visAC' mb →
                region visE' visAC' mb := fun mb hmb => by
              unfold lkSlot24BufFoot at hmb; rw [ite_eq_right hvE0] at hmb
              have hA : ∀ (base : BitVec 64) (xs : List (BitVec 64 × BitVec 64 × BitVec 64))
                  (mx : Mem 64), xs.length * 24 ≤ 2 ^ 64 →
                  lkSlot24Array base xs mx → region base (xs.length * 24) mx := by
                intro base xs; induction xs generalizing base with
                | nil => intro mx _ hmx; simpa [lkSlot24Array, region_zero] using hmx
                | cons a tl ih =>
                  intro mx hlt hmx; unfold lkSlot24Array lkSlot24Cell at hmx
                  have h3 : (array64 base [a.1, a.2.1, a.2.2] ⋆
                      lkSlot24Array (base + 24#64) tl) mx := by
                    simp only [array64, sep_emp, BitVec.add_assoc]
                    fperm hmx
                  have hR24 := sep_mono (P' := region base 24)
                    (fun _ ha => array64_to_region (by simp) ha) h3
                  have hRtl := sep_mono_r (Q' := region (base + 24#64) (tl.length * 24))
                    (fun _ ht => ih (base + 24#64) _ (by simp at hlt; omega) ht) hR24
                  rw [region_merge_eq (a := base) (n1 := 24) (n2 := tl.length * 24)
                    (n := (a :: tl).length * 24) (by simp; omega) (by omega)] at hRtl
                  exact hRtl
              have h1 := sep_mono (P' := region visE' (visCap'.toNat * 24))
                (fun _ ha => hEsLen' ▸ hA visE' visEs' _ (by omega) ha) hmb
              rw [region_merge_eq (a := visE') (n1 := visCap'.toNat * 24)
                (n2 := visAC' - visCap'.toNat * 24) (n := visAC') (by omega) hACFit'] at h1
              exact h1
            have hm3Reg : (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆
                (region visE' visAC' ⋆ lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                 region (mraw + 32#64) (mCap - 32) ⋆ F)) m3 := by
              have h0 := sep_mono (P' := region visE' visAC') hBufReg
                (by fperm hm3 : (lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆
                  (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆
                   lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                   region (mraw + 32#64) (mCap - 32) ⋆ F)) m3)
              fperm h0
            have hextEq : ext' = AllocMap.insert (AllocMap.insert ext mraw mCap) visE' visAC' := by
              funext q; by_cases hqv : q = visE'
              · subst hqv; simp [AllocMap.insert, hExtVis]
              · have h := congrFun hExtErase q; simp [AllocMap.erase, hqv] at h
                simp [AllocMap.insert, hqv, h]
            rw [hextEq] at hm3Reg
            rcases sep_pure_l.mp hm3Reg with ⟨_, hm3b⟩
            obtain ⟨w3, hmW3⟩ := lkZoneCore_unpack (by fperm hm3b :
              (LkZoneCoreInv rt H [] LkHeapMap.empty 0
                (AllocMap.insert (AllocMap.insert ext mraw mCap) visE' visAC') 0 ⋆
                (LkPersistMem LkPersistMap.empty ⋆ region visE' visAC' ⋆
                 lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                 region (mraw + 32#64) (mCap - 32) ⋆ F)) m3)
            have hACPos : 0 < visAC' := by
              have : 0 < visCap'.toNat :=
                Nat.pos_of_ne_zero fun h0 => hcNe (BitVec.eq_of_toNat_eq h0)
              omega
            have hdisjVis := lkZoneCore_disjoint_of_region (p := visE') (cap := visAC')
              (F := LkPersistMem LkPersistMap.empty ⋆
                lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                region (mraw + 32#64) (mCap - 32) ⋆ F) w3 hACPos (by fperm hmW3)
            have hliveVis : w3.live visE' = some visAC' :=
              w3.extra visE' visAC' (AllocMap.insert_self _ _ _)
            refine ⟨w3.regs, w3.live, visE', visCap', visLen', visTombs',
              lkRtMetaMem rt w3.rm ⋆ lkDelStackMem w3.rm [] w3.dsRest w3.dsCapBytes ⋆
              lkHeapObjsMem H w3.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
              LkPersistMem LkPersistMap.empty ⋆ region (mraw + 32#64) (mCap - 32) ⋆ F, ?_⟩
            rw [ite_eq_right hvE0]
            refine ⟨visAC', hliveVis, by dsimp only [LkZoneCoreData.mem] at hmW3; fperm hmW3,
              fun regs4 m4 _ hm4 => ?_⟩
            have hExtVisNone : (AllocMap.insert ext mraw mCap) visE' = none := by
              have hfr : LkExtFramed (AllocMap.insert ext mraw mCap)
                  ((lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                    region (mraw + 32#64) (mCap - 32)) ⋆ F) :=
                lkExtFramed_insert (P := lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                    region (mraw + 32#64) (mCap - 32))
                  (fun _ hx => sep_mem_of_left hx (fun _ hy => by
                    unfold lkHmapHdrMem at hy
                    exact sep_mem_of_left hy (fun _ hz => sep_mem_of_left hz
                      (fun _ hw => sep_mem_of_left hw (fun _ => cell64_mem_base)))))
                  hExtFr
              exact lkExtFramed_disj_region hACPos hfr (by fperm hmW3 :
                (region visE' visAC' ⋆ (w3.mem ⋆ LkPersistMem LkPersistMap.empty) ⋆
                  ((lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                    region (mraw + 32#64) (mCap - 32)) ⋆ F)) m3)
            have hcore4 := lkZoneCore_erase_extra (rm' := w3.rm)
              (extraLive' := AllocMap.insert ext mraw mCap)
              w3 w3.delLen w3.delLe w3.hMinCap w3.liveObjs ⟨rfl, rfl⟩
              (fun q c hqc => by
                have hne : q ≠ visE' := fun h => by subst h; rw [hExtVisNone] at hqc; cases hqc
                exact ⟨hne, w3.extra q c (by rw [AllocMap.insert_ne _ hne]; exact hqc)⟩)
              hdisjVis (by fperm hm4)
            have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
                lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                region (mraw + 32#64) (mCap - 32) ⋆ F) m4 := by
              have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0
                  (AllocMap.insert ext mraw mCap) 0 ⋆
                  LkPersistMem LkPersistMap.empty) ⋆
                  (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                   region (mraw + 32#64) (mCap - 32) ⋆ F)) m4 := by fperm hcore4
              have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
                  (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                   region (mraw + 32#64) (mCap - 32) ⋆ F)) m4 :=
                sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
              fperm h1
            exact hFinish m4 hm4'



end

private theorem lk_lvl_chk_tag123_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt pool vis l lpsP cap stk top cur : BitVec 64} {H : LkHeapMap} {uE u : LkLevel}
    {lps : List LkName} {extBase : AllocMap} {F : Mem 64 → Prop} {fs' : List LkStkFrame}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr} {mL : Mem 64}
    {Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hstk0 : stk ≠ 0#64) (hcapPos : 16 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (hwsLen : ws.length = 2 * cap.toNat) (hsCapLe : 16 * cap.toNat ≤ sCap) (hsCapFit : sCap ≤ 2 ^
      64)
    (hfsLe : (fs' ++ [(cur, u, false)]).length ≤ cap.toNat)
    (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length) (hwsOk' : lkStkWordsOk fs' ws)
    (hcurLive : LiveLevelIn H cur u) (hcurNb : LkLevelNatsBound u) (hcur1 : cur ≠ 1#64)
    (hfs'Live : ∀ fr ∈ fs', LiveLevelIn H fr.1 fr.2.1 ∧ LkLevelNatsBound fr.2.1 ∧
      (fr.2.2 = true → fr.1 ≠ 1#64 ∧
        ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨ (∃ a b, fr.2.1 = .imax a b))))
    (hDoneR : LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs' ++ [(cur, u, false)], fr.1 = l)
    (hstkExtN : lkHmapExt visE visAC extBase stk = none)
    (hVOk : LkVisOk H lps extBase visE visCap visLen visEs visAC)
    (ht123 : hdr.tag = 1#8 ∨ hdr.tag = 2#8 ∨ hdr.tag = 3#8)
    (hT1 : hdr.tag = 1#8 → hdr.other = 1#8 ∧ 24 ≤ hdr.csSz.toNat ∧ ∃ a, u = .succ a)
    (hT2 : hdr.tag = 2#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat ∧ ∃ a b, u = .max a b)
    (hT3 : hdr.tag = 3#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat ∧ ∃ a b, u = .imax a b)
    (hmL : (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆ F) mL)
    (hFail : ∀ (errR vE vC vL : BitVec 64) vEs vAC mE, errR ≠ 0#64 →
      (errR = 2#64 ∨ errR = 4#64 ∨ errR = 6#64 ∨ isTaggedScalar errR = true ∨
        (LkLiveObjAt H errR ∧ ∃ nm, LiveNameIn H errR nm ∧ LkNameNatsBound nm)) →
      lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mE →
      Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mE)
    (hJtag : ∀ xs m', wp Γ Q X (Expr.jump Jcont (Arg.var xs.1, Arg.var xs.2.1, Arg.var xs.2.2.1,
      Arg.var xs.2.2.2.1, ())) m' → Jtag xs m')
    (hJcont : ∀ xs m', wp Γ Q X (Expr.jump L (Arg.var xs.1, Arg.var xs.2.1, Arg.var xs.2.2.1,
      Arg.var xs.2.2.2.1, ())) m' → Jcont xs m')
    (ih : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List LkStkFrame) (ml' : Mem 64),
      ((if st'.2.2.2.1 ≠ 0#64 then 0 else 1 + lkStkMeasure st'.2.2.2.2) <
        1 + lkStkMeasure (fs' ++ [(cur, u, false)])) →
      LkLvlChkInv rt vis l H uE lps extBase F st' ml' →
      L (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.1, ()) ml') :
    wp Γ Q X (lvlChkTag123Expr rt pool vis l lpsP Jbrk L Jcont Jtag cap stk top cur hdr.toWord) mL
      := by
  dsimp only [lvlChkTag123Expr, lvlChkTagSplitExpr, lvlChkIterExpr, kTL, kFL, kL0L,
    kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL, kSkipStoreL, kSkipLoadL,
    lk_level_check_with_vis_body, Blocks.get]
  obtain ⟨hTag32, _, _, _, hWantOth, hCsOk⟩ :=
    lkLvlChk_tag123_arith ht123
      ⟨fun h => let ⟨a, b, _⟩ := hT1 h; ⟨a, b⟩,
       fun h => let ⟨a, b, _⟩ := hT2 h; ⟨a, b⟩,
       fun h => let ⟨a, b, _⟩ := hT3 h; ⟨a, b⟩⟩
  rintro ⟨_J123, ⟨⟩⟩ ⟨hJ123, _⟩
  have hDo123 : _J123 () mL := by
    refine hJ123 () mL ?_; clear hJ123; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jwant, ⟨⟩⟩ ⟨hJwant, _⟩
      have hAfterWant : ∀ (wO : BitVec 32),
          wO = (if hdr.tag.setWidth 32 == 1#32 then 1#32 else 2#32) →
          _Jwant (wO, ()) mL := by
        intro wO hwO; refine hJwant (wO, ()) mL ?_; clear hJwant; sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jmin, ⟨⟩⟩ ⟨hJmin, _⟩
          have hAfterMin : ∀ (mSz : BitVec 64),
              mSz = (if hdr.tag.setWidth 32 == 1#32 then 24#64 else 32#64) →
              _Jmin (mSz, ()) mL := by
            intro mSz hmSz; refine hJmin (mSz, ()) mL ?_; clear hJmin
            rw [← hwO] at hWantOth; rw [← hmSz] at hCsOk
            sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                refine lkVis_insert_step hVOk hstkExtN (fun h => by cases h)
                  (by fperm hmL) fun ok1 vE1 vC1 vL1 vEs1 vAC1 m1 hV1 hSE1 hm1 => ?_
                by_cases hok1 : ok1 = 0#64
                · subst hok1
                  have hJ :=
                    hFail 2#64 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide) (Or.inl rfl) hSE1 hV1
                      (by fperm hm1)
                  clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
                · sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_Jgrow, ⟨⟩⟩ ⟨hJgrow, _⟩
                    have hPush : ∀ (capG stkG : BitVec 64) (sCapG : Nat) (wsG : List (BitVec 64))
                      (mG : Mem 64),
                        stkG ≠ 0#64 → 16 ≤ capG.toNat → capG.toNat ≤ 0x01000000 →
                        fs'.length + 3 ≤ capG.toNat → wsG.length = 2 * capG.toNat →
                        16 * capG.toNat ≤ sCapG → sCapG ≤ 2 ^ 64 →
                        lkStkWordsOk fs' wsG → lkHmapExt vE1 vAC1 extBase stkG = none →
                        (LkTwoZoneExtInv rt H LkPersistMap.empty
                           (AllocMap.insert (lkHmapExt vE1 vAC1 extBase) stkG sCapG) ⋆
                             array64 stkG wsG ⋆
                         region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat)
                           ⋆
                         lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
                           F) mG →
                        _Jgrow (capG, stkG, 0#64, ()) mG := by
                      intro capG stkG sCapG wsG mG hskG hcPosG hcLeG hfitG hwlG hsLeG hsFitG hwsOkG
                        hseG hmG
                      refine hJgrow (capG, stkG, 0#64, ()) mG ?_; clear hJgrow
                      have ht1n : ((top - (1 : BitVec 64)) + (1 : BitVec 64)).toNat = fs'.length + 1
                        := by
                        rw [bv64_add_toNat (by rw [htopSub,
                          show ((1 : BitVec 64)).toNat = 1 from rfl]; omega),
                          htopSub]; rfl
                      rcases ht123 with ht1 | ht23
                      · obtain ⟨_, _, a, rfl⟩ := hT1 ht1
                        have hw1 : wO = 1#32 := by rw [hwO, ht1]; rfl
                        subst hw1
                        have hmF1 := array64_focus_pair_bv (t := top - (1 : BitVec 64)) (idx :=
                          fs'.length)
                          htopSub (by omega) (by omega) (by omega) (by fperm hmG : (array64 stkG wsG
                            ⋆ _) mG)
                        clear hmG; sym => fsteps_nogrp; ftactic =>
                          rename_i mG1 hmG1
                          let wsG1 := (wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64
                          have hwl1 : wsG1.length = 2 * capG.toNat := by simp only [wsG1,
                            List.length_set, hwlG]
                          have hws1 := array64_unfocus_pair_bv (ws := wsG) (by fperm hmG1 :
                            (cell64 (stkG + ((top - (1 : BitVec 64)) <<< (1 : Nat)) * (8 : BitVec
                              64)) cur ⋆
                             cell64 (stkG + (((top - (1 : BitVec 64)) <<< (1 : Nat)) + (1 : BitVec
                               64)) * (8 : BitVec 64)) 1#64 ⋆
                             LkStkPairRest stkG wsG fs'.length _) mG1) htopSub (by omega) (by omega)
                               (by omega)
                          clear hmG1
                          have hinvG1 := lkTwoZoneExt_to_liveHeapInv (by fperm hws1 :
                            (LkTwoZoneExtInv rt H LkPersistMap.empty _ ⋆ _) mG1) hcs
                          obtain ⟨ap', Ra1, ha', hRa1⟩ :=
                            (liveLevel_comp_chs hinvG1 hcurLive).1 a rfl
                          rintro ⟨_Jwant2, ⟨⟩⟩ ⟨hJwant2, _⟩
                          have hJ2 : _Jwant2 ((top - (1 : BitVec 64)) + (1 : BitVec 64), ()) mG1 :=
                            by
                            refine hJwant2 _ mG1 ?_; clear hJwant2; sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                              refine ⟨ap', Ra1, by simpa using hRa1, ?_⟩
                              have hmF2 := array64_focus_pair_bv (ws := wsG1)
                                (t := (top - (1 : BitVec 64)) + (1 : BitVec 64)) (idx :=
                                  fs'.length + 1)
                                ht1n (by omega) (by omega) (by omega) (by fperm hws1 : (array64 stkG
                                  wsG1 ⋆ _) mG1)
                              clear hws1 hRa1; sym => fsteps_nogrp; ftactic =>
                                rename_i mG2 hmG2
                                have hws2 := array64_unfocus_pair_bv (ws := wsG1) (by fperm hmG2 :
                                  (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<<
                                    (1 : Nat)) * (8 : BitVec 64)) ap' ⋆
                                   cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<<
                                     (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                                   LkStkPairRest stkG wsG1 (fs'.length + 1) _) mG2) ht1n (by omega)
                                     (by omega) (by omega)
                                obtain ⟨hLt, hInv⟩ :=
                                  lkLvlChk_push1_inv hskG hcPosG hcLeG hfitG hwlG hsLeG
                                  hsFitG htopSub hwsOkG hfs'Live hcurLive hcurNb hcur1 ha' hDoneR
                                    hseG hV1 (by fperm hws2)
                                have hJ := ih _ mG2 (by
                                  dsimp only
                                  rw [ite_eq_right (by intro h; exact h rfl)]
                                  exact hLt) hInv
                                clear hmG2 hws2 hJtag hJcont
                                sym => fsteps_nogrp; ftactic => exact hJ
                          clear hws1 hinvG1 hRa1 hJwant2 hJtag hJcont; sym => fsteps_nogrp
                      · have hw2 : wO = 2#32 := by
                          rw [hwO]; rcases ht23 with h | h <;> (rw [h]; rfl)
                        subst hw2
                        have ⟨a, b, huBin⟩ : ∃ a b, u = .max a b ∨ u = .imax a b := by
                          rcases ht23 with ht2 | ht3
                          · obtain ⟨_, _, a, b, rfl⟩ := hT2 ht2; exact ⟨a, b, Or.inl rfl⟩
                          · obtain ⟨_, _, a, b, rfl⟩ := hT3 ht3; exact ⟨a, b, Or.inr rfl⟩
                        have hmF1 := array64_focus_pair_bv (t := top - (1 : BitVec 64)) (idx :=
                          fs'.length)
                          htopSub (by omega) (by omega) (by omega) (by fperm hmG : (array64 stkG wsG
                            ⋆ _) mG)
                        clear hmG; sym => fsteps_nogrp; ftactic =>
                          rename_i mG1 hmG1
                          let wsG1 := (wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64
                          have hwl1 : wsG1.length = 2 * capG.toNat := by simp only [wsG1,
                            List.length_set, hwlG]
                          have hws1 := array64_unfocus_pair_bv (ws := wsG) (by fperm hmG1 :
                            (cell64 (stkG + ((top - (1 : BitVec 64)) <<< (1 : Nat)) * (8 : BitVec
                              64)) cur ⋆
                             cell64 (stkG + (((top - (1 : BitVec 64)) <<< (1 : Nat)) + (1 : BitVec
                               64)) * (8 : BitVec 64)) 1#64 ⋆
                             LkStkPairRest stkG wsG fs'.length _) mG1) htopSub (by omega) (by omega)
                               (by omega)
                          clear hmG1
                          have hinvG1 := lkTwoZoneExt_to_liveHeapInv (by fperm hws1 :
                            (LkTwoZoneExtInv rt H LkPersistMap.empty _ ⋆ _) mG1) hcs
                          obtain ⟨ap', bp', Ra1, Rb1, ha', hb', hRa1, hRb1⟩ :=
                            (liveLevel_comp_chs hinvG1 hcurLive).2 a b huBin
                          rintro ⟨_Jwant2, ⟨⟩⟩ ⟨hJwant2, _⟩
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                            refine ⟨bp', Rb1, by
                              rw [show cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = cur +
                                16#64
                                by rw [BitVec.add_assoc]; rfl]; exact hRb1, ?_⟩
                            have hmF2 := array64_focus_pair_bv (ws := wsG1)
                              (t := (top - (1 : BitVec 64)) + (1 : BitVec 64)) (idx :=
                                fs'.length + 1)
                              ht1n (by omega) (by omega) (by omega) (by fperm hws1 : (array64 stkG
                                wsG1 ⋆ _) mG1)
                            clear hws1 hRa1 hRb1; sym => fsteps_nogrp; ftactic =>
                              rename_i mG2 hmG2
                              let wsG2 :=
                                (wsG1.set (2 * (fs'.length + 1)) bp').set (2 * (fs'.length + 1) + 1)
                                  0#64
                              have hwl2 : wsG2.length = 2 * capG.toNat := by simp only [wsG2,
                                List.length_set, hwl1]
                              have hws2 := array64_unfocus_pair_bv (ws := wsG1) (by fperm hmG2 :
                                (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1
                                  : Nat)) * (8 : BitVec 64)) bp' ⋆
                                 cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1
                                   : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                                 LkStkPairRest stkG wsG1 (fs'.length + 1) _) mG2) ht1n (by omega)
                                   (by omega) (by omega)
                              clear hmG2
                              have hinvG2 := lkTwoZoneExt_to_liveHeapInv (by fperm hws2 :
                                (LkTwoZoneExtInv rt H LkPersistMap.empty _ ⋆ _) mG2) hcs
                              obtain ⟨ap'', _, Ra2, _, ha'', _, hRa2, _⟩ :=
                                (liveLevel_comp_chs hinvG2 hcurLive).2 a b huBin
                              have hJ2 : _Jwant2 (((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 :
                                BitVec 64), ()) mG2 := by
                                refine hJwant2 _ mG2 ?_; clear hJwant2
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                  refine ⟨ap'', Ra2, by simpa using hRa2, ?_⟩
                                  have ht2n : (((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 :
                                    BitVec 64)).toNat = fs'.length + 2 := by
                                    rw [bv64_add_toNat (by rw [ht1n,
                                      show ((1 : BitVec 64)).toNat = 1 from rfl]; omega), ht1n]; rfl
                                  have hmF3 := array64_focus_pair_bv (ws := wsG2)
                                    (t :=
                                      ((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
                                    (idx := fs'.length + 2) ht2n (by omega) (by omega) (by omega)
                                    (by fperm hws2 : (array64 stkG wsG2 ⋆ _) mG2)
                                  clear hws2 hRa2; sym => fsteps_nogrp; ftactic =>
                                    rename_i mG3 hmG3
                                    have hws3 := array64_unfocus_pair_bv (ws :=
                                      wsG2) (by fperm hmG3 :
                                      (cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64))
                                        + (1 : BitVec 64)) <<< (1 : Nat)) * (8 : BitVec 64)) ap'' ⋆
                                       cell64 (stkG + (((((top - (1 : BitVec 64)) + (1 : BitVec 64))
                                         + (1 : BitVec 64)) <<< (1 : Nat)) + (1 : BitVec 64)) * (8 :
                                           BitVec 64)) 0#64 ⋆
                                       LkStkPairRest stkG wsG2 (fs'.length + 2) _) mG3) ht2n (by
                                         omega) (by omega) (by omega)
                                    obtain ⟨hLt, hInv⟩ :=
                                      lkLvlChk_push2_inv hskG hcPosG hcLeG hfitG hwlG hsLeG
                                      hsFitG htopSub hwsOkG hfs'Live huBin hcurLive hcurNb hcur1
                                        hb' ha'' hDoneR hseG hV1 (by fperm hws3)
                                    have hJ := ih _ mG3 (by
                                      dsimp only
                                      rw [ite_eq_right (by intro h; exact h rfl)]
                                      exact hLt) hInv
                                    clear hmG3 hws3 hJtag hJcont
                                    sym => fsteps_nogrp; ftactic => exact hJ
                              clear hws2 hinvG2 hRa2 hJwant2 hJtag hJcont; sym => fsteps_nogrp
                    clear hJgrow
                    have hfs'Le : fs'.length ≤ cap.toNat := by
                      rw [List.length_append] at hfsLe; change fs'.length + 1 ≤ cap.toNat at hfsLe
                      omega
                    obtain ⟨hGA0, hGA1, hncapNat, hN1, hN2F, hN2T⟩ :=
                      lkLvlChk_grow_arith (by omega) hcapLe htopSub hfs'Le
                    by_cases hGrow : fs'.length + 3 ≤ cap.toNat
                    · have hNoGrow := hGA0 hGrow
                      have hJ := hPush cap stk sCap ws m1 hstk0 hcapPos hcapLe hGrow
                        hwsLen hsCapLe hsCapFit hwsOk' hSE1 (by fperm hm1)
                      clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
                    · have hDoGrow := hGA1 hGrow
                      by_cases hNcapOk : 2 * cap.toNat ≤ 0x01000000
                      · have hN2 := hN2F hNcapOk; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                          refine array64_realloc_step hstk0 (by omega) (by rw [hncapNat]; omega) (by
                            rw [hncapNat]; omega)
                            hwsLen hsCapLe hsCapFit hSE1 (by fperm hm1) fun np mR hresR => ?_
                          rcases hresR with ⟨rfl, hmR⟩ | ⟨newCap, ws', hnp0, hncLe, hncFit, hnpSE,
                            hws'Len, htake, hmR⟩
                          · have hJ :=
                            hFail 2#64 vE1 vC1 vL1 vEs1 vAC1 mR (by decide) (Or.inl rfl) hSE1 hV1
                              (by fperm hmR)
                            clear hmR hm1; sym => fsteps_nogrp; ftactic => exact hJ
                          · have hJ :=
                              hPush (cap <<< (1 : Nat)) np newCap ws' mR hnp0
                                (by rw [hncapNat]; omega) (by rw [hncapNat]; omega)
                                (by rw [hncapNat]; omega) hws'Len hncLe hncFit
                                (lkStkWordsOk_of_take hwsOk' hwsLen
                                  (by rw [hws'Len, hncapNat]; omega) htake)
                                hnpSE (by fperm hmR)
                            clear hmR hm1; sym => fsteps_nogrp; ftactic => exact hJ
                      · have hN2 := hN2T hNcapOk
                        have hJ :=
                          hFail 2#64 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide) (Or.inl rfl) hSE1 hV1
                            (by fperm hm1)
                        clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
          clear hJmin
          rcases ht123 with ht1 | ht2 | ht3
          · have hT := hTag32; rw [ht1] at hT
            have hJ := hAfterMin 24#64 (by rw [ht1]; rfl)
            clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
          · have hT := hTag32; rw [ht2] at hT
            have hJ := hAfterMin 32#64 (by rw [ht2]; rfl)
            clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
          · have hT := hTag32; rw [ht3] at hT
            have hJ := hAfterMin 32#64 (by rw [ht3]; rfl)
            clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
      clear hJwant
      rcases ht123 with ht1 | ht2 | ht3
      · have hT := hTag32; rw [ht1] at hT
        have hJ := hAfterWant 1#32 (by rw [ht1]; rfl)
        clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
      · have hT := hTag32; rw [ht2] at hT
        have hJ := hAfterWant 2#32 (by rw [ht2]; rfl)
        clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
      · have hT := hTag32; rw [ht3] at hT
        have hJ := hAfterWant 2#32 (by rw [ht3]; rfl)
        clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
  clear hJ123
  rcases ht123 with h | h | h <;> (rw [h] at hTag32; sym => fsteps_nogrp)

private theorem lk_lvl_chk_tag4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt pool vis l lpsP cap stk top cur np : BitVec 64} {H : LkHeapMap} {nm : LkName}
    {lps : List LkName} {extBase : AllocMap} {F Rn Rd : Mem 64 → Prop}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr} {mL : Mem 64}
    {Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]}
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hNameEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) (hTail : Γ.Has "lk_list_tail" lkListTailSpec)
    (hmpz : LkHeapMpzBoundLe H) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hwfH : LkHeapWf H) (hinvL : LkLiveHeapInv rt H mL) (hlps : LiveLpsIn H lpsP lps)
    (hlpsNb : ∀ x ∈ lps, LkNameNatsBound x) (hnmNb : LkNameNatsBound nm)
    (hcurLive : LiveLevelIn H cur (.param nm)) (hnmLive : LiveNameIn H np nm)
    (hnpObj : isTaggedScalar np = true ∨ LkLiveObjAt H np)
    (hRn : (cell64 (cur + 8#64) np ⋆ Rn) mL)
    (hRd : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
      cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) (LkLevel.param nm).data ⋆ Rd) mL)
    (hstkExtN : lkHmapExt visE visAC extBase stk = none)
    (hVOk : LkVisOk H lps extBase visE visCap visLen visEs visAC)
    (hmL : (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆ F) mL)
    (hFail : ∀ (errR vE vC vL : BitVec 64) vEs vAC mE, errR ≠ 0#64 →
      (errR = 2#64 ∨ errR = 4#64 ∨ errR = 6#64 ∨ isTaggedScalar errR = true ∨
        (LkLiveObjAt H errR ∧ ∃ nm, LiveNameIn H errR nm ∧ LkNameNatsBound nm)) →
      lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mE →
      Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mE)
    (hContPop : ∀ (vE vC vL : BitVec 64) vEs vAC mC, LkLevelParamsIn lps (.param nm) →
      lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mC →
      Jcont (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC)
    (hJtag : ∀ xs m', wp Γ Q X (Expr.jump Jcont (Arg.var xs.1, Arg.var xs.2.1, Arg.var xs.2.2.1,
      Arg.var xs.2.2.2.1, ())) m' → Jtag xs m') :
    wp Γ Q X (lvlChkTag4Expr rt pool vis l lpsP Jbrk L Jcont Jtag cap stk top cur hdr.toWord) mL :=
      by
  dsimp only [lvlChkTag4Expr, lvlChkTagSplitExpr, lvlChkIterExpr, kTL, kFL, kL0L,
    kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL, kSkipStoreL, kSkipLoadL,
    lk_level_check_with_vis_body, Blocks.get]
  have hBits := lkLevel_data_bits (.param nm)
  simp only [LkLevel.structHasMVar, LkLevel.structHasParam, Bool.false_eq_true, ↓reduceIte] at hBits
  apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
  refine ⟨hdr, (LkLevel.param nm).data, Rd, hRd, ?_⟩; clear hRd Rd
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨np, Rn, by simpa using hRn, ?_⟩; clear hRn Rn
    by_cases hnpBad : np = 0#64 ∨ np = 2#64 ∨ np = 4#64 ∨ np = 6#64
    · have hJ := hFail 6#64 visE visCap visLen visEs visAC mL (by decide)
        (Or.inr (Or.inr (Or.inl rfl))) hstkExtN hVOk hmL
      rcases hnpBad with rfl | rfl | rfl | rfl <;> (sym => fsteps_nogrp; ftactic => exact hJ)
    · have hnp0 : np ≠ 0#64 := fun h => hnpBad (Or.inl h)
      have hnp2 : np ≠ 2#64 := fun h => hnpBad (Or.inr (Or.inl h))
      have hnp4 : np ≠ 4#64 := fun h => hnpBad (Or.inr (Or.inr (Or.inl h)))
      have hnp6 : np ≠ 6#64 := fun h => hnpBad (Or.inr (Or.inr (Or.inr h)))
      have hlps0 : lpsP ≠ 0#64 := lkLvlChk_lps_ne_zero hlps
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_JifLps, ⟨⟩⟩ ⟨hJifLps, _⟩
        have hInsParam : nm ∈ lps → _JifLps (0#64, ()) mL := fun hnmIn => by
          refine hJifLps (0#64, ()) mL ?_; clear hJifLps
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
            refine lkVis_insert_step hVOk hstkExtN
              (fun _ => ⟨.param nm, hcurLive, hnmIn, by simp [LkLevel.structHasParam]⟩)
              (by fperm hmL) fun ok1 vE1 vC1 vL1 vEs1 vAC1 m1 hV1 hSE1 hm1 => ?_
            by_cases hok1 : ok1 = 0#64
            · subst hok1
              have hJ :=
                hFail 2#64 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide) (Or.inl rfl) hSE1 hV1 (by fperm hm1)
              clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
            · have hJ := hJtag (cap, stk, top - (1 : BitVec 64), 0#64, ()) m1
                (hContPop vE1 vC1 vL1 vEs1 vAC1 m1 hnmIn hSE1 hV1 (by fperm hm1))
              clear hJtag hm1; sym => fsteps_nogrp
        clear hJifLps; sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jfloyd, ⟨⟩⟩ ⟨hJfloyd, _⟩
          let FSt := BitVec 64 × BitVec 64 × BitVec 32 × List LkName × List LkName × List LkName
          refine wp_while_record_mem (ts := [i64, i64, i64, i32]) (α := FSt)
            (fun fst => (fst.1, fst.2.1, BitVec.ofNat 64 fst.2.2.2.2.2.length, fst.2.2.1, ()))
            (fun fst => fst.2.2.2.1.length)
            (fun fst mF => let (p, slow, found, ps, ss, seen) := fst
              mL = mF ∧ LiveLpsIn H p ps ∧ LiveLpsIn H slow ss ∧
              seen ++ ps = lps ∧ ss.length + seen.length / 2 = lps.length ∧
              (found ≠ 0#32 ↔ nm ∈ seen))
            (fun _Lf hLf => hLf (lpsP, lpsP, 0#32, lps, lps, []) mL
              ⟨rfl, hlps, hlps, rfl, by simp, by simp⟩)
            fun _Lf ⟨p, slow, found, ps, ss, seen⟩ mF
              ⟨rfl, hpLive, hsLive, hseenEq, hssLen, hfoundIff⟩ ihF => ?_
          dsimp only [Blocks.get]
          cases ps with
          | nil =>
            have hp1 : p = 1#64 := hpLive; subst hp1
            have hseenFull : seen = lps := by simpa using hseenEq
            subst hseenFull
            sym => fsteps_nogrp; ftactic =>
              refine hJfloyd _ mL ?_; clear hJfloyd
              by_cases hfd0 : found = 0#32
              · subst hfd0
                have hJ := hFail np visE visCap visLen visEs visAC mL hnp0
                  (Or.inr (Or.inr (Or.inr (hnpObj.imp id fun h => ⟨h, nm, hnmLive, hnmNb⟩))))
                  hstkExtN hVOk hmL
                sym => fsteps; ftactic => exact hJ
              · have hJ := hInsParam (hfoundIff.mp hfd0)
                sym => fsteps; ftactic => exact hJ
          | cons hd tl =>
            obtain ⟨hp0, hpns, phdr, hp, tp, hhd, htl, hhp0, hpt1, hpo2, hpcs24,
              ⟨Rp0, hRp0⟩, ⟨Rp1, hRp1⟩, ⟨Rp2, hRp2⟩⟩ := liveLps_cons_props hinvL hcs hpLive
            have hpAnd := (isTaggedScalar_false_iff_and1_eq p).mp hpns
            obtain ⟨hPt32, hPo32, hPcsOk⟩ := lkLvlChk_hdr_exact_arith hpt1 hpo2 hpcs24 (by decide)
            have hPhCell : (cell64 p phdr.toWord ⋆ Rp0) mL := hRp0
            have hmLSave : True → _ ∧ _ ∧ _ ∧ _ := fun _ => ⟨hmL, hRp0, hRp1, hRp2⟩
            clear hmL hRp0 hRp1 hRp2
            sym => fsteps_nogrp; ftactic =>
              have ⟨hmL, hRp0, hRp1, hRp2⟩ := hmLSave trivial; clear hmLSave hPhCell
              apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
              refine ⟨hp, Rp1, hRp1, ?_⟩; clear hRp1 Rp1
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_Jfd, ⟨⟩⟩ ⟨hJfd, _⟩
                have hStepFd : ∀ (found' : BitVec 32), (found' ≠ 0#32 ↔ nm ∈ seen ++ [hd]) →
                    _Jfd (found', ()) mL := by
                  intro found' hfd'; refine hJfd (found', ()) mL ?_; clear hJfd
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val]
                    refine ⟨tp, Rp2, hRp2, ?_⟩; clear hRp2 Rp2
                    have hstepAdd : BitVec.ofNat 64 seen.length + 1#64 = BitVec.ofNat 64
                      (seen.length + 1) := by
                      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
                    have hlpsLen : seen.length + (tl.length + 1) = lps.length := by
                      have := congrArg List.length hseenEq; simp at this; omega
                    sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_Jslow, ⟨⟩⟩ ⟨hJslow, _⟩
                      have hStepSlow : ∀ (slow' : BitVec 64) (ss' : List LkName),
                          LiveLpsIn H slow' ss' → ss'.length + (seen.length + 1) / 2 = lps.length →
                          _Jslow (slow', ()) mL := by
                        intro slow' ss' hss'Live hss'Len; refine hJslow (slow', ()) mL ?_
                        clear hJslow
                        have htpNe : tp ≠ slow' := fun hEq => by
                          subst hEq
                          have :=
                            congrArg List.length (liveLpsIn_func hwfH tp tl ss' htl hss'Live); omega
                        have hJ := ihF (tp, slow', found', tl, ss', seen ++ [hd]) mL (by simp)
                          ⟨rfl, htl, hss'Live, by simpa [List.append_assoc] using hseenEq,
                           by simpa using hss'Len, hfd'⟩
                        sym => fsteps_nogrp; ftactic =>
                          simpa [hstepAdd, List.length_append] using hJ
                      clear hJslow
                      by_cases hEven : (seen.length + 1) % 2 = 0
                      · have hAnd0 := (lkLvlChk_ofNat_and1 seen.length).mpr hEven
                        cases ss with
                        | nil => simp at hssLen; omega
                        | cons sh stl =>
                          obtain ⟨_, _, _, _, stp, _, hstl, _, _, _, _, _, _, ⟨Rs2, hRs2⟩⟩ :=
                            liveLps_cons_props hinvL hcs hsLive
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val]
                            refine ⟨stp, Rs2, hRs2, ?_⟩; clear hRs2 Rs2
                            have hJ := hStepSlow stp stl hstl (by simp at hssLen; omega)
                            sym => fsteps_nogrp; ftactic => exact hJ
                      · have hAnd1 : (BitVec.ofNat 64 (seen.length + 1) &&& 1#64) ≠ 0#64 :=
                          fun h => hEven ((lkLvlChk_ofNat_and1 seen.length).mp h)
                        have hJ := hStepSlow slow ss hsLive (by omega)
                        sym => fsteps_nogrp; ftactic => exact hJ
                clear hJfd
                by_cases hfd0 : found = 0#32
                · subst hfd0; by_cases hhpEq : hp = np
                  · subst hhpEq
                    have hJ := hStepFd 1#32 (by simp [liveNameIn_func hwfH hhd hnmLive])
                    sym => fsteps_nogrp; ftactic => exact hJ
                  · sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hNameEq; dsimp only [vals, Arg.val]
                      have hhdNb : LkNameNatsBound hd :=
                        hlpsNb hd (by rw [← hseenEq]; simp)
                      refine lkTwoZoneExt_name_eq_le hwfH hmpz (by fperm hmL)
                        hnmLive hhd hnmNb hhdNb ?_
                      by_cases hnmHd : nm = hd
                      · subst hnmHd; have hJ := hStepFd 1#32 (by simp)
                        sym => fsteps_nogrp; ftactic => exact hJ
                      · rw [beq_eq_false_iff_ne.mpr hnmHd]
                        have hJ := hStepFd 0#32 (by
                          simp only [not_true_eq_false, List.mem_append, List.mem_singleton,
                            false_iff, not_or]; exact ⟨fun h => (hfoundIff.mpr h) rfl, hnmHd⟩)
                        sym => fsteps_nogrp; ftactic => exact hJ
                · have hJ := hStepFd found (by
                    simp only [List.mem_append, List.mem_singleton]
                    exact ⟨fun h => Or.inl (hfoundIff.mp h), fun _ => hfd0⟩)
                  sym => fsteps_nogrp; ftactic => exact hJ

private theorem lk_lvl_chk_post_true_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt pool vis l lpsP cap stk top cur : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {lps : List LkName} {extBase : AllocMap} {F : Mem 64 → Prop}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {mL : Mem 64}
    {Jbrk L Jcont : Cont [i64, i64, i64, i64]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) (hwfH : LkHeapWf H)
    (hinvL : LkLiveHeapInv rt H mL) (hcurLive : LiveLevelIn H cur u) (hcur1 : cur ≠ 1#64)
    (hComp : (∃ a, u = .succ a) ∨ (∃ a b, u = .max a b) ∨ (∃ a b, u = .imax a b))
    (hstkExtN : lkHmapExt visE visAC extBase stk = none)
    (hVOk : LkVisOk H lps extBase visE visCap visLen visEs visAC)
    (hmL : (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆ F) mL)
    (hFail : ∀ (errR vE vC vL : BitVec 64) vEs vAC mE, errR ≠ 0#64 →
      (errR = 2#64 ∨ errR = 4#64 ∨ errR = 6#64 ∨ isTaggedScalar errR = true ∨
        (LkLiveObjAt H errR ∧ ∃ nm, LiveNameIn H errR nm ∧ LkNameNatsBound nm)) →
      lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mE →
      Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mE)
    (hContPop : ∀ (vE vC vL : BitVec 64) vEs vAC mC, LkLevelParamsIn lps u →
      lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mC →
      Jcont (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC) :
    wp Γ Q X (lvlChkPostTrueExpr rt pool vis l lpsP Jbrk L Jcont cap stk top cur) mL := by
  dsimp only [lvlChkPostTrueExpr, lvlChkIterExpr, kTL, kFL, kL0L,
    kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL, kSkipStoreL, kSkipLoadL,
    lk_level_check_with_vis_body, Blocks.get]
  obtain ⟨hcurns, hdr, R0, Rd, a, ap, Ra, hmH, hRd, ha, hRa, hPostCases⟩ :=
    liveLevel_post_info hinvL hcs hcurLive hcur1 hComp
  have hBits := lkLevel_data_bits u; clear hComp hinvL
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hcurns])]; refine ⟨hdr, R0, hmH, ?_⟩; clear hmH R0 hcurns
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
    refine ⟨hdr, u.data, Rd, hRd, ?_⟩; clear hRd Rd
    by_cases hmv : u.structHasMVar = true
    · rw [ite_eq_left hmv] at hBits
      have hJ := hFail 4#64 visE visCap visLen visEs visAC mL (by decide)
        (Or.inr (Or.inl rfl)) hstkExtN hVOk hmL
      sym => fsteps_nogrp; ftactic => exact hJ
    · rw [ite_eq_right hmv] at hBits; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ⟨ap, Ra, by simpa using hRa, ?_⟩; clear hRa Ra
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jch0, ⟨⟩⟩ ⟨hJch0, _⟩
          have hAfterCh0 : ∀ (expHp0 : BitVec 32), LkLevelParamsIn lps a →
              expHp0 = (if a.structHasParam then 1#32 else 0#32) →
              _Jch0 (0#64, expHp0, ()) mL := by
            intro expHp0 hParA hExp0; refine hJch0 (0#64, expHp0, ()) mL ?_; clear hJch0
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jch1, ⟨⟩⟩ ⟨hJch1, _⟩
              have hAfterCh1 : ∀ (expHp : BitVec 32), LkLevelParamsIn lps u →
                  expHp = (if u.structHasParam then 1#32 else 0#32) →
                  _Jch1 (0#64, expHp, ()) mL := by
                intro expHp hParU hExpU; refine hJch1 (0#64, expHp, ()) mL ?_; clear hJch1
                have hHpEq : ((u.data >>> (33 : Nat)) &&& 1#64).setWidth 32 = expHp := by
                  rw [hBits.2, hExpU]; cases u.structHasParam <;> rfl
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jbval, ⟨⟩⟩ ⟨hJbval, _⟩
                  have hInsBval : _Jbval (if u.structHasParam then 0x8000000000000002#64
                      else 0x8000000000000001#64, ()) mL := by
                    refine hJbval _ mL ?_; clear hJbval; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                      refine lkVis_insert_step hVOk hstkExtN (lkLvlChk_post_bval_sem hcurLive hParU)
                        (by fperm hmL) fun ok1 vE1 vC1 vL1 vEs1 vAC1 m1 hV1 hSE1 hm1 => ?_
                      by_cases hok1 : ok1 = 0#64
                      · subst hok1
                        have hJ :=
                          hFail 2#64 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide) (Or.inl rfl) hSE1 hV1 (by
                            fperm hm1)
                        clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
                      · have hJ := hContPop vE1 vC1 vL1 vEs1 vAC1 m1 hParU hSE1 hV1 (by fperm hm1)
                        clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
                  clear hJbval
                  cases hup : u.structHasParam with
                  | true =>
                    rw [hup] at hExpU hInsBval; simp only [↓reduceIte] at hExpU hInsBval
                    subst hExpU; sym => fsteps_nogrp
                  | false =>
                    rw [hup] at hExpU hInsBval
                    simp only [Bool.false_eq_true, ↓reduceIte] at hExpU hInsBval
                    subst hExpU; sym => fsteps_nogrp
              clear hJch1; sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J23, ⟨⟩⟩ ⟨hJ23, _⟩
                rcases hPostCases with ⟨ht1, rfl⟩ | ⟨ht23, b, bp, Rb, hu23, hb, hRb⟩
                · have ht1_32 : hdr.tag.setWidth 32 = 1#32 := by rw [ht1]; rfl
                  have hJ := hAfterCh1 expHp0 hParA hExp0
                  clear hJ23; sym => fsteps_nogrp; ftactic => exact hJ
                · have hDo23 : _J23 () mL := by
                    refine hJ23 () mL ?_; clear hJ23; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ⟨bp, Rb, by
                        rw [show cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = cur + 16#64
                          by rw [BitVec.add_assoc]; rfl]; exact hRb, ?_⟩; clear hRb Rb
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jch1b, ⟨⟩⟩ ⟨hJch1b, _⟩
                        have hAfter1b := fun (expHp : BitVec 32) hParU hExpU =>
                          hJch1b (0#64, expHp, ()) mL (hAfterCh1 expHp hParU hExpU)
                        clear hJch1b
                        by_cases hbp1 : bp = 1#64
                        · subst hbp1; have hb0 := lkLvlChk_zero_of_one hb; subst hb0
                          obtain ⟨hpU, _, hExF⟩ := lkLvlChk_post_bin_ok hu23 hParA trivial hExp0
                          have hJ := hAfter1b expHp0 hpU (hExF rfl)
                          sym => fsteps_nogrp; ftactic => exact hJ
                        · sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                            refine lkVis_getOr_step hVOk (by fperm hmL) fun v1 hv1Sem => ?_
                            by_cases hv1Blk : (v1 >>> (62 : Nat)) = 2#64
                            · have hv1Nz : v1 ≠ 0#64 := fun h => by rw [h] at hv1Blk; cases hv1Blk
                              obtain ⟨b', hb', hParB', hHpB⟩ := hv1Sem hv1Nz hv1Blk hv1Blk
                              have hbEq : b = b' := liveLevelIn_func' hwfH bp b b' hb hb'
                              subst hbEq
                              obtain ⟨hpU, hExT, hExF⟩ :=
                                lkLvlChk_post_bin_ok hu23 hParA hParB' hExp0
                              sym => fsteps_nogrp; ftactic =>
                                rintro ⟨_Jhp1, ⟨⟩⟩ ⟨hJhp1, _⟩
                                by_cases hBhp : (v1 &&& 3#64) = 2#64
                                · have hJ := hJhp1 (1#32,
                                  ()) mL (hAfter1b 1#32 hpU (hExT (hHpB.mp hBhp)))
                                  clear hJhp1; sym => fsteps_nogrp; ftactic => exact hJ
                                · have hJ := hJhp1 (expHp0, ()) mL
                                    (hAfter1b expHp0 hpU (hExF (Bool.eq_false_iff.mpr fun h => hBhp
                                      (hHpB.mpr h))))
                                  clear hJhp1; sym => fsteps_nogrp; ftactic => exact hJ
                            · have hJ := hFail 6#64 visE visCap visLen visEs visAC mL (by decide)
                                (Or.inr (Or.inr (Or.inl rfl))) hstkExtN hVOk hmL
                              sym => fsteps_nogrp; ftactic => exact hJ
                  clear hJ23
                  rcases ht23 with ht2 | ht3
                  · have ht2_32 : hdr.tag.setWidth 32 = 2#32 := by rw [ht2]; rfl
                    sym => fsteps_nogrp
                  · have ht3_32 : hdr.tag.setWidth 32 = 3#32 := by rw [ht3]; rfl
                    sym => fsteps_nogrp
          clear hJch0
          by_cases hap1 : ap = 1#64
          · subst hap1; have ha0 := lkLvlChk_zero_of_one ha; subst ha0
            have hJ := hAfterCh0 0#32 trivial rfl
            sym => fsteps_nogrp; ftactic => exact hJ
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
              refine lkVis_getOr_step hVOk (by fperm hmL) fun v0 hv0Sem => ?_
              by_cases hv0Blk : (v0 >>> (62 : Nat)) = 2#64
              · have hv0Nz : v0 ≠ 0#64 := fun h => by rw [h] at hv0Blk; cases hv0Blk
                obtain ⟨a', ha', hParA', hHpA⟩ := hv0Sem hv0Nz hv0Blk hv0Blk
                have haEq : a = a' := liveLevelIn_func' hwfH ap a a' ha ha'
                subst haEq; sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jhp0, ⟨⟩⟩ ⟨hJhp0, _⟩
                  by_cases hAhp : (v0 &&& 3#64) = 2#64
                  · have hJ := hJhp0 (1#32, ()) mL (hAfterCh0 1#32 hParA' (by simp [hHpA.mp hAhp]))
                    clear hJhp0; sym => fsteps_nogrp; ftactic => exact hJ
                  · have haf := Bool.eq_false_iff.mpr fun h => hAhp (hHpA.mpr h)
                    have hJ := hJhp0 (0#32, ()) mL (hAfterCh0 0#32 hParA' (by simp [haf]))
                    clear hJhp0; sym => fsteps_nogrp; ftactic => exact hJ
              · have hJ := hFail 6#64 visE visCap visLen visEs visAC mL (by decide)
                  (Or.inr (Or.inr (Or.inl rfl))) hstkExtN hVOk hmL
                sym => fsteps_nogrp; ftactic => exact hJ

public section

/-- **General DAG Compiled FrameCalc WP for `lk_level_check_with_vis.body`
(`Env/Environment.lean:785`, `[P0-6]` WP #1):**
Covers arbitrary live level DAG `LiveLevelIn H l uE`, arbitrary finite `LiveLpsIn H lpsP lps`,
Floyd tortoise-and-hare `lparams` search, stack reallocation, `vis` rehash/OOM, and exact
zero-leak restoration of `LkTwoZoneExtInv rt H LkPersistMap.empty ext'`! -/
theorem lk_level_check_with_vis_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec) (hNameEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) (hTail : Γ.Has "lk_list_tail" lkListTailSpec) :
    ∀ xs m Q X, lkLevelCheckWithVisLeSpec xs m Q X →
      Func.wp Γ lk_level_check_with_vis.body xs m Q X := by
  dsimp [lk_level_check_with_vis]
  rintro ⟨rt, pool, vis, l, lpsP, ⟨⟩⟩ m Q X
    ⟨hrt0, hvis0, H, uE, lps, ext0, visE0, visCap0, visLen0, visTombs0, visEs0, visAC0, F,
      hmpz, hcs, huE, hlps, huNb, hlpsNb, _hExtFr0, rfl, hVisEc0, hVisZ0, hVisNz0, hm0, hQ⟩
  unfold Func.wp lk_level_check_with_vis_body
  let extBase : AllocMap := if visE0 = 0#64 then ext0 else AllocMap.erase ext0 visE0
  have hExtBaseEq : ext0 = lkHmapExt visE0 visAC0 extBase := by
    funext q; unfold lkHmapExt; dsimp only [extBase]; by_cases hv0 : visE0 = 0#64
    · rw [ite_eq_left hv0, ite_eq_left hv0]
    · rw [ite_eq_right hv0, ite_eq_right hv0]; by_cases hq : q = visE0
      · subst hq; rw [AllocMap.insert_self]; exact (hVisNz0 hv0).1
      · rw [AllocMap.insert_ne _ hq, AllocMap.erase_ne _ hq]
  have hExtBaseNone0 : visE0 ≠ 0#64 → extBase visE0 = none := fun hv0 => by
    dsimp only [extBase]; rw [ite_eq_right hv0, AllocMap.erase_self]
  have hVOk0 : LkVisOk H lps extBase visE0 visCap0 visLen0 visEs0 visAC0 :=
    ⟨hExtBaseNone0, hVisEc0, hVisZ0, fun hne =>
      let ⟨_, a, b, c, d, e, f, g, h⟩ := hVisNz0 hne; ⟨a, b, c, d, e, f, g, h⟩⟩
  have hRet := fun undef vE vC vL vEs vAC m' hBN hW hu0 huNe hm' =>
    lkLvlChk_ret (ext0 := ext0) (visE0 := visE0) hQ (undef := undef) (visE' := vE) (visCap' := vC)
      (visLen' := vL) (visEs' := vEs) (visAC' := vAC) (m' := m') hBN hW hu0 huNe hm'
  rw [hExtBaseEq] at hm0
  by_cases hl1 : l = 1#64
  · subst hl1; have hu0 := lkLvlChk_zero_of_one huE; subst hu0
    have hq := hRet 0#64 visE0 visCap0 visLen0 visEs0 visAC0 m hExtBaseNone0
      ⟨hVisEc0, hVisZ0, fun hne => let ⟨_, a, b, _, _, c, d, _, _⟩ := hVisNz0 hne; ⟨a, b, c, d⟩⟩
      (fun _ => trivial) (fun h => absurd rfl h) hm0
    clear hQ hRet; sym => fsteps
  · have hwfH : LkHeapWf H := lkTwoZoneExt_heapWf (by fperm hm0 :
      (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE0 visAC0 extBase) ⋆ _) m)
    have hinv0 : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm0 :
      (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE0 visAC0 extBase) ⋆ _) m) hcs
    obtain ⟨hl0, hlns, _⟩ := liveLevel_nonZero_props hinv0 hcs huE hl1
    have hand0 := (isTaggedScalar_false_iff_and1_eq l).mp hlns
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
      refine lkVis_getOr_step hVOk0 (by fperm hm0) fun c0 hc0Sem => ?_
      by_cases hc0z : c0 ≠ 0#64
      · by_cases hblk : (c0 >>> (62 : Nat)) = 2#64
        · obtain ⟨u', hu', hpar, _⟩ := hc0Sem hc0z hblk hblk
          have hq := hRet 0#64 visE0 visCap0 visLen0 visEs0 visAC0 m hExtBaseNone0
            ⟨hVisEc0, hVisZ0, fun hne => let ⟨_, a, b, _, _, c, d, _, _⟩ := hVisNz0 hne
            ⟨a, b, c, d⟩⟩
            (fun _ => by rwa [liveLevelIn_func' hwfH l uE u' huE hu']) (fun h => absurd rfl h) hm0
          clear hQ hRet; sym => fsteps
        · have hq := hRet 6#64 visE0 visCap0 visLen0 visEs0 visAC0 m hExtBaseNone0
            ⟨hVisEc0, hVisZ0, fun hne => let ⟨_, a, b, _, _, c, d, _, _⟩ := hVisNz0 hne
            ⟨a, b, c, d⟩⟩
            (fun h => by cases h) (fun _ => Or.inr (Or.inr (Or.inl rfl))) hm0
          clear hQ hRet; sym => fsteps
      · have hc0Eq : c0 = 0#64 := Decidable.of_not_not hc0z
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_malloc_buf (by fperm hm0 :
            (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE0 visAC0 extBase) ⋆
              (lkHmapHdrMem vis visE0 visCap0 visLen0 0#64 ⋆
               lkSlot24BufFoot visE0 visCap0 visEs0 visAC0 ⋆ F)) m) fun sraw m1 hres => ?_
          rcases hres with ⟨rfl, hm1⟩ |
            ⟨sCap0, hsraw0, _, hs256, _, _, _, hsFit0, hsExtNone, _, hm1⟩
          · have hq := hRet 2#64 visE0 visCap0 visLen0 visEs0 visAC0 m1 hExtBaseNone0
              ⟨hVisEc0, hVisZ0, fun hne => let ⟨_, a, b, _, _, c, d, _, _⟩ := hVisNz0 hne
              ⟨a, b, c, d⟩⟩
              (fun h => by cases h) (fun _ => Or.inl rfl) (by fperm hm1)
            clear hQ hRet; sym => fsteps
          · obtain ⟨w0, w1, wsTail0, hwsTailLen, hm1Cell⟩ :=
              lkLvlChk_split_init_stk (by simpa using hs256) (by omega) (by fperm hm1 :
                (region sraw sCap0 ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty
                  (AllocMap.insert (lkHmapExt visE0 visAC0 extBase) sraw sCap0) ⋆
                  lkHmapHdrMem vis visE0 visCap0 visLen0 0#64 ⋆
                  lkSlot24BufFoot visE0 visCap0 visEs0 visAC0 ⋆ F)) m1)
            clear hm1
            sym => fsteps_nogrp; ftactic =>
              rename_i m2 hm2
              have hInitInv := lkLvlChk_init_inv hsraw0 hwsTailLen (by simpa using hs256)
                (by omega) huE huNb hsExtNone hVOk0 (by fperm hm2)
              clear hQ _hExtFr0 hVisEc0 hVisZ0 hVisNz0 hm0 hExtBaseEq hExtBaseNone0 hVOk0
                hinv0 hl0 hlns hand0 hc0Sem hc0z hc0Eq hsraw0 hs256 hsFit0 hsExtNone
                hwsTailLen hm1Cell hm2
              rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
              let St := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List LkStkFrame
              refine wp_while_record_mem (ts := [i64, i64, i64, i64]) (α := St)
                (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
                (fun st => if st.2.2.2.1 ≠ 0#64 then 0 else 1 + lkStkMeasure st.2.2.2.2)
                (LkLvlChkInv rt vis l H uE lps extBase F)
                (fun _L hL => hL (16#64, sraw, 1#64, 0#64, [(l, uE, false)]) m2 hInitInv)
                fun _L ⟨cap, stk, top, res, fs⟩ mL
                  ⟨sCap, ws, visE, visCap, visLen, visEs, visAC, hstk0, hcapPos, hcapLe, hwsLen,
                    hsCapLe, hsCapFit, htopEq, hfsLe, hwsOk, hfsLive, hDoneR, hResOk, hstkExtN,
                    hVOk, hmL⟩ ih => ?_
              clear hInitInv; dsimp only [Blocks.get]
              by_cases hExit : top = 0#64 ∨ res ≠ 0#64
              · have hExitJ := hJbrk (cap, stk, top, res, ()) mL (lkLvlChk_break_wp hFree hstk0
                  (by omega) hcapLe hwsLen hsCapLe hsCapFit hstkExtN hVOk
                  (lkLvlChk_exit_hr0 htopEq hDoneR hExit) hResOk hmL hRet)
                rcases hExit with rfl | hne
                · sym => fsteps_nogrp; ftactic => exact hExitJ
                · by_cases ht0 : top = 0#64
                  · subst ht0; sym => fsteps_nogrp; ftactic => exact hExitJ
                  · have htp : 0 < top.toNat :=
                    Nat.pos_of_ne_zero fun h => ht0 (BitVec.eq_of_toNat_eq h)
                    sym => fsteps_nogrp; ftactic => exact hExitJ
              · have htop0 : top ≠ 0#64 := fun h => hExit (Or.inl h)
                have hres0 : res = 0#64 := Decidable.of_not_not fun h => hExit (Or.inr h)
                subst hres0
                have hfsNe : fs ≠ [] := fun h =>
                  htop0 (BitVec.eq_of_toNat_eq (by rw [htopEq, h]; rfl))
                obtain ⟨fs', ⟨cur, u, post⟩, rfl⟩ := list_exists_snoc hfsNe
                have htopPos : 0 < top.toNat := by simp at htopEq; omega
                have htopSub : (top - (1 : BitVec 64)).toNat = fs'.length := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                    (by rw [show ((1 : BitVec 64)).toNat = 1 from rfl]; omega)),
                    show ((1 : BitVec 64)).toNat = 1 from rfl]; simp at htopEq ⊢; omega
                have hltTop : BitVec.ult 0#64 top = true := by
                  unfold BitVec.ult; exact decide_eq_true htopPos
                obtain ⟨hidxLt, hws0Eq, hws1Eq, hwsOk'⟩ := lkStkWordsOk_pop hwsOk
                have hpopLive := hfsLive (cur, u, post) (by simp)
                have hfs'Live : ∀ fr ∈ fs', LiveLevelIn H fr.1 fr.2.1 ∧ LkLevelNatsBound fr.2.1 ∧
                    (fr.2.2 = true → fr.1 ≠ 1#64 ∧
                      ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨
                       (∃ a b, fr.2.1 = .imax a b))) :=
                         fun fr hfr => hfsLive fr (List.mem_append_left _ hfr)
                have hinvL : LkLiveHeapInv rt H mL := lkTwoZoneExt_to_liveHeapInv (by fperm hmL :
                  (LkTwoZoneExtInv rt H LkPersistMap.empty _ ⋆ _) mL) hcs
                have hmFocus := array64_focus_pair_bv (t := top - (1 : BitVec 64)) (idx :=
                  fs'.length)
                  htopSub (by simp at hfsLe; omega) (by omega) (by omega)
                  (by fperm hmL : (array64 stk ws ⋆ _) mL)
                rw [hws0Eq, hws1Eq] at hmFocus
                have hFail : ∀ (errR vE vC vL : BitVec 64) vEs vAC mE, errR ≠ 0#64 →
                    (errR = 2#64 ∨ errR = 4#64 ∨ errR = 6#64 ∨
                      isTaggedScalar errR = true ∨
                      (LkLiveObjAt H errR ∧ ∃ nm, LiveNameIn H errR nm ∧ LkNameNatsBound nm)) →
                    lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
                    (LkTwoZoneExtInv rt H LkPersistMap.empty
                       (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
                     region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
                     lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mE →
                    _Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mE :=
                  fun errR vE vC vL vEs vAC mE hne hok hse hvo hmE =>
                    hJbrk _ mE (lkLvlChk_break_wp (visE := vE) (visCap := vC) (visLen := vL)
                      (visEs := vEs) (visAC := vAC) hFree hstk0 (by omega) hcapLe hwsLen hsCapLe
                      hsCapFit hse hvo (fun h => absurd h hne) (fun _ => hok) hmE hRet)
                have hmLSave : True → _ := fun _ => hmL; clear hmL
                sym => fsteps_nogrp; ftactic =>
                  have hmL := hmLSave trivial; clear hmLSave hmFocus
                  rintro ⟨_Jcont, ⟨⟩⟩ ⟨hJcont, _⟩
                  have hContL := fun (vE vC vL : BitVec 64) vEs vAC mC hCurPar hse hvo hmC =>
                    ih (cap, stk, top - (1 : BitVec 64), 0#64, fs') mC
                      (by cases post <;> simp only [not_true_eq_false, ↓reduceIte,
                            lkStkMeasure_append, lkStkMeasure, Bool.false_eq_true] <;> omega)
                      ⟨sCap, ws, vE, vC, vL, vEs, vAC, hstk0, hcapPos, hcapLe, hwsLen, hsCapLe,
                       hsCapFit, htopSub, by simp at hfsLe; omega, hwsOk', hfs'Live,
                       fun _ => lkLvlChk_done_of_pop hwfH huE hpopLive.1 (hDoneR rfl) hCurPar,
                       fun h => absurd rfl h, hse, hvo, hmC⟩
                  have hContPop := fun (vE vC vL : BitVec 64) vEs vAC mC hCurPar hse hvo hmC =>
                    hJcont (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC
                      (hContL vE vC vL vEs vAC mC hCurPar hse hvo hmC)
                  cases post with
                  | false =>
                    by_cases hcur1 : cur = 1#64
                    · subst hcur1; have huZero := lkLvlChk_zero_of_one hpopLive.1; subst huZero
                      have hJ := hContL visE visCap visLen visEs visAC mL trivial hstkExtN hVOk hmL
                      sym => fsteps_nogrp; ftactic => exact hJ
                    · obtain ⟨hcur0, hcurns, hdr, RH, hmH, hT1, hT2, hT3, hT4, hTags⟩ :=
                        liveLevel_nonZero_props hinvL hcs hpopLive.1 hcur1
                      have hcurAnd := (isTaggedScalar_false_iff_and1_eq cur).mp hcurns
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                        refine lkVis_getOr_step hVOk (by fperm hmL) fun cv hcvSem => ?_
                        by_cases hcvz : cv ≠ 0#64
                        · by_cases hcvBlk : (cv >>> (62 : Nat)) = 2#64
                          · obtain ⟨u', hu', hpar', _⟩ := hcvSem hcvz hcvBlk hcvBlk
                            have hJ := hContL visE visCap visLen visEs visAC mL
                              (by rwa [liveLevelIn_func' hwfH cur u u' hpopLive.1 hu']) hstkExtN
                                hVOk hmL
                            sym => fsteps_nogrp; ftactic => exact hJ
                          · have hJ := hFail 6#64 visE visCap visLen visEs visAC mL (by decide)
                              (Or.inr (Or.inr (Or.inl rfl))) hstkExtN hVOk hmL
                            sym => fsteps_nogrp; ftactic => exact hJ
                        · have hcvEq : cv = 0#64 := Decidable.of_not_not hcvz
                          have hmHdrCell : (cell64 cur hdr.toWord ⋆ RH) mL := hmH
                          have hTags' : (hdr.tag = 1#8 ∨ hdr.tag = 2#8 ∨ hdr.tag = 3#8) ∨
                              hdr.tag = 4#8 ∨ hdr.tag = 5#8 := by
                            rcases hTags with h | h | h | h | h
                            · exact Or.inl (Or.inl h)
                            · exact Or.inl (Or.inr (Or.inl h))
                            · exact Or.inl (Or.inr (Or.inr h))
                            · exact Or.inr (Or.inl h)
                            · exact Or.inr (Or.inr h)
                          rcases hTags' with ht123 | ht4 | ht5
                          · obtain ⟨hTag32, hTagNe5, hTagNe4, _, _, _⟩ :=
                              lkLvlChk_tag123_arith ht123
                                ⟨fun h => let ⟨a, b, _⟩ := hT1 h; ⟨a, b⟩,
                                 fun h => let ⟨a, b, _⟩ := hT2 h; ⟨a, b⟩,
                                 fun h => let ⟨a, b, _⟩ := hT3 h; ⟨a, b⟩⟩
                            have hmLSave : True → _ ∧ _ := fun _ => ⟨hmL, hmH⟩; clear hmL hmH
                            sym => fsteps_nogrp; ftactic =>
                              have ⟨hmL, hmH⟩ := hmLSave trivial; clear hmLSave hmHdrCell
                              rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩
                              sym => fsteps_nogrp; ftactic =>
                                have hSub := lk_lvl_chk_tag123_wp (rt := rt) (pool := pool) (vis :=
                                  vis)
                                  (l := l) (lpsP := lpsP) (Jbrk := _Jbrk) (L := _L) (Jcont :=
                                    _Jcont)
                                  (Jtag := _Jtag) hRealloc hIns hGet hcs hstk0 hcapPos
                                  hcapLe hwsLen hsCapLe hsCapFit hfsLe htopSub hwsOk' hpopLive.1
                                  hpopLive.2.1 hcur1 hfs'Live (hDoneR rfl) hstkExtN hVOk ht123
                                  (fun h => let ⟨o, c, a, _, hu, _⟩ := hT1 h; ⟨o, c, a, hu⟩)
                                  (fun h => let ⟨o, c, a, b, _, _, hu, _⟩ := hT2 h
                                  ⟨o, c, a, b, hu⟩)
                                  (fun h => let ⟨o, c, a, b, _, _, hu, _⟩ := hT3 h
                                  ⟨o, c, a, b, hu⟩)
                                  hmL hFail hJtag hJcont fun st' ml' hlt hinv' =>
                                    ih st' ml' (by
                                      simp only [not_true_eq_false, ↓reduceIte]
                                      exact hlt) hinv'
                                dsimp only [lvlChkTag123Expr, lvlChkTagSplitExpr, lvlChkIterExpr,
                                  kTL, kFL, kL0L,
                                  kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL,
                                    kSkipStoreL, kSkipLoadL,
                                  lk_level_check_with_vis_body, Blocks.get] at hSub
                                exact hSub
                          · obtain ⟨ho1, hcs24, nm, np, rfl, hnmLive, hnpObj, ⟨Rn, hRn⟩, ⟨Rd,
                            hRd⟩⟩ := hT4 ht4
                            obtain ⟨hTag32, hOth32, hCsOk⟩ :=
                              lkLvlChk_hdr_exact_arith ht4 ho1 hcs24 (by decide)
                            have hmLSave : True → _ ∧ _ ∧ _ ∧ _ := fun _ => ⟨hmL, hmH, hRn, hRd⟩
                            clear hmL hmH hRn hRd
                            sym => fsteps_nogrp; ftactic =>
                              have ⟨hmL, hmH, hRn, hRd⟩ := hmLSave trivial; clear hmLSave hmHdrCell
                              rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩
                              sym => fsteps_nogrp; ftactic =>
                                have hSub := lk_lvl_chk_tag4_wp (rt := rt) (pool := pool) (vis :=
                                  vis)
                                  (l := l) (lpsP := lpsP) (Jbrk := _Jbrk) (L := _L) (Jcont :=
                                    _Jcont)
                                  (Jtag := _Jtag) hIns hGet hData hNameEq hHead hTail
                                  hmpz hcs hwfH hinvL hlps hlpsNb hpopLive.2.1
                                  hpopLive.1 hnmLive hnpObj
                                  hRn hRd hstkExtN hVOk hmL hFail hContPop hJtag
                                dsimp only [lvlChkTag4Expr, lvlChkTagSplitExpr, lvlChkIterExpr,
                                  kTL, kFL, kL0L,
                                  kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL,
                                    kSkipStoreL, kSkipLoadL,
                                  lk_level_check_with_vis_body, Blocks.get] at hSub
                                exact hSub
                          · have hTag32 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = 5#32 := by
                              rw [(leanObjHdr_toWord_fields hdr).1, ht5]; rfl
                            have hJ := hFail 4#64 visE visCap visLen visEs visAC mL (by decide)
                              (Or.inr (Or.inl rfl)) hstkExtN hVOk hmL
                            clear hmL hmH; sym => fsteps_nogrp; ftactic => exact hJ
                  | true =>
                    obtain ⟨hcur1, hComp⟩ := hpopLive.2.2 rfl
                    sym => fsteps_nogrp; ftactic =>
                      have hSub := lk_lvl_chk_post_true_wp (Q := Q) (X := X) (rt := rt)
                        (pool := pool) (vis := vis) (l := l) (lpsP := lpsP)
                        (Jbrk := _Jbrk) (L := _L) (Jcont := _Jcont)
                        hGetOr hIns hTag hGet hData hcs hwfH hinvL
                        hpopLive.1 hcur1 hComp hstkExtN hVOk hmL hFail hContPop
                      dsimp only [lvlChkPostTrueExpr, lvlChkIterExpr, kTL, kFL, kL0L,
                        kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL, kSkipStoreL,
                          kSkipLoadL,
                        lk_level_check_with_vis_body, Blocks.get] at hSub
                      exact hSub

end

#assert_std3 lkLevelCheckWithVisLeSpec
#assert_std3 lkLevelCheckStructuralLeSpec
#assert_std3 lk_level_check_with_vis_le_wp
#assert_std3 lk_level_check_structural_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk2
