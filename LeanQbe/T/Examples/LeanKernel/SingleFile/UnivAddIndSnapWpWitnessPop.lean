/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `0`-Hypothesis Populated-Cache `lk_sf_ind_check` → `lk_tc_state_destroy` Roundtrip
(`SingleFile/UnivAddIndSnapWpWitnessPop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`, `0` mocks, `0` `Env.override` shadowing)
Wave-E5 `hTc-C` Round-2 concrete finite-`Mem 64` populated-cache witness module proving
`witInd_exec_check_populated_destroy_roundtrip` (`0` hyps, `isForall = false`):

1. Executes literal compiled **`lk_sf_ind_check`** (`sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv`,
   `Γalg := False`, `0` mocks!) on concrete `Sort 0` in `9`-region `c0MultiHeapMod` memory
   (`witCb_9reg_state_with_mh`), populating `sfuWitSt + 40#64` (`infer_type_chk`, `len = 1#64`)
   with an **occupied** slot `e.state = 1#32` (`key = pSort`, `val = tOk`) alongside shared
   `ngPfx = pNm ∈ H_post` (`rc = 2#32`),
2. Proves **`sfTcStateLiveMemH`** + **`sfTcStateLivePrivOwn`** hold on that EXACT populated
   post-`lk_sf_ind_check` state `mPost` (where old `sfTcStateCleanMem` was provably False!), AND
3. Fires **`(sfTcStateExtFrameOk_real sfuWitRt).stDest_pres_ext`** on `mPost`, genuinely running
   `FullWpL1Dec.sfTcStateDestroyGenSpec` (decrementing shared `pNm: 2→1`, occupied slot
   `pSort: 4→3` & `tOk: 2→1`, freeing all `3` cache buffers `pMapBuf`, `pIoBuf`, `pPsetBuf`, and
   restoring clean `LkLiveHeapExtCore sfuWitRt H_end ⋆ region sfuWitSt 216` with `H_post ⊆_heap
   H_end`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessPop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (LkZoneCoreData lkZoneCore_unpack lkZoneCore_pack lkZoneCore_update_hdr)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
  (lkExprMapHdrMem lkExprMapEntriesMem lkExprMapBufFoot LkExprMapEntryVal
   lkExprPsetHdrMem lkExprPsetEntriesMem lkExprPsetBufFoot LkExprPairEntryVal)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDestBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndSnapWpWitnessPop leaked arch imports: {arch.toList}"

/-! ## 1. Low-Level Entry Region, Agreement, & Non-Freeing `sfDecGenSpec` Helpers -/

private theorem witPop_nonFree_dec {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {o : LkHeapObj} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hp : H p = some o) (hgt : 1 < o.hdr.rc.toNat) (hlt : o.hdr.rc.toNat < 2 ^ 31)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hk : ∀ m', (LkTwoZoneExtInv rt (H.insert p { o with hdr := lkDecRc1 o.hdr })
      LkPersistMap.empty ext ⋆ F) m' → Q (0#32, ()) m') :
    sfDecGenSpec (rt, p, ()) m Q (fun _ _ _ _ => False) := by
  rcases sep_pure_l.mp hm with ⟨_, hmC⟩
  obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hmC :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  have hw := w.objWf p o (Or.inl hp)
  have hnl : lkRcIsLastRef o.hdr.rc = false := by
    unfold lkRcIsLastRef
    have h1 : o.hdr.rc ≠ 1#32 := fun he => by
      have := congrArg BitVec.toNat he; simp at this; omega
    have h2 : o.hdr.rc ≠ lkRcLastMt := fun he => by
      have := congrArg BitVec.toNat he
      have : lkRcLastMt.toNat = 0xFFFFFFFF := by decide
      omega
    simp [h1, h2]
  have hDecP : (lkDecRc1 o.hdr).rc ≠ 0#32 ∧ (lkDecRc1 o.hdr).tag = o.hdr.tag ∧
      (lkDecRc1 o.hdr).other = o.hdr.other := by
    unfold lkDecRc1; rw [ite_eq_left ⟨hgt, hlt⟩]
    refine ⟨fun he => ?_, rfl, rfl⟩
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    have h0n : (0#32 : BitVec 32).toNat = 0 := rfl
    have hnat := congrArg BitVec.toNat he
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1n]; omega)), h1n, h0n] at hnat
    omega
  obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr (hdr' := lkDecRc1 o.hdr) hp
    hDecP.1 hDecP.2.1 hDecP.2.2 (by fperm hmC :
      (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  refine Or.inl ?_; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_right (by simp [hw.1, hw.2.1])]
  refine ⟨o.hdr, G, hnl, hmG, fun m1 hm1 => hk m1 (sep_pure_l.mpr ⟨fun _ => Or.inr rfl, ?_⟩)⟩
  have h1 := hRe m1 hm1; fperm h1

private theorem witPop_entry_region24 {p : BitVec 64} {e : LkExprMapEntryVal} {m : Mem 64}
    (h : e.atPtr p m) : region p 24 m := by
  unfold LkExprMapEntryVal.atPtr at h
  have h1 : (region p 8 ⋆ cell64 (p + 8#64) e.val ⋆ cell (t := i32) (p + 16#64) e.keyHash ⋆
      cell (t := i32) (p + 20#64) e.state) m := by
    have t := sep_mono (fun _ => cell64_to_region8) (by fperm h : (cell64 p e.key ⋆ _) m); fperm t
  have h2 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ cell (t := i32) (p + 16#64) e.keyHash ⋆
      cell (t := i32) (p + 20#64) e.state) m := by
    have t := sep_mono (fun _ => cell64_to_region8)
      (by fperm h1 : (cell64 (p + 8#64) e.val ⋆ _) m); fperm t
  have h3 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
      cell (t := i32) (p + 20#64) e.state) m := by
    have t := sep_mono (fun _ => cell_to_region (b := 4))
      (by fperm h2 : (cell (t := i32) (p + 16#64) e.keyHash ⋆ _) m); fperm t
  have h4 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
      region (p + 20#64) 4) m := by
    have t := sep_mono (fun _ => cell_to_region (b := 4))
      (by fperm h3 : (cell (t := i32) (p + 20#64) e.state ⋆ _) m); fperm t
  have m1 := sep_mono (fun _ hx => reg_merge_d (n1 := 8) (n2 := 8) (n := 16) rfl (by decide) hx)
    (by fperm h4 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆ _) m)
  have m2 := sep_mono (fun _ hx => reg_merge_d (n1 := 16) (n2 := 4) (n := 20) rfl (by decide) hx)
    (by fperm m1 : ((region p 16 ⋆ region (p + 16#64) 4) ⋆ _) m)
  exact reg_merge_d (n1 := 20) (n2 := 4) (n := 24) rfl (by decide) (by fperm m2)

private theorem witPop_map4_region96 {es : BitVec 64} {s0 s1 s2 s3 : LkExprMapEntryVal} {m : Mem 64}
    (h : lkExprMapEntriesMem es [s0, s1, s2, s3] m) : region es 96 m := by
  simp only [lkExprMapEntriesMem, sep_emp] at h
  have a48 : es + 24#64 + 24#64 = es + 48#64 := by rw [BitVec.add_assoc]; rfl
  have a72 : es + 24#64 + 24#64 + 24#64 = es + 72#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [a72, a48] at h
  have r0 := sep_mono (fun _ => witPop_entry_region24) (by fperm h : (s0.atPtr es ⋆ _) m)
  have r1 := sep_mono (fun _ => witPop_entry_region24) (by fperm r0 : (s1.atPtr (es + 24#64) ⋆ _) m)
  have r2 := sep_mono (fun _ => witPop_entry_region24) (by fperm r1 : (s2.atPtr (es + 48#64) ⋆ _) m)
  have r3 := sep_mono (fun _ => witPop_entry_region24) (by fperm r2 : (s3.atPtr (es + 72#64) ⋆ _) m)
  have m1 := sep_mono (fun _ hx => reg_merge_d (n1 := 24) (n2 := 24) (n := 48) rfl (by decide) hx)
    (by fperm r3 : ((region es 24 ⋆ region (es + 24#64) 24) ⋆ _) m)
  have m2 := sep_mono (fun _ hx => reg_merge_d (n1 := 48) (n2 := 24) (n := 72) rfl (by decide) hx)
    (by fperm m1 : ((region es 48 ⋆ region (es + 48#64) 24) ⋆ _) m)
  exact reg_merge_d (n1 := 72) (n2 := 24) (n := 96) rfl (by decide) (by fperm m2)

private theorem witPop_pset_entry_region32 {p : BitVec 64} {e : LkExprPairEntryVal} {m : Mem 64}
    (h : e.atPtr p m) : region p 32 m := by
  unfold LkExprPairEntryVal.atPtr at h
  have h1 := sep_mono (fun _ => cell64_to_region8) (by fperm h : (cell64 p e.a ⋆ _) m)
  have h2 := sep_mono (fun _ => cell64_to_region8) (by fperm h1 : (cell64 (p + 8#64) e.b ⋆ _) m)
  have h3 := sep_mono (fun _ => cell_to_region (b := 4))
    (by fperm h2 : (cell (t := i32) (p + 16#64) e.ha ⋆ _) m)
  have h4 := sep_mono (fun _ => cell_to_region (b := 4))
    (by fperm h3 : (cell (t := i32) (p + 20#64) e.hb ⋆ _) m)
  have h5 := sep_mono (fun _ => cell64_to_region8)
    (by fperm h4 : (cell64 (p + 24#64) e.state ⋆ _) m)
  have m1 := sep_mono (fun _ hx => reg_merge_d (n1 := 8) (n2 := 8) (n := 16) rfl (by decide) hx)
    (by fperm h5 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆ _) m)
  have m2 := sep_mono (fun _ hx => reg_merge_d (n1 := 16) (n2 := 4) (n := 20) rfl (by decide) hx)
    (by fperm m1 : ((region p 16 ⋆ region (p + 16#64) 4) ⋆ _) m)
  have m3 := sep_mono (fun _ hx => reg_merge_d (n1 := 20) (n2 := 4) (n := 24) rfl (by decide) hx)
    (by fperm m2 : ((region p 20 ⋆ region (p + 20#64) 4) ⋆ _) m)
  exact reg_merge_d (n1 := 24) (n2 := 8) (n := 32) rfl (by decide) (by fperm m3)

private theorem witPop_pset4_region128 {es : BitVec 64} {m : Mem 64}
    (h : lkExprPsetEntriesMem es (List.replicate 4 LkExprPairEntryVal.empty) m) :
    region es 128 m := by
  simp only [List.replicate, lkExprPsetEntriesMem, sep_emp] at h
  have a64 : es + 32#64 + 32#64 = es + 64#64 := by rw [BitVec.add_assoc]; rfl
  have a96 : es + 32#64 + 32#64 + 32#64 = es + 96#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [a96, a64] at h
  let e := LkExprPairEntryVal.empty
  have r0 := sep_mono (fun _ => witPop_pset_entry_region32) (by fperm h : (e.atPtr es ⋆ _) m)
  have r1 := sep_mono (fun _ => witPop_pset_entry_region32)
    (by fperm r0 : (e.atPtr (es + 32#64) ⋆ _) m)
  have r2 := sep_mono (fun _ => witPop_pset_entry_region32)
    (by fperm r1 : (e.atPtr (es + 64#64) ⋆ _) m)
  have r3 := sep_mono (fun _ => witPop_pset_entry_region32)
    (by fperm r2 : (e.atPtr (es + 96#64) ⋆ _) m)
  have m1 := sep_mono (fun _ hx => reg_merge_d (n1 := 32) (n2 := 32) (n := 64) rfl (by decide) hx)
    (by fperm r3 : ((region es 32 ⋆ region (es + 32#64) 32) ⋆ _) m)
  have m2 := sep_mono (fun _ hx => reg_merge_d (n1 := 64) (n2 := 32) (n := 96) rfl (by decide) hx)
    (by fperm m1 : ((region es 64 ⋆ region (es + 64#64) 32) ⋆ _) m)
  exact reg_merge_d (n1 := 96) (n2 := 32) (n := 128) rfl (by decide) (by fperm m2)

private theorem witPop_map_entries_mem_base {base : BitVec 64} {e : LkExprMapEntryVal}
    {rest : List LkExprMapEntryVal} {m : Mem 64}
    (h : lkExprMapEntriesMem base (e :: rest) m) : base ∈ m :=
  sep_mem_of_left h fun m1 he => by
    have h1 : (cell64 base e.key ⋆ (cell64 (base + 8#64) e.val ⋆
        cell (t := i32) (base + 16#64) e.keyHash ⋆ cell (t := i32) (base + 20#64) e.state)) m1 := by
      unfold LkExprMapEntryVal.atPtr at he; fperm he
    exact sep_mem_of_left h1 fun _ => cell64_mem_base

private theorem witPop_pset_entries_mem_base {base : BitVec 64} {e : LkExprPairEntryVal}
    {rest : List LkExprPairEntryVal} {m : Mem 64}
    (h : lkExprPsetEntriesMem base (e :: rest) m) : base ∈ m :=
  sep_mem_of_left h fun m1 he => by
    have h1 : (cell64 base e.a ⋆ (cell64 (base + 8#64) e.b ⋆
        cell (t := i32) (base + 16#64) e.ha ⋆ cell (t := i32) (base + 20#64) e.hb ⋆
        cell64 (base + 24#64) e.state)) m1 := by
      unfold LkExprPairEntryVal.atPtr at he; fperm he
    exact sep_mem_of_left h1 fun _ => cell64_mem_base

private theorem witPop_map_agree :
    ∀ {base : BitVec 64} {xs ys : List LkExprMapEntryVal} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length →
      (lkExprMapEntriesMem base xs ⋆ R1) m → (lkExprMapEntriesMem base ys ⋆ R2) m → xs = ys
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, h, _, _ => by cases h
  | _, _ :: _, [], _, _, _, h, _, _ => by cases h
  | _, x :: xs, y :: ys, _, _, _, hlen, hx, hy => by
    simp only [lkExprMapEntriesMem] at hx hy
    have e1 : x.key = y.key := sfCell64_agree
      (by unfold LkExprMapEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprMapEntryVal.atPtr at hy; fperm hy)
    have e2 : x.val = y.val := sfCell64_agree
      (by unfold LkExprMapEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprMapEntryVal.atPtr at hy; fperm hy)
    have e3 : x.keyHash = y.keyHash := sfCell32_agree
      (by unfold LkExprMapEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprMapEntryVal.atPtr at hy; fperm hy)
    have e4 : x.state = y.state := sfCell32_agree
      (by unfold LkExprMapEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprMapEntryVal.atPtr at hy; fperm hy)
    have hxy : x = y := by cases x; cases y; simp only at e1 e2 e3 e4; subst e1 e2 e3 e4; rfl
    rw [hxy, witPop_map_agree (Nat.succ.inj hlen) (by fperm hx) (by fperm hy)]

private theorem witPop_pset_agree :
    ∀ {base : BitVec 64} {xs ys : List LkExprPairEntryVal} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length →
      (lkExprPsetEntriesMem base xs ⋆ R1) m → (lkExprPsetEntriesMem base ys ⋆ R2) m → xs = ys
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, h, _, _ => by cases h
  | _, _ :: _, [], _, _, _, h, _, _ => by cases h
  | _, x :: xs, y :: ys, _, _, _, hlen, hx, hy => by
    simp only [lkExprPsetEntriesMem] at hx hy
    have e1 : x.a = y.a := sfCell64_agree
      (by unfold LkExprPairEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprPairEntryVal.atPtr at hy; fperm hy)
    have e2 : x.b = y.b := sfCell64_agree
      (by unfold LkExprPairEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprPairEntryVal.atPtr at hy; fperm hy)
    have e3 : x.ha = y.ha := sfCell32_agree
      (by unfold LkExprPairEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprPairEntryVal.atPtr at hy; fperm hy)
    have e4 : x.hb = y.hb := sfCell32_agree
      (by unfold LkExprPairEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprPairEntryVal.atPtr at hy; fperm hy)
    have e5 : x.state = y.state := sfCell64_agree
      (by unfold LkExprPairEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprPairEntryVal.atPtr at hy; fperm hy)
    have hxy : x = y := by
      cases x; cases y; simp only at e1 e2 e3 e4 e5; subst e1 e2 e3 e4 e5; rfl
    rw [hxy, witPop_pset_agree (Nat.succ.inj hlen) (by fperm hx) (by fperm hy)]

private theorem witPop_clearSlots_empty4 {rt es : BitVec 64} {Fc : Mem 64 → Prop} {m : Mem 64}
    {K : Mem 64 → Prop} (hk : K m) :
    sfExprMapClearSlotsGenSpec rt es Fc [] (List.replicate 4 LkExprMapEntryVal.empty) m K := by
  simp only [List.replicate, sfExprMapClearSlotsGenSpec, LkExprMapEntryVal.empty,
    show (0#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte]
  exact hk

private theorem witPop_pset_clearSlots_empty4 {rt es : BitVec 64} {Fc : Mem 64 → Prop}
    {m : Mem 64} {K : Mem 64 → Prop} (hk : K m) :
    sfExprPsetClearSlotsGenSpec rt es Fc [] (List.replicate 4 LkExprPairEntryVal.empty) m K := by
  simp only [List.replicate, sfExprPsetClearSlotsGenSpec, LkExprPairEntryVal.empty,
    show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
  exact hk

private theorem witPop_clearSlots_oneUsed {rt es : BitVec 64} {Fc F : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {k v : BitVec 64} {ok ov : LkHeapObj}
    {kh : BitVec 32} {done rest : List LkExprMapEntryVal} {m : Mem 64} {K : Mem 64 → Prop}
    (hkNeV : k ≠ v) (hHk : H k = some ok) (hHv : H v = some ov)
    (hkt : 1 < ok.hdr.rc.toNat) (hk31 : ok.hdr.rc.toNat < 2 ^ 31)
    (hvt : 1 < ov.hdr.rc.toNat) (hv31 : ov.hdr.rc.toNat < 2 ^ 31)
    (hRestEmp : ∀ e ∈ rest, e.state ≠ 1#32)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      Fc ⋆ lkExprMapEntriesMem es (done ++ ⟨k, v, kh, 1#32⟩ :: rest) ⋆ F) m)
    (hK : ∀ m',
      (LkTwoZoneExtInv rt ((H.insert k { ok with hdr := lkDecRc1 ok.hdr }).insert v
          { ov with hdr := lkDecRc1 ov.hdr }) LkPersistMap.empty ext ⋆
        Fc ⋆ lkExprMapEntriesMem es (done ++ LkExprMapEntryVal.empty :: rest) ⋆ F) m' → K m') :
    sfExprMapClearSlotsGenSpec rt es Fc done (⟨k, v, kh, 1#32⟩ :: rest) m K := by
  dsimp only [sfExprMapClearSlotsGenSpec]; rw [ite_eq_left rfl]
  refine witPop_nonFree_dec hHk hkt hk31 (by fperm hm) fun m1 hm1 => ?_
  refine ⟨LkTwoZoneExtInv rt (H.insert k { ok with hdr := lkDecRc1 ok.hdr })
      LkPersistMap.empty ext ⋆ F, by fperm hm1, ?_⟩
  have hHv1 : (H.insert k { ok with hdr := lkDecRc1 ok.hdr }) v = some ov := by
    simp [LkHeapMap.insert, Ne.symm hkNeV, hHv]
  refine witPop_nonFree_dec hHv1 hvt hv31 (by fperm hm1) fun m2 hm2 => ?_
  refine ⟨LkTwoZoneExtInv rt ((H.insert k { ok with hdr := lkDecRc1 ok.hdr }).insert v
      { ov with hdr := lkDecRc1 ov.hdr }) LkPersistMap.empty ext ⋆ F,
    by fperm hm2, fun m3 hm3 => ?_⟩
  have hTail : ∀ (d : List LkExprMapEntryVal) (r : List LkExprMapEntryVal),
      (∀ e ∈ r, e.state ≠ 1#32) →
      sfExprMapClearSlotsGenSpec rt es Fc d r m3 K := by
    intro d r hr
    induction r generalizing d with
    | nil => exact hK m3 (by fperm hm3)
    | cons x xs ih =>
      dsimp only [sfExprMapClearSlotsGenSpec]
      rw [ite_eq_right (hr x List.mem_cons_self)]
      exact ih (d ++ [x]) fun y hy => hr y (List.mem_cons_of_mem _ hy)
  exact hTail (done ++ [LkExprMapEntryVal.empty]) rest hRestEmp

private abbrev witPopOuterFrame : Mem 64 → Prop :=
  cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
  lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
  cell (t := i32) sfCbWitErr 0#32 ⋆
  lkEnvStructMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
  cell64 (sfuWitEnvP + 48#64) 0#64 ⋆ cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
  lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
    sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
    sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
  lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
    0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
  lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64

private theorem witPop_3buf_disj {pMapBuf pIoBuf pPsetBuf : BitVec 64}
    {esM' : List LkExprMapEntryVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hLenM : esM'.length = 4)
    (hm : (lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆ R) m) :
    pMapBuf ≠ pIoBuf ∧ pMapBuf ≠ pPsetBuf ∧ pIoBuf ≠ pPsetBuf := by
  unfold lkExprMapBufFoot lkExprPsetBufFoot at hm
  rw [ite_eq_right hM0, ite_eq_right hI0, ite_eq_right hQ0] at hm
  have hmBaseM : ∀ m1, lkExprMapEntriesMem pMapBuf esM' m1 → pMapBuf ∈ m1 := by
    cases hes : esM' with
    | nil => rw [hes] at hLenM; cases hLenM
    | cons _ _ => exact fun _ => witPop_map_entries_mem_base
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h
    exact sep_disjoint_mem_ne (by fperm hm :
        (lkExprMapEntriesMem pMapBuf esM' ⋆
         (lkExprMapEntriesMem pMapBuf (List.replicate 4 LkExprMapEntryVal.empty) ⋆ _)) m)
      hmBaseM (fun _ h2 => sep_mem_of_left h2 fun _ => witPop_map_entries_mem_base) rfl
  · subst h
    exact sep_disjoint_mem_ne (by fperm hm :
        (lkExprMapEntriesMem pMapBuf esM' ⋆
         (lkExprPsetEntriesMem pMapBuf (List.replicate 4 LkExprPairEntryVal.empty) ⋆ _)) m)
      hmBaseM (fun _ h2 => sep_mem_of_left h2 fun _ => witPop_pset_entries_mem_base) rfl
  · subst h
    exact sep_disjoint_mem_ne (by fperm hm :
        (lkExprMapEntriesMem pIoBuf (List.replicate 4 LkExprMapEntryVal.empty) ⋆
         (lkExprPsetEntriesMem pIoBuf (List.replicate 4 LkExprPairEntryVal.empty) ⋆ _)) m)
      (fun _ => witPop_map_entries_mem_base)
      (fun _ h2 => sep_mem_of_left h2 fun _ => witPop_pset_entries_mem_base) rfl

/-! ## 2. Modular Post-`lk_sf_ind_check` `LiveMemH`, `LivePrivOwn`, & `DestroyGen` Lemmas -/

private theorem witPop_postCheck_liveMemH
    {pStr pNm pSort pMapBuf pIoBuf pPsetBuf tOk : BitVec 64}
    {oT : LkHeapObj} {H_post : LkHeapMap} {esM' : List LkExprMapEntryVal} {mPost : Mem 64}
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hNmNeE : pNm ≠ pSort) (htNeNm : tOk ≠ pNm) (htNeS : tOk ≠ pSort)
    (hHp_nm : H_post pNm = some (witCbNmObj pStr))
    (hHp_sort : H_post pSort = some { witCbSort0Obj with hdr := lkIncRcN witCbSort0Obj.hdr 1 })
    (hHp_tok : H_post tOk = some { oT with hdr := lkIncRcN oT.hdr 1 })
    (hTokRc : 1 < (lkIncRcN oT.hdr 1).rc.toNat ∧ (lkIncRcN oT.hdr 1).rc.toNat < 2 ^ 31)
    (hCsPost : ∀ q o, H_post q = some o → LkObjCsSzWf o)
    (hLenM : esM'.length = 4) (hHandlesM : sfMapSlotHandles esM' = [pSort, tOk])
    (hmPost : (LkTwoZoneExtInv sfuWitRt H_post LkPersistMap.empty
        (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      witIndBaseTail pNm) mPost) :
    (LkLiveHeapExtCore sfuWitRt H_post ⋆
      sfTcStateLiveMemH H_post sfuWitSt sfuWitRt 0#64 sfuWitEnvP ⋆ witPopOuterFrame) mPost := by
  have hCore := lkTwoZoneExt_to_liveHeapExtCore (by fperm hmPost :
    (LkTwoZoneExtInv sfuWitRt H_post LkPersistMap.empty (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
       lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
       lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
       lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
       witIndBaseTail pNm)) mPost) hCsPost
  have hStLive : ∀ mS,
      (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆
       sfNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
       lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
       lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
       lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
       lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
       lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
       lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
       lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)) mS →
      sfTcStateLiveMemH H_post sfuWitSt sfuWitRt 0#64 sfuWitEnvP mS := by
    intro mS hmS
    refine ⟨pNm, 0#64, lkTcEnvVerTag sfuWitEnvP 0#64,
      pMapBuf, 4#64, 1#64, pIoBuf, 4#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#64, pPsetBuf, 4#64, 0#64, 0#64, 0#64, 0#64,
      [pSort, tOk], [], [], [], [], [], [], LkHeapMap.empty, [], ?_, ?_⟩
    · refine ⟨List.nodup_nil, fun _ => by simp [LkHeapMap.empty],
        fun _ _ h => by simp [LkHeapMap.empty] at h, fun q _ _ _ hpos => ?_⟩
      simp only [sfLiveTotalRefs, sfPrivChildRefs, Nat.add_zero, List.append_nil] at hpos ⊢
      have hmem : q ∈ [pNm, pSort, tOk] := List.count_pos_iff.mp hpos
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hq | hq | hq
      · subst q; refine ⟨witCbNmObj pStr, hHp_nm, ?_, by simp [witCbNmObj]⟩
        have hc : [pNm, pSort, tOk].count pNm = 1 := by simp [hNmNeE.symm, htNeNm]
        rw [hc]; simp [witCbNmObj]
      · subst q; refine ⟨_, hHp_sort, ?_, by decide⟩
        have hc : [pNm, pSort, tOk].count pSort = 1 := by simp [hNmNeE, htNeS]
        rw [hc]; decide
      · subst q; refine ⟨_, hHp_tok, ?_, hTokRc.2⟩
        have hc : [pNm, pSort, tOk].count tOk = 1 := by simp [htNeNm.symm, htNeS.symm]
        rw [hc]; exact hTokRc.1
    · have hM40 : ∀ mx, (lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
          lkExprMapBufFoot pMapBuf 4#64 esM' 96) mx →
          sfLiveExprMapAt (sfuWitSt + 40#64) pMapBuf 4#64 1#64 [pSort, tOk] mx := by
        intro mx hmx; unfold sfLiveExprMapAt; rw [ite_eq_right hM0]
        unfold lkExprMapBufFoot at hmx; rw [ite_eq_right hM0] at hmx
        refine ⟨esM', by rw [hLenM]; rfl, by rw [hLenM]; decide, by rw [hLenM]; decide,
          by rw [hLenM]; decide, hHandlesM.symm, ?_⟩
        rw [hLenM]; simpa [show allocCap (4 * 24) = 96 by decide] using (by fperm hmx :
          (lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
           lkExprMapEntriesMem pMapBuf esM' ⋆
           region (pMapBuf + BitVec.ofNat 64 (4 * 24)) (96 - 4 * 24)) mx)
      have hM64 : ∀ mx, (lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96) mx →
          sfLiveExprMapAt (sfuWitSt + 64#64) pIoBuf 4#64 0#64 [] mx := by
        intro mx hmx; unfold sfLiveExprMapAt; rw [ite_eq_right hI0]
        unfold lkExprMapBufFoot at hmx; rw [ite_eq_right hI0] at hmx
        refine ⟨List.replicate 4 LkExprMapEntryVal.empty, rfl, by decide, by decide, by decide,
          by simp [List.replicate, sfMapSlotHandles, LkExprMapEntryVal.empty], ?_⟩
        simpa [show allocCap (4 * 24) = 96 by decide] using (by fperm hmx :
          (lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
           lkExprMapEntriesMem pIoBuf (List.replicate 4 LkExprMapEntryVal.empty) ⋆
           region (pIoBuf + BitVec.ofNat 64 (4 * 24)) (96 - 4 * 24)) mx)
      have hP160 : ∀ mx, (lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
          lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128) mx →
          sfLiveExprPsetAt (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 [] mx := by
        intro mx hmx; unfold sfLiveExprPsetAt; rw [ite_eq_right hQ0]
        unfold lkExprPsetBufFoot at hmx; rw [ite_eq_right hQ0] at hmx
        refine ⟨List.replicate 4 LkExprPairEntryVal.empty, rfl, by decide, by decide, by decide,
          by simp [List.replicate, sfPsetSlotHandles, LkExprPairEntryVal.empty], ?_⟩
        simpa [show allocCap (4 * 32) = 128 by decide] using (by fperm hmx :
          (lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
           lkExprPsetEntriesMem pPsetBuf (List.replicate 4 LkExprPairEntryVal.empty) ⋆
           region (pPsetBuf + BitVec.ofNat 64 (4 * 32)) (128 - 4 * 32)) mx)
      have hZmap : ∀ mp mx, lkExprMapHdrMem mp 0#64 0#64 0#64 mx →
          sfLiveExprMapAt mp 0#64 0#64 0#64 [] mx := fun _ _ h => by simp [sfLiveExprMapAt, h]
      have hZpset : ∀ sp mx, lkExprPsetHdrMem sp 0#64 0#64 0#64 mx →
          sfLiveExprPsetAt sp 0#64 0#64 0#64 [] mx := fun _ _ h => by simp [sfLiveExprPsetAt, h]
      have t0 := sep_mono hM40 (by fperm hmS :
        ((lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
          lkExprMapBufFoot pMapBuf 4#64 esM' 96) ⋆ _) mS)
      have t1 := sep_mono hM64 (by fperm t0 :
        ((lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96) ⋆ _) mS)
      have t2 := sep_mono hP160 (by fperm t1 :
        ((lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
          lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128) ⋆ _) mS)
      have t3 := sep_mono (hZmap (sfuWitSt + 88#64)) (by fperm t2 :
        (lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆ _) mS)
      have t4 := sep_mono (hZmap (sfuWitSt + 112#64)) (by fperm t3 :
        (lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆ _) mS)
      have t5 := sep_mono (hZmap (sfuWitSt + 136#64)) (by fperm t4 :
        (lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆ _) mS)
      have t6 := sep_mono (hZpset (sfuWitSt + 184#64)) (by fperm t5 :
        (lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆ _) mS)
      simp only [lkHeapObjsMem]; fperm t6
  have hUnf : ((cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
      lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
      lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)) ⋆
     (LkLiveHeapExtCore sfuWitRt H_post ⋆ witPopOuterFrame)) mPost := by
    dsimp only [witIndBaseTail, witPopOuterFrame, sfuWitEmptyMap, sfuWitEmptyPset,
      SfMapState.mem, SfPsetState.mem, lkExprMapBufFoot, lkExprPsetBufFoot] at hCore ⊢
    simp only [↓reduceIte, sep_emp] at hCore
    unfold lkNameGenMem at hCore; unfold sfNameGenMem; fperm hCore
  have t := sep_mono hStLive hUnf
  fperm t

private theorem witPop_postCheck_livePrivOwn
    {pStr pNm pSort pMapBuf pIoBuf pPsetBuf tOk : BitVec 64}
    {oT : LkHeapObj} {H_post : LkHeapMap} {esM' : List LkExprMapEntryVal} {mPost : Mem 64}
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hHp_nm : H_post pNm = some (witCbNmObj pStr))
    (hHp_sort : H_post pSort = some { witCbSort0Obj with hdr := lkIncRcN witCbSort0Obj.hdr 1 })
    (hHp_tok : H_post tOk = some { oT with hdr := lkIncRcN oT.hdr 1 })
    (hLenM : esM'.length = 4) (hHandlesM : sfMapSlotHandles esM' = [pSort, tOk])
    (hmPost : (LkTwoZoneExtInv sfuWitRt H_post LkPersistMap.empty
        (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      witIndBaseTail pNm) mPost) :
    sfTcStateLivePrivOwn sfuWitRt H_post sfuWitSt mPost := by
  obtain ⟨hMapNeIo, hMapNePs, hIoNePs⟩ := witPop_3buf_disj hM0 hI0 hQ0 hLenM (by fperm hmPost)
  rcases sep_pure_l.mp (by fperm hmPost :
    (LkTwoZoneExtInv sfuWitRt H_post LkPersistMap.empty (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
       lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
       lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
       lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
       witIndBaseTail pNm)) mPost) with ⟨_, hmC⟩
  obtain ⟨wP, hmwP⟩ := lkZoneCore_unpack (by fperm hmC :
    (LkZoneCoreInv sfuWitRt H_post [] LkHeapMap.empty 0
      (witIndExt0 pMapBuf pIoBuf pPsetBuf) 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆
      (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
       lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
       lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
       lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
       witIndBaseTail pNm))) mPost)
  have hMhP : (MultiHeapInv sfuWitRt wP.regs wP.live ⋆
      (lkRtMetaMem sfuWitRt wP.rm ⋆ lkDelStackMem wP.rm [] wP.dsRest wP.dsCapBytes ⋆
       lkHeapObjsMem H_post wP.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆
       (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
        cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
        cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
        lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
        lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
        lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
        lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
        lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
        lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
        lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
        witIndBaseTail pNm))) mPost := by
    dsimp only [LkZoneCoreData.mem] at hmwP; fperm hmwP
  have hmPostU := hmPost
  dsimp only [witIndBaseTail, sfuWitEmptyMap, sfuWitEmptyPset,
    SfMapState.mem, SfPsetState.mem] at hmPostU
  refine ⟨wP.regs, wP.live, _, hMhP, ?_, ?_, ?_⟩
  · intro off hoff es c Rm hmM hes
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl
    · have he : es = pMapBuf := sfCell64_agree
        (by fperm hmM : (cell64 (sfuWitSt + 40#64) es ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 40#64) pMapBuf ⋆ _) mPost)
      have hc : c = 4#64 := sfCell64_agree
        (by fperm hmM : (cell64 (sfuWitSt + 40#64 + 8#64) c ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 40#64 + 8#64) 4#64 ⋆ _) mPost)
      subst es c
      have hl : witIndExt0 pMapBuf pIoBuf pPsetBuf pMapBuf = some 96 := by
        simp [witIndExt0, AllocMap.insert, hMapNeIo, hMapNePs]
      rw [show allocCap ((4#64 : BitVec 64).toNat * 24) = 96 by decide]
      exact wP.extra pMapBuf 96 hl
    · have he : es = pIoBuf := sfCell64_agree
        (by fperm hmM : (cell64 (sfuWitSt + 64#64) es ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 64#64) pIoBuf ⋆ _) mPost)
      have hc : c = 4#64 := sfCell64_agree
        (by fperm hmM : (cell64 (sfuWitSt + 64#64 + 8#64) c ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 64#64 + 8#64) 4#64 ⋆ _) mPost)
      subst es c
      have hl : witIndExt0 pMapBuf pIoBuf pPsetBuf pIoBuf = some 96 := by
        simp [witIndExt0, AllocMap.insert, hIoNePs]
      rw [show allocCap ((4#64 : BitVec 64).toNat * 24) = 96 by decide]
      exact wP.extra pIoBuf 96 hl
    · exact absurd (sfCell64_agree (by fperm hmM : (cell64 (sfuWitSt + 88#64) es ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU)) hes
    · exact absurd (sfCell64_agree (by fperm hmM : (cell64 (sfuWitSt + 112#64) es ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU)) hes
    · exact absurd (sfCell64_agree (by fperm hmM : (cell64 (sfuWitSt + 136#64) es ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU)) hes
  · intro off hoff es c Rs hmS hes
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl
    · have he : es = pPsetBuf := sfCell64_agree
        (by fperm hmS : (cell64 (sfuWitSt + 160#64) es ⋆ _) mPost)
        (by unfold lkExprPsetHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 160#64) pPsetBuf ⋆ _) mPost)
      have hc : c = 4#64 := sfCell64_agree
        (by fperm hmS : (cell64 (sfuWitSt + 160#64 + 8#64) c ⋆ _) mPost)
        (by unfold lkExprPsetHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 160#64 + 8#64) 4#64 ⋆ _) mPost)
      subst es c
      have hl : witIndExt0 pMapBuf pIoBuf pPsetBuf pPsetBuf = some 128 := by
        simp [witIndExt0, AllocMap.insert]
      rw [show allocCap ((4#64 : BitVec 64).toNat * 32) = 128 by decide]
      exact wP.extra pPsetBuf 128 hl
    · exact absurd (sfCell64_agree (by fperm hmS : (cell64 (sfuWitSt + 184#64) es ⋆ _) mPost)
        (by unfold lkExprPsetHdrMem at hmPostU; fperm hmPostU)) hes
  · intro ngP Rng hs0 hs1 hs2 hs3 hs4 hp0 hp1 hNg h0 h1 h2 h3 h4 h5 h6
    dsimp only; intro p _ hr hHpN _
    exfalso
    have hNgEq : ngP = pNm := sfCell64_agree hNg
      (by unfold lkNameGenMem at hmPostU; fperm hmPostU)
    subst ngP
    have h0Eq : hs0 = [pSort, tOk] := by
      rcases h0 with ⟨es, c, l, R, hHdr, hBr⟩
      have he : es = pMapBuf := sfCell64_agree
        (by unfold lkExprMapHdrMem at hHdr; fperm hHdr : (cell64 (sfuWitSt + 40#64) es ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 40#64) pMapBuf ⋆ _) mPost)
      have hc : c = 4#64 := sfCell64_agree
        (by unfold lkExprMapHdrMem at hHdr; fperm hHdr :
          (cell64 (sfuWitSt + 40#64 + 8#64) c ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 40#64 + 8#64) 4#64 ⋆ _) mPost)
      subst es c; rw [ite_eq_right hM0] at hBr
      rcases hBr with ⟨sls, R2, hslLen, hmSls, rfl⟩
      obtain ⟨R2p, hR2p⟩ : ∃ R2p, (lkExprMapEntriesMem pMapBuf esM' ⋆ R2p) mPost := by
        have h1 := hmPostU; unfold lkExprMapBufFoot at h1; rw [ite_eq_right hM0] at h1
        framecalc using h1
      have hslEq : sls = esM' := witPop_map_agree (by rw [← hslLen, hLenM]; rfl) hmSls hR2p
      rw [hslEq, hHandlesM]
    have h1Eq : hs1 = [] := by
      rcases h1 with ⟨es, c, l, R, hHdr, hBr⟩
      have he : es = pIoBuf := sfCell64_agree
        (by unfold lkExprMapHdrMem at hHdr; fperm hHdr : (cell64 (sfuWitSt + 64#64) es ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 64#64) pIoBuf ⋆ _) mPost)
      have hc : c = 4#64 := sfCell64_agree
        (by unfold lkExprMapHdrMem at hHdr; fperm hHdr :
          (cell64 (sfuWitSt + 64#64 + 8#64) c ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 64#64 + 8#64) 4#64 ⋆ _) mPost)
      subst es c; rw [ite_eq_right hI0] at hBr
      rcases hBr with ⟨sls, R2, hslLen, hmSls, rfl⟩
      obtain ⟨R2p, hR2p⟩ : ∃ R2p,
          (lkExprMapEntriesMem pIoBuf (List.replicate 4 LkExprMapEntryVal.empty) ⋆ R2p) mPost := by
        have h1 := hmPostU; unfold lkExprMapBufFoot at h1; rw [ite_eq_right hI0] at h1
        framecalc using h1
      have hslEq : sls = List.replicate 4 LkExprMapEntryVal.empty :=
        witPop_map_agree (by rw [← hslLen]; rfl) hmSls hR2p
      rw [hslEq]; simp [List.replicate, sfMapSlotHandles, LkExprMapEntryVal.empty]
    have h2Eq : hs2 = [] := by
      rcases h2 with ⟨es, _, _, _, hHdr, hBr⟩
      have he : es = 0#64 := sfCell64_agree
        (by unfold lkExprMapHdrMem at hHdr; fperm hHdr : (cell64 (sfuWitSt + 88#64) es ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU)
      subst es; simpa using hBr
    have h3Eq : hs3 = [] := by
      rcases h3 with ⟨es, _, _, _, hHdr, hBr⟩
      have he : es = 0#64 := sfCell64_agree
        (by unfold lkExprMapHdrMem at hHdr; fperm hHdr : (cell64 (sfuWitSt + 112#64) es ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU)
      subst es; simpa using hBr
    have h4Eq : hs4 = [] := by
      rcases h4 with ⟨es, _, _, _, hHdr, hBr⟩
      have he : es = 0#64 := sfCell64_agree
        (by unfold lkExprMapHdrMem at hHdr; fperm hHdr : (cell64 (sfuWitSt + 136#64) es ⋆ _) mPost)
        (by unfold lkExprMapHdrMem at hmPostU; fperm hmPostU)
      subst es; simpa using hBr
    have h5Eq : hp0 = [] := by
      rcases h5 with ⟨es, c, l, R, hHdr, hBr⟩
      have he : es = pPsetBuf := sfCell64_agree
        (by unfold lkExprPsetHdrMem at hHdr; fperm hHdr :
          (cell64 (sfuWitSt + 160#64) es ⋆ _) mPost)
        (by unfold lkExprPsetHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 160#64) pPsetBuf ⋆ _) mPost)
      have hc : c = 4#64 := sfCell64_agree
        (by unfold lkExprPsetHdrMem at hHdr; fperm hHdr :
          (cell64 (sfuWitSt + 160#64 + 8#64) c ⋆ _) mPost)
        (by unfold lkExprPsetHdrMem at hmPostU; fperm hmPostU :
          (cell64 (sfuWitSt + 160#64 + 8#64) 4#64 ⋆ _) mPost)
      subst es c; rw [ite_eq_right hQ0] at hBr
      rcases hBr with ⟨sls, R2, hslLen, hmSls, rfl⟩
      obtain ⟨R2p, hR2p⟩ : ∃ R2p,
          (lkExprPsetEntriesMem pPsetBuf (List.replicate 4 LkExprPairEntryVal.empty) ⋆ R2p)
            mPost := by
        have h1 := hmPostU; unfold lkExprPsetBufFoot at h1; rw [ite_eq_right hQ0] at h1
        framecalc using h1
      have hslEq : sls = List.replicate 4 LkExprPairEntryVal.empty :=
        witPop_pset_agree (by rw [← hslLen]; rfl) hmSls hR2p
      rw [hslEq]; simp [List.replicate, sfPsetSlotHandles, LkExprPairEntryVal.empty]
    have h6Eq : hp1 = [] := by
      rcases h6 with ⟨es, _, _, _, hHdr, hBr⟩
      have he : es = 0#64 := sfCell64_agree
        (by unfold lkExprPsetHdrMem at hHdr; fperm hHdr :
          (cell64 (sfuWitSt + 184#64) es ⋆ _) mPost)
        (by unfold lkExprPsetHdrMem at hmPostU; fperm hmPostU)
      subst es; simpa using hBr
    rw [h0Eq, h1Eq, h2Eq, h3Eq, h4Eq, h5Eq, h6Eq] at hr
    have hAllInH : ∀ x, SfNonHReach H_post mPost [pNm, pSort, tOk] x → H_post x ≠ none := by
      intro x hx
      induction hx with
      | root hmem _ _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · rw [hHp_nm]; simp
        · rw [hHp_sort]; simp
        · rw [hHp_tok]; simp
      | child _ hNone _ _ _ _ _ _ ih => exact absurd hNone ih
    exact hAllInH p hr hHpN

private theorem witPop_postCheck_destroyTrue
    {pStr pNm pSort pMapBuf pIoBuf pPsetBuf tOk : BitVec 64} {kh : BitVec 32} {dst : Nat}
    {oT : LkHeapObj} {H_post : LkHeapMap} {esM' : List LkExprMapEntryVal} {mPost : Mem 64}
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hNmNeE : pNm ≠ pSort) (htNeNm : tOk ≠ pNm) (htNeS : tOk ≠ pSort)
    (hHp_nm : H_post pNm = some (witCbNmObj pStr))
    (hHp_sort : H_post pSort = some { witCbSort0Obj with hdr := lkIncRcN witCbSort0Obj.hdr 1 })
    (hHp_tok : H_post tOk = some { oT with hdr := lkIncRcN oT.hdr 1 })
    (hTokRc : 1 < (lkIncRcN oT.hdr 1).rc.toNat ∧ (lkIncRcN oT.hdr 1).rc.toNat < 2 ^ 31)
    (hdstLt : dst < 4)
    (hesM : esM' = (List.replicate 4 LkExprMapEntryVal.empty).set dst ⟨pSort, tOk, kh, 1#32⟩)
    (hmPost : (LkTwoZoneExtInv sfuWitRt H_post LkPersistMap.empty
        (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      witIndBaseTail pNm) mPost) :
    sfTcStateDestroyGenSpec (sfuWitSt, ()) mPost (fun () _ => True) (fun _ _ _ _ => False) := by
  have hLenM : esM'.length = 4 := by rw [hesM, List.length_set, List.length_replicate]
  obtain ⟨hMapNeIo, hMapNePs, hIoNePs⟩ := witPop_3buf_disj hM0 hI0 hQ0 hLenM (by fperm hmPost)
  let ext0 := witIndExt0 pMapBuf pIoBuf pPsetBuf
  have hmU : (LkTwoZoneExtInv sfuWitRt H_post LkPersistMap.empty ext0 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
      lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
      lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame) mPost := by
    dsimp only [witIndBaseTail, witPopOuterFrame, sfuWitEmptyMap, sfuWitEmptyPset,
      SfMapState.mem, SfPsetState.mem, lkExprMapBufFoot, lkExprPsetBufFoot] at hmPost ⊢
    simp only [↓reduceIte, sep_emp] at hmPost
    unfold lkNameGenMem at hmPost; unfold sfNameGenMem; fperm hmPost
  dsimp only [sfTcStateDestroyGenSpec]
  refine ⟨sfuWitRt, _, by fperm hmU, ?_⟩
  -- 1. `lk_ngen_destroy` on shared `pNm` (`rc = 2 → 1`)
  refine ⟨pNm, 0#64, _, by fperm hmU, fun mNg hmNg => ?_⟩
  have hNmGt : 1 < (witCbNmObj pStr).hdr.rc.toNat := by simp [witCbNmObj]
  have hNmLt : (witCbNmObj pStr).hdr.rc.toNat < 2 ^ 31 := by simp [witCbNmObj]
  refine witPop_nonFree_dec hHp_nm hNmGt hNmLt (by fperm hmNg) fun m1 hm1 => ?_
  let H1 := H_post.insert pNm { witCbNmObj pStr with hdr := lkDecRc1 (witCbNmObj pStr).hdr }
  have hH1_sort : H1 pSort =
      some { witCbSort0Obj with hdr := lkIncRcN witCbSort0Obj.hdr 1 } := by
    simp [H1, LkHeapMap.insert, Ne.symm hNmNeE, hHp_sort]
  have hH1_tok : H1 tOk = some { oT with hdr := lkIncRcN oT.hdr 1 } := by
    simp [H1, LkHeapMap.insert, htNeNm, hHp_tok]
  -- 2. `lk_expr_map_destroy` on populated `sfuWitSt + 40#64` (`esM'`, `len = 1`)
  let Rest40 : Mem 64 → Prop :=
    region (pMapBuf + BitVec.ofNat 64 (4 * 24)) (96 - 4 * 24) ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
    lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
    lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
    lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
    lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame
  refine ⟨pMapBuf, 4#64, 1#64, LkTwoZoneExtInv sfuWitRt H1 LkPersistMap.empty ext0 ⋆ Rest40, ?_⟩
  rw [ite_eq_right hM0]
  have hm1M : (lkExprMapEntriesMem pMapBuf esM' ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
      (LkTwoZoneExtInv sfuWitRt H1 LkPersistMap.empty ext0 ⋆ Rest40)) m1 := by
    have hBf : lkExprMapBufFoot pMapBuf 4#64 esM' 96 =
        (lkExprMapEntriesMem pMapBuf esM' ⋆
         region (pMapBuf + BitVec.ofNat 64 (4 * 24)) (96 - 4 * 24)) := by
      funext x; unfold lkExprMapBufFoot; rw [ite_eq_right hM0]; rfl
    rw [hBf] at hm1; dsimp only [Rest40]; fperm hm1
  let oSortDec : LkHeapObj :=
    { witCbSort0Obj with hdr := lkDecRc1 (lkIncRcN witCbSort0Obj.hdr 1) }
  let oTokDec : LkHeapObj := { oT with hdr := lkDecRc1 (lkIncRcN oT.hdr 1) }
  let H2m := (H1.insert pSort oSortDec).insert tOk oTokDec
  have hCl40 : sfExprMapClearSlotsGenSpec sfuWitRt pMapBuf
      (lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64) [] esM' m1
      (fun m2 => (LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty ext0 ⋆
        lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
        lkExprMapEntriesMem pMapBuf (List.replicate 4 LkExprMapEntryVal.empty) ⋆ Rest40) m2) := by
    rw [hesM] at hm1M ⊢
    have hts : 1 < (lkIncRcN witCbSort0Obj.hdr 1).rc.toNat := by decide
    have hts31 : (lkIncRcN witCbSort0Obj.hdr 1).rc.toNat < 2 ^ 31 := by decide
    match dst, hdstLt with
    | 0, _ =>
      exact witPop_clearSlots_oneUsed (done := []) (Ne.symm htNeS) hH1_sort hH1_tok
        hts hts31 hTokRc.1 hTokRc.2 (by simp [LkExprMapEntryVal.empty])
        (by fperm hm1M) (fun _ h => by fperm h)
    | 1, _ =>
      dsimp only [List.replicate, List.set, sfExprMapClearSlotsGenSpec]
      rw [ite_eq_right (by decide : LkExprMapEntryVal.empty.state ≠ 1#32)]
      exact witPop_clearSlots_oneUsed (done := [LkExprMapEntryVal.empty]) (Ne.symm htNeS)
        hH1_sort hH1_tok hts hts31 hTokRc.1 hTokRc.2 (by simp [LkExprMapEntryVal.empty])
        (by simpa [List.replicate] using (by fperm hm1M))
        (fun _ h => by fperm h)
    | 2, _ =>
      dsimp only [List.replicate, List.set, sfExprMapClearSlotsGenSpec]
      rw [ite_eq_right (by decide : LkExprMapEntryVal.empty.state ≠ 1#32)]
      rw [ite_eq_right (by decide : LkExprMapEntryVal.empty.state ≠ 1#32)]
      exact witPop_clearSlots_oneUsed
        (done := [LkExprMapEntryVal.empty, LkExprMapEntryVal.empty]) (Ne.symm htNeS)
        hH1_sort hH1_tok hts hts31 hTokRc.1 hTokRc.2 (by simp [LkExprMapEntryVal.empty])
        (by simpa [List.replicate] using (by fperm hm1M))
        (fun _ h => by fperm h)
    | 3, _ =>
      dsimp only [List.replicate, List.set, sfExprMapClearSlotsGenSpec]
      rw [ite_eq_right (by decide : LkExprMapEntryVal.empty.state ≠ 1#32)]
      rw [ite_eq_right (by decide : LkExprMapEntryVal.empty.state ≠ 1#32)]
      rw [ite_eq_right (by decide : LkExprMapEntryVal.empty.state ≠ 1#32)]
      exact witPop_clearSlots_oneUsed
        (done := [LkExprMapEntryVal.empty, LkExprMapEntryVal.empty, LkExprMapEntryVal.empty])
        (Ne.symm htNeS) hH1_sort hH1_tok hts hts31 hTokRc.1 hTokRc.2
        (by simp) (by simpa [List.replicate] using (by fperm hm1M))
        (fun _ h => by fperm h)
  refine ⟨esM', by rw [hLenM]; rfl, by rw [hLenM]; decide, hm1M,
    sfExprMapClearSlotsGenSpec_mono _ _ _ _ _ _ _ _ (fun m2 hm2 => ?_) hCl40⟩
  refine ⟨_, by fperm hm2, fun m2b hm2b => ?_⟩
  let Rest40b : Mem 64 → Prop :=
    lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
    lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
    lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
    lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
    lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame
  have hm2Reg : (LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty ext0 ⋆ region pMapBuf 96 ⋆
      Rest40b) m2b := by
    have h0 : (region (pMapBuf + BitVec.ofNat 64 (4 * 24)) (96 - 4 * 24) ⋆
        (lkExprMapEntriesMem pMapBuf (List.replicate 4 LkExprMapEntryVal.empty) ⋆
         (LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty ext0 ⋆ Rest40b))) m2b := by
      dsimp only [Rest40, Rest40b] at hm2b ⊢; fperm hm2b
    have h0' := sep_mono (fun _ hx => (congrFun region_zero _).mp hx) h0
    rw [emp_sep] at h0'
    have h1 := sep_mono (fun _ hx => witPop_map4_region96 hx) h0'
    fperm h1
  have hExtMap : ext0 pMapBuf = some 96 := by
    simp [ext0, witIndExt0, AllocMap.insert, hMapNeIo, hMapNePs]
  have hFrAfterMap : LkExtFramed (ext0.erase pMapBuf) Rest40b := by
    intro q c hq mF hmF
    by_cases hqm : q = pMapBuf
    · subst q; simp [AllocMap.erase] at hq
    · simp only [AllocMap.erase, hqm, ↓reduceIte, ext0, witIndExt0] at hq
      by_cases hqp : q = pPsetBuf
      · subst q; dsimp only [Rest40b] at hmF; unfold lkExprPsetBufFoot at hmF
        rw [ite_eq_right hQ0] at hmF
        exact sep_mem_of_left (by fperm hmF :
          (lkExprPsetEntriesMem pPsetBuf (List.replicate 4 LkExprPairEntryVal.empty) ⋆ _) mF)
          fun _ => witPop_pset_entries_mem_base
      · simp only [AllocMap.insert, hqp, ↓reduceIte] at hq
        by_cases hqi : q = pIoBuf
        · subst q; dsimp only [Rest40b] at hmF; unfold lkExprMapBufFoot at hmF
          rw [ite_eq_right hI0] at hmF
          exact sep_mem_of_left (by fperm hmF :
            (lkExprMapEntriesMem pIoBuf (List.replicate 4 LkExprMapEntryVal.empty) ⋆ _) mF)
            fun _ => witPop_map_entries_mem_base
        · simp [hqi, hqm, AllocMap.empty] at hq
  refine lkTwoZoneExt_free_buf hM0 (by decide) hExtMap hFrAfterMap hm2Reg fun m3 hm3 => ?_
  refine ⟨_, by dsimp only [Rest40b] at hm3; fperm hm3, fun m3b hm3b => ?_⟩
  -- 3. `lk_expr_map_destroy` on `sfuWitSt + 64#64` (`pIoBuf`, 4 empty slots)
  refine ⟨pIoBuf, 4#64, 0#64,
    LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty (ext0.erase pMapBuf) ⋆
    region (pIoBuf + BitVec.ofNat 64 (4 * 24)) (96 - 4 * 24) ⋆
    lkExprMapHdrMem (sfuWitSt + 40#64) 0#64 0#64 0#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
    lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
    lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame, ?_⟩
  rw [ite_eq_right hI0]
  refine ⟨List.replicate 4 LkExprMapEntryVal.empty, rfl, by decide, by
    have hBf : lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 =
        (lkExprMapEntriesMem pIoBuf (List.replicate 4 LkExprMapEntryVal.empty) ⋆
         region (pIoBuf + BitVec.ofNat 64 (4 * 24)) (96 - 4 * 24)) := by
      funext x; unfold lkExprMapBufFoot; rw [ite_eq_right hI0]; rfl
    rw [hBf] at hm3b; fperm hm3b,
    witPop_clearSlots_empty4 ⟨_, by fperm hm3b, fun m4 hm4 => ?_⟩⟩
  let Rest64b : Mem 64 → Prop :=
    lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 40#64) 0#64 0#64 0#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
    lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
    lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame
  have hm4Reg : (LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty (ext0.erase pMapBuf) ⋆
      region pIoBuf 96 ⋆ Rest64b) m4 := by
    unfold lkExprMapBufFoot at hm4; rw [ite_eq_right hI0] at hm4
    have h0 : (region (pIoBuf + BitVec.ofNat 64 (4 * 24)) (96 - 4 * 24) ⋆
        (lkExprMapEntriesMem pIoBuf (List.replicate 4 LkExprMapEntryVal.empty) ⋆
         (LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty (ext0.erase pMapBuf) ⋆ Rest64b))) m4 := by
      dsimp only [Rest64b]; fperm hm4
    have h0' := sep_mono (fun _ hx => (congrFun region_zero _).mp hx) h0
    rw [emp_sep] at h0'
    have h1 := sep_mono (fun _ hx => witPop_map4_region96 hx) h0'
    fperm h1
  have hExtIo : (ext0.erase pMapBuf) pIoBuf = some 96 := by
    simp [AllocMap.erase, Ne.symm hMapNeIo, ext0, witIndExt0, AllocMap.insert, hIoNePs]
  have hFrAfterIo : LkExtFramed ((ext0.erase pMapBuf).erase pIoBuf) Rest64b := by
    intro q c hq mF hmF
    by_cases hqi : q = pIoBuf
    · subst q; simp [AllocMap.erase] at hq
    · by_cases hqm : q = pMapBuf
      · subst q; simp [AllocMap.erase] at hq
      · by_cases hqp : q = pPsetBuf
        · subst q; dsimp only [Rest64b] at hmF; unfold lkExprPsetBufFoot at hmF
          rw [ite_eq_right hQ0] at hmF
          exact sep_mem_of_left (by fperm hmF :
            (lkExprPsetEntriesMem pPsetBuf (List.replicate 4 LkExprPairEntryVal.empty) ⋆ _) mF)
            fun _ => witPop_pset_entries_mem_base
        · simp [AllocMap.erase, hqi, hqm, ext0, witIndExt0, AllocMap.insert, hqp,
            AllocMap.empty] at hq
  refine lkTwoZoneExt_free_buf hI0 (by decide) hExtIo hFrAfterIo hm4Reg fun m5 hm5 => ?_
  refine ⟨_, by dsimp only [Rest64b] at hm5; fperm hm5, fun m5b hm5b => ?_⟩
  -- 4-6. Empty maps at `88`, `112`, `136`
  refine ⟨0#64, 0#64, 0#64,
    LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty ((ext0.erase pMapBuf).erase pIoBuf) ⋆
    lkExprMapHdrMem (sfuWitSt + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 40#64) 0#64 0#64 0#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
    lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
    lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame, ?_⟩
  simp only [↓reduceIte]; refine ⟨by fperm hm5b, fun m6 hm6 => ?_⟩
  refine ⟨0#64, 0#64, 0#64,
    LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty ((ext0.erase pMapBuf).erase pIoBuf) ⋆
    lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 40#64) 0#64 0#64 0#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
    lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
    lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame, ?_⟩
  simp only [↓reduceIte]; refine ⟨by fperm hm6, fun m7 hm7 => ?_⟩
  refine ⟨0#64, 0#64, 0#64,
    LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty ((ext0.erase pMapBuf).erase pIoBuf) ⋆
    lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 40#64) 0#64 0#64 0#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
    lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
    lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame, ?_⟩
  simp only [↓reduceIte]; refine ⟨by fperm hm7, fun m8 hm8 => ?_⟩
  -- 7. `lk_expr_pset_destroy` on `160#64` (`pPsetBuf`, 4 empty slots)
  refine ⟨pPsetBuf, 4#64, 0#64,
    LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty ((ext0.erase pMapBuf).erase pIoBuf) ⋆
    region (pPsetBuf + BitVec.ofNat 64 (4 * 32)) (128 - 4 * 32) ⋆
    lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 40#64) 0#64 0#64 0#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame, ?_⟩
  rw [ite_eq_right hQ0]
  refine ⟨List.replicate 4 LkExprPairEntryVal.empty, rfl, by decide, by
    have hBf : lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 =
        (lkExprPsetEntriesMem pPsetBuf (List.replicate 4 LkExprPairEntryVal.empty) ⋆
         region (pPsetBuf + BitVec.ofNat 64 (4 * 32)) (128 - 4 * 32)) := by
      funext x; unfold lkExprPsetBufFoot; rw [ite_eq_right hQ0]; rfl
    rw [hBf] at hm8; fperm hm8,
    witPop_pset_clearSlots_empty4 ⟨_, by fperm hm8, fun m9 hm9 => ?_⟩⟩
  let Rest160b : Mem 64 → Prop :=
    lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 40#64) 0#64 0#64 0#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    lkExprPsetHdrMem (sfuWitSt + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame
  have hm9Reg : (LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty
      ((ext0.erase pMapBuf).erase pIoBuf) ⋆ region pPsetBuf 128 ⋆ Rest160b) m9 := by
    unfold lkExprPsetBufFoot at hm9; rw [ite_eq_right hQ0] at hm9
    have h0 : (region (pPsetBuf + BitVec.ofNat 64 (4 * 32)) (128 - 4 * 32) ⋆
        (lkExprPsetEntriesMem pPsetBuf (List.replicate 4 LkExprPairEntryVal.empty) ⋆
         (LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty ((ext0.erase pMapBuf).erase pIoBuf) ⋆
          Rest160b))) m9 := by dsimp only [Rest160b]; fperm hm9
    have h0' := sep_mono (fun _ hx => (congrFun region_zero _).mp hx) h0
    rw [emp_sep] at h0'
    have h1 := sep_mono (fun _ hx => witPop_pset4_region128 hx) h0'
    fperm h1
  have hExtPs : ((ext0.erase pMapBuf).erase pIoBuf) pPsetBuf = some 128 := by
    simp [AllocMap.erase, Ne.symm hIoNePs, Ne.symm hMapNePs, ext0, witIndExt0]
  have hFrEmpty : LkExtFramed (((ext0.erase pMapBuf).erase pIoBuf).erase pPsetBuf) Rest160b := by
    intro q c hq _ _
    by_cases hqp : q = pPsetBuf
    · subst q; simp [AllocMap.erase] at hq
    · by_cases hqi : q = pIoBuf
      · subst q; simp [AllocMap.erase] at hq
      · by_cases hqm : q = pMapBuf
        · subst q; simp [AllocMap.erase] at hq
        · simp [AllocMap.erase, hqp, hqi, hqm, ext0, witIndExt0, AllocMap.insert,
            AllocMap.empty] at hq
  refine lkTwoZoneExt_free_buf hQ0 (by decide) hExtPs hFrEmpty hm9Reg fun m10 hm10 => ?_
  refine ⟨_, by dsimp only [Rest160b] at hm10; fperm hm10, fun m10b hm10b => ?_⟩
  -- 8. Empty pset at `184#64` + zero `st+16` & `st+208`
  refine ⟨0#64, 0#64, 0#64,
    LkTwoZoneExtInv sfuWitRt H2m LkPersistMap.empty (((ext0.erase pMapBuf).erase pIoBuf).erase
      pPsetBuf) ⋆
    lkExprPsetHdrMem (sfuWitSt + 160#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 136#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (sfuWitSt + 40#64) 0#64 0#64 0#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ sfNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ witPopOuterFrame, ?_⟩
  simp only [↓reduceIte]; refine ⟨by fperm hm10b, fun m11 hm11 => ?_⟩
  exact ⟨sfuWitEnvP, lkTcEnvVerTag sfuWitEnvP 0#64, _, by fperm hm11, fun _ _ => trivial⟩

private theorem witPop_extFr_3buf {pNm pMapBuf pIoBuf pPsetBuf : BitVec 64}
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    {lenM lenI lenP : BitVec 64} {leW : BitVec 32}
    {esM esI : List LkExprMapEntryVal} {esP : List LkExprPairEntryVal}
    (hLM : esM.length = 4) (hLI : esI.length = 4) (hLP : esP.length = 4) :
    LkExtFramed (witIndExt0 pMapBuf pIoBuf pPsetBuf)
      (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 leW 0#32 ⋆
       lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 lenM ⋆
       lkExprMapBufFoot pMapBuf 4#64 esM 96 ⋆
       lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 lenI ⋆
       lkExprMapBufFoot pIoBuf 4#64 esI 96 ⋆
       lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 lenP ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 esP 128 ⋆ witIndBaseTail pNm) := by
  intro q c hq mF hmF
  by_cases hqp : q = pPsetBuf
  · subst q; unfold lkExprPsetBufFoot at hmF; rw [ite_eq_right hQ0] at hmF
    cases esP with
    | nil => cases hLP
    | cons _ _ =>
      exact sep_mem_of_left (by fperm hmF : (lkExprPsetEntriesMem pPsetBuf _ ⋆ _) mF)
        fun _ => witPop_pset_entries_mem_base
  · simp only [witIndExt0, AllocMap.insert, hqp, ↓reduceIte] at hq
    by_cases hqi : q = pIoBuf
    · subst q; unfold lkExprMapBufFoot at hmF; rw [ite_eq_right hI0] at hmF
      cases esI with
      | nil => cases hLI
      | cons _ _ =>
        exact sep_mem_of_left (by fperm hmF : (lkExprMapEntriesMem pIoBuf _ ⋆ _) mF)
          fun _ => witPop_map_entries_mem_base
    · simp only [hqi, ↓reduceIte] at hq
      by_cases hqm : q = pMapBuf
      · subst q; unfold lkExprMapBufFoot at hmF; rw [ite_eq_right hM0] at hmF
        cases esM with
        | nil => cases hLM
        | cons _ _ =>
          exact sep_mem_of_left (by fperm hmF : (lkExprMapEntriesMem pMapBuf _ ⋆ _) mF)
            fun _ => witPop_map_entries_mem_base
      · simp [hqm, AllocMap.empty] at hq

private theorem witPop_post_u64_clean {rt st envP envVer hooks mrd fuel tc : BitVec 64}
    {le safety : BitVec 32} {cap : Nat} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {mE : Mem 64} {r : BitVec 64} {Q : Post [i64]}
    (htc0 : tc ≠ 0#64) (h120 : 120 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hext : ext tc = some cap)
    (hFr : LkExtFramed (ext.erase tc)
      (cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkSfCtxMem sfCbWitCtx st hooks mrd fuel le 0#32 ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd (fuel - 1#64)
        0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
      region (tc + 120#64) (cap - 120) ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfCtxMem sfCbWitCtx st hooks mrd fuel le 0#32 ⋆ F) mE)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.erase tc) ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfCtxMem sfCbWitCtx st hooks mrd fuel le 0#32 ⋆ F) m' → Q (r, ()) m') :
    lkSfIndPostU64Spec sfCbFreeTcSpec sfCbWitCtx tc r mE Q := by
  dsimp only [lkSfIndPostU64Spec, lkCps]
  refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  exact sfCb_free_tc_twoZoneExt_safeDiag (rt := rt) (st := st)
    (F := cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfCtxMem sfCbWitCtx st hooks mrd fuel le 0#32 ⋆ F)
    htc0 h120 hfit hext
    (fun q c hq mF hmF => hFr q c hq mF (by fperm hmF)) (sfDiagDropSafe_zero H)
    (by fperm hm) fun m' _ hm' => hQ m' (by fperm hm')

private theorem witPop_post_u64_err {rt st envP envVer hooks mrd fuel tc dn : BitVec 64}
    {errC safety : BitVec 32} {cap : Nat} {H0 H' : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {mE : Mem 64} {Q : Post [i64]}
    (htc0 : tc ≠ 0#64) (h120 : 120 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (herr : errC ≠ 0#32) (hext : ext tc = some cap)
    (hdn : (dn = 0#64 ∨ isTaggedScalar dn = true) ∨
      (∃ oU, H0 dn = some oU ∧ H' = H0.incAtN dn 1 ∧
        0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100))
    (hFr : ∀ leW, LkExtFramed (ext.erase tc)
      (cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkSfCtxMem sfCbWitCtx st hooks mrd fuel leW 0#32 ⋆ F))
    (hm : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd (fuel - 1#64)
        errC 0#32 0#64 0#64 dn hooks 134217728#64 ⋆
      region (tc + 120#64) (cap - 120) ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfCtxMem sfCbWitCtx st hooks mrd fuel 0#32 0#32 ⋆ F) mE)
    (hQ : ∀ m', Q (0#64, ()) m') :
    lkSfIndPostU64Spec sfCbFreeTcSpec sfCbWitCtx tc 0#64 mE Q := by
  dsimp only [lkSfIndPostU64Spec, lkCps]
  refine ⟨errC, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
  rw [ite_eq_left herr]
  refine ⟨0#32, _, by unfold lkSfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_left (Or.inr rfl)]
  intro m1 hm1
  have hm1' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd (fuel - 1#64)
        errC 0#32 0#64 0#64 dn hooks 134217728#64 ⋆
      region (tc + 120#64) (cap - 120) ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfCtxMem sfCbWitCtx st hooks mrd fuel (lkSfTcErrToAdErr errC) 0#32 ⋆ F) m1 := by
    unfold lkSfCtxMem; fperm hm1
  let Ffr : Mem 64 → Prop :=
    cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
    cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
    lkSfCtxMem sfCbWitCtx st hooks mrd fuel (lkSfTcErrToAdErr errC) 0#32 ⋆ F
  rcases hdn with hsc | ⟨oU, hHdn, rfl, hrcPos, hrcLt⟩
  · exact sfCb_free_tc_twoZoneExt_safeDiag (rt := rt) (st := st) (F := Ffr) htc0 h120 hfit hext
      (fun q c hq mF hmF => hFr _ q c hq mF (by dsimp only [Ffr] at hmF; fperm hmF))
      (sfDiagDropSafe_of_zero_or_scalar (Or.inl rfl) (Or.inl rfl) hsc)
      (by dsimp only [Ffr]; fperm hm1') fun m' _ _ => hQ m'
  · have hInc : H0.incAtN dn 1 dn = some { oU with hdr := lkIncRcN oU.hdr 1 } := by
      unfold LkHeapMap.incAtN; rw [hHdn]; simp [LkHeapMap.insert]
    have hNl : lkRcIsLastRef (lkIncRcN oU.hdr 1).rc = false := by
      unfold lkIncRcN
      have hne0 : ¬ (1 = 0 ∨ oU.hdr.rc = 0#32) := fun h => by
        rcases h with h | h
        · omega
        · have := congrArg BitVec.toNat h; simp at this; omega
      rw [ite_eq_right hne0, ite_eq_left (by omega : oU.hdr.rc.toNat < 2 ^ 31),
        ite_eq_left (by omega : oU.hdr.rc.toNat + 1 < 2 ^ 31)]
      dsimp only; unfold lkRcIsLastRef
      have hne1 : BitVec.ofNat 32 (oU.hdr.rc.toNat + 1) ≠ 1#32 := fun h => by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
      have hneM : BitVec.ofNat 32 (oU.hdr.rc.toNat + 1) ≠ lkRcLastMt := fun h => by
        have := congrArg BitVec.toNat h
        have hmt : lkRcLastMt.toNat = 0xFFFFFFFF := by decide
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hmt] at this; omega
      simp [hne1, hneM]
    exact sfCb_free_tc_twoZoneExt_safeDiag (rt := rt) (st := st) (F := Ffr) htc0 h120 hfit hext
      (fun q c hq mF hmF => hFr _ q c hq mF (by dsimp only [Ffr] at hmF; fperm hmF))
      (.scalar (Or.inl rfl) (.scalar (Or.inl rfl) (.nonLast hInc hNl .nil)))
      (by dsimp only [Ffr]; fperm hm1') fun m' _ _ => hQ m'

public section

/-! ## 3. Headline Populated-Cache `lk_sf_ind_check` → `lk_tc_state_destroy` Roundtrip -/

/-- **Genuine Populated-Cache + Shared-`ngPfx` `lk_sf_ind_check` → Freeing `lk_tc_state_destroy`
Roundtrip (`witInd_exec_check_populated_destroy_roundtrip`, `0` hyps, `isForall = false`)**:
Executes literal compiled `lk_sf_ind_check` (`0` mocks, `Γalg := False`) on concrete `Sort 0`
in `9`-region `c0MultiHeapMod` memory (`witCb_9reg_state_with_mh`), observes the populated cache
(`len = 1#64`, occupied slot `e.state = 1#32` `(pSort, tOk)` in `sfuWitSt + 40#64`) + shared
`ngPfx = pNm` (`rc = 2#32`), proves `sfTcStateLiveMemH` & `sfTcStateLivePrivOwn`, and fires
`(sfTcStateExtFrameOk_real sfuWitRt).stDest_pres_ext` directly on `mPost`! -/
theorem witInd_exec_check_populated_destroy_roundtrip :
    ∃ (pSort : BitVec 64) (m0 : Mem 64),
      ∀ (Ψ0 : CodeSpecEnv),
        sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv "lk_sf_ind_check"
          [i64, i64, i64, i32, i64, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, 1#64, ()) m0
          (fun (r, ()) mPost =>
            r = 0#64 ∨
            (r ≠ 0#64 ∧
              ∃ (H_post : LkHeapMap) (P : Mem 64 → Prop),
                LiveExprIn H_post r (.sort (.succ .zero)) ∧
                (∃ Rc, (cell64 (sfuWitSt + 56#64) 1#64 ⋆ Rc) mPost) ∧
                (LkLiveHeapExtCore sfuWitRt H_post ⋆
                  sfTcStateLiveMemH H_post sfuWitSt sfuWitRt 0#64 sfuWitEnvP ⋆ P) mPost ∧
                sfTcStateLivePrivOwn sfuWitRt H_post sfuWitSt mPost ∧
                sfTcStateDestroyGenSpec (sfuWitSt, ()) mPost
                  (fun () mEnd =>
                    ∃ (H_end : LkHeapMap) (F_end : Mem 64 → Prop),
                      H_post ⊆_heap H_end ∧
                      (LkLiveHeapExtCore sfuWitRt H_end ⋆ region sfuWitSt 216 ⋆ P ⋆ F_end) mEnd)
                  (fun _ _ _ _ => False)))
          (fun _ _ _ _ => False) := by
  obtain ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, _, m0,
    _, _, _, _, _, _, _, _, _, hE0, hEns, _, _, _, _, _, _, _, _, _, _,
    hM0, _, _, _, _, _, hI0, _, _, _, _, _, _,
    hQ0, hQS, hQN, hQL, hQE, hQP, _, _, _, hH_pPi, hH_pSort, hH_pLp, hH_pNm, hH_pStr,
    hH_cases, _, _, _, hPack⟩ := witCb_9reg_state_with_mh
  have hNmNeE : pNm ≠ pSort := fun h => by
    rw [h, hH_pSort] at hH_pNm
    have ht := congrArg (fun o => o.hdr.tag) (Option.some.inj hH_pNm)
    simp [witCbSort0Obj, witCbNmObj] at ht
  have hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8 := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj, lkTagString]
  have hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100 := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj]
  have hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rintro _ _ h; injection h with h1 h2; subst h1 h2
      simp only [witCbPropPiObj, List.length_cons, List.length_nil, List.length_append,
        scalarToBytes_length]; exact ⟨by decide, by decide⟩
    · rintro _ _ h; injection h with h1 h2; subst h1 h2
      simp only [witCbSort0Obj, List.length_singleton, scalarToBytes_length]
      exact ⟨by decide, by decide⟩
    · rintro _ _ h; injection h with h1 h2; subst h1 h2
      simp only [witCbLpObj, List.length_cons, List.length_nil]; exact ⟨by decide, by decide⟩
    · rintro _ _ h; injection h with h1 h2; subst h1 h2
      simp only [witCbNmObj, List.length_cons, List.length_nil, scalarToBytes_length]
      exact ⟨by decide, by decide⟩
    · simp [LkObjCsSzWf, witCbStrObj]
  have hnd : LkHeapNoDanglingH H := fun q o hq c hc => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [witCbPropPiObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
      · exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
    · simp only [witCbSort0Obj, LkObjPayload.children, List.mem_singleton] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [witCbLpObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hH_pNm⟩)
      · exact Or.inr (Or.inl (by decide))
    · simp only [witCbNmObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pStr⟩)
    · simp [witCbStrObj, LkObjPayload.children] at hc
  have htcH : LkHeapTcWf 16 H := by
    refine ⟨(fun q o _ _ _ _ _ hq hpy => by
        rcases hH_cases q o hq with
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
      hnd, fun q e he => ?_⟩
    have hgo : ∀ (e : LkExpr) (q : BitVec 64), LiveExprIn H q e →
        TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ 16 ∧ LkExprEmptyMData e := by
      intro e; induction e with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
        intro _ _; exact ⟨Nat.zero_le _, trivial⟩
      | app _ _ ihf iha =>
        intro _ ⟨fp, ap, _, hf, ha⟩; exact ⟨Nat.zero_le _, ⟨(ihf fp hf).2, (iha ap ha).2⟩⟩
      | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
        intro _ ⟨_, dp, bp, _, _, hd, hb⟩
        exact ⟨Nat.zero_le _, ⟨(ihd dp hd).2, (ihb bp hb).2⟩⟩
      | letE _ _ _ _ _ iht ihv ihb =>
        intro _ ⟨_, tp, vp, bp, _, _, ht', hv', hb'⟩
        exact ⟨Nat.zero_le _, ⟨(iht tp ht').2, (ihv vp hv').2, (ihb bp hb').2⟩⟩
      | proj _ _ _ ih =>
        intro _ ⟨_, _, ep, _, _, _, he'⟩; exact ⟨Nat.zero_le _, (ih ep he').2⟩
      | mdata _ _ _ =>
        intro q ⟨_, _, hc, _, _⟩; exfalso
        rcases hc with ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp, _⟩⟩
        · exact hNoMData q o ho (by apply BitVec.eq_of_toNat_eq; simpa [lkExprTag] using htag)
        · cases hp
    exact hgo e q he
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hE0, hEns, Or.inl ⟨witCbSort0Obj, hH_pSort, by rfl, by rfl, rfl⟩⟩,
      rfl, by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  let ext0 := witIndExt0 pMapBuf pIoBuf pPsetBuf
  let buf3Mem := witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty ext0 ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆ buf3Mem) m0 := by
    dsimp only [ext0, witIndExt0, buf3Mem, witIndBuf3Mem, witIndBaseTail, lkEnvFullMem,
      witCbInitCaches, witCbInitMap, witCbInitPset, SfTcCaches.mem, SfMapState.mem,
      SfPsetState.mem] at hPack ⊢
    fperm hPack
  refine ⟨pSort, m0, fun Ψ0 => ?_⟩
  have hAll := sfIndCbEnv_has_all_6_ind_callbacks sfIndWitRo Ψ0 witCbBotAlgEnv
  apply hAll.2.2.2.1; dsimp only [lkSfIndCheckSpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt)
    (envP := sfuWitEnvP) (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks)
    (mrd := 100#64) (fuel := 100#64) (le := 0#32) (pad := 0#32) (F := buf3Mem)
    (by decide) (by decide) (by decide) hUnp fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl, ite_eq_right (by decide : sfCbWitCtx ≠ 0#64)]
    exact ⟨0#32, _, by unfold lkSfCtxMem at hm1; fperm hm1, fun _ _ => Or.inl rfl⟩
  · rw [ite_eq_right htc0]
    simp only [show (100#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hm1
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext0 (cap := cap) hExtN
    let Fchk : Mem 64 → Prop :=
      region (tc + 120#64) (cap - 120) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      witIndBaseTail pNm
    refine sfCb_exec_tc_check_sort0 (rt := sfuWitRt) (st := sfuWitSt)
      (envP := sfuWitEnvP) (envVer := 0#64) (tc := tc) (hooks := sfuWitHooks) (safety := 1#32)
      (mrd := 100#64) (fuel := 100#64) (ext := ext0.insert tc cap)
      (F := Fchk) (X := fun _ _ _ _ => False)
      (by decide) (by decide) hM0 (by decide) (by decide)
      htcH hcs0H hRcBnd hNoMData hH_pSort hEns ⟨rfl, rfl⟩ rfl hLiveSort
      (fun _ _ _ _ _ _ q c hq mF hmF => by
        by_cases hqt : q = tc
        · subst q
          exact sep_mem_of_left (by unfold lkTypeCheckerMem at hmF; fperm hmF :
            (cell64 tc sfuWitSt ⋆ _) mF) (fun _ => cell64_mem_base)
        · simp only [AllocMap.insert, hqt, ↓reduceIte] at hq
          exact sep_mem_of_left (by dsimp only [Fchk] at hmF; fperm hmF :
            ((cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
              cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
              cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
              lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
              lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
              lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
              lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
              lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
              lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
              lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
              witIndBaseTail pNm) ⋆ _) mF)
            (witPop_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
              List.length_replicate q c hq))
      (by dsimp only [Fchk, buf3Mem, witIndBuf3Mem] at hm1 ⊢; fperm hm1)
      (fun errC dn H' mE hec hdn hmE => by
        have hFrE : ∀ leW, LkExtFramed ((ext0.insert tc cap).erase tc)
            (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
             cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
             cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
             lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 leW 0#32 ⋆ buf3Mem) :=
          fun leW => by
            rw [hEr]; exact fun q c hq mF hmF =>
              witPop_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
                List.length_replicate q c hq mF
                (by dsimp only [buf3Mem, witIndBuf3Mem] at hmF; fperm hmF)
        rcases hdn with ⟨h1, _⟩ | h2
        · exact witPop_post_u64_err (H0 := H') (F := buf3Mem) htc0 h120 hfit hec
            (AllocMap.insert_self _ _ _) (Or.inl h1) hFrE
            (by dsimp only [Fchk, buf3Mem, witIndBuf3Mem] at hmE ⊢; fperm hmE) fun _ => Or.inl rfl
        · exact witPop_post_u64_err (H0 := H) (F := buf3Mem) htc0 h120 hfit hec
            (AllocMap.insert_self _ _ _) (Or.inr h2) hFrE
            (by dsimp only [Fchk, buf3Mem, witIndBuf3Mem] at hmE ⊢; fperm hmE) fun _ => Or.inl rfl)
      (fun su tOk capS capT dst esM' mE hsu0 hsuNs _ hHsuN ht0 htNs htNeSu hHtN hcsS hcsT
          hdstLt hesM hmE => by
        have hLenM : esM'.length = 4 := by rw [hesM, List.length_set, List.length_replicate]
        refine witPop_post_u64_clean (le := 0#32)
          (F := lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
            lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
            lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
            lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
            witIndBaseTail pNm)
          htc0 h120 hfit (AllocMap.insert_self _ _ _)
          (by rw [hEr]; exact fun q c hq mF hmF =>
              witPop_extFr_3buf hM0 hI0 hQ0 hLenM
                List.length_replicate List.length_replicate q c hq mF (by fperm hmF))
          (by dsimp only [Fchk] at hmE; fperm hmE)
          fun mPost hmPost => ?_
        rw [hEr] at hmPost
        let oS : LkHeapObj :=
          ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
        let oT : LkHeapObj :=
          ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
        let H_post := (((H.insert su oS).insert tOk oT).incAtN pSort 1).incAtN tOk 1
        have hsuNeS : su ≠ pSort := fun h => by rw [h, hH_pSort] at hHsuN; cases hHsuN
        have htNeS : tOk ≠ pSort := fun h => by rw [h, hH_pSort] at hHtN; cases hHtN
        have hsuNeNm : su ≠ pNm := fun h => by rw [h, hH_pNm] at hHsuN; cases hHsuN
        have htNeNm : tOk ≠ pNm := fun h => by rw [h, hH_pNm] at hHtN; cases hHtN
        have hIncEq : ∀ (M : LkHeapMap) (p : BitVec 64) (o : LkHeapObj), M p = some o →
            M.incAtN p 1 = M.insert p { o with hdr := lkIncRcN o.hdr 1 } := fun M p o h => by
          unfold LkHeapMap.incAtN; rw [h]
        let H2 := (H.insert su oS).insert tOk oT
        have hH2s : H2 pSort = some witCbSort0Obj := by
          simp [H2, LkHeapMap.insert, Ne.symm hsuNeS, Ne.symm htNeS, hH_pSort]
        have hH2t : H2 tOk = some oT := by simp [H2, LkHeapMap.insert]
        have hH2nm : H2 pNm = some (witCbNmObj pStr) := by
          simp [H2, LkHeapMap.insert, Ne.symm hsuNeNm, Ne.symm htNeNm, hH_pNm]
        have hH2p_t : (H2.incAtN pSort 1) tOk = some oT := by
          rw [hIncEq H2 pSort witCbSort0Obj hH2s]; simp [LkHeapMap.insert, htNeS, hH2t]
        have hHp_nm : H_post pNm = some (witCbNmObj pStr) := by
          dsimp only [H_post]; rw [hIncEq _ tOk oT hH2p_t]
          simp only [LkHeapMap.insert, Ne.symm htNeNm, ↓reduceIte]
          rw [hIncEq H2 pSort witCbSort0Obj hH2s]
          simp only [LkHeapMap.insert, hNmNeE, ↓reduceIte, hH2nm]
        have hHp_sort : H_post pSort =
            some { witCbSort0Obj with hdr := lkIncRcN witCbSort0Obj.hdr 1 } := by
          dsimp only [H_post]; rw [hIncEq _ tOk oT hH2p_t]
          simp only [LkHeapMap.insert, Ne.symm htNeS, ↓reduceIte]
          rw [hIncEq H2 pSort witCbSort0Obj hH2s]; simp [LkHeapMap.insert]
        have hHp_tok : H_post tOk = some { oT with hdr := lkIncRcN oT.hdr 1 } := by
          dsimp only [H_post]; rw [hIncEq _ tOk oT hH2p_t]; simp [LkHeapMap.insert]
        have hHp_su : H_post su = some oS := by
          dsimp only [H_post]; rw [hIncEq _ tOk oT hH2p_t]
          simp only [LkHeapMap.insert, Ne.symm htNeSu, ↓reduceIte]
          rw [hIncEq H2 pSort witCbSort0Obj hH2s]
          simp [LkHeapMap.insert, hsuNeS, H2, Ne.symm htNeSu]
        have hCsPost : ∀ q o, H_post q = some o → LkObjCsSzWf o := by
          intro q o hq
          dsimp only [H_post] at hq
          rw [hIncEq _ tOk oT hH2p_t] at hq
          by_cases hqt : q = tOk
          · subst q; simp only [LkHeapMap.insert, ↓reduceIte] at hq
            injection hq with eq; subst eq
            simpa [LkObjCsSzWf, lkIncRcN, oT, lkMkCtorHdr] using hcsT
          · simp only [LkHeapMap.insert, hqt, ↓reduceIte] at hq
            rw [hIncEq H2 pSort witCbSort0Obj hH2s] at hq
            by_cases hqs : q = pSort
            · subst q; simp only [LkHeapMap.insert, ↓reduceIte] at hq
              injection hq with eq; subst eq
              have h0 := hcs0H pSort witCbSort0Obj hH_pSort
              simpa [LkObjCsSzWf, lkIncRcN, witCbSort0Obj] using h0
            · simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hq
              dsimp only [H2] at hq
              simp only [LkHeapMap.insert, hqt, ↓reduceIte] at hq
              by_cases hqsu : q = su
              · subst q; simp only [↓reduceIte] at hq
                injection hq with eq; subst eq; exact hcsS
              · simp only [hqsu, ↓reduceIte] at hq
                exact hcs0H q o hq
        have hTokRc : 1 < (lkIncRcN oT.hdr 1).rc.toNat ∧
            (lkIncRcN oT.hdr 1).rc.toNat < 2 ^ 31 := by
          have hrc1 : oT.hdr.rc = 1#32 := rfl
          unfold lkIncRcN
          rw [hrc1, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
          dsimp only; exact ⟨by decide, by decide⟩
        have hHandlesM : sfMapSlotHandles esM' = [pSort, tOk] := by
          rw [hesM]
          match dst, hdstLt with
          | 0, _ => simp [List.replicate, sfMapSlotHandles, LkExprMapEntryVal.empty]
          | 1, _ => simp [List.replicate, sfMapSlotHandles, LkExprMapEntryVal.empty]
          | 2, _ => simp [List.replicate, sfMapSlotHandles, LkExprMapEntryVal.empty]
          | 3, _ => simp [List.replicate, sfMapSlotHandles, LkExprMapEntryVal.empty]
        have hmPostN : (LkTwoZoneExtInv sfuWitRt H_post LkPersistMap.empty
            (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
          cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
          cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
          cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
          lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
          lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
          lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
          lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
          lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
          lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
          witIndBaseTail pNm) mPost := by
            dsimp only [H_post, oS, oT, ext0] at hmPost ⊢; fperm hmPost
        have hCorePost := witPop_postCheck_liveMemH hM0 hI0 hQ0 hNmNeE htNeNm htNeS
          hHp_nm hHp_sort hHp_tok hTokRc hCsPost hLenM hHandlesM hmPostN
        have hPrivPost := witPop_postCheck_livePrivOwn hM0 hI0 hQ0
          hHp_nm hHp_sort hHp_tok hLenM hHandlesM hmPostN
        have hDestTrue := witPop_postCheck_destroyTrue hM0 hI0 hQ0 hNmNeE htNeNm htNeS
          hHp_nm hHp_sort hHp_tok hTokRc hdstLt hesM hmPostN
        have hDestPres := (sfTcStateExtFrameOk_real sfuWitRt).stDest_pres_ext
          (H := H_post) (stRaw := sfuWitSt) (pool := 0#64) (envPtr := sfuWitEnvP)
          (P := witPopOuterFrame) (F := emp) (kept := [])
          (by rw [sep_emp]; exact hCorePost) hPrivPost (fun _ h => by cases h)
          (fun _ h => by cases h) hDestTrue
        have hLive1 : LiveExprIn H_post tOk (.sort (.succ .zero)) :=
          ⟨su, ⟨ht0, htNs, Or.inl ⟨_, hHp_tok, by rfl, by rfl, rfl⟩⟩,
            ⟨1#64, ⟨hsu0, hsuNs, Or.inl ⟨oS, hHp_su, by rfl, by rfl, rfl⟩⟩, rfl⟩,
            by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
        refine Or.inr ⟨ht0, H_post, witPopOuterFrame, hLive1,
          by
            have e56 : sfuWitSt + 40#64 + 16#64 = sfuWitSt + 56#64 := by
              rw [BitVec.add_assoc]; rfl
            unfold lkExprMapHdrMem at hmPost; rw [e56] at hmPost; framecalc using hmPost,
          hCorePost, hPrivPost,
          sfTcStateDestroyGenSpec_mono _ _ _ _ _ _ hDestPres fun ⟨⟩ mEnd ⟨_, H_end, F_end, hLeE,
            hmEnd, _⟩ => ⟨H_end, F_end, hLeE, hmEnd⟩⟩)

end

-- Compile-time `isForall = false` check on `witInd_exec_check_populated_destroy_roundtrip`!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some info := env.find? ``witInd_exec_check_populated_destroy_roundtrip
    | throwError "missing witInd_exec_check_populated_destroy_roundtrip"
  if info.type.isForall then
    throwError "witInd_exec_check_populated_destroy_roundtrip must be 0-hypothesis"

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 witInd_exec_check_populated_destroy_roundtrip

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessPop
