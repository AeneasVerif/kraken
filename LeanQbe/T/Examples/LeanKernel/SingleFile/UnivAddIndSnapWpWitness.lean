/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessPop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `0`-Hypothesis (`isForall = false`) Non-Vacuity Witnesses for `.inductDecl` Snap
(`SingleFile/UnivAddIndSnapWpWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`, `0` `Env.override` shadowing)
Wave-E5 `hTc-C` Part-4b concrete finite-`Mem 64` non-vacuity suite on REAL `9`-region
`c0MultiHeapMod` memory (`witCb_9reg_state_with_mh` & `witInd_9reg_state_del16`):

1. **`sfAddIndWit_real_6_ind_callbacks_exec` (`0` hyps, `isForall = false` — re-exported via
   `UnivAddIndSnapWpWitnessBase` and checked by compile-time `#eval` `isForall = false`):**
   Executes ALL `6/6` real compiled `lk_sf_ind_*` callbacks + `lk_sf_resolve_ind_err` inside
   zero-shadowing `sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv` (`Γalg := False`, `0` mocks!) on
   concrete `Sort 0`.
2. **`sfAddIndWit_real_addInd_freeing_exec` (`0` hyps, `isForall = false`):**
   - Proves `LkLiveHeapExtCore`, `sfMHeapExtFrameOk_real`, populated-cache freeing
     `sfTcStateExtFrameOk_real`, and `LkIndHeapExtFaithful` on the REAL populated-cache +
     shared-`ngPfx` `(sfTcStateLiveMemH, sfTcStateLivePrivOwn, lkTcStateInitExtSpec,
     sfTcStateDestroyGenSpec)` (NOT a toy `nvFreeingStDestSpec`!).
   - Directly embeds the **zero-mock populated-cache `lk_sf_ind_check` → freeing
     `sfTcStateDestroyGenSpec` roundtrip** (`witInd_exec_check_populated_destroy_roundtrip`,
     `Γalg := False`): executes real compiled `lk_sf_ind_check` on `Sort 0`, populating
     `sfuWitSt + 40#64` (`len = 1#64`, occupied slot `e.state = 1#32` `(pSort, tOk)`) with shared
     `ngPfx = pNm` (`rc = 2#32`), proves `sfTcStateLiveMemH` + `sfTcStateLivePrivOwn`, and fires
     `(sfTcStateExtFrameOk_real sfuWitRt).stDest_pres_ext` directly on that populated state!
   - Also executes literal compiled `lk_sf_ad_add_inductive` inside zero-shadowing
     `sfAddIndSnapEnv` over a candid unit-harness inner spec `S_ok` (allocating `(stRaw, ctxRaw,
     opsRaw)`, running `lkTcStateInitExtSpec` to allocate `rc = 1` `"_kernel_fresh"` `(nm, s)`,
     populating all `6` `SfIndOpsRoMatch` slots, genuinely freeing `rc = 1` `(nm, s)` via
     `FullWpL1Dec.sfTcStateDestroyGenSpec`, and reclaiming `(opsRaw, ctxRaw, stRaw)` via `3×`
     `c0MheapFreeSpec`).
3. **`sfAddIndWit_real_tcStateDestroyExt_exec` (`0` hyps, `isForall = false`):**
   Directly witnesses BOTH `sfTcStateLiveMemH`/`sfTcStateLivePrivOwn` AND
   `sfTcStateCleanMem`/`sfTcStatePrivOwn`, plus BOTH real freeing specs of compiled
   `lk_tc_state_destroy` (`FullWpL1Dec.sfTcStateDestroyGenSpec` AND
   `UnivArenaDriverWpExt.lkTcStateDestroyExtSpec`) genuinely freeing `rc = 1` `"_kernel_fresh"`
   `(nm, s)` on concrete `9`-region `c0MultiHeapMod` memory!
4. **`sfAddIndWit_false_induct_half_nonvacuous` (`0` hyps, `isForall = false`):**
   Jointly inhabits populated-cache freeing-safe `LkIndHeapExtFaithful` (real!), `SfInd6CbSoundOps`
   (all `6/6` compiled `lk_sf_ind_*` conforming AND positively firing on concrete `m0` with
   `Γalg := False`!), framed `AddIndFaithfulB` over `sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt
   sfuWitRt) ... (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad ... H ⋆ emp)`
   (matching `sfAddIndSnap_induct_half_of_compiled`, instantiated over the positive-execution
   unit-harness environment `nvPosIndEnv`), `DeclAddOutcomeCastB` for `False : Prop`, AND 19-rule
   consistency (`¬ ∃ t, HasTypeCastB ... (.const stdFalseName [])`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (LkZoneCoreData lkZoneCore_unpack lkZoneCore_pack)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
  (lkExprMapHdrMem lkExprPsetHdrMem)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessPop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndSnapWpWitness leaked arch imports: {arch.toList}"

/-! ## 1. Concrete `WitDel16Zone` Helpers (`malloc`, `free`, `tcStateInit`, Both Destroys) -/

private theorem wit_region_mem_base {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hn : 0 < n) (h : region a n m) : a ∈ m :=
  (region_mem_iff h a).mpr ⟨0, hn, by simp⟩

private theorem wit_region_split_ops56 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 56 ⋆ R) m) :
    ∃ o0 o1 o2 o3 o4 o5 o6 : BitVec 64,
      (lkSfIndTcOpsMem p o0 o1 o2 o3 o4 o5 o6 ⋆ R) m := by
  obtain ⟨vs, hlen, hmA⟩ := sf_region_split_u64s (base := p) (n := 7) (by decide) hm
  rcases vs with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  refine ⟨o0, o1, o2, o3, o4, o5, o6, ?_⟩
  unfold lkSfIndTcOpsMem
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at hmA
  fperm hmA

private theorem wit_region_split_ctx40 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 40 ⋆ R) m) :
    ∃ (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
      (lkSfCtxMem p c0 c1 c2 c3 c4 c5 ⋆ R) m := by
  have h1 := sf_region_split (a := p) (n₁ := 32) (n₂ := 8) (by decide) hm
  obtain ⟨vs, hlen, hmA⟩ := sf_region_split_u64s (base := p) (n := 4) (by decide)
    (by fperm h1 : (region p (4 * 8) ⋆ (region (p + 32#64) 8 ⋆ R)) m)
  rcases vs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  have h2 := sf_region_split (a := p + 32#64) (n₁ := 4) (n₂ := 4) (by decide)
    (by fperm hmA : (region (p + 32#64) 8 ⋆ (array64 p [c0, c1, c2, c3] ⋆ R)) m)
  rcases sep_iff.mp (by fperm h2 :
      (region (p + 32#64) 4 ⋆ (region ((p + 32#64) + 4#64) 4 ⋆
        array64 p [c0, c1, c2, c3] ⋆ R)) m) with ⟨ma, mb, hua, hda, hra, hmb⟩
  obtain ⟨c4, hc4⟩ := region_to_cell_bits (b := 4) hra
  have h3 : (region ((p + 32#64) + 4#64) 4 ⋆ (cell (t := i32) (p + 32#64) c4 ⋆
      array64 p [c0, c1, c2, c3] ⋆ R)) m := by
    have t := sep_iff.mpr ⟨ma, mb, hua, hda, hc4, hmb⟩; fperm t
  rcases sep_iff.mp h3 with ⟨mc, md, huc, hdc, hrc, hmd⟩
  obtain ⟨c5, hc5⟩ := region_to_cell_bits (b := 4) hrc
  have h4 := sep_iff.mpr ⟨mc, md, huc, hdc, hc5, hmd⟩
  have h36 : (p + 32#64) + 4#64 = p + 36#64 := by rw [BitVec.add_assoc]; rfl
  rw [h36] at h4
  refine ⟨c0, c1, c2, c3, c4, c5, ?_⟩
  unfold lkSfCtxMem
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h4
  fperm h4

private theorem wit_lkSfCtxMem_to_region40 {p c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32}
    {m : Mem 64} (h : lkSfCtxMem p c0 c1 c2 c3 c4 c5 m) : region p 40 m :=
  lkSfCtxMem_to_region h

private theorem wit_emptyPersist_eq_emp : LkPersistMem LkPersistMap.empty = emp := by
  funext x; apply propext; constructor
  · rintro ⟨ps, _, hdom, _, hmem⟩
    cases ps with
    | nil => exact hmem
    | cons a _ => obtain ⟨_, hp⟩ := (hdom a).mpr List.mem_cons_self; cases hp
  · intro hx
    exact ⟨[], List.nodup_nil,
      fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h), hx⟩

private theorem wit_region_merge_scratch {p sz : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p sz.toNat ⋆ sfScratchPad sz p ⋆ R) m) :
    (region p (allocCap sz.toNat) ⋆ R) m := by
  rcases sep_iff.mp (by fperm hm : (sfScratchPad sz p ⋆ (region p sz.toNat ⋆ R)) m) with
    ⟨mp, mr, hu, hd, ⟨hle, hfit, hpad⟩, hmr⟩
  have h1 : ((region p sz.toNat ⋆ region (p + sz) (allocCap sz.toNat - sz.toNat)) ⋆ R) m := by
    have t := sep_iff.mpr ⟨mp, mr, hu, hd, hpad, hmr⟩; fperm t
  have hmg := region_merge_eq (a := p) (n1 := sz.toNat) (n2 := allocCap sz.toNat - sz.toNat)
    (n := allocCap sz.toNat) (by omega) hfit
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmg
  rw [hmg] at h1; exact h1

private theorem wit_region_split_scratch {p sz : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : sz.toNat ≤ allocCap sz.toNat) (hfit : allocCap sz.toNat ≤ 2 ^ 64)
    (hm : (region p (allocCap sz.toNat) ⋆ R) m) :
    (region p sz.toNat ⋆ sfScratchPad sz p ⋆ R) m := by
  have hsp := sf_region_split (a := p) (n₁ := sz.toNat) (n₂ := allocCap sz.toNat - sz.toNat)
    (by omega) (by rw [Nat.add_sub_cancel' hle]; exact hm)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hsp
  have h1 : (region (p + sz) (allocCap sz.toNat - sz.toNat) ⋆ (region p sz.toNat ⋆ R)) m := by
    fperm hsp
  have h2 := sep_mono (P' := sfScratchPad sz p) (fun _ hr => ⟨hle, hfit, hr⟩) h1
  fperm h2

private theorem wit_mh_live_ge16 {rt q : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {c : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MultiHeapInv rt regs live ⋆ R) m) (hq : live q = some c) : 16 ≤ c := by
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hm
  exact multiHeapInv_live_ge16 hm1 hq

private theorem witDel16_malloc {rt sz : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hfit : allocCap sz.toNat ≤ 2 ^ 64)
    (hm : (WitDel16Zone rt H ext ⋆ F) m)
    (hOom : ∀ m', (WitDel16Zone rt H ext ⋆ F) m' → Q (0#64, ()) m')
    (hOk : ∀ p m', p ≠ 0#64 → ext p = none →
      (WitDel16Zone rt H (ext.insert p (allocCap sz.toNat)) ⋆
       region p sz.toNat ⋆ sfScratchPad sz p ⋆ F) m' → Q (p, ()) m') :
    c0MheapMallocSpec (rt, sz, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mW, mF, huW, hdW, ⟨w, hdc, hdl, hlo, hcs, hmW⟩, hmF⟩ := sep_iff.mp hm
  let Rrest : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F
  have hmMh : (MultiHeapInv rt w.regs w.live ⋆ Rrest) m := by
    have t := sep_iff.mpr ⟨mW, mF, huW, hdW, hmW, hmF⟩
    dsimp only [LkZoneCoreData.mem, Rrest] at t ⊢; fperm t
  refine ⟨w.regs, w.live, Rrest, hmMh, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hgeom, hp0, _, hle, hcapEq, _, _, _, hlvNone, hm1⟩
  · have hW1 : (WitDel16Zone rt H ext ⋆ F) m1 := by
      have t : (w.mem ⋆ F) m1 := by dsimp only [LkZoneCoreData.mem, Rrest] at hm1 ⊢; fperm hm1
      exact sep_mono (fun _ hx => ⟨w, hdc, hdl, hlo, hcs, hx⟩) t
    exact hOom m1 hW1
  · subst hcapEq
    have hExtNone : ext p = none := by
      cases h : ext p with
      | none => rfl
      | some c => have := w.extra p c h; rw [hlvNone] at this; cases this
    have hNeOld : ∀ q c, w.live q = some c → q ≠ p := fun q c hq heq => by
      subst heq; rw [hlvNone] at hq; cases hq
    let w1 : LkZoneCoreData rt H [] LkHeapMap.empty 0 (ext.insert p (allocCap sz.toNat)) 0 :=
      { regs := regs'
        live := w.live.insert p (allocCap sz.toNat)
        rm := w.rm
        addrs := w.addrs
        dsRest := w.dsRest
        dsCapBytes := w.dsCapBytes
        nd := w.nd
        qnd := w.qnd
        disjHQ := w.disjHQ
        domH := w.domH
        domQ := w.domQ
        delLen := w.delLen
        delLe := w.delLe
        hMinCap := w.hMinCap
        liveObjs := w.liveObjs
        cap0 := w.cap0
        capPos := fun hpos =>
          let hc := w.capPos hpos
          ⟨hc.1, by rw [AllocMap.insert_ne _ (hNeOld _ _ hc.2.1)]; exact hc.2.1, hc.2.2⟩
        extra := fun q c hq => by
          by_cases hqp : q = p
          · subst q; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; exact AllocMap.insert_self _ _ _
          · rw [AllocMap.insert_ne _ hqp] at hq ⊢; exact w.extra q c hq
        objWf := fun q o hqo =>
          let hw := w.objWf q o hqo
          ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
           by rw [AllocMap.insert_ne _ (hNeOld q o.cap hw.2.2.2.2.1)]; exact hw.2.2.2.2.1,
           hw.2.2.2.2.2.1,
           fun mpD lc hmb =>
             let hm0 := hw.2.2.2.2.2.2 mpD lc hmb
             ⟨hm0.1, hm0.2.1,
              by rw [AllocMap.insert_ne _ (hNeOld mpD lc hm0.2.2)]; exact hm0.2.2⟩⟩
        liveDom := fun q => by
          by_cases hqp : q = p
          · subst q
            exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨allocCap sz.toNat,
                AllocMap.insert_self _ _ _⟩))),
              fun _ => ⟨allocCap sz.toNat, AllocMap.insert_self _ _ _⟩⟩
          · rw [AllocMap.insert_ne _ hqp, w.liveDom q]
            simp only [AllocMap.insert_ne _ hqp] }
    have hW1 : (WitDel16Zone rt H (ext.insert p (allocCap sz.toNat)) ⋆
        region p (allocCap sz.toNat) ⋆ F) m1 := by
      have t : (w1.mem ⋆ (region p (allocCap sz.toNat) ⋆ F)) m1 := by
        dsimp only [LkZoneCoreData.mem, w1, Rrest] at hm1 ⊢; fperm hm1
      have t2 : (WitDel16Zone rt H (ext.insert p (allocCap sz.toNat)) ⋆
          (region p (allocCap sz.toNat) ⋆ F)) m1 :=
        sep_mono (fun _ hx => ⟨w1, hdc, hdl, hlo, hcs, hx⟩) t
      fperm t2
    have hSp := wit_region_split_scratch hle hfit
      (by fperm hW1 : (region p (allocCap sz.toNat) ⋆
        (WitDel16Zone rt H (ext.insert p (allocCap sz.toNat)) ⋆ F)) m1)
    exact hOk p m1 hp0 hExtNone (by fperm hSp)

private theorem witZoneCore_free {rt p : BitVec 64} {cap : Nat} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (hp0 : p ≠ 0#64) (hcapPos : 0 < cap) (hExtP : ext p = some cap)
    (hm : (w.mem ⋆ region p cap ⋆ F) m)
    (hQ : ∀ (w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 (ext.erase p) 0) m',
      w'.rm = w.rm → (w'.mem ⋆ F) m' → Q () m') :
    c0MheapFreeSpec (rt, p, ()) m Q (fun _ _ _ _ => False) := by
  have hLvP : w.live p = some cap := w.extra p cap hExtP
  have hHNone : H p = none := by
    cases ho : H p with
    | none => rfl
    | some o =>
      exfalso
      have hpin := (w.domH p).mp ⟨o, ho⟩
      exact sep_disjoint_mem_ne
        (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
          (region p cap ⋆ (lkHeapObjsMem H w.addrs ⋆
            (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
             lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
             lkHeapObjsMem LkHeapMap.empty [] ⋆ F))) m)
        (fun _ => wit_region_mem_base hcapPos)
        (fun _ hObj => sep_mem_of_left hObj fun _ => lkHeapObjsMem_obj_mem hpin ho) rfl
  have hNoMpzP : ∀ q o lcap, H q = some o → o.pay.mpzBuf? ≠ some (p, lcap) := by
    intro q o lcap hq hmp
    have hqin := (w.domH q).mp ⟨o, hq⟩
    have hw := w.objWf q o (Or.inl hq)
    have hl16 : 16 ≤ lcap :=
      wit_mh_live_ge16 (rt := rt) (regs := w.regs) (live := w.live)
        (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
          (MultiHeapInv rt w.regs w.live ⋆ _) m)
        (hw.2.2.2.2.2.2 p lcap hmp).2.2
    exact sep_disjoint_mem_ne
      (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
        (region p cap ⋆ (lkHeapObjsMem H w.addrs ⋆
          (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
           lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ F))) m)
      (fun _ => wit_region_mem_base hcapPos)
      (fun _ hObj => sep_mem_of_left hObj fun _ =>
        lkHeapObjsMem_mpz_mem hqin hq hmp hw.2.2.2.2.2.1 (by omega)) rfl
  have hNeDs : 0 < w.rm.delCap → w.rm.delStack ≠ p := by
    intro hpos heq
    have hc := w.capPos hpos
    exact sep_disjoint_mem_ne
      (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
        (region p cap ⋆ (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
           lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F))) m)
      (fun _ => wit_region_mem_base hcapPos)
      (fun _ hDs => sep_mem_of_left hDs fun _ hD => by
        unfold lkDelStackMem at hD; rw [ite_eq_right (Nat.ne_of_gt hpos), List.nil_append] at hD
        cases hds : w.dsRest with
        | nil => simp [hds] at hc; omega
        | cons a tl =>
          rw [hds, heq, array64_cons] at hD
          exact sep_mem_of_left (by fperm hD : (cell64 p a ⋆ _) _) (fun _ => cell64_mem_base)) rfl
  let Rrest : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F
  have hmMh : (MultiHeapInv rt w.regs w.live ⋆ region p cap ⋆ Rrest) m := by
    dsimp only [LkZoneCoreData.mem, Rrest] at hm ⊢; fperm hm
  refine ⟨w.regs, w.live, Rrest, ?_⟩
  rw [ite_eq_right hp0]
  refine ⟨cap, hLvP, hmMh, fun regs' m1 _ hm1 => ?_⟩
  let w1 : LkZoneCoreData rt H [] LkHeapMap.empty 0 (ext.erase p) 0 :=
    { regs := regs'
      live := w.live.erase p
      rm := w.rm
      addrs := w.addrs
      dsRest := w.dsRest
      dsCapBytes := w.dsCapBytes
      nd := w.nd
      qnd := w.qnd
      disjHQ := w.disjHQ
      domH := w.domH
      domQ := w.domQ
      delLen := w.delLen
      delLe := w.delLe
      hMinCap := w.hMinCap
      liveObjs := w.liveObjs
      cap0 := w.cap0
      capPos := fun hpos =>
        let hc := w.capPos hpos
        ⟨hc.1, by rw [AllocMap.erase_ne _ (hNeDs hpos)]; exact hc.2.1, hc.2.2⟩
      extra := fun q c hq => by
        by_cases hqp : q = p
        · subst q; simp [AllocMap.erase] at hq
        · rw [AllocMap.erase_ne _ hqp] at hq ⊢; exact w.extra q c hq
      objWf := fun q o hqo => by
        have hqH : H q = some o := hqo.elim id (fun h => by cases h)
        have hqp : q ≠ p := fun h => by rw [h, hHNone] at hqH; cases hqH
        have hw := w.objWf q o hqo
        refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
          by rw [AllocMap.erase_ne _ hqp]; exact hw.2.2.2.2.1, hw.2.2.2.2.2.1,
          fun mpD lc hmb => ?_⟩
        have hm0 := hw.2.2.2.2.2.2 mpD lc hmb
        have hmpNe : mpD ≠ p := fun h => hNoMpzP q o lc hqH (h ▸ hmb)
        exact ⟨hm0.1, hm0.2.1, by rw [AllocMap.erase_ne _ hmpNe]; exact hm0.2.2⟩
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst q
          simp only [AllocMap.erase, ↓reduceIte, reduceCtorEq, exists_false, false_iff, not_or]
          refine ⟨(fun hin => by obtain ⟨o, ho⟩ := (w.domH p).mpr hin; rw [hHNone] at ho; cases ho),
            fun h => List.not_mem_nil h, fun ⟨hpos, heq⟩ => hNeDs hpos heq.symm, id,
            fun ⟨q0, o0, lc, hqo, hmb⟩ => hNoMpzP q0 o0 lc (hqo.elim id (fun h => by cases h)) hmb⟩
        · rw [AllocMap.erase_ne _ hqp, w.liveDom q]
          simp only [AllocMap.erase_ne _ hqp] }
  exact hQ w1 m1 rfl (by dsimp only [LkZoneCoreData.mem, w1, Rrest] at hm1 ⊢; fperm hm1)

private theorem witDel16_free {rt sz p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hp0 : p ≠ 0#64) (hcapPos : 0 < allocCap sz.toNat) (hExtP : ext p = some (allocCap sz.toNat))
    (hm : (WitDel16Zone rt H ext ⋆ region p sz.toNat ⋆ sfScratchPad sz p ⋆ F) m)
    (hQ : ∀ m', (WitDel16Zone rt H (ext.erase p) ⋆ F) m' → Q () m') :
    c0MheapFreeSpec (rt, p, ()) m Q (fun _ _ _ _ => False) := by
  have hmRg := wit_region_merge_scratch
    (by fperm hm : (region p sz.toNat ⋆ sfScratchPad sz p ⋆ (WitDel16Zone rt H ext ⋆ F)) m)
  obtain ⟨mW, mR, huW, hdW, ⟨w, hdc, hdl, hlo, hcs, hmW⟩, hmR⟩ := sep_iff.mp
    (by fperm hmRg : (WitDel16Zone rt H ext ⋆ (region p (allocCap sz.toNat) ⋆ F)) m)
  exact witZoneCore_free w hp0 hcapPos hExtP
    (by have t := sep_iff.mpr ⟨mW, mR, huW, hdW, hmW, hmR⟩; fperm t)
    fun w' m' hrm hm' =>
      hQ m' (sep_mono (fun _ hx => ⟨w', hrm ▸ hdc, hrm ▸ hdl, hrm ▸ hlo, hcs, hx⟩) hm')

private theorem witTwoZoneExt_free {rt sz p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hp0 : p ≠ 0#64) (hcapPos : 0 < allocCap sz.toNat) (hExtP : ext p = some (allocCap sz.toNat))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      region p sz.toNat ⋆ sfScratchPad sz p ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.erase p) ⋆ F) m' → Q () m') :
    c0MheapFreeSpec (rt, p, ()) m Q (fun _ _ _ _ => False) := by
  have hmRg := wit_region_merge_scratch
    (by fperm hm : (region p sz.toNat ⋆ sfScratchPad sz p ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  rcases sep_pure_l.mp (by fperm hmRg :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (region p (allocCap sz.toNat) ⋆ F)) m) with
    ⟨hDisj, hmCore⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hmCore :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ region p (allocCap sz.toNat) ⋆ F)) m)
  exact witZoneCore_free w hp0 hcapPos hExtP (by fperm hmW) fun w' m' _ hm' =>
    hQ m' (sep_pure_l.mpr ⟨hDisj, by
      have hp := lkZoneCore_pack w' (by fperm hm' :
        (w'.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m')
      fperm hp⟩)

private theorem wit_drop_sObj_oom {rt s : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {sObj : LkHeapObj} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hFr : LkExtFramed ext F) (hHsN : H s = none)
    (hrcS : lkRcIsLastRef sObj.hdr.rc = true) (hchS : sObj.pay.children = [])
    (hm : (LkTwoZoneExtInv rt (H.insert s sObj) LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (1#32, ()) m') :
    lkDecExtOrDecodeSpec (rt, s, ()) m Q (fun _ _ _ _ => False) := by
  refine Or.inl (Or.inr ⟨H.insert s sObj, LkPersistMap.empty, ext, F, hFr, hm,
    Or.inr (Or.inr ⟨sObj, 0, fun H' => H' = H, by simp [LkHeapMap.insert], hrcS, ?_,
      fun H' m' heq hm' => hQ m' (heq ▸ hm')⟩)⟩)
  unfold LkWorklistDropOomSafe LkDecChildrenOomPost
  rw [hchS]; refine ⟨rfl, rfl, funext fun q => ?_⟩
  by_cases hqs : q = s
  · subst q; simp [LkHeapMap.erase, hHsN]
  · simp [LkHeapMap.erase, LkHeapMap.insert, hqs]

private theorem wit_drop_nmObj_ext {rt nm s : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {sObj nmObj : LkHeapObj} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hFr : LkExtFramed ext F) (hHsN : H s = none) (hHnmN : H nm = none) (hnmNeS : nm ≠ s)
    (hs0 : s ≠ 0#64) (hsNs : isTaggedScalar s = false)
    (hrcNm : lkRcIsLastRef nmObj.hdr.rc = true) (hrcS : lkRcIsLastRef sObj.hdr.rc = true)
    (hchNm : nmObj.pay.children = [1#64, s]) (hchS : sObj.pay.children = [])
    (hm : (LkTwoZoneExtInv rt ((H.insert s sObj).insert nm nmObj) LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ H' m',
      (H' = H ∨ H' = H.insert s { sObj with hdr := { sObj.hdr with rc := lkRcStuckSt } }) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (1#32, ()) m') :
    lkDecExtOrDecodeSpec (rt, nm, ()) m Q (fun _ _ _ _ => False) := by
  let H2 := (H.insert s sObj).insert nm nmObj
  have hErNm : H2.erase nm = H.insert s sObj := by
    funext q; by_cases hqn : q = nm
    · subst q; simp [H2, LkHeapMap.erase, LkHeapMap.insert, hnmNeS, hHnmN]
    · simp [H2, LkHeapMap.erase, LkHeapMap.insert, hqn]
  have hErS : (H.insert s sObj).erase s = H := by
    funext q; by_cases hqs : q = s
    · subst q; simp [LkHeapMap.erase, hHsN]
    · simp [LkHeapMap.erase, LkHeapMap.insert, hqs]
  let PostH : LkHeapMap → Prop := fun H' =>
    H' = H ∨ H' = H.insert s { sObj with hdr := { sObj.hdr with rc := lkRcStuckSt } }
  refine Or.inl (Or.inr ⟨H2, LkPersistMap.empty, ext, F, hFr, hm,
    Or.inr (Or.inr ⟨nmObj, 1, PostH, by simp [H2, LkHeapMap.insert], hrcNm, ?_,
      fun H' m' hp hm' => hQ H' m' hp hm'⟩)⟩)
  unfold LkWorklistDropOomSafe LkDecChildrenOomPost
  rw [hchNm, hErNm]; simp only [LkDecChildrenOomPost]
  unfold LkDecChildOomPost
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
  dsimp only
  have hnotSc : ¬ (s = 0#64 ∨ isTaggedScalar s = true) := fun h =>
    h.elim hs0 (fun h1 => by rw [hsNs] at h1; cases h1)
  rw [ite_eq_right hnotSc]
  dsimp only [LkPersistMap.empty]; simp only [LkHeapMap.insert, ↓reduceIte, hrcS]
  refine ⟨Or.inr ⟨[], s, sObj, rfl, by simp, ?_⟩,
    Or.inl ⟨trivial, trivial, Or.inr (by
      funext q; by_cases hqs : q = s
      · subst q; simp [LkHeapMap.insert]
      · simp [LkHeapMap.insert, hqs])⟩⟩
  unfold LkWorklistDropOomSafe LkDecChildrenOomPost
  rw [hchS]; refine ⟨rfl, ?_, Or.inl hErS⟩
  funext q; by_cases hqs : q = s
  · subst hqs; simp [LkHeapMap.erase, LkHeapMap.empty]
  · simp [LkHeapMap.erase, LkHeapMap.insert, LkHeapMap.empty, hqs]

private abbrev witFreshSObj : LkHeapObj :=
  { hdr := lkStrHdr, cap := allocCap 46, pay := .string 14 14 13 lkKernelFreshBytes }

private abbrev witFreshNmObj (s hashV : BitVec 64) : LkHeapObj :=
  { hdr := lkMkCtorHdr 1 2 8, cap := allocCap 32,
    pay := .ctor [1#64, s] (scalarToBytes i64 hashV) }

/-- Post-`lkTcStateInitExtSpec` concrete `delCap = 16` state carrying freshly allocated `rc = 1`
`"_kernel_fresh"` `(nm, s)` outside `H` (`extraObjs = 2`), ready for BOTH
`FullWpL1Dec.sfTcStateDestroyGenSpec` AND `UnivArenaDriverWpExt.lkTcStateDestroyExtSpec`! -/
private def WitDel16Inited (rt stRaw pool envP ver : BitVec 64)
    (H : LkHeapMap) (ext : AllocMap) (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (s nm hashV : BitVec 64)
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 2
      ((ext.insert s (allocCap 46)).insert nm (allocCap 32)) 0),
    s ≠ 0#64 ∧ isTaggedScalar s = false ∧ s.toNat % 16 = 0 ∧
    nm ≠ 0#64 ∧ isTaggedScalar nm = false ∧ nm.toNat % 16 = 0 ∧
    nm ≠ s ∧ H s = none ∧ H nm = none ∧ ext s = none ∧ ext nm = none ∧
    s ≠ w.rm.delStack ∧ nm ≠ w.rm.delStack ∧
    w.rm.delCap = 16 ∧ w.rm.delLen = 0 ∧ 2 ≤ w.rm.liveObjs ∧ w.rm.liveObjs < 2 ^ 62 + 2 ∧
    (∀ q o, H q = some o → LkObjCsSzWf o) ∧
    (w.mem ⋆ (witFreshNmObj s hashV).atPtr nm ⋆ witFreshSObj.atPtr s ⋆
     cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
     sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
     lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
     lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
     lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
     lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
     lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
     lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
     lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
     cell64 (stRaw + 208#64) (lkTcEnvVerTag envP ver) ⋆ F) m

private theorem witDel16Inited_to_cleanMem {rt stRaw pool envP ver : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (h : WitDel16Inited rt stRaw pool envP ver H ext F m) :
    (LkLiveHeapExtCore rt H ⋆ sfTcStateCleanMem stRaw rt pool envP ⋆ F) m ∧
    sfTcStatePrivOwn rt stRaw m := by
  obtain ⟨s, nm, hashV, w, hs0, hsNs, hsAl, hnm0, hnmNs, hnmAl, hnmNeS, _, _, _, _, _, _,
    hdc, hdl, _, _, hcs, hm⟩ := h
  have hMap0 : ∀ mp : BitVec 64, ∀ mx, lkExprMapHdrMem mp 0#64 0#64 0#64 mx →
      sfCleanExprMapMem mp mx := fun mp mx hx => ⟨0#64, 0#64, 0#64, by simp [hx]⟩
  have hPset0 : ∀ sp : BitVec 64, ∀ mx, lkExprPsetHdrMem sp 0#64 0#64 0#64 mx →
      sfCleanExprPsetMem sp mx := fun sp mx hx => ⟨0#64, 0#64, 0#64, by simp [hx]⟩
  have hNgPriv : ∀ mx, ((witFreshNmObj s hashV).atPtr nm ⋆ witFreshSObj.atPtr s) mx →
      sfCleanNgenPrivMem nm mx := fun mx hx =>
    Or.inr ⟨s, hashV, hnm0, hnmNs, hnmAl, hs0, hsNs, hsAl, hnmNeS, hx⟩
  have hClean : (sfTcStateCleanMem stRaw rt pool envP ⋆ (w.mem ⋆ F)) m := by
    refine sep_mono (P' := sfTcStateCleanMem stRaw rt pool envP) ?_
      (by fperm hm : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
        cell64 (stRaw + 16#64) envP ⋆ sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
        ((witFreshNmObj s hashV).atPtr nm ⋆ witFreshSObj.atPtr s) ⋆
        lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
        lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
        lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
        lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
        lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
        lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
        lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP ver)) ⋆ (w.mem ⋆ F)) m)
    intro mx hmx
    refine ⟨nm, 0#64, lkTcEnvVerTag envP ver, ?_⟩
    have h1 := sep_mono (fun _ => hNgPriv _) (by fperm hmx :
      (((witFreshNmObj s hashV).atPtr nm ⋆ witFreshSObj.atPtr s) ⋆ _) mx)
    have h2 := sep_mono (fun _ => hMap0 (stRaw + 40#64) _) (by fperm h1 :
      (lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ _) mx)
    have h3 := sep_mono (fun _ => hMap0 (stRaw + 64#64) _) (by fperm h2 :
      (lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ _) mx)
    have h4 := sep_mono (fun _ => hMap0 (stRaw + 88#64) _) (by fperm h3 :
      (lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ _) mx)
    have h5 := sep_mono (fun _ => hMap0 (stRaw + 112#64) _) (by fperm h4 :
      (lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ _) mx)
    have h6 := sep_mono (fun _ => hMap0 (stRaw + 136#64) _) (by fperm h5 :
      (lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ _) mx)
    have h7 := sep_mono (fun _ => hPset0 (stRaw + 160#64) _) (by fperm h6 :
      (lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆ _) mx)
    have h8 := sep_mono (fun _ => hPset0 (stRaw + 184#64) _) (by fperm h7 :
      (lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆ _) mx)
    fperm h8
  have hCore : (LkLiveHeapExtCore rt H ⋆ sfTcStateCleanMem stRaw rt pool envP ⋆ F) m := by
    have h1 : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs) ⋆
        (sfTcStateCleanMem stRaw rt pool envP ⋆ F)) m := by
      dsimp only [LkZoneCoreData.mem, lkHeapObjsMem] at hClean; fperm hClean
    have hCore2 : (LkLiveHeapExtCore rt H ⋆ (sfTcStateCleanMem stRaw rt pool envP ⋆ F)) m :=
      sep_mono (P' := LkLiveHeapExtCore rt H) (fun _ hc =>
        ⟨w.regs, w.live, w.rm, w.addrs, w.dsRest, w.dsCapBytes, w.nd, w.domH,
         fun p o hp =>
           let hw := w.objWf p o (Or.inl hp)
           ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hcs p o hp, hw.2.2.2.2.2.2⟩,
         hdl, w.cap0, fun hpos =>
           let hc0 := w.capPos hpos
           ⟨hc0.1, by simpa using hc0.2.2.2.2, hc0.2.2.1, hc0.2.2.2.1, hc0.2.1⟩, hc⟩) h1
    fperm hCore2
  have hLvNm : w.live nm = some (allocCap 32) := w.extra nm _ (AllocMap.insert_self _ _ _)
  have hLvS : w.live s = some (allocCap 46) :=
    w.extra s _ (by rw [AllocMap.insert_ne _ (Ne.symm hnmNeS)]; exact AllocMap.insert_self _ _ _)
  have hPriv : sfTcStatePrivOwn rt stRaw m := by
    refine ⟨w.regs, w.live, _, by dsimp only [LkZoneCoreData.mem] at hm; fperm hm,
      fun ngPfx Rng hNg _ => ?_, fun off hoff es cap _ hHdr hes => ?_,
      fun off hoff es cap _ hHdr hes => ?_⟩
    · have hngEq : ngPfx = nm :=
        sfCell64_agree hNg (by unfold sfNameGenMem at hm; fperm hm)
      subst ngPfx
      refine ⟨hLvNm, fun s0 Rs hS0 => ?_⟩
      obtain ⟨_, _, hNAt⟩ := sfNameMkStr_ctorObj_atPtr (p := nm) (pre := 1#64) (s := s)
        (hash := hashV) (cap2 := allocCap 32) (by decide) (by decide)
      obtain ⟨_, hCell⟩ : ∃ R2, (cell64 (nm + 16#64) s ⋆ R2) m := by
        dsimp only [witFreshNmObj] at hm; rw [hNAt] at hm; framecalc using hm
      have hsEq : s0 = s := sfCell64_agree hS0 hCell
      subst s0; exact hLvS
    · exfalso; apply hes
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
        exact sfCell64_agree (by fperm hHdr) (by unfold lkExprMapHdrMem at hm; fperm hm)
    · exfalso; apply hes
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl <;>
        exact sfCell64_agree (by fperm hHdr) (by unfold lkExprPsetHdrMem at hm; fperm hm)
  exact ⟨hCore, hPriv⟩

private theorem witDel16_tcStateInit {rt stRaw pool envP ver : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (henv : envP ≠ 0#64)
    (hFr : LkExtFramed ext (cell64 (envP + 40#64) ver ⋆ region stRaw 216 ⋆ F))
    (hm : (WitDel16Zone rt H ext ⋆ region stRaw 216 ⋆ cell64 (envP + 40#64) ver ⋆ F) m)
    (hOom : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      region stRaw 216 ⋆ cell64 (envP + 40#64) ver ⋆ F) m' → Q (0#32, ()) m')
    (hOk : ∀ m', WitDel16Inited rt stRaw pool envP ver H ext (cell64 (envP + 40#64) ver ⋆ F) m' →
      Q (1#32, ()) m') :
    lkTcStateInitExtSpec (stRaw, rt, pool, envP, ()) m Q (fun _ _ _ _ => False) := by
  let Rest0 := WitDel16Zone rt H ext ⋆ F
  refine ⟨ver, Rest0, by rw [ite_eq_right henv]; dsimp only [Rest0]; fperm hm, fun m1 hm1 => ?_⟩
  rw [ite_eq_right henv] at hm1
  let stNoNg : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
    lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP ver)
  have hPreEq : lkTcStateInitPreNgen stRaw rt pool envP (lkTcEnvVerTag envP ver) =
      (region (stRaw + 24#64) 16 ⋆ stNoNg) := by
    funext x; apply propext
    unfold lkTcStateInitPreNgen lkExprMapMem lkExprPsetMem
    dsimp only [stNoNg, lkExprMapHdrMem, lkExprPsetHdrMem]; constructor <;> intro hx <;> fperm hx
  rw [hPreEq] at hm1
  obtain ⟨mW, mR, huW, hdW, ⟨w, hdc, hdl, hlo, hcs, hmW⟩, hmR⟩ := sep_iff.mp
    (by dsimp only [Rest0] at hm1; fperm hm1 :
      (WitDel16Zone rt H ext ⋆ (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆
        cell64 (envP + 40#64) ver ⋆ F)) m1)
  let Rw := lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
    lkHeapObjsMem LkHeapMap.empty []
  have hm1Flat : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      region (stRaw + 24#64) 16 ⋆ (Rw ⋆ stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F)) m1 := by
    have t := sep_iff.mpr ⟨mW, mR, huW, hdW, hmW, hmR⟩
    dsimp only [LkZoneCoreData.mem, Rw] at t ⊢; fperm t
  have hToReg : ∀ (ngP : BitVec 64) (R' : Mem 64 → Prop) mx,
      (lkNameGenMem (stRaw + 24#64) ngP 0#64 ⋆ stNoNg ⋆ R') mx → (region stRaw 216 ⋆ R') mx := by
    intro ngP R' mx hmx
    exact sep_mono (P' := region stRaw 216) (fun _ h => lkTcStateClean_region216 h)
      (by dsimp only [stNoNg] at hmx
          change (sfNameGenMem (stRaw + 24#64) ngP 0#64 ⋆ _ ⋆ R') mx at hmx
          fperm hmx : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
            cell64 (stRaw + 16#64) envP ⋆ sfNameGenMem (stRaw + 24#64) ngP 0#64 ⋆
            lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
            lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
            lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
            lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
            lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
            lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
            lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
            cell64 (stRaw + 208#64) (lkTcEnvVerTag envP ver)) ⋆ R') mx)
  refine ⟨w.regs, w.live, w.rm, Rw ⋆ stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F, hm1Flat,
    fun mOom _ hmOom => ?_, fun s m2 hs => ?_⟩
  · simp only [↓reduceIte]
    have hReg := hToReg 1#64 (w.mem ⋆ cell64 (envP + 40#64) ver ⋆ F) mOom
      (by dsimp only [LkZoneCoreData.mem, Rw] at hmOom ⊢; fperm hmOom)
    have h2z : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        region stRaw 216 ⋆ cell64 (envP + 40#64) ver ⋆ F) mOom := by
      have t := witDel16Zone_to_twoZoneExt (sep_mono (fun _ hx => ⟨w, hdc, hdl, hlo, hcs, hx⟩)
        (by fperm hReg : (w.mem ⋆ (region stRaw 216 ⋆ cell64 (envP + 40#64) ver ⋆ F)) mOom))
      fperm t
    exact hOom mOom h2z
  · rcases hs with ⟨regs1, cap1, _, hs0, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2⟩
    subst hcap1
    have hcap1Fit : allocCap 46 ≤ 2 ^ 64 := by decide
    obtain ⟨hSWf, hSCs, hSAtEq⟩ := sfKernelFresh_strObj_atPtr (s := s) h46 hcap1Fit
    let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := allocCap 46, pay := .string 14 14 13 lkKernelFreshBytes }
    have hSMem : lkStringMemAt s (lkKernelFreshBytes.take 13) m2 := by
      have hsp : bytes (s + 32#64) lkKernelFreshBytes =
          (bytes (s + 32#64) (lkKernelFreshBytes.take 13) ⋆
           bytes (s + 32#64 + BitVec.ofNat 64 (lkKernelFreshBytes.take 13).length) [0]) := by
        have hlen : lkKernelFreshBytes = lkKernelFreshBytes.take 13 ++ [0] := by decide
        rw [hlen]; unfold bytes; exact Mem.At_append_sep _ _ _ (by decide)
      rw [hsp] at hm2
      refine ⟨by decide,
        bytes (s + 32#64 + BitVec.ofNat 64 (lkKernelFreshBytes.take 13).length) [0] ⋆
        MultiHeapInv rt regs1 (w.live.insert s (allocCap 46)) ⋆
        lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆ cell64 (s + 16#64) 14#64 ⋆
        cell64 (s + 24#64) 13#64 ⋆ region (s + 46#64) (allocCap 46 - 46) ⋆
        region (stRaw + 24#64) 16 ⋆ Rw ⋆ stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F, ?_⟩
      rw [show BitVec.ofNat 64 ((lkKernelFreshBytes.take 13).length + 1) = 14#64 by decide]
      fperm hm2
    have hLo1 : (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat = w.rm.liveObjs + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hHsN : H s = none := by
      cases h : H s with
      | none => rfl
      | some o => have := (w.objWf s o (Or.inl h)).2.2.2.2.1; rw [hlvNoneS] at this; cases this
    have hExtSN : ext s = none := by
      cases h : ext s with
      | none => rfl
      | some c => have := w.extra s c h; rw [hlvNoneS] at this; cases this
    have hNeOldS : ∀ q c, w.live q = some c → q ≠ s := fun q c hq heq => by
      subst heq; rw [hlvNoneS] at hq; cases hq
    have hSNeds : s ≠ w.rm.delStack :=
      Ne.symm (hNeOldS _ _ (w.capPos (by omega)).2.1)
    let rm1 : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    let w1H : LkZoneCoreData rt (H.insert s sObj) [] LkHeapMap.empty 0 ext 0 :=
      { regs := regs1
        live := w.live.insert s (allocCap 46)
        rm := rm1
        addrs := s :: w.addrs
        dsRest := w.dsRest
        dsCapBytes := w.dsCapBytes
        nd := List.nodup_cons.mpr ⟨(fun hin => by
          obtain ⟨o, ho⟩ := (w.domH s).mpr hin; rw [hHsN] at ho; cases ho), w.nd⟩
        qnd := List.nodup_nil
        disjHQ := fun _ => Or.inr rfl
        domH := fun q => by
          by_cases hqs : q = s
          · subst q; simp [LkHeapMap.insert]
          · simp [LkHeapMap.insert, hqs, w.domH q]
        domQ := w.domQ
        delLen := w.delLen
        delLe := w.delLe
        hMinCap := w.hMinCap
        liveObjs := by dsimp only [rm1]; rw [hLo1, w.liveObjs]; simp
        cap0 := fun h => w.cap0 h
        capPos := fun hpos =>
          let hc := w.capPos hpos
          ⟨hc.1, by rw [AllocMap.insert_ne _ (hNeOldS _ _ hc.2.1)]; exact hc.2.1, hc.2.2⟩
        extra := fun q c hq => by
          have hl := w.extra q c hq
          rw [AllocMap.insert_ne _ (hNeOldS q c hl)]; exact hl
        objWf := fun q o hqo => by
          have hqH := hqo.elim id (fun h => by cases h)
          by_cases hqs : q = s
          · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hqH; subst hqH
            exact ⟨hs0, hsNs, hsAl, by decide, AllocMap.insert_self _ _ _, hSWf,
              fun _ _ h => by cases h⟩
          · simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hqH
            have hw := w.objWf q o (Or.inl hqH)
            refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
              by rw [AllocMap.insert_ne _ (hNeOldS q o.cap hw.2.2.2.2.1)]; exact hw.2.2.2.2.1,
              hw.2.2.2.2.2.1, fun mpD lc hmb => ?_⟩
            have hm0 := hw.2.2.2.2.2.2 mpD lc hmb
            exact ⟨hm0.1, hm0.2.1,
              by rw [AllocMap.insert_ne _ (hNeOldS mpD lc hm0.2.2)]; exact hm0.2.2⟩
        liveDom := fun q => by
          by_cases hqs : q = s
          · subst q; exact ⟨fun _ => Or.inl List.mem_cons_self,
              fun _ => ⟨allocCap 46, AllocMap.insert_self _ _ _⟩⟩
          · rw [AllocMap.insert_ne _ hqs, w.liveDom q]
            simp only [List.mem_cons, hqs, false_or]
            constructor
            · rintro (h | h | h | h | ⟨q0, o0, lc, hqo, hmb⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q0, o0, lc, ?_, hmb⟩)))
                rcases hqo with hq0 | hq0
                · have hne : q0 ≠ s := fun heq => by rw [heq, hHsN] at hq0; cases hq0
                  exact Or.inl (by simp [LkHeapMap.insert, hne, hq0])
                · cases hq0
            · rintro (h | h | h | h | ⟨q0, o0, lc, hqo, hmb⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q0, o0, lc, ?_, hmb⟩)))
                rcases hqo with hq0 | hq0
                · by_cases hq0s : q0 = s
                  · subst q0; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq0
                    subst hq0; cases hmb
                  · simp only [LkHeapMap.insert, hq0s, ↓reduceIte] at hq0; exact Or.inl hq0
                · cases hq0 }
    refine ⟨1723#64, lkKernelFreshBytes.take 13, regs1, w.live.insert s (allocCap 46), rm1,
      sObj.atPtr s ⋆ Rw ⋆ region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F,
      by simp [lkNameHashAt, isTaggedScalar], hSMem,
      by dsimp only [sObj, rm1] at hSAtEq ⊢; rw [hSAtEq]; fperm hm2,
      fun mOom _ hmOom => ?_, fun nm m3 hnm => ?_⟩
    · -- OOM-2 (`MultiMayOom regs1 32`): dec `1#64` (scalar) + dec `s` (0 children)
      have hFrPre : LkExtFramed ext
          (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F) := by
        intro q c hq mx hmx
        obtain ⟨vsNg, hlenNg, hmNg⟩ := sf_region_split_u64s (base := stRaw + 24#64) (n := 2)
          (by decide) (by fperm hmx : (region (stRaw + 24#64) (2 * 8) ⋆ _) mx)
        rcases vsNg with _ | ⟨n0, _ | ⟨n1, _ | _⟩⟩ <;>
          simp only [List.length_cons, List.length_nil] at hlenNg <;> try omega
        have hrg : (cell64 (envP + 40#64) ver ⋆ region stRaw 216 ⋆ F) mx := by
          have hng : (sfNameGenMem (stRaw + 24#64) n0 n1 ⋆
              stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F) mx := by
            simp only [array64_cons, array64_nil, sep_emp] at hmNg
            unfold sfNameGenMem; fperm hmNg
          have hSt := sep_mono (P' := region stRaw 216) (fun _ hx => lkTcStateClean_region216 hx)
            (by dsimp only [stNoNg] at hng; fperm hng :
              ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
                sfNameGenMem (stRaw + 24#64) n0 n1 ⋆
                lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
                lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
                lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
                lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
                lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
                lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
                lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
                cell64 (stRaw + 208#64) (lkTcEnvVerTag envP ver)) ⋆
               (cell64 (envP + 40#64) ver ⋆ F)) mx)
          fperm hSt
        exact hFr q c hq mx hrg
      have h2z1 : (LkTwoZoneExtInv rt (H.insert s sObj) LkPersistMap.empty ext ⋆
          (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F)) mOom := by
        have hObjs : lkHeapObjsMem (H.insert s sObj) (s :: w.addrs) =
            (sObj.atPtr s ⋆ lkHeapObjsMem H w.addrs) := by
          have hEq : ∀ xs, s ∉ xs → lkHeapObjsMem (H.insert s sObj) xs = lkHeapObjsMem H xs := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons a tl ih =>
              intro hni
              have has : a ≠ s := fun h => hni (h ▸ List.mem_cons_self)
              unfold lkHeapObjsMem
              rw [show (H.insert s sObj) a = H a by simp [LkHeapMap.insert, has],
                ih (fun hm => hni (List.mem_cons_of_mem _ hm))]
          have hsn : s ∉ w.addrs := fun hin => by
            obtain ⟨o, ho⟩ := (w.domH s).mpr hin; rw [hHsN] at ho; cases ho
          change (match (H.insert s sObj) s with | some o => o.atPtr s | none => fun _ => False) ⋆
            lkHeapObjsMem (H.insert s sObj) w.addrs = _
          rw [show (H.insert s sObj) s = some sObj by simp [LkHeapMap.insert], hEq w.addrs hsn]
        have hCore1 : (LkZoneCoreInv rt (H.insert s sObj) [] LkHeapMap.empty 0 ext 0 ⋆
            (LkPersistMem LkPersistMap.empty ⋆
             (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F))) mOom :=
          lkZoneCore_pack w1H (by
            rw [wit_emptyPersist_eq_emp, emp_sep]
            dsimp only [LkZoneCoreData.mem, w1H, Rw] at hmOom ⊢
            rw [hObjs, show lkDelStackMem rm1 [] w.dsRest w.dsCapBytes =
              lkDelStackMem w.rm [] w.dsRest w.dsCapBytes from rfl]; fperm hmOom)
        exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hCore1⟩
      refine Or.inl (Or.inr ⟨H.insert s sObj, LkPersistMap.empty, ext,
        region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F,
        hFrPre, h2z1, Or.inr (Or.inl ⟨Or.inr (Or.inl (by decide)), fun m2a hm2a => ?_⟩)⟩)
      have hDecEq : (H.insert s sObj).decSharedAt 1#64 = H.insert s sObj := by
        unfold LkHeapMap.decSharedAt
        have h1N : (H.insert s sObj) 1#64 = none := by
          have h1s : (1#64 : BitVec 64) ≠ s := fun h => by rw [← h] at hsNs; cases hsNs
          simp only [LkHeapMap.insert, h1s, ↓reduceIte]
          cases ho : H 1#64 with
          | none => rfl
          | some o =>
            have hns1 := (w.objWf 1#64 o (Or.inl ho)).2.1
            have : isTaggedScalar 1#64 = true := by decide
            rw [this] at hns1; cases hns1
        rw [h1N]
      rw [hDecEq] at hm2a
      refine wit_drop_sObj_oom hFrPre hHsN (by simp [sObj, lkStrHdr, lkRcIsLastRef]) rfl hm2a
        fun m3a hm3a => ?_
      refine ⟨LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F,
        by fperm hm3a, ?_⟩
      rw [ite_eq_left rfl]; intro m4a hm4a; simp only [↓reduceIte]
      have hReg4 := hToReg 1#64 (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        cell64 (envP + 40#64) ver ⋆ F) m4a (by fperm hm4a)
      exact hOom m4a (by fperm hReg4)
    · -- Success branch (`nm` allocated, `rc = 1` `"_kernel_fresh"`!)
      rcases hnm with ⟨regs2, cap2, _, hnm0, hnmAl, hnmNs, h32, hcap2, hlvNoneNm, hm3⟩
      subst hcap2
      have hcap2Fit : allocCap 32 ≤ 2 ^ 64 := by decide
      let hashV := lkMixHash 1723#64 (lkHashStrBytes (lkKernelFreshBytes.take 13) 11#64)
      obtain ⟨_, _, hNAtEq⟩ := sfNameMkStr_ctorObj_atPtr (p := nm) (pre := 1#64) (s := s)
        (hash := hashV) (cap2 := allocCap 32) h32 hcap2Fit
      let nmObj : LkHeapObj := witFreshNmObj s hashV
      have hnmNeS : nm ≠ s := fun heq => by
        subst heq; simp [AllocMap.insert] at hlvNoneNm
      have hlvWNoneNm : w.live nm = none := by
        rwa [AllocMap.insert_ne _ hnmNeS] at hlvNoneNm
      have hHnmN : H nm = none := by
        cases h : H nm with
        | none => rfl
        | some o => have := (w.objWf nm o (Or.inl h)).2.2.2.2.1; rw [hlvWNoneNm] at this; cases this
      have hExtNmN : ext nm = none := by
        cases h : ext nm with
        | none => rfl
        | some c => have := w.extra nm c h; rw [hlvWNoneNm] at this; cases this
      have hNeOldNm : ∀ q c, w.live q = some c → q ≠ nm := fun q c hq heq => by
        subst heq; rw [hlvWNoneNm] at hq; cases hq
      have hNmNeDs : nm ≠ w.rm.delStack :=
        Ne.symm (hNeOldNm _ _ (w.capPos (by omega)).2.1)
      have hLo2 : (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat = w.rm.liveObjs + 2 := by
        dsimp only [rm1]; rw [hLo1, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      let rm2 : LkRtMeta :=
        { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat }
      let w2 : LkZoneCoreData rt H [] LkHeapMap.empty 2
          ((ext.insert s (allocCap 46)).insert nm (allocCap 32)) 0 :=
        { regs := regs2
          live := (w.live.insert s (allocCap 46)).insert nm (allocCap 32)
          rm := rm2
          addrs := w.addrs
          dsRest := w.dsRest
          dsCapBytes := w.dsCapBytes
          nd := w.nd
          qnd := List.nodup_nil
          disjHQ := w.disjHQ
          domH := w.domH
          domQ := w.domQ
          delLen := w.delLen
          delLe := w.delLe
          hMinCap := w.hMinCap
          liveObjs := by dsimp only [rm2]; rw [hLo2, w.liveObjs]
          cap0 := fun h => w.cap0 h
          capPos := fun hpos =>
            let hc := w.capPos hpos
            ⟨hc.1, by
              rw [AllocMap.insert_ne _ (hNeOldNm _ _ hc.2.1),
                AllocMap.insert_ne _ (hNeOldS _ _ hc.2.1)]
              exact hc.2.1, hc.2.2⟩
          extra := fun q c hq => by
            by_cases hqn : q = nm
            · subst q; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hq
              subst hq; exact AllocMap.insert_self _ _ _
            · rw [AllocMap.insert_ne _ hqn] at hq ⊢
              by_cases hqs : q = s
              · subst q; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hq
                subst hq; exact AllocMap.insert_self _ _ _
              · rw [AllocMap.insert_ne _ hqs] at hq ⊢; exact w.extra q c hq
          objWf := fun q o hqo =>
            let hw := w.objWf q o hqo
            ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, by
              rw [AllocMap.insert_ne _ (hNeOldNm q o.cap hw.2.2.2.2.1),
                AllocMap.insert_ne _ (hNeOldS q o.cap hw.2.2.2.2.1)]
              exact hw.2.2.2.2.1, hw.2.2.2.2.2.1,
              fun mpD lc hmb =>
                let hm0 := hw.2.2.2.2.2.2 mpD lc hmb
                ⟨hm0.1, hm0.2.1, by
                  rw [AllocMap.insert_ne _ (hNeOldNm mpD lc hm0.2.2),
                    AllocMap.insert_ne _ (hNeOldS mpD lc hm0.2.2)]
                  exact hm0.2.2⟩⟩
          liveDom := fun q => by
            by_cases hqn : q = nm
            · subst q
              exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨allocCap 32,
                  AllocMap.insert_self _ _ _⟩))),
                fun _ => ⟨allocCap 32, AllocMap.insert_self _ _ _⟩⟩
            · rw [AllocMap.insert_ne _ hqn]
              by_cases hqs : q = s
              · subst q
                exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨allocCap 46,
                    by rw [AllocMap.insert_ne _ (Ne.symm hnmNeS)]
                       exact AllocMap.insert_self _ _ _⟩))),
                  fun _ => ⟨allocCap 46, AllocMap.insert_self _ _ _⟩⟩
              · rw [AllocMap.insert_ne _ hqs, w.liveDom q]
                dsimp only [rm2, rm1]
                simp only [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqs] }
      refine ⟨w2.mem ⋆ nmObj.atPtr nm ⋆ sObj.atPtr s ⋆ stNoNg ⋆ cell64 (envP + 40#64) ver ⋆ F,
        by dsimp only [LkZoneCoreData.mem, w2, Rw, nmObj, rm2] at hm3 hNAtEq ⊢
           rw [hNAtEq, show lkDelStackMem { rm1 with
               liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } [] w.dsRest w.dsCapBytes =
             lkDelStackMem w.rm [] w.dsRest w.dsCapBytes from rfl]; fperm hm3, ?_⟩
      rw [ite_eq_right hnm0]
      intro m4 hm4
      dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      refine hOk m4 ⟨s, nm, hashV, w2, hs0, hsNs, hsAl, hnm0, hnmNs, hnmAl, hnmNeS,
        hHsN, hHnmN, hExtSN, hExtNmN, hSNeds, hNmNeDs, hdc, hdl, by dsimp only [w2, rm2]; omega,
        by dsimp only [w2, rm2]; omega, hcs, ?_⟩
      dsimp only [stNoNg, nmObj, sObj] at hm4
      unfold lkNameGenMem at hm4; unfold sfNameGenMem
      fperm hm4

private theorem witDel16_tcStateDestroyGen {rt stRaw pool envP ver : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (h : WitDel16Inited rt stRaw pool envP ver H ext F m)
    (hQ : ∀ m', (WitDel16Zone rt H ext ⋆ region stRaw 216 ⋆ F) m' → Q () m') :
    sfTcStateDestroyGenSpec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨s, nm, hashV, w, hs0, hsNs, _, hnm0, hnmNs, _, hnmNeS, hHsN, hHnmN, hExtSN, hExtNmN,
    hSNeds, hNmNeDs, hdc, hdl, hloGe, hloLt, hcs, hm⟩ := h
  obtain ⟨hSWf, _, hSAt⟩ := sfKernelFresh_strObj_atPtr (s := s) (cap1 := allocCap 46)
    (by decide) (by decide)
  obtain ⟨hNWf, _, hNAt⟩ := sfNameMkStr_ctorObj_atPtr (p := nm) (pre := 1#64) (s := s)
    (hash := hashV) (cap2 := allocCap 32) (by decide) (by decide)
  have hcapPos := w.capPos (by omega : 0 < w.rm.delCap)
  have hdsLen : w.dsRest.length = 16 := by have := hcapPos.2.2.2.2; simp at this; omega
  have hdsEmpty : lkDelStackMem w.rm [] w.dsRest w.dsCapBytes =
      (array64 w.rm.delStack w.dsRest ⋆
       region (w.rm.delStack + 128#64) (w.dsCapBytes - 128)) := by
    unfold lkDelStackMem; rw [ite_eq_right (by omega), hdc]
    simp only [Nat.mul_comm 16 8, show 8 * 16 = 128 from rfl]; rfl
  let stRest : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
    lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP ver) ⋆ F
  have hLvNm : w.live nm = some (allocCap 32) := w.extra nm _ (AllocMap.insert_self _ _ _)
  have hLvS : w.live s = some (allocCap 46) :=
    w.extra s _ (by rw [AllocMap.insert_ne _ (Ne.symm hnmNeS)]; exact AllocMap.insert_self _ _ _)
  refine ⟨rt, _, by fperm hm, nm, 0#64, _, by fperm hm, fun m1 hm1 => ?_⟩
  -- Free `rc = 1` `nm` -> pushes `rc = 1` `s` onto `del_stack[0]` -> drains `s`!
  have hm1U : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      array64 w.rm.delStack w.dsRest ⋆ region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
      lkHeapObjsMem H w.addrs ⋆
      LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
      cell64 (nm + 8#64) 1#64 ⋆ cell64 (nm + 16#64) s ⋆ cell64 (nm + 24#64) hashV ⋆
      region (nm + 32#64) (allocCap 32 - 32) ⋆ witFreshSObj.atPtr s ⋆
      sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest) m1 := by
    dsimp only [LkZoneCoreData.mem, lkHeapObjsMem, stRest] at hm1 ⊢
    rw [hdsEmpty, hNAt] at hm1; fperm hm1
  refine Or.inr ⟨hnm0, hnmNs, lkMkCtorHdr 1 2 8, _, 2, rfl, by fperm hm1U, ?_⟩
  -- Iteration 1 (`n = 2`, `cur = nm`): drop children `[1#64, s]`
  refine ⟨lkMkCtorHdr 1 2 8, _, by fperm hm1U, ?_⟩
  rw [ite_eq_right (by decide : (lkMkCtorHdr 1 2 8).tag ≠ 249#8)]
  refine ⟨by decide, [1#64, s], rfl, ?_⟩
  -- Child 0 (`1#64`, scalar)
  refine ⟨⟨_, by rw [show nm + 8#64 + BitVec.ofNat 64 (0 * 8) = nm + 8#64 by simp]; fperm hm1U⟩, ?_⟩
  dsimp only [sfCps, sfDecChildGenSpec]
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
  refine ⟨rfl, _, by rw [show nm + 8#64 + BitVec.ofNat 64 (0 * 8) = nm + 8#64 by simp]; fperm hm1U,
    fun m2 hm2 => ?_⟩
  rw [show nm + 8#64 + BitVec.ofNat 64 (0 * 8) = nm + 8#64 by simp] at hm2
  -- Child 1 (`s`, `rc = 1` -> `sfDelPushFast16Spec`)
  have ha16 : nm + 8#64 + BitVec.ofNat 64 (1 * 8) = nm + 16#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨⟨_, by rw [ha16]; fperm hm2⟩, ?_⟩
  dsimp only [sfCps, sfDecChildGenSpec]
  rw [ite_eq_right (fun h => h.elim hs0 (fun ht => by rw [hsNs] at ht; cases ht))]
  obtain ⟨Rs2, hRs2⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆ R) m2 := by
    dsimp only [witFreshSObj] at hm2; rw [hSAt] at hm2; framecalc using hm2
  refine ⟨lkStrHdr, Rs2, hRs2, ?_⟩
  rw [ite_eq_left (show lkStrHdr.rc = 1#32 by decide)]
  refine Or.inr ⟨w.rm, w.dsRest, _, by omega, hdc, hdsLen, by fperm hm2, fun m3 hm3 => ?_⟩
  refine ⟨rfl, rfl, _, by rw [ha16]; fperm hm3, fun m4 hm4 => ?_⟩
  rw [ha16] at hm4
  -- Finish dropping `nm`'s children, merge `nm`'s payload to `region (nm+8) (cap2-8)`, free `nm`
  have hNmReg : (cell64 nm (lkMkCtorHdr 1 2 8).toWord ⋆ region (nm + 8#64) (allocCap 32 - 8) ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt { w.rm with delLen := w.rm.delLen + 1 } ⋆
      array64 w.rm.delStack (w.dsRest.set w.rm.delLen s) ⋆
      region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
      lkHeapObjsMem H w.addrs ⋆ witFreshSObj.atPtr s ⋆
      sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest) m4 := by
    let nm1 : LkHeapObj := witFreshNmObj 1#64 hashV
    obtain ⟨hN1Wf, _, hN1At⟩ := sfNameMkStr_ctorObj_atPtr (p := nm) (pre := 1#64) (s := 1#64)
      (hash := hashV) (cap2 := allocCap 32) (by decide) (by decide)
    have hPay : (nm1.pay.atPtr nm (allocCap 32) ⋆
        (cell64 nm (lkMkCtorHdr 1 2 8).toWord ⋆
         MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt { w.rm with delLen := w.rm.delLen + 1 } ⋆
         array64 w.rm.delStack (w.dsRest.set w.rm.delLen s) ⋆
         region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
         lkHeapObjsMem H w.addrs ⋆ witFreshSObj.atPtr s ⋆
         sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest)) m4 := by
      have hAt : (nm1.atPtr nm ⋆
          (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt { w.rm with delLen := w.rm.delLen + 1 } ⋆
           array64 w.rm.delStack (w.dsRest.set w.rm.delLen s) ⋆
           region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
           lkHeapObjsMem H w.addrs ⋆ witFreshSObj.atPtr s ⋆
           sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest)) m4 := by
        dsimp only [nm1] at hN1At ⊢; rw [hN1At]; fperm hm4
      change ((cell64 nm (lkMkCtorHdr 1 2 8).toWord ⋆
        nm1.pay.atPtr nm (allocCap 32)) ⋆ _) m4 at hAt
      fperm hAt
    have hPr := sep_mono (P' := region (nm + 8#64) (allocCap 32 - 8))
      (fun _ hx => lkObjPayload_to_region hN1Wf rfl hx) hPay
    fperm hPr
  let Rnm : Mem 64 → Prop :=
    array64 w.rm.delStack (w.dsRest.set w.rm.delLen s) ⋆
    region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
    lkHeapObjsMem H w.addrs ⋆ witFreshSObj.atPtr s ⋆
    sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest
  refine ⟨rfl, (lkMkCtorHdr 1 2 8).toWord, allocCap 32, w.regs, w.live,
    { w.rm with delLen := w.rm.delLen + 1 }, Rnm,
    hnm0, by decide, by decide, hLvNm, by dsimp only; omega, by dsimp only; omega,
    by dsimp only [Rnm]; fperm hNmReg, fun regs1 m5 _ => ?_⟩
  dsimp only
  rw [dite_eq_right (by omega : ¬ w.rm.delLen + 1 = 0)]
  refine ⟨by omega, fun hm5 => ?_⟩
  let ds1 := w.dsRest.set w.rm.delLen s
  have hds1Len : ds1.length = 16 := by simp [ds1, hdsLen]
  refine ⟨ds1,
    MultiHeapInv rt regs1 (w.live.erase nm) ⋆
    lkRtMetaMem rt { w.rm with liveObjs := w.rm.liveObjs - 1, delLen := w.rm.delLen + 1 - 1 } ⋆
    region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
    lkHeapObjsMem H w.addrs ⋆ witFreshSObj.atPtr s ⋆
    sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest,
    by omega, by rw [hds1Len]; decide,
    by dsimp only [Rnm, ds1] at hm5 ⊢; fperm hm5, ?_⟩
  have hPopEq : ds1[w.rm.delLen + 1 - 1]'(by omega) = s := by
    simp [ds1, hdl]
  rw [hPopEq]
  -- Iteration 2 (`n = 1`, `cur = s`): string has `tag = 249#8`, 0 children, free `s`!
  obtain ⟨Rs5, hRs5⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆ R) m5 := by
    dsimp only [Rnm, witFreshSObj] at hm5; rw [hSAt] at hm5; framecalc using hm5
  refine ⟨lkStrHdr, Rs5, hRs5, ?_⟩
  rw [ite_eq_left (show lkStrHdr.tag = 249#8 by decide)]
  have hSReg : (cell64 s lkStrHdr.toWord ⋆ region (s + 8#64) (allocCap 46 - 8) ⋆
      MultiHeapInv rt regs1 (w.live.erase nm) ⋆
      lkRtMetaMem rt { w.rm with liveObjs := w.rm.liveObjs - 1, delLen := w.rm.delLen + 1 - 1 } ⋆
      array64 w.rm.delStack ds1 ⋆ region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
      lkHeapObjsMem H w.addrs ⋆ sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest) m5 := by
    have hPay : (witFreshSObj.pay.atPtr s (allocCap 46) ⋆
        (cell64 s lkStrHdr.toWord ⋆
         MultiHeapInv rt regs1 (w.live.erase nm) ⋆
         lkRtMetaMem rt { w.rm with liveObjs := w.rm.liveObjs - 1, delLen := w.rm.delLen + 1 - 1 } ⋆
         array64 w.rm.delStack ds1 ⋆ region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
         lkHeapObjsMem H w.addrs ⋆ sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest)) m5 := by
      dsimp only [Rnm, ds1] at hm5 ⊢
      change (MultiHeapInv rt regs1 (w.live.erase nm) ⋆
        lkRtMetaMem rt { w.rm with liveObjs := w.rm.liveObjs - 1, delLen := w.rm.delLen + 1 - 1 } ⋆
        (array64 w.rm.delStack (w.dsRest.set w.rm.delLen s) ⋆
         region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
         lkHeapObjsMem H w.addrs ⋆
         (cell64 s lkStrHdr.toWord ⋆ witFreshSObj.pay.atPtr s (allocCap 46)) ⋆
         sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest)) m5 at hm5
      fperm hm5
    have hPr := sep_mono (P' := region (s + 8#64) (allocCap 46 - 8))
      (fun _ hx => lkObjPayload_to_region hSWf rfl hx) hPay
    fperm hPr
  let RsEnd : Mem 64 → Prop :=
    array64 w.rm.delStack ds1 ⋆ region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
    lkHeapObjsMem H w.addrs ⋆ sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest
  refine ⟨rfl, lkStrHdr.toWord, allocCap 46, regs1, w.live.erase nm,
    { w.rm with liveObjs := w.rm.liveObjs - 1, delLen := w.rm.delLen + 1 - 1 }, RsEnd,
    hs0, by decide, by decide, by rw [AllocMap.erase_ne _ (Ne.symm hnmNeS)]; exact hLvS,
    by dsimp only; omega, by dsimp only; omega, by dsimp only [RsEnd]; fperm hSReg,
    fun regs2 m6 _ => ?_⟩
  dsimp only
  rw [dite_eq_left (by omega : w.rm.delLen + 1 - 1 = 0)]
  intro hm6
  dsimp only [RsEnd, stRest] at hm6
  -- 5× empty `sfExprMapDestroyGenSpec` + 2× empty `sfExprPsetDestroyGenSpec` + zero `(16, 208)`!
  have hMapE : ∀ (mp : BitVec 64) (Rm : Mem 64 → Prop) mx (K : Post []),
      (lkExprMapHdrMem mp 0#64 0#64 0#64 ⋆ Rm) mx →
      (∀ mx', (lkExprMapHdrMem mp 0#64 0#64 0#64 ⋆ Rm) mx' → K () mx') →
      sfExprMapDestroyGenSpec (rt, mp, ()) mx K (fun _ _ _ _ => False) := fun mp Rm mx K hmx hKx =>
    ⟨0#64, 0#64, 0#64, Rm, by simp only [↓reduceIte]; exact ⟨hmx, hKx⟩⟩
  have hPsetE : ∀ (sp : BitVec 64) (Rm : Mem 64 → Prop) mx (K : Post []),
      (lkExprPsetHdrMem sp 0#64 0#64 0#64 ⋆ Rm) mx →
      (∀ mx', (lkExprPsetHdrMem sp 0#64 0#64 0#64 ⋆ Rm) mx' → K () mx') →
      sfExprPsetDestroyGenSpec (rt, sp, ()) mx K (fun _ _ _ _ => False) := fun sp Rm mx K hmx hKx =>
    ⟨0#64, 0#64, 0#64, Rm, by simp only [↓reduceIte]; exact ⟨hmx, hKx⟩⟩
  let M0 := lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64
  let M1 := lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64
  let M2 := lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64
  let M3 := lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64
  let M4 := lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64
  let S0 := lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64
  let S1 := lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64
  let Rf0 : Mem 64 → Prop :=
    MultiHeapInv rt regs2 ((w.live.erase nm).erase s) ⋆
    lkRtMetaMem rt { w.rm with liveObjs := w.rm.liveObjs - 1 - 1, delLen := w.rm.delLen + 1 - 1 } ⋆
    array64 w.rm.delStack ds1 ⋆ region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
    lkHeapObjsMem H w.addrs ⋆ sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP ver) ⋆ F
  refine hMapE (stRaw + 40#64) (M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m6 _
      (by dsimp only [Rf0, M0, M1, M2, M3, M4, S0, S1] at hm6 ⊢; fperm hm6) fun m7 hm7 =>
    hMapE (stRaw + 64#64) (M0 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m7 _
      (by dsimp only [M0, M1] at hm7 ⊢; fperm hm7) fun m8 hm8 =>
    hMapE (stRaw + 88#64) (M0 ⋆ M1 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m8 _
      (by dsimp only [M1, M2] at hm8 ⊢; fperm hm8) fun m9 hm9 =>
    hMapE (stRaw + 112#64) (M0 ⋆ M1 ⋆ M2 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m9 _
      (by dsimp only [M2, M3] at hm9 ⊢; fperm hm9) fun m10 hm10 =>
    hMapE (stRaw + 136#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ S0 ⋆ S1 ⋆ Rf0) m10 _
      (by dsimp only [M3, M4] at hm10 ⊢; fperm hm10) fun m11 hm11 =>
    hPsetE (stRaw + 160#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S1 ⋆ Rf0) m11 _
      (by dsimp only [M4, S0] at hm11 ⊢; fperm hm11) fun m12 hm12 =>
    hPsetE (stRaw + 184#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ Rf0) m12 _
      (by dsimp only [S0, S1] at hm12 ⊢; fperm hm12) fun m13 hm13 =>
      ⟨envP, lkTcEnvVerTag envP ver,
        MultiHeapInv rt regs2 ((w.live.erase nm).erase s) ⋆
        lkRtMetaMem rt
          { w.rm with liveObjs := w.rm.liveObjs - 1 - 1, delLen := w.rm.delLen + 1 - 1 } ⋆
        array64 w.rm.delStack ds1 ⋆ region (w.rm.delStack + 128#64) (w.dsCapBytes - 128) ⋆
        lkHeapObjsMem H w.addrs ⋆ sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
        M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ F,
        by dsimp only [Rf0, S1] at hm13 ⊢; fperm hm13, fun m14 hm14 => ?_⟩
  dsimp only [M0, M1, M2, M3, M4, S0, S1] at hm14
  -- Repack `WitDel16Zone rt H ext ⋆ region stRaw 216 ⋆ F`!
  let rmEnd : LkRtMeta := { w.rm with liveObjs := w.rm.liveObjs - 1 - 1, delLen := 0 }
  have hRmEq : { (⟨w.rm.delStack, w.rm.delLen + 1 - 1, w.rm.delCap, w.rm.liveObjs - 1,
      w.rm.liveMpzLimbs, w.rm.oomDrops⟩ : LkRtMeta) with liveObjs := w.rm.liveObjs - 1 - 1 } =
      rmEnd := by simp [rmEnd, hdl]
  have hEraseEq : (((ext.insert s (allocCap 46)).insert nm (allocCap 32)).erase nm).erase s =
      ext := by
    funext q; by_cases hqs : q = s
    · subst q; simp [AllocMap.erase, hExtSN]
    · by_cases hqn : q = nm
      · subst q; simp [AllocMap.erase, hqs, hExtNmN]
      · simp [AllocMap.erase, AllocMap.insert, hqs, hqn]
  let wEnd : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0 :=
    { regs := regs2
      live := (w.live.erase nm).erase s
      rm := rmEnd
      addrs := w.addrs
      dsRest := ds1
      dsCapBytes := w.dsCapBytes
      nd := w.nd
      qnd := List.nodup_nil
      disjHQ := w.disjHQ
      domH := w.domH
      domQ := w.domQ
      delLen := rfl
      delLe := by dsimp only [rmEnd]; omega
      hMinCap := Nat.zero_le _
      liveObjs := by dsimp only [rmEnd]; have := w.liveObjs; simp at this ⊢; omega
      cap0 := fun h => by dsimp only [rmEnd] at h; omega
      capPos := fun _ =>
        ⟨hcapPos.1, by
          rw [AllocMap.erase_ne _ (Ne.symm hSNeds), AllocMap.erase_ne _ (Ne.symm hNmNeDs)]
          exact hcapPos.2.1, hcapPos.2.2.1, hcapPos.2.2.2.1, by simp [rmEnd, hds1Len, hdc]⟩
      extra := fun q c hq => by
        have hqs : q ≠ s := fun h => by rw [h, hExtSN] at hq; cases hq
        have hqn : q ≠ nm := fun h => by rw [h, hExtNmN] at hq; cases hq
        rw [AllocMap.erase_ne _ hqs, AllocMap.erase_ne _ hqn]
        exact w.extra q c (by rw [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqs]; exact hq)
      objWf := fun q o hqo => by
        have hqH := hqo.elim id (fun h => by cases h)
        have hqs : q ≠ s := fun h => by rw [h, hHsN] at hqH; cases hqH
        have hqn : q ≠ nm := fun h => by rw [h, hHnmN] at hqH; cases hqH
        have hw := w.objWf q o hqo
        refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, by
          rw [AllocMap.erase_ne _ hqs, AllocMap.erase_ne _ hqn]; exact hw.2.2.2.2.1,
          hw.2.2.2.2.2.1, fun mpD lc hmb => ?_⟩
        have hm0 := hw.2.2.2.2.2.2 mpD lc hmb
        have hmS : mpD ≠ s := fun heq => by
          subst heq
          have hl16 : 16 ≤ lc :=
            wit_mh_live_ge16 (rt := rt) (regs := w.regs) (live := w.live)
              (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
                (MultiHeapInv rt w.regs w.live ⋆ _) m) hm0.2.2
          exact sep_disjoint_mem_ne
            (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
              (witFreshSObj.atPtr mpD ⋆ (lkHeapObjsMem H w.addrs ⋆ _)) m)
            (fun _ hsM => wit_region_mem_base (by decide)
              (lkHeapObj_atPtr_to_region hSWf rfl (by decide) (by decide) hsM))
            (fun _ hObj => sep_mem_of_left hObj fun _ =>
              lkHeapObjsMem_mpz_mem ((w.domH q).mp ⟨o, hqH⟩) hqH hmb hw.2.2.2.2.2.1 (by omega)) rfl
        have hmNm : mpD ≠ nm := fun heq => by
          subst heq
          have hl16 : 16 ≤ lc :=
            wit_mh_live_ge16 (rt := rt) (regs := w.regs) (live := w.live)
              (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
                (MultiHeapInv rt w.regs w.live ⋆ _) m) hm0.2.2
          exact sep_disjoint_mem_ne
            (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
              ((witFreshNmObj s hashV).atPtr mpD ⋆ (lkHeapObjsMem H w.addrs ⋆ _)) m)
            (fun _ hnM => wit_region_mem_base (by dsimp only; decide)
              (lkHeapObj_atPtr_to_region hNWf rfl
                (by dsimp only; decide) (by dsimp only; decide) hnM))
            (fun _ hObj => sep_mem_of_left hObj fun _ =>
              lkHeapObjsMem_mpz_mem ((w.domH q).mp ⟨o, hqH⟩) hqH hmb hw.2.2.2.2.2.1 (by omega)) rfl
        exact ⟨hm0.1, hm0.2.1, by
          rw [AllocMap.erase_ne _ hmS, AllocMap.erase_ne _ hmNm]; exact hm0.2.2⟩
      liveDom := fun q => by
        by_cases hqs : q = s
        · subst q
          simp only [AllocMap.erase, ↓reduceIte, reduceCtorEq, exists_false, false_iff, not_or]
          refine ⟨(fun hin => by obtain ⟨o, ho⟩ := (w.domH s).mpr hin; rw [hHsN] at ho; cases ho),
            fun h => List.not_mem_nil h, fun ⟨_, heq⟩ => hSNeds heq,
            (fun ⟨c, h⟩ => by rw [hExtSN] at h; cases h),
            fun ⟨q0, o0, lc, hqo, hmb⟩ => ?_⟩
          have hqH := hqo.elim id (fun h => by cases h)
          have hw0 := w.objWf q0 o0 hqo
          have hl16 : 16 ≤ lc :=
            wit_mh_live_ge16 (rt := rt) (regs := w.regs) (live := w.live)
              (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
                (MultiHeapInv rt w.regs w.live ⋆ _) m) (hw0.2.2.2.2.2.2 s lc hmb).2.2
          exact sep_disjoint_mem_ne
            (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
              (witFreshSObj.atPtr s ⋆ (lkHeapObjsMem H w.addrs ⋆ _)) m)
            (fun _ hsM => wit_region_mem_base (by decide)
              (lkHeapObj_atPtr_to_region hSWf rfl (by decide) (by decide) hsM))
            (fun _ hObj => sep_mem_of_left hObj fun _ =>
              lkHeapObjsMem_mpz_mem ((w.domH q0).mp ⟨o0, hqH⟩) hqH hmb hw0.2.2.2.2.2.1 (by omega))
            rfl
        · by_cases hqn : q = nm
          · subst q
            simp only [AllocMap.erase, hqs, ↓reduceIte, reduceCtorEq, exists_false, false_iff,
              not_or]
            refine ⟨(fun hin => by
                obtain ⟨o, ho⟩ := (w.domH nm).mpr hin; rw [hHnmN] at ho; cases ho),
              fun h => List.not_mem_nil h, fun ⟨_, heq⟩ => hNmNeDs heq,
              (fun ⟨c, h⟩ => by rw [hExtNmN] at h; cases h),
              fun ⟨q0, o0, lc, hqo, hmb⟩ => ?_⟩
            have hqH := hqo.elim id (fun h => by cases h)
            have hw0 := w.objWf q0 o0 hqo
            have hl16 : 16 ≤ lc :=
              wit_mh_live_ge16 (rt := rt) (regs := w.regs) (live := w.live)
                (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
                  (MultiHeapInv rt w.regs w.live ⋆ _) m) (hw0.2.2.2.2.2.2 nm lc hmb).2.2
            exact sep_disjoint_mem_ne
              (by dsimp only [LkZoneCoreData.mem] at hm; fperm hm :
                ((witFreshNmObj s hashV).atPtr nm ⋆ (lkHeapObjsMem H w.addrs ⋆ _)) m)
              (fun _ hnM => wit_region_mem_base (by dsimp only; decide)
                (lkHeapObj_atPtr_to_region hNWf rfl
                  (by dsimp only; decide) (by dsimp only; decide) hnM))
              (fun _ hObj => sep_mem_of_left hObj fun _ =>
                lkHeapObjsMem_mpz_mem ((w.domH q0).mp ⟨o0, hqH⟩) hqH hmb hw0.2.2.2.2.2.1 (by omega))
              rfl
          · rw [AllocMap.erase_ne _ hqs, AllocMap.erase_ne _ hqn, w.liveDom q]
            simp only [rmEnd, AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqs] }
  have hDsEnd : lkDelStackMem rmEnd [] ds1 w.dsCapBytes =
      (array64 w.rm.delStack ds1 ⋆ region (w.rm.delStack + 128#64) (w.dsCapBytes - 128)) := by
    unfold lkDelStackMem; rw [ite_eq_right (by dsimp only [rmEnd]; omega)]
    simp only [rmEnd, hdc, Nat.mul_comm 16 8, show 8 * 16 = 128 from rfl]; rfl
  have hmEnd1 : (wEnd.mem ⋆ region stRaw 216 ⋆ F) m14 := by
    have hStReg := sep_mono (P' := region stRaw 216)
      (fun _ hx => lkTcStateClean_region216 hx)
      (by fperm hm14 : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
        cell64 (stRaw + 16#64) 0#64 ⋆ sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
        lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
        lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
        lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
        lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
        lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
        lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
        lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
        cell64 (stRaw + 208#64) 0#64) ⋆ _) m14)
    dsimp only [LkZoneCoreData.mem, wEnd, lkHeapObjsMem]
    rw [hDsEnd, ← hRmEq]; fperm hStReg
  have hmWit : (WitDel16Zone rt H ext ⋆ (region stRaw 216 ⋆ F)) m14 :=
    sep_mono (fun _ hx => ⟨wEnd, hdc, rfl, by dsimp only [wEnd, rmEnd]; omega, hcs, hx⟩)
      (by fperm hmEnd1 : (wEnd.mem ⋆ (region stRaw 216 ⋆ F)) m14)
  exact hQ m14 (by fperm hmWit)

private theorem witDel16_tcStateDestroyExt {rt stRaw pool envP ver : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hFr : LkExtFramed ext (region stRaw 216 ⋆ F))
    (h : WitDel16Inited rt stRaw pool envP ver H ext F m)
    (hQ : ∀ H' m', H ⊆_heap H' →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ region stRaw 216 ⋆ F) m' → Q () m') :
    lkTcStateDestroyExtSpec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨s, nm, hashV, w, hs0, hsNs, hsAl, hnm0, hnmNs, hnmAl, hnmNeS, hHsN, hHnmN, hExtSN,
    hExtNmN, _, _, _, _, _, _, _, hm⟩ := h
  obtain ⟨hSWf, _, _⟩ := sfKernelFresh_strObj_atPtr (s := s) (cap1 := allocCap 46)
    (by decide) (by decide)
  obtain ⟨hNWf, _, _⟩ := sfNameMkStr_ctorObj_atPtr (p := nm) (pre := 1#64) (s := s)
    (hash := hashV) (cap2 := allocCap 32) (by decide) (by decide)
  let sObj : LkHeapObj := witFreshSObj
  let nmObj : LkHeapObj := witFreshNmObj s hashV
  let H2 := (H.insert s sObj).insert nm nmObj
  -- Pack `(s, nm)` into `H2` as a `LkZoneCoreData rt H2 [] empty 0 ext 0`!
  let w2 : LkZoneCoreData rt H2 [] LkHeapMap.empty 0 ext 0 :=
    { regs := w.regs
      live := w.live
      rm := w.rm
      addrs := nm :: s :: w.addrs
      dsRest := w.dsRest
      dsCapBytes := w.dsCapBytes
      nd := List.nodup_cons.mpr ⟨(fun hin => by
        simp only [List.mem_cons] at hin
        rcases hin with heq | hin
        · exact hnmNeS heq
        · obtain ⟨o, ho⟩ := (w.domH nm).mpr hin; rw [hHnmN] at ho; cases ho),
        List.nodup_cons.mpr ⟨(fun hin => by
          obtain ⟨o, ho⟩ := (w.domH s).mpr hin; rw [hHsN] at ho; cases ho), w.nd⟩⟩
      qnd := List.nodup_nil
      disjHQ := fun _ => Or.inr rfl
      domH := fun q => by
        by_cases hqn : q = nm
        · subst q; simp [H2, LkHeapMap.insert]
        · by_cases hqs : q = s
          · subst q; simp [H2, LkHeapMap.insert, hqn]
          · simp [H2, LkHeapMap.insert, hqn, hqs, w.domH q]
      domQ := w.domQ
      delLen := w.delLen
      delLe := w.delLe
      hMinCap := w.hMinCap
      liveObjs := by have := w.liveObjs; simp at this ⊢; omega
      cap0 := w.cap0
      capPos := w.capPos
      extra := fun q c hq => by
        have hqs : q ≠ s := fun h => by rw [h, hExtSN] at hq; cases hq
        have hqn : q ≠ nm := fun h => by rw [h, hExtNmN] at hq; cases hq
        exact w.extra q c (by rw [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqs]; exact hq)
      objWf := fun q o hqo => by
        have hqH := hqo.elim id (fun h => by cases h)
        by_cases hqn : q = nm
        · subst q; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hqH; subst hqH
          exact ⟨hnm0, hnmNs, hnmAl, show (lkMkCtorHdr 1 2 8).rc ≠ 0#32 by decide,
            w.extra nm _ (AllocMap.insert_self _ _ _), hNWf, fun _ _ h => by cases h⟩
        · by_cases hqs : q = s
          · subst q; simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte, Option.some.injEq] at hqH
            subst hqH
            exact ⟨hs0, hsNs, hsAl, show lkStrHdr.rc ≠ 0#32 by decide,
              w.extra s _ (by rw [AllocMap.insert_ne _ (Ne.symm hnmNeS)]
                              exact AllocMap.insert_self _ _ _),
              hSWf, fun _ _ h => by cases h⟩
          · simp only [H2, LkHeapMap.insert, hqn, hqs, ↓reduceIte] at hqH
            exact w.objWf q o (Or.inl hqH)
      liveDom := fun q => by
        rw [w.liveDom q]
        by_cases hqn : q = nm
        · subst q
          exact ⟨fun _ => Or.inl List.mem_cons_self,
            fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨allocCap 32, AllocMap.insert_self _ _ _⟩)))⟩
        · by_cases hqs : q = s
          · subst q
            exact ⟨fun _ => Or.inl (List.mem_cons_of_mem _ List.mem_cons_self),
              fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨allocCap 46,
                by rw [AllocMap.insert_ne _ (Ne.symm hnmNeS)]; exact AllocMap.insert_self _ _ _⟩)))⟩
          · simp only [List.mem_cons, hqn, hqs, false_or,
              AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqs]
            constructor
            · rintro (h | h | h | h | ⟨q0, o0, lc, hqo, hmb⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q0, o0, lc, ?_, hmb⟩)))
                rcases hqo with hq0 | hq0
                · have hne1 : q0 ≠ nm := fun h => by rw [h, hHnmN] at hq0; cases hq0
                  have hne2 : q0 ≠ s := fun h => by rw [h, hHsN] at hq0; cases hq0
                  exact Or.inl (by simp [H2, LkHeapMap.insert, hne1, hne2, hq0])
                · cases hq0
            · rintro (h | h | h | h | ⟨q0, o0, lc, hqo, hmb⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q0, o0, lc, ?_, hmb⟩)))
                rcases hqo with hq0 | hq0
                · by_cases hq0n : q0 = nm
                  · subst q0; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq0
                    subst hq0; cases hmb
                  · by_cases hq0s : q0 = s
                    · subst q0
                      simp only [H2, LkHeapMap.insert, hq0n, ↓reduceIte, Option.some.injEq] at hq0
                      subst hq0; cases hmb
                    · simp only [H2, LkHeapMap.insert, hq0n, hq0s, ↓reduceIte] at hq0
                      exact Or.inl hq0
                · cases hq0 }
  have hObjs2 : lkHeapObjsMem H2 (nm :: s :: w.addrs) =
      (nmObj.atPtr nm ⋆ sObj.atPtr s ⋆ lkHeapObjsMem H w.addrs) := by
    have hEq : ∀ xs, nm ∉ xs → s ∉ xs → lkHeapObjsMem H2 xs = lkHeapObjsMem H xs := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons a tl ih =>
        intro hnn hns
        have h1 : a ≠ nm := fun h => hnn (h ▸ List.mem_cons_self)
        have h2 : a ≠ s := fun h => hns (h ▸ List.mem_cons_self)
        unfold lkHeapObjsMem
        rw [show H2 a = H a by simp [H2, LkHeapMap.insert, h1, h2],
          ih (fun hm => hnn (List.mem_cons_of_mem _ hm))
             (fun hm => hns (List.mem_cons_of_mem _ hm))]
    have hnmNot : nm ∉ w.addrs := fun hin => by
      obtain ⟨o, ho⟩ := (w.domH nm).mpr hin; rw [hHnmN] at ho; cases ho
    have hsNot : s ∉ w.addrs := fun hin => by
      obtain ⟨o, ho⟩ := (w.domH s).mpr hin; rw [hHsN] at ho; cases ho
    change (match H2 nm with | some o => o.atPtr nm | none => fun _ => False) ⋆
      ((match H2 s with | some o => o.atPtr s | none => fun _ => False) ⋆
        lkHeapObjsMem H2 w.addrs) = _
    rw [show H2 nm = some nmObj by simp [H2, LkHeapMap.insert],
      show H2 s = some sObj by simp [H2, LkHeapMap.insert, Ne.symm hnmNeS],
      hEq w.addrs hnmNot hsNot]
    dsimp only; ac_rfl
  let M0 := lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64
  let M1 := lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64
  let M2 := lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64
  let M3 := lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64
  let M4 := lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64
  let S0 := lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64
  let S1 := lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64
  let stRest : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
    M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP ver) ⋆ F
  have h2z : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      (lkNameGenMem (stRaw + 24#64) nm 0#64 ⋆ stRest)) m := by
    have hCore2 : (LkZoneCoreInv rt H2 [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆
         (lkNameGenMem (stRaw + 24#64) nm 0#64 ⋆ stRest))) m :=
      lkZoneCore_pack w2 (by
        rw [wit_emptyPersist_eq_emp, emp_sep]
        dsimp only [LkZoneCoreData.mem, w2, stRest, M0, M1, M2, M3, M4, S0, S1]
        rw [hObjs2]
        unfold lkNameGenMem lkExprMapMem lkExprPsetMem
        unfold sfNameGenMem lkExprMapHdrMem lkExprPsetHdrMem at hm
        dsimp only [LkZoneCoreData.mem] at hm
        fperm hm)
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hCore2⟩
  have hFrDec : LkExtFramed ext (lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stRest) := by
    intro q c hq mx hmx
    have hRg : (region stRaw 216 ⋆ F) mx :=
      sep_mono (P' := region stRaw 216) (fun _ hx => lkTcStateClean_region216 hx)
        (by dsimp only [stRest, M0, M1, M2, M3, M4, S0, S1] at hmx
            change ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
              sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
              lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
              lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
              lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
              lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
              lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
              lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
              lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
              cell64 (stRaw + 208#64) (lkTcEnvVerTag envP ver)) ⋆ F) mx
            unfold lkNameGenMem lkExprMapMem lkExprPsetMem at hmx
            unfold sfNameGenMem lkExprMapHdrMem lkExprPsetHdrMem
            fperm hmx)
    exact hFr q c hq mx hRg
  have hMap0 : ∀ (mp : BitVec 64) (Rm : Mem 64 → Prop) mx (K : Post []),
      (lkExprMapMem mp 0#64 0#64 0#64 ⋆ Rm) mx →
      (∀ mx', (lkExprMapMem mp 0#64 0#64 0#64 ⋆ Rm) mx' → K () mx') →
      lkCps lkExprMapDestroyExtSpec (rt, mp, ()) K mx := fun mp Rm mx K hmx hKx =>
    ⟨0#64, 0#64, 0#64, Rm, hmx, by simp only [↓reduceIte]; exact fun mx1 hmx1 =>
      ⟨0#64, 0#64, 0#64, Rm, hmx1, by simp only [↓reduceIte]; exact hKx⟩⟩
  have hPset0 : ∀ (sp : BitVec 64) (Rm : Mem 64 → Prop) mx (K : Post []),
      (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ Rm) mx →
      (∀ mx', (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ Rm) mx' → K () mx') →
      lkCps lkExprPsetDestroyExtSpec (rt, sp, ()) K mx := fun sp Rm mx K hmx hKx =>
    ⟨0#64, 0#64, 0#64, Rm, hmx, by simp only [↓reduceIte]; exact fun mx1 hmx1 =>
      ⟨0#64, 0#64, 0#64, Rm, hmx1, by simp only [↓reduceIte]; exact hKx⟩⟩
  refine ⟨rt, _, by dsimp only [stRest] at h2z; fperm h2z, nm, 0#64, _, by fperm h2z,
    fun m1 hm1 => ?_⟩
  refine wit_drop_nmObj_ext hFrDec hHsN hHnmN hnmNeS hs0 hsNs
    (show lkRcIsLastRef (lkMkCtorHdr 1 2 8).rc = true by decide)
    (show lkRcIsLastRef lkStrHdr.rc = true by decide)
    rfl rfl (by fperm hm1) fun H' m2 hH' hm2 => ?_
  have hLeH : H ⊆_heap H' := by
    rcases hH' with rfl | rfl
    · exact fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩
    · intro q o _ hq
      have hqs : q ≠ s := fun h => by rw [h, hHsN] at hq; cases hq
      exact ⟨o, by simp [LkHeapMap.insert, hqs, hq], rfl, rfl, rfl, rfl⟩
  let Rf0 := LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
    lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP ver) ⋆ F
  refine hMap0 (stRaw + 40#64) (M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m2 _
      (by dsimp only [stRest, Rf0, M0] at hm2 ⊢; fperm hm2) fun m3 hm3 =>
    hMap0 (stRaw + 64#64) (M0 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m3 _
      (by dsimp only [M0, M1] at hm3 ⊢; fperm hm3) fun m4 hm4 =>
    hMap0 (stRaw + 88#64) (M0 ⋆ M1 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m4 _
      (by dsimp only [M1, M2] at hm4 ⊢; fperm hm4) fun m5 hm5 =>
    hMap0 (stRaw + 112#64) (M0 ⋆ M1 ⋆ M2 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m5 _
      (by dsimp only [M2, M3] at hm5 ⊢; fperm hm5) fun m6 hm6 =>
    hMap0 (stRaw + 136#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ S0 ⋆ S1 ⋆ Rf0) m6 _
      (by dsimp only [M3, M4] at hm6 ⊢; fperm hm6) fun m7 hm7 =>
    hPset0 (stRaw + 160#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S1 ⋆ Rf0) m7 _
      (by dsimp only [M4, S0] at hm7 ⊢; fperm hm7) fun m8 hm8 =>
    hPset0 (stRaw + 184#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ Rf0) m8 _
      (by dsimp only [S0, S1] at hm8 ⊢; fperm hm8) fun m9 hm9 =>
      ⟨envP, lkTcEnvVerTag envP ver,
        LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
        M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ F,
        by dsimp only [Rf0, S1] at hm9 ⊢; fperm hm9, fun m10 hm10 => ?_⟩
  have hRg10 : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ region stRaw 216 ⋆ F) m10 := by
    have t := sep_mono (P' := region stRaw 216) (fun _ hx => lkTcStateClean_region216 hx)
      (by dsimp only [M0, M1, M2, M3, M4, S0, S1] at hm10
          change ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
            cell64 (stRaw + 16#64) 0#64 ⋆ sfNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
            lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
            lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
            lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
            lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
            lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
            lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
            lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
            cell64 (stRaw + 208#64) 0#64) ⋆
            (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F)) m10
          unfold lkNameGenMem lkExprMapMem lkExprPsetMem at hm10
          unfold sfNameGenMem lkExprMapHdrMem lkExprPsetHdrMem
          fperm hm10)
    fperm t
  exact hQ H' m10 hLeH hRg10

private theorem wit_extFr_insert {ext : AllocMap} {p : BitVec 64} {cap : Nat}
    {P R : Mem 64 → Prop} (hFr : LkExtFramed ext R)
    (hP : ∀ mx, P mx → p ∈ mx) :
    LkExtFramed (ext.insert p cap) (P ⋆ R) := by
  intro q c hq mF hmF
  by_cases hqp : q = p
  · subst q; exact sep_mem_of_left hmF hP
  · rw [AllocMap.insert_ne _ hqp] at hq
    exact sep_mem_of_left (by fperm hmF : (R ⋆ P) mF) (hFr q c hq)

/-! ## 2. Headline `0`-Hypothesis Concrete Witnesses 2, 3, & 4 (`isForall = false`!) -/

public section

/-- **Headline `0`-Hypothesis Concrete Witness 2 (`sfAddIndWit_real_addInd_freeing_exec`,
`isForall = false`)**:
On real `9`-region `c0MultiHeapMod` concrete memory (`witCb_9reg_state_with_mh` &
`witInd_9reg_state_del16`):
1. Proves `LkLiveHeapExtCore sfuWitRt H` + `sfMHeapExtFrameOk_real` + populated-cache freeing
   `sfTcStateExtFrameOk_real` (`sfTcStateLiveMemH`, `sfTcStateLivePrivOwn sfuWitRt`,
   `lkTcStateInitExtSpec`, `sfTcStateDestroyGenSpec`),
2. Exercises the **zero-mock populated-cache `lk_sf_ind_check` → freeing `lk_tc_state_destroy`
   roundtrip** (`witInd_exec_check_populated_destroy_roundtrip`, `Γalg := False`): runs literal
   compiled `lk_sf_ind_check` on `Sort 0`, populating `sfuWitSt + 40#64` (`len = 1#64`, occupied
   slot `e.state = 1#32` `(pSort, tOk)`) with shared `ngPfx = pNm` (`rc = 2#32`), proves
   `sfTcStateLiveMemH` + `sfTcStateLivePrivOwn`, and fires
   `(sfTcStateExtFrameOk_real sfuWitRt).stDest_pres_ext` directly on that populated state!
3. Also executes literal compiled `lk_sf_ad_add_inductive` (`sfAddIndSnapEnv_has_ad_add_inductive`
   over `c0MheapMallocSpec`, `c0MheapFreeSpec`, `lkTcStateInitExtSpec`, and freeing
   `FullWpL1Dec.sfTcStateDestroyGenSpec`) using a candid unit-harness inner spec `S_ok`, verifying
   every OOM rollback and full `rc = 0#32` cleanup (allocating `(stRaw, ctxRaw, opsRaw)`,
   initializing `rc = 1` `"_kernel_fresh"` `(nm, s)`, populating all `6` `SfIndOpsRoMatch` slots,
   genuinely freeing `rc = 1` `(nm, s)` via `sfTcStateDestroyGenSpec`, and reclaiming
   `(opsRaw, ctxRaw, stRaw)` via `3× c0MheapFreeSpec`)! -/
theorem sfAddIndWit_real_addInd_freeing_exec :
    ∃ (H : LkHeapMap) (m0 : Mem 64) (P0 : Mem 64 → Prop) (pSortPop : BitVec 64) (mPop : Mem 64),
      (LkLiveHeapExtCore sfuWitRt H ⋆ P0) m0 ∧
      SfMHeapExtFrameOk sfuWitRt c0MheapMallocSpec c0MheapFreeSpec sfScratchPad
        (sfScratchOwn sfuWitRt) ∧
      SfTcStateExtFrameOk sfuWitRt lkTcStateInitExtSpec sfTcStateDestroyGenSpec
        sfTcStateLiveMemH (sfTcStateLivePrivOwn sfuWitRt) (sfScratchOwn sfuWitRt) ∧
      (∀ (Ψ0 : CodeSpecEnv),
        sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv "lk_sf_ind_check"
          [i64, i64, i64, i32, i64, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSortPop, 1#64, ()) mPop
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
          (fun _ _ _ _ => False)) ∧
      ∀ (Ψ0 : CodeSpecEnv) (declPtr : BitVec 64),
        -- Candid unit-harness inner `S_addInd` spec exercising wrapper alloc/init/destroy/free!
        let S_ok : Spec [i64, i64, i64, i64, i64] [i32] :=
          fun (_, _, _, _, _, ()) m Q _ => Q (0#32, ()) m
        let Ψ : RoState → CodeSpecEnv := fun r0 p as bs xs m Q X =>
          if p = sfIndWitAddrs.addIndFn then
            ∃ (ha : as = [i64, i64, i64, i64, i64, i64]) (hb : bs = [i32]),
              lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
                (lkSfAdAddInductiveRunSpec r0 sfTcStateDestroyGenSpec c0MheapFreeSpec S_ok)
                (ha ▸ xs) m (hb ▸ Q) X
          else Ψ0 p as bs xs m Q X
        LkIndHeapExtFaithful sfuWitRt Ψ sfIndWitRo sfIndWitAddrs
          c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec S_ok
          sfScratchPad (sfScratchOwn sfuWitRt) sfTcStateLiveMemH (sfTcStateLivePrivOwn sfuWitRt)
          0#64 sfuWitEnvP declPtr sfCbWitOps ∧
        sfAddIndSnapEnv sfIndWitRo Ψ0 witCbBotAlgEnv S_ok
          "lk_sf_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
          (sfCbWitCtx, sfuWitRt, 0#64, sfuWitEnvP, declPtr, sfCbWitOps + 48#64, ()) m0
          (fun (rc, ()) m' =>
            (rc = 0#32 ∨ rc = 15#32) ∧
            (rc = 0#32 → ∃ F', (LkLiveHeapExtCore sfuWitRt H ⋆ F') m'))
          (fun _ _ _ _ => False) := by
  obtain ⟨pSortPop, mPop, hPopRound⟩ := witInd_exec_check_populated_destroy_roundtrip
  obtain ⟨pNm, pMapBuf, pIoBuf, pPsetBuf, H, m0, _, _, _, _, hExtFr0, hm0⟩ :=
    witInd_9reg_state_del16
  let ext0 := witIndExt0 pMapBuf pIoBuf pPsetBuf
  let Tail : Mem 64 → Prop :=
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hCore0 : (LkLiveHeapExtCore sfuWitRt H ⋆ Tail) m0 :=
    witDel16Zone_to_liveHeapExtCore (by dsimp only [ext0, Tail]; fperm hm0)
  refine ⟨H, m0, Tail, pSortPop, mPop, hCore0, sfMHeapExtFrameOk_real sfuWitRt,
    sfTcStateExtFrameOk_real sfuWitRt, hPopRound, fun Ψ0 declPtr => ?_⟩
  let S_ok : Spec [i64, i64, i64, i64, i64] [i32] :=
    fun (_, _, _, _, _, ()) m Q _ => Q (0#32, ()) m
  have hOkM : SpecMono S_ok := fun _ _ _ _ _ _ h hi => hi _ _ h
  refine ⟨lkIndHeapExtFaithful_of_compiled hOkM (fun {m Q} => by
    dsimp only; rw [ite_eq_left rfl]; exact ⟨fun ⟨rfl, rfl, h⟩ => h, fun h => ⟨rfl, rfl, h⟩⟩), ?_⟩
  apply sfAddIndSnapEnv_has_ad_add_inductive sfIndWitRo Ψ0 witCbBotAlgEnv hOkM
  have hOptOom : ∀ mx {R : Mem 64 → Prop}, (Tail ⋆ R) mx →
      sfWriteOptU32 (sfCbWitOps + 48#64) 15#32 mx
        (fun m' => ((15#32 : BitVec 32) = 0#32 ∨ (15#32 : BitVec 32) = 15#32) ∧
          ((15#32 : BitVec 32) = 0#32 → ∃ F', (LkLiveHeapExtCore sfuWitRt H ⋆ F') m')) := by
    intro mx R hmx
    dsimp only [sfWriteOptU32]; rw [ite_eq_right (by decide : sfCbWitOps + 48#64 ≠ 0#64)]
    refine ⟨0#32, _, by
      dsimp only [Tail, witIndBuf3Mem, witIndBaseTail] at hmx
      unfold lkAddDeclTcOpsMem at hmx; fperm hmx,
      fun _ _ => ⟨Or.inr rfl, fun h => absurd h (by decide)⟩⟩
  dsimp only [lkSfAdAddInductiveSpec, lkCps]
  rw [ite_eq_right (by decide : ¬ (sfCbWitCtx = 0#64 ∨ sfuWitRt = 0#64 ∨ sfuWitEnvP = 0#64))]
  -- 1st malloc: `stRaw` (`216` bytes)
  refine witDel16_malloc (by decide)
    (by dsimp only [ext0, Tail]; fperm hm0 : (WitDel16Zone sfuWitRt H ext0 ⋆ Tail) m0)
    (fun m1 hm1 => by rw [ite_eq_left rfl]; exact hOptOom m1 (by fperm hm1))
    fun stRaw m1 hst0 hstN hm1 => ?_
  rw [ite_eq_right hst0]
  let ext1 := ext0.insert stRaw (allocCap 216)
  -- 2nd malloc: `ctxRaw` (`40` bytes)
  refine witDel16_malloc (by decide) (by fperm hm1 : (WitDel16Zone sfuWitRt H ext1 ⋆ _) m1)
    (fun m2 hm2 => by
      rw [ite_eq_left rfl]
      exact witDel16_free (H := H) (sz := 216#64) (F := Tail) hst0 (by decide)
        (AllocMap.insert_self ext0 stRaw _)
        (by change (WitDel16Zone sfuWitRt H ext1 ⋆ region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆
              Tail) m2
            dsimp only [Tail] at hm2 ⊢; fperm hm2) fun m3 hm3 => hOptOom m3 (by fperm hm3))
    fun ctxRaw m2 hctx0 hctxN hm2 => ?_
  rw [ite_eq_right hctx0]
  have hctxNeSt : ctxRaw ≠ stRaw := fun h => by
    subst h; simp [ext1] at hctxN
  let ext2 := ext1.insert ctxRaw (allocCap 40)
  -- 3rd malloc: `opsRaw` (`56` bytes)
  refine witDel16_malloc (by decide) (by fperm hm2 : (WitDel16Zone sfuWitRt H ext2 ⋆ _) m2)
    (fun m3 hm3 => by
      rw [ite_eq_left rfl]
      refine witDel16_free (H := H) (sz := 40#64)
        (F := region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ Tail) hctx0 (by decide)
        (AllocMap.insert_self ext1 ctxRaw _)
        (by change (WitDel16Zone sfuWitRt H ext2 ⋆ region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
              (region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ Tail)) m3
            dsimp only [Tail] at hm3 ⊢; fperm hm3) fun m4 hm4 => ?_
      have hExt2Er : (ext2.erase ctxRaw) stRaw = some (allocCap 216) := by
        dsimp only [ext2, ext1]
        rw [AllocMap.erase_ne _ (Ne.symm hctxNeSt), AllocMap.insert_ne _ (Ne.symm hctxNeSt)]
        exact AllocMap.insert_self ext0 stRaw _
      exact witDel16_free (H := H) (sz := 216#64) (F := Tail) hst0 (by decide) hExt2Er
        (by change (WitDel16Zone sfuWitRt H (ext2.erase ctxRaw) ⋆ region stRaw 216 ⋆
              sfScratchPad 216#64 stRaw ⋆ Tail) m4
            fperm hm4) fun m5 hm5 => hOptOom m5 (by fperm hm5))
    fun opsRaw m3 hops0 hopsN hm3 => ?_
  rw [ite_eq_right hops0]
  have hopsNeCtx : opsRaw ≠ ctxRaw := fun h => by
    subst h; simp [ext2] at hopsN
  have hopsNeSt : opsRaw ≠ stRaw := fun h => by
    subst h; simp [ext2, ext1, AllocMap.insert, Ne.symm hctxNeSt] at hopsN
  let ext3 := ext2.insert opsRaw (allocCap 56)
  have hExt3Ops : ext3 opsRaw = some (allocCap 56) := AllocMap.insert_self ext2 opsRaw _
  have hExt3Ctx : (ext3.erase opsRaw) ctxRaw = some (allocCap 40) := by
    dsimp only [ext3]
    rw [AllocMap.erase_ne _ (Ne.symm hopsNeCtx), AllocMap.insert_ne _ (Ne.symm hopsNeCtx)]
    exact AllocMap.insert_self ext1 ctxRaw _
  have hExt3St : ((ext3.erase opsRaw).erase ctxRaw) stRaw = some (allocCap 216) := by
    dsimp only [ext3, ext2]
    rw [AllocMap.erase_ne _ (Ne.symm hctxNeSt), AllocMap.erase_ne _ (Ne.symm hopsNeSt),
      AllocMap.insert_ne _ (Ne.symm hopsNeSt), AllocMap.insert_ne _ (Ne.symm hctxNeSt)]
    exact AllocMap.insert_self ext0 stRaw _
  -- `LkExtFramed ext3` for OOM-2 cleanup inside `lkTcStateInitExtSpec`
  let Finit : Mem 64 → Prop :=
    sfScratchPad 216#64 stRaw ⋆ region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
    region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hFr3 : LkExtFramed ext3 (cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ region stRaw 216 ⋆ Finit) := by
    have hFr1 : LkExtFramed ext1 (region stRaw 216 ⋆ Tail) :=
      wit_extFr_insert hExtFr0 (fun _ => wit_region_mem_base (by decide))
    have hFr2 : LkExtFramed ext2 (region ctxRaw 40 ⋆ (region stRaw 216 ⋆ Tail)) :=
      wit_extFr_insert hFr1 (fun _ => wit_region_mem_base (by decide))
    have hFr3' : LkExtFramed ext3
        (region opsRaw 56 ⋆ (region ctxRaw 40 ⋆ (region stRaw 216 ⋆ Tail))) :=
      wit_extFr_insert hFr2 (fun _ => wit_region_mem_base (by decide))
    intro q c hq mx hmx
    exact sep_mem_of_left
      (by dsimp only [Finit, Tail] at hmx ⊢; fperm hmx :
        ((region opsRaw 56 ⋆ (region ctxRaw 40 ⋆ (region stRaw 216 ⋆ Tail))) ⋆ _) mx)
      (hFr3' q c hq)
  -- `lkTcStateInitExtSpec (stRaw, sfuWitRt, 0#64, sfuWitEnvP)`
  refine witDel16_tcStateInit (H := H) (by decide) hFr3
    (by dsimp only [ext3, Finit, Tail] at hm3 ⊢; fperm hm3)
    (fun m4 hm4 => by
      rw [ite_eq_left rfl]
      refine witTwoZoneExt_free (sz := 56#64) hops0 (by decide) hExt3Ops
        (by dsimp only [Finit] at hm4; fperm hm4) fun m5 hm5 => ?_
      refine witTwoZoneExt_free (sz := 40#64) hctx0 (by decide) hExt3Ctx (by fperm hm5)
        fun m6 hm6 => ?_
      refine witTwoZoneExt_free (sz := 216#64) hst0 (by decide) hExt3St (by fperm hm6)
        fun m7 hm7 => ?_
      exact hOptOom m7 (by dsimp only [Tail]; fperm hm7))
    fun m4 hm4 => ?_
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  -- Enter `lkSfAdAddInductiveRunSpec`: unpack `ctxRaw` (40B) and `opsRaw` (56B)!
  obtain ⟨s, nm, hashV, w, hs0, hsNs, hsAl, hnm0, hnmNs, hnmAl, hnmNeS, hHsN, hHnmN, hExtSN,
    hExtNmN, hSNeds, hNmNeDs, hdc, hdl, hloGe, hloLt, hcs, hm4F⟩ := hm4
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, hm4O⟩ := wit_region_split_ops56
    (by dsimp only [Finit] at hm4F; fperm hm4F : (region opsRaw 56 ⋆ _) m4)
  obtain ⟨c0, c1, c2, c3, c4, c5, hm4C⟩ := wit_region_split_ctx40
    (by fperm hm4O : (region ctxRaw 40 ⋆ _) m4)
  let Rm4 : Mem 64 → Prop :=
    w.mem ⋆ (witFreshNmObj s hashV).atPtr nm ⋆ witFreshSObj.atPtr s ⋆
    sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
    lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    cell64 sfCbWitCtx sfuWitSt ⋆ cell (t := i32) (sfCbWitCtx + 32#64) 0#32 ⋆
    cell (t := i32) (sfCbWitCtx + 36#64) 0#32 ⋆
    witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  refine ⟨sfuWitRt, 0#64, sfuWitEnvP, sfuWitHooks, 100#64, 100#64,
    sfIndWitAddrs.indWhnfFn, sfIndWitAddrs.indInferFn, sfIndWitAddrs.indCheckFn,
    sfIndWitAddrs.indEnsSortFn, sfIndWitAddrs.indEnsTypeFn, sfIndWitAddrs.indIsDefEqFn,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm4,
    sfIndWitRo_indMatch.1, sfIndWitRo_indMatch.2.1, sfIndWitRo_indMatch.2.2.1,
    sfIndWitRo_indMatch.2.2.2.1, sfIndWitRo_indMatch.2.2.2.2.1, sfIndWitRo_indMatch.2.2.2.2.2,
    by dsimp only [Rm4]; unfold lkSfCtxMem at hm4C ⊢; fperm hm4C, fun m5 hm5 => ?_⟩
  -- `S_ok` returns `0#32` immediately; read `innerErr = 0#32` from `ctxRaw + 32#64`
  dsimp only [S_ok, lkCps]
  refine ⟨0#32, _, by unfold lkSfCtxMem at hm5; fperm hm5, ?_⟩
  -- Free `stRaw` (including `rc = 1` `"_kernel_fresh"` `(nm, s)`) via `sfTcStateDestroyGenSpec`!
  let Fdest : Mem 64 → Prop :=
    lkSfCtxMem ctxRaw stRaw sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    lkSfIndTcOpsMem opsRaw sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn
      sfIndWitAddrs.indCheckFn sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn
      sfIndWitAddrs.indIsDefEqFn ctxRaw ⋆
    sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ Tail
  have hIn5 : WitDel16Inited sfuWitRt stRaw 0#64 sfuWitEnvP 0#64 H ext3 Fdest m5 :=
    ⟨s, nm, hashV, w, hs0, hsNs, hsAl, hnm0, hnmNs, hnmAl, hnmNeS, hHsN, hHnmN, hExtSN,
      hExtNmN, hSNeds, hNmNeDs, hdc, hdl, hloGe, hloLt, hcs, by
        dsimp only [Rm4, Fdest, Tail] at hm5 ⊢; unfold lkSfCtxMem at hm5 ⊢; fperm hm5⟩
  refine witDel16_tcStateDestroyGen hIn5 fun m6 hm6 => ?_
  -- Free `opsRaw`, `ctxRaw`, `stRaw` via `3× c0MheapFreeSpec`!
  have hm6Ops : (WitDel16Zone sfuWitRt H ext3 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
      region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆
      lkSfCtxMem ctxRaw stRaw sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      sfScratchPad 40#64 ctxRaw ⋆ Tail) m6 := by
    have t := sep_mono (P' := region opsRaw 56) (fun _ ho => lkSfIndTcOpsMem_to_region ho)
      (by dsimp only [Fdest] at hm6; fperm hm6 :
        (lkSfIndTcOpsMem opsRaw sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn
          sfIndWitAddrs.indCheckFn sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn
          sfIndWitAddrs.indIsDefEqFn ctxRaw ⋆ _) m6)
    fperm t
  refine witDel16_free (H := H) (sz := 56#64)
    (F := region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆
      lkSfCtxMem ctxRaw stRaw sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      sfScratchPad 40#64 ctxRaw ⋆ Tail)
    hops0 (by decide) hExt3Ops (by fperm hm6Ops) fun m7 hm7 => ?_
  have hm7Ctx : (WitDel16Zone sfuWitRt H (ext3.erase opsRaw) ⋆
      region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
      (region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ Tail)) m7 := by
    have t := sep_mono (P' := region ctxRaw 40) (fun _ hc => wit_lkSfCtxMem_to_region40 hc)
      (by fperm hm7 : (lkSfCtxMem ctxRaw stRaw sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ _) m7)
    fperm t
  refine witDel16_free (H := H) (sz := 40#64)
    (F := region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ Tail)
    hctx0 (by decide) hExt3Ctx hm7Ctx fun m8 hm8 => ?_
  refine witDel16_free (H := H) (sz := 216#64) (F := Tail) hst0 (by decide) hExt3St
    (by fperm hm8) fun m9 hm9 => ?_
  -- Write `lkSfResolveIndErr 0#32 0#32 = 0#32` to `sfCbWitOps + 48#64` & restore core!
  have hRes0 : lkSfResolveIndErr 0#32 0#32 = 0#32 := by decide
  rw [hRes0]
  dsimp only [sfWriteOptU32]; rw [ite_eq_right (by decide : sfCbWitOps + 48#64 ≠ 0#64)]
  refine ⟨0#32, _, by
    dsimp only [Tail, witIndBuf3Mem, witIndBaseTail] at hm9
    unfold lkAddDeclTcOpsMem at hm9; fperm hm9, fun m10 hm10 => ?_⟩
  obtain ⟨R10, hR10⟩ : ∃ R10,
      (WitDel16Zone sfuWitRt H (((ext3.erase opsRaw).erase ctxRaw).erase stRaw) ⋆ R10) m10 := by
    framecalc using hm10
  exact ⟨Or.inl rfl, fun _ => ⟨R10, witDel16Zone_to_liveHeapExtCore hR10⟩⟩

/-- **Headline `0`-Hypothesis Concrete Witness 3 (`sfAddIndWit_real_tcStateDestroyExt_exec`,
`isForall = false`)**:
On real `9`-region `c0MultiHeapMod` `delCap = 16` concrete memory `m0` (`witInd_9reg_state_del16`),
allocates a `216`-byte `LkTcState` via `c0MheapMallocSpec`, initializes it via real
`lkTcStateInitExtSpec` (genuinely allocating `rc = 1` `"_kernel_fresh"` `(nm, s)` + `7` empty
caches), AND on the **exact same initialized memory `m2`** proves:
1. `sfTcStateCleanMem` + `sfTcStatePrivOwn` + `LkLiveHeapExtCore sfuWitRt H` ALL hold,
2. **`FullWpL1Dec.sfTcStateDestroyGenSpec`** genuinely frees `rc = 1` `(nm, s)` and restores
   `LkLiveHeapExtCore sfuWitRt H ⋆ region stRaw 216`, AND
3. **`UnivArenaDriverWpExt.lkTcStateDestroyExtSpec`** genuinely frees `rc = 1` `(nm, s)` and
   restores `LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty ext1 ⋆ region stRaw 216`
   (`H ⊆_heap H'`)! -/
theorem sfAddIndWit_real_tcStateDestroyExt_exec :
    ∃ (H : LkHeapMap) (ext0 : AllocMap) (m0 : Mem 64),
      c0MheapMallocSpec (sfuWitRt, 216#64, ()) m0 (fun (stRaw, ()) m1 =>
        stRaw = 0#64 ∨
        (stRaw ≠ 0#64 ∧
          lkTcStateInitExtSpec (stRaw, sfuWitRt, 0#64, sfuWitEnvP, ()) m1 (fun (ok, ()) m2 =>
            ok = 0#32 ∨
            (ok ≠ 0#32 ∧
              (∃ F, (LkLiveHeapExtCore sfuWitRt H ⋆
                sfTcStateLiveMemH H stRaw sfuWitRt 0#64 sfuWitEnvP ⋆ F) m2) ∧
              sfTcStateLivePrivOwn sfuWitRt H stRaw m2 ∧
              (∃ F, (LkLiveHeapExtCore sfuWitRt H ⋆
                sfTcStateCleanMem stRaw sfuWitRt 0#64 sfuWitEnvP ⋆ F) m2) ∧
              sfTcStatePrivOwn sfuWitRt stRaw m2 ∧
              sfTcStateDestroyGenSpec (stRaw, ()) m2
                (fun () m3 => ∃ F',
                  (LkLiveHeapExtCore sfuWitRt H ⋆ region stRaw 216 ⋆ F') m3)
                (fun _ _ _ _ => False) ∧
              lkTcStateDestroyExtSpec (stRaw, ()) m2
                (fun () m3 => ∃ H' F', H ⊆_heap H' ∧
                  (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty
                    (ext0.insert stRaw (allocCap 216)) ⋆ region stRaw 216 ⋆ F') m3)
                (fun _ _ _ _ => False)))
            (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) := by
  obtain ⟨pNm, pMapBuf, pIoBuf, pPsetBuf, H, m0, _, _, _, _, hExtFr0, hm0⟩ :=
    witInd_9reg_state_del16
  let ext0 := witIndExt0 pMapBuf pIoBuf pPsetBuf
  let Tail : Mem 64 → Prop :=
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  refine ⟨H, ext0, m0, ?_⟩
  refine witDel16_malloc (by decide)
    (by dsimp only [ext0, Tail]; fperm hm0 : (WitDel16Zone sfuWitRt H ext0 ⋆ Tail) m0)
    (fun _ _ => Or.inl rfl) fun stRaw m1 hst0 _ hm1 => Or.inr ⟨hst0, ?_⟩
  let Frest : Mem 64 → Prop :=
    sfScratchPad 216#64 stRaw ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hFr1 : LkExtFramed (ext0.insert stRaw (allocCap 216))
      (cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ region stRaw 216 ⋆ Frest) := by
    have hFr0' : LkExtFramed (ext0.insert stRaw (allocCap 216)) (region stRaw 216 ⋆ Tail) :=
      wit_extFr_insert hExtFr0 (fun _ => wit_region_mem_base (by decide))
    intro q c hq mx hmx
    exact sep_mem_of_left
      (by dsimp only [Frest, Tail] at hmx ⊢; fperm hmx : ((region stRaw 216 ⋆ Tail) ⋆ _) mx)
      (hFr0' q c hq)
  refine witDel16_tcStateInit (H := H) (by decide) hFr1
    (by dsimp only [Frest, Tail] at hm1 ⊢; fperm hm1)
    (fun _ _ => Or.inl rfl) fun m2 hm2 => Or.inr ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hCl := (witDel16Inited_to_cleanMem hm2).1
    refine ⟨cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ Frest, ?_⟩
    have h1 : (sfTcStateCleanMem stRaw sfuWitRt 0#64 sfuWitEnvP ⋆
        (LkLiveHeapExtCore sfuWitRt H ⋆ (cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ Frest))) m2 := by
      fperm hCl
    have h2 := sep_mono (fun _ => sfTcStateCleanMem_to_liveMemH (H := H)) h1
    fperm h2
  · exact sfTcStatePrivOwn_to_livePrivOwn (by fperm (witDel16Inited_to_cleanMem hm2).1)
      (witDel16Inited_to_cleanMem hm2).2
  · exact ⟨_, (witDel16Inited_to_cleanMem hm2).1⟩
  · exact (witDel16Inited_to_cleanMem hm2).2
  · exact witDel16_tcStateDestroyGen hm2 fun m3 hm3 =>
      ⟨cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ Frest, by
        have t := witDel16Zone_to_liveHeapExtCore
          (by fperm hm3 : (WitDel16Zone sfuWitRt H (ext0.insert stRaw (allocCap 216)) ⋆
            (region stRaw 216 ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ Frest)) m3)
        fperm t⟩
  · exact witDel16_tcStateDestroyExt
      (by intro q c hq mx hmx; exact hFr1 q c hq mx (by fperm hmx))
      hm2 fun H' m3 hLe hm3 => ⟨H', cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ Frest, hLe, by fperm hm3⟩

/-- Concrete non-vacuous `CodeSpecEnv` binding `sfIndWitAddrs.addIndFn` to real compiled
`lkSfAdAddInductiveSpec` AND all `6/6` `sfIndWitAddrs.ind*Fn` to real compiled `sfIndCbEnv`! -/
@[expose] def sfIndWitRealPsi (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
    (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    if p = sfIndWitAddrs.addIndFn then
      ∃ (ha : as = [i64, i64, i64, i64, i64, i64]) (hb : bs = [i32]),
        lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
          (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec S_addInd)
          (ha ▸ xs) m (hb ▸ Q) X
    else
      ∃ f, ro.codeAddr f = some p ∧
        ∀ (r : Tup Val bs) (m' : Mem 64),
          (∀ (Ψ0 : CodeSpecEnv) Q',
            sfIndCbEnv ro Ψ0 witCbBotAlgEnv f as bs xs m Q' X → Q' r m') →
          Q r m'

/-- **Headline `0`-Hypothesis Concrete Witness 4 (`sfAddIndWit_false_induct_half_nonvacuous`,
`isForall = false`)**:
On concrete `9`-region `c0MultiHeapMod` memory `(pSort, m0)` with ONE shared non-vacuous
`(Ψ, S_addInd)` (`witCbBotAlgEnv := False`, `¬ Ψ sfIndWitRo 0xDEAD#64 ... True False`, where
`S_addInd` uses the candid positive-execution unit-harness environment `nvPosIndEnv`):
1. Populated-cache freeing-safe **`LkIndHeapExtFaithful`** on real `(sfTcStateLiveMemH,
   sfTcStateLivePrivOwn sfuWitRt, lkTcStateInitExtSpec, sfTcStateDestroyGenSpec)` (ZERO
   `SfTcStateFrameOk`!),
2. **`SfInd6CbSoundOps`** with ALL `6/6` compiled `lk_sf_ind_*` callbacks conforming to
   `sfIndCbEnv` (`Γalg := False`, `0` mocks!) AND positively firing through `Ψ sfIndWitRo` on
   concrete `(pSort, m0)`!
3. **Framed `AddIndFaithfulB VBudget.empty`** on `False : Prop` (`[lkFalseTypeW]`) over the exact
   framed `sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt sfuWitRt) ... (fun H => SfIndScratchFrameH
   sfTcStateLiveMemH sfScratchPad ... H ⋆ emp)` matching `sfAddIndSnap_induct_half_of_compiled`!
4. 19-rule **`DeclAddOutcomeCastB`** for `False : Prop` extending `({}, Spec.VEnv.empty)` to
   `(lkEnvFalseW, vFalseDeclWitness.addInduct Spec.VEnv.empty)`, AND
5. Unconditional 19-rule **`False` consistency**:
   `¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' (vFalseDeclWitness.addInduct Spec.VEnv.empty) oc' 0
   (fun _ => 0) [] t (.const stdFalseName [])`! -/
theorem sfAddIndWit_false_induct_half_nonvacuous :
    ∃ (pSort : BitVec 64) (m0 : Mem 64) (declPtr stRaw ctxRaw opsRaw : BitVec 64)
      (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
      (Ψ : RoState → CodeSpecEnv)
      (bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      let denFramed := sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt sfuWitRt) sfIndWitAddrs
        sfCbWitOps LkHeapMap.empty (fun p => p = declPtr)
        (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad sfuWitRt 0#64 sfuWitEnvP
          stRaw ctxRaw opsRaw sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn
          sfIndWitAddrs.indCheckFn sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn
          sfIndWitAddrs.indIsDefEqFn H ⋆ emp)
        (fun H mx => sfTcStateLivePrivOwn sfuWitRt H stRaw mx ∧
          SfScratchOwned (sfScratchOwn sfuWitRt)
            [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] mx)
        Spec.VEnv.empty {} []
      CodeSpecMono (Ψ sfIndWitRo) ∧
      (¬ Ψ sfIndWitRo 0xDEAD#64 [] [] () m0 (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      LkIndHeapExtFaithful sfuWitRt Ψ sfIndWitRo sfIndWitAddrs
        c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec S_addInd
        sfScratchPad (sfScratchOwn sfuWitRt) sfTcStateLiveMemH (sfTcStateLivePrivOwn sfuWitRt)
        0#64 sfuWitEnvP declPtr sfCbWitOps ∧
      SfInd6CbSoundOps Ψ sfIndWitRo witCbBotAlgEnv
        sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn sfIndWitAddrs.indCheckFn
        sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn sfIndWitAddrs.indIsDefEqFn ∧
      Ψ sfIndWitRo sfIndWitAddrs.indWhnfFn [i64, i64, i64, i32, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
        (fun (r, ()) _ => r = 0#64 ∨ r = pSort) (fun _ _ _ _ => False) ∧
      Ψ sfIndWitRo sfIndWitAddrs.indInferFn [i64, i64, i64, i32, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
        (fun (r, ()) _ => r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H', LiveExprIn H' r (.sort (.succ .zero))))
        (fun _ _ _ _ => False) ∧
      Ψ sfIndWitRo sfIndWitAddrs.indCheckFn [i64, i64, i64, i32, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, 1#64, ()) m0
        (fun (r, ()) _ => r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H', LiveExprIn H' r (.sort (.succ .zero))))
        (fun _ _ _ _ => False) ∧
      Ψ sfIndWitRo sfIndWitAddrs.indEnsSortFn [i64, i64, i64, i32, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
        (fun (r, ()) _ => r = 0#64 ∨ r = pSort) (fun _ _ _ _ => False) ∧
      Ψ sfIndWitRo sfIndWitAddrs.indEnsTypeFn [i64, i64, i64, i32, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
        (fun (r, ()) _ => r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H', LiveExprIn H' r (.sort (.succ .zero))))
        (fun _ _ _ _ => False) ∧
      Ψ sfIndWitRo sfIndWitAddrs.indIsDefEqFn [i64, i64, i64, i32, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, pSort, ()) m0
        (fun (r, ()) _ => r = 1#32 ∨ r = 2#32) (fun _ _ _ _ => False) ∧
      AddIndFaithfulB VBudget.empty S_addInd denFramed (SfIndDeclAt sfuWitRt [] 0 [lkFalseTypeW])
        Spec.VEnv.empty {} sfuWitRt 0#64 sfuWitEnvP declPtr opsRaw [] 0 [lkFalseTypeW] ∧
      DeclAddOutcomeCastB VBudget.empty VBudget.empty {} Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) (.inductDecl [] 0 [lkFalseTypeW] false)
        bud' bud' lkEnvFalseW (vFalseDeclWitness.addInduct Spec.VEnv.empty) oc' ∧
      (vFalseDeclWitness.addInduct Spec.VEnv.empty).constants stdFalseName =
        some ⟨0, .sort .zero⟩ ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' (vFalseDeclWitness.addInduct Spec.VEnv.empty) oc'
        0 (fun _ => 0) [] t (.const stdFalseName []) := by
  obtain ⟨pSort, m0, hExec6⟩ := sfAddIndWit_real_6_ind_callbacks_exec
  let declPtr : BitVec 64 := 0xA8000#64
  let stRaw : BitVec 64 := 0xA9000#64
  let ctxRaw : BitVec 64 := 0xAA000#64
  let opsRaw : BitVec 64 := 0xAB000#64
  let denFramed := sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt sfuWitRt) sfIndWitAddrs sfCbWitOps
    LkHeapMap.empty (fun p => p = declPtr)
    (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad sfuWitRt 0#64 sfuWitEnvP
      stRaw ctxRaw opsRaw sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn
      sfIndWitAddrs.indCheckFn sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn
      sfIndWitAddrs.indIsDefEqFn H ⋆ emp)
    (fun H mx => sfTcStateLivePrivOwn sfuWitRt H stRaw mx ∧
      SfScratchOwned (sfScratchOwn sfuWitRt)
        [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] mx)
    Spec.VEnv.empty {} []
  -- Positive-execution unit-harness environment `nvPosIndEnv` over exact `denFramed`:
  let Γp := nvPosIndEnv sfuWitRt denFramed sfuWitEnvP declPtr
  let S_addInd := lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γp)
  let Ψ := sfIndWitRealPsi S_addInd
  have hAiM : SpecMono S_addInd := nvPosIndEnv_addInd_mono sfuWitRt denFramed sfuWitEnvP declPtr
  have hRunM : SpecMono (lkSfAdAddInductiveRunSpec sfIndWitRo sfTcStateDestroyGenSpec
      c0MheapFreeSpec S_addInd) := by
    rintro ⟨_, _, _, _, _, oer, ⟨⟩⟩ _ _ _ _ _
      ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
       c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
       hW, hI, hC0, hS, hT, hD, hm0, hk1⟩ hi
    refine ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
      c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
      hW, hI, hC0, hS, hT, hD, hm0,
      fun m1 hm1 => lkCps_mono hAiM (hk1 m1 hm1) fun ⟨_, ⟨⟩⟩ _ ⟨inE, Ri, hm2, hd2⟩ =>
        ⟨inE, Ri, hm2, lkCps_mono sfTcStateDestroyGenSpec_mono hd2 fun () _ h3 =>
          lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun () _ h4 =>
            lkCps_mono c0MheapFreeSpec_mono_d2 h4 fun () _ h5 =>
              lkCps_mono c0MheapFreeSpec_mono_d2 h5 fun () _ h6 => by
                dsimp only [sfWriteOptU32] at h6 ⊢
                by_cases ho : oer = 0#64
                · rw [ite_eq_left ho] at h6 ⊢; exact hi _ _ h6
                · rw [ite_eq_right ho] at h6 ⊢
                  rcases h6 with ⟨old, Rw, hmw, hkw⟩
                  exact ⟨old, Rw, hmw, fun m7 hm7 => hi _ _ (hkw m7 hm7)⟩⟩⟩
  have hAdM : SpecMono (lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec
      lkTcStateInitExtSpec (lkSfAdAddInductiveRunSpec sfIndWitRo sfTcStateDestroyGenSpec
        c0MheapFreeSpec S_addInd)) := by
    rintro ⟨tcCtx, rt, pool, env, decl, outErr, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkSfAdAddInductiveSpec, lkCps] at h ⊢
    by_cases hbad : tcCtx = 0#64 ∨ rt = 0#64 ∨ env = 0#64
    · rw [ite_eq_left hbad] at h ⊢
      dsimp only [sfWriteOptU32] at h ⊢
      by_cases ho : outErr = 0#64
      · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
      · rw [ite_eq_right ho] at h ⊢; rcases h with ⟨old, Rw, hmw, hkw⟩
        exact ⟨old, Rw, hmw, fun m1 hm1 => hi _ _ (hkw m1 hm1)⟩
    · rw [ite_eq_right hbad] at h ⊢
      refine lkCps_mono c0MheapMallocSpec_mono_d2 h fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases hst : stRaw = 0#64
      · rw [ite_eq_left hst] at h1 ⊢
        dsimp only [sfWriteOptU32] at h1 ⊢
        by_cases ho : outErr = 0#64
        · rw [ite_eq_left ho] at h1 ⊢; exact hi _ _ h1
        · rw [ite_eq_right ho] at h1 ⊢; rcases h1 with ⟨old, Rw, hmw, hkw⟩
          exact ⟨old, Rw, hmw, fun m2 hm2 => hi _ _ (hkw m2 hm2)⟩
      · rw [ite_eq_right hst] at h1 ⊢
        refine lkCps_mono c0MheapMallocSpec_mono_d2 h1 fun ⟨ctxRaw, ⟨⟩⟩ m2 h2 => ?_
        dsimp only at h2 ⊢
        by_cases hct : ctxRaw = 0#64
        · rw [ite_eq_left hct] at h2 ⊢
          refine lkCps_mono c0MheapFreeSpec_mono_d2 h2 fun () m3 h3 => ?_
          dsimp only [sfWriteOptU32] at h3 ⊢
          by_cases ho : outErr = 0#64
          · rw [ite_eq_left ho] at h3 ⊢; exact hi _ _ h3
          · rw [ite_eq_right ho] at h3 ⊢; rcases h3 with ⟨old, Rw, hmw, hkw⟩
            exact ⟨old, Rw, hmw, fun m4 hm4 => hi _ _ (hkw m4 hm4)⟩
        · rw [ite_eq_right hct] at h2 ⊢
          refine lkCps_mono c0MheapMallocSpec_mono_d2 h2 fun ⟨opsRaw, ⟨⟩⟩ m3 h3 => ?_
          dsimp only at h3 ⊢
          by_cases hop : opsRaw = 0#64
          · rw [ite_eq_left hop] at h3 ⊢
            refine lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun () _ h4 =>
              lkCps_mono c0MheapFreeSpec_mono_d2 h4 fun () m5 h5 => ?_
            dsimp only [sfWriteOptU32] at h5 ⊢
            by_cases ho : outErr = 0#64
            · rw [ite_eq_left ho] at h5 ⊢; exact hi _ _ h5
            · rw [ite_eq_right ho] at h5 ⊢; rcases h5 with ⟨old, Rw, hmw, hkw⟩
              exact ⟨old, Rw, hmw, fun m6 hm6 => hi _ _ (hkw m6 hm6)⟩
          · rw [ite_eq_right hop] at h3 ⊢
            refine lkTcStateInitExtSpec_mono _ _ _ _ _ _ h3 fun ⟨ok, ⟨⟩⟩ m4 h4 => ?_
            dsimp only at h4 ⊢
            by_cases hok : ok = 0#32
            · rw [ite_eq_left hok] at h4 ⊢
              refine lkCps_mono c0MheapFreeSpec_mono_d2 h4 fun () _ h5 =>
                lkCps_mono c0MheapFreeSpec_mono_d2 h5 fun () _ h6 =>
                  lkCps_mono c0MheapFreeSpec_mono_d2 h6 fun () m7 h7 => ?_
              dsimp only [sfWriteOptU32] at h7 ⊢
              by_cases ho : outErr = 0#64
              · rw [ite_eq_left ho] at h7 ⊢; exact hi _ _ h7
              · rw [ite_eq_right ho] at h7 ⊢; rcases h7 with ⟨old, Rw, hmw, hkw⟩
                exact ⟨old, Rw, hmw, fun m8 hm8 => hi _ _ (hkw m8 hm8)⟩
            · rw [ite_eq_right hok] at h4 ⊢
              exact lkCps_mono hRunM h4 hi
  have hMono : CodeSpecMono (Ψ sfIndWitRo) := by
    intro p as bs xs m Q1 Q2 h imp
    dsimp only [Ψ, sfIndWitRealPsi] at h ⊢
    by_cases hp : p = sfIndWitAddrs.addIndFn
    · rw [ite_eq_left hp] at h ⊢
      rcases h with ⟨rfl, rfl, hAd⟩
      exact ⟨rfl, rfl, hAdM _ _ _ _ _ _ hAd imp⟩
    · rw [ite_eq_right hp] at h ⊢
      rcases h with ⟨f, hf, hAll⟩
      exact ⟨f, hf, fun r m' hk => imp r m' (hAll r m' hk)⟩
  have hNotDead : ¬ Ψ sfIndWitRo 0xDEAD#64 [] [] () m0
      (fun _ _ => True) (fun _ _ _ _ => False) := by
    intro h; dsimp only [Ψ, sfIndWitRealPsi] at h
    rw [ite_eq_right (by decide : (0xDEAD#64 : BitVec 64) ≠ sfIndWitAddrs.addIndFn)] at h
    rcases h with ⟨f, hf, _⟩
    dsimp only [sfIndWitRo] at hf
    by_cases h1 : f = "lk_sf_ad_check"
    · rw [ite_eq_left h1] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h1] at hf
    by_cases h2 : f = "lk_sf_ad_ensure_sort"
    · rw [ite_eq_left h2] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h2] at hf
    by_cases h3 : f = "lk_sf_ad_is_prop"
    · rw [ite_eq_left h3] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h3] at hf
    by_cases h4 : f = "lk_sf_ad_is_def_eq"
    · rw [ite_eq_left h4] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h4] at hf
    by_cases h5 : f = "lk_sf_ad_add_inductive"
    · rw [ite_eq_left h5] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h5] at hf
    by_cases h6 : f = "lk_sf_ind_whnf"
    · rw [ite_eq_left h6] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h6] at hf
    by_cases h7 : f = "lk_sf_ind_infer"
    · rw [ite_eq_left h7] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h7] at hf
    by_cases h8 : f = "lk_sf_ind_check"
    · rw [ite_eq_left h8] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h8] at hf
    by_cases h9 : f = "lk_sf_ind_ensure_sort"
    · rw [ite_eq_left h9] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h9] at hf
    by_cases h10 : f = "lk_sf_ind_ensure_type"
    · rw [ite_eq_left h10] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h10] at hf
    by_cases h11 : f = "lk_sf_ind_is_def_eq"
    · rw [ite_eq_left h11] at hf; injection hf with e; exact absurd e (by decide)
    rw [ite_eq_right h11] at hf; cases hf
  have hHeap : LkIndHeapExtFaithful sfuWitRt Ψ sfIndWitRo sfIndWitAddrs
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec S_addInd
      sfScratchPad (sfScratchOwn sfuWitRt) sfTcStateLiveMemH (sfTcStateLivePrivOwn sfuWitRt)
      0#64 sfuWitEnvP declPtr sfCbWitOps :=
    lkIndHeapExtFaithful_of_compiled hAiM fun {m Q} => by
      dsimp only [Ψ, sfIndWitRealPsi]; rw [ite_eq_left rfl]
      exact ⟨fun ⟨rfl, rfl, h⟩ => h, fun h => ⟨rfl, rfl, h⟩⟩
  have hCb6 : SfInd6CbSoundOps Ψ sfIndWitRo witCbBotAlgEnv
      sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn sfIndWitAddrs.indCheckFn
      sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn sfIndWitAddrs.indIsDefEqFn :=
    { roMatch := sfIndWitRo_indMatch
      whnf_conforms := fun xs m Q h => by
        dsimp only [Ψ, sfIndWitRealPsi]
        rw [ite_eq_right (by decide : sfIndWitAddrs.indWhnfFn ≠ sfIndWitAddrs.addIndFn)]
        exact ⟨"lk_sf_ind_whnf", sfIndWitRo_indMatch.1, fun _ _ hk => hk (Ψ sfIndWitRo) Q h⟩
      infer_conforms := fun xs m Q h => by
        dsimp only [Ψ, sfIndWitRealPsi]
        rw [ite_eq_right (by decide : sfIndWitAddrs.indInferFn ≠ sfIndWitAddrs.addIndFn)]
        exact ⟨"lk_sf_ind_infer", sfIndWitRo_indMatch.2.1, fun _ _ hk => hk (Ψ sfIndWitRo) Q h⟩
      check_conforms := fun xs m Q h => by
        dsimp only [Ψ, sfIndWitRealPsi]
        rw [ite_eq_right (by decide : sfIndWitAddrs.indCheckFn ≠ sfIndWitAddrs.addIndFn)]
        exact ⟨"lk_sf_ind_check", sfIndWitRo_indMatch.2.2.1, fun _ _ hk => hk (Ψ sfIndWitRo) Q h⟩
      ensureSort_conforms := fun xs m Q h => by
        dsimp only [Ψ, sfIndWitRealPsi]
        rw [ite_eq_right (by decide : sfIndWitAddrs.indEnsSortFn ≠ sfIndWitAddrs.addIndFn)]
        exact ⟨"lk_sf_ind_ensure_sort", sfIndWitRo_indMatch.2.2.2.1,
          fun _ _ hk => hk (Ψ sfIndWitRo) Q h⟩
      ensureType_conforms := fun xs m Q h => by
        dsimp only [Ψ, sfIndWitRealPsi]
        rw [ite_eq_right (by decide : sfIndWitAddrs.indEnsTypeFn ≠ sfIndWitAddrs.addIndFn)]
        exact ⟨"lk_sf_ind_ensure_type", sfIndWitRo_indMatch.2.2.2.2.1,
          fun _ _ hk => hk (Ψ sfIndWitRo) Q h⟩
      isDefEq_conforms := fun xs m Q h => by
        dsimp only [Ψ, sfIndWitRealPsi]
        rw [ite_eq_right (by decide : sfIndWitAddrs.indIsDefEqFn ≠ sfIndWitAddrs.addIndFn)]
        exact ⟨"lk_sf_ind_is_def_eq", sfIndWitRo_indMatch.2.2.2.2.2,
          fun _ _ hk => hk (Ψ sfIndWitRo) Q h⟩ }
  have hRun6 := hExec6 (Ψ sfIndWitRo)
  have hAddF :=
    (nvPosIndEnv_addInd_faithful sfuWitRt 0#64 sfuWitEnvP declPtr opsRaw denFramed).2.2
  obtain ⟨hwfb, hsh, hdom, _, _⟩ := nv_false_induct_phase1_wfb8
  let bud' := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDeclWitness
    (fun _ => True)
  let oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
    fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vFalseDeclWitness) I np ni nf nrecs curIdx
  obtain ⟨hStep, hTr', hLe'⟩ := trEnvCastB_addInduct_pres
    (trEnvCastB_empty (InBound := fun k => k ≤ 8) (budSub := VBudget.empty) (bud := VBudget.empty)
      rfl fun _ _ h => h)
    nv_addInduct_false hdom rfl hwfb hsh
  have hAligned' : EnvFreshAligned lkEnvFalseW (vFalseDeclWitness.addInduct Spec.VEnv.empty) :=
    envFreshAligned_addInduct envFreshAligned_empty nv_addInduct_false
  have hOut : DeclAddOutcomeCastB VBudget.empty VBudget.empty {} Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.inductDecl [] 0 [lkFalseTypeW] false)
      bud' bud' lkEnvFalseW (vFalseDeclWitness.addInduct Spec.VEnv.empty) oc' :=
    ⟨hTr'.wf_cast, hTr', hAligned', hLe', vFalseDeclWitness, nv_addInduct_false, hStep⟩
  have hFalseC : (vFalseDeclWitness.addInduct Spec.VEnv.empty).constants stdFalseName =
      some ⟨0, .sort .zero⟩ := by
    have h0 := (addInduct_const_lookup hwfb.wf).1 0 (by decide)
    have hEqNm : vFalseDeclWitness.types[0].name = stdFalseName := by
      simp only [vFalseDeclWitness, stdFalseName, vNmFalse, VName.mkStr1,
        byteArray_toList_eq_data_toList]; rfl
    rw [hEqNm] at h0; exact h0
  have hCons := wfStd3CastB_consistent_bounded hTr'.wf_cast hFalseC
  exact ⟨pSort, m0, declPtr, stRaw, ctxRaw, opsRaw, S_addInd, Ψ, bud', oc',
    hMono, hNotDead, hHeap, hCb6,
    hCb6.whnf_conforms _ _ _ hRun6.2.2.1,
    hCb6.infer_conforms _ _ _ hRun6.2.2.2.1,
    hCb6.check_conforms _ _ _ hRun6.2.2.2.2.1,
    hCb6.ensureSort_conforms _ _ _ hRun6.2.2.2.2.2.1,
    hCb6.ensureType_conforms _ _ _ hRun6.2.2.2.2.2.2.1,
    hCb6.isDefEq_conforms _ _ _ hRun6.2.2.2.2.2.2.2,
    hAddF, hOut, hFalseC, hCons⟩

end

-- Compile-time `isForall = false` (0-hypothesis!) verification on ALL 5 headline witnesses!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``sfAddIndWit_real_6_ind_callbacks_exec,
             ``witInd_exec_check_populated_destroy_roundtrip,
             ``sfAddIndWit_real_addInd_freeing_exec,
             ``sfAddIndWit_real_tcStateDestroyExt_exec,
             ``sfAddIndWit_false_induct_half_nonvacuous] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAddIndWit_real_addInd_freeing_exec
#assert_std3 sfAddIndWit_real_tcStateDestroyExt_exec
#assert_std3 sfIndWitRealPsi
#assert_std3 sfAddIndWit_false_induct_half_nonvacuous

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitness
