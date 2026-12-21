/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Kissat10 Non-Inductive Callback-Bridge & Mode-V Closure Master Witness
(`SingleFile/UnivKissatNonIndCbCloseWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
compile-time `isForall = false` check, `0` `sorry`, `0` new open hypothesis structures) standalone
`0`-hypothesis master witness certifying EVERY constructive closure and EVERY formal obstruction
of `UnivKissatNonIndCbCloseBase` and `UnivKissatNonIndCbCloseTop`:

1. **Concrete `0`-Hypothesis Live Mode-V Unpinned-`cb` Obstruction
   (`obstruct_modeVAccel_unpinnedCb_sfuWitCfgModeV`):**
   constructs an explicit 7-block finite `Mem 64` ground-`.app` `SfStrictModeVCoreInv` state
   (`mvWitIdSort0Lk = (fun _ : Sort 1 => #0) (Sort 0)` + 96-byte `lkWhnfCtxMem` +
   `lkAccelHooksMem sfuWitHooks cb ...` with `cb ∈ {1#64, 2#64, 3#64}` outside
   `sfModeVNonIndPsi ... ro`) on `sfuWitCfgModeV budC oc` (`VEnv.empty`, where `SfUnifiedCicMeta`
   IS non-vacuously inhabited and `hooks = sfuWitHooks ≠ 0#64`!), proving for **EVERY**
   `(L1Mod, L2PlainMod, L2Mod, semL2Plain, semL2, ro)` that NO `Ψmv ≤ sfModeVNonIndPsi ... ro`
   can satisfy `SfStrictModeVAccelSound (sfuWitCfgModeV budC oc) Ψmv`!
2. **Master `0`-Hypothesis (`isForall = false`) Witness (`nv_kissat_nonInd_cb_close_zero_hyp`):**
   - Complete constructive closure across all 4 non-inductive Kissat10 declarations
     `idx ∈ {3, 7, 8, 9}` (`UInt64`, `evalNativeBinRc`, `bvSolveRc`, `thm kissat_unsat_ok`):
     `lkDeclLevelParams = []`, `lkDeclPinOn = false`, `Std3DeclPolicy`,
     `LkDeclLevelsBound InBound8`, `TcCastMeta InBound8` with LIVE `kissatPrefixOc idx ≠ False`
     (bypassing `SfMetaIndState7`!), `TrEnvCastB7`, `EnvFreshAligned`, `CrMetaBaseWfB`,
     `GEnvModel`, `DEnvModel` + `DOneCtorProjSem`, `bvSolve_kissatUnsat_evalNativeBinRc_20 = 20`,
     `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore`, and `hooks = 0#64`
     `SfStrictModeVAccelSound` into `sfModeVNonIndPsi`.
   - Concrete positive `SfCtxWfCbBridgeH` + `TcSoundOpsBCast` on `VEnv.empty` (`MR 82`).
   - Formal obstruction suite on `MR 114`'s `SfModeVNonIndWiringClean`:
     (a) `obstruct_sfUnifiedCicMeta_kissatPrefix_ge3` at all 4 non-inductive indices `3, 7, 8, 9`
         plus the explicit vacuous literal `modeVAccel_at` discharge,
     (b) `0`-hyp `obstruct_modeVAccel_unpinnedCb_sfuWitCfgModeV` across ALL `(L1..L2, ro)`,
     (c) `0`-hyp `obstruct_sfUnionCodeSpec_codeSpecAll_concrete` (Obstruction 3).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseWitness

open Std.ExtHashMap
open LeanQbe.T hiding VEnv
open LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open FullWpCanon KissatWitness NativeBinCb NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclCoreWp UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivTcEnvBridgeBase UnivTcCicEnvWpBase
open UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open UnivTcCicRuntimeWpCore (LkHeapTcWf)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH)
open UnivTcCicUnifiedWpBase UnivTcCicUnifiedWpWitness
open UnivTcCicUnifiedWp (lkEnvEmpty)
open UnivTcWhnfDeepWpBase (LkRcInv rcAdd1 rcSupp rcFull LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivLoopCastB7Base
open UnivCbBridgeWpTop UnivTcCbUnifiedBase UnivTcCtxWfTop UnivTcCtxWfMetaBWitness
open UnivAlgExprWpBase (LkAlgRcState)
open UnivAlgLctxWpBindCore (lkExprObjDataAt_of_liveExpr)
open UnivAlgLctxWpWitness (sfaWitLvl1Obj sfaWitSort0Obj sfaWitSort1Obj)
open UnivModeVAccelStrictBase
open UnivModeVAccelStrictWitness (mvWitIdSort0Lk)
open UnivMetaCicDepth UnivMetaCrNormSoundBase UnivMetaIndPreserveBase
open UnivMetaIndPreserveDepth UnivMetaHStr2Bounds UnivKissatGEnvTrEnv
open UnivKissat10ModeVStepsBase UnivKissat10ModeVStepsAccel UnivKissat10ModeVStepsChain
open UnivModeVNonIndWireBase UnivModeVNonIndWireTop
open UnivKissatNonIndCbCloseBase UnivKissatNonIndCbCloseTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatNonIndCbCloseWitness leaked arch imports: {arch.toList}"

/-! ## 1. Byte-Block, Cell-Swap, & 7-Block MultiHeap Allocation Helpers -/

private theorem at_append_sep_w {bs1 bs2 : List UInt8} {a1 a2 : BitVec 64} {n1 n2 : Nat}
    {P1 P2 : Mem 64 → Prop} (h1 : bs1.length = n1) (h2 : bs2.length = n2)
    (hfit : n1 + n2 ≤ 2 ^ 64) (ha2 : a1 + BitVec.ofNat 64 n1 = a2)
    (hp1 : P1 (bs1.At a1)) (hp2 : P2 (bs2.At a2)) :
    (P1 ⋆ P2) ((bs1 ++ bs2).At a1) := by
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  rw [← ha2, ← h1] at hp2
  rw [List.At_append bs1 bs2 a1 hlen]
  exact sep_iff.mpr ⟨bs1.At a1, bs2.At (a1 + BitVec.ofNat 64 bs1.length), rfl,
    List.disjoint_At_append bs1 bs2 a1 hlen, hp1, hp2⟩

private theorem array64_2_cells_w (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h
  exact h

private theorem array64_3_cells_w (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((bytes64 [a, b, c]).At p) := by
  have h := array64_bytes p [a, b, c] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 8#64 + 8#64) c)) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h
  fperm h

private theorem array64_4_cells_w (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h
  fperm h

private theorem i32_4_cells_w (p : BitVec 64) (a b c d : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b ⋆
     cell (t := i32) (p + 8#64) c ⋆ cell (t := i32) (p + 12#64) d)
      ((bytesOf (t := i32) [a, b, c, d]).At p) := by
  have h := array_bytes (t := i32) p [a, b, c, d] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_cons, array_cons, array_nil, sep_emp] at h
  change (cell (t := i32) p a ⋆ (cell (t := i32) (p + 4#64) b ⋆
    (cell (t := i32) (p + 4#64 + 4#64) c ⋆ cell (t := i32) (p + 4#64 + 4#64 + 4#64) d))) _ at h
  rw [show p + 4#64 + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl,
    show p + 8#64 + 4#64 = p + 12#64 by rw [BitVec.add_assoc]; rfl] at h
  fperm h

private theorem region_replace_dom_w {a : BitVec 64} {n : Nat} {P F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hNew : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' ∧ ∀ k, k ∈ m' ↔ k ∈ m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rcases h1 with ⟨bs1, hlen1, rfl⟩; rcases hReg with ⟨bs2, hlen2, rfl⟩
  have hdom : ∀ k, k ∈ bs2.At a ↔ k ∈ bs1.At a := fun k => by
    simp only [mem_At_iff, hlen1, hlen2]
  have hdisj : (bs2.At a).inter m2 = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    rw [inter_eq] at hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    have hbad : k ∈ (bs1.At a).inter m2 := by
      rw [inter_eq]; exact Std.ExtHashMap.mem_inter_iff.mpr ⟨(hdom k).mp hki.1, hki.2⟩
    rw [hd] at hbad; exact absurd hbad (by simp)
  refine ⟨(bs2.At a).union m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hdisj, hNew, h2⟩, fun k => ?_⟩
  simp only [union_eq, Std.ExtHashMap.mem_union_iff, hdom]

private theorem cell_swap_dom_w {t : Ty} {a0 : BitVec 64} {v0 v1 : Val t} {R0 : Mem 64 → Prop}
    {m0 : Mem 64} (h0 : (cell (t := t) a0 v0 ⋆ R0) m0) :
    ∃ m1 : Mem 64, (cell (t := t) a0 v1 ⋆ R0) m1 ∧ ∀ k, k ∈ m1 ↔ k ∈ m0 := by
  obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp h0
  have hA' : mA = (scalarToBytes t v0).At a0 := hA.symm
  let mA1 := (scalarToBytes t v1).At a0
  have hdom : ∀ k, k ∈ mA1 ↔ k ∈ mA := fun k => by
    rw [hA']; simp only [mA1, mem_At_iff, scalarToBytes_length]
  have hdisj : mA1.inter mB = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    rw [inter_eq] at hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    have hbad : k ∈ mA.inter mB := by
      rw [inter_eq]; exact Std.ExtHashMap.mem_inter_iff.mpr ⟨(hdom k).mp hki.1, hki.2⟩
    rw [hd] at hbad; exact absurd hbad (by simp)
  refine ⟨mA1.union mB, sep_iff.mpr ⟨mA1, mB, rfl, hdisj, rfl, hB⟩, fun k => ?_⟩
  simp only [union_eq, Std.ExtHashMap.mem_union_iff, hdom]

private theorem cell64_swap_dom_w {a0 v0 v1 : BitVec 64} {R0 : Mem 64 → Prop}
    {m0 : Mem 64} (h0 : (cell64 a0 v0 ⋆ R0) m0) :
    ∃ m1 : Mem 64, (cell64 a0 v1 ⋆ R0) m1 ∧ ∀ k, k ∈ m1 ↔ k ∈ m0 := by
  obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp h0
  have hA' : mA = (Int.toBytes 8 v0.toInt).At a0 := hA.symm
  let mA1 := (Int.toBytes 8 v1.toInt).At a0
  have hdom : ∀ k, k ∈ mA1 ↔ k ∈ mA := fun k => by
    rw [hA']; simp only [mA1, mem_At_iff, Int.toBytes_length]
  have hdisj : mA1.inter mB = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    rw [inter_eq] at hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    have hbad : k ∈ mA.inter mB := by
      rw [inter_eq]; exact Std.ExtHashMap.mem_inter_iff.mpr ⟨(hdom k).mp hki.1, hki.2⟩
    rw [hd] at hbad; exact absurd hbad (by simp)
  refine ⟨mA1.union mB, sep_iff.mpr ⟨mA1, mB, rfl, hdisj, rfl, hB⟩, fun k => ?_⟩
  simp only [union_eq, Std.ExtHashMap.mem_union_iff, hdom]

private theorem hooks_meta_swap_dom_w {cb0 cb cbCtx hi0 mi0 rj0 : BitVec 64}
    {ih0 wm0 : BitVec 32} {rm0 : LkRtMeta} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkAccelHooksMem sfuWitHooks cb0 cbCtx ih0 wm0 hi0 mi0 rj0 ⋆
           lkRtMetaMem sfuWitRt rm0 ⋆ F) m) :
    ∃ m', (lkAccelHooksMem sfuWitHooks cb cbCtx 0#32 1#32 hi0 mi0 rj0 ⋆
           lkRtMetaMem sfuWitRt { rm0 with liveObjs := 6 } ⋆ F) m' ∧
      ∀ k, k ∈ m' ↔ k ∈ m := by
  let Rest : Mem 64 → Prop :=
    cell64 (sfuWitHooks + 8#64) cbCtx ⋆ cell64 (sfuWitHooks + 24#64) hi0 ⋆
    cell64 (sfuWitHooks + 32#64) mi0 ⋆ cell64 (sfuWitHooks + 40#64) rj0 ⋆
    cell64 (sfuWitRt + 1552#64) rm0.delStack ⋆
    cell64 (sfuWitRt + 1560#64) (BitVec.ofNat 64 rm0.delLen) ⋆
    cell64 (sfuWitRt + 1568#64) (BitVec.ofNat 64 rm0.delCap) ⋆
    cell64 (sfuWitRt + 1584#64) (BitVec.ofNat 64 rm0.liveMpzLimbs) ⋆
    cell64 (sfuWitRt + 1592#64) (BitVec.ofNat 64 rm0.oomDrops) ⋆ F
  unfold lkAccelHooksMem lkRtMetaMem at hm ⊢
  obtain ⟨m1, hm1, hd1⟩ := cell64_swap_dom_w (v1 := cb)
    (by dsimp only [Rest]; fperm hm :
      (cell64 sfuWitHooks cb0 ⋆ (cell (t := i32) (sfuWitHooks + 16#64) ih0 ⋆
        cell (t := i32) (sfuWitHooks + 20#64) wm0 ⋆
        cell64 (sfuWitRt + 1576#64) (BitVec.ofNat 64 rm0.liveObjs) ⋆ Rest)) m)
  obtain ⟨m2, hm2, hd2⟩ := cell_swap_dom_w (t := i32) (v1 := 0#32)
    (by fperm hm1 : (cell (t := i32) (sfuWitHooks + 16#64) ih0 ⋆ (cell64 sfuWitHooks cb ⋆
      cell (t := i32) (sfuWitHooks + 20#64) wm0 ⋆
      cell64 (sfuWitRt + 1576#64) (BitVec.ofNat 64 rm0.liveObjs) ⋆ Rest)) m1)
  obtain ⟨m3, hm3, hd3⟩ := cell_swap_dom_w (t := i32) (v1 := 1#32)
    (by fperm hm2 : (cell (t := i32) (sfuWitHooks + 20#64) wm0 ⋆ (cell64 sfuWitHooks cb ⋆
      cell (t := i32) (sfuWitHooks + 16#64) 0#32 ⋆
      cell64 (sfuWitRt + 1576#64) (BitVec.ofNat 64 rm0.liveObjs) ⋆ Rest)) m2)
  obtain ⟨m4, hm4, hd4⟩ := cell64_swap_dom_w (v1 := 6#64)
    (by fperm hm3 : (cell64 (sfuWitRt + 1576#64) (BitVec.ofNat 64 rm0.liveObjs) ⋆
      (cell64 sfuWitHooks cb ⋆ cell (t := i32) (sfuWitHooks + 16#64) 0#32 ⋆
       cell (t := i32) (sfuWitHooks + 20#64) 1#32 ⋆ Rest)) m3)
  exact ⟨m4, by dsimp only [Rest] at hm4 ⊢; fperm hm4, fun k =>
    (hd4 k).trans ((hd3 k).trans ((hd2 k).trans (hd1 k)))⟩

private theorem allocMap_insert_none_w {live : AllocMap} {a p : BitVec 64} {c : Nat}
    (h : (live.insert a c) p = none) : p ≠ a ∧ live p = none := by
  by_cases hpa : p = a
  · subst hpa; simp [AllocMap.insert] at h
  · simp [AllocMap.insert, hpa] at h; exact ⟨hpa, h⟩

private theorem mheap_run_step_w {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ r m', Q r m' := by
  haveI : ModuleNoStackAlloc c0MultiHeapMod := ⟨by decide⟩
  have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
    simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  obtain ⟨_, _, _, res, _, hne, hok⟩ :=
    envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False) ⟨hsig, hspec⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨r, m', hok⟩

private theorem mem_c0Mheap_w {f : Fn} (hf : f ∈ c0_mheap_fns) : f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf

private theorem wit_add_and_alloc_ub {regs : List RegionEntry} {live : AllocMap}
    {F : Mem 64 → Prop} {base sz : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hub : ∀ r ∈ regs, r.base.toNat + r.cap ≤ base.toNat)
    (hszPos : 0 < sz.toNat) (hszLe : sz.toNat ≤ 96)
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ region base 33500 ⋆ F) m) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧ live p = none ∧
      (∀ r ∈ regs', r.base.toNat + r.cap ≤ base.toNat + 33500) ∧
      regs'.length = regs.length + 1 ∧
      (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
       region p (allocCap sz.toNat) ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_step_w (fn := c0_mheap_add_region)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
    (has_c0_mheap_add_region hSat (sfuWitRt, base, 33500#64, ()) m
      (fun (_, ()) m1 => (MultiHeapInv sfuWitRt (regs ++ [rNew]) live ⋆ F) m1) _
      ⟨regs, live, F, by rw [hcap33500]; fperm hm, fun _ m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
          · omega
          · exact absurd h2 (by decide)
          · rw [hcap33500] at h3; omega
          · rw [hcap33500, hpad0] at h4; unfold heapBytes pageStride at h4; omega
          · rw [hcap33500] at hnd; exact hnd (Or.inr (hub r hr))
        · rw [hcap33500] at hm1; exact hm1⟩)
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpal, hnone, regs', hgeom, hm2⟩ :=
    mheap_run_step_w (fn := c0_mheap_malloc) (mem_c0Mheap_w (by simp [c0_mheap_fns]))
      (has_c0_mheap_malloc hSat (sfuWitRt, sz, ()) m1
        (fun (p, ()) m2 => p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
          ∃ regs', SameRegionsGeom (regs ++ [rNew]) regs' ∧
            (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
             region p (allocCap sz.toNat) ⋆ F) m2) _
        ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
          rcases hres with ⟨_, hoom, _⟩ |
              ⟨regs', cap', hgeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm2⟩
          · exfalso
            have hrM : rNew ∈ regs ++ [rNew] := List.mem_append_right _ List.mem_cons_self
            exact not_mayOom_small_empty (by omega) (hoom rNew hrM)
          · subst hcapAc; exact ⟨hp0, hpal, hnone, regs', hgeom, hm2⟩⟩)
  have hpNs : isTaggedScalar p = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change p.toNat % 2 = 0; omega
  have hlen' : regs'.length = regs.length + 1 := by have := hgeom.1; simp at this; omega
  have hub' : ∀ r ∈ regs', r.base.toNat + r.cap ≤ base.toNat + 33500 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi0 : i < (regs ++ [rNew]).length := by simp; omega
    have hbi := (hgeom.2 i hi0 hi).2
    by_cases hilt : i < regs.length
    · rw [List.getElem_append_left hilt] at hbi
      have h0 := hub (regs[i]'hilt) (List.getElem_mem hilt)
      rw [hbi.1, hbi.2]; omega
    · have hiEq : i = regs.length := by simp at hi0; omega
      subst hiEq
      simp [rNew] at hbi
      rw [hbi.1, hbi.2]; exact Nat.le_refl _
  exact ⟨p, regs', m2, hp0, hpal, hpNs, hnone, hub', hlen', hm2⟩

private theorem witObj1_32_mem (hdr : LeanObjHdr) (c0 v : BitVec 64) (p : BitVec 64) :
    let obj : LkHeapObj := { hdr := hdr, cap := 32, pay := .ctor [c0] (scalarToBytes i64 v) }
    ∃ mObj, obj.atPtr p mObj ∧ region p 32 mObj := by
  intro obj
  let bs : List UInt8 := bytes64 [hdr.toWord, c0] ++ scalarToBytes i64 v ++ List.replicate 8 0
  have hsc : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_2_cells_w p hdr.toWord c0
  have h2 : bytes (p + 16#64) (scalarToBytes i64 v) ((scalarToBytes i64 v).At (p + 16#64)) := rfl
  have h3 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_w (n1 := 8) (n2 := 8) hsc List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_w (n1 := 16) (n2 := 16) (by simp [bytes64_length])
    (by simp [hsc]) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    List.append_assoc]
  fperm s1

private theorem witObj2_32_mem (hdr : LeanObjHdr) (c0 c1 v : BitVec 64) (p : BitVec 64) :
    let obj : LkHeapObj := { hdr := hdr, cap := 32, pay := .ctor [c0, c1] (scalarToBytes i64 v) }
    ∃ mObj, obj.atPtr p mObj ∧ region p 32 mObj := by
  intro obj
  let bs : List UInt8 := bytes64 [hdr.toWord, c0, c1] ++ scalarToBytes i64 v
  have hsc : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_3_cells_w p hdr.toWord c0 c1
  have h2 : bytes (p + 24#64) (scalarToBytes i64 v) ((scalarToBytes i64 v).At (p + 24#64)) := rfl
  have s1 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length]) hsc (by decide)
    rfl h1 h2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show 32 - (8 + (0 + 1 + 1) * 8 + 8) = 0 by decide, region_zero, sep_emp]
  fperm s1

private theorem witObj3_48_mem (hdr : LeanObjHdr) (c0 c1 c2 v : BitVec 64) (b : UInt8)
    (p : BitVec 64) :
    let obj : LkHeapObj :=
      { hdr := hdr, cap := 48, pay := .ctor [c0, c1, c2] (scalarToBytes i64 v ++ [b]) }
    ∃ mObj, obj.atPtr p mObj ∧ region p 48 mObj := by
  intro obj
  let sc := scalarToBytes i64 v ++ [b]
  let bs : List UInt8 := bytes64 [hdr.toWord, c0, c1, c2] ++ sc ++ List.replicate 7 0
  have hsc : sc.length = 9 := by simp [sc, scalarToBytes_length, Ty.bytes, Ty.size]
  have hlen : bs.length = 48 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_4_cells_w p hdr.toWord c0 c1 c2
  have h2 : bytes (p + 32#64) sc (sc.At (p + 32#64)) := rfl
  have h3 : region (p + 41#64) 7 ((List.replicate 7 0).At (p + 41#64)) :=
    ⟨List.replicate 7 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_w (n1 := 9) (n2 := 7) hsc List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_w (n1 := 32) (n2 := 16) (by simp [bytes64_length])
    (by simp [hsc]) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil,
    List.append_assoc]
  rw [show (scalarToBytes i64 v ++ [b]).length = 9 from hsc,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show 8 + (0 + 1 + 1 + 1) * 8 + 9 = 41 by decide,
    show 48 - 41 = 7 by decide]
  fperm s1

private theorem witWhnfCtx96_mem (raw envP fuel0 envVer : BitVec 64) :
    ∃ mW,
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64
        fuel0 0#32 0#32 1#32 1#32 envP envVer ⋆ region (raw + 96#64) 0) mW ∧
      region raw 96 mW := by
  let b1 := bytes64 [envP, 0#64, 0#64, 0#64]
  let b2 := bytes64 [0#64, 0#64, 0#64, fuel0]
  let b3 := bytesOf (t := i32) [0#32, 0#32, 1#32, 1#32]
  let b4 := bytes64 [envP, envVer]
  let bs := b1 ++ b2 ++ b3 ++ b4
  have h1l : b1.length = 32 := by simp [b1, bytes64_length]
  have h2l : b2.length = 32 := by simp [b2, bytes64_length]
  have h3l : b3.length = 16 := by simp [b3, bytesOf_length, Ty.bytes, Ty.size]
  have h4l : b4.length = 16 := by simp [b4, bytes64_length]
  have hlen : bs.length = 96 := by simp [bs, h1l, h2l, h3l, h4l]
  refine ⟨bs.At raw, ?_, ⟨bs, hlen, rfl⟩⟩
  have c1 := array64_4_cells_w raw envP 0#64 0#64 0#64
  have c2 := array64_4_cells_w (raw + 32#64) 0#64 0#64 0#64 fuel0
  have c3 := i32_4_cells_w (raw + 64#64) 0#32 0#32 1#32 1#32
  have c4 := array64_2_cells_w (raw + 80#64) envP envVer
  have s34 := at_append_sep_w (n1 := 16) (n2 := 16) h3l h4l (by decide)
    (by rw [BitVec.add_assoc]; rfl) c3 c4
  have s234 := at_append_sep_w (n1 := 32) (n2 := 32) h2l (by simp [h3l, h4l]) (by decide)
    (by rw [BitVec.add_assoc]; rfl) c2 s34
  have s1234 := at_append_sep_w (n1 := 32) (n2 := 64) h1l (by simp [h2l, h3l, h4l]) (by decide)
    rfl c1 s234
  rw [show (b1 ++ (b2 ++ (b3 ++ b4))) = bs by simp [bs, List.append_assoc]] at s1234
  rw [show raw + 32#64 + 8#64 = raw + 40#64 by rw [BitVec.add_assoc]; rfl,
    show raw + 32#64 + 16#64 = raw + 48#64 by rw [BitVec.add_assoc]; rfl,
    show raw + 32#64 + 24#64 = raw + 56#64 by rw [BitVec.add_assoc]; rfl,
    show raw + 64#64 + 4#64 = raw + 68#64 by rw [BitVec.add_assoc]; rfl,
    show raw + 64#64 + 8#64 = raw + 72#64 by rw [BitVec.add_assoc]; rfl,
    show raw + 64#64 + 12#64 = raw + 76#64 by rw [BitVec.add_assoc]; rfl,
    show raw + 80#64 + 8#64 = raw + 88#64 by rw [BitVec.add_assoc]; rfl] at s1234
  rw [region_zero, sep_emp]
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem
  fperm s1234

private def witBVar0Obj : LkHeapObj :=
  { hdr := { rc := lkRcStuckSt, csSz := 24#16, other := 1#8, tag := 0#8 }, cap := 32
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data) }

private def witLamObj (pSort1 pBVar0 : BitVec 64) : LkHeapObj :=
  { hdr := { rc := lkRcStuckSt, csSz := 48#16, other := 3#8, tag := 6#8 }, cap := 48
    pay := .ctor [1#64, pSort1, pBVar0]
      (scalarToBytes i64 (LkExpr.lam .anonymous (.sort (.succ .zero)) (.bvar 0) .default).data ++
        [0]) }

private def witAppObj (pLam pSort0 : BitVec 64) : LkHeapObj :=
  { hdr := { rc := lkRcStuckSt, csSz := 32#16, other := 2#8, tag := 5#8 }, cap := 32
    pay := .ctor [pLam, pSort0] (scalarToBytes i64 mvWitIdSort0Lk.data) }

private theorem wit_union_region_disj {m : Mem 64} {P : Mem 64 → Prop} {base : BitVec 64}
    {len : Nat} (hm : P m) (hdom : ∀ k, k ∈ m → k.toNat < base.toNat)
    (hfit : base.toNat + len < 2 ^ 64) :
    ∃ m', (region base len ⋆ P) m' ∧ ∀ k, k ∈ m' → k.toNat < base.toNat + len := by
  let mR : Mem 64 := (List.replicate len 0).At base
  have hdisj : mR.inter m = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    rw [inter_eq] at hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ base k).mp hki.1
    rw [List.length_replicate] at hi
    have hlt := hdom _ hki.2
    have hadd : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    omega
  refine ⟨mR.union m, sep_iff.mpr ⟨mR, m, rfl, hdisj,
    ⟨List.replicate len 0, List.length_replicate, rfl⟩, hm⟩, fun k hk => ?_⟩
  rw [union_eq] at hk
  rcases Std.ExtHashMap.mem_union_iff.mp hk with h1 | h2
  · obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ base k).mp h1
    rw [List.length_replicate] at hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  · have := hdom k h2; omega

private theorem sfuWitMemModeV_dom_lt (k : BitVec 64) (hk : k ∈ sfuWitMemModeV) :
    k.toNat < 0x10800 := by
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ sfuWitRt k).mp hk
  have hlen : (sfuWitRtBytes ++ sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++
      sfuWitHooksBytes).length = 2048 := by
    simp [sfuWitRtBytes, sfuWitStBytes, sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes,
      mheapMaxRegions, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  rw [hlen] at hi
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hr : sfuWitRt.toNat = 0x10000 := rfl
  rw [hr, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem sfuWitMemModeV_cell0 : ∃ R0, (cell64 sfuWitRt 0#64 ⋆ R0) sfuWitMemModeV := by
  let rest : List UInt8 :=
    (bytes64 [0#64] ++ bytes64 (List.replicate mheapMaxRegions 0#64) ++
     bytes64 (List.replicate mheapMaxRegions 0#64) ++
     bytes64 (List.replicate mheapMaxRegions 0#64) ++
     bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]) ++
    sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++ sfuWitHooksBytes
  have hMemEq : sfuWitMemModeV = (bytes64 [0#64] ++ rest).At sfuWitRt := by
    have hRt : sfuWitRtBytes = bytes64 [0#64] ++
        (bytes64 [0#64] ++ bytes64 (List.replicate mheapMaxRegions 0#64) ++
         bytes64 (List.replicate mheapMaxRegions 0#64) ++
         bytes64 (List.replicate mheapMaxRegions 0#64) ++
         bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]) := by
      unfold sfuWitRtBytes
      have h2 : bytes64 [0#64, 0#64] = bytes64 [0#64] ++ bytes64 [0#64] := by
        simp [bytes64]
      rw [h2]; simp only [List.append_assoc]
    unfold sfuWitMemModeV; rw [hRt]; simp only [rest, List.append_assoc]
  have hc0 : cell64 sfuWitRt 0#64 ((bytes64 [0#64]).At sfuWitRt) := by
    have h := array64_bytes sfuWitRt [0#64] (by simp)
    rw [array64_cons, array64_nil, sep_emp] at h; exact h
  have hlenR : rest.length = 2040 := by
    simp [rest, sfuWitStBytes, sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes, mheapMaxRegions,
      bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hSep := at_append_sep_w (n1 := 8) (n2 := 2040) (a1 := sfuWitRt) (a2 := sfuWitRt + 8#64)
    (P1 := cell64 sfuWitRt 0#64) (P2 := Eq (rest.At (sfuWitRt + 8#64)))
    (by simp [bytes64_length]) hlenR (by decide) rfl hc0 rfl
  rw [← hMemEq] at hSep
  exact ⟨_, hSep⟩

private theorem multiHeapInv_regs_nil_of_zero {rt : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hMH : (MultiHeapInv rt regs live ⋆ R1) m) (h0 : (cell64 rt 0#64 ⋆ R2) m) :
    regs = [] ∧ live = AllocMap.empty := by
  have hCellLen : ∃ Rc, (cell64 rt (BitVec.ofNat 64 regs.length) ⋆ Rc) m := by
    obtain ⟨mA, mB, rfl, hd, ⟨st, _, hstR, _, hmSt⟩, hR1⟩ := sep_iff.mp hMH
    subst hstR
    have hSep : (mheapMem rt st ⋆ R1) (mA.union mB) := sep_iff.mpr ⟨mA, mB, rfl, hd, hmSt, hR1⟩
    unfold mheapMem at hSep
    exact ⟨_, by fperm hSep⟩
  obtain ⟨Rc, hRc⟩ := hCellLen
  have hLen0 : BitVec.ofNat 64 regs.length = 0#64 :=
    Option.some.inj ((loadVal_cell64 hRc).symm.trans (loadVal_cell64 h0))
  obtain ⟨_, _, _, _, ⟨st, hwf, hstR, hml, _⟩, _⟩ := sep_iff.mp hMH
  have hlt : regs.length < 2 ^ 64 := by
    have := hwf.1; rw [hstR] at this; unfold mheapMaxRegions at this; omega
  have hZero : regs.length = 0 := by
    have h1 := congrArg BitVec.toNat hLen0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
    exact h1
  have hNil : regs = [] := List.eq_nil_of_length_eq_zero hZero
  subst hNil
  exact ⟨rfl, hml.symm⟩

private theorem wit_alloc_7_blocks {F : Mem 64 → Prop} {mE : Mem 64}
    (hmE : (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆ F) mE)
    (hdomE : ∀ k, k ∈ mE → k.toNat < 0x10800) :
    ∃ (pLvl1 pSort0 pSort1 pBVar0 pLam pApp raw : BitVec 64) (regs7 : List RegionEntry)
      (m7 : Mem 64),
      let live7 : AllocMap :=
        ((((((AllocMap.empty.insert pLvl1 32).insert pSort0 32).insert pSort1 32).insert
          pBVar0 32).insert pLam 48).insert pApp 32).insert raw 96
      (pLvl1 ≠ 0#64 ∧ pLvl1.toNat % 16 = 0 ∧ isTaggedScalar pLvl1 = false) ∧
      (pSort0 ≠ 0#64 ∧ pSort0.toNat % 16 = 0 ∧ isTaggedScalar pSort0 = false) ∧
      (pSort1 ≠ 0#64 ∧ pSort1.toNat % 16 = 0 ∧ isTaggedScalar pSort1 = false) ∧
      (pBVar0 ≠ 0#64 ∧ pBVar0.toNat % 16 = 0 ∧ isTaggedScalar pBVar0 = false) ∧
      (pLam ≠ 0#64 ∧ pLam.toNat % 16 = 0 ∧ isTaggedScalar pLam = false) ∧
      (pApp ≠ 0#64 ∧ pApp.toNat % 16 = 0 ∧ isTaggedScalar pApp = false) ∧
      (raw ≠ 0#64) ∧
      (pSort0 ≠ pLvl1 ∧ pSort1 ≠ pLvl1 ∧ pSort1 ≠ pSort0 ∧
       pBVar0 ≠ pLvl1 ∧ pBVar0 ≠ pSort0 ∧ pBVar0 ≠ pSort1 ∧
       pLam ≠ pLvl1 ∧ pLam ≠ pSort0 ∧ pLam ≠ pSort1 ∧ pLam ≠ pBVar0 ∧
       pApp ≠ pLvl1 ∧ pApp ≠ pSort0 ∧ pApp ≠ pSort1 ∧ pApp ≠ pBVar0 ∧ pApp ≠ pLam ∧
       raw ≠ pLvl1 ∧ raw ≠ pSort0 ∧ raw ≠ pSort1 ∧ raw ≠ pBVar0 ∧ raw ≠ pLam ∧ raw ≠ pApp) ∧
      (MultiHeapInv sfuWitRt regs7 live7 ⋆
       region pLvl1 32 ⋆ region pSort0 32 ⋆ region pSort1 32 ⋆
       region pBVar0 32 ⋆ region pLam 48 ⋆ region pApp 32 ⋆ region raw 96 ⋆ F) m7 := by
  have hb1 : (0x100000#64 : BitVec 64).toNat = 0x100000 := rfl
  have hb2 : (0x200000#64 : BitVec 64).toNat = 0x200000 := rfl
  have hb3 : (0x300000#64 : BitVec 64).toNat = 0x300000 := rfl
  have hb4 : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
  have hb5 : (0x500000#64 : BitVec 64).toNat = 0x500000 := rfl
  have hb6 : (0x600000#64 : BitVec 64).toNat = 0x600000 := rfl
  have hb7 : (0x700000#64 : BitVec 64).toNat = 0x700000 := rfl
  obtain ⟨mR1, hmR1, hdom1⟩ := wit_union_region_disj (base := 0x100000#64) (len := 33500) hmE
    (fun k hk => by have := hdomE k hk; rw [hb1]; omega) (by decide)
  obtain ⟨mR2, hmR2, hdom2⟩ := wit_union_region_disj (base := 0x200000#64) (len := 33500) hmR1
    (fun k hk => by have := hdom1 k hk; rw [hb1] at this; rw [hb2]; omega) (by decide)
  obtain ⟨mR3, hmR3, hdom3⟩ := wit_union_region_disj (base := 0x300000#64) (len := 33500) hmR2
    (fun k hk => by have := hdom2 k hk; rw [hb2] at this; rw [hb3]; omega) (by decide)
  obtain ⟨mR4, hmR4, hdom4⟩ := wit_union_region_disj (base := 0x400000#64) (len := 33500) hmR3
    (fun k hk => by have := hdom3 k hk; rw [hb3] at this; rw [hb4]; omega) (by decide)
  obtain ⟨mR5, hmR5, hdom5⟩ := wit_union_region_disj (base := 0x500000#64) (len := 33500) hmR4
    (fun k hk => by have := hdom4 k hk; rw [hb4] at this; rw [hb5]; omega) (by decide)
  obtain ⟨mR6, hmR6, hdom6⟩ := wit_union_region_disj (base := 0x600000#64) (len := 33500) hmR5
    (fun k hk => by have := hdom5 k hk; rw [hb5] at this; rw [hb6]; omega) (by decide)
  obtain ⟨mR7, hmR7, _⟩ := wit_union_region_disj (base := 0x700000#64) (len := 33500) hmR6
    (fun k hk => by have := hdom6 k hk; rw [hb6] at this; rw [hb7]; omega) (by decide)
  obtain ⟨pLvl1, regs1, m1, hL0, hLal, hLns, _, hU1, hL1, hm1⟩ := wit_add_and_alloc_ub
    (regs := []) (base := 0x100000#64) (sz := 24#64) (by decide) (by decide) (by decide)
    (fun _ h => nomatch h) (by decide) (by decide) (by fperm hmR7)
  obtain ⟨pSort0, regs2, m2a, h00, h0al, h0ns, h0N, hU2, hL2, hm2a⟩ := wit_add_and_alloc_ub
    (regs := regs1) (base := 0x200000#64) (sz := 24#64) (by rw [hL1]; decide) (by decide)
    (by decide) (fun r hr => by have := hU1 r hr; rw [hb1] at this; rw [hb2]; omega)
    (by decide) (by decide) (by fperm hm1)
  obtain ⟨pSort1, regs3, m3a, h10, h1al, h1ns, h1N, hU3, hL3, hm3a⟩ := wit_add_and_alloc_ub
    (regs := regs2) (base := 0x300000#64) (sz := 24#64) (by rw [hL2, hL1]; decide) (by decide)
    (by decide) (fun r hr => by have := hU2 r hr; rw [hb2] at this; rw [hb3]; omega)
    (by decide) (by decide) (by fperm hm2a)
  obtain ⟨pBVar0, regs4, m4a, hB0, hBal, hBns, hBN, hU4, hL4, hm4a⟩ := wit_add_and_alloc_ub
    (regs := regs3) (base := 0x400000#64) (sz := 24#64) (by rw [hL3, hL2, hL1]; decide)
    (by decide) (by decide) (fun r hr => by have := hU3 r hr; rw [hb3] at this; rw [hb4]; omega)
    (by decide) (by decide) (by fperm hm3a)
  obtain ⟨pLam, regs5, m5a, hLm0, hLmal, hLmns, hLmN, hU5, hL5, hm5a⟩ := wit_add_and_alloc_ub
    (regs := regs4) (base := 0x500000#64) (sz := 41#64) (by rw [hL4, hL3, hL2, hL1]; decide)
    (by decide) (by decide) (fun r hr => by have := hU4 r hr; rw [hb4] at this; rw [hb5]; omega)
    (by decide) (by decide) (by fperm hm4a)
  obtain ⟨pApp, regs6, m6a, hA0, hAal, hAns, hAN, hU6, hL6, hm6a⟩ := wit_add_and_alloc_ub
    (regs := regs5) (base := 0x600000#64) (sz := 32#64) (by rw [hL5, hL4, hL3, hL2, hL1]; decide)
    (by decide) (by decide) (fun r hr => by have := hU5 r hr; rw [hb5] at this; rw [hb6]; omega)
    (by decide) (by decide) (by fperm hm5a)
  obtain ⟨raw, regs7, m7a, hRaw0, _, _, hRawN, _, _, hm7a⟩ := wit_add_and_alloc_ub
    (regs := regs6) (base := 0x700000#64) (sz := 96#64)
    (by rw [hL6, hL5, hL4, hL3, hL2, hL1]; decide) (by decide) (by decide)
    (fun r hr => by have := hU6 r hr; rw [hb6] at this; rw [hb7]; omega)
    (by decide) (by decide) (by fperm hm6a)
  rw [show allocCap (24#64 : BitVec 64).toNat = 32 by decide,
    show allocCap (32#64 : BitVec 64).toNat = 32 by decide,
    show allocCap (41#64 : BitVec 64).toNat = 48 by decide,
    show allocCap (96#64 : BitVec 64).toNat = 96 by decide] at hm7a
  have ⟨n0L, _⟩ := allocMap_insert_none_w h0N; have ⟨n10, h1N1⟩ := allocMap_insert_none_w h1N
  have ⟨n1L, _⟩ := allocMap_insert_none_w h1N1; have ⟨nB1, hBN1⟩ := allocMap_insert_none_w hBN
  have ⟨nB0, hBN2⟩ := allocMap_insert_none_w hBN1; have ⟨nBL, _⟩ := allocMap_insert_none_w hBN2
  have ⟨nLmB, hLmN1⟩ := allocMap_insert_none_w hLmN
  have ⟨nLm1, hLmN2⟩ := allocMap_insert_none_w hLmN1
  have ⟨nLm0, hLmN3⟩ := allocMap_insert_none_w hLmN2
  have ⟨nLmL, _⟩ := allocMap_insert_none_w hLmN3; have ⟨nALm, hAN1⟩ := allocMap_insert_none_w hAN
  have ⟨nAB, hAN2⟩ := allocMap_insert_none_w hAN1; have ⟨nA1, hAN3⟩ := allocMap_insert_none_w hAN2
  have ⟨nA0, hAN4⟩ := allocMap_insert_none_w hAN3; have ⟨nAL, _⟩ := allocMap_insert_none_w hAN4
  have ⟨nRA, hRN1⟩ := allocMap_insert_none_w hRawN; have ⟨nRLm, hRN2⟩ := allocMap_insert_none_w hRN1
  have ⟨nRB, hRN3⟩ := allocMap_insert_none_w hRN2; have ⟨nR1, hRN4⟩ := allocMap_insert_none_w hRN3
  have ⟨nR0, hRN5⟩ := allocMap_insert_none_w hRN4; have ⟨nRL, _⟩ := allocMap_insert_none_w hRN5
  exact ⟨pLvl1, pSort0, pSort1, pBVar0, pLam, pApp, raw, regs7, m7a,
    ⟨hL0, hLal, hLns⟩, ⟨h00, h0al, h0ns⟩, ⟨h10, h1al, h1ns⟩, ⟨hB0, hBal, hBns⟩,
    ⟨hLm0, hLmal, hLmns⟩, ⟨hA0, hAal, hAns⟩, hRaw0,
    ⟨n0L, n1L, n10, nBL, nB0, nB1, nLmL, nLm0, nLm1, nLmB, nAL, nA0, nA1, nAB, nALm,
     nRL, nR0, nR1, nRB, nRLm, nRA⟩,
    by fperm hm7a⟩

private theorem not_liveExprIn_witLvl1_w {H : LkHeapMap} {p : BitVec 64}
    (hp : H p = some sfaWitLvl1Obj) (e : LkExpr) : ¬ LiveExprIn H p e := by
  intro he
  cases e with
  | fvar id =>
    rcases he with ⟨fidp, hc, hfid⟩
    rcases hc.2.2 with ⟨o', ho', _, _, hpay⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'
      simp only [sfaWitLvl1Obj, LkObjPayload.ctor.injEq, List.cons.injEq, and_true] at hpay
      rcases hpay with ⟨rfl, hscEq⟩
      have hidA : id = .anonymous := by
        cases id with
        | anonymous => rfl
        | str _ _ | num _ _ =>
          rcases hfid with ⟨_, _, hcN, _, _⟩; exact absurd hcN.2.1 (by decide)
      subst hidA; exact absurd hscEq (by decide)
    · simp [LkPersistMap.empty] at h
  | bvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩
    rcases hc.2.2 with ⟨o', ho', htag, _, _⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'; exact absurd htag (by decide)
    · simp [LkPersistMap.empty] at h
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    rcases hc.2.2 with ⟨o', ho', htag, _, _⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'; exact absurd htag (by decide)
    · simp [LkPersistMap.empty] at h
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    rcases hc.2.2 with ⟨o', ho', htag, _, _⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'; exact absurd htag (by decide)
    · simp [LkPersistMap.empty] at h
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    rcases hc.2.2 with ⟨o', ho', htag, _, _⟩ | ⟨_, h, _⟩
    · rw [hp] at ho'; cases ho'; exact absurd htag (by decide)
    · simp [LkPersistMap.empty] at h

private def wit6ObjHeap (pLvl1 pSort0 pSort1 pBVar0 pLam pApp : BitVec 64) : LkHeapMap :=
  (((((LkHeapMap.empty.insert pLvl1 sfaWitLvl1Obj).insert pSort0 sfaWitSort0Obj).insert
    pSort1 (sfaWitSort1Obj pLvl1)).insert pBVar0 witBVar0Obj).insert
    pLam (witLamObj pSort1 pBVar0)).insert pApp (witAppObj pLam pSort0)

private theorem wit_6obj_lookup {pLvl1 pSort0 pSort1 pBVar0 pLam pApp : BitVec 64}
    (hNe : pSort0 ≠ pLvl1 ∧ pSort1 ≠ pLvl1 ∧ pSort1 ≠ pSort0 ∧
      pBVar0 ≠ pLvl1 ∧ pBVar0 ≠ pSort0 ∧ pBVar0 ≠ pSort1 ∧
      pLam ≠ pLvl1 ∧ pLam ≠ pSort0 ∧ pLam ≠ pSort1 ∧ pLam ≠ pBVar0 ∧
      pApp ≠ pLvl1 ∧ pApp ≠ pSort0 ∧ pApp ≠ pSort1 ∧ pApp ≠ pBVar0 ∧ pApp ≠ pLam) :
    wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pLvl1 = some sfaWitLvl1Obj ∧
    wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pSort0 = some sfaWitSort0Obj ∧
    wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pSort1 = some (sfaWitSort1Obj pLvl1) ∧
    wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pBVar0 = some witBVar0Obj ∧
    wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pLam = some (witLamObj pSort1 pBVar0) ∧
    wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pApp = some (witAppObj pLam pSort0) ∧
    (∀ q o, wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp q = some o →
      (q = pApp ∧ o = witAppObj pLam pSort0) ∨ (q = pLam ∧ o = witLamObj pSort1 pBVar0) ∨
      (q = pBVar0 ∧ o = witBVar0Obj) ∨ (q = pSort1 ∧ o = sfaWitSort1Obj pLvl1) ∨
      (q = pSort0 ∧ o = sfaWitSort0Obj) ∨ (q = pLvl1 ∧ o = sfaWitLvl1Obj)) ∧
    ([pLvl1, pSort0, pSort1, pBVar0, pLam, pApp] : List (BitVec 64)).Nodup ∧
    (∀ q, (∃ o, wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp q = some o) ↔
      q ∈ ([pLvl1, pSort0, pSort1, pBVar0, pLam, pApp] : List (BitVec 64))) := by
  have hHL : wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pLvl1 = some sfaWitLvl1Obj := by
    simp [wit6ObjHeap, LkHeapMap.insert, Ne.symm hNe.1, Ne.symm hNe.2.1, Ne.symm hNe.2.2.2.1,
      Ne.symm hNe.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.1]
  have hH0 : wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pSort0 = some sfaWitSort0Obj := by
    simp [wit6ObjHeap, LkHeapMap.insert, Ne.symm hNe.2.2.1, Ne.symm hNe.2.2.2.2.1,
      Ne.symm hNe.2.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.1]
  have hH1 : wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pSort1 =
      some (sfaWitSort1Obj pLvl1) := by
    simp [wit6ObjHeap, LkHeapMap.insert, Ne.symm hNe.2.2.2.2.2.1,
      Ne.symm hNe.2.2.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hHB : wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pBVar0 = some witBVar0Obj := by
    simp [wit6ObjHeap, LkHeapMap.insert, Ne.symm hNe.2.2.2.2.2.2.2.2.2.1,
      Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hHLa : wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pLam =
      some (witLamObj pSort1 pBVar0) := by
    simp [wit6ObjHeap, LkHeapMap.insert, Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hHAp : wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp pApp =
      some (witAppObj pLam pSort0) := by simp [wit6ObjHeap, LkHeapMap.insert]
  have hHcases : ∀ q o, wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp q = some o →
      (q = pApp ∧ o = witAppObj pLam pSort0) ∨ (q = pLam ∧ o = witLamObj pSort1 pBVar0) ∨
      (q = pBVar0 ∧ o = witBVar0Obj) ∨ (q = pSort1 ∧ o = sfaWitSort1Obj pLvl1) ∨
      (q = pSort0 ∧ o = sfaWitSort0Obj) ∨ (q = pLvl1 ∧ o = sfaWitLvl1Obj) := by
    intro q o hq
    by_cases h1 : q = pApp
    · subst h1; rw [hHAp] at hq; injection hq with e; exact Or.inl ⟨rfl, e.symm⟩
    by_cases h2 : q = pLam
    · subst h2; rw [hHLa] at hq; injection hq with e; exact Or.inr (Or.inl ⟨rfl, e.symm⟩)
    by_cases h3 : q = pBVar0
    · subst h3; rw [hHB] at hq; injection hq with e; exact Or.inr (Or.inr (Or.inl ⟨rfl, e.symm⟩))
    by_cases h4 : q = pSort1
    · subst h4; rw [hH1] at hq; injection hq with e
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e.symm⟩)))
    by_cases h5 : q = pSort0
    · subst h5; rw [hH0] at hq; injection hq with e
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e.symm⟩))))
    by_cases h6 : q = pLvl1
    · subst h6; rw [hHL] at hq; injection hq with e
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, e.symm⟩))))
    simp [wit6ObjHeap, LkHeapMap.insert, LkHeapMap.empty, h1, h2, h3, h4, h5, h6] at hq
  refine ⟨hHL, hH0, hH1, hHB, hHLa, hHAp, hHcases, ?_, fun q => ?_⟩
  · simp [Ne.symm hNe.1, Ne.symm hNe.2.1, Ne.symm hNe.2.2.1, Ne.symm hNe.2.2.2.1,
      Ne.symm hNe.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.1,
      Ne.symm hNe.2.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.2.1,
      Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.1,
      Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  · refine ⟨fun ⟨o, ho⟩ => by
      rcases hHcases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp,
     fun hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, hHL⟩
      · exact ⟨_, hH0⟩
      · exact ⟨_, hH1⟩
      · exact ⟨_, hHB⟩
      · exact ⟨_, hHLa⟩
      · exact ⟨_, hHAp⟩⟩

private theorem wit_6obj_rcState
    {pLvl1 pSort0 pSort1 pBVar0 pLam pApp : BitVec 64} {R_base : BitVec 64 → Nat}
    (hL : pLvl1 ≠ 0#64 ∧ isTaggedScalar pLvl1 = false)
    (h0 : pSort0 ≠ 0#64 ∧ isTaggedScalar pSort0 = false)
    (h1 : pSort1 ≠ 0#64 ∧ isTaggedScalar pSort1 = false)
    (hB : pBVar0 ≠ 0#64 ∧ isTaggedScalar pBVar0 = false)
    (hLm : pLam ≠ 0#64 ∧ isTaggedScalar pLam = false)
    (hA : pApp ≠ 0#64 ∧ isTaggedScalar pApp = false)
    (hNe : pSort0 ≠ pLvl1 ∧ pSort1 ≠ pLvl1 ∧ pSort1 ≠ pSort0 ∧
      pBVar0 ≠ pLvl1 ∧ pBVar0 ≠ pSort0 ∧ pBVar0 ≠ pSort1 ∧
      pLam ≠ pLvl1 ∧ pLam ≠ pSort0 ∧ pLam ≠ pSort1 ∧ pLam ≠ pBVar0 ∧
      pApp ≠ pLvl1 ∧ pApp ≠ pSort0 ∧ pApp ≠ pSort1 ∧ pApp ≠ pBVar0 ∧ pApp ≠ pLam)
    (hRl0 : ∀ p, rcSupp R_base p → LkLiveObjAtH LkHeapMap.empty p) :
    LkAlgRcState 16 (wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp)
      (fun p => (R_base p + rcUnit 1#64 p) + rcFull (fun _ => 0) (rcUnit pApp) p) := by
  let H := wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp
  let addrs : List (BitVec 64) := [pLvl1, pSort0, pSort1, pBVar0, pLam, pApp]
  obtain ⟨hHL, hH0, hH1, hHB, hHLa, hHAp, hHcases, hndA, hdomA⟩ := wit_6obj_lookup hNe
  have hwfH : LkHeapWf H := fun q o hq => by
    rcases hHcases q o hq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hA
    · exact hLm
    · exact hB
    · exact h1
    · exact h0
    · exact hL
  have hndH : LkHeapNoDanglingH H := fun q o hq c hc => by
    rcases hHcases q o hq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [witAppObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hHLa⟩)
      · exact Or.inr (Or.inr ⟨_, hH0⟩)
    · simp only [witLamObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH1⟩)
      · exact Or.inr (Or.inr ⟨_, hHB⟩)
    · simp only [witBVar0Obj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [sfaWitSort1Obj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      subst hc; exact Or.inr (Or.inr ⟨_, hHL⟩)
    · simp only [sfaWitSort0Obj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [sfaWitLvl1Obj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
  have hLiveL1 : LiveLevelIn H pLvl1 (.succ .zero) :=
    ⟨1#64, ⟨hL.1, hL.2, Or.inl ⟨_, hHL, rfl, rfl, rfl⟩⟩, rfl⟩
  have hLiveS0 : LiveExprIn H pSort0 (.sort .zero) :=
    ⟨1#64, ⟨h0.1, h0.2, Or.inl ⟨_, hH0, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLiveS1 : LiveExprIn H pSort1 (.sort (.succ .zero)) :=
    ⟨pLvl1, ⟨h1.1, h1.2, Or.inl ⟨_, hH1, rfl, rfl, rfl⟩⟩, hLiveL1,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLiveBv : LiveExprIn H pBVar0 (.bvar 0) :=
    ⟨1#64, ⟨hB.1, hB.2, Or.inl ⟨_, hHB, rfl, rfl, rfl⟩⟩, Or.inl (Or.inl ⟨by decide, rfl⟩),
      by decide⟩
  have hLiveLam : LiveExprIn H pLam (.lam .anonymous (.sort (.succ .zero)) (.bvar 0) .default) :=
    ⟨1#64, pSort1, pBVar0, ⟨hLm.1, hLm.2, Or.inl ⟨_, hHLa, rfl, rfl, rfl⟩⟩, rfl, hLiveS1, hLiveBv⟩
  have hLiveApp : LiveExprIn H pApp mvWitIdSort0Lk :=
    ⟨pLam, pSort0, ⟨hA.1, hA.2, Or.inl ⟨_, hHAp, rfl, rfl, rfl⟩⟩, hLiveLam, hLiveS0⟩
  have htcH : LkHeapTcWf 16 H :=
    ⟨(fun q o _ _ _ _ _ hq hpy => by
       rcases hHcases q o hq with
         ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
     hndH,
     (fun p e he => by
       obtain ⟨o, ho⟩ := UnivTcWhnfDeepWpBase.liveExprIn_heap_some he
       rcases hHcases p o ho with
         ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
       · rw [liveExprIn_func hwfH he hLiveApp]
         exact ⟨by change 0 ≤ 16; omega, ⟨⟨trivial, trivial⟩, trivial⟩⟩
       · rw [liveExprIn_func hwfH he hLiveLam]
         exact ⟨by change 0 ≤ 16; omega, ⟨trivial, trivial⟩⟩
       · rw [liveExprIn_func hwfH he hLiveBv]; exact ⟨by change 0 ≤ 16; omega, trivial⟩
       · rw [liveExprIn_func hwfH he hLiveS1]; exact ⟨by change 0 ≤ 16; omega, trivial⟩
       · rw [liveExprIn_func hwfH he hLiveS0]; exact ⟨by change 0 ≤ 16; omega, trivial⟩
       · exact False.elim (not_liveExprIn_witLvl1_w hHL e he))⟩
  have hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o := fun q o hq objs sc hpy => by
    rcases hHcases q o hq with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    all_goals
      injection hpy with h1' h2'; subst h1'; subst h2'
      dsimp only [witAppObj, witLamObj, witBVar0Obj, sfaWitSort1Obj, sfaWitSort0Obj,
        sfaWitLvl1Obj, lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize,
        List.length_cons, List.length_nil]
      first
        | (rw [List.length_append, scalarToBytes_length]; exact ⟨by decide, by decide⟩)
        | (rw [scalarToBytes_length]; exact ⟨by decide, by decide⟩)
  refine ⟨hwfH, hndH, htcH,
    (fun q o _ _ _ _ _ hq hpy => by
      rcases hHcases q o hq with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
    (fun q o _ _ _ _ _ hq hpy => by
      rcases hHcases q o hq with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
    hcs0H,
    ⟨addrs, hndA, hdomA, fun q o hq => Or.inl (by
      rcases hHcases q o hq with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)⟩,
    ?_⟩
  intro p hp
  by_cases hpa : p = pApp
  · subst hpa; exact Or.inr (Or.inr ⟨_, hHAp⟩)
  · by_cases hp1 : p = 1#64
    · subst hp1; exact Or.inr (Or.inl (by decide))
    · have hsup0 : rcSupp R_base p := by
        unfold rcSupp at hp ⊢; unfold rcFull rcUnit at hp; dsimp only at hp
        rw [ite_eq_right hp1, ite_eq_right hpa] at hp; omega
      rcases hRl0 p hsup0 with hp0 | hsc | ⟨o, ho⟩
      · exact Or.inl hp0
      · exact Or.inr (Or.inl hsc)
      · simp [LkHeapMap.empty] at ho

private theorem wit_groundApp_coreInv_exists
    (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (hInv : SfUnifiedTcInvAt (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv SfFVarStore.empty
      LkHeapMap.empty (fun _ => 0, AllocMap.empty, emp) .empty [] 100 sfuWitMemModeV)
    (cb : BitVec 64) :
    ∃ (H : LkHeapMap) (raw pApp pSort0 : BitVec 64) (m2 : Mem 64)
      (eHdr aHdr : LeanObjHdr) (eData aData : BitVec 64) (cbCtx hits misses rej : BitVec 64),
      let cfg := sfuWitCfgModeV budC oc
      let R := rcUnit pApp
      denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H .empty
        pApp (.app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero)) ∧
      HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
        (.app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero))
        (((VExpr.sort (.succ .zero)).liftN 1 0).inst (.sort .zero) 0) ∧
      raw ≠ 0#64 ∧ pApp ≠ 0#64 ∧ isTaggedScalar pApp = false ∧
      eHdr.tag = 5#8 ∧ lkExprObjDataAt pApp eHdr eData m2 ∧ lkDataIsGround eData = true ∧
      (∃ Ra, (cell64 (pApp + 16#64) pSort0 ⋆ Ra) m2) ∧
      pSort0 ≠ 0#64 ∧ isTaggedScalar pSort0 = false ∧
      lkExprObjDataAt pSort0 aHdr aData m2 ∧ lkDataIsGround aData = true ∧
      SfStrictModeVCoreInv cfg SfFVarStore.empty H R AllocMap.empty none 1#64 0#64 .anonymous
        .empty [] 100 raw 96
        (lkAccelHooksMem cfg.base.hooks cb cbCtx 0#32 1#32 hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           100#64 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (96 - 96) ⋆ emp) m2 := by
  let cfg := sfuWitCfgModeV budC oc
  rcases hInv with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, hRl0, hcsWf, hfl, hcompat,
    hndV, hch, hlp, hrlp, hmem0⟩
  rw [sep_emp] at hmem0
  let Frest0 : Mem 64 → Prop :=
    LkTwoZoneExtInv sfuWitRt LkHeapMap.empty LkPersistMap.empty
      (allocMapUnion cs.bufLive AllocMap.empty) ⋆
    lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP dyn.recD
      dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
    cs.mem sfuWitSt ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty
  have hHooksM : ∃ cb0 cbCtx ih0 wm0 hi0 mi0 rj0,
      (Frest0 ⋆ lkAccelHooksMem sfuWitHooks cb0 cbCtx ih0 wm0 hi0 mi0 rj0) sfuWitMemModeV := by
    have hS : (SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ Frest0) sfuWitMemModeV := by
      dsimp only [cfg, sfuWitCfgModeV, Frest0] at hmem0 ⊢; fperm hmem0
    obtain ⟨mH, mR, hEq, hd, hHk, hRest⟩ := sep_iff.mp hS
    rcases hHk with ⟨h0, _⟩ | ⟨_, cb0, cbCtx, ih0, wm0, hi0, mi0, rj0, hlk, _⟩
    · exact absurd h0 (show sfuWitHooks ≠ 0#64 from by decide)
    · refine ⟨cb0, cbCtx, ih0, wm0, hi0, mi0, rj0, ?_⟩
      fperm (sep_iff.mpr ⟨mH, mR, hEq, hd, hlk, hRest⟩ :
        (lkAccelHooksMem sfuWitHooks cb0 cbCtx ih0 wm0 hi0 mi0 rj0 ⋆ Frest0) sfuWitMemModeV)
  obtain ⟨cb0, cbCtx, ih0, wm0, hi0, mi0, rj0, hM0⟩ := hHooksM
  dsimp only [Frest0] at hM0
  obtain ⟨mZ, mRest0, hZeq, hZd, ⟨_, hZone⟩, hRestM0⟩ := sep_iff.mp (by fperm hM0 :
    (LkTwoZoneExtInv sfuWitRt LkHeapMap.empty LkPersistMap.empty
      (allocMapUnion cs.bufLive AllocMap.empty) ⋆ _) sfuWitMemModeV)
  obtain ⟨mCore, mPer, hCeq, hCd,
    ⟨regs0, live0, rm0, addrs0, dsRest0, dsCap0, _, _, _, hdom0, _,
     hdelLen0, hdelLe0, _, _, hdc0, hdcPos0, hexLive0, _, _, hCoreM⟩, hPerM⟩ :=
    sep_iff.mp hZone
  have hFull0 : (MultiHeapInv sfuWitRt regs0 live0 ⋆ lkRtMetaMem sfuWitRt rm0 ⋆
      lkDelStackMem rm0 [] dsRest0 dsCap0 ⋆ lkHeapObjsMem LkHeapMap.empty addrs0 ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP dyn.recD
        dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
      cs.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks cb0 cbCtx ih0 wm0 hi0 mi0 rj0) sfuWitMemModeV := by
    have h1 : ((MultiHeapInv sfuWitRt regs0 live0 ⋆ lkRtMetaMem sfuWitRt rm0 ⋆
        lkDelStackMem rm0 [] dsRest0 dsCap0 ⋆ lkHeapObjsMem LkHeapMap.empty addrs0 ⋆
        lkHeapObjsMem LkHeapMap.empty []) ⋆ LkPersistMem LkPersistMap.empty) mZ :=
      sep_iff.mpr ⟨mCore, mPer, hCeq, hCd, hCoreM, hPerM⟩
    fperm (sep_iff.mpr ⟨mZ, mRest0, hZeq, hZd, h1, hRestM0⟩)
  obtain ⟨_, hCell0⟩ := sfuWitMemModeV_cell0
  obtain ⟨rfl, rfl⟩ := multiHeapInv_regs_nil_of_zero (by fperm hFull0) hCell0
  have hAddrsNil : addrs0 = [] := by
    cases addrs0 with
    | nil => rfl
    | cons a _ => have ⟨_, ho⟩ := (hdom0 a).mpr List.mem_cons_self; simp [LkHeapMap.empty] at ho
  subst hAddrsNil
  have hDelCap0 : rm0.delCap = 0 := by
    cases hdc : rm0.delCap with
    | zero => rfl
    | succ k => have hlv := (hdcPos0 (by omega)).2.1; simp [AllocMap.empty] at hlv
  have hCsBufEq : cs.bufLive = AllocMap.empty := funext fun p => by
    cases h : cs.bufLive p with
    | none => rfl
    | some c =>
      have h2 := hexLive0 p c (by unfold allocMapUnion; rw [h])
      simp [AllocMap.empty] at h2
  have hNgMem : lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64
      ((bytes64 [1#64, 0#64]).At (sfuWitSt + 24#64)) := by
    unfold lkNameGenMem; fperm (array64_2_cells_w (sfuWitSt + 24#64) 1#64 0#64)
  have hFull0' : (region (sfuWitSt + 24#64) 16 ⋆
      (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆ lkRtMetaMem sfuWitRt rm0 ⋆
       lkDelStackMem rm0 [] dsRest0 dsCap0 ⋆ LkPersistMem LkPersistMap.empty ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP dyn.recD
         dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cs.mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       lkAccelHooksMem sfuWitHooks cb0 cbCtx ih0 wm0 hi0 mi0 rj0)) sfuWitMemModeV := by
    simp only [lkHeapObjsMem, sep_emp] at hFull0; fperm hFull0
  obtain ⟨mA, hmA, hdomA⟩ := region_replace_dom_w hFull0' _ hNgMem
    ⟨bytes64 [1#64, 0#64], by simp [bytes64_length], rfl⟩
  let rm6 : LkRtMeta := { rm0 with liveObjs := 6 }
  obtain ⟨mE, hmE0, hdomE0⟩ := hooks_meta_swap_dom_w (cb := cb) (by fperm hmA :
    (lkAccelHooksMem sfuWitHooks cb0 cbCtx ih0 wm0 hi0 mi0 rj0 ⋆ lkRtMetaMem sfuWitRt rm0 ⋆
     (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆ lkDelStackMem rm0 [] dsRest0 dsCap0 ⋆
      LkPersistMem LkPersistMap.empty ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP dyn.recD
        dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty)) mA)
  have hmE : (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆
      (lkRtMetaMem sfuWitRt rm6 ⋆ lkDelStackMem rm6 [] dsRest0 dsCap0 ⋆
       LkPersistMem LkPersistMap.empty ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP dyn.recD
         dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
       cs.mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       lkAccelHooksMem sfuWitHooks cb cbCtx 0#32 1#32 hi0 mi0 rj0)) mE := by
    have hdelEq : lkDelStackMem rm6 [] dsRest0 dsCap0 = lkDelStackMem rm0 [] dsRest0 dsCap0 := by
      unfold lkDelStackMem; simp [rm6]
    rw [hdelEq]; dsimp only [rm6]; fperm hmE0
  have hdomE : ∀ k, k ∈ mE → k.toNat < 0x10800 := fun k hk =>
    sfuWitMemModeV_dom_lt k ((hdomA k).mp ((hdomE0 k).mp hk))
  obtain ⟨pLvl1, pSort0, pSort1, pBVar0, pLam, pApp, raw, regs7, m7a,
    ⟨hL0, hLal, hLns⟩, ⟨h00, h0al, h0ns⟩, ⟨h10, h1al, h1ns⟩, ⟨hB0, hBal, hBns⟩,
    ⟨hLm0, hLmal, hLmns⟩, ⟨hA0, hAal, hAns⟩, hRaw0, hNe, hm7a⟩ :=
    wit_alloc_7_blocks hmE hdomE
  obtain ⟨mL, hLm, hLr⟩ := witObj1_32_mem sfaWitLvl1Obj.hdr 1#64 (LkLevel.succ .zero).data pLvl1
  obtain ⟨mS0, hS0m, hS0r⟩ := witObj1_32_mem sfaWitSort0Obj.hdr 1#64 (LkExpr.sort .zero).data pSort0
  obtain ⟨mS1, hS1m, hS1r⟩ :=
    witObj1_32_mem (sfaWitSort1Obj pLvl1).hdr pLvl1 (LkExpr.sort (.succ .zero)).data pSort1
  obtain ⟨mBv, hBvm, hBvr⟩ := witObj1_32_mem witBVar0Obj.hdr 1#64 (LkExpr.bvar 0).data pBVar0
  obtain ⟨mLa, hLam, hLar⟩ := witObj3_48_mem (witLamObj pSort1 pBVar0).hdr 1#64 pSort1 pBVar0
    (LkExpr.lam .anonymous (.sort (.succ .zero)) (.bvar 0) .default).data 0 pLam
  obtain ⟨mAp, hApm, hApr⟩ :=
    witObj2_32_mem (witAppObj pLam pSort0).hdr pLam pSort0 mvWitIdSort0Lk.data pApp
  obtain ⟨mW, hWm, hWr⟩ := witWhnfCtx96_mem raw sfuWitEnvP 100#64 0#64
  obtain ⟨mb1, hmb1, _⟩ := region_replace_dom_w (by fperm hm7a) mL hLm hLr
  obtain ⟨mb2, hmb2, _⟩ := region_replace_dom_w (by fperm hmb1) mS0 hS0m hS0r
  obtain ⟨mb3, hmb3, _⟩ := region_replace_dom_w (by fperm hmb2) mS1 hS1m hS1r
  obtain ⟨mb4, hmb4, _⟩ := region_replace_dom_w (by fperm hmb3) mBv hBvm hBvr
  obtain ⟨mb5, hmb5, _⟩ := region_replace_dom_w (by fperm hmb4) mLa hLam hLar
  obtain ⟨mb6, hmb6, _⟩ := region_replace_dom_w (by fperm hmb5) mAp hApm hApr
  obtain ⟨m2, hm2, _⟩ := region_replace_dom_w (by fperm hmb6) mW hWm hWr
  let H := wit6ObjHeap pLvl1 pSort0 pSort1 pBVar0 pLam pApp
  let addrs : List (BitVec 64) := [pLvl1, pSort0, pSort1, pBVar0, pLam, pApp]
  have hNe15 : pSort0 ≠ pLvl1 ∧ pSort1 ≠ pLvl1 ∧ pSort1 ≠ pSort0 ∧
      pBVar0 ≠ pLvl1 ∧ pBVar0 ≠ pSort0 ∧ pBVar0 ≠ pSort1 ∧
      pLam ≠ pLvl1 ∧ pLam ≠ pSort0 ∧ pLam ≠ pSort1 ∧ pLam ≠ pBVar0 ∧
      pApp ≠ pLvl1 ∧ pApp ≠ pSort0 ∧ pApp ≠ pSort1 ∧ pApp ≠ pBVar0 ∧ pApp ≠ pLam :=
    ⟨hNe.1, hNe.2.1, hNe.2.2.1, hNe.2.2.2.1, hNe.2.2.2.2.1, hNe.2.2.2.2.2.1,
     hNe.2.2.2.2.2.2.1, hNe.2.2.2.2.2.2.2.1, hNe.2.2.2.2.2.2.2.2.1, hNe.2.2.2.2.2.2.2.2.2.1,
     hNe.2.2.2.2.2.2.2.2.2.2.1, hNe.2.2.2.2.2.2.2.2.2.2.2.1, hNe.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨hHL, hH0, hH1, hHB, hHLa, hHAp, hHcases, hndA, hdomA⟩ := wit_6obj_lookup hNe15
  let live7 : AllocMap :=
    ((((((AllocMap.empty.insert pLvl1 32).insert pSort0 32).insert pSort1 32).insert
      pBVar0 32).insert pLam 48).insert pApp 32).insert raw 96
  have hTwoZone : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
        ((allocMapUnion cs.bufLive AllocMap.empty).insert raw 96) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP dyn.recD
        dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      cs.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkEnvLiveMemVerCov H (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks cb cbCtx 0#32 1#32 hi0 mi0 rj0 ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw sfuWitEnvP 0#64 0#64 0#64 0#64 0#64 0#64
        100#64 0#32 0#32 1#32 1#32 sfuWitEnvP 0#64 ⋆
      region (raw + 96#64) (96 - 96) ⋆ emp) m2 := by
    have hExtEq : (allocMapUnion cs.bufLive AllocMap.empty).insert raw 96 =
        AllocMap.empty.insert raw 96 := by
      rw [hCsBufEq]; funext q; simp [allocMapUnion, AllocMap.empty, AllocMap.insert]
    rw [hExtEq]
    have hEnvLift : ∀ mE', lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64
        lkEnvEmpty mE' → lkEnvLiveMemVerCov H (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty mE' :=
      fun mE' h => lkEnvLiveMemVerCov_mono_on (fun _ _ ho => by simp [LkHeapMap.empty] at ho)
        (fun _ hp => by simp [rcSupp] at hp) (fun _ _ _ ho => by simp [LkHeapMap.empty] at ho) h
    have hObjs : lkHeapObjsMem H addrs =
        (sfaWitLvl1Obj.atPtr pLvl1 ⋆ sfaWitSort0Obj.atPtr pSort0 ⋆
         (sfaWitSort1Obj pLvl1).atPtr pSort1 ⋆ witBVar0Obj.atPtr pBVar0 ⋆
         (witLamObj pSort1 pBVar0).atPtr pLam ⋆ (witAppObj pLam pSort0).atPtr pApp) := by
      dsimp only [H, addrs, lkHeapObjsMem]
      rw [hHL, hH0, hH1, hHB, hHLa, hHAp]; simp only [sep_emp]
      funext mX; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    have hZonePack : ∀ mZ',
        (MultiHeapInv sfuWitRt regs7 live7 ⋆ lkRtMetaMem sfuWitRt rm6 ⋆
         lkDelStackMem rm6 [] dsRest0 dsCap0 ⋆ lkHeapObjsMem H addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty) mZ' →
        LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (AllocMap.empty.insert raw 96) mZ' := by
      intro mZ' hmZ'
      refine ⟨fun _ => Or.inr rfl, ?_⟩
      refine sep_mono (fun mC' hmC' => ?_) (by fperm hmZ' :
        ((MultiHeapInv sfuWitRt regs7 live7 ⋆ lkRtMetaMem sfuWitRt rm6 ⋆
          lkDelStackMem rm6 [] dsRest0 dsCap0 ⋆ lkHeapObjsMem H addrs ⋆
          lkHeapObjsMem LkHeapMap.empty []) ⋆ LkPersistMem LkPersistMap.empty) mZ')
      refine ⟨regs7, live7, rm6, addrs, dsRest0, dsCap0, hndA, List.nodup_nil,
        fun _ => Or.inr rfl, hdomA, fun _ => by simp [LkHeapMap.empty],
        hdelLen0, hdelLe0, Nat.zero_le _, rfl,
        fun _ => hdc0 hDelCap0, fun h => by rw [hDelCap0] at h; omega,
        fun p c hc => by
          by_cases hpr : p = raw
          · subst hpr; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hc
            subst hc; simp [live7]
          · simp [AllocMap.insert, AllocMap.empty, hpr] at hc,
        fun p o hp => by
          rcases hp with hp | hp
          · rcases hHcases p o hp with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨hA0, hAns, hAal, by dsimp only [witAppObj]; decide,
                by simp [live7, AllocMap.insert, witAppObj,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2],
                ⟨by dsimp only [witAppObj]; decide,
                 by dsimp only [witAppObj, List.length_cons, List.length_nil]; decide,
                 by dsimp only [List.length_cons, List.length_nil]; decide,
                 by simp [witAppObj, scalarToBytes_length, Ty.bytes, Ty.size],
                 by dsimp only [witAppObj]; decide⟩, fun _ _ h => by cases h⟩
            · refine ⟨hLm0, hLmns, hLmal, by dsimp only [witLamObj]; decide,
                by simp [live7, AllocMap.insert, witLamObj,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
                ⟨by dsimp only [witLamObj]; decide,
                 by dsimp only [witLamObj, List.length_cons, List.length_nil]; decide,
                 by dsimp only [List.length_cons, List.length_nil]; decide,
                 by simp [witLamObj, scalarToBytes_length, Ty.bytes, Ty.size],
                 by dsimp only [witLamObj]; decide⟩, fun _ _ h => by cases h⟩
            · refine ⟨hB0, hBns, hBal, by decide,
                by simp [live7, AllocMap.insert, witBVar0Obj,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
                ⟨by decide, by decide, by decide,
                 by simp [witBVar0Obj, scalarToBytes_length, Ty.bytes, Ty.size],
                 by decide⟩, fun _ _ h => by cases h⟩
            · refine ⟨h10, h1ns, h1al, by dsimp only [sfaWitSort1Obj]; decide,
                by simp [live7, AllocMap.insert, sfaWitSort1Obj,
                  Ne.symm hNe.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
                ⟨by dsimp only [sfaWitSort1Obj]; decide,
                 by dsimp only [sfaWitSort1Obj, List.length_cons, List.length_nil]; decide,
                 by dsimp only [List.length_cons, List.length_nil]; decide,
                 by simp [sfaWitSort1Obj, scalarToBytes_length, Ty.bytes, Ty.size],
                 by dsimp only [sfaWitSort1Obj]; decide⟩, fun _ _ h => by cases h⟩
            · refine ⟨h00, h0ns, h0al, by decide,
                by simp [live7, AllocMap.insert, sfaWitSort0Obj,
                  Ne.symm hNe.2.2.1, Ne.symm hNe.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
                ⟨by decide, by decide, by decide,
                 by simp [sfaWitSort0Obj, scalarToBytes_length, Ty.bytes, Ty.size],
                 by decide⟩, fun _ _ h => by cases h⟩
            · refine ⟨hL0, hLns, hLal, by decide,
                by simp [live7, AllocMap.insert, sfaWitLvl1Obj,
                  Ne.symm hNe.1, Ne.symm hNe.2.1, Ne.symm hNe.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
                ⟨by decide, by decide, by decide,
                 by simp [sfaWitLvl1Obj, scalarToBytes_length, Ty.bytes, Ty.size],
                 by decide⟩, fun _ _ h => by cases h⟩
          · simp [LkHeapMap.empty] at hp,
        fun p => by
          constructor
          · rintro ⟨c, hc⟩
            by_cases h1 : p = raw
            · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨96, by simp [AllocMap.insert]⟩)))
            by_cases h2 : p = pApp; · subst h2; exact Or.inl (by simp [addrs])
            by_cases h3 : p = pLam; · subst h3; exact Or.inl (by simp [addrs])
            by_cases h4 : p = pBVar0; · subst h4; exact Or.inl (by simp [addrs])
            by_cases h5 : p = pSort1; · subst h5; exact Or.inl (by simp [addrs])
            by_cases h6 : p = pSort0; · subst h6; exact Or.inl (by simp [addrs])
            by_cases h7 : p = pLvl1; · subst h7; exact Or.inl (by simp [addrs])
            simp [live7, AllocMap.insert, AllocMap.empty, h1, h2, h3, h4, h5, h6, h7] at hc
          · rintro (hp | hp | ⟨hpos, _⟩ | ⟨c, hc⟩ | ⟨q, o, lcap, hqo, hmp⟩)
            · simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨32, by simp [live7, AllocMap.insert, Ne.symm hNe.1, Ne.symm hNe.2.1,
                  Ne.symm hNe.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
              · exact ⟨32, by simp [live7, AllocMap.insert, Ne.symm hNe.2.2.1,
                  Ne.symm hNe.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
              · exact ⟨32, by simp [live7, AllocMap.insert, Ne.symm hNe.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.1, Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
              · exact ⟨32, by simp [live7, AllocMap.insert, Ne.symm hNe.2.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
              · exact ⟨48, by simp [live7, AllocMap.insert,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
              · exact ⟨32, by simp [live7, AllocMap.insert,
                  Ne.symm hNe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
            · cases hp
            · rw [hDelCap0] at hpos; omega
            · by_cases hpr : p = raw
              · subst hpr; exact ⟨96, by simp [live7]⟩
              · simp [AllocMap.insert, AllocMap.empty, hpr] at hc
            · rcases hqo with hq | hq
              · rcases hHcases q o hq with
                  ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hmp
              · simp [LkHeapMap.empty] at hq,
        hmC'⟩
    have hm2' := sep_mono hEnvLift (by fperm hm2 :
      (lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆ _) m2)
    have hm2'' := sep_mono hZonePack (by
      rw [hObjs]; simp only [lkHeapObjsMem, sep_emp]; fperm hm2' :
      ((MultiHeapInv sfuWitRt regs7 live7 ⋆ lkRtMetaMem sfuWitRt rm6 ⋆
        lkDelStackMem rm6 [] dsRest0 dsCap0 ⋆ lkHeapObjsMem H addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty) ⋆ _) m2)
    rw [sep_emp]; fperm hm2''
  have hLiveL1 : LiveLevelIn H pLvl1 (.succ .zero) :=
    ⟨1#64, ⟨hL0, hLns, Or.inl ⟨_, hHL, rfl, rfl, rfl⟩⟩, rfl⟩
  have hLiveS0 : LiveExprIn H pSort0 (.sort .zero) :=
    ⟨1#64, ⟨h00, h0ns, Or.inl ⟨_, hH0, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLiveS1 : LiveExprIn H pSort1 (.sort (.succ .zero)) :=
    ⟨pLvl1, ⟨h10, h1ns, Or.inl ⟨_, hH1, rfl, rfl, rfl⟩⟩, hLiveL1,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLiveBv : LiveExprIn H pBVar0 (.bvar 0) :=
    ⟨1#64, ⟨hB0, hBns, Or.inl ⟨_, hHB, rfl, rfl, rfl⟩⟩, Or.inl (Or.inl ⟨by decide, rfl⟩),
      by decide⟩
  have hLiveLam : LiveExprIn H pLam (.lam .anonymous (.sort (.succ .zero)) (.bvar 0) .default) :=
    ⟨1#64, pSort1, pBVar0, ⟨hLm0, hLmns, Or.inl ⟨_, hHLa, rfl, rfl, rfl⟩⟩, rfl, hLiveS1, hLiveBv⟩
  have hLiveApp : LiveExprIn H pApp mvWitIdSort0Lk :=
    ⟨pLam, pSort0, ⟨hA0, hAns, Or.inl ⟨_, hHAp, rfl, rfl, rfl⟩⟩, hLiveLam, hLiveS0⟩
  have hRcState := wit_6obj_rcState
    (R_base := fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p)
    ⟨hL0, hLns⟩ ⟨h00, h0ns⟩ ⟨h10, h1ns⟩ ⟨hB0, hBns⟩ ⟨hLm0, hLmns⟩ ⟨hA0, hAns⟩ hNe15
    (fun p hp => hRl0 p (by unfold rcSupp at hp ⊢; unfold rcFull; dsimp only at hp ⊢; omega))
  have hCore2 : SfStrictModeVCoreInv cfg SfFVarStore.empty H (rcUnit pApp) AllocMap.empty none
      1#64 0#64 .anonymous .empty [] 100 raw 96
      (lkAccelHooksMem cfg.base.hooks cb cbCtx 0#32 1#32 hi0 mi0 rj0 ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
         100#64 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
       region (raw + 96#64) (96 - 96) ⋆ emp) m2 := by
    have hCsLift := sfUnifiedCachesWf_mono_on (H := LkHeapMap.empty) (H' := H)
      (fun _ _ ho => by simp [LkHeapMap.empty] at ho)
      (fun p hp => hRl0 p (by unfold rcSupp at hp ⊢; unfold rcFull; dsimp only at hp ⊢; omega))
      (fun _ _ _ ho => by simp [LkHeapMap.empty] at ho) hcsWf
    have hRlpLift : dyn.lpP = 1#64 ∨
        HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
      hrlp.elim Or.inl fun h => Or.inr (by
        cases h with
        | root hr => exact TwoZoneReach.root hr
        | step _ hedge =>
          exfalso
          rcases hedge with ⟨_, _, _, ⟨_, _, ⟨_, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩ |
            ⟨_, ⟨_, _, ⟨_, _, ho, _⟩ | ⟨_, _, _, hp, _⟩⟩, _⟩
          · simp [LkHeapMap.empty] at ho
          · simp [LkPersistMap.empty] at hp
          · simp [LkHeapMap.empty] at ho
          · simp [LkPersistMap.empty] at hp)
    refine ⟨dyn, cs, R_pin, ?_, fun _ => Or.inr rfl, hRcState, hCsLift, hfl, hcompat, hndV,
      hch, hlp, hRlpLift, rfl, (fun _ h => by cases h), ?_⟩
    · simp [allocMapUnion, hCsBufEq, AllocMap.empty]
    · dsimp only [cfg, sfuWitCfgModeV]; fperm hTwoZone
  have hInvH : LkLiveHeapInv sfuWitRt H m2 := hCore2.to_liveHeapInv
  obtain ⟨eHdr, heData⟩ := lkExprObjDataAt_of_liveExpr hInvH hLiveApp
  obtain ⟨aHdr, haData⟩ := lkExprObjDataAt_of_liveExpr hInvH hLiveS0
  have hAppHdrTag : eHdr.tag = 5#8 := by
    obtain ⟨Fe, hFe⟩ := heData
    obtain ⟨Ro, hRo⟩ : ∃ Ro, ((witAppObj pLam pSort0).atPtr pApp ⋆ Ro) m2 := ⟨_, by fperm hm2⟩
    have hFe' : (cell64 pApp eHdr.toWord ⋆
        (cell64 (pApp + 8#64 + (eHdr.other.setWidth 64 <<< 3)) mvWitIdSort0Lk.data ⋆ Fe)) m2 := by
      change (cell64 pApp eHdr.toWord ⋆ _ ⋆ Fe) m2 at hFe; fperm hFe
    have hRo' : (cell64 pApp (witAppObj pLam pSort0).hdr.toWord ⋆
        ((witAppObj pLam pSort0).pay.atPtr pApp (witAppObj pLam pSort0).cap ⋆ Ro)) m2 := by
      unfold LkHeapObj.atPtr at hRo
      change ((cell64 pApp (witAppObj pLam pSort0).hdr.toWord ⋆ _) ⋆ Ro) m2 at hRo; fperm hRo
    have hw : eHdr.toWord = (witAppObj pLam pSort0).hdr.toWord :=
      Option.some.inj ((loadVal_cell64 hFe').symm.trans (loadVal_cell64 hRo'))
    rcases eHdr with ⟨r1, c1, o1', t1⟩
    dsimp only [witAppObj, LeanObjHdr.toWord] at hw ⊢
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h := congrArg (·.getLsbD (i + 56)) hw
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show i + 56 < 64 by omega, show ¬ (i + 56 < 32) by omega,
      show ¬ (i + 56 < 48) by omega, show ¬ (i + 56 < 56) by omega,
      show i + 56 - 32 < 64 by omega, show i + 56 - 48 < 64 by omega,
      show i + 56 - 56 = i by omega, show i < 64 by omega,
      BitVec.getLsbD_of_ge r1 (i + 56) (by omega),
      BitVec.getLsbD_of_ge lkRcStuckSt (i + 56) (by omega),
      BitVec.getLsbD_of_ge c1 (i + 56 - 32) (by omega),
      BitVec.getLsbD_of_ge (32#16 : BitVec 16) (i + 56 - 32) (by omega),
      BitVec.getLsbD_of_ge o1' (i + 56 - 48) (by omega),
      BitVec.getLsbD_of_ge (2#8 : BitVec 8) (i + 56 - 48) (by omega),
      decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.or_false,
      Bool.false_or] at h
    exact h
  have hArgCell : ∃ Ra, (cell64 (pApp + 16#64) pSort0 ⋆ Ra) m2 := by
    obtain ⟨Ro, hObjAt⟩ : ∃ Ro, ((witAppObj pLam pSort0).atPtr pApp ⋆ Ro) m2 := ⟨_, by fperm hm2⟩
    unfold witAppObj LkHeapObj.atPtr LkObjPayload.atPtr at hObjAt
    simp only [array64_cons, array64_nil, sep_emp] at hObjAt
    rw [show pApp + 8#64 + 8 = pApp + 16#64 by rw [BitVec.add_assoc]; rfl] at hObjAt
    exact ⟨_, by fperm hObjAt⟩
  have hDen : denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0) H .empty
      pApp (.app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero)) :=
    ⟨mvWitIdSort0Lk, hLiveApp, by simp [lkExprLC, mvWitIdSort0Lk, LkExpr.structLooseBVarRange],
      trExprCohSub_of_noProj ⟨⟨trivial, trivial⟩, trivial⟩,
      TrExprS.app (TrExprS.lam (TrExprS.sort rfl) (TrExprS.bvar rfl)) (TrExprS.sort rfl)⟩
  have hTy : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero))
      (((VExpr.sort (.succ .zero)).liftN 1 0).inst (.sort .zero) 0) :=
    IsDefEqCastB.appDF
      (IsDefEqCastB.lamDF (by decide)
        (IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide))
        (IsDefEqCastB.bvar .zero))
      (IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide))
  exact ⟨H, raw, pApp, pSort0, m2, eHdr, aHdr, mvWitIdSort0Lk.data, (LkExpr.sort .zero).data,
    cbCtx, hi0, mi0, rj0, hDen, hTy, hRaw0, hA0, hAns, hAppHdrTag, heData, by decide, hArgCell,
    h00, h0ns, haData, by decide, hCore2⟩

public section

/-! ## 2. Concrete `0`-Hypothesis Live Mode-V Unpinned-`cb` Obstruction (`sfuWitCfgModeV`) -/

/-- **Concrete `0`-Hypothesis Obstruction 2 (`obstruct_modeVAccel_unpinnedCb_sfuWitCfgModeV`):**
for **EVERY** `(L1Mod, L2PlainMod, L2Mod, semL2Plain, semL2, ro)`, exhibits `(budC, oc)` on
`VEnv.empty` (`lkEnvEmpty`) where `SfUnifiedCicMeta InBound8` IS non-vacuously inhabited and
`(sfuWitCfgModeV budC oc).base.hooks ≠ 0#64`, yet **NO `Ψmv` WITH `CodeSpecLe Ψmv
(sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro)` CAN SATISFY
`SfStrictModeVAccelSound (sfuWitCfgModeV budC oc) Ψmv`**! -/
theorem obstruct_modeVAccel_unpinnedCb_sfuWitCfgModeV
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env) (ro : RoState) :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      SfUnifiedCicMeta (fun k => k ≤ 8) budC Spec.VEnv.empty oc lkEnvEmpty ∧
      (sfuWitCfgModeV budC oc).base.hooks ≠ 0#64 ∧
      ¬ ∃ Ψmv,
        CodeSpecLe Ψmv (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) ∧
        SfStrictModeVAccelSound (sfuWitCfgModeV budC oc) Ψmv := by
  obtain ⟨budC, oc, hMeta, hInv⟩ := sfuWit_modeV_inv
  have hHooksNe : (sfuWitCfgModeV budC oc).base.hooks ≠ 0#64 :=
    show sfuWitHooks ≠ 0#64 from by decide
  refine ⟨budC, oc, hMeta, hHooksNe, ?_⟩
  refine obstruct_modeVAccel_unpinnedCb_general (sfuWitCfgModeV budC oc) hHooksNe fun cb _ => ?_
  obtain ⟨H, raw, pApp, pSort0, m2, eHdr, aHdr, eData, aData, cbCtx, hi0, mi0, rj0,
    hDen, hTy, hRaw0, hA0, hAns, hTag5, heData, heGnd, hArgCell, h00, h0ns, haData, haGnd, hCore⟩ :=
    wit_groundApp_coreInv_exists budC oc hInv cb
  exact ⟨SfFVarStore.empty, H, rcUnit pApp, AllocMap.empty, none, 1#64, 0#64, .anonymous,
    .empty, [], 100, raw, pApp, pSort0,
    .app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero),
    ((VExpr.sort (.succ .zero)).liftN 1 0).inst (.sort .zero) 0,
    cbCtx, hi0, mi0, rj0, 100#64, 96, emp, m2, eHdr, aHdr, eData, aData,
    trivial, lkExtFramed_empty emp, hDen, hTy, hRaw0, Nat.le_refl 96, by decide,
    hA0, hAns, hTag5, heData, heGnd, hArgCell, h00, h0ns, haData, haGnd, hCore⟩

/-! ## 3. Master `0`-Hypothesis (`isForall = false`) Witness -/

/-- **Master `0`-Hypothesis (`isForall = false`) Witness (`nv_kissat_nonInd_cb_close_zero_hyp`):**
certifies simultaneously with **ZERO** hypotheses, **ZERO** new open structures, **ZERO** ISA
imports, and `<= std3`:
1. Complete constructive closure across all 4 non-inductive declarations `idx ∈ {3, 7, 8, 9}` of
   `kissat10MkDecls 20 20` (`lkDeclLevelParams = []`, `lkDeclPinOn = false`, `Std3DeclPolicy`,
   `LkDeclLevelsBound InBound8`, `TcCastMeta InBound8` with LIVE `kissatPrefixOc idx ≠ False`
   bypassing `SfMetaIndState7`, `TrEnvCastB7`, `EnvFreshAligned`, `CrMetaBaseWfB`, `GEnvModel`,
   `DEnvModel` + `DOneCtorProjSem`, `bvSolve_kissatUnsat_evalNativeBinRc_20 = 20`,
   `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore`, and `hooks = 0#64`
   `SfStrictModeVAccelSound` into `sfModeVNonIndPsi`).
2. Concrete positive `SfCtxWfCbBridgeH` + `TcSoundOpsBCast` on `VEnv.empty` (`MR 82`).
3. Formal obstruction suite on `MR 114`'s `SfModeVNonIndWiringClean`:
   - `obstruct_sfUnifiedCicMeta_kissatPrefix_ge3` at all 4 non-inductive indices `3, 7, 8, 9`
     plus the explicit vacuous literal `modeVAccel_at` discharge,
   - `0`-hyp `obstruct_modeVAccel_unpinnedCb_sfuWitCfgModeV` across ALL `(L1..L2, ro)`,
   - `0`-hyp `obstruct_sfUnionCodeSpec_codeSpecAll_concrete` (Obstruction 3). -/
theorem nv_kissat_nonInd_cb_close_zero_hyp :
    -- (1) Constructive closure across all 4 non-inductive Kissat10 decls (`idx ∈ {3, 7, 8, 9}`):
    ((∀ (idx : Nat) (decl : LkDecl),
        (kissat10MkDecls 20 20)[idx]? = some decl →
        (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
        lkDeclLevelParams decl = [] ∧
        lkDeclPinOn decl = false ∧
        Std3DeclPolicy (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) decl ∧
        (∀ okVal : List Nat → Prop,
          LkDeclLevelsBound InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) okVal decl) ∧
        TcCastMeta InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
          (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) ∧
        TrEnvCastB7 (kissatPrefixBud 20 idx) (kissatPrefixBud 20 idx)
          (kissatPrefixEnv 20 idx) (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) ∧
        EnvFreshAligned (kissatPrefixLkEnv 20 idx) (kissatPrefixEnv 20 idx) ∧
        (∀ v0, (∀ i, 1 ≤ v0 i) →
          CrMetaBaseWfB InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) v0) ∧
        (∀ U v0, (∀ i, 1 ≤ v0 i) →
          ∃ M, GEnvModel boundedHierarchy8 (kissatPrefixBud 20 idx)
            (kissatPrefixEnv 20 idx) U v0 M) ∧
        (∃ M, DEnvModel boundedHierarchy8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) M ∧
          DOneCtorProjSem boundedHierarchy8 M (kissatPrefixOc idx))) ∧
      (∃ hwp : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          kissatUnsatBA kissatFuelBA (zeroByteArray 8192),
        evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          kissatUnsatBA kissatFuelBA 8192 hwp = 20) ∧
      (∀ (body : Func qbe3Sig [i64]),
        (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
        ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
          ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
            Func.wp Γ body xs m Q X) ∧
      (∀ L1Mod L2PlainMod L2Mod semL2Plain semL2 ro budC oc,
        CodeSpecLe sfBotCodeSpec (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) ∧
        SfStrictModeVAccelSound (sfuWitCfgPlain budC oc) sfBotCodeSpec)) ∧
    -- (2) Concrete positive `SfCtxWfCbBridgeH` + `TcSoundOpsBCast` on `VEnv.empty` (`MR 82`):
    (∃ (budCB : VBudget) (ΨB : CodeSpecEnv) (ΓcbB : Env) (H : LkHeapMap)
        (ExtF KeepMeta : Mem 64 → Prop) (addrs : LkTcCallbackAddrs) (ro : RoState)
        (rt st envP opsP : BitVec 64),
      SfCtxWfCbBridgeH InBound8 budCB Spec.VEnv.empty (fun _ _ _ _ _ _ => False) (fun _ => True)
        ro ΨB ΓcbB rt 0#64 st envP opsP addrs H (fun _ => True) ExtF KeepMeta
        lkEnvEmpty [] false ∧
      TcSoundOpsBCast InBound8 budCB Spec.VEnv.empty (fun _ _ _ _ _ _ => False) (fun _ => True)
        (sfOpsLkHeapDenFramedWf rt addrs opsP H (fun _ => True) ExtF KeepMeta
          Spec.VEnv.empty lkEnvEmpty [] false)
        addrs ΨB lkEnvEmpty envP) ∧
    -- (3) Formal Obstruction Suite on `MR 114` `SfModeVNonIndWiringClean`:
    ((¬ SfUnifiedCicMeta InBound8 (kissatPrefixBud 20 3) (kissatPrefixEnv 20 3)
          (kissatPrefixOc 3) (kissatPrefixLkEnv 20 3)) ∧
      (¬ SfUnifiedCicMeta InBound8 (kissatPrefixBud 20 7) (kissatPrefixEnv 20 7)
          (kissatPrefixOc 7) (kissatPrefixLkEnv 20 7)) ∧
      (¬ SfUnifiedCicMeta InBound8 (kissatPrefixBud 20 8) (kissatPrefixEnv 20 8)
          (kissatPrefixOc 8) (kissatPrefixLkEnv 20 8)) ∧
      (¬ SfUnifiedCicMeta InBound8 (kissatPrefixBud 20 9) (kissatPrefixEnv 20 9)
          (kissatPrefixOc 9) (kissatPrefixLkEnv 20 9)) ∧
      (∀ L1Mod L2PlainMod L2Mod semL2Plain semL2 ro (idx : Nat) (decl : LkDecl)
          {v : Nat → Nat} {okV : List LkName → Prop}
          (cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
            (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV),
        idx < (kissat10MkDecls 20 20).length → (kissat10MkDecls 20 20)[idx]? = some decl →
        (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
        SfUnifiedCicMeta InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
          (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) →
        ∃ Ψmv, CodeSpecLe Ψmv
            (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) ∧
          SfStrictModeVAccelSound cfg Ψmv) ∧
      (∀ L1Mod L2PlainMod L2Mod semL2Plain semL2 ro,
        ∃ budC oc,
          SfUnifiedCicMeta (fun k => k ≤ 8) budC Spec.VEnv.empty oc lkEnvEmpty ∧
          (sfuWitCfgModeV budC oc).base.hooks ≠ 0#64 ∧
          ¬ ∃ Ψmv,
            CodeSpecLe Ψmv (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) ∧
            SfStrictModeVAccelSound (sfuWitCfgModeV budC oc) Ψmv) ∧
      (let Ψ₁ : CodeSpecEnv := fun _ _ bs =>
          if h : bs = [i64] then h ▸ fun _ m Q _ => Q (1#64, ()) m else fun _ _ _ _ => False
        let Ψ₂ : CodeSpecEnv := fun _ _ bs =>
          if h : bs = [i64] then h ▸ fun _ m Q _ => Q (2#64, ()) m else fun _ _ _ _ => False
        CodeSpecMono (sfUnionCodeSpec Ψ₁ Ψ₂) ∧ ¬ CodeSpecAll (sfUnionCodeSpec Ψ₁ Ψ₂))) := by
  obtain ⟨hAll4, hBv20, hBvMod⟩ := sfKissatNonInd_cb_modeV_constructive_bundle
  obtain ⟨_, _, _, _, ⟨_, _, _, HB, _, budCB, ΨB, ΓcbB, _, _, _, _, _, _, hCbBridge, hTcOps,
    _, _, _, _⟩, _, _, _⟩ := sfCtxWfMetaB_master_zero_hyp_witness
  refine ⟨⟨fun idx decl hAt hNotInd =>
      let ⟨_, hLps, hPin, hPol, hLvl, hCast, hTr, hAl, hCr, hGE, hDE⟩ := hAll4 idx decl hAt hNotInd
      ⟨hLps, hPin, hPol, hLvl, hCast, hTr, hAl, hCr, hGE, hDE⟩,
    hBv20, hBvMod,
    fun _ _ _ _ _ _ budC oc => sfStrictModeVAccelSound_hooksZero_bot (sfuWitCfgPlain budC oc) rfl⟩,
    ⟨budCB, ΨB, ΓcbB, HB, _, _, _, _, _, _, _, _, hCbBridge, hTcOps⟩,
    ⟨obstruct_sfUnifiedCicMeta_kissatPrefix_ge3 20 3 (by decide) (by decide),
     obstruct_sfUnifiedCicMeta_kissatPrefix_ge3 20 7 (by decide) (by decide),
     obstruct_sfUnifiedCicMeta_kissatPrefix_ge3 20 8 (by decide) (by decide),
     obstruct_sfUnifiedCicMeta_kissatPrefix_ge3 20 9 (by decide) (by decide),
     fun L1 L2P L2 s2P s2 ro =>
       sfModeVNonIndWiringClean_modeVAccel_at_vacuous_discharge L1 L2P L2 s2P s2 ro,
     fun L1 L2P L2 s2P s2 ro => obstruct_modeVAccel_unpinnedCb_sfuWitCfgModeV L1 L2P L2 s2P s2 ro,
     obstruct_sfUnionCodeSpec_codeSpecAll_concrete⟩⟩

end

-- Compile-time `isForall = false` (`0`-hypothesis!) guard on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``nv_kissat_nonInd_cb_close_zero_hyp
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 obstruct_modeVAccel_unpinnedCb_sfuWitCfgModeV
#assert_std3 nv_kissat_nonInd_cb_close_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseWitness
