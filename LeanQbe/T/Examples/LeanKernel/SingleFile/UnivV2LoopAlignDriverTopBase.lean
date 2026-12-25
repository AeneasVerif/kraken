/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpFile
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignDecode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseChain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeState
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Top-Level Teardown Helpers & Acyclic Wrapper Chain
(`SingleFile/UnivV2LoopAlignDriverTopBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. Fixed-domain helpers (`dt_fixedDom_*`), `LkTwoZoneExtInv` teardown (`dt_arenaBuf_to_region88`,
   `dt_free_ab_rt_destroy_v2`), and `dt_v2NoMdGeomInv_to_twoZoneExt_v2HeapInv`.
2. `v2AlignAdPost_has_single_file_std3`: lifts ALL `7` acyclic V2 driver wrappers
   (`lk_sf_v2_check_decl_hooks` → `decls_hooks` → `file_from_empty` → `file_mode_v_with_jit` →
   `run_arena_decoded` → `check_arena_native` → `check_single_file_std3`) directly into
   `foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns` over `lkDecodeModelV2NoMdGeom G`, `dtDomPresSpec S_dom`,
   `v2FreeModeVSpecSpec`, and `v2FreeObjArraySpec` (`0` `hWrap`, `0` global `mpAlloc < 2^31`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTopBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinMulti NativeBinWpCore
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp2
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_dec)
open UnivV2Std3GateWpTop (lkV2IndMkShortNameEqSpec sfV2Std3GateEnv sfV2Std3GateFns)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase UnivV2DriverWpTop
open UnivV2DriverBodyCloseChain
open UnivV2LoopInvAlignState UnivV2LoopInvAlignDecode UnivV2LoopAlignDecodeWpOps
open UnivV2LoopAlignDecodeWpFile UnivV2LoopAlignDecodeWp
open UnivV2LoopAlignPostLeavesBase
open UnivV2LoopAlignPostLeavesGuard UnivV2LoopAlignPostLeavesStd3 UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverBase UnivV2LoopAlignDriverLoopStepBase UnivV2LoopAlignDriverLoopStep
open UnivV2LoopAlignDriverLoop UnivV2LoopAlignDriverDom
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverTopBase leaked arch imports: {arch.toList}"

/-! ## 0. Fixed-Domain & `LkTwoZoneExtInv` Teardown Helpers -/

public theorem dt_v2NoMdGeomInv_to_twoZoneExt_v2HeapInv {G : List RegionEntry → Prop}
    {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkV2NoMdGeomInv G rt st roots ⋆ F) m) :
    (LkTwoZoneExtInv rt st.1 LkPersistMap.empty st.2 ⋆ F) m ∧
    v2HeapInv st.1 roots ∧ LkMpzAllocClosedOn st.1 (rcSupp roots) := by
  have hm' : (lkV2NoMdInv rt st roots ⋆ F) m :=
    sep_mono (fun _ h => ⟨⟨h.1.choose, h.1.choose_spec.2⟩, h.2⟩) hm
  exact lkV2NoMdInv_to_twoZoneExt_v2HeapInv hm'

public theorem dt_fixedDom_sep {P Q : Mem 64 → Prop}
    (hP : ∀ m1 m2, P m1 → P m2 → ∀ k, k ∈ m1 ↔ k ∈ m2)
    (hQ : ∀ m1 m2, Q m1 → Q m2 → ∀ k, k ∈ m1 ↔ k ∈ m2) :
    ∀ m1 m2, (P ⋆ Q) m1 → (P ⋆ Q) m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  intro m1 m2 h1 h2 k
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, hP a1 a2 ha1 ha2 k, hQ b1 b2 hb1 hb2 k]

public theorem dt_fixedDom_region (a : BitVec 64) (n : Nat) :
    ∀ m1 m2, region a n m1 → region a n m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := fun m1 m2 h1 h2 k => by
  rw [UnivAddDeclIndWpBase.region_mem_iff h1 k, UnivAddDeclIndWpBase.region_mem_iff h2 k]

public theorem dt_fixedDom_bytes (a : BitVec 64) (bs : List UInt8) :
    ∀ m1 m2, bytes a bs m1 → bytes a bs m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := fun m1 m2 h1 h2 _ => by
  unfold bytes at h1 h2; subst h1; subst h2; rfl

public theorem dt_fixedDom_cell64 (a v : BitVec 64) :
    ∀ m1 m2, cell64 a v m1 → cell64 a v m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := fun m1 m2 h1 h2 k =>
  dt_fixedDom_region a 8 m1 m2 (cell_to_region (b := 8) h1) (cell_to_region (b := 8) h2) k

public theorem dt_fixedDom_emp :
    ∀ (m1 m2 : Mem 64), emp m1 → emp m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := fun _ _ h1 h2 _ => by
  have e1 : _ = (∅ : Mem 64) := emp_iff.mp h1
  have e2 : _ = (∅ : Mem 64) := emp_iff.mp h2
  rw [e1, e2]

public theorem dt_fixedDom_eq (m0 : Mem 64) :
    ∀ m1 m2, Eq m0 m1 → Eq m0 m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := fun _ _ h1 h2 _ => by
  subst h1; subst h2; rfl

public theorem dt_fixedDom_ifCell64 (p v : BitVec 64) :
    ∀ m1 m2, (if p = 0#64 then emp else cell64 p v) m1 →
      (if p = 0#64 then emp else cell64 p v) m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp]; exact dt_fixedDom_emp
  · rw [ite_eq_right hp]; exact dt_fixedDom_cell64 p v

public theorem dt_mvSpec_to_region72 {mv r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64}
    {e0 e1 : BitVec 32} {m : Mem 64}
    (h : lkSfModeVSpecMem mv r0 r1 r2 r3 r4 r5 r6 r7 e0 e1 m) : region mv 72 m := by
  have ha : (array64 mv [r0, r1, r2, r3, r4, r5, r6, r7] ⋆
      (cell (t := i32) (mv + 64#64) e0 ⋆ cell (t := i32) (mv + 68#64) e1)) m := by
    unfold lkSfModeVSpecMem at h
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
    fperm h
  have h64 := sf_array64_to_region (base := mv) (vs := [r0, r1, r2, r3, r4, r5, r6, r7])
    (by simp only [List.length_cons, List.length_nil]; decide) ha
  have h4a := sep_mono (P := cell (t := i32) (mv + 64#64) e0)
    (fun _ hc => cell_to_region (b := 4) hc) (by fperm h64)
  have h4b := sep_mono (P := cell (t := i32) (mv + 68#64) e1)
    (fun _ hc => cell_to_region (b := 4) hc) (by fperm h4a)
  have h68 : (region mv 68 ⋆ region (mv + 68#64) 4) m := by
    have t : ((region mv 64 ⋆ region (mv + 64#64) 4) ⋆ region (mv + 68#64) 4) m := by fperm h4b
    rwa [region_merge_eq (by decide : 64 + 4 = 68) (by decide : 68 ≤ 2 ^ 64)] at t
  rwa [region_merge_eq (by decide : 68 + 4 = 72) (by decide : 72 ≤ 2 ^ 64)] at h68

public theorem dt_fixedDom_mvSpec (mv rsl ev roH pm cw cs pins np : BitVec 64)
    (en pad : BitVec 32) :
    ∀ m1 m2, lkSfModeVSpecMem mv rsl ev roH pm cw cs pins np en pad m1 →
      lkSfModeVSpecMem mv rsl ev roH pm cw cs pins np en pad m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  intro m1 m2 h1 h2 k
  exact dt_fixedDom_region mv 72 m1 m2 (dt_mvSpec_to_region72 h1) (dt_mvSpec_to_region72 h2) k

private theorem dt_specMono_xFree {as bs : List Ty} {S : Spec as bs} (hM : SpecMono S) :
    S.XFree := fun xs m Q X1 X2 hs => hM xs m Q Q X1 X2 hs (fun _ _ h => h)

private theorem dt_twoZoneExt_rt_destroy {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {mR : Mem 64}
    (hmR : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) mR) :
    ∃ leaked Rl, (cell64 (rt + 1576#64) leaked ⋆ Rl) mR ∧
      lkRtDestroySpec (rt, ()) mR (fun () m5 => ∃ R5, (F ⋆ R5) m5) (fun _ _ _ _ => False) := by
  rcases sep_pure_l.mp hmR with ⟨_, hm1⟩
  obtain ⟨w, hwmem⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) mR)
  obtain ⟨Rl, hmL⟩ : ∃ Rl, (cell64 (rt + 1576#64) (BitVec.ofNat 64 w.rm.liveObjs) ⋆ Rl) mR := by
    unfold LkZoneCoreData.mem lkRtMetaMem at hwmem; exact ⟨_, by fperm hwmem⟩
  refine ⟨BitVec.ofNat 64 w.rm.liveObjs, Rl, hmL, ?_⟩
  have hmAll : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      (lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ F)) mR := by
    unfold LkZoneCoreData.mem at hwmem; fperm hwmem
  by_cases hds0 : w.rm.delStack = 0#64
  · refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F, ?_⟩
    rw [ite_eq_left hds0]
    exact ⟨by fperm hmAll, fun m5 hm5 => ⟨_, (by fperm hm5 : (F ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty)) m5)⟩⟩
  · have hcapPos : 0 < w.rm.delCap := by
      cases hc : w.rm.delCap with | zero => exact absurd (w.cap0 hc).1 hds0 | succ _ => omega
    obtain ⟨_, hlvDs, hleDs, hfitDs, hlenDs⟩ := w.capPos hcapPos
    unfold lkDelStackMem at hmAll; rw [ite_eq_right (by omega : w.rm.delCap ≠ 0)] at hmAll
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at hmAll hlenDs
    have ha := sep_mono (P := array64 w.rm.delStack w.dsRest) (fun _ ha => by
        have h := sf_array64_to_region (vs := w.dsRest) (m := _) (R := emp)
          (by rw [hlenDs]; omega) (by rw [sep_emp]; exact ha)
        rw [hlenDs, sep_emp] at h; exact h)
      (by fperm hmAll : (array64 w.rm.delStack w.dsRest ⋆
        (region (w.rm.delStack + BitVec.ofNat 64 (w.rm.delCap * 8)) (w.dsCapBytes - w.rm.delCap * 8)
         ⋆ MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         LkPersistMem LkPersistMap.empty ⋆ F)) mR)
    have hmg := sf_region_merge (a := w.rm.delStack) (n₁ := w.rm.delCap * 8)
      (n₂ := w.dsCapBytes - w.rm.delCap * 8) (by omega) (m := mR) (by framecalc using ha)
    rw [show w.rm.delCap * 8 + (w.dsCapBytes - w.rm.delCap * 8) = w.dsCapBytes by omega] at hmg
    refine ⟨w.regs, w.live, w.rm, lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F, ?_⟩
    rw [ite_eq_right hds0]
    exact ⟨w.dsCapBytes, hlvDs, by fperm hmg, fun _ m5 _ hm5 => ⟨_, (by fperm hm5 :
      (F ⋆ (MultiHeapInv rt _ _ ⋆ lkRtMetaMem rt _ ⋆ lkHeapObjsMem H w.addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty)) m5)⟩⟩

public theorem dt_arenaBuf_to_region88 {ab d0 d1 : BitVec 64} {pad : BitVec 32} {m : Mem 64}
    (h : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad) m) :
    region ab 88 m := by
  have ha : (array64 ab [d0, d1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
      (cell (t := i32) (ab + 80#64) 0#32 ⋆ cell (t := i32) (ab + 84#64) pad)) m := by
    unfold lkSfModeVSpecMem at h
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
    fperm h
  have h80 := sf_array64_to_region (base := ab) (vs := [d0, d1, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64]) (by simp only [List.length_cons, List.length_nil]; decide) ha
  have h4a := sep_mono (P := cell (t := i32) (ab + 80#64) 0#32)
    (fun _ hc => cell_to_region (b := 4) hc) (by fperm h80)
  have h4b := sep_mono (P := cell (t := i32) (ab + 84#64) pad)
    (fun _ hc => cell_to_region (b := 4) hc) (by fperm h4a)
  have h84 : (region ab 84 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 80 ⋆ region (ab + 80#64) 4) ⋆ region (ab + 84#64) 4) m := by fperm h4b
    rwa [region_merge_eq (by decide : 80 + 4 = 84) (by decide : 84 ≤ 2 ^ 64)] at t
  rwa [region_merge_eq (by decide : 84 + 4 = 88) (by decide : 88 ≤ 2 ^ 64)] at h84

public theorem dt_free_ab_rt_destroy_v2 {slabPtr ab d0 d1 : BitVec 64} {abCap : Nat}
    {pad : BitVec 32} {rc : BitVec 32} {H : LkHeapMap} {ext : AllocMap}
    {F_keep R_drop : Mem 64 → Prop} {mX : Mem 64} {Q : Post [i64]}
    (habNe : ab ≠ 0#64) (h88 : 88 ≤ abCap) (hfit : ab.toNat + abCap < 2 ^ 64)
    (habE : ext ab = some abCap) (hFr : LkExtFramed (ext.erase ab) (R_drop ⋆ F_keep))
    (hmX : (LkTwoZoneExtInv slabPtr H LkPersistMap.empty ext ⋆ cell64 ab d0 ⋆
      cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad ⋆
      region (ab + 88#64) (abCap - 88) ⋆ R_drop ⋆ F_keep) mX)
    (hQ : ∀ (leaked : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop), (F_keep ⋆ Rh) m' →
      Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ()) m') :
    lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
        lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
          Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
             then 13#64 else rc.setWidth 64, ()) mE) mD) mX := by
  have hreg1 := sep_mono (P' := region ab 88) (fun _ h => dt_arenaBuf_to_region88 h)
    (by fperm hmX : ((cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad) ⋆
      (LkTwoZoneExtInv slabPtr H LkPersistMap.empty ext ⋆ region (ab + 88#64) (abCap - 88) ⋆
       R_drop ⋆ F_keep)) mX)
  have hreg := dl_reg_join (a := ab) (n1 := 88) (n2 := abCap - 88) (by omega) (by fperm hreg1)
  rw [show 88 + (abCap - 88) = abCap by omega] at hreg
  refine lkTwoZoneExt_free_buf habNe (by omega) habE hFr (by fperm hreg) fun mD hmD => ?_
  obtain ⟨leaked, Rl, hmL, hDest⟩ := dt_twoZoneExt_rt_destroy (F := R_drop ⋆ F_keep) hmD
  exact ⟨leaked, Rl, hmL, lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hDest fun () mE ⟨R5, hmE⟩ =>
    hQ leaked mE (R_drop ⋆ R5) (by fperm hmE)⟩

/-! ## 1. Complete `v2HeapInv`-Aligned Acyclic Driver Wrapper Chain (`0` `hWrap`!) -/

private theorem dt_tblPtr_mono (ro : RoState) : SpecMono (lkSfV2NativeBinTablePtrRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩

private theorem dt_tblCnt_mono (ro : RoState) : SpecMono (lkSfV2NativeBinTableCountRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩

private theorem dt_mvLen_mono (ro : RoState) : SpecMono (lkSfV2BuiltinMvLenRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩

private theorem dt_mvPtr_mono (ro : RoState) : SpecMono (lkSfV2BuiltinMvPtrRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩

private theorem dt_lkCps_mono {as bs : List Ty} {S : Spec as bs} (hM : SpecMono S)
    {xs : Tup Val as} {m : Mem 64} {Q1 Q2 : Post bs}
    (h : lkCps S xs Q1 m) (hi : ∀ r m', Q1 r m' → Q2 r m') : lkCps S xs Q2 m :=
  hM xs m Q1 Q2 (fun _ _ _ _ => False) (fun _ _ _ _ => False) h hi

private theorem dt_arenaSpec_mono {S_init : Spec [i64] []} {S_add : Spec [i64, i64, i64] [i64]}
    {S_run : Spec [i64, i64, i64, i64, i64] [i64]} {S_dest : Spec [i64] []}
    (hI : SpecMono S_init) (hA : SpecMono S_add) (hR : SpecMono S_run) (hD : SpecMono S_dest) :
    SpecMono (lkSfCheckArenaNativeSpec S_init S_add S_run S_dest) := by
  rintro ⟨rt, sl, fp, fl, mp, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfCheckArenaNativeSpec] at h ⊢
  have hWr : ∀ {k1 k2 : Mem 64 → Prop},
      sfWriteOptU64 oh 0#64 m k1 → (∀ m', k1 m' → k2 m') → sfWriteOptU64 oh 0#64 m k2 := by
    intro k1 k2 h1 h2; dsimp only [sfWriteOptU64] at h1 ⊢
    by_cases h0 : oh = 0#64
    · rw [ite_eq_left h0] at h1 ⊢; exact h2 _ h1
    · rw [ite_eq_right h0] at h1 ⊢; rcases h1 with ⟨v, R, hm, hk⟩
      exact ⟨v, R, hm, fun m' hm' => h2 _ (hk m' hm')⟩
  refine hWr h fun m1 h1 => ?_
  by_cases hb : rt = 0#64 ∨ sl.ult 4096#64 = true
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hb] at h1 ⊢
    refine dt_lkCps_mono hI h1 fun () m2 h2 => dt_lkCps_mono hA h2 fun ⟨ok, ⟨⟩⟩ m3 h3 => ?_
    by_cases hok : ok = 0#64
    · rw [ite_eq_left hok] at h3 ⊢; exact dt_lkCps_mono hD h3 fun () m4 h4 => hi _ _ h4
    · rw [ite_eq_right hok] at h3 ⊢
      refine dt_lkCps_mono hR h3 fun ⟨rc, ⟨⟩⟩ m4 ⟨leaked, Rl, hmL, hDest⟩ =>
        ⟨leaked, Rl, hmL, dt_lkCps_mono hD hDest fun () m5 h5 => hi _ _ h5⟩

private theorem dt_extendFnEnv_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro Γ Ψ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, wpRoInd_mono (fun _ _ h => h) (fun _ _ _ _ h => False.elim h) _ m
    (hwp xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs))⟩

private theorem dt_extendFnEnv_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs} (hxf : EnvXFree Γ) (h : Γ.Has g S)
    (hne : g ≠ f.name) : (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]; exact hxf _ _ _ _ _ _ _ _ (h xs m Q X hs)

private theorem dt_foldFnEnv_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs} (hxf : EnvXFree Γ) (h : Γ.Has g S)
    (hnin : g ∉ fs.map Fn.name) : (foldFnEnv ro Ψ Γ fs).Has g S := by
  intro xs m Q X hs; rw [foldFnEnv_eq_of_not_mem hnin]; exact hxf _ _ _ _ _ _ _ _ (h xs m Q X hs)

private def dtAdPostPreStd3 : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns

private def dtAdPostPreDeclHooks : List Fn :=
  dtAdPostPreStd3 ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]

private def dtAdPostPreFileEmpty : List Fn :=
  lkSfV2AdPostPreDeclsHooks ++ [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls]

private def dtAdPostPreModeV : List Fn :=
  dtAdPostPreFileEmpty ++
    [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native]

private def dtAdPostPreRunArena : List Fn :=
  dtAdPostPreModeV ++ [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v]

private def dtAdPostPreArena : List Fn :=
  dtAdPostPreRunArena ++ [lk_sf_v2_run_arena_decoded]

private def dtAdPostPreStd3Entry : List Fn :=
  dtAdPostPreArena ++ [lk_sf_v2_check_arena_native]

private theorem dt_adPost_splits :
    lkSfV2AdPostFns = dtAdPostPreStd3 ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns ∧
    lkSfV2AdPostFns = dtAdPostPreDeclHooks ++ lkSfV2EntrySrc_fns.drop 1 ∧
    lkSfV2AdPostFns = lkSfV2AdPostPreDeclsHooks ++ lkSfV2EntrySrc_fns.drop 3 ∧
    lkSfV2AdPostFns = dtAdPostPreFileEmpty ++ lkSfV2EntrySrc_fns.drop 5 ∧
    lkSfV2AdPostFns = dtAdPostPreModeV ++ lkSfV2EntrySrc_fns.drop 8 ∧
    lkSfV2AdPostFns = dtAdPostPreRunArena ++ lkSfV2EntrySrc_fns.drop 10 ∧
    lkSfV2AdPostFns = dtAdPostPreArena ++ lkSfV2EntrySrc_fns.drop 11 ∧
    lkSfV2AdPostFns = dtAdPostPreStd3Entry ++ [lk_sf_v2_check_single_file_std3] := by
  have h1 : lkSfV2EntrySrc_fns = [lk_sf_v2_accel_cb] ++ lkSfV2EntrySrc_fns.drop 1 := rfl
  have h3 : lkSfV2EntrySrc_fns =
      [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
        lkSfV2EntrySrc_fns.drop 3 := rfl
  have h5 : lkSfV2EntrySrc_fns =
      ([lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
        [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls]) ++ lkSfV2EntrySrc_fns.drop 5 := rfl
  have h8 : lkSfV2EntrySrc_fns =
      ([lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
        [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
        [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native,
          lk_sf_v2_check_file_native]) ++ lkSfV2EntrySrc_fns.drop 8 := rfl
  have h10 : lkSfV2EntrySrc_fns =
      ([lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
        [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
        [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native,
          lk_sf_v2_check_file_native] ++
        [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v]) ++
        lkSfV2EntrySrc_fns.drop 10 := rfl
  have h11 : lkSfV2EntrySrc_fns =
      ([lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
        [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
        [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native,
          lk_sf_v2_check_file_native] ++
        [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v] ++
        [lk_sf_v2_run_arena_decoded]) ++ lkSfV2EntrySrc_fns.drop 11 := rfl
  have h12 : lkSfV2EntrySrc_fns =
      ([lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
        [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
        [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native,
          lk_sf_v2_check_file_native] ++
        [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v] ++
        [lk_sf_v2_run_arena_decoded] ++ [lk_sf_v2_check_arena_native]) ++
        [lk_sf_v2_check_single_file_std3] := rfl
  refine ⟨rfl,
    by dsimp only [lkSfV2AdPostFns, dtAdPostPreDeclHooks, dtAdPostPreStd3]
       conv => lhs; rw [h1]
       simp only [List.append_assoc],
    by dsimp only [lkSfV2AdPostFns, lkSfV2AdPostPreDeclsHooks]
       conv => lhs; rw [h3]
       simp only [List.append_assoc],
    by dsimp only [lkSfV2AdPostFns, dtAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks]
       conv => lhs; rw [h5]
       simp only [List.append_assoc],
    by dsimp only [lkSfV2AdPostFns, dtAdPostPreModeV, dtAdPostPreFileEmpty,
         lkSfV2AdPostPreDeclsHooks]
       conv => lhs; rw [h8]
       simp only [List.append_assoc],
    by dsimp only [lkSfV2AdPostFns, dtAdPostPreRunArena, dtAdPostPreModeV, dtAdPostPreFileEmpty,
         lkSfV2AdPostPreDeclsHooks]
       conv => lhs; rw [h10]
       simp only [List.append_assoc],
    by dsimp only [lkSfV2AdPostFns, dtAdPostPreArena, dtAdPostPreRunArena, dtAdPostPreModeV,
         dtAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks]
       conv => lhs; rw [h11]
       simp only [List.append_assoc],
    by dsimp only [lkSfV2AdPostFns, dtAdPostPreStd3Entry, dtAdPostPreArena, dtAdPostPreRunArena,
         dtAdPostPreModeV, dtAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks]
       conv => lhs; rw [h12]
       simp only [List.append_assoc]⟩

mutual
public theorem dt_wpRoInd_le_of_callsOk {ro : RoState} {Γ Γ' : Env} {Ψ' : CodeSpecEnv}
    {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
    {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) (hcalls : e₂.callsOk allowed exits)
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m P E, Γ f as bs xs m P E → Γ' f as bs xs m P E) :
    ∀ m, wpRoInd ro Γ sfBotCodeSpec Q X e₁ m → wpRoInd ro Γ' Ψ' Q X e₁ m := by
  cases hwf with
  | let_ _ hk =>
    intro m h
    exact Op.wp_mono (fun r => dt_wpRoInd_le_of_callsOk (hk r (Tup.units _)) hcalls hΓ m) h
  | roAddr _ hk =>
    intro m ⟨p, hp, h⟩; exact ⟨p, hp, dt_wpRoInd_le_of_callsOk (hk p ()) hcalls hΓ m h⟩
  | fnAddr _ hk =>
    intro m ⟨p, hp, h⟩; exact ⟨p, hp, dt_wpRoInd_le_of_callsOk (hk p ()) hcalls hΓ m h⟩
  | load _ _ hk =>
    intro m ⟨v, hv, h⟩; exact ⟨v, hv, dt_wpRoInd_le_of_callsOk (hk v ()) hcalls hΓ m h⟩
  | store _ _ hk =>
    intro m ⟨hok, h⟩; exact ⟨hok, dt_wpRoInd_le_of_callsOk hk hcalls hΓ _ h⟩
  | call f _ hk =>
    intro m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hΓ f _ _ hcalls.1 _ m P E hG,
      fun r m' hr => dt_wpRoInd_le_of_callsOk (hk r (Tup.units _)) hcalls.2 hΓ m' (hP r m' hr), hE⟩
  | callTable tbl _ _ hk =>
    intro m ⟨f, hget, P, E, hG, hP, hE⟩
    exact ⟨f, hget, P, E, hΓ f _ _ (hcalls.1 f (List.mem_of_getElem? hget)) _ m P E hG,
      fun r m' hr => dt_wpRoInd_le_of_callsOk (hk r (Tup.units _)) hcalls.2 hΓ m' (hP r m' hr), hE⟩
  | callInd _ _ _ =>
    intro m ⟨_, _, hPsi, _, _⟩; exact False.elim hPsi
  | @stackalloc _ _ size align _ _ _ k₁ _ hbody hk =>
    intro m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    have hdone0 : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p size) m_out ∧ wpRoInd ro Γ sfBotCodeSpec Q X (k₁ res) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm',
          dt_wpRoInd_le_of_callsOk (hk res (Tup.units _)) hcalls.2 hΓ m' hkr⟩
    exact dt_wpRoInd_le_of_callsOk (hbody p () done ()) hcalls.1 hΓ m_all
      (h p bs hal hlen hdisj m_all hm done hdone0)
  | jnz _ ht he =>
    intro m h
    exact ⟨fun hc => dt_wpRoInd_le_of_callsOk ht hcalls.1 hΓ m (h.1 hc),
      fun hc => dt_wpRoInd_le_of_callsOk he hcalls.2 hΓ m (h.2 hc)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ h; exact h
  | group hb hk =>
    intro m h Js hc
    exact dt_wpRoInd_le_of_callsOk (hk Js (Tup.units _)) hcalls.2 hΓ m
      (h Js (dt_closedRoInd_le_of_callsOk (hb Js (Tup.units _)) hcalls.1 hΓ hc))

private theorem dt_closedRoInd_le_of_callsOk {ro : RoState} {Γ Γ' : Env} {Ψ' : CodeSpecEnv}
    {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
    {sig : List (List Ty)} {b₁ : Blocks Val Cont rs sig}
    {b₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig}
    (hwf : WfB G D b₁ b₂) (hcalls : b₂.callsOk allowed exits)
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m P E, Γ f as bs xs m P E → Γ' f as bs xs m P E)
    {Js : Tup Cont sig} (hc : ClosedRoInd ro Γ' Ψ' Q X b₁ Js) :
    ClosedRoInd ro Γ sfBotCodeSpec Q X b₁ Js := by
  cases hwf with
  | nil => trivial
  | cons hb htl =>
    exact ⟨fun x m h => hc.1 x m (dt_wpRoInd_le_of_callsOk (hb x (Tup.units _)) hcalls.1 hΓ m h),
      dt_closedRoInd_le_of_callsOk htl hcalls.2 hΓ hc.2⟩
end

public theorem dt_func_wpRoInd_le_of_callsOk {ro : RoState} {Γ Γ' : Env} {Ψ' : CodeSpecEnv}
    {f : Fn} {allowed : List SigEntry}
    (hwf : f.Wf) (hcalls : f.callsOk allowed [])
    (hΓ : ∀ g as bs, (g, as, bs) ∈ allowed →
      ∀ xs m P E, Γ g as bs xs m P E → Γ' g as bs xs m P E) :
    ∀ xs m Q X, Func.wpRoInd ro Γ sfBotCodeSpec f.body xs m Q X →
      Func.wpRoInd ro Γ' Ψ' f.body xs m Q X :=
  fun xs m _ _ h =>
    dt_wpRoInd_le_of_callsOk (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units _))
      hcalls hΓ m h

private theorem dt_pre_not_in_adPost {pre suf : List Fn}
    (hSp : lkSfV2AdPostFns = pre ++ suf) (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) {g : Sym} {as bs : List Ty} {S : Spec as bs} (hG : Γ0.Has g S)
    (hNotAll : g ∉ lkSfV2AdPostFns.map Fn.name) :
    (foldFnEnv ro Ψ Γ0 pre).Has g S :=
  dt_foldFnEnv_prev hxb hG fun hm =>
    hNotAll (hSp ▸ List.map_append .. ▸ List.mem_append_left _ hm)

private theorem dt_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  unfold sfCanonΓL1
  simpa only [List.append_nil] using
    envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns)
      envDomSub_bot

private theorem dt_sfCanonΓL1_xFree (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) :=
  foldFnEnv_xFree _ _ _ _

attribute [local irreducible] sfCanonΓL1

private theorem dt_v2DeclHooks_has_at_preDeclsHooks (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ)) := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  let ΓpreStd3 := foldFnEnv ro Ψ Γ0 dtAdPostPreStd3
  have hPreStd3L1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) ΓpreStd3 := by
    intro g a b xs m Q X hg
    have hmem : g ∈ lkSfRtLiveMod.fns.map Fn.name := dt_sfCanonΓL1_dom ro g a b xs m Q X hg
    have hnin : g ∉ dtAdPostPreStd3.map Fn.name := by
      intro hm
      have hDisj : (dtAdPostPreStd3.map Fn.name).all
          (fun s => !(lkSfRtLiveMod.fns.map Fn.name).contains s) = true := by t_kernel_rfl
      have h1 := List.all_eq_true.mp hDisj g hm
      rw [Bool.not_eq_true', List.contains_iff_mem.mpr hmem] at h1; cases h1
    exact dt_foldFnEnv_prev hxb (fun x m' Q' X' h => hL1Ro _ _ _ x m' Q' X' h) hnin xs m Q X hg
  have hShortPre : ΓpreStd3.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]) :=
    dt_pre_not_in_adPost (by
      have h := dt_adPost_splits.1; rw [List.append_assoc] at h; exact h) ro Ψ hxb hShortNm
      (by decide)
  have hS3 : (foldFnEnv ro Ψ ΓpreStd3 lkSfV2Std3Src_fns).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSpec := by
    let ΓL := sfCanonΓL1 lkSfRtLiveMod ro
    let ΓG := foldFnEnv ro sfBotCodeSpec ΓL lkSfV2GuardSrc_fns
    let ΓS0 := foldFnEnv ro sfBotCodeSpec ΓL [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
    let ΓSG := foldFnEnv ro sfBotCodeSpec ΓG [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
    have hStrWf : lk_v2_ind_mk_short_str.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_str (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hNmWf : lk_v2_ind_mk_short_name.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_name (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hStrLe : ∀ xs m Q X, extendFnEnv ro sfBotCodeSpec ΓG lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X →
        extendFnEnv ro sfBotCodeSpec ΓL lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h
      dsimp only [extendFnEnv] at h ⊢
      have hEqStr : "lk_v2_ind_mk_short_str" = lk_v2_ind_mk_short_str.name := rfl
      rw [ite_eq_left hEqStr] at h ⊢
      obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hStrWf
        (allowed := [("lk_alloc_string", [i64, i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_singleton] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      dsimp only [ΓG] at hg
      rw [foldFnEnv_eq_of_not_mem (by decide : "lk_alloc_string" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
        at hg
      exact dt_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ _ hg
    have hNmLe : ∀ xs m Q X, ΓSG "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X →
        ΓpreStd3 "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h
      apply hShortPre xs m Q X
      dsimp only [ΓSG, ΓS0, foldFnEnv, extendFnEnv] at h ⊢
      have hEqNm : "lk_v2_ind_mk_short_name" = lk_v2_ind_mk_short_name.name := rfl
      rw [ite_eq_left hEqNm] at h ⊢
      obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hNmWf
        (allowed := [lk_v2_ind_mk_short_str.sig, ("lk_name_anon", [], [i64]),
          ("lk_name_mk_str", [i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hStrLe x m' P E hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        have hneA : "lk_name_anon" ≠ lk_v2_ind_mk_short_str.name := by decide
        rw [ite_eq_right hneA] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_anon" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg
        exact hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        have hneM : "lk_name_mk_str" ≠ lk_v2_ind_mk_short_str.name := by decide
        rw [ite_eq_right hneM] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_mk_str" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg
        exact hg
    have hPreAgree : ∀ g a b,
        (g, a, b) ∈ lkSfRtLiveMod.fns.map Fn.sig ++ [lk_v2_ind_mk_short_name.sig] →
        ∀ xs m P E, ΓSG g a b xs m P E → ΓpreStd3 g a b xs m P E := by
      intro g a b hm xs m P E hg
      rcases List.mem_append.mp hm with hmL | hmN
      · obtain ⟨f, hf, hsig⟩ := List.mem_map.mp hmL
        have hgn : g = f.name := congrArg Prod.fst hsig.symm
        have hgInL : g ∈ lkSfRtLiveMod.fns.map Fn.name := hgn ▸ List.mem_map_of_mem hf
        have hnin : g ∉ (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
          lk_v2_ind_mk_short_name]).map Fn.name := by
          intro hbad
          have hDisj : ((lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
            lk_v2_ind_mk_short_name]).map Fn.name).all
              (fun s => !(lkSfRtLiveMod.fns.map Fn.name).contains s) = true := by t_kernel_rfl
          have h1 := List.all_eq_true.mp hDisj g hbad
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hgInL] at h1; cases h1
        have hEqG : ΓSG = foldFnEnv ro sfBotCodeSpec ΓL
            (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]) := by
          dsimp only [ΓSG, ΓG]
          rw [foldFnEnv_append ro sfBotCodeSpec (dt_sfCanonΓL1_xFree ro)]
        rw [hEqG, foldFnEnv_eq_of_not_mem hnin] at hg
        exact foldFnEnv_xFree ro Ψ Γ0 dtAdPostPreStd3 g a b xs m P _ E
          (hPreStd3L1Ro g a b xs m P _ hg)
      · simp only [List.mem_singleton] at hmN
        rcases hmN with ⟨rfl, rfl, rfl⟩; exact hNmLe xs m P E hg
    have hStd3All : ∀ g a b,
        (g, a, b) ∈ lkSfRtLiveMod.fns.map Fn.sig ++ [lk_v2_ind_mk_short_name.sig] ++
          lkSfV2Std3Src_fns.map Fn.sig →
        ∀ xs m P E, foldFnEnv ro sfBotCodeSpec ΓSG lkSfV2Std3Src_fns g a b xs m P E →
          foldFnEnv ro Ψ ΓpreStd3 lkSfV2Std3Src_fns g a b xs m P E := by
      have hStep1 : ∀ (allowed : List SigEntry) (f : Fn) (Γ1 Γ2 : Env),
          f.Wf → f.callsOk allowed [] →
          (∀ g a b, (g, a, b) ∈ allowed → ∀ xs m P E, Γ1 g a b xs m P E → Γ2 g a b xs m P E) →
          ∀ g a b, (g, a, b) ∈ f.sig :: allowed →
            ∀ xs m P E, extendFnEnv ro sfBotCodeSpec Γ1 f g a b xs m P E →
              extendFnEnv ro Ψ Γ2 f g a b xs m P E := by
        intro allowed f Γ1 Γ2 hwf hc hA g a b hm xs m P E hg
        by_cases hgf : g = f.name
        · subst hgf; dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_left rfl] at hg ⊢
          obtain ⟨rfl, rfl, hw⟩ := hg
          exact ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hwf hc hA xs m P _ hw⟩
        · dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_right hgf] at hg ⊢
          rcases List.mem_cons.mp hm with hEq | hIn
          · exact absurd (congrArg Prod.fst hEq) hgf
          · exact hA g a b hIn xs m P _ hg
      let A0 := lkSfRtLiveMod.fns.map Fn.sig ++ [lk_v2_ind_mk_short_name.sig]
      have h1 := hStep1 A0 lk_sf_v2_env_has_canon_eq ΓSG ΓpreStd3
        (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) hPreAgree
      have h2 := hStep1 _ lk_sf_v2_env_has_canon_iff _ _
        (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h1
      have h3 := hStep1 _ lk_sf_v2_env_has_canon_nonempty _ _
        (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h2
      have h4 := hStep1 _ lk_sf_v2_env_has_canon_quot_types _ _
        (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h3
      have h5 := hStep1 _ lk_sf_v2_check_std3_decl _ _
        (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h4
      intro g a b hm xs m P E hg
      apply h5 g a b _ xs m P E hg
      dsimp only [A0]
      simp only [List.mem_append, List.mem_cons, lkSfV2Std3Src_fns,
        List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with (h | h) | (h | h | h | h | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    intro xs m Q X hs
    have hGate := sfV2Std3GateEnv_has_v2_check_std3_decl ro sfBotCodeSpec hndRt xs m Q X hs
    have hGateEq : sfV2Std3GateEnv ro sfBotCodeSpec =
        foldFnEnv ro sfBotCodeSpec ΓSG lkSfV2Std3Src_fns := by
      unfold sfV2Std3GateEnv sfV2Std3GateFns; dsimp only [ΓSG, ΓG, ΓL]
      rw [foldFnEnv_append ro sfBotCodeSpec (dt_sfCanonΓL1_xFree ro)]
      rw [foldFnEnv_append ro sfBotCodeSpec (dt_sfCanonΓL1_xFree ro)]
    rw [hGateEq] at hGate
    exact hStd3All "lk_sf_v2_check_std3_decl" [i64, i64, i64, i64] [i32]
      (List.mem_append_right _ (by
        simp only [lkSfV2Std3Src_fns, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false]
        exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))) xs m Q X hGate
  let ΓpreDH := foldFnEnv ro Ψ Γ0 dtAdPostPreDeclHooks
  have hS3PreDH : ΓpreDH.Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSpec := by
    dsimp only [ΓpreDH, dtAdPostPreDeclHooks]
    rw [foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]
    exact dt_extendFnEnv_prev (foldFnEnv_xFree _ _ _ _) hS3 (by decide)
  have hAdPreDH : ΓpreDH.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ) := by
    have hSp : dtAdPostPreDeclHooks =
        lkAddDecl_fns ++ (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
          lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
      dsimp only [dtAdPostPreDeclHooks, dtAdPostPreStd3]; simp only [List.append_assoc]
    dsimp only [ΓpreDH]; rw [hSp, foldFnEnv_append ro Ψ hxb]
    exact dt_foldFnEnv_prev (foldFnEnv_xFree _ _ _ _)
      (v2AdPost_has_env_add_decl_v2 ro Ψ hxb hL1) (by decide)
  have hGdPreDH : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec :=
    dt_pre_not_in_adPost dt_adPost_splits.2.1 ro Ψ hxb hGd (by decide)
  have hMalPreDH : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    dt_pre_not_in_adPost dt_adPost_splits.2.1 ro Ψ hxb
      (hL1Has (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc RoState.empty hndRt)) (by decide)
  have hFreePreDH : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    dt_pre_not_in_adPost dt_adPost_splits.2.1 ro Ψ hxb
      (hL1Has (FullWpBadHdr.sfCanonΓL1_has_mheap_free RoState.empty hndRt)) (by decide)
  have hDeclM := lkSfV2CheckDeclHooksSpec_mono (ro := ro) v2DeclDepthNoMDataSpec_mono
    v2CheckStd3DeclSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (v2EnvAddDeclNonIndSpec_mono (Ψ := Ψ))
  have hPreEq : lkSfV2AdPostPreDeclsHooks =
      dtAdPostPreDeclHooks ++ [lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] := by
    dsimp only [lkSfV2AdPostPreDeclsHooks, dtAdPostPreDeclHooks, dtAdPostPreStd3]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hPreEq, foldFnEnv_append ro Ψ hxb]
  refine dt_extendFnEnv_prev (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
  exact dt_extendFnEnv_self (dt_specMono_xFree hDeclM) fun xs m Q hs =>
    lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ v2DeclDepthNoMDataSpec_mono v2CheckStd3DeclSpec_mono
      c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 (v2EnvAddDeclNonIndSpec_mono (Ψ := Ψ))
      hGdPreDH hS3PreDH hMalPreDH hFreePreDH hAdPreDH xs m Q _ hs

public section

/-- **Complete `v2HeapInv`-Aligned Acyclic Driver Wrapper Chain
(`v2AlignAdPost_has_single_file_std3`):**
lifts ALL `7` acyclic V2 driver wrappers directly into `foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns` over
`lkDecodeModelV2NoMdGeom G`, `dtDomPresSpec S_dom`, `v2DeclDepthNoMDataSpec`, `v2CheckStd3DeclSpec`,
`v2EnvAddDeclNonIndSpec Ψ`, and `LkTwoZoneExtInv + v2HeapInv` teardown (`v2FreeModeVSpecSpec` +
`v2FreeObjArraySpec`, `0` `hWrap`, `0` global `mpAlloc < 2^31`!)! -/
theorem v2AlignAdPost_has_single_file_std3 {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (S_dom : BitVec 64 → Prop)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec) :
    let Γfin := foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns
    let S_decl := lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
      c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ)
    let S_declsH := lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
      lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_decl
    let S_file := lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec
      sfEnvInitSpec lkEnvDestroyExtSpec S_declsH
    let S_modeV := lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec
      lkCpp0AccelHooksInitSpec S_file
    let S_run := lkSfV2RunArenaDecodedSpec ro
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)) c0MheapFreeSpec
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
        (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G))))
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
        (univDecodeModeVBlobRoNo13Spec ro (lkDecodeModelV2NoMdGeom G))))
      S_modeV S_file v2FreeModeVSpecSpec v2FreeObjArraySpec
    let S_runShort := lkSfV2RunArenaDecodedSpec ro
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec sfDecodeFileShortSpec
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    let S_arena := lkSfCheckArenaNativeSpec
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
      S_run lkRtDestroySpec
    let S_arenaShort := lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      S_runShort lkRtDestroySpec
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arena) ∧
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arenaShort) := by
  intro Γfin S_decl S_declsH S_file S_modeV S_run S_runShort S_arena S_arenaShort
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1RoHas : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1Ro _ _ _ xs m Q X (h xs m Q X hs)
  have hMal := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hndRt)
  have hFree := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hndRt)
  have hEnvInit := hL1RoHas (FullWpL1Check.sfCanonΓL1_has_env_init ro hndRt)
  have hEnvDest := hL1RoHas (UnivArenaDriverWpExt.sfCanonΓL1_has_env_destroy_ext ro hndRt)
  have hRtInit := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_rt_init ro hndRt))
  have hRtInitDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_rt_init ro hndRt)))
  have hAddReg := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_rt_add_region ro hndRt))
  have hAddRegDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_rt_add_region ro hndRt)))
  have hRtDest := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_rt_destroy ro hndRt)
  have hMalRo := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hndRt))
  have hMalRoDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hndRt)))
  have hDecFile := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (sfCanonΓL1_has_decode_file_roDisj_v2NoMdGeom hG ro hndRt))
  have hDecShort := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_decode_file_short ro hndRt)
  have hDecMv := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMdGeom hG ro hndRt))
  have hFreeMv := hL1RoHas (sfCanonΓL1_has_v2_free_mode_v_spec ro hndRt)
  have hFreeArr := hL1RoHas (sfCanonΓL1_has_v2_free_obj_array ro hndRt)
  have hDeclAt := dt_v2DeclHooks_has_at_preDeclsHooks ro Ψ hxb hL1 hL1Ro hShortNm hGd
  have hDeclM := lkSfV2CheckDeclHooksSpec_mono (ro := ro) v2DeclDepthNoMDataSpec_mono
    v2CheckStd3DeclSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (v2EnvAddDeclNonIndSpec_mono (Ψ := Ψ))
  have hDeclsM := lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hDeclM
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono hDeclsM
  have hMvM := @lkSfV2CheckFileModeVWithJitSpec_mono ro _ _ _ _ _ _ _ _ (dt_tblPtr_mono ro)
    (dt_tblCnt_mono ro) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m hFileM
  have hMalDomM := dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
  have hDecFM : SpecMono (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
      (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G)))) :=
    dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem fun xs m Q1 Q2 X1 X2 h hi =>
      univDecodeFileNo13Spec_mono (lkDecodeModelV2NoMdGeom G) xs m Q1 Q2 X1 X2 h hi)
  have hDecMvM : SpecMono (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
      (univDecodeModeVBlobRoNo13Spec ro (lkDecodeModelV2NoMdGeom G)))) :=
    dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem fun xs m Q1 Q2 X1 X2 h hi =>
      univDecodeModeVBlobRoNo13Spec_mono ro (lkDecodeModelV2NoMdGeom G) xs m Q1 Q2 X1 X2 h hi)
  have hShM : SpecMono sfDecodeFileShortSpec :=
    fun _ _ _ _ _ _ h hi => sfDecodeFileShortSpec_mono _ _ _ _ _ _ h hi
  have hRunM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
    hMalDomM c0MheapFreeSpec_mono_d2
    hDecFM hDecMvM hMvM hFileM v2FreeModeVSpecSpec_mono v2FreeObjArraySpec_mono
  have hRunSM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
    (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2 hShM
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h)
  have hRtInitDomM := dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
  have hAddRegDomM := dtDomPresSpec_mono S_dom
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2)
  have hArM := dt_arenaSpec_mono hRtInitDomM hAddRegDomM hRunM lkRtDestroySpec_mono_d2
  have hArSM := dt_arenaSpec_mono
    (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunSM lkRtDestroySpec_mono_d2
  have hStdM := lkSfV2CheckSingleFileStd3Spec_mono (dt_mvLen_mono ro) (dt_mvPtr_mono ro) hArM
  have hStdSM := lkSfV2CheckSingleFileStd3Spec_mono (dt_mvLen_mono ro) (dt_mvPtr_mono ro) hArSM
  let Γ1 := foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks
  have hDecls1 : (foldFnEnv ro Ψ Γ0 dtAdPostPreFileEmpty).Has "lk_sf_v2_check_decls_hooks"
      S_declsH := by
    dsimp only [dtAdPostPreFileEmpty]; rw [foldFnEnv_append ro Ψ hxb]
    refine dt_extendFnEnv_prev (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact dt_extendFnEnv_self (dt_specMono_xFree hDeclsM) fun xs m Q hs =>
      lk_sf_v2_check_decls_hooks_wp ro Γ1 Ψ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hDeclM
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.1 ro Ψ hxb hMal (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.1 ro Ψ hxb hFree (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.1 ro Ψ hxb hStInit (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.1 ro Ψ hxb hStDest (by decide))
        hDeclAt xs m Q _ hs
  let Γ2 := foldFnEnv ro Ψ Γ0 dtAdPostPreFileEmpty
  have hFile2 : (foldFnEnv ro Ψ Γ0 dtAdPostPreModeV).Has "lk_sf_v2_check_file_from_empty"
      S_file := by
    dsimp only [dtAdPostPreModeV]; rw [foldFnEnv_append ro Ψ hxb]
    refine dt_foldFnEnv_prev (fs := [lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native])
      (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact dt_extendFnEnv_self (dt_specMono_xFree hFileM) fun xs m Q hs =>
      lk_sf_v2_check_file_from_empty_wp ro Γ2 Ψ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono hDeclsM
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.1 ro Ψ hxb hMal (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.1 ro Ψ hxb hFree (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.1 ro Ψ hxb hEnvInit (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.1 ro Ψ hxb hEnvDest (by decide))
        hDecls1 xs m Q _ hs
  have hPicIn : ∀ (pre : List Fn) (f : Fn) (suf : List Fn) {S : Spec f.as f.rs},
      f.name ∉ suf.map Fn.name → S.XFree →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro (foldFnEnv ro Ψ Γ0 pre) Ψ f.body xs m Q (fun _ _ _ _ => False)) →
      (foldFnEnv ro Ψ Γ0 (pre ++ f :: suf)).Has f.name S := fun pre f suf {_} hns hxf hwp => by
    rw [foldFnEnv_append ro Ψ hxb]; dsimp only [foldFnEnv]
    exact dt_foldFnEnv_prev (extendFnEnv_xFree _ _ _ _) (dt_extendFnEnv_self hxf hwp) hns
  let pRo0 := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns
  have hTblPtr2 : (foldFnEnv ro Ψ Γ0 dtAdPostPreModeV).Has
      "lk_sf_v2_native_bin_table_ptr" (lkSfV2NativeBinTablePtrRoSpec ro) := by
    let suf := [lk_sf_v2_native_bin_table_count, lk_sf_v2_builtin_mv_ptr,
      lk_sf_v2_builtin_mv_len] ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 8
    have hSp : dtAdPostPreModeV = pRo0 ++ lk_sf_v2_native_bin_table_ptr :: suf := by
      dsimp only [dtAdPostPreModeV, dtAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks,
        pRo0, suf, lkSfV2NbRoAccessor_fns, lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) (dt_specMono_xFree (dt_tblPtr_mono ro))
      (fun xs m Q hs => lk_sf_v2_native_bin_table_ptr_wpRoInd ro _ _ xs m Q _ hs)
  have hTblCnt2 : (foldFnEnv ro Ψ Γ0 dtAdPostPreModeV).Has
      "lk_sf_v2_native_bin_table_count" (lkSfV2NativeBinTableCountRoSpec ro) := by
    let suf := [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len] ++
      lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 8
    have hSp : dtAdPostPreModeV = (pRo0 ++ [lk_sf_v2_native_bin_table_ptr]) ++
        lk_sf_v2_native_bin_table_count :: suf := by
      dsimp only [dtAdPostPreModeV, dtAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks,
        pRo0, suf, lkSfV2NbRoAccessor_fns, lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) (dt_specMono_xFree (dt_tblCnt_mono ro))
      (fun xs m Q hs => lk_sf_v2_native_bin_table_count_wpRoInd ro _ _ xs m Q _ hs)
  let Γ3 := foldFnEnv ro Ψ Γ0 dtAdPostPreModeV
  have hMv3 : (foldFnEnv ro Ψ Γ0 dtAdPostPreRunArena).Has
      "lk_sf_v2_check_file_mode_v_with_jit" S_modeV := by
    dsimp only [dtAdPostPreRunArena]; rw [foldFnEnv_append ro Ψ hxb]
    refine dt_extendFnEnv_prev (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact dt_extendFnEnv_self (dt_specMono_xFree hMvM) fun xs m Q hs =>
      lk_sf_v2_check_file_mode_v_with_jit_wp ro Γ3 Ψ (dt_tblPtr_mono ro) (dt_tblCnt_mono ro)
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
        lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m hFileM
        hTblPtr2 hTblCnt2
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.1 ro Ψ hxb hMal (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.1 ro Ψ hxb hFree (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.1 ro Ψ hxb hStInit (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.1 ro Ψ hxb hStDest (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.1 ro Ψ hxb hHkInit (by decide))
        hFile2 xs m Q _ hs
  have hFile3 : (foldFnEnv ro Ψ Γ0 dtAdPostPreRunArena).Has "lk_sf_v2_check_file_from_empty"
      S_file := by
    dsimp only [dtAdPostPreRunArena]; rw [foldFnEnv_append ro Ψ hxb]
    exact dt_foldFnEnv_prev (foldFnEnv_xFree _ _ _ _) hFile2 (by decide)
  let Γ4 := foldFnEnv ro Ψ Γ0 dtAdPostPreRunArena
  have hRun4 : (foldFnEnv ro Ψ Γ0 dtAdPostPreArena).Has "lk_sf_v2_run_arena_decoded" S_run := by
    dsimp only [dtAdPostPreArena]; rw [foldFnEnv_append ro Ψ hxb]
    exact dt_extendFnEnv_self (dt_specMono_xFree hRunM) fun xs m Q hs =>
      lk_sf_v2_run_arena_decoded_wp ro Γ4 Ψ hMalDomM
        c0MheapFreeSpec_mono_d2 hDecFM hDecMvM hMvM hFileM
        v2FreeModeVSpecSpec_mono v2FreeObjArraySpec_mono
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hMalRoDom (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hFree (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hDecFile (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hDecMv (by decide))
        hMv3 hFile3
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hFreeMv (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hFreeArr (by decide))
        xs m Q _ hs
  have hRun4S : (foldFnEnv ro Ψ Γ0 dtAdPostPreArena).Has "lk_sf_v2_run_arena_decoded"
      S_runShort := by
    dsimp only [dtAdPostPreArena]; rw [foldFnEnv_append ro Ψ hxb]
    exact dt_extendFnEnv_self (dt_specMono_xFree hRunSM) fun xs m Q hs =>
      lk_sf_v2_run_arena_decoded_wp ro Γ4 Ψ (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
        c0MheapFreeSpec_mono_d2 hShM (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hMalRo (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hFree (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hDecShort (by decide))
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) xs m Q _ hs
  let Γ5 := foldFnEnv ro Ψ Γ0 dtAdPostPreArena
  have hAr5 : (foldFnEnv ro Ψ Γ0 dtAdPostPreStd3Entry).Has "lk_sf_v2_check_arena_native"
      S_arena := by
    dsimp only [dtAdPostPreStd3Entry]; rw [foldFnEnv_append ro Ψ hxb]
    exact dt_extendFnEnv_self (dt_specMono_xFree hArM) fun xs m Q hs =>
      lk_sf_v2_check_arena_native_wp ro Γ5 Ψ
        hRtInitDomM hAddRegDomM hRunM lkRtDestroySpec_mono_d2
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hRtInitDom (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hAddRegDom (by decide))
        hRun4
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hRtDest (by decide))
        xs m Q _ hs
  have hAr5S : (foldFnEnv ro Ψ Γ0 dtAdPostPreStd3Entry).Has "lk_sf_v2_check_arena_native"
      S_arenaShort := by
    dsimp only [dtAdPostPreStd3Entry]; rw [foldFnEnv_append ro Ψ hxb]
    exact dt_extendFnEnv_self (dt_specMono_xFree hArSM) fun xs m Q hs =>
      lk_sf_v2_check_arena_native_wp ro Γ5 Ψ
        (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
        (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunSM lkRtDestroySpec_mono_d2
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hRtInit (by decide))
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hAddReg (by decide))
        hRun4S
        (dt_pre_not_in_adPost dt_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hRtDest (by decide))
        xs m Q _ hs
  have hMvPtr5 : (foldFnEnv ro Ψ Γ0 dtAdPostPreStd3Entry).Has "lk_sf_v2_builtin_mv_ptr"
      (lkSfV2BuiltinMvPtrRoSpec ro) := by
    let suf := [lk_sf_v2_builtin_mv_len] ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 12
    have hSp : dtAdPostPreStd3Entry =
        (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count]) ++
        lk_sf_v2_builtin_mv_ptr :: suf := by
      dsimp only [dtAdPostPreStd3Entry, dtAdPostPreArena, dtAdPostPreRunArena, dtAdPostPreModeV,
        dtAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks, pRo0, suf, lkSfV2NbRoAccessor_fns,
        lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) (dt_specMono_xFree (dt_mvPtr_mono ro))
      (fun xs m Q hs => lk_sf_v2_builtin_mv_ptr_wpRoInd ro _ _ xs m Q _ hs)
  have hMvLen5 : (foldFnEnv ro Ψ Γ0 dtAdPostPreStd3Entry).Has "lk_sf_v2_builtin_mv_len"
      (lkSfV2BuiltinMvLenRoSpec ro) := by
    let suf := lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 12
    have hSp : dtAdPostPreStd3Entry =
        (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count,
          lk_sf_v2_builtin_mv_ptr]) ++ lk_sf_v2_builtin_mv_len :: suf := by
      dsimp only [dtAdPostPreStd3Entry, dtAdPostPreArena, dtAdPostPreRunArena, dtAdPostPreModeV,
        dtAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks, pRo0, suf, lkSfV2NbRoAccessor_fns,
        lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) (dt_specMono_xFree (dt_mvLen_mono ro))
      (fun xs m Q hs => lk_sf_v2_builtin_mv_len_wpRoInd ro _ _ xs m Q _ hs)
  let Γ6 := foldFnEnv ro Ψ Γ0 dtAdPostPreStd3Entry
  constructor
  · dsimp only [Γfin]; rw [dt_adPost_splits.2.2.2.2.2.2.2, foldFnEnv_append ro Ψ hxb]
    exact dt_extendFnEnv_self (dt_specMono_xFree hStdM) fun xs m Q hs =>
      lk_sf_v2_check_single_file_std3_wp ro Γ6 Ψ (dt_mvLen_mono ro) (dt_mvPtr_mono ro) hArM
        hMvLen5 hMvPtr5 hAr5 xs m Q _ hs
  · dsimp only [Γfin]; rw [dt_adPost_splits.2.2.2.2.2.2.2, foldFnEnv_append ro Ψ hxb]
    exact dt_extendFnEnv_self (dt_specMono_xFree hStdSM) fun xs m Q hs =>
      lk_sf_v2_check_single_file_std3_wp ro Γ6 Ψ (dt_mvLen_mono ro) (dt_mvPtr_mono ro) hArSM
        hMvLen5 hMvPtr5 hAr5S xs m Q _ hs

end

#assert_std3 dt_v2NoMdGeomInv_to_twoZoneExt_v2HeapInv
#assert_std3 dt_fixedDom_sep
#assert_std3 dt_fixedDom_region
#assert_std3 dt_fixedDom_bytes
#assert_std3 dt_fixedDom_cell64
#assert_std3 dt_fixedDom_emp
#assert_std3 dt_fixedDom_eq
#assert_std3 dt_fixedDom_ifCell64
#assert_std3 dt_mvSpec_to_region72
#assert_std3 dt_fixedDom_mvSpec
#assert_std3 dt_arenaBuf_to_region88
#assert_std3 dt_free_ab_rt_destroy_v2
#assert_std3 dt_wpRoInd_le_of_callsOk
#assert_std3 dt_func_wpRoInd_le_of_callsOk
#assert_std3 v2AlignAdPost_has_single_file_std3

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTopBase
