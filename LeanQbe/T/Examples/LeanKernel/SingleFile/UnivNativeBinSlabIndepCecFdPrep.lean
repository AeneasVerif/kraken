/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Prep Helpers for Unconditional 6/6 Multi-Binary Universal Zero-Slack Capstone
(`SingleFile/UnivNativeBinSlabIndepCecFdPrep`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `@[extern]`, `0`
`maxHeartbeats`):
- 4-region `ZSMemRel` builders, `zsFdPlacement`, `zsFdPostInitState`, `zs_fd_init_ctx_reloc`,
  `zs_fd_run_step_bool_of` / `zs_fd_run_step_void_of`, `zs_fd_pack_split_mem`,
  and `zs_fd_build_lt264`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepCecFdPrep leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdPrep

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd

/-! ## 1. Module Embedding, Memory Framing, & `cecFrontDoorReducerModule` Lock-Step -/

public theorem zs_fdReducer_opsDet : cecFrontDoorReducerModule.opsDet = true :=
  Module.opsDet_of_exprOpsDet cecFrontDoorReducerFns_wf (by t_kernel_rfl)

private def zsFdInitOnlySigs : ZSSigTable :=
  zsFdSigs.filter fun p =>
    p.1 ∈ ["fd_rd32", "fd_pch", "fd_pnum", "fd_parse_aig_hdr", "fd_scan_rmap"]

private def zsFdRunOnlySigs : ZSSigTable :=
  zsFdSigs.filter fun p => p.1 ∉ ["fd_setup_layout", "fd_init_ctx", "cec_build_aiger_step_miter"]

private theorem zs_fd_initOnly_checked :
    zsFnsRelocChecked zsFdInitCfg zsFdInitOnlySigs zsFdHints zsFdInitCheckedFns = true := by
  t_kernel_rfl

private theorem zs_fd_runOnly_checked :
    zsFnsRelocChecked zsFdRunCfg zsFdRunOnlySigs zsFdHints zsFdRunCheckedFns = true := by
  t_kernel_rfl

private theorem zs_fd_init_calleeSpec :
    ZSCalleeSpecAny zsFdInitCfg (zsSigTableLookup zsFdInitOnlySigs) cecFrontDoorReducerModule := by
  intro f as bs body sig hlook hsig
  obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook
  have hin : fn ∈ zsFdInitCheckedFns := by
    unfold zsFdInitCheckedFns; rw [List.mem_filter]; refine ⟨hmem, ?_⟩
    have hmem_s : fn.name ∈ zsFdInitOnlySigs.map Prod.fst := by
      unfold zsSigTableLookup at hsig; rw [List.mem_filterMap] at hsig
      rcases hsig with ⟨p, hp, hq⟩
      by_cases heq : p.1 = fn.name
      · exact heq ▸ List.mem_map_of_mem hp
      · simp [heq] at hq
    exact (show ∀ s ∈ zsFdInitOnlySigs.map Prod.fst,
      decide (s ∈ ["fd_rd32", "fd_pch", "fd_pnum", "fd_parse_aig_hdr", "fd_scan_rmap"]) = true from
      by decide) fn.name hmem_s
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp zs_fd_initOnly_checked fn hin) sig hsig
  dsimp only [zsFnRelocCheck, zsFuncRelocCheck] at hchk; exact Or.inl ⟨zsFdHints fn.name, hchk⟩

private theorem zs_fd_run_calleeSpec :
    ZSCalleeSpecAny zsFdRunCfg (zsSigTableLookup zsFdRunOnlySigs) cecFrontDoorReducerModule := by
  intro f as bs body sig hlook hsig
  obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook
  have hin : fn ∈ zsFdRunCheckedFns := by
    unfold zsFdRunCheckedFns; rw [List.mem_filter]; refine ⟨hmem, ?_⟩
    have hmem_s : fn.name ∈ zsFdRunOnlySigs.map Prod.fst := by
      unfold zsSigTableLookup at hsig; rw [List.mem_filterMap] at hsig
      rcases hsig with ⟨p, hp, hq⟩
      by_cases heq : p.1 = fn.name
      · exact heq ▸ List.mem_map_of_mem hp
      · simp [heq] at hq
    exact (show ∀ s ∈ zsFdRunOnlySigs.map Prod.fst,
      decide (s ∉ ["fd_setup_layout", "fd_init_ctx", "cec_build_aiger_step_miter"]) = true from
      by decide) fn.name hmem_s
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp zs_fd_runOnly_checked fn hin) sig hsig
  dsimp only [zsFnRelocCheck, zsFuncRelocCheck] at hchk; exact Or.inl ⟨zsFdHints fn.name, hchk⟩

private theorem zs_fd_init_lockstep {fn : Fn} {sig : ZSSig} (hmem : fn ∈ zsFdInitCheckedFns)
    (hsig : sig ∈ zsSigTableLookup zsFdInitOnlySigs fn.name) :
    ZSFnLockstepGoodAny zsFdInitCfg cecFrontDoorReducerModule fn sig :=
  zsFnRelocCheck_anyFuel zs_fd_init_calleeSpec
    (List.all_eq_true.mp (List.all_eq_true.mp zs_fd_initOnly_checked fn hmem) sig hsig)

private theorem zs_fd_run_lockstep {fn : Fn} {sig : ZSSig} (hmem : fn ∈ zsFdRunCheckedFns)
    (hsig : sig ∈ zsSigTableLookup zsFdRunOnlySigs fn.name) :
    ZSFnLockstepGoodAny zsFdRunCfg cecFrontDoorReducerModule fn sig :=
  zsFnRelocCheck_anyFuel zs_fd_run_calleeSpec
    (List.all_eq_true.mp (List.all_eq_true.mp zs_fd_runOnly_checked fn hmem) sig hsig)

/-! ## 2. 4-Region Front-Door Placement, `ZSMemRel`, & `fd_setup_layout` Stepping -/

@[expose] public def zsFdPlacement (r0 r2 : BitVec 64) (packLen usable : Nat) : Placement where
  base
    | 0 => r0 | 1 => r2 | 2 => r2 + 64#64 | 3 => r2 + 64#64 + BitVec.ofNat 64 usable | _ => 0#64
  size
    | 0 => packLen | 1 => 64 | 2 => usable | 3 => 200 | _ => 0

private theorem zsFdPlacement_valid {r0 r1 r2 : BitVec 64}
    {packLen hintsLen workCap : Nat}
    (h264 : 264 ≤ workCap)
    (hV3 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement r0 r1 r2 packLen hintsLen workCap)) :
    let usable := ((workCap - 64) / 8) * 8 - 200
    ZSValidPlacement zsFdInitCfg (zsFdPlacement r0 r2 packLen usable) := by
  intro usable
  have hfit0 : r0.toNat + packLen < 2 ^ 64 := hV3.fits 0 (by decide)
  have hfit2 : r2.toNat + workCap < 2 ^ 64 := hV3.fits 2 (by decide)
  have hnn0 : r0 ≠ 0#64 := hV3.nonnull 0 (by decide)
  have hnn2 : r2 ≠ 0#64 := hV3.nonnull 2 (by decide)
  have hal2 : r2.toNat % 8 = 0 := hV3.aligned 2 (by decide) rfl
  have htot3 : packLen + hintsLen + workCap ≤ qbe3MaxBytes := by
    have h := hV3.totalSize
    simp only [zsTotalSize, zsScalar3Cfg, ZSCfg.numRegions, List.length, List.range,
      List.range.loop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      zsCustom3Placement] at h
    omega
  have hpos2 : 0 < r2.toNat := Nat.pos_of_ne_zero fun h => hnn2 (BitVec.eq_of_toNat_eq h)
  have hus_le : usable + 200 ≤ workCap - 64 := by dsimp only [usable]; omega
  have hus_al : usable % 8 = 0 := by dsimp only [usable]; omega
  have hb2 : (r2 + 64#64).toNat = r2.toNat + 64 := by
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hb3 : (r2 + 64#64 + BitVec.ofNat 64 usable).toNat = r2.toNat + 64 + usable := by
    rw [BitVec.toNat_add, hb2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    match r with
    | 0 => exact hnn0
    | 1 => exact hnn2
    | 2 =>
      intro h; have := congrArg BitVec.toNat h
      change (r2 + 64#64).toNat = 0 at this; rw [hb2] at this; omega
    | 3 =>
      intro h; have := congrArg BitVec.toNat h
      change (r2 + 64#64 + BitVec.ofNat 64 usable).toNat = 0 at this; rw [hb3] at this; omega
    | n + 4 => simp [zsFdInitCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr hal
    match r with
    | 0 => cases hal
    | 1 => exact hal2
    | 2 => change (r2 + 64#64).toNat % 8 = 0; rw [hb2]; omega
    | 3 => change (r2 + 64#64 + BitVec.ofNat 64 usable).toNat % 8 = 0; rw [hb3]; omega
    | n + 4 => simp [zsFdInitCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 2 => simp [zsFdInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 1 =>
      simp only [zsFdInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; exact Nat.le_refl 64
    | 3 =>
      simp only [zsFdInitCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; exact Nat.le_refl 200
    | n + 4 => simp [zsFdInitCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr
    match r with
    | 0 => exact hfit0
    | 1 => change r2.toNat + 64 < 2 ^ 64; omega
    | 2 => change (r2 + 64#64).toNat + usable < 2 ^ 64; rw [hb2]; omega
    | 3 => change (r2 + 64#64 + BitVec.ofNat 64 usable).toNat + 200 < 2 ^ 64; rw [hb3]; omega
    | n + 4 => simp [zsFdInitCfg, ZSCfg.numRegions] at hr; omega
  · simp only [zsTotalSize, zsFdInitCfg, ZSCfg.numRegions, List.length, List.range,
      List.range.loop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zsFdPlacement]
    dsimp only [usable] at *; omega
  · intro r₁ hr₁ r₂ hr₂ hne p hp₁ hp₂
    have hadd_tn : ∀ (base : BitVec 64) (off : Nat), base.toNat + off < 2 ^ 64 →
        (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
      intro base off hlt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hin2 : ∀ r, r = 1 ∨ r = 2 ∨ r = 3 →
        inRegion (zsFdPlacement r0 r2 packLen usable) r p →
        inRegion (zsCustom3Placement r0 r1 r2 packLen hintsLen workCap) 2 p := by
      intro r hr hp
      rcases hp with ⟨off, hoff, rfl⟩
      rcases hr with rfl | rfl | rfl
      · change off < 64 at hoff
        exact ⟨off, by change off < workCap; omega, rfl⟩
      · change off < usable at hoff
        refine ⟨64 + off, by change 64 + off < workCap; omega, ?_⟩
        apply BitVec.eq_of_toNat_eq
        change (r2 + 64#64 + BitVec.ofNat 64 off).toNat = (r2 + BitVec.ofNat 64 (64 + off)).toNat
        rw [hadd_tn (r2 + 64#64) off (by rw [hb2]; omega), hb2, hadd_tn r2 (64 + off) (by omega)]
        omega
      · change off < 200 at hoff
        refine ⟨64 + usable + off, by change 64 + usable + off < workCap; omega, ?_⟩
        apply BitVec.eq_of_toNat_eq
        change (r2 + 64#64 + BitVec.ofNat 64 usable + BitVec.ofNat 64 off).toNat =
          (r2 + BitVec.ofNat 64 (64 + usable + off)).toNat
        rw [hadd_tn (r2 + 64#64 + BitVec.ofNat 64 usable) off (by rw [hb3]; omega), hb3,
          hadd_tn r2 (64 + usable + off) (by omega)]
        omega
    have hdisj02 := hV3.disjoint 0 (by decide) 2 (by decide) (by decide) p
    have hsub123 : ∀ (a b : Nat), (a = 1 ∨ a = 2 ∨ a = 3) → (b = 1 ∨ b = 2 ∨ b = 3) → a ≠ b →
        inRegion (zsFdPlacement r0 r2 packLen usable) a p →
        ¬ inRegion (zsFdPlacement r0 r2 packLen usable) b p := by
      intro a b ha hb hab hpa hpb
      rcases hpa with ⟨oa, hoa, hpA⟩
      rcases hpb with ⟨ob, hob, hpB⟩
      have htn := congrArg BitVec.toNat (hpA.symm.trans hpB)
      have htn_r : ∀ r (o : Nat), (r = 1 ∨ r = 2 ∨ r = 3) →
          o < (zsFdPlacement r0 r2 packLen usable).size r →
          ((zsFdPlacement r0 r2 packLen usable).base r + BitVec.ofNat 64 o).toNat =
            r2.toNat + (if r = 1 then 0 else if r = 2 then 64 else 64 + usable) + o := by
        intro r o hr ho
        rcases hr with rfl | rfl | rfl
        · change o < 64 at ho
          change (r2 + BitVec.ofNat 64 o).toNat = r2.toNat + 0 + o
          rw [hadd_tn r2 o (by omega)]; omega
        · change o < usable at ho
          change (r2 + 64#64 + BitVec.ofNat 64 o).toNat = r2.toNat + 64 + o
          rw [hadd_tn (r2 + 64#64) o (by rw [hb2]; omega), hb2]
        · change o < 200 at ho
          change (r2 + 64#64 + BitVec.ofNat 64 usable + BitVec.ofNat 64 o).toNat =
            r2.toNat + (64 + usable) + o
          rw [hadd_tn (r2 + 64#64 + BitVec.ofNat 64 usable) o (by rw [hb3]; omega), hb3]; omega
      rw [htn_r a oa ha hoa, htn_r b ob hb hob] at htn
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals try exact hab rfl
      · change oa < 64 at hoa; change ob < usable at hob
        simp only [Nat.reduceEqDiff, ↓reduceIte] at htn; omega
      · change oa < 64 at hoa; change ob < 200 at hob
        simp only [Nat.reduceEqDiff, ↓reduceIte] at htn; omega
      · change oa < usable at hoa; change ob < 64 at hob
        simp only [Nat.reduceEqDiff, ↓reduceIte] at htn; omega
      · change oa < usable at hoa; change ob < 200 at hob
        simp only [Nat.reduceEqDiff, ↓reduceIte] at htn; omega
      · change oa < 200 at hoa; change ob < 64 at hob
        simp only [Nat.reduceEqDiff, ↓reduceIte] at htn; omega
      · change oa < 200 at hoa; change ob < usable at hob
        simp only [Nat.reduceEqDiff, ↓reduceIte] at htn; omega
    match r₁, r₂ with
    | 0, 1 => exact hdisj02 hp₁ (hin2 1 (Or.inl rfl) hp₂)
    | 0, 2 => exact hdisj02 hp₁ (hin2 2 (Or.inr (Or.inl rfl)) hp₂)
    | 0, 3 => exact hdisj02 hp₁ (hin2 3 (Or.inr (Or.inr rfl)) hp₂)
    | 1, 0 => exact hdisj02 hp₂ (hin2 1 (Or.inl rfl) hp₁)
    | 2, 0 => exact hdisj02 hp₂ (hin2 2 (Or.inr (Or.inl rfl)) hp₁)
    | 3, 0 => exact hdisj02 hp₂ (hin2 3 (Or.inr (Or.inr rfl)) hp₁)
    | 1, 2 => exact hsub123 1 2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) hp₁ hp₂
    | 1, 3 => exact hsub123 1 3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) hp₁ hp₂
    | 2, 1 => exact hsub123 2 1 (Or.inr (Or.inl rfl)) (Or.inl rfl) (by decide) hp₁ hp₂
    | 2, 3 => exact hsub123 2 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) hp₁ hp₂
    | 3, 1 => exact hsub123 3 1 (Or.inr (Or.inr rfl)) (Or.inl rfl) (by decide) hp₁ hp₂
    | 3, 2 => exact hsub123 3 2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by decide) hp₁ hp₂
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hne rfl)
    | _ + 4, _ => simp [zsFdInitCfg, ZSCfg.numRegions] at hr₁; omega
    | _, _ + 4 => simp [zsFdInitCfg, ZSCfg.numRegions] at hr₂; omega

private theorem zsFdValid_run_of_init {ρ : Placement}
    (hV : ZSValidPlacement zsFdInitCfg ρ) : ZSValidPlacement zsFdRunCfg ρ := by
  refine ⟨hV.nonnull, fun r hr hal => hV.aligned r hr ?_, fun r hr sd hsd => ?_,
    hV.fits, hV.totalSize, hV.disjoint⟩
  · match r with
    | 0 => cases hal
    | 1 | 2 | 3 => rfl
    | _ + 4 => simp [zsFdRunCfg, ZSCfg.numRegions] at hr; omega
  · match r with
    | 0 | 2 => simp [zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 1 =>
      simp only [zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; exact hV.structSize 1 (by decide) zsFdDescStruct rfl
    | 3 =>
      simp only [zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; exact hV.structSize 3 (by decide) zsFdInitCtxStruct rfl
    | _ + 4 => simp [zsFdRunCfg, ZSCfg.numRegions] at hr; omega

private theorem zsFdGoodPair_run_of_init {ρ₁ ρ₂ : Placement}
    (hg : ZSGoodPair zsFdInitCfg ρ₁ ρ₂) : ZSGoodPair zsFdRunCfg ρ₁ ρ₂ :=
  ⟨zsFdValid_run_of_init hg.valid₁, zsFdValid_run_of_init hg.valid₂, hg.sameSize,
    hg.shift_coh₁, hg.shift_coh₂, hg.null_disj⟩

@[expose] public def zsFdZeroCtxState : FdCtxState where
  aig0_ptr := 0#64; aig0_len := 0#64; pos0 := 0#64
  aig1_ptr := 0#64; aig1_len := 0#64; pos1 := 0#64
  rmap_ptr := 0#64; rmap_len := 0#64; work_ptr := 0#64; work_cap := 0#64; cec2_len := 0#64
  pi_val := 0#64; remap1_latch := 0#64; lnxt0 := 0#64; out0 := 0#64; lnxt1 := 0#64; out1 := 0#64
  M0 := 0#32; I0 := 0#32; L0 := 0#32; O0 := 0#32; A0 := 0#32
  M1 := 0#32; I1 := 0#32; L1 := 0#32; O1 := 0#32; A1 := 0#32
  n_free := 0#32; n_mapped := 0#32; n_pi_const := 0#32
  n_pi_m := 0#32; n_gates_m := 0#32; n_out_m := 0#32

public theorem zs_fdZeroCtx_toBytes :
    (toFdCtx zsFdZeroCtxState).toBytes = List.replicate 200 0 := by
  t_kernel_rfl

@[expose] public def zsFdDescOfRel (ρ : Placement) (l0 l1 l2 wCap : BitVec 64) :
    CecPairDescState where
  aig0_ptr := ρ.base 0 + 32#64
  aig0_len := l0
  aig1_ptr := ρ.base 0 + 32#64 + l0
  aig1_len := l1
  rmap_ptr := ρ.base 0 + 32#64 + l0 + l1
  rmap_len := l2
  work_ptr := ρ.base 2
  work_cap := wCap

@[expose] public def zsFdInitCtxOfRel (ρ : Placement) (l0 l1 l2 wCap : BitVec 64) : FdCtxState :=
  { zsFdZeroCtxState with
    aig0_ptr := ρ.base 0 + 32#64
    aig0_len := l0
    aig1_ptr := ρ.base 0 + 32#64 + l0
    aig1_len := l1
    rmap_ptr := ρ.base 0 + 32#64 + l0 + l1
    rmap_len := l2
    work_ptr := ρ.base 2
    work_cap := wCap }

@[expose] public def zsFdPostInitState (ρ : Placement) (l0 l1 l2 wCap : BitVec 64)
    (hdr0 hdr1 : AigerHdr) (pos0 pos1 : Nat) (rm : RMap) : FdCtxState :=
  let nPi := hdr0.I + hdr0.L + rm.nFree
  let nG := hdr0.A + hdr1.A
  let nO := if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm
  let cec2Len := 20 + 8 * nG + 8 * nO
  let off := align8Nat cec2Len
  let szPi := align8Nat (4 * hdr0.I)
  let szR1 := align8Nat (4 * hdr1.L)
  let szL0 := align8Nat (4 * hdr0.L)
  let szO0 := align8Nat (4 * hdr0.O)
  let p0 := ρ.base 2 + BitVec.ofNat 64 off
  let p1 := p0 + BitVec.ofNat 64 szPi
  let p2 := p1 + BitVec.ofNat 64 szR1
  let p3 := p2 + BitVec.ofNat 64 szL0
  let p4 := p3 + BitVec.ofNat 64 szO0
  let p5 := p4 + BitVec.ofNat 64 szR1
  { zsFdInitCtxOfRel ρ l0 l1 l2 wCap with
    pos0 := BitVec.ofNat 64 pos0, pos1 := BitVec.ofNat 64 pos1,
    M0 := BitVec.ofNat 32 hdr0.M, I0 := BitVec.ofNat 32 hdr0.I,
    L0 := BitVec.ofNat 32 hdr0.L, O0 := BitVec.ofNat 32 hdr0.O, A0 := BitVec.ofNat 32 hdr0.A,
    M1 := BitVec.ofNat 32 hdr1.M, I1 := BitVec.ofNat 32 hdr1.I,
    L1 := BitVec.ofNat 32 hdr1.L, O1 := BitVec.ofNat 32 hdr1.O, A1 := BitVec.ofNat 32 hdr1.A,
    n_free := BitVec.ofNat 32 rm.nFree, n_mapped := BitVec.ofNat 32 (fdNMapped rm),
    n_pi_const := BitVec.ofNat 32 rm.piConsts.length,
    n_pi_m := BitVec.ofNat 32 nPi, n_gates_m := BitVec.ofNat 32 nG,
    n_out_m := BitVec.ofNat 32 nO, cec2_len := BitVec.ofNat 64 cec2Len,
    pi_val := p0, remap1_latch := p1, lnxt0 := p2, out0 := p3, lnxt1 := p4, out1 := p5 }

private theorem zs_fd_setup_layout_step {Γ : Env} {cx : BitVec 64} {s : FdCtxState}
    {usable : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hUs : s.work_ptr.toNat + usable = cx.toNat)
    (hI0 : s.I0.toNat ≤ fdAigerMaxMNat) (hL0 : s.L0.toNat ≤ fdAigerMaxMNat)
    (hA0 : s.A0.toNat ≤ fdAigerMaxMNat) (hL1 : s.L1.toNat ≤ fdAigerMaxMNat)
    (hA1 : s.A1.toNat ≤ fdAigerMaxMNat) (hO0 : s.O0.toNat ≤ fdCecMaxOutNat)
    (hFr : s.n_free.toNat ≤ s.L1.toNat)
    (hm : (fdCtxMem cx s ⋆ R) m)
    (hQ :
      let nPi := s.I0.toNat + s.L0.toNat + s.n_free.toNat
      let nG := s.A0.toNat + s.A1.toNat
      let nO := if s.O0.toNat + s.n_mapped.toNat = 0 then 1 else s.O0.toNat + s.n_mapped.toNat
      let cec2Len := 20 + 8 * nG + 8 * nO
      let off := align8Nat cec2Len
      let szPi := align8Nat (4 * s.I0.toNat)
      let szR1 := align8Nat (4 * s.L1.toNat)
      let szL0 := align8Nat (4 * s.L0.toNat)
      let szO0 := align8Nat (4 * s.O0.toNat)
      let need := off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
      let ok := decide (nO ≤ fdCecMaxOutNat ∧ nPi + 1 + nG < fdCecMaxNodesNat ∧ need ≤ usable)
      let p0 := s.work_ptr + BitVec.ofNat 64 off
      let p1 := p0 + BitVec.ofNat 64 szPi
      let p2 := p1 + BitVec.ofNat 64 szR1
      let p3 := p2 + BitVec.ofNat 64 szL0
      let p4 := p3 + BitVec.ofNat 64 szO0
      let p5 := p4 + BitVec.ofNat 64 szR1
      let s' : FdCtxState := { s with
        n_pi_m := BitVec.ofNat 32 nPi, n_gates_m := BitVec.ofNat 32 nG,
        n_out_m := BitVec.ofNat 32 nO, cec2_len := BitVec.ofNat 64 cec2Len,
        pi_val := p0, remap1_latch := p1, lnxt0 := p2, out0 := p3, lnxt1 := p4, out1 := p5 }
      (ok = false → Q (false, ()) m) ∧
      (ok = true → ∀ m', (fdCtxMem cx s' ⋆ R) m' → Q (true, ()) m')) :
    Func.wp Γ fd_setup_layout_body (cx, ()) m Q X := by
  have hmA : (Eq ((toFdCtx s).At cx) ⋆ R) m := by rwa [fdCtxMem_eq_At] at hm
  unfold fdAigerMaxMNat fdCecMaxOutNat fdCecMaxNodesNat at *
  have hcx_ge : ¬ cx < s.work_ptr := by rw [BitVec.lt_def]; omega
  have hdiff : (cx - s.work_ptr).toNat = usable := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]; omega
  have hsum2 : ∀ a b : BitVec 32, a.toNat + b.toNat < 2 ^ 64 →
      (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
    intro a b hlt
    rw [BitVec.toNat_add, bv64_setWidth32_toNat, bv64_setWidth32_toNat, Nat.mod_eq_of_lt hlt]
  have hsum3 : ∀ a b c : BitVec 32, a.toNat + b.toNat + c.toNat < 2 ^ 64 →
      (BitVec.setWidth 64 a + BitVec.setWidth 64 b + BitVec.setWidth 64 c).toNat =
        a.toNat + b.toNat + c.toNat := by
    intro a b c hlt
    rw [BitVec.toNat_add, hsum2 a b (by omega), bv64_setWidth32_toNat, Nat.mod_eq_of_lt hlt]
  have hal8 : ∀ n : Nat, n + 7 < 2 ^ 64 →
      ((BitVec.ofNat 64 n + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
        BitVec.ofNat 64 (align8Nat n) := by
    intro n hn; apply BitVec.eq_of_toNat_eq
    have h1 := align8_bv64_mask (BitVec.ofNat 64 n + 7#64)
    have hadd : (BitVec.ofNat 64 n + 7#64).toNat = n + 7 := by wnf; omega
    rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hadd, BitVec.toNat_ofNat]
    unfold align8Nat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h4 : ∀ v : BitVec 32, v.toNat ≤ 67108862 →
      ((4#64 * BitVec.setWidth 64 v + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
        BitVec.ofNat 64 (align8Nat (4 * v.toNat)) := by
    intro v hv
    have heq : 4#64 * BitVec.setWidth 64 v = BitVec.ofNat 64 (4 * v.toNat) := by
      apply BitVec.eq_of_toNat_eq; wnf; omega
    rw [heq]; exact hal8 _ (by omega)
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [i64])
        (fun (nO64, ()) m1 =>
          m1 = m ∧
          nO64.toNat = (if s.O0.toNat + s.n_mapped.toNat = 0 then 1
                        else s.O0.toNat + s.n_mapped.toNat))
        ?_ (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hZ : s.O0.toNat + s.n_mapped.toNat = 0 := by
                  have h0 := congrArg BitVec.toNat ‹_›
                  rwa [hsum2 _ _ (by omega)] at h0
                simp only [hZ, ↓reduceIte]; exact ⟨trivial, rfl⟩
            · ftactic =>
                have hNz : s.O0.toNat + s.n_mapped.toNat ≠ 0 := fun hz =>
                  ‹¬ BitVec.setWidth 64 s.O0 + BitVec.setWidth 64 s.n_mapped = 0#64›
                    (BitVec.eq_of_toNat_eq ((hsum2 _ _ (by omega)).trans hz))
                simp only [hNz, ↓reduceIte]; exact ⟨trivial, hsum2 _ _ (by omega)⟩)
      rintro _ ⟨nO64, ⟨⟩⟩ m1 ⟨rfl, hnO⟩
      have hcec : nO64.toNat ≤ 65536 →
          20#64 + 8#64 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) + 8#64 * nO64 =
            BitVec.ofNat 64 (20 + 8 * (s.A0.toNat + s.A1.toNat) + 8 * nO64.toNat) := fun hOle => by
        apply BitVec.eq_of_toNat_eq; wnf; omega
      have h1nat : BitVec.toNat (1 : BitVec 64) = 1 := rfl
      have hlit : (20 : BitVec 64) = 20#64 ∧ (8 : BitVec 64) = 8#64 ∧ (4 : BitVec 64) = 4#64 ∧
          (7 : BitVec 64) = 7#64 ∧ (18446744073709551608 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 :=
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hQ.1 (by simp only [decide_eq_false_iff_not]; omega)
        · ftactic =>
            rename_i hc
            rw [h1nat] at hc
            exact hQ.1 (by simp only [decide_eq_false_iff_not]; omega)
        · ftactic =>
            rename_i hc
            have hO_le' : nO64.toNat ≤ 65536 := by omega
            rw [hlit.1, hlit.2.1, hlit.2.2.1, hlit.2.2.2.1, hlit.2.2.2.2,
              hcec hO_le', hal8 _ (by omega), h4 s.I0 (by omega), h4 s.L1 (by omega),
              h4 s.L0 (by omega), h4 s.O0 (by omega)] at hc
            simp only [BitVec.toNat_ofNat] at hc
            unfold align8Nat at hc
            exact hQ.1 (by simp only [decide_eq_false_iff_not]; unfold align8Nat; omega)
        · ftactic =>
            rename_i m' hm'
            have hO_le' : nO64.toNat ≤ 65536 := by omega
            have hN_lt' : s.I0.toNat + s.L0.toNat + s.n_free.toNat + 1 +
                (s.A0.toNat + s.A1.toNat) < 67108864 := by
              have hN : ¬ 67108864 % 2 ^ 64 ≤
                  (s.I0.toNat + s.L0.toNat + s.n_free.toNat + BitVec.toNat (1 : BitVec 64) +
                    (s.A0.toNat + s.A1.toNat)) % 2 ^ 64 := by assumption
              rw [h1nat] at hN; omega
            have hneed : ¬ (2 ^ 64 - s.work_ptr.toNat + cx.toNat) % 2 ^ 64 <
                ((20 + 8 * (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) + 8 * nO64 + 7 &&&
                    (18446744073709551608 : BitVec 64)).toNat +
                  (4 * BitVec.setWidth 64 s.I0 + 7 &&& (18446744073709551608 : BitVec 64)).toNat +
                  (4 * BitVec.setWidth 64 s.L1 + 7 &&& (18446744073709551608 : BitVec 64)).toNat +
                  (4 * BitVec.setWidth 64 s.L0 + 7 &&& (18446744073709551608 : BitVec 64)).toNat +
                  (4 * BitVec.setWidth 64 s.O0 + 7 &&& (18446744073709551608 : BitVec 64)).toNat +
                  (4 * BitVec.setWidth 64 s.L1 + 7 &&& (18446744073709551608 : BitVec 64)).toNat +
                  (4 * BitVec.setWidth 64 s.O0 + 7 &&& (18446744073709551608 : BitVec 64)).toNat) %
                  2 ^ 64 := by assumption
            rw [hlit.1, hlit.2.1, hlit.2.2.1, hlit.2.2.2.1, hlit.2.2.2.2,
              hcec hO_le', hal8 _ (by omega), h4 s.I0 (by omega), h4 s.L1 (by omega),
              h4 s.L0 (by omega), h4 s.O0 (by omega)] at hneed
            simp only [BitVec.toNat_ofNat] at hneed
            refine hQ.2 (by
              rw [decide_eq_true_iff]; unfold align8Nat at hneed ⊢
              refine ⟨by omega, by omega, by omega⟩) m' ?_
            rw [fdCtxMem_eq_At]
            have h1 : BitVec.setWidth 32 (BitVec.setWidth 64 s.I0 + BitVec.setWidth 64 s.L0 +
                BitVec.setWidth 64 s.n_free) =
                BitVec.ofNat 32 (s.I0.toNat + s.L0.toNat + s.n_free.toNat) := by
              apply BitVec.eq_of_toNat_eq; wnf; omega
            have h2 : BitVec.setWidth 32 (BitVec.setWidth 64 s.A0 + BitVec.setWidth 64 s.A1) =
                BitVec.ofNat 32 (s.A0.toNat + s.A1.toNat) := by
              apply BitVec.eq_of_toNat_eq; wnf; omega
            have h3 : BitVec.setWidth 32 nO64 =
                BitVec.ofNat 32 (if s.O0.toNat + s.n_mapped.toNat = 0 then 1
                  else s.O0.toNat + s.n_mapped.toNat) := by
              apply BitVec.eq_of_toNat_eq; wnf; omega
            rw [h1, h2, h3, hcec hO_le', hnO, hal8 _ (by omega), h4 s.I0 (by omega),
              h4 s.L1 (by omega), h4 s.L0 (by omega), h4 s.O0 (by omega)] at hm'
            simpa only [toFdCtx, FdCtx.set_n_pi_m, FdCtx.set_n_gates_m,
              FdCtx.set_n_out_m, FdCtx.set_cec2_len, FdCtx.set_pi_val,
              FdCtx.set_remap1_latch, FdCtx.set_lnxt0, FdCtx.set_out0,
              FdCtx.set_lnxt1, FdCtx.set_out1] using hm'

/-! ## 3. Reducer Helpers & 4-Region `ZSMemRel` Builders -/

public theorem zs_fd_call_orRun {Γ : Env} {M : Module} (hnd : M.namesNodup)
    {fn : Fn} (hfn : fn ∈ M.fns) {f : Nat} {xs : Tup Val fn.as} {m m' : Mem 64}
    {r : Tup Val fn.rs} (hrun : interpFn M f fn xs m = .ok r m')
    {Q : Post fn.rs} {X : XPost} (hQ : Q r m') :
    Env.ofModule M (Γ.orRun M) fn.name fn.as fn.rs xs m Q X :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem hfn),
   Or.inr ⟨fn.body, f, .ok r m', lookupFn_of_mem hnd hfn, hrun,
     (fun h => by cases h), hQ⟩⟩

private abbrev zsFdModEnv : Env := Env.ofModule cecFrontDoorReducerModule fdReducerEnv

public theorem zs_fdReducer_mem_of_getElem? (i : Nat) {fn : Fn}
    (hi : cecFrontDoorReducerModule.fns[i]? = some fn) :
    fn ∈ cecFrontDoorReducerModule.fns :=
  List.mem_of_getElem? hi

public theorem zs_fdReducer_has_at (i : Nat) (e : SpecEntry)
    (hi : fdReducerSpecs[i]? = some e := by rfl)
    {fn : Fn} (hfn : fn ∈ cecFrontDoorReducerModule.fns)
    (hnm : fn.name = e.name := by rfl) (has : fn.as = e.as := by rfl)
    (hrs : fn.rs = e.rs := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by intro _ _ _ _ h; exact h) :
    (Env.ofModule cecFrontDoorReducerModule fdReducerEnv).Has e.name e.spec := by
  intro xs m Q X hsp
  have hnd : (fdReducerSpecs.map SpecEntry.name).Nodup := by decide
  refine ⟨List.mem_append_left _ ?_,
    LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine.fdEnv_row_at hnd i e hi hno xs m Q X hsp⟩
  have hsig : (e.name, e.as, e.rs) = fn.sig := by
    unfold Fn.sig; rw [hnm, has, hrs]
  rw [hsig]; exact List.mem_map_of_mem hfn

private abbrev zsFnFdParseHdr : Fn :=
  ⟨"fd_parse_aig_hdr", [i64, i32], [.bool], fd_parse_aig_hdr_body⟩
private abbrev zsFnFdScanRmap : Fn :=
  ⟨"fd_scan_rmap", [i64], [.bool], fd_scan_rmap_body⟩
private abbrev zsFnFdSetupLayout : Fn :=
  ⟨"fd_setup_layout", [i64], [.bool], fd_setup_layout_body⟩
private abbrev zsFnFdFillTables : Fn :=
  ⟨"fd_fill_tables", [i64], [], fd_fill_tables_body⟩
private abbrev zsFnFdParseLatches : Fn :=
  ⟨"fd_parse_latches", [i64, i32], [.bool], fd_parse_latches_body⟩
private abbrev zsFnFdParseOuts : Fn :=
  ⟨"fd_parse_outs", [i64, i32], [.bool], fd_parse_outs_body⟩
private abbrev zsFnFdEmitAnds : Fn :=
  ⟨"fd_emit_ands", [i64, i32], [.bool], fd_emit_ands_body⟩
private abbrev zsFnFdEmitPo : Fn :=
  ⟨"fd_emit_po_pairs", [i64], [], fd_emit_po_pairs_body⟩
private abbrev zsFnFdEmitLatch : Fn :=
  ⟨"fd_emit_latch_pairs", [i64], [], fd_emit_latch_pairs_body⟩
private abbrev zsFnFdInitCtx : Fn :=
  ⟨"fd_init_ctx", [i64], [i64], fd_init_ctx_body⟩

public theorem zs_fdReducer_wp_term (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {fn : Fn} (hfn : fn ∈ cecFrontDoorReducerModule.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule fdReducerEnv)
      fn.body xs m Q (fun _ _ _ _ => False)) :
    ∃ f r m', interpFn cecFrontDoorReducerModule f fn xs m = .ok r m' ∧ Q r m' := by
  haveI : ModuleNoStackAlloc cecFrontDoorReducerModule :=
    ModuleNoStackAlloc.of_opsDet zs_fdReducer_opsDet
  exact interpFn_terminates_of_wp hMod rfl hfn hwp

private theorem zs_fd_bytesOf_u64_eq_at {xs ys : List (BitVec 64)}
    (hlen : xs.length = ys.length) {o : Nat} (ho : o < 8 * xs.length)
    (heq : xs[o / 8]'(by omega) = ys[o / 8]'(by omega)) :
    (bytesOf (t := i64) xs)[o]'(by rw [bytesOf_length]; change o < 8 * xs.length; omega) =
      (bytesOf (t := i64) ys)[o]'(by rw [bytesOf_length]; change o < 8 * ys.length; omega) := by
  have hb8 : i64.bytes = 8 := by decide
  have h1 : ∀ (zs : List (BitVec 64)) (k : Nat) (hk : k < 8 * zs.length),
      (bytesOf (t := i64) zs)[k]'(by rw [bytesOf_length]; change k < 8 * zs.length; omega) =
        (Int.toBytes 8 ((toBits i64 (zs[k / 8]'(by omega))).setWidth 64).toInt)[k % 8]'(by
          rw [Int.toBytes_length]; omega) := by
    intro zs
    induction zs with
    | nil => intro k hk; simp at hk
    | cons z tl ih =>
      intro k hk
      have hhd : (Int.toBytes i64.bytes ((toBits i64 z).setWidth (8 * i64.bytes)).toInt).length =
          8 := by rw [Int.toBytes_length, hb8]
      have hcons : bytesOf (t := i64) (z :: tl) =
          Int.toBytes i64.bytes ((toBits i64 z).setWidth (8 * i64.bytes)).toInt ++
            bytesOf (t := i64) tl := rfl
      by_cases hlt : k < 8
      · simp only [hcons]
        rw [List.getElem_append_left (by omega)]
        have hq : k / 8 = 0 := Nat.div_eq_of_lt hlt
        have hr : k % 8 = k := Nat.mod_eq_of_lt hlt
        simp only [hq, hr, List.getElem_cons_zero, hb8]
        rfl
      · simp only [hcons]
        rw [List.getElem_append_right (by omega)]
        have hsub : k - (Int.toBytes i64.bytes
            ((toBits i64 z).setWidth (8 * i64.bytes)).toInt).length = k - 8 := by omega
        have hq : k / 8 = (k - 8) / 8 + 1 := by omega
        have hr : k % 8 = (k - 8) % 8 := by omega
        simp only [hsub, hq, hr, List.getElem_cons_succ]
        exact ih (k - 8) (by simp at hk; omega)
  rw [h1 xs o ho, h1 ys o (by omega), heq]

private theorem zs_fd_toPairDesc_toBytes_eq (d : CecPairDescState) :
    (toPairDesc d).toBytes = bytesOf (t := i64) d.u64s := by
  have hb8 : i64.bytes = 8 := by decide
  simp only [CecPairDescState.u64s, bytesOf, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, FC.RegionBytes.toInt_i64_setWidth, hb8, CecPairDesc.toBytes,
    toPairDesc, List.append_assoc]

private theorem zs_fd_toFdCtx_toBytes_eq (s : FdCtxState) :
    (toFdCtx s).toBytes = bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s := by
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  simp only [FdCtxState.u64s, FdCtxState.u32s, bytesOf, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, FC.RegionBytes.toInt_i64_setWidth, FC.RegionBytes.toInt_i32_setWidth,
    hb8, hb4, FdCtx.toBytes, toFdCtx, List.append_assoc]

private theorem zs_fd_desc_scalarBytes {ρ₁ ρ₂ : Placement} {l0 l1 l2 wCap : BitVec 64}
    {o : Nat} (ho : o < 64) (hsc : zsFdDescStruct.isScalarByte o = true) :
    (toPairDesc (zsFdDescOfRel ρ₁ l0 l1 l2 wCap)).toBytes[o]'(by
        rw [CecPairDesc.toBytes_length]; exact ho) =
      (toPairDesc (zsFdDescOfRel ρ₂ l0 l1 l2 wCap)).toBytes[o]'(by
        rw [CecPairDesc.toBytes_length]; exact ho) := by
  have hq : o / 8 = 1 ∨ o / 8 = 3 ∨ o / 8 = 5 ∨ o / 8 = 7 := by
    have hall : ((List.range 64).all fun k =>
        !zsFdDescStruct.isScalarByte k ||
          decide (k / 8 = 1 ∨ k / 8 = 3 ∨ k / 8 = 5 ∨ k / 8 = 7)) = true := by t_kernel_rfl
    have h1 := List.all_eq_true.mp hall o (List.mem_range.mpr ho)
    rw [hsc] at h1
    simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq] using h1
  simp only [zs_fd_toPairDesc_toBytes_eq]
  apply zs_fd_bytesOf_u64_eq_at (by simp) (by simpa using ho)
  rcases hq with h | h | h | h <;> simp [h, CecPairDescState.u64s, zsFdDescOfRel]

private theorem zs_fd_ctx_scalarBytes {sd : ZSStructDesc} {s₁ s₂ : FdCtxState}
    (hsd : sd = zsFdInitCtxStruct ∨ sd = zsFdRunCtxStruct)
    (hu32 : s₁.u32s = s₂.u32s)
    (hu64 : ∀ q (hq : q < 17), sd.isPureScalarSlot q = true →
      s₁.u64s[q]'(by rw [fdCtxState_u64s_len]; exact hq) =
      s₂.u64s[q]'(by rw [fdCtxState_u64s_len]; exact hq))
    {o : Nat} (ho : o < 200) (hsc : sd.isScalarByte o = true) :
    (toFdCtx s₁).toBytes[o]'(by rw [toFdCtx_toBytes_len]; exact ho) =
      (toFdCtx s₂).toBytes[o]'(by rw [toFdCtx_toBytes_len]; exact ho) := by
  simp only [zs_fd_toFdCtx_toBytes_eq]
  have hl1 : (bytesOf (t := i64) s₁.u64s).length = 136 := by
    rw [bytesOf_length, fdCtxState_u64s_len]; decide
  have hl2 : (bytesOf (t := i64) s₂.u64s).length = 136 := by
    rw [bytesOf_length, fdCtxState_u64s_len]; decide
  by_cases h136 : o < 136
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    have hps : sd.isPureScalarSlot (o / 8) = true := by
      have hall : ∀ d : ZSStructDesc, d = zsFdInitCtxStruct ∨ d = zsFdRunCtxStruct →
          ((List.range 136).all fun k =>
            !d.isScalarByte k || d.isPureScalarSlot (k / 8)) = true := by
        intro d hd; rcases hd with rfl | rfl <;> t_kernel_rfl
      have h1 := List.all_eq_true.mp (hall sd hsd) o (List.mem_range.mpr h136)
      rw [hsc] at h1; simpa only [Bool.not_true, Bool.false_or] using h1
    exact zs_fd_bytesOf_u64_eq_at (by simp) (by simpa using h136) (hu64 (o / 8) (by omega) hps)
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [hl1, hl2, hu32]

private theorem zs_fd_load_ctx_u64 {cx : BitVec 64} {s : FdCtxState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 17) (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + BitVec.ofNat 64 (8 * i)) =
      some (s.u64s[i]'(by rw [fdCtxState_u64s_len]; exact hi)) := by
  unfold fdCtxMem at hm
  have hm' : (array64 cx s.u64s ⋆ (array (t := i32) (cx + 136#64) s.u32s ⋆ R)) m := by fperm hm
  exact loadVal_array64 (by rw [fdCtxState_u64s_len]; exact hi) hm'

private theorem zs_fd_ptr_rel_of_off {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    (hr : r < cfg.numRegions) (off : BitVec 64) :
    ZSValRel cfg ρ₁ ρ₂ (ZSRKind.ofCellKind (.ptr r false)) i64
      (ρ₁.base r + off) (ρ₂.base r + off) := by
  refine ⟨hr, ?_⟩
  unfold Placement.delta
  rw [BitVec.add_comm (ρ₁.base r) off, BitVec.add_assoc,
    BitVec.add_comm (ρ₁.base r), BitVec.sub_add_cancel, BitVec.add_comm]

private theorem zs_fdDesc_slotKind_ne_scal {q : Nat}
    (h : zsFdDescStruct.slotKind q ≠ .scal) : q = 0 ∨ q = 2 ∨ q = 4 ∨ q = 6 := by
  apply Decidable.byContradiction
  intro hc; apply h
  have h0 : q ≠ 0 := fun e => hc (Or.inl e)
  have h2 : q ≠ 2 := fun e => hc (Or.inr (Or.inl e))
  have h4 : q ≠ 4 := fun e => hc (Or.inr (Or.inr (Or.inl e)))
  have h6 : q ≠ 6 := fun e => hc (Or.inr (Or.inr (Or.inr e)))
  simp only [ZSStructDesc.slotKind, zsFdDescStruct, Trie.find?_insert_ne _ _ h6,
    Trie.find?_insert_ne _ _ h4, Trie.find?_insert_ne _ _ h2,
    Trie.find?_insert_ne _ _ h0, Trie.find?_empty, Option.getD_none, ite_self]

private theorem zs_fdInitCtx_slotKind_lt17 {q : Nat}
    (h : zsFdInitCtxStruct.slotKind q ≠ .scal) : q < 17 := by
  apply Decidable.byContradiction; intro hge; apply h
  simp only [ZSStructDesc.slotKind, zsFdInitCtxStruct,
    Trie.find?_insert_ne _ _ (show q ≠ 8 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 6 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 3 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 0 by omega),
    Trie.find?_empty, Option.getD_none, ite_self]

private theorem zs_fdRunCtx_slotKind_lt17 {q : Nat}
    (h : zsFdRunCtxStruct.slotKind q ≠ .scal) : q < 17 := by
  apply Decidable.byContradiction; intro hge; apply h
  simp only [ZSStructDesc.slotKind, zsFdRunCtxStruct,
    Trie.find?_insert_ne _ _ (show q ≠ 16 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 15 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 14 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 13 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 12 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 11 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 8 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 6 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 3 by omega),
    Trie.find?_insert_ne _ _ (show q ≠ 0 by omega),
    Trie.find?_empty, Option.getD_none, ite_self]

private theorem zs_fd_disj_at {cfg : ZSCfg} {ρ : Placement} (hV : ZSValidPlacement cfg ρ)
    {r₁ r₂ : RegionId} (hr₁ : r₁ < cfg.numRegions) (hr₂ : r₂ < cfg.numRegions) (hne : r₁ ≠ r₂)
    {l₁ l₂ : List UInt8} (hl₁ : l₁.length = ρ.size r₁) (hl₂ : l₂.length = ρ.size r₂) :
    (l₁.At (ρ.base r₁)).inter (l₂.At (ρ.base r₂)) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at ha
  rcases ha with ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
  exact hV.disjoint r₁ hr₁ r₂ hr₂ hne a ⟨i, hl₁ ▸ hi, h1⟩ ⟨j, hl₂ ▸ hj, h2⟩

private theorem zs_fd_inter_union_l {a b c : Mem 64}
    (hac : a.inter c = ∅) (hbc : b.inter c = ∅) : (a.union b).inter c = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hac hbc ⊢
  intro x hx
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff] at hx
  rcases hx with ⟨ha | hb, hc⟩
  · exact hac x (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, hc⟩)
  · exact hbc x (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hb, hc⟩)

private theorem zs_fd_union_get?_disj {x y : Mem 64} (hxy : x.inter y = ∅) (a : BitVec 64) :
    (x.union y).get? a = match x.get? a with | some v => some v | none => y.get? a := by
  simp only [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  cases hx : x[a]? with
  | none => simp
  | some v =>
    have ha : a ∈ x := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hx]; rfl)
    have hna : a ∉ y := fun hy => by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hxy
      exact hxy a (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, hy⟩)
    simp [ExtHashMap.getElem?_eq_none hna]

private theorem zs_fd_sep4_get?_iff {p0 p1 p2 p3 : BitVec 64} {l0 l1 l2 l3 : List UInt8}
    {m : Mem 64}
    (h0 : p0.toNat + l0.length < 2 ^ 64) (h1 : p1.toNat + l1.length < 2 ^ 64)
    (h2 : p2.toNat + l2.length < 2 ^ 64) (h3 : p3.toNat + l3.length < 2 ^ 64)
    (hm : (bytes p0 l0 ⋆ bytes p1 l1 ⋆ bytes p2 l2 ⋆ bytes p3 l3) m) :
    (∀ a, (m.get? a).isSome = true →
      (∃ i < l0.length, a = p0 + BitVec.ofNat 64 i) ∨
      (∃ i < l1.length, a = p1 + BitVec.ofNat 64 i) ∨
      (∃ i < l2.length, a = p2 + BitVec.ofNat 64 i) ∨
      (∃ i < l3.length, a = p3 + BitVec.ofNat 64 i)) ∧
    (∀ i (hi : i < l0.length), m.get? (p0 + BitVec.ofNat 64 i) = some (l0[i]'hi)) ∧
    (∀ i (hi : i < l1.length), m.get? (p1 + BitVec.ofNat 64 i) = some (l1[i]'hi)) ∧
    (∀ i (hi : i < l2.length), m.get? (p2 + BitVec.ofNat 64 i) = some (l2[i]'hi)) ∧
    (∀ i (hi : i < l3.length), m.get? (p3 + BitVec.ofNat 64 i) = some (l3[i]'hi)) := by
  rcases sep_iff.mp hm with ⟨m012, m3, hu3, hd3, hm012, hm3⟩
  subst hu3; dsimp only [bytes] at hm3; subst hm3
  obtain ⟨hd012, hg0, hg1, hg2⟩ := zs_sep3_get?_iff h0 h1 h2 hm012
  refine ⟨fun a ha => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hmem : a ∈ m012.union (l3.At p3) :=
      ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa [ExtHashMap.get?_eq_getElem?] using ha)
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hmem
    rcases hmem with h12 | h3'
    · rcases hd012 a (by
          rw [ExtHashMap.get?_eq_getElem?]
          exact ExtHashMap.mem_iff_isSome_getElem?.mp h12) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ((mem_At_iff l3 p3 a).mp h3')))
  · rw [zs_fd_union_get?_disj hd3, hg0 i hi]
  · rw [zs_fd_union_get?_disj hd3, hg1 i hi]
  · rw [zs_fd_union_get?_disj hd3, hg2 i hi]
  · have hnone : m012.get? (p3 + BitVec.ofNat 64 i) = none := by
      rw [ExtHashMap.get?_eq_getElem?]
      apply ExtHashMap.getElem?_eq_none; intro hm'
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd3
      exact hd3 _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨hm', (mem_At_iff l3 p3 _).mpr ⟨i, hi, rfl⟩⟩)
    rw [zs_fd_union_get?_disj hd3, hnone,
      get?_At_idx l3 p3 i (by omega) (by omega), List.getElem?_eq_getElem hi]

private theorem zs_fd_mk_sep4 {cfg : ZSCfg} {ρ : Placement} (hV : ZSValidPlacement cfg ρ)
    (hnum : 4 ≤ cfg.numRegions) {l0 l1 l2 l3 : List UInt8}
    (hl0 : l0.length = ρ.size 0) (hl1 : l1.length = ρ.size 1)
    (hl2 : l2.length = ρ.size 2) (hl3 : l3.length = ρ.size 3) :
    ∃ m : Mem 64,
      (bytes (ρ.base 0) l0 ⋆ bytes (ρ.base 1) l1 ⋆
        bytes (ρ.base 2) l2 ⋆ bytes (ρ.base 3) l3) m := by
  have h0 : 0 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have h1 : 1 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have h2 : 2 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have h3 : 3 < cfg.numRegions := Nat.lt_of_lt_of_le (by decide) hnum
  have d01 := zs_fd_disj_at hV h0 h1 (by decide) hl0 hl1
  have d02 := zs_fd_disj_at hV h0 h2 (by decide) hl0 hl2
  have d12 := zs_fd_disj_at hV h1 h2 (by decide) hl1 hl2
  have d03 := zs_fd_disj_at hV h0 h3 (by decide) hl0 hl3
  have d13 := zs_fd_disj_at hV h1 h3 (by decide) hl1 hl3
  have d23 := zs_fd_disj_at hV h2 h3 (by decide) hl2 hl3
  have d01_2 := zs_fd_inter_union_l d02 d12
  have d012_3 := zs_fd_inter_union_l (zs_fd_inter_union_l d03 d13) d23
  exact ⟨(((l0.At (ρ.base 0)).union (l1.At (ρ.base 1))).union (l2.At (ρ.base 2))).union
      (l3.At (ρ.base 3)),
    sep_iff.mpr ⟨_, _, rfl, d012_3,
      sep_iff.mpr ⟨_, _, rfl, d01_2, sep_iff.mpr ⟨_, _, rfl, d01, rfl, rfl⟩, rfl⟩, rfl⟩⟩

private theorem zs_fd_build_memRel {cfg : ZSCfg} {sd3 : ZSStructDesc}
    (hcfg : (cfg = zsFdInitCfg ∧ sd3 = zsFdInitCtxStruct) ∨
            (cfg = zsFdRunCfg ∧ sd3 = zsFdRunCtxStruct))
    {ρ₁ ρ₂ : Placement} (hV₁ : ZSValidPlacement cfg ρ₁) (hV₂ : ZSValidPlacement cfg ρ₂)
    (hsz : ∀ r < 4, ρ₁.size r = ρ₂.size r)
    {packBs workBs : List UInt8} {l0 l1 l2 wCap : BitVec 64} {s₁ s₂ : FdCtxState}
    {m₁ m₂ : Mem 64}
    (hsz0 : packBs.length = ρ₁.size 0) (hsz1 : 64 = ρ₁.size 1)
    (hsz2 : workBs.length = ρ₁.size 2) (hsz3 : 200 = ρ₁.size 3)
    (hu32 : s₁.u32s = s₂.u32s)
    (hu64_sc : ∀ q (hq : q < 17), sd3.isPureScalarSlot q = true →
      s₁.u64s[q]'(by rw [fdCtxState_u64s_len]; exact hq) =
      s₂.u64s[q]'(by rw [fdCtxState_u64s_len]; exact hq))
    (hu64_ptr : ∀ q (hq : q < 17), sd3.slotKind q ≠ .scal →
      ZSValRel cfg ρ₁ ρ₂ (ZSRKind.ofCellKind (sd3.slotKind q)) i64
        (s₁.u64s[q]'(by rw [fdCtxState_u64s_len]; exact hq))
        (s₂.u64s[q]'(by rw [fdCtxState_u64s_len]; exact hq)))
    (hm₁ : (bytes (ρ₁.base 0) packBs ⋆
      cecPairDescMem (ρ₁.base 1) (zsFdDescOfRel ρ₁ l0 l1 l2 wCap) ⋆
      bytes (ρ₁.base 2) workBs ⋆ fdCtxMem (ρ₁.base 3) s₁) m₁)
    (hm₂ : (bytes (ρ₂.base 0) packBs ⋆
      cecPairDescMem (ρ₂.base 1) (zsFdDescOfRel ρ₂ l0 l1 l2 wCap) ⋆
      bytes (ρ₂.base 2) workBs ⋆ fdCtxMem (ρ₂.base 3) s₂) m₂) :
    ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ := by
  have hnum4 : cfg.numRegions = 4 := by rcases hcfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hlt0 : 0 < cfg.numRegions := by omega
  have hlt1 : 1 < cfg.numRegions := by omega
  have hlt2 : 2 < cfg.numRegions := by omega
  have hlt3 : 3 < cfg.numRegions := by omega
  have hdlen1 : (toPairDesc (zsFdDescOfRel ρ₁ l0 l1 l2 wCap)).toBytes.length = 64 :=
    CecPairDesc.toBytes_length _
  have hdlen2 : (toPairDesc (zsFdDescOfRel ρ₂ l0 l1 l2 wCap)).toBytes.length = 64 :=
    CecPairDesc.toBytes_length _
  have hclen1 : (toFdCtx s₁).toBytes.length = 200 := toFdCtx_toBytes_len s₁
  have hclen2 : (toFdCtx s₂).toBytes.length = 200 := toFdCtx_toBytes_len s₂
  have hm₁' : (bytes (ρ₁.base 0) packBs ⋆
      bytes (ρ₁.base 1) (toPairDesc (zsFdDescOfRel ρ₁ l0 l1 l2 wCap)).toBytes ⋆
      bytes (ρ₁.base 2) workBs ⋆ bytes (ρ₁.base 3) (toFdCtx s₁).toBytes) m₁ := by
    rw [cecPairDescMem_eq_At, fdCtxMem_eq_At] at hm₁; exact hm₁
  have hm₂' : (bytes (ρ₂.base 0) packBs ⋆
      bytes (ρ₂.base 1) (toPairDesc (zsFdDescOfRel ρ₂ l0 l1 l2 wCap)).toBytes ⋆
      bytes (ρ₂.base 2) workBs ⋆ bytes (ρ₂.base 3) (toFdCtx s₂).toBytes) m₂ := by
    rw [cecPairDescMem_eq_At, fdCtxMem_eq_At] at hm₂; exact hm₂
  have hf1_0 := hV₁.fits 0 hlt0; have hf1_1 := hV₁.fits 1 hlt1
  have hf1_2 := hV₁.fits 2 hlt2; have hf1_3 := hV₁.fits 3 hlt3
  have hf2_0 := hV₂.fits 0 hlt0; have hf2_1 := hV₂.fits 1 hlt1
  have hf2_2 := hV₂.fits 2 hlt2; have hf2_3 := hV₂.fits 3 hlt3
  have hsz2_0 : packBs.length = ρ₂.size 0 := by rw [← hsz 0 (by decide), hsz0]
  have hsz2_1 : 64 = ρ₂.size 1 := by rw [← hsz 1 (by decide), hsz1]
  have hsz2_2 : workBs.length = ρ₂.size 2 := by rw [← hsz 2 (by decide), hsz2]
  have hsz2_3 : 200 = ρ₂.size 3 := by rw [← hsz 3 (by decide), hsz3]
  obtain ⟨hdom1, hg1_0, hg1_1, hg1_2, hg1_3⟩ := zs_fd_sep4_get?_iff
    (by omega) (by omega) (by omega) (by omega) hm₁'
  obtain ⟨hdom2, hg2_0, hg2_1, hg2_2, hg2_3⟩ := zs_fd_sep4_get?_iff
    (by omega) (by omega) (by omega) (by omega) hm₂'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hdom1 p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, hlt0, i, by omega, rfl⟩
    · exact ⟨1, hlt1, i, by omega, rfl⟩
    · exact ⟨2, hlt2, i, by omega, rfl⟩
    · exact ⟨3, hlt3, i, by omega, rfl⟩
  · intro p hp
    rcases hdom2 p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, hlt0, i, by omega, rfl⟩
    · exact ⟨1, hlt1, i, by omega, rfl⟩
    · exact ⟨2, hlt2, i, by omega, rfl⟩
    · exact ⟨3, hlt3, i, by omega, rfl⟩
  · intro r hr off hoff
    match r with
    | 0 => rw [hg1_0 off (by omega), hg2_0 off (by omega)]
    | 1 => rw [hg1_1 off (by omega), hg2_1 off (by omega)]; simp only [Option.isSome_some]
    | 2 => rw [hg1_2 off (by omega), hg2_2 off (by omega)]
    | 3 => rw [hg1_3 off (by omega), hg2_3 off (by omega)]; simp only [Option.isSome_some]
    | _ + 4 => omega
  · intro r hr off hoff hsc
    match r with
    | 0 => rw [hg1_0 off (by omega), hg2_0 off (by omega)]
    | 1 =>
      rw [hg1_1 off (by omega), hg2_1 off (by omega)]
      have hsc1 : zsFdDescStruct.isScalarByte off = true := by
        rcases hcfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hsc
      exact congrArg some (zs_fd_desc_scalarBytes (by omega) hsc1)
    | 2 => rw [hg1_2 off (by omega), hg2_2 off (by omega)]
    | 3 =>
      rw [hg1_3 off (by omega), hg2_3 off (by omega)]
      have hsc3 : sd3.isScalarByte off = true := by
        rcases hcfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hsc
      have hsd3 : sd3 = zsFdInitCtxStruct ∨ sd3 = zsFdRunCtxStruct := by
        rcases hcfg with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
      exact congrArg some (zs_fd_ctx_scalarBytes hsd3 hu32 hu64_sc (by omega) hsc3)
    | _ + 4 => omega
  · intro r hr sd hsd q hns v₁ v₂ hv₁ hv₂
    match r with
    | 0 | 2 =>
      rcases hcfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [zsFdInitCfg, zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 1 =>
      have hsd1 : sd = zsFdDescStruct := by
        rcases hcfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (simp [zsFdInitCfg, zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd;
           exact hsd.symm)
      subst hsd1
      have hq := zs_fdDesc_slotKind_ne_scal hns
      have hm1d : (cecPairDescMem (ρ₁.base 1) (zsFdDescOfRel ρ₁ l0 l1 l2 wCap) ⋆
          (bytes (ρ₁.base 0) packBs ⋆ bytes (ρ₁.base 2) workBs ⋆ fdCtxMem (ρ₁.base 3) s₁)) m₁ := by
        fperm hm₁
      have hm2d : (cecPairDescMem (ρ₂.base 1) (zsFdDescOfRel ρ₂ l0 l1 l2 wCap) ⋆
          (bytes (ρ₂.base 0) packBs ⋆ bytes (ρ₂.base 2) workBs ⋆ fdCtxMem (ρ₂.base 3) s₂)) m₂ := by
        fperm hm₂
      have hlv1 := load_desc_u64 q (by omega) (BitVec.ofNat 64 (8 * q)) rfl hm1d
      have hlv2 := load_desc_u64 q (by omega) (BitVec.ofNat 64 (8 * q)) rfl hm2d
      rw [hlv1] at hv₁; rw [hlv2] at hv₂
      cases hv₁; cases hv₂
      rcases hq with rfl | rfl | rfl | rfl
      · have hsk : zsFdDescStruct.slotKind 0 = .ptr 0 false := rfl
        rw [hsk]
        simpa only [CecPairDescState.u64s, zsFdDescOfRel, List.getElem_cons_zero] using
          zs_fd_ptr_rel_of_off (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂) hlt0 32#64
      · have hsk : zsFdDescStruct.slotKind 2 = .ptr 0 false := rfl
        rw [hsk]
        simp only [CecPairDescState.u64s, zsFdDescOfRel, List.getElem_cons_succ,
          List.getElem_cons_zero, BitVec.add_assoc]
        exact zs_fd_ptr_rel_of_off (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂) hlt0 (32#64 + l0)
      · have hsk : zsFdDescStruct.slotKind 4 = .ptr 0 false := rfl
        rw [hsk]
        simp only [CecPairDescState.u64s, zsFdDescOfRel, List.getElem_cons_succ,
          List.getElem_cons_zero, BitVec.add_assoc]
        exact zs_fd_ptr_rel_of_off (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂) hlt0 (32#64 + (l0 + l1))
      · have hsk : zsFdDescStruct.slotKind 6 = .ptr 2 false := rfl
        rw [hsk]
        have h0b : ∀ (b : BitVec 64), b = b + 0#64 := fun b => by simp
        simp only [CecPairDescState.u64s, zsFdDescOfRel, List.getElem_cons_succ,
          List.getElem_cons_zero]
        rw [h0b (ρ₁.base 2), h0b (ρ₂.base 2)]
        exact zs_fd_ptr_rel_of_off (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂) hlt2 0#64
    | 3 =>
      have hsd3 : sd = sd3 := by
        rcases hcfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (simp [zsFdInitCfg, zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd;
           exact hsd.symm)
      subst hsd3
      have hq17 : q < 17 := by
        rcases hcfg with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact zs_fdInitCtx_slotKind_lt17 hns
        · exact zs_fdRunCtx_slotKind_lt17 hns
      have hm1c : (fdCtxMem (ρ₁.base 3) s₁ ⋆
          (bytes (ρ₁.base 0) packBs ⋆
            cecPairDescMem (ρ₁.base 1) (zsFdDescOfRel ρ₁ l0 l1 l2 wCap) ⋆
            bytes (ρ₁.base 2) workBs)) m₁ := by fperm hm₁
      have hm2c : (fdCtxMem (ρ₂.base 3) s₂ ⋆
          (bytes (ρ₂.base 0) packBs ⋆
            cecPairDescMem (ρ₂.base 1) (zsFdDescOfRel ρ₂ l0 l1 l2 wCap) ⋆
            bytes (ρ₂.base 2) workBs)) m₂ := by fperm hm₂
      have hlv1 := zs_fd_load_ctx_u64 q hq17 hm1c
      have hlv2 := zs_fd_load_ctx_u64 q hq17 hm2c
      rw [hlv1] at hv₁; rw [hlv2] at hv₂
      cases hv₁; cases hv₂
      exact hu64_ptr q hq17 hns
    | _ + 4 => omega
  · intro r hr sd hsd f hf
    rcases hcfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (match r with
       | 0 | 2 => simp [zsFdInitCfg, zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
       | 1 =>
         simp [zsFdInitCfg, zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
         subst hsd; simp [zsFdDescStruct] at hf
       | 3 =>
         simp [zsFdInitCfg, zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
         subst hsd; simp [zsFdInitCtxStruct, zsFdRunCtxStruct] at hf
       | _ + 4 => omega)
  · intro r hr sd hsd f hf
    rcases hcfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (match r with
       | 0 | 2 => simp [zsFdInitCfg, zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
       | 1 =>
         simp [zsFdInitCfg, zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
         subst hsd; simp [zsFdDescStruct] at hf
       | 3 =>
         simp [zsFdInitCfg, zsFdRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
         subst hsd; simp [zsFdInitCtxStruct, zsFdRunCtxStruct] at hf
       | _ + 4 => omega)

/-! ## 3. Pack Split, Work-Slice Split/Join, & `CEC2` Prefix Glue -/

public theorem zs_fd_pack_split_mem {packBs a0 a1 rm : List UInt8}
    (hp : parseFdPairPack packBs = some (a0, a1, rm)) (hfit : packBs.length ≤ 2 ^ 64) :
    let l0 := fdPackRd64 packBs 8
    let l1 := fdPackRd64 packBs 16
    let l2 := fdPackRd64 packBs 24
    32 ≤ packBs.length ∧
    a0.length = l0.toNat ∧ a1.length = l1.toNat ∧ rm.length = l2.toNat ∧
    32 + l0.toNat + l1.toNat + l2.toNat = packBs.length ∧
    ∀ p : BitVec 64,
      bytes p packBs =
        (bytes p (packBs.take 32) ⋆ bytes (p + 32#64) a0 ⋆
          bytes (p + 32#64 + l0) a1 ⋆ bytes (p + 32#64 + l0 + l1) rm) := by
  dsimp only
  unfold parseFdPairPack at hp
  split at hp; · cases hp
  split at hp; · cases hp
  dsimp only at hp
  split at hp; · cases hp
  rename_i h32 _ hsum
  have hge32 : 32 ≤ packBs.length := Nat.le_of_not_lt h32
  have htot : (fdPackRd64 packBs 8).toNat + (fdPackRd64 packBs 16).toNat +
      (fdPackRd64 packBs 24).toNat = (packBs.drop 32).length := by
    have hnb : ¬ ((fdPackRd64 packBs 8).toNat + (fdPackRd64 packBs 16).toNat +
        (fdPackRd64 packBs 24).toNat != (packBs.drop 32).length) = true := hsum
    simpa [bne_iff_ne] using hnb
  rw [List.length_drop] at htot
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl, rfl⟩
  have ha0 : ((packBs.drop 32).take (fdPackRd64 packBs 8).toNat).length =
      (fdPackRd64 packBs 8).toNat := by
    rw [List.length_take, List.length_drop]; omega
  have ha1 : (((packBs.drop 32).drop (fdPackRd64 packBs 8).toNat).take
      (fdPackRd64 packBs 16).toNat).length = (fdPackRd64 packBs 16).toNat := by
    rw [List.length_take, List.length_drop, List.length_drop]; omega
  have hrm : (((packBs.drop 32).drop (fdPackRd64 packBs 8).toNat).drop
      (fdPackRd64 packBs 16).toNat).length = (fdPackRd64 packBs 24).toNat := by
    rw [List.length_drop, List.length_drop, List.length_drop]; omega
  refine ⟨hge32, ha0, ha1, hrm, by omega, fun p => ?_⟩
  have hsp : packBs = packBs.take 32 ++ (packBs.drop 32).take (fdPackRd64 packBs 8).toNat ++
      ((packBs.drop 32).drop (fdPackRd64 packBs 8).toNat).take (fdPackRd64 packBs 16).toNat ++
      ((packBs.drop 32).drop (fdPackRd64 packBs 8).toNat).drop (fdPackRd64 packBs 16).toNat := by
    rw [List.append_assoc (packBs.take 32 ++ _), List.take_append_drop,
      List.append_assoc (packBs.take 32), List.take_append_drop, List.take_append_drop]
  have ht : (packBs.take 32).length = 32 := by rw [List.length_take, Nat.min_eq_left hge32]
  rw [← bytesMem_eq_bytes p packBs hfit]
  conv => lhs; rw [hsp]
  rw [bytesMem_append, bytesMem_append, bytesMem_append]
  simp only [List.length_append, ht, ha0, ha1]
  rw [bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega),
    bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega)]
  have he1 : p + BitVec.ofNat 64 (32 + (fdPackRd64 packBs 8).toNat) =
      p + 32#64 + fdPackRd64 packBs 8 := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  have he2 : p + BitVec.ofNat 64 (32 + (fdPackRd64 packBs 8).toNat +
      (fdPackRd64 packBs 16).toNat) =
      p + 32#64 + fdPackRd64 packBs 8 + fdPackRd64 packBs 16 := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq, ← BitVec.add_assoc, ← BitVec.add_assoc]
  rw [he1, he2]

/-! ## 4. Lock-Step Combinators & Straight-Line `fd_init_ctx` / `cec_build_aiger_step_miter` -/

private theorem zs_interpFn_ne_ub {M : Module} {f₁ f₂ : Nat} {fn : Fn}
    {args : Tup Val fn.as} {m m' : Mem 64} {r : Tup Val fn.rs}
    (h1 : interpFn M f₁ fn args m = .ok r m') : interpFn M f₂ fn args m ≠ .ub := fun hu => by
  have heq := interpFn_det_result h1 (by intro h; cases h) hu (by intro h; cases h)
  cases heq

private theorem zs_fd_init_step_bool {fn : Fn} {sig : ZSSig}
    (hmem : fn ∈ zsFdInitCheckedFns) (hsig : sig ∈ zsSigTableLookup zsFdInitOnlySigs fn.name)
    (hrs : fn.rs = [.bool]) (hrk : sig.retKinds = [zsFdScal])
    {ρ₁ ρm ρ₂ : Placement} (hG1 : ZSGoodPair zsFdInitCfg ρ₁ ρm)
    (hG2 : ZSGoodPair zsFdInitCfg ρm ρ₂)
    {a₁ am a₂ : Tup Val fn.as} {m₁ mm m₂ m₁' mm' m₂' : Mem 64}
    {f₁ fm f₂ : Nat} {r₁ rm r₂ : Tup Val fn.rs}
    (ha1 : ZSTupValRel zsFdInitCfg ρ₁ ρm sig.argKinds fn.as a₁ am)
    (ha2 : ZSTupValRel zsFdInitCfg ρm ρ₂ sig.argKinds fn.as am a₂)
    (hm1 : ZSMemRel zsFdInitCfg ρ₁ ρm m₁ mm) (hm2 : ZSMemRel zsFdInitCfg ρm ρ₂ mm m₂)
    (h1 : interpFn cecFrontDoorReducerModule f₁ fn a₁ m₁ = .ok r₁ m₁')
    (hm : interpFn cecFrontDoorReducerModule fm fn am mm = .ok rm mm')
    (h2 : interpFn cecFrontDoorReducerModule f₂ fn a₂ m₂ = .ok r₂ m₂') :
    r₁ = rm ∧ rm = r₂ ∧
      ZSMemRel zsFdInitCfg ρ₁ ρm m₁' mm' ∧ ZSMemRel zsFdInitCfg ρm ρ₂ mm' m₂' := by
  have hL := zs_fd_init_lockstep hmem hsig
  obtain ⟨_, rM', mM'', hM', hr1, hrel1⟩ := hL ρ₁ ρm hG1 f₁ a₁ am m₁ mm r₁ m₁' ha1 hm1 h1
    (fun f => zs_interpFn_ne_ub hm)
  rcases interpFn_ok_eq hm hM' with ⟨rfl, rfl⟩
  obtain ⟨_, r2', m2'', h2', hr2, hrel2⟩ := hL ρm ρ₂ hG2 fm am a₂ mm m₂ rm mm' ha2 hm2 hm
    (fun f => zs_interpFn_ne_ub h2)
  rcases interpFn_ok_eq h2 h2' with ⟨rfl, rfl⟩
  cases fn with
  | mk nm as rs bd =>
    dsimp only at hrs hrk r₁ rm r₂ hr1 hr2
    subst hrs; rw [hrk] at hr1 hr2
    rcases r₁ with ⟨b1, ⟨⟩⟩; rcases rm with ⟨bm, ⟨⟩⟩; rcases r₂ with ⟨b2, ⟨⟩⟩
    exact ⟨congrArg (·, ()) hr1.1.1, congrArg (·, ()) hr2.1.1, hrel1, hrel2⟩

private theorem zs_fd_run_sig_of_mem {fn : Fn} {sig : ZSSig}
    (hmem : fn ∈ zsFdRunCheckedFns) (hsig : sig ∈ zsSigTableLookup zsFdSigs fn.name) :
    sig ∈ zsSigTableLookup zsFdRunOnlySigs fn.name := by
  have hnot : fn.name ∉ ["fd_setup_layout", "fd_init_ctx", "cec_build_aiger_step_miter"] := by
    unfold zsFdRunCheckedFns at hmem
    rw [List.mem_filter] at hmem
    simpa only [decide_eq_true_eq] using hmem.2
  unfold zsSigTableLookup at hsig ⊢
  unfold zsFdRunOnlySigs
  rw [List.mem_filterMap] at hsig ⊢
  rcases hsig with ⟨p, hp, hq⟩
  refine ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hq⟩
  by_cases he : p.1 = fn.name
  · rw [he]; exact decide_eq_true hnot
  · simp [he] at hq

public theorem zs_fd_run_step_bool_of {fn : Fn} {sig : ZSSig}
    (hmem : fn ∈ zsFdRunCheckedFns) (hsig : sig ∈ zsSigTableLookup zsFdSigs fn.name)
    (hrs : fn.rs = [.bool]) (hrk : sig.retKinds = [zsFdScal])
    {ρ₁ ρm ρ₂ : Placement} (hG1 : ZSGoodPair zsFdRunCfg ρ₁ ρm)
    (hG2 : ZSGoodPair zsFdRunCfg ρm ρ₂)
    {a₁ am a₂ : Tup Val fn.as} {m₁ mm m₂ m₁' mm' m₂' : Mem 64}
    {f₁ fm f₂ : Nat} {r₁ rm r₂ : Tup Val fn.rs}
    (ha1 : ZSTupValRel zsFdRunCfg ρ₁ ρm sig.argKinds fn.as a₁ am)
    (ha2 : ZSTupValRel zsFdRunCfg ρm ρ₂ sig.argKinds fn.as am a₂)
    (hm1 : ZSMemRel zsFdRunCfg ρ₁ ρm m₁ mm) (hm2 : ZSMemRel zsFdRunCfg ρm ρ₂ mm m₂)
    (h1 : interpFn cecFrontDoorReducerModule f₁ fn a₁ m₁ = .ok r₁ m₁')
    (hm : interpFn cecFrontDoorReducerModule fm fn am mm = .ok rm mm')
    (h2 : interpFn cecFrontDoorReducerModule f₂ fn a₂ m₂ = .ok r₂ m₂') :
    r₁ = rm ∧ rm = r₂ ∧
      ZSMemRel zsFdRunCfg ρ₁ ρm m₁' mm' ∧ ZSMemRel zsFdRunCfg ρm ρ₂ mm' m₂' := by
  have hL := zs_fd_run_lockstep hmem (zs_fd_run_sig_of_mem hmem hsig)
  obtain ⟨_, rM', mM'', hM', hr1, hrel1⟩ := hL ρ₁ ρm hG1 f₁ a₁ am m₁ mm r₁ m₁' ha1 hm1 h1
    (fun f => zs_interpFn_ne_ub hm)
  rcases interpFn_ok_eq hm hM' with ⟨rfl, rfl⟩
  obtain ⟨_, r2', m2'', h2', hr2, hrel2⟩ := hL ρm ρ₂ hG2 fm am a₂ mm m₂ rm mm' ha2 hm2 hm
    (fun f => zs_interpFn_ne_ub h2)
  rcases interpFn_ok_eq h2 h2' with ⟨rfl, rfl⟩
  cases fn with
  | mk nm as rs bd =>
    dsimp only at hrs hrk r₁ rm r₂ hr1 hr2
    subst hrs; rw [hrk] at hr1 hr2
    rcases r₁ with ⟨b1, ⟨⟩⟩; rcases rm with ⟨bm, ⟨⟩⟩; rcases r₂ with ⟨b2, ⟨⟩⟩
    exact ⟨congrArg (·, ()) hr1.1.1, congrArg (·, ()) hr2.1.1, hrel1, hrel2⟩

public theorem zs_fd_run_step_void_of {fn : Fn} {sig : ZSSig}
    (hmem : fn ∈ zsFdRunCheckedFns) (hsig : sig ∈ zsSigTableLookup zsFdSigs fn.name)
    {ρ₁ ρm ρ₂ : Placement} (hG1 : ZSGoodPair zsFdRunCfg ρ₁ ρm)
    (hG2 : ZSGoodPair zsFdRunCfg ρm ρ₂)
    {a₁ am a₂ : Tup Val fn.as} {m₁ mm m₂ m₁' mm' m₂' : Mem 64}
    {f₁ fm f₂ : Nat} {r₁ rm r₂ : Tup Val fn.rs}
    (ha1 : ZSTupValRel zsFdRunCfg ρ₁ ρm sig.argKinds fn.as a₁ am)
    (ha2 : ZSTupValRel zsFdRunCfg ρm ρ₂ sig.argKinds fn.as am a₂)
    (hm1 : ZSMemRel zsFdRunCfg ρ₁ ρm m₁ mm) (hm2 : ZSMemRel zsFdRunCfg ρm ρ₂ mm m₂)
    (h1 : interpFn cecFrontDoorReducerModule f₁ fn a₁ m₁ = .ok r₁ m₁')
    (hm : interpFn cecFrontDoorReducerModule fm fn am mm = .ok rm mm')
    (h2 : interpFn cecFrontDoorReducerModule f₂ fn a₂ m₂ = .ok r₂ m₂') :
    ZSMemRel zsFdRunCfg ρ₁ ρm m₁' mm' ∧ ZSMemRel zsFdRunCfg ρm ρ₂ mm' m₂' := by
  have hL := zs_fd_run_lockstep hmem (zs_fd_run_sig_of_mem hmem hsig)
  obtain ⟨_, rM', mM'', hM', _, hrel1⟩ := hL ρ₁ ρm hG1 f₁ a₁ am m₁ mm r₁ m₁' ha1 hm1 h1
    (fun f => zs_interpFn_ne_ub hm)
  rcases interpFn_ok_eq hm hM' with ⟨rfl, rfl⟩
  obtain ⟨_, r2', m2'', h2', _, hrel2⟩ := hL ρm ρ₂ hG2 fm am a₂ mm m₂ rm mm' ha2 hm2 hm
    (fun f => zs_interpFn_ne_ub h2)
  rcases interpFn_ok_eq h2 h2' with ⟨rfl, rfl⟩
  exact ⟨hrel1, hrel2⟩

public theorem zs_fd_reducer_orRun_term (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {fn : Fn} (hfn : fn ∈ cecFrontDoorReducerModule.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule
        (fdReducerEnv.orRun cecFrontDoorReducerModule)) fn.body xs m Q (fun _ _ _ _ => False)) :
    ∃ f r m', interpFn cecFrontDoorReducerModule f fn xs m = .ok r m' ∧ Q r m' := by
  haveI : ModuleNoStackAlloc cecFrontDoorReducerModule :=
    ModuleNoStackAlloc.of_opsDet zs_fdReducer_opsDet
  exact interpFn_terminates_of_wp (hMod.orRun zs_fdReducer_opsDet) rfl hfn hwp

private theorem zs_fd_init_ctx_lt264 (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {p0 p2 : BitVec 64} {packBs : List UInt8}
    {workCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h72 : 72 ≤ workCap) (hlt : workCap < 264) (hp2 : p2 ≠ 0#64)
    (hm : (cecPairDescMem p2 (zsFdDescOf p0 p2 packBs workCap) ⋆ R) m) :
    ∃ f m', interpFn cecFrontDoorReducerModule f zsFnFdInitCtx (p2, ()) m = .ok (0#64, ()) m' ∧
      m' = m := by
  have hfn : zsFnFdInitCtx ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 17 rfl
  have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule
      (fdReducerEnv.orRun cecFrontDoorReducerModule)) zsFnFdInitCtx.body (p2, ()) m
      (fun r m' => r = (0#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
    rw [cecPairDescMem_eq_At] at hm
    have hlt200 : BitVec.ofNat 64 (workCap - 64) < 200#64 := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (200#64 : BitVec 64).toNat = 200 from rfl]; omega
    sym =>
      fsteps_nogrp
      all_goals try (tactic => exact absurd ‹_› hp2)
      all_goals try (tactic => exact absurd hlt200 ‹_›)
      all_goals exact ⟨rfl, rfl⟩
  obtain ⟨f, r, m', hr, hrr, hmm⟩ := zs_fd_reducer_orRun_term hMod hfn hwp
  exact ⟨f, m', hrr ▸ hr, hmm⟩

public theorem zs_fd_build_lt264 (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {p0 p2 : BitVec 64} {packBs : List UInt8}
    {workCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h72 : 72 ≤ workCap) (hlt : workCap < 264) (hp2 : p2 ≠ 0#64)
    (hm : (cecPairDescMem p2 (zsFdDescOf p0 p2 packBs workCap) ⋆ R) m) :
    ∃ f m', interpFn cecFrontDoorReducerModule f cecBuildAigerStepMiterFn (p2, ()) m =
      .ok (0#64, ()) m' ∧ m' = m := by
  obtain ⟨fi, mi, hri, hmi⟩ := zs_fd_init_ctx_lt264 hMod h72 hlt hp2 hm
  rw [hmi] at hri
  have hfn : cecBuildAigerStepMiterFn ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 18 rfl
  have hwp : Func.wp (Env.ofModule cecFrontDoorReducerModule
      (fdReducerEnv.orRun cecFrontDoorReducerModule)) cecBuildAigerStepMiterFn.body (p2, ()) m
      (fun r m' => r = (0#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
    unfold Func.wp cecBuildAigerStepMiterFn cec_build_aiger_step_miter_body
    apply wp_call_of_spec
    exact zs_fd_call_orRun hMod.nodup
      (zs_fdReducer_mem_of_getElem? 17 rfl) hri (by
        simp only [wp_let_cmp_eq, wp_jnz, wp_ret, Arg.val_var, Arg.val_imm, liftCmp,
          evalBits_eq_beq, cast_eq]
        exact ⟨fun _ => by simp [vals], fun h => by cases h⟩)
  obtain ⟨f, r, m', hr, hrr, hmm⟩ := zs_fd_reducer_orRun_term hMod hfn hwp
  exact ⟨f, m', hrr ▸ hr, hmm⟩

private theorem zs_fd_initCtx_set_eq (a0p a0l a1p a1l rmp rml wp wc : BitVec 64) :
    ((((((((((toFdCtx zsFdZeroCtxState).set_aig0_ptr a0p).set_aig0_len a0l).set_pos0
      0#64).set_aig1_ptr a1p).set_aig1_len a1l).set_pos1 0#64).set_rmap_ptr rmp).set_rmap_len
      rml).set_work_ptr wp).set_work_cap wc =
    toFdCtx { zsFdZeroCtxState with
      aig0_ptr := a0p, aig0_len := a0l, aig1_ptr := a1p, aig1_len := a1l,
      rmap_ptr := rmp, rmap_len := rml, work_ptr := wp, work_cap := wc } := rfl

private abbrev zsFdInitCtxCont {L : List Ty → Type} (cx : BitVec 64) : Expr Val L [i64] :=
  Expr.call "fd_parse_aig_hdr" (as := [i64, i32]) (bs := [.bool])
    (Arg.var cx, Arg.imm 0, ()) fun p0 =>
    Expr.jnz (Arg.var p0.fst)
      (Expr.call "fd_parse_aig_hdr" (as := [i64, i32]) (bs := [.bool])
        (Arg.var cx, Arg.imm 1, ()) fun p1 =>
        Expr.jnz (Arg.var p1.fst)
          (Expr.let_ (op2 (.add i64) (Arg.var cx) (Arg.imm 140)) fun pI0 =>
            Expr.load i32 (Arg.var pI0.fst) fun vI0 =>
              Expr.let_ (op2 (.add i64) (Arg.var cx) (Arg.imm 160)) fun pI1 =>
                Expr.load i32 (Arg.var pI1.fst) fun vI1 =>
                  Expr.let_ (op2 (.cmp .ne i32) (Arg.var vI0) (Arg.var vI1)) fun cI =>
                    Expr.jnz (Arg.var cI.fst) (Expr.ret (Arg.imm 0, ()))
                      (Expr.let_ (op2 (.add i64) (Arg.var cx) (Arg.imm 148)) fun pO0 =>
                        Expr.load i32 (Arg.var pO0.fst) fun vO0 =>
                          Expr.let_ (op2 (.add i64) (Arg.var cx) (Arg.imm 168)) fun pO1 =>
                            Expr.load i32 (Arg.var pO1.fst) fun vO1 =>
                              Expr.let_ (op2 (.cmp .ne i32) (Arg.var vO0) (Arg.var vO1)) fun cO =>
                                Expr.jnz (Arg.var cO.fst) (Expr.ret (Arg.imm 0, ()))
                                  (Expr.let_ (op2 (.add i64) (Arg.var cx) (Arg.imm 148))
                                    fun pO0' =>
                                    Expr.load i32 (Arg.var pO0'.fst) fun vO0' =>
                                      Expr.let_ (op2 (.cmp .ugt i32) (Arg.var vO0') (Arg.imm 65536))
                                        fun cOm =>
                                        Expr.jnz (Arg.var cOm.fst) (Expr.ret (Arg.imm 0, ()))
                                          (Expr.call "fd_scan_rmap" (as := [i64]) (bs := [.bool])
                                            (Arg.var cx, ()) fun pRm =>
                                            Expr.jnz (Arg.var pRm.fst)
                                              (Expr.call "fd_setup_layout" (as := [i64])
                                                (bs := [.bool]) (Arg.var cx, ()) fun pLay =>
                                                Expr.jnz (Arg.var pLay.fst)
                                                  (Expr.ret (Arg.var cx, ()))
                                                  (Expr.ret (Arg.imm 0, ())))
                                              (Expr.ret (Arg.imm 0, ()))))))
          (Expr.ret (Arg.imm 0, ())))
      (Expr.ret (Arg.imm 0, ()))

private theorem zs_fd_init_ctx_setup_mem {r0 r1 r2 : BitVec 64}
    {packBs a0 a1 rm : List UInt8} {hintsLen workCap : Nat}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h264 : 264 ≤ workCap)
    (hV3 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement r0 r1 r2 packBs.length hintsLen workCap))
    (hp : parseFdPairPack packBs = some (a0, a1, rm))
    (hm :
      let usable := ((workCap - 64) / 8) * 8 - 200
      let ρ := zsFdPlacement r0 r2 packBs.length usable
      let l0 := fdPackRd64 packBs 8
      let l1 := fdPackRd64 packBs 16
      let l2 := fdPackRd64 packBs 24
      let wCap := BitVec.ofNat 64 (workCap - 64)
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
        bytes (ρ.base 2) (List.replicate usable 0) ⋆
        fdCtxMem (ρ.base 3) zsFdZeroCtxState) m)
    (hCont :
      let usable := ((workCap - 64) / 8) * 8 - 200
      let ρ := zsFdPlacement r0 r2 packBs.length usable
      let l0 := fdPackRd64 packBs 8
      let l1 := fdPackRd64 packBs 16
      let l2 := fdPackRd64 packBs 24
      let wCap := BitVec.ofNat 64 (workCap - 64)
      ∀ m0,
        (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
          bytes (ρ.base 2) (List.replicate usable 0) ⋆
          fdCtxMem (ρ.base 3) (zsFdInitCtxOfRel ρ l0 l1 l2 wCap)) m0 →
        wp (Env.ofModule cecFrontDoorReducerModule
            (fdReducerEnv.orRun cecFrontDoorReducerModule)) Q X
          (zsFdInitCtxCont (ρ.base 3)) m0) :
    Func.wp (Env.ofModule cecFrontDoorReducerModule
        (fdReducerEnv.orRun cecFrontDoorReducerModule)) fd_init_ctx_body
      ((zsFdPlacement r0 r2 packBs.length (((workCap - 64) / 8) * 8 - 200)).base 1, ()) m Q X := by
  let usable := ((workCap - 64) / 8) * 8 - 200
  let ρ := zsFdPlacement r0 r2 packBs.length usable
  let l0 := fdPackRd64 packBs 8
  let l1 := fdPackRd64 packBs 16
  let l2 := fdPackRd64 packBs 24
  let wCap := BitVec.ofNat 64 (workCap - 64)
  have hfit0 : r0.toNat + packBs.length < 2 ^ 64 := hV3.fits 0 (by decide)
  have hfit2 : r2.toNat + workCap < 2 ^ 64 := hV3.fits 2 (by decide)
  have hnn0 : r0 ≠ 0#64 := hV3.nonnull 0 (by decide)
  have hnn2 : r2 ≠ 0#64 := hV3.nonnull 2 (by decide)
  have hal2 : r2.toNat % 8 = 0 := hV3.aligned 2 (by decide) rfl
  obtain ⟨h32, ha0, ha1, hrm, hsum, _⟩ := zs_fd_pack_split_mem hp (by omega)
  have hl0 : l0.toNat = a0.length := ha0.symm
  have hl1 : l1.toNat = a1.length := ha1.symm
  have hl2 : l2.toNat = rm.length := hrm.symm
  have hpos0 : 0 < r0.toNat := Nat.pos_of_ne_zero fun h => hnn0 (BitVec.eq_of_toNat_eq h)
  have hpos2 : 0 < r2.toNat := Nat.pos_of_ne_zero fun h => hnn2 (BitVec.eq_of_toNat_eq h)
  have hus_le : usable + 200 ≤ workCap - 64 := by dsimp only [usable]; omega
  have hb0 : (ρ.base 0).toNat = r0.toNat := rfl
  have h_wptr : (ρ.base 2).toNat = r2.toNat + 64 := by
    change (r2 + 64#64).toNat = r2.toNat + 64
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h_wcap : wCap.toNat = workCap - 64 := by
    dsimp only [wCap]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h_wend : (ρ.base 2 + wCap).toNat = r2.toNat + workCap := by
    rw [BitVec.toNat_add, h_wptr, h_wcap, Nat.mod_eq_of_lt (by omega)]; omega
  have hand : ((ρ.base 2 + wCap) &&& 0xFFFFFFFFFFFFFFF8#64).toNat =
      ((r2.toNat + workCap) / 8) * 8 := by
    rw [align8_bv64_mask]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [h_wend, show (2 ^ 3 : Nat) = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  have h_alEnd : (ρ.base 2 + wCap &&& (18446744073709551608 : BitVec 64)) - (200 : BitVec 64) =
      ρ.base 3 := by
    apply BitVec.eq_of_toNat_eq
    change (((ρ.base 2 + wCap) &&& 0xFFFFFFFFFFFFFFF8#64) - 200#64).toNat =
      (r2 + 64#64 + BitVec.ofNat 64 usable).toNat
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [hand, show (200#64 : BitVec 64).toNat = 200 from rfl]; omega)),
      hand, show (200#64 : BitVec 64).toNat = 200 from rfl,
      BitVec.toNat_add, show (r2 + 64#64).toNat = r2.toNat + 64 from h_wptr,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    dsimp only [usable]; omega
  have hmA : (bytes (ρ.base 0) packBs ⋆
      Eq ((toPairDesc (zsFdDescOfRel ρ l0 l1 l2 wCap)).At (ρ.base 1)) ⋆
      bytes (ρ.base 2) (List.replicate usable 0) ⋆
      Eq ((toFdCtx zsFdZeroCtxState).At (ρ.base 3))) m := by
    dsimp only at hm
    rwa [cecPairDescMem_eq_At, fdCtxMem_eq_At] at hm
  obtain ⟨Rrest, hRrest⟩ : ∃ Rrest : Mem 64 → Prop,
      Rrest = (bytes (ρ.base 0) packBs ⋆ bytes (ρ.base 2) (List.replicate usable 0)) := ⟨_, rfl⟩
  have hmA' : (Eq ((toPairDesc (zsFdDescOfRel ρ l0 l1 l2 wCap)).At (ρ.base 1)) ⋆
      Eq ((toFdCtx zsFdZeroCtxState).At (ρ.base 3)) ⋆ Rrest) m := by
    rw [hRrest]; fperm hmA
  clear hm hmA
  have hb2_nz : ρ.base 2 ≠ 0#64 := fun hz => by
    have : (ρ.base 2).toNat = 0 := by rw [hz]; rfl
    omega
  have hb2_al : (ρ.base 2 &&& 7#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, h_wptr, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
  have hw_ge200 : ¬ wCap < 200#64 := by
    rw [BitVec.lt_def, h_wcap, show (200#64 : BitVec 64).toNat = 200 from rfl]; omega
  have hw_nw : ¬ ρ.base 2 + wCap < ρ.base 2 := by
    rw [BitVec.lt_def, h_wend, h_wptr]; omega
  have hal_ge : ¬ ((ρ.base 2 + wCap) &&& 0xFFFFFFFFFFFFFFF8#64) < ρ.base 2 + 200#64 := by
    rw [BitVec.lt_def, BitVec.toNat_add, h_wptr, hand,
      show (200#64 : BitVec 64).toNat = 200 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have ha0_nat : (r0 + 32#64).toNat = r0.toNat + 32 := by
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ha0_nz : r0 + 32#64 ≠ 0#64 := fun hz => by
    have h2 : (r0 + 32#64).toNat = 0 := by rw [hz]; rfl
    omega
  have ha1_nat : (r0 + 32#64 + l0).toNat = r0.toNat + 32 + l0.toNat := by
    rw [BitVec.toNat_add, ha0_nat, Nat.mod_eq_of_lt (by omega)]
  have ha1_nz : r0 + 32#64 + l0 ≠ 0#64 := fun hz => by
    have h2 : (r0 + 32#64 + l0).toNat = 0 := by rw [hz]; rfl
    omega
  have hb0_eq : ρ.base 0 = r0 := rfl
  have ha0_nw : ¬ ρ.base 0 + 32#64 + l0 < ρ.base 0 + 32#64 := by
    rw [BitVec.lt_def, hb0_eq, ha1_nat, ha0_nat]; omega
  have ha1_nw : ¬ ρ.base 0 + 32#64 + l0 + l1 < ρ.base 0 + 32#64 + l0 := by
    rw [BitVec.lt_def, hb0_eq, BitVec.toNat_add, ha1_nat, Nat.mod_eq_of_lt (by omega)]; omega
  have hrm_nat : (ρ.base 0 + 32#64 + l0 + l1).toNat = r0.toNat + 32 + l0.toNat + l1.toNat := by
    rw [hb0_eq, BitVec.toNat_add, ha1_nat, Nat.mod_eq_of_lt (by omega)]
  have hrm_nz : ρ.base 0 + 32#64 + l0 + l1 ≠ 0#64 := fun hz => by
    have h2 : (ρ.base 0 + 32#64 + l0 + l1).toNat = 0 := by rw [hz]; rfl
    omega
  have hrm_nw : ¬ ρ.base 0 + 32#64 + l0 + l1 + l2 < ρ.base 0 + 32#64 + l0 + l1 := by
    rw [BitVec.lt_def, BitVec.toNat_add, hrm_nat, Nat.mod_eq_of_lt (by omega)]; omega
  have hrm_nw_nat : ¬ (ρ.base 0 + 32#64 + l0 + l1 + l2).toNat <
      (ρ.base 0 + 32#64 + l0 + l1).toNat := by
    rw [BitVec.toNat_add, hrm_nat, Nat.mod_eq_of_lt (by omega)]; omega
  have ha0_nw_nat : ¬ (ρ.base 0 + 32#64 + l0).toNat < (ρ.base 0 + 32#64).toNat := by
    rw [hb0_eq, ha1_nat, ha0_nat]; omega
  have ha1_nw_nat : ¬ (ρ.base 0 + 32#64 + l0 + l1).toNat < (ρ.base 0 + 32#64 + l0).toNat := by
    rw [hrm_nat, hb0_eq, ha1_nat]; omega
  change Func.wp (Env.ofModule cecFrontDoorReducerModule
      (fdReducerEnv.orRun cecFrontDoorReducerModule)) fd_init_ctx_body (ρ.base 1, ()) m Q X
  sym =>
    fsteps_nogrp
    all_goals try (tactic =>
      first
      | exact absurd ‹_› hnn2
      | exact absurd ‹_› hb2_nz
      | exact absurd hb2_al ‹_›
      | exact absurd ‹_› hw_ge200
      | exact absurd ‹_› hw_nw
      | exact absurd ‹_› hal_ge
      | exact absurd ‹_› ha0_nz
      | exact absurd ‹_› ha1_nz
      | exact absurd ‹_› ha0_nw
      | exact absurd ‹_› ha1_nw
      | exact absurd ‹_› ha0_nw_nat
      | exact absurd ‹_› ha1_nw_nat
      | exact absurd ‹_› hrm_nz
      | exact absurd ‹_› hrm_nw
      | exact absurd ‹_› hrm_nw_nat)
    tactic =>
      refine wp_join_group (ts := []) (fun _ m1 => m1 = m) ?_ (fun _ _ => by
        sym =>
          fsteps_nogrp
          all_goals try (tactic =>
            first
            | exact absurd ‹_› hrm_nz
            | exact absurd ‹_› hrm_nw
            | exact absurd ‹_› hrm_nw_nat
            | rfl))
      rintro _ ⟨⟩ m1 rfl
      sym =>
        fsteps_nogrp
        tactic =>
          simp only [h_alEnd]
          sym =>
            fsteps_nogrp
            tactic =>
              rename_i mOut hmOut
              rw [zs_fd_initCtx_set_eq, hRrest] at hmOut
              exact hCont mOut (by
                dsimp only [zsFdInitCtxOfRel]
                rw [cecPairDescMem_eq_At, fdCtxMem_eq_At]
                fperm hmOut)

private theorem zs_fd_sep4_uniq {p0 p1 p2 p3 : BitVec 64} {l0 l2 : List UInt8}
    {d : CecPairDescState} {s : FdCtxState} {mA mB : Mem 64}
    (hA : (bytes p0 l0 ⋆ cecPairDescMem p1 d ⋆ bytes p2 l2 ⋆ fdCtxMem p3 s) mA)
    (hB : (bytes p0 l0 ⋆ cecPairDescMem p1 d ⋆ bytes p2 l2 ⋆ fdCtxMem p3 s) mB) :
    mA = mB := by
  rw [cecPairDescMem_eq_At, fdCtxMem_eq_At] at hA hB
  dsimp only [bytes] at hA hB
  rcases sep_iff.mp hA with ⟨a1, a2, rfl, _, ha1, rfl⟩
  rcases sep_iff.mp ha1 with ⟨a3, a4, rfl, _, ha3, rfl⟩
  rcases sep_iff.mp ha3 with ⟨a5, a6, rfl, _, rfl, rfl⟩
  rcases sep_iff.mp hB with ⟨b1, b2, rfl, _, hb1, rfl⟩
  rcases sep_iff.mp hb1 with ⟨b3, b4, rfl, _, hb3, rfl⟩
  rcases sep_iff.mp hb3 with ⟨b5, b6, rfl, _, rfl, rfl⟩
  rfl

private theorem zs_fd_delta_add (a b c : BitVec 64) : b + c = a + c + (b - a) := by
  rw [BitVec.add_comm a c, BitVec.add_assoc, BitVec.add_comm a (b - a), BitVec.sub_add_cancel,
    BitVec.add_comm]

private theorem zs_fd_parse_hdr_call (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {ρ : Placement} {packBs a0 a1 rmBs workBs : List UInt8}
    {d : CecPairDescState} {s : FdCtxState} {m : Mem 64} (isImpl : BitVec 32)
    (hV : ZSValidPlacement zsFdInitCfg ρ) (hsz0 : packBs.length = ρ.size 0)
    (hp : parseFdPairPack packBs = some (a0, a1, rmBs))
    (hs0 : s.aig0_ptr = ρ.base 0 + 32#64) (hsl0 : s.aig0_len = fdPackRd64 packBs 8)
    (hs1 : s.aig1_ptr = ρ.base 0 + 32#64 + fdPackRd64 packBs 8)
    (hsl1 : s.aig1_len = fdPackRd64 packBs 16)
    (hm : (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
      bytes (ρ.base 2) workBs ⋆ fdCtxMem (ρ.base 3) s) m) :
    ∃ (f : Nat) (ok : Bool) (s' : FdCtxState) (m' : Mem 64),
      interpFn cecFrontDoorReducerModule f zsFnFdParseHdr (ρ.base 3, isImpl, ()) m =
        .ok (ok, ()) m' ∧
      (ok = true → ∃ (hdr : AigerHdr) (pos : Nat),
        parseAigerHdr (if isImpl == 0#32 then a0 else a1) = some (hdr, pos) ∧
        (if isImpl == 0#32 then
          s' = { s with
            M0 := BitVec.ofNat 32 hdr.M, I0 := BitVec.ofNat 32 hdr.I,
            L0 := BitVec.ofNat 32 hdr.L, O0 := BitVec.ofNat 32 hdr.O,
            A0 := BitVec.ofNat 32 hdr.A, pos0 := BitVec.ofNat 64 pos }
        else
          s' = { s with
            M1 := BitVec.ofNat 32 hdr.M, I1 := BitVec.ofNat 32 hdr.I,
            L1 := BitVec.ofNat 32 hdr.L, O1 := BitVec.ofNat 32 hdr.O,
            A1 := BitVec.ofNat 32 hdr.A, pos1 := BitVec.ofNat 64 pos })) ∧
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
        bytes (ρ.base 2) workBs ⋆ fdCtxMem (ρ.base 3) s') m' := by
  have hfit0 : (ρ.base 0).toNat + packBs.length < 2 ^ 64 := by
    have hf := hV.fits 0 (by decide); omega
  obtain ⟨h32, ha0l, ha1l, hrml, hsum, hsp⟩ := zs_fd_pack_split_mem hp (by omega)
  have hfn : zsFnFdParseHdr ∈ cecFrontDoorReducerModule.fns := zs_fdReducer_mem_of_getElem? 6 rfl
  have hhas := zs_fdReducer_has_at 6 _ rfl hfn
  have hwp : Func.wp zsFdModEnv zsFnFdParseHdr.body (ρ.base 3, isImpl, ()) m
      (fun (ok, ()) m' => ∃ s',
        (ok = true → ∃ hdr pos,
          parseAigerHdr (if isImpl == 0#32 then a0 else a1) = some (hdr, pos) ∧
          (if isImpl == 0#32 then
            s' = { s with
              M0 := BitVec.ofNat 32 hdr.M, I0 := BitVec.ofNat 32 hdr.I,
              L0 := BitVec.ofNat 32 hdr.L, O0 := BitVec.ofNat 32 hdr.O,
              A0 := BitVec.ofNat 32 hdr.A, pos0 := BitVec.ofNat 64 pos }
          else
            s' = { s with
              M1 := BitVec.ofNat 32 hdr.M, I1 := BitVec.ofNat 32 hdr.I,
              L1 := BitVec.ofNat 32 hdr.L, O1 := BitVec.ofNat 32 hdr.O,
              A1 := BitVec.ofNat 32 hdr.A, pos1 := BitVec.ofNat 64 pos })) ∧
        (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
          bytes (ρ.base 2) workBs ⋆ fdCtxMem (ρ.base 3) s') m')
      (fun _ _ _ _ => False) := by
    apply hMod.ofModule.wp_mem hfn
    apply hhas
    by_cases h0 : (isImpl == 0#32) = true
    · have hptr0 : (ρ.base 0 + 32#64).toNat = (ρ.base 0).toNat + 32 := by
        rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨s, a0,
        bytes (ρ.base 0) (packBs.take 32) ⋆
        bytes (ρ.base 0 + 32#64 + fdPackRd64 packBs 8) a1 ⋆
        bytes (ρ.base 0 + 32#64 + fdPackRd64 packBs 8 + fdPackRd64 packBs 16) rmBs ⋆
        cecPairDescMem (ρ.base 1) d ⋆ bytes (ρ.base 2) workBs, ?_, ?_, ?_, ?_⟩
      · simp only [h0, ↓reduceIte, hsl0, ha0l]
      · simp only [h0, ↓reduceIte, hs0, hsl0, hptr0]; omega
      · simp only [h0, ↓reduceIte, hs0]
        rw [hsp (ρ.base 0)] at hm
        rw [bytesMem_eq_bytes _ _ (by omega)]
        fperm hm
      · intro ok s' m' hok hm'
        simp only [h0, ↓reduceIte, hs0] at hok hm' ⊢
        rw [bytesMem_eq_bytes _ _ (by omega)] at hm'
        refine ⟨s', hok, ?_⟩
        rw [hsp (ρ.base 0)]; fperm hm'
    · have h0f : (isImpl == 0#32) = false := Bool.eq_false_iff.mpr h0
      have hptr1 : (ρ.base 0 + 32#64 + fdPackRd64 packBs 8).toNat =
          (ρ.base 0).toNat + 32 + (fdPackRd64 packBs 8).toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      refine ⟨s, a1,
        bytes (ρ.base 0) (packBs.take 32) ⋆ bytes (ρ.base 0 + 32#64) a0 ⋆
        bytes (ρ.base 0 + 32#64 + fdPackRd64 packBs 8 + fdPackRd64 packBs 16) rmBs ⋆
        cecPairDescMem (ρ.base 1) d ⋆ bytes (ρ.base 2) workBs, ?_, ?_, ?_, ?_⟩
      · simp only [h0f, Bool.false_eq_true, ↓reduceIte, hsl1, ha1l]
      · simp only [h0f, Bool.false_eq_true, ↓reduceIte, hs1, hsl1, hptr1]; omega
      · simp only [h0f, Bool.false_eq_true, ↓reduceIte, hs1]
        rw [hsp (ρ.base 0)] at hm
        rw [bytesMem_eq_bytes _ _ (by omega)]
        fperm hm
      · intro ok s' m' hok hm'
        simp only [h0f, Bool.false_eq_true, ↓reduceIte, hs1] at hok hm' ⊢
        rw [bytesMem_eq_bytes _ _ (by omega)] at hm'
        refine ⟨s', hok, ?_⟩
        rw [hsp (ρ.base 0)]; fperm hm'
  obtain ⟨f, ⟨ok, ⟨⟩⟩, m', hr, s', hok, hm'⟩ := zs_fdReducer_wp_term hMod hfn hwp
  exact ⟨f, ok, s', m', hr, hok, hm'⟩

private theorem zs_fd_scan_rmap_call (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {ρ : Placement} {packBs a0 a1 rmBs workBs : List UInt8}
    {d : CecPairDescState} {s : FdCtxState} {m : Mem 64}
    (hV : ZSValidPlacement zsFdInitCfg ρ) (hsz0 : packBs.length = ρ.size 0)
    (hp : parseFdPairPack packBs = some (a0, a1, rmBs))
    (hsr : s.rmap_ptr = ρ.base 0 + 32#64 + fdPackRd64 packBs 8 + fdPackRd64 packBs 16)
    (hsrl : s.rmap_len = fdPackRd64 packBs 24)
    (hm : (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
      bytes (ρ.base 2) workBs ⋆ fdCtxMem (ρ.base 3) s) m) :
    ∃ (f : Nat) (ok : Bool) (s' : FdCtxState) (m' : Mem 64),
      interpFn cecFrontDoorReducerModule f zsFnFdScanRmap (ρ.base 3, ()) m =
        .ok (ok, ()) m' ∧
      (ok = true → ∃ rm : RMap,
        parseRMap rmBs s.I0.toNat s.L0.toNat s.L1.toNat = some rm ∧
        s' = { s with
          n_free := BitVec.ofNat 32 rm.nFree,
          n_mapped := BitVec.ofNat 32 (fdNMapped rm),
          n_pi_const := BitVec.ofNat 32 rm.piConsts.length }) ∧
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
        bytes (ρ.base 2) workBs ⋆ fdCtxMem (ρ.base 3) s') m' := by
  have hfit0 : (ρ.base 0).toNat + packBs.length < 2 ^ 64 := by
    have hf := hV.fits 0 (by decide); omega
  have hnn0 : ρ.base 0 ≠ 0#64 := hV.nonnull 0 (by decide)
  have hpos0 : 0 < (ρ.base 0).toNat := Nat.pos_of_ne_zero fun hz => hnn0 (BitVec.eq_of_toNat_eq hz)
  obtain ⟨h32, ha0l, ha1l, hrml, hsum, hsp⟩ := zs_fd_pack_split_mem hp (by omega)
  have hptr : s.rmap_ptr.toNat =
      (ρ.base 0).toNat + 32 + (fdPackRd64 packBs 8).toNat + (fdPackRd64 packBs 16).toNat := by
    rw [hsr, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hfn : zsFnFdScanRmap ∈ cecFrontDoorReducerModule.fns := zs_fdReducer_mem_of_getElem? 12 rfl
  have hhas := zs_fdReducer_has_at 12 _ rfl hfn
  have hwp : Func.wp zsFdModEnv zsFnFdScanRmap.body (ρ.base 3, ()) m
      (fun (ok, ()) m' => ∃ s',
        (ok = true → ∃ rm : RMap,
          parseRMap rmBs s.I0.toNat s.L0.toNat s.L1.toNat = some rm ∧
          s' = { s with
            n_free := BitVec.ofNat 32 rm.nFree,
            n_mapped := BitVec.ofNat 32 (fdNMapped rm),
            n_pi_const := BitVec.ofNat 32 rm.piConsts.length }) ∧
        (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) d ⋆
          bytes (ρ.base 2) workBs ⋆ fdCtxMem (ρ.base 3) s') m')
      (fun _ _ _ _ => False) := by
    apply hMod.ofModule.wp_mem hfn
    apply hhas
    refine ⟨s, rmBs,
      bytes (ρ.base 0) (packBs.take 32) ⋆ bytes (ρ.base 0 + 32#64) a0 ⋆
      bytes (ρ.base 0 + 32#64 + fdPackRd64 packBs 8) a1 ⋆
      cecPairDescMem (ρ.base 1) d ⋆ bytes (ρ.base 2) workBs, ?_, ?_, ?_, ?_⟩
    · rw [hsrl, hrml]
    · intro _
      refine ⟨fun hz => by have h0 : s.rmap_ptr.toNat = 0 := (by rw [hz]; rfl); omega, ?_⟩
      rw [hptr, hsrl]; omega
    · rw [hsp (ρ.base 0)] at hm
      rw [hsr, bytesMem_eq_bytes _ _ (by omega)]
      fperm hm
    · intro ok s' m' hok hm'
      rw [hsr, bytesMem_eq_bytes _ _ (by omega)] at hm'
      refine ⟨s', hok, ?_⟩
      rw [hsp (ρ.base 0)]; fperm hm'
  obtain ⟨f, ⟨ok, ⟨⟩⟩, m', hr, s', hok, hm'⟩ := zs_fdReducer_wp_term hMod hfn hwp
  exact ⟨f, ok, s', m', hr, hok, hm'⟩

private theorem zs_fd_init_ctx_cont_of_runs {Γ : Env} {cx : BitVec 64}
    {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {ok0 : Bool} {m1 : Mem 64}
    (hcall0 : ∀ Q', Q' (ok0, ()) m1 →
      Γ "fd_parse_aig_hdr" [i64, i32] [.bool] (cx, 0#32, ()) m0 Q' X)
    (hfalse0 : ok0 = false → Q (0#64, ()) m1)
    (htrue0 : ok0 = true →
      ∃ (ok1 : Bool) (m2 : Mem 64),
        (∀ Q', Q' (ok1, ()) m2 →
          Γ "fd_parse_aig_hdr" [i64, i32] [.bool] (cx, 1#32, ()) m1 Q' X) ∧
        (ok1 = false → Q (0#64, ()) m2) ∧
        (ok1 = true →
          ∃ (s2 : FdCtxState) (R2 : Mem 64 → Prop),
            (fdCtxMem cx s2 ⋆ R2) m2 ∧
            (s2.I0 ≠ s2.I1 ∨ s2.O0 ≠ s2.O1 ∨ 65536 < s2.O0.toNat → Q (0#64, ()) m2) ∧
            (s2.I0 = s2.I1 → s2.O0 = s2.O1 → s2.O0.toNat ≤ 65536 →
              ∃ (okRm : Bool) (m3 : Mem 64),
                (∀ Q', Q' (okRm, ()) m3 → Γ "fd_scan_rmap" [i64] [.bool] (cx, ()) m2 Q' X) ∧
                (okRm = false → Q (0#64, ()) m3) ∧
                (okRm = true →
                  ∃ (okLay : Bool) (m4 : Mem 64),
                    (∀ Q', Q' (okLay, ()) m4 → Γ "fd_setup_layout" [i64] [.bool] (cx, ()) m3 Q' X) ∧
                    (okLay = false → Q (0#64, ()) m4) ∧
                    (okLay = true → Q (cx, ()) m4))))) :
    wp Γ Q X (zsFdInitCtxCont cx) m0 := by
  unfold zsFdInitCtxCont
  apply wp_call_of_spec
  apply hcall0
  rw [wp_jnz]; dsimp only [Arg.val_var]
  cases ok0 with
  | false => exact ⟨fun h => (by cases h), fun _ => by rw [wp_ret]; exact hfalse0 rfl⟩
  | true =>
    refine ⟨fun _ => ?_, fun h => (by cases h)⟩
    obtain ⟨ok1, m2, hcall1, hfalse1, htrue1⟩ := htrue0 rfl
    apply wp_call_of_spec
    apply hcall1
    rw [wp_jnz]; dsimp only [Arg.val_var]
    cases ok1 with
    | false => exact ⟨fun h => (by cases h), fun _ => by rw [wp_ret]; exact hfalse1 rfl⟩
    | true =>
      refine ⟨fun _ => ?_, fun h => (by cases h)⟩
      obtain ⟨s2, R2, hm2, hbadIO, hgoodIO⟩ := htrue1 rfl
      have hm2A : (Eq ((toFdCtx s2).At cx) ⋆ R2) m2 := by rwa [fdCtxMem_eq_At] at hm2
      sym =>
        fsteps_nogrp
        · tactic => exact hbadIO (Or.inl ‹_›)
        · tactic => exact hbadIO (Or.inr (Or.inl ‹_›))
        · tactic =>
            have hlt : BitVec.toNat (65536 : BitVec 32) < s2.O0.toNat := ‹_›
            rw [show (65536 : BitVec 32).toNat = 65536 from rfl] at hlt
            exact hbadIO (Or.inr (Or.inr hlt))
        · tactic =>
            have hng : ¬ BitVec.toNat (65536 : BitVec 32) < s2.O0.toNat := ‹_›
            rw [show (65536 : BitVec 32).toNat = 65536 from rfl] at hng
            obtain ⟨okRm, m3, hcallRm, hfalseRm, htrueRm⟩ :=
              hgoodIO ‹_› ‹_› (Nat.le_of_not_lt hng)
            apply wp_call_of_spec
            apply hcallRm
            rw [wp_jnz]; dsimp only [Arg.val_var]
            cases okRm with
            | false => exact ⟨fun h => (by cases h), fun _ => by rw [wp_ret]; exact hfalseRm rfl⟩
            | true =>
              refine ⟨fun _ => ?_, fun h => (by cases h)⟩
              obtain ⟨okLay, m4, hcallLay, hfalseLay, htrueLay⟩ := htrueRm rfl
              apply wp_call_of_spec
              apply hcallLay
              rw [wp_jnz]; dsimp only [Arg.val_var]
              cases okLay with
              | false => exact ⟨fun h => (by cases h), fun _ => by rw [wp_ret]; exact hfalseLay rfl⟩
              | true => exact ⟨fun _ => by rw [wp_ret]; exact htrueLay rfl, fun h => (by cases h)⟩

private theorem zs_fd_init_memRel {ρa ρb : Placement} {packBs : List UInt8}
    {usable : Nat} {l0 l1 l2 wCap : BitVec 64} {ma mb : Mem 64}
    (hVa : ZSValidPlacement zsFdInitCfg ρa) (hVb : ZSValidPlacement zsFdInitCfg ρb)
    (hsza0 : packBs.length = ρa.size 0) (hsza1 : 64 = ρa.size 1)
    (hsza2 : usable = ρa.size 2) (hsza3 : 200 = ρa.size 3)
    (hszab : ∀ r < 4, ρa.size r = ρb.size r)
    (hma : (bytes (ρa.base 0) packBs ⋆ cecPairDescMem (ρa.base 1) (zsFdDescOfRel ρa l0 l1 l2 wCap) ⋆
      bytes (ρa.base 2) (List.replicate usable 0) ⋆
      fdCtxMem (ρa.base 3) (zsFdInitCtxOfRel ρa l0 l1 l2 wCap)) ma)
    (hmb : (bytes (ρb.base 0) packBs ⋆ cecPairDescMem (ρb.base 1) (zsFdDescOfRel ρb l0 l1 l2 wCap) ⋆
      bytes (ρb.base 2) (List.replicate usable 0) ⋆
      fdCtxMem (ρb.base 3) (zsFdInitCtxOfRel ρb l0 l1 l2 wCap)) mb) :
    ZSMemRel zsFdInitCfg ρa ρb ma mb := by
  refine zs_fd_build_memRel (Or.inl ⟨rfl, rfl⟩) hVa hVb hszab
    (s₁ := zsFdInitCtxOfRel ρa l0 l1 l2 wCap) (s₂ := zsFdInitCtxOfRel ρb l0 l1 l2 wCap)
    hsza0 hsza1 (by rw [List.length_replicate, hsza2]) hsza3 rfl
    (fun q hq _ => by match q with
      | 1 | 2 | 4 | 5 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => rfl
      | 0 | 3 | 6 | 8 => cases ‹_›
      | _ + 17 => omega)
    (fun q hq hne => by
      match q with
      | 0 => exact ⟨by decide, zs_fd_delta_add (ρa.base 0) (ρb.base 0) 32#64⟩
      | 3 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 0 + 32#64 + l0 = ρa.base 0 + 32#64 + l0 + (ρb.base 0 - ρa.base 0)
        simpa only [BitVec.add_assoc] using zs_fd_delta_add (ρa.base 0) (ρb.base 0) (32#64 + l0)
      | 6 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 0 + 32#64 + l0 + l1 = ρa.base 0 + 32#64 + l0 + l1 + (ρb.base 0 - ρa.base 0)
        simpa only [BitVec.add_assoc] using
          zs_fd_delta_add (ρa.base 0) (ρb.base 0) (32#64 + (l0 + l1))
      | 8 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 2 = ρa.base 2 + (ρb.base 2 - ρa.base 2)
        rw [BitVec.add_comm (ρa.base 2), BitVec.sub_add_cancel]
      | 1 | 2 | 4 | 5 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => exact absurd rfl hne
      | _ + 17 => omega) hma hmb

private theorem zs_fd_run_memRel {ρa ρb : Placement} {packBs : List UInt8}
    {usable : Nat} {l0 l1 l2 wCap : BitVec 64} {hdr0 hdr1 : AigerHdr} {pos0 pos1 : Nat}
    {rm : RMap} {ma mb : Mem 64}
    (hVa : ZSValidPlacement zsFdRunCfg ρa) (hVb : ZSValidPlacement zsFdRunCfg ρb)
    (hsza0 : packBs.length = ρa.size 0) (hsza1 : 64 = ρa.size 1)
    (hsza2 : usable = ρa.size 2) (hsza3 : 200 = ρa.size 3)
    (hszab : ∀ r < 4, ρa.size r = ρb.size r)
    (hma : (bytes (ρa.base 0) packBs ⋆ cecPairDescMem (ρa.base 1) (zsFdDescOfRel ρa l0 l1 l2 wCap) ⋆
      bytes (ρa.base 2) (List.replicate usable 0) ⋆
      fdCtxMem (ρa.base 3) (zsFdPostInitState ρa l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)) ma)
    (hmb : (bytes (ρb.base 0) packBs ⋆ cecPairDescMem (ρb.base 1) (zsFdDescOfRel ρb l0 l1 l2 wCap) ⋆
      bytes (ρb.base 2) (List.replicate usable 0) ⋆
      fdCtxMem (ρb.base 3) (zsFdPostInitState ρb l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)) mb) :
    ZSMemRel zsFdRunCfg ρa ρb ma mb := by
  let sa := zsFdPostInitState ρa l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm
  let sb := zsFdPostInitState ρb l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm
  have hu32 : sa.u32s = sb.u32s := by
    dsimp only [sa, sb, zsFdPostInitState, zsFdInitCtxOfRel, FdCtxState.u32s]
  refine zs_fd_build_memRel (Or.inr ⟨rfl, rfl⟩) hVa hVb hszab
    (s₁ := sa) (s₂ := sb)
    hsza0 hsza1 (by rw [List.length_replicate, hsza2]) hsza3 hu32
    (fun q hq _ => by match q with
      | 1 | 2 | 4 | 5 | 7 | 9 | 10 =>
        dsimp only [sa, sb, zsFdPostInitState, zsFdInitCtxOfRel, FdCtxState.u64s]; rfl
      | 0 | 3 | 6 | 8 | 11 | 12 | 13 | 14 | 15 | 16 => cases ‹_›
      | _ + 17 => omega)
    (fun q hq hne => by
      let nG := hdr0.A + hdr1.A
      let nO := if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm
      let off := BitVec.ofNat 64 (align8Nat (20 + 8 * nG + 8 * nO))
      let sPi := BitVec.ofNat 64 (align8Nat (4 * hdr0.I))
      let sR1 := BitVec.ofNat 64 (align8Nat (4 * hdr1.L))
      let sL0 := BitVec.ofNat 64 (align8Nat (4 * hdr0.L))
      let sO0 := BitVec.ofNat 64 (align8Nat (4 * hdr0.O))
      have hd2 : ∀ (c : BitVec 64),
          ρb.base 2 + c = ρa.base 2 + c + (ρb.base 2 - ρa.base 2) :=
        fun c => zs_fd_delta_add (ρa.base 2) (ρb.base 2) c
      match q with
      | 0 => exact ⟨by decide, zs_fd_delta_add (ρa.base 0) (ρb.base 0) 32#64⟩
      | 3 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 0 + 32#64 + l0 = ρa.base 0 + 32#64 + l0 + (ρb.base 0 - ρa.base 0)
        simpa only [BitVec.add_assoc] using zs_fd_delta_add (ρa.base 0) (ρb.base 0) (32#64 + l0)
      | 6 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 0 + 32#64 + l0 + l1 = ρa.base 0 + 32#64 + l0 + l1 + (ρb.base 0 - ρa.base 0)
        simpa only [BitVec.add_assoc] using
          zs_fd_delta_add (ρa.base 0) (ρb.base 0) (32#64 + (l0 + l1))
      | 8 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 2 = ρa.base 2 + (ρb.base 2 - ρa.base 2)
        rw [BitVec.add_comm (ρa.base 2), BitVec.sub_add_cancel]
      | 11 => exact ⟨by decide, hd2 off⟩
      | 12 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 2 + off + sPi = ρa.base 2 + off + sPi + (ρb.base 2 - ρa.base 2)
        simpa only [BitVec.add_assoc] using hd2 (off + sPi)
      | 13 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 2 + off + sPi + sR1 = ρa.base 2 + off + sPi + sR1 + (ρb.base 2 - ρa.base 2)
        simpa only [BitVec.add_assoc] using hd2 (off + (sPi + sR1))
      | 14 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 2 + off + sPi + sR1 + sL0 =
          ρa.base 2 + off + sPi + sR1 + sL0 + (ρb.base 2 - ρa.base 2)
        simpa only [BitVec.add_assoc] using hd2 (off + (sPi + (sR1 + sL0)))
      | 15 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 2 + off + sPi + sR1 + sL0 + sO0 =
          ρa.base 2 + off + sPi + sR1 + sL0 + sO0 + (ρb.base 2 - ρa.base 2)
        simpa only [BitVec.add_assoc] using hd2 (off + (sPi + (sR1 + (sL0 + sO0))))
      | 16 =>
        refine ⟨by decide, ?_⟩
        change ρb.base 2 + off + sPi + sR1 + sL0 + sO0 + sR1 =
          ρa.base 2 + off + sPi + sR1 + sL0 + sO0 + sR1 + (ρb.base 2 - ρa.base 2)
        simpa only [BitVec.add_assoc] using hd2 (off + (sPi + (sR1 + (sL0 + (sO0 + sR1)))))
      | 1 | 2 | 4 | 5 | 7 | 9 | 10 => exact absurd rfl hne
      | _ + 17 => omega) hma hmb

private theorem zs_fd_countFreeBefore_le (arr : Array RMapEntry) (n : Nat) :
    countFreeBefore arr n ≤ n := by
  have hfold : ∀ (l : List RMapEntry) (acc : Nat),
      l.foldl (fun a e => match e with | .free => a + 1 | _ => a) acc ≤ acc + l.length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons e tl ih =>
      intro acc
      cases e <;> simp only [List.foldl_cons, List.length_cons] <;>
        have := ih (acc + 1) <;> have := ih acc <;> omega
  have h := hfold (arr.toList.take n) 0
  unfold countFreeBefore
  exact Nat.le_trans h (by rw [List.length_take]; omega)

private theorem zs_fd_setup_layout_call (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {r0 r1 r2 : BitVec 64}
    {packBs : List UInt8} {hintsLen workCap : Nat}
    {hdr0 hdr1 : AigerHdr} {pos0 pos1 : Nat} {rm : RMap} {m3 : Mem 64}
    (h264 : 264 ≤ workCap)
    (hV3 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement r0 r1 r2 packBs.length hintsLen workCap))
    (hpr0 : hdr0.M ≤ aigerMaxM ∧ hdr0.M = hdr0.I + hdr0.L + hdr0.A)
    (hpr1 : hdr1.M ≤ aigerMaxM ∧ hdr1.M = hdr1.I + hdr1.L + hdr1.A)
    (hOle : hdr0.O ≤ 65536) (hFrLe : rm.nFree ≤ hdr1.L) (hMapLe : fdNMapped rm ≤ hdr1.L)
    (hm3 :
      let usable := ((workCap - 64) / 8) * 8 - 200
      let ρ := zsFdPlacement r0 r2 packBs.length usable
      let l0 := fdPackRd64 packBs 8; let l1 := fdPackRd64 packBs 16
      let l2 := fdPackRd64 packBs 24; let wCap := BitVec.ofNat 64 (workCap - 64)
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
        bytes (ρ.base 2) (List.replicate usable 0) ⋆
        fdCtxMem (ρ.base 3)
          { zsFdInitCtxOfRel ρ l0 l1 l2 wCap with
            pos0 := BitVec.ofNat 64 pos0, pos1 := BitVec.ofNat 64 pos1,
            M0 := BitVec.ofNat 32 hdr0.M, I0 := BitVec.ofNat 32 hdr0.I,
            L0 := BitVec.ofNat 32 hdr0.L, O0 := BitVec.ofNat 32 hdr0.O,
            A0 := BitVec.ofNat 32 hdr0.A, M1 := BitVec.ofNat 32 hdr1.M,
            I1 := BitVec.ofNat 32 hdr1.I, L1 := BitVec.ofNat 32 hdr1.L,
            O1 := BitVec.ofNat 32 hdr1.O, A1 := BitVec.ofNat 32 hdr1.A,
            n_free := BitVec.ofNat 32 rm.nFree, n_mapped := BitVec.ofNat 32 (fdNMapped rm),
            n_pi_const := BitVec.ofNat 32 rm.piConsts.length }) m3) :
    let usable := ((workCap - 64) / 8) * 8 - 200
    let ρ := zsFdPlacement r0 r2 packBs.length usable
    let l0 := fdPackRd64 packBs 8; let l1 := fdPackRd64 packBs 16
    let l2 := fdPackRd64 packBs 24; let wCap := BitVec.ofNat 64 (workCap - 64)
    let nPi := hdr0.I + hdr0.L + rm.nFree
    let nG := hdr0.A + hdr1.A
    let nO := if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm
    let need := align8Nat (20 + 8 * nG + 8 * nO) + align8Nat (4 * hdr0.I) +
      align8Nat (4 * hdr1.L) + align8Nat (4 * hdr0.L) + align8Nat (4 * hdr0.O) +
      align8Nat (4 * hdr1.L) + align8Nat (4 * hdr0.O)
    let okLay := decide (nO ≤ fdCecMaxOutNat ∧ nPi + 1 + nG < fdCecMaxNodesNat ∧ need ≤ usable)
    ∃ fL m4, interpFn cecFrontDoorReducerModule fL zsFnFdSetupLayout (ρ.base 3, ()) m3 =
      .ok (okLay, ()) m4 ∧
      (okLay = true →
        (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
          bytes (ρ.base 2) (List.replicate usable 0) ⋆
          fdCtxMem (ρ.base 3)
            (zsFdPostInitState ρ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)) m4) := by
  intro usable ρ l0 l1 l2 wCap nPi nG nO need okLay
  have hV := zsFdPlacement_valid h264 hV3
  have hfit2 : (ρ.base 2).toNat + usable < 2 ^ 64 := hV.fits 2 (by decide)
  have hI0_bv : (BitVec.ofNat 32 hdr0.I).toNat = hdr0.I := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold aigerMaxM at hpr0; omega)]
  have hL0_bv : (BitVec.ofNat 32 hdr0.L).toNat = hdr0.L := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold aigerMaxM at hpr0; omega)]
  have hO0_bv : (BitVec.ofNat 32 hdr0.O).toNat = hdr0.O := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hA0_bv : (BitVec.ofNat 32 hdr0.A).toNat = hdr0.A := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold aigerMaxM at hpr0; omega)]
  have hL1_bv : (BitVec.ofNat 32 hdr1.L).toNat = hdr1.L := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold aigerMaxM at hpr1; omega)]
  have hA1_bv : (BitVec.ofNat 32 hdr1.A).toNat = hdr1.A := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold aigerMaxM at hpr1; omega)]
  have hFr_bv : (BitVec.ofNat 32 rm.nFree).toNat = rm.nFree := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold aigerMaxM at hpr1; omega)]
  have hMap_bv : (BitVec.ofNat 32 (fdNMapped rm)).toNat = fdNMapped rm := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold aigerMaxM at hpr1; omega)]
  let sPre : FdCtxState :=
    { zsFdInitCtxOfRel ρ l0 l1 l2 wCap with
      pos0 := BitVec.ofNat 64 pos0, pos1 := BitVec.ofNat 64 pos1,
      M0 := BitVec.ofNat 32 hdr0.M, I0 := BitVec.ofNat 32 hdr0.I,
      L0 := BitVec.ofNat 32 hdr0.L, O0 := BitVec.ofNat 32 hdr0.O,
      A0 := BitVec.ofNat 32 hdr0.A, M1 := BitVec.ofNat 32 hdr1.M,
      I1 := BitVec.ofNat 32 hdr1.I, L1 := BitVec.ofNat 32 hdr1.L,
      O1 := BitVec.ofNat 32 hdr1.O, A1 := BitVec.ofNat 32 hdr1.A,
      n_free := BitVec.ofNat 32 rm.nFree, n_mapped := BitVec.ofNat 32 (fdNMapped rm),
      n_pi_const := BitVec.ofNat 32 rm.piConsts.length }
  have hUs : sPre.work_ptr.toNat + usable = (ρ.base 3).toNat := by
    change (ρ.base 2).toNat + usable = (ρ.base 2 + BitVec.ofNat 64 usable).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  dsimp only at hm3
  have hm3' : (fdCtxMem (ρ.base 3) sPre ⋆
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
        bytes (ρ.base 2) (List.replicate usable 0))) m3 := by fperm hm3
  have hwpL : Func.wp (Env.ofModule cecFrontDoorReducerModule
      (fdReducerEnv.orRun cecFrontDoorReducerModule)) fd_setup_layout_body (ρ.base 3, ()) m3
      (fun r m4 => r = (okLay, ()) ∧
        (okLay = true →
          (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
            bytes (ρ.base 2) (List.replicate usable 0) ⋆
            fdCtxMem (ρ.base 3)
              (zsFdPostInitState ρ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)) m4))
      (fun _ _ _ _ => False) := by
    refine zs_fd_setup_layout_step (s := sPre) (usable := usable) hUs
      (by dsimp only [sPre]; rw [hI0_bv]; unfold fdAigerMaxMNat aigerMaxM at *; omega)
      (by dsimp only [sPre]; rw [hL0_bv]; unfold fdAigerMaxMNat aigerMaxM at *; omega)
      (by dsimp only [sPre]; rw [hA0_bv]; unfold fdAigerMaxMNat aigerMaxM at *; omega)
      (by dsimp only [sPre]; rw [hL1_bv]; unfold fdAigerMaxMNat aigerMaxM at *; omega)
      (by dsimp only [sPre]; rw [hA1_bv]; unfold fdAigerMaxMNat aigerMaxM at *; omega)
      (by dsimp only [sPre]; rw [hO0_bv]; unfold fdCecMaxOutNat; omega)
      (by dsimp only [sPre]; rw [hFr_bv, hL1_bv]; exact hFrLe)
      hm3' ?_
    dsimp only [sPre]
    simp only [hI0_bv, hL0_bv, hA0_bv, hL1_bv, hA1_bv, hO0_bv, hFr_bv, hMap_bv]
    refine ⟨fun hf => ⟨?_, fun ht => ?_⟩, fun ht m4 hm4 => ⟨?_, fun _ => ?_⟩⟩
    · change (false, ()) = (okLay, ())
      dsimp only [okLay, nO, nPi, nG, need]
      exact congrArg (·, ()) hf.symm
    · dsimp only [okLay, nO, nPi, nG, need] at ht
      rw [ht] at hf; cases hf
    · change (true, ()) = (okLay, ())
      dsimp only [okLay, nO, nPi, nG, need]
      exact congrArg (·, ()) ht.symm
    · change (fdCtxMem (ρ.base 3)
        (zsFdPostInitState ρ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm) ⋆ _) m4 at hm4
      fperm hm4
  obtain ⟨fL, rL, m4, hrL, hrr, hpost⟩ :=
    zs_fd_reducer_orRun_term hMod (zs_fdReducer_mem_of_getElem? 13 rfl) hwpL
  exact ⟨fL, m4, hrr ▸ hrL, hpost⟩

private theorem zs_fd_init_ctx_exec (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {r0 r1 r2 : BitVec 64} {packBs a0 a1 rmBs : List UInt8}
    {hintsLen workCap : Nat} {m m0 : Mem 64} {ret : BitVec 64} {P : Mem 64 → Prop}
    (h264 : 264 ≤ workCap)
    (hV3 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement r0 r1 r2 packBs.length hintsLen workCap))
    (hp : parseFdPairPack packBs = some (a0, a1, rmBs))
    (hm :
      let usable := ((workCap - 64) / 8) * 8 - 200
      let ρ := zsFdPlacement r0 r2 packBs.length usable
      let l0 := fdPackRd64 packBs 8; let l1 := fdPackRd64 packBs 16
      let l2 := fdPackRd64 packBs 24; let wCap := BitVec.ofNat 64 (workCap - 64)
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
        bytes (ρ.base 2) (List.replicate usable 0) ⋆
        fdCtxMem (ρ.base 3) zsFdZeroCtxState) m)
    (hm0 :
      let usable := ((workCap - 64) / 8) * 8 - 200
      let ρ := zsFdPlacement r0 r2 packBs.length usable
      let l0 := fdPackRd64 packBs 8; let l1 := fdPackRd64 packBs 16
      let l2 := fdPackRd64 packBs 24; let wCap := BitVec.ofNat 64 (workCap - 64)
      (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
        bytes (ρ.base 2) (List.replicate usable 0) ⋆
        fdCtxMem (ρ.base 3) (zsFdInitCtxOfRel ρ l0 l1 l2 wCap)) m0)
    (hC :
      let usable := ((workCap - 64) / 8) * 8 - 200
      wp (Env.ofModule cecFrontDoorReducerModule
          (fdReducerEnv.orRun cecFrontDoorReducerModule))
        (fun r m' => r = (ret, ()) ∧ P m') (fun _ _ _ _ => False)
        (zsFdInitCtxCont ((zsFdPlacement r0 r2 packBs.length usable).base 3)) m0) :
    let usable := ((workCap - 64) / 8) * 8 - 200
    ∃ f m', interpFn cecFrontDoorReducerModule f zsFnFdInitCtx
      ((zsFdPlacement r0 r2 packBs.length usable).base 1, ()) m = .ok (ret, ()) m' ∧ P m' := by
  have hwp := zs_fd_init_ctx_setup_mem h264 hV3 hp hm (fun m0' hm0' => by
    rw [zs_fd_sep4_uniq hm0' hm0]; exact hC)
  obtain ⟨f, r, m', hr, hrr, hPm⟩ :=
    zs_fd_reducer_orRun_term hMod (zs_fdReducer_mem_of_getElem? 17 rfl) hwp
  exact ⟨f, m', hrr ▸ hr, hPm⟩

public theorem zs_fd_init_ctx_reloc (hMod : ModuleOk fdReducerEnv cecFrontDoorReducerModule)
    {r0₁ r1₁ r2₁ r0₂ r1₂ r2₂ : BitVec 64}
    {packBs a0 a1 rmBs : List UInt8} {hintsLen workCap : Nat} {m₁ m₂ : Mem 64}
    (h264 : 264 ≤ workCap)
    (hV3₁ : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement r0₁ r1₁ r2₁ packBs.length hintsLen workCap))
    (hV3₂ : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement r0₂ r1₂ r2₂ packBs.length hintsLen workCap))
    (hp : parseFdPairPack packBs = some (a0, a1, rmBs))
    (hm₁ :
      let usable := ((workCap - 64) / 8) * 8 - 200
      let ρ₁ := zsFdPlacement r0₁ r2₁ packBs.length usable
      let l0 := fdPackRd64 packBs 8
      let l1 := fdPackRd64 packBs 16
      let l2 := fdPackRd64 packBs 24
      let wCap := BitVec.ofNat 64 (workCap - 64)
      (bytes (ρ₁.base 0) packBs ⋆ cecPairDescMem (ρ₁.base 1) (zsFdDescOfRel ρ₁ l0 l1 l2 wCap) ⋆
        bytes (ρ₁.base 2) (List.replicate usable 0) ⋆
        fdCtxMem (ρ₁.base 3) zsFdZeroCtxState) m₁)
    (hm₂ :
      let usable := ((workCap - 64) / 8) * 8 - 200
      let ρ₂ := zsFdPlacement r0₂ r2₂ packBs.length usable
      let l0 := fdPackRd64 packBs 8
      let l1 := fdPackRd64 packBs 16
      let l2 := fdPackRd64 packBs 24
      let wCap := BitVec.ofNat 64 (workCap - 64)
      (bytes (ρ₂.base 0) packBs ⋆ cecPairDescMem (ρ₂.base 1) (zsFdDescOfRel ρ₂ l0 l1 l2 wCap) ⋆
        bytes (ρ₂.base 2) (List.replicate usable 0) ⋆
        fdCtxMem (ρ₂.base 3) zsFdZeroCtxState) m₂) :
    let usable := ((workCap - 64) / 8) * 8 - 200
    let ρ₁ := zsFdPlacement r0₁ r2₁ packBs.length usable
    let ρ₂ := zsFdPlacement r0₂ r2₂ packBs.length usable
    let l0 := fdPackRd64 packBs 8
    let l1 := fdPackRd64 packBs 16
    let l2 := fdPackRd64 packBs 24
    let wCap := BitVec.ofNat 64 (workCap - 64)
    ∃ (f₁ f₂ : Nat) (ret₁ ret₂ : BitVec 64) (m₁' m₂' : Mem 64),
      interpFn cecFrontDoorReducerModule f₁ ⟨"fd_init_ctx", [i64], [i64], fd_init_ctx_body⟩
        (ρ₁.base 1, ()) m₁ = .ok (ret₁, ()) m₁' ∧
      interpFn cecFrontDoorReducerModule f₂ ⟨"fd_init_ctx", [i64], [i64], fd_init_ctx_body⟩
        (ρ₂.base 1, ()) m₂ = .ok (ret₂, ()) m₂' ∧
      ((ret₁ = 0#64 ∧ ret₂ = 0#64) ∨
       (ret₁ = ρ₁.base 3 ∧ ret₂ = ρ₂.base 3 ∧
        ∃ (ρm : Placement) (mm' : Mem 64) (hdr0 hdr1 : AigerHdr) (pos0 pos1 : Nat) (rm : RMap),
          ZSGoodPair zsFdRunCfg ρ₁ ρm ∧ ZSGoodPair zsFdRunCfg ρm ρ₂ ∧
          ZSMemRel zsFdRunCfg ρ₁ ρm m₁' mm' ∧ ZSMemRel zsFdRunCfg ρm ρ₂ mm' m₂' ∧
          parseAigerHdr a0 = some (hdr0, pos0) ∧ parseAigerHdr a1 = some (hdr1, pos1) ∧
          parseRMap rmBs hdr0.I hdr0.L hdr1.L = some rm ∧
          hdr0.I = hdr1.I ∧ hdr0.O = hdr1.O ∧ hdr0.O ≤ fdCecMaxOutNat ∧
          (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm) ≤ fdCecMaxOutNat ∧
          hdr0.I + hdr0.L + rm.nFree + 1 + (hdr0.A + hdr1.A) < fdCecMaxNodesNat ∧
          align8Nat (20 + 8 * (hdr0.A + hdr1.A) +
            8 * (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm)) +
            align8Nat (4 * hdr0.I) + align8Nat (4 * hdr1.L) + align8Nat (4 * hdr0.L) +
            align8Nat (4 * hdr0.O) + align8Nat (4 * hdr1.L) + align8Nat (4 * hdr0.O) ≤ usable ∧
          (bytes (ρ₁.base 0) packBs ⋆ cecPairDescMem (ρ₁.base 1) (zsFdDescOfRel ρ₁ l0 l1 l2 wCap) ⋆
            bytes (ρ₁.base 2) (List.replicate usable 0) ⋆
            fdCtxMem (ρ₁.base 3) (zsFdPostInitState ρ₁ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)) m₁' ∧
          (bytes (ρm.base 0) packBs ⋆ cecPairDescMem (ρm.base 1) (zsFdDescOfRel ρm l0 l1 l2 wCap) ⋆
            bytes (ρm.base 2) (List.replicate usable 0) ⋆
            fdCtxMem (ρm.base 3) (zsFdPostInitState ρm l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)) mm' ∧
          (bytes (ρ₂.base 0) packBs ⋆ cecPairDescMem (ρ₂.base 1) (zsFdDescOfRel ρ₂ l0 l1 l2 wCap) ⋆
            bytes (ρ₂.base 2) (List.replicate usable 0) ⋆
            fdCtxMem (ρ₂.base 3)
              (zsFdPostInitState ρ₂ l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)) m₂')) := by
  intro usable ρ₁ ρ₂ l0 l1 l2 wCap
  have hV₁ := zsFdPlacement_valid h264 hV3₁
  have hV₂ := zsFdPlacement_valid h264 hV3₂
  have hsz12 : ∀ r < zsFdInitCfg.numRegions, ρ₁.size r = ρ₂.size r := by
    intro r hr
    match r with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => simp [zsFdInitCfg, ZSCfg.numRegions] at hr; omega
  obtain ⟨ρm, hVm, hsz_m1, _, _, _, _, _, hG1, hG2⟩ :=
    ZSGoodPair.exists_mid (by decide) hV₁ hV₂ hsz12
  have hsz_1m : ∀ r < 4, ρ₁.size r = ρm.size r := fun r hr => (hsz_m1 r hr).symm
  have hsz_m2 : ∀ r < 4, ρm.size r = ρ₂.size r := fun r hr => (hsz_m1 r hr).trans (hsz12 r hr)
  have hmk0 : ∀ (ρ : Placement), ZSValidPlacement zsFdInitCfg ρ →
      (∀ r < 4, ρ.size r = ρ₁.size r) →
      ∃ m0, (bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
        bytes (ρ.base 2) (List.replicate usable 0) ⋆
        fdCtxMem (ρ.base 3) (zsFdInitCtxOfRel ρ l0 l1 l2 wCap)) m0 := by
    intro ρ hV hsz
    obtain ⟨m0, hm0⟩ := zs_fd_mk_sep4 hV (by decide)
      (l0 := packBs) (l1 := (toPairDesc (zsFdDescOfRel ρ l0 l1 l2 wCap)).toBytes)
      (l2 := List.replicate usable 0)
      (l3 := (toFdCtx (zsFdInitCtxOfRel ρ l0 l1 l2 wCap)).toBytes)
      (by rw [hsz 0 (by decide)]; rfl) (by rw [CecPairDesc.toBytes_length, hsz 1 (by decide)]; rfl)
      (by rw [List.length_replicate, hsz 2 (by decide)]; rfl)
      (by rw [toFdCtx_toBytes_len, hsz 3 (by decide)]; rfl)
    exact ⟨m0, by rw [cecPairDescMem_eq_At, fdCtxMem_eq_At]; exact hm0⟩
  obtain ⟨m0₁, hm0₁⟩ := hmk0 ρ₁ hV₁ (fun _ _ => rfl)
  obtain ⟨m0m, hm0m⟩ := hmk0 ρm hVm (fun r hr => hsz_m1 r hr)
  obtain ⟨m0₂, hm0₂⟩ := hmk0 ρ₂ hV₂ (fun r hr => (hsz12 r hr).symm)
  have hmr0_1m := zs_fd_init_memRel hV₁ hVm rfl rfl rfl rfl hsz_1m hm0₁ hm0m
  have hmr0_m2 := zs_fd_init_memRel hVm hV₂ (by rw [hsz_m1 0 (by decide)]; rfl)
    (by rw [hsz_m1 1 (by decide)]; rfl) (by rw [hsz_m1 2 (by decide)]; rfl)
    (by rw [hsz_m1 3 (by decide)]; rfl) hsz_m2 hm0m hm0₂
  have hfnHdr : zsFnFdParseHdr ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 6 rfl
  have hfnRm : zsFnFdScanRmap ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 12 rfl
  have hfnLay : zsFnFdSetupLayout ∈ cecFrontDoorReducerModule.fns :=
    zs_fdReducer_mem_of_getElem? 13 rfl
  have hargHdr : ∀ (cfg : ZSCfg) (ρa ρb : Placement) (v : BitVec 32), 3 < cfg.numRegions →
      ZSTupValRel cfg ρa ρb [zsFdCtxPtr, zsFdScal] [i64, i32]
        (ρa.base 3, v, ()) (ρb.base 3, v, ()) := fun _ _ _ _ h3 =>
    ⟨⟨h3, 0, Nat.le_refl _, Nat.le_refl _, ⟨0, rfl⟩, Nat.zero_le _, by simp, by simp⟩,
      ⟨rfl, trivial⟩, trivial⟩
  have harg1 : ∀ (cfg : ZSCfg) (ρa ρb : Placement), 3 < cfg.numRegions →
      ZSTupValRel cfg ρa ρb [zsFdCtxPtr] [i64] (ρa.base 3, ()) (ρb.base 3, ()) := fun _ _ _ h3 =>
    ⟨⟨h3, 0, Nat.le_refl _, Nat.le_refl _, ⟨0, rfl⟩, Nat.zero_le _, by simp, by simp⟩, trivial⟩
  have hO_lt32 : ∀ {bs : List UInt8} {hdr : AigerHdr} {pos : Nat},
      parseAigerHdr bs = some (hdr, pos) → hdr.O < 2 ^ 32 := by
    intro bs hdr pos h
    simp only [parseAigerHdr, Bind.bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, h⟩
    split at h
    · cases h; exact UInt32.toNat_lt _
    · cases h
  -- Step 1: `fd_parse_aig_hdr(cx, 0)` on `ρ₁, ρm, ρ₂`
  have hmemHdrInit : zsFnFdParseHdr ∈ zsFdInitCheckedFns := List.mem_of_getElem? (i := 3) rfl
  have hmemRmInit : zsFnFdScanRmap ∈ zsFdInitCheckedFns := List.mem_of_getElem? (i := 4) rfl
  have hsigHdrInit : (⟨[zsFdCtxPtr, zsFdScal], [zsFdScal]⟩ : ZSSig) ∈
      zsSigTableLookup zsFdInitOnlySigs zsFnFdParseHdr.name := List.mem_cons_self
  have hsigRmInit : (⟨[zsFdCtxPtr], [zsFdScal]⟩ : ZSSig) ∈
      zsSigTableLookup zsFdInitOnlySigs zsFnFdScanRmap.name := List.mem_cons_self
  obtain ⟨fh0_1, ok0_1, s1_1, m1_1, hrh0_1, hok0_1, hm1_1⟩ :=
    zs_fd_parse_hdr_call hMod 0#32 hV₁ rfl hp rfl rfl rfl rfl hm0₁
  obtain ⟨fh0_m, ok0_m, s1_m, m1_m, hrh0_m, hok0_m, hm1_m⟩ :=
    zs_fd_parse_hdr_call hMod 0#32 hVm (by rw [hsz_m1 0 (by decide)]; rfl) hp rfl rfl rfl rfl hm0m
  obtain ⟨fh0_2, ok0_2, s1_2, m1_2, hrh0_2, hok0_2, hm1_2⟩ :=
    zs_fd_parse_hdr_call hMod 0#32 hV₂ rfl hp rfl rfl rfl rfl hm0₂
  obtain ⟨heq0_1m, heq0_m2, hmr1_1m, hmr1_m2⟩ :=
    zs_fd_init_step_bool hmemHdrInit hsigHdrInit rfl rfl
      hG1 hG2 (hargHdr _ _ _ 0#32 (by decide)) (hargHdr _ _ _ 0#32 (by decide))
      hmr0_1m hmr0_m2 hrh0_1 hrh0_m hrh0_2
  have hok0_m_eq : ok0_m = ok0_1 := (Prod.mk.inj heq0_1m).1.symm
  have hok0_2_eq : ok0_2 = ok0_1 := (Prod.mk.inj heq0_m2).1.symm.trans hok0_m_eq
  subst ok0_m; subst ok0_2
  cases ok0_1 with
  | false =>
    obtain ⟨f₁, m₁', hr₁, _⟩ :=
      zs_fd_init_ctx_exec hMod (P := fun _ => True) h264 hV3₁ hp hm₁ hm0₁
      (zs_fd_init_ctx_cont_of_runs
        (fun _ hq => zs_fd_call_orRun hMod.nodup hfnHdr hrh0_1 hq)
        (fun _ => ⟨rfl, trivial⟩) (fun h => by cases h))
    obtain ⟨f₂, m₂', hr₂, _⟩ :=
      zs_fd_init_ctx_exec hMod (P := fun _ => True) h264 hV3₂ hp hm₂ hm0₂
      (zs_fd_init_ctx_cont_of_runs
        (fun _ hq => zs_fd_call_orRun hMod.nodup hfnHdr hrh0_2 hq)
        (fun _ => ⟨rfl, trivial⟩) (fun h => by cases h))
    exact ⟨f₁, f₂, 0#64, 0#64, m₁', m₂', hr₁, hr₂, Or.inl ⟨rfl, rfl⟩⟩
  | true =>
    obtain ⟨hdr0, pos0, hpa0, hs1_1⟩ := hok0_1 rfl
    obtain ⟨hdr0m, pos0m, hpa0m, hs1_m⟩ := hok0_m rfl
    obtain ⟨hdr02, pos02, hpa02, hs1_2⟩ := hok0_2 rfl
    rw [hpa0] at hpa0m hpa02
    rcases Option.some.inj hpa0m with ⟨rfl, rfl⟩
    rcases Option.some.inj hpa02 with ⟨rfl, rfl⟩
    subst hs1_1; subst hs1_m; subst hs1_2
    -- Step 2: `fd_parse_aig_hdr(cx, 1)` on `ρ₁, ρm, ρ₂`
    obtain ⟨fh1_1, ok1_1, s2_1, m2_1, hrh1_1, hok1_1, hm2_1⟩ :=
      zs_fd_parse_hdr_call hMod 1#32 hV₁ rfl hp rfl rfl rfl rfl hm1_1
    obtain ⟨fh1_m, ok1_m, s2_m, m2_m, hrh1_m, hok1_m, hm2_m⟩ :=
      zs_fd_parse_hdr_call hMod 1#32 hVm
        (by rw [hsz_m1 0 (by decide)]; rfl) hp rfl rfl rfl rfl hm1_m
    obtain ⟨fh1_2, ok1_2, s2_2, m2_2, hrh1_2, hok1_2, hm2_2⟩ :=
      zs_fd_parse_hdr_call hMod 1#32 hV₂ rfl hp rfl rfl rfl rfl hm1_2
    obtain ⟨heq1_1m, heq1_m2, hmr2_1m, hmr2_m2⟩ :=
      zs_fd_init_step_bool hmemHdrInit hsigHdrInit rfl rfl
        hG1 hG2 (hargHdr _ _ _ 1#32 (by decide)) (hargHdr _ _ _ 1#32 (by decide))
        hmr1_1m hmr1_m2 hrh1_1 hrh1_m hrh1_2
    have hok1_m_eq : ok1_m = ok1_1 := (Prod.mk.inj heq1_1m).1.symm
    have hok1_2_eq : ok1_2 = ok1_1 := (Prod.mk.inj heq1_m2).1.symm.trans hok1_m_eq
    subst ok1_m; subst ok1_2
    cases ok1_1 with
    | false =>
      obtain ⟨f₁, m₁', hr₁, _⟩ :=
        zs_fd_init_ctx_exec hMod (P := fun _ => True) h264 hV3₁ hp hm₁ hm0₁
        (zs_fd_init_ctx_cont_of_runs
          (fun _ hq => zs_fd_call_orRun hMod.nodup hfnHdr hrh0_1 hq)
          (fun h => (by cases h)) (fun _ =>
            ⟨false, m2_1,
              fun _ hq => zs_fd_call_orRun hMod.nodup hfnHdr hrh1_1 hq,
              fun _ => ⟨rfl, trivial⟩, fun h => by cases h⟩))
      obtain ⟨f₂, m₂', hr₂, _⟩ :=
        zs_fd_init_ctx_exec hMod (P := fun _ => True) h264 hV3₂ hp hm₂ hm0₂
        (zs_fd_init_ctx_cont_of_runs
          (fun _ hq => zs_fd_call_orRun hMod.nodup hfnHdr hrh0_2 hq)
          (fun h => (by cases h)) (fun _ =>
            ⟨false, m2_2,
              fun _ hq => zs_fd_call_orRun hMod.nodup hfnHdr hrh1_2 hq,
              fun _ => ⟨rfl, trivial⟩, fun h => by cases h⟩))
      exact ⟨f₁, f₂, 0#64, 0#64, m₁', m₂', hr₁, hr₂, Or.inl ⟨rfl, rfl⟩⟩
    | true =>
      obtain ⟨hdr1, pos1, hpa1, hs2_1⟩ := hok1_1 rfl
      obtain ⟨hdr1m, pos1m, hpa1m, hs2_m⟩ := hok1_m rfl
      obtain ⟨hdr12, pos12, hpa12, hs2_2⟩ := hok1_2 rfl
      rw [hpa1] at hpa1m hpa12
      rcases Option.some.inj hpa1m with ⟨rfl, rfl⟩
      rcases Option.some.inj hpa12 with ⟨rfl, rfl⟩
      subst hs2_1; subst hs2_m; subst hs2_2
      have hpr0 := parseAigerHdr_props hpa0
      have hpr1 := parseAigerHdr_props hpa1
      have hI0_lt : hdr0.I < 2 ^ 32 := by unfold aigerMaxM at hpr0; omega
      have hI1_lt : hdr1.I < 2 ^ 32 := by unfold aigerMaxM at hpr1; omega
      have hO0_lt : hdr0.O < 2 ^ 32 := hO_lt32 hpa0
      have hO1_lt : hdr1.O < 2 ^ 32 := hO_lt32 hpa1
      have hL0_lt : hdr0.L < 2 ^ 32 := by unfold aigerMaxM at hpr0; omega
      have hL1_lt : hdr1.L < 2 ^ 32 := by unfold aigerMaxM at hpr1; omega
      have hA0_lt : hdr0.A < 2 ^ 32 := by unfold aigerMaxM at hpr0; omega
      have hA1_lt : hdr1.A < 2 ^ 32 := by unfold aigerMaxM at hpr1; omega
      let s2Of (ρ : Placement) : FdCtxState :=
        { zsFdInitCtxOfRel ρ l0 l1 l2 wCap with
          pos0 := BitVec.ofNat 64 pos0, pos1 := BitVec.ofNat 64 pos1,
          M0 := BitVec.ofNat 32 hdr0.M, I0 := BitVec.ofNat 32 hdr0.I,
          L0 := BitVec.ofNat 32 hdr0.L, O0 := BitVec.ofNat 32 hdr0.O,
          A0 := BitVec.ofNat 32 hdr0.A, M1 := BitVec.ofNat 32 hdr1.M,
          I1 := BitVec.ofNat 32 hdr1.I, L1 := BitVec.ofNat 32 hdr1.L,
          O1 := BitVec.ofNat 32 hdr1.O, A1 := BitVec.ofNat 32 hdr1.A }
      let memOf (ρ : Placement) (s : FdCtxState) : Mem 64 → Prop :=
        bytes (ρ.base 0) packBs ⋆ cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
          bytes (ρ.base 2) (List.replicate usable 0) ⋆ fdCtxMem (ρ.base 3) s
      by_cases hIO : hdr0.I = hdr1.I ∧ hdr0.O = hdr1.O ∧ hdr0.O ≤ 65536
      · rcases hIO with ⟨hIeq, hOeq, hOle⟩
        have hI01 : (BitVec.ofNat 32 hdr0.I) = BitVec.ofNat 32 hdr1.I := by rw [hIeq]
        have hO01 : (BitVec.ofNat 32 hdr0.O) = BitVec.ofNat 32 hdr1.O := by rw [hOeq]
        have hO0le : (BitVec.ofNat 32 hdr0.O).toNat ≤ 65536 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hO0_lt]; exact hOle
        -- Step 3: `fd_scan_rmap(cx)` on `ρ₁, ρm, ρ₂`
        obtain ⟨frm_1, okRm_1, s3_1, m3_1, hrrm_1, hokRm_1, hm3_1⟩ :=
          zs_fd_scan_rmap_call hMod hV₁ rfl hp rfl rfl hm2_1
        obtain ⟨frm_m, okRm_m, s3_m, m3_m, hrrm_m, hokRm_m, hm3_m⟩ :=
          zs_fd_scan_rmap_call hMod hVm (by rw [hsz_m1 0 (by decide)]; rfl) hp rfl rfl hm2_m
        obtain ⟨frm_2, okRm_2, s3_2, m3_2, hrrm_2, hokRm_2, hm3_2⟩ :=
          zs_fd_scan_rmap_call hMod hV₂ rfl hp rfl rfl hm2_2
        obtain ⟨heqRm_1m, heqRm_m2, _, _⟩ :=
          zs_fd_init_step_bool hmemRmInit hsigRmInit rfl rfl
            hG1 hG2 (harg1 _ _ _ (by decide)) (harg1 _ _ _ (by decide))
            hmr2_1m hmr2_m2 hrrm_1 hrrm_m hrrm_2
        have hokRm_m_eq : okRm_m = okRm_1 := (Prod.mk.inj heqRm_1m).1.symm
        have hokRm_2_eq : okRm_2 = okRm_1 := (Prod.mk.inj heqRm_m2).1.symm.trans hokRm_m_eq
        subst okRm_m; subst okRm_2
        have hgoodExec : ∀ {r0 r1 r2 : BitVec 64} {m m0 m1 m2 m3 : Mem 64}
            {f0 f1 fRm : Nat} {okRm : Bool} {ret : BitVec 64} {P : Mem 64 → Prop},
            let ρ := zsFdPlacement r0 r2 packBs.length usable
            ZSValidPlacement zsScalar3Cfg
              (zsCustom3Placement r0 r1 r2 packBs.length hintsLen workCap) →
            memOf ρ zsFdZeroCtxState m → memOf ρ (zsFdInitCtxOfRel ρ l0 l1 l2 wCap) m0 →
            memOf ρ (s2Of ρ) m2 →
            interpFn cecFrontDoorReducerModule f0 zsFnFdParseHdr (ρ.base 3, 0#32, ()) m0 =
              .ok (true, ()) m1 →
            interpFn cecFrontDoorReducerModule f1 zsFnFdParseHdr (ρ.base 3, 1#32, ()) m1 =
              .ok (true, ()) m2 →
            interpFn cecFrontDoorReducerModule fRm zsFnFdScanRmap (ρ.base 3, ()) m2 =
              .ok (okRm, ()) m3 →
            (okRm = false → (0#64 : BitVec 64) = ret ∧ P m3) →
            (okRm = true → ∃ (okLay : Bool) (m4 : Mem 64) (fL : Nat),
              interpFn cecFrontDoorReducerModule fL zsFnFdSetupLayout (ρ.base 3, ()) m3 =
                .ok (okLay, ()) m4 ∧
              (okLay = false → (0#64 : BitVec 64) = ret ∧ P m4) ∧
              (okLay = true → ρ.base 3 = ret ∧ P m4)) →
            ∃ f m', interpFn cecFrontDoorReducerModule f zsFnFdInitCtx (ρ.base 1, ()) m =
              .ok (ret, ()) m' ∧ P m' := by
          intro r0 r1 r2 m m0 m1 m2 m3 f0 f1 fRm okRm ret P ρ hV3 hm hm0 hm2 hr0 hr1 hrRm hF hT
          exact zs_fd_init_ctx_exec hMod h264 hV3 hp hm hm0 (zs_fd_init_ctx_cont_of_runs
            (fun _ hq => zs_fd_call_orRun hMod.nodup hfnHdr hr0 hq)
            (fun h => (by cases h)) (fun _ =>
              ⟨true, m2,
                fun _ hq => zs_fd_call_orRun hMod.nodup hfnHdr hr1 hq,
                (fun h => (by cases h)), fun _ =>
                  ⟨s2Of ρ,
                    bytes (ρ.base 0) packBs ⋆
                      cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
                      bytes (ρ.base 2) (List.replicate usable 0),
                    by dsimp only [memOf] at hm2; fperm hm2,
                    fun hbad => by
                      rcases hbad with h | h | h
                      · exact absurd hI01 h
                      · exact absurd hO01 h
                      · exact absurd hO0le (Nat.not_le.mpr h),
                    fun _ _ _ => ⟨okRm, m3,
                      fun _ hq => zs_fd_call_orRun hMod.nodup hfnRm hrRm hq,
                      fun hf => let ⟨hr, hp⟩ := hF hf; ⟨congrArg (·, ()) hr, hp⟩,
                      fun ht =>
                        let ⟨okLay, m4, fL, hrL, hLF, hLT⟩ := hT ht
                        ⟨okLay, m4,
                          fun _ hq => zs_fd_call_orRun hMod.nodup hfnLay hrL hq,
                          fun hf => let ⟨hr, hp⟩ := hLF hf; ⟨congrArg (·, ()) hr, hp⟩,
                          fun ht' => let ⟨hr, hp⟩ := hLT ht'; ⟨congrArg (·, ()) hr, hp⟩⟩⟩⟩⟩))
        cases okRm_1 with
        | false =>
          obtain ⟨f₁, m₁', hr₁, _⟩ := hgoodExec (ret := 0#64) (P := fun _ => True)
            hV3₁ hm₁ hm0₁ hm2_1 hrh0_1 hrh1_1 hrrm_1 (fun _ => ⟨rfl, trivial⟩) (fun h => by cases h)
          obtain ⟨f₂, m₂', hr₂, _⟩ := hgoodExec (ret := 0#64) (P := fun _ => True)
            hV3₂ hm₂ hm0₂ hm2_2 hrh0_2 hrh1_2 hrrm_2 (fun _ => ⟨rfl, trivial⟩) (fun h => by cases h)
          exact ⟨f₁, f₂, 0#64, 0#64, m₁', m₂', hr₁, hr₂, Or.inl ⟨rfl, rfl⟩⟩
        | true =>
          obtain ⟨rm, hrm1, hs3_1⟩ := hokRm_1 rfl
          obtain ⟨rm2, hrm2, hs3_2⟩ := hokRm_2 rfl
          have hI0_bv : (BitVec.ofNat 32 hdr0.I).toNat = hdr0.I := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hI0_lt]
          have hL0_bv : (BitVec.ofNat 32 hdr0.L).toNat = hdr0.L := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL0_lt]
          have hL1_bv : (BitVec.ofNat 32 hdr1.L).toNat = hdr1.L := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL1_lt]
          dsimp only at hrm1 hrm2 hs3_1 hs3_2
          rw [hI0_bv, hL0_bv, hL1_bv] at hrm1 hrm2
          rw [hrm1] at hrm2; cases hrm2
          subst hs3_1; subst hs3_2
          have hRmWf := parseRMap_wf hrm1
          have hFrLe : rm.nFree ≤ hdr1.L := by
            simpa [RMap.nFree, hRmWf.entries_sz] using
              zs_fd_countFreeBefore_le rm.entries rm.entries.size
          have hMapLe : fdNMapped rm ≤ hdr1.L := by
            unfold fdNMapped; rw [hRmWf.entries_sz]; exact Nat.sub_le _ _
          let nPi := hdr0.I + hdr0.L + rm.nFree
          let nG := hdr0.A + hdr1.A
          let nO := if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm
          let need := align8Nat (20 + 8 * nG + 8 * nO) + align8Nat (4 * hdr0.I) +
            align8Nat (4 * hdr1.L) + align8Nat (4 * hdr0.L) + align8Nat (4 * hdr0.O) +
            align8Nat (4 * hdr1.L) + align8Nat (4 * hdr0.O)
          let okLay :=
            decide (nO ≤ fdCecMaxOutNat ∧ nPi + 1 + nG < fdCecMaxNodesNat ∧ need ≤ usable)
          obtain ⟨fL1, m4_1, hrL1, hm4_1⟩ :=
            zs_fd_setup_layout_call hMod h264 hV3₁ hpr0 hpr1 hOle hFrLe hMapLe hm3_1
          obtain ⟨fL2, m4_2, hrL2, hm4_2⟩ :=
            zs_fd_setup_layout_call hMod h264 hV3₂ hpr0 hpr1 hOle hFrLe hMapLe hm3_2
          cases hokL : okLay with
          | false =>
            dsimp only [okLay, nO, nPi, nG, need] at hokL
            rw [hokL] at hrL1 hrL2
            obtain ⟨f₁, m₁', hr₁, _⟩ := hgoodExec (ret := 0#64) (P := fun _ => True)
              hV3₁ hm₁ hm0₁ hm2_1 hrh0_1 hrh1_1 hrrm_1 (fun h => (by cases h))
              (fun _ => ⟨false, m4_1, fL1, hrL1, fun _ => ⟨rfl, trivial⟩, fun h => (by cases h)⟩)
            obtain ⟨f₂, m₂', hr₂, _⟩ := hgoodExec (ret := 0#64) (P := fun _ => True)
              hV3₂ hm₂ hm0₂ hm2_2 hrh0_2 hrh1_2 hrrm_2 (fun h => (by cases h))
              (fun _ => ⟨false, m4_2, fL2, hrL2, fun _ => ⟨rfl, trivial⟩, fun h => (by cases h)⟩)
            exact ⟨f₁, f₂, 0#64, 0#64, m₁', m₂', hr₁, hr₂, Or.inl ⟨rfl, rfl⟩⟩
          | true =>
            have hcond : nO ≤ fdCecMaxOutNat ∧ nPi + 1 + nG < fdCecMaxNodesNat ∧
                need ≤ usable := by simpa only [okLay, decide_eq_true_eq] using hokL
            dsimp only [okLay, nO, nPi, nG, need] at hokL
            have hm4_1' := hm4_1 hokL
            have hm4_2' := hm4_2 hokL
            rw [hokL] at hrL1 hrL2
            obtain ⟨f₁, m₁', hr₁, hmeq1⟩ := hgoodExec (ret := ρ₁.base 3) (P := fun m' => m' = m4_1)
              hV3₁ hm₁ hm0₁ hm2_1 hrh0_1 hrh1_1 hrrm_1 (fun h => (by cases h))
              (fun _ => ⟨true, m4_1, fL1, hrL1, (fun h => (by cases h)), fun _ => ⟨rfl, rfl⟩⟩)
            obtain ⟨f₂, m₂', hr₂, hmeq2⟩ := hgoodExec (ret := ρ₂.base 3) (P := fun m' => m' = m4_2)
              hV3₂ hm₂ hm0₂ hm2_2 hrh0_2 hrh1_2 hrrm_2 (fun h => (by cases h))
              (fun _ => ⟨true, m4_2, fL2, hrL2, (fun h => (by cases h)), fun _ => ⟨rfl, rfl⟩⟩)
            subst m₁'; subst m₂'
            have hG1R := zsFdGoodPair_run_of_init hG1
            have hG2R := zsFdGoodPair_run_of_init hG2
            obtain ⟨mm', hmm'0⟩ := zs_fd_mk_sep4 hG1R.valid₂ (by decide)
              (l0 := packBs) (l1 := (toPairDesc (zsFdDescOfRel ρm l0 l1 l2 wCap)).toBytes)
              (l2 := List.replicate usable 0)
              (l3 := (toFdCtx
                (zsFdPostInitState ρm l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm)).toBytes)
              (by rw [hsz_m1 0 (by decide)]; rfl)
              (by rw [CecPairDesc.toBytes_length, hsz_m1 1 (by decide)]; rfl)
              (by rw [List.length_replicate, hsz_m1 2 (by decide)]; rfl)
              (by rw [toFdCtx_toBytes_len, hsz_m1 3 (by decide)]; rfl)
            have hmm' :
                memOf ρm (zsFdPostInitState ρm l0 l1 l2 wCap hdr0 hdr1 pos0 pos1 rm) mm' := by
              dsimp only [memOf]; rw [cecPairDescMem_eq_At, fdCtxMem_eq_At]; exact hmm'0
            have hmrR_1m := zs_fd_run_memRel hG1R.valid₁ hG1R.valid₂ rfl rfl rfl rfl hsz_1m
              hm4_1' hmm'
            have hmrR_m2 := zs_fd_run_memRel hG2R.valid₁ hG2R.valid₂
              (by rw [hsz_m1 0 (by decide)]; rfl) (by rw [hsz_m1 1 (by decide)]; rfl)
              (by rw [hsz_m1 2 (by decide)]; rfl) (by rw [hsz_m1 3 (by decide)]; rfl)
              hsz_m2 hmm' hm4_2'
            exact ⟨f₁, f₂, ρ₁.base 3, ρ₂.base 3, m4_1, m4_2, hr₁, hr₂,
              Or.inr ⟨rfl, rfl, ρm, mm', hdr0, hdr1, pos0, pos1, rm,
                hG1R, hG2R, hmrR_1m, hmrR_m2, hpa0, hpa1, hrm1,
                hIeq, hOeq, hOle, hcond.1, hcond.2.1, hcond.2.2, hm4_1', hmm', hm4_2'⟩⟩
      · have hbad : (BitVec.ofNat 32 hdr0.I ≠ BitVec.ofNat 32 hdr1.I) ∨
            (BitVec.ofNat 32 hdr0.O ≠ BitVec.ofNat 32 hdr1.O) ∨
            65536 < (BitVec.ofNat 32 hdr0.O).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hO0_lt]
          by_cases hI : hdr0.I = hdr1.I
          · by_cases hO : hdr0.O = hdr1.O
            · exact Or.inr (Or.inr (by omega))
            · exact Or.inr (Or.inl fun he => hO (by
                have h := congrArg BitVec.toNat he
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hO0_lt,
                  Nat.mod_eq_of_lt hO1_lt] at h; exact h))
          · exact Or.inl fun he => hI (by
              have h := congrArg BitVec.toNat he
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hI0_lt,
                Nat.mod_eq_of_lt hI1_lt] at h; exact h)
        have hbadExec : ∀ {r0 r1 r2 : BitVec 64} {m m0 m1 m2 : Mem 64} {f0 f1 : Nat},
            let ρ := zsFdPlacement r0 r2 packBs.length usable
            ZSValidPlacement zsScalar3Cfg
              (zsCustom3Placement r0 r1 r2 packBs.length hintsLen workCap) →
            memOf ρ zsFdZeroCtxState m → memOf ρ (zsFdInitCtxOfRel ρ l0 l1 l2 wCap) m0 →
            memOf ρ (s2Of ρ) m2 →
            interpFn cecFrontDoorReducerModule f0 zsFnFdParseHdr (ρ.base 3, 0#32, ()) m0 =
              .ok (true, ()) m1 →
            interpFn cecFrontDoorReducerModule f1 zsFnFdParseHdr (ρ.base 3, 1#32, ()) m1 =
              .ok (true, ()) m2 →
            ∃ f m', interpFn cecFrontDoorReducerModule f zsFnFdInitCtx (ρ.base 1, ()) m =
              .ok (0#64, ()) m' ∧ True := by
          intro r0 r1 r2 m m0 m1 m2 f0 f1 ρ hV3 hm hm0 hm2 hr0 hr1
          exact zs_fd_init_ctx_exec hMod h264 hV3 hp hm hm0 (zs_fd_init_ctx_cont_of_runs
            (fun _ hq => zs_fd_call_orRun hMod.nodup hfnHdr hr0 hq)
            (fun h => (by cases h)) (fun _ =>
              ⟨true, m2,
                fun _ hq => zs_fd_call_orRun hMod.nodup hfnHdr hr1 hq,
                (fun h => (by cases h)), fun _ =>
                  ⟨s2Of ρ,
                    bytes (ρ.base 0) packBs ⋆
                      cecPairDescMem (ρ.base 1) (zsFdDescOfRel ρ l0 l1 l2 wCap) ⋆
                      bytes (ρ.base 2) (List.replicate usable 0),
                    by dsimp only [memOf] at hm2; fperm hm2, fun _ => ⟨rfl, trivial⟩,
                    fun hI hO hOle => by
                      rcases hbad with h | h | h
                      · exact absurd hI h
                      · exact absurd hO h
                      · exact absurd hOle (Nat.not_le.mpr h)⟩⟩))
        obtain ⟨f₁, m₁', hr₁, _⟩ := hbadExec hV3₁ hm₁ hm0₁ hm2_1 hrh0_1 hrh1_1
        obtain ⟨f₂, m₂', hr₂, _⟩ := hbadExec hV3₂ hm₂ hm0₂ hm2_2 hrh0_2 hrh1_2
        exact ⟨f₁, f₂, 0#64, 0#64, m₁', m₂', hr₁, hr₂, Or.inl ⟨rfl, rfl⟩⟩

#assert_std3 zs_fdReducer_opsDet
#assert_std3 zsFdPlacement
#assert_std3 zsFdZeroCtxState
#assert_std3 zs_fdZeroCtx_toBytes
#assert_std3 zsFdDescOfRel
#assert_std3 zsFdInitCtxOfRel
#assert_std3 zsFdPostInitState
#assert_std3 zs_fd_call_orRun
#assert_std3 zs_fdReducer_mem_of_getElem?
#assert_std3 zs_fdReducer_has_at
#assert_std3 zs_fdReducer_wp_term
#assert_std3 zs_fd_pack_split_mem
#assert_std3 zs_fd_run_step_bool_of
#assert_std3 zs_fd_run_step_void_of
#assert_std3 zs_fd_reducer_orRun_term
#assert_std3 zs_fd_build_lt264
#assert_std3 zs_fd_init_ctx_reloc

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdPrep
