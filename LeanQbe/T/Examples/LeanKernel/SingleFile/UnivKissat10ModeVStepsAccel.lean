/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccelRun
import LeanQbe.T.NvKit.Shard
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete Mode-V Native Kissat Acceleration (`bvSolveVerifiedBin` → `rc = 20#64`)
(`SingleFile/UnivKissat10ModeVStepsAccel`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) unconditional concrete
native-binary execution certificate for `bs_kissat` Decl #10 (`thm kissat_unsat_ok`):

1. **`bvSolve_kissatUnsat_qbe3WpSingleton`** (`64 KiB`) &
   **`bvSolve_kissatUnsat_8K_qbe3WpSingleton`** (`8 KiB`): unconditional `Qbe3WpSingleton` for
   `bvSolveVerifiedBin` on the EXACT `bs_kissat` payloads `(kissatUnsatBA, kissatFuelBA)` (`168` B
   `BVP1` UNSAT formula, `fuel = 1_000_000`).
2. **`bvSolve_kissatUnsat_alignedSlabIndep_20`**: unconditional `NativeBinAlignedSlabIndep
   bvSolveVerifiedBin kissatUnsatBA kissatFuelBA 8192 20` pinned via `SF-D1b`'s
   `bvSolve_universal_alignedSlabIndep` + `bvSolveBuf_kissatUnsat_8K_wp_pin`!
3. **`bvSolve_kissatUnsat_evalNativeBinRc_20`**: exact `evalNativeBinRc bvSolveVerifiedBin.unit.mod
   bvSolveVerifiedBin.fn kissatUnsatBA kissatFuelBA 8192 _ = 20` (proving the pure Lean
   `evalNativeBinRc` semantics on `bs_kissat`'s concrete UNSAT instance equals `20`, matching
   `envKissat10`'s `ret = 20`!).
4. **`bvSolve_kissatUnsat_64K_alignedSlabIndep`**: unconditional `NativeBinAlignedSlabIndep` +
   `evalNativeBinRc` agreement at the full `kissatWorkCap = 65536` (`64 KiB`) workspace.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel

open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccelRun

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsAccel leaked arch imports: {arch.toList}"

private theorem wp_to_ofModule {Γ : Env} {M : Module} {fn : Fn} (hM : ModuleOk Γ M)
    (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hwp : Func.wp Γ fn.body xs m Q X) : Func.wp (Env.ofModule M Γ) fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
  have ⟨hwf, hcalls, _⟩ := hM.fnsOk pre fn post hsplit
  refine wp_env_agree_of_callsOk
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hcalls (fun f as bs hmem _ _ _ _ hg => ⟨?_, hg⟩) m hwp
  rcases List.mem_append.mp hmem with hp | he
  · exact List.mem_append_left _ (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
  · exact List.mem_append_right _ he

public section

/-! ## 1. Exact Concrete `bs_kissat` `ByteArray` Payloads -/

/-- Exact `ByteArray` payload for `kissatUnsatProgBytes` (`168` B `BVP1` UNSAT formula). -/
@[expose] def kissatUnsatBA : ByteArray := ByteArray.mk kissatUnsatProgBytes.toArray

/-- Exact `ByteArray` payload for `kissatFuelBytes` (`8` B LE `fuel = 1_000_000`). -/
@[expose] def kissatFuelBA : ByteArray := ByteArray.mk kissatFuelBytes.toArray

theorem kissatUnsatBA_size : kissatUnsatBA.size = 168 := by
  simp [kissatUnsatBA, ByteArray.size, kissatUnsatProgBytes_length]

theorem kissatFuelBA_size : kissatFuelBA.size = 8 := by
  simp [kissatFuelBA, ByteArray.size, kissatFuelBytes_length]

/-! ## 2. Unconditional `Qbe3WpSingleton`, `NativeBinAlignedSlabIndep ... 20`, &
`evalNativeBinRc = 20` for `bvSolveVerifiedBin` on `bs_kissat` -/

/-- Unconditional `Qbe3WpSingleton` for `bvSolveVerifiedBin` on the EXACT concrete `bs_kissat`
inputs `(kissatUnsatBA, kissatFuelBA, zeroByteArray kissatWorkCap)` (`64 KiB` workspace). -/
theorem bvSolve_kissatUnsat_qbe3WpSingleton :
    Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA (zeroByteArray kissatWorkCap) := by
  have hdom : (bvSolveBufProc kissatWorkCap).dom
      #[kissatUnsatBA.data.toList, kissatFuelBA.data.toList] = true := by
    have h0 : kissatUnsatBA.data.toList = kissatUnsatProgBytes := rfl
    have h1 : kissatFuelBA.data.toList = kissatFuelBytes := rfl
    rw [h0, h1]
    simp only [bvSolveBufProc, bvSolveBufDom, nativeArenaDom, NativeAbi.guardDom,
      bvSolveBufAbi, NativeAbi.ofArgs, NativeAbi.wellFormed, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      kissatUnsatProgBytes_length, kissatFuelBytes_length]
    decide
  have hfit : kissatUnsatBA.size + kissatFuelBA.size + kissatWorkCap ≤ qbe3MaxBytes := by
    rw [kissatUnsatBA_size, kissatFuelBA_size]; unfold kissatWorkCap qbe3MaxBytes; decide
  exact SingleFile.NativeBinSpec.qbe3WpSingleton_of_nativeBin_proc_ba
    (b := bvSolveVerifiedBin.toSpecBin 4096) (P := bvSolveBufProc kissatWorkCap)
    rfl rfl rfl kissatUnsatBA kissatFuelBA hdom hfit

/-- Unconditional `Qbe3WpSingleton` for `bvSolveVerifiedBin` on the EXACT concrete `bs_kissat`
inputs `(kissatUnsatBA, kissatFuelBA)` at `workCap = 8192` (`8 KiB` workspace, matching
`FullNvKb.nvAbsorpWorkCap`). -/
theorem bvSolve_kissatUnsat_8K_qbe3WpSingleton :
    Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA (zeroByteArray 8192) := by
  have hdom : (bvSolveBufProc 8192).dom
      #[kissatUnsatBA.data.toList, kissatFuelBA.data.toList] = true := by
    have h0 : kissatUnsatBA.data.toList = kissatUnsatProgBytes := rfl
    have h1 : kissatFuelBA.data.toList = kissatFuelBytes := rfl
    rw [h0, h1]
    simp only [bvSolveBufProc, bvSolveBufDom, nativeArenaDom, NativeAbi.guardDom,
      bvSolveBufAbi, NativeAbi.ofArgs, NativeAbi.wellFormed, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      kissatUnsatProgBytes_length, kissatFuelBytes_length]
    decide
  have hfit : kissatUnsatBA.size + kissatFuelBA.size + 8192 ≤ qbe3MaxBytes := by
    rw [kissatUnsatBA_size, kissatFuelBA_size]; unfold qbe3MaxBytes; decide
  exact SingleFile.NativeBinSpec.qbe3WpSingleton_of_nativeBin_proc_ba
    (b := bvSolveVerifiedBin.toSpecBin 4096) (P := bvSolveBufProc 8192)
    rfl rfl rfl kissatUnsatBA kissatFuelBA hdom hfit

/-- Unconditional `NativeBinAlignedSlabIndep` pinning the exact return code `rc = 20#64` (UNSAT)
for `bvSolveVerifiedBin` on the concrete `bs_kissat` inputs `(kissatUnsatBA, kissatFuelBA, 8192)`
via `SF-D1b`'s `bvSolve_universal_alignedSlabIndep` + `bvSolveBuf_kissatUnsat_8K_wp_pin`! -/
theorem bvSolve_kissatUnsat_alignedSlabIndep_20 :
    NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA 8192 20 := by
  obtain ⟨rc, hsi⟩ := bvSolve_universal_alignedSlabIndep kissatUnsatBA kissatFuelBA 8192
    bvSolve_kissatUnsat_8K_qbe3WpSingleton
  have hrc20 : rc = 20 := by
    rcases hsi with ⟨_, Γ1, body, hMod1, hmem, hall⟩
    have hnd : (bvSolveBufUnit.mod.fns.map Fn.name).Nodup :=
      (List.nodup_append.mp bvSolveBufUnit.modOk.nodup).1
    have hfnEq : (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) = bvSolveBufFn :=
      nodup_map_eq_of_mem hnd hmem bvSolveBufFn_mem_unit rfl
    have hbodyEq : body = bvSolveBufFn.body := by cases hfnEq; rfl
    have hB0 : kissatUnsatBA.data.toList = kissatUnsatProgBytes := rfl
    have hB1 : kissatFuelBA.data.toList = kissatFuelBytes := rfl
    have hL0 : kissatUnsatBA.data.toList.length = 168 := by
      rw [hB0]; exact kissatUnsatProgBytes_length
    have hL1 : kissatFuelBA.data.toList.length = 8 := by rw [hB1]; exact kissatFuelBytes_length
    have hWlen : (List.replicate 8192 (0 : UInt8)).length = 8192 := List.length_replicate
    have hnw : ArenaNoWrap [(0x1000#64, kissatUnsatBA.data.toList),
        (0x30A8#64, kissatFuelBA.data.toList),
        (0x10A8#64, (zeroByteArray 8192).data.toList)] := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · dsimp only; rw [hL0]; decide
      · dsimp only; rw [hL1]; decide
      · dsimp only; rw [zeroByteArray_data_toList, hWlen]; decide
    have hMemSep : ∀ (p0 p1 p2 : BitVec 64) (bs0 bs1 wBs : List UInt8),
        bs0.length = 168 → wBs.length = 8192 → bs1.length = 8 →
        p0 + BitVec.ofNat 64 168 = p2 → p0 + BitVec.ofNat 64 (168 + 8192) = p1 →
        (bytes p0 bs0 ⋆ bytes p1 bs1 ⋆ bytes p2 wBs) ((bs0 ++ wBs ++ bs1).At p0) := by
      intro p0 p1 p2 bs0 bs1 wBs hlen1 hlen2 hlen3 hp2 hp1
      have hAt1 : bytes p0 (bs0 ++ wBs ++ bs1) =
          (bytes p0 (bs0 ++ wBs) ⋆ bytes (p0 + BitVec.ofNat 64 (bs0 ++ wBs).length) bs1) := by
        dsimp only [bytes]
        exact eq_append_At p0 (bs0 ++ wBs) bs1
          (by rw [List.length_append, hlen1, hlen2, hlen3]; decide)
      have hAt2 : bytes p0 (bs0 ++ wBs) =
          (bytes p0 bs0 ⋆ bytes (p0 + BitVec.ofNat 64 bs0.length) wBs) := by
        dsimp only [bytes]
        exact eq_append_At p0 bs0 wBs (by rw [hlen1, hlen2]; decide)
      have hm0 : bytes p0 (bs0 ++ wBs ++ bs1) ((bs0 ++ wBs ++ bs1).At p0) := rfl
      rw [hAt1, hAt2, List.length_append, hlen1, hlen2, hp2, hp1] at hm0
      fperm hm0
    have hm : (bytes 0x1000#64 kissatUnsatBA.data.toList ⋆
        bytes 0x30A8#64 kissatFuelBA.data.toList ⋆
        bytes 0x10A8#64 (zeroByteArray 8192).data.toList)
        ((kissatUnsatProgBytes ++ List.replicate 8192 (0 : UInt8) ++ kissatFuelBytes).At
          0x1000#64) := by
      rw [hB0, hB1, zeroByteArray_data_toList]
      exact hMemSep 0x1000#64 0x30A8#64 0x10A8#64 kissatUnsatProgBytes kissatFuelBytes
        (List.replicate 8192 (0 : UInt8)) kissatUnsatProgBytes_length hWlen kissatFuelBytes_length
        rfl rfl
    have hwp := hall 0x1000#64 0x30A8#64 0x10A8#64
      ((kissatUnsatProgBytes ++ List.replicate 8192 (0 : UInt8) ++ kissatFuelBytes).At 0x1000#64)
      (by decide) (by decide) (by decide) (by decide) hnw hm
    rw [kissatUnsatBA_size, kissatFuelBA_size, hbodyEq] at hwp
    have hwpM := wp_to_ofModule hMod1 bvSolveBufFn_mem_unit hwp
    obtain ⟨_, hEq⟩ := bvSolveBuf_kissatUnsat_8K_wp_pin hMod1 hwpM
    exact UInt64.eq_of_toBitVec_eq hEq.symm
  subst hrc20; exact hsi

/-- **Headline Concrete Mode-V Native Acceleration Identity (`evalNativeBinRc = 20#64`):**
pure Lean `evalNativeBinRc` on `bvSolveVerifiedBin` and the exact `bs_kissat` payloads
`(kissatUnsatBA, kissatFuelBA, 8192)` equals **`20#64` (UNSAT)**! -/
theorem bvSolve_kissatUnsat_evalNativeBinRc_20 :
    evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20 :=
  evalNativeBinRc_eq_of_alignedSlabIndep bvSolve_kissatUnsat_alignedSlabIndep_20
    bvSolve_kissatUnsat_8K_qbe3WpSingleton

/-- Unconditional `NativeBinAlignedSlabIndep` existence + `evalNativeBinRc` agreement at the full
`kissatWorkCap = 65536` (`64 KiB`) workspace via `SF-D1b`'s `bvSolve_universal_alignedSlabIndep`. -/
theorem bvSolve_kissatUnsat_64K_alignedSlabIndep :
    ∃ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA kissatWorkCap rc ∧
      evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA kissatWorkCap bvSolve_kissatUnsat_qbe3WpSingleton = rc := by
  obtain ⟨rc, hsi⟩ := bvSolve_universal_alignedSlabIndep kissatUnsatBA kissatFuelBA kissatWorkCap
    bvSolve_kissatUnsat_qbe3WpSingleton
  exact ⟨rc, hsi, evalNativeBinRc_eq_of_alignedSlabIndep hsi bvSolve_kissatUnsat_qbe3WpSingleton⟩

/-- Concrete `bs_kissat` Mode-V native-acceleration bundle uniting `Qbe3WpSingleton` (`8 KiB` +
`64 KiB`), `NativeBinAlignedSlabIndep ... 20`, `evalNativeBinRc = 20`, `BVProg.parse`, and
`kissatUnsatExpr.Unsat`! -/
theorem bvSolve_kissatUnsat_modeV_accel_bundle :
    Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA (zeroByteArray kissatWorkCap) ∧
    Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA (zeroByteArray 8192) ∧
    NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA 8192 20 ∧
    evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20 ∧
    BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧
    kissatUnsatExpr.Unsat :=
  ⟨bvSolve_kissatUnsat_qbe3WpSingleton, bvSolve_kissatUnsat_8K_qbe3WpSingleton,
    bvSolve_kissatUnsat_alignedSlabIndep_20, bvSolve_kissatUnsat_evalNativeBinRc_20,
    kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat⟩

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 kissatUnsatBA
#assert_std3 kissatFuelBA
#assert_std3 kissatUnsatBA_size
#assert_std3 kissatFuelBA_size
#assert_std3 bvSolve_kissatUnsat_qbe3WpSingleton
#assert_std3 bvSolve_kissatUnsat_8K_qbe3WpSingleton
#assert_std3 bvSolve_kissatUnsat_alignedSlabIndep_20
#assert_std3 bvSolve_kissatUnsat_evalNativeBinRc_20
#assert_std3 bvSolve_kissatUnsat_64K_alignedSlabIndep
#assert_std3 bvSolve_kissatUnsat_modeV_accel_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
