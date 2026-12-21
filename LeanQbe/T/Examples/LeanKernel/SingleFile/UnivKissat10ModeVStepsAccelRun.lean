/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.NativeBvSolveProc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.Bitblast.Proofs.Full
import LeanQbe.T.Examples.Bitblast.Proofs.FullNvKbMod
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete Kernel-Verified `bv_solve_bytes_buf` Execution Pin (`rc = 20#64`)
(`SingleFile/UnivKissat10ModeVStepsAccelRun`)

Minimal-import (`0` ISA imports `#eval` guard, `0` `Univ*` imports, `0` `@[extern]`, `0` `unsafe`,
`0` `maxHeartbeats`, `0` `maxRecDepth`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`)
leaf shard running `bv_solve_bytes_buf` (`bvSolveBufUnit.mod`, 483 fns) via `t_kernel_rfl` on the
EXACT concrete `bs_kissat` UNSAT payload (`kissatUnsatProgBytes`, `168` B) + `kissatFuelBytes`
(`1_000_000`) + `8,192` B workspace, pinning `rc = 20#64` for every `ModuleOk` `Func.wp`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccelRun

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsAccelRun leaked arch imports: {arch.toList}"

private def kissatBuf8KCap : Nat := 8192
private def kissatBufP0 : BitVec 64 := 0x1000#64
private def kissatBufP2 : BitVec 64 := 0x10A8#64
private def kissatBufP1 : BitVec 64 := 0x30A8#64

private def kissatBufWorkBs : List UInt8 :=
  List.replicate kissatBuf8KCap (0 : UInt8)

private def kissatBufSlabBytes : List UInt8 :=
  kissatUnsatProgBytes ++ kissatBufWorkBs ++ kissatFuelBytes

private def kissatBufMem : Mem 64 :=
  kissatBufSlabBytes.At kissatBufP0

private theorem kissatBufSlabBytes_length : kissatBufSlabBytes.length = 8368 := by
  simp only [kissatBufSlabBytes, List.length_append, kissatUnsatProgBytes_length,
    kissatBufWorkBs, List.length_replicate, kissatFuelBytes_length, kissatBuf8KCap]

private def kissatBufSlab : SlabMem :=
  { base := kissatBufP0
  , depth := 14
  , len := 8368
  , tree := BTree.setBytesAux 14
      (BTree.setBytesAux 14 (BTree.zero 14) 0 kissatUnsatProgBytes)
      (168 + kissatBuf8KCap) kissatFuelBytes }

private theorem kissatBufSlab_rel : kissatBufSlab.Rel kissatBufMem := by
  have hl_p : kissatUnsatProgBytes.length = 168 := kissatUnsatProgBytes_length
  have hl_w : kissatBufWorkBs.length = 8192 := List.length_replicate
  have hl_f : kissatFuelBytes.length = 8 := kissatFuelBytes_length
  have hlen : kissatBufSlabBytes.length = 8368 := kissatBufSlabBytes_length
  have hwf0 : (BTree.zero 14).Wf 14 := BTree.zero_wf 14
  have hwf1 : (BTree.setBytesAux 14 (BTree.zero 14) 0 kissatUnsatProgBytes).Wf 14 :=
    BTree.setBytesAux_wf hwf0 0 kissatUnsatProgBytes
  have hwf2 : (BTree.setBytesAux 14
      (BTree.setBytesAux 14 (BTree.zero 14) 0 kissatUnsatProgBytes)
      (168 + kissatBuf8KCap) kissatFuelBytes).Wf 14 :=
    BTree.setBytesAux_wf hwf1 (168 + kissatBuf8KCap) kissatFuelBytes
  dsimp only [kissatBufSlab, SlabMem.Rel]
  refine ⟨by decide, by decide, hwf2, fun p => ?_⟩
  dsimp only [kissatBufMem]
  rw [get?_At kissatBufSlabBytes kissatBufP0 p (by rw [hlen]; decide)]
  suffices h : ∀ idx : Nat,
      kissatBufSlabBytes[idx]? =
        if idx < 8368 then
          some (BTree.get 14
            (BTree.setBytesAux 14
              (BTree.setBytesAux 14 (BTree.zero 14) 0 kissatUnsatProgBytes)
              (168 + kissatBuf8KCap) kissatFuelBytes) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 8368
  · simp only [hlt, ↓reduceIte]
    rw [kissatBufSlabBytes]
    by_cases hf : idx < 8360
    · rw [List.getElem?_append_left (by rw [List.length_append, hl_p, hl_w]; omega)]
      rw [BTree.get_setBytesAux_out hwf1 (by rw [hl_f]; decide) (by omega)
        (Or.inl (by change idx < 168 + 8192; omega))]
      by_cases hp : idx < 168
      · rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
        have hB := BTree.get_setBytesAux_in hwf0 (off := 0) (k := idx)
          (bs := kissatUnsatProgBytes) (by rw [hl_p]; decide) (by omega)
        rw [Nat.zero_add] at hB; rw [hB]
      · rw [List.getElem?_append_right (by omega), hl_p, kissatBufWorkBs, List.getElem?_replicate]
        simp only [show idx - 168 < kissatBuf8KCap by change idx - 168 < 8192; omega, ↓reduceIte]
        rw [BTree.get_setBytesAux_out hwf0 (by rw [hl_p]; decide) (by omega)
          (Or.inr (by rw [hl_p]; omega)), BTree.get_zero]
    · rw [List.getElem?_append_right (by rw [List.length_append, hl_p, hl_w]; omega)]
      have hsub : idx - (kissatUnsatProgBytes ++ kissatBufWorkBs).length = idx - 8360 := by
        rw [List.length_append, hl_p, hl_w]
      rw [hsub, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in hwf1 (off := 168 + kissatBuf8KCap)
        (k := idx - 8360) (bs := kissatFuelBytes) (by rw [hl_f]; decide) (by omega)
      have hadd : 168 + kissatBuf8KCap + (idx - 8360) = idx := by
        change 168 + 8192 + (idx - 8360) = idx; omega
      rw [hadd] at hB; rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem bvSolveBufFn_mem_mod : bvSolveBufFn ∈ bvSolveBufUnit.mod.fns := by
  change bvSolveBufFn ∈ bvSolveUnit.mod.fns ++ [bvSolveBufFn]
  exact List.mem_append_right _ List.mem_cons_self

private noncomputable def bvSolveBufFlatTbl : List TFlatFn :=
  reifyFns [bvSolveBufFn] ++ reifyFns bitblastModule.fns ++ InlSeg.allFlatFns allSegs

private theorem bvSolveBufFlatTbl_in_mod :
    ∀ e ∈ bvSolveBufFlatTbl, e.toFn ∈ bvSolveBufUnit.mod.fns := by
  intro e he
  have hMod : bvSolveBufUnit.mod.fns = bvSolveUnit.mod.fns ++ [bvSolveBufFn] := rfl
  rw [hMod]
  rcases List.mem_append.mp he with hL | hK
  · rcases List.mem_append.mp hL with hWrap | hBB
    · have hMem := reifyFns_in bvSolveBufUnit.modOk
        (fun fn hf => by
          rcases List.mem_singleton.mp hf with rfl; exact bvSolveBufFn_mem_mod) e hWrap
      exact hMod ▸ hMem
    · exact List.mem_append_left _ (List.mem_append_right _
        (reifyFns_in bitblast_moduleOk (fun _ h => h) e hBB))
  · have hm : e.toFn ∈ InlSeg.allFns allSegs := by
      rw [InlSeg.allFns_flat_eq]; exact List.mem_map_of_mem hK
    rw [← inlFns, ← inlFns_eq] at hm
    exact List.mem_append_left _ (List.mem_append_left _ hm)

private noncomputable def runKissatBufSlab : Option (Tup Val [i64] × SlabMem) :=
  runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
    bvSolveBufFlatTbl 3870 "bv_solve_bytes_buf"
    (kissatBufP0, 168#64, kissatBufP1, 8#64, kissatBufP2, 8192#64, ())
    kissatBufSlab

private def checkBufRes20 (x : Option (Tup Val [i64] × SlabMem)) : Bool :=
  match x with
  | some ((r, ()), _) => r == 20#64
  | none => false

private theorem checkBufRes20_eq : checkBufRes20 runKissatBufSlab = true := by
  t_kernel_rfl

private theorem runKissatBufSlab_eq :
    ∃ s', runKissatBufSlab = some ((20#64, ()), s') := by
  have h := checkBufRes20_eq
  rcases hr : runKissatBufSlab with _ | ⟨⟨r, ⟨⟩⟩, s'⟩
  · rw [hr] at h; cases h
  · rw [hr] at h; dsimp only [checkBufRes20] at h
    simp only [beq_iff_eq] at h; subst h; exact ⟨s', rfl⟩

public section

/-- **Kernel-Verified `bv_solve_bytes_buf` Execution Pin (`rc = 20#64`):**
for ANY `ModuleOk Γ bvSolveBufUnit.mod`, every `Func.wp` postcondition `Q` valid on the concrete
`bs_kissat` slab (`kissatUnsatProgBytes` + `8,192` B zero workspace + `kissatFuelBytes`) MUST
hold at `rc = 20#64` (UNSAT, genuinely invoking `kissat_solve_bytes`)! -/
theorem bvSolveBuf_kissatUnsat_8K_wp_pin {Γ : Env}
    (hMod : ModuleOk Γ bvSolveBufUnit.mod) {Q : Post [i64]}
    (hwp : Func.wp (Env.ofModule bvSolveBufUnit.mod Γ) bvSolveBufFn.body
      (0x1000#64, 168#64, 0x30A8#64, 8#64, 0x10A8#64, 8192#64, ())
      ((kissatUnsatProgBytes ++ List.replicate 8192 (0 : UInt8) ++ kissatFuelBytes).At 0x1000#64)
      Q (fun _ _ _ _ => False)) :
    ∃ m' : Mem 64, Q (20#64, ()) m' := by
  have hnd : (bvSolveBufUnit.mod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp bvSolveBufUnit.modOk.nodup).1
  obtain ⟨s', hrun⟩ := runKissatBufSlab_eq
  obtain ⟨m', _, hQ⟩ := wp_pin_of_runCall hMod hnd bvSolveBufFlatTbl_in_mod
    bvSolveBufFn_mem_mod kissatBufSlab_rel hrun hwp
  exact ⟨m', hQ⟩

end

#assert_std3 bvSolveBuf_kissatUnsat_8K_wp_pin

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccelRun
