/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Native.BvSolve
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Bitblast.Proofs.Full
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.NvKit.Shard
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Axiom In-Kernel-Reduction `bv_solve_bytes_buf` Bridge Tests (`BvSolveInKernelBridgeTest`)

Strict `[M6]` leaf test (`0` `public import`s, `0` ISA imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, `0` custom / `_native_obs` axioms, `0` new
`structure`/`inductive`/`class`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`):

1. Generic instantiation checks connecting `bvSolve_universal_qbe3WpSingleton`,
   `bvSolve_universal_alignedSlabIndep_uncond`, and `BvSolveInKernelBridge`
   (`bvSolveBufPost_of_evalNativeBinRc_eq_20`, `bvSolveBufPost_packed_of_evalNativeBinRc_eq_20`,
   `unsat_of_evalNativeBinRc_eq_20_bytes`, `unsat_of_evalNativeBinRc_eq_20_packed`).
2. Concrete `0`-hyp (`isForall = false`, `#eval`-checked) witnesses proving `kissatUnsatExpr.Unsat`
   (`¬(((x : BitVec 1) &&& y) ||| x = x)`, 4-gate 2-var circuit, genuinely invoking Kissat) via
   BOTH `unsat_of_evalNativeBinRc_eq_20_bytes` and `unsat_of_evalNativeBinRc_eq_20_packed`.
3. Concrete `0`-hyp (`isForall = false`, `#eval`-checked) witnesses proving a second multi-gate
   8-bit BitVec circuit `bv8DeMorganExpr.Unsat` (`¬(~~~((x : BitVec 8) &&& y) = (~~~x ||| ~~~y))`,
   6-gate 2-var 8-bit De Morgan circuit) end-to-end via `BvSolveInKernelBridge` +
   `bvSolve_universal_qbe3WpSingleton` + `bvSolve_universal_alignedSlabIndep_uncond`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BvSolveInKernelBridgeTest

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolveInKernelBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "BvSolveInKernelBridgeTest leaked arch imports: {arch.toList}"

/-! ## 1. Generic Zero-Axiom Instantiations (`bvSolve_universal_*` + `BvSolveInKernelBridge`) -/

/-- Connecting `NativeBinAlignedSlabIndep ... 20` + `bvSolve_universal_qbe3WpSingleton` directly
to `bvSolveBufPost` via `bvSolveBufPost_of_evalNativeBinRc_eq_20` (`<= std3`, `0` `_native_obs`). -/
theorem inst_bvSolveBufPost_of_alignedSlabIndep_eq_20
    (b0 b1 : ByteArray) (workCap : Nat)
    (hsi : NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap 20) :
    bvSolveBufPost #[b0.data.toList, b1.data.toList] ⟨20#64, #[]⟩ :=
  let hwp := bvSolve_universal_qbe3WpSingleton b0 b1 workCap hsi.1
  bvSolveBufPost_of_evalNativeBinRc_eq_20 b0 b1 workCap hwp
    (evalNativeBinRc_eq_of_alignedSlabIndep hsi hwp)

/-- Generic instantiation of `unsat_of_evalNativeBinRc_eq_20_bytes` with
`bvSolve_universal_qbe3WpSingleton` (`<= std3`, `0` `_native_obs`). -/
theorem inst_unsat_bytes_universal
    (ws : List Nat) (b0 b1 : ByteArray) (workCap : Nat) (e : BVLogicalExpr)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap
      (bvSolve_universal_qbe3WpSingleton b0 b1 workCap hfit) = 20)
    (hparse : BVProg.parseWords ws = some e)
    (hbytes : b0.data.toList = BVProg.wordsToBytesLE ws) :
    e.Unsat :=
  unsat_of_evalNativeBinRc_eq_20_bytes ws b0 b1 workCap e
    (bvSolve_universal_qbe3WpSingleton b0 b1 workCap hfit) hrc hparse hbytes

/-- Generic instantiation of `unsat_of_evalNativeBinRc_eq_20_packed` with `O(1)`
`bvSolve_qbe3WpSingleton_of_packed_len` (`<= std3`, `0` `_native_obs`). -/
theorem inst_unsat_packed_universal
    (wordCount cfgBytes packed n cfgNat workCap : Nat) (e : BVLogicalExpr)
    (hv0 : Nat.shiftRight n (8 * (4 * wordCount)) = 1)
    (hv1 : Nat.shiftRight cfgNat (8 * cfgBytes) = 1)
    (hfit : Nat.ble (4 * wordCount + cfgBytes + workCap) qbe3MaxBytes = true)
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) workCap
      (bvSolve_qbe3WpSingleton_of_packed_len (4 * wordCount) cfgBytes n cfgNat workCap
        hv0 hv1 hfit) = 20)
    (hparse : BVProg.parseWords (unpackWordsLE wordCount packed) = some e)
    (hbound : Nat.shiftRight packed (32 * wordCount) = 0)
    (hn : packed + Nat.shiftLeft 1 (32 * wordCount) = n) :
    e.Unsat :=
  unsat_of_evalNativeBinRc_eq_20_packed wordCount packed n cfgNat workCap e
    (bvSolve_qbe3WpSingleton_of_packed_len (4 * wordCount) cfgBytes n cfgNat workCap hv0 hv1 hfit)
    hrc hparse hbound hn

/-- Drop-in `BvSolveBridge.unsat_of_bv_solve_buf_packed` postcondition instantiation with `O(1)`
`bvSolve_qbe3WpSingleton_of_packed_len` (`<= std3`, `0` `_native_obs`). -/
theorem inst_bvSolveBufPost_packed_universal
    (wordCount cfgBytes n cfgNat : Nat) (sbCfg : SizedBytes) (workCap : Nat)
    (hv0 : Nat.shiftRight n (8 * (4 * wordCount)) = 1)
    (hv1 : Nat.shiftRight cfgNat (8 * cfgBytes) = 1)
    (hfit : Nat.ble (4 * wordCount + cfgBytes + workCap) qbe3MaxBytes = true)
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) workCap
      (bvSolve_qbe3WpSingleton_of_packed_len (4 * wordCount) cfgBytes n cfgNat workCap
        hv0 hv1 hfit) = 20)
    (hnv : Nat.shiftRight n (32 * wordCount) = 1) :
    bvSolveBufPost (sizedInputs #[SizedBytes.mk (4 * wordCount) n, sbCfg])
      ⟨20#64, sizedOutputs #[]⟩ :=
  bvSolveBufPost_packed_of_evalNativeBinRc_eq_20 wordCount n cfgNat sbCfg workCap
    (bvSolve_qbe3WpSingleton_of_packed_len (4 * wordCount) cfgBytes n cfgNat workCap hv0 hv1 hfit)
    hrc hnv

/-! ## 2. Concrete `0`-Hyp `kissatUnsatExpr.Unsat` Witnesses (Bytes & Packed-`Nat`) -/

private theorem wordsToBytesLE_len (ws : List Nat) :
    (BVProg.wordsToBytesLE ws).length = 4 * ws.length := by
  rw [← BVProgInit.wordsToBytesLE_eq]
  exact LeanQbe.T.Examples.Native.BvWordsEncode.wordsToBytesLE_length ws

private theorem decodeByteArray_encodeBytes_eq_mk (bs : List UInt8) :
    decodeByteArray (encodeBytes bs) = ByteArray.mk bs.toArray := by
  have hlist : (decodeByteArray (encodeBytes bs)).data.toList =
      (ByteArray.mk bs.toArray).data.toList := by
    rw [decodeByteArray_data_toList, decodeBytes_encodeBytes]
  cases h : decodeByteArray (encodeBytes bs) with
  | mk arr =>
    rw [h] at hlist
    congr 1
    exact Array.ext' hlist

private theorem evalNativeBinRc_congr {mod : Module} {fn : Sym}
    {b0 b0' b1 b1' : ByteArray} {w : Nat}
    (h0 : b0 = b0') (h1 : b1 = b1')
    (hwp : Qbe3WpSingleton mod fn b0 b1 (zeroByteArray w))
    (hwp' : Qbe3WpSingleton mod fn b0' b1' (zeroByteArray w)) :
    evalNativeBinRc mod fn b0 b1 w hwp = evalNativeBinRc mod fn b0' b1' w hwp' := by
  subst h0; subst h1; rfl

private theorem allU32_of_all {ws : List Nat}
    (h : ws.all (fun w => decide (w < BVProg.u32Bound)) = true) :
    ∀ w ∈ ws, w < BVProg.u32Bound := fun w hw =>
  of_decide_eq_true (List.all_eq_true.mp h w hw)

private theorem shiftRight_encodeBytes_eq_one {bs : List UInt8} {L : Nat} (hlen : bs.length = L) :
    Nat.shiftRight (encodeBytes bs) (8 * L) = 1 := by
  have h : (SizedBytes.ofList bs).Valid := SizedBytes.ofList_valid bs
  unfold SizedBytes.Valid SizedBytes.ofList at h
  rw [hlen] at h
  exact h

private theorem kissatUnsat_fit8K :
    kissatUnsatBA.size + kissatFuelBA.size + 8192 ≤ qbe3MaxBytes := by
  rw [kissatUnsatBA_size, kissatFuelBA_size]; unfold qbe3MaxBytes; decide

private theorem kissatUnsat_evalNativeBinRc_univ :
    evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" kissatUnsatBA kissatFuelBA 8192
      (bvSolve_universal_qbe3WpSingleton kissatUnsatBA kissatFuelBA 8192 kissatUnsat_fit8K) = 20 :=
  bvSolve_kissatUnsat_evalNativeBinRc_20

private theorem kissatUnsatProgWords_allU32 :
    ∀ w ∈ kissatUnsatProgWords, w < BVProg.u32Bound :=
  allU32_of_all (by decide)

/-- Concrete `0`-hyp (`isForall = false`) `bvSolveBufPost` witness for `kissatUnsatBA` via
`bvSolveBufPost_of_evalNativeBinRc_eq_20` + `bvSolve_universal_qbe3WpSingleton` (`<= std3`). -/
theorem wit_kissatUnsat_post_zero_hyp :
    bvSolveBufPost #[kissatUnsatBA.data.toList, kissatFuelBA.data.toList] ⟨20#64, #[]⟩ :=
  bvSolveBufPost_of_evalNativeBinRc_eq_20 kissatUnsatBA kissatFuelBA 8192
    (bvSolve_universal_qbe3WpSingleton kissatUnsatBA kissatFuelBA 8192 kissatUnsat_fit8K)
    kissatUnsat_evalNativeBinRc_univ

/-- Concrete `0`-hyp (`isForall = false`) witness proving `kissatUnsatExpr.Unsat`
(`¬(((x : BitVec 1) &&& y) ||| x = x)`) via `unsat_of_evalNativeBinRc_eq_20_bytes` +
`bvSolve_universal_qbe3WpSingleton` (`0` `_native_obs` axioms, `<= std3`)! -/
theorem wit_kissatUnsat_bytes_zero_hyp : kissatUnsatExpr.Unsat :=
  unsat_of_evalNativeBinRc_eq_20_bytes kissatUnsatProgWords kissatUnsatBA kissatFuelBA 8192
    kissatUnsatExpr
    (bvSolve_universal_qbe3WpSingleton kissatUnsatBA kissatFuelBA 8192 kissatUnsat_fit8K)
    kissatUnsat_evalNativeBinRc_univ rfl rfl

private def kissatUnsatPacked : Nat := packWordsLE kissatUnsatProgWords

/-- Concrete `0`-hyp (`isForall = false`) witness proving `kissatUnsatExpr.Unsat` via the `O(1)`
packed-`Nat` consumer `unsat_of_evalNativeBinRc_eq_20_packed` +
`bvSolve_qbe3WpSingleton_of_packed_len` (`0` `_native_obs` axioms, `<= std3`)! -/
theorem wit_kissatUnsat_packed_zero_hyp : kissatUnsatExpr.Unsat := by
  have hv0 : Nat.shiftRight kissatUnsatProgNat (8 * 168) = 1 := by
    dsimp only [kissatUnsatProgNat]
    exact shiftRight_encodeBytes_eq_one kissatUnsatProgBytes_length
  have hv1 : Nat.shiftRight kissatFuelNat (8 * 8) = 1 := by
    dsimp only [kissatFuelNat]
    exact shiftRight_encodeBytes_eq_one kissatFuelBytes_length
  have hwp := bvSolve_qbe3WpSingleton_of_packed_len 168 8 kissatUnsatProgNat kissatFuelNat 8192
    hv0 hv1 (by decide)
  have hb0 : decodeByteArray kissatUnsatProgNat = kissatUnsatBA :=
    decodeByteArray_encodeBytes_eq_mk kissatUnsatProgBytes
  have hb1 : decodeByteArray kissatFuelNat = kissatFuelBA :=
    decodeByteArray_encodeBytes_eq_mk kissatFuelBytes
  have hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray kissatUnsatProgNat) (decodeByteArray kissatFuelNat) 8192 hwp = 20 :=
    (evalNativeBinRc_congr hb0 hb1 hwp
      (bvSolve_universal_qbe3WpSingleton kissatUnsatBA kissatFuelBA 8192 kissatUnsat_fit8K)).trans
      kissatUnsat_evalNativeBinRc_univ
  have hlen : kissatUnsatProgWords.length = 42 := rfl
  have hunp : unpackWordsLE 42 kissatUnsatPacked = kissatUnsatProgWords := by
    dsimp only [kissatUnsatPacked]; rw [← hlen]
    exact unpackWordsLE_packWordsLE kissatUnsatProgWords kissatUnsatProgWords_allU32
  have hparse : BVProg.parseWords (unpackWordsLE 42 kissatUnsatPacked) = some kissatUnsatExpr := by
    rw [hunp]; exact (rfl : BVProg.parseWords kissatUnsatProgWords = some kissatUnsatExpr)
  have hbound : Nat.shiftRight kissatUnsatPacked (32 * 42) = 0 := by
    dsimp only [kissatUnsatPacked]; rw [← hlen]
    exact packWordsLE_shiftRight_zero kissatUnsatProgWords kissatUnsatProgWords_allU32
  have hn : kissatUnsatPacked + Nat.shiftLeft 1 (32 * 42) = kissatUnsatProgNat := by
    dsimp only [kissatUnsatPacked, kissatUnsatProgNat, kissatUnsatProgBytes]; rw [← hlen]
    exact packWordsLE_add_shiftLeft_eq_encodeBytes kissatUnsatProgWords kissatUnsatProgWords_allU32
  exact unsat_of_evalNativeBinRc_eq_20_packed 42 kissatUnsatPacked kissatUnsatProgNat
    kissatFuelNat 8192 kissatUnsatExpr hwp hrc hparse hbound hn

/-! ## 3. Concrete `0`-Hyp Witnesses for Multi-Gate 8-Bit De Morgan (`bv8DeMorganExpr.Unsat`) -/

/-- `BVP1` word stream (`57` words = `228` B) encoding the 6-gate 2-variable 8-bit De Morgan
BitVec circuit: `¬(~~~((x : BitVec 8) &&& y) = (~~~x ||| ~~~y))`. -/
def bv8DeMorganProgWords : List Nat :=
  [ 0x31505642, 1, 2, 9, 0, 8, 0, 0
  , 0, 8, 1, 8
  , 0, 8, 0, 0, 0
  , 0, 8, 1, 0, 0
  , 3, 8, 0, 1, 0
  , 10, 8, 2, 0, 0
  , 10, 8, 0, 0, 0
  , 10, 8, 1, 0, 0
  , 4, 8, 4, 5, 0
  , 22, 1, 3, 6, 0
  , 26, 1, 7, 0, 0 ]

/-- Concrete byte payload (`228` B) for `bv8DeMorganProgWords`. -/
def bv8DeMorganProgBytes : List UInt8 := BVProg.wordsToBytesLE bv8DeMorganProgWords

/-- Concrete `ByteArray` payload (`228` B) for `bv8DeMorganProgWords`. -/
def bv8DeMorganBA : ByteArray := ByteArray.mk bv8DeMorganProgBytes.toArray

/-- Length-sentineled `Nat` (`encodeBytes`) encoding of `bv8DeMorganProgBytes`. -/
def bv8DeMorganProgNat : Nat := encodeBytes bv8DeMorganProgBytes

/-- Packed 32-bit LE word `Nat` for `bv8DeMorganProgWords`. -/
def bv8DeMorganPacked : Nat := packWordsLE bv8DeMorganProgWords

/-- Parsed `BVLogicalExpr` for `bv8DeMorganProgBytes`:
`¬(~~~((x : BitVec 8) &&& y) = (~~~x ||| ~~~y))`. -/
def bv8DeMorganExpr : BVLogicalExpr :=
  .not (.literal (@BVPred.bin 8
    (.un .not (.bin (.var 0) .and (.var 1)))
    .eq (.bin (.un .not (.var 0)) .or (.un .not (.var 1)))))

private theorem bv8DeMorganProgWords_allU32 :
    ∀ w ∈ bv8DeMorganProgWords, w < BVProg.u32Bound :=
  allU32_of_all (by decide)

private theorem bv8DeMorganProgBytes_length : bv8DeMorganProgBytes.length = 228 := by
  rw [bv8DeMorganProgBytes, wordsToBytesLE_len]; rfl

private theorem bv8DeMorganBA_size : bv8DeMorganBA.size = 228 := by
  simp [bv8DeMorganBA, ByteArray.size, bv8DeMorganProgBytes_length]

private def dmBuf8KCap : Nat := 8192
private def dmBufP2 : BitVec 64 := 0x1000#64
private def dmBufP0 : BitVec 64 := 0x3000#64
private def dmBufP1 : BitVec 64 := 0x30E4#64
private def dmBufWorkBs : List UInt8 := List.replicate dmBuf8KCap (0 : UInt8)
private def dmBufSlabBytes : List UInt8 := dmBufWorkBs ++ bv8DeMorganProgBytes ++ kissatFuelBytes
private def dmBufMem : Mem 64 := dmBufSlabBytes.At dmBufP2

private theorem dmBufSlabBytes_length : dmBufSlabBytes.length = 8428 := by
  simp only [dmBufSlabBytes, List.length_append, dmBufWorkBs, List.length_replicate,
    bv8DeMorganProgBytes_length, kissatFuelBytes_length, dmBuf8KCap]

private def dmBufSlab : SlabMem :=
  { base := dmBufP2, depth := 14, len := 8428
  , tree := BTree.setBytesAux 14
      (BTree.setBytesAux 14 (BTree.zero 14) dmBuf8KCap bv8DeMorganProgBytes)
      (dmBuf8KCap + 228) kissatFuelBytes }

private theorem dmBufSlab_rel : dmBufSlab.Rel dmBufMem := by
  have hl_w : dmBufWorkBs.length = 8192 := List.length_replicate
  have hl_p : bv8DeMorganProgBytes.length = 228 := bv8DeMorganProgBytes_length
  have hl_f : kissatFuelBytes.length = 8 := kissatFuelBytes_length
  have hlen : dmBufSlabBytes.length = 8428 := dmBufSlabBytes_length
  have hwf0 : (BTree.zero 14).Wf 14 := BTree.zero_wf 14
  have hwf1 : (BTree.setBytesAux 14 (BTree.zero 14) dmBuf8KCap bv8DeMorganProgBytes).Wf 14 :=
    BTree.setBytesAux_wf hwf0 dmBuf8KCap bv8DeMorganProgBytes
  have hwf2 : (BTree.setBytesAux 14
      (BTree.setBytesAux 14 (BTree.zero 14) dmBuf8KCap bv8DeMorganProgBytes)
      (dmBuf8KCap + 228) kissatFuelBytes).Wf 14 :=
    BTree.setBytesAux_wf hwf1 (dmBuf8KCap + 228) kissatFuelBytes
  dsimp only [dmBufSlab, SlabMem.Rel]
  refine ⟨by decide, by decide, hwf2, fun p => ?_⟩
  dsimp only [dmBufMem]
  rw [get?_At dmBufSlabBytes dmBufP2 p (by rw [hlen]; decide)]
  suffices h : ∀ idx : Nat,
      dmBufSlabBytes[idx]? =
        if idx < 8428 then
          some (BTree.get 14
            (BTree.setBytesAux 14
              (BTree.setBytesAux 14 (BTree.zero 14) dmBuf8KCap bv8DeMorganProgBytes)
              (dmBuf8KCap + 228) kissatFuelBytes) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 8428
  · simp only [hlt, ↓reduceIte]
    rw [dmBufSlabBytes]
    by_cases hf : idx < 8420
    · rw [List.getElem?_append_left (by rw [List.length_append, hl_w, hl_p]; omega)]
      rw [BTree.get_setBytesAux_out hwf1 (by rw [hl_f]; decide) (by omega)
        (Or.inl (by change idx < 8192 + 228; omega))]
      by_cases hw : idx < 8192
      · rw [List.getElem?_append_left (by omega), dmBufWorkBs, List.getElem?_replicate]
        simp only [show idx < dmBuf8KCap by change idx < 8192; omega, ↓reduceIte]
        rw [BTree.get_setBytesAux_out hwf0 (by rw [hl_p]; decide) (by omega)
          (Or.inl (by change idx < 8192; omega)), BTree.get_zero]
      · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
        have hB := BTree.get_setBytesAux_in hwf0 (off := dmBuf8KCap) (k := idx - 8192)
          (bs := bv8DeMorganProgBytes) (by rw [hl_p]; decide) (by omega)
        have hadd : dmBuf8KCap + (idx - 8192) = idx := by change 8192 + (idx - 8192) = idx; omega
        rw [hadd] at hB; rw [hB]
    · rw [List.getElem?_append_right (by rw [List.length_append, hl_w, hl_p]; omega)]
      have hsub : idx - (dmBufWorkBs ++ bv8DeMorganProgBytes).length = idx - 8420 := by
        rw [List.length_append, hl_w, hl_p]
      rw [hsub, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in hwf1 (off := dmBuf8KCap + 228)
        (k := idx - 8420) (bs := kissatFuelBytes) (by rw [hl_f]; decide) (by omega)
      have hadd : dmBuf8KCap + 228 + (idx - 8420) = idx := by
        change 8192 + 228 + (idx - 8420) = idx; omega
      rw [hadd] at hB; rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem bvSolveBufFn_mem_mod_local : bvSolveBufFn ∈ bvSolveBufUnit.mod.fns := by
  change bvSolveBufFn ∈ bvSolveUnit.mod.fns ++ [bvSolveBufFn]
  exact List.mem_append_right _ List.mem_cons_self

private noncomputable def bvSolveBufFlatTblLocal : List TFlatFn :=
  reifyFns [bvSolveBufFn] ++ reifyFns bitblastModule.fns ++ InlSeg.allFlatFns allSegs

private theorem bvSolveBufFlatTblLocal_in_mod :
    ∀ e ∈ bvSolveBufFlatTblLocal, e.toFn ∈ bvSolveBufUnit.mod.fns := by
  intro e he
  have hMod : bvSolveBufUnit.mod.fns = bvSolveUnit.mod.fns ++ [bvSolveBufFn] := rfl
  rw [hMod]
  rcases List.mem_append.mp he with hL | hK
  · rcases List.mem_append.mp hL with hWrap | hBB
    · have hMem := reifyFns_in bvSolveBufUnit.modOk
        (fun fn hf => by
          rcases List.mem_singleton.mp hf with rfl; exact bvSolveBufFn_mem_mod_local) e hWrap
      exact hMod ▸ hMem
    · exact List.mem_append_left _ (List.mem_append_right _
        (reifyFns_in bitblast_moduleOk (fun _ h => h) e hBB))
  · have hm : e.toFn ∈ InlSeg.allFns allSegs := by
      rw [InlSeg.allFns_flat_eq]; exact List.mem_map_of_mem hK
    rw [← inlFns, ← inlFns_eq] at hm
    exact List.mem_append_left _ (List.mem_append_left _ hm)

private noncomputable def runDmBufSlab : Option (Tup Val [i64] × SlabMem) :=
  runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
    bvSolveBufFlatTblLocal 8000 "bv_solve_bytes_buf"
    (dmBufP0, 228#64, dmBufP1, 8#64, dmBufP2, 8192#64, ())
    dmBufSlab

private def checkDmRes20 (x : Option (Tup Val [i64] × SlabMem)) : Bool :=
  match x with
  | some ((r, ()), _) => r == 20#64
  | none => false

private theorem checkDmRes20_eq : checkDmRes20 runDmBufSlab = true := by
  t_kernel_rfl

private theorem runDmBufSlab_eq :
    ∃ s', runDmBufSlab = some ((20#64, ()), s') := by
  have h := checkDmRes20_eq
  rcases hr : runDmBufSlab with _ | ⟨⟨r, ⟨⟩⟩, s'⟩
  · rw [hr] at h; cases h
  · rw [hr] at h; dsimp only [checkDmRes20] at h
    simp only [beq_iff_eq] at h; subst h; exact ⟨s', rfl⟩

private theorem wp_to_ofModule_local {Γ : Env} {M : Module} {fn : Fn} (hM : ModuleOk Γ M)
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

private theorem bv8DeMorgan_fit8K :
    bv8DeMorganBA.size + kissatFuelBA.size + 8192 ≤ qbe3MaxBytes := by
  rw [bv8DeMorganBA_size, kissatFuelBA_size]; unfold qbe3MaxBytes; decide

/-- Concrete `evalNativeBinRc = 20` proof for the 6-gate 8-bit De Morgan circuit via
`bvSolve_universal_alignedSlabIndep_uncond` + `bvSolve_universal_qbe3WpSingleton` + `NvKit`. -/
theorem bv8DeMorgan_evalNativeBinRc_20 :
    evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" bv8DeMorganBA kissatFuelBA 8192
      (bvSolve_universal_qbe3WpSingleton bv8DeMorganBA kissatFuelBA 8192 bv8DeMorgan_fit8K) =
      20 := by
  obtain ⟨rc, hsi⟩ := bvSolve_universal_alignedSlabIndep_uncond bv8DeMorganBA kissatFuelBA 8192
    bv8DeMorgan_fit8K
  have hrc20 : rc = 20 := by
    rcases hsi with ⟨_, Γ1, body, hMod1, hmem, hall⟩
    have hnd : (bvSolveBufUnit.mod.fns.map Fn.name).Nodup :=
      (List.nodup_append.mp bvSolveBufUnit.modOk.nodup).1
    have hfnEq : (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) = bvSolveBufFn :=
      nodup_map_eq_of_mem hnd hmem bvSolveBufFn_mem_mod_local rfl
    have hbodyEq : body = bvSolveBufFn.body := by cases hfnEq; rfl
    have hB0 : bv8DeMorganBA.data.toList = bv8DeMorganProgBytes := rfl
    have hB1 : kissatFuelBA.data.toList = kissatFuelBytes := rfl
    have hL0 : bv8DeMorganBA.data.toList.length = 228 := by
      rw [hB0]; exact bv8DeMorganProgBytes_length
    have hL1 : kissatFuelBA.data.toList.length = 8 := by rw [hB1]; exact kissatFuelBytes_length
    have hWlen : (List.replicate 8192 (0 : UInt8)).length = 8192 := List.length_replicate
    have hnw : ArenaNoWrap [(0x3000#64, bv8DeMorganBA.data.toList),
        (0x30E4#64, kissatFuelBA.data.toList),
        (0x1000#64, (zeroByteArray 8192).data.toList)] := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · dsimp only; rw [hL0]; decide
      · dsimp only; rw [hL1]; decide
      · dsimp only; rw [zeroByteArray_data_toList, hWlen]; decide
    have hMemSep : ∀ (p2 p0 p1 : BitVec 64) (wBs bs0 bs1 : List UInt8),
        wBs.length = 8192 → bs0.length = 228 → bs1.length = 8 →
        p2 + BitVec.ofNat 64 8192 = p0 → p2 + BitVec.ofNat 64 (8192 + 228) = p1 →
        (bytes p0 bs0 ⋆ bytes p1 bs1 ⋆ bytes p2 wBs) ((wBs ++ bs0 ++ bs1).At p2) := by
      intro p2 p0 p1 wBs bs0 bs1 hlen1 hlen2 hlen3 hp0 hp1
      have hAt1 : bytes p2 (wBs ++ bs0 ++ bs1) =
          (bytes p2 (wBs ++ bs0) ⋆ bytes (p2 + BitVec.ofNat 64 (wBs ++ bs0).length) bs1) := by
        dsimp only [bytes]
        exact eq_append_At p2 (wBs ++ bs0) bs1
          (by rw [List.length_append, hlen1, hlen2, hlen3]; decide)
      have hAt2 : bytes p2 (wBs ++ bs0) =
          (bytes p2 wBs ⋆ bytes (p2 + BitVec.ofNat 64 wBs.length) bs0) := by
        dsimp only [bytes]
        exact eq_append_At p2 wBs bs0 (by rw [hlen1, hlen2]; decide)
      have hm0 : bytes p2 (wBs ++ bs0 ++ bs1) ((wBs ++ bs0 ++ bs1).At p2) := rfl
      rw [hAt1, hAt2, List.length_append, hlen1, hlen2, hp0, hp1] at hm0
      fperm hm0
    have hm : (bytes 0x3000#64 bv8DeMorganBA.data.toList ⋆
        bytes 0x30E4#64 kissatFuelBA.data.toList ⋆
        bytes 0x1000#64 (zeroByteArray 8192).data.toList) dmBufMem := by
      rw [hB0, hB1, zeroByteArray_data_toList]
      exact hMemSep 0x1000#64 0x3000#64 0x30E4#64 (List.replicate 8192 (0 : UInt8))
        bv8DeMorganProgBytes kissatFuelBytes hWlen bv8DeMorganProgBytes_length
        kissatFuelBytes_length rfl rfl
    have hwp := hall 0x3000#64 0x30E4#64 0x1000#64 dmBufMem
      (by decide) (by decide) (by decide) (by decide) hnw hm
    rw [bv8DeMorganBA_size, kissatFuelBA_size, hbodyEq] at hwp
    have hwpM := wp_to_ofModule_local hMod1 bvSolveBufFn_mem_mod_local hwp
    obtain ⟨s', hrun⟩ := runDmBufSlab_eq
    obtain ⟨_, _, hEq⟩ := wp_pin_of_runCall hMod1 hnd bvSolveBufFlatTblLocal_in_mod
      bvSolveBufFn_mem_mod_local dmBufSlab_rel hrun hwpM
    exact UInt64.eq_of_toBitVec_eq hEq.symm
  subst hrc20
  exact evalNativeBinRc_eq_of_alignedSlabIndep hsi
    (bvSolve_universal_qbe3WpSingleton bv8DeMorganBA kissatFuelBA 8192 bv8DeMorgan_fit8K)

/-- Concrete `0`-hyp (`isForall = false`) witness proving the 6-gate 8-bit De Morgan BitVec
circuit `bv8DeMorganExpr.Unsat` via `unsat_of_evalNativeBinRc_eq_20_bytes` +
`bvSolve_universal_qbe3WpSingleton` (`0` `_native_obs` axioms, `<= std3`)! -/
theorem wit_bv8DeMorgan_bytes_zero_hyp : bv8DeMorganExpr.Unsat :=
  unsat_of_evalNativeBinRc_eq_20_bytes bv8DeMorganProgWords bv8DeMorganBA kissatFuelBA 8192
    bv8DeMorganExpr
    (bvSolve_universal_qbe3WpSingleton bv8DeMorganBA kissatFuelBA 8192 bv8DeMorgan_fit8K)
    bv8DeMorgan_evalNativeBinRc_20 rfl rfl

/-- Concrete `0`-hyp (`isForall = false`) witness proving `bv8DeMorganExpr.Unsat` via the `O(1)`
packed-`Nat` consumer `unsat_of_evalNativeBinRc_eq_20_packed` +
`bvSolve_qbe3WpSingleton_of_packed_len` (`0` `_native_obs` axioms, `<= std3`)! -/
theorem wit_bv8DeMorgan_packed_zero_hyp : bv8DeMorganExpr.Unsat := by
  have hv0 : Nat.shiftRight bv8DeMorganProgNat (8 * 228) = 1 := by
    dsimp only [bv8DeMorganProgNat]
    exact shiftRight_encodeBytes_eq_one bv8DeMorganProgBytes_length
  have hv1 : Nat.shiftRight kissatFuelNat (8 * 8) = 1 := by
    dsimp only [kissatFuelNat]
    exact shiftRight_encodeBytes_eq_one kissatFuelBytes_length
  have hwp := bvSolve_qbe3WpSingleton_of_packed_len 228 8 bv8DeMorganProgNat kissatFuelNat 8192
    hv0 hv1 (by decide)
  have hb0 : decodeByteArray bv8DeMorganProgNat = bv8DeMorganBA :=
    decodeByteArray_encodeBytes_eq_mk bv8DeMorganProgBytes
  have hb1 : decodeByteArray kissatFuelNat = kissatFuelBA :=
    decodeByteArray_encodeBytes_eq_mk kissatFuelBytes
  have hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray bv8DeMorganProgNat) (decodeByteArray kissatFuelNat) 8192 hwp = 20 :=
    (evalNativeBinRc_congr hb0 hb1 hwp
      (bvSolve_universal_qbe3WpSingleton bv8DeMorganBA kissatFuelBA 8192 bv8DeMorgan_fit8K)).trans
      bv8DeMorgan_evalNativeBinRc_20
  have hlen : bv8DeMorganProgWords.length = 57 := rfl
  have hunp : unpackWordsLE 57 bv8DeMorganPacked = bv8DeMorganProgWords := by
    dsimp only [bv8DeMorganPacked]; rw [← hlen]
    exact unpackWordsLE_packWordsLE bv8DeMorganProgWords bv8DeMorganProgWords_allU32
  have hparse : BVProg.parseWords (unpackWordsLE 57 bv8DeMorganPacked) = some bv8DeMorganExpr := by
    rw [hunp]; exact (rfl : BVProg.parseWords bv8DeMorganProgWords = some bv8DeMorganExpr)
  have hbound : Nat.shiftRight bv8DeMorganPacked (32 * 57) = 0 := by
    dsimp only [bv8DeMorganPacked]; rw [← hlen]
    exact packWordsLE_shiftRight_zero bv8DeMorganProgWords bv8DeMorganProgWords_allU32
  have hn : bv8DeMorganPacked + Nat.shiftLeft 1 (32 * 57) = bv8DeMorganProgNat := by
    dsimp only [bv8DeMorganPacked, bv8DeMorganProgNat, bv8DeMorganProgBytes]; rw [← hlen]
    exact packWordsLE_add_shiftLeft_eq_encodeBytes bv8DeMorganProgWords bv8DeMorganProgWords_allU32
  exact unsat_of_evalNativeBinRc_eq_20_packed 57 bv8DeMorganPacked bv8DeMorganProgNat
    kissatFuelNat 8192 bv8DeMorganExpr hwp hrc hparse hbound hn

/-! ## 4. Compile-Time `0`-Hyp (`isForall = false`) & `100%` `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [ ``wit_kissatUnsat_post_zero_hyp
            , ``wit_kissatUnsat_bytes_zero_hyp
            , ``wit_kissatUnsat_packed_zero_hyp
            , ``bv8DeMorgan_evalNativeBinRc_20
            , ``wit_bv8DeMorgan_bytes_zero_hyp
            , ``wit_bv8DeMorgan_packed_zero_hyp ] do
    let some info := env.find? nm
      | throwError "BvSolveInKernelBridgeTest: missing declaration {nm}"
    if info.type.isForall then
      throwError "BvSolveInKernelBridgeTest: expected 0-hyp for {nm}, got {info.type}"

#assert_std3 inst_bvSolveBufPost_of_alignedSlabIndep_eq_20
#assert_std3 inst_unsat_bytes_universal
#assert_std3 inst_unsat_packed_universal
#assert_std3 inst_bvSolveBufPost_packed_universal
#assert_std3 wit_kissatUnsat_post_zero_hyp
#assert_std3 wit_kissatUnsat_bytes_zero_hyp
#assert_std3 wit_kissatUnsat_packed_zero_hyp
#assert_std3 bv8DeMorganProgWords
#assert_std3 bv8DeMorganProgBytes
#assert_std3 bv8DeMorganBA
#assert_std3 bv8DeMorganProgNat
#assert_std3 bv8DeMorganPacked
#assert_std3 bv8DeMorganExpr
#assert_std3 bv8DeMorgan_evalNativeBinRc_20
#assert_std3 wit_bv8DeMorgan_bytes_zero_hyp
#assert_std3 wit_bv8DeMorgan_packed_zero_hyp

end LeanQbeTest.T.BvSolveInKernelBridgeTest
