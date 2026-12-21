/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Witness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Zero-Hypothesis Inductive Inner-Stages Witness
(`SingleFile/UnivIndStagesInner7Witness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
compile-time `#eval`-verified **`0`-hypothesis (`isForall = false`)** concrete real-`Mem 64`
non-vacuity witnesses exercising real compiled Stages `0`, `4`, `5`, `6`, `13`, and the
`SfIndCoreRemLoops7` reduction:

1. **Concrete Stage 0 (`wit_stage0_stateNew_zero_hyp`, `0` hyps, `isForall = false`)**:
   - Exercises real compiled `sfIndStage0_stateNew_compiled` on concrete `1,624`-byte mapped
     `nvMemCoreBadNp` (`LkLiveHeapExtCore nvRtAddr LkHeapMap.empty`, OOM `self = 0#64` on empty
     `MultiHeapInv`), AND constructs `sfIndStateNewPinMem` on concrete `288`-byte mapped
     `nvMemInd288` (`0x30000#64`) and extracts `pool`/`env` via `sfIndStateNewPinMem_pool_env`.
2. **Concrete Stage 4 (`wit_stage4_kTarget_true_zero_hyp`, `0` hyps, `isForall = false`)**:
   - Executes real compiled `sfIndStage4_initKTarget_inner` on concrete mapped `nvMemStage4True`
     (`k0 = 0#8`, `indSz = 1#64`, `st = 0x5000#64`) for `vTrueDecl` (`True : Prop`), proving
     `rc = 0#32 → (∃ R, (cell (t := i32) (0x5000#64 + 124#64) 0#32 ⋆ R) m') ∨ vTrueDecl.IsKTarget`.
3. **Concrete Stage 5 (`wit_stage5_largeElim_false_zero_hyp`, `0` hyps, `isForall = false`)**:
   - Executes real compiled `sfIndStage5_largeElim_inner` on concrete mapped `nvMemLargeFalse`
     (`False : Prop`, 0-constructor `Prop` path!), proving `m' = nvMemLargeFalse` AND
     `hasLE ≠ 0#32 → vFalseDecl.CanLargeElim`!
4. **Concrete Stage 6 (`wit_stage6_elimLevel_false_zero_hyp`, `0` hyps, `isForall = false`)**:
   - Executes real compiled `sfIndStage6_initElimLevel_inner` on concrete mapped `nvMemStage6Prop`
     (`hasLE = 0#32`, scalar `oldElim = 1#64`) on `lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod
     RoState.empty) nvExBotPsi RoState.empty`, proving `rc = 0#32 → (∃ R, (cell64 (0x5000#64 +
     128#64) 1#64 ⋆ R) m') ∨ ...`.
5. **Concrete Stage 13 (`wit_stage13_cleanInductBlock_zero_hyp`, `0` hyps, `isForall = false`)**:
   - Executes **REAL COMPILED `lk_env_update_clean_induct_block`** on the empty-block
     (`addD = 0#64, addSz = 0#64`) early-return path directly inside BOTH
     `sfCanonΓL1 lkSfRtLiveMod witStepSafeRo` (`0` mocks, `0` `Env.override`) AND conjunctive
     `sfIndStage13_cleanInductBlock_conj_compiled` on `sfCanonΓL1 lkSfRtLiveMod RoState.empty` over
     the concrete finite `Mem 64` from `wit_stepSafe_delCap16_quotInitFalse_zero_hyp`!
6. **Master `0`-Hypothesis Capstone (`wit_remLoops7_concrete`,
   `nv_indStagesInner7_zero_hyp_witness`, `isForall = false`)**:
   - Inhabits `SfIndCoreRemLoops7` concretely on `sfCanonΓL1 lkSfRtLiveMod RoState.empty` +
     `nvMemCoreBadNp` (discharging `rem_loops` via the Stage-0 OOM short-circuit on empty
     `MultiHeapInv nvRtAddr [] AllocMap.empty` with `Post0 := fun _ _ => False`) and feeds it into
     `sfIndCoreStagesInner7_of_remLoops7` and `sfIndCoreEntryFaithful_of_remLoops7` alongside all
     five concrete stage witnesses! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Witness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitnessBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Witness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7StateNew
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanBlk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Top
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1 lkIndPreK

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesInner7Witness leaked arch imports: {arch.toList}"

private theorem nvCoreMemPred_to_extCore {m : Mem 64}
    (hm : nvCoreMemPred nvDeclHdr2 2#64 m) :
    (LkLiveHeapExtCore nvRtAddr LkHeapMap.empty ⋆
      (LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
       cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64)) m := by
  unfold nvCoreMemPred at hm
  have hSp : ((MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
      lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                             liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }) ⋆
      (LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
       cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64)) m := by
    fperm hm
  refine sep_mono (fun mx hmx => ?_) hSp
  refine ⟨[], AllocMap.empty,
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 },
    [], [], 0, List.nodup_nil, fun p => by simp [LkHeapMap.empty],
    fun _ _ h => by simp [LkHeapMap.empty] at h, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
    fun h => absurd h (by decide), ?_⟩
  dsimp only [lkDelStackMem, lkHeapObjsMem]
  rw [ite_eq_left rfl]; simp only [sep_emp]; exact hmx

private theorem nvMemCoreBadNp_sep_w : nvCoreMemPred nvDeclHdr2 2#64 nvMemCoreBadNp := by
  have hD : (LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
      cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64)
      ((nvDeclBytes nvDeclHdr2 2#64).At nvDeclAddr) := by
    have h1 : LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2
        ((LeanObjHdr.toBytes nvDeclHdr2).At nvDeclAddr) := rfl
    have h2 := array64_2_at (nvDeclAddr + 8#64) 0#64 2#64
    have h12 := at_append_sep (n1 := 8) (n2 := 16) (LeanObjHdr.toBytes_length nvDeclHdr2)
      (by simp [bytes64_length]) (by decide) h1 h2
    have e16 : nvDeclAddr + 8#64 + 8#64 = nvDeclAddr + 16#64 := rfl
    rw [e16] at h12; unfold nvDeclBytes; fperm h12
  have hAll := at_append_sep (n1 := 1600) (n2 := 24) nvRtBytes_len
    (by simp [nvDeclBytes, LeanObjHdr.toBytes_length, bytes64_length]) (by decide)
    nvRt_mheap_ok hD
  unfold nvCoreMemPred nvMemCoreBadNp; fperm hAll

private theorem sep_union_of_disj_w {P Q : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hd : ∀ k, k ∈ m1 → k ∉ m2) (h1 : P m1) (h2 : Q m2) : (P ⋆ Q) (m1 ∪ m2) :=
  sep_iff.mpr ⟨m1, m2, rfl, inter_empty_of_disj hd, h1, h2⟩

private theorem rep_append_w (a b : Nat) (x : UInt8) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem nvMemInd288_pin_w :
    ∃ R, (sfIndStateNewPinMem 0x30000#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ R) nvMemInd288 := by
  have h4 : (cell64 0x30000#64 0#64 ⋆ cell64 (0x30000#64 + 8#64) 0#64 ⋆
      cell64 (0x30000#64 + 16#64) 0#64 ⋆ cell64 (0x30000#64 + 24#64) 0#64)
      ((List.replicate 32 (0 : UInt8)).At 0x30000#64) := by
    have a := array64_2_at 0x30000#64 0#64 0#64
    have b := array64_2_at (0x30000#64 + 16#64) 0#64 0#64
    have ab := at_append_sep (n1 := 16) (n2 := 16) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) a b
    have e : bytes64 [0#64, 0#64] ++ bytes64 [0#64, 0#64] = List.replicate 32 0 := by decide
    have e24 : 0x30000#64 + 16#64 + 8#64 = 0x30000#64 + 24#64 := rfl
    rw [e, e24] at ab; fperm ab
  have h2 : (cell64 (0x30000#64 + 72#64) 0#64 ⋆ cell64 (0x30000#64 + 80#64) 0#64)
      ((List.replicate 16 (0 : UInt8)).At (0x30000#64 + 72#64)) := by
    have a := array64_2_at (0x30000#64 + 72#64) 0#64 0#64
    have e : bytes64 [0#64, 0#64] = List.replicate 16 0 := by decide
    have e80 : 0x30000#64 + 72#64 + 8#64 = 0x30000#64 + 80#64 := rfl
    rw [e, e80] at a; exact a
  have hA := at_append_sep (n1 := 16) (n2 := 200) List.length_replicate List.length_replicate
    (by decide) h2 (rfl : Eq ((List.replicate 200 (0 : UInt8)).At (0x30000#64 + 88#64)) _)
  have hA' : (cell64 (0x30000#64 + 72#64) 0#64 ⋆ cell64 (0x30000#64 + 80#64) 0#64 ⋆
      Eq ((List.replicate 200 (0 : UInt8)).At (0x30000#64 + 88#64)))
      ((List.replicate 216 (0 : UInt8)).At (0x30000#64 + 72#64)) := by
    rw [rep_append_w] at hA; fperm hA
  have hB := at_append_sep (n1 := 40) (n2 := 216) List.length_replicate List.length_replicate
    (by decide) (rfl : Eq ((List.replicate 40 (0 : UInt8)).At (0x30000#64 + 32#64)) _) hA'
  have hB' : (Eq ((List.replicate 40 (0 : UInt8)).At (0x30000#64 + 32#64)) ⋆
      cell64 (0x30000#64 + 72#64) 0#64 ⋆ cell64 (0x30000#64 + 80#64) 0#64 ⋆
      Eq ((List.replicate 200 (0 : UInt8)).At (0x30000#64 + 88#64)))
      ((List.replicate 256 (0 : UInt8)).At (0x30000#64 + 32#64)) := by
    rw [rep_append_w] at hB; fperm hB
  have hC := at_append_sep (n1 := 32) (n2 := 256) List.length_replicate List.length_replicate
    (by decide) h4 hB'
  rw [rep_append_w] at hC
  exact ⟨_, by dsimp only [sfIndStateNewPinMem]; unfold nvMemInd288; fperm hC⟩

private theorem bytes_disj_at {a1 a2 : BitVec 64} {bs1 bs2 : List UInt8}
    (h : a1.toNat + bs1.length ≤ a2.toNat ∧ a2.toNat + bs2.length < 2 ^ 64) :
    ∀ x, x ∈ bs1.At a1 → x ∉ bs2.At a2 := by
  intro x h1 h2
  obtain ⟨i1, hi1, he1⟩ := (mem_At_iff _ _ _).mp h1
  obtain ⟨i2, hi2, he2⟩ := (mem_At_iff _ _ _).mp h2
  have hn := congrArg BitVec.toNat (he1.symm.trans he2)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega

private theorem nvMemLargeFalse_sep_w :
    let st : BitVec 64 := 0x5000#64
    let indData : BitVec 64 := 0x5200#64
    let it0 : BitVec 64 := 0x5300#64
    (cell (t := i32) (st + 120#64) 0#32 ⋆ cell (t := i32) (st + 124#64) 0#32 ⋆
     Eq ((List.replicate 40 (0 : UInt8)).At (st + 128#64)) ⋆
     cell64 (st + 168#64) indData ⋆ cell64 (st + 176#64) 1#64 ⋆
     Eq ((List.replicate 80 (0 : UInt8)).At (st + 184#64)) ⋆
     cell (t := i32) (st + 264#64) 0#32 ⋆ cell (t := i32) (st + 268#64) 1#32 ⋆
     cell64 indData it0 ⋆ cell64 (it0 + 24#64) 1#64) nvMemLargeFalse := by
  let st : BitVec 64 := 0x5000#64
  let indData : BitVec 64 := 0x5200#64
  let it0 : BitVec 64 := 0x5300#64
  have a5 := at_append_sep (n1 := 4) (n2 := 4) (Int.toBytes_length 4 _) (Int.toBytes_length 4 _)
    (by decide) (cell32_at (st + 264#64) 0#32) (cell32_at (st + 268#64) 1#32)
  have a4 := at_append_sep (n1 := 80) (n2 := 8) List.length_replicate
    (by simp [Int.toBytes_length]) (by decide)
    (rfl : Eq ((List.replicate 80 (0 : UInt8)).At (st + 184#64)) _) a5
  have a3 := at_append_sep (n1 := 16) (n2 := 88) (by simp [bytes64_length])
    (by simp [Int.toBytes_length]) (by decide) (array64_2_at (st + 168#64) indData 1#64) a4
  have a2b := at_append_sep (n1 := 4) (n2 := 40) (Int.toBytes_length 4 _) List.length_replicate
    (by decide) (cell32_at (st + 124#64) 0#32)
    (rfl : Eq ((List.replicate 40 (0 : UInt8)).At (st + 128#64)) _)
  have h44 : Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 40 (0 : UInt8) =
      List.replicate 44 0 := by decide
  rw [h44] at a2b
  have a2 := at_append_sep (n1 := 44) (n2 := 104) List.length_replicate
    (by simp [bytes64_length, Int.toBytes_length]) (by decide) a2b a3
  have a1 := at_append_sep (n1 := 4) (n2 := 148) (Int.toBytes_length 4 _)
    (by simp [bytes64_length, Int.toBytes_length]) (by decide) (cell32_at (st + 120#64) 0#32) a2
  have e176 : st + 168#64 + 8#64 = st + 176#64 := rfl
  rw [e176] at a1
  have hLen152 : (Int.toBytes 4 (0#32 : BitVec 32).toInt ++
      (List.replicate 44 0 ++ (bytes64 [indData, 1#64] ++
        (List.replicate 80 0 ++ (Int.toBytes 4 (0#32 : BitVec 32).toInt ++
          Int.toBytes 4 (1#32 : BitVec 32).toInt))))).length = 152 := by
    simp only [List.length_append, List.length_replicate, Int.toBytes_length, bytes64_length]
    decide
  have hAssoc : Int.toBytes 4 (0#32 : BitVec 32).toInt ++
      (List.replicate 44 0 ++ (bytes64 [indData, 1#64] ++
        (List.replicate 80 0 ++ (Int.toBytes 4 (0#32 : BitVec 32).toInt ++
          Int.toBytes 4 (1#32 : BitVec 32).toInt)))) =
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 44 0 ++
        bytes64 [indData, 1#64] ++ List.replicate 80 0 ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt := by
    simp only [List.append_assoc]
  rw [hAssoc] at a1 hLen152
  have hLen8a : (bytes64 [it0]).length = 8 := by simp [bytes64_length]
  have hLen8b : (bytes64 [1#64]).length = 8 := by simp [bytes64_length]
  have h12 := sep_union_of_disj_w (bytes_disj_at (by rw [hLen152, hLen8a]; decide)) a1
    (cell64_at indData it0)
  have hD3 : ∀ x, x ∈ (((Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 44 0 ++
        bytes64 [indData, 1#64] ++ List.replicate 80 0 ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++
        Int.toBytes 4 (1#32 : BitVec 32).toInt).At (st + 120#64)) ∪
      ((bytes64 [it0]).At indData)) → x ∉ ((bytes64 [1#64]).At (it0 + 24#64)) := by
    intro x hx; rw [Std.ExtHashMap.mem_union_iff] at hx
    rcases hx with h | h
    · exact bytes_disj_at (by rw [hLen152, hLen8b]; decide) x h
    · exact bytes_disj_at (by rw [hLen8a, hLen8b]; decide) x h
  have hAll := sep_union_of_disj_w hD3 h12 (cell64_at (it0 + 24#64) 1#64)
  unfold nvMemLargeFalse; dsimp only; fperm hAll

public section

/-! ## 1. Concrete Real-`Mem 64` Stage 4 & Stage 6 Witness Memories -/

/-- Concrete mapped `Mem 64` for Stage 4 (`lk_ind_init_k_target`, `k0 = 0#8`, `indSz = 1#64`,
`st = 0x5000#64`, `indData = 0x5200#64`, `it0 = 0x5300#64`) for `True : Prop`. -/
@[expose] def nvMemStage4True : Mem 64 :=
  let st : BitVec 64 := 0x5000#64
  let indData : BitVec 64 := 0x5200#64
  let it0 : BitVec 64 := 0x5300#64
  ((bytes64 [0x1000#64]).At st) ∪
  ((bytes64 [0#64]).At (st + 80#64)) ∪
  ((bytes64 [1#64]).At (st + 112#64)) ∪
  ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (st + 124#64)) ∪
  ((bytes64 [indData, 1#64]).At (st + 168#64)) ∪
  ((bytes64 [it0]).At indData) ∪
  (([0] : List UInt8).At (it0 + 33#64))

/-- Concrete mapped `Mem 64` for Stage 6 (`lk_ind_init_elim_level`, `hasLE = 0#32`, scalar
`oldElim = 1#64`, `st = 0x5000#64`, `rt = 0x1000#64`). -/
@[expose] def nvMemStage6Prop : Mem 64 :=
  let st : BitVec 64 := 0x5000#64
  ((bytes64 [0x1000#64]).At st) ∪
  ((bytes64 [1#64]).At (st + 128#64)) ∪
  ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (st + 268#64))

/-! ## 2. Zero-Hypothesis (`isForall = false`) Stage 0, 4, 5, 6, 13 Concrete Witnesses -/

/-- **Stage 0 `0`-Hyp Witness (`wit_stage0_stateNew_zero_hyp`, `isForall = false`)**:
executes real compiled `sfIndStage0_stateNew_compiled` on concrete `1,624`-byte mapped
`nvMemCoreBadNp` (OOM `self = 0#64` on empty `MultiHeapInv`) AND verifies `sfIndStateNewPinMem`
`pool`/`env` extraction (`sfIndStateNewPinMem_pool_env`) on concrete `288`-byte `nvMemInd288`! -/
theorem wit_stage0_stateNew_zero_hyp :
    (lkIndStateNewSpec (lkIndPreK 13 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) nvExBotPsi
        RoState.empty)
      (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0#64, 0x4000#64, ()) nvMemCoreBadNp
      (fun (self, ()) _ => self = 0#64 ∧ (self ≠ 0#64 → True))
      (fun _ _ _ _ => False)) ∧
    ((∀ p R, (cell64 (0x30000#64 + 8#64) p ⋆ R) nvMemInd288 → p = 0#64) ∧
     (∀ e R, (cell64 (0x30000#64 + 16#64) e ⋆ R) nvMemInd288 → e = 0#64)) := by
  constructor
  · have hm0 := nvMemCoreBadNp_sep_w
    have hEmp : ∃ R, (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆ R) nvMemCoreBadNp :=
      ⟨_, by unfold nvCoreMemPred at hm0; fperm hm0⟩
    have hBase : lkIndStateNewSpec
        (lkIndPreK 13 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) nvExBotPsi RoState.empty)
        (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0#64, 0x4000#64, ()) nvMemCoreBadNp
        (fun (self, ()) _ => self = 0#64) (fun _ _ _ _ => False) := by
      dsimp only [lkIndStateNewSpec, Env.InductiveWp5.cMalloc, Env.InductiveWp5.cCall1,
        Env.InductiveWp5.cCall]
      refine ⟨fun (s, ()) _ => s = 0#64,
        lkIndPre13_enter_malloc ⟨[], AllocMap.empty, _, by unfold nvCoreMemPred at hm0; fperm hm0,
          fun p m' hres => ?_⟩,
        fun ⟨s, ⟨⟩⟩ _ hs => by subst s; rw [ite_eq_left rfl]⟩
      rcases hres with ⟨rfl, _, _⟩ | ⟨regs', cap, hGeom, _, _, _, _, _, _, _, _, hm'⟩
      · rfl
      · obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm'
        obtain ⟨_, _, _, _, ⟨_, _, _, hstLive, _⟩, _⟩ := sep_iff.mp hm1
        have hNil' : regs' = [] := List.eq_nil_of_length_eq_zero hGeom.1
        subst hNil'
        have hEq := congrFun hstLive p
        simp [multiLive, AllocMap.empty, AllocMap.insert] at hEq
    have hRes := sfIndStage0_stateNew_compiled (kept := []) (Post0 := fun _ _ => True)
      (PostOut := fun _ _ => True)
      (nvCoreMemPred_to_extCore hm0) (fun _ h => nomatch h)
      (fun hne => absurd hEmp hne) (fun _ _ _ _ _ _ => trivial) hBase
    refine Eq.mpr ?_ hRes
    congr 1
  · exact sfIndStateNewPinMem_pool_env nvMemInd288_pin_w

/-- **Stage 4 `0`-Hyp Witness (`wit_stage4_kTarget_true_zero_hyp`, `isForall = false`)**:
executes real compiled `sfIndStage4_initKTarget_inner` on concrete mapped `nvMemStage4True`
(`k0 = 0#8`, `indSz = 1#64`) for `vTrueDecl` (`True : Prop`)! -/
theorem wit_stage4_kTarget_true_zero_hyp :
    lkIndInitKTargetSpec (0x5000#64, ()) nvMemStage4True
      (fun (rc, ()) m' => rc = 0#32 ∧
        (rc = 0#32 →
          (∃ R, (cell (t := i32) (0x5000#64 + 124#64) 0#32 ⋆ R) m') ∨ vTrueDecl.IsKTarget))
      (fun _ _ _ _ => False) := by
  let st : BitVec 64 := 0x5000#64
  let indData : BitVec 64 := 0x5200#64
  let it0 : BitVec 64 := 0x5300#64
  have hm12 : (cell64 st 0x1000#64 ⋆ cell64 (st + 80#64) 0#64)
      (((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [0#64]).At (st + 80#64))) :=
    sep_union_of_disj_w (bytes_disj_at (by decide)) (cell64_at st 0x1000#64)
      (cell64_at (st + 80#64) 0#64)
  have hm13 : (cell64 st 0x1000#64 ⋆ cell64 (st + 80#64) 0#64 ⋆ cell64 (st + 112#64) 1#64)
      ((((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [0#64]).At (st + 80#64))) ∪
       ((bytes64 [1#64]).At (st + 112#64))) := by
    have hD : ∀ x, x ∈ (((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [0#64]).At (st + 80#64))) →
        x ∉ ((bytes64 [1#64]).At (st + 112#64)) := by
      intro x hx; rw [Std.ExtHashMap.mem_union_iff] at hx
      rcases hx with h | h
      · exact bytes_disj_at (by decide) x h
      · exact bytes_disj_at (by decide) x h
    have t := sep_union_of_disj_w hD hm12 (cell64_at (st + 112#64) 1#64); fperm t
  have hm14 : (cell64 st 0x1000#64 ⋆ cell64 (st + 80#64) 0#64 ⋆ cell64 (st + 112#64) 1#64 ⋆
      cell (t := i32) (st + 124#64) 0#32)
      (((((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [0#64]).At (st + 80#64))) ∪
        ((bytes64 [1#64]).At (st + 112#64))) ∪
       ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (st + 124#64))) := by
    have hD : ∀ x, x ∈ ((((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [0#64]).At (st + 80#64))) ∪
        ((bytes64 [1#64]).At (st + 112#64))) →
        x ∉ ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (st + 124#64)) := by
      intro x hx; simp only [Std.ExtHashMap.mem_union_iff] at hx
      rcases hx with (h | h) | h <;> exact bytes_disj_at (by decide) x h
    have t := sep_union_of_disj_w hD hm13 (cell32_at (st + 124#64) 0#32); fperm t
  have hm15 : (cell64 st 0x1000#64 ⋆ cell64 (st + 80#64) 0#64 ⋆ cell64 (st + 112#64) 1#64 ⋆
      cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 168#64) indData ⋆
      cell64 (st + 176#64) 1#64)
      ((((((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [0#64]).At (st + 80#64))) ∪
        ((bytes64 [1#64]).At (st + 112#64))) ∪
        ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (st + 124#64))) ∪
       ((bytes64 [indData, 1#64]).At (st + 168#64))) := by
    have hD : ∀ x, x ∈ (((((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [0#64]).At (st + 80#64))) ∪
        ((bytes64 [1#64]).At (st + 112#64))) ∪
        ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (st + 124#64))) →
        x ∉ ((bytes64 [indData, 1#64]).At (st + 168#64)) := by
      intro x hx; simp only [Std.ExtHashMap.mem_union_iff] at hx
      rcases hx with ((h | h) | h) | h <;> exact bytes_disj_at (by decide) x h
    have hArr := array64_2_at (st + 168#64) indData 1#64
    have e176 : st + 168#64 + 8#64 = st + 176#64 := rfl
    rw [e176] at hArr
    have t := sep_union_of_disj_w hD hm14 hArr; fperm t
  have hm16 : (cell64 st 0x1000#64 ⋆ cell64 (st + 80#64) 0#64 ⋆ cell64 (st + 112#64) 1#64 ⋆
      cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 168#64) indData ⋆
      cell64 (st + 176#64) 1#64 ⋆ cell64 indData it0)
      (((((((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [0#64]).At (st + 80#64))) ∪
        ((bytes64 [1#64]).At (st + 112#64))) ∪
        ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (st + 124#64))) ∪
        ((bytes64 [indData, 1#64]).At (st + 168#64))) ∪
       ((bytes64 [it0]).At indData)) := by
    have hD : ∀ x, x ∈ ((((((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [0#64]).At (st + 80#64))) ∪
        ((bytes64 [1#64]).At (st + 112#64))) ∪
        ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (st + 124#64))) ∪
        ((bytes64 [indData, 1#64]).At (st + 168#64))) →
        x ∉ ((bytes64 [it0]).At indData) := by
      intro x hx; simp only [Std.ExtHashMap.mem_union_iff] at hx
      rcases hx with (((h | h) | h) | h) | h <;> exact bytes_disj_at (by decide) x h
    have t := sep_union_of_disj_w hD hm15 (cell64_at indData it0); fperm t
  have hmAll : (cell64 st 0x1000#64 ⋆ cell64 (st + 80#64) 0#64 ⋆ cell64 (st + 112#64) 1#64 ⋆
      cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 168#64) indData ⋆
      cell64 (st + 176#64) 1#64 ⋆ cell64 indData it0 ⋆ cell (t := i8) (it0 + 33#64) 0#8)
      nvMemStage4True := by
    have hD : ∀ x, x ∈ (((((((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [0#64]).At (st + 80#64))) ∪
        ((bytes64 [1#64]).At (st + 112#64))) ∪
        ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (st + 124#64))) ∪
        ((bytes64 [indData, 1#64]).At (st + 168#64))) ∪
        ((bytes64 [it0]).At indData)) →
        x ∉ (([0] : List UInt8).At (it0 + 33#64)) := by
      intro x hx; simp only [Std.ExtHashMap.mem_union_iff] at hx
      rcases hx with ((((h | h) | h) | h) | h) | h <;> exact bytes_disj_at (by decide) x h
    have hByte : cell (t := i8) (it0 + 33#64) 0#8 (([0] : List UInt8).At (it0 + 33#64)) := by
      change bytes (it0 + 33#64) (Int.toBytes 1 (0#8 : BitVec 8).toInt) _; rfl
    have t := sep_union_of_disj_w hD hm16 hByte; unfold nvMemStage4True; fperm t
  have hBase : lkIndInitKTargetSpec (st, ()) nvMemStage4True (fun (rc, ()) _ => rc = 0#32)
      (fun _ _ _ _ => False) := by
    refine ⟨0x1000#64, 0#64, 1#64, indData, 1#64, it0, 0#32, 0#8,
      cell64 indData it0 ⋆ cell (t := i8) (it0 + 33#64) 0#8,
      cell64 st 0x1000#64 ⋆ cell64 (st + 80#64) 0#64 ⋆ cell64 (st + 112#64) 1#64 ⋆
        cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 168#64) indData ⋆
        cell64 (st + 176#64) 1#64,
      by fperm hmAll, by fperm hmAll, fun m1 hm1 => ?_⟩
    rw [ite_eq_left rfl]
    refine ⟨[it0], [0#8],
      cell64 st 0x1000#64 ⋆ cell64 (st + 80#64) 0#64 ⋆ cell64 (st + 112#64) 1#64 ⋆
        cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 168#64) indData ⋆
        cell64 (st + 176#64) 1#64 ⋆ cell (t := i8) (it0 + 33#64) 0#8,
      rfl, rfl, by decide, by decide, ?_, fun i hi => ?_, rfl⟩
    · simp only [lkU64Array, sep_emp]; fperm hm1
    · have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨cell64 st 0x1000#64 ⋆ cell64 (st + 80#64) 0#64 ⋆ cell64 (st + 112#64) 1#64 ⋆
        cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 168#64) indData ⋆
        cell64 (st + 176#64) 1#64 ⋆ cell64 indData it0, ?_⟩
      dsimp only [List.getD]; fperm hm1
  exact sfIndStage4_initKTarget_inner (vd := vTrueDecl)
    (fun _ _ _ _ h => lkLevelNormalizesToZeroSpec_mono2 _ _ _ _ _ _ h fun _ _ hk =>
      ⟨hk, fun _ _ _ => rfl⟩)
    (fun _ _ _ _ => ⟨_, rfl⟩)
    (fun it _ _ _ _ hit _ _ _ => by cases hit; exact ⟨_, rfl, rfl⟩)
    hBase

/-- **Stage 5 `0`-Hyp Witness (`wit_stage5_largeElim_false_zero_hyp`, `isForall = false`)**:
executes real compiled `sfIndStage5_largeElim_inner` directly on concrete mapped `nvMemLargeFalse`
(`False : Prop`, 0-constructor `Prop` path!), proving `m' = nvMemLargeFalse` AND
`hasLE ≠ 0#32 → vFalseDecl.CanLargeElim`! -/
theorem wit_stage5_largeElim_false_zero_hyp :
    lkIndCheckLargeElimSpec (0x5000#64, ()) nvMemLargeFalse
      (fun (rc, ()) m' => ((rc = 0#32 ∧ m' = nvMemLargeFalse) ∧
          (rc = 0#32 → vFalseDecl.CanLargeElim)) ∧
        (rc = 0#32 → m' = nvMemLargeFalse ∧
          ∀ (hasLE : BitVec 32) R, (cell (t := i32) (0x5000#64 + 268#64) hasLE ⋆ R) m' →
            hasLE ≠ 0#32 → vFalseDecl.CanLargeElim))
      (fun _ _ _ _ => False) := by
  have hm := nvMemLargeFalse_sep_w
  dsimp only at hm
  have hm120 : (cell (t := i32) (0x5000#64 + 120#64) 0#32 ⋆
      (cell (t := i32) (0x5000#64 + 124#64) 0#32 ⋆
       Eq ((List.replicate 40 (0 : UInt8)).At (0x5000#64 + 128#64)) ⋆
       cell64 (0x5000#64 + 168#64) 0x5200#64 ⋆ cell64 (0x5000#64 + 176#64) 1#64 ⋆
       Eq ((List.replicate 80 (0 : UInt8)).At (0x5000#64 + 184#64)) ⋆
       cell (t := i32) (0x5000#64 + 264#64) 0#32 ⋆ cell (t := i32) (0x5000#64 + 268#64) 1#32 ⋆
       cell64 0x5200#64 0x5300#64 ⋆ cell64 (0x5300#64 + 24#64) 1#64)) nvMemLargeFalse := by
    fperm hm
  have hm124 : (cell (t := i32) (0x5000#64 + 124#64) 0#32 ⋆
      (cell (t := i32) (0x5000#64 + 120#64) 0#32 ⋆
       Eq ((List.replicate 40 (0 : UInt8)).At (0x5000#64 + 128#64)) ⋆
       cell64 (0x5000#64 + 168#64) 0x5200#64 ⋆ cell64 (0x5000#64 + 176#64) 1#64 ⋆
       Eq ((List.replicate 80 (0 : UInt8)).At (0x5000#64 + 184#64)) ⋆
       cell (t := i32) (0x5000#64 + 264#64) 0#32 ⋆ cell (t := i32) (0x5000#64 + 268#64) 1#32 ⋆
       cell64 0x5200#64 0x5300#64 ⋆ cell64 (0x5300#64 + 24#64) 1#64)) nvMemLargeFalse := by
    fperm hm
  have hm168 : (cell64 (0x5000#64 + 168#64) 0x5200#64 ⋆
      (cell (t := i32) (0x5000#64 + 120#64) 0#32 ⋆ cell (t := i32) (0x5000#64 + 124#64) 0#32 ⋆
       Eq ((List.replicate 40 (0 : UInt8)).At (0x5000#64 + 128#64)) ⋆
       cell64 (0x5000#64 + 176#64) 1#64 ⋆
       Eq ((List.replicate 80 (0 : UInt8)).At (0x5000#64 + 184#64)) ⋆
       cell (t := i32) (0x5000#64 + 264#64) 0#32 ⋆ cell (t := i32) (0x5000#64 + 268#64) 1#32 ⋆
       cell64 0x5200#64 0x5300#64 ⋆ cell64 (0x5300#64 + 24#64) 1#64)) nvMemLargeFalse := by
    fperm hm
  have hm176 : (cell64 (0x5000#64 + 176#64) 1#64 ⋆
      (cell (t := i32) (0x5000#64 + 120#64) 0#32 ⋆ cell (t := i32) (0x5000#64 + 124#64) 0#32 ⋆
       Eq ((List.replicate 40 (0 : UInt8)).At (0x5000#64 + 128#64)) ⋆
       cell64 (0x5000#64 + 168#64) 0x5200#64 ⋆
       Eq ((List.replicate 80 (0 : UInt8)).At (0x5000#64 + 184#64)) ⋆
       cell (t := i32) (0x5000#64 + 264#64) 0#32 ⋆ cell (t := i32) (0x5000#64 + 268#64) 1#32 ⋆
       cell64 0x5200#64 0x5300#64 ⋆ cell64 (0x5300#64 + 24#64) 1#64)) nvMemLargeFalse := by
    fperm hm
  have hmIt0 : (cell64 0x5200#64 0x5300#64 ⋆
      (cell (t := i32) (0x5000#64 + 120#64) 0#32 ⋆ cell (t := i32) (0x5000#64 + 124#64) 0#32 ⋆
       Eq ((List.replicate 40 (0 : UInt8)).At (0x5000#64 + 128#64)) ⋆
       cell64 (0x5000#64 + 168#64) 0x5200#64 ⋆ cell64 (0x5000#64 + 176#64) 1#64 ⋆
       Eq ((List.replicate 80 (0 : UInt8)).At (0x5000#64 + 184#64)) ⋆
       cell (t := i32) (0x5000#64 + 264#64) 0#32 ⋆ cell (t := i32) (0x5000#64 + 268#64) 1#32 ⋆
       cell64 (0x5300#64 + 24#64) 1#64)) nvMemLargeFalse := by
    fperm hm
  have hmCt1 : (cell64 (0x5300#64 + 24#64) 1#64 ⋆
      (cell (t := i32) (0x5000#64 + 120#64) 0#32 ⋆ cell (t := i32) (0x5000#64 + 124#64) 0#32 ⋆
       Eq ((List.replicate 40 (0 : UInt8)).At (0x5000#64 + 128#64)) ⋆
       cell64 (0x5000#64 + 168#64) 0x5200#64 ⋆ cell64 (0x5000#64 + 176#64) 1#64 ⋆
       Eq ((List.replicate 80 (0 : UInt8)).At (0x5000#64 + 184#64)) ⋆
       cell (t := i32) (0x5000#64 + 264#64) 0#32 ⋆ cell (t := i32) (0x5000#64 + 268#64) 1#32 ⋆
       cell64 0x5200#64 0x5300#64)) nvMemLargeFalse := by
    fperm hm
  refine sfIndStage5_largeElim_inner (vd := vFalseDecl)
    (fun isNotZ R h hne => absurd (sfCell32_agree h hm120) hne)
    (fun indSz R h => by rw [sfCell64_agree h hm176]; rfl)
    (by decide)
    (fun indData it0 ctors nCt ⟨R1, hInd⟩ it hit ⟨Rc, hCt⟩ ⟨α, Elem, xs, _, hmem, hnEq⟩ => ?_)
    (fun _ _ _ _ _ _ hit hc => by cases hit; cases hc)
    (Or.inl ⟨_, hm124⟩)
    nvExec_largeElim_false
  have hId : indData = 0x5200#64 :=
    sfCell64_agree (by fperm hInd : (cell64 (0x5000#64 + 168#64) indData ⋆ _) nvMemLargeFalse) hm168
  subst hId
  have hIt : it0 = 0x5300#64 :=
    sfCell64_agree (by fperm hInd : (cell64 0x5200#64 it0 ⋆ _) nvMemLargeFalse) hmIt0
  subst hIt
  have hCt1 : ctors = 1#64 := sfCell64_agree hCt hmCt1
  subst hCt1
  have hNil : xs = [] := by
    cases xs with
    | nil => rfl
    | cons _ _ => exact absurd hmem.1 (by decide)
  subst hNil; rw [← hnEq]; cases hit; rfl

/-- **Stage 6 `0`-Hyp Witness (`wit_stage6_elimLevel_false_zero_hyp`, `isForall = false`)**:
executes real compiled `sfIndStage6_initElimLevel_inner` on concrete mapped `nvMemStage6Prop`
(`hasLE = 0#32`, scalar `oldElim = 1#64`) directly on `lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod
RoState.empty) nvExBotPsi RoState.empty`! -/
theorem wit_stage6_elimLevel_false_zero_hyp :
    lkIndInitElimLevelSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) nvExBotPsi
        RoState.empty) "lk_ind_mk_u_name" [i64] [i64])
      (Env.InductiveWp5.cSpec (lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) nvExBotPsi
        RoState.empty) "lk_name_append_index_after" [i64, i64, i64] [i64])
      (0x5000#64, ()) nvMemStage6Prop
      (fun (rc, ()) m' => rc = 0#32 ∧
        (rc = 0#32 →
          (∃ R, (cell64 (0x5000#64 + 128#64) 1#64 ⋆ R) m') ∨
          (vFalseDecl.CanLargeElim ∧ lkIndPickElimNamePure [] ∉ ([] : List LkName) ∧
            (lkIndPickElimNamePure [] :: ([] : List LkName)).Nodup)))
      (fun _ _ _ _ => False) := by
  let st : BitVec 64 := 0x5000#64
  have hm12 : (cell64 st 0x1000#64 ⋆ cell64 (st + 128#64) 1#64)
      (((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [1#64]).At (st + 128#64))) :=
    sep_union_of_disj_w (bytes_disj_at (by decide)) (cell64_at st 0x1000#64)
      (cell64_at (st + 128#64) 1#64)
  have hmAll : (cell64 st 0x1000#64 ⋆ cell64 (st + 128#64) 1#64 ⋆
      cell (t := i32) (st + 268#64) 0#32) nvMemStage6Prop := by
    have hD : ∀ x, x ∈ (((bytes64 [0x1000#64]).At st) ∪ ((bytes64 [1#64]).At (st + 128#64))) →
        x ∉ ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (st + 268#64)) := by
      intro x hx; rw [Std.ExtHashMap.mem_union_iff] at hx
      rcases hx with h | h <;> exact bytes_disj_at (by decide) x h
    have t := sep_union_of_disj_w hD hm12 (cell32_at (st + 268#64) 0#32)
    unfold nvMemStage6Prop; fperm t
  have hmAll268 : (cell (t := i32) (st + 268#64) 0#32 ⋆
      (cell64 st 0x1000#64 ⋆ cell64 (st + 128#64) 1#64)) nvMemStage6Prop := by fperm hmAll
  have hBase : lkIndInitElimLevelSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) nvExBotPsi
        RoState.empty) "lk_ind_mk_u_name" [i64] [i64])
      (Env.InductiveWp5.cSpec (lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) nvExBotPsi
        RoState.empty) "lk_name_append_index_after" [i64, i64, i64] [i64])
      (st, ()) nvMemStage6Prop (fun (rc, ()) _ => rc = 0#32) (fun _ _ _ _ => False) := by
    refine ⟨0#32, 0x1000#64, cell64 (st + 128#64) 1#64, by fperm hmAll, ?_⟩
    rw [ite_eq_left rfl]
    refine ⟨1#64, cell64 st 0x1000#64 ⋆ cell (t := i32) (st + 268#64) 0#32, by fperm hmAll, ?_⟩
    right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
    exact ⟨1#64, cell64 st 0x1000#64 ⋆ cell (t := i32) (st + 268#64) 0#32, by fperm hmAll,
      fun _ _ => rfl⟩
  have hRes := sfIndStage6_initElimLevel_inner (vd := vFalseDecl) (lps := []) List.nodup_nil
    (fun v R hm hvne => absurd (sfCell32_agree hm hmAll268) hvne) hBase
  refine Eq.mpr ?_ hRes; congr 1

/-- **Stage 13 `0`-Hyp Witness (`wit_stage13_cleanInductBlock_zero_hyp`, `isForall = false`)**:
executes **REAL COMPILED `lk_env_update_clean_induct_block`** on the empty-block
(`addD = 0#64, addSz = 0#64`) early-return path directly inside BOTH
`sfCanonΓL1 lkSfRtLiveMod witStepSafeRo` AND conjunctive
`sfIndStage13_cleanInductBlock_conj_compiled` on `sfCanonΓL1 lkSfRtLiveMod RoState.empty` over the
concrete finite `Mem 64` from `wit_stepSafe_delCap16_quotInitFalse_zero_hyp`! -/
theorem wit_stage13_cleanInductBlock_zero_hyp :
    ∃ (st : DecodeSt) (rest : Bag) (d : LkDecodeEnvData) (F : Mem 64 → Prop) (m : Mem 64),
      sfSafeEnvInv st witEnvRaw d ∧
      (lkDecodeModel.inv witRt st (bagAdd d.bag rest) ⋆ d.mem st witEnvRaw ⋆ F) m ∧
      sfCanonΓL1 lkSfRtLiveMod witStepSafeRo "lk_env_update_clean_induct_block"
        [i64, i64, i64, i64, i64] [i32] (witRt, 0#64, witEnvRaw, 0#64, 0#64, ()) m
        (fun (rc, ()) m' => (rc = 0#32 ∨ rc = 1#32) ∧
          ∃ d' : LkDecodeEnvData, d'.bag = d.bag ∧ sfSafeEnvInv st witEnvRaw d' ∧
            (lkDecodeModel.inv witRt st (bagAdd d'.bag rest) ⋆ d'.mem st witEnvRaw ⋆ F) m')
        (fun _ _ _ _ => False) ∧
      sfCanonΓL1 lkSfRtLiveMod RoState.empty "lk_env_update_clean_induct_block"
        [i64, i64, i64, i64, i64] [i32] (witRt, 0#64, witEnvRaw, 0#64, 0#64, ()) m
        (fun (rc, ()) m' => (rc = 0#32 ∨ rc = 1#32) ∧
          (∃ d' : LkDecodeEnvData, d'.bag = d.bag ∧ sfSafeEnvInv st witEnvRaw d' ∧
            (lkDecodeModel.inv witRt st (bagAdd d'.bag rest) ⋆ d'.mem st witEnvRaw ⋆ F) m'))
        (fun _ _ _ _ => False) := by
  obtain ⟨pMut, pAxDecl, pSlots, st, m, _, _, _, _, _, hEnv, _, _, hm⟩ :=
    wit_stepSafe_delCap16_quotInitFalse_zero_hyp
  let ed := witEnvData pSlots pAxDecl 0#32
  let td := LkDecodeTcStateData.init 1#64
    (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
  let rest := bagAdd td.bag (bagAdd (bagSingle pMut) (bagSingle pAxDecl))
  let F := td.mem st witStRaw witRt 0#64 witEnvRaw
  have hmEmp : (lkDecodeModel.inv witRt st (bagAdd ed.bag rest) ⋆ ed.mem st witEnvRaw ⋆
      (if (0#64 : BitVec 64) ≠ 0#64 ∧ (0#64 : BitVec 64) ≠ 0#64 then array64 0#64 [] else emp) ⋆
      F) m := by
    rw [ite_eq_right (fun h => h.1 rfl)]; simp only [sep_emp]; exact hm
  have hSpec1 : lkEnvUpdateCleanInductBlockSafeSpec (witRt, 0#64, witEnvRaw, 0#64, 0#64, ()) m
      (fun (rc, ()) _ => rc = 0#32 ∨ rc = 1#32) (fun _ _ _ _ => False) :=
    ⟨st, rest, ed, [], F, hEnv, fun h => absurd rfl h, hmEmp, fun _ _ _ hrc _ _ _ => hrc⟩
  have hSpec2 : lkEnvUpdateCleanInductBlockSafeSpec (witRt, 0#64, witEnvRaw, 0#64, 0#64, ()) m
      (fun (_, ()) m' => ∃ d' : LkDecodeEnvData, d'.bag = ed.bag ∧ sfSafeEnvInv st witEnvRaw d' ∧
        (lkDecodeModel.inv witRt st (bagAdd d'.bag rest) ⋆ d'.mem st witEnvRaw ⋆ F) m')
      (fun _ _ _ _ => False) :=
    ⟨st, rest, ed, [], F, hEnv, fun h => absurd rfl h, hmEmp, fun _ d' m' _ hbag hE' hm' => by
      rw [ite_eq_right (fun h => h.1 rfl)] at hm'; simp only [sep_emp] at hm'
      exact ⟨d', hbag, hE', hm'⟩⟩
  refine ⟨st, rest, ed, F, m, hEnv, hm, ?_, ?_⟩
  · exact sfCanonΓL1_has_env_update_clean_induct_block_safe witStepSafeRo wit_lkSfRtLiveMod_nodup
      _ _ _ _ ⟨st, rest, ed, [], F, hEnv, fun h => absurd rfl h, hmEmp,
        fun _ d' m' hrc hbag hE' hm' => by
          rw [ite_eq_right (fun h => h.1 rfl)] at hm'; simp only [sep_emp] at hm'
          exact ⟨hrc, d', hbag, hE', hm'⟩⟩
  · exact sfIndStage13_cleanInductBlock_conj_compiled wit_lkSfRtLiveMod_nodup
      (sfCanonΓL1_has_env_update_clean_induct_block_safe RoState.empty wit_lkSfRtLiveMod_nodup
        _ _ _ _ hSpec1) hSpec2

/-! ## 3. Concrete `SfIndCoreRemLoops7` Inhabitation & Master `0`-Hyp Capstone -/

/-- Concrete `0`-hyp inhabitation of `SfIndCoreRemLoops7` on `sfCanonΓL1 lkSfRtLiveMod
RoState.empty` over concrete `1,624`-byte mapped `nvMemCoreBadNp`: inhabits `rem_loops` via the
Stage-0 OOM short-circuit on empty `MultiHeapInv nvRtAddr [] AllocMap.empty`
(`Post0 := fun _ _ => False`)! -/
theorem wit_remLoops7_concrete :
    SfIndCoreRemLoops7 VBudget.empty (sfCanonΓL1 lkSfRtLiveMod RoState.empty) nvExBotPsi
      nvExRo nvE7Den nvE7DenDecl (SfOwnedIndDecl nvE7Den nvRtAddr nvEnvAddr)
      Spec.VEnv.empty {} nvRtAddr 0x2000#64 nvEnvAddr 0x4000#64 [] 0 [lkFalseTypeW] where
  stage0_entry_heap := fun hDen _ _ => by
    obtain ⟨_, hmBad, rfl⟩ := hDen
    exact ⟨LkHeapMap.empty, _, [], nvCoreMemPred_to_extCore hmBad, fun _ h => nomatch h⟩
  rem_loops := fun _ _ _ hDen _ _ _ _ => by
    obtain ⟨_, hmBad, rfl⟩ := hDen
    have hEmp : ∃ R, (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆ R) nvMemCoreBadNp :=
      ⟨_, by unfold nvCoreMemPred at hmBad; fperm hmBad⟩
    exact ⟨fun _ _ => False, fun hne => absurd hEmp hne, fun _ _ _ h => False.elim h⟩

/-- **Master `0`-Hypothesis Concrete Non-Vacuity Witness
(`nv_indStagesInner7_zero_hyp_witness`, `isForall = false`!)**:
simultaneously witnesses:
1. Stage 0 real compiled `sfIndStage0_stateNew_compiled` on `nvMemCoreBadNp` + `288`-byte
   `sfIndStateNewPinMem_pool_env` on `nvMemInd288`,
2. Stage 4 real compiled `sfIndStage4_initKTarget_inner` on `nvMemStage4True`,
3. Stage 5 real compiled `sfIndStage5_largeElim_inner` on `nvMemLargeFalse`,
4. Stage 6 real compiled `sfIndStage6_initElimLevel_inner` on `nvMemStage6Prop`,
5. Stage 13 real compiled `lk_env_update_clean_induct_block` (empty-block `addD = 0#64,
   addSz = 0#64` early-return path) inside BOTH `sfCanonΓL1 lkSfRtLiveMod witStepSafeRo` AND
   conjunctive `sfCanonΓL1 lkSfRtLiveMod RoState.empty`
   (`sfIndStage13_cleanInductBlock_conj_compiled`),
6. Complete `SfIndCoreStagesInner7` & `SfIndCoreEntryFaithful InBound7` instantiation on
   `sfCanonΓL1 lkSfRtLiveMod RoState.empty` via `sfIndCoreStagesInner7_of_remLoops7` and
   `sfIndCoreEntryFaithful_of_remLoops7` (inhabited via `wit_remLoops7_concrete`'s Stage-0 empty-
   `MultiHeapInv` OOM short-circuit)! -/
theorem nv_indStagesInner7_zero_hyp_witness :
    ((lkIndStateNewSpec (lkIndPreK 13 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) nvExBotPsi
        RoState.empty)
      (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0#64, 0x4000#64, ()) nvMemCoreBadNp
      (fun (self, ()) _ => self = 0#64 ∧ (self ≠ 0#64 → True))
      (fun _ _ _ _ => False)) ∧
     ((∀ p R, (cell64 (0x30000#64 + 8#64) p ⋆ R) nvMemInd288 → p = 0#64) ∧
      (∀ e R, (cell64 (0x30000#64 + 16#64) e ⋆ R) nvMemInd288 → e = 0#64))) ∧
    (lkIndInitKTargetSpec (0x5000#64, ()) nvMemStage4True
      (fun (rc, ()) m' => rc = 0#32 ∧
        (rc = 0#32 →
          (∃ R, (cell (t := i32) (0x5000#64 + 124#64) 0#32 ⋆ R) m') ∨ vTrueDecl.IsKTarget))
      (fun _ _ _ _ => False)) ∧
    (lkIndCheckLargeElimSpec (0x5000#64, ()) nvMemLargeFalse
      (fun (rc, ()) m' => ((rc = 0#32 ∧ m' = nvMemLargeFalse) ∧
          (rc = 0#32 → vFalseDecl.CanLargeElim)) ∧
        (rc = 0#32 → m' = nvMemLargeFalse ∧
          ∀ (hasLE : BitVec 32) R, (cell (t := i32) (0x5000#64 + 268#64) hasLE ⋆ R) m' →
            hasLE ≠ 0#32 → vFalseDecl.CanLargeElim))
      (fun _ _ _ _ => False)) ∧
    (lkIndInitElimLevelSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) nvExBotPsi
        RoState.empty) "lk_ind_mk_u_name" [i64] [i64])
      (Env.InductiveWp5.cSpec (lkIndPreK 34 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) nvExBotPsi
        RoState.empty) "lk_name_append_index_after" [i64, i64, i64] [i64])
      (0x5000#64, ()) nvMemStage6Prop
      (fun (rc, ()) m' => rc = 0#32 ∧
        (rc = 0#32 →
          (∃ R, (cell64 (0x5000#64 + 128#64) 1#64 ⋆ R) m') ∨
          (vFalseDecl.CanLargeElim ∧ lkIndPickElimNamePure [] ∉ ([] : List LkName) ∧
            (lkIndPickElimNamePure [] :: ([] : List LkName)).Nodup)))
      (fun _ _ _ _ => False)) ∧
    (∃ (st : DecodeSt) (rest : Bag) (d : LkDecodeEnvData) (F : Mem 64 → Prop) (m : Mem 64),
      sfSafeEnvInv st witEnvRaw d ∧
      (lkDecodeModel.inv witRt st (bagAdd d.bag rest) ⋆ d.mem st witEnvRaw ⋆ F) m ∧
      sfCanonΓL1 lkSfRtLiveMod witStepSafeRo "lk_env_update_clean_induct_block"
        [i64, i64, i64, i64, i64] [i32] (witRt, 0#64, witEnvRaw, 0#64, 0#64, ()) m
        (fun (rc, ()) m' => (rc = 0#32 ∨ rc = 1#32) ∧
          ∃ d' : LkDecodeEnvData, d'.bag = d.bag ∧ sfSafeEnvInv st witEnvRaw d' ∧
            (lkDecodeModel.inv witRt st (bagAdd d'.bag rest) ⋆ d'.mem st witEnvRaw ⋆ F) m')
        (fun _ _ _ _ => False) ∧
      sfCanonΓL1 lkSfRtLiveMod RoState.empty "lk_env_update_clean_induct_block"
        [i64, i64, i64, i64, i64] [i32] (witRt, 0#64, witEnvRaw, 0#64, 0#64, ()) m
        (fun (rc, ()) m' => (rc = 0#32 ∨ rc = 1#32) ∧
          (∃ d' : LkDecodeEnvData, d'.bag = d.bag ∧ sfSafeEnvInv st witEnvRaw d' ∧
            (lkDecodeModel.inv witRt st (bagAdd d'.bag rest) ⋆ d'.mem st witEnvRaw ⋆ F) m'))
        (fun _ _ _ _ => False)) ∧
    SfIndCoreStagesInner7 VBudget.empty (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
      nvExBotPsi nvExRo nvE7Den nvE7DenDecl (SfOwnedIndDecl nvE7Den nvRtAddr nvEnvAddr)
      Spec.VEnv.empty {} nvRtAddr 0x2000#64 nvEnvAddr 0x4000#64 [] 0 [lkFalseTypeW] ∧
    SfIndCoreEntryFaithful InBound7 VBudget.empty (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
      nvExBotPsi nvExRo nvE7Den nvE7DenDecl (SfOwnedIndDecl nvE7Den nvRtAddr nvEnvAddr)
      (SfIndStateOwned nvE7Den (SfOwnedIndDecl nvE7Den nvRtAddr nvEnvAddr) nvRtAddr nvEnvAddr)
      Spec.VEnv.empty {} nvRtAddr 0x2000#64 nvEnvAddr 0x4000#64 [] 0 [lkFalseTypeW] :=
  ⟨wit_stage0_stateNew_zero_hyp,
   wit_stage4_kTarget_true_zero_hyp,
   wit_stage5_largeElim_false_zero_hyp,
   wit_stage6_elimLevel_false_zero_hyp,
   wit_stage13_cleanInductBlock_zero_hyp,
   sfIndCoreStagesInner7_of_remLoops7 wit_lkSfRtLiveMod_nodup wit_remLoops7_concrete,
   sfIndCoreEntryFaithful_of_remLoops7 wit_lkSfRtLiveMod_nodup wit_remLoops7_concrete⟩

end

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false`) & `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_stage0_stateNew_zero_hyp, ``wit_stage4_kTarget_true_zero_hyp,
             ``wit_stage5_largeElim_false_zero_hyp, ``wit_stage6_elimLevel_false_zero_hyp,
             ``wit_stage13_cleanInductBlock_zero_hyp, ``wit_remLoops7_concrete,
             ``nv_indStagesInner7_zero_hyp_witness] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (isForall = false), got: {info.type}"

#assert_std3 nvMemStage4True
#assert_std3 nvMemStage6Prop
#assert_std3 wit_stage0_stateNew_zero_hyp
#assert_std3 wit_stage4_kTarget_true_zero_hyp
#assert_std3 wit_stage5_largeElim_false_zero_hyp
#assert_std3 wit_stage6_elimLevel_false_zero_hyp
#assert_std3 wit_stage13_cleanInductBlock_zero_hyp
#assert_std3 wit_remLoops7_concrete
#assert_std3 nv_indStagesInner7_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Witness
