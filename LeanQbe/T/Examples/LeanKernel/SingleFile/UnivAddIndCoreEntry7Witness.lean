/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2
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
# Wave-E6 Zero-Hypothesis Inductive-Core Entry7 Witness (`SingleFile/UnivAddIndCoreEntry7Witness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
compile-time `#eval`-verified **`0`-hypothesis (`isForall = false`)** witness instantiating BOTH
`LkIndPhase1NestedWrapFaithful` AND `SfIndCoreEntryFaithful InBound7` directly on real compiled
`Env/Inductive*` and `Env/InductiveNested*` C0 functions over real mapped `Mem 64`:

1. **Concrete `SfIndCoreEntry7Bundle` Inhabitation (`nvEntry7Bundle_concrete`)**:
   - Concrete mapped `1,624`-byte `nvMemCoreBadNp` (`MultiHeapInv nvRtAddr [] AllocMap.empty`,
     `lkRtMetaMem`, `nvDeclAddr` with `hdr.tag = 6#8`, non-scalar `nparams = 2#64`) and concrete
     Phase-1 `False : Prop` declaration (`lkFalseTypeW`, `lkInductPhase1NonNested = true`,
     `LkInductHookSafe` from `nv_false_induct_phase1_wfb8`).
   - Exercises real compiled `lkNestedStateNewSpec` on `lkIndNestedPreK 1` (reads `nparams = 2#64`,
     `lk_is_scalar = 0#32`, returns `st = 0#64`) and real compiled `lkIndStateNewSpec` on
     `lkIndPreK 13` (calls `c0_mheap_malloc(nvRtAddr, 288)`, OOMs on empty `MultiHeapInv`, returns
     `self = 0#64`), while discharging `precheck_leaves` via unmapped `nvDeclAddr + 24#64` and
     `elim_run_nonempty` via absence of `cell64 st nvRtAddr` in `nvMemCoreBadNp`.
2. **Concrete `320`-Byte `LkNestedState` & `288`-Byte `LkIndState` Real Mapped `Mem 64` Witnesses**:
   - `nvMemNested320` (`320` mapped zero bytes at `0x20000#64`): satisfies `lkNestedState320Mem`
     AND `sfNestedState320_to_region` (`region 0x20000#64 320`).
   - `nvMemInd288` (`288` mapped zero bytes at `0x30000#64`): satisfies `lkIndState288Mem`
     AND `sfIndState288_to_region` (`region 0x30000#64 288`).
3. **Headline `0`-Hypothesis (`isForall = false`) Compile-Time `#eval`-Verified Capstone
   (`nv_addIndCoreEntry7_zero_hyp_witness`)**:
   - Simultaneously inhabits `LkIndPhase1NestedWrapFaithful`, `SfIndCoreEntryFaithful InBound7`,
     `AddIndFaithfulB7` (via `addIndFaithfulB7_of_entry7Bundle`), real compiled
     `Func.wpRoInd ... lk_env_add_inductive.body` (directly via
     `lk_env_add_inductive_core_phase1_sound_castB7_entry7` on `nvMemCoreBadNp`, exercising the
     `rc = 2#32` early-rejection path on non-scalar `nparams = 2#64`), AND concrete `320`-B /
     `288`-B state region merges!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Witness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2 (lkNestedStateNewSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4 (lkLeanEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase (multiHeapInv_det_split)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreEntry7Witness leaked arch imports: {arch.toList}"

/-! ## 1. Concrete Mapped `Mem 64` Definitions (`320`-B Nested, `288`-B Ind, & `nvMemCoreBadNp`) -/

public section

/-- Concrete `LkHeapDen` over real mapped `nvMemCoreBadNp` (`nvCoreMemPred nvDeclHdr2 2#64`). -/
@[expose] def nvE7Den : LkHeapDen where
  denEnv := fun m p _ => p = nvEnvAddr ∧ nvCoreMemPred nvDeclHdr2 2#64 m ∧ m = nvMemCoreBadNp
  denLctx := fun _ _ _ => True
  denLps := fun _ _ _ => True
  denName := fun _ _ _ => True
  denExpr := fun _ _ _ => True
  denVExpr := fun _ _ _ => True

/-- Concrete `DenIndDecl` over real mapped `nvMemCoreBadNp`. -/
@[expose] def nvE7DenDecl (m : Mem 64) (d : BitVec 64) : Prop :=
  d = nvDeclAddr ∧ nvCoreMemPred nvDeclHdr2 2#64 m ∧ m = nvMemCoreBadNp

/-- Concrete `320`-byte mapped `Mem 64` for a clean zeroed `LkNestedState` at `0x20000#64`. -/
@[expose] def nvMemNested320 : Mem 64 :=
  (List.replicate 320 0).At 0x20000#64

/-- Concrete `288`-byte mapped `Mem 64` for a clean zeroed `LkIndState` at `0x30000#64`. -/
@[expose] def nvMemInd288 : Mem 64 :=
  (List.replicate 288 0).At 0x30000#64

end

/-! ## 2. Private Real-Memory Helpers on `nvMemCoreBadNp`, `nvMemNested320`, `nvMemInd288` -/

private theorem nvMemCoreBadNp_sep : nvCoreMemPred nvDeclHdr2 2#64 nvMemCoreBadNp := by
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

private theorem nvMemCoreBadNp_no_0x10658 {v : BitVec 64} {R : Mem 64 → Prop}
    (h : (cell64 (nvDeclAddr + 24#64) v ⋆ R) nvMemCoreBadNp) : False := by
  have hm := mem_of_cell64 h
  unfold nvMemCoreBadNp at hm
  have hlen : (nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64).length = 1624 := by
    simp [nvRtBytes_len, nvDeclBytes, LeanObjHdr.toBytes_length, bytes64_length]
  exact no_mem_At_of_range (by simp [nvDeclAddr, nvRtAddr, hlen]) (by simp [nvRtAddr, hlen]) hm

private theorem bytes64_zeros_ne1 {xs : List (BitVec 64)}
    (h0 : ∀ x ∈ xs, x = 0#64) : ∀ b ∈ bytes64 xs, b ≠ 1 := by
  intro b hb
  dsimp only [bytes64] at hb
  obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.mp hb
  have hx0 : x = 0#64 := h0 x hx
  subst hx0
  have hall : (Int.toBytes 8 (0#64 : BitVec 64).toInt).all (fun c => c != 1) = true := by decide
  have hc := List.all_eq_true.mp hall b hbx
  intro heq; rw [heq] at hc; cases hc

private theorem nvMemCoreBadNp_bytes_ne1 :
    ∀ b ∈ nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64, b ≠ 1 := by
  intro b hb
  rcases List.mem_append.mp hb with hRt | hDecl
  · dsimp only [nvRtBytes] at hRt
    simp only [List.mem_append] at hRt
    rcases hRt with (((h1 | h2) | h3) | h4) | h5
    · exact bytes64_zeros_ne1 (by simp) b h1
    · exact bytes64_zeros_ne1 (fun _ hx => List.eq_of_mem_replicate hx) b h2
    · exact bytes64_zeros_ne1 (fun _ hx => List.eq_of_mem_replicate hx) b h3
    · exact bytes64_zeros_ne1 (fun _ hx => List.eq_of_mem_replicate hx) b h4
    · exact bytes64_zeros_ne1 (by simp) b h5
  · have hall : (nvDeclBytes nvDeclHdr2 2#64).all (fun c => c != 1) = true := by decide
    have hc := List.all_eq_true.mp hall b hDecl
    intro heq; rw [heq] at hc; cases hc

private theorem nvMemCoreBadNp_no_byte1 (a : BitVec 64) : nvMemCoreBadNp[a]? ≠ some 1 := by
  intro hSome
  have hmem : a ∈ nvMemCoreBadNp := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hSome])
  unfold nvMemCoreBadNp at hSome hmem
  have hlen : (nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64).length = 1624 := by
    simp [nvRtBytes_len, nvDeclBytes, LeanObjHdr.toBytes_length, bytes64_length]
  rw [mem_At_iff] at hmem
  obtain ⟨i, hi, rfl⟩ := hmem
  have hGet : ((nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64).At nvRtAddr)[
      nvRtAddr + BitVec.ofNat 64 i]? =
      (nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64)[i]? :=
    get?_At_idx (nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64) nvRtAddr i
      (by rw [hlen] at hi; omega) (by rw [hlen]; decide)
  rw [hGet, List.getElem?_eq_getElem hi] at hSome
  exact nvMemCoreBadNp_bytes_ne1 _ (List.getElem_mem hi) (Option.some.inj hSome)

private theorem nvMemCoreBadNp_no_cell64_rt {st : BitVec 64} {R : Mem 64 → Prop}
    (h : (cell64 st nvRtAddr ⋆ R) nvMemCoreBadNp) : False := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp h
  have hm1 : m1 = (Int.toBytes 8 nvRtAddr.toInt).At st := h1.symm
  have hGet : m1[st + 2#64]? = some 1 := by
    rw [hm1]
    have hg : ((Int.toBytes 8 nvRtAddr.toInt).At st)[st + BitVec.ofNat 64 2]? =
        (Int.toBytes 8 nvRtAddr.toInt)[2]? :=
      get?_At_idx (Int.toBytes 8 nvRtAddr.toInt) st 2 (by decide)
        (by rw [Int.toBytes_length]; decide)
    have hB2 : (Int.toBytes 8 nvRtAddr.toInt)[2]? = some 1 := by decide
    change ((Int.toBytes 8 nvRtAddr.toInt).At st)[st + BitVec.ofNat 64 2]? = some 1
    rw [hg, hB2]
  have hIn1 : st + 2#64 ∈ m1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hGet])
  have hNot2 : st + 2#64 ∉ m2 := fun hIn2 =>
    (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd (st + 2#64))
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hIn1, hIn2⟩)
  have hNone2 : m2[st + 2#64]? = none := Std.ExtHashMap.getElem?_eq_none hNot2
  have hU : nvMemCoreBadNp[st + 2#64]? = some 1 := by
    rw [← hu]; simp [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, hGet, hNone2]
  exact nvMemCoreBadNp_no_byte1 (st + 2#64) hU

private theorem nvCoreMem_has_emptyMh {m : Mem 64}
    (hm : nvCoreMemPred nvDeclHdr2 2#64 m) :
    (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆ fun _ => True) m := by
  have h0 : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
      (lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                              liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
       LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
       cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64)) m := by
    unfold nvCoreMemPred at hm; fperm hm
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, trivial⟩

private theorem list_rep_add (n1 n2 : Nat) (x : UInt8) :
    List.replicate (n1 + n2) x = List.replicate n1 x ++ List.replicate n2 x := by
  induction n1 with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem nvRep_split {a : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 < 2 ^ 64) :
    (List.replicate (n1 + n2) 0).At a =
      ((List.replicate n1 0).At a).union ((List.replicate n2 0).At (a + BitVec.ofNat 64 n1)) ∧
    ((List.replicate n1 0).At a).inter ((List.replicate n2 0).At (a + BitVec.ofNat 64 n1)) = ∅ := by
  rw [list_rep_add]
  have hMem : Eq ((List.replicate n1 (0 : UInt8) ++ List.replicate n2 (0 : UInt8)).At a)
      ((List.replicate n1 (0 : UInt8) ++ List.replicate n2 (0 : UInt8)).At a) := rfl
  rw [eq_append_At a (List.replicate n1 (0 : UInt8)) (List.replicate n2 (0 : UInt8))
    (by simp; omega), List.length_replicate] at hMem
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hMem
  subst hm1; subst hm2; exact ⟨hu.symm, hd⟩

private theorem nvZero8_cell64 (a : BitVec 64) : cell64 a 0#64 ((List.replicate 8 0).At a) := by
  have hB : bytes64 [0#64] = List.replicate 8 0 := by decide
  rw [← hB]; exact cell64_at a 0#64

private theorem nvZero4_cell32 (a : BitVec 64) :
    cell (t := i32) a 0#32 ((List.replicate 4 0).At a) := by
  have hB : Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 0 := by decide
  rw [← hB]; exact cell32_at a 0#32

private theorem nvZero16_ngen (a : BitVec 64) :
    lkNameGenMem a 0#64 0#64 ((List.replicate 16 0).At a) := by
  obtain ⟨hu, hd⟩ := nvRep_split (a := a) (n1 := 8) (n2 := 8) (by decide)
  exact sep_iff.mpr ⟨_, _, hu.symm, hd, nvZero8_cell64 a, nvZero8_cell64 (a + 8#64)⟩

private theorem nvZero24_vec (a : BitVec 64) :
    lkIndObjVecMem a 0#64 0#64 0#64 ((List.replicate 24 0).At a) := by
  obtain ⟨hu1, hd1⟩ := nvRep_split (a := a) (n1 := 16) (n2 := 8) (by decide)
  obtain ⟨hu2, hd2⟩ := nvRep_split (a := a) (n1 := 8) (n2 := 8) (by decide)
  refine sep_iff.mpr ⟨_, _, hu1.symm, hd1, ?_, nvZero8_cell64 (a + 16#64)⟩
  exact sep_iff.mpr ⟨_, _, hu2.symm, hd2, nvZero8_cell64 a, nvZero8_cell64 (a + 8#64)⟩

private theorem nvZero24_lctx (a : BitVec 64) :
    lkLocalCtxMem a 0#64 0#64 0#64 ((List.replicate 24 0).At a) :=
  nvZero24_vec a

private theorem nvZero128_nestedHdr (st : BitVec 64) :
    lkNestedStateHdr128Mem st 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32
      0#64 0#64 0#64 0#64 ((List.replicate 128 0).At st) := by
  have sp : ∀ {n1 n2 : Nat} {P Q : Mem 64 → Prop}, n1 + n2 < 2 ^ 64 →
      P ((List.replicate n1 0).At st) →
      Q ((List.replicate n2 0).At (st + BitVec.ofNat 64 n1)) →
      (P ⋆ Q) ((List.replicate (n1 + n2) 0).At st) := fun hf hp hq =>
    let ⟨hu, hd⟩ := nvRep_split (a := st) hf
    sep_iff.mpr ⟨_, _, hu.symm, hd, hp, hq⟩
  dsimp only [lkNestedStateHdr128Mem]
  refine sp (n1 := 120) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 112) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 104) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 96) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 92) (n2 := 4) (by decide) ?_ (nvZero4_cell32 _)
  refine sp (n1 := 88) (n2 := 4) (by decide) ?_ (nvZero4_cell32 _)
  refine sp (n1 := 80) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 72) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 48) (n2 := 24) (by decide) ?_ (nvZero24_lctx _)
  refine sp (n1 := 32) (n2 := 16) (by decide) ?_ (nvZero16_ngen _)
  refine sp (n1 := 24) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 16) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 8) (n2 := 8) (by decide) (nvZero8_cell64 _) (nvZero8_cell64 _)

private theorem nvZero192_nestedVecs (st : BitVec 64) :
    lkNestedStateVecs192Mem st (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
      (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
      (0#64, 0#64, 0#64) ((List.replicate 192 0).At (st + 128#64)) := by
  have sp : ∀ {n1 n2 : Nat} {P Q : Mem 64 → Prop}, n1 + n2 < 2 ^ 64 →
      P ((List.replicate n1 0).At (st + 128#64)) →
      Q ((List.replicate n2 0).At (st + BitVec.ofNat 64 (128 + n1))) →
      (P ⋆ Q) ((List.replicate (n1 + n2) 0).At (st + 128#64)) := by
    intro n1 n2 P Q hf hp hq
    have hadd : (st + 128#64) + BitVec.ofNat 64 n1 = st + BitVec.ofNat 64 (128 + n1) := by bv_omega
    obtain ⟨hu, hd⟩ := nvRep_split (a := st + 128#64) hf
    rw [hadd] at hu hd
    exact sep_iff.mpr ⟨_, _, hu.symm, hd, hp, hq⟩
  dsimp only [lkNestedStateVecs192Mem]
  refine sp (n1 := 168) (n2 := 24) (by decide) ?_ (nvZero24_vec _)
  refine sp (n1 := 144) (n2 := 24) (by decide) ?_ (nvZero24_vec _)
  refine sp (n1 := 120) (n2 := 24) (by decide) ?_ (nvZero24_vec _)
  refine sp (n1 := 96) (n2 := 24) (by decide) ?_ (nvZero24_vec _)
  refine sp (n1 := 72) (n2 := 24) (by decide) ?_ (nvZero24_vec _)
  refine sp (n1 := 48) (n2 := 24) (by decide) ?_ (nvZero24_vec _)
  refine sp (n1 := 24) (n2 := 24) (by decide) (nvZero24_vec _) (nvZero24_vec _)

private theorem nvZero168_indHdr (st : BitVec 64) :
    lkIndStateHdr168Mem st 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32
      0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ((List.replicate 168 0).At st) := by
  have sp : ∀ {n1 n2 : Nat} {P Q : Mem 64 → Prop}, n1 + n2 < 2 ^ 64 →
      P ((List.replicate n1 0).At st) →
      Q ((List.replicate n2 0).At (st + BitVec.ofNat 64 n1)) →
      (P ⋆ Q) ((List.replicate (n1 + n2) 0).At st) := fun hf hp hq =>
    let ⟨hu, hd⟩ := nvRep_split (a := st) hf
    sep_iff.mpr ⟨_, _, hu.symm, hd, hp, hq⟩
  dsimp only [lkIndStateHdr168Mem]
  refine sp (n1 := 160) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 152) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 144) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 136) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 128) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 124) (n2 := 4) (by decide) ?_ (nvZero4_cell32 _)
  refine sp (n1 := 120) (n2 := 4) (by decide) ?_ (nvZero4_cell32 _)
  refine sp (n1 := 112) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 104) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 96) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 92) (n2 := 4) (by decide) ?_ (nvZero4_cell32 _)
  refine sp (n1 := 88) (n2 := 4) (by decide) ?_ (nvZero4_cell32 _)
  refine sp (n1 := 80) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 72) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 48) (n2 := 24) (by decide) ?_ (nvZero24_lctx _)
  refine sp (n1 := 32) (n2 := 16) (by decide) ?_ (nvZero16_ngen _)
  refine sp (n1 := 24) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 16) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 8) (n2 := 8) (by decide) (nvZero8_cell64 _) (nvZero8_cell64 _)

private theorem nvZero120_indTail (st : BitVec 64) :
    lkIndStateTail120Mem st (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
      (0#64, 0#64, 0#64) 0#32 0#32 0#64 0#64 ((List.replicate 120 0).At (st + 168#64)) := by
  have sp : ∀ {n1 n2 : Nat} {P Q : Mem 64 → Prop}, n1 + n2 < 2 ^ 64 →
      P ((List.replicate n1 0).At (st + 168#64)) →
      Q ((List.replicate n2 0).At (st + BitVec.ofNat 64 (168 + n1))) →
      (P ⋆ Q) ((List.replicate (n1 + n2) 0).At (st + 168#64)) := by
    intro n1 n2 P Q hf hp hq
    have hadd : (st + 168#64) + BitVec.ofNat 64 n1 = st + BitVec.ofNat 64 (168 + n1) := by bv_omega
    obtain ⟨hu, hd⟩ := nvRep_split (a := st + 168#64) hf
    rw [hadd] at hu hd
    exact sep_iff.mpr ⟨_, _, hu.symm, hd, hp, hq⟩
  dsimp only [lkIndStateTail120Mem]
  refine sp (n1 := 112) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 104) (n2 := 8) (by decide) ?_ (nvZero8_cell64 _)
  refine sp (n1 := 100) (n2 := 4) (by decide) ?_ (nvZero4_cell32 _)
  refine sp (n1 := 96) (n2 := 4) (by decide) ?_ (nvZero4_cell32 _)
  refine sp (n1 := 72) (n2 := 24) (by decide) ?_ (nvZero24_vec _)
  refine sp (n1 := 48) (n2 := 24) (by decide) ?_ (nvZero24_vec _)
  refine sp (n1 := 24) (n2 := 24) (by decide) (nvZero24_vec _) (nvZero24_vec _)

private theorem nvNestedPre1_eq_pre23 {nm : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs}
    (hni23 : ((lkIndNested_fns.take 23).any fun g => g.name == nm) = false) :
    lkIndNestedPreK 1 nvExBotEnv nvExBotPsi nvExRo nm as bs xs m Q (fun _ _ _ _ => False) ↔
    lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo nm as bs xs m Q (fun _ _ _ _ => False) := by
  have hnot23 : nm ∉ ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps _).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; intro hm; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    have ht : ((lkIndNested_fns.take 23).any fun g => g.name == f.name) = true :=
      List.any_eq_true.mpr ⟨f, hf, by simp⟩
    rw [ht] at hni23; cases hni23
  have hnot1 : nm ∉ ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 1).map (·.fn.name) := by
    intro hm; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    have h1 : (lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23 =
        (lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 1 ++
        ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).drop 1 := rfl
    exact hnot23 (List.mem_map_of_mem (h1 ▸ List.mem_append_left _ hs))
  dsimp only [lkIndNestedPreK, lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ nm as bs hnot1,
    Env.InductiveNestedWp2.envFold_notin _ _ nm as bs hnot23]

public section

/-! ## 3. Concrete `SfIndCoreEntry7Bundle` Inhabitation & `0`-Hyp Capstone Witness -/

/-- Concrete `0`-hypothesis `SfIndCoreEntry7Bundle` on real mapped `Mem 64` (`nvMemCoreBadNp`)
and Phase-1 `False : Prop` (`lkFalseTypeW`): exercises real compiled `lkNestedStateNewSpec` on
`lkIndNestedPreK 1` (non-scalar `nparams = 2#64` → `st = 0#64`) and `lkIndStateNewSpec` on
`lkIndPreK 13` (empty `MultiHeapInv` OOM → `self = 0#64`), while discharging `precheck_leaves`
via unmapped `nvDeclAddr + 24#64` and `elim_run_nonempty` via absent `cell64 st nvRtAddr`! -/
theorem nvEntry7Bundle_concrete :
    SfIndCoreEntry7Bundle VBudget.empty nvExBotEnv nvExBotPsi nvExRo nvE7Den nvE7DenDecl
      Spec.VEnv.empty {} nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr 0x4000#64 [] 0 [lkFalseTypeW] := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_⟩⟩
  · -- `precheck_leaves`: `nvDeclAddr + 24#64 = 0x10658 ∉ nvMemCoreBadNp`!
    intro m0 hDen _ ⟨ts, Rts, hmTs⟩
    obtain ⟨_, _, rfl⟩ := hDen
    exact False.elim (nvMemCoreBadNp_no_0x10658 hmTs)
  · -- `state_new_body` (`lk_nested_state_new` on `nvMemCoreBadNp`): reads `2#64`, returns `0#64`!
    intro m Q hDen hDecl hSn
    obtain ⟨_, hmBad, rfl⟩ := hDen
    dsimp only [lkNestedStateNewSpec, Env.InductiveNestedWp2.cCall1,
      Env.InductiveNestedWp2.cCall] at hSn ⊢
    rcases hSn with ⟨Qa, hNp1, hQa⟩
    obtain ⟨Qa1, hFg, hQa1⟩ := lkIndNestedPre23_unwrap_nparams
      ((nvNestedPre1_eq_pre23 (by t_kernel_rfl)).mp hNp1)
    dsimp only [lkFieldGetSpec] at hFg
    rcases hFg with ⟨npV, Rnp, hmNp, hqa1⟩
    have h16 : nvDeclAddr + BitVec.ofNat 64 (8 + 8 * 1) = nvDeclAddr + 16#64 := rfl
    have hNpEq : npV = 2#64 := sfCell64_agree (h16 ▸ hmNp)
      (by unfold nvCoreMemPred at hmBad; fperm hmBad)
    subst npV
    have hScCall := hQa (2#64, ()) nvMemCoreBadNp (hQa1 _ _ hqa1)
    rcases hScCall with ⟨Qb, hSc1, hQb⟩
    have hScRes := hQb _ _ (lkIndNestedPre23_unwrap_isScalar
      ((nvNestedPre1_eq_pre23 (by t_kernel_rfl)).mp hSc1))
    have hNs2 : isTaggedScalar 2#64 = false := by decide
    simp only [hNs2, Bool.false_eq_true, ↓reduceIte] at hScRes
    refine ⟨fun (v, ()) m' => v = 2#64 ∧ m' = nvMemCoreBadNp,
      (nvNestedPre1_eq_pre23 (by t_kernel_rfl)).mpr (lkIndNestedPre23_enter_nparams
        ⟨2#64, Rnp, hmNp, rfl, rfl⟩),
      fun ⟨v, ⟨⟩⟩ m' ⟨hv, hm'⟩ => by
        subst v; subst m'
        refine ⟨fun (s, ()) m' => s = 0#32 ∧ m' = nvMemCoreBadNp,
          (nvNestedPre1_eq_pre23 (by t_kernel_rfl)).mpr (lkIndNestedPre23_enter_isScalar
            (by simp [hNs2])),
          fun ⟨s, ⟨⟩⟩ m' ⟨hs, hm'⟩ => by
            subst s; subst m'; rw [ite_eq_left rfl]
            exact ⟨hScRes, fun hne => absurd rfl hne⟩⟩⟩
  · -- `elim_run_nonempty`: `SfNestedStateOwned` asserts `(cell64 st nvRtAddr ⋆ R0) nvMemCoreBadNp`,
    -- impossible by `nvMemCoreBadNp_no_cell64_rt`!
    intro st _ _ m _ hDen hSt _ _ _ _
    obtain ⟨_, _, rfl⟩ := hDen
    rcases hSt with ⟨_, ⟨R0, hm0⟩, _⟩
    exact False.elim (nvMemCoreBadNp_no_cell64_rt hm0)
  · -- `state_new_body` (`lkIndStateNewSpec` on `lkIndPreK 13`): `c0_mheap_malloc` OOMs on empty
    -- `MultiHeapInv nvRtAddr [] AllocMap.empty`, returning `self = 0#64`!
    intro stWrap decl' m Q hDen hDecl hCp hNew
    obtain ⟨_, hmBad, rfl⟩ := hDen
    dsimp only [lkIndStateNewSpec, Env.InductiveWp5.cMalloc, Env.InductiveWp5.cCall1,
      Env.InductiveWp5.cCall] at hNew ⊢
    rcases hNew with ⟨Qm, hMal, hQm⟩
    obtain ⟨Qm1, hMalS, hQm1⟩ := lkIndPre13_unwrap_malloc hMal
    have hmMh := nvCoreMem_has_emptyMh hmBad
    rcases hMalS with ⟨regs, live, R, hmR, hCont⟩
    obtain ⟨mA1, mB1, hu1, hd1, hA1, _⟩ := sep_iff.mp hmMh
    obtain ⟨mA2, mB2, hu2, hd2, hA2, _⟩ := sep_iff.mp hmR
    have hNil : regs = [] := (multiHeapInv_det_split
      (sep_iff.mpr ⟨mA1, mB1, hu1, hd1, hA1, rfl⟩)
      (sep_iff.mpr ⟨mA2, mB2, hu2, hd2, hA2, rfl⟩)).1.symm
    subst hNil
    refine ⟨fun (s, ()) m' => s = 0#64 ∧ Q (0#64, ()) m',
      lkIndPre13_enter_malloc ⟨[], live, R, hmR, fun p m' hres => ?_⟩,
      fun ⟨s, ⟨⟩⟩ m' ⟨hs, hq⟩ => by
        subst s; rw [ite_eq_left rfl]; exact ⟨hq, fun hne => absurd rfl hne⟩⟩
    rcases hres with ⟨rfl, hOom, hm'⟩ | ⟨regs', cap, hGeom, _, _, _, _, _, _, _, _, hm'⟩
    · have h0 := hQm (0#64, ()) m' (hQm1 (0#64, ()) m' (hCont 0#64 m' (Or.inl ⟨rfl, hOom, hm'⟩)))
      rw [ite_eq_left rfl] at h0; exact ⟨rfl, h0⟩
    · obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm'
      obtain ⟨_, _, _, _, ⟨_, _, _, hstLive, _⟩, _⟩ := sep_iff.mp hm1
      have hNil' : regs' = [] := List.eq_nil_of_length_eq_zero hGeom.1
      subst hNil'
      have hEq := congrFun hstLive p
      simp [multiLive, AllocMap.empty, AllocMap.insert] at hEq

/-- Concrete `320`-B `LkNestedState` & `288`-B `LkIndState` mapped `Mem 64` region witnesses! -/
theorem nvEntry7_state_regions_witness :
    region 0x20000#64 320 nvMemNested320 ∧ region 0x30000#64 288 nvMemInd288 := by
  constructor
  · obtain ⟨hu, hd⟩ := nvRep_split (a := 0x20000#64) (n1 := 128) (n2 := 192) (by decide)
    exact sfNestedState320_to_region (sep_iff.mpr ⟨_, _, hu.symm, hd,
      nvZero128_nestedHdr 0x20000#64, nvZero192_nestedVecs 0x20000#64⟩)
  · obtain ⟨hu, hd⟩ := nvRep_split (a := 0x30000#64) (n1 := 168) (n2 := 120) (by decide)
    exact sfIndState288_to_region (sep_iff.mpr ⟨_, _, hu.symm, hd,
      nvZero168_indHdr 0x30000#64, nvZero120_indTail 0x30000#64⟩)

/-- **Headline `0`-Hypothesis (`isForall = false`) Compile-Time `#eval`-Verified Witness
(`nv_addIndCoreEntry7_zero_hyp_witness`)**:
simultaneously inhabits:
1. `LkIndPhase1NestedWrapFaithful` (via `lkIndPhase1NestedWrapFaithful_compiled`),
2. `SfIndCoreEntryFaithful InBound7` (via `sfIndCoreEntryFaithful_compiled`),
3. `AddIndFaithfulB7` (via `addIndFaithfulB7_of_entry7Bundle`),
4. Real compiled `Func.wpRoInd ... lk_env_add_inductive.body` execution directly via
   `lk_env_add_inductive_core_phase1_sound_castB7_entry7` on `1,624`-B `nvMemCoreBadNp`
   (exercising the `rc = 2#32` early-rejection path on non-scalar `nparams = 2#64`), AND
5. Concrete `320`-B `LkNestedState` & `288`-B `LkIndState` mapped-memory region merges! -/
theorem nv_addIndCoreEntry7_zero_hyp_witness :
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo)
      nvE7Den nvE7DenDecl (SfNestedStateOwned nvE7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl nvE7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr 0x4000#64 {} [lkFalseTypeW] ∧
    SfIndCoreEntryFaithful InBound7 VBudget.empty nvExBotEnv nvExBotPsi nvExRo
      nvE7Den nvE7DenDecl (SfOwnedIndDecl nvE7Den nvRtAddr nvEnvAddr)
      (SfIndStateOwned nvE7Den (SfOwnedIndDecl nvE7Den nvRtAddr nvEnvAddr) nvRtAddr nvEnvAddr)
      Spec.VEnv.empty {} nvRtAddr 0x2000#64 nvEnvAddr 0x4000#64 [] 0 [lkFalseTypeW] ∧
    AddIndFaithfulB7 VBudget.empty (lkAddDeclIndFull_addIndSpec nvExBotEnv nvExBotPsi nvExRo)
      nvE7Den nvE7DenDecl Spec.VEnv.empty {} nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr 0x4000#64
      [] 0 [lkFalseTypeW] ∧
    Func.wpRoInd nvExRo (lkAddDeclIndFullEnv nvExBotEnv nvExBotPsi nvExRo)
      (nvExBotPsi nvExRo) lk_env_add_inductive.body
      (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0x4000#64, ()) nvMemCoreBadNp
      (fun (rc, ()) m' =>
        (rc = 2#32 ∧ m' = nvMemCoreBadNp) ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            let budSub7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
            let bud7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
            let oc' := fun I np0 ni nf nrecs curIdx =>
              False ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
            AddInduct {} Spec.VEnv.empty [] 0 [lkFalseTypeW] false lkenv'
              (vd.addInduct Spec.VEnv.empty) ∧
            AddInductDomainClosed {} lkenv' [lkFalseTypeW] ∧
            InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
            RespectsStdHooks (.induct vd) ∧
            WFStd3CastB7 budSub7' bud7' (vd.addInduct Spec.VEnv.empty) oc'))
      (fun _ _ _ _ => False) ∧
    region 0x20000#64 320 nvMemNested320 ∧
    region 0x30000#64 288 nvMemInd288 := by
  have hB := nvEntry7Bundle_concrete
  have hF := nv_false_induct_phase1_wfb8
  have hΨm : ∀ ro, CodeSpecMono (nvExBotPsi ro) := fun _ _ _ _ _ _ _ _ h _ => False.elim h
  have hcs : CodeSpec.Conforms nvExRo
      (lkAddDeclIndFullEnv nvExBotEnv nvExBotPsi nvExRo) (nvExBotPsi nvExRo) :=
    fun _ _ h => by cases h
  have hWF0 : WFStd3CastB7 VBudget.empty VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) :=
    .empty rfl (fun _ _ h => h)
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hm0 : nvCoreMemPred nvDeclHdr2 2#64 nvMemCoreBadNp := nvMemCoreBadNp_sep
  have hPre : lkAddDeclIndFullEnv nvExBotEnv nvExBotPsi nvExRo "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0x4000#64, ()) nvMemCoreBadNp
      (fun (rc, ()) m' => rc = 2#32 ∧ m' = nvMemCoreBadNp) (fun _ _ _ _ => False) := by
    refine lkAddDeclIndFullEnv_enter_env_add_inductive ?_
    dsimp only [lkEnvAddInductiveSpec, Env.QuotProofs.lkCps]
    rw [ite_eq_right (by decide : nvRtAddr ≠ 0#64)]
    refine ⟨fun (ok, err, ()) m' => ok = false ∧ err = 2#32 ∧ m' = nvMemCoreBadNp,
      lkIndNestedPre24_enter_lean_env_add_inductive ?_,
      fun ⟨ok, err, ⟨⟩⟩ m' ⟨hok, herr, hm'⟩ => by subst ok; subst err; exact ⟨rfl, hm'⟩⟩
    dsimp only [lkLeanEnvAddInductiveSpec]
    rw [ite_eq_right (by decide : ¬(nvEnvAddr = 0#64 ∨ 0x4000#64 = 0#64 ∨ nvDeclAddr = 0#64))]
    have hNs : isTaggedScalar nvDeclAddr = false := by decide
    refine ⟨fun (r, ()) m1 => r = 0#32 ∧ m1 = nvMemCoreBadNp,
      lkIndNestedPre23_enter_isScalar (by simp [hNs]),
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => by
        subst r; subst m1
        rw [ite_eq_right (by decide)]
        refine ⟨fun (dk, ()) m2 => dk = 6#32 ∧ m2 = nvMemCoreBadNp,
          lkIndNestedPre23_enter_declKind (by
            dsimp only [lkObjTagSpec]; rw [hNs]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨nvDeclHdr2, _, by unfold nvCoreMemPred at hm0; fperm hm0,
              by simp [nvDeclHdr2]⟩),
          fun ⟨dk, ⟨⟩⟩ m2 ⟨hdk, hm2⟩ => by
            subst dk; subst m2
            rw [ite_eq_right (by decide)]
            refine ⟨fun (npv, ()) m3 => npv = 2#64 ∧ m3 = nvMemCoreBadNp,
              lkIndNestedPre23_enter_nparams (by
                dsimp only [lkFieldGetSpec]
                have h16 : nvDeclAddr + BitVec.ofNat 64 (8 + 8 * 1) = nvDeclAddr + 16#64 := rfl
                rw [h16]; exact ⟨2#64, _, by unfold nvCoreMemPred at hm0; fperm hm0, rfl, rfl⟩),
              fun ⟨npv, ⟨⟩⟩ m3 ⟨hnpv, hm3⟩ => by
                subst npv; subst m3
                refine ⟨fun (sc, ()) m4 => sc = 0#32 ∧ m4 = nvMemCoreBadNp,
                  lkIndNestedPre23_enter_isScalar (by
                    rw [show isTaggedScalar 2#64 = false by decide]; exact ⟨rfl, rfl⟩),
                  fun ⟨sc, ⟨⟩⟩ m4 ⟨hsc, hm4⟩ => by
                    subst sc; subst m4; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl⟩⟩⟩⟩⟩
  have hWp := lk_env_add_inductive_core_phase1_sound_castB7_entry7 hΨm hcs hWF0 hTr0
    (fun _ _ => rfl) hF.2.2.2.1 hF.2.2.2.2 hB ⟨rfl, hm0, rfl⟩ ⟨rfl, hm0, rfl⟩ hPre
  refine ⟨lkIndPhase1NestedWrapFaithful_compiled hB.nested,
    sfIndCoreEntryFaithful_compiled hB.stages,
    addIndFaithfulB7_of_entry7Bundle hB, ?_,
    nvEntry7_state_regions_witness.1, nvEntry7_state_regions_witness.2⟩
  refine wpRoInd_conseq (RoState.CodeExtends.refl nvExRo) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ nvMemCoreBadNp hWp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hOk⟩
  refine ⟨hq, fun h0 => ?_⟩
  obtain ⟨lkenv', vd, okInd, _, hAdd, hDom, hWfb, hSh, _, hWf7', _⟩ := hOk h0
  exact ⟨lkenv', vd, okInd, hAdd, hDom, hWfb, hSh, hWf7'⟩

end

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false`) & `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``nv_addIndCoreEntry7_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {info.type}"

#assert_std3 nvE7Den
#assert_std3 nvE7DenDecl
#assert_std3 nvMemNested320
#assert_std3 nvMemInd288
#assert_std3 nvEntry7Bundle_concrete
#assert_std3 nvEntry7_state_regions_witness
#assert_std3 nv_addIndCoreEntry7_zero_hyp_witness
