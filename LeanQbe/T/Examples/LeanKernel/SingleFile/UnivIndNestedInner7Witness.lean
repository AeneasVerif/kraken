/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Run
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
# Wave-E6 Zero-Hypothesis Nested Inner-7 Witness (`SingleFile/UnivIndNestedInner7Witness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
compile-time `#eval`-verified **`0`-hypothesis (`isForall = false`)** concrete real-`Mem 64`
witness discharging ALL `3/3` fields of `MR 99`'s `SfNestedInner7` and closing
`LkIndPhase1NestedWrapFaithful` across ALL `6` non-nested inductives of `bs_kissat`:

1. **`bs_kissat` Non-Nested Inductive Catalog (`kissat_all6_phase1NonNested`)**:
   - Concrete `LkInductiveType` definitions for `False`, `Nat`, `String`, `UInt64`, `ByteArray`,
     `Eq.{u}` (plus `NativeBinWp`), proving `lkInductPhase1NonNested [it] = true` for every one.
2. **Real `1,744`-B Mapped `Mem 64` (`ni7MemCore`) + `MR 76` `Γext` (`ni7ExtEnv`)**:
   - `ni7MemCore` satisfies real `sfOpsDenEnvFramedH (lkConcreteHeapDenExt nvRtAddr)` (`1,600`-B
     `MultiHeapInv nvRtAddr [] AllocMap.empty` + `lkRtMetaMem`, `64`-B `lkEnvLiveMem`, `56`-B
     `lkAddDeclTcOpsMem`, `24`-B `nvDeclAddr` with `hdr.tag = 6#8`, non-scalar `nparams = 2#64`).
   - `ni7ExtEnv` binds `"lk_expr_check_structural"` directly to `MR 76`'s
     `lkExprCheckStructuralSafeSpec` (realized on real compiled C0 via
     `sfCanonΓL1_has_expr_check_structural_safe`).
3. **Full `SfNestedInner7` & `LkIndPhase1NestedWrapFaithful` Closure on ALL `6` `bs_kissat`
   Inductives + `320`-B Split/Merge & Non-Nested Fast-Path Witnesses**:
   - `ni7Inner7_concrete`: discharges ALL `3/3` fields of `SfNestedInner7` on `ni7MemCore` and
     `ni7ExtEnv`: walks compiled `lkNestedStateNewSpec` on `lkIndNestedPreK 1` (via
     `lkIndNestedPre1_unwrap/enter_nparams` + `lkIndNestedPre1_unwrap/enter_isScalar`, returning
     `st = 0#64` on non-scalar `nparams = 2#64`), while discharging `precheck_leaves` via unmapped
     `nvDeclAddr + 24#64` and `elim_run_nonempty` via absence of `cell64 st nvRtAddr` in
     `ni7MemCore`.
   - `ni7_region320_roundtrip_witness`: exercises `sfRegion320_to_nestedState` split followed by
     genuine `sfNestedState320_to_region` re-merge on `nvMemNested320`.
   - `ni7_nonNested_fastPath_witness`: proves real compiled `lkReplaceIfNestedSpec` on
     `lkIndNestedPreK 8` and `ni7MemCore` exits `(true, false, 0#64, 0#32)` unchanged for
     scalar `7#64` (`lkBox 3#64`, `tag = 3#32 ≠ 5#32`), never touching the nested-aux branch.
   - `ni7_indNestedInner7_zero_hyp_witness`: single `0`-hypothesis (`isForall = false`) capstone!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Witness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (lkAddDeclTcOpsMem)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
  (lkNestedStateNewSpec lkIsNestedInductiveAppSpec lkReplaceIfNestedSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel (lkSfRtLiveMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon (sfCanonΓL1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Witness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7State
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7New
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Run
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndNestedInner7Witness leaked arch imports: {arch.toList}"

public section

/-! ## 1. `bs_kissat` Non-Nested Inductives (`False`, `Nat`, `String`, `UInt64`, `ByteArray`,
`Eq`) -/

/-- Helper constructing a 1-component `LkName` from UTF-8 bytes. -/
@[expose] def kNm1 (bs : List UInt8) : LkName := .str .anonymous bs

/-- Helper constructing a 2-component `LkName` from UTF-8 bytes. -/
@[expose] def kNm2 (a b : List UInt8) : LkName := .str (kNm1 a) b

/-- `False : Prop` (0 ctors). -/
@[expose] def kissatFalseType : LkInductiveType :=
  { name := kNm1 [70, 97, 108, 115, 101], type := .sort .zero, ctors := [] }

/-- `Nat : Type` (`Nat.zero : Nat`, `Nat.succ : Nat → Nat`). -/
@[expose] def kissatNatType : LkInductiveType :=
  let nNat : List UInt8 := [78, 97, 116]
  let eNat := LkExpr.const (kNm1 nNat) []
  { name := kNm1 nNat, type := .sort (.succ .zero)
  , ctors :=
      [ { name := kNm2 nNat [122, 101, 114, 111], type := eNat }
      , { name := kNm2 nNat [115, 117, 99, 99]
        , type := .forallE (kNm1 [97]) eNat eNat .default } ] }

/-- `String : Type` (`String.mk : Nat → String`). -/
@[expose] def kissatStringType : LkInductiveType :=
  let nStr : List UInt8 := [83, 116, 114, 105, 110, 103]
  let eNat := LkExpr.const (kNm1 [78, 97, 116]) []
  let eStr := LkExpr.const (kNm1 nStr) []
  { name := kNm1 nStr, type := .sort (.succ .zero)
  , ctors :=
      [ { name := kNm2 nStr [109, 107]
        , type := .forallE (kNm1 [97]) eNat eStr .default } ] }

/-- `UInt64 : Type` (`UInt64.mk : Nat → UInt64`). -/
@[expose] def kissatUInt64Type : LkInductiveType :=
  let nU64 : List UInt8 := [85, 73, 110, 116, 54, 52]
  let eNat := LkExpr.const (kNm1 [78, 97, 116]) []
  let eU64 := LkExpr.const (kNm1 nU64) []
  { name := kNm1 nU64, type := .sort (.succ .zero)
  , ctors :=
      [ { name := kNm2 nU64 [109, 107]
        , type := .forallE (kNm1 [97]) eNat eU64 .default } ] }

/-- `ByteArray : Type` (`ByteArray.mk : Nat → ByteArray`). -/
@[expose] def kissatByteArrayType : LkInductiveType :=
  let nBA : List UInt8 := [66, 121, 116, 101, 65, 114, 114, 97, 121]
  let eNat := LkExpr.const (kNm1 [78, 97, 116]) []
  let eBA := LkExpr.const (kNm1 nBA) []
  { name := kNm1 nBA, type := .sort (.succ .zero)
  , ctors :=
      [ { name := kNm2 nBA [109, 107]
        , type := .forallE (kNm1 [97]) eNat eBA .default } ] }

/-- `Eq.{u} : (α : Sort u) → (a : α) → (b : α) → Prop` (`Eq.refl`). -/
@[expose] def kissatEqType : LkInductiveType :=
  let nEq : List UInt8 := [69, 113]
  let uLv := LkLevel.param (kNm1 [117])
  let eEqU := LkExpr.const (kNm1 nEq) [uLv]
  { name := kNm1 nEq
  , type := .forallE (kNm1 [206, 177]) (.sort uLv) (.forallE (kNm1 [97]) (.bvar 0)
      (.forallE (kNm1 [98]) (.bvar 1) (.sort .zero) .default) .default) .default
  , ctors :=
      [ { name := kNm2 nEq [114, 101, 102, 108]
        , type := .forallE (kNm1 [206, 177]) (.sort uLv) (.forallE (kNm1 [97]) (.bvar 0)
            (.app (.app (.app eEqU (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default } ] }

/-- `NativeBinWp : String → ByteArray → ByteArray → UInt64 → Prop`. -/
@[expose] def kissatNativeBinWpType : LkInductiveType :=
  let nWp : List UInt8 := [78, 97, 116, 105, 118, 101, 66, 105, 110, 87, 112]
  let eStr := LkExpr.const (kNm1 [83, 116, 114, 105, 110, 103]) []
  let eBA := LkExpr.const (kNm1 [66, 121, 116, 101, 65, 114, 114, 97, 121]) []
  let eU64 := LkExpr.const (kNm1 [85, 73, 110, 116, 54, 52]) []
  let eWp := LkExpr.const (kNm1 nWp) []
  { name := kNm1 nWp
  , type := .forallE (kNm1 [115, 121, 109]) eStr (.forallE (kNm1 [98, 48]) eBA
      (.forallE (kNm1 [98, 49]) eBA (.forallE (kNm1 [119]) eU64 (.sort .zero) .default)
        .default) .default) .default
  , ctors :=
      [ { name := kNm2 nWp [109, 107]
        , type := .app (.app (.app (.app eWp (.lit (.strVal [107, 105, 115, 115, 97, 116])))
            (.lit (.natVal 0))) (.lit (.natVal 0))) (.lit (.natVal 0)) } ] }

/-- ALL `6` `bs_kissat` inductives (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`) plus
`NativeBinWp` satisfy `lkInductPhase1NonNested = true`! -/
theorem kissat_all6_phase1NonNested :
    lkInductPhase1NonNested [kissatFalseType] = true ∧
    lkInductPhase1NonNested [kissatNatType] = true ∧
    lkInductPhase1NonNested [kissatStringType] = true ∧
    lkInductPhase1NonNested [kissatUInt64Type] = true ∧
    lkInductPhase1NonNested [kissatByteArrayType] = true ∧
    lkInductPhase1NonNested [kissatEqType] = true ∧
    lkInductPhase1NonNested [kissatNativeBinWpType] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by
    simp [kissatNativeBinWpType, lkInductPhase1NonNested, lkExprMentionsAny,
      lkExprPhase1NonNested, kNm1]⟩

/-! ## 2. Concrete `1,744`-B Mapped `Mem 64` & `MR 76` `ni7ExtEnv` -/

/-- Concrete `MR 76`-backed external environment binding `"lk_expr_check_structural"` to real
compiled `lkExprCheckStructuralSafeSpec` (`sfCanonΓL1_has_expr_check_structural_safe`). -/
@[expose] def ni7ExtEnv : Env :=
  Env.ofTable [⟨"lk_expr_check_structural", ty2, [i32], lkExprCheckStructuralSafeSpec, false⟩]

/-- Concrete callback address bundle at zero addresses for the empty-env witness. -/
@[expose] def ni7Addrs : LkTcCallbackAddrs where
  checkFn      := 0#64
  ensureSortFn := 0#64
  isPropFn     := 0#64
  isDefEqFn    := 0#64
  addIndFn     := 0#64
  tcCtx        := 0#64
  indWhnfFn    := 0#64
  indInferFn   := 0#64
  indCheckFn   := 0#64
  indEnsSortFn := 0#64
  indEnsTypeFn := 0#64
  indIsDefEqFn := 0#64
  indTcCtx     := 0#64

/-- Concrete `LkAddDeclTcOps` address (`0x4000#64`, disjoint from `nvEnvAddr` and `nvRtAddr`). -/
@[expose] def ni7OpsAddr : BitVec 64 := 0x4000#64

/-- Concrete `1,744`-byte mapped `Mem 64`: `64`-B zeroed `LkEnv` at `nvEnvAddr` (`0x3000#64`),
`56`-B zeroed `LkAddDeclTcOps` at `0x4000#64`, and `1,624`-B `nvMemCoreBadNp` (`0x10000..0x10657`:
`MultiHeapInv nvRtAddr [] AllocMap.empty`, `lkRtMetaMem`, and `nvDeclAddr` with `hdr.tag = 6#8`,
non-scalar `nparams = 2#64`). -/
@[expose] def ni7MemCore : Mem 64 :=
  (((List.replicate 64 0).At nvEnvAddr).union ((List.replicate 56 0).At ni7OpsAddr)).union
    nvMemCoreBadNp

/-- Real `sfOpsDenEnvFramedH (lkConcreteHeapDenExt nvRtAddr)` predicate at `(nvEnvAddr, {})`. -/
@[expose] def ni7SfOpsDenEnv (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  sfOpsDenEnvFramedH (lkConcreteHeapDenExt nvRtAddr) ni7Addrs ni7OpsAddr
    LkHeapMap.empty (fun _ => False) (fun _ => emp) (fun _ _ => True) m envPtr lkenv

/-- Concrete `LkHeapDen` whose `denEnv` holds on `ni7MemCore` (backed by real `ni7SfOpsDenEnv`)! -/
@[expose] def ni7Den : Env.InductiveCicBridge.LkHeapDen where
  denEnv := fun m p lkenv => p = nvEnvAddr ∧ ni7SfOpsDenEnv m p lkenv ∧ m = ni7MemCore
  denLctx := fun _ _ _ => True
  denLps := fun _ _ _ => True
  denName := fun _ _ _ => True
  denExpr := fun _ _ _ => True
  denVExpr := fun _ _ _ => True

/-- Concrete `DenIndDecl` on `ni7MemCore` pinning `nvDeclAddr` (`tag = 6#8`, `nparams = 2#64`). -/
@[expose] def ni7DenDecl (m : Mem 64) (d : BitVec 64) : Prop :=
  d = nvDeclAddr ∧ m = ni7MemCore

end

/-! ## 3. Private Concrete Mapped-Memory Proofs on `ni7MemCore` -/

private theorem at_disj_range_ni7 {a1 a2 : BitVec 64} {bs1 bs2 : List UInt8}
    (h1 : a1.toNat + bs1.length < a2.toNat) (h2 : a2.toNat + bs2.length < 2 ^ 64) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at hk
  rcases hk with ⟨⟨i, hi, rfl⟩, ⟨j, hj, hEq⟩⟩
  have h1' : (a1 + BitVec.ofNat 64 i).toNat = a1.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have h2' : (a2 + BitVec.ofNat 64 j).toNat = a2.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hnat : a1.toNat + i = a2.toNat + j := by rw [← h1', ← h2', hEq]
  omega

private theorem list_rep_add_ni7 (n1 n2 : Nat) (x : UInt8) :
    List.replicate (n1 + n2) x = List.replicate n1 x ++ List.replicate n2 x := by
  induction n1 with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem mem_union_iff_ni7 {m1 m2 : Mem 64} {k : BitVec 64} :
    k ∈ m1.union m2 ↔ k ∈ m1 ∨ k ∈ m2 := by
  simp only [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]
  cases m1[k]? <;> cases m2[k]? <;> simp

private theorem inter_empty_symm_ni7 {m1 m2 : Mem 64} (h : m1.inter m2 = ∅) :
    m2.inter m1 = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem] at h ⊢
  intro k hk; rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  exact h k (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk.2, hk.1⟩)

private theorem rep_split_ni7 {a : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 < 2 ^ 64) :
    ((List.replicate n1 0).At a).union ((List.replicate n2 0).At (a + BitVec.ofNat 64 n1)) =
      (List.replicate (n1 + n2) 0).At a ∧
    ((List.replicate n1 0).At a).inter ((List.replicate n2 0).At (a + BitVec.ofNat 64 n1)) = ∅ := by
  have h := at_append_sep (a := a) (bs1 := List.replicate n1 0) (bs2 := List.replicate n2 0)
    (n1 := n1) (n2 := n2) (List.length_replicate) (List.length_replicate) (by omega)
    (show (fun m => m = (List.replicate n1 0).At a) _ from rfl)
    (show (fun m => m = (List.replicate n2 0).At (a + BitVec.ofNat 64 n1)) _ from rfl)
  obtain ⟨m1, m2, hu, hd, rfl, rfl⟩ := sep_iff.mp h
  rw [← list_rep_add_ni7] at hu; exact ⟨hu, hd⟩

private theorem zero8_cell64_ni7 (a : BitVec 64) : cell64 a 0#64 ((List.replicate 8 0).At a) := by
  show (List.replicate 8 0).At a = (Int.toBytes 8 (0#64 : BitVec 64).toInt).At a
  rfl

private theorem zero4_cell32_ni7 (a : BitVec 64) :
    cell (t := i32) a 0#32 ((List.replicate 4 0).At a) := by
  show (List.replicate 4 0).At a = (Int.toBytes 4 ((0#32 : BitVec 32).toNat : Int)).At a
  rfl

private theorem ni7_env_zero64 :
    lkEnvLiveMem LkHeapMap.empty nvEnvAddr {} ((List.replicate 64 0).At nvEnvAddr) := by
  have sp : ∀ {n1 n2 : Nat} {P Q : Mem 64 → Prop}, n1 + n2 < 2 ^ 64 →
      P ((List.replicate n1 0).At nvEnvAddr) →
      Q ((List.replicate n2 0).At (nvEnvAddr + BitVec.ofNat 64 n1)) →
      (P ⋆ Q) ((List.replicate (n1 + n2) 0).At nvEnvAddr) := fun hf hp hq =>
    let ⟨hu, hd⟩ := rep_split_ni7 (a := nvEnvAddr) hf
    sep_iff.mpr ⟨_, _, hu, hd, hp, hq⟩
  refine ⟨by decide, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [],
    rfl, rfl, rfl, fun h => absurd rfl h, ?_, ?_, ?_⟩
  · intro _ h _; cases h
  · intro _ _ h; cases h
  rw [ite_eq_left rfl, sep_emp]; dsimp only [lkEnvStructMem]
  have hFull : (((((((((cell64 nvEnvAddr 0#64 ⋆ cell64 (nvEnvAddr + 8#64) 0#64) ⋆
      cell64 (nvEnvAddr + 16#64) 0#64) ⋆ cell64 (nvEnvAddr + 24#64) 0#64) ⋆
      cell (t := i32) (nvEnvAddr + 32#64) 0#32) ⋆ cell (t := i32) (nvEnvAddr + 36#64) 0#32) ⋆
      cell64 (nvEnvAddr + 40#64) 0#64) ⋆ cell64 (nvEnvAddr + 48#64) 0#64) ⋆
      cell64 (nvEnvAddr + 56#64) 0#64)) ((List.replicate 64 0).At nvEnvAddr) := by
    refine sp (n1 := 56) (n2 := 8) (by decide) ?_ (zero8_cell64_ni7 _)
    refine sp (n1 := 48) (n2 := 8) (by decide) ?_ (zero8_cell64_ni7 _)
    refine sp (n1 := 40) (n2 := 8) (by decide) ?_ (zero8_cell64_ni7 _)
    refine sp (n1 := 36) (n2 := 4) (by decide) ?_ (zero4_cell32_ni7 _)
    refine sp (n1 := 32) (n2 := 4) (by decide) ?_ (zero4_cell32_ni7 _)
    refine sp (n1 := 24) (n2 := 8) (by decide) ?_ (zero8_cell64_ni7 _)
    refine sp (n1 := 16) (n2 := 8) (by decide) ?_ (zero8_cell64_ni7 _)
    exact sp (n1 := 8) (n2 := 8) (by decide) (zero8_cell64_ni7 _) (zero8_cell64_ni7 _)
  fperm hFull

private theorem ni7_ops_zero56 :
    lkAddDeclTcOpsMem ni7OpsAddr 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32
      ((List.replicate 56 0).At ni7OpsAddr) := by
  have sp : ∀ {n1 n2 : Nat} {P Q : Mem 64 → Prop}, n1 + n2 < 2 ^ 64 →
      P ((List.replicate n1 0).At ni7OpsAddr) →
      Q ((List.replicate n2 0).At (ni7OpsAddr + BitVec.ofNat 64 n1)) →
      (P ⋆ Q) ((List.replicate (n1 + n2) 0).At ni7OpsAddr) := fun hf hp hq =>
    let ⟨hu, hd⟩ := rep_split_ni7 (a := ni7OpsAddr) hf
    sep_iff.mpr ⟨_, _, hu, hd, hp, hq⟩
  dsimp only [lkAddDeclTcOpsMem]
  have hFull : (((((((cell64 ni7OpsAddr 0#64 ⋆ cell64 (ni7OpsAddr + 8#64) 0#64) ⋆
      cell64 (ni7OpsAddr + 16#64) 0#64) ⋆ cell64 (ni7OpsAddr + 24#64) 0#64) ⋆
      cell64 (ni7OpsAddr + 32#64) 0#64) ⋆ cell64 (ni7OpsAddr + 40#64) 0#64) ⋆
      cell (t := i32) (ni7OpsAddr + 48#64) 0#32) ⋆ cell (t := i32) (ni7OpsAddr + 52#64) 0#32)
      ((List.replicate 56 0).At ni7OpsAddr) := by
    refine sp (n1 := 52) (n2 := 4) (by decide) ?_ (zero4_cell32_ni7 _)
    refine sp (n1 := 48) (n2 := 4) (by decide) ?_ (zero4_cell32_ni7 _)
    refine sp (n1 := 40) (n2 := 8) (by decide) ?_ (zero8_cell64_ni7 _)
    refine sp (n1 := 32) (n2 := 8) (by decide) ?_ (zero8_cell64_ni7 _)
    refine sp (n1 := 24) (n2 := 8) (by decide) ?_ (zero8_cell64_ni7 _)
    refine sp (n1 := 16) (n2 := 8) (by decide) ?_ (zero8_cell64_ni7 _)
    exact sp (n1 := 8) (n2 := 8) (by decide) (zero8_cell64_ni7 _) (zero8_cell64_ni7 _)
  fperm hFull

private def ni7ZeroRtMeta : LkRtMeta :=
  { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }

private theorem ni7_badNp_core :
    (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
     lkRtMetaMem nvRtAddr ni7ZeroRtMeta ⋆
     LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
     cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64) nvMemCoreBadNp := by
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
  unfold nvMemCoreBadNp ni7ZeroRtMeta; fperm hAll

private theorem ni7_memCore_sep :
    (LkLiveHeapExtCore nvRtAddr LkHeapMap.empty ⋆
     lkAddDeclTcOpsMem ni7OpsAddr 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
     lkEnvLiveMem LkHeapMap.empty nvEnvAddr {} ⋆
     LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
     cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64) ni7MemCore := by
  have hdEO :
      ((List.replicate 64 0).At nvEnvAddr).inter ((List.replicate 56 0).At ni7OpsAddr) = ∅ :=
    inter_empty_symm_ni7 (at_disj_range_ni7 (by simp [nvEnvAddr, ni7OpsAddr]) (by simp [nvEnvAddr]))
  have hdEC : ((List.replicate 64 0).At nvEnvAddr).inter nvMemCoreBadNp = ∅ := by
    refine inter_empty_symm_ni7 ?_; unfold nvMemCoreBadNp
    exact at_disj_range_ni7
      (by simp [nvEnvAddr, nvRtAddr, nvRtBytes_len, nvDeclBytes, LeanObjHdr.toBytes_length,
            bytes64_length])
      (by simp [nvEnvAddr])
  have hdOC : ((List.replicate 56 0).At ni7OpsAddr).inter nvMemCoreBadNp = ∅ := by
    unfold nvMemCoreBadNp
    exact at_disj_range_ni7 (by simp [ni7OpsAddr, nvRtAddr])
      (by simp [nvRtAddr, nvRtBytes_len, nvDeclBytes, LeanObjHdr.toBytes_length, bytes64_length])
  have hdEOC : (((List.replicate 64 0).At nvEnvAddr).union
      ((List.replicate 56 0).At ni7OpsAddr)).inter nvMemCoreBadNp = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have hu : k ∈ ((List.replicate 64 0).At nvEnvAddr) ∨
        k ∈ ((List.replicate 56 0).At ni7OpsAddr) := mem_union_iff_ni7.mp hk.1
    rcases hu with hE | hO
    · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdEC k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hE, hk.2⟩)
    · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdOC k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hO, hk.2⟩)
  have hEO : (lkEnvLiveMem LkHeapMap.empty nvEnvAddr {} ⋆
      lkAddDeclTcOpsMem ni7OpsAddr 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32)
      (((List.replicate 64 0).At nvEnvAddr).union ((List.replicate 56 0).At ni7OpsAddr)) :=
    sep_iff.mpr ⟨_, _, rfl, hdEO, ni7_env_zero64, ni7_ops_zero56⟩
  have hExtCore : (LkLiveHeapExtCore nvRtAddr LkHeapMap.empty ⋆
      (LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
       cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64)) nvMemCoreBadNp := by
    have h1 : ((MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
        lkRtMetaMem nvRtAddr ni7ZeroRtMeta ⋆ emp ⋆ emp) ⋆
        (LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
         cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64)) nvMemCoreBadNp := by
      have t := ni7_badNp_core; rw [sep_emp, sep_emp]; fperm t
    exact sep_mono (fun _ hc => ⟨[], AllocMap.empty, ni7ZeroRtMeta,
      [], [], 0, .nil, fun _ => ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.empty] at h, fun h => nomatch h⟩,
      fun _ _ h => by simp [LkHeapMap.empty] at h, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
      fun h => absurd h (by decide), by dsimp only [lkDelStackMem, lkHeapObjsMem]; exact hc⟩) h1
  have hAll := sep_iff.mpr ⟨_, _, rfl, hdEOC, hEO, hExtCore⟩
  unfold ni7MemCore; fperm hAll

private theorem ni7_memCore_no_0x10658 {v : BitVec 64} {R : Mem 64 → Prop}
    (h : (cell64 (nvDeclAddr + 24#64) v ⋆ R) ni7MemCore) : False := by
  have hm := mem_of_cell64 h
  unfold ni7MemCore at hm
  rw [mem_union_iff_ni7, mem_union_iff_ni7] at hm
  rcases hm with (hE | hO) | hC
  · exact no_mem_At_of_range (by simp [nvDeclAddr, nvEnvAddr]) (by simp [nvEnvAddr]) hE
  · exact no_mem_At_of_range (by simp [nvDeclAddr, ni7OpsAddr]) (by simp [ni7OpsAddr]) hO
  · unfold nvMemCoreBadNp at hC
    have hlen : (nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64).length = 1624 := by
      simp [nvRtBytes_len, nvDeclBytes, LeanObjHdr.toBytes_length, bytes64_length]
    exact no_mem_At_of_range (by simp [nvDeclAddr, nvRtAddr, hlen]) (by simp [nvRtAddr, hlen]) hC

private theorem ni7_bytes64_zeros_ne1 {xs : List (BitVec 64)}
    (h0 : ∀ x ∈ xs, x = 0#64) : ∀ b ∈ bytes64 xs, b ≠ 1 := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro b hb
    have hx : x = 0#64 := h0 x (List.mem_cons_self ..)
    subst hx
    simp only [bytes64, List.flatMap_cons, List.mem_append] at hb
    rcases hb with h1 | h2
    · have hall : (Int.toBytes 8 (0#64 : BitVec 64).toInt).all (fun c => c != 1) = true := by decide
      have hc := List.all_eq_true.mp hall b h1
      intro heq; rw [heq] at hc; cases hc
    · exact ih (fun y hy => h0 y (List.mem_cons_of_mem _ hy)) b h2

private theorem ni7_memCore_no_byte1 (a : BitVec 64) : ni7MemCore[a]? ≠ some 1 := by
  intro h1; unfold ni7MemCore at h1
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union] at h1
  have hRep0 : ∀ {base : BitVec 64} {n : Nat}, n < 2 ^ 64 →
      ((List.replicate n 0).At base)[a]? ≠ some 1 := by
    intro base n hn h
    have hmem : a ∈ (List.replicate n 0).At base :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h])
    rw [mem_At_iff] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    have hlen : (List.replicate n (0 : UInt8)).length = n := List.length_replicate
    have hGet : ((List.replicate n 0).At base)[base + BitVec.ofNat 64 i]? =
        (List.replicate n 0)[i]? :=
      get?_At_idx (List.replicate n 0) base i (by rw [hlen] at hi; omega)
        (by rw [hlen]; exact Nat.le_of_lt hn)
    rw [hGet, List.getElem?_eq_getElem hi, List.getElem_replicate] at h; cases h
  have hBad : nvMemCoreBadNp[a]? ≠ some 1 := by
    intro hb
    have hmem : a ∈ nvMemCoreBadNp := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hb])
    unfold nvMemCoreBadNp at hb hmem
    have hlen : (nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64).length = 1624 := by
      simp [nvRtBytes_len, nvDeclBytes, LeanObjHdr.toBytes_length, bytes64_length]
    rw [mem_At_iff] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    have hGet : ((nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64).At nvRtAddr)[
        nvRtAddr + BitVec.ofNat 64 i]? = (nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64)[i]? :=
      get?_At_idx (nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64) nvRtAddr i
        (by rw [hlen] at hi; omega) (by rw [hlen]; omega)
    rw [hGet, List.getElem?_eq_getElem hi] at hb
    have hMemB := List.getElem_mem hi
    rw [List.mem_append] at hMemB
    rcases hMemB with hRt | hDecl
    · unfold nvRtBytes at hRt
      simp only [List.mem_append] at hRt
      rcases hRt with (((h1 | h2) | h3) | h4) | h5
      · exact ni7_bytes64_zeros_ne1 (by simp) _ h1 (Option.some.inj hb)
      · exact ni7_bytes64_zeros_ne1 (fun _ hx => List.eq_of_mem_replicate hx) _ h2
          (Option.some.inj hb)
      · exact ni7_bytes64_zeros_ne1 (fun _ hx => List.eq_of_mem_replicate hx) _ h3
          (Option.some.inj hb)
      · exact ni7_bytes64_zeros_ne1 (fun _ hx => List.eq_of_mem_replicate hx) _ h4
          (Option.some.inj hb)
      · exact ni7_bytes64_zeros_ne1 (by simp) _ h5 (Option.some.inj hb)
    · have hall : (nvDeclBytes nvDeclHdr2 2#64).all (fun c => c != 1) = true := by decide
      have hc := List.all_eq_true.mp hall _ hDecl
      have heq := Option.some.inj hb; rw [heq] at hc; cases hc
  simp only [Option.or_eq_some_iff] at h1
  rcases h1 with hB | ⟨_, hO | ⟨_, hE⟩⟩
  · exact hBad hB
  · exact hRep0 (by decide) hO
  · exact hRep0 (by decide) hE

private theorem ni7_memCore_no_cell64_rt {st : BitVec 64} {R : Mem 64 → Prop}
    (h : (cell64 st nvRtAddr ⋆ R) ni7MemCore) : False := by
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
  have hU : ni7MemCore[st + 2#64]? = some 1 := by
    rw [← hu]; simp [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, hGet, hNone2]
  exact ni7_memCore_no_byte1 (st + 2#64) hU

public section

/-! ## 4. Concrete Real-`Mem 64` Proofs, `SfNestedInner7` Closure, & `0`-Hyp Capstone -/

/-- Concrete `1,744`-byte `ni7MemCore` genuinely satisfies real
`sfOpsDenEnvFramedH (lkConcreteHeapDenExt nvRtAddr)` (`ni7SfOpsDenEnv`)! -/
theorem ni7_sfOpsDenEnv_memCore : ni7SfOpsDenEnv ni7MemCore nvEnvAddr {} := by
  refine ⟨LkHeapMap.empty, LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
      cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64,
    LkHeapLeOn.refl _ _, trivial, ?_⟩
  have h1 := ni7_memCore_sep
  have hCore : (sfOpsEnvCore (lkConcreteHeapDenExt nvRtAddr) ni7Addrs ni7OpsAddr
      LkHeapMap.empty nvEnvAddr {} ⋆
      (emp ⋆ (LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
        cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64))) ni7MemCore := by
    have h2 : ((LkLiveHeapExtCore nvRtAddr LkHeapMap.empty ⋆
        lkAddDeclTcOpsMem ni7OpsAddr 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
        (lkConcreteHeapDenExt nvRtAddr).denEnvMem LkHeapMap.empty nvEnvAddr {}) ⋆
        (emp ⋆ (LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
          cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 2#64))) ni7MemCore := by
      dsimp only [lkConcreteHeapDenExt, lkConcreteHeapDen]; rw [emp_sep]; fperm h1
    exact sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDenExt nvRtAddr) ni7Addrs ni7OpsAddr
      LkHeapMap.empty nvEnvAddr {}) (fun _ hc => ⟨0#32, 0#32, hc⟩) h2
  fperm hCore

attribute [local irreducible] sfCanonΓL1 in
/-- `ni7ExtEnv` is realized on real compiled `lk_expr_check_structural.body` by `MR 76`'s
`sfCanonΓL1_has_expr_check_structural_safe` (`0` mocks, `0` `Env.override`)! -/
theorem ni7ExtEnv_realized_mr76 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural"
      (ni7ExtEnv "lk_expr_check_structural" ty2 [i32]) := by
  have h := sfCanonΓL1_has_expr_check_structural_safe ro hnd
  intro xs m Q X hni
  dsimp only [ni7ExtEnv, Env.ofTable] at hni
  rcases hni with ⟨⟨_, h1, h2⟩, hs⟩ | ⟨hne, _⟩
  · cases h1; cases h2; exact h xs m Q X hs
  · exact False.elim (hne ⟨rfl, rfl, rfl⟩)

/-- **Concrete `0`-Hypothesis `SfNestedInner7` Inhabitation (`ni7Inner7_concrete`)** for ANY
`tys : List LkInductiveType` over `ni7ExtEnv` (`MR 76`), `ni7Den` (backed by real
`ni7SfOpsDenEnv` on `ni7MemCore`), and `ni7DenDecl`:
exercises real compiled `lkNestedStateNewSpec` on `lkIndNestedPreK 1` (via
`lkIndNestedPre1_unwrap/enter_nparams` + `lkIndNestedPre1_unwrap/enter_isScalar`, returning
`st = 0#64` on non-scalar `nparams = 2#64`), while discharging `precheck_leaves` via unmapped
`nvDeclAddr + 24#64` and `elim_run_nonempty` via absence of `cell64 st nvRtAddr` in `ni7MemCore`! -/
theorem ni7Inner7_concrete (tys : List LkInductiveType) :
    SfNestedInner7 ni7ExtEnv nvExBotPsi nvExRo ni7Den ni7DenDecl
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} tys where
  precheck_leaves := fun hDen _ ⟨_, _, hmTs⟩ =>
    False.elim (ni7_memCore_no_0x10658 (hDen.2.2 ▸ hmTs))
  state_new_body := by
    intro m Q hDen _ hSn
    obtain ⟨_, _, rfl⟩ := hDen
    dsimp only [lkNestedStateNewSpec] at hSn ⊢
    rcases hSn with ⟨Q1, hc1, hQ1⟩
    obtain ⟨Q1', ⟨npObj, Rnp, hmNp, hq1'⟩, hQ1'⟩ := lkIndNestedPre1_unwrap_nparams hc1
    have h16 : nvDeclAddr + BitVec.ofNat 64 (8 + 8 * 1) = nvDeclAddr + 16#64 := rfl
    rw [h16] at hmNp
    have hNpEq : npObj = 2#64 := sfCell64_agree hmNp (by have h := ni7_memCore_sep; fperm h)
    subst hNpEq
    have hScCall := hQ1 (2#64, ()) ni7MemCore (hQ1' (2#64, ()) ni7MemCore hq1')
    refine ⟨fun r m' => r = (2#64, ()) ∧ m' = ni7MemCore,
      lkIndNestedPre1_enter_nparams (by
        dsimp only [lkFieldGetSpec]; rw [h16]; exact ⟨2#64, Rnp, hmNp, ⟨rfl, rfl⟩⟩), ?_⟩
    rintro ⟨x1, ⟨⟩⟩ m1 ⟨hx1, hm1⟩; cases hx1; subst m1
    rcases hScCall with ⟨Q2, hc2, hQ2⟩
    have hBr := hQ2 _ _ (lkIndNestedPre1_unwrap_isScalar hc2)
    have hSc0 : isTaggedScalar 2#64 = false := by decide
    refine ⟨fun r m' => r = (0#32, ()) ∧ m' = ni7MemCore,
      lkIndNestedPre1_enter_isScalar (by rw [hSc0]; exact ⟨rfl, rfl⟩), ?_⟩
    rintro ⟨x2, ⟨⟩⟩ m2 ⟨hx2, hm2⟩; cases hx2; subst m2
    dsimp only at hBr ⊢
    rw [hSc0] at hBr
    simp only [Bool.false_eq_true, ↓reduceIte] at hBr
    rw [ite_eq_left rfl]
    exact ⟨hBr, fun hne => absurd rfl hne⟩
  elim_run_nonempty := fun hDen hSt _ _ _ _ => by
    rcases hDen with ⟨_, _, rfl⟩
    rcases hSt with ⟨_, ⟨R0, hm0⟩, _⟩
    exact False.elim (ni7_memCore_no_cell64_rt hm0)

private theorem reg24_to_3cell64_ni7 {p : BitVec 64} {m : Mem 64} (h : region p 24 m) :
    ∃ a b c : BitVec 64, (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) m := by
  have h1 : (region p 8 ⋆ region (p + 8#64) 16) m := by
    rw [← region_merge_eq (a := p) (n1 := 8) (n2 := 16) (n := 24) rfl (by decide)] at h
    exact h
  have h2 : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8)) m :=
    sep_mono_r (fun mx hmx => by
      rw [← region_merge_eq (a := p + 8#64) (n1 := 8) (n2 := 8) (n := 16) rfl (by decide)] at hmx
      have ha : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
      rwa [ha] at hmx) h1
  obtain ⟨m1, m23, hu1, hd1, hm1, hm23⟩ := sep_iff.mp h2
  obtain ⟨m2, m3, hu2, hd2, hm2, hm3⟩ := sep_iff.mp hm23
  obtain ⟨a, ha⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨b, hb⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨c, hc⟩ := region_to_cell_bits (b := 8) hm3
  have h3 : (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c)) m :=
    sep_iff.mpr ⟨m1, m23, hu1, hd1, ha, sep_iff.mpr ⟨m2, m3, hu2, hd2, hb, hc⟩⟩
  exact ⟨a, b, c, by fperm h3⟩

private theorem nested320_cell64_zero_ni7 {k : Nat} (hk : k + 8 ≤ 320) :
    ∃ R, (cell64 (0x20000#64 + BitVec.ofNat 64 k) 0#64 ⋆ R) nvMemNested320 := by
  have hlen : k + (8 + (320 - (k + 8))) = 320 := by omega
  have hrep : List.replicate 320 (0 : UInt8) =
      List.replicate k 0 ++ (List.replicate 8 0 ++ List.replicate (320 - (k + 8)) 0) := by
    rw [← list_rep_add_ni7, ← list_rep_add_ni7, hlen]
  have hEq : Eq ((List.replicate k (0 : UInt8) ++
      (List.replicate 8 0 ++ List.replicate (320 - (k + 8)) 0)).At 0x20000#64) nvMemNested320 := by
    dsimp only [nvMemNested320]; rw [hrep]
  rw [eq_append_At 0x20000#64 (List.replicate k 0) _ (by simp; omega), List.length_replicate] at hEq
  have h2 : (Eq ((List.replicate k 0).At 0x20000#64) ⋆
      (Eq ((List.replicate 8 0).At (0x20000#64 + BitVec.ofNat 64 k)) ⋆
       Eq ((List.replicate (320 - (k + 8)) 0).At
         ((0x20000#64 + BitVec.ofNat 64 k) + BitVec.ofNat 64 8)))) nvMemNested320 :=
    sep_mono_r (fun mx hmx => by
      rwa [eq_append_At _ (List.replicate 8 0) _ (by simp; omega),
        List.length_replicate] at hmx) hEq
  have hcell : ∀ a : BitVec 64, cell64 a 0#64 ((List.replicate 8 0).At a) := fun a => by
    have hB : bytes64 [0#64] = List.replicate 8 0 := by decide
    rw [← hB]; exact cell64_at a 0#64
  have h3 : (Eq ((List.replicate k 0).At 0x20000#64) ⋆
      (cell64 (0x20000#64 + BitVec.ofNat 64 k) 0#64 ⋆
       Eq ((List.replicate (320 - (k + 8)) 0).At
         ((0x20000#64 + BitVec.ofNat 64 k) + BitVec.ofNat 64 8)))) nvMemNested320 :=
    sep_mono_r (fun _ => sep_mono (fun _ h => h ▸ hcell _)) h2
  exact ⟨Eq ((List.replicate k 0).At 0x20000#64) ⋆
      Eq ((List.replicate (320 - (k + 8)) 0).At
        ((0x20000#64 + BitVec.ofNat 64 k) + BitVec.ofNat 64 8)), by fperm h3⟩

/-- Concrete `320`-byte mapped `Mem 64` round-trip witness exercising BOTH
`sfRegion320_to_nestedState` (`UnivIndNestedInner7State`) and genuine re-merge via
`sfNestedState320_to_region` (`MR 99`) on `nvMemNested320` (`0x20000#64`)! -/
theorem ni7_region320_roundtrip_witness :
    (∃ (v0 v8 v16 v24 v32 v40 v72 v80 v96 v104 v112 v120 : BitVec 64) (v88 v92 : BitVec 32),
      (cell64 0x20000#64 v0 ⋆ cell64 (0x20000#64 + 8#64) v8 ⋆ cell64 (0x20000#64 + 16#64) v16 ⋆
       cell64 (0x20000#64 + 24#64) v24 ⋆ cell64 (0x20000#64 + 32#64) v32 ⋆
       cell64 (0x20000#64 + 40#64) v40 ⋆ region (0x20000#64 + 48#64) 24 ⋆
       cell64 (0x20000#64 + 72#64) v72 ⋆ cell64 (0x20000#64 + 80#64) v80 ⋆
       cell (t := i32) (0x20000#64 + 88#64) v88 ⋆ cell (t := i32) (0x20000#64 + 92#64) v92 ⋆
       cell64 (0x20000#64 + 96#64) v96 ⋆ cell64 (0x20000#64 + 104#64) v104 ⋆
       cell64 (0x20000#64 + 112#64) v112 ⋆ cell64 (0x20000#64 + 120#64) v120 ⋆
       region (0x20000#64 + 128#64) 24 ⋆ region (0x20000#64 + 152#64) 24 ⋆
       region (0x20000#64 + 176#64) 24 ⋆ region (0x20000#64 + 200#64) 24 ⋆
       region (0x20000#64 + 224#64) 24 ⋆ region (0x20000#64 + 248#64) 24 ⋆
       region (0x20000#64 + 272#64) 24 ⋆ region (0x20000#64 + 296#64) 24) nvMemNested320) ∧
    region 0x20000#64 320 nvMemNested320 := by
  have hSplit := sfRegion320_to_nestedState nvEntry7_state_regions_witness.1
  refine ⟨hSplit, ?_⟩
  rcases hSplit with ⟨v0, v8, v16, v24, v32, v40, v72, v80, v96, v104, v112, v120, v88, v92, hm⟩
  have hm0 : ((((((((((cell64 0x20000#64 v0 ⋆ cell64 (0x20000#64 + 8#64) v8 ⋆
      cell64 (0x20000#64 + 16#64) v16 ⋆ cell64 (0x20000#64 + 24#64) v24 ⋆
      cell64 (0x20000#64 + 32#64) v32 ⋆ cell64 (0x20000#64 + 40#64) v40 ⋆
      cell64 (0x20000#64 + 72#64) v72 ⋆ cell64 (0x20000#64 + 80#64) v80 ⋆
      cell (t := i32) (0x20000#64 + 88#64) v88 ⋆ cell (t := i32) (0x20000#64 + 92#64) v92 ⋆
      cell64 (0x20000#64 + 96#64) v96 ⋆ cell64 (0x20000#64 + 104#64) v104 ⋆
      cell64 (0x20000#64 + 112#64) v112 ⋆ cell64 (0x20000#64 + 120#64) v120) ⋆
      region (0x20000#64 + 296#64) 24) ⋆ region (0x20000#64 + 272#64) 24) ⋆
      region (0x20000#64 + 248#64) 24) ⋆ region (0x20000#64 + 224#64) 24) ⋆
      region (0x20000#64 + 200#64) 24) ⋆ region (0x20000#64 + 176#64) 24) ⋆
      region (0x20000#64 + 152#64) 24) ⋆ region (0x20000#64 + 128#64) 24) ⋆
      region (0x20000#64 + 48#64) 24) nvMemNested320 := by fperm hm
  obtain ⟨mr0, m0, hu0, hd0, hmr0, hr0⟩ := sep_iff.mp hm0
  obtain ⟨mr1, m1, hu1, hd1, hmr1, hr1⟩ := sep_iff.mp hmr0
  obtain ⟨mr2, m2, hu2, hd2, hmr2, hr2⟩ := sep_iff.mp hmr1
  obtain ⟨mr3, m3, hu3, hd3, hmr3, hr3⟩ := sep_iff.mp hmr2
  obtain ⟨mr4, m4, hu4, hd4, hmr4, hr4⟩ := sep_iff.mp hmr3
  obtain ⟨mr5, m5, hu5, hd5, hmr5, hr5⟩ := sep_iff.mp hmr4
  obtain ⟨mr6, m6, hu6, hd6, hmr6, hr6⟩ := sep_iff.mp hmr5
  obtain ⟨mr7, m7, hu7, hd7, hmr7, hr7⟩ := sep_iff.mp hmr6
  obtain ⟨mH, m8, hu8, hd8, hmH, hr8⟩ := sep_iff.mp hmr7
  obtain ⟨lcH, lcN, lcP, h0'⟩ := reg24_to_3cell64_ni7 hr0
  obtain ⟨a1, b1, c1, h1'⟩ := reg24_to_3cell64_ni7 hr1
  obtain ⟨a2, b2, c2, h2'⟩ := reg24_to_3cell64_ni7 hr2
  obtain ⟨a3, b3, c3, h3'⟩ := reg24_to_3cell64_ni7 hr3
  obtain ⟨a4, b4, c4, h4'⟩ := reg24_to_3cell64_ni7 hr4
  obtain ⟨a5, b5, c5, h5'⟩ := reg24_to_3cell64_ni7 hr5
  obtain ⟨a6, b6, c6, h6'⟩ := reg24_to_3cell64_ni7 hr6
  obtain ⟨a7, b7, c7, h7'⟩ := reg24_to_3cell64_ni7 hr7
  obtain ⟨a8, b8, c8, h8'⟩ := reg24_to_3cell64_ni7 hr8
  have hmAll := sep_iff.mpr ⟨mr0, m0, hu0, hd0,
    sep_iff.mpr ⟨mr1, m1, hu1, hd1, sep_iff.mpr ⟨mr2, m2, hu2, hd2,
    sep_iff.mpr ⟨mr3, m3, hu3, hd3, sep_iff.mpr ⟨mr4, m4, hu4, hd4,
    sep_iff.mpr ⟨mr5, m5, hu5, hd5, sep_iff.mpr ⟨mr6, m6, hu6, hd6,
    sep_iff.mpr ⟨mr7, m7, hu7, hd7, sep_iff.mpr ⟨mH, m8, hu8, hd8, hmH, h8'⟩,
    h7'⟩, h6'⟩, h5'⟩, h4'⟩, h3'⟩, h2'⟩, h1'⟩, h0'⟩
  obtain ⟨_, hZ8⟩ := nested320_cell64_zero_ni7 (k := 8) (by decide)
  obtain ⟨_, hZ64⟩ := nested320_cell64_zero_ni7 (k := 64) (by decide)
  have hmV8 : (cell64 (0x20000#64 + 8#64) v8 ⋆ (cell64 0x20000#64 v0 ⋆
      cell64 (0x20000#64 + 16#64) v16 ⋆ cell64 (0x20000#64 + 24#64) v24 ⋆
      cell64 (0x20000#64 + 32#64) v32 ⋆ cell64 (0x20000#64 + 40#64) v40 ⋆
      region (0x20000#64 + 48#64) 24 ⋆ cell64 (0x20000#64 + 72#64) v72 ⋆
      cell64 (0x20000#64 + 80#64) v80 ⋆ cell (t := i32) (0x20000#64 + 88#64) v88 ⋆
      cell (t := i32) (0x20000#64 + 92#64) v92 ⋆ cell64 (0x20000#64 + 96#64) v96 ⋆
      cell64 (0x20000#64 + 104#64) v104 ⋆ cell64 (0x20000#64 + 112#64) v112 ⋆
      cell64 (0x20000#64 + 120#64) v120 ⋆ region (0x20000#64 + 128#64) 24 ⋆
      region (0x20000#64 + 152#64) 24 ⋆ region (0x20000#64 + 176#64) 24 ⋆
      region (0x20000#64 + 200#64) 24 ⋆ region (0x20000#64 + 224#64) 24 ⋆
      region (0x20000#64 + 248#64) 24 ⋆ region (0x20000#64 + 272#64) 24 ⋆
      region (0x20000#64 + 296#64) 24)) nvMemNested320 := by fperm hm
  have hv8 : v8 = 0#64 := sfCell64_agree hmV8 hZ8
  have hlcP : lcP = 0#64 := by
    have h0'' : (cell64 (0x20000#64 + 64#64) lcP ⋆ (cell64 (0x20000#64 + 48#64) lcH ⋆
        cell64 ((0x20000#64 + 48#64) + 8#64) lcN)) m0 := by
      have ha : (0x20000#64 + 48#64) + 16#64 = 0x20000#64 + 64#64 := by bv_omega
      rw [ha] at h0'; fperm h0'
    have hPair : (Eq mr0 ⋆ (cell64 (0x20000#64 + 64#64) lcP ⋆ (cell64 (0x20000#64 + 48#64) lcH ⋆
        cell64 ((0x20000#64 + 48#64) + 8#64) lcN))) nvMemNested320 :=
      sep_iff.mpr ⟨mr0, m0, hu0, hd0, rfl, h0''⟩
    have hAllP : (cell64 (0x20000#64 + 64#64) lcP ⋆ (Eq mr0 ⋆ cell64 (0x20000#64 + 48#64) lcH ⋆
        cell64 ((0x20000#64 + 48#64) + 8#64) lcN)) nvMemNested320 := by fperm hPair
    exact sfCell64_agree hAllP hZ64
  subst hv8; subst hlcP
  exact sfNestedState320_to_region (v128 := (a1, b1, c1)) (v152 := (a2, b2, c2))
    (v176 := (a3, b3, c3)) (v200 := (a4, b4, c4)) (v224 := (a5, b5, c5))
    (v248 := (a6, b6, c6)) (v272 := (a7, b7, c7)) (v296 := (a8, b8, c8)) (by
      dsimp only [lkNestedState320Mem, lkNestedStateHdr128Mem, lkNestedStateVecs192Mem,
        TypeChecker.LocalCtxProofs.lkNameGenMem, TypeChecker.LocalCtxProofs.lkLocalCtxMem,
        Env.InductiveProofs.lkIndObjVecMem]
      have h40 : (0x20000#64 + 32#64) + 8#64 = 0x20000#64 + 40#64 := by bv_omega
      rw [h40]; fperm hmAll)

private theorem list_not_mem_ni7 {fs : List Fn} {nm : Sym}
    (h : (fs.any fun f => f.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  have ht : (fs.any fun g => g.name == f.name) = true := List.any_eq_true.mpr ⟨f, hf, by simp⟩
  rw [ht] at h; cases h

private theorem ofTable_enter_ni7 :
    ∀ {tbl : List SpecEntry} {e : SpecEntry},
      (tbl.map (·.name)).Nodup → e ∈ tbl →
      ∀ {xs m Q X}, e.eff xs m Q X → Env.ofTable tbl e.name e.as e.rs xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | _ :: _, e, hnd, hm, _, _, _, _, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
    · refine Or.inr ⟨?_, ofTable_enter_ni7 hnd.2 hrest h⟩
      intro ⟨heq, _, _⟩; exact hnd.1 (heq ▸ List.mem_map_of_mem hrest)

/-- Concrete `0`-hypothesis non-nested fast-path witness on real compiled `lkReplaceIfNestedSpec`
(`lkIndNestedPreK 8 ni7ExtEnv nvExBotPsi nvExRo`) and `ni7MemCore`: for tagged scalar `7#64`
(`lkBox 3#64`, `lkObjTagSpec` yields `3#32 ≠ 5#32`), `is_nested_inductive_app` immediately exits
`(true, false, 0#64, 0#32)` and `replace_if_nested` returns `(true, false, 0#64, 0#32)` with
`m' = ni7MemCore`, never touching the auxiliary nested-inductive creation path. -/
theorem ni7_nonNested_fastPath_witness :
    lkReplaceIfNestedSpec (lkIndNestedPreK 8 ni7ExtEnv nvExBotPsi nvExRo)
      (nvRtAddr, 0x20000#64, 0#64, 0#64, 7#64, ()) ni7MemCore
      (fun (okR, hasR, vR, errR, ()) m' =>
        okR = true ∧ hasR = false ∧ vR = 0#64 ∧ errR = 0#32 ∧ m' = ni7MemCore)
      (fun _ _ _ _ => False) := by
  dsimp only [lkReplaceIfNestedSpec]
  refine ⟨fun r m' => r = (true, false, 0#64, 0#32, ()) ∧ m' = ni7MemCore,
    lkIndNestedPre8_enter_isNestedApp ?_, ?_⟩
  · dsimp only [lkIsNestedInductiveAppSpec]
    refine ⟨fun r m' => r = (3#32, ()) ∧ m' = ni7MemCore, ?_, ?_⟩
    · have hni6 : "lk_obj_tag" ∉ ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 6).map
          (·.fn.name) := by
        rw [lkIndNestedAllSteps_take_names_i7]
        exact list_not_mem_ni7 (by decide)
      have hniN : "lk_obj_tag" ∉ Env.InductiveNested.lkIndNested_fns.map Fn.name :=
        list_not_mem_ni7 (by decide)
      have hMemTag : ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩ ∈
          Core.FullCert.lkCoreFullCertSpecs := by
        dsimp only [Core.FullCert.lkCoreFullCertSpecs]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ ?_)))
        dsimp only [Core.Cert.lkCoreCertSpecs]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_of_getElem? (i := 4) rfl))))
      have hNd : (Core.FullCert.lkCoreFullCertSpecs.map (·.name)).Nodup :=
        nodup_of_checkAcyclicTrie Core.FullCert.lkCoreFullCertMod_checkAcyclicTrie (by
          have h := congrArg (List.map Prod.fst) Core.FullCert.lkCoreFullCertSpecs_sigs
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
      dsimp only [lkIndNestedPreK]
      rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_obj_tag" [i64] [i32] hni6]
      refine ⟨fun r m' => r = (3#32, ()) ∧ m' = ni7MemCore,
        ⟨hniN, Or.inl (Or.inl (ofTable_enter_ni7 hNd hMemTag ?_))⟩, fun _ _ hx => hx⟩
      dsimp only [SpecEntry.eff]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [lkObjTagSpec]
      have hsc : isTaggedScalar 7#64 = true := by decide
      rw [ite_eq_left hsc]; exact ⟨by decide, rfl⟩
    · rintro ⟨t0, ⟨⟩⟩ m1 ⟨ht0, hm1⟩; cases ht0; subst m1
      have hne : (3#32 : BitVec 32) ≠ 5#32 := by decide
      rw [ite_eq_left hne]; exact ⟨rfl, rfl⟩
  · rintro ⟨okI, hasI, vI, errI, ⟨⟩⟩ m1 ⟨hres, hm1⟩; cases hres; subst hm1
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Concrete `0`-Hypothesis (`isForall = false`) Compile-Time `#eval`-Verified Capstone
(`ni7_indNestedInner7_zero_hyp_witness`)**:
simultaneously witnesses:
1. `kissat_all6_phase1NonNested`: ALL `6` `bs_kissat` inductives (`False`, `Nat`, `String`,
   `UInt64`, `ByteArray`, `Eq`) plus `NativeBinWp` satisfy `lkInductPhase1NonNested = true`,
2. Real `sfOpsDenEnvFramedH (lkConcreteHeapDenExt nvRtAddr)` realization on `1,744`-B `ni7MemCore`,
3. **`LkIndPhase1NestedWrapFaithful`** closed via `lkIndPhase1NestedWrapFaithful_compiled` +
   `ni7Inner7_concrete` on **ALL `6` `bs_kissat` inductives** (`False`, `Nat`, `String`, `UInt64`,
   `ByteArray`, `Eq`) over `ni7ExtEnv` (`MR 76`'s `lkExprCheckStructuralSafeSpec`), exercising the
   concrete `nparams = 2#64 → st = 0#64` path on `lkIndNestedPreK 1` while discharging
   `precheck_leaves` via unmapped `nvDeclAddr + 24#64` and `elim_run_nonempty` via absence of
   `cell64 st nvRtAddr` in `ni7MemCore`,
4. Real `320`-B `sfRegion320_to_nestedState` split AND genuine `sfNestedState320_to_region` merge
   round-trip on `nvMemNested320` (both conjuncts of `ni7_region320_roundtrip_witness`), and
5. Real compiled `lkReplaceIfNestedSpec` non-nested fast-path exit `(true, false, 0#64, 0#32)` on
   `lkIndNestedPreK 8` and `ni7MemCore` (`ni7_nonNested_fastPath_witness`)! -/
theorem ni7_indNestedInner7_zero_hyp_witness :
    (lkInductPhase1NonNested [kissatFalseType] = true ∧
     lkInductPhase1NonNested [kissatNatType] = true ∧
     lkInductPhase1NonNested [kissatStringType] = true ∧
     lkInductPhase1NonNested [kissatUInt64Type] = true ∧
     lkInductPhase1NonNested [kissatByteArrayType] = true ∧
     lkInductPhase1NonNested [kissatEqType] = true ∧
     lkInductPhase1NonNested [kissatNativeBinWpType] = true) ∧
    ni7SfOpsDenEnv ni7MemCore nvEnvAddr {} ∧
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatFalseType] ∧
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatNatType] ∧
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatStringType] ∧
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatUInt64Type] ∧
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatByteArrayType] ∧
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 ni7ExtEnv nvExBotPsi nvExRo)
      ni7Den ni7DenDecl (SfNestedStateOwned ni7Den nvRtAddr nvEnvAddr)
      (SfOwnedIndDecl ni7Den nvRtAddr nvEnvAddr)
      nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr ni7OpsAddr {} [kissatEqType] ∧
    (∃ (v0 v8 v16 v24 v32 v40 v72 v80 v96 v104 v112 v120 : BitVec 64) (v88 v92 : BitVec 32),
      (cell64 0x20000#64 v0 ⋆ cell64 (0x20000#64 + 8#64) v8 ⋆ cell64 (0x20000#64 + 16#64) v16 ⋆
       cell64 (0x20000#64 + 24#64) v24 ⋆ cell64 (0x20000#64 + 32#64) v32 ⋆
       cell64 (0x20000#64 + 40#64) v40 ⋆ region (0x20000#64 + 48#64) 24 ⋆
       cell64 (0x20000#64 + 72#64) v72 ⋆ cell64 (0x20000#64 + 80#64) v80 ⋆
       cell (t := i32) (0x20000#64 + 88#64) v88 ⋆ cell (t := i32) (0x20000#64 + 92#64) v92 ⋆
       cell64 (0x20000#64 + 96#64) v96 ⋆ cell64 (0x20000#64 + 104#64) v104 ⋆
       cell64 (0x20000#64 + 112#64) v112 ⋆ cell64 (0x20000#64 + 120#64) v120 ⋆
       region (0x20000#64 + 128#64) 24 ⋆ region (0x20000#64 + 152#64) 24 ⋆
       region (0x20000#64 + 176#64) 24 ⋆ region (0x20000#64 + 200#64) 24 ⋆
       region (0x20000#64 + 224#64) 24 ⋆ region (0x20000#64 + 248#64) 24 ⋆
       region (0x20000#64 + 272#64) 24 ⋆ region (0x20000#64 + 296#64) 24) nvMemNested320) ∧
    region 0x20000#64 320 nvMemNested320 ∧
    Env.InductiveNestedWp2.lkReplaceIfNestedSpec (lkIndNestedPreK 8 ni7ExtEnv nvExBotPsi nvExRo)
      (nvRtAddr, 0x20000#64, 0#64, 0#64, 7#64, ()) ni7MemCore
      (fun (okR, hasR, vR, errR, ()) m' =>
        okR = true ∧ hasR = false ∧ vR = 0#64 ∧ errR = 0#32 ∧ m' = ni7MemCore)
      (fun _ _ _ _ => False) :=
  ⟨kissat_all6_phase1NonNested,
   ni7_sfOpsDenEnv_memCore,
   lkIndPhase1NestedWrapFaithful_compiled (ni7Inner7_concrete [kissatFalseType]),
   lkIndPhase1NestedWrapFaithful_compiled (ni7Inner7_concrete [kissatNatType]),
   lkIndPhase1NestedWrapFaithful_compiled (ni7Inner7_concrete [kissatStringType]),
   lkIndPhase1NestedWrapFaithful_compiled (ni7Inner7_concrete [kissatUInt64Type]),
   lkIndPhase1NestedWrapFaithful_compiled (ni7Inner7_concrete [kissatByteArrayType]),
   lkIndPhase1NestedWrapFaithful_compiled (ni7Inner7_concrete [kissatEqType]),
   ni7_region320_roundtrip_witness.1,
   ni7_region320_roundtrip_witness.2,
   ni7_nonNested_fastPath_witness⟩

end

/-! ## 5. Compile-Time `0`-Hypothesis (`isForall = false`) & `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``ni7_indNestedInner7_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {info.type}"

#assert_std3 kNm1
#assert_std3 kNm2
#assert_std3 kissatFalseType
#assert_std3 kissatNatType
#assert_std3 kissatStringType
#assert_std3 kissatUInt64Type
#assert_std3 kissatByteArrayType
#assert_std3 kissatEqType
#assert_std3 kissatNativeBinWpType
#assert_std3 kissat_all6_phase1NonNested
#assert_std3 ni7ExtEnv
#assert_std3 ni7Addrs
#assert_std3 ni7OpsAddr
#assert_std3 ni7MemCore
#assert_std3 ni7SfOpsDenEnv
#assert_std3 ni7Den
#assert_std3 ni7DenDecl
#assert_std3 ni7_sfOpsDenEnv_memCore
#assert_std3 ni7ExtEnv_realized_mr76
#assert_std3 ni7Inner7_concrete
#assert_std3 ni7_region320_roundtrip_witness
#assert_std3 ni7_nonNested_fastPath_witness
#assert_std3 ni7_indNestedInner7_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Witness
