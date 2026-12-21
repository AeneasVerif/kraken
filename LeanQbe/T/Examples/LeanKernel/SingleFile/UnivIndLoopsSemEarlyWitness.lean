/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Early Inductive Loops Semantics Witness (`SingleFile/UnivIndLoopsSemEarlyWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
concrete real-`Mem 64` `0`-hyp (`isForall = false` compile-time `#eval`-verified) witness suite
exercising Stage 0 and Early Loop Stages `2`, `3`, and `7`:

1. **Concrete Stage-0 Real-`Mem 64` Witness (`nvSE_stage0_concrete`)**:
   instantiates `SfIndEarlySt0` for `False` (`indSz = 1#64`, `nvSEMemSt0False`) and verifies
   `sfIndStage0_pin_of_st0` pinning `st + 8#64 = nvSEPoolAddr` and `st + 16#64 = nvSEEnvAddr`.
2. **Concrete Stage-2 Real-`Mem 64` Witness (`nvSE_stage2_concrete`)**:
   instantiates `SfIndEarlySt2` for `canonFalseDecl` (`indSz = 1#64`, `nvSEMemSt2False`) AND
   executes `sfIndStage2_checkTypes_lvls_update` (`lkAddIndCheckTypesSpec nvSEStage2Env`,
   synthetic stub `Env`, `0`-iteration `indSz = 0#64`) on `nvSEMemSt2Lvls`, mutating
   `st + 104#64 : 0#64 → 1#64`.
3. **Concrete Stage-3 Real-`Mem 64` Compiled Execution (`nvSE_stage3_concrete`)**:
   executes REAL compiled `sfIndStage3_initProjsEta_frame_step0` +
   `sfIndStage3_initProjsEta_err_sound` on `lkIndPreK 35 nvSEBotEnv nvSEBotPsi nvSERo` (ZERO
   stubs!) on `nvSEMemSt2False` (`indSz = 1#64`, `canonFalseDecl`, `hp = 0#8, he = 0#8` so the
   `is_rec` branch is skipped, dirty bytes `proj[0] = 7#8`, `eta[0] = 9#8`), mutating real
   `Mem 64` (`proj[0] : 7#8 → 0#8`, `eta[0] : 9#8 → 0#8`) directly into `SfIndEarlySt3`!
4. **Concrete Stage-7 Real-`Mem 64` Witness & Compiled Sub-Loops (`nvSE_stage7_concrete`)**:
   instantiates `SfIndEarlySt7` for `canonFalseDecl` on `nvSEMemSt3False` (`ctors_wf`,
   `ctors_nodup`, `ctors_fresh`) AND executes `0`-iteration (`indSz = 0#64`, `axNames = 0#64`
   null-ptr fast-path on `nvSEMemSt7Zero`) `lkAddIndDeclareAxiomsSpec (lkIndPreK 31)`,
   `lkAddIndChkCtorsIndLoop (lkIndPreK 32)` (entering real `lkIndWp4CertSpecs` `lk_env_erase_vec`
   and `lk_ind_objvec_delete` under `nvSEBotEnv`/`nvSEBotPsi`), and `lkAddIndChkCtorsCtorLoop`
   (`cs = 1#64` nil) on real `Mem 64`!
5. **Headline `0`-Hyp Witness (`nv_indLoopsSemEarly_zero_hyp_witness`)**:
   compile-time `#eval`-verified `isForall = false` conjunction combining all four concrete
   witnesses plus `sfIndEarly_bsKissat6_projsEta_agree` across all 6 `bs_kissat` shapes!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7StateNew
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarly
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Architecture-free import guard: zero ISA imports permitted.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemEarlyWitness leaked arch imports: {arch.toList}"

local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)

/-! ## 0. Private Disjoint Real-`Mem 64` Assembly & Kernel Guard Helpers -/

private theorem mem_At_bounds_ew {a k : BitVec 64} {bs : List UInt8}
    (hfit : a.toNat + bs.length < 2 ^ 64) (hk : k ∈ bs.At a) :
    a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + bs.length := by
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs a k).mp hk
  have h1 : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem inter_empty_of_disj_ew {m1 m2 : Mem 64} (hd : ∀ k, k ∈ m1 → k ∉ m2) :
    m1.inter m2 = ∅ := by
  change m1 ∩ m2 = ∅
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_empty]
  by_cases h1 : k ∈ m1
  · simp [hd k h1]
  · simp [Std.ExtHashMap.getElem?_eq_none h1]

private theorem sep_disj_union_ew {m1 m2 : Mem 64} {P1 P2 : Mem 64 → Prop}
    (h1 : P1 m1) (h2 : P2 m2) (hd : ∀ k, k ∈ m1 → k ∉ m2) :
    (P1 ⋆ P2) (m1 ∪ m2) :=
  sep_iff.mpr ⟨m1, m2, rfl, inter_empty_of_disj_ew hd, h1, h2⟩

private theorem mem_union_bounds_ew {m1 m2 : Mem 64} {lo1 hi1 lo2 hi2 lo hi : Nat}
    (h1 : ∀ k ∈ m1, lo1 ≤ k.toNat ∧ k.toNat < hi1)
    (h2 : ∀ k ∈ m2, lo2 ≤ k.toNat ∧ k.toNat < hi2)
    (hl1 : lo ≤ lo1) (hh1 : hi1 ≤ hi) (hl2 : lo ≤ lo2) (hh2 : hi2 ≤ hi) :
    ∀ k ∈ m1 ∪ m2, lo ≤ k.toNat ∧ k.toNat < hi := by
  intro k hk
  rcases Std.ExtHashMap.mem_union_iff.mp hk with hA | hB
  · have := h1 k hA; omega
  · have := h2 k hB; omega

private theorem disj_of_bounds_ew {m1 m2 : Mem 64} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : ∀ k ∈ m1, lo1 ≤ k.toNat ∧ k.toNat < hi1)
    (h2 : ∀ k ∈ m2, lo2 ≤ k.toNat ∧ k.toNat < hi2)
    (hsep : hi1 ≤ lo2 ∨ hi2 ≤ lo1) : ∀ k, k ∈ m1 → k ∉ m2 := by
  intro k hk1 hk2
  have hb1 := h1 k hk1; have hb2 := h2 k hk2; omega

private theorem cell64_at_ew (a v : BitVec 64) : cell64 a v ((scalarToBytes i64 v).At a) := rfl
private theorem cell32_at_ew (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v ((scalarToBytes i32 v).At a) := rfl
private theorem cell8_at_ew (a : BitVec 64) (v : BitVec 8) :
    cell (t := i8) a v ((scalarToBytes i8 v).At a) := rfl

private theorem cell64_bounds_ew (a v : BitVec 64) (hfit : a.toNat + 8 < 2 ^ 64) :
    ∀ k ∈ (scalarToBytes i64 v).At a, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + 8 := by
  intro k hk
  have hb := mem_At_bounds_ew (by rw [scalarToBytes_length]; exact hfit) hk
  rw [scalarToBytes_length] at hb; exact hb

private theorem cell32_bounds_ew (a : BitVec 64) (v : BitVec 32) (hfit : a.toNat + 4 < 2 ^ 64) :
    ∀ k ∈ (scalarToBytes i32 v).At a, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + 4 := by
  intro k hk
  have hb := mem_At_bounds_ew (by rw [scalarToBytes_length]; exact hfit) hk
  rw [scalarToBytes_length] at hb; exact hb

private theorem cell8_bounds_ew (a : BitVec 64) (v : BitVec 8) (hfit : a.toNat + 1 < 2 ^ 64) :
    ∀ k ∈ (scalarToBytes i8 v).At a, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + 1 := by
  intro k hk
  have hb := mem_At_bounds_ew (by rw [scalarToBytes_length]; exact hfit) hk
  rw [scalarToBytes_length] at hb; exact hb

private theorem hni_eraseVec_32_ew :
    (((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).any
      fun g => g.name == "lk_env_erase_vec") = false := by t_kernel_rfl

private theorem hni_eraseVec_own_ew :
    (lkIndOwnNames.any fun n => n == "lk_env_erase_vec") = false := by t_kernel_rfl

private theorem hin_eraseVec_w4_ew :
    (lkIndWp4CertMod.fns.any fun g => g.name == "lk_env_erase_vec") = true := by t_kernel_rfl

private theorem hni_vecDel_32_ew :
    (((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).any
      fun g => g.name == "lk_ind_objvec_delete") = false := by t_kernel_rfl

private theorem hni_vecDel_own_ew :
    (lkIndOwnNames.any fun n => n == "lk_ind_objvec_delete") = false := by t_kernel_rfl

private theorem hin_vecDel_w4_ew :
    (lkIndWp4CertMod.fns.any fun g => g.name == "lk_ind_objvec_delete") = true := by t_kernel_rfl

public section

/-! ## 1. Concrete Addresses, Environments, `False` Metadata & Real-`Mem 64` Heaps -/

/-- Concrete empty `RoState` for early-loop real-`Mem 64` witnesses. -/
@[expose] def nvSERo : RoState where
  addr := fun _ => none
  mem := ∅
  codeAddr := fun _ => none

/-- Bottom `Env` (ZERO external stubs) used for Stage 3 (`lkIndPreK 35`) and Stage 7 (`31`/`32`). -/
@[expose] def nvSEBotEnv : Env := fun _ _ _ _ _ _ _ => False

/-- Bottom indirect-call `Ψ` (ZERO indirect callbacks). -/
@[expose] def nvSEBotPsi : RoState → CodeSpecEnv := fun _ _ _ _ _ _ _ _ => False

/-- Concrete `rt` address. -/
@[expose] def nvSERtAddr : BitVec 64 := 0x10000#64
/-- Concrete `pool` address. -/
@[expose] def nvSEPoolAddr : BitVec 64 := 0x20000#64
/-- Concrete `envPtr` address. -/
@[expose] def nvSEEnvAddr : BitVec 64 := 0x21000#64
/-- Concrete `opsPtr` address. -/
@[expose] def nvSEOpsAddr : BitVec 64 := 0x22000#64
/-- Concrete `LkIndState` base address (`0x30000..0x30120`). -/
@[expose] def nvSEStAddr : BitVec 64 := 0x30000#64
/-- Concrete `ind_types.data` array base address. -/
@[expose] def nvSEIndDAddr : BitVec 64 := 0x40000#64
/-- Concrete `LkIndType` pointer for `False`. -/
@[expose] def nvSEItAddr : BitVec 64 := 0x41000#64
/-- Concrete `nindices` array base address. -/
@[expose] def nvSENindAddr : BitVec 64 := 0x42000#64
/-- Concrete `m_has_projs` byte-array base address. -/
@[expose] def nvSEProjAddr : BitVec 64 := 0x43000#64
/-- Concrete `m_has_eta` byte-array base address. -/
@[expose] def nvSEEtaAddr : BitVec 64 := 0x44000#64

/-- Concrete `LkHeapDen` pinning `nvSEEnvAddr` and `lpsP = 1#64` (nil). -/
@[expose] def nvSEDen : LkHeapDen :=
  { denName := fun _ _ _ => True
    denLps := fun _ lp _ => lp = 1#64
    denExpr := fun _ _ _ => True
    denVExpr := fun _ _ _ => True
    denLctx := fun _ _ _ => True
    denEnv := fun _ ep _ => ep = nvSEEnvAddr }

/-- Concrete empty `LkEnv`. -/
@[expose] def nvSEEmptyEnv : LkEnv :=
  { constants := [], quotInit := false, trustLevel := 0 }

/-- Concrete `LkInductiveType` for `False : Prop` (`0` constructors). -/
@[expose] def nvSEFalseType : LkInductiveType :=
  { name := .str .anonymous "False".toUTF8.toList, type := .sort .zero, ctors := []
  , isImpredicative := true }

/-- Synthetic `Env` for Stage-2 `lvls_update` (`0`-iteration) witness returning `1#64` from
`"lk_level_lparams_to_levels"` and no-op for `"lk_dec"` without mutating memory. -/
@[expose] def nvSEStage2Env : Env :=
  fun f _ bs _ m Q _ =>
    match bs with
    | [.bits 64] => if f = "lk_level_lparams_to_levels" then Q (1#64, ()) m else False
    | [.bits 32] => if f = "lk_dec" then Q (0#32, ()) m else False
    | _ => False

/-- Concrete Stage-0 real `Mem 64` for `False` (`indSz = 1#64`, zero-initialized scratch arrays). -/
@[expose] def nvSEMemSt0False : Mem 64 :=
  (scalarToBytes i64 nvSERtAddr).At nvSEStAddr ∪
  (scalarToBytes i64 nvSEPoolAddr).At (nvSEStAddr + 8#64) ∪
  (scalarToBytes i64 nvSEEnvAddr).At (nvSEStAddr + 16#64) ∪
  (scalarToBytes i64 nvSEOpsAddr).At (nvSEStAddr + 24#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 32#64) ∪
  (scalarToBytes i64 0#64).At (nvSEStAddr + 40#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 72#64) ∪
  (scalarToBytes i64 0#64).At (nvSEStAddr + 80#64) ∪
  (scalarToBytes i64 nvSENindAddr).At (nvSEStAddr + 144#64) ∪
  (scalarToBytes i64 nvSEIndDAddr).At (nvSEStAddr + 168#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 176#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 184#64) ∪
  (scalarToBytes i64 nvSEProjAddr).At (nvSEStAddr + 272#64) ∪
  (scalarToBytes i64 nvSEEtaAddr).At (nvSEStAddr + 280#64) ∪
  (scalarToBytes i64 nvSEItAddr).At nvSEIndDAddr ∪
  (scalarToBytes i64 0#64).At nvSENindAddr ∪
  (scalarToBytes i8 0#8).At nvSEProjAddr ∪
  (scalarToBytes i8 0#8).At nvSEEtaAddr

/-- Concrete Stage-2 `lvls_update` real `Mem 64` (`st + 72 = 1#64`, `st + 104 = 0#64`,
`st + 176 = 0#64`) testing `sfIndStage2_checkTypes_lvls_update` (`st + 104 : 0#64 → 1#64`). -/
@[expose] def nvSEMemSt2Lvls : Mem 64 :=
  (scalarToBytes i64 1#64).At (nvSEStAddr + 72#64) ∪
  (scalarToBytes i64 0#64).At (nvSEStAddr + 104#64) ∪
  (scalarToBytes i64 0#64).At (nvSEStAddr + 176#64)

/-- Concrete Stage-2/3 real `Mem 64` for `canonFalseDecl` (`indSz = 1#64`, `isImpred = 1#32`,
`hasLE = 1#32`, `hp = 0#8`, `he = 0#8`, dirty pre-Stage-3 bytes `proj[0] = 7#8, eta[0] = 9#8`). -/
@[expose] def nvSEMemSt2False : Mem 64 :=
  (scalarToBytes i64 nvSERtAddr).At nvSEStAddr ∪
  (scalarToBytes i64 nvSEPoolAddr).At (nvSEStAddr + 8#64) ∪
  (scalarToBytes i64 nvSEEnvAddr).At (nvSEStAddr + 16#64) ∪
  (scalarToBytes i64 nvSEOpsAddr).At (nvSEStAddr + 24#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 72#64) ∪
  (scalarToBytes i64 0#64).At (nvSEStAddr + 80#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 104#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 112#64) ∪
  (scalarToBytes i32 0#32).At (nvSEStAddr + 120#64) ∪
  (scalarToBytes i64 nvSENindAddr).At (nvSEStAddr + 144#64) ∪
  (scalarToBytes i64 nvSEIndDAddr).At (nvSEStAddr + 168#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 176#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 184#64) ∪
  (scalarToBytes i32 1#32).At (nvSEStAddr + 264#64) ∪
  (scalarToBytes i32 1#32).At (nvSEStAddr + 268#64) ∪
  (scalarToBytes i64 nvSEProjAddr).At (nvSEStAddr + 272#64) ∪
  (scalarToBytes i64 nvSEEtaAddr).At (nvSEStAddr + 280#64) ∪
  (scalarToBytes i64 nvSEItAddr).At nvSEIndDAddr ∪
  (scalarToBytes i8 0#8).At (nvSEItAddr + 34#64) ∪
  (scalarToBytes i8 0#8).At (nvSEItAddr + 35#64) ∪
  (scalarToBytes i64 0#64).At nvSENindAddr ∪
  (scalarToBytes i8 7#8).At nvSEProjAddr ∪
  (scalarToBytes i8 9#8).At nvSEEtaAddr

/-- Concrete post-Stage-3 / Stage-7 real `Mem 64` for `canonFalseDecl` (`proj[0] = 0#8`,
`eta[0] = 0#8`). -/
@[expose] def nvSEMemSt3False : Mem 64 :=
  (scalarToBytes i64 nvSERtAddr).At nvSEStAddr ∪
  (scalarToBytes i64 nvSEPoolAddr).At (nvSEStAddr + 8#64) ∪
  (scalarToBytes i64 nvSEEnvAddr).At (nvSEStAddr + 16#64) ∪
  (scalarToBytes i64 nvSEOpsAddr).At (nvSEStAddr + 24#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 72#64) ∪
  (scalarToBytes i64 0#64).At (nvSEStAddr + 80#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 104#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 112#64) ∪
  (scalarToBytes i32 0#32).At (nvSEStAddr + 120#64) ∪
  (scalarToBytes i64 nvSENindAddr).At (nvSEStAddr + 144#64) ∪
  (scalarToBytes i64 nvSEIndDAddr).At (nvSEStAddr + 168#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 176#64) ∪
  (scalarToBytes i64 1#64).At (nvSEStAddr + 184#64) ∪
  (scalarToBytes i32 1#32).At (nvSEStAddr + 264#64) ∪
  (scalarToBytes i32 1#32).At (nvSEStAddr + 268#64) ∪
  (scalarToBytes i64 nvSEProjAddr).At (nvSEStAddr + 272#64) ∪
  (scalarToBytes i64 nvSEEtaAddr).At (nvSEStAddr + 280#64) ∪
  (scalarToBytes i64 nvSEItAddr).At nvSEIndDAddr ∪
  (scalarToBytes i8 0#8).At (nvSEItAddr + 34#64) ∪
  (scalarToBytes i8 0#8).At (nvSEItAddr + 35#64) ∪
  (scalarToBytes i64 0#64).At nvSENindAddr ∪
  (scalarToBytes i8 0#8).At nvSEProjAddr ∪
  (scalarToBytes i8 0#8).At nvSEEtaAddr

/-- Concrete real `Mem 64` (`st + 176 = 0#64`) for Stage-7 `0`-iteration compiled sub-loop
execution (`lkAddIndDeclareAxiomsSpec (lkIndPreK 31)` and
`lkAddIndChkCtorsIndLoop (lkIndPreK 32)` under `nvSEBotEnv`/`nvSEBotPsi`). -/
@[expose] def nvSEMemSt7Zero : Mem 64 :=
  (scalarToBytes i64 0#64).At (nvSEStAddr + 176#64)

end

/-! ## 2. Private Disjoint-Memory Separation Proofs & Stage-2 Snapshot Helpers -/

private def nvSESt2Snap_def : SfIndEarlyStage2Snap :=
  { lpsP := 1#64, npRaw := 1#64, lvls := 1#64, resLvl := 1#64
  , isNotZ := 0#32, isImpred := 1#32, hasLE := 1#32
  , indData := nvSEIndDAddr, indSz := 1#64, indCap := 1#64
  , nindP := nvSENindAddr, projP := nvSEProjAddr, etaP := nvSEEtaAddr
  , itPtrs := [nvSEItAddr] }

private def nvSESt2Static : Mem 64 → Prop :=
  sfIndStateNewPinMem nvSEStAddr nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr 1#64 0#64 ⋆
  cell64 (nvSEStAddr + 104#64) 1#64 ⋆
  cell64 (nvSEStAddr + 112#64) 1#64 ⋆
  cell (t := i32) (nvSEStAddr + 120#64) 0#32 ⋆
  cell64 (nvSEStAddr + 144#64) nvSENindAddr ⋆
  lkIndObjVecMem (nvSEStAddr + 168#64) nvSEIndDAddr 1#64 1#64 ⋆
  cell (t := i32) (nvSEStAddr + 264#64) 1#32 ⋆
  cell (t := i32) (nvSEStAddr + 268#64) 1#32 ⋆
  cell64 nvSEIndDAddr nvSEItAddr ⋆
  cell (t := i8) (nvSEItAddr + 34#64) 0#8 ⋆
  cell (t := i8) (nvSEItAddr + 35#64) 0#8 ⋆
  cell64 nvSENindAddr 0#64

private theorem nvSE_stage2Inv_of_static {m : Mem 64} {R : Mem 64 → Prop}
    (hm : (cell64 (nvSEStAddr + 272#64) nvSEProjAddr ⋆ cell64 (nvSEStAddr + 280#64) nvSEEtaAddr ⋆
      nvSESt2Static ⋆ R) m) :
    SfIndEarlyStage2Inv nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr
      nvSEOpsAddr nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl nvSESt2Snap_def m := by
  have hUnbox : lkUnbox 1#64 = 0#64 := by decide
  refine
    { lvls_ne := by decide
    , pin_mem := ⟨_, by dsimp only [nvSESt2Snap_def, nvSESt2Static] at hm ⊢; rw [hUnbox]; fperm hm⟩
    , lvls_mem := ⟨_, by dsimp only [nvSESt2Snap_def, nvSESt2Static] at hm ⊢; fperm hm⟩
    , sort_flags_mem := ⟨_, by dsimp only [nvSESt2Snap_def, nvSESt2Static] at hm ⊢; fperm hm⟩
    , indVec_mem := ⟨_, by dsimp only [nvSESt2Snap_def, nvSESt2Static] at hm ⊢; fperm hm⟩
    , arrays_mem := ⟨_, by dsimp only [nvSESt2Snap_def, nvSESt2Static] at hm ⊢; fperm hm⟩
    , lps_nodup := List.nodup_nil
    , nonempty := by simp [canonFalseDecl]
    , uvars_eq := rfl
    , nparams_eq := rfl
    , np_eq := by decide
    , types_len := rfl
    , indSz_eq := rfl
    , itPtrs_len := rfl
    , indSz_fit := by decide
    , level_wf := trivial
    , params_wf := VTelescopeWF.nil
    , indices_wf := fun it hit => by
        simp only [canonFalseDecl, List.mem_singleton] at hit
        subst hit; exact VTelescopeWF.nil
    , isNotZ_sound := fun h => False.elim (h rfl)
    , isImpred_sound := fun _ _ => rfl
    , ind_rec_fresh := fun _ _ => ⟨rfl, rfl⟩
    , nind_exact := fun d vIt hget => by
        cases d with
        | zero =>
          simp only [canonFalseDecl, List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          exact ⟨_, by dsimp only [nvSESt2Snap_def, nvSESt2Static] at hm ⊢; simpa using
            (by fperm hm : (cell64 nvSENindAddr 0#64 ⋆ _) m)⟩
        | succ d' => simp [canonFalseDecl] at hget
    , den_env := rfl }

private theorem nvSEMemSt0False_sep :
    (sfIndStateNewPinMem nvSEStAddr nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr 1#64 0#64 ⋆
     lkNameGenMem (nvSEStAddr + 32#64) 1#64 0#64 ⋆
     cell64 (nvSEStAddr + 144#64) nvSENindAddr ⋆
     lkIndObjVecMem (nvSEStAddr + 168#64) nvSEIndDAddr 1#64 1#64 ⋆
     cell64 (nvSEStAddr + 272#64) nvSEProjAddr ⋆
     cell64 (nvSEStAddr + 280#64) nvSEEtaAddr ⋆
     cell64 nvSEIndDAddr nvSEItAddr ⋆
     cell64 nvSENindAddr 0#64 ⋆
     cell (t := i8) nvSEProjAddr 0#8 ⋆
     cell (t := i8) nvSEEtaAddr 0#8) nvSEMemSt0False := by
  have b1 : nvSEStAddr.toNat ≤ nvSEStAddr.toNat + 8 ∧
      ∀ k ∈ (scalarToBytes i64 nvSERtAddr).At nvSEStAddr,
        nvSEStAddr.toNat ≤ k.toNat ∧ k.toNat < nvSEStAddr.toNat + 8 :=
    ⟨by decide, cell64_bounds_ew nvSEStAddr nvSERtAddr (by decide)⟩
  have h1 := cell64_at_ew nvSEStAddr nvSERtAddr
  have step64 : ∀ {m : Mem 64} {P : Mem 64 → Prop} {lo hi : Nat} (a v : BitVec 64),
      P m → (lo ≤ hi ∧ ∀ k ∈ m, lo ≤ k.toNat ∧ k.toNat < hi) →
      a.toNat + 8 < 2 ^ 64 → hi ≤ a.toNat →
      (P ⋆ cell64 a v) (m ∪ (scalarToBytes i64 v).At a) ∧
      (lo ≤ a.toNat + 8 ∧
        ∀ k ∈ m ∪ (scalarToBytes i64 v).At a, lo ≤ k.toNat ∧ k.toNat < a.toNat + 8) :=
    fun a v hP ⟨hlo, hB⟩ hfit hle =>
      ⟨sep_disj_union_ew hP (cell64_at_ew a v)
        (disj_of_bounds_ew hB (cell64_bounds_ew a v hfit) (Or.inl hle)),
       ⟨by omega, mem_union_bounds_ew hB (cell64_bounds_ew a v hfit)
        (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _)⟩⟩
  have step8 : ∀ {m : Mem 64} {P : Mem 64 → Prop} {lo hi : Nat} (a : BitVec 64) (v : BitVec 8),
      P m → (lo ≤ hi ∧ ∀ k ∈ m, lo ≤ k.toNat ∧ k.toNat < hi) →
      a.toNat + 1 < 2 ^ 64 → hi ≤ a.toNat →
      (P ⋆ cell (t := i8) a v) (m ∪ (scalarToBytes i8 v).At a) ∧
      (lo ≤ a.toNat + 1 ∧
        ∀ k ∈ m ∪ (scalarToBytes i8 v).At a, lo ≤ k.toNat ∧ k.toNat < a.toNat + 1) :=
    fun a v hP ⟨hlo, hB⟩ hfit hle =>
      ⟨sep_disj_union_ew hP (cell8_at_ew a v)
        (disj_of_bounds_ew hB (cell8_bounds_ew a v hfit) (Or.inl hle)),
       ⟨by omega, mem_union_bounds_ew hB (cell8_bounds_ew a v hfit)
        (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _)⟩⟩
  obtain ⟨h2, b2⟩ := step64 (nvSEStAddr + 8#64) nvSEPoolAddr h1 b1 (by decide) (by decide)
  obtain ⟨h3, b3⟩ := step64 (nvSEStAddr + 16#64) nvSEEnvAddr h2 b2 (by decide) (by decide)
  obtain ⟨h4, b4⟩ := step64 (nvSEStAddr + 24#64) nvSEOpsAddr h3 b3 (by decide) (by decide)
  obtain ⟨h5, b5⟩ := step64 (nvSEStAddr + 32#64) 1#64 h4 b4 (by decide) (by decide)
  obtain ⟨h6, b6⟩ := step64 (nvSEStAddr + 40#64) 0#64 h5 b5 (by decide) (by decide)
  obtain ⟨h7, b7⟩ := step64 (nvSEStAddr + 72#64) 1#64 h6 b6 (by decide) (by decide)
  obtain ⟨h8, b8⟩ := step64 (nvSEStAddr + 80#64) 0#64 h7 b7 (by decide) (by decide)
  obtain ⟨h9, b9⟩ := step64 (nvSEStAddr + 144#64) nvSENindAddr h8 b8 (by decide) (by decide)
  obtain ⟨h10, b10⟩ := step64 (nvSEStAddr + 168#64) nvSEIndDAddr h9 b9 (by decide) (by decide)
  obtain ⟨h11, b11⟩ := step64 (nvSEStAddr + 176#64) 1#64 h10 b10 (by decide) (by decide)
  obtain ⟨h12, b12⟩ := step64 (nvSEStAddr + 184#64) 1#64 h11 b11 (by decide) (by decide)
  obtain ⟨h13, b13⟩ := step64 (nvSEStAddr + 272#64) nvSEProjAddr h12 b12 (by decide) (by decide)
  obtain ⟨h14, b14⟩ := step64 (nvSEStAddr + 280#64) nvSEEtaAddr h13 b13 (by decide) (by decide)
  obtain ⟨h15, b15⟩ := step64 nvSEIndDAddr nvSEItAddr h14 b14 (by decide) (by decide)
  obtain ⟨h16, b16⟩ := step64 nvSENindAddr 0#64 h15 b15 (by decide) (by decide)
  obtain ⟨h17, b17⟩ := step8 nvSEProjAddr 0#8 h16 b16 (by decide) (by decide)
  obtain ⟨h18, _⟩ := step8 nvSEEtaAddr 0#8 h17 b17 (by decide) (by decide)
  have h40 : nvSEStAddr + 32#64 + 8#64 = nvSEStAddr + 40#64 := by decide
  have h176 : nvSEStAddr + 168#64 + 8#64 = nvSEStAddr + 176#64 := by decide
  have h184 : nvSEStAddr + 168#64 + 16#64 = nvSEStAddr + 184#64 := by decide
  dsimp only [nvSEMemSt0False, sfIndStateNewPinMem, lkNameGenMem, lkIndObjVecMem]
  rw [h40, h176, h184]; fperm h18

private theorem nvSEMemSt2Lvls_sep :
    (cell64 (nvSEStAddr + 72#64) 1#64 ⋆ cell64 (nvSEStAddr + 104#64) 0#64 ⋆
      cell64 (nvSEStAddr + 176#64) 0#64) nvSEMemSt2Lvls := by
  have b1 := cell64_bounds_ew (nvSEStAddr + 72#64) 1#64 (by decide)
  have h1 := cell64_at_ew (nvSEStAddr + 72#64) 1#64
  have h2 := sep_disj_union_ew h1 (cell64_at_ew (nvSEStAddr + 104#64) 0#64)
    (disj_of_bounds_ew b1 (cell64_bounds_ew _ _ (by decide)) (Or.inl (by decide)))
  have b2 := mem_union_bounds_ew b1 (cell64_bounds_ew (nvSEStAddr + 104#64) 0#64 (by decide))
    (lo := 0x30048) (hi := 0x30070) (by decide) (by decide) (by decide) (by decide)
  have h3 := sep_disj_union_ew h2 (cell64_at_ew (nvSEStAddr + 176#64) 0#64)
    (disj_of_bounds_ew b2 (cell64_bounds_ew _ _ (by decide)) (Or.inl (by decide)))
  dsimp only [nvSEMemSt2Lvls]; fperm h3

private theorem nvSEMemSt23_sep (bp be : BitVec 8) :
    (cell64 (nvSEStAddr + 272#64) nvSEProjAddr ⋆ cell64 (nvSEStAddr + 280#64) nvSEEtaAddr ⋆
      lkU8Cells nvSEProjAddr 0 [bp] ⋆ lkU8Cells nvSEEtaAddr 0 [be] ⋆ nvSESt2Static)
      ((scalarToBytes i64 nvSERtAddr).At nvSEStAddr ∪
       (scalarToBytes i64 nvSEPoolAddr).At (nvSEStAddr + 8#64) ∪
       (scalarToBytes i64 nvSEEnvAddr).At (nvSEStAddr + 16#64) ∪
       (scalarToBytes i64 nvSEOpsAddr).At (nvSEStAddr + 24#64) ∪
       (scalarToBytes i64 1#64).At (nvSEStAddr + 72#64) ∪
       (scalarToBytes i64 0#64).At (nvSEStAddr + 80#64) ∪
       (scalarToBytes i64 1#64).At (nvSEStAddr + 104#64) ∪
       (scalarToBytes i64 1#64).At (nvSEStAddr + 112#64) ∪
       (scalarToBytes i32 0#32).At (nvSEStAddr + 120#64) ∪
       (scalarToBytes i64 nvSENindAddr).At (nvSEStAddr + 144#64) ∪
       (scalarToBytes i64 nvSEIndDAddr).At (nvSEStAddr + 168#64) ∪
       (scalarToBytes i64 1#64).At (nvSEStAddr + 176#64) ∪
       (scalarToBytes i64 1#64).At (nvSEStAddr + 184#64) ∪
       (scalarToBytes i32 1#32).At (nvSEStAddr + 264#64) ∪
       (scalarToBytes i32 1#32).At (nvSEStAddr + 268#64) ∪
       (scalarToBytes i64 nvSEProjAddr).At (nvSEStAddr + 272#64) ∪
       (scalarToBytes i64 nvSEEtaAddr).At (nvSEStAddr + 280#64) ∪
       (scalarToBytes i64 nvSEItAddr).At nvSEIndDAddr ∪
       (scalarToBytes i8 0#8).At (nvSEItAddr + 34#64) ∪
       (scalarToBytes i8 0#8).At (nvSEItAddr + 35#64) ∪
       (scalarToBytes i64 0#64).At nvSENindAddr ∪
       (scalarToBytes i8 bp).At nvSEProjAddr ∪
       (scalarToBytes i8 be).At nvSEEtaAddr) := by
  have b1 : nvSEStAddr.toNat ≤ nvSEStAddr.toNat + 8 ∧
      ∀ k ∈ (scalarToBytes i64 nvSERtAddr).At nvSEStAddr,
        nvSEStAddr.toNat ≤ k.toNat ∧ k.toNat < nvSEStAddr.toNat + 8 :=
    ⟨by decide, cell64_bounds_ew nvSEStAddr nvSERtAddr (by decide)⟩
  have h1 := cell64_at_ew nvSEStAddr nvSERtAddr
  have step64 : ∀ {m : Mem 64} {P : Mem 64 → Prop} {lo hi : Nat} (a v : BitVec 64),
      P m → (lo ≤ hi ∧ ∀ k ∈ m, lo ≤ k.toNat ∧ k.toNat < hi) →
      a.toNat + 8 < 2 ^ 64 → hi ≤ a.toNat →
      (P ⋆ cell64 a v) (m ∪ (scalarToBytes i64 v).At a) ∧
      (lo ≤ a.toNat + 8 ∧
        ∀ k ∈ m ∪ (scalarToBytes i64 v).At a, lo ≤ k.toNat ∧ k.toNat < a.toNat + 8) :=
    fun a v hP ⟨hlo, hB⟩ hfit hle =>
      ⟨sep_disj_union_ew hP (cell64_at_ew a v)
        (disj_of_bounds_ew hB (cell64_bounds_ew a v hfit) (Or.inl hle)),
       ⟨by omega, mem_union_bounds_ew hB (cell64_bounds_ew a v hfit)
        (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _)⟩⟩
  have step32 : ∀ {m : Mem 64} {P : Mem 64 → Prop} {lo hi : Nat} (a : BitVec 64) (v : BitVec 32),
      P m → (lo ≤ hi ∧ ∀ k ∈ m, lo ≤ k.toNat ∧ k.toNat < hi) →
      a.toNat + 4 < 2 ^ 64 → hi ≤ a.toNat →
      (P ⋆ cell (t := i32) a v) (m ∪ (scalarToBytes i32 v).At a) ∧
      (lo ≤ a.toNat + 4 ∧
        ∀ k ∈ m ∪ (scalarToBytes i32 v).At a, lo ≤ k.toNat ∧ k.toNat < a.toNat + 4) :=
    fun a v hP ⟨hlo, hB⟩ hfit hle =>
      ⟨sep_disj_union_ew hP (cell32_at_ew a v)
        (disj_of_bounds_ew hB (cell32_bounds_ew a v hfit) (Or.inl hle)),
       ⟨by omega, mem_union_bounds_ew hB (cell32_bounds_ew a v hfit)
        (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _)⟩⟩
  have step8 : ∀ {m : Mem 64} {P : Mem 64 → Prop} {lo hi : Nat} (a : BitVec 64) (v : BitVec 8),
      P m → (lo ≤ hi ∧ ∀ k ∈ m, lo ≤ k.toNat ∧ k.toNat < hi) →
      a.toNat + 1 < 2 ^ 64 → hi ≤ a.toNat →
      (P ⋆ cell (t := i8) a v) (m ∪ (scalarToBytes i8 v).At a) ∧
      (lo ≤ a.toNat + 1 ∧
        ∀ k ∈ m ∪ (scalarToBytes i8 v).At a, lo ≤ k.toNat ∧ k.toNat < a.toNat + 1) :=
    fun a v hP ⟨hlo, hB⟩ hfit hle =>
      ⟨sep_disj_union_ew hP (cell8_at_ew a v)
        (disj_of_bounds_ew hB (cell8_bounds_ew a v hfit) (Or.inl hle)),
       ⟨by omega, mem_union_bounds_ew hB (cell8_bounds_ew a v hfit)
        (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _)⟩⟩
  obtain ⟨h2, b2⟩ := step64 (nvSEStAddr + 8#64) nvSEPoolAddr h1 b1 (by decide) (by decide)
  obtain ⟨h3, b3⟩ := step64 (nvSEStAddr + 16#64) nvSEEnvAddr h2 b2 (by decide) (by decide)
  obtain ⟨h4, b4⟩ := step64 (nvSEStAddr + 24#64) nvSEOpsAddr h3 b3 (by decide) (by decide)
  obtain ⟨h5, b5⟩ := step64 (nvSEStAddr + 72#64) 1#64 h4 b4 (by decide) (by decide)
  obtain ⟨h6, b6⟩ := step64 (nvSEStAddr + 80#64) 0#64 h5 b5 (by decide) (by decide)
  obtain ⟨h7, b7⟩ := step64 (nvSEStAddr + 104#64) 1#64 h6 b6 (by decide) (by decide)
  obtain ⟨h8, b8⟩ := step64 (nvSEStAddr + 112#64) 1#64 h7 b7 (by decide) (by decide)
  obtain ⟨h9, b9⟩ := step32 (nvSEStAddr + 120#64) 0#32 h8 b8 (by decide) (by decide)
  obtain ⟨h10, b10⟩ := step64 (nvSEStAddr + 144#64) nvSENindAddr h9 b9 (by decide) (by decide)
  obtain ⟨h11, b11⟩ := step64 (nvSEStAddr + 168#64) nvSEIndDAddr h10 b10 (by decide) (by decide)
  obtain ⟨h12, b12⟩ := step64 (nvSEStAddr + 176#64) 1#64 h11 b11 (by decide) (by decide)
  obtain ⟨h13, b13⟩ := step64 (nvSEStAddr + 184#64) 1#64 h12 b12 (by decide) (by decide)
  obtain ⟨h14, b14⟩ := step32 (nvSEStAddr + 264#64) 1#32 h13 b13 (by decide) (by decide)
  obtain ⟨h15, b15⟩ := step32 (nvSEStAddr + 268#64) 1#32 h14 b14 (by decide) (by decide)
  obtain ⟨h16, b16⟩ := step64 (nvSEStAddr + 272#64) nvSEProjAddr h15 b15 (by decide) (by decide)
  obtain ⟨h17, b17⟩ := step64 (nvSEStAddr + 280#64) nvSEEtaAddr h16 b16 (by decide) (by decide)
  obtain ⟨h18, b18⟩ := step64 nvSEIndDAddr nvSEItAddr h17 b17 (by decide) (by decide)
  obtain ⟨h19, b19⟩ := step8 (nvSEItAddr + 34#64) 0#8 h18 b18 (by decide) (by decide)
  obtain ⟨h20, b20⟩ := step8 (nvSEItAddr + 35#64) 0#8 h19 b19 (by decide) (by decide)
  obtain ⟨h21, b21⟩ := step64 nvSENindAddr 0#64 h20 b20 (by decide) (by decide)
  obtain ⟨h22, b22⟩ := step8 nvSEProjAddr bp h21 b21 (by decide) (by decide)
  obtain ⟨h23, _⟩ := step8 nvSEEtaAddr be h22 b22 (by decide) (by decide)
  have h176 : nvSEStAddr + 168#64 + 8#64 = nvSEStAddr + 176#64 := by decide
  have h184 : nvSEStAddr + 168#64 + 16#64 = nvSEStAddr + 184#64 := by decide
  dsimp only [nvSESt2Static, sfIndStateNewPinMem, lkIndObjVecMem, lkU8Cells]
  simp only [BitVec.add_zero]
  rw [h176, h184]; fperm h23

public section

/-! ## 3. Concrete Stage 0, Stage 2, Stage 3 & Stage 7 Real-`Mem 64` Witnesses -/

/-- **Concrete Real-`Mem 64` Stage-0 Witness (`nvSE_stage0_concrete`)**:
proves `SfIndEarlySt0` for `False` (`indSz = 1#64`) on `nvSEMemSt0False` and discharges the
Stage-0 `pool`/`envPtr` pins via `sfIndStage0_pin_of_st0`! -/
theorem nvSE_stage0_concrete :
    SfIndEarlySt0 nvSEDen nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr
      nvSEStAddr [] 0 [nvSEFalseType] nvSEMemSt0False ∧
    (∀ p R, (cell64 (nvSEStAddr + 8#64) p ⋆ R) nvSEMemSt0False → p = nvSEPoolAddr) ∧
    (∀ e R, (cell64 (nvSEStAddr + 16#64) e ⋆ R) nvSEMemSt0False → e = nvSEEnvAddr) := by
  have hSep := nvSEMemSt0False_sep
  have hUnbox : lkUnbox 1#64 = 0#64 := by decide
  have hSt0 : SfIndEarlySt0 nvSEDen nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr
      nvSEStAddr [] 0 [nvSEFalseType] nvSEMemSt0False :=
    ⟨{ lpsP := 1#64, npRaw := 1#64, ngPfx := 1#64
     , indData := nvSEIndDAddr, indSz := 1#64, indCap := 1#64
     , nindP := nvSENindAddr, projP := nvSEProjAddr, etaP := nvSEEtaAddr
     , itPtrs := [nvSEItAddr] },
     { self_ne := by decide
     , ngPfx_ne := by decide
     , pin_mem := ⟨_, by dsimp only; rw [hUnbox]; fperm hSep⟩
     , ngen_mem := ⟨_, by fperm hSep⟩
     , indVec_mem := ⟨_, by fperm hSep⟩
     , arrays_mem := ⟨_, by fperm hSep⟩
     , itPtrs_len := rfl
     , tys_len := rfl
     , indSz_fit := by decide
     , itPtrs_arr := fun _ =>
         ⟨sfIndStateNewPinMem nvSEStAddr nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr 1#64 0#64 ⋆
          lkNameGenMem (nvSEStAddr + 32#64) 1#64 0#64 ⋆
          cell64 (nvSEStAddr + 144#64) nvSENindAddr ⋆
          lkIndObjVecMem (nvSEStAddr + 168#64) nvSEIndDAddr 1#64 1#64 ⋆
          cell64 (nvSEStAddr + 272#64) nvSEProjAddr ⋆
          cell64 (nvSEStAddr + 280#64) nvSEEtaAddr ⋆
          cell64 nvSENindAddr 0#64 ⋆ cell (t := i8) nvSEProjAddr 0#8 ⋆
          cell (t := i8) nvSEEtaAddr 0#8,
          by dsimp only; simp only [lkU64Array, sep_emp]; fperm hSep⟩
     , zero_arrays := fun _ =>
         ⟨sfIndStateNewPinMem nvSEStAddr nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr 1#64 0#64 ⋆
          lkNameGenMem (nvSEStAddr + 32#64) 1#64 0#64 ⋆
          cell64 (nvSEStAddr + 144#64) nvSENindAddr ⋆
          lkIndObjVecMem (nvSEStAddr + 168#64) nvSEIndDAddr 1#64 1#64 ⋆
          cell64 (nvSEStAddr + 272#64) nvSEProjAddr ⋆
          cell64 (nvSEStAddr + 280#64) nvSEEtaAddr ⋆
          cell64 nvSEIndDAddr nvSEItAddr,
          by
            change (array64 nvSENindAddr [0#64] ⋆ bytes nvSEProjAddr [0] ⋆
              bytes nvSEEtaAddr [0] ⋆ _) nvSEMemSt0False
            have hB0 : bytes nvSEProjAddr [0] = cell (t := i8) nvSEProjAddr 0#8 := rfl
            have hB1 : bytes nvSEEtaAddr [0] = cell (t := i8) nvSEEtaAddr 0#8 := rfl
            simp only [array64, sep_emp]; rw [hB0, hB1]; fperm hSep⟩
     , np_eq := by decide
     , den_env := rfl
     , den_lps := rfl }⟩
  exact ⟨hSt0, sfIndStage0_pin_of_st0 hSt0⟩

/-- **Concrete Real-`Mem 64` Stage-2 Witness (`nvSE_stage2_concrete`)**:
proves `SfIndEarlySt2` for `canonFalseDecl` on `nvSEMemSt2False` AND executes compiled
`sfIndStage2_checkTypes_lvls_update` (`lkAddIndCheckTypesSpec nvSEStage2Env`, synthetic stub
`Env`, `0`-iteration `indSz = 0#64`) on `nvSEMemSt2Lvls`, mutating `st + 104#64 : 0#64 → 1#64`! -/
theorem nvSE_stage2_concrete :
    SfIndEarlySt2 nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr
      nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl nvSEMemSt2False ∧
    lkAddIndCheckTypesSpec nvSEStage2Env (nvSERtAddr, nvSEStAddr, ()) nvSEMemSt2Lvls
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧
        ∃ lvls, lvls ≠ 0#64 ∧
          (cell64 (nvSEStAddr + 104#64) lvls ⋆
            cell64 (nvSEStAddr + 72#64) 1#64 ⋆ cell64 (nvSEStAddr + 176#64) 0#64) m')
      (fun _ _ _ _ => False) := by
  have hSt2 : SfIndEarlySt2 nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr
      nvSEOpsAddr nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl nvSEMemSt2False :=
    ⟨nvSESt2Snap_def, nvSE_stage2Inv_of_static (R := lkU8Cells nvSEProjAddr 0 [7#8] ⋆
      lkU8Cells nvSEEtaAddr 0 [9#8])
      (by have h := nvSEMemSt23_sep 7#8 9#8; dsimp only [nvSEMemSt2False]; fperm h)⟩
  have hSepL := nvSEMemSt2Lvls_sep
  have hSepL' : (cell (t := i64) (nvSEStAddr + 72#64) 1#64 ⋆
      cell (t := i64) (nvSEStAddr + 104#64) 0#64 ⋆
      cell (t := i64) (nvSEStAddr + 176#64) 0#64) nvSEMemSt2Lvls := hSepL
  have hBase : lkAddIndCheckTypesSpec nvSEStage2Env (nvSERtAddr, nvSEStAddr, ()) nvSEMemSt2Lvls
      (fun (ok, err, ()) _ => ok = true ∧ err = 0#32) (fun _ _ _ _ => False) := by
    refine ⟨1#64, _, by fperm hSepL', ?_⟩
    refine ⟨fun (r, ()) m1 => r = 1#64 ∧ m1 = nvSEMemSt2Lvls,
      by simp [nvSEStage2Env], fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_⟩
    subst hr; subst hm1
    dsimp only; rw [ite_eq_right (by decide)]
    refine ⟨0#64, _, by fperm hSepL', ?_⟩
    refine ⟨fun _ m2 => m2 = nvSEMemSt2Lvls, by simp [nvSEStage2Env], fun _ m2 hm2 => ?_⟩
    subst hm2
    refine ⟨0#64, _, by fperm hSepL',
      fun m4 hm4 => ⟨0, 0#64,
        cell64 (nvSEStAddr + 104#64) 1#64 ⋆ cell64 (nvSEStAddr + 72#64) 1#64,
        by change (cell64 (nvSEStAddr + 104#64) 1#64 ⋆ (cell64 (nvSEStAddr + 72#64) 1#64 ⋆
             cell64 (nvSEStAddr + 176#64) 0#64)) m4 at hm4
           fperm hm4,
        by decide, ?_⟩⟩
    refine ⟨fun _ m5 => m5 = m4, by simp [nvSEStage2Env], fun _ m5 hm5 => ⟨rfl, rfl⟩⟩
  have hUpd := sfIndStage2_checkTypes_lvls_update
    (P := cell64 (nvSEStAddr + 72#64) 1#64 ⋆ cell64 (nvSEStAddr + 176#64) 0#64)
    (Q' := fun (ok, err, ()) m' =>
      ok = true ∧ err = 0#32 ∧
      ∃ lvls, lvls ≠ 0#64 ∧
        (cell64 (nvSEStAddr + 104#64) lvls ⋆
          cell64 (nvSEStAddr + 72#64) 1#64 ⋆ cell64 (nvSEStAddr + 176#64) 0#64) m')
    (lps := 1#64) (oldLvls := 0#64)
    ⟨_, by fperm hSepL⟩
    (fun K ⟨K0, hG, hK0⟩ => by
      simp only [nvSEStage2Env, i64, ↓reduceIte] at hG
      refine ⟨fun (r, ()) m1 => r = 1#64 ∧ m1 = nvSEMemSt2Lvls, by simp [nvSEStage2Env],
        fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_⟩
      subst hr; subst hm1
      exact ⟨hK0 (1#64, ()) nvSEMemSt2Lvls hG, fun _ => by fperm hSepL⟩)
    (fun lvls m1 K _ hP ⟨K0, hG, hK0⟩ => by
      simp only [nvSEStage2Env, i32, ↓reduceIte] at hG
      refine ⟨fun _ m2 => m2 = m1, by simp [nvSEStage2Env], fun ⟨r, ⟨⟩⟩ m2 hm2 => ?_⟩
      subst m2; exact ⟨hK0 (0#32, ()) m1 hG, hP⟩)
    (fun lvls m2 n hne hP hL => by
      cases n with
      | zero =>
        rcases hL with ⟨sz, Rs, hmS, hult, K0, hG, hK0⟩
        simp only [nvSEStage2Env, i32, ↓reduceIte] at hG
        refine ⟨sz, Rs, hmS, hult, fun _ m3 => m3 = m2, by simp [nvSEStage2Env],
          fun ⟨_, ⟨⟩⟩ m3 hm3 => ?_⟩
        subst m3
        obtain ⟨h1, h2⟩ := hK0 (0#32, ()) m2 hG
        exact ⟨h1, h2, lvls, hne, by fperm hP⟩
      | succ _ =>
        rcases hL with ⟨sz, Rs, hmS, hult, _⟩
        have hSz0 : sz = 0#64 := sfLoopCell64_agree hmS (by fperm hP)
        subst hSz0; simp at hult)
    (fun _ ⟨ht, _⟩ => by cases ht) hBase
  exact ⟨hSt2, hUpd⟩

/-- **Concrete Real-`Mem 64` Stage-3 Compiled Execution (`nvSE_stage3_concrete`)**:
executes REAL compiled `sfIndStage3_initProjsEta_frame_step0` +
`sfIndStage3_initProjsEta_err_sound` + `sfIndStage3_initProjsEta_mono` on
`lkIndPreK 35 nvSEBotEnv nvSEBotPsi nvSERo` (ZERO stubs!) on `nvSEMemSt2False` (`indSz = 1#64`,
`canonFalseDecl`, dirty bytes `proj[0] = 7#8, eta[0] = 9#8`), mutating real `Mem 64`
(`proj[0] : 7#8 → 0#8`, `eta[0] : 9#8 → 0#8`) directly into `SfIndEarlySt3`! -/
theorem nvSE_stage3_concrete :
    lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 nvSEBotEnv nvSEBotPsi nvSERo)
        "lean__add_inductive_fn__is_rec" ty2 tyExpB)
      (nvSERtAddr, nvSEStAddr, ()) nvSEMemSt2False
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true →
          SfIndEarlySt3 nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr
            nvSEOpsAddr nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl m'))
      (fun _ _ _ _ => False) := by
  let S := Env.InductiveWp5.cSpec (lkIndPreK 35 nvSEBotEnv nvSEBotPsi nvSERo)
    "lean__add_inductive_fn__is_rec" ty2 tyExpB
  have hSep : (cell64 (nvSEStAddr + 272#64) nvSEProjAddr ⋆
      cell64 (nvSEStAddr + 280#64) nvSEEtaAddr ⋆ lkU8Cells nvSEProjAddr 0 [7#8] ⋆
      lkU8Cells nvSEEtaAddr 0 [9#8] ⋆ nvSESt2Static) nvSEMemSt2False := nvSEMemSt23_sep 7#8 9#8
  have hChBase : lkInitProjsEtaChain S nvSERtAddr nvSEStAddr nvSEIndDAddr 1#64 nvSENindAddr
      nvSEProjAddr nvSEEtaAddr 1#32 0 [(nvSEItAddr, 0#64, 7#8, 9#8)] nvSEMemSt2False
      (fun (ok, err, ()) _ => ok = true ∧ err = 0#32) := by
    refine ⟨⟨_, by dsimp only [nvSESt2Static, lkIndObjVecMem, lkU8Cells] at hSep
                   have h176 : nvSEStAddr + 168#64 + 8#64 = nvSEStAddr + 176#64 := by decide
                   rw [h176] at hSep; simp only [BitVec.add_zero] at hSep ⊢; fperm hSep⟩,
      0#8, _, by dsimp only [nvSESt2Static] at hSep; fperm hSep, ?_⟩
    dsimp only; rw [ite_eq_left (by decide)]
    refine ⟨0#8, _, by dsimp only [nvSESt2Static] at hSep; fperm hSep, ?_⟩
    dsimp only; rw [ite_eq_right (by decide)]
    refine ⟨nvSESt2Static,
      by dsimp only [lkU8Cells] at hSep; simp only [BitVec.add_zero, sep_emp] at hSep ⊢; fperm hSep,
      fun m3 hm3 => ?_⟩
    dsimp only [lkInitProjsEtaChain]
    refine ⟨⟨cell64 (nvSEStAddr + 272#64) nvSEProjAddr ⋆
        cell64 (nvSEStAddr + 280#64) nvSEEtaAddr ⋆
        cell (t := i8) (nvSEProjAddr + 0#64) 0#8 ⋆
        cell (t := i8) (nvSEEtaAddr + 0#64) 0#8 ⋆
        sfIndStateNewPinMem nvSEStAddr nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr 1#64 0#64 ⋆
        cell64 (nvSEStAddr + 104#64) 1#64 ⋆ cell64 (nvSEStAddr + 112#64) 1#64 ⋆
        cell (t := i32) (nvSEStAddr + 120#64) 0#32 ⋆
        cell64 (nvSEStAddr + 144#64) nvSENindAddr ⋆
        cell64 (nvSEStAddr + 168#64) nvSEIndDAddr ⋆
        cell64 (nvSEStAddr + 168#64 + 16#64) 1#64 ⋆
        cell (t := i32) (nvSEStAddr + 264#64) 1#32 ⋆
        cell (t := i32) (nvSEStAddr + 268#64) 1#32 ⋆
        cell64 nvSEIndDAddr nvSEItAddr ⋆
        cell (t := i8) (nvSEItAddr + 34#64) 0#8 ⋆
        cell (t := i8) (nvSEItAddr + 35#64) 0#8 ⋆
        cell64 nvSENindAddr 0#64, ?_⟩, rfl, rfl⟩
    dsimp only [nvSESt2Static, lkIndObjVecMem] at hm3
    have h176 : nvSEStAddr + 168#64 + 8#64 = nvSEStAddr + 176#64 := by decide
    rw [h176] at hm3; fperm hm3
  have hFr := sfIndStage3_initProjsEta_frame_step0 (S_isRec := S) (F := nvSESt2Static)
    ⟨_, by dsimp only [nvSESt2Static] at hSep; fperm hSep⟩
    ⟨_, by dsimp only [nvSESt2Static] at hSep; fperm hSep⟩
    (by dsimp only [lkU8Cells] at hSep; simp only [BitVec.add_zero] at hSep; fperm hSep) hChBase
  have hSpec : lkAddIndInitProjsEtaSpec S (nvSERtAddr, nvSEStAddr, ()) nvSEMemSt2False _
      (fun _ _ _ _ => False) :=
    ⟨nvSEIndDAddr, 1#64, nvSENindAddr, nvSEProjAddr, nvSEEtaAddr, 1#32,
      [(nvSEItAddr, 0#64, 7#8, 9#8)], rfl, by decide, hFr⟩
  have hErr := sfIndStage3_initProjsEta_err_sound hSpec
  refine sfIndStage3_initProjsEta_mono (S_isRec := S)
    (fun _ _ _ _ _ _ ⟨Q0, h0, hq0⟩ hq => ⟨Q0, h0, fun r m' h' => hq r m' (hq0 r m' h')⟩) hErr
    fun ⟨_, _, ⟨⟩⟩ m' ⟨⟨⟨h1, h2⟩, hPost⟩, hErrS⟩ => ⟨h1, h2, hErrS, fun ht => ?_⟩
  have hm' := hPost ht
  have hS2' : SfIndEarlyStage2Inv nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr
      nvSEEnvAddr nvSEOpsAddr nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl nvSESt2Snap_def m' :=
    nvSE_stage2Inv_of_static (R := cell (t := i8) nvSEProjAddr 0#8 ⋆ cell (t := i8) nvSEEtaAddr 0#8)
      (by fperm hm')
  refine ⟨{ toSfIndEarlyStage2Snap := nvSESt2Snap_def, projBytes := [0#8], etaBytes := [0#8] },
    { toStage2 := hS2'
    , projBytes_len := rfl
    , etaBytes_len := rfl
    , proj_cells := fun d bp hget => by
        cases d with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          dsimp only [nvSESt2Snap_def]; simp only [BitVec.add_zero]; exact ⟨_, by fperm hm'⟩
        | succ _ => simp at hget
    , eta_cells := fun d be hget => by
        cases d with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          dsimp only [nvSESt2Snap_def]; simp only [BitVec.add_zero]; exact ⟨_, by fperm hm'⟩
        | succ _ => simp at hget
    , projsEta_rows_ok := fun d vIt bp be _ hbp hbe => by
        cases d with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hbp hbe
          subst hbp; subst hbe; unfold lkProjsEtaStepOk; rw [ite_eq_left rfl]; decide
        | succ _ => simp at hbp
    , eta_fields_prop := fun be hbe hne => by
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hbe
        exact False.elim (hne hbe.symm) }⟩

/-- **Concrete Real-`Mem 64` Stage-7 Witness & Compiled Sub-Loops (`nvSE_stage7_concrete`)**:
proves `SfIndEarlySt7` for `canonFalseDecl` on `nvSEMemSt3False` (`ctors_wf`, `ctors_nodup`,
`ctors_fresh`) AND executes `0`-iteration (`indSz = 0#64`, `axNames = 0#64` null-ptr fast-path on
`nvSEMemSt7Zero`) `lkAddIndDeclareAxiomsSpec (lkIndPreK 31)` and
`lkAddIndChkCtorsIndLoop (lkIndPreK 32)` (ZERO stubs: `nvSEBotEnv`/`nvSEBotPsi`, entering real
`lkIndWp4CertSpecs` `lk_env_erase_vec` and `lk_ind_objvec_delete`) plus `lkAddIndChkCtorsCtorLoop`
(`cs = 1#64` nil) on real `Mem 64`! -/
theorem nvSE_stage7_concrete :
    SfIndEarlySt7 nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr
      nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl nvSEMemSt3False ∧
    lkAddIndDeclareAxiomsSpec (lkIndPreK 31 nvSEBotEnv nvSEBotPsi nvSERo)
      (nvSERtAddr, nvSEStAddr, 0#64, ()) nvSEMemSt7Zero
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvSEMemSt7Zero)
      (fun _ _ _ _ => False) ∧
    lkAddIndChkCtorsIndLoop (lkIndPreK 32 nvSEBotEnv nvSEBotPsi nvSERo)
      nvSERtAddr nvSEStAddr nvSEPoolAddr nvSEEnvAddr 0#64
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvSEMemSt7Zero) 1 0#64
      nvSEMemSt7Zero ∧
    lkAddIndChkCtorsCtorLoop (lkIndPreK 32 nvSEBotEnv nvSEBotPsi nvSERo)
      nvSERtAddr nvSEStAddr 0#64 0#64 (fun _ _ => False) (fun m' => m' = nvSEMemSt3False)
      1 1#64 nvSEMemSt3False := by
  have hSep3 : (cell64 (nvSEStAddr + 272#64) nvSEProjAddr ⋆
      cell64 (nvSEStAddr + 280#64) nvSEEtaAddr ⋆ lkU8Cells nvSEProjAddr 0 [0#8] ⋆
      lkU8Cells nvSEEtaAddr 0 [0#8] ⋆ nvSESt2Static) nvSEMemSt3False := nvSEMemSt23_sep 0#8 0#8
  have hSt2 : SfIndEarlyStage2Inv nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr
      nvSEEnvAddr nvSEOpsAddr nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl nvSESt2Snap_def
      nvSEMemSt3False :=
    nvSE_stage2Inv_of_static (R := lkU8Cells nvSEProjAddr 0 [0#8] ⋆ lkU8Cells nvSEEtaAddr 0 [0#8])
      (by fperm hSep3)
  have hSt3 : SfIndEarlyStage3Inv nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr
      nvSEEnvAddr nvSEOpsAddr nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl
      { toSfIndEarlyStage2Snap := nvSESt2Snap_def, projBytes := [0#8], etaBytes := [0#8] }
      nvSEMemSt3False :=
    { toStage2 := hSt2
    , projBytes_len := rfl
    , etaBytes_len := rfl
    , proj_cells := fun d bp hget => by
        cases d with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          dsimp only [nvSESt2Snap_def, lkU8Cells] at hSep3 ⊢
          simp only [BitVec.add_zero] at hSep3 ⊢; exact ⟨_, by fperm hSep3⟩
        | succ _ => simp at hget
    , eta_cells := fun d be hget => by
        cases d with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          dsimp only [nvSESt2Snap_def, lkU8Cells] at hSep3 ⊢
          simp only [BitVec.add_zero] at hSep3 ⊢; exact ⟨_, by fperm hSep3⟩
        | succ _ => simp at hget
    , projsEta_rows_ok := fun d vIt bp be _ hbp hbe => by
        cases d with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hbp hbe
          subst hbp; subst hbe; unfold lkProjsEtaStepOk; rw [ite_eq_left rfl]; decide
        | succ _ => simp at hbp
    , eta_fields_prop := fun be hbe hne => by
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hbe
        exact False.elim (hne hbe.symm) }
  have hSt7 : SfIndEarlySt7 nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr
      nvSEOpsAddr nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl nvSEMemSt3False :=
    ⟨{ toSfIndEarlyStage2Snap := nvSESt2Snap_def, projBytes := [0#8], etaBytes := [0#8] },
     { toStage3 := hSt3
     , ctors_wf := fun it hit c hc => (by
         simp only [canonFalseDecl, List.mem_singleton] at hit; subst hit; cases hc)
     , ctors_nodup := fun it hit => (by
         simp only [canonFalseDecl, List.mem_singleton] at hit; subst hit; exact List.nodup_nil)
     , ctors_fresh := fun it hit c hc => (by
         simp only [canonFalseDecl, List.mem_singleton] at hit; subst hit; cases hc) }⟩
  have hSz0 : (cell64 (nvSEStAddr + 176#64) 0#64 ⋆ emp) nvSEMemSt7Zero := by
    rw [sep_emp]; exact cell64_at_ew (nvSEStAddr + 176#64) 0#64
  have hDeclAx : lkAddIndDeclareAxiomsSpec (lkIndPreK 31 nvSEBotEnv nvSEBotPsi nvSERo)
      (nvSERtAddr, nvSEStAddr, 0#64, ()) nvSEMemSt7Zero
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvSEMemSt7Zero)
      (fun _ _ _ _ => False) :=
    ⟨0, 0#64, emp, hSz0, by decide, rfl, rfl, rfl⟩
  have hIndLoop : lkAddIndChkCtorsIndLoop (lkIndPreK 32 nvSEBotEnv nvSEBotPsi nvSERo)
      nvSERtAddr nvSEStAddr nvSEPoolAddr nvSEEnvAddr 0#64
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvSEMemSt7Zero) 1 0#64
      nvSEMemSt7Zero := by
    refine ⟨0#64, emp, hSz0, ?_⟩
    dsimp only; rw [ite_eq_left (by decide)]
    refine ⟨fun () m1 => m1 = nvSEMemSt7Zero,
      lkIndPreK_enter_w4_loops (k := 32)
        (e := ⟨"lk_env_erase_vec", [i64, i64, i64, i64], [], lkEnvEraseVecSpec, false⟩)
        hni_eraseVec_32_ew hni_eraseVec_own_ew hin_eraseVec_w4_ew
        (by simp [lkIndWp4CertSpecs, lkIndWp4OwnSpecs])
        (by dsimp only [SpecEntry.eff, lkEnvEraseVecSpec]; rw [ite_eq_left (Or.inr rfl)]),
      fun () m1 hm1 => ?_⟩
    subst hm1
    exact ⟨fun () m2 => m2 = nvSEMemSt7Zero,
      lkIndPreK_enter_w4_loops (k := 32)
        (e := ⟨"lk_ind_objvec_delete", [i64, i64], [], lkIndObjVecDeleteSpec, false⟩)
        hni_vecDel_32_ew hni_vecDel_own_ew hin_vecDel_w4_ew
        (by simp [lkIndWp4CertSpecs, lkIndWp4OwnSpecs])
        (by dsimp only [SpecEntry.eff, lkIndObjVecDeleteSpec]; rw [ite_eq_left rfl]),
      fun () m2 hm2 => by subst hm2; exact ⟨rfl, rfl, rfl⟩⟩
  have hCtorLoop : lkAddIndChkCtorsCtorLoop (lkIndPreK 32 nvSEBotEnv nvSEBotPsi nvSERo)
      nvSERtAddr nvSEStAddr 0#64 0#64 (fun _ _ => False) (fun m' => m' = nvSEMemSt3False)
      1 1#64 nvSEMemSt3False := by
    dsimp only [lkAddIndChkCtorsCtorLoop]
    rw [ite_eq_left (Or.inr (by decide))]
  exact ⟨hSt7, hDeclAx, hIndLoop, hCtorLoop⟩

/-! ## 4. Non-Vacuous `0`-Hyp Headline Witness (`isForall = false`) -/

/-- **Headline `0`-Hyp Real-`Mem 64` Witness (`nv_indLoopsSemEarly_zero_hyp_witness`)**:
unconditionally combines:
- Stage-0 concrete `SfIndEarlySt0` + `sfIndStage0_pin_of_st0` for `False` on `nvSEMemSt0False`;
- Stage-2 concrete `SfIndEarlySt2` for `canonFalseDecl` on `nvSEMemSt2False` plus `0`-iteration
  `sfIndStage2_checkTypes_lvls_update` (`st + 104 : 0#64 → 1#64`) under synthetic `nvSEStage2Env`;
- Stage-3 REAL compiled `sfIndStage3_initProjsEta_frame_step0` +
  `sfIndStage3_initProjsEta_err_sound` on `lkIndPreK 35 nvSEBotEnv nvSEBotPsi nvSERo` (ZERO
  stubs!) executing `1`-inductive `canonFalseDecl` on `nvSEMemSt2False` and mutating real
  `Mem 64` (`proj[0] : 7#8 → 0#8`, `eta[0] : 9#8 → 0#8`) into `SfIndEarlySt3`;
- Stage-7 concrete `SfIndEarlySt7` for `canonFalseDecl` on `nvSEMemSt3False` plus `0`-iteration
  (`indSz = 0#64`, `axNames = 0#64` null-ptr fast-path on `nvSEMemSt7Zero`)
  `lkAddIndDeclareAxiomsSpec (lkIndPreK 31)` and `lkAddIndChkCtorsIndLoop`/`CtorLoop` (`cs = 1#64`
  nil, `lkIndPreK 32`, ZERO stubs, entering real `lkIndWp4CertSpecs` `lk_env_erase_vec`/`delete`);
- `sfIndEarly_bsKissat6_projsEta_agree` across all 6 canonical `bs_kissat` shapes! -/
theorem nv_indLoopsSemEarly_zero_hyp_witness :
    (SfIndEarlySt0 nvSEDen nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr
      nvSEStAddr [] 0 [nvSEFalseType] nvSEMemSt0False ∧
     (∀ p R, (cell64 (nvSEStAddr + 8#64) p ⋆ R) nvSEMemSt0False → p = nvSEPoolAddr) ∧
     (∀ e R, (cell64 (nvSEStAddr + 16#64) e ⋆ R) nvSEMemSt0False → e = nvSEEnvAddr)) ∧
    (SfIndEarlySt2 nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr
      nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl nvSEMemSt2False ∧
     lkAddIndCheckTypesSpec nvSEStage2Env (nvSERtAddr, nvSEStAddr, ()) nvSEMemSt2Lvls
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧
        ∃ lvls, lvls ≠ 0#64 ∧
          (cell64 (nvSEStAddr + 104#64) lvls ⋆
            cell64 (nvSEStAddr + 72#64) 1#64 ⋆ cell64 (nvSEStAddr + 176#64) 0#64) m')
      (fun _ _ _ _ => False)) ∧
    lkAddIndInitProjsEtaSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 35 nvSEBotEnv nvSEBotPsi nvSERo)
        "lean__add_inductive_fn__is_rec" ty2 tyExpB)
      (nvSERtAddr, nvSEStAddr, ()) nvSEMemSt2False
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true →
          SfIndEarlySt3 nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr
            nvSEOpsAddr nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl m'))
      (fun _ _ _ _ => False) ∧
    (SfIndEarlySt7 nvSEDen VEnv.empty nvSEEmptyEnv nvSERtAddr nvSEPoolAddr nvSEEnvAddr nvSEOpsAddr
      nvSEStAddr [] 0 [nvSEFalseType] canonFalseDecl nvSEMemSt3False ∧
     lkAddIndDeclareAxiomsSpec (lkIndPreK 31 nvSEBotEnv nvSEBotPsi nvSERo)
      (nvSERtAddr, nvSEStAddr, 0#64, ()) nvSEMemSt7Zero
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvSEMemSt7Zero)
      (fun _ _ _ _ => False) ∧
     lkAddIndChkCtorsIndLoop (lkIndPreK 32 nvSEBotEnv nvSEBotPsi nvSERo)
      nvSERtAddr nvSEStAddr nvSEPoolAddr nvSEEnvAddr 0#64
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvSEMemSt7Zero) 1 0#64
      nvSEMemSt7Zero ∧
     lkAddIndChkCtorsCtorLoop (lkIndPreK 32 nvSEBotEnv nvSEBotPsi nvSERo)
      nvSERtAddr nvSEStAddr 0#64 0#64 (fun _ _ => False) (fun m' => m' = nvSEMemSt3False)
      1 1#64 nvSEMemSt3False) ∧
    (∀ s : BsKissatIndShape,
      let mt := bsKissatIndMeta s
      lkProjsEtaStepOk mt.hasProj mt.hasEta mt.numCtors mt.numIndices mt.isImpred mt.isRec =
        true) :=
  ⟨nvSE_stage0_concrete, nvSE_stage2_concrete, nvSE_stage3_concrete, nvSE_stage7_concrete,
    sfIndEarly_bsKissat6_projsEta_agree⟩

end

-- Compile-time `0`-hyp (`isForall = false`) guard on headline witness!
#eval show Lean.CoreM Unit from do
  let ci ← Lean.getConstInfo ``nv_indLoopsSemEarly_zero_hyp_witness
  if ci.type.isForall then
    throwError "nv_indLoopsSemEarly_zero_hyp_witness MUST have 0 hypotheses (isForall = false)!"

/-! ## 5. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 nvSERo
#assert_std3 nvSEBotEnv
#assert_std3 nvSEBotPsi
#assert_std3 nvSERtAddr
#assert_std3 nvSEPoolAddr
#assert_std3 nvSEEnvAddr
#assert_std3 nvSEOpsAddr
#assert_std3 nvSEStAddr
#assert_std3 nvSEIndDAddr
#assert_std3 nvSEItAddr
#assert_std3 nvSENindAddr
#assert_std3 nvSEProjAddr
#assert_std3 nvSEEtaAddr
#assert_std3 nvSEDen
#assert_std3 nvSEEmptyEnv
#assert_std3 nvSEFalseType
#assert_std3 nvSEStage2Env
#assert_std3 nvSEMemSt0False
#assert_std3 nvSEMemSt2Lvls
#assert_std3 nvSEMemSt2False
#assert_std3 nvSEMemSt3False
#assert_std3 nvSEMemSt7Zero
#assert_std3 nvSE_stage0_concrete
#assert_std3 nvSE_stage2_concrete
#assert_std3 nvSE_stage3_concrete
#assert_std3 nvSE_stage7_concrete
#assert_std3 nv_indLoopsSemEarly_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyWitness
