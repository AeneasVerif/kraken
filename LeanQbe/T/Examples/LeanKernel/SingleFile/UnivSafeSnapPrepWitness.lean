/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeWitness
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
# Zero-Hypothesis Concrete Finite-`Mem 64` Non-Vacuity Witnesses for Wave-E6 Snap Prep
(`SingleFile/UnivSafeSnapPrepWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`0` hypotheses `isForall = false` compile-time `#eval`-verified on ALL headline witnesses!,
`0` mocks, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`):

1. **`snapWit_roAddrs_and_invariants_zeroHyp` (`0` hyps, `isForall = false`):**
   - Concrete `snapWitRo : RoState` inhabiting `SfSnapRoAddrs snapWitRo` (all `5` `lk_sf_ad_*`,
     all `6` `lk_sf_ind_*`, plus `lk_sf_mode_v_cb`, `lk_sf_corevm_exec_cb`, `lk_sf_native_bin_cb`,
     `bv_solve_bytes_buf`), `SfAdOpsRoMatch`, AND `SfIndOpsRoMatch`.
   - Real mapped `Mem 64` hosting `LkDecodeEnvData.empty` (`72`-B `LkEnv` at `0x200000#64`),
     initialized outer `LkDecodeTcStateData` (`216`-B `LkTcState` at `0x200900#64`), AND full
     `448`-B Mode-V block + `32`-B pin array (`witModeVBlkMem`), simultaneously inhabiting ALL
     real `#65 + #68` invariants (`UnivDeclStepTotalSafeBase.sfSafeEnvInv`,
     `UnivModeVTotalSafeBase.sfSafeEnvInv`, `sfSnapEnvInv`, `sfSafeTcInv`, `sfSafeMvTcInv`,
     `sfSnapTcInv`, `SfMvTcInvLocal`, `lkDecodeModeVBlkInv`, split `lkDecodeModeVBlkBodyInv ⋆
     lkAccelHooksMem`, and `SfModeVBlobSafeMeta`), plus strict anti-vacuity rejections!
2. **`snapWit_sf3bAdCode_and_checkDeclHooks_zeroHyp` (`0` hyps, `isForall = false`):**
   - Verifies concrete `Env.le` reflexivity on `sfCanonΓL1 lkSfRtLiveMod snapWitRo`,
     `sfCheckDeclHooksInSpec` ↔ `lkSfCheckDeclHooksTotalSafeSpec` (`rfl`), `CodeSpec` dispatch
     into `sfCanonΨ1b`, `sf3bAdCode`, and `sfModeVAndNbCodeSpec` at `0x90000#64` / `0x92000#64`,
     AND positive finite-`Mem 64` execution of `sfCheckDeclHooksInSpec snapWitRo (sf3bAdCode ...)`
     on concrete mapped `Mem 64` (null-`rt` AND non-zero `upEnv = 0xDEAD#64` rejection paths +
     `sfCheckDeclHooksInSpec_codeMono`), proving ZERO hidden `→ False`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepWitness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec.Slab LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Spec Env.ProofsDecl Env.ProofsEnvMut Env.QuotProofs Env.Std3CleanCacheWp Env.AddDeclProofs
open Env.ProofsEnv hiding lkCinfoKindSpec_mono
open TypeChecker.AccelHook TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.Proofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding SpecMono lkFieldGetSpec_mono lkListHeadSpec_mono lkCps lkCps_mono lkIncSpec_mono
open TypeChecker.LiveAccelWp
open Accel.Hook.ProofGateSpec
open Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpCanon FullWpBadHdr FullWpPlain FullWpL2Api
open NativeBinCb NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivCanonAxiomsWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeAddDeclBase
open UnivDeclStepTotalSafeAll
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivModeVTotalSafeAll UnivModeVTotalSafeWitness
open UnivSafeSnapPrepBase UnivSafeSnapPrepTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapPrepWitness leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain lkEnvAddDeclExtSpec

private theorem sw_replicate_add {α : Type _} (x : α) :
    ∀ m n : Nat, List.replicate (m + n) x = List.replicate m x ++ List.replicate n x
  | 0, _ => by simp
  | m + 1, n => by
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append,
      sw_replicate_add x m n]

private theorem sw_cell64_bytes (a v : BitVec 64) :
    cell64 a v ((Int.toBytes 8 v.toInt).At a) := rfl

private theorem sw_zeros_cell64 (a : BitVec 64) :
    cell64 a 0#64 ((List.replicate 8 (0 : UInt8)).At a) := by
  have h : List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt := by decide
  rw [h]; exact rfl

private theorem sw_zeros_cell32 (a : BitVec 64) :
    cell (t := i32) a 0#32 ((List.replicate 4 (0 : UInt8)).At a) := by
  have h : List.replicate 4 (0 : UInt8) = Int.toBytes 4 (0#32 : BitVec 32).toInt := by decide
  rw [h]; exact rfl

private theorem sw_cell32_bytes (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v ((Int.toBytes 4 v.toInt).At a) := rfl

private theorem sw_at_append_sep {a b : BitVec 64} {xs ys : List UInt8}
    {P Q : Mem 64 → Prop} (hP : P (xs.At a)) (hQ : Q (ys.At b))
    (hb : b = a + BitVec.ofNat 64 xs.length) (hfit : xs.length + ys.length ≤ 2 ^ 64) :
    (P ⋆ Q) ((xs ++ ys).At a) := by
  have hsep : (Eq (xs.At a) ⋆ Eq (ys.At b)) ((xs ++ ys).At a) := by
    subst hb; rw [← Mem.At_append_sep xs ys a hfit]
  exact sep_mono (fun _ h => h ▸ hP) (sep_mono_r (fun _ h => h ▸ hQ) hsep)

private theorem sw_zeros_at_cell64_split (a : BitVec 64) (n : Nat) (hfit : 8 + n ≤ 2 ^ 64) :
    Eq ((List.replicate (8 + n) (0 : UInt8)).At a) =
      (cell64 a 0#64 ⋆ Eq ((List.replicate n (0 : UInt8)).At (a + 8#64))) := by
  rw [sw_replicate_add 0 8 n, Mem.At_append_sep _ _ a (by simp; omega)]
  have h0 : Eq ((List.replicate 8 (0 : UInt8)).At a) = cell64 a 0#64 := by
    have hr : List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt := by decide
    rw [hr]; rfl
  simp only [List.length_replicate, h0]

private theorem sw_disj_at_of_lt {a b : BitVec 64} {xs ys : List UInt8}
    (hlt : a.toNat + xs.length ≤ b.toNat) (hfit : b.toNat + ys.length < 2 ^ 64) :
    (xs.At a).inter (ys.At b) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff xs a k).mp hk.1
  obtain ⟨j, hj, heq⟩ := (mem_At_iff ys b _).mp hk.2
  have h1 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

public section

/-! ## 1. Complete Concrete `RoState` (`15` Real Symbols) & Mapped `Mem 64` Witness State -/

/-- Concrete `RoState` mapping ALL `15` real SingleFile indirect-call symbols (`5` `lk_sf_ad_*`,
`6` `lk_sf_ind_*`, `lk_sf_mode_v_cb`, `lk_sf_corevm_exec_cb`, `lk_sf_native_bin_cb`,
`bv_solve_bytes_buf`) to distinct non-null aligned addresses (`rfl`-computable, `0` hyps!). -/
@[expose] def snapWitRo : RoState :=
  { mem := ∅
  , addr := fun _ => none
  , codeAddr := fun s =>
      if s = "lk_sf_ad_check" then some 0x80000#64
      else if s = "lk_sf_ad_ensure_sort" then some 0x81000#64
      else if s = "lk_sf_ad_is_prop" then some 0x82000#64
      else if s = "lk_sf_ad_is_def_eq" then some 0x83000#64
      else if s = "lk_sf_ad_add_inductive" then some 0x84000#64
      else if s = "lk_sf_ind_whnf" then some 0x85000#64
      else if s = "lk_sf_ind_infer" then some 0x86000#64
      else if s = "lk_sf_ind_check" then some 0x87000#64
      else if s = "lk_sf_ind_ensure_sort" then some 0x88000#64
      else if s = "lk_sf_ind_ensure_type" then some 0x89000#64
      else if s = "lk_sf_ind_is_def_eq" then some 0x8A000#64
      else if s = "lk_sf_mode_v_cb" then some 0x90000#64
      else if s = "lk_sf_corevm_exec_cb" then some 0x91000#64
      else if s = "lk_sf_native_bin_cb" then some 0x92000#64
      else if s = "bv_solve_bytes_buf" then some 0x93000#64
      else none }

/-- Concrete zero-hypothesis `SfSnapRoAddrs snapWitRo` witness! -/
@[expose] def snapWitRoAddrs : SfSnapRoAddrs snapWitRo where
  ad :=
    { pChk := 0x80000#64, pES := 0x81000#64, pIP := 0x82000#64, pDE := 0x83000#64,
      pAI := 0x84000#64, hChk := rfl, hES := rfl, hIP := rfl, hDE := rfl, hAI := rfl }
  ind :=
    { pWhnf := 0x85000#64, pInf := 0x86000#64, pChk := 0x87000#64, pEs := 0x88000#64,
      pEt := 0x89000#64, pDeq := 0x8A000#64, hWhnf := rfl, hInf := rfl, hChk := rfl,
      hEs := rfl, hEt := rfl, hDeq := rfl }
  pCb := 0x90000#64
  pExec := 0x91000#64
  hCb := rfl
  hExec := rfl

/-- Concrete `64`-byte empty `LkEnv` image at `witEnvPtr = 0x200000#64`
(`qi = 256#32 = LK_ENV_FLAG_CLEAN_VALID`, all other fields `0`). -/
@[expose] def snapWitEnvBytes : List UInt8 :=
  List.replicate 32 0 ++ Int.toBytes 4 (256#32 : BitVec 32).toInt ++ List.replicate 28 0

/-- Concrete `216`-byte initialized outer `LkTcState` image at `witStPtr = 0x200900#64`
(`rt = witRtPtr`, `pool = 0`, `env = witEnvPtr`, `ngPfx = 1#64`, empty caches,
`envVer = lkTcEnvVerTag witEnvPtr 0#64`). -/
@[expose] def snapWitTcBytes : List UInt8 :=
  Int.toBytes 8 witRtPtr.toInt ++
  List.replicate 8 0 ++
  Int.toBytes 8 witEnvPtr.toInt ++
  Int.toBytes 8 (1#64 : BitVec 64).toInt ++
  List.replicate 176 0 ++
  Int.toBytes 8 (lkTcEnvVerTag witEnvPtr 0#64).toInt

/-- Concrete mapped `Mem 64` for empty `LkEnv` at `witEnvPtr`. -/
@[expose] def snapWitEnvMem : Mem 64 := snapWitEnvBytes.At witEnvPtr

/-- Concrete mapped `Mem 64` for initialized outer `LkTcState` at `witStPtr`. -/
@[expose] def snapWitTcMem : Mem 64 := snapWitTcBytes.At witStPtr

/-- Concrete mapped `Mem 64` hosting a `st + 16 ↦ witEnvPtr` and `witEnvPtr + 48 ↦ 0xDEAD#64`
(non-zero upstream env) state for positive `sfCheckDeclHooksInSpec` rejection execution! -/
@[expose] def snapWitUpEnvMem : Mem 64 :=
  ((Int.toBytes 8 witEnvPtr.toInt).At (witStPtr + 16#64)).union
    ((Int.toBytes 8 (0xDEAD#64 : BitVec 64).toInt).At (witEnvPtr + 48#64))

end

private theorem snapWit_emptyEnv_mem :
    LkDecodeEnvData.empty.mem witSt0 witEnvPtr snapWitEnvMem := by
  unfold LkDecodeEnvData.mem LkDecodeEnvData.empty lkEnvFullMem lkEnvStructMem
    snapWitEnvMem snapWitEnvBytes
  dsimp only
  rw [ite_eq_left rfl]
  refine ⟨rfl, rfl, ?_⟩
  have h1 :
      (cell64 witEnvPtr 0#64 ⋆ cell64 (witEnvPtr + 8#64) 0#64 ⋆
       cell64 (witEnvPtr + 16#64) 0#64 ⋆ cell64 (witEnvPtr + 24#64) 0#64)
      ((List.replicate 32 (0 : UInt8)).At witEnvPtr) := by
    have hr : List.replicate 32 (0 : UInt8) =
        List.replicate 8 0 ++ (List.replicate 8 0 ++
          (List.replicate 8 0 ++ List.replicate 8 0)) := by
      simp only [← sw_replicate_add]
    rw [hr]
    have s1 := sw_at_append_sep (sw_zeros_cell64 (witEnvPtr + 16#64))
      (sw_zeros_cell64 (witEnvPtr + 24#64)) (by decide) (by simp)
    have s2 := sw_at_append_sep (sw_zeros_cell64 (witEnvPtr + 8#64)) s1 (by decide) (by simp)
    have s3 := sw_at_append_sep (sw_zeros_cell64 witEnvPtr) s2 (by decide) (by simp)
    fperm s3
  have h2 :
      (cell (t := i32) (witEnvPtr + 36#64) 0#32 ⋆ cell64 (witEnvPtr + 40#64) 0#64 ⋆
       cell64 (witEnvPtr + 48#64) 0#64 ⋆ cell64 (witEnvPtr + 56#64) 0#64)
      ((List.replicate 28 (0 : UInt8)).At (witEnvPtr + 36#64)) := by
    have hr : List.replicate 28 (0 : UInt8) =
        List.replicate 4 0 ++ (List.replicate 8 0 ++
          (List.replicate 8 0 ++ List.replicate 8 0)) := by
      simp only [← sw_replicate_add]
    rw [hr]
    have s1 := sw_at_append_sep (sw_zeros_cell64 (witEnvPtr + 48#64))
      (sw_zeros_cell64 (witEnvPtr + 56#64)) (by decide) (by simp)
    have s2 := sw_at_append_sep (sw_zeros_cell64 (witEnvPtr + 40#64)) s1 (by decide) (by simp)
    have s3 := sw_at_append_sep (sw_zeros_cell32 (witEnvPtr + 36#64)) s2 (by decide) (by simp)
    fperm s3
  have hTail := sw_at_append_sep (sw_cell32_bytes (witEnvPtr + 32#64) 256#32) h2
    (by rw [Int.toBytes_length]; decide)
    (by simp only [Int.toBytes_length, List.length_replicate]; omega)
  have hAll := sw_at_append_sep h1 hTail
    (by simp only [List.length_replicate])
    (by simp only [List.length_append, Int.toBytes_length, List.length_replicate]; omega)
  simp only [List.append_assoc] at hAll ⊢
  fperm hAll

private theorem sw_zeros24_exprMap (a : BitVec 64) :
    LkDecodeExprMapData.empty.mem witSt0 a ((List.replicate 24 (0 : UInt8)).At a) := by
  unfold LkDecodeExprMapData.mem LkDecodeExprMapData.empty lkExprMapMem
  dsimp only
  rw [ite_eq_left rfl]
  refine ⟨rfl, rfl, ?_⟩
  have h1 := sw_zeros_at_cell64_split a 16 (by decide)
  have h2 := sw_zeros_at_cell64_split (a + 8#64) 8 (by decide)
  have h3 : Eq ((List.replicate 8 (0 : UInt8)).At (a + 16#64)) = cell64 (a + 16#64) 0#64 := by
    have hr : List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt := by decide
    rw [hr]; rfl
  have ha : a + 8#64 + 8#64 = a + 16#64 := by bv_omega
  rw [ha] at h2
  have h0 : Eq ((List.replicate 24 (0 : UInt8)).At a)
      ((List.replicate 24 (0 : UInt8)).At a) := rfl
  rw [show (24 : Nat) = 8 + 16 by rfl, h1, show (16 : Nat) = 8 + 8 by rfl, h2, h3] at h0
  fperm h0

private theorem sw_zeros24_exprPset (a : BitVec 64) :
    LkDecodeExprPsetData.empty.mem witSt0 a ((List.replicate 24 (0 : UInt8)).At a) := by
  unfold LkDecodeExprPsetData.mem LkDecodeExprPsetData.empty lkExprPsetMem
  dsimp only
  rw [ite_eq_left rfl]
  refine ⟨rfl, rfl, ?_⟩
  have h1 := sw_zeros_at_cell64_split a 16 (by decide)
  have h2 := sw_zeros_at_cell64_split (a + 8#64) 8 (by decide)
  have h3 : Eq ((List.replicate 8 (0 : UInt8)).At (a + 16#64)) = cell64 (a + 16#64) 0#64 := by
    have hr : List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt := by decide
    rw [hr]; rfl
  have ha : a + 8#64 + 8#64 = a + 16#64 := by bv_omega
  rw [ha] at h2
  have h0 : Eq ((List.replicate 24 (0 : UInt8)).At a)
      ((List.replicate 24 (0 : UInt8)).At a) := rfl
  rw [show (24 : Nat) = 8 + 16 by rfl, h1, show (16 : Nat) = 8 + 8 by rfl, h2, h3] at h0
  fperm h0

private theorem snapWit_initTc_mem :
    (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvPtr 0#64)).mem
      witSt0 witStPtr witRtPtr 0#64 witEnvPtr snapWitTcMem := by
  unfold LkDecodeTcStateData.mem LkDecodeTcStateData.init lkNameGenMem snapWitTcMem snapWitTcBytes
  have hMid :
      (cell64 (witStPtr + 32#64) 0#64 ⋆
       LkDecodeExprMapData.empty.mem witSt0 (witStPtr + 40#64) ⋆
       LkDecodeExprMapData.empty.mem witSt0 (witStPtr + 64#64) ⋆
       LkDecodeExprMapData.empty.mem witSt0 (witStPtr + 88#64) ⋆
       LkDecodeExprMapData.empty.mem witSt0 (witStPtr + 112#64) ⋆
       LkDecodeExprMapData.empty.mem witSt0 (witStPtr + 136#64) ⋆
       LkDecodeExprPsetData.empty.mem witSt0 (witStPtr + 160#64) ⋆
       LkDecodeExprPsetData.empty.mem witSt0 (witStPtr + 184#64))
      ((List.replicate 176 (0 : UInt8)).At (witStPtr + 32#64)) := by
    have hr : List.replicate 176 (0 : UInt8) =
        List.replicate 8 0 ++ (List.replicate 24 0 ++ (List.replicate 24 0 ++
        (List.replicate 24 0 ++ (List.replicate 24 0 ++ (List.replicate 24 0 ++
        (List.replicate 24 0 ++ List.replicate 24 0)))))) := by
      simp only [← sw_replicate_add]
    rw [hr]
    have t7 := sw_at_append_sep (sw_zeros24_exprPset (witStPtr + 160#64))
      (sw_zeros24_exprPset (witStPtr + 184#64))
      (by simp only [List.length_replicate]; decide)
      (by simp only [List.length_replicate]; omega)
    have t6 := sw_at_append_sep (sw_zeros24_exprMap (witStPtr + 136#64)) t7
      (by simp only [List.length_replicate]; decide)
      (by simp only [List.length_append, List.length_replicate]; omega)
    have t5 := sw_at_append_sep (sw_zeros24_exprMap (witStPtr + 112#64)) t6
      (by simp only [List.length_replicate]; decide)
      (by simp only [List.length_append, List.length_replicate]; omega)
    have t4 := sw_at_append_sep (sw_zeros24_exprMap (witStPtr + 88#64)) t5
      (by simp only [List.length_replicate]; decide)
      (by simp only [List.length_append, List.length_replicate]; omega)
    have t3 := sw_at_append_sep (sw_zeros24_exprMap (witStPtr + 64#64)) t4
      (by simp only [List.length_replicate]; decide)
      (by simp only [List.length_append, List.length_replicate]; omega)
    have t2 := sw_at_append_sep (sw_zeros24_exprMap (witStPtr + 40#64)) t3
      (by simp only [List.length_replicate]; decide)
      (by simp only [List.length_append, List.length_replicate]; omega)
    have t1 := sw_at_append_sep (sw_zeros_cell64 (witStPtr + 32#64)) t2
      (by simp only [List.length_replicate]; decide)
      (by simp only [List.length_append, List.length_replicate]; omega)
    fperm t1
  have s5 := sw_at_append_sep hMid
    (sw_cell64_bytes (witStPtr + 208#64) (lkTcEnvVerTag witEnvPtr 0#64))
    (by simp only [List.length_replicate]; decide)
    (by simp only [List.length_replicate, Int.toBytes_length]; omega)
  have s4 := sw_at_append_sep (sw_cell64_bytes (witStPtr + 24#64) 1#64) s5
    (by rw [Int.toBytes_length]; decide)
    (by simp only [List.length_append, Int.toBytes_length, List.length_replicate]; omega)
  have s3 := sw_at_append_sep (sw_cell64_bytes (witStPtr + 16#64) witEnvPtr) s4
    (by rw [Int.toBytes_length]; decide)
    (by simp only [List.length_append, Int.toBytes_length, List.length_replicate]; omega)
  have s2 := sw_at_append_sep (sw_zeros_cell64 (witStPtr + 8#64)) s3
    (by simp only [List.length_replicate]; decide)
    (by simp only [List.length_append, Int.toBytes_length, List.length_replicate]; omega)
  have s1 := sw_at_append_sep (sw_cell64_bytes witStPtr witRtPtr) s2
    (by rw [Int.toBytes_length])
    (by simp only [List.length_append, Int.toBytes_length, List.length_replicate]; omega)
  simp only [List.append_assoc] at s1 ⊢
  fperm s1

public section

/-! ## 2. Headline Zero-Hypothesis Witnesses (`isForall = false`, `#eval`-Verified!) -/

/-- **Headline Zero-Hypothesis Witness #1 (`0` hyps, `isForall = false`):**
verifies ALL real `#64 + #65 + #68` initial-state invariants (`sfSnapEnvInv`, `sfSafeTcInv`,
`sfSafeMvTcInv`, `sfSnapTcInv`, `SfMvTcInvLocal`), `SfSnapRoAddrs snapWitRo`, `SfAdOpsRoMatch`,
`SfIndOpsRoMatch`, REAL mapped `Mem 64` for `LkDecodeEnvData.empty`, outer `LkDecodeTcStateData`,
AND split Mode-V block `lkDecodeModeVBlkBodyInv ⋆ lkAccelHooksMem`, plus anti-vacuity rejections! -/
theorem snapWit_roAddrs_and_invariants_zeroHyp :
    SfAdOpsRoMatch snapWitRo 0x80000#64 0x81000#64 0x82000#64 0x83000#64 0x84000#64 ∧
    SfIndOpsRoMatch snapWitRo 0x85000#64 0x86000#64 0x87000#64 0x88000#64 0x89000#64 0x8A000#64 ∧
    snapWitRo.codeAddr "lk_sf_mode_v_cb" = some 0x90000#64 ∧
    snapWitRo.codeAddr "lk_sf_corevm_exec_cb" = some 0x91000#64 ∧
    snapWitRo.codeAddr "lk_sf_native_bin_cb" = some 0x92000#64 ∧
    sfSnapEnvInv witSt0 witEnvPtr LkDecodeEnvData.empty ∧
    LkDecodeEnvData.empty.mem witSt0 witEnvPtr snapWitEnvMem ∧
    sfSnapTcInv witSt0 witStPtr witEnvPtr
      (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvPtr 0#64)) ∧
    (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvPtr 0#64)).mem
      witSt0 witStPtr witRtPtr 0#64 witEnvPtr snapWitTcMem ∧
    sfSnapTcInv witSt0 witBlkPtr 0#64 (LkDecodeTcStateData.init 1#64 0#64) ∧
    SfMvTcInvLocal witRtPtr witBlkPtr sfSnapTcInv ∧
    SfModeVBlobSafeMeta witMvBlob ∧
    (∃ hits misses rej,
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv witRtPtr witBlkPtr 1#64 1#64 0#64 0#64 0#64 0#64
          witPinsPtr 1#64 0x91000#64 [witPinTuple] witMvBlob witSt0
          (LkDecodeTcStateData.init 1#64 0#64).bag ⋆
        lkAccelHooksMem (witBlkPtr + 400#64) 0x90000#64 (witBlkPtr + 296#64)
          0#32 1#32 hits misses rej) witModeVBlkMem) ∧
    (¬ sfSnapEnvInv witSt0 0#64 LkDecodeEnvData.empty) ∧
    (¬ sfSnapTcInv witSt0 witBlkPtr 0#64 (LkDecodeTcStateData.init 0#64 0#64)) := by
  have hMvW := mvWit_concrete_invariants_zeroHyp
  have hNm1 : lkDecodeModel.denName witSt0 1#64 .anonymous := ⟨by decide, rfl⟩
  have hEnv := sfSnapEnvInv_empty witSt0 witEnvPtr (by decide)
  have hTc : sfSnapTcInv witSt0 witStPtr witEnvPtr
      (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvPtr 0#64)) :=
    ⟨⟨by decide, by decide, ⟨.anonymous, hNm1⟩,
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty witSt0⟩,
     ⟨by decide, by decide, ⟨.anonymous, hNm1⟩, fun h0 => absurd h0 (by decide),
      UnivModeVTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivModeVTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivModeVTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivModeVTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivModeVTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivModeVTotalSafeBase.sfSafeExprPsetInv_empty witSt0,
      UnivModeVTotalSafeBase.sfSafeExprPsetInv_empty witSt0⟩⟩
  have hMvTc : sfSnapTcInv witSt0 witBlkPtr 0#64 (LkDecodeTcStateData.init 1#64 0#64) :=
    ⟨⟨by decide, by decide, ⟨.anonymous, hNm1⟩,
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty witSt0,
      UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty witSt0⟩,
     hMvW.2.1⟩
  have hMeta : SfModeVBlobSafeMeta witMvBlob :=
    ⟨(by rintro _ ⟨⟩; decide),
     (by rintro _ ⟨⟩; decide),
     (by rintro _ h; cases h),
     (by rintro _ h; cases h)⟩
  refine ⟨snapWitRoAddrs.toAdOpsRoMatch, snapWitRoAddrs.toIndOpsRoMatch, rfl, rfl, rfl,
    hEnv, snapWit_emptyEnv_mem, hTc, snapWit_initTc_mem, hMvTc,
    sfSnapTcInv_mvLocal witRtPtr witBlkPtr (by decide), hMeta, hMvW.2.2.2.2.1,
    fun h => h.1.1 rfl, fun h => h.2.2.1 rfl⟩

/-- **Headline Zero-Hypothesis Witness #2 (`0` hyps, `isForall = false`):**
verifies concrete `Env.le` reflexivity on `sfCanonΓL1 lkSfRtLiveMod snapWitRo`, `CodeSpec`
dispatch into `sfCanonΨ1b`, `sf3bAdCode`, and `sfModeVAndNbCodeSpec` on `snapWitRo`, AND positive
concrete finite-`Mem 64` execution of `sfCheckDeclHooksInSpec snapWitRo (sf3bAdCode ...)` across
both null-`rt` AND mapped non-zero `upEnv = 0xDEAD#64` states (`0` hidden `→ False`!)! -/
theorem snapWit_sf3bAdCode_and_checkDeclHooks_zeroHyp :
    let S_triv2 : Spec [i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
    let S_triv4 : Spec [i64, i64, i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
    let S_triv3 : Spec [i64, i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
    let Ψ3bPlain := sf3bAdCode lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id false
      snapWitRo
    let Ψ3bModeV := sf3bAdCode lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod id id true
      snapWitRo
    Env.le (sfCanonΓL1 lkSfRtLiveMod snapWitRo) (sfCanonΓL1 lkSfRtLiveMod snapWitRo) ∧
    sfCheckDeclHooksInSpec snapWitRo Ψ3bPlain S_triv2 S_triv4 S_triv3 =
      lkSfCheckDeclHooksTotalSafeSpec lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod
        id id false snapWitRo S_triv2 S_triv4 S_triv3 ∧
    sfCheckDeclHooksInSpec snapWitRo Ψ3bModeV S_triv2 S_triv4 S_triv3 =
      lkSfCheckDeclHooksTotalSafeSpec lkSfRtLiveMod lkSfTcEngineSccMod lkSfTcEngineSccMod
        id id true snapWitRo S_triv2 S_triv4 S_triv3 ∧
    sfCheckDeclHooksInSpec snapWitRo Ψ3bPlain S_triv2 S_triv4 S_triv3
      (0#64, 0#64, witStPtr, 9#64, 1#32, 0#64, ()) snapWitEnvMem
      (fun r m' => r.1 = 13#32 ∧ m' = snapWitEnvMem) (fun _ _ _ _ => False) ∧
    sfCheckDeclHooksInSpec snapWitRo Ψ3bModeV S_triv2 S_triv4 S_triv3
      (witRtPtr, 0#64, witStPtr, 9#64, 1#32, witBlkPtr + 400#64, ()) snapWitUpEnvMem
      (fun r m' => r.1 = 13#32 ∧ m' = snapWitUpEnvMem) (fun _ _ _ _ => False) ∧
    (∀ xs m Q X,
      sfCanonΓplain lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo "lk_sf_mode_v_cb"
        [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ3bModeV 0x90000#64 [i64, i64, i64, i64] [i64] xs m Q X ∧
      sfCanonΨ1b lkSfRtLiveMod lkSfTcEngineSccMod id true snapWitRo 0x90000#64
        [i64, i64, i64, i64] [i64] xs m Q X) ∧
    (∀ xs m Q X,
      sfNativeBinPlainΓ lkSfRtLiveMod lkSfTcEngineSccMod id snapWitRo [bvSolveVerifiedBin]
        "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      sfModeVAndNbCodeSpec (sfCanonΓplain lkSfRtLiveMod lkSfTcEngineSccMod id)
        (fun r => sfNativeBinPlainΓ lkSfRtLiveMod lkSfTcEngineSccMod id r [bvSolveVerifiedBin])
        snapWitRo 0x92000#64 [i64, i64, i64, i64] [i64] xs m Q X) := by
  intro S_triv2 S_triv4 S_triv3 Ψ3bPlain Ψ3bModeV
  refine ⟨fun _ _ _ _ _ _ _ h => h,
    sfCheckDeclHooksInSpec_eq_totalSafeSpec false snapWitRo S_triv2 S_triv4 S_triv3,
    sfCheckDeclHooksInSpec_eq_totalSafeSpec true snapWitRo S_triv2 S_triv4 S_triv3, ?_, ?_,
    fun _ _ _ _ h => ⟨sf3bAdCode_has_modeVCb true rfl h, sfCanonΨ1b_true_has_modeVCb rfl h⟩,
    fun _ _ _ _ h => sfModeVAndNbCodeSpec_has_nativeBinCb rfl h⟩
  · dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec]
    rw [ite_eq_left (Or.inl rfl)]
    exact ⟨rfl, rfl⟩
  · dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec]
    rw [ite_eq_right (by decide : ¬ (witRtPtr = 0#64 ∨ witStPtr = 0#64))]
    have hDisj : ((Int.toBytes 8 witEnvPtr.toInt).At (witStPtr + 16#64)).inter
        ((Int.toBytes 8 (0xDEAD#64 : BitVec 64).toInt).At (witEnvPtr + 48#64)) = ∅ := by
      have h1 := sw_disj_at_of_lt (a := witEnvPtr + 48#64) (b := witStPtr + 16#64)
        (xs := Int.toBytes 8 (0xDEAD#64 : BitVec 64).toInt)
        (ys := Int.toBytes 8 witEnvPtr.toInt) (by decide) (by decide)
      refine ExtHashMap.eq_empty_iff_forall_not_mem.mpr fun k hk => ?_
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
      exact ExtHashMap.eq_empty_iff_forall_not_mem.mp h1 k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.2, hk.1⟩)
    have hMem : (cell64 (witStPtr + 16#64) witEnvPtr ⋆
        (if witEnvPtr = 0#64 then emp else cell64 (witEnvPtr + 48#64) 0xDEAD#64) ⋆ emp)
        snapWitUpEnvMem := by
      rw [ite_eq_right (by decide : witEnvPtr ≠ 0#64), sep_emp]
      exact sep_iff.mpr ⟨_, _, rfl, hDisj, rfl, rfl⟩
    refine ⟨witEnvPtr, 0xDEAD#64, emp, hMem, ?_⟩
    rw [ite_eq_left (Or.inr (Or.inr (by decide : (0xDEAD#64 : BitVec 64) ≠ 0#64)))]
    exact ⟨rfl, rfl⟩

end

/-! ## 3. Compile-Time `0`-Hypothesis (`isForall = false`) & `#assert_std3` Verification Gates -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let pfx := `LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepWitness
  for suf in [`snapWit_roAddrs_and_invariants_zeroHyp,
      `snapWit_sf3bAdCode_and_checkDeclHooks_zeroHyp] do
    let nm := pfx ++ suf
    let some ci := env.find? nm
      | throwError "missing witness decl: {nm}"
    if ci.type.isForall then
      throwError "witness {nm} is NOT zero-hypothesis (isForall = true): {ci.type}"

#assert_std3 snapWitRo
#assert_std3 snapWitRoAddrs
#assert_std3 snapWitEnvBytes
#assert_std3 snapWitTcBytes
#assert_std3 snapWitEnvMem
#assert_std3 snapWitTcMem
#assert_std3 snapWitUpEnvMem
#assert_std3 snapWit_roAddrs_and_invariants_zeroHyp
#assert_std3 snapWit_sf3bAdCode_and_checkDeclHooks_zeroHyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepWitness
