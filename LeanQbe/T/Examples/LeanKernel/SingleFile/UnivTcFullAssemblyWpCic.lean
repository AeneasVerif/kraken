/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E Unified `TcLowerCicInvH` Assembly (`SF-D3` + `SF-4a` → `SF-C2`)
(`SingleFile/UnivTcFullAssemblyWpCic`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of `SF-C2`'s
`UnivTcFullCicCic.TcLowerCicInvH` directly on `SfAssemblyInvH` (`SfUnifiedTcBodyAt`-backed,
satisfying exact `invH_frUpd_sep` for `SF-D4a` and unconditional `inv_frame_sep` for `SF-D5a`) and
the closed `804`-fn + `336`-fn `LiveAccelWp` environment `sfAssemblyExtEnv Ψ Γalg` — completely
eliminating `SfC3CoreRcAllocBridge`, `Sf2a2MutCastEdgeAdapter`, `hNoSyn`, and `SfMapEvictSafe`!

1. **Direct `0`-Boundary Compiled `SF-D3` + `SF-4a` Bundle on `sfAssemblyCoreCompiledEnv Ψ`**:
   - `sfAssembly_sfUnifiedBundle_compiled`: ALL **`66/66`** fields of `SF-D3`'s
     `SfUnifiedTcLowerCicBundle` directly on `804`-fn `sfAssemblyCoreCompiledEnv Ψ`.
   - `sfAssembly_modeV_nativeBinCb8`: direct `SF-4a` Live Mode-V
     `lk_sf_native_bin_cb_sound_bounded8`
     wiring alongside `sfAssembly_sfUnifiedBundle_compiled`.
   - `sfAssembly_checkLevel_of_extFramed`: direct compiled C0 `lk_tc_check_level` on any
     `LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem` state (including top-level `AllocMap.empty`).
2. **Direct Real Compiled-C0 Discharges on `SfAssemblyInvH` + `sfAssemblyExtEnv Ψ Γalg`
   (`36` Fields of `TcLowerCicInvH`, ZERO Mocks!)**:
   - `11/13` structural `inv_*`: `inv_mono`, `inv_wf`, `inv_noDangling`, `inv_mdata_le`, `inv_ptrs`,
     `inv_err`, `inv_hooks`, `inv_eager`, `inv_fuel`, `inv_rec`, `inv_rec_exit`.
   - `25` compiled Runtime/Core/State/LocalCtx/Cache externs: `dec_scalar_ok`, `setErr_ok`,
     `syncEnv_ok`, `hasLooseBvars_ok`, `hasFvar_ok`, `isLetFvar_ok`, `isEagerReduce_ok`,
     `isQuotInit_ok`, `toProjIdx_ok`, `natSizeInBytes_ok`, `checkNatSize_ok`, `isStrOfList_ok`,
     `getAppFn_ok`, `tag_ok`, `tag_lit_ok`, `ctorGet_ok`, `ctorGet_litNat_ok`, `normZero_ok`,
     `exprEqv_ok` (19-rule `IsDefEqCastB`, ZERO `hNoSyn`!), `litEq_ok`, `lctxFindDeclFvar_ok`,
     `mapFind_whnf_sound`, `mapFind_infer_sort_sound`, `psetContains_defEq_sound`,
     `isNatZero_sound`.
3. **Candid Minimal `SF-D3` ↔ `SF-C2` Fixed-`Fr` / Unscoped-`S` Boundary
   (`SfAssemblyCicRcBoundary`) & Master `sfAssembly_tcLowerCicInvH_of_compiled`**:
   - Honestly isolates ONLY the `18` fields where unmodified `SF-C2`'s fixed-`Fr` / unscoped-`S`
     `TcLowerCicInvH` contract diverges mathematically from `SF-D3`'s exact `R`-indexed
     `SfUnifiedTcLowerCicBundle` (plus `checkLevel_ok` on non-`LkExtFramed` scratch frames),
     delivering full `UnivTcFullCicCic.TcLowerCicInvH` on `SfAssemblyInvH` +
     `sfAssemblyExtEnv Ψ Γalg`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (lkZoneCore_unpack lkZoneCore_pack LkZoneCoreData)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2 (lkNatSizeInBytesSpec lkNatSizeInBytes)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors (lkStringEqSpec bytes_get_cell)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
  (lkLevelNormalizesToZeroSpec lkLevelIsAlwaysZeroSpec)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy (lkTrSpecGateB8)
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
  (lkAccelHooksMem lkCpp0TryReduceAccelGatedSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  hiding LkNoNonMissingSyntaxMData lkExprMemDet_of_no_nonmissing_syntax
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion lkEnvLiveMemCov_to_liveMem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullAssemblyWpCic leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

private theorem borrowStepH_refl_c (S : BitVec 64 → Prop) (H : LkHeapMap) : BorrowStepH S H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ h => h⟩

private theorem borrowStepH_of_heapExt_c {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hext : LkHeapExt H H') : BorrowStepH S H H' :=
  ⟨hext.1.to_on, fun _ _ _ _ _ h => lkHandlesSafe_mono_ext hext h⟩

private theorem lkTcStateFullCertSpecs_mem_l {e : SpecEntry}
    {s1 s2 : List SpecEntry} (h : e ∈ s1) : e ∈ s1 ++ s2 := List.mem_append_left s2 h

private theorem lkTcStateFullCertSpecs_mem_r {e : SpecEntry}
    {s1 s2 : List SpecEntry} (h : e ∈ s2) : e ∈ s1 ++ s2 := List.mem_append_right s1 h

local macro "mem_spec_c" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem lkTcStateLiveCert_has_st {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym}
    {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateClosedSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext (lkTcStateFullCertSpecs_mem_r h)

private theorem lkTcStateLiveCert_has_coreBr {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym}
    {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkTcCoreBridgeSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext
    (lkTcStateFullCertSpecs_mem_l (lkTcStateFullCertSpecs_mem_l (lkTcStateFullCertSpecs_mem_l
      (lkTcStateFullCertSpecs_mem_r h))))

private theorem lkTcStateLiveCert_has_envRt {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym}
    {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext
    (lkTcStateFullCertSpecs_mem_l (lkTcStateFullCertSpecs_mem_l (lkTcStateFullCertSpecs_mem_l
      (lkTcStateFullCertSpecs_mem_l (lkTcStateFullCertSpecs_mem_l (lkTcStateFullCertSpecs_mem_l
        (lkTcStateFullCertSpecs_mem_l (lkTcStateFullCertSpecs_mem_l
          (lkTcStateFullCertSpecs_mem_r h)))))))))

private theorem lkTcStateLiveCert_has_envTbl {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym}
    {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvTableFullSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext
    (lkTcStateFullCertSpecs_mem_l (lkTcStateFullCertSpecs_mem_l (lkTcStateFullCertSpecs_mem_l
      (lkTcStateFullCertSpecs_mem_l (lkTcStateFullCertSpecs_mem_l
        (lkTcStateFullCertSpecs_mem_r h))))))

private theorem sfAssemblyExt_liveCert_accel {Ψ : CodeSpecEnv} {Γalg : Env} :
    (sfAssemblyExtEnv Ψ Γalg).Has "lk_tc_accel_dispatch" (lkTcAccelDispatchSpec Ψ) := by
  have hSat : (lkTcStateLiveCertEnv Ψ).Sat (lkTcStateLiveCertSpecs Ψ) :=
    Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkTcStateLiveCertMod_checkAcyclicTrie
      (by have h := congrArg (List.map Prod.fst) (lkTcStateLiveCertSpecs_sigs Ψ)
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))
  have hmem : ⟨"lk_tc_accel_dispatch", [i64, i64], [i64], lkTcAccelDispatchSpec Ψ, false⟩ ∈
      lkTcStateLiveCertSpecs Ψ := by
    apply List.mem_append_right; dsimp only [lkTcStateLiveExtraSpecs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact lkTcStateLiveCert_lift_ext (Env.Sat.has_of_noExit_false hSat hmem rfl)

private theorem sfAssemblyExt_lowerEnv (Ψ : CodeSpecEnv) (Γalg : Env) :
    SfLowerCalleeEnv (sfAssemblyExtEnv Ψ Γalg) Ψ := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  exact
    { hSetErr := lkTcStateLiveCert_has_st (by mem_spec_c lkTcStateClosedSpecs)
      hSyncEnv := lkTcStateLiveCert_has_st (by mem_spec_c lkTcStateClosedSpecs)
      hIsEager := lkTcStateLiveCert_has_st (by mem_spec_c lkTcStateClosedSpecs)
      hToProj := lkTcStateLiveCert_has_st (by mem_spec_c lkTcStateClosedSpecs)
      hChkNat := lkTcStateLiveCert_has_st (by mem_spec_c lkTcStateClosedSpecs)
      hChkLvl := sfAssemblyCore_lift_ext hC.hLower.hChkLvl
      hBoolT := lkTcStateLiveCert_has_st (by mem_spec_c lkTcStateClosedSpecs)
      hNatZ := lkTcStateLiveCert_has_st (by mem_spec_c lkTcStateClosedSpecs)
      hNatS := sfAssemblyCore_lift_ext hC.hLower.hNatS
      hUnfold := sfAssemblyCore_lift_ext hC.hLower.hUnfold
      hSfUnfold := sfAssemblyCore_lift_ext hC.hLower.hSfUnfold
      hQuot := lkTcStateLiveCert_has_envTbl (by mem_spec_c lkEnvTableFullSpecs)
      hSfQuot := sfAssemblyCore_lift_ext hC.hLower.hSfQuot
      hStrOfList := sfAssemblyCore_lift_ext hC.hLower.hStrOfList
      hStrToCtor := sfAssemblyCore_lift_ext hC.hLower.hStrToCtor
      hLitTy := sfAssemblyCore_lift_ext hC.hLower.hLitTy
      hMapIns := sfAssemblyCore_lift_ext hC.hLower.hMapIns
      hMapFind := sfAssemblyCore_lift_ext hC.hLower.hMapFind
      hPsetIns := sfAssemblyCore_lift_ext hC.hLower.hPsetIns
      hPsetCont := sfAssemblyCore_lift_ext hC.hLower.hPsetCont
      hIsLet := sfAssemblyCore_lift_ext hC.hLower.hIsLet
      hFindFvar := sfAssemblyCore_lift_ext hC.hLower.hFindFvar
      hCtorGet := lkTcStateLiveCert_has_envRt (by mem_spec_c lkEnvRuntimeSpecs)
      hWhnfFvar := sfAssemblyCore_lift_ext hC.hLower.hWhnfFvar
      hAccel := sfAssemblyExt_liveCert_accel }

/-! ### Direct Compiled-C0 Helpers on `SfUnifiedTcBodyAt` (ZERO `sameMem` Wrappers!) -/

private theorem bv8_sw32_eq_ofNat_c (b : BitVec 8) {n : Nat} (hn : n < 256) :
    b.setWidth 32 = BitVec.ofNat 32 n ↔ b.toNat = n := by
  constructor
  · intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at ht; exact ht
  · intro h; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), h]

private theorem bv8_sw32_disj11_c {b : BitVec 8}
    (hb : b.toNat = 0 ∨ b.toNat = 3 ∨ b.toNat = 2 ∨ b.toNat = 7 ∨ b.toNat = 4 ∨ b.toNat = 6 ∨
      b.toNat = 9 ∨ b.toNat = 10 ∨ b.toNat = 1 ∨ b.toNat = 11 ∨ b.toNat = 5) :
    b.setWidth 32 = 0#32 ∨ b.setWidth 32 = 3#32 ∨ b.setWidth 32 = 2#32 ∨ b.setWidth 32 = 7#32 ∨
    b.setWidth 32 = 4#32 ∨ b.setWidth 32 = 6#32 ∨ b.setWidth 32 = 9#32 ∨ b.setWidth 32 = 10#32 ∨
    b.setWidth 32 = 1#32 ∨ b.setWidth 32 = 11#32 ∨ b.setWidth 32 = 5#32 := by
  have mk : ∀ {n : Nat}, n < 256 → b.toNat = n → b.setWidth 32 = BitVec.ofNat 32 n :=
    fun hn h => (bv8_sw32_eq_ofNat_c b hn).mpr h
  rcases hb with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (mk (by decide) h)
  · exact Or.inr (Or.inl (mk (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (mk (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mk (by decide) h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mk (by decide) h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (mk (by decide) h))))))))))

private theorem liveExprIn_hdr_tag_c {H : LkHeapMap} {e : BitVec 64} {eE : LkExpr}
    (he : LiveExprIn H e eE) :
    ∃ o, H e = some o ∧ o.hdr.tag.toNat = (Core.ProofsCoreAlgCommon.lkExprTag eE).toNat := by
  have ext : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      ∃ o, H e = some o ∧ o.hdr.tag.toNat = tag := fun hc => by
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
    · exact ⟨o, ho, ht⟩
    · cases hp
  cases eE with
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact ext hc
  | fvar _ | mvar _ | lit _ => rcases he with ⟨_, hc, _⟩; exact ext hc
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact ext hc
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact ext hc
  | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact ext hc
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ext hc
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact ext hc

private theorem liveStr_eqU64Le_any_c {rt : BitVec 64} {H : LkHeapMap} {s len w0 w1 : BitVec 64}
    {bs : List UInt8} {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m)
    (hs : LiveStrIn H s bs) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) Q m := by
  obtain ⟨hlt, F, hm⟩ := liveStrIn_to_lkStringMemAt hinv hs
  dsimp only [lkCps, lkStrEqU64LeSpec]
  refine ⟨BitVec.ofNat 64 (bs.length + 1), _, by fperm hm, ?_⟩; dsimp only
  by_cases hsz : BitVec.ofNat 64 (bs.length + 1) ≠ len + 1#64
  · rw [ite_eq_left hsz]; exact hQ 0#32
  · rw [ite_eq_right hsz]
    have hblen : bs.length = len.toNat := by
      have heq := Decidable.of_not_not hsz; have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_add,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlen] at htn; omega
    suffices ∀ (i rem : Nat), i + rem = len.toNat → lkStrEqU64LeLoop s len w0 w1 i rem Q m from
      this 0 len.toNat (Nat.zero_add _)
    intro i rem; induction rem generalizing i with
    | zero => intro _; exact hQ 1#32
    | succ r ih =>
      intro hir; dsimp only [lkStrEqU64LeLoop]
      have hiB : i < bs.length := by omega
      obtain ⟨Rb, hbi⟩ := bytes_get_cell hiB (by omega) (by fperm hm : (bytes (s + 32#64) bs ⋆ _) m)
      refine ⟨(bs[i]'hiB).toBitVec, Rb, hbi, ?_⟩; dsimp only
      by_cases hb : (bs[i]'hiB).toBitVec.setWidth 32 ≠ lkU64LeWant (BitVec.ofNat 64 i) w0 w1
      · rw [ite_eq_left hb]; exact hQ 0#32
      · rw [ite_eq_right hb]; exact ih (i + 1) (by omega)

private theorem liveName_isStr1_any_c {rt : BitVec 64} {H : LkHeapMap} {nm len w0 : BitVec 64}
    {n : LkName} {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m)
    (hn : LiveNameIn H nm n) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    lkCps lkNameIsStr1Spec (nm, len, w0, ()) Q m := by
  dsimp only [lkCps, lkNameIsStr1Spec]
  cases n with
  | anonymous => rw [hn, ite_eq_left (by decide)]; exact hQ 0#32
  | num _ _ =>
    rcases hn with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide)
      (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ 0#32)
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_; dsimp only
      cases pre with
      | anonymous =>
        rw [hpre, ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
        exact liveStr_eqU64Le_any_c hinv hs hlen hQ
      | str _ _ =>
        rcases hpre with ⟨_, _, hpc, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hpc.2.1)]; exact hQ 0#32
      | num _ _ =>
        rcases hpre with ⟨_, _, hpc, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hpc.2.1)]; exact hQ 0#32)

private theorem liveVLCtxChainWf_decl_type_ctor_c {rt : BitVec 64} {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) :
    ∀ {head : BitVec 64} {es : List (Option LkName × VLocalDecl)} {nodes : List LkLctxNode},
      LiveVLCtxChainWf env lkenv lps H head es → lkLctxChainAt (LiveNatIn H) m nodes head →
      ∀ id d, lkLctxChainLookup id.hash id nodes = d → d ≠ 0#64 →
        ∃ tag objs sc, ∃ hi : 3 < objs.length,
          LkTwoZoneCtor H LkPersistMap.empty d tag objs sc ∧
          ∃ R, (cell64 (d + 32#64) (objs[3]'hi) ⋆ R) m := by
  intro head es; induction es generalizing head with
  | nil =>
    intro nodes hch hAt id d hlu hne
    cases nodes with
    | nil => simp [lkLctxChainLookup] at hlu; exact absurd hlu.symm hne
    | cons _ _ =>
      dsimp only [lkLctxChainAt] at hAt; rw [hch] at hAt; exact absurd hAt.2.1 (by decide)
  | cons entry rest ih =>
    intro nodes hch hAt; rcases entry with ⟨fv?, decl⟩
    cases decl with
    | vlam ty' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
        hc, hdc, _, _, _, _, _, _, _, hrest⟩
      obtain ⟨_, _, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl] at hmNode
      cases nodes with
      | nil =>
        dsimp only [lkLctxChainAt] at hAt
        rcases hAt with h0 | hsc
        · exact absurd h0 hc.1
        · rw [hc.2.1] at hsc; cases hsc
      | cons nd tl =>
        rcases hAt with ⟨_, _, _, ⟨R2, hR2⟩, _, _, nxt, R4, hR4, htl⟩
        have hdpEq : nd.declPtr = dp :=
          Option.some.inj ((loadVal_cell64 hR2).symm.trans (loadVal_cell64 (by fperm hmNode)))
        have hnpEq : nxt = np :=
          Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmNode)))
        intro id d hlu hne; dsimp only [lkLctxChainLookup] at hlu
        by_cases hhit : nd.hashVal = id.hash
        · rw [ite_eq_left hhit] at hlu
          by_cases hnm : (nd.fvarName == id) = true
          · rw [ite_eq_left hnm] at hlu; subst hlu; subst hdpEq
            obtain ⟨R, hcell⟩ := liveCtor_field_cell64 hinv hdc (i := 3) (by simp)
            exact ⟨0, [idxp, fidp, unp, typ], [bi.toU8.toNat.toUInt8], by simp, hdc, ⟨R, hcell⟩⟩
          · rw [ite_eq_right hnm] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne
        · rw [ite_eq_right hhit] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne
    | vlet ty' val' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
        hc, hdc, _, _, _, _, _, _, _, _, _, _, hrest⟩
      obtain ⟨_, _, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl] at hmNode
      cases nodes with
      | nil =>
        dsimp only [lkLctxChainAt] at hAt
        rcases hAt with h0 | hsc
        · exact absurd h0 hc.1
        · rw [hc.2.1] at hsc; cases hsc
      | cons nd tl =>
        rcases hAt with ⟨_, _, _, ⟨R2, hR2⟩, _, _, nxt, R4, hR4, htl⟩
        have hdpEq : nd.declPtr = dp :=
          Option.some.inj ((loadVal_cell64 hR2).symm.trans (loadVal_cell64 (by fperm hmNode)))
        have hnpEq : nxt = np :=
          Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmNode)))
        intro id d hlu hne; dsimp only [lkLctxChainLookup] at hlu
        by_cases hhit : nd.hashVal = id.hash
        · rw [ite_eq_left hhit] at hlu
          by_cases hnm : (nd.fvarName == id) = true
          · rw [ite_eq_left hnm] at hlu; subst hlu; subst hdpEq
            obtain ⟨R, hcell⟩ := liveCtor_field_cell64 hinv hdc (i := 3) (by simp)
            exact ⟨1, [idxp, fidp, unp, typ, valp], [], by simp, hdc, ⟨R, hcell⟩⟩
          · rw [ite_eq_right hnm] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne
        · rw [ite_eq_right hhit] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne

private theorem sfb_split_multiHeap_head {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k m}
    (hm : SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64))
      (mR : Mem 64) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧
      (MultiHeapInv cfg.base.rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ F0) mR ∧
      (∀ regs' m', (MultiHeapInv cfg.base.rt regs' live ⋆ Eq mR) m' →
        SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m' ∧
        ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
          ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m') := by
  rcases hm with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
  let Rest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  have hsep : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      Rest) m := by dsimp only [Rest]; fperm hmem
  rcases sep_pure_l.mp hsep with ⟨_, hsep1⟩
  obtain ⟨w0, hmw0⟩ := lkZoneCore_unpack (by fperm hsep1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ Rest)) m)
  let F0 : Mem 64 → Prop :=
    lkRtMetaMem cfg.base.rt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ Rest
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmw0; dsimp only [F0]; fperm hmw0 :
    (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ (lkHeapObjsMem H w0.addrs ⋆ F0)) m)
  have hLift : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩
  refine ⟨w0.regs, w0.live, w0.addrs, mR, F0, w0.nd, w0.domH,
    fun q o hq => (w0.objWf q o (Or.inl hq)).2.2.2.2.2.1, hLift, hmR, fun regs' m' hm' => ?_⟩
  have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
  let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
      (allocMapUnion cs.bufLive A) 0 := { w0 with regs := regs' }
  have hcore' := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ Rest)
    (by dsimp only [LkZoneCoreData.mem, w', F0] at h1 ⊢; fperm h1)
  have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive A) ⋆ Rest) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore'⟩
  refine ⟨⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng,
    by dsimp only [Rest] at hmExt'; fperm hmExt'⟩,
    fun h ⟨R0, hR0⟩ => ?_⟩
  have hEq : h = dyn.head :=
    Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  rw [hEq]; dsimp only [Rest] at hmExt'; unfold lkTypeCheckerMem lkLocalCtxMem at hmExt'
  exact ⟨_, by fperm hmExt'⟩

private theorem sfb_objs_mem {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k m}
    (hm : SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m) :
    ∃ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧ (lkHeapObjsMem H addrs ⋆ F0) m := by
  obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, _⟩ := sfb_split_multiHeap_head hm
  exact ⟨addrs, F0 ⋆ MultiHeapInv cfg.base.rt regs live, hnd, hdom, hwfO,
    by have h1 := sep_mono_r (fun _ hx => by subst hx; exact hR) hLift; fperm h1⟩

private theorem sfu_getMap_wf_c {InBound bud env oc lkenv lps vVal fvSt H R_pin cs}
    (slot : SfCacheSlot)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs) :
    (sfGetMap cs slot).Wf ∧ SfMapState01 (sfGetMap cs slot).es ∧
      SfMapSemOk (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot)
        (sfGetMap cs slot).es := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    _, _, _, _, _, _, _, _⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›⟩

private theorem sfu_getPset_wf_c {InBound bud env oc lkenv lps vVal fvSt H R_pin cs}
    (slot : SfPsetSlot)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs) :
    (sfGetPset cs slot).Wf ∧ SfPsetState01 (sfGetPset cs slot).es ∧
      SfPsetSemOk (SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot)
        (sfGetPset cs slot).es ∧
      (∀ e ∈ (sfGetPset cs slot).es, e.state ≠ 0#64 →
        HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) := by
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w6, z6, s6, r6, w7, z7, s7, r7⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩

private theorem sfu_slot_entryOk_exprs_c {InBound bud env oc lkenv lps vVal fvSt H k val}
    (slot : SfCacheSlot)
    (h : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot k val) :
    (∃ kE, LiveExprIn H k kE) ∧ (∃ vE, LiveExprIn H val vE) := by
  cases slot <;> (rcases h with ⟨kE, vE, hk, hv, _⟩; exact ⟨⟨kE, hk⟩, ⟨vE, hv⟩⟩)

private theorem sfb_mapFind_head_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k}
    {slot : SfCacheSlot} {e eE m} {Q : Post [i64]}
    (hm : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ hit m', SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m' →
      (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
        ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m') →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ kP kE, LiveExprIn H kP kE ∧ kE.eqv eE = true ∧
          SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kP hit) →
      Q (hit, ()) m') :
    lkExprMapFindRcLiveSpec (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
  obtain ⟨hmsW, _, hmsS⟩ := sfu_getMap_wf_c slot hcs; let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    sfRestMapMem cs slot cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.base.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.base.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkExprMapHdrMem (slot.addr cfg.base.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m)
  have hLift : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩
  have hwf0 : LkMapHeapRcWf cfg.base.M w0.live H w0.addrs :=
    ⟨w0.nd, w0.domH, htc, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcs0 p o hp,
       hw.2.2.2.2.2.2⟩⟩
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn H p ke then Classical.choose h else .bvar 0
  refine ⟨cfg.base.M, H, keyOf, eE, w0.regs, w0.live, w0.rm, w0.addrs, ms.entries, ms.cap, ms.len,
    ms.es, ms.allocCap, Ftail, mR, hwf0, hLift, hmR, he,
    fun _ hne => ⟨(hmsW.2.2.2 hne).1, (hmsW.2.2.2 hne).2.1, fun ent hmE hsE _ => by
      have hex := (sfu_slot_entryOk_exprs_c slot (hmsS ent hmE hsE)).1
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
  let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
      (allocMapUnion cs.bufLive A) 0 := { w0 with regs := regs' }
  have hcore' := lkZoneCore_pack w'
    (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)
    (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
  have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore'⟩
  have h3 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
  have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
  rw [hsetEq] at h3
  have hmInv' : SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m' :=
    ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
      hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, by fperm h3⟩
  have hhd' : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m' := fun h ⟨R0, hR0⟩ => by
    have hEq : h = dyn.head :=
      Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    rw [hEq]; unfold lkTypeCheckerMem lkLocalCtxMem at h3; exact ⟨_, by fperm h3⟩
  refine hQ ret m' hmInv' hhd' fun hne2 hne0 => ?_
  rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, heqv, rfl⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · have hex := (sfu_slot_entryOk_exprs_c slot (hmsS ent hmE hsE)).1
    have hliveK : LiveExprIn H ent.key (keyOf ent.key) := by
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact ⟨ent.key, keyOf ent.key, hliveK, heqv, hmsS ent hmE hsE⟩

private theorem sfb_psetContains_defEq_head_spec
    {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k a b a' b' Aty m} {Q : Post [i32]}
    (hm : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m)
    (hda : denVOfHC InBound bud env oc lkenv lps v H Δ a a')
    (hdb : denVOfHC InBound bud env oc lkenv lps v H Δ b b')
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Aty ∨
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Aty)
    (hQ : ∀ r m', SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m' →
      (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
        ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m') →
      (r ≠ 2#32 → r ≠ 0#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' Aty) → Q (r, ()) m') :
    lkExprPsetContainsRcLiveSpec (cfg.base.rt, cfg.base.pool, cfg.base.st + 160#64, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  have hwfH := hm.to_heapWf
  obtain ⟨aE, ha, _, hcoha, htra⟩ := hda
  obtain ⟨bE, hb, _, hcohb, htrb⟩ := hdb
  rcases hm with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, _, hndH, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
  obtain ⟨hpsW, _, hpsS, _⟩ := sfu_getPset_wf_c .defEq hcs; let ps := cs.pDefEq
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    sfRestPsetMem cs .defEq cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      (ps.mem (cfg.base.st + 160#64) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus .defEq (by fperm hmem : (cs.mem cfg.base.st ⋆ _) m)
    dsimp only [TcTail, ps, SfPsetSlot.addr, sfGetPset] at h1 ⊢; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (cfg.base.st + 160#64) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfPsetState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.base.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkExprPsetHdrMem (cfg.base.st + 160#64) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Ftail)) m)
  have hLift : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩
  have hwf0 : LkMapHeapRcWf cfg.base.M w0.live H w0.addrs :=
    ⟨w0.nd, w0.domH, htc, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcs0 p o hp,
       hw.2.2.2.2.2.2⟩⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ee, LiveExprIn H p ee then Classical.choose h else .bvar 0
  refine ⟨cfg.base.M, H, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs, ps.entries, ps.cap,
    ps.len, ps.es, ps.allocCap, Ftail, mR, hwf0, hLift, hmR, ha, hb,
    fun _ hne => ⟨(hpsW.2.2.2 hne).1, (hpsW.2.2.2 hne).2.1, fun ent hmE hsE _ _ => by
      obtain ⟨eA, eB, hA, hB, _⟩ := hpsS ent hmE hsE
      dsimp only [exprOf]
      have hxA : ∃ ee, LiveExprIn H ent.a ee := ⟨eA, hA⟩
      have hxB : ∃ ee, LiveExprIn H ent.b ee := ⟨eB, hB⟩
      rw [dite_eq_left hxA, dite_eq_left hxB]
      exact ⟨Classical.choose_spec hxA, Classical.choose_spec hxB⟩⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
  let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
      (allocMapUnion cs.bufLive A) 0 := { w0 with regs := regs' }
  have hcore' := lkZoneCore_pack w'
    (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (cfg.base.st + 160#64) ⋆ TcTail)
    (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
  have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      (ps.mem (cfg.base.st + 160#64) ⋆ TcTail)) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore'⟩
  have h3 := sfTcCaches_pset_unfocus .defEq
    (by dsimp only [SfPsetSlot.addr, TcTail] at hmExt' ⊢; fperm hmExt')
  have hmInv' : SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m' :=
    ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
      hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, by fperm h3⟩
  have hhd' : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m' := fun h ⟨R0, hR0⟩ => by
    have hEq : h = dyn.head :=
      Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    rw [hEq]; unfold lkTypeCheckerMem lkLocalCtxMem at h3; exact ⟨_, by fperm h3⟩
  refine hQ ret m' hmInv' hhd' fun hne2 hne0 => ?_
  rcases hret with rfl | rfl | ⟨rfl, ent, hmE, hsE, hpairEqv⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · obtain ⟨eA, eB, hA, hB, hDef⟩ := hpsS ent hmE hsE
    have hEqA : exprOf ent.a = eA := by
      dsimp only [exprOf]; have hx : ∃ ee, LiveExprIn H ent.a ee := ⟨eA, hA⟩
      rw [dite_eq_left hx]; exact liveExprIn_func hwfH (Classical.choose_spec hx) hA
    have hEqB : exprOf ent.b = eB := by
      dsimp only [exprOf]; have hx : ∃ ee, LiveExprIn H ent.b ee := ⟨eB, hB⟩
      rw [dite_eq_left hx]; exact liveExprIn_func hwfH (Classical.choose_spec hx) hB
    rw [hEqA, hEqB] at hpairEqv
    rcases hpairEqv with ⟨h1e, h2e⟩ | ⟨h1e, h2e⟩
    · exact hDef Δ a' b' Aty hcompat (trExprCohSub_of_eqv (lkExpr_eqv_symm _ _ h1e) hcoha)
        (trExprCohSub_of_eqv (lkExpr_eqv_symm _ _ h2e) hcohb)
        (Or.inl ⟨trExprS_of_eqv (lkExpr_eqv_symm _ _ h1e) htra,
                 trExprS_of_eqv (lkExpr_eqv_symm _ _ h2e) htrb⟩) hT
    · exact hDef Δ a' b' Aty hcompat (trExprCohSub_of_eqv (lkExpr_eqv_symm _ _ h1e) hcohb)
        (trExprCohSub_of_eqv (lkExpr_eqv_symm _ _ h2e) hcoha)
        (Or.inr ⟨trExprS_of_eqv (lkExpr_eqv_symm _ _ h1e) htrb,
                 trExprS_of_eqv (lkExpr_eqv_symm _ _ h2e) htra⟩) hT

public section

/-! ## 1. Direct `0`-Boundary `SF-D3` (`66/66`) + `SF-4a` Live Mode-V Bundles -/

/-- **Direct `0`-Boundary `66/66` `SF-D3` Bundle (`sfAssembly_sfUnifiedBundle_compiled`)**:
discharges ALL `66` leaf fields (`32` Core + `34` State) of `SfUnifiedTcLowerCicBundle` directly
on the closed `804`-fn compiled environment `sfAssemblyCoreCompiledEnv Ψ` (ZERO mocks, ZERO
`hNoSyn`, ZERO `SfMapEvictSafe`, ZERO `LkDecDropSafe`!). -/
theorem sfAssembly_sfUnifiedBundle_compiled {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) :
    SfUnifiedTcLowerCicBundle cfg Ψ (sfAssemblyCoreCompiledEnv Ψ) :=
  sfUnifiedTcLowerCicBundle_of_env hMeta (sfAssemblyCore_compiledCalleeEnv Ψ)

/-- **Direct `SF-4a` Live Mode-V Native-Binary Wiring (`sfAssembly_modeV_nativeBinCb8`)**:
combines `sfAssembly_sfUnifiedBundle_compiled` (`804`-fn closed env) with
`sfUnifiedModeVAccelSound_of_nativeBinCb8` (`lk_sf_native_bin_cb_sound_bounded8`)! -/
theorem sfAssembly_modeV_nativeBinCb8
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {bins : List VerifiedNativeBin}
    {bud : VBudget} {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV) {Ψ : CodeSpecEnv}
    (hMeta : SfUnifiedCicMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfUnifiedCoreInv cfg fvSt H R A Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          ∃ (bin : VerifiedNativeBin) (_ : bin ∈ bins) (b0 b1 : ByteArray) (workCap : Nat)
            (h : LkExpr) (rc : UInt64),
            eE = lkMkEvalNativeBinRcApp C bin b0 b1 workCap h ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap) ∧
            (∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
              rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) ∧
            LiveExprIn H' r (C.lkUInt64 rc) ∧
            lkExprLC (C.lkUInt64 rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (C.lkUInt64 rc) ∧
            TrExprS env lkenv lps Δ (C.lkUInt64 rc) (C.vUInt64 rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h)
                (vMkEvalNativeBinRcApp C bin b0 b1 workCap h'))) →
        SfUnifiedCoreInv cfg fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A Δ lps k
          raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False)) :
    SfUnifiedTcLowerCicBundle cfg Ψ (sfAssemblyCoreCompiledEnv Ψ) ∧
    SfUnifiedModeVAccelSound cfg Ψ :=
  ⟨sfAssembly_sfUnifiedBundle_compiled hMeta,
   sfUnifiedModeVAccelSound_of_nativeBinCb8 cfg hMeta.castMeta hwf hpin hfaith hCb⟩

/-- Refined `lk_tc_check_level` on `SfUnifiedTcBodyAt` (any `LkExtFramed A F` state, including
top-level `AllocMap.empty`!) returning exact `LkHeapExt H H'` + `SfAssemblyHeapWf H` + live
`lkNameGenMem`! -/
theorem sfu_checkLevel_ext_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k u uE m} {Q : Post [i32]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hFr : LkExtFramed A F)
    (hm : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m)
    (hw : SfAssemblyHeapWf H) (hu : LiveLevelIn H u uE)
    (hQ : ∀ r H' m', LkHeapExt H H' → SfAssemblyHeapWf H' →
      SfUnifiedTcBodyAt cfg Ψ fvSt H' R A F Δ lps k m' →
      (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
        ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m') →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') :
    Γ "lk_tc_check_level" [i64, i64] [i32] (cfg.base.tc, u, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
  have hlpNe : dyn.lpP ≠ 0#64 := by
    cases lps with
    | nil => rw [hlp]; decide
    | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; exact hc.1
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  apply hEnv.hChkLvl
  refine ⟨dyn.lpP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  rw [ite_eq_right hlpNe]
  refine ⟨cfg.base.st, cfg.base.rt, cfg.base.pool, _,
    by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  refine ⟨cfg.base.rtNe, H, uE, lps, allocMapUnion cs.bufLive A, Frest, htc.1, hcs0, hu, hlp,
    hExtFr, by dsimp only [Frest]; fperm hmem, fun undef m1 h0 hne hm1 => ?_⟩
  have hm1B : SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m1 :=
    ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
      hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, by dsimp only [Frest] at hm1; fperm hm1⟩
  have hhd1 : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m1 := fun h ⟨R0, hh⟩ => by
    have hEq : h = dyn.head :=
      Option.some.inj ((loadVal_cell64 hh).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    rw [hEq]; dsimp only [Frest] at hm1; unfold lkTypeCheckerMem lkLocalCtxMem at hm1
    exact ⟨_, by fperm hm1⟩
  dsimp only
  by_cases hu0 : undef = 0#64
  · rw [ite_eq_left hu0]
    exact hQ 1#32 H m1 (LkHeapExt.refl H) hw hm1B hhd1 fun _ =>
      lkLevelToVLevel_of_paramsIn (h0 hu0)
  · rw [ite_eq_right hu0]
    have hfail : ∀ c e1 e2 nm, LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
        lkCps lkTcSetErrSpec (cfg.base.tc, c, e1, e2, nm, ()) (fun () m2 => Q (0#32, ()) m2) m1 :=
      fun c e1 e2 nm h1 h2 h3 =>
        sfu_setErr_ext_spec (c := c) hm1B hw h1 h2 h3 fun H' m' he' hw' hm' hhd' =>
          hQ 0#32 H' m' he' hw' hm' (fun h hh => hhd' h (hhd1 h hh)) fun h => absurd rfl h
    rcases hne hu0 with rfl | rfl | rfl | hsc | hlive
    · rw [ite_eq_left rfl]; exact hfail 15#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · rw [ite_eq_right (by decide), ite_eq_left rfl]
      exact hfail 4#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      exact hfail 13#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · have h2 : undef ≠ 2#64 := fun h => by rw [h] at hsc; cases hsc
      have h4 : undef ≠ 4#64 := fun h => by rw [h] at hsc; cases hsc
      have h6 : undef ≠ 6#64 := fun h => by rw [h] at hsc; cases hsc
      rw [ite_eq_right h2, ite_eq_right h4, ite_eq_right h6]
      exact hfail 13#32 0#64 0#64 undef (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl hsc))
    · by_cases h2 : undef = 2#64
      · rw [ite_eq_left h2]; exact hfail 15#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      · rw [ite_eq_right h2]; by_cases h4 : undef = 4#64
        · rw [ite_eq_left h4]
          exact hfail 4#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        · rw [ite_eq_right h4]; by_cases h6 : undef = 6#64
          · rw [ite_eq_left h6]
            exact hfail 13#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          · rw [ite_eq_right h6]
            exact hfail 13#32 0#64 0#64 undef (Or.inl rfl) (Or.inl rfl) hlive

/-- Refined `lk_tc_check_nat_size` on `SfUnifiedTcBodyAt` (`H' = H`). -/
theorem sfu_checkNatSize_sameHeap_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k nb m} {Q : Post [i32]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m)
    (hQ : ∀ r m', SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m' →
      (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
        ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m') → Q r m') :
    Γ "lk_tc_check_nat_size" [i64, i64] [i32] (cfg.base.tc, nb, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hfl, h11, h12, h13, h14, h15, h16, h17, hmem⟩
  have hhm : SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m :=
    ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      hfl, h11, h12, h13, h14, h15, h16, h17, hmem⟩
  apply hEnv.hChkNat
  refine ⟨cfg.base.natMax, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hlt : cfg.base.natMax.ult nb = true
  · rw [ite_eq_left hlt]
    dsimp only [lkCps, lkTcSetErrSpec]
    refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
      by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    by_cases herr : dyn.err ≠ 0#32
    · rw [ite_eq_left herr]; exact hQ (0#32, ()) m hhm (fun _ h => h)
    · rw [ite_eq_right herr]; intro m1 hm1
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      refine hQ (0#32, ()) m1 ⟨{ dyn with err := 16#32 }, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2,
        h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12, h13, h14, h15, h16, h17,
        by unfold lkTypeCheckerMem; fperm hm1⟩ ?_
      intro h ⟨R0, hR0⟩
      have heq : h = dyn.head :=
        Option.some.inj ((loadVal_cell64 hR0).symm.trans
          (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
      rw [heq]; unfold lkLocalCtxMem at hm1; exact ⟨_, by fperm hm1⟩
  · rw [ite_eq_right hlt]; exact hQ (1#32, ()) m hhm (fun _ h => h)

/-- Direct compiled-C0 `lk_tc_check_level` on `SfAssemblyInvH` whenever `LkExtFramed` holds
(unconditional at top-level `AllocMap.empty` and all attached `u64VecMem` states!). -/
theorem sfAssembly_checkLevel_of_extFramed {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H S Fr Δ lps k u uE m}
    {Q : Post [i32]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hlu : LiveLevelIn H u uE)
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_check_level" t2 [i32] (cfg.base.tc, u, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hb, hw, hp⟩ := hm
  exact sfu_checkLevel_ext_ok (sfAssemblyExt_lowerEnv Ψ Γalg) hFr hb hw hlu
    fun r H' m' he' hw' hb' hhd hr =>
      hQ r H' m' (borrowStepH_of_heapExt_c he')
        (sfAssemblyInvH_of_body hb' hw' fun h hh => hhd h (hp h hh)) hr

/-- Direct compiled-C0 `lk_env_find_rt` (`lkSfEnvFindRtLocalSpec`) on `SfAssemblyInvH`: pure
read-only same-heap (`H' = H`, `m' = m`) lookup directly from `lkEnvLiveMemVerCov` via
`lkEnvLiveMem_to_sfEnvFindLocal`, establishing BOTH `lkenv.find? nm = some ci` AND
`ci.name = nm` with **ZERO** extra assumptions (`[P2-3]`)! -/
theorem sfAssembly_envFindRt_local_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k envP nmP nm m}
    {Q : Post t1} {X : XPost}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (henvP : ∃ R4, (cell64 (cfg.base.st + 16#64) envP ⋆ R4) m)
    (hnm : LiveNameIn H nmP nm)
    (hQ : ∀ ci, (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H ci ciV ∧ ciV.name = nm ∧
      lkenv.find? nm = some ciV) → Q (ci, ()) m) :
    lkSfEnvFindRtLocalSpec (cfg.base.rt, cfg.base.pool, envP, nmP, ()) m Q X := by
  have hLH := sfAssemblyInvH_to_liveHeapInv hm
  have hwf := sfAssemblyInvH_to_heapWf hm
  rcases hm with ⟨_, _, ⟨dyn, cs, _, ngPfx, ngIdx, _, _, _, _, htc, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hmem⟩, _, _⟩
  have hEnvEq : envP = cfg.base.envP := by
    obtain ⟨R4, hR4⟩ := henvP
    exact Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst hEnvEq
  let RenvRest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  have hFenvVer : (lkEnvLiveMemVer H cfg.base.envP cfg.base.envVer lkenv ⋆ RenvRest) m := by
    have h0 :
        (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ RenvRest) m := by
      dsimp only [RenvRest]; fperm hmem
    obtain ⟨m1, m2, hu, hd, hev, hr⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, m2, hu, hd, lkEnvLiveMemVerCov_to_ver hev, hr⟩
  have hFenv : (lkEnvLiveMem H cfg.base.envP lkenv ⋆ RenvRest) m := by
    obtain ⟨m1, m2, hu, hd, hev, hr⟩ := sep_iff.mp hFenvVer
    exact sep_iff.mpr ⟨m1, m2, hu, hd, hev.1, hr⟩
  have hEnvPow : ∀ cap Rc, (cell64 (cfg.base.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hne0
    obtain ⟨mE, mF, huE, hdE, ⟨hE0, _, hPowE⟩, _⟩ := sep_iff.mp hFenvVer
    obtain ⟨_, _, cE, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩ := hE0
    have hcapEq : cap = cE := by
      unfold lkEnvStructMem at hmE
      obtain ⟨Fe1, hE1⟩ : ∃ Fe1, (cell64 (cfg.base.envP + 8#64) cE ⋆ Fe1) mE := ⟨_, by fperm hmE⟩
      have h1 : (cell64 (cfg.base.envP + 8#64) cE ⋆ (Fe1 ⋆ Eq mF)) m := by
        have h0 := sep_iff.mpr ⟨mE, mF, huE, hdE, hE1, rfl⟩; fperm h0
      exact Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 h1))
    subst hcapEq; exact hPowE cap _ (by unfold lkEnvStructMem at hmE; fperm hmE) hne0
  have hKeyEq : ∀ ciV, lkenv.find? nm = some ciV → ciV.name = nm := by
    intro ciV hfind
    obtain ⟨mE, _, _, _, hE0, _⟩ := sep_iff.mp hFenv
    obtain ⟨_, _, _, _, _, _, _, _, _, slots, _, _, _, _, hsnd, hcomp, _⟩ := hE0
    obtain ⟨ent, hmemE, hst, hnmE, _, _⟩ := hcomp nm ciV hfind
    obtain ⟨nm', ci', hnm', _, _, hciNm, hfind'⟩ := hsnd ent hmemE hst
    have hEqNm : nm' = nm := liveNameIn_func hwf hnm' hnmE
    rw [hEqNm, hfind] at hfind'; cases hfind'; exact hciNm.trans hEqNm
  exact lkEnvLiveMem_to_sfEnvFindLocal (pool := cfg.base.pool) (X := X)
    hLH htc.1 hnm hFenv hEnvPow fun ci hci =>
    hQ ci fun hne0 =>
      let ⟨ciV, hlive, hfind⟩ := hci hne0
      ⟨ciV, hlive, hKeyEq ciV hfind, hfind⟩

/-- Direct compiled-C0 `lk_env_find_rt` wrapped for `sfAssemblyExtEnv Ψ Γalg` (`[P2-3]`). -/
theorem sfAssembly_envFindRt_ext_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H S Fr Δ lps k envP nmP nm m}
    {Q : Post t1}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (henvP : ∃ R4, (cell64 (cfg.base.st + 16#64) envP ⋆ R4) m)
    (hnm : LiveNameIn H nmP nm)
    (hQ : ∀ ci H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nm ∧
        lkenv.find? nm = some ciV) → Q (ci, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_env_find_rt" t4 t1 (cfg.base.rt, cfg.base.pool, envP, nmP, ()) m Q
      (fun _ _ _ _ => False) :=
  sfAssemblyCore_lift_ext (sfAssemblyCore_extraCompiledSpecs Ψ).has_envFindRt _ _ _ _
    (sfAssembly_envFindRt_local_ok hm henvP hnm fun ci hci =>
      hQ ci H m (borrowStepH_refl_c S H) hm hci)

/-- Direct compiled-C0 raw `lk_expr_eqv` (`r ≠ 2 → r ≠ 0 → aE.eqv bE = true`, `[P2-3]`). -/
theorem sfAssembly_exprEqv_raw_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H S Fr Δ lps k a b aE bE m}
    {Q : Post [i32]} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → aE.eqv bE = true) → Q (r, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_expr_eqv" t4 [i32] (cfg.base.rt, cfg.base.pool, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, hu, hw, hp⟩
  apply sfAssemblyCore_lift_ext (sfAssemblyCore_compiledCalleeEnv Ψ).hExprEqvHeap
  dsimp only [lkExprEqvHeapSpec]
  have hwfH := hu.to_heapWf
  have htc : LkHeapTcWf cfg.base.M H := by
    rcases hu with ⟨_, _, _, _, _, _, _, _, _, htc, _⟩; exact htc
  obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRepack⟩ :=
    sfb_split_multiHeap_head hu
  refine ⟨cfg.base.M, H, addrs, F0, aE, bE, regs, live, mR, hnd, hdom, hwfH, hwfO, htc,
    hLift, hR, ha, hb, fun res regs' m' _ hm' hres => ?_⟩
  obtain ⟨hu', hhd'⟩ := hRepack regs' m' hm'
  refine hQ res H m' (borrowStepH_refl_c S H)
    ⟨fvSt, R, hu', hw, fun h hh => hhd' h (hp h hh)⟩ fun hne2 hne0 => ?_
  rcases hres with rfl | rfl
  · cases h : aE.eqv bE with
    | true => rfl
    | false => rw [h] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

/-- Direct compiled-C0 `lk_expr_pset_contains` on failure-cache slot `st + 184#64` (`[P2-3]`). -/
theorem sfAssembly_psetContains_fail_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k a b aE bE m}
    {Q : Post [i32]} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q (r, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_expr_pset_contains" t5 [i32]
      (cfg.base.rt, cfg.base.pool, cfg.base.st + 184#64, a, b, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, hu, hw, hp⟩
  apply sfAssemblyCore_lift_ext (sfAssemblyCore_compiledCalleeEnv Ψ).hPsetContRc
  dsimp only [lkExprPsetContainsRcLiveSpec]
  have hwfH := hu.to_heapWf
  rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, _, hndH, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
  obtain ⟨hpsW, _, hpsS, _⟩ := sfu_getPset_wf_c .fail hcs; let ps := cs.pFail
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    sfRestPsetMem cs .fail cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      (ps.mem (cfg.base.st + 184#64) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus .fail (by fperm hmem : (cs.mem cfg.base.st ⋆ _) m)
    dsimp only [TcTail, ps, SfPsetSlot.addr, sfGetPset] at h1 ⊢; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (cfg.base.st + 184#64) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, huM, hdM, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfPsetState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.base.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkExprPsetHdrMem (cfg.base.st + 184#64) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Ftail)) m)
  have hLift : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, huM, hdM, hmMH, rfl⟩
  have hwf0 : LkMapHeapRcWf cfg.base.M w0.live H w0.addrs :=
    ⟨w0.nd, w0.domH, htc, fun p o hp' =>
      let hw0 := w0.objWf p o (Or.inl hp')
      ⟨hw0.1, hw0.2.1, hw0.2.2.1, hw0.2.2.2.1, hw0.2.2.2.2.1, hw0.2.2.2.2.2.1, hcs0 p o hp',
       hw0.2.2.2.2.2.2⟩⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ee, LiveExprIn H p ee then Classical.choose h else .bvar 0
  refine ⟨cfg.base.M, H, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs, ps.entries, ps.cap,
    ps.len, ps.es, ps.allocCap, Ftail, mR, hwf0, hLift, hmR, ha, hb,
    fun _ hne => ⟨(hpsW.2.2.2 hne).1, (hpsW.2.2.2 hne).2.1, fun ent hmE hsE _ _ => by
      obtain ⟨⟨eA, hA⟩, ⟨eB, hB⟩⟩ := hpsS ent hmE hsE
      dsimp only [exprOf]
      have hxA : ∃ ee, LiveExprIn H ent.a ee := ⟨eA, hA⟩
      have hxB : ∃ ee, LiveExprIn H ent.b ee := ⟨eB, hB⟩
      rw [dite_eq_left hxA, dite_eq_left hxB]
      exact ⟨Classical.choose_spec hxA, Classical.choose_spec hxB⟩⟩,
    fun ret regs' m' _ hm' _ => ?_⟩
  have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
  let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 := { w0 with regs := regs' }
  have hcore' := lkZoneCore_pack w'
    (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (cfg.base.st + 184#64) ⋆ TcTail)
    (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
  have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      (ps.mem (cfg.base.st + 184#64) ⋆ TcTail)) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore'⟩
  have h3 := sfTcCaches_pset_unfocus .fail
    (by dsimp only [SfPsetSlot.addr, TcTail] at hmExt' ⊢; fperm hmExt')
  have hmInv' : SfUnifiedTcBodyAt cfg Ψ fvSt H R Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m' :=
    ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
      hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, by fperm h3⟩
  refine hQ ret m' ⟨fvSt, R, hmInv', hw, fun h hh => ?_⟩
  obtain ⟨R0, hR0⟩ := hp h hh
  have hEq : h = dyn.head :=
    Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  rw [hEq]; unfold lkTypeCheckerMem lkLocalCtxMem at h3; exact ⟨_, by fperm h3⟩

/-! ## 2. Candid Minimal `SF-D3` ↔ `SF-C2` Fixed-`Fr` / Unscoped-`S` Boundary -/

/-- **Candid Minimal `SF-D3` ↔ `SF-C2` Signature Boundary (`SfAssemblyCicRcBoundary`)**:
ALL **`38/54`** fields (`13/13` structural `inv_*` including `inv_lparams` & `inv_lctx_save` +
`25` compiled C0 externs!) of `SF-C2`'s `TcLowerCicInvH` are discharged 100% directly on
`SfAssemblyInvH` + `sfAssemblyExtEnv Ψ Γalg` from the zero-shadowing compiled environment!
This structure honestly isolates ONLY the `16` `Γext` extern fields where unmodified `SF-C2`'s
fixed-`Fr` / unscoped-`S` contract diverges from `SF-D3`'s `R`-indexed `SfUnifiedTcLowerCicBundle`
(while `sfAssembly_checkLevel_of_extFramed` and `UnivTcFullAssemblyWpTop`'s
`sfAssembly_dec_drop_owned_ok` directly discharge `lk_tc_check_level` and `lk_dec` from compiled
C0 on every `LkExtFramed` / `SfAssemblyDropOwned` state!). -/
structure SfAssemblyCicRcBoundary {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env) : Prop
    where
  inc_ok : ∀ H S Fr Δ lps k o m (Q : Post []), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', BorrowStepH S H H' → FreshOwnedH H H' S o →
      SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' → Q () m') →
    sfAssemblyExtEnv Ψ Γalg "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_drop_ok : ∀ H S Fr Δ lps k o m (Q : Post [i32]), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LkDecDropSafe H S o →
    (∀ r H' m', LkDecStep S o H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' → Q r m') →
    sfAssemblyExtEnv Ψ Γalg "lk_dec" t2 [i32] (cfg.base.rt, o, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ H S Fr Δ lps k u uE m (Q : Post [i32]), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u uE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_check_level" t2 [i32] (cfg.base.tc, u, ()) m Q
      (fun _ _ _ _ => False)
  levelMkSucc_ok : ∀ H S Fr Δ lps k u uE m (Q : Post t1), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u uE → LkDecDropSafe H S u →
    (∀ r H' m', ConsumingStep1H S H H' u r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveLevelIn H' r (.succ uE)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_level_mk_succ" t2 t1 (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False)
  exprMkSort_ok : ∀ H S Fr Δ lps k u uE m (Q : Post t1), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u uE → LkDecDropSafe H S u →
    (∀ r H' m', ConsumingStep1H S H H' u r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_sort" t2 t1 (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False)
  levelEquiv_ok : ∀ H S Fr Δ lps k u1 u2 u1E u2E m (Q : Post [i32]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u1 u1E → LiveLevelIn H u2 u2E →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps u1E = some l1 → lkLevelToVLevel lps u2E = some l2 → l1.Equiv l2) →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_level_is_equivalent" t4 [i32]
      (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ H S Fr Δ lps k mp kE kEE val valE m (Q : Post [i32]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H kE kEE → LiveExprIn H val valE →
    ((mp = cfg.base.st + 40#64 ∧ okV lps ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H Δ kEE val) ∨
     (mp = cfg.base.st + 64#64 ∧
        ((okV lps ∧ TcInferPostCastB InBound bud env oc lkenv lps v H Δ kEE val) ∨
         ∃ uE u', lkStripMData kEE = .sort uE ∧ lkLevelToVLevel lps uE = some u' ∧
           LiveExprIn H val (.sort (.succ uE)))) ∨
     ((mp = cfg.base.st + 88#64 ∨ mp = cfg.base.st + 112#64) ∧ okV lps ∧
        ∃ e' r' A,
          denVOfHC InBound bud env oc lkenv lps v H Δ kE e' ∧
          denVOfHC InBound bud env oc lkenv lps v H Δ val r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' → Q r m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_map_insert" t5 [i32]
      (cfg.base.rt, cfg.base.pool, mp, kE, val, ()) m Q (fun _ _ _ _ => False)
  psetInsert_ok : ∀ H S Fr Δ lps k ps a aE b bE m (Q : Post [i32]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE →
    ((ps = cfg.base.st + 160#64 ∧ okV lps ∧
        ∃ a' b' A,
          denVOfHC InBound bud env oc lkenv lps v H Δ a a' ∧
          denVOfHC InBound bud env oc lkenv lps v H Δ b b' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) ∨
     ps = cfg.base.st + 184#64) →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' → Q r m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_pset_insert" t5 [i32]
      (cfg.base.rt, cfg.base.pool, ps, a, b, ()) m Q (fun _ _ _ _ => False)
  mapFind_infer_sound : ∀ H S Fr Δ lps k (io : Bool) e eE m (Q : Post t1), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE → lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE →
    (∀ hit H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE hit) →
      Q (hit, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_map_find" t4 t1
      (cfg.base.rt, cfg.base.pool,
        if io = true then cfg.base.st + 64#64 else cfg.base.st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False)
  litType_ok : ∀ H S Fr Δ lps k lit l m (Q : Post t1), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveLitIn H lit l →
    (∀ ty H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (ty ≠ 0#64 → FreshOwnedH H H' S ty ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit l) ty) →
      Q (ty, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lit_type" t2 t1 (cfg.base.rt, lit, ()) m Q (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ H S Fr Δ lps k e e' m (Q : Post t1), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r e') →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_whnf_fvar" t2 t1 (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ H S Fr Δ lps k e e' A m (Q : Post t1), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ nxt H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (nxt ≠ 0#64 → FreshOwnedH H H' S nxt ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (nxt, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  accel_sound : ∀ H S Fr Δ lps k e e' A m (Q : Post t1), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ ar H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (ar ≠ 0#64 → FreshOwnedH H H' S ar ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ar, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  isBoolTrue_sound : ∀ H Fr Δ lps k e e' m (Q : Post [i32]), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' →
      (r ≠ 0#32 → e' = vBoolCtor true) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_is_bool_true" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatSucc_sound : ∀ H S Fr Δ lps k e eE m (Q : Post t1), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ (∀ uE, eE ≠ .sort uE) ∧
        ∀ e' A, denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
          ∃ p', denVOfHC InBound bud env oc lkenv lps v H' Δ r p' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p' (.const vNameNat []) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.app vNatSucc p')
              (.const vNameNat []) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
              (.forallE (.const vNameNat []) (.const vNameNat []))) →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_is_nat_succ" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  strLitToCtor_sound : ∀ H S Fr Δ lps k e e' A m (Q : Post t1), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_str_lit_to_ctor" t2 t1 (cfg.base.rt, e, ()) m Q
      (fun _ _ _ _ => False)

end

/-! ## 3. Master `TcLowerCicInvH` Assembly (`38` Direct Compiled C0 + `16` RC-Scope Boundary) -/

private theorem sfb_cic_syncEnv_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    {H Fr Δ lps k m} {Q : Post []}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q () m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_sync_env" t1 [] (cfg.base.tc, ()) m Q
      (fun _ _ _ _ => False) := by
  have hLow := sfAssemblyExt_lowerEnv Ψ Γalg
  have hmOrig := hm
  rcases hm with ⟨fvSt, R, hu, hw, hp⟩
  rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hmem⟩
  have h1 : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
         (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
         dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem)) m := by fperm hmem
  obtain ⟨mE, mR, huM, hdM, hEnv, hmR⟩ := sep_iff.mp h1
  obtain ⟨⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, _, _, _, _, hmE⟩, hUpVer, _⟩ := lkEnvLiveMemVerCov_to_ver hEnv
  have hveq : ver = cfg.base.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
  have hE' : (cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆
      (lkEnvStructMem cfg.base.envP entries cap len tomb qi tl ⋆
       cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) upGen ⋆
       (if cap = 0#64 then emp else lkEnvEntriesMem entries slots))) mE := by fperm hmE
  have hComb := sep_iff.mpr ⟨mE, mR, huM, hdM, hE', hmR⟩
  unfold lkTypeCheckerMem at hComb
  let Rsync : Mem 64 → Prop :=
    (lkEnvStructMem cfg.base.envP entries cap len tomb qi tl ⋆
     cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) upGen ⋆
     (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
    lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
    cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
    cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
    cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn.recD ⋆
    cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.base.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  apply hLow.hSyncEnv; dsimp only [lkTcSyncEnvSpec]
  refine ⟨cfg.base.st, cfg.base.envP, cfg.base.envVer,
    lkTcEnvVerTag cfg.base.envP cfg.base.envVer, Rsync, ?_, ?_⟩
  · rw [ite_eq_right hne]; dsimp only [Rsync]; fperm hComb
  · rw [ite_eq_left rfl]; exact hQ m hmOrig

private theorem sfb_cic_isLetFvar_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    {H Fr Δ lps k e eE m} {Q : Post [i32]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q r m') :
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_is_let_fvar" t2 [i32] (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hLow := sfAssemblyExt_lowerEnv Ψ Γalg
  have hmOrig := hm
  rcases hm with ⟨fvSt, R, hu, hw, hp⟩
  have hinv := hu.to_liveHeapInv; have hwfH := hu.to_heapWf
  rcases hu with ⟨dyn, cs, R_pin, _, _, _, _, _, _, htc, _, _, _, _, _, _, _, _, hndV, hch, _, _, _,
    _, hmem⟩
  apply hLow.hIsLet; dsimp only [lkLctxIsLetFvarSpec, lkCps, lkLctxFindDeclFvarSpec]
  have heP := liveExpr_ptr_props he
  have hnotBad : ¬ (cfg.base.tc + 8#64 = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true) := by
    intro h; rcases h with h0 | h1 | h2
    · exact cfg.base.tc8Ne h0
    · exact heP.1 h1
    · rw [heP.2.1] at h2; cases h2
  rw [ite_eq_right hnotBad]
  cases eE with
  | fvar id =>
    rcases he with ⟨fidp, hc, hfid⟩
    obtain ⟨hdr, _, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    refine ⟨hdr, _, by fperm hmE, ?_⟩
    rw [ite_eq_right (by rw [htag1]; decide)]
    obtain ⟨F1, hfidCell⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    refine ⟨fidp, F1, hfidCell, ?_⟩
    have hfidNe : fidp ≠ 0#64 := by
      cases id with
      | anonymous => rw [hfid]; decide
      | str _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
      | num _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
    dsimp only [lkLctxFindDeclSpec]
    rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne hfidNe)]
    obtain ⟨nodes, hchainAt, _, hsem⟩ := liveVLCtxChainWfCastB_to_chainAt hinv
      hMeta.castMeta.metaCast.closed hMeta.castMeta.curIdx_lt hndV hch
    have hlcMem : ∃ Rctx,
        (lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆ Rctx) m := by
      unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
    obtain ⟨Rctx, hRctx⟩ := hlcMem
    refine ⟨LiveNatIn H, id, dyn.head, dyn.numIdx, cfg.base.pool, nodes, Rctx,
      lkNatPairCompat_of_liveHeapInv hinv htc.1, lkNameMemAt_det_of_wf hwfH,
      liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchainAt, ?_⟩
    by_cases hd0 : lkLctxChainLookup id.hash id nodes = 0#64
    · rw [ite_eq_left hd0]; exact hQ (0#32, ()) m hmOrig
    · rw [ite_eq_right hd0]
      obtain ⟨dhdr, _, _, _, _, _, hdNs, ⟨Rh, hmH⟩, _⟩ := hsem id _ rfl hd0
      dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdNs]; decide)]
      exact ⟨dhdr, Rh, hmH, hQ _ m hmOrig⟩
  | bvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    have hct : ∃ tag objs sc, tag ≠ 1 ∧ LkTwoZoneCtor H LkPersistMap.empty e tag objs sc := by
      first
      | (rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
    obtain ⟨_, _, _, ht1, hc⟩ := hct
    obtain ⟨hdr, _, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
    have hne1 : hdr.tag ≠ 1#8 := fun h => ht1 (by rw [← htag, h]; rfl)
    exact ⟨hdr, _, by fperm hmE, by rw [ite_eq_left hne1]; exact hQ (0#32, ()) m hmOrig⟩

private theorem sfb_cic_isEagerReduce_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    {H Fr Δ lps k e eE m} {Q : Post [i32]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q r m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_is_eager_reduce" t1 [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hLow := sfAssemblyExt_lowerEnv Ψ Γalg
  have hmOrig := hm
  rcases hm with ⟨_, _, hu, _, _⟩
  have hinv := hu.to_liveHeapInv
  obtain ⟨hd, fnE, revP, _, _, hhd, _, _, _, hsp, _⟩ := liveExpr_appSpine hinv he
  apply hLow.hIsEager; dsimp only [lkTcIsEagerReduceSpec]
  refine ⟨hd, revP.length, hsp, ?_⟩; dsimp only
  by_cases hn2 : BitVec.ofNat 64 revP.length ≠ 2#64
  · rw [ite_eq_left hn2]; exact hQ (0#32, ()) m hmOrig
  · rw [ite_eq_right hn2]; refine ⟨hd, revP.length, hsp, ?_⟩
    refine liveExpr_objTag_ctor hinv hhd fun t _ _ h4 _ _ => ?_; dsimp only
    by_cases ht4 : t ≠ 4#32
    · rw [ite_eq_left ht4]; exact hQ (0#32, ()) m hmOrig
    · rw [ite_eq_right ht4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
      rcases hhd with ⟨nmp, _, hc, hnm, _, _⟩
      refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_; dsimp only
      cases nm with
      | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ (0#32, ()) m hmOrig
      | num _ _ =>
        rcases hnm with ⟨_, _, hnc, _, _⟩
        rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
        exact liveCtor_objTag hinv hnc (by decide)
          (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ (0#32, ()) m hmOrig)
      | str pre bs =>
        rcases hnm with ⟨pp, sp, hnc, _, hs⟩
        rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
        refine liveCtor_objTag hinv hnc (by decide) (by
          dsimp only; rw [ite_eq_right (by decide)]
          refine liveCtor_ctorGet hinv hnc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
          dsimp only
          by_cases hp0 : (pp &&& 1#64) = 0#64
          · rw [ite_eq_left hp0]; exact hQ (0#32, ()) m hmOrig
          · rw [ite_eq_right hp0]
            refine liveCtor_ctorGet hinv hnc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
            exact liveStr_eqU64Le_any_c hinv hs (by decide) fun r => hQ (r, ()) m hmOrig)

private theorem sfb_cic_isStrOfList_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    {H Fr Δ lps k s sE m} {Q : Post [i32]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hs : LiveExprIn H s sE)
    (hQ : ∀ r m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q r m') :
    sfAssemblyExtEnv Ψ Γalg "lk_is_str_oflist_app" t1 [i32] (s, ()) m Q
      (fun _ _ _ _ => False) := by
  have hLow := sfAssemblyExt_lowerEnv Ψ Γalg
  have hmOrig := hm
  rcases hm with ⟨_, _, hu, _, _⟩
  have hinv := hu.to_liveHeapInv
  apply hLow.hStrOfList; dsimp only [lkIsStrOfListAppSpec]
  have hsP := liveExpr_ptr_props hs
  rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hsP.1 h0;
                        exact h1 (isTaggedScalar_false_and1 hsP.2.1))]
  refine liveExpr_objTag_ctor hinv hs fun t _ _ _ h5 _ => ?_; dsimp only
  by_cases ht5 : t ≠ 5#32
  · rw [ite_eq_left ht5]; exact hQ (0#32, ()) m hmOrig
  · rw [ite_eq_right ht5]; obtain ⟨f, a, rfl⟩ := h5 (Decidable.of_not_not ht5)
    rcases hs with ⟨fp, _, hc, hf, _⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := fp) (by simp) (by decide) rfl ?_; dsimp only
    have hfP := liveExpr_ptr_props hf
    rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hfP.1 h0;
                          exact h1 (isTaggedScalar_false_and1 hfP.2.1))]
    refine liveExpr_objTag_ctor hinv hf fun ft _ _ hf4 _ _ => ?_; dsimp only
    by_cases hft : ft ≠ 4#32
    · rw [ite_eq_left hft]; exact hQ (0#32, ()) m hmOrig
    · rw [ite_eq_right hft]; obtain ⟨nm, us, rfl⟩ := hf4 (Decidable.of_not_not hft)
      rcases hf with ⟨nmp, usp, hfc, hnm, _, _⟩
      refine liveCtor_ctorGet hinv hfc (i := 1) (v := usp) (by simp) (by decide) rfl ?_
      dsimp only
      by_cases hus : (usp &&& 1#64) = 0#64
      · rw [ite_eq_left hus]; exact hQ (0#32, ()) m hmOrig
      · rw [ite_eq_right hus]
        refine liveCtor_ctorGet hinv hfc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
        dsimp only
        cases nm with
        | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ (0#32, ()) m hmOrig
        | num _ _ =>
          rcases hnm with ⟨_, _, hnc, _, _⟩
          rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
          exact liveCtor_objTag hinv hnc (by decide)
            (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ (0#32, ()) m hmOrig)
        | str pre bs =>
          rcases hnm with ⟨pp, sp, hnc, hpre, hstr⟩
          rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
          refine liveCtor_objTag hinv hnc (by decide) (by
            dsimp only; rw [ite_eq_right (by decide)]
            refine liveCtor_ctorGet hinv hnc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
            refine liveName_isStr1_any_c hinv hpre (by decide) fun isS => ?_; dsimp only
            by_cases hs0' : isS = 0#32
            · rw [ite_eq_left hs0']; exact hQ (0#32, ()) m hmOrig
            · rw [ite_eq_right hs0']
              refine liveCtor_ctorGet hinv hnc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
              exact liveStr_eqU64Le_any_c hinv hstr (by decide) fun r => hQ (r, ()) m hmOrig)

private theorem sfb_cic_ctorGet_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    {H Fr Δ lps k o eE idx m} {Q : Post t1}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H o eE)
    (hidx : idx.toNat < lkExprNumObjFields eE)
    (hQ : ∀ val m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' →
      (∀ {S}, HeapClosed H S → S o → S val) →
      (idx = 0#32 → ∀ uE, eE = .sort uE → LiveLevelIn H val uE) →
      (idx = 0#32 → ∀ l, eE = .lit l → LiveLitIn H val l) →
      (idx = 1#32 → ∀ md ch, eE = .mdata md ch → LiveExprIn H val ch) →
      (idx = 0#32 → ∀ f a, eE = .app f a → LiveExprIn H val f) →
      (idx = 1#32 → ∀ f a, eE = .app f a → LiveExprIn H val a) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val b) →
      (idx = 2#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val ve) →
      (idx = 3#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val b) →
      (idx = 0#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNameIn H val sn) →
      (idx = 1#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNatIn H val i) →
      (idx = 2#32 → ∀ sn i pe, eE = .proj sn i pe → LiveExprIn H val pe) →
      Q (val, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q
      (fun _ _ _ _ => False) := by
  have hHasGet : (sfAssemblyExtEnv Ψ Γalg).Has "lk_ctor_get" lkCtorGetSpec :=
    lkTcStateLiveCert_has_envRt (by mem_spec_c lkEnvRuntimeSpecs)
  rcases hm with ⟨fvSt, R, hu, hw, hp⟩
  have hctor : ∃ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty o tag objs sc ∧
      objs.length = lkExprNumObjFields eE := by
    cases eE <;> first
      | (rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, hc, rfl⟩)
      | (rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, _, hc, rfl⟩)
      | (rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, hc, rfl⟩)
      | (rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, hc, rfl⟩)
  obtain ⟨tag, objs, sc, hc, hlen⟩ := hctor
  have hi : idx.toNat < objs.length := hlen ▸ hidx
  rcases hc with ⟨h0, hns, ⟨obj, hobj, htag, hoth, hpay⟩ | ⟨_, hpe, _⟩⟩
  · obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_ctor_field hu.to_liveHeapInv hobj hpay hi
    have hclVal : ∀ {S}, HeapClosed H S → S o → S (objs[idx.toNat]'hi) := fun hcl hSo =>
      hcl o _ hSo (Or.inl ⟨tag, objs, sc, ⟨h0, hns, Or.inl ⟨obj, hobj, htag, hoth, hpay⟩⟩,
        List.getElem_mem hi⟩)
    have hgetDet : ∀ {t' objs' sc'}, LkTwoZoneCtor H LkPersistMap.empty o t' objs' sc' →
        objs' = objs := fun hc' => by
      rcases hc' with ⟨_, _, ⟨obj', hobj', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩
      · rw [hobj] at hobj'; injection hobj' with hEq; subst hEq
        rw [hpay] at hpay'; injection hpay' with hO _; exact hO.symm
      · cases hp'
    apply hHasGet; dsimp only [lkCtorGetSpec]
    refine ⟨objs[idx.toNat]'hi, R0, hR0, hQ _ m ⟨fvSt, R, hu, hw, hp⟩ hclVal
      (fun hi0 uE hE => by
        subst hE; rcases he with ⟨_, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq; subst hi0
        exact h1)
      (fun hi0 l hE => by
        subst hE; rcases he with ⟨_, hc', h1⟩; have hEq := hgetDet hc'; subst hEq; subst hi0
        exact h1)
      (fun hi1 md ch hE => by
        subst hE; rcases he with ⟨_, _, hc', _, h1⟩; have hEq := hgetDet hc'; subst hEq; subst hi1
        exact h1)
      (fun hi0 f a hE => by
        subst hE; rcases he with ⟨_, _, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq; subst hi0
        exact h1)
      (fun hi1 f a hE => by
        subst hE; rcases he with ⟨_, _, hc', _, h1⟩; have hEq := hgetDet hc'; subst hEq; subst hi1
        exact h1)
      (fun hi1 nm d b bi hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi1; exact h1)
      (fun hi2 nm d b bi hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, _, h1⟩; have hEq := hgetDet hc'; subst hEq
        subst hi2; exact h1)
      (fun hi2 nm ty ve b nd hE => by
        subst hE; rcases he with ⟨_, _, _, _, hc', _, _, h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi2; exact h1)
      (fun hi3 nm ty ve b nd hE => by
        subst hE; rcases he with ⟨_, _, _, _, hc', _, _, _, h1⟩; have hEq := hgetDet hc'; subst hEq
        subst hi3; exact h1)
      (fun hi0 sn i pe hE => by
        subst hE; rcases he with ⟨_, _, _, hc', h1, _, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi0; exact h1)
      (fun hi1 sn i pe hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi1; exact h1)
      (fun hi2 sn i pe hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, _, h1⟩; have hEq := hgetDet hc'; subst hEq
        subst hi2; exact h1)⟩
  · cases hpe

private theorem sfb_cic_litEq_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    {H Fr Δ lps k l1 l2 v1 v2 m} {Q : Post [i32]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (h1 : LiveLitIn H l1 v1) (h2 : LiveLitIn H l2 v2)
    (hQ : ∀ r m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → (r ≠ 0#32 → v1 = v2) → Q (r, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_lit_eq" t3 [i32] (cfg.base.pool, l1, l2, ()) m Q
      (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hHasLitEq : (sfAssemblyExtEnv Ψ Γalg).Has "lk_lit_eq" lkLitEqSpec :=
    sfAssemblyCore_lift_ext hC.hRtCore.litEq_has
  have hmOrig := hm
  rcases hm with ⟨_, _, hu, _, _⟩
  apply hHasLitEq; dsimp only [lkLitEqSpec]
  have hwfH := hu.to_heapWf
  have htc : LkHeapTcWf cfg.base.M H := by
    rcases hu with ⟨_, _, _, _, _, _, _, _, _, htc, _⟩; exact htc
  by_cases heq : l1 = l2
  · rw [ite_eq_left heq]; subst heq; exact hQ 1#32 m hmOrig fun _ => liveLitIn_func hwfH h1 h2
  · rw [ite_eq_right heq]
    obtain ⟨addrs, F0, hnd, hdom, hwfO, hObjsM⟩ := sfb_objs_mem hu
    have hLit1 := lkHeapObjsMem_to_literalMemAt hdom hwfO hObjsM h1
    have hLit2 := lkHeapObjsMem_to_literalMemAt hdom hwfO hObjsM h2
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO htc.1 hObjsM
    cases v1 <;> cases v2
    · rename_i n1 n2
      rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, hn1⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, hn2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_left ht1]
      obtain ⟨Rnp, hRnp⟩ := hNC.1 np1 np2 n1 n2 hn1 hn2
      refine ⟨n1, n2, Rnp, hRnp, ?_⟩
      by_cases hne : n1 = n2
      · subst hne; exact hQ _ m hmOrig fun _ => rfl
      · rw [ite_eq_right hne]; dsimp only; rw [ite_eq_right (by intro hc; exact hc rfl)]
        exact hQ 0#32 m hmOrig fun hc => absurd rfl hc
    · rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]; exact hQ 0#32 m hmOrig fun hc => absurd rfl hc
    · rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]; exact hQ 0#32 m hmOrig fun hc => absurd rfl hc
    · rename_i s1 s2
      rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, hs1⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, hs2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_right (by rw [ht1]; decide)]
      dsimp only [lkStringEqSpec]
      by_cases hsp : sp1 = sp2
      · rw [ite_eq_left hsp]; subst hsp
        have hsEq : s1 = s2 := by
          rcases hs1 with ⟨hl1, _, hms1⟩; rcases hs2 with ⟨hl2, _, hms2⟩
          have hlenEq : s1.length = s2.length := by
            have hbv := congrArg BitVec.toNat (upCell64_det
              (⟨_, by fperm hms1⟩ : UpCell64 m (sp1 + 8#64) (BitVec.ofNat 64 (s1.length + 1)))
              (⟨_, by fperm hms2⟩ : UpCell64 m (sp1 + 8#64) (BitVec.ofNat 64 (s2.length + 1))))
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hbv; omega
          apply List.ext_getElem hlenEq; intro i hi1 hi2
          obtain ⟨_, ha⟩ := bytes_get_cell hi1 (by omega)
            (by fperm hms1 : (bytes (sp1 + 32#64) s1 ⋆ _) m)
          obtain ⟨_, hb⟩ := bytes_get_cell hi2 (by omega)
            (by fperm hms2 : (bytes (sp1 + 32#64) s2 ⋆ _) m)
          have h8 := (loadVal_cell (t := i8) (by decide) ha).symm.trans
            (loadVal_cell (t := i8) (by decide) hb)
          exact UInt8.eq_of_toBitVec_eq (Option.some.inj h8)
        subst hsEq; exact hQ 1#32 m hmOrig fun _ => rfl
      · rw [ite_eq_right hsp]
        refine ⟨s1, s2, hs1, hs2, hQ _ m hmOrig fun hne => ?_⟩
        cases hbe : (s1 == s2) with
        | true => rw [beq_iff_eq.mp hbe]
        | false => rw [hbe] at hne; exact absurd rfl hne

private theorem sfb_cic_lctxFindDeclFvar_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    {H Fr Δ lps k e id m} {Q : Post t1}
    (_ : okV lps) (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (he : LiveExprIn H e (.fvar id))
    (hQ : ∀ d m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' →
      (d ≠ 0#64 → ∀ k1 m1 (Q1 : Post t1), SfAssemblyInvH cfg Ψ H Fr Δ lps k1 m1 →
        (∀ ty m2, SfAssemblyInvH cfg Ψ H Fr Δ lps k1 m2 →
          TcInferPostCastB InBound bud env oc lkenv lps v H Δ (.fvar id) ty →
          Q1 (ty, ()) m2) →
        sfAssemblyExtEnv Ψ Γalg "lk_ctor_get" [i64, i32] t1 (d, 3#32, ()) m1 Q1
          (fun _ _ _ _ => False)) →
      Q (d, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_find_decl_fvar" t2 t1 (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hLow := sfAssemblyExt_lowerEnv Ψ Γalg
  have hHasGet : (sfAssemblyExtEnv Ψ Γalg).Has "lk_ctor_get" lkCtorGetSpec :=
    lkTcStateLiveCert_has_envRt (by mem_spec_c lkEnvRuntimeSpecs)
  rcases hm with ⟨fvSt, R, hu, hw, hp⟩
  have hinv := hu.to_liveHeapInv; have hwfH := hu.to_heapWf
  have huOrig := hu
  rcases hu with ⟨dyn, cs, R_pin, _, _, _, _, _, _, htc, _, _, _, _, _, _, _, _, hndV, hch, _, _, _,
    _, hmem⟩
  apply hLow.hFindFvar; dsimp only [lkLctxFindDeclFvarSpec]
  rcases he with ⟨fidp, hc, hfid⟩
  have hnotBad : ¬ (cfg.base.tc + 8#64 = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true) := by
    intro h; rcases h with h0 | h1 | h2
    · exact cfg.base.tc8Ne h0
    · exact hc.1 h1
    · rw [hc.2.1] at h2; cases h2
  rw [ite_eq_right hnotBad]
  obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
  have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
  refine ⟨hdr, _, by fperm hmE, ?_⟩
  rw [ite_eq_right (by rw [htag1]; decide)]
  obtain ⟨F1, hfidCell⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
  refine ⟨fidp, F1, hfidCell, ?_⟩
  have hfidNe : fidp ≠ 0#64 := by
    cases id with
    | anonymous => rw [hfid]; decide
    | str _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
    | num _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
  dsimp only [lkLctxFindDeclSpec]
  rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne hfidNe)]
  obtain ⟨nodes, hchainAt, _, hsem⟩ := liveVLCtxChainWfCastB_to_chainAt hinv
    hMeta.castMeta.metaCast.closed hMeta.castMeta.curIdx_lt hndV hch
  have hlcMem : ∃ Rctx,
      (lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆ Rctx) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨Rctx, hRctx⟩ := hlcMem
  refine ⟨LiveNatIn H, id, dyn.head, dyn.numIdx, cfg.base.pool, nodes, Rctx,
    lkNatPairCompat_of_liveHeapInv hinv htc.1, lkNameMemAt_det_of_wf hwfH,
    liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchainAt, ?_⟩
  refine hQ (lkLctxChainLookup id.hash id nodes) m ⟨fvSt, R, huOrig, hw, hp⟩
    fun hd0 k1 m1 Q1 ⟨fvSt1, R1, hu1, hw1, hp1⟩ hQ1 => ?_
  obtain ⟨_, typ, tyE, e', ty', u, _, _, ⟨Rt0, hdTyp⟩, htyLive, htyLC, htyCoh, hlu,
    htyTr, heT, hBu, htySort, _⟩ := hsem id _ rfl hd0
  obtain ⟨dtag, dobjs, dsc, dhi, hdc, ⟨Rt1, hdTyp1⟩⟩ :=
    liveVLCtxChainWf_decl_type_ctor_c hinv (liveVLCtxChainWfCastB_to_chainWf hch)
      hchainAt id _ rfl hd0
  have htypEq : dobjs[3]'dhi = typ :=
    Option.some.inj ((loadVal_cell64 hdTyp1).symm.trans (loadVal_cell64 hdTyp))
  exact hHasGet _ _ _ _ (liveCtor_ctorGet hu1.to_liveHeapInv hdc (i := 3) (v := typ)
    dhi (by decide) htypEq (hQ1 typ m1 ⟨fvSt1, R1, hu1, hw1, hp1⟩
      ⟨tyE, e', ty', u, htyLive, htyLC, htyCoh [] (by simpa using hndV),
        .fvar hlu htyTr heT, .fvar hlu, htyTr, heT, hBu, htySort⟩))

private theorem sfb_cic_isNatZero_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    {H Fr Δ lps k e e' m} {Q : Post [i32]}
    (_ : okV lps) (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' →
      (r ≠ 0#32 → e' = vNatZero) → Q (r, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_is_nat_zero" t1 [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hLow := sfAssemblyExt_lowerEnv Ψ Γalg
  have hmOrig := hm
  rcases hm with ⟨_, _, hu, _, _⟩
  have hinv := hu.to_liveHeapInv; have hwfH := hu.to_heapWf
  obtain ⟨eE, he, _, _, htr⟩ := hd
  apply hLow.hNatZ; dsimp only [lkTcIsNatZeroSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ h9 => ?_; dsimp only
  by_cases ht9 : t = 9#32
  · rw [ite_eq_left ht9]; obtain ⟨l, rfl⟩ := h9 ht9; rcases he with ⟨lp, hc, hl⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := lp) (by simp) (by decide) rfl ?_
    cases l with
    | strVal _ =>
      rcases hl with ⟨_, hlc, _⟩
      exact liveCtor_objTag hinv hlc (by decide)
        (by dsimp only; rw [ite_eq_right (by decide)]; exact hQ 0#32 m hmOrig fun h => absurd rfl h)
    | natVal n =>
      rcases hl with ⟨np, hlc, hn⟩
      refine liveCtor_objTag hinv hlc (by decide) (by
        dsimp only; rw [ite_eq_left rfl]
        refine liveCtor_ctorGet hinv hlc (i := 0) (v := np) (by simp) (by decide) rfl ?_; dsimp only
        refine hQ _ m hmOrig fun hr0 => ?_
        have hnp1 : np = 1#64 :=
          Classical.byContradiction fun h => by rw [ite_eq_right h] at hr0; exact hr0 rfl
        have hn0 : n = 0 := by
          have := liveNatIn_toProjIdx hwfH hn; rw [hnp1] at this; exact (this (by decide)).symm
        subst hn0; cases htr; rfl)
  · rw [ite_eq_right ht9]
    by_cases ht4 : t = 4#32
    · rw [ite_eq_left ht4]; obtain ⟨nm, us, rfl⟩ := h4 ht4
      rcases he with ⟨nmp, usp, hc, hnm, hus, _⟩
      refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
      refine sfu_liveName_isNatOp hinv hnm fun op h16 _ => ?_; dsimp only
      by_cases hop : op = 16#32
      · rw [ite_eq_left hop]; have hnmEq := h16 hop
        refine liveCtor_ctorGet hinv hc (i := 1) (v := usp) (by simp) (by decide) rfl ?_; dsimp only
        refine hQ _ m hmOrig fun hr0 => ?_
        have hsc : (usp &&& 1#64) ≠ 0#64 :=
          Classical.byContradiction fun h => by rw [ite_eq_right h] at hr0; exact hr0 rfl
        have husNil : us = [] := by
          cases us with
          | nil => rfl
          | cons _ _ =>
            rcases hus with ⟨_, _, huc, _, _⟩
            exact absurd (isTaggedScalar_false_and1 huc.2.1) hsc
        subst hnmEq; subst husNil; cases htr with
        | const hl => simp [lkLevelsToVLevels] at hl; subst hl; rfl
      · rw [ite_eq_right hop]; exact hQ 0#32 m hmOrig fun h => absurd rfl h
    · rw [ite_eq_right ht4]; exact hQ 0#32 m hmOrig fun h => absurd rfl h

private theorem sfb_cic_inv_lparams_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lpsOld lpsNew lp k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m)
    (hlpNew : LiveLpsIn H lp lpsNew) (hEqLps : lpsNew = lpsOld) :
    ∃ prevLp R, (cell64 (cfg.base.tc + 40#64) prevLp ⋆ R) m ∧ LkLiveObjAtH H prevLp ∧
      (∀ m1, (cell64 (cfg.base.tc + 40#64) lp ⋆ R) m1 →
        SfAssemblyInvH cfg Ψ H Fr Δ lpsNew k m1) ∧
      (∀ H' S' k' m2, LiveFootprint H S' → S' prevLp → LkHeapLeOn S' H H' →
        SfAssemblyInvH cfg Ψ H' Fr Δ lpsNew k' m2 →
        ∃ curLp R2, (cell64 (cfg.base.tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.base.tc + 40#64) prevLp ⋆ R2) m3 →
            SfAssemblyInvH cfg Ψ H' Fr Δ lpsOld k' m3) := by
  subst hEqLps
  rcases hm with ⟨fvSt, R, hu, hw, hp⟩
  rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hfl, h11, h12, h13, h14, h15, hlp, h17, hmem⟩
  have hlpLive : LkLiveObjAtH H dyn.lpP := by
    cases lpsNew with
    | nil => rw [hlp]; exact Or.inr (Or.inl (by decide))
    | cons _ _ =>
      rcases hlp with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hpe
  refine ⟨dyn.lpP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, hlpLive,
    fun m1 hm1 => ?_, fun H' S' k' m2 hfp hSprev hle ⟨fvSt2, R2, hu2, hw2, hp2⟩ => ?_⟩
  · refine ⟨fvSt, R, ⟨{ dyn with lpP := lp }, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5,
      h6, h7, h8, h9, h10, hfl, h11, h12, h13, h14, h15, hlpNew, h17,
      by unfold lkTypeCheckerMem; fperm hm1⟩, hw, fun h hh => ?_⟩
    obtain ⟨R0, hR0⟩ := hp h hh
    have hEq : h = dyn.head :=
      Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    rw [hEq]; unfold lkLocalCtxMem at hm1; exact ⟨_, by fperm hm1⟩
  · have hlp' : LiveLpsIn H' dyn.lpP lpsNew := liveLpsIn_mono_on hle hfp.1 hSprev hlp
    rcases hu2 with ⟨dyn2, cs2, R_pin2, ngPfx2, ngIdx2, pfxNm2, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, afl, a11, a12, a13, a14, a15, _, a17, hmem2⟩
    refine ⟨dyn2.lpP, _, by unfold lkTypeCheckerMem at hmem2; fperm hmem2, fun m3 hm3 =>
      ⟨fvSt2, R2, ⟨{ dyn2 with lpP := dyn.lpP }, cs2, R_pin2, ngPfx2, ngIdx2, pfxNm2, a1, a2, a3,
        a4, a5, a6, a7, a8, a9, a10, afl, a11, a12, a13, a14, a15, hlp', a17,
        by unfold lkTypeCheckerMem; fperm hm3⟩, hw2, fun h hh => ?_⟩⟩
    obtain ⟨R0, hR0⟩ := hp2 h hh
    have hEq : h = dyn2.head :=
      Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem2; fperm hmem2)))
    rw [hEq]; unfold lkLocalCtxMem at hm3; exact ⟨_, by fperm hm3⟩

private theorem sfb_cic_inv_lctx_save_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) :
    ∃ sh sn R, (cell64 (cfg.base.tc + 8#64) sh ⋆ cell64 (cfg.base.tc + 16#64) sn ⋆ R) m ∧
      LkLiveObjAtH H sh ∧
      (∀ H' S' k' m', LiveFootprint H S' → S' sh → LkHeapLeOn S' H H' →
        SfAssemblyInvH cfg Ψ H' Fr Δ lps k' m' →
        ∃ cur oldN R',
          (cell64 (cfg.base.tc + 8#64) cur ⋆ cell64 (cfg.base.tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (cfg.base.tc + 8#64) sh ⋆ cell64 (cfg.base.tc + 16#64) sn ⋆ R') m'' →
            SfAssemblyInvH cfg Ψ H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H S' → S' sh → LkHeapLeOn S' H H' →
        SfAssemblyInvH cfg Ψ H' Fr Δ' lps k' m' →
        ∃ cur oldN R',
          (cell64 (cfg.base.tc + 8#64) cur ⋆ cell64 (cfg.base.tc + 16#64) oldN ⋆ R') m' ∧
          (LkLctxScopeExtH H' S' sh cur →
            ∀ m'', (cell64 (cfg.base.tc + 8#64) sh ⋆ cell64 (cfg.base.tc + 16#64) sn ⋆ R') m'' →
              SfAssemblyInvH cfg Ψ H' Fr Δ lps k' m'')) := by
  rcases hm with ⟨fvSt, R, hu, hw, hp⟩
  rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, _, _, _, _, _, _, _, _, _, _, _, _, hndV,
    hch, _, _, _, _, hmem⟩
  have hshLive : LkLiveObjAtH H dyn.head :=
    UnivTcCicRuntimeWpCore.liveVLCtxChainIn_liveObjAt
      (liveVLCtxChainWf_to_chainIn (liveVLCtxChainWfCastB_to_chainWf hch))
  have hpinEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh => by
    obtain ⟨R0, hR0⟩ := hp h hh
    exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  have h16 : cfg.base.tc + 8#64 + 8#64 = cfg.base.tc + 16#64 := by rw [BitVec.add_assoc]; rfl
  let Rsave : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
    cell64 cfg.base.tc cfg.base.st ⋆ cell64 (cfg.base.tc + 8#64 + 16#64) cfg.base.pool ⋆
    cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
    cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆ cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆
    cell64 (cfg.base.tc + 48#64) dyn.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
    cell64 (cfg.base.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  refine ⟨dyn.head, dyn.numIdx, Rsave,
    by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; rw [h16] at hmem
       dsimp only [Rsave]; fperm hmem,
    hshLive, fun H' S' k' m' hfp hSsh hle ⟨fvSt', R', hu', hw', _⟩ => ?_,
    fun H' S' Δ' k' m' hfp hSsh hle ⟨fvSt', R', hu', hw', _⟩ => ?_⟩
  · have hchSh := liveVLCtxChainWfCastB_mono_on hle hfp.1 hSsh hch
    rcases hu' with ⟨dyn', cs', R_pin', ngPfx', ngIdx', pfxNm', a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, afl, a11, a12, hch', hLc', hLu', hlp', hng', hmem'⟩
    have hEqHd : dyn'.head = dyn.head := hLu' Δ dyn'.head dyn.head hch' hchSh
    let Rsave' : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs'.bufLive Fr.tcFr.allocs) ⋆
      cell64 cfg.base.tc cfg.base.st ⋆ cell64 (cfg.base.tc + 8#64 + 16#64) cfg.base.pool ⋆
      cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
      cell (t := i32) (cfg.base.tc + 36#64) dyn'.er ⋆ cell64 (cfg.base.tc + 40#64) dyn'.lpP ⋆
      cell64 (cfg.base.tc + 48#64) dyn'.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn'.maxRecD ⋆
      cell64 (cfg.base.tc + 64#64) dyn'.fl ⋆
      lkKernelDiagMem (cfg.base.tc + 72#64) dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn ⋆
      cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx' ngIdx' ⋆ cs'.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
    refine ⟨dyn'.head, dyn'.numIdx, Rsave',
      by unfold lkTypeCheckerMem lkLocalCtxMem at hmem'; rw [h16] at hmem'
         dsimp only [Rsave']; fperm hmem',
      hEqHd ▸ lkLctxScopeExtH_refl H' S' dyn.head, fun m'' hm'' =>
      ⟨fvSt', R', ⟨{ dyn' with head := dyn.head, numIdx := dyn.numIdx }, cs', R_pin', ngPfx',
        ngIdx', pfxNm', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, afl, a11, a12, hchSh, hLc', hLu',
        hlp', hng', by unfold lkTypeCheckerMem lkLocalCtxMem; rw [h16]; dsimp only [Rsave'] at hm''
                       fperm hm''⟩, hw',
       fun h hh => by rw [hpinEq h hh]; exact ⟨_, by fperm hm''⟩⟩⟩
  · have hchSh := liveVLCtxChainWfCastB_mono_on hle hfp.1 hSsh hch
    rcases hu' with ⟨dyn', cs', R_pin', ngPfx', ngIdx', pfxNm', a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, afl, _, _, _, hLc', hLu', hlp', hng', hmem'⟩
    let Rsave' : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs'.bufLive Fr.tcFr.allocs) ⋆
      cell64 cfg.base.tc cfg.base.st ⋆ cell64 (cfg.base.tc + 8#64 + 16#64) cfg.base.pool ⋆
      cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
      cell (t := i32) (cfg.base.tc + 36#64) dyn'.er ⋆ cell64 (cfg.base.tc + 40#64) dyn'.lpP ⋆
      cell64 (cfg.base.tc + 48#64) dyn'.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn'.maxRecD ⋆
      cell64 (cfg.base.tc + 64#64) dyn'.fl ⋆
      lkKernelDiagMem (cfg.base.tc + 72#64) dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn ⋆
      cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx' ngIdx' ⋆ cs'.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
    refine ⟨dyn'.head, dyn'.numIdx, Rsave',
      by unfold lkTypeCheckerMem lkLocalCtxMem at hmem'; rw [h16] at hmem'
         dsimp only [Rsave']; fperm hmem',
      fun _ m'' hm'' =>
      ⟨fvSt', R', ⟨{ dyn' with head := dyn.head, numIdx := dyn.numIdx }, cs', R_pin', ngPfx',
        ngIdx', pfxNm', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, afl, hLc' Δ dyn.head hchSh, hndV,
        hchSh, hLc', hLu', hlp', hng',
        by unfold lkTypeCheckerMem lkLocalCtxMem; rw [h16]; dsimp only [Rsave'] at hm''
           fperm hm''⟩, hw',
       fun h hh => by rw [hpinEq h hh]; exact ⟨_, by fperm hm''⟩⟩⟩

public section

/-- **Wave-E `TcLowerCicInvH` Assembly (`sfAssembly_tcLowerCicInvH_of_compiled`)**:
Directly discharges **`38/54`** fields (`13/13` structural `inv_*` including `inv_lparams` &
`inv_lctx_save` + `25` real compiled C0 externs from `SF-D3`'s `sfUnifiedTcLowerCicBundle_compiled`
/ `804`-fn `sfAssemblyCoreCompiledEnv Ψ` + `336`-fn `LiveAccelWp`, ZERO `Env.override` shadowing,
ZERO mocks, ZERO `hNoSyn`, ZERO `SfMapEvictSafe`!) and combines with `SfAssemblyCicRcBoundary` to
produce `SF-C2`'s exact `UnivTcFullCicCic.TcLowerCicInvH`! -/
theorem sfAssembly_tcLowerCicInvH_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hRcB : SfAssemblyCicRcBoundary cfg Ψ Γalg) :
    TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLow := sfAssemblyExt_lowerEnv Ψ Γalg
  have hHasDecExt := sfAssemblyCore_lift_ext (Γalg := Γalg) hC.hDecExt
  have hHasLoose :
      (sfAssemblyExtEnv Ψ Γalg).Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec :=
    lkTcStateLiveCert_has_coreBr (by mem_spec_c lkTcCoreBridgeSpecs)
  have hHasFvar : (sfAssemblyExtEnv Ψ Γalg).Has "lk_expr_has_fvar" lkExprHasFVarSpec :=
    lkTcStateLiveCert_has_coreBr (by mem_spec_c lkTcCoreBridgeSpecs)
  have hHasAppFn : (sfAssemblyExtEnv Ψ Γalg).Has "lk_expr_get_app_fn" lkExprGetAppFnSpec :=
    lkTcStateLiveCert_has_coreBr (by mem_spec_c lkTcCoreBridgeSpecs)
  have hHasTag : (sfAssemblyExtEnv Ψ Γalg).Has "lk_obj_tag" lkObjTagSpec :=
    lkTcStateLiveCert_has_envRt (by mem_spec_c lkEnvRuntimeSpecs)
  have hHasGet : (sfAssemblyExtEnv Ψ Γalg).Has "lk_ctor_get" lkCtorGetSpec :=
    lkTcStateLiveCert_has_envRt (by mem_spec_c lkEnvRuntimeSpecs)
  have hHasNatSz : (sfAssemblyExtEnv Ψ Γalg).Has "lk_nat_size_in_bytes" lkNatSizeInBytesSpec :=
    sfAssemblyCore_lift_ext hC.hRtCore.natSizeInBytes_has
  have hHasNormZ : (sfAssemblyExtEnv Ψ Γalg).Has "lk_level_normalizes_to_zero"
      lkLevelNormalizesToZeroSpec := sfAssemblyCore_lift_ext hC.hRtCore.normZero_has
  have hHasEqv : (sfAssemblyExtEnv Ψ Γalg).Has "lk_expr_eqv" lkExprEqvHeapSpec :=
    sfAssemblyCore_lift_ext hC.hExprEqvHeap
  have hHasMapFind : (sfAssemblyExtEnv Ψ Γalg).Has "lk_expr_map_find" lkExprMapFindRcLiveSpec :=
    sfAssemblyCore_lift_ext hC.hMapFindRc
  have hHasPsetCont : (sfAssemblyExtEnv Ψ Γalg).Has "lk_expr_pset_contains"
      lkExprPsetContainsRcLiveSpec := sfAssemblyCore_lift_ext hC.hPsetContRc
  exact
    { inv_mono := fun hle ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6,
          h7, h8, h9, h10, hfl, h11, h12, h13, h14, h15, h16, h17, hmem⟩, hw, hp⟩ =>
        ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
          Nat.le_trans hfl hle, h11, h12, h13, h14, h15, h16, h17, hmem⟩, hw, hp⟩
      inv_wf := fun hm => sfAssemblyInvH_to_heapWf hm
      inv_noDangling := fun hm => sfAssemblyInvH_to_noDangling hm
      inv_mdata_le := fun ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, htc, _⟩, _, _⟩ he => (htc.2.2 _ _ he).1
      inv_ptrs := fun H _ _ _ _ m ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, hmem⟩, _, _⟩ => by
        obtain ⟨mE, _, _, _, hEnv, _⟩ := sep_iff.mp (by fperm hmem :
          (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m)
        have hne : cfg.base.envP ≠ 0#64 := (lkEnvLiveMemVerCov_to_ver hEnv).1.1
        unfold lkTypeCheckerMem at hmem
        exact ⟨⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩,
          cfg.base.envP, _, by fperm hmem, hne⟩
      inv_err := fun _ _ _ _ _ _ ⟨_, _, ⟨dyn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, hmem⟩, _, _⟩ => by
        unfold lkTypeCheckerMem lkKernelDiagMem at hmem; exact ⟨dyn.err, _, by fperm hmem⟩
      inv_hooks := fun _ _ _ _ _ _ ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, hmem⟩, _, _⟩ => by
        unfold lkTypeCheckerMem at hmem; exact ⟨cfg.base.hooks, _, by fperm hmem⟩
      inv_eager := fun H Fr Δ lps k m ⟨fvSt, R, hu, hw, hp⟩ => by
        rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9,
          h10, hfl, h11, h12, h13, h14, h15, h16, h17, hmem⟩
        refine ⟨dyn.er, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, fun v' m' hm' =>
          ⟨fvSt, R, ⟨{ dyn with er := v' }, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5,
            h6, h7, h8, h9, h10, hfl, h11, h12, h13, h14, h15, h16, h17,
            by unfold lkTypeCheckerMem; fperm hm'⟩, hw, fun h hh => ?_⟩⟩
        obtain ⟨R0, hR0⟩ := hp h hh
        have hEq : h = dyn.head :=
          Option.some.inj ((loadVal_cell64 hR0).symm.trans
            (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
        rw [hEq]; unfold lkLocalCtxMem at hm'; exact ⟨_, by fperm hm'⟩
      inv_lparams := fun _ _ _ _ _ _ _ _ hm hlpNew hEq => sfb_cic_inv_lparams_ok hm hlpNew hEq
      inv_fuel := fun H Fr Δ lps k m ⟨fvSt, R, hu, hw, hp⟩ => by
        rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9,
          h10, hfl, h11, h12, h13, h14, h15, h16, h17, hmem⟩
        refine ⟨dyn.fl, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, hfl,
          fun hne m' hm' => ?_⟩
        have hpos : 0 < dyn.fl.toNat :=
          Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
            show (1#64 : BitVec 64).toNat = 1 from rfl]
        refine ⟨fvSt, R, ⟨{ dyn with fl := dyn.fl - 1#64 }, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2,
          h3, h4, h5, h6, h7, h8, h9, h10, by dsimp only; omega, h11, h12, h13, h14, h15, h16, h17,
          by unfold lkTypeCheckerMem; fperm hm'⟩, hw, fun h hh => ?_⟩
        obtain ⟨R0, hR0⟩ := hp h hh
        have hEq : h = dyn.head :=
          Option.some.inj ((loadVal_cell64 hR0).symm.trans
            (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
        rw [hEq]; unfold lkLocalCtxMem at hm'; exact ⟨_, by fperm hm'⟩
      inv_rec := fun H Fr Δ lps k m ⟨fvSt, R, hu, hw, hp⟩ => by
        rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9,
          h10, hfl, h11, h12, h13, h14, h15, h16, h17, hmem⟩
        refine ⟨dyn.recD, dyn.maxRecD, dyn.fl, _, by unfold lkTypeCheckerMem at hmem; fperm hmem,
          hfl, fun _ hne m1 hm1 => ?_⟩
        have hpos : 0 < dyn.fl.toNat :=
          Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
            show (1#64 : BitVec 64).toNat = 1 from rfl]
        refine ⟨fvSt, R, ⟨{ dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }, cs, R_pin,
          ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by dsimp only; omega, h11,
          h12, h13, h14, h15, h16, h17, by unfold lkTypeCheckerMem; fperm hm1⟩, hw,
          fun h hh => ?_⟩
        obtain ⟨R0, hR0⟩ := hp h hh
        have hEq : h = dyn.head :=
          Option.some.inj ((loadVal_cell64 hR0).symm.trans
            (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
        rw [hEq]; unfold lkLocalCtxMem at hm1; exact ⟨_, by fperm hm1⟩
      inv_rec_exit := fun H Fr Δ lps k m ⟨fvSt, R, hu, hw, hp⟩ => by
        rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9,
          h10, hfl, h11, h12, h13, h14, h15, h16, h17, hmem⟩
        refine ⟨dyn.recD, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, fun m' hm' =>
          ⟨fvSt, R, ⟨{ dyn with recD := dyn.recD - 1#64 }, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2,
            h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12, h13, h14, h15, h16, h17,
            by unfold lkTypeCheckerMem; fperm hm'⟩, hw, fun h hh => ?_⟩⟩
        obtain ⟨R0, hR0⟩ := hp h hh
        have hEq : h = dyn.head :=
          Option.some.inj ((loadVal_cell64 hR0).symm.trans
            (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
        rw [hEq]; unfold lkLocalCtxMem at hm'; exact ⟨_, by fperm hm'⟩
      inv_lctx_save := fun _ _ _ _ _ _ hm => sfb_cic_inv_lctx_save_ok hm
      inc_ok := hRcB.inc_ok
      dec_scalar_ok := fun H Fr Δ lps k m Q hm hQ => by
        apply hHasDecExt; left; right
        dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
        exact hQ (0#32, ()) m hm
      dec_drop_ok := hRcB.dec_drop_ok
      setErr_ok := fun H S Fr Δ lps k c e1 e2 nm m Q ⟨fvSt, R, hu, hw, hp⟩ _ he1 he2 hnm hQ =>
        hLow.hSetErr _ _ _ _ (sfu_setErr_ext_spec hu hw he1 he2 hnm fun H' m' he' hw' hu' hhd =>
          hQ H' m' (borrowStepH_of_heapExt_c he') ⟨fvSt, R, hu', hw', fun h hh => hhd h (hp h hh)⟩)
      syncEnv_ok := fun _ _ _ _ _ _ _ hm hQ => sfb_cic_syncEnv_ok hm hQ
      hasLooseBvars_ok := fun H Fr Δ lps k e eE m Q ⟨fvSt, R, hu, hw, hp⟩ he hQ => by
        apply hHasLoose; dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec]
        obtain ⟨hdr, R0, hmR⟩ := lkLiveHeapInv_extract_expr_data hu.to_liveHeapInv he
        refine ⟨hdr, eE.data, R0, hmR, hQ _ m ⟨fvSt, R, hu, hw, hp⟩ fun h0 => ?_⟩
        exact Classical.byContradiction fun hne => by rw [ite_eq_left hne] at h0; cases h0
      hasFvar_ok := fun H Fr Δ lps k e eE m Q ⟨fvSt, R, hu, hw, hp⟩ he hQ => by
        apply hHasFvar; dsimp only [lkExprHasFVarSpec, lkExprDataSpec]
        obtain ⟨hdr, R0, hmR⟩ := lkLiveHeapInv_extract_expr_data hu.to_liveHeapInv he
        exact ⟨hdr, eE.data, R0, hmR, hQ _ m ⟨fvSt, R, hu, hw, hp⟩⟩
      mapInsert_ok := hRcB.mapInsert_ok
      psetInsert_ok := hRcB.psetInsert_ok
      isLetFvar_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ => sfb_cic_isLetFvar_ok hMeta hm he hQ
      isEagerReduce_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ => sfb_cic_isEagerReduce_ok hm he hQ
      isQuotInit_ok := fun H Fr Δ lps k envP m Q ⟨fvSt, R, hu, hw, hp⟩ henv hQ => by
        have hmOrig : SfAssemblyInvH cfg Ψ H Fr Δ lps k m := ⟨fvSt, R, hu, hw, hp⟩
        obtain ⟨R4, h4⟩ := henv
        rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, hmem⟩
        have heq : envP = cfg.base.envP :=
          Option.some.inj ((loadVal_cell64 h4).symm.trans (loadVal_cell64 (by fperm hmem)))
        subst heq
        have h1 : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
               (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
             lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
               cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
               dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
             cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
             cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
             lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
             cs.mem cfg.base.st ⋆
             cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
             SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem)) m := by fperm hmem
        have hF0 := sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) h1
        exact hLow.hQuot _ _ _ _ (lkEnvLiveMem_to_isQuotInit hF0 fun qi hqi => hQ qi m hmOrig hqi)
      toProjIdx_ok := fun H Fr Δ lps k idxNat n m Q ⟨fvSt, R, hu, hw, hp⟩ hn hQ => by
        apply hLow.hToProj; dsimp only [lkTcToProjIdxSpec]
        exact hQ _ m ⟨fvSt, R, hu, hw, hp⟩ (liveNatIn_toProjIdx hu.to_heapWf hn)
      natSizeInBytes_ok := fun H Fr Δ lps k n nV m Q ⟨fvSt, R, hu, hw, hp⟩ hn hQ => by
        apply hHasNatSz; dsimp only [lkNatSizeInBytesSpec]
        have htc : LkHeapTcWf cfg.base.M H := by
          rcases hu with ⟨_, _, _, _, _, _, _, _, _, htc, _⟩; exact htc
        obtain ⟨R0, hR0⟩ := lkLiveHeapInv_to_natMem hu.to_liveHeapInv htc.1 hn
        exact ⟨nV, R0, hR0, hQ (lkNatSizeInBytes nV, ()) m ⟨fvSt, R, hu, hw, hp⟩⟩
      checkNatSize_ok := fun H Fr Δ lps k nb m Q ⟨fvSt, R, hu, hw, hp⟩ hQ =>
        sfu_checkNatSize_sameHeap_ok hLow hu fun r m' hu' hhd =>
          hQ r m' ⟨fvSt, R, hu', hw, fun h hh => hhd h (hp h hh)⟩
      isStrOfList_ok := fun _ _ _ _ _ _ _ _ _ hm hs hQ => sfb_cic_isStrOfList_ok hm hs hQ
      getAppFn_ok := fun H Fr Δ lps k e eE m Q ⟨fvSt, R, hu, hw, hp⟩ he hQ => by
        apply hHasAppFn; dsimp only [lkExprGetAppFnSpec]
        obtain ⟨hd, hSp, hHd⟩ := lkLiveHeapInv_to_appSpineMem hu.to_liveHeapInv he
        exact ⟨hd, lkExprAppNumArgs eE, hSp, hQ hd m ⟨fvSt, R, hu, hw, hp⟩
          ⟨lkExprAppHead eE, hHd, fun uE hEq => by subst hEq; rfl⟩⟩
      tag_ok := fun H Fr Δ lps k e eE m Q ⟨fvSt, R, hu, hw, hp⟩ he hQ => by
        apply hHasTag; dsimp only [lkObjTagSpec]
        rw [ite_eq_right (by simp [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).2.1])]
        obtain ⟨o, ho, ht⟩ := liveExprIn_hdr_tag_c he
        obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr hu.to_liveHeapInv ho
        have toN : ∀ {n : Nat}, n < 256 → o.hdr.tag.setWidth 32 = BitVec.ofNat 32 n →
            (Core.ProofsCoreAlgCommon.lkExprTag eE).toNat = n := fun hn heq =>
          ht ▸ (bv8_sw32_eq_ofNat_c o.hdr.tag hn).mp heq
        refine ⟨o.hdr, R0, hR0, hQ (o.hdr.tag.setWidth 32) m ⟨fvSt, R, hu, hw, hp⟩
          (fun h => by
            have h' := toN (by decide) h
            cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, rfl⟩)
          (fun h => by
            have h' := toN (by decide) h
            cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, _, rfl⟩)
          (fun h => by
            have h' := toN (by decide) h
            cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, _, _, _, rfl⟩)
          (fun h => by
            have h' := toN (by decide) h
            cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, _, _, _, rfl⟩)
          (fun h => by
            have h' := toN (by decide) h
            cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'
            exact ⟨_, _, _, _, _, rfl⟩)
          (fun h => by
            have h' := toN (by decide) h
            cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, _, rfl⟩)
          (fun h => by
            have h' := toN (by decide) h
            cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, _, _, rfl⟩)
          (fun h => by
            have h' := toN (by decide) h
            cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, _, rfl⟩)
          (fun h => by
            have h' := toN (by decide) h
            cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, rfl⟩)
          (fun h => by
            have h' := toN (by decide) h
            cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, rfl⟩)
          (by
            cases eE with
            | letE nm ty val b nd => exact Or.inr ⟨nm, ty, val, b, nd, rfl⟩
            | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
            | forallE _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
              exact Or.inl (bv8_sw32_disj11_c
                (by simp [ht, Core.ProofsCoreAlgCommon.lkExprTag])))⟩
      tag_lit_ok := fun H Fr Δ lps k l lE m Q ⟨fvSt, R, hu, hw, hp⟩ hl hQ => by
        apply hHasTag; dsimp only [lkObjTagSpec]
        cases lE with
        | natVal n =>
          rcases hl with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
          · rw [ite_eq_right (by simp [hns])]
            obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr hu.to_liveHeapInv ho
            have h0 : o.hdr.tag.setWidth 32 = 0#32 :=
              (bv8_sw32_eq_ofNat_c o.hdr.tag (by decide)).mpr ht
            exact ⟨o.hdr, R0, hR0, hQ _ m ⟨fvSt, R, hu, hw, hp⟩
              (fun _ => ⟨n, rfl⟩) (fun h => by rw [h0] at h; cases h)⟩
          · cases hpe
        | strVal s =>
          rcases hl with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
          · rw [ite_eq_right (by simp [hns])]
            obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr hu.to_liveHeapInv ho
            have h1 : o.hdr.tag.setWidth 32 = 1#32 :=
              (bv8_sw32_eq_ofNat_c o.hdr.tag (by decide)).mpr ht
            exact ⟨o.hdr, R0, hR0, hQ _ m ⟨fvSt, R, hu, hw, hp⟩
              (fun h => by rw [h1] at h; cases h) (fun _ => ⟨s, rfl⟩)⟩
          · cases hpe
      ctorGet_ok := fun _ _ _ _ _ _ _ _ _ _ hm he hidx hQ => sfb_cic_ctorGet_ok hm he hidx hQ
      ctorGet_litNat_ok := fun H Fr Δ lps k l n m Q ⟨fvSt, R, hu, hw, hp⟩ hl hQ => by
        rcases hl with ⟨np, hc, hnp⟩
        exact hHasGet _ _ _ _ (liveCtor_ctorGet hu.to_liveHeapInv hc (i := 0) (v := np)
          (by simp) (by decide) rfl (hQ np m ⟨fvSt, R, hu, hw, hp⟩ hnp))
      normZero_ok := fun H S Fr Δ lps k u uE m Q ⟨fvSt, R, hu, hw, hp⟩ _ hlu hQ => by
        apply hHasNormZ; dsimp only [lkLevelNormalizesToZeroSpec, lkLevelIsAlwaysZeroSpec]
        obtain ⟨regs, live, addrs, mR, F0, _, hdom, hwfO, hLift, hR, hRepack⟩ :=
          sfb_split_multiHeap_head hu
        refine ⟨LiveNatIn H, uE, regs, live, mR, hLift,
          lkHeapObjsMem_to_levelMemAt hdom hwfO hR hlu, fun res regs' m' _ hm' hres => ?_⟩
        obtain ⟨hu', hhd'⟩ := hRepack regs' m' hm'
        refine hQ res H m' (borrowStepH_refl_c S H)
          ⟨fvSt, R, hu', hw, fun h hh => hhd' h (hp h hh)⟩ fun hne2 hne0 u' htr => ?_
        rcases hres with rfl | rfl
        · cases hz : uE.isAlwaysZero with
          | true => exact lkLevel_isAlwaysZero_toVLevel hz htr
          | false => rw [hz] at hne0; exact absurd rfl hne0
        · exact absurd rfl hne2
      levelEquiv_ok := hRcB.levelEquiv_ok
      checkLevel_ok := hRcB.checkLevel_ok
      levelMkSucc_ok := hRcB.levelMkSucc_ok
      exprMkSort_ok := hRcB.exprMkSort_ok
      exprEqv_ok := fun H S Fr Δ lps k a b aE bE m Q ⟨fvSt, R, hu, hw, hp⟩ _ ha hb hQ => by
        apply hHasEqv; dsimp only [lkExprEqvHeapSpec]
        have hwfH := hu.to_heapWf
        have htc : LkHeapTcWf cfg.base.M H := by
          rcases hu with ⟨_, _, _, _, _, _, _, _, _, htc, _⟩; exact htc
        obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRepack⟩ :=
          sfb_split_multiHeap_head hu
        refine ⟨cfg.base.M, H, addrs, F0, aE, bE, regs, live, mR, hnd, hdom, hwfH, hwfO, htc,
          hLift, hR, ha, hb, fun res regs' m' _ hm' hres => ?_⟩
        obtain ⟨hu', hhd'⟩ := hRepack regs' m' hm'
        refine hQ res H m' (borrowStepH_refl_c S H)
          ⟨fvSt, R, hu', hw, fun h hh => hhd' h (hp h hh)⟩ fun hne2 hne0 _ a' b' A
            ⟨aE', ha', _, hcohA, htra⟩ ⟨bE', hb', _, hcohB, htrb⟩ hT => ?_
        have heqv : aE.eqv bE = true := by
          rcases hres with rfl | rfl
          · cases h : aE.eqv bE with
            | true => rfl
            | false => rw [h] at hne0; exact absurd rfl hne0
          · exact absurd rfl hne2
        have heqa := liveExprIn_func hwfH ha ha'; subst heqa
        have heqb := liveExprIn_func hwfH hb hb'; subst heqb
        rcases hT with haT | hbT
        · have htrbA := trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htrb
          exact hMeta.castMeta.metaCast.tr_defeq (p := a) trivial (VLCtxDefEqCastB.refl Δ)
            htra htrbA (hcohA.top _ _ htra htrbA) haT
        · have htraB := trExprS_of_eqv heqv htra
          exact .symm (hMeta.castMeta.metaCast.tr_defeq (p := b) trivial (VLCtxDefEqCastB.refl Δ)
            htrb htraB (hcohB.top _ _ htrb htraB) hbT)
      litEq_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ => sfb_cic_litEq_ok hm h1 h2 hQ
      litType_ok := hRcB.litType_ok
      lctxFindDeclFvar_ok := fun _ _ _ _ _ _ _ _ _ hok hm he hQ =>
        sfb_cic_lctxFindDeclFvar_ok hMeta hok hm he hQ
      lctxWhnfFvar_ok := hRcB.lctxWhnfFvar_ok
      mapFind_whnf_sound := fun H S Fr Δ lps k mp e e' A m Q _ ⟨fvSt, R, hu, hw, hp⟩ _
          hmp hd heT hQ => by
        have hwfH := hu.to_heapWf
        have hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ := by
          rcases hu with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩; exact hc
        obtain ⟨eE, he, _, hcoh, htr⟩ := hd
        have go : ∀ slot : SfCacheSlot, (slot = .whnf ∨ slot = .whnfCore) →
            sfAssemblyExtEnv Ψ Γalg "lk_expr_map_find" t4 t1
              (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, e, ()) m Q
              (fun _ _ _ _ => False) := fun slot hSl => by
          apply hHasMapFind
          refine sfb_mapFind_head_spec (slot := slot) hu he fun hit m' hu' hhd' hhit =>
            hQ hit H m' (borrowStepH_refl_c S H)
              ⟨fvSt, R, hu', hw, fun h hh => hhd' h (hp h hh)⟩ fun hne2 hne0 => ?_
          obtain ⟨kP, kE, hkLive, heqv, hok⟩ := hhit hne2 hne0
          have hwhnf : SfUnifiedWhnfEntryOk InBound bud env oc lkenv lps v fvSt H kP hit := by
            rcases hSl with rfl | rfl <;> exact hok
          rcases hwhnf with ⟨kE', vE, hk', hv', hlcV, hpost⟩
          have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
          have hsym := lkExpr_eqv_symm _ _ heqv
          obtain ⟨r', hcohV, hrTr, hdeq⟩ :=
            hpost Δ e' A hcompat (trExprCohSub_of_eqv hsym hcoh) (trExprS_of_eqv hsym htr) heT
          exact ⟨r', ⟨vE, hv', hlcV, hcohV, hrTr⟩, hdeq⟩
        rcases hmp with rfl | rfl
        · exact go .whnf (Or.inl rfl)
        · exact go .whnfCore (Or.inr rfl)
      mapFind_infer_sound := hRcB.mapFind_infer_sound
      mapFind_infer_sort_sound := fun H S Fr Δ lps k e eE uE m Q ⟨fvSt, R, hu, hw, hp⟩ _
          he hst hQ => by
        have hwfH := hu.to_heapWf
        apply hHasMapFind
        refine sfb_mapFind_head_spec (slot := .inferOnly) hu he fun hit m' hu' hhd' hhit =>
          hQ hit H m' (borrowStepH_refl_c S H)
            ⟨fvSt, R, hu', hw, fun h hh => hhd' h (hp h hh)⟩ fun hne2 hne0 => ?_
        obtain ⟨kP, kE, hkLive, heqv, hok⟩ := hhit hne2 hne0
        rcases hok with ⟨kE', _, hk', _, hsort, _⟩
        have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
        exact hsort uE (lkStripMData_sort_of_eqv (lkExpr_eqv_symm _ _ heqv) hst)
      psetContains_defEq_sound := fun H S Fr Δ lps k a b a' b' A m Q _ ⟨fvSt, R, hu, hw, hp⟩ _
          hda hdb hT hQ =>
        hHasPsetCont _ _ _ _
          (sfb_psetContains_defEq_head_spec hu hda hdb hT fun r m' hu' hhd' hdeq =>
          hQ r H m' (borrowStepH_refl_c S H)
            ⟨fvSt, R, hu', hw, fun h hh => hhd' h (hp h hh)⟩ hdeq)
      unfoldDef_sound := hRcB.unfoldDef_sound
      accel_sound := hRcB.accel_sound
      isBoolTrue_sound := hRcB.isBoolTrue_sound
      isNatZero_sound := fun _ _ _ _ _ _ _ _ _ hok hm hd hQ => sfb_cic_isNatZero_ok hok hm hd hQ
      isNatSucc_sound := hRcB.isNatSucc_sound
      strLitToCtor_sound := hRcB.strLitToCtor_sound }

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAssembly_sfUnifiedBundle_compiled
#assert_std3 sfAssembly_modeV_nativeBinCb8
#assert_std3 sfu_checkLevel_ext_ok
#assert_std3 sfu_checkNatSize_sameHeap_ok
#assert_std3 sfAssembly_checkLevel_of_extFramed
#assert_std3 sfAssembly_envFindRt_local_ok
#assert_std3 sfAssembly_envFindRt_ext_ok
#assert_std3 sfAssembly_exprEqv_raw_ok
#assert_std3 sfAssembly_psetContains_fail_ok
#assert_std3 SfAssemblyCicRcBoundary
#assert_std3 sfAssembly_tcLowerCicInvH_of_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
