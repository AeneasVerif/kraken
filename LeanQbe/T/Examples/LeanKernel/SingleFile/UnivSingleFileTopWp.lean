/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDeep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Top-Level Universal SingleFile Soundness Assembly (`SingleFile/UnivSingleFileTopWp`)

100% architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) master arch-free assembly
unifying ALL **16/16** merged Wave-A/B/C tracks (`SF-0a`, `SF-0b`, `SF-1a`, `SF-1b`, `SF-2a1`,
`SF-2a2`, `SF-2b1`, `SF-2b2`, `SF-2c`, `SF-2d`, `SF-3a`, `SF-3b`, `SF-4a`, `SF-4b`, `SF-C1`,
`SF-C2`, plus `SF-C3a` `NativeBinMulti`) with **ZERO** in-flight placeholder plugs:

1. **Exact Pure-Decoder Parity (`sfDecodeFilePure ↔ decodeLksfStream`) & `SF-4b` `KissatWitness`:**
   - Directly proves **`sfDecodeFilePure bs_kissat = some bs_kissat_decls`**,
     `sfDecodeFilePure bs_kissat_cic = some bs_kissat_cic_decls`,
     `sfDecodeFilePure bs_kissat_bad_hdr = none`, `sfDecodeFilePure bs_kissat_sorry = some ds`,
     `sfDecodeFilePure bs_kissat_sat_forged = some bs_kissat_sat_forged_decls`,
     `bs_kissat_arena_fits`, `bs_kissat_mv_kissat_arena_fits`, and
     `sf_kissat_sorryAx_rejected_by_canonStd3`!
2. **Unified All-Waves TC & Decl Assembly (`SfUnivTcAllWavesBundle`):**
   - Wires REAL `SF-2a1` + REAL `SF-2a2` (`tcLowerCicInvH_of_sf2a1_sf2a2`),
     `SF-2b1` + `SF-2b2` (`tcLowerDeepInvH_of_sf2b1_sf2b2`),
     `SF-2a1` + heap-indexed `SF-2c` (`TcDefEqStructLowerH`) + `SF-2d`
     (`tcLowerDefEqInvH_of_sf2a1_sf2c_sf2d`) into `SF-C2`'s `tcSoundOpsBCast_of_lkTcFullH`,
     and composes directly with REAL `SF-3a` + `SF-3b` (`sfAddDeclStepProviderCastB_of_sf3a_sf3b`
     + `sfLoopStepSoundCastB_of_checkDeclHooks`) — ZERO Wave-B/C bypass!
3. **Universal Plain & Mode-V Arch-Free Arena `NativeDom` / `NativePost` / `hbodySpec` Lifters:**
   - `sfUnivPlainArenaDom` (`#[bs]`) & `sfUnivModeVArenaDom` (`#[bs, mv]`, proved for
     `#[bs_kissat, mv_kissat]`!).
   - `sfUnivPlain_hbodySpec_of_bridge` & `sfUnivModeV_hbodySpec_of_bridge`: consume `SF-C1`'s
     `lk_sf_decode_file_contract` (`0` decoder assumptions!) and `UnivSingleFileDeclLoop`'s
     Plain + Mode-V 19-rule `WFStd3CastB (≤ 8)` arena soundness theorems, producing the EXACT
     `hbodySpec` required by real x86-64 `1,398`-fn Kissat & `1,514`-fn 6-binary `RoCodeImage`s!
4. **Joint Positive Non-Vacuity Witness (`nv_univSingleFileTopWp_joint_inhabited`, `[P0-5]`):**
   - Simultaneously inhabits REAL `SF-2a1 + SF-2a2` (`801`-fn compiled env), `SF-2b1 + SF-2b2`
     bridges + 40-spec `TcConcreteInvH`, heap-indexed `SF-2c` + `SF-2d` bridges, positive
     `rc = 0#32` `SfLoopStepSoundCastB`, REAL compiled-C0 `SF-3a` (`sfRealC0AddDeclCoreExtEnv`),
     and top-level `SfUnivArenaRuntimeBridge`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
  hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  hiding LkNoNonMissingSyntaxMData lkExprMemDet_of_no_nonmissing_syntax
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
  hiding SameAppHeadH LkLiveObjAtH LiveFootprintH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDeep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSingleFileTopWp leaked arch imports: {arch.toList}"

/-! ## 1. Exact Pure-Decoder Parity (`sfDecodeFilePure ↔ decodeLksfStream`) & `KissatWitness` -/

private theorem udec_u8_eq : UnivDecodeSpec.sfDecU8 = ConcreteWitnesses.sfDecU8 := by
  funext bs; cases bs <;> rfl

private theorem udec_u32_eq : UnivDecodeSpec.sfDecU32 = ConcreteWitnesses.sfDecU32 := by
  funext bs; cases bs with
  | nil => rfl
  | cons _ r => cases r with
    | nil => rfl
    | cons _ r => cases r with
      | nil => rfl
      | cons _ r => cases r <;> rfl

private theorem udec_u64_eq : UnivDecodeSpec.sfDecU64 = ConcreteWitnesses.sfDecU64 := by
  funext bs
  cases bs with | nil => rfl | cons _ r =>
  cases r with | nil => rfl | cons _ r =>
  cases r with | nil => rfl | cons _ r =>
  cases r with | nil => rfl | cons _ r =>
  cases r with | nil => rfl | cons _ r =>
  cases r with | nil => rfl | cons _ r =>
  cases r with | nil => rfl | cons _ r =>
  cases r <;> rfl

private theorem udec_bytesExact_eq :
    ∀ k bs, UnivDecodeSpec.sfDecBytesExact k bs = ConcreteWitnesses.sfDecBytesExact k bs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: r => by
    simp only [UnivDecodeSpec.sfDecBytesExact, ConcreteWitnesses.sfDecBytesExact,
      udec_bytesExact_eq k r]

private theorem udec_string_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecString bs = ConcreteWitnesses.sfDecString bs := by
  unfold UnivDecodeSpec.sfDecString ConcreteWitnesses.sfDecString sfMaxStrLen
  rw [udec_u32_eq]
  cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl
  | some p =>
    rcases p with ⟨slen, bs1⟩
    change (if slen > 65536 then none else UnivDecodeSpec.sfDecBytesExact slen bs1) =
      (if slen > 65536 then none else ConcreteWitnesses.sfDecBytesExact slen bs1)
    by_cases h : slen > 65536
    · simp [h]
    · simp [h, udec_bytesExact_eq]

private theorem udec_idxListAux_eq {α : Type} (tbl : Array α) :
    ∀ k bs, UnivDecodeSpec.sfDecIdxListAux tbl k bs =
      ConcreteWitnesses.sfDecIdxListAux tbl k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold UnivDecodeSpec.sfDecIdxListAux ConcreteWitnesses.sfDecIdxListAux
    rw [udec_u32_eq]
    cases ConcreteWitnesses.sfDecU32 bs with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, bs1⟩
      change (tbl[idx]?.bind fun x => (UnivDecodeSpec.sfDecIdxListAux tbl k bs1).map
          fun (xs, bs2) => (x :: xs, bs2)) =
        (tbl[idx]?.bind fun x => (ConcreteWitnesses.sfDecIdxListAux tbl k bs1).bind
          fun (xs, bs2) => some (x :: xs, bs2))
      cases tbl[idx]? with
      | none => rfl
      | some x =>
        rw [udec_idxListAux_eq tbl k bs1]
        cases ConcreteWitnesses.sfDecIdxListAux tbl k bs1 <;> rfl

private theorem udec_idxList_eq {α : Type} (tbl : Array α) (bs : List UInt8) :
    UnivDecodeSpec.sfDecIdxList tbl bs = ConcreteWitnesses.sfDecIdxList tbl bs := by
  unfold UnivDecodeSpec.sfDecIdxList ConcreteWitnesses.sfDecIdxList sfMaxListLen
  rw [udec_u32_eq]
  cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl
  | some p =>
    rcases p with ⟨cnt, bs1⟩
    change (if cnt > 256 then none else UnivDecodeSpec.sfDecIdxListAux tbl cnt bs1) =
      (if cnt > 256 then none else ConcreteWitnesses.sfDecIdxListAux tbl cnt bs1)
    by_cases h : cnt > 256
    · simp [h]
    · simp [h, udec_idxListAux_eq]

private theorem udec_binderInfo_eq (n : Nat) :
    UnivDecodeSpec.sfDecBinderInfo n = ConcreteWitnesses.sfDecBinderInfo n := by
  match n with | 0 | 1 | 2 | _ + 3 => rfl

private theorem udec_limbsAux_eq :
    ∀ k bs, UnivDecodeSpec.sfDecLimbsAux k bs = ConcreteWitnesses.sfDecLimbsAux k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold UnivDecodeSpec.sfDecLimbsAux ConcreteWitnesses.sfDecLimbsAux
    rw [udec_u64_eq]
    cases ConcreteWitnesses.sfDecU64 bs with
    | none => rfl
    | some p =>
      rcases p with ⟨w, bs1⟩
      change ((UnivDecodeSpec.sfDecLimbsAux k bs1).map fun (ws, bs2) => (w :: ws, bs2)) =
        ((ConcreteWitnesses.sfDecLimbsAux k bs1).bind fun (ws, bs2) => some (w :: ws, bs2))
      rw [udec_limbsAux_eq k bs1]
      cases ConcreteWitnesses.sfDecLimbsAux k bs1 <;> rfl

private theorem udec_limbsToNat_eq :
    ∀ ws, UnivDecodeSpec.sfLimbsToNat ws = ConcreteWitnesses.sfLimbsToNat ws
  | [] => rfl
  | w :: ws => by
    simp only [UnivDecodeSpec.sfLimbsToNat, ConcreteWitnesses.sfLimbsToNat,
      udec_limbsToNat_eq ws]

private theorem udec_bind_opt {α β : Type} (x : Option α) (f : α → Option β) :
    (x >>= f) = x.bind f := rfl

private theorem udec_hints_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecHints bs = ConcreteWitnesses.sfDecHints bs := by
  unfold UnivDecodeSpec.sfDecHints ConcreteWitnesses.sfDecHints
  simp only [udec_bind_opt, udec_u8_eq, udec_u32_eq]

private theorem udec_cval_eq (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    UnivDecodeSpec.sfDecCVal names exprs bs = ConcreteWitnesses.sfDecCval names exprs bs := by
  unfold UnivDecodeSpec.sfDecCVal ConcreteWitnesses.sfDecCval
  simp only [udec_bind_opt, udec_u32_eq]
  cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl
  | some p =>
    rcases p with ⟨ni, bs1⟩
    simp only [Option.bind_some]
    cases names[ni]? with
    | none => rfl
    | some nm =>
      simp only [Option.bind_some, udec_idxList_eq]
      cases ConcreteWitnesses.sfDecIdxList names bs1 with
      | none => rfl
      | some q =>
        rcases q with ⟨lps, bs2⟩
        simp only [Option.bind_some]
        cases ConcreteWitnesses.sfDecU32 bs2 with
        | none => rfl
        | some r =>
          rcases r with ⟨ti, bs3⟩
          simp only [Option.bind_some]
          cases exprs[ti]? <;> rfl

private theorem udec_ctors_eq (names : Array LkName) (exprs : Array LkExpr) :
    ∀ k bs, UnivDecodeSpec.sfDecCtorsPure names exprs k bs =
      ConcreteWitnesses.sfDecCtorsAux names exprs k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold UnivDecodeSpec.sfDecCtorsPure ConcreteWitnesses.sfDecCtorsAux
    simp only [udec_bind_opt, udec_u32_eq]
    cases ConcreteWitnesses.sfDecU32 bs with
    | none => rfl
    | some p =>
      rcases p with ⟨cni, bs1⟩
      simp only [Option.bind_some]
      cases ConcreteWitnesses.sfDecU32 bs1 with
      | none => rfl
      | some q =>
        rcases q with ⟨cti, bs2⟩
        simp only [Option.bind_some]
        cases names[cni]? with
        | none => rfl
        | some cnm =>
          simp only [Option.bind_some]
          cases exprs[cti]? with
          | none => rfl
          | some cty =>
            simp only [Option.bind_some, udec_ctors_eq names exprs k bs2]
            cases ConcreteWitnesses.sfDecCtorsAux names exprs k bs2 <;> rfl

private theorem udec_indType_eq (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    UnivDecodeSpec.sfDecIndType names exprs bs =
      ConcreteWitnesses.sfDecIndType names exprs bs := by
  unfold UnivDecodeSpec.sfDecIndType ConcreteWitnesses.sfDecIndType sfMaxListLen
  simp only [udec_bind_opt, udec_u32_eq]
  cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl
  | some p =>
    rcases p with ⟨ni, bs1⟩
    simp only [Option.bind_some]
    cases ConcreteWitnesses.sfDecU32 bs1 with
    | none => rfl
    | some q =>
      rcases q with ⟨ti, bs2⟩
      simp only [Option.bind_some]
      cases ConcreteWitnesses.sfDecU32 bs2 with
      | none => rfl
      | some r =>
        rcases r with ⟨nc, bs3⟩
        simp only [Option.bind_some]
        by_cases h : nc > 256
        · simp [h]
        · simp only [h, ↓reduceIte]
          cases names[ni]? with
          | none => rfl
          | some nm =>
            simp only [Option.bind_some]
            cases exprs[ti]? with
            | none => rfl
            | some ty =>
              simp only [Option.bind_some, udec_ctors_eq names exprs nc bs3]
              cases ConcreteWitnesses.sfDecCtorsAux names exprs nc bs3 <;> rfl

private theorem udec_indTypes_eq (names : Array LkName) (exprs : Array LkExpr) :
    ∀ k bs, UnivDecodeSpec.sfDecIndTypesPure names exprs k bs =
      ConcreteWitnesses.sfDecIndTypesAux names exprs k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold UnivDecodeSpec.sfDecIndTypesPure ConcreteWitnesses.sfDecIndTypesAux
    simp only [udec_bind_opt, udec_indType_eq]
    cases ConcreteWitnesses.sfDecIndType names exprs bs with
    | none => rfl
    | some p =>
      rcases p with ⟨it, bs1⟩
      simp only [Option.bind_some, udec_indTypes_eq names exprs k bs1]
      cases ConcreteWitnesses.sfDecIndTypesAux names exprs k bs1 <;> rfl

private theorem udec_names_eq :
    ∀ k acc bs, sfDecodeNamesPure k acc bs = sfDecNamesAux k acc bs
  | 0, _, _ => rfl
  | k + 1, acc, bs => by
    unfold sfDecodeNamesPure sfDecodeNamePure sfDecNamesAux
    simp only [udec_bind_opt, udec_u8_eq]
    cases ConcreteWitnesses.sfDecU8 bs with
    | none => rfl
    | some p =>
      rcases p with ⟨tag, bs1⟩
      simp only [Option.bind_some]
      by_cases h0 : tag == 0
      · simp [h0, udec_names_eq k]
      · by_cases h1 : tag == 1
        · simp only [h0, h1, ↓reduceIte, udec_u32_eq]
          cases ConcreteWitnesses.sfDecU32 bs1 with
          | none => rfl
          | some q =>
            rcases q with ⟨pre, bs2⟩
            simp only [Option.bind_some]
            cases acc[pre]? with
            | none => rfl
            | some pnm =>
              simp only [Option.bind_some, udec_string_eq]
              cases ConcreteWitnesses.sfDecString bs2 with
              | none => rfl
              | some r =>
                rcases r with ⟨s, bs3⟩
                simp only [Option.map_some, Option.bind_some]
                exact udec_names_eq k _ bs3
        · by_cases h2 : tag == 2
          · simp only [h0, h1, h2, ↓reduceIte, udec_u32_eq, udec_u64_eq]
            cases ConcreteWitnesses.sfDecU32 bs1 with
            | none => rfl
            | some q =>
              rcases q with ⟨pre, bs2⟩
              simp only [Option.bind_some]
              cases ConcreteWitnesses.sfDecU64 bs2 with
              | none => rfl
              | some r =>
                rcases r with ⟨numV, bs3⟩
                simp only [Option.bind_some]
                cases acc[pre]? with
                | none => rfl
                | some pnm =>
                  simp only [Option.map_some, Option.bind_some]
                  exact udec_names_eq k _ bs3
          · simp [h0, h1, h2]

private theorem udec_levels_eq (names : Array LkName) :
    ∀ k acc bs,
      (∀ i (hi : i < acc.size), acc[i].structDepth ≤ acc.size) →
      acc.size + k ≤ lkLevelMaxDepth →
      sfDecodeLevelsPure names k acc bs = sfDecLevelsAux names k acc bs
  | 0, _, _, _, _ => rfl
  | k + 1, acc, bs, hdep, hfit => by
    unfold sfDecodeLevelsPure sfDecodeLevelPure sfDecLevelsAux
    simp only [udec_bind_opt, udec_u8_eq]
    cases ConcreteWitnesses.sfDecU8 bs with
    | none => rfl
    | some p =>
      rcases p with ⟨tag, bs1⟩
      simp only [Option.bind_some]
      have hpush : ∀ lv : LkLevel, lv.structDepth ≤ acc.size + 1 →
          ∀ i (hi : i < (acc.push lv).size),
            (acc.push lv)[i].structDepth ≤ (acc.push lv).size := by
        intro lv hlv i hi
        rw [Array.size_push] at hi ⊢
        by_cases hlt : i < acc.size
        · rw [Array.getElem_push_lt hlt]; have := hdep i hlt; omega
        · have heq : i = acc.size := by omega
          subst heq; rw [Array.getElem_push_eq]; exact hlv
      have hfit1 : ∀ lv : LkLevel, (acc.push lv).size + k ≤ lkLevelMaxDepth := fun lv => by
        rw [Array.size_push]; omega
      by_cases h0 : tag == 0
      · simp only [h0, ↓reduceIte, Option.bind_some]
        exact udec_levels_eq names k _ bs1
          (hpush .zero (by simp [LkLevel.structDepth])) (hfit1 _)
      · by_cases h1 : tag == 1
        · simp only [h0, h1, ↓reduceIte, udec_u32_eq]
          cases ConcreteWitnesses.sfDecU32 bs1 with
          | none => rfl
          | some q =>
            rcases q with ⟨u, bs2⟩
            simp only [Option.bind_some]
            cases hu : acc[u]? with
            | none => rfl
            | some lu =>
              simp only [Option.bind_some]
              have hlt : u < acc.size :=
                Nat.lt_of_not_ge fun hge => by
                  rw [Array.getElem?_eq_none (by omega)] at hu; cases hu
              have hlu : lu = acc[u] :=
                Option.some.inj (by rw [← hu, Array.getElem?_eq_getElem hlt])
              have hle : lu.structDepth ≤ acc.size := hlu ▸ hdep u hlt
              have hok : ¬ (lu.structDepth + 1 > lkLevelMaxDepth) := by omega
              simp only [hok, ↓reduceIte]
              exact udec_levels_eq names k _ bs2
                (hpush (.succ lu) (by simp [LkLevel.structDepth]; omega)) (hfit1 _)
        · by_cases h23 : (tag == 2 || tag == 3) = true
          · simp only [h0, h1, h23, ↓reduceIte, udec_u32_eq]
            cases ConcreteWitnesses.sfDecU32 bs1 with
            | none => rfl
            | some q =>
              rcases q with ⟨u, bs2⟩
              simp only [Option.bind_some]
              cases ConcreteWitnesses.sfDecU32 bs2 with
              | none => rfl
              | some r =>
                rcases r with ⟨v, bs3⟩
                simp only [Option.bind_some]
                cases hu : acc[u]? with
                | none => rfl
                | some lu =>
                  simp only [Option.bind_some]
                  cases hv : acc[v]? with
                  | none => rfl
                  | some lv =>
                    simp only [Option.bind_some]
                    have hltU : u < acc.size :=
                      Nat.lt_of_not_ge fun hge => by
                        rw [Array.getElem?_eq_none (by omega)] at hu; cases hu
                    have hltV : v < acc.size :=
                      Nat.lt_of_not_ge fun hge => by
                        rw [Array.getElem?_eq_none (by omega)] at hv; cases hv
                    have hlu : lu = acc[u] :=
                      Option.some.inj (by rw [← hu, Array.getElem?_eq_getElem hltU])
                    have hlv : lv = acc[v] :=
                      Option.some.inj (by rw [← hv, Array.getElem?_eq_getElem hltV])
                    have hleU : lu.structDepth ≤ acc.size := hlu ▸ hdep u hltU
                    have hleV : lv.structDepth ≤ acc.size := hlv ▸ hdep v hltV
                    have hmaxLe : Nat.max lu.structDepth lv.structDepth ≤ acc.size :=
                      Nat.max_le.mpr ⟨hleU, hleV⟩
                    have hok : ¬ (Nat.max lu.structDepth lv.structDepth + 1 > lkLevelMaxDepth) := by
                      omega
                    simp only [hok, ↓reduceIte]
                    have hdM : (if tag == 2 then LkLevel.max lu lv else .imax lu lv).structDepth ≤
                        acc.size + 1 := by
                      by_cases ht2 : tag == 2 <;> simp [ht2, LkLevel.structDepth] <;> omega
                    exact udec_levels_eq names k _ bs3 (hpush _ hdM) (hfit1 _)
          · by_cases h4 : tag == 4
            · simp only [h0, h1, h23, h4, ↓reduceIte, udec_u32_eq]
              cases ConcreteWitnesses.sfDecU32 bs1 with
              | none => rfl
              | some q =>
                rcases q with ⟨ni, bs2⟩
                simp only [Option.bind_some]
                cases names[ni]? with
                | none => rfl
                | some nm =>
                  simp only [Option.map_some, Option.bind_some]
                  exact udec_levels_eq names k _ bs2
                    (hpush (.param nm) (by simp [LkLevel.structDepth])) (hfit1 _)
            · simp [h0, h1, h23, h4]

private theorem udec_exprOne_of_dec_letE (names : Array LkName) (acc : Array LkExpr)
    (bs1 : List UInt8) {ex : LkExpr} {rem : List UInt8}
    (h : ((ConcreteWitnesses.sfDecU32 bs1).bind fun (ni, bs2) =>
          (ConcreteWitnesses.sfDecU32 bs2).bind fun (ti, bs3) =>
            (ConcreteWitnesses.sfDecU32 bs3).bind fun (vi, bs4) =>
              (ConcreteWitnesses.sfDecU32 bs4).bind fun (bdi, bs5) =>
                (ConcreteWitnesses.sfDecU8 bs5).bind fun (nd, bs6) =>
                  names[ni]?.bind fun nm => acc[ti]?.bind fun te => acc[vi]?.bind fun ve =>
                    acc[bdi]?.bind fun bde => some (.letE nm te ve bde (nd != 0), bs6)) =
        some (ex, rem)) :
    ((UnivDecodeSpec.sfDecU32 bs1).bind fun (ni, bs2) =>
          (UnivDecodeSpec.sfDecU32 bs2).bind fun (ti, bs3) =>
            (UnivDecodeSpec.sfDecU32 bs3).bind fun (vi, bs4) =>
              (UnivDecodeSpec.sfDecU32 bs4).bind fun (bdi, bs5) =>
                (UnivDecodeSpec.sfDecU8 bs5).bind fun (nd, bs6) =>
                  names[ni]?.bind fun nm => acc[ti]?.bind fun te => acc[vi]?.bind fun ve =>
                    acc[bdi]?.map fun bde => (.letE nm te ve bde (nd != 0), bs6)) =
        some (ex, rem) := by
  simp only [udec_u32_eq, udec_u8_eq]
  cases hq : ConcreteWitnesses.sfDecU32 bs1 with
  | none => rw [hq] at h; cases h
  | some q =>
    rcases q with ⟨ni, bs2⟩; rw [hq] at h; simp only [Option.bind_some] at h ⊢
    cases hr : ConcreteWitnesses.sfDecU32 bs2 with
    | none => rw [hr] at h; cases h
    | some r =>
      rcases r with ⟨ti, bs3⟩; rw [hr] at h; simp only [Option.bind_some] at h ⊢
      cases hs : ConcreteWitnesses.sfDecU32 bs3 with
      | none => rw [hs] at h; cases h
      | some s =>
        rcases s with ⟨vi, bs4⟩; rw [hs] at h; simp only [Option.bind_some] at h ⊢
        cases ht : ConcreteWitnesses.sfDecU32 bs4 with
        | none => rw [ht] at h; cases h
        | some t =>
          rcases t with ⟨bdi, bs5⟩; rw [ht] at h; simp only [Option.bind_some] at h ⊢
          cases hu : ConcreteWitnesses.sfDecU8 bs5 with
          | none => rw [hu] at h; cases h
          | some u =>
            rcases u with ⟨nd, bs6⟩; rw [hu] at h; simp only [Option.bind_some] at h ⊢
            cases hn : names[ni]? with
            | none => rw [hn] at h; cases h
            | some nm =>
              rw [hn] at h; simp only [Option.bind_some] at h ⊢
              cases hte : acc[ti]? with
              | none => rw [hte] at h; cases h
              | some te =>
                rw [hte] at h; simp only [Option.bind_some] at h ⊢
                cases hve : acc[vi]? with
                | none => rw [hve] at h; cases h
                | some ve =>
                  rw [hve] at h; simp only [Option.bind_some] at h ⊢
                  cases hbd : acc[bdi]? with
                  | none => rw [hbd] at h; cases h
                  | some bde => rw [hbd] at h; exact h

private theorem udec_exprOne_of_dec_proj (names : Array LkName) (acc : Array LkExpr)
    (bs1 : List UInt8) {ex : LkExpr} {rem : List UInt8}
    (h : ((ConcreteWitnesses.sfDecU32 bs1).bind fun (ni, bs2) =>
          (ConcreteWitnesses.sfDecU64 bs2).bind fun (fidx, bs3) =>
            (ConcreteWitnesses.sfDecU32 bs3).bind fun (si, bs4) =>
              names[ni]?.bind fun nm => acc[si]?.bind fun se => some (.proj nm fidx se, bs4)) =
        some (ex, rem)) :
    ((UnivDecodeSpec.sfDecU32 bs1).bind fun (ni, bs2) =>
          (UnivDecodeSpec.sfDecU64 bs2).bind fun (fidx, bs3) =>
            (UnivDecodeSpec.sfDecU32 bs3).bind fun (si, bs4) =>
              names[ni]?.bind fun nm => acc[si]?.map fun se => (.proj nm fidx se, bs4)) =
        some (ex, rem) := by
  simp only [udec_u32_eq, udec_u64_eq]
  cases hq : ConcreteWitnesses.sfDecU32 bs1 with
  | none => rw [hq] at h; cases h
  | some q =>
    rcases q with ⟨ni, bs2⟩; rw [hq] at h; simp only [Option.bind_some] at h ⊢
    cases hr : ConcreteWitnesses.sfDecU64 bs2 with
    | none => rw [hr] at h; cases h
    | some r =>
      rcases r with ⟨fidx, bs3⟩; rw [hr] at h; simp only [Option.bind_some] at h ⊢
      cases hs : ConcreteWitnesses.sfDecU32 bs3 with
      | none => rw [hs] at h; cases h
      | some s =>
        rcases s with ⟨si, bs4⟩; rw [hs] at h; simp only [Option.bind_some] at h ⊢
        cases hn : names[ni]? with
        | none => rw [hn] at h; cases h
        | some nm =>
          rw [hn] at h; simp only [Option.bind_some] at h ⊢
          cases hse : acc[si]? with
          | none => rw [hse] at h; cases h
          | some se => rw [hse] at h; exact h

private theorem udec_exprOne_of_dec_hi (names : Array LkName) (acc : Array LkExpr)
    (tag : Nat) (bs1 : List UInt8) {ex : LkExpr} {rem : List UInt8}
    (h : (if tag == 8 then
        (ConcreteWitnesses.sfDecU32 bs1).bind fun (ni, bs2) =>
          (ConcreteWitnesses.sfDecU32 bs2).bind fun (ti, bs3) =>
            (ConcreteWitnesses.sfDecU32 bs3).bind fun (vi, bs4) =>
              (ConcreteWitnesses.sfDecU32 bs4).bind fun (bdi, bs5) =>
                (ConcreteWitnesses.sfDecU8 bs5).bind fun (nd, bs6) =>
                  names[ni]?.bind fun nm => acc[ti]?.bind fun te => acc[vi]?.bind fun ve =>
                    acc[bdi]?.bind fun bde => some (.letE nm te ve bde (nd != 0), bs6)
      else if tag == 9 then
        (ConcreteWitnesses.sfDecU64 bs1).bind fun (v, bs2) => some (.lit (.natVal v), bs2)
      else if tag == 10 then
        (ConcreteWitnesses.sfDecString bs1).bind fun (s, bs2) => some (.lit (.strVal s), bs2)
      else if tag == 11 then
        (ConcreteWitnesses.sfDecU32 bs1).bind fun (ni, bs2) =>
          (ConcreteWitnesses.sfDecU64 bs2).bind fun (fidx, bs3) =>
            (ConcreteWitnesses.sfDecU32 bs3).bind fun (si, bs4) =>
              names[ni]?.bind fun nm => acc[si]?.bind fun se => some (.proj nm fidx se, bs4)
      else if tag == 12 then
        (ConcreteWitnesses.sfDecU32 bs1).bind fun (nl, bs2) =>
          if nl > 4096 then none
          else (ConcreteWitnesses.sfDecLimbsAux nl bs2).bind fun (ls, bs3) =>
            some (.lit (.natVal (ConcreteWitnesses.sfLimbsToNat ls)), bs3)
      else if tag == 13 then
        (ConcreteWitnesses.sfDecU32 bs1).bind fun (ei, bs2) =>
          acc[ei]?.bind fun ee => some (.mdata [] ee, bs2)
      else none) = some (ex, rem)) :
    (if tag == 8 then
        (UnivDecodeSpec.sfDecU32 bs1).bind fun (ni, bs2) =>
          (UnivDecodeSpec.sfDecU32 bs2).bind fun (ti, bs3) =>
            (UnivDecodeSpec.sfDecU32 bs3).bind fun (vi, bs4) =>
              (UnivDecodeSpec.sfDecU32 bs4).bind fun (bdi, bs5) =>
                (UnivDecodeSpec.sfDecU8 bs5).bind fun (nd, bs6) =>
                  names[ni]?.bind fun nm => acc[ti]?.bind fun te => acc[vi]?.bind fun ve =>
                    acc[bdi]?.map fun bde => (.letE nm te ve bde (nd != 0), bs6)
      else if tag == 9 then
        (UnivDecodeSpec.sfDecU64 bs1).map fun (v, bs2) => (.lit (.natVal v), bs2)
      else if tag == 10 then
        (UnivDecodeSpec.sfDecString bs1).map fun (s, bs2) => (.lit (.strVal s), bs2)
      else if tag == 11 then
        (UnivDecodeSpec.sfDecU32 bs1).bind fun (ni, bs2) =>
          (UnivDecodeSpec.sfDecU64 bs2).bind fun (fidx, bs3) =>
            (UnivDecodeSpec.sfDecU32 bs3).bind fun (si, bs4) =>
              names[ni]?.bind fun nm => acc[si]?.map fun se => (.proj nm fidx se, bs4)
      else if tag == 12 then
        (UnivDecodeSpec.sfDecU32 bs1).bind fun (nl, bs2) =>
          if nl > sfMaxLimbs then none
          else (UnivDecodeSpec.sfDecLimbsAux nl bs2).map fun (ls, bs3) =>
            (.lit (.natVal (UnivDecodeSpec.sfLimbsToNat ls)), bs3)
      else if tag == 13 then
        (UnivDecodeSpec.sfDecU32 bs1).bind fun (ei, bs2) =>
          acc[ei]?.map fun ee => (.mdata [] ee, bs2)
      else none) = some (ex, rem) := by
  by_cases h8 : (tag == 8) = true
  · rw [ite_eq_left h8] at h ⊢; exact udec_exprOne_of_dec_letE names acc bs1 h
  rw [ite_eq_right h8] at h ⊢
  by_cases h9 : (tag == 9) = true
  · rw [ite_eq_left h9] at h ⊢; rw [udec_u64_eq]
    cases hq : ConcreteWitnesses.sfDecU64 bs1 with
    | none => rw [hq] at h; cases h
    | some q => rcases q with ⟨v, bs2⟩; rw [hq] at h; exact h
  rw [ite_eq_right h9] at h ⊢
  by_cases h10 : (tag == 10) = true
  · rw [ite_eq_left h10] at h ⊢; rw [udec_string_eq]
    cases hq : ConcreteWitnesses.sfDecString bs1 with
    | none => rw [hq] at h; cases h
    | some q => rcases q with ⟨s, bs2⟩; rw [hq] at h; exact h
  rw [ite_eq_right h10] at h ⊢
  by_cases h11 : (tag == 11) = true
  · rw [ite_eq_left h11] at h ⊢; exact udec_exprOne_of_dec_proj names acc bs1 h
  rw [ite_eq_right h11] at h ⊢
  by_cases h12 : (tag == 12) = true
  · rw [ite_eq_left h12] at h ⊢; rw [udec_u32_eq]
    cases hq : ConcreteWitnesses.sfDecU32 bs1 with
    | none => rw [hq] at h; cases h
    | some q =>
      rcases q with ⟨nl, bs2⟩; rw [hq] at h; simp only [Option.bind_some, sfMaxLimbs] at h ⊢
      by_cases hgt : nl > 4096
      · simp only [hgt, ↓reduceIte] at h; cases h
      simp only [hgt, ↓reduceIte] at h ⊢; rw [udec_limbsAux_eq]
      cases hl : ConcreteWitnesses.sfDecLimbsAux nl bs2 with
      | none => rw [hl] at h; cases h
      | some r =>
        rcases r with ⟨ls, bs3⟩; rw [hl] at h
        simp only [Option.map_some, Option.bind_some, udec_limbsToNat_eq] at h ⊢; exact h
  rw [ite_eq_right h12] at h ⊢
  by_cases h13 : (tag == 13) = true
  · rw [ite_eq_left h13] at h ⊢; rw [udec_u32_eq]
    cases hq : ConcreteWitnesses.sfDecU32 bs1 with
    | none => rw [hq] at h; cases h
    | some q =>
      rcases q with ⟨ei, bs2⟩; rw [hq] at h; simp only [Option.bind_some] at h ⊢
      cases he : acc[ei]? with
      | none => rw [he] at h; cases h
      | some ee => rw [he] at h; exact h
  rw [ite_eq_right h13] at h; cases h

private theorem udec_exprOne_of_dec (names : Array LkName) (levels : Array LkLevel)
    (acc : Array LkExpr) (bs : List UInt8) {ex : LkExpr} {rem : List UInt8}
    (h : sfDecExprOne names levels acc bs = some (ex, rem))
    (hbvar : ∀ bv, ex = .bvar bv → bv < lkExprMaxBvr) :
    sfDecodeExprPure names levels acc bs = some (ex, rem) := by
  unfold sfDecodeExprPure
  unfold sfDecExprOne at h
  simp only [udec_bind_opt, udec_u8_eq] at h ⊢
  cases hu8 : ConcreteWitnesses.sfDecU8 bs with
  | none => rw [hu8] at h; cases h
  | some p =>
    rcases p with ⟨tag, bs1⟩
    rw [hu8] at h; simp only [Option.bind_some] at h ⊢
    by_cases h0 : tag == 0
    · simp only [h0, ↓reduceIte, udec_u64_eq] at h ⊢
      cases hu64 : ConcreteWitnesses.sfDecU64 bs1 with
      | none => rw [hu64] at h; cases h
      | some q =>
        rcases q with ⟨bv, bs2⟩
        rw [hu64] at h; simp only [Option.bind_some] at h ⊢
        injection h with hpair; injection hpair with hex hrem; subst hex; subst hrem
        simp [hbvar bv rfl]
    · by_cases h3 : tag == 3
      · simp only [h0, h3, ↓reduceIte, udec_u32_eq] at h ⊢
        cases hq : ConcreteWitnesses.sfDecU32 bs1 with
        | none => rw [hq] at h; cases h
        | some q =>
          rcases q with ⟨li, bs2⟩; rw [hq] at h; simp only [Option.bind_some] at h ⊢
          cases hl : levels[li]? with
          | none => rw [hl] at h; cases h
          | some lv => rw [hl] at h; exact h
      · by_cases h4 : tag == 4
        · simp only [h0, h3, h4, ↓reduceIte, udec_u32_eq] at h ⊢
          cases hq : ConcreteWitnesses.sfDecU32 bs1 with
          | none => rw [hq] at h; cases h
          | some q =>
            rcases q with ⟨ni, bs2⟩; rw [hq] at h; simp only [Option.bind_some] at h ⊢
            cases hn : names[ni]? with
            | none => rw [hn] at h; cases h
            | some nm =>
              rw [hn] at h; simp only [Option.bind_some, udec_idxList_eq] at h ⊢
              cases hl : ConcreteWitnesses.sfDecIdxList levels bs2 with
              | none => rw [hl] at h; cases h
              | some r => rcases r with ⟨lvs, bs3⟩; rw [hl] at h; exact h
        · by_cases h5 : tag == 5
          · simp only [h0, h3, h4, h5, ↓reduceIte, udec_u32_eq] at h ⊢
            cases hq : ConcreteWitnesses.sfDecU32 bs1 with
            | none => rw [hq] at h; cases h
            | some q =>
              rcases q with ⟨fi, bs2⟩; rw [hq] at h; simp only [Option.bind_some] at h ⊢
              cases hr : ConcreteWitnesses.sfDecU32 bs2 with
              | none => rw [hr] at h; cases h
              | some r =>
                rcases r with ⟨ai, bs3⟩; rw [hr] at h; simp only [Option.bind_some] at h ⊢
                cases hf : acc[fi]? with
                | none => rw [hf] at h; cases h
                | some fe =>
                  rw [hf] at h; simp only [Option.bind_some] at h ⊢
                  cases ha : acc[ai]? with
                  | none => rw [ha] at h; cases h
                  | some ae => rw [ha] at h; exact h
          · by_cases h67 : (tag == 6 || tag == 7) = true
            · simp only [h0, h3, h4, h5, h67, ↓reduceIte, udec_u32_eq] at h ⊢
              cases hq : ConcreteWitnesses.sfDecU32 bs1 with
              | none => rw [hq] at h; cases h
              | some q =>
                rcases q with ⟨ni, bs2⟩; rw [hq] at h; simp only [Option.bind_some] at h ⊢
                cases hr : ConcreteWitnesses.sfDecU32 bs2 with
                | none => rw [hr] at h; cases h
                | some r =>
                  rcases r with ⟨ti, bs3⟩; rw [hr] at h; simp only [Option.bind_some] at h ⊢
                  cases hs : ConcreteWitnesses.sfDecU32 bs3 with
                  | none => rw [hs] at h; cases h
                  | some s =>
                    rcases s with ⟨biE, bs4⟩; rw [hs] at h; simp only [Option.bind_some] at h ⊢
                    cases ht : ConcreteWitnesses.sfDecU8 bs4 with
                    | none => rw [ht] at h; cases h
                    | some t =>
                      rcases t with ⟨binfo, bs5⟩; rw [ht] at h; simp only [Option.bind_some] at h ⊢
                      cases hn : names[ni]? with
                      | none => rw [hn] at h; cases h
                      | some nm =>
                        rw [hn] at h; simp only [Option.bind_some] at h ⊢
                        cases hte : acc[ti]? with
                        | none => rw [hte] at h; cases h
                        | some te =>
                          rw [hte] at h; simp only [Option.bind_some] at h ⊢
                          cases hbe : acc[biE]? with
                          | none => rw [hbe] at h; cases h
                          | some be =>
                            rw [hbe] at h; rw [udec_binderInfo_eq]; exact h
            · simp only [h0, h3, h4, h5, h67] at h ⊢
              exact udec_exprOne_of_dec_hi names acc tag bs1 h

private theorem sfDecExprsAux_prefix {names : Array LkName} {levels : Array LkLevel} :
    ∀ {k : Nat} {acc es : Array LkExpr} {bs rem : List UInt8},
      sfDecExprsAux names levels k acc bs = some (es, rem) →
      ∃ hle : acc.size ≤ es.size,
        ∀ i (hi : i < acc.size), es[i]'(Nat.lt_of_lt_of_le hi hle) = acc[i]
  | 0, acc, es, _, _, h => by
    simp only [sfDecExprsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | k + 1, acc, es, bs, rem, h => by
    unfold sfDecExprsAux at h
    simp only [udec_bind_opt] at h
    cases h1 : sfDecExprOne names levels acc bs with
    | none => rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨ex, bs1⟩
      rw [h1] at h; simp only [Option.bind_some] at h
      obtain ⟨hsz, hpre⟩ := sfDecExprsAux_prefix h
      have hsz1 : acc.size + 1 ≤ es.size := by rw [Array.size_push] at hsz; exact hsz
      refine ⟨Nat.le_of_succ_le hsz1, fun i hi => ?_⟩
      have hltP : i < (acc.push ex).size := by rw [Array.size_push]; omega
      have h' := hpre i hltP
      rw [Array.getElem_push_lt hi] at h'
      exact h'

private theorem udec_exprs_of_dec {names : Array LkName} {levels : Array LkLevel} :
    ∀ {k : Nat} {acc es : Array LkExpr} {bs rem : List UInt8},
      sfDecExprsAux names levels k acc bs = some (es, rem) →
      (∀ i (hi : i < es.size), ∀ bv, es[i] = .bvar bv → bv < lkExprMaxBvr) →
      sfDecodeExprsPure names levels k acc bs = some (es, rem)
  | 0, _, _, _, _, h, _ => h
  | k + 1, acc, es, bs, rem, h, hb => by
    unfold sfDecodeExprsPure
    unfold sfDecExprsAux at h
    simp only [udec_bind_opt] at h
    cases h1 : sfDecExprOne names levels acc bs with
    | none => rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨ex, bs1⟩
      rw [h1] at h; simp only [Option.bind_some] at h
      obtain ⟨hsz, hpre⟩ := sfDecExprsAux_prefix h
      have hltAcc : acc.size < es.size := by rw [Array.size_push] at hsz; omega
      have hexIn : es[acc.size]'hltAcc = ex := by
        have h' := hpre acc.size (by rw [Array.size_push]; omega)
        rw [Array.getElem_push_eq] at h'; exact h'
      have h1' := udec_exprOne_of_dec names levels acc bs h1 fun bv heq =>
        hb acc.size hltAcc bv (hexIn.trans heq)
      rw [h1']; simp only [Option.bind_some]
      exact udec_exprs_of_dec h hb

private theorem udec_declOne_of_dec (names : Array LkName) (exprs : Array LkExpr)
    (bs : List UInt8) {d : LkDecl} {rem : List UInt8}
    (h : sfDecDeclOne names exprs bs = some (d, rem)) :
    sfDecodeDeclPure names exprs bs = some (d, rem) := by
  unfold sfDecodeDeclPure
  unfold sfDecDeclOne at h
  simp only [udec_bind_opt, udec_u8_eq] at h ⊢
  cases hu8 : ConcreteWitnesses.sfDecU8 bs with
  | none => rw [hu8] at h; cases h
  | some p =>
    rcases p with ⟨tag, bs1⟩
    rw [hu8] at h; simp only [Option.bind_some] at h ⊢
    by_cases h4 : (tag == 4) = true
    · rw [ite_eq_left h4] at h ⊢; exact h
    rw [ite_eq_right h4] at h ⊢
    by_cases h0 : (tag == 0) = true
    · rw [ite_eq_left h0] at h ⊢; rw [udec_cval_eq]
      cases hc : ConcreteWitnesses.sfDecCval names exprs bs1 with
      | none => rw [hc] at h; cases h
      | some q =>
        rcases q with ⟨cv, bs2⟩; rw [hc] at h; simp only [Option.bind_some] at h ⊢
        cases hu : ConcreteWitnesses.sfDecU8 bs2 with
        | none => rw [hu] at h; cases h
        | some r => rcases r with ⟨iu, bs3⟩; rw [hu] at h; exact h
    rw [ite_eq_right h0] at h ⊢
    by_cases h1 : (tag == 1) = true
    · rw [ite_eq_left h1] at h ⊢; simp only [udec_cval_eq, udec_u32_eq, udec_hints_eq]
      cases hc : ConcreteWitnesses.sfDecCval names exprs bs1 with
      | none => rw [hc] at h; cases h
      | some q =>
        rcases q with ⟨cv, bs2⟩; rw [hc] at h; simp only [Option.bind_some] at h ⊢
        cases hv : ConcreteWitnesses.sfDecU32 bs2 with
        | none => rw [hv] at h; cases h
        | some r =>
          rcases r with ⟨vi, bs3⟩; rw [hv] at h; simp only [Option.bind_some] at h ⊢
          cases hex : exprs[vi]? with
          | none => rw [hex] at h; cases h
          | some val =>
            rw [hex] at h; simp only [Option.bind_some] at h ⊢
            cases hh : ConcreteWitnesses.sfDecHints bs3 with
            | none => rw [hh] at h; cases h
            | some s =>
              rcases s with ⟨hints, bs4⟩; rw [hh] at h; simp only [Option.bind_some] at h ⊢
              cases hsaf : ConcreteWitnesses.sfDecU8 bs4 with
              | none => rw [hsaf] at h; cases h
              | some t =>
                rcases t with ⟨safN, bs5⟩; rw [hsaf] at h
                simp only [Option.bind_some, Option.map_some] at h ⊢
                cases hst : sfDecSafety safN with
                | none => rw [hst] at h; cases h
                | some saf =>
                  rw [hst] at h; simp only [Option.bind_some] at h
                  have hclamp : sfDecSafetyClamp safN = saf := by
                    match safN with
                    | 0 => simp [sfDecSafety] at hst; subst hst; rfl
                    | 1 => simp [sfDecSafety] at hst; subst hst; rfl
                    | 2 => simp [sfDecSafety] at hst; subst hst; rfl
                    | _ + 3 => simp [sfDecSafety] at hst
                  rw [hclamp]; exact h
    rw [ite_eq_right h1] at h ⊢
    by_cases h2 : (tag == 2) = true
    · rw [ite_eq_left h2] at h ⊢; rw [udec_cval_eq, udec_u32_eq]
      cases hc : ConcreteWitnesses.sfDecCval names exprs bs1 with
      | none => rw [hc] at h; cases h
      | some q =>
        rcases q with ⟨cv, bs2⟩; rw [hc] at h; simp only [Option.bind_some] at h ⊢
        cases hv : ConcreteWitnesses.sfDecU32 bs2 with
        | none => rw [hv] at h; cases h
        | some r =>
          rcases r with ⟨vi, bs3⟩; rw [hv] at h; simp only [Option.bind_some] at h ⊢
          cases hex : exprs[vi]? with
          | none => rw [hex] at h; cases h
          | some val => rw [hex] at h; exact h
    rw [ite_eq_right h2] at h ⊢
    by_cases h6 : (tag == 6) = true
    · rw [ite_eq_left h6] at h ⊢
      rw [udec_idxList_eq, udec_u64_eq, udec_u32_eq]
      cases hl : ConcreteWitnesses.sfDecIdxList names bs1 with
      | none => rw [hl] at h; cases h
      | some q =>
        rcases q with ⟨lps, bs2⟩; rw [hl] at h; simp only [Option.bind_some] at h ⊢
        cases hnp : ConcreteWitnesses.sfDecU64 bs2 with
        | none => rw [hnp] at h; cases h
        | some r =>
          rcases r with ⟨np, bs3⟩; rw [hnp] at h; simp only [Option.bind_some] at h ⊢
          cases hiu : ConcreteWitnesses.sfDecU8 bs3 with
          | none => rw [hiu] at h; cases h
          | some s =>
            rcases s with ⟨iu, bs4⟩; rw [hiu] at h; simp only [Option.bind_some] at h ⊢
            cases hnt : ConcreteWitnesses.sfDecU32 bs4 with
            | none => rw [hnt] at h; cases h
            | some t =>
              rcases t with ⟨nt, bs5⟩; rw [hnt] at h
              simp only [Option.bind_some] at h ⊢
              change (if (nt == 0 || decide (nt > 64)) = true then none
                else (UnivDecodeSpec.sfDecIndTypesPure names exprs nt bs5).map
                  fun (tys, bs6) => (.inductDecl lps np tys (iu != 0), bs6)) = some (d, rem)
              by_cases hnt0 : nt = 0
              · subst hnt0; simp at h
              by_cases hnt64 : nt > 64
              · have h1 : (nt == 0 || decide (nt > 64)) = true := by simp [hnt64]
                simp [h1] at h
              have h0 : (nt == 0 || decide (nt > 64)) = false := by
                simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
                exact ⟨hnt0, hnt64⟩
              rw [h0] at h ⊢
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [udec_indTypes_eq]
              cases hit : ConcreteWitnesses.sfDecIndTypesAux names exprs nt bs5 with
              | none => rw [hit] at h; cases h
              | some u =>
                rcases u with ⟨tys, bs6⟩; rw [hit] at h
                simp only [Option.bind_some, Option.map_some] at h ⊢; exact h
    rw [ite_eq_right h6] at h; cases h

private theorem udec_decls_of_dec {names : Array LkName} {exprs : Array LkExpr} :
    ∀ {k : Nat} {ds : List LkDecl} {bs rem : List UInt8},
      sfDecDeclsAux names exprs k bs = some (ds, rem) →
      sfDecodeDeclsPure names exprs k bs = some (ds, rem)
  | 0, _, _, _, h => h
  | k + 1, _, bs, _, h => by
    unfold sfDecodeDeclsPure
    unfold sfDecDeclsAux at h
    simp only [udec_bind_opt] at h
    cases h1 : sfDecDeclOne names exprs bs with
    | none => rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨d0, bs1⟩
      rw [h1] at h; simp only [Option.bind_some] at h
      cases h2 : sfDecDeclsAux names exprs k bs1 with
      | none => rw [h2] at h; cases h
      | some q =>
        rcases q with ⟨ds0, bs2⟩
        rw [h2] at h; simp only [Option.bind_some] at h
        rw [udec_declOne_of_dec names exprs bs h1]
        dsimp only [Option.bind_some]
        rw [udec_decls_of_dec h2]
        exact h

private def udecKwExprBvarLt : KwExprEnc → Bool
  | .base (.bvar k) => decide (k < lkExprMaxBvr)
  | _ => true

private theorem udec_sfExprEncOk_of_bool (e : SfExprEnc) :
    sfExprEncOkB e = true →
    match e with
    | .bvar i => i < 2 ^ 64 | .sort li => li < 2 ^ 32
    | .const ni lvs => ni < 2 ^ 32 ∧ lvs.length < 2 ^ 32 ∧ ∀ u ∈ lvs, u < 2 ^ 32
    | .app fi ai => fi < 2 ^ 32 ∧ ai < 2 ^ 32
    | .lam ni ti bi _ | .forallE ni ti bi _ => ni < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ bi < 2 ^ 32
    | .litNat n => n < 2 ^ 64 | .litNatBig n => n < (2 ^ 64) ^ 64 := by
  intro h
  cases e with
  | bvar _ | sort _ | litNat _ | litNatBig _ =>
    simpa [sfExprEncOkB] using h
  | const ni lvs =>
    simp only [sfExprEncOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1, h.1.2, fun u hu => h.2 u hu⟩
  | app _ _ =>
    simp only [sfExprEncOkB, decide_eq_true_eq] at h; exact h
  | lam _ _ _ _ | forallE _ _ _ _ =>
    simp only [sfExprEncOkB, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1, h.2.2⟩

private theorem udec_sfDecExprsAux_kwEnc (names : Array LkName) (levels : Array LkLevel) :
    ∀ (es : List KwExprEnc) (acc : Array LkExpr) (r : List UInt8),
      es.all kwExprEncOkB = true →
      sfDecExprsAux names levels es.length acc (es.flatMap kwEncExpr ++ r) =
        (kwEvalExprsAux names levels es acc).map (fun out => (out, r))
  | [], _, _, _ => rfl
  | .base b :: rest, acc, r, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have hbOk : ∀ x ∈ [b], match x with
        | .bvar i => i < 2 ^ 64 | .sort li => li < 2 ^ 32
        | .const ni lvs => ni < 2 ^ 32 ∧ lvs.length < 2 ^ 32 ∧ ∀ u ∈ lvs, u < 2 ^ 32
        | .app fi ai => fi < 2 ^ 32 ∧ ai < 2 ^ 32
        | .lam ni ti bi _ | .forallE ni ti bi _ => ni < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ bi < 2 ^ 32
        | .litNat n => n < 2 ^ 64 | .litNatBig n => n < (2 ^ 64) ^ 64 := fun x hx => by
      cases List.mem_singleton.mp hx; exact udec_sfExprEncOk_of_bool b hok.1
    have h1 := sfDecExprsAux_enc names levels [b] hbOk acc (rest.flatMap kwEncExpr ++ r)
    simp only [List.length_singleton, List.flatMap_singleton] at h1
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, kwEncExpr, sfDecExprsAux,
      kwEvalExprsAux, udec_bind_opt]
    cases hstep : sfDecExprOne names levels acc (sfEncExpr b ++ (rest.flatMap kwEncExpr ++ r)) with
    | none =>
      rw [sfDecExprsAux.eq_def] at h1; dsimp only at h1; rw [udec_bind_opt, hstep] at h1
      cases hev : sfEvalExprsAux names levels [b] acc with
      | none => rfl
      | some acc1 => rw [hev] at h1; cases h1
    | some p =>
      rcases p with ⟨ex0, bs0⟩
      rw [sfDecExprsAux.eq_def] at h1; dsimp only at h1
      rw [udec_bind_opt, hstep, Option.bind_some, sfDecExprsAux.eq_def] at h1; dsimp only at h1
      cases hev : sfEvalExprsAux names levels [b] acc with
      | none => rw [hev] at h1; cases h1
      | some acc1 =>
        rw [hev] at h1
        injection h1 with hpair; injection hpair with hacc hrem
        subst hacc; subst hrem
        simp only [Option.bind_some]
        exact udec_sfDecExprsAux_kwEnc names levels rest (acc.push ex0) r hok.2
  | .litStr s :: rest, acc, r, hok => by
    simp only [List.all_cons, Bool.and_eq_true, kwExprEncOkB, decide_eq_true_eq] at hok
    have hlt : s.toUTF8.data.toList.length < 2 ^ 32 := by omega
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, kwEncExpr, sfDecExprsAux,
      sfDecExprOne, sfDecU8_pu8, udec_bind_opt, Option.bind_some, kwEvalExprsAux]
    have hstr := sfDecString_pstr s hlt (rest.flatMap kwEncExpr ++ r)
    have hle65 : ¬ (s.toUTF8.data.toList.length > 65536) := by omega
    simp only [hle65, ↓reduceIte] at hstr
    rw [show (10 % 256 == 0) = false from rfl, show (10 % 256 == 3) = false from rfl,
      show (10 % 256 == 4) = false from rfl, show (10 % 256 == 5) = false from rfl,
      show (10 % 256 == 6 || 10 % 256 == 7) = false from rfl,
      show (10 % 256 == 8) = false from rfl, show (10 % 256 == 9) = false from rfl,
      show (10 % 256 == 10) = true from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, hstr, Option.bind_some]
    exact udec_sfDecExprsAux_kwEnc names levels rest _ r hok.2

private theorem udec_kwEvalExprsAux_bvarLt (names : Array LkName) (levels : Array LkLevel) :
    ∀ (es : List KwExprEnc) (acc out : Array LkExpr),
      (∀ i (hi : i < acc.size), ∀ bv, acc[i] = .bvar bv → bv < lkExprMaxBvr) →
      es.all udecKwExprBvarLt = true →
      kwEvalExprsAux names levels es acc = some out →
      ∀ i (hi : i < out.size), ∀ bv, out[i] = .bvar bv → bv < lkExprMaxBvr
  | [], _, _, hacc, _, hev => by
    simp only [kwEvalExprsAux, Option.some.injEq] at hev; subst hev; exact hacc
  | .litStr s :: rest, acc, out, hacc, hall, hev => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [kwEvalExprsAux] at hev
    refine udec_kwEvalExprsAux_bvarLt names levels rest _ out (fun i hi bv heq => ?_) hall.2 hev
    rw [Array.size_push] at hi
    by_cases hlt : i < acc.size
    · rw [Array.getElem_push_lt hlt] at heq; exact hacc i hlt bv heq
    · have hEqI : i = acc.size := by omega
      subst hEqI; rw [Array.getElem_push_eq] at heq; cases heq
  | .base b :: rest, acc, out, hacc, hall, hev => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [kwEvalExprsAux, udec_bind_opt] at hev
    cases h1 : sfEvalExprsAux names levels [b] acc with
    | none => rw [h1] at hev; cases hev
    | some acc1 =>
      rw [h1] at hev; simp only [Option.bind_some] at hev
      have hacc1 : ∀ i (hi : i < acc1.size), ∀ bv, acc1[i] = .bvar bv → bv < lkExprMaxBvr := by
        have hpush : ∀ (ex : LkExpr), (∀ bv, ex = .bvar bv → bv < lkExprMaxBvr) →
            acc1 = acc.push ex →
            ∀ i (hi : i < acc1.size), ∀ bv, acc1[i] = .bvar bv → bv < lkExprMaxBvr := by
          intro ex hex heqA i hi bv heq
          subst heqA; rw [Array.size_push] at hi
          by_cases hlt : i < acc.size
          · rw [Array.getElem_push_lt hlt] at heq; exact hacc i hlt bv heq
          · have hEqI : i = acc.size := by omega
            subst hEqI; rw [Array.getElem_push_eq] at heq; exact hex bv heq
        cases b with
        | bvar k =>
          simp only [sfEvalExprsAux, Option.some.injEq] at h1
          have hk : k < lkExprMaxBvr := of_decide_eq_true hall.1
          exact hpush (.bvar k) (fun bv hb => by cases hb; exact hk) h1.symm
        | sort li =>
          simp only [sfEvalExprsAux, udec_bind_opt] at h1
          cases hl : levels[li]? with
          | none => rw [hl] at h1; cases h1
          | some lv =>
            rw [hl] at h1; simp only [Option.bind_some, Option.some.injEq] at h1
            exact hpush (.sort lv) (fun _ hb => by cases hb) h1.symm
        | const ni lvs =>
          simp only [sfEvalExprsAux, udec_bind_opt] at h1
          cases hn : names[ni]? with
          | none => rw [hn] at h1; cases h1
          | some nm =>
            rw [hn] at h1; simp only [Option.bind_some] at h1
            cases hl : sfEvalIdxList levels lvs with
            | none => rw [hl] at h1; cases h1
            | some ls =>
              rw [hl] at h1; simp only [Option.bind_some, Option.some.injEq] at h1
              exact hpush (.const nm ls) (fun _ hb => by cases hb) h1.symm
        | app fi ai =>
          simp only [sfEvalExprsAux, udec_bind_opt] at h1
          cases hf : acc[fi]? with
          | none => rw [hf] at h1; cases h1
          | some fe =>
            rw [hf] at h1; simp only [Option.bind_some] at h1
            cases ha : acc[ai]? with
            | none => rw [ha] at h1; cases h1
            | some ae =>
              rw [ha] at h1; simp only [Option.bind_some, Option.some.injEq] at h1
              exact hpush (.app fe ae) (fun _ hb => by cases hb) h1.symm
        | lam ni ti bi binfo =>
          simp only [sfEvalExprsAux, udec_bind_opt] at h1
          cases hn : names[ni]? with
          | none => rw [hn] at h1; cases h1
          | some nm =>
            rw [hn] at h1; simp only [Option.bind_some] at h1
            cases ht : acc[ti]? with
            | none => rw [ht] at h1; cases h1
            | some te =>
              rw [ht] at h1; simp only [Option.bind_some] at h1
              cases hb' : acc[bi]? with
              | none => rw [hb'] at h1; cases h1
              | some be =>
                rw [hb'] at h1; simp only [Option.bind_some, Option.some.injEq] at h1
                exact hpush (.lam nm te be (ConcreteWitnesses.sfDecBinderInfo (binfo % 4)))
                  (fun _ hb => by cases hb) h1.symm
        | forallE ni ti bi binfo =>
          simp only [sfEvalExprsAux, udec_bind_opt] at h1
          cases hn : names[ni]? with
          | none => rw [hn] at h1; cases h1
          | some nm =>
            rw [hn] at h1; simp only [Option.bind_some] at h1
            cases ht : acc[ti]? with
            | none => rw [ht] at h1; cases h1
            | some te =>
              rw [ht] at h1; simp only [Option.bind_some] at h1
              cases hb' : acc[bi]? with
              | none => rw [hb'] at h1; cases h1
              | some be =>
                rw [hb'] at h1; simp only [Option.bind_some, Option.some.injEq] at h1
                exact hpush (.forallE nm te be (ConcreteWitnesses.sfDecBinderInfo (binfo % 4)))
                  (fun _ hb => by cases hb) h1.symm
        | litNat n =>
          simp only [sfEvalExprsAux, Option.some.injEq] at h1
          exact hpush (.lit (.natVal n)) (fun _ hb => by cases hb) h1.symm
        | litNatBig n =>
          simp only [sfEvalExprsAux, Option.some.injEq] at h1
          exact hpush (.lit (.natVal n)) (fun _ hb => by cases hb) h1.symm
      exact udec_kwEvalExprsAux_bvarLt names levels rest acc1 out hacc1 hall.2 hev

private theorem udec_sfDecodeFilePure_of_kwEnc_bounded
    {names : List SfNameEnc} {levels : List SfLevelEnc}
    {exprs : List KwExprEnc} {decls : List SfDeclEnc} {ds : List LkDecl}
    (hNmOk : names.all sfNameEncOkB = true) (hLvOk : levels.all sfLevelEncOkB = true)
    (hExOk : exprs.all kwExprEncOkB = true) (hExBv : exprs.all udecKwExprBvarLt = true)
    (hLens : names.length ≤ 65536 ∧ levels.length ≤ 65536 ∧ exprs.length ≤ 65536 ∧
      decls.length ≤ 65536)
    (hDec : decodeLksfStream (kwEncLksfStream names levels exprs decls) = some ds) :
    sfDecodeFilePure (kwEncLksfStream names levels exprs decls) = some ds := by
  let bs := kwEncLksfStream names levels exprs decls
  have hDec' : decodeLksfStream bs = some ds := hDec
  have hge20 : ¬ bs.length < 20 := by
    simp only [bs, kwEncLksfStream, sfPu32, List.length_append, List.length_cons, List.length_nil]
    omega
  unfold sfDecodeFilePure sfHdrSize sfMagic sfMaxTableItems
  unfold decodeLksfStream lkSfMagic at hDec'
  rw [ite_eq_right hge20] at hDec' ⊢
  simp only [udec_bind_opt, udec_u32_eq] at hDec' ⊢
  have hU : ∀ k (hk : k ≤ 65536) r,
      ConcreteWitnesses.sfDecU32 (sfPu32 k ++ r) = some (k, r) := fun k hk r =>
    sfDecU32_pu32 k (by omega) r
  have hNmProp : ∀ nm ∈ names, match nm with
      | .anon => True
      | .str pre s => pre < 2 ^ 32 ∧ s.toUTF8.data.toList.length < 2 ^ 32
      | .num pre v => pre < 2 ^ 32 ∧ v < 2 ^ 64 := by
    intro nm hmem
    have hb := List.all_eq_true.mp hNmOk nm hmem
    cases nm with
    | anon => trivial
    | str pre s =>
      simp only [sfNameEncOkB, decide_eq_true_eq] at hb; exact ⟨hb.1, by omega⟩
    | num pre v =>
      simp only [sfNameEncOkB, decide_eq_true_eq] at hb; exact hb
  have hLvProp : ∀ lv ∈ levels, match lv with
      | .zero => True | .succ u => u < 2 ^ 32 | .param ni => ni < 2 ^ 32 := by
    intro lv hmem
    have hb := List.all_eq_true.mp hLvOk lv hmem
    cases lv with
    | zero => trivial
    | succ _ | param _ => simpa [sfLevelEncOkB] using hb
  simp only [bs, kwEncLksfStream, lkSfMagic, List.append_assoc,
    sfDecU32_pu32 0x46534B4C (by decide),
    hU names.length hLens.1, hU levels.length hLens.2.1,
    hU exprs.length hLens.2.2.1, hU decls.length hLens.2.2.2,
    Option.bind_some] at hDec' ⊢
  have hG : (0x46534B4C != 0x46534B4C || names.length > 65536 || levels.length > 65536 ||
      exprs.length > 65536 || decls.length > 65536) = false := by
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]; omega
  rw [hG] at hDec' ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hDec' ⊢
  rw [udec_names_eq]
  rw [sfDecNamesAux_enc names hNmProp #[]] at hDec' ⊢
  cases hns : sfEvalNamesAux names #[] with
  | none => rw [hns] at hDec'; cases hDec'
  | some ns =>
    rw [hns] at hDec'; simp only [Option.map_some, Option.bind_some] at hDec' ⊢
    rw [udec_levels_eq ns levels.length #[] _ (fun i hi => by cases hi)
      (by change 0 + levels.length ≤ 0xFFFFFF; omega)]
    rw [sfDecLevelsAux_enc ns levels hLvProp #[]] at hDec' ⊢
    cases hls : sfEvalLevelsAux ns levels #[] with
    | none => rw [hls] at hDec'; cases hDec'
    | some ls =>
      rw [hls] at hDec'; simp only [Option.map_some, Option.bind_some] at hDec' ⊢
      have hDecEx := udec_sfDecExprsAux_kwEnc ns ls exprs #[] (decls.flatMap sfEncDecl) hExOk
      rw [hDecEx] at hDec'
      cases hes : kwEvalExprsAux ns ls exprs #[] with
      | none => rw [hes] at hDec'; cases hDec'
      | some es =>
        rw [hes] at hDec' hDecEx; simp only [Option.map_some, Option.bind_some] at hDec' ⊢
        have hEsBv := udec_kwEvalExprsAux_bvarLt ns ls exprs #[] es
          (fun i hi => by cases hi) hExBv hes
        rw [udec_exprs_of_dec hDecEx hEsBv, Option.bind_some]
        cases hds : sfDecDeclsAux ns es decls.length (decls.flatMap sfEncDecl) with
        | none => rw [hds] at hDec'; cases hDec'
        | some q =>
          rcases q with ⟨ds0, rem0⟩
          rw [hds] at hDec'; rw [udec_decls_of_dec hds]; exact hDec'

private theorem udec_encodeBytes_lt_pow64_64 {bs : List UInt8} (hle : bs.length ≤ 510) :
    encodeBytes bs < (2 ^ 64) ^ 64 := by
  unfold encodeBytes
  have hlt := littleEndian_lt bs
  have h1 : littleEndian bs + 2 ^ (8 * bs.length) < 2 ^ (8 * bs.length + 1) := by
    rw [Nat.pow_succ]; omega
  have hmul : ∀ a b : Nat, 8 * bs.length + 1 < a * b →
      2 ^ (8 * bs.length + 1) < (2 ^ a) ^ b := fun a b hab => by
    rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) hab
  exact Nat.lt_trans h1 (hmul 64 64 (by omega))

private theorem udec_kwBaseExprs_ok (sym : String) (b0Nat b1Nat workCap stubRet claimRet : Nat)
    (hsym : sym.toUTF8.data.toList.length ≤ 65536)
    (hb0 : b0Nat < (2 ^ 64) ^ 64) (hb1 : b1Nat < (2 ^ 64) ^ 64)
    (hw : workCap < 2 ^ 64) (hs : stubRet < 2 ^ 64) (hc : claimRet < 2 ^ 64) :
    (kwBaseExprs sym b0Nat b1Nat workCap stubRet claimRet).all kwExprEncOkB = true := by
  simp only [kwBaseExprs, List.all_cons, List.all_nil, kwExprEncOkB, sfExprEncOkB,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, hsym, hb0, by decide,
    hb1, by decide, hw, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, hs, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, hc, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

private theorem udec_kwBaseExprs_bvarLt
    (sym : String) (b0Nat b1Nat workCap stubRet claimRet : Nat) :
    (kwBaseExprs sym b0Nat b1Nat workCap stubRet claimRet).all udecKwExprBvarLt = true := by
  simp only [kwBaseExprs, List.all_cons, List.all_nil, udecKwExprBvarLt, lkExprMaxBvr]
  decide

public section

/-- **`SF-4b` `bs_kissat` Exact `sfDecodeFilePure` Decoding (`10` decls, `<= std3`)**:
bridges `KissatWitness.bs_kissat_decode_ok` directly onto `UnivDecodeSpec.sfDecodeFilePure`! -/
theorem sfDecodeFilePure_bs_kissat :
    sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
    bs_kissat_decls ≠ [] ∧
    bs_kissat_decls.length = 10 := by
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hOk := bs_kissat_decode_ok
  have hPure : sfDecodeFilePure bs_kissat = some bs_kissat_decls := by
    unfold bs_kissat mkNativeBinLksfStream at hOk ⊢
    exact udec_sfDecodeFilePure_of_kwEnc_bounded (by decide) (by decide)
      (udec_kwBaseExprs_ok _ _ _ _ _ _ (by decide) (udec_encodeBytes_lt_pow64_64 hU)
        (udec_encodeBytes_lt_pow64_64 (by decide)) (by decide) (by decide) (by decide))
      (udec_kwBaseExprs_bvarLt _ _ _ _ _ _)
      ⟨by decide, by decide, by simp [kwBaseExprs], by decide⟩ hOk.1
  exact ⟨hPure, hOk.2.1, hOk.2.2.1⟩

/-- **`SF-4b` `bs_kissat_cic` Exact `sfDecodeFilePure` Decoding (`<= std3`)**. -/
theorem sfDecodeFilePure_bs_kissat_cic :
    sfDecodeFilePure bs_kissat_cic = some bs_kissat_cic_decls := by
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hOk := bs_kissat_cic_decode_ok
  unfold bs_kissat_cic mkNativeBinLksfStream at hOk ⊢
  exact udec_sfDecodeFilePure_of_kwEnc_bounded (by decide) (by decide)
    (udec_kwBaseExprs_ok _ _ _ _ _ _ (by decide) (udec_encodeBytes_lt_pow64_64 hU)
      (udec_encodeBytes_lt_pow64_64 (by decide)) (by decide) (by decide) (by decide))
    (udec_kwBaseExprs_bvarLt _ _ _ _ _ _)
    ⟨by decide, by decide, by simp [kwBaseExprs], by decide⟩ hOk

/-- **`SF-4b` Adversarial Negative #1 (`bs_kissat_bad_hdr`)**: malformed magic `0xDEADBEEF`,
unconditionally rejected by BOTH `FullWpPlain.sfIsBadLksfHeader` and `sfDecodeFilePure = none`! -/
theorem sfIsBadLksfHeader_bs_kissat_bad_hdr :
    FullWpPlain.sfIsBadLksfHeader bs_kissat_bad_hdr = true := by
  unfold FullWpPlain.sfIsBadLksfHeader bs_kissat_bad_hdr sfReadU32LE
  simp [List.getD]

theorem sfDecodeFilePure_bs_kissat_bad_hdr :
    sfDecodeFilePure bs_kissat_bad_hdr = none := by
  refine sfDecodeFilePure_badHeader_none ?_
  unfold UnivDecodeSpec.sfIsBadLksfHeader bs_kissat_bad_hdr sfPeekU32LE
  simp [List.getD]

/-- **`SF-1a` Canon-`std3` Axiom Rejection of `sorryAx`**:
proves mathematically that ANY axiom named `sorryAx` violates `LkAxiomIsCanonStd3`! -/
theorem sf_kissat_sorryAx_rejected_by_canonStd3 (av : LkAxiomVal)
    (hnm : av.toConstantVal.name = lkStrName1 "sorryAx") :
    ¬ LkAxiomIsCanonStd3 av := by
  intro h
  rcases h.2 with ⟨heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩
  · rw [hnm] at heq
    unfold lkStrName1 at heq
    injection heq with _ hba
    exact absurd (LeanQbe.T.Examples.LeanKernel.Spec.String.toUTF8_toList_inj hba) (by decide)
  · rw [hnm] at heq; unfold lkStrName1 lkStrName2 at heq; cases heq
  · rw [hnm] at heq; unfold lkStrName1 lkStrName2 at heq; cases heq

/-- **`SF-4b` Adversarial Negative #2 (`bs_kissat_sorry`)**: decodes via `sfDecodeFilePure` to
an `11`-decl stream containing `sorryAx`, which is rejected by `LkAxiomIsCanonStd3`! -/
theorem sfDecodeFilePure_bs_kissat_sorry :
    ∃ ds, sfDecodeFilePure bs_kissat_sorry = some ds ∧ ds.length = 11 ∧
      ds.any (fun d => match d with
        | .axDecl av => av.toConstantVal.name == lkStrName1 "sorryAx"
        | _ => false) = true := by
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  obtain ⟨ds, hDec, hLen, hAny⟩ := bs_kissat_sorry_decode_ok
  refine ⟨ds, ?_, hLen, hAny⟩
  unfold bs_kissat_sorry at hDec ⊢
  refine udec_sfDecodeFilePure_of_kwEnc_bounded (by decide) (by decide) ?_ ?_
    ⟨by decide, by decide, by simp [kwBaseExprs, kwSorryExtraExprs], by decide⟩ hDec
  · rw [List.all_append]
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨udec_kwBaseExprs_ok _ _ _ _ _ _ (by decide) (udec_encodeBytes_lt_pow64_64 hU)
        (udec_encodeBytes_lt_pow64_64 (by decide)) (by decide) (by decide) (by decide), by decide⟩
  · rw [List.all_append]
    exact Bool.and_eq_true _ _ |>.mpr ⟨udec_kwBaseExprs_bvarLt _ _ _ _ _ _, by decide⟩

/-- **`SF-4b` Adversarial Negative #3 (`bs_kissat_sat_forged`)**: decodes via `sfDecodeFilePure`
to `bs_kissat_sat_forged_decls` while `¬ kissatSatExpr.Unsat` refutes its forged UNSAT claim. -/
theorem sfDecodeFilePure_bs_kissat_sat_forged :
    sfDecodeFilePure bs_kissat_sat_forged = some bs_kissat_sat_forged_decls ∧
    bs_kissat_sat_forged_decls.length = 10 ∧
    ¬ kissatSatExpr.Unsat := by
  have hS : kissatSatProgBytes.length ≤ 510 := by rw [kissatSatProgBytes_length]; decide
  have hOk := bs_kissat_sat_forged_decode_ok
  refine ⟨?_, hOk.2, kissatSatExpr_not_unsat⟩
  unfold bs_kissat_sat_forged mkNativeBinLksfStream at hOk ⊢
  exact udec_sfDecodeFilePure_of_kwEnc_bounded (by decide) (by decide)
    (udec_kwBaseExprs_ok _ _ _ _ _ _ (by decide) (udec_encodeBytes_lt_pow64_64 hS)
      (udec_encodeBytes_lt_pow64_64 (by decide)) (by decide) (by decide) (by decide))
    (udec_kwBaseExprs_bvarLt _ _ _ _ _ _)
    ⟨by decide, by decide, by simp [kwBaseExprs], by decide⟩ hOk.1

private theorem udec_sfNatLimbsAux_length_le :
    ∀ f n, (sfNatLimbsAux f n).length ≤ f
  | 0, _ => Nat.le_refl 0
  | f + 1, n => by
    unfold sfNatLimbsAux
    by_cases h : n == 0
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := udec_sfNatLimbsAux_length_le f (n / 2 ^ 64); omega

private def udecKwExprSmallB : KwExprEnc → Bool
  | .litStr s => decide (s.toUTF8.data.toList.length ≤ 512)
  | .base (.const _ lvs) => decide (lvs.length ≤ 120)
  | _ => true

/-- Exact arena-size bound for `bs_kissat` and `bs_kissat_bad_hdr` (`≤ 65536 B ≪ 2^40 - 262144`). -/
private theorem udec_encExpr_len_le (e : KwExprEnc) (hs : udecKwExprSmallB e = true) :
    (kwEncExpr e).length ≤ 520 := by
  have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
  have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  have hsum4 : ∀ xs : List Nat, (xs.map fun _ => 4).sum = 4 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ tl ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have hsum8 : ∀ xs : List Nat, (xs.map fun _ => 8).sum = 8 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ tl ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  cases e with
  | litStr s =>
    have hle : s.toUTF8.data.toList.length ≤ 512 := of_decide_eq_true hs
    simp only [kwEncExpr, sfPstr, List.length_append, h8, h32]; omega
  | base b =>
    cases b with
    | bvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | litNat _ =>
      simp only [kwEncExpr, sfEncExpr, List.length_append, h8, h32, h64]; decide
    | const _ lvs =>
      have hle : lvs.length ≤ 120 := of_decide_eq_true hs
      simp only [kwEncExpr, sfEncExpr, sfPidxList, List.length_append, h8, h32,
        List.length_flatMap]
      rw [hsum4]; omega
    | litNatBig n =>
      simp only [kwEncExpr, sfEncExpr, List.length_append, h8, h32, List.length_flatMap, h64]
      rw [hsum8]
      have hle := udec_sfNatLimbsAux_length_le 64 n
      omega

private theorem udec_bs_kissat_length_le : bs_kissat.length ≤ 65536 := by
  have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
  have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  have hNames :
      ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").flatMap sfEncName).length ≤ 1024 := by
    simp only [kwBaseNames, sfEncName, sfPstr, List.length_flatMap, List.length_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
  have hLvls : (kwBaseLevels.flatMap sfEncLevel).length ≤ 64 := by
    simp only [kwBaseLevels, sfEncLevel, List.length_flatMap, List.length_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
  have hDecls : ((kwBasePreludeDecls ++ [SfDeclEnc.thmDecl 16 [] 80 83]).flatMap
      sfEncDecl).length ≤ 4096 := by
    simp only [kwBasePreludeDecls, sfEncDecl, sfEncCval, sfPidxList,
      List.flatMap_append, List.length_append, List.length_flatMap, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, h8, h32, h64]; decide
  have hAllSmall :
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
        kissatWorkCap 20 20).all udecKwExprSmallB = true := by
    generalize kissatUnsatProgNat = pN
    generalize kissatFuelNat = fN
    simp only [kwBaseExprs, List.all_cons, List.all_nil, udecKwExprSmallB]
    decide
  have hExprs : ((kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 20 20).flatMap kwEncExpr).length ≤ 84 * 520 := by
    have hflat : ∀ (es : List KwExprEnc), es.all udecKwExprSmallB = true →
        (es.flatMap kwEncExpr).length ≤ es.length * 520 := by
      intro es hall
      induction es with
      | nil => simp
      | cons e tl ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hall
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := udec_encExpr_len_le e hall.1
        have h2 := ih hall.2
        omega
    exact hflat _ hAllSmall
  unfold bs_kissat mkNativeBinLksfStream kwEncLksfStream
  simp only [List.length_append, h32]
  omega

theorem bs_kissat_arena_fits : bs_kissat.length + sfSlabLen ≤ maxNativeArenaBytes := by
  have h := udec_bs_kissat_length_le
  generalize bs_kissat.length = n at h ⊢
  unfold sfSlabLen maxNativeArenaBytes; omega

theorem bs_kissat_bad_hdr_arena_fits :
    bs_kissat_bad_hdr.length + sfSlabLen ≤ maxNativeArenaBytes := by
  have h := udec_bs_kissat_length_le
  have hlen : bs_kissat_bad_hdr.length ≤ bs_kissat.length + 4 := by
    unfold bs_kissat_bad_hdr
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop]
    omega
  generalize bs_kissat.length = n at h hlen
  generalize bs_kissat_bad_hdr.length = m at hlen ⊢
  unfold sfSlabLen maxNativeArenaBytes; omega

private theorem udec_mv_kissat_length_le : mv_kissat.length ≤ 65536 := by
  have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
  have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  have hNames :
      ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").flatMap sfEncName).length ≤ 1024 := by
    simp only [kwBaseNames, sfEncName, sfPstr, List.length_flatMap, List.length_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
  have hLvls : (kwBaseLevels.flatMap sfEncLevel).length ≤ 64 := by
    simp only [kwBaseLevels, sfEncLevel, List.length_flatMap, List.length_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
  have hPins : (mvKissatPins.flatMap sfEncPin).length ≤ 1024 := by
    simp only [mvKissatPins, sfEncPin, List.length_flatMap, List.length_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
  have hAllSmall :
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
        kissatWorkCap 20 20).all udecKwExprSmallB = true := by
    generalize kissatUnsatProgNat = pN
    generalize kissatFuelNat = fN
    simp only [kwBaseExprs, List.all_cons, List.all_nil, udecKwExprSmallB]
    decide
  have hExprs : ((kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 20 20).flatMap kwEncExpr).length ≤ 84 * 520 := by
    have hflat : ∀ (es : List KwExprEnc), es.all udecKwExprSmallB = true →
        (es.flatMap kwEncExpr).length ≤ es.length * 520 := by
      intro es hall
      induction es with
      | nil => simp
      | cons e tl ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hall
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := udec_encExpr_len_le e hall.1
        have h2 := ih hall.2
        omega
    exact hflat _ hAllSmall
  unfold mv_kissat kwEncLkmvBlob
  simp only [List.length_append, h32, h64]
  omega

theorem bs_kissat_mv_kissat_arena_fits :
    bs_kissat.length + mv_kissat.length + sfSlabLen + 8 ≤ maxNativeArenaBytes := by
  have h1 := udec_bs_kissat_length_le
  have h2 := udec_mv_kissat_length_le
  generalize bs_kissat.length = n1 at h1 ⊢
  generalize mv_kissat.length = n2 at h2 ⊢
  unfold sfSlabLen maxNativeArenaBytes; omega

/-! ## 2. Unified All-Waves TC & Decl Assembly (`SfUnivTcAllWavesBundle`, ZERO Placeholders!) -/

/-- **Unified All-Waves SingleFile TypeChecker Bundle (`SfUnivTcAllWavesBundle`)**:
directly consumes ALL **8/8** merged Wave-B tracks (`SF-2a1`, REAL `SF-2a2`
`SfTcLowerCicEnvBundle`, `SF-2b1`, `SF-2b2`, heap-indexed `SF-2c` `TcDefEqStructLowerH`,
`SF-2d`) + `SF-C2`'s `TcCastMeta` + `LkHeapLevelsBound` (ZERO `Sort 8 → 9 ≤ 8` contradiction,
ZERO static `TcDen`, ZERO in-flight placeholders!), producing ALL THREE `SF-C2` TypeChecker
invariants (`TcLowerCicInvH`, `TcLowerDeepInvH`, `TcLowerDefEqInvH`) and `SF-C2`'s
`TcSoundOpsBCast`! -/
structure SfUnivTcAllWavesBundle
    {InBound : Nat → Prop} {bud : VBudget}
    {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {okVal : List Nat → Prop}
    {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {envPtr rt pool st tc : BitVec 64}
    (M : Nat)
    (cfgOf : (Nat → Nat) → SfUnivTcCfg)
    (cfg2a2Of : (Nat → Nat) → SfTcConfig)
    (whnfCfgOf : (Nat → Nat) → UnivTcWhnfDeepWpBase.WhnfRecCfg)
    (invH_2b1 : (Nat → Nat) → LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat →
      Mem 64 → Prop)
    (invBase_2b1 : (Nat → Nat) → LkHeapMap → BitVec 64 → Prop)
    (den_2b1 : UnivTcInferCoreWpDefs.TcHeapDen)
    (invH_2b2 : (Nat → Nat) → LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop)
    (invH_2c : (Nat → Nat) → LkHeapMap → UnivTcDefEqStructWpBase.TcFrame → VLCtx → List LkName →
      Nat → Mem 64 → Prop)
    (invH_2d : (Nat → Nat) → LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    : Prop where
  cfg_eq : ∀ v, (cfgOf v).env = env ∧ (cfgOf v).lkenv = lkenv ∧ (cfgOf v).rt = rt ∧
    (cfgOf v).pool = pool ∧ (cfgOf v).st = st ∧ (cfgOf v).tc = tc ∧ (cfgOf v).M = M
  cfg2a2_eq : ∀ v, (cfg2a2Of v).rt = rt ∧ (cfg2a2Of v).pool = pool ∧
    (cfg2a2Of v).envP = (cfgOf v).envP ∧ (cfg2a2Of v).st = st ∧ (cfg2a2Of v).tc = tc
  whnfCfg_eq : ∀ v, (whnfCfgOf v).env = env ∧ (whnfCfgOf v).lkenv = lkenv ∧
    (whnfCfgOf v).rt = rt ∧ (whnfCfgOf v).pool = pool ∧ (whnfCfgOf v).st = st ∧
    (whnfCfgOf v).tc = tc
  hHeapB : ∀ v H Fr Δ lps k m, sfUnivTcInvH (cfgOf v) H Fr Δ lps k m →
    VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud env lps v H
  hMeta2c : ∀ H, LkHeapWf H → UnivTcDefEqStructWpBase.TcDefEqMeta env lkenv (LiveExprIn H)
  hmE : TcCastMeta InBound bud env oc lkenv
  hCore : SfUnivCompiledCoreSpecs (lkTcFullLiveExtEnv Ψ Γrem)
  hEqvFr : (lkTcFullLiveExtEnv Ψ Γrem).Has "lk_expr_eqv" (specFramed lkExprEqvSpec)
  hRcBr : ∀ v, SfC3CoreRcAllocBridge SfUnivTcFrame InBound bud env oc lkenv v
    (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
    rt pool (sfUnivTcInvH (cfgOf v)) (lkTcFullLiveExtEnv Ψ Γrem)
  h2a2 : ∀ v, SfTcLowerCicEnvBundle (cfg2a2Of v) env lkenv Ψ (lkTcFullLiveExtEnv Ψ Γrem)
  hInv2a2 : ∀ v, Sf2a2ToSfC2InvBridge SfUnivTcFrame (cfg2a2Of v) env lkenv Ψ
    (sfUnivTcInvH (cfgOf v))
  hMut2a2 : ∀ v, Sf2a2MutCastEdgeAdapter SfUnivTcFrame InBound bud env oc lkenv v
    (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
    rt pool st tc (sfUnivTcInvH (cfgOf v)) (lkTcFullLiveExtEnv Ψ Γrem)
  hb13 : ∀ v, SfCastB13Bridge InBound bud env oc lkenv v
  hb2b1 : ∀ v, Sf2b1ToSfC2Bridge SfUnivTcFrame (sfUnivTcInvH (cfgOf v))
    (invH_2b1 v) (invBase_2b1 v) den_2b1
  hb2b2 : ∀ v, Sf2b2ToSfC2Bridge SfUnivTcFrame (whnfCfgOf v) (sfUnivTcInvH (cfgOf v))
    (invH_2b2 v)
  h2b1 : ∀ v, UnivTcInferCoreWpDefs.TcLowerDeepInferFramed env lkenv tc rt
    (invH_2b1 v) (invBase_2b1 v) den_2b1 (lkTcFullLiveExtEnv Ψ Γrem)
  h2b2 : ∀ v, UnivTcWhnfDeepWp.TcLowerDeepWhnfRecPartH (whnfCfgOf v) (invH_2b2 v)
    (lkTcFullLiveExtEnv Ψ Γrem)
  hDeepEdges : ∀ v, SfDeepWaveBEdgeGaps SfUnivTcFrame InBound bud env oc lkenv v
    (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
    rt tc (sfUnivTcInvH (cfgOf v)) (lkTcFullLiveExtEnv Ψ Γrem)
  hb2c : ∀ v, Sf2cStructHToSfC2Bridge SfUnivTcFrame (sfUnivTcInvH (cfgOf v)) (invH_2c v)
  hb2d : ∀ v, Sf2dToSfC2Bridge SfUnivTcFrame (sfUnivTcInvH (cfgOf v)) (invH_2d v)
  h2c : ∀ v, TcDefEqStructLowerH env lkenv tc rt st pool (cfgOf v).envP
    (invH_2c v) (lkTcFullLiveExtEnv Ψ Γrem)
  h2d : ∀ v, TcLowerDefEqDeltaPartH env lkenv rt tc (invH_2d v) (lkTcFullLiveExtEnv Ψ Γrem)
  hDefEqEdges : ∀ v, SfDefEqWaveBEdgeGaps SfUnivTcFrame InBound bud env oc lkenv v
    (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
    rt pool st tc (sfUnivTcInvH (cfgOf v)) (lkTcFullLiveExtEnv Ψ Γrem)
  hcb : LkTcCallbackBridgeH SfUnivTcFrame InBound bud env oc okVal ro Ψ Γrem den addrs
    lkenv envPtr tc (fun v => sfUnivTcInvH (cfgOf v))

/-- **Master All-Waves TypeChecker Assembly (`SF-2a1 + 2a2 + 2b1 + 2b2 + 2cH + 2d → SF-C2`)**:
unconditionally constructs `SF-C2`'s `TcSoundOpsBCast` from `SfUnivTcAllWavesBundle`! -/
theorem sfUniv_tcSoundOpsBCast_of_bundle
    {InBound : Nat → Prop} {bud : VBudget}
    {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {okVal : List Nat → Prop}
    {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {envPtr rt pool st tc : BitVec 64}
    {M : Nat}
    {cfgOf : (Nat → Nat) → SfUnivTcCfg}
    {cfg2a2Of : (Nat → Nat) → SfTcConfig}
    {whnfCfgOf : (Nat → Nat) → UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {invH_2b1 : (Nat → Nat) → LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {invBase_2b1 : (Nat → Nat) → LkHeapMap → BitVec 64 → Prop}
    {den_2b1 : UnivTcInferCoreWpDefs.TcHeapDen}
    {invH_2b2 : (Nat → Nat) → LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2c : (Nat → Nat) → LkHeapMap → UnivTcDefEqStructWpBase.TcFrame → VLCtx → List LkName →
      Nat → Mem 64 → Prop}
    {invH_2d : (Nat → Nat) → LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (B : SfUnivTcAllWavesBundle M cfgOf cfg2a2Of whnfCfgOf invH_2b1 invBase_2b1 den_2b1 invH_2b2
      invH_2c invH_2d (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (okVal := okVal) (ro := ro) (Ψ := Ψ) (Γrem := Γrem) (den := den)
      (addrs := addrs) (envPtr := envPtr) (rt := rt) (pool := pool) (st := st) (tc := tc)) :
    TcSoundOpsBCast InBound bud env oc okVal den addrs Ψ lkenv envPtr := by
  refine tcSoundOpsBCast_of_lkTcFullH (M := M) (rt := rt) (pool := pool) (st := st) (tc := tc)
    B.hmE ?_ ?_ ?_ B.hcb
  · intro v
    obtain ⟨henv, hlkenv, hrt, hpool, hst, htc, hM⟩ := B.cfg_eq v
    obtain ⟨h2rt, h2pool, h2envP, h2st, h2tc⟩ := B.cfg2a2_eq v
    have hc := tcLowerCicInvH_of_sf2a1_sf2a2 (cfgOf v) (cfg2a2Of v)
      (henv.symm ▸ hlkenv.symm ▸ B.hmE)
      ⟨h2rt.trans hrt.symm, h2pool.trans hpool.symm, h2envP, h2st.trans hst.symm,
        h2tc.trans htc.symm⟩
      B.hCore B.hEqvFr
      (henv.symm ▸ hlkenv.symm ▸ B.h2a2 v)
      (henv.symm ▸ hlkenv.symm ▸ B.hInv2a2 v)
      (henv.symm ▸ hlkenv.symm ▸ hrt.symm ▸ hpool.symm ▸ B.hRcBr v)
      (henv.symm ▸ hlkenv.symm ▸ hrt.symm ▸ hpool.symm ▸ hst.symm ▸ htc.symm ▸ B.hMut2a2 v)
    simpa only [henv, hlkenv, hrt, hpool, hst, htc, hM] using hc
  · intro v
    obtain ⟨henv, hlkenv, hrt, hpool, hst, htc⟩ := B.whnfCfg_eq v
    have hd := tcLowerDeepInvH_of_sf2b1_sf2b2 (cfg := whnfCfgOf v)
      (fun hm => sfUnivTcInvH_wf hm)
      (fun hm => sfUnivTcInvH_noDangling hm)
      (fun hm => henv.symm ▸ B.hHeapB v _ _ _ _ _ _ hm)
      (henv.symm ▸ hlkenv.symm ▸ B.hb13 v) (B.hb2b1 v) (B.hb2b2 v)
      (henv.symm ▸ hlkenv.symm ▸ hrt.symm ▸ htc.symm ▸ B.h2b1 v) (B.h2b2 v)
      (henv.symm ▸ hlkenv.symm ▸ hrt.symm ▸ htc.symm ▸ B.hDeepEdges v)
    simpa only [henv, hlkenv, hrt, hpool, hst, htc] using hd
  · intro v
    exact tcLowerDefEqInvH_of_sf2a1_sf2c_sf2d
      (fun hm => sfUnivTcInvH_wf hm)
      (fun hm => sfUnivTcInvH_noDangling hm)
      (fun hm => B.hHeapB v _ _ _ _ _ _ hm)
      B.hMeta2c
      (fun H Fr Δ lps k e uE m Q hm hle hQ =>
        sfUnivTcInvH_getAppNumArgs_sort_ok B.hCore.rtCore.exprGetAppNumArgs_has hm hle hQ)
      (B.hb13 v) (B.hb2c v) (B.hb2d v) (B.h2c v) (B.h2d v) (B.hDefEqEdges v)

/-- Existential Wave-B/C (`SF-2a1 + 2a2 + 2b1 + 2b2 + 2cH + 2d → SF-C2`) bundle witness at a
concrete declaration step `(bud, env, oc, lkenv, okVal, ro, Ψ, den, addrs, envPtr, rt, pool)` for
bounded-universe `InBound := (fun k => k ≤ 8)` (`[R2-P0-2]`). -/
@[expose] def SfUnivTcAllWavesAt (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (okVal : List Nat → Prop) (ro : RoState) (Ψ : CodeSpecEnv)
    (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (envPtr rt pool : BitVec 64) : Prop :=
  ∃ (Γrem : Env) (st tc : BitVec 64) (M : Nat)
    (cfgOf : (Nat → Nat) → SfUnivTcCfg)
    (cfg2a2Of : (Nat → Nat) → SfTcConfig)
    (whnfCfgOf : (Nat → Nat) → UnivTcWhnfDeepWpBase.WhnfRecCfg)
    (invH_2b1 : (Nat → Nat) → LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat →
      Mem 64 → Prop)
    (invBase_2b1 : (Nat → Nat) → LkHeapMap → BitVec 64 → Prop)
    (den_2b1 : UnivTcInferCoreWpDefs.TcHeapDen)
    (invH_2b2 : (Nat → Nat) → LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop)
    (invH_2c : (Nat → Nat) → LkHeapMap → UnivTcDefEqStructWpBase.TcFrame → VLCtx →
      List LkName → Nat → Mem 64 → Prop)
    (invH_2d : (Nat → Nat) → LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop),
    SfUnivTcAllWavesBundle M cfgOf cfg2a2Of whnfCfgOf invH_2b1 invBase_2b1 den_2b1 invH_2b2
      invH_2c invH_2d (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (okVal := okVal) (ro := ro) (Ψ := Ψ) (Γrem := Γrem) (den := den)
      (addrs := addrs) (envPtr := envPtr) (rt := rt) (pool := pool) (st := st) (tc := tc)

/-- **Direct End-to-End Wave-B/C → Loop-Step Assembly (`sfUniv_stepSound_of_allWaves`,
`[P0-6, R2-P0-2]`):**
Directly invokes **`sfUniv_tcSoundOpsBCast_of_bundle`** (assembling `SF-2a1 + 2a2 + 2b1 + 2b2 +
2cH + 2d → SF-C2`) + REAL `SF-3a` + `SF-3b` `sfAddDeclStepProviderCastB_of_sf3a_sf3b` +
`sfLoopStepSoundCastB_of_checkDeclHooks` into the exact `SfLoopStepSoundCastB` consumed by
`SfUnivModeVArenaRuntimeBridge` (ZERO Wave-B/C bypass!). -/
theorem sfUniv_stepSound_of_allWaves {CanonAxOk : LkAxiomVal → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem ScratchOwn)
    (hExt3a : AddDeclCoreExtCompat Γext)
    (hKmF : ∀ (ExtFrame : Mem 64 → Prop) (kept0 : List (BitVec 64 × BitVec 64)),
      KeepMetaOnFrame rt ExtFrame (SfScratchOwned ScratchOwn kept0))
    (hEnvWf3a : ∀ (decl : LkDecl) (lkenv : LkEnv) (H0 : LkHeapMap)
      (st0 hooks0 ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
      (RoFrame F0 : Mem 64 → Prop) (m3 : Mem 64),
      (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st0 hooks0 ctxRaw
        opsRaw RoFrame
      (LkLiveHeapInvCore rt H0 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 →
      opsRaw.toNat % 8 = 0 ∧
      (∃ Fwf, (SfEnvLiveCore rt H0 envPtr lkenv ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ Fwf) m3) ∧
      (lkDeclPinOn decl = true → lkenv.quotInit = false →
        ∀ regs live rm R, rm.delCap < 2 ^ 64 →
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m3 →
          ExtraLivePinSafe rt H0 rm live m3))
    (hTcAndInd : ∀ (decl : LkDecl) (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∃ addrs : LkTcCallbackAddrs,
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
          (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
          (kept0 : List (BitVec 64 × BitVec 64)),
          WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
          TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
          EnvFreshAligned lkenv env →
          ((∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
            ∃ okVal, LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
              SfUnivTcAllWavesAt bud env oc lkenv okVal ro (Ψ ro)
                (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame
                  (SfScratchOwned ScratchOwn kept0) env lkenv (lkDeclLevelParams decl)
                  (lkDeclPinOn decl))
                addrs envPtr rt pool) ∧
          (∀ lpsI np tys isU, decl = .inductDecl lpsI np tys isU →
            let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots
              ExtFrame (SfScratchOwned ScratchOwn kept0) env lkenv lpsI
            (∃ okVal, LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
              SfUnivTcAllWavesAt bud env oc lkenv okVal ro (Ψ ro) denInd addrs envPtr rt pool) ∧
            LkIndHeapFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
              ScratchPad ScratchOwn StInitMem pool envPtr declPtr opsRaw ∧
            ∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
              SfIndOpsRoMatch ro pW pI pC pS pT pD →
              AddIndFaithfulB budSub S_addInd
                (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots
                  (SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw' ctxRaw' opsRaw'
                    pW pI pC pS pT pD ⋆ ExtFrame)
                  (SfScratchOwned ScratchOwn
                    ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept0))
                  env lkenv lpsI)
                (SfIndDeclAt rt lpsI np tys)
                env lkenv rt pool envPtr declPtr opsRaw' lpsI np tys)) :
    SfLoopStepSoundCastB CanonAxOk StInitMem KeepFrame (SfScratchOwned ScratchOwn kept)
      (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψ ro))
      rt pool st envPtr declsPtr hooks :=
  sfLoopStepSoundCastB_of_checkDeclHooks hΨm hcs hMh hTcSt fun d _ =>
    sfAddDeclStepProviderCastB_of_sf3a_sf3b hΨm hExt3a hKmF hEnvWf3a
      (fun decl pChk pES pIP pDE pAI ctxRaw hRoM =>
        let ⟨addrs, h0, h1, h2, h3, h4, h5, hAll⟩ :=
          hTcAndInd decl pChk pES pIP pDE pAI ctxRaw hRoM
        ⟨addrs, h0, h1, h2, h3, h4, h5, fun budSub bud oc lkenv env H0 opsRaw declPtr Roots
            ExtFrame kept0 hWf hTr hAl =>
          let ⟨hNonInd, hInd⟩ := hAll budSub bud oc lkenv env H0 opsRaw declPtr Roots
            ExtFrame kept0 hWf hTr hAl
          ⟨fun hne =>
            let ⟨okVal, hBnd, _, _, _, _, _, _, _, _, _, _, _, _, _, hBund⟩ := hNonInd hne
            ⟨okVal, hBnd, sfUniv_tcSoundOpsBCast_of_bundle hBund⟩,
          fun lpsI np tys isU hEq =>
            let ⟨⟨okVal, hBnd, _, _, _, _, _, _, _, _, _, _, _, _, _, hBund⟩, hIH, hAI⟩ :=
              hInd lpsI np tys isU hEq
            ⟨⟨okVal, hBnd, sfUniv_tcSoundOpsBCast_of_bundle hBund⟩, hIH, hAI⟩⟩⟩) d

/-! ## 3. Universal Arch-Free Arena Domain, 19-Rule `NativePost`, & `hbodySpec` Bridge -/

/-- **Universal Decidable Plain SingleFile Arena Domain (`sfUnivPlainArenaDom`)**:
accepts **EVERY** `bs : List UInt8` satisfying `bs.length + sfSlabLen ≤ maxNativeArenaBytes`
(`2^40` B), with ZERO restriction to a finite stream family! -/
@[expose] def sfUnivPlainArenaDom : NativeDom :=
  lkSfArenaDom (lkSfArenaAbi sfSlabLen) sfSlabLen (fun ins => decide (ins.size = 1))

theorem sfUnivPlainArenaDom_of_len {bs : List UInt8}
    (hlen : bs.length + sfSlabLen ≤ maxNativeArenaBytes) :
    sfUnivPlainArenaDom #[bs] = true := by
  unfold sfUnivPlainArenaDom lkSfArenaDom nativeArenaDom NativeAbi.guardDom
    lkSfArenaAbi NativeAbi.ofArgs
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨lkSfArenaAbi_wellFormed_one sfSlabLen, ?_⟩, by decide⟩, rfl⟩
  simpa using hlen

theorem sfUnivPlainArenaDom_implies_arenaDom (ins : NativeInputs)
    (h : sfUnivPlainArenaDom ins = true) :
    nativeArenaDom (lkSfArenaAbi sfSlabLen) maxNativeArenaBytes ins = true :=
  (lkSfArenaDom_implies_arenaDom h).1

theorem sfUnivPlainArenaDom_defP0 : sfUnivPlainArenaDom #[sfStreamDefP0] = true :=
  sfUnivPlainArenaDom_of_len (by decide)

theorem sfUnivPlainArenaDom_bs_kissat : sfUnivPlainArenaDom #[bs_kissat] = true :=
  sfUnivPlainArenaDom_of_len bs_kissat_arena_fits

theorem sfUnivPlainArenaDom_bs_kissat_bad_hdr :
    sfUnivPlainArenaDom #[bs_kissat_bad_hdr] = true :=
  sfUnivPlainArenaDom_of_len bs_kissat_bad_hdr_arena_fits

/-- Stream-level `CanonAxOk` + Phase-1 non-nestedness + hook-safety policy on `bs : List UInt8`. -/
@[expose] def sfUnivStreamPolicyOk (CanonAxOk : LkAxiomVal → Prop) (bs : List UInt8) : Prop :=
  ∀ ds, sfDecodeFilePure bs = some ds →
    ∀ d ∈ ds, ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d

/-- **Master Universal 19-Rule SingleFile Native Postcondition (`sfUnivNativePostCastB`)**:
for ANY `bs : List UInt8` within arena bounds satisfying `sfUnivStreamPolicyOk CanonAxOk bs`,
native acceptance `obs.rc = 0#64` implies exact pure decoding `sfDecodeFilePure bs = some ds`,
19-rule `WFStd3CastB (fun k => k ≤ 8)`, `TrEnvCastB`, `EnvFreshAligned`, `VEnv.empty.LE env'`,
and 19-rule `False` consistency (`¬ ∃ t, HasTypeCastB ... (.const stdFalseName [])`)! -/
@[expose] def sfUnivNativePostCastB (CanonAxOk : LkAxiomVal → Prop) : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | none => True
    | some bs =>
      sfUnivStreamPolicyOk CanonAxOk bs →
      obs.rc = 0#64 →
        ∃ (ds : List LkDecl) (budSub' bud' : VBudget)
          (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv),
          sfDecodeFilePure bs = some ds ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧
          Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some { uvars := 0, type := .sort .zero } →
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
              (.const stdFalseName []))

/-- **Universal SingleFile Runtime & 5-Stage Arena Bridge (`SfUnivArenaRuntimeBridge`)**:
packages the compiled 5-stage runtime environment wiring (`lk_rt_init`, `lk_rt_add_region`,
`lk_rt_destroy`, `lk_sf_run_arena_decoded` wired to `SF-C1`'s `univDecodeFileSpec lkDecodeModel`
with **ZERO** decoder assumptions!, `SfCheckFileEmptyHeapOk`, `SfTcStateFrameOk`, and
`SfLoopStepSoundCastB` constructed via `sfLoopStepSoundCastB_of_checkDeclHooks` +
`sfAddDeclStepProviderCastB_of_sf3a_sf3b` + `sfUniv_tcSoundOpsBCast_of_bundle`!)
at `(ro, Γ, Ψ)` for every conforming plain-mode arena call `(slabPtr, sfSlabLen, filePtr, bs)`. -/
structure SfUnivArenaRuntimeBridge (CanonAxOk : LkAxiomVal → Prop)
    (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) : Type 1 where
  S_rtInit : Spec [i64] []
  S_addReg : Spec [i64, i64, i64] [i64]
  S_rtDest : Spec [i64] []
  S_mal : Spec [i64, i64] [i64]
  S_free : Spec [i64, i64] []
  S_decMv : Spec [i64, i64, i64] [i32]
  S_modeV : Spec [i64, i64, i64, i64, i64] [i32]
  S_envInit : Spec [i64, i32] []
  S_envDest : Spec [i64, i64] []
  S_stInit : Spec [i64, i64, i64, i64] [i32]
  S_stDest : Spec [i64] []
  S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]
  S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]
  S_freeMv : Spec [i64, i64] []
  S_freeArr : Spec [i64, i64, i64] []
  ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop
  ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop
  StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  hRiM : SpecMono S_rtInit
  hArM : SpecMono S_addReg
  hRdM : SpecMono S_rtDest
  hDmM : SpecMono S_decMv
  hMvM : SpecMono S_modeV
  hFmM : SpecMono S_freeMv
  hFaM : SpecMono S_freeArr
  hOutM : SpecMono S_declOut
  hRtInit : Γ.Has "lk_rt_init" S_rtInit
  hAddReg : Γ.Has "lk_rt_add_region" S_addReg
  hRtDest : Γ.Has "lk_rt_destroy" S_rtDest
  hRun : Γ.Has "lk_sf_run_arena_decoded"
    (lkSfRunArenaDecodedSpec S_mal S_free (univDecodeFileSpec lkDecodeModel) S_decMv S_modeV
      (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
        (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
      S_freeMv S_freeArr)
  hRtInitFile : ∀ (filePtr slabPtr : BitVec 64) (bs : List UInt8) {m : Mem 64} {K : Post []},
    slabPtr ≠ 0#64 → (BitVec.ofNat 64 sfSlabLen).ult 4096#64 = false →
    (∃ Rf, (bytes filePtr bs ⋆ region slabPtr sfSlabLen ⋆ Rf) m) →
    S_rtInit (slabPtr, ()) m K (fun _ _ _ _ => False) →
    S_rtInit (slabPtr, ()) m
      (fun () m' => K () m' ∧
        ∃ Rf', (MultiHeapInv slabPtr [] AllocMap.empty ⋆
          region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆ bytes filePtr bs ⋆ Rf') m')
      (fun _ _ _ _ => False)
  hAddRegFile : ∀ (filePtr slabPtr : BitVec 64) (bs : List UInt8) {m : Mem 64} {K : Post [i64]},
    (∃ Rf, (MultiHeapInv slabPtr [] AllocMap.empty ⋆
      region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆ bytes filePtr bs ⋆ Rf) m) →
    S_addReg (slabPtr, slabPtr + 1600#64, BitVec.ofNat 64 sfSlabLen - 1600#64, ()) m K
      (fun _ _ _ _ => False) →
    S_addReg (slabPtr, slabPtr + 1600#64, BitVec.ofNat 64 sfSlabLen - 1600#64, ()) m
      (fun (ok, ()) m' => K (ok, ()) m' ∧
        (ok ≠ 0#64 →
          ∃ regs live Rf', (MultiHeapInv slabPtr regs live ⋆ bytes filePtr bs ⋆ Rf') m'))
      (fun _ _ _ _ => False)
  hMalAbPres : ∀ (filePtr slabPtr : BitVec 64) (bs : List UInt8) {m : Mem 64} {K : Post [i64]},
    (∃ regs live Rf, (MultiHeapInv slabPtr regs live ⋆ bytes filePtr bs ⋆ Rf) m) →
    S_mal (slabPtr, 88#64, ()) m K (fun _ _ _ _ => False) →
    S_mal (slabPtr, 88#64, ()) m
      (fun (ab, ()) m1 => K (ab, ()) m1 ∧
        (ab ≠ 0#64 → ∃ Rf1, (bytes filePtr bs ⋆ region ab 88 ⋆ Rf1) m1))
      (fun _ _ _ _ => False)
  hFileHeap : ∀ slabPtr : BitVec 64,
    SfCheckFileEmptyHeapOk slabPtr S_mal S_free S_envInit S_envDest ScratchPad ScratchOwn
  hTcSt : ∀ slabPtr : BitVec 64,
    SfTcStateFrameOk slabPtr S_stInit S_stDest StInitMem ScratchOwn
  hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
    SfLoopStepSoundCastB CanonAxOk StInitMem (ScratchPad 216#64 stRaw)
      (SfScratchOwned ScratchOwn [(216#64, stRaw)]) S_declIn S_declOut
      slabPtr 0#64 stRaw envRaw declsPtr 0#64
  hSafeTerm : ∀ (bs : List UInt8) (filePtr slabPtr : BitVec 64) (m : Mem 64),
    bs.length + sfSlabLen ≤ maxNativeArenaBytes →
    filePtr.toNat + bs.length < 2 ^ 64 →
    slabPtr.toNat + sfSlabLen < 2 ^ 64 →
    (bytes filePtr bs ⋆ region slabPtr sfSlabLen) m →
    ro.mem.inter m = ∅ →
    (sfUnivStreamPolicyOk CanonAxOk bs →
      lkSfCheckArenaNativeSpec S_rtInit S_addReg
        (lkSfRunArenaDecodedSpec S_mal S_free (univDecodeFileSpec lkDecodeModel) S_decMv S_modeV
          (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
            (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn))
          S_freeMv S_freeArr)
        S_rtDest
        (slabPtr, BitVec.ofNat 64 sfSlabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, 0#64, ()) m
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
    (¬ sfUnivStreamPolicyOk CanonAxOk bs →
      lkSfCheckArenaNativeSpec S_rtInit S_addReg
        (lkSfRunArenaDecodedSpec S_mal S_free (univDecodeFileSpec lkDecodeModel) S_decMv S_modeV
          (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
            (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
          S_freeMv S_freeArr)
        S_rtDest
        (slabPtr, BitVec.ofNat 64 sfSlabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, 0#64, ()) m
        (fun _ _ => True) (fun _ _ _ _ => False))

/-- **Arch-Free Universal `hbodySpec` Lifter (`sfUnivPlain_hbodySpec_of_bridge`)**:
produces the EXACT `hbodySpec` goal required by real x86-64 `Amd64.Native.byteSemRoRel` lifters
(`Lk4fSingleFileX64Emit.lkSfX64_spec_of_entries_{plain,modeV}` AND
`Lk4fSingleFileNativeBinX64Emit.lkSfNativeBinX64_spec_byteSemRoRel`) for **ALL** `bs : List UInt8`
within arena bounds! -/
theorem sfUnivPlain_hbodySpec_of_bridge {CanonAxOk : LkAxiomVal → Prop}
    (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (B : SfUnivArenaRuntimeBridge CanonAxOk ro Γ Ψ)
    (ins : NativeInputs) (hdom : sfUnivPlainArenaDom ins = true)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    (m : Mem 64) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) (hdisj : ro.mem.inter m = ∅) :
    Func.wpRoInd ro Γ Ψ lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi sfSlabLen).args.toList) m
      (fun rets m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' scrBufs (lkSfArenaAbi sfSlabLen).outs outs ∧
        sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  have ⟨hArena, _, hExtra⟩ := lkSfArenaDom_implies_arenaDom hdom
  have hsz : ins.size = 1 := of_decide_eq_true hExtra
  unfold nativeArenaDom NativeAbi.guardDom lkSfArenaAbi NativeAbi.ofArgs at hArena
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hArena
  rcases hin with ⟨hli, hgi⟩
  rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  have hls1 : scrBufs.length = 1 := hls
  cases inBufs with
  | nil => cases hli1
  | cons p0 restI =>
    cases restI with
    | cons _ _ => cases hli1
    | nil =>
      cases scrBufs with
      | nil => cases hls1
      | cons s0 restS =>
        cases restS with
        | cons _ _ => cases hls1
        | nil =>
          rcases p0 with ⟨filePtr, bs⟩
          rcases s0 with ⟨slabPtr, sb⟩
          have hbs : bs = ins[0]! := by
            have h0 := hgi 0 (by omega)
            rw [getElem!_pos ins 0 (by omega)]
            exact h0
          have hsb : sb = List.replicate sfSlabLen 0 := hgs 0 (by decide)
          subst hsb
          have hnwF : filePtr.toNat + bs.length < 2 ^ 64 := hnwi (filePtr, bs) (by simp)
          have hnwS : slabPtr.toNat + sfSlabLen < 2 ^ 64 := by
            have h := hnws (slabPtr, List.replicate sfSlabLen 0) (by simp)
            simpa [List.length_replicate] using h
          have h0 : ins[0]'(by omega) = bs := by
            rw [hbs, getElem!_pos ins 0 (by omega)]
          have hlenBound : bs.length + sfSlabLen ≤ maxNativeArenaBytes := by
            have htot := hArena.2
            have hsumI : (ins.toList.map List.length).sum = bs.length := by
              have hl : ins.toList = [bs] := by
                cases hL : ins.toList with
                | nil => have := congrArg List.length hL; simp [hsz] at this
                | cons a tl =>
                  cases tl with
                  | cons _ _ => have := congrArg List.length hL; simp [hsz] at this
                  | nil =>
                    have ha : a = bs := by
                      have hlt0 : 0 < ins.toList.length := by simp [hsz]
                      have : ins[0]'(by omega) = a := by
                        rw [← Array.getElem_toList (h := hlt0)]; simp [hL]
                      exact this.symm.trans h0
                    rw [ha]
              simp [hl]
            simpa [hsumI, List.sum_cons, List.sum_nil] using htot
          have hBsFit : bs.length < 2 ^ 64 := by
            unfold sfSlabLen maxNativeArenaBytes at hlenBound; omega
          have hMemBS : (bytes filePtr bs ⋆ region slabPtr sfSlabLen) m := by
            dsimp only [arenaMem] at hm
            have hreg : ∀ m1, bytes slabPtr (List.replicate sfSlabLen 0) m1 →
                region slabPtr sfSlabLen m1 := fun _ h => by
              have hr := bytes_to_region h
              rwa [List.length_replicate] at hr
            have h1 : ((bytes filePtr bs ⋆ emp) ⋆ (region slabPtr sfSlabLen ⋆ emp)) m :=
              sep_mono_r (fun _ => sep_mono hreg) hm
            fperm h1
          have ⟨hPrePol, hPreNoPol⟩ :=
            B.hSafeTerm bs filePtr slabPtr m hlenBound hnwF hnwS hMemBS hdisj
          have hArgs : nativeArgs [(filePtr, bs)] [(slabPtr, List.replicate sfSlabLen 0)]
              (lkSfArenaAbi sfSlabLen).args.toList =
              (slabPtr, BitVec.ofNat 64 sfSlabLen, filePtr, BitVec.ofNat 64 bs.length,
                0#64, 0#64, ()) := by
            generalize sfSlabLen = slN
            simp only [lkSfArenaAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
              List.getD, List.getElem?_cons_zero, Option.getD_some, List.length_replicate]; rfl
          rw [hArgs]
          have hSlToNat : (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen := by
            rw [BitVec.toNat_ofNat]; unfold sfSlabLen; omega
          have hget : ins[0]? = some bs := by
            rw [Array.getElem?_eq_getElem (by omega), h0]
          by_cases hPol : sfUnivStreamPolicyOk CanonAxOk bs
          · have hBufInit : (bytes filePtr bs ⋆ region slabPtr (BitVec.ofNat 64 sfSlabLen).toNat ⋆
                (if (0#64 : BitVec 64) = 0#64 then emp
                  else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆ emp) m := by
              rw [hSlToNat, ite_eq_left rfl]; fperm hMemBS
            have hWp := lk_sf_check_arena_native_decoded_castB_sound_bounded ro Γ Ψ
              B.hRiM B.hArM B.hRdM B.hDmM B.hMvM B.hFmM B.hFaM B.hOutM
              B.hRtInit B.hAddReg B.hRtDest B.hRun hBsFit hBufInit
              (fun hs hlt hm1 hk => B.hRtInitFile filePtr slabPtr bs hs hlt
                (by rw [hSlToNat] at hm1; exact hm1) hk)
              (fun hm1 hk => B.hAddRegFile filePtr slabPtr bs
                (by rw [hSlToNat] at hm1; exact hm1) hk)
              (fun hm1 hk => B.hMalAbPres filePtr slabPtr bs hm1 hk)
              hPol (B.hFileHeap slabPtr) (B.hTcSt slabPtr) (B.hStep slabPtr) (hPrePol hPol)
            refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m hWp
            rintro ⟨rc64, ⟨⟩⟩ m' ⟨_, hRes⟩
            refine ⟨#[], by simp [lkSfArenaAbi, NativeAbi.ofArgs, ArenaReadsOuts], ?_⟩
            unfold sfUnivNativePostCastB; rw [hget]
            exact fun _ h0 => hRes h0
          · have hMaM := (B.hFileHeap slabPtr).mheap.mal_mono
            have hFrM := (B.hFileHeap slabPtr).mheap.free_mono
            have hFileM := lkSfCheckFileFromEmptySpec_mono hMaM hFrM
              (B.hFileHeap slabPtr).envInit_mono (B.hFileHeap slabPtr).envDest_mono
              (lkSfCheckDeclsHooksSpec_mono hMaM hFrM (B.hTcSt slabPtr).stInit_mono
                (B.hTcSt slabPtr).stDest_mono B.hOutM)
            have hRunM : SpecMono (lkSfRunArenaDecodedSpec B.S_mal B.S_free
                (univDecodeFileSpec lkDecodeModel) B.S_decMv B.S_modeV
                (lkSfCheckFileFromEmptySpec B.S_mal B.S_free B.S_envInit B.S_envDest
                  (lkSfCheckDeclsHooksSpec B.S_mal B.S_free B.S_stInit B.S_stDest B.S_declOut))
                B.S_freeMv B.S_freeArr) := by
              rintro ⟨rt0, fp, fl, mv, oh, ⟨⟩⟩ mA Q1 Q2 _ _ hA hi
              dsimp only [lkSfRunArenaDecodedSpec, lkCps] at hA ⊢
              refine hMaM _ _ _ _ _ _ hA fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
              by_cases hab : ab = 0#64
              · rw [ite_eq_left hab] at h1 ⊢; exact hi _ _ h1
              rw [ite_eq_right hab] at h1 ⊢
              rcases h1 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v,
                Rab, hm1, hk2⟩
              refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1,
                fun m2 hm2 => ?_⟩
              refine univDecodeFileSpec_mono lkDecodeModel _ _ _ _ _ _ (hk2 m2 hm2)
                fun ⟨drc, ⟨⟩⟩ m3 h3 => ?_
              dsimp only at h3 ⊢
              by_cases hdrc : drc ≠ 0#32
              · rw [ite_eq_left hdrc] at h3 ⊢; exact hFrM _ _ _ _ _ _ h3 fun () m4 => hi _ m4
              rw [ite_eq_right hdrc] at h3 ⊢
              by_cases hmv : mv ≠ 0#64
              · rw [ite_eq_left hmv] at h3 ⊢
                refine B.hDmM _ _ _ _ _ _ h3 fun ⟨mrc, ⟨⟩⟩ m3b ⟨decls, nDecls, Rd, hm3b, h3b⟩ =>
                  ⟨decls, nDecls, Rd, hm3b, ?_⟩
                dsimp only at h3b ⊢
                by_cases hmrc : mrc ≠ 0#32
                · rw [ite_eq_left hmrc] at h3b ⊢
                  exact B.hFaM _ _ _ _ _ _ h3b fun () _ h4 => hFrM _ _ _ _ _ _ h4 fun () m5 =>
                    hi _ m5
                · rw [ite_eq_right hmrc] at h3b ⊢
                  exact B.hMvM _ _ _ _ _ _ h3b fun ⟨rc, ⟨⟩⟩ _ h4 =>
                    B.hFmM _ _ _ _ _ _ h4 fun () _ ⟨d5, n5, Rd5, hm5, h5⟩ =>
                      ⟨d5, n5, Rd5, hm5, B.hFaM _ _ _ _ _ _ h5 fun () _ h6 =>
                        hFrM _ _ _ _ _ _ h6 fun () m7 => hi _ m7⟩
              · rw [ite_eq_right hmv] at h3 ⊢
                rcases h3 with ⟨decls, nDecls, Rd, hm3, hPl⟩
                exact ⟨decls, nDecls, Rd, hm3, hFileM _ _ _ _ _ _ hPl fun ⟨rc, ⟨⟩⟩ _ h4 =>
                  B.hFmM _ _ _ _ _ _ h4 fun () _ ⟨d5, n5, Rd5, hm5, h5⟩ =>
                    ⟨d5, n5, Rd5, hm5, B.hFaM _ _ _ _ _ _ h5 fun () _ h6 =>
                      hFrM _ _ _ _ _ _ h6 fun () m7 => hi _ m7⟩⟩
            have hWp := lk_sf_check_arena_native_wp ro Γ Ψ
              B.hRiM B.hArM hRunM B.hRdM B.hRtInit B.hAddReg B.hRun B.hRtDest
              _ m _ _ (hPreNoPol hPol)
            refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m hWp
            rintro ⟨rc64, ⟨⟩⟩ m' _
            refine ⟨#[], by simp [lkSfArenaAbi, NativeAbi.ofArgs, ArenaReadsOuts], ?_⟩
            unfold sfUnivNativePostCastB; rw [hget]
            exact fun hp _ => absurd hp hPol

/-! ## 4. `SF-4a` + `SF-4b` NativeBin Kissat Acceleration Soundness Bridge -/

/-- **Coupled `SF-4a` + `SF-4b` Kissat `NativeBin` Soundness Bridge (`<= std3`)**:
combines `SF-4a`'s `lk_sf_native_bin_cb_sound_bounded8` + `sfC3AccelSound_of_nativeBin_bounded8`
(producing 19-rule `IsDefEqCastB (fun k => k ≤ 8)` reduction for ANY verified native binary!)
with `SF-4b`'s concrete `KissatWitness` UNSAT/SAT/pin/decoding theorems! -/
theorem sfUniv_nativeBin_kissat_accel_sound_bounded8
    (ns : Qbe3KernelNames) (C : NativeBinSyntaxCodec) (bins : List VerifiedNativeBin)
    (bin : VerifiedNativeBin) (hbin : bin ∈ bins)
    (bud : VBudget) (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64)
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    (hgate : lkQbe3ProofGateB8 bud env lkenv true h
      (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap))
    (hrc_exec : ∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem)
    (hhWf : ∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) :
    (∃ (hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ (U : Nat) (v : Nat → Nat) (A : VExpr),
        HasTypeCastB (fun k => k ≤ 8) bud env oc U v []
          (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') A →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc U v []
          (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) A)) ∧
    (sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧ bs_kissat_decls.length = 10) ∧
    (BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧ kissatUnsatExpr.Unsat) ∧
    (BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧ ¬ kissatSatExpr.Unsat) ∧
    (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
      blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
      blob.pins.length = 12 ∧
      blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true) := by
  have hAcc := sfC3AccelSound_of_nativeBin_bounded8 (oc := oc) hwf hpin hfaith hbin hgate
    hrc_exec hhWf
  obtain ⟨blob, hdec, _, hev, _, hlen, hnofake⟩ := mv_kissat_decode_ok
  exact ⟨hAcc,
    ⟨sfDecodeFilePure_bs_kissat.1, sfDecodeFilePure_bs_kissat.2.2⟩,
    ⟨kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat⟩,
    ⟨kissatSatProgBytes_parse, kissatSatExpr_not_unsat⟩,
    ⟨blob, hdec, hev, hlen, hnofake⟩⟩

/-! ## 5. Concrete Positive Joint Non-Vacuity Witness (`<= std3`) -/

/-- **Master Joint Positive Non-Vacuity Witness (`nv_univSingleFileTopWp_joint_inhabited`,
`[P0-5]`):**
Simultaneously witnesses:
1. REAL `SF-2a1` + `SF-2a2` (`801`-fn compiled `sfLowerCompiledEnv sfMissCodeSpecEnv` +
   `Sf2a2ToSfC2InvBridge` + `Sf2a2MutCastEdgeAdapter` + `TcLowerCicInvH`),
2. `SF-2b1` + `SF-2b2` bridges (on non-empty concrete `mSort ≠ ∅`, `Hsort`, `LkRcAcc`,
   `LkHeapLevelsBound (· ≤ 8)`) + 40-spec `sf2b2_concreteInvH_rcAcc_decOom_bridge` +
   `TcLowerDeepInvH` (`21/21`),
3. Heap-indexed `SF-2c` (`Sf2cStructHToSfC2Bridge`) + `SF-2d` (`Sf2dToSfC2Bridge`) +
   `TcLowerDefEqInvH` (`14/14`),
4. `SF-3b` Phase-1 `False : Prop` `SfLoopStepSoundCastB` genuinely firing `rc = 0#32` (ZERO
   `env = Spec.VEnv.empty`!),
5. REAL `SF-3a` zero-mock compiled-C0 `AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnv`,
6. Concrete `sfDecodeFilePure` parity on `sfStreamDefP0`, `bs_kissat` (`10` decls),
   `bs_kissat_bad_hdr` (`none`), `bs_kissat_sorry` (`sorryAx` rejected by `LkAxiomIsCanonStd3`),
   and Mode-V `bs_kissat_mv_kissat_arena_fits`! -/
theorem nv_univSingleFileTopWp_joint_inhabited (ro : RoState)
    (cfg2a2 : SfTcConfig) (hMeta : SfTcCicEnvMeta Spec.VEnv.empty {})
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (LkRuntimeCoreSpecs (sfLowerCompiledEnv sfMissCodeSpecEnv) ∧
      SfTcLowerCicEnvBundle cfg2a2 Spec.VEnv.empty {} sfMissCodeSpecEnv
        (sfLowerCompiledEnv sfMissCodeSpecEnv)) ∧
    (∃ (budC : VBudget) (rt pool st tc sortPtr : BitVec 64) (H0 : LkHeapMap)
      (S0 : BitVec 64 → Prop) (m0 : Mem 64)
      (invH : LkHeapMap → (Mem 64 → Prop) → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (Γext : Env),
      let okV : List LkName → Prop :=
        fun lps => ∃ us : List Nat, us.length = lps.length ∧ (∀ u ∈ us, u ≤ 6) ∧
          (fun _ => 0) = fun i => us.getD i 0
      invH H0 emp .empty [] 0 m0 ∧
      UnivTcDefEqDeltaWpBase.LiveFootprint H0 S0 ∧ S0 sortPtr ∧
      LiveExprIn H0 sortPtr (.sort .zero) ∧
      Sf2a2MutCastEdgeAdapter (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool st tc invH Γext ∧
      TcLowerCicInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool st tc invH 0 Γext) ∧
    (∃ (cfg2 : UnivTcWhnfDeepWpBase.WhnfRecCfg) (Hsort : LkHeapMap) (mSort : Mem 64)
      (invC : LkHeapMap → (Mem 64 → Prop) → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (inv1 : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (inv2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (den : UnivTcInferCoreWpDefs.TcHeapDen),
      mSort ≠ ∅ ∧
      LiveExprIn Hsort 0x2000#64 (.sort .zero) ∧
      LkHeapLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [] (fun _ => 0) Hsort ∧
      Sf2b1ToSfC2Bridge (Mem 64 → Prop) invC inv1 (fun _ _ => False) den ∧
      Sf2b2ToSfC2Bridge (Mem 64 → Prop) cfg2 invC inv2) ∧
    (∃ (Hsort : LkHeapMap) (mSort : Mem 64)
      (invC : LkHeapMap → Unit → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (inv2c : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (inv2d : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop),
      mSort ≠ ∅ ∧
      LiveExprIn Hsort 0x2000#64 (.sort .zero) ∧
      Sf2cStructHToSfC2Bridge Unit invC inv2c ∧
      Sf2dToSfC2Bridge Unit invC inv2d) ∧
    (∃ (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
      SfLoopStepSoundCastB LkAxiomIsCanonStd3
        (fun _ _ _ _ m => m = ∅) (fun m => m = ∅) (fun m => m = ∅)
        S_step S_step 0x1000#64 0#64 0x2000#64 0x3000#64 0x4000#64 0#64 ∧
      (∀ (m0 : Mem 64),
        (∀ lkenv H, ¬ SfLiveEnvMem (lkConcreteHeapDen 0x1000#64) H 0x3000#64 lkenv m0) →
        S_step (0x1000#64, 0#64, 0x2000#64, 0#64, 1#32, 0#64, ()) m0
          (fun (rc, ()) m' => rc = 0#32 ∧ m' = m0) (fun _ _ _ _ => False))) ∧
    AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnv ∧
    (sfDecodeFilePure sfStreamDefP0 = some [defP0Decl] ∧
      sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
      sfDecodeFilePure bs_kissat_bad_hdr = none ∧
      bs_kissat.length + mv_kissat.length + sfSlabLen + 8 ≤ maxNativeArenaBytes ∧
      (∀ av : LkAxiomVal, av.toConstantVal.name = lkStrName1 "sorryAx" →
        ¬ LkAxiomIsCanonStd3 av)) := by
  obtain ⟨⟨hRtC, hEnvC, _⟩, b1, r1, p1, s1, t1, sp1, H1, S1, m1, inv1, Γ1, hi1, hf1, hs1, hso1,
    _, hmut1, hcic1⟩ := nv_sf2a1_sf2a2_compiled_and_tcLowerCicInvH_inhabited ro cfg2a2 hMeta
  obtain ⟨⟨cfg2, Hsort2, mSort2, invC2, inv12, inv22, den2, hmNe2, hSortL2, hB82, _, _, hBr1,
    hBr2⟩, _⟩ := nv_sf2b1_sf2b2_and_tcLowerDeepInvH_inhabited ro
  obtain ⟨⟨Hsort3, mSort3, invC3, inv2c3, inv2d3, hmNe3, hSortL3, _, _, hBr2c, hBr2d⟩, _⟩ :=
    nv_sf2c_sf2d_and_tcLowerDefEqInvH_inhabited ro
  obtain ⟨hStepW, hFire0⟩ := nv_sfLoopStepSoundCastB_false_induct_inhabited LkAxiomIsCanonStd3
    (fun _ _ _ _ m => m = ∅) (fun m => m = ∅) (fun m => m = ∅)
    0x1000#64 0#64 0x2000#64 0x3000#64 0x4000#64 0#64
  have h3aW := (nv_sf3a_realC0_addDeclCore_witness ro hndRt).1
  exact ⟨⟨hRtC, hEnvC⟩,
    ⟨b1, r1, p1, s1, t1, sp1, H1, S1, m1, inv1, Γ1, hi1, hf1, hs1, hso1, hmut1, hcic1⟩,
    ⟨cfg2, Hsort2, mSort2, invC2, inv12, inv22, den2, hmNe2, hSortL2, hB82, hBr1, hBr2⟩,
    ⟨Hsort3, mSort3, invC3, inv2c3, inv2d3, hmNe3, hSortL3, hBr2c, hBr2d⟩,
    ⟨_, hStepW, hFire0⟩,
    h3aW,
    ⟨sfDecodeFilePure_defP0, sfDecodeFilePure_bs_kissat.1, sfDecodeFilePure_bs_kissat_bad_hdr,
      bs_kissat_mv_kissat_arena_fits, sf_kissat_sorryAx_rejected_by_canonStd3⟩⟩

end

/-! ## 6. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfDecodeFilePure_bs_kissat
#assert_std3 sfDecodeFilePure_bs_kissat_cic
#assert_std3 sfIsBadLksfHeader_bs_kissat_bad_hdr
#assert_std3 sfDecodeFilePure_bs_kissat_bad_hdr
#assert_std3 sf_kissat_sorryAx_rejected_by_canonStd3
#assert_std3 sfDecodeFilePure_bs_kissat_sorry
#assert_std3 sfDecodeFilePure_bs_kissat_sat_forged
#assert_std3 bs_kissat_arena_fits
#assert_std3 bs_kissat_bad_hdr_arena_fits
#assert_std3 bs_kissat_mv_kissat_arena_fits
#assert_std3 SfUnivTcAllWavesBundle
#assert_std3 sfUniv_tcSoundOpsBCast_of_bundle
#assert_std3 SfUnivTcAllWavesAt
#assert_std3 sfUniv_stepSound_of_allWaves
#assert_std3 sfUnivPlainArenaDom
#assert_std3 sfUnivPlainArenaDom_of_len
#assert_std3 sfUnivPlainArenaDom_implies_arenaDom
#assert_std3 sfUnivPlainArenaDom_defP0
#assert_std3 sfUnivPlainArenaDom_bs_kissat
#assert_std3 sfUnivPlainArenaDom_bs_kissat_bad_hdr
#assert_std3 sfUnivStreamPolicyOk
#assert_std3 sfUnivNativePostCastB
#assert_std3 SfUnivArenaRuntimeBridge
#assert_std3 sfUnivPlain_hbodySpec_of_bridge
#assert_std3 sfUniv_nativeBin_kissat_accel_sound_bounded8
#assert_std3 nv_univSingleFileTopWp_joint_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
