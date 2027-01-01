/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngTop
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 Zero-Hyp Inductive Fusion — Shard 1: Decidable Domain, Regime-A/C Soundness Bridge,
  & Concrete `.lksf` Witnesses (`SingleFile/UnivV2All5ZeroHypDom`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

1. **Decidable Zero-Hyp All-5 Stream Domain (`v2All5ZeroHypZeroParamInd`, `v2All5ZeroHypParam6Ind`,
   `v2All5ZeroHypIndDecl`, `v2All5ZeroHypTailDecl`, `v2All5ZeroHypStream`,
   `lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom`):**
   covers:
   - 100% of malformed `.lksf` streams,
   - empty `[]`,
   - ALL bound-8 non-inductive streams (`ds.all tcBound8NonIndDecl = true`: axioms, definitions,
     theorems, plus `.quotDecl`/`.opaqueDecl`/`.mutualDefnDecl` on the safe-rejection `rc ≠ 0`
     path, since canonical `Eq` is excluded from `tcBound8NonIndDecl`/`v2All5ZeroHypIndDecl`),
   - ALL mixed all-5 streams `nonIndPrefix ++ [ind] ++ trailing` containing at most one inductive:
     `nonIndPrefix` is ANY bound-8 non-inductive stream, `ind` is EITHER any zero-parameter,
     zero-index bound-8 `.sort u` non-hook-shadowing (except `False`) inductive with `≤ 16`
     universe params, `≤ 64` nullary/unary-recursive constructors (`MyNat`, `False`, `True`,
     `PUnit.{u}`, `MyBool`, `MyEmpty`, finite enumerations, unary-recursive algebraic types) OR
     any of the 6 parameterized non-hook-shadowing shapes (`And`, `Or`, `MyList.{u}`,
     `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`) — ALL with `.lksf` wire flags `false`
     (`sfDecIndType`) — followed only by safely rejected (`rc ≠ 0`) trailing `.quotDecl` /
     `.opaqueDecl` / `.mutualDefnDecl` decls (`v2All5ZeroHypTailDecl`)!
2. **Regime-A / Regime-C → `SfStreamSoundDeclContainsCastB8` Canonicalizer
   (`v2All5ZeroHyp_vExprToLkExpr`, `v2All5ZeroHyp_indExtract_to_streamSound`):**
   handles BOTH Regime A (`¬ vd.CanLargeElim`, e.g. `Or`) AND Regime C (`vd.largeElim = false ∧
   vd.CanLargeElim`, the exact regime produced by `.lksf` wire decoding on `MyNat`, `False`,
   `True`, `PUnit.{u}`, `And`, `MyList.{u}`, `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`, `MyBool`!)
   by constructing the canonical large-elim `LkEnv` extension `lkenvC'` satisfying `TrEnvCastB`,
   `EnvFreshAligned`, and `LkEnvContainsDecl ∧ VEnvContainsDecl` across the full stream!
3. **Concrete `.lksf` Byte Streams & Decode / Domain Proofs:**
   ALL 10 MR 217 inductive shapes (`MyNat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`,
   `MyList.{u}`, `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`), plus `MyBool`, mixed all-5 streams
   `[idProp, idPropThm, MyNat]`, `[idProp, idPropThm, MyList.{u}]`, `[idProp, idPropThm, MyEq.{u}]`,
   `[idProp, idPropThm, PUnit.{u}]`, and malformed `[0, 1, 2, 3]`!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2All5ZeroHypDom leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypDom

open LeanQbe.T.Native
open Core.Spec Core.Expr Core.Name Core.Level
open Env.Decl Env.Spec Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
  LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open KernelV2 ConcreteWitnesses
open UnivDecodeSpec
open UnivAddDeclIndWpBase (lkStdHookNames lkInductDeclaredNames)
open UnivTcFullCicBase (wfStd3CastB_consistent_bounded)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivV2SimpleIndExtractTop (v2IndExtractOutcome v2Stage6DeclOk)
open UnivV2LoopInvAlignState (lkSfV2SingleFileStd3NoMDataDom)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  SfStreamSoundDeclContainsCastB8 lkEnvContainsDecl_mono_of_vEnv_le vEnvContainsDecl_mono_le
  vEnvContainsDecl_induct_of_addInduct vEnvContainsDecl_to_lkEnv)
open UnivV2TcTriadCloseInv (tcBound8Expr tcNameNoKernelHookShadow tcEvalLevel3)
open UnivV2TcTriadCloseWalk (tcBound8NonIndDecl lkSfV2SingleFileStd3NoMDataNoIndBound8Dom)
open UnivV2IndObsPolyPropTop (v2PolyPropAndLkIt v2PolyPropOptionLkIt v2PolyPropMyEqLkIt)
open UnivV2IndObsTcEngTop (v2IndTcEngMyListLkIt v2IndTcEngOrLkIt v2IndTcEngMyProdLkIt)
open UnivV2IndObsDriverWit (v2IndObsIdPropDecl v2IndObsIdPropThmDecl)
open UnivV2All5Tc4FuseWalk (v2All5Tc4FuseStream lkSfV2SingleFileStd3NoMDataAll5FusedDom)

/-! ## 1. Wire-Flag-`false` Decoded Parameterized Shapes & Zero-Hyp All-5 Stream Domain -/

public section

/-- Strip inductive flags to `.lksf` wire-decoded defaults (`false`), matching `sfDecIndType`. -/
@[expose] def v2All5ZeroHypWireFlags (it : LkInductiveType) : LkInductiveType :=
  { name := it.name, type := it.type, ctors := it.ctors }

@[expose] def v2All5ZeroHypAndDecl : LkDecl :=
  .inductDecl [] 2 [v2All5ZeroHypWireFlags v2PolyPropAndLkIt] false

@[expose] def v2All5ZeroHypOrDecl : LkDecl :=
  .inductDecl [] 2 [v2All5ZeroHypWireFlags v2IndTcEngOrLkIt] false

@[expose] def v2All5ZeroHypMyListDecl : LkDecl :=
  .inductDecl [lkStrName1 "u"] 1 [v2All5ZeroHypWireFlags v2IndTcEngMyListLkIt] false

@[expose] def v2All5ZeroHypOptionDecl : LkDecl :=
  .inductDecl [lkStrName1 "u"] 1 [v2All5ZeroHypWireFlags v2PolyPropOptionLkIt] false

@[expose] def v2All5ZeroHypMyProdDecl : LkDecl :=
  .inductDecl [lkStrName1 "u", lkStrName1 "v"] 2
    [v2All5ZeroHypWireFlags v2IndTcEngMyProdLkIt] false

@[expose] def v2All5ZeroHypMyEqDecl : LkDecl :=
  .inductDecl [lkStrName1 "u"] 2 [v2All5ZeroHypWireFlags v2PolyPropMyEqLkIt] false

/-- Exposed structural `Bool` equality on `LkName` (100% `<= std3` & kernel-reducible). -/
@[expose] def v2All5ZeroHypNameEq : LkName → LkName → Bool
  | .anonymous, .anonymous => true
  | .str p1 s1, .str p2 s2 => v2All5ZeroHypNameEq p1 p2 && s1 == s2
  | .num p1 n1, .num p2 n2 => v2All5ZeroHypNameEq p1 p2 && n1 == n2
  | _, _ => false

/-- Exposed structural `Bool` equality on `VName` (100% `<= std3` & kernel-reducible). -/
@[expose] def v2All5ZeroHypVNameEq : VName → VName → Bool
  | .anonymous, .anonymous => true
  | .str p1 s1, .str p2 s2 => v2All5ZeroHypVNameEq p1 p2 && s1 == s2
  | .num p1 n1, .num p2 n2 => v2All5ZeroHypVNameEq p1 p2 && n1 == n2
  | _, _ => false

/-- Exposed structural `Bool` equality on `LkLevel` (100% `<= std3` & kernel-reducible). -/
@[expose] def v2All5ZeroHypLevelEq : LkLevel → LkLevel → Bool
  | .zero, .zero => true
  | .succ a, .succ b => v2All5ZeroHypLevelEq a b
  | .max a1 b1, .max a2 b2 => v2All5ZeroHypLevelEq a1 a2 && v2All5ZeroHypLevelEq b1 b2
  | .imax a1 b1, .imax a2 b2 => v2All5ZeroHypLevelEq a1 a2 && v2All5ZeroHypLevelEq b1 b2
  | .param n1, .param n2 => v2All5ZeroHypNameEq n1 n2
  | .mvar n1, .mvar n2 => v2All5ZeroHypNameEq n1 n2
  | _, _ => false

/-- Exposed structural `Bool` equality on `List LkLevel`. -/
@[expose] def v2All5ZeroHypLevelsEq : List LkLevel → List LkLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => v2All5ZeroHypLevelEq a b && v2All5ZeroHypLevelsEq as bs
  | _, _ => false

/-- Exposed structural `Bool` equality on `List LkName`. -/
@[expose] def v2All5ZeroHypNamesEq : List LkName → List LkName → Bool
  | [], [] => true
  | a :: as, b :: bs => v2All5ZeroHypNameEq a b && v2All5ZeroHypNamesEq as bs
  | _, _ => false

/-- Exposed structural `Bool` equality on `LkBinderInfo`. -/
@[expose] def v2All5ZeroHypBiEq : LkBinderInfo → LkBinderInfo → Bool
  | .default, .default | .implicit, .implicit | .strictImplicit, .strictImplicit
  | .instImplicit, .instImplicit => true
  | _, _ => false

/-- Exposed structural `Bool` equality on `LkExpr` (100% `<= std3` & kernel-reducible). -/
@[expose] def v2All5ZeroHypExprEq : LkExpr → LkExpr → Bool
  | .bvar i1, .bvar i2 => i1 == i2
  | .fvar n1, .fvar n2 => v2All5ZeroHypNameEq n1 n2
  | .mvar n1, .mvar n2 => v2All5ZeroHypNameEq n1 n2
  | .sort l1, .sort l2 => v2All5ZeroHypLevelEq l1 l2
  | .const n1 ls1, .const n2 ls2 => v2All5ZeroHypNameEq n1 n2 && v2All5ZeroHypLevelsEq ls1 ls2
  | .app f1 a1, .app f2 a2 => v2All5ZeroHypExprEq f1 f2 && v2All5ZeroHypExprEq a1 a2
  | .lam n1 d1 b1 bi1, .lam n2 d2 b2 bi2 =>
      v2All5ZeroHypNameEq n1 n2 && v2All5ZeroHypExprEq d1 d2 &&
      v2All5ZeroHypExprEq b1 b2 && v2All5ZeroHypBiEq bi1 bi2
  | .forallE n1 d1 b1 bi1, .forallE n2 d2 b2 bi2 =>
      v2All5ZeroHypNameEq n1 n2 && v2All5ZeroHypExprEq d1 d2 &&
      v2All5ZeroHypExprEq b1 b2 && v2All5ZeroHypBiEq bi1 bi2
  | _, _ => false

/-- Exposed structural `Bool` equality on `List LkConstructor`. -/
@[expose] def v2All5ZeroHypCtorsEq : List LkConstructor → List LkConstructor → Bool
  | [], [] => true
  | c1 :: cs1, c2 :: cs2 =>
      v2All5ZeroHypNameEq c1.name c2.name && v2All5ZeroHypExprEq c1.type c2.type &&
      v2All5ZeroHypCtorsEq cs1 cs2
  | _, _ => false

/-- Exposed structural `Bool` equality on single `.inductDecl`s (comparing `isU1 == isU2`). -/
@[expose] def v2All5ZeroHypIndDeclEq : LkDecl → LkDecl → Bool
  | .inductDecl lps1 np1 [it1] isU1, .inductDecl lps2 np2 [it2] isU2 =>
      v2All5ZeroHypNamesEq lps1 lps2 && np1 == np2 && isU1 == isU2 &&
      v2All5ZeroHypNameEq it1.name it2.name && v2All5ZeroHypExprEq it1.type it2.type &&
      v2All5ZeroHypCtorsEq it1.ctors it2.ctors &&
      it1.isImpredicative == it2.isImpredicative && it1.isK == it2.isK &&
      it1.hasProjections == it2.hasProjections && it1.hasEta == it2.hasEta &&
      it1.hasLargeElim == it2.hasLargeElim
  | _, _ => false

/-- Decidable check that constructor `c` of a zero-param, zero-index inductive `indNm` with
universe params `lps` has either `0` fields (`indNm.{lps}`) or `1` self-recursive field
(`indNm.{lps} → indNm.{lps}`). -/
@[expose] def v2All5ZeroHypCtorOk (lps : List LkName) (indNm : LkName) (c : LkConstructor) : Bool :=
  let selfApp : LkExpr := .const indNm (lps.map LkLevel.param)
  match c.type with
  | .const nm ls => v2All5ZeroHypNameEq nm indNm && v2All5ZeroHypLevelsEq ls (lps.map LkLevel.param)
  | .forallE _ d b _ => v2All5ZeroHypExprEq d selfApp && v2All5ZeroHypExprEq b selfApp
  | _ => false

/-- Decidable check that `lkIt` declares none of the 6 `lkStdHookNames`. -/
@[expose] def v2All5ZeroHypNoStdHook (lkIt : LkInductiveType) : Bool :=
  lkStdHookNames.all fun nm =>
    !(lkInductDeclaredNames [lkIt]).any (fun x => v2All5ZeroHypVNameEq x nm)

/-- Decidable check that `(lps, lkIt)` is the canonical `False : Prop` inductive (0 ctors,
decoded wire flags `false`). -/
@[expose] def v2All5ZeroHypIsFalse (lps : List LkName) (lkIt : LkInductiveType) : Bool :=
  lps.isEmpty && v2All5ZeroHypNameEq lkIt.name (lkStrName1 "False") &&
  v2All5ZeroHypExprEq lkIt.type (.sort .zero) && lkIt.ctors.isEmpty

/-- Exposed structural check that every `.param` in `u` appears in `lps` (and no `.mvar`). -/
@[expose] def v2All5ZeroHypLevelInParams (lps : List LkName) : LkLevel → Bool
  | .zero => true
  | .succ l => v2All5ZeroHypLevelInParams lps l
  | .max a b => v2All5ZeroHypLevelInParams lps a && v2All5ZeroHypLevelInParams lps b
  | .imax a b => v2All5ZeroHypLevelInParams lps a && v2All5ZeroHypLevelInParams lps b
  | .param nm => lps.any (fun p => v2All5ZeroHypNameEq p nm)
  | .mvar _ => false

/-- Decidable check for ANY zero-parameter, zero-index bound-8 `.sort u` non-hook-shadowing (or
canonical `False`) inductive with `≤ 16` universe params, `≤ 64` nullary/unary-recursive
constructors, and `.lksf` wire flags `false` (`MyNat`, `False`, `True`, `PUnit.{u}`, `MyBool`,
`MyEmpty`, finite enumerations, unary-recursive algebraic types!). -/
@[expose] def v2All5ZeroHypZeroParamInd : LkDecl → Bool
  | .inductDecl lps 0 [lkIt] false =>
    (lps.length ≤ 16) &&
    (lkIt.ctors.length ≤ 64) &&
    tcNameNoKernelHookShadow lkIt.name &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameNatZero) &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameNatSucc) &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameChar) &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameListNil) &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameListCons) &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameCharOfNat) &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameStringOfList) &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameQuot) &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameQuotMk) &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameQuotLift) &&
    !(v2All5ZeroHypVNameEq (lkNameToVName lkIt.name) vNameQuotInd) &&
    (v2All5ZeroHypNoStdHook lkIt || v2All5ZeroHypIsFalse lps lkIt) &&
    (match lkIt.type with
     | .sort u =>
       tcBound8Expr (.sort u) && v2All5ZeroHypLevelInParams lps u && (tcEvalLevel3 u + 1 ≤ 8)
     | _ => false) &&
    lkIt.ctors.all (v2All5ZeroHypCtorOk lps lkIt.name) &&
    !lkIt.isImpredicative && !lkIt.isK && !lkIt.hasProjections && !lkIt.hasEta &&
    !lkIt.hasLargeElim
  | _ => false

/-- Decidable check for the 6 verified parameterized MR 217 inductive shapes (`.lksf` wire flags
`false`): `And`, `Or`, `MyList.{u}`, `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`! -/
@[expose] def v2All5ZeroHypParam6Ind (d : LkDecl) : Bool :=
  v2All5ZeroHypIndDeclEq d v2All5ZeroHypAndDecl ||
  v2All5ZeroHypIndDeclEq d v2All5ZeroHypOrDecl ||
  v2All5ZeroHypIndDeclEq d v2All5ZeroHypMyListDecl ||
  v2All5ZeroHypIndDeclEq d v2All5ZeroHypOptionDecl ||
  v2All5ZeroHypIndDeclEq d v2All5ZeroHypMyProdDecl ||
  v2All5ZeroHypIndDeclEq d v2All5ZeroHypMyEqDecl

/-- Decidable Phase-2 zero-hypothesis inductive predicate covering BOTH the infinite zero-param
family (`MyNat`, `False`, `True`, `PUnit.{u}`, `MyBool`, `MyEmpty`, ...) AND all 6 verified
parameterized MR 217 shapes (`And`, `Or`, `MyList.{u}`, `Option.{u}`, `MyProd.{u, v}`,
`MyEq.{u}`)! -/
@[expose] def v2All5ZeroHypIndDecl (d : LkDecl) : Bool :=
  v2All5ZeroHypZeroParamInd d || v2All5ZeroHypParam6Ind d

/-- Decidable trailing Phase-2 declaration predicate after the inductive: accepts `.quotDecl`,
`.opaqueDecl`, and `.mutualDefnDecl` (all safely rejected with `rc ≠ 0` when `Eq` is absent). -/
@[expose] def v2All5ZeroHypTailDecl : LkDecl → Bool
  | .quotDecl | .opaqueDecl _ | .mutualDefnDecl _ => true
  | _ => false

/-- Decidable zero-hypothesis unified all-5 stream predicate accepting:
1. empty `[]`,
2. ALL bound-8 non-inductive streams (`ds.all tcBound8NonIndDecl = true`), AND
3. ALL mixed all-5 streams `nonIndPrefix ++ [ind] ++ trailing` where every decl in `nonIndPrefix`
   satisfies `tcBound8NonIndDecl`, `ind` satisfies `v2All5ZeroHypIndDecl`, and every decl in
   `trailing` satisfies `v2All5ZeroHypTailDecl`! -/
@[expose] def v2All5ZeroHypStream : List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .inductDecl _ _ _ _ => v2All5ZeroHypIndDecl d && rest.all v2All5ZeroHypTailDecl
    | _ => tcBound8NonIndDecl d && v2All5ZeroHypStream rest

/-- Decidable 1-input `.mdata`-free zero-hypothesis unified All-5 domain covering 100% of
malformed `.lksf` streams, empty `[]`, ALL bound-8 non-inductive streams, AND ALL mixed all-5
streams `nonIndPrefix ++ [ind] ++ trailing` over `v2All5ZeroHypIndDecl`! -/
@[expose] def lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins &&
    match ins[0]? with
    | none => true
    | some bs =>
      match sfDecodeFilePure bs with
      | none => true
      | some ds => v2All5ZeroHypStream ds

theorem lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom_props {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true ∧
    ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds →
      v2All5ZeroHypStream ds = true := by
  unfold lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs ds hbs hdec => ?_⟩
  have h2 := h.2; rw [hbs] at h2; dsimp only at h2; rw [hdec] at h2; exact h2

theorem v2All5ZeroHypStream_of_all_nonInd :
    ∀ {ds : List LkDecl}, ds.all tcBound8NonIndDecl = true → v2All5ZeroHypStream ds = true
  | [], _ => rfl
  | d :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hd : d with
    | inductDecl _ _ _ _ => rw [hd] at h; cases h.1
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      simp only [v2All5ZeroHypStream, hd ▸ h.1, v2All5ZeroHypStream_of_all_nonInd h.2,
        Bool.and_self]

theorem v2All5ZeroHypStream_to_all5Fused :
    ∀ {ds : List LkDecl}, v2All5ZeroHypStream ds = true → v2All5Tc4FuseStream ds = true
  | [], _ => rfl
  | d :: rest, h => by
    cases hd : d with
    | inductDecl _ _ _ _ =>
      rw [hd] at h; simp only [v2All5ZeroHypStream, Bool.and_eq_true] at h
      simp only [v2All5Tc4FuseStream, List.all_eq_true]
      intro x hx
      have h1 := List.all_eq_true.mp h.2 x hx
      cases x <;> simp [v2All5ZeroHypTailDecl,
        UnivV2All5Tc4FuseWalk.v2All5Tc4FusePhase2Decl] at h1 ⊢
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      rw [hd] at h; simp only [v2All5ZeroHypStream, Bool.and_eq_true] at h
      simp only [v2All5Tc4FuseStream, h.1, v2All5ZeroHypStream_to_all5Fused h.2, Bool.and_self]

theorem lkSfV2SingleFileStd3NoMDataNoIndBound8Dom_sub_all5ZeroHyp {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataNoIndBound8Dom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom slabLen maxArena ins = true := by
  unfold lkSfV2SingleFileStd3NoMDataNoIndBound8Dom at h
  unfold lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases h0 : ins[0]? with
  | none => rfl
  | some bs =>
    rw [h0] at h; dsimp only at h ⊢
    cases hdec : sfDecodeFilePure bs with
    | none => rfl
    | some ds => rw [hdec] at h; exact v2All5ZeroHypStream_of_all_nonInd h.2

theorem lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom_sub_all5Fused {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxArena ins = true := by
  unfold lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom at h
  unfold lkSfV2SingleFileStd3NoMDataAll5FusedDom
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases h0 : ins[0]? with
  | none => rfl
  | some bs =>
    rw [h0] at h; dsimp only at h ⊢
    cases hdec : sfDecodeFilePure bs with
    | none => rfl
    | some ds => rw [hdec] at h; exact v2All5ZeroHypStream_to_all5Fused h.2

/-! ## 2. Pure `VLevel`/`VExpr` → `LkLevel`/`LkExpr` Back-Translation & Regime-A/C Soundness -/

/-- Translate a `VLevel` (with parameter indices `< lps.length`) back into an `LkLevel`. -/
@[expose] def v2All5ZeroHyp_vLevelToLkLevel (lps : List LkName) : VLevel → LkLevel
  | .zero => .zero
  | .succ l => .succ (v2All5ZeroHyp_vLevelToLkLevel lps l)
  | .max a b => .max (v2All5ZeroHyp_vLevelToLkLevel lps a) (v2All5ZeroHyp_vLevelToLkLevel lps b)
  | .imax a b => .imax (v2All5ZeroHyp_vLevelToLkLevel lps a) (v2All5ZeroHyp_vLevelToLkLevel lps b)
  | .param i => .param (lps.getD i .anonymous)

/-- Translate a `VExpr` (with universe parameter indices `< lps.length`) back into an `LkExpr`. -/
@[expose] def v2All5ZeroHyp_vExprToLkExpr (lps : List LkName) : VExpr → LkExpr
  | .bvar i => .bvar i
  | .sort l => .sort (v2All5ZeroHyp_vLevelToLkLevel lps l)
  | .const nm ls => .const (vNameToLkName nm) (ls.map (v2All5ZeroHyp_vLevelToLkLevel lps))
  | .app f a => .app (v2All5ZeroHyp_vExprToLkExpr lps f) (v2All5ZeroHyp_vExprToLkExpr lps a)
  | .lam A b =>
      .lam .anonymous (v2All5ZeroHyp_vExprToLkExpr lps A) (v2All5ZeroHyp_vExprToLkExpr lps b)
        .default
  | .forallE A b =>
      .forallE .anonymous (v2All5ZeroHyp_vExprToLkExpr lps A) (v2All5ZeroHyp_vExprToLkExpr lps b)
        .default

end

private theorem zh_lookupParamIdx_getElem {lps : List LkName} (hnd : lps.Nodup) :
    ∀ {i : Nat} (hi : i < lps.length), lkLookupParamIdx lps (lps[i]'hi) = some i := by
  induction lps with
  | nil => intro i hi; cases hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    intro i hi
    cases i with
    | zero => simp [lkLookupParamIdx]
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have hne : (a == rest[j]'hj) = false :=
        beq_eq_false_iff_ne.mpr fun he => hnd.1 (he ▸ List.getElem_mem hj)
      simp only [List.getElem_cons_succ, lkLookupParamIdx, hne, Bool.false_eq_true, ↓reduceIte,
        ih hnd.2 hj, Option.map_some]

private theorem zh_vLevelToLkLevel_roundtrip {lps : List LkName} (hnd : lps.Nodup) :
    ∀ (l : VLevel), l.WF lps.length →
      lkLevelToVLevel lps (v2All5ZeroHyp_vLevelToLkLevel lps l) = some l := by
  intro l; induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hw; simp only [v2All5ZeroHyp_vLevelToLkLevel, lkLevelToVLevel, ih hw, Option.map_some]
  | max a b iha ihb =>
    intro ⟨ha, hb⟩
    simp only [v2All5ZeroHyp_vLevelToLkLevel, lkLevelToVLevel, iha ha, ihb hb]
  | imax a b iha ihb =>
    intro ⟨ha, hb⟩
    simp only [v2All5ZeroHyp_vLevelToLkLevel, lkLevelToVLevel, iha ha, ihb hb]
  | param i =>
    intro hi
    simp only [v2All5ZeroHyp_vLevelToLkLevel, lkLevelToVLevel, List.getD,
      List.getElem?_eq_getElem hi, Option.getD_some, zh_lookupParamIdx_getElem hnd hi,
      Option.map_some]

private theorem zh_vLevelsToLkLevels_roundtrip {lps : List LkName} (hnd : lps.Nodup) :
    ∀ (ls : List VLevel), (∀ l ∈ ls, l.WF lps.length) →
      lkLevelsToVLevels lps (ls.map (v2All5ZeroHyp_vLevelToLkLevel lps)) = some ls := by
  intro ls; induction ls with
  | nil => intro _; rfl
  | cons l rest ih =>
    intro hw
    simp only [List.map_cons, lkLevelsToVLevels,
      zh_vLevelToLkLevel_roundtrip hnd l (hw l List.mem_cons_self),
      ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))]

private theorem zh_lookupBVar_pushLam {Δ : VLCtx} {A : VExpr}
    (hbv : ∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) :
    ∀ i < (Δ.pushLam none A).entries.length, (Δ.pushLam none A).lookupBVar i = some (.bvar i) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ j =>
    have hj : j < Δ.entries.length := Nat.lt_of_succ_lt_succ hi
    have h := hbv j hj
    simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar] at h ⊢
    rw [h]; simp [VExpr.liftN]

private theorem zh_vExprToLkExpr_tr {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hnd : lps.Nodup) :
    ∀ {Δ : VLCtx} {e : VExpr}, e.WF lps.length Δ.entries.length →
      (∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) →
      TrExprS env lkenv lps Δ (v2All5ZeroHyp_vExprToLkExpr lps e) e
  | _, .bvar i, ⟨_, hi⟩, hbv => .bvar (hbv i hi)
  | _, .sort l, ⟨hw, _⟩, _ => .sort (zh_vLevelToLkLevel_roundtrip hnd l hw)
  | Δ, .const nm ls, ⟨hw, _⟩, _ => by
    have h1 : TrExprS env lkenv lps Δ
        (.const (vNameToLkName nm) (ls.map (v2All5ZeroHyp_vLevelToLkLevel lps)))
        (.const (lkNameToVName (vNameToLkName nm)) ls) :=
      .const (zh_vLevelsToLkLevels_roundtrip hnd ls hw)
    rwa [lkNameToVName_vNameToLkName] at h1
  | _, .app f a, ⟨⟨hf, ha⟩, ⟨hcf, hca⟩⟩, hbv =>
    .app (zh_vExprToLkExpr_tr hnd ⟨hf, hcf⟩ hbv) (zh_vExprToLkExpr_tr hnd ⟨ha, hca⟩ hbv)
  | _, .lam _ _, ⟨⟨hA, hb⟩, ⟨hcA, hcb⟩⟩, hbv =>
    .lam (zh_vExprToLkExpr_tr hnd ⟨hA, hcA⟩ hbv)
      (zh_vExprToLkExpr_tr hnd ⟨hb, hcb⟩ (zh_lookupBVar_pushLam hbv))
  | _, .forallE _ _, ⟨⟨hA, hb⟩, ⟨hcA, hcb⟩⟩, hbv =>
    .forallE (zh_vExprToLkExpr_tr hnd ⟨hA, hcA⟩ hbv)
      (zh_vExprToLkExpr_tr hnd ⟨hb, hcb⟩ (zh_lookupBVar_pushLam hbv))

private theorem zh_fresh_param_name (lps : List LkName) :
    ∃ u : LkName, u ∉ lps := by
  let maxLen := lps.foldl (fun acc nm => Nat.max acc (match nm with | .num _ n => n | _ => 0)) 0
  refine ⟨.num .anonymous (maxLen + 1), fun hmem => ?_⟩
  have hle : ∀ (xs : List LkName) (acc : Nat),
      acc ≤ xs.foldl (fun a nm => Nat.max a (match nm with | .num _ n => n | _ => 0)) acc := by
    intro xs; induction xs with
    | nil => intro acc; exact Nat.le_refl acc
    | cons x xs ih =>
      intro acc; dsimp only [List.foldl]
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have hbound : ∀ (xs : List LkName) (acc n : Nat), .num .anonymous n ∈ xs →
      n ≤ xs.foldl (fun a nm => Nat.max a (match nm with | .num _ n => n | _ => 0)) acc := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro acc n h; dsimp only [List.foldl]
      rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) (hle xs _)
      · exact ih _ n htl
  have := hbound lps 0 (maxLen + 1) hmem
  omega

private theorem zh_lkenv_setConst_self {lkenv : LkEnv} {ci : LkConstInfo} :
    (lkenv.setConst ci).find? ci.name = some ci := by
  unfold LkEnv.find? LkEnv.setConst; simp

private theorem zh_lkenv_setConst_ne {lkenv : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hne : nm ≠ ci.name) : (lkenv.setConst ci).find? nm = lkenv.find? nm := by
  unfold LkEnv.find? LkEnv.setConst
  simp only [List.find?_cons]
  have hbeq : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [hbeq]; congr 1
  generalize lkenv.constants = xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 == ci.name
    · have hpeq : p.1 = ci.name := eq_of_beq hp
      have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, hpeq]; exact hne.symm
      simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hne']; exact ih
    · have hne' : (p.1 != ci.name) = true := by simp [bne, hp]
      simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
      by_cases hpm : p.1 == nm <;> simp [hpm, ih]

private theorem zh_addIndTypes_le_addInduct {env : Spec.VEnv} {vd : VInductDecl}
    (hwf : vd.WF env) : (vd.addIndTypes env).LE (vd.addInduct env) := by
  have hLk := addInduct_const_lookup hwf
  have hDfEq : (vd.addIndTypes env).defeqs = env.defeqs := by
    dsimp only [VInductDecl.addIndTypes]
    generalize vd.types = ts; generalize env = e0
    induction ts generalizing e0 with
    | nil => rfl
    | cons it rest ih => exact ih _
  refine ⟨fun nm ci hc => ?_, fun df hd => (VInductDecl.le_addInduct hwf).2 df (hDfEq ▸ hd)⟩
  dsimp only [VInductDecl.addIndTypes] at hc
  have hgo : ∀ (ts : List VInductType) (e0 : Spec.VEnv),
      (∀ c0 ci0, e0.constants c0 = some ci0 → (vd.addInduct env).constants c0 = some ci0) →
      (∀ it ∈ ts, (vd.addInduct env).constants it.name = some ⟨vd.uvars, vd.indTypeExpr it⟩) →
      (ts.foldl (fun e it => e.addConstRaw it.name ⟨vd.uvars, vd.indTypeExpr it⟩) e0).constants
        nm = some ci →
      (vd.addInduct env).constants nm = some ci := by
    intro ts; induction ts with
    | nil => intro e0 h0 _ h; exact h0 nm ci h
    | cons it rest ih =>
      intro e0 h0 hts h; dsimp only [List.foldl] at h
      refine ih _ (fun c0 ci0 hc0 => ?_) (fun t ht => hts t (List.mem_cons_of_mem _ ht)) h
      dsimp only [Spec.VEnv.addConstRaw] at hc0
      by_cases he : c0 = it.name
      · subst he; rw [ite_eq_left rfl] at hc0; injection hc0 with hEq; subst hEq
        exact hts it List.mem_cons_self
      · rw [ite_eq_right he] at hc0; exact h0 c0 ci0 hc0
  exact hgo vd.types env (VInductDecl.le_addInduct hwf).1
    (fun it hit => by
      obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hit
      exact hLk.1 d hd) hc

private theorem zh_trExprS_setRec {env1 env2 : Spec.VEnv} {lkenv1 : LkEnv}
    {rv : LkRecursorVal} {lps : List LkName} (hle : env1.LE env2)
    (hIndNe : ∀ nm iv, lkenv1.find? nm = some (.inductInfo iv) → nm ≠ rv.toConstantVal.name)
    (hCtorNe : ∀ nm cv, lkenv1.find? nm = some (.ctorInfo cv) → nm ≠ rv.toConstantVal.name) :
    ∀ {Δ e e'}, TrExprS env1 lkenv1 lps Δ e e' →
      TrExprS env2 (lkenv1.setConst (.recInfo rv)) lps Δ e e' := by
  intro Δ e e' h; induction h with
  | bvar hb => exact .bvar hb
  | fvar hf => exact .fvar hf
  | sort hs => exact .sort hs
  | const hc => exact .const hc
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | letE _ _ hty hval _ ih1 ih2 ih3 =>
    exact .letE ih1 ih2 (hty.mono_env hle) (hval.mono_env hle) ih3
  | lit => exact .lit
  | mdata _ ih => exact .mdata ih
  | proj _ hty hpr ih =>
    obtain ⟨iv, cnm, cv, cci, ls, ps, is, uTy, rf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14⟩ := hpr
    exact .proj ih (hty.mono_env hle)
      ⟨iv, cnm, cv, cci, ls, ps, is, uTy, rf,
        (by rw [zh_lkenv_setConst_ne (hIndNe _ _ h1)]; exact h1), h2,
        (by rw [zh_lkenv_setConst_ne (hCtorNe _ _ h3)]; exact h3),
        h4, h5, h6, hle.1 _ _ h7, h8, h9, h10, h11,
        h12.mono_env hle, h13.mono_env hle, h14.mono_env hle (fun hz => hz)⟩

private theorem zh_indDecl_contains_of_vEnv {env env' : Spec.VEnv} {lkenv' : LkEnv}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType} {vIt : VInductType} {vd : VInductDecl}
    (hfr : EnvFreshAligned lkenv' env')
    (hEq : env' = vd.addInduct env)
    (hTypes : vd.types = [vIt])
    (hNm : vIt.name = lkNameToVName lkIt.name)
    (hCMap : vIt.ctors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name)) :
    LkEnvContainsDecl lkenv' (.inductDecl lps np [lkIt] false) ∧
    VEnvContainsDecl env' (.inductDecl lps np [lkIt] false) := by
  subst hEq
  have hMatch : ∀ it ∈ [lkIt], ∃ vit ∈ vd.types, vit.name = lkNameToVName it.name ∧
      ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name := by
    intro it hit; rcases List.mem_singleton.mp hit with rfl
    refine ⟨vIt, hTypes ▸ List.mem_cons_self, hNm, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hLen : vIt.ctors.length = it.ctors.length := by
      have h := congrArg List.length hCMap; simpa only [List.length_map] using h
    refine ⟨vIt.ctors[i]'(by omega), List.getElem_mem (by omega), ?_⟩
    have hg := congrArg (fun xs => xs[i]?) hCMap
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < vIt.ctors.length),
      List.getElem?_eq_getElem hi, Option.map_some] at hg
    exact Option.some.inj hg
  have hVc : VEnvContainsDecl (vd.addInduct env) (.inductDecl lps np [lkIt] false) :=
    vEnvContainsDecl_induct_of_addInduct hMatch
  exact ⟨vEnvContainsDecl_to_lkEnv hfr hVc, hVc⟩

public section

/-- **Regime-A / Regime-C → `SfStreamSoundDeclContainsCastB8` Bridge
(`v2All5ZeroHyp_indExtract_to_streamSound`):**
given any prior prefix `dsPre` whose declarations are contained in `(lkenv, env)`, any
`v2IndExtractOutcome` on `vd` with `vd.largeElim = false` (`sfDecIndType` wire decoding!) and
`v2Stage6DeclOk`, produces full `SfStreamSoundDeclContainsCastB8 (dsPre ++ [.inductDecl ...])`
(with `0` `hRep` / `0` `hLeFlag` assumptions — handling BOTH Regime A and Regime C for BOTH
zero-param AND parameterized/indexed inductives!). -/
theorem v2All5ZeroHyp_indExtract_to_streamSound
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv lkenv' : LkEnv}
    {dsPre : List LkDecl} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor} {isKB : Bool}
    {okInd : List Nat → Prop}
    (hTr0 : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hEnvLe0 : Spec.VEnv.empty.LE env)
    (hPreCont : ∀ d ∈ dsPre, LkEnvContainsDecl lkenv d ∧ VEnvContainsDecl env d)
    (hLpsNd : lps.Nodup)
    (hCMap : vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (h6 : v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors false isKB)
    (hOut :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := false, isK := isKB }
      v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False)
        vd okInd lkenv') :
    SfStreamSoundDeclContainsCastB8 (dsPre ++ [.inductDecl lps params.length [lkIt] false]) := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := false, isK := isKB }
  rcases hOut with hA | hD | hC
  · obtain ⟨_, _, _, hwf', htr', hle', hfr'⟩ := hA
    have ⟨hLkI, hVI⟩ := zh_indDecl_contains_of_vEnv (env := env) (vd := vd) (vIt := vIt)
      (lps := lps) (np := params.length) hfr' rfl rfl rfl hCMap
    refine ⟨_, _, _, lkenv', vd.addInduct env, hwf', htr', hfr', Spec.VEnv.le_trans hEnvLe0 hle',
      fun hF => wfStd3CastB_consistent_bounded hwf' hF, fun d hd => ?_⟩
    rcases List.mem_append.mp hd with hOld | hNew
    · obtain ⟨hCLo, hCVo⟩ := hPreCont d hOld
      exact ⟨lkEnvContainsDecl_mono_of_vEnv_le hTr0 hle' hfr' hCLo,
        vEnvContainsDecl_mono_le hle' hCVo⟩
    · rcases List.mem_singleton.mp hNew with rfl; exact ⟨hLkI, hVI⟩
  · exact False.elim (Bool.false_ne_true hD.1)
  · obtain ⟨_, isKC, _, hwfbC, _, _, hwfC, hleC, hfrC, _⟩ := hC
    let vdC : VInductDecl := { vd with largeElim := true, isK := isKC }
    obtain ⟨uFresh, huFresh⟩ := zh_fresh_param_name lps
    have hLpsC : (uFresh :: lps).Nodup := List.nodup_cons.mpr ⟨huFresh, hLpsNd⟩
    have hLkC := addInduct_const_lookup hwfbC.wf
    have hRecWf : (vdC.recTypeExpr 0 vIt).WF (uFresh :: lps).length 0 := by
      have hCl := VInductDecl.closed_addInduct hTr0.wf_cast.closed hwfbC.wf
      have hIn := hLkC.2.2 0 (by simp)
      have hConstWf := hCl.1 _ _ hIn
      have hUvEq : vdC.recUvars = (uFresh :: lps).length := by
        simp [VInductDecl.recUvars, vdC, vd]
      have h1 : (vdC.recTypeExpr 0 vIt).WF vdC.recUvars 0 := hConstWf
      rwa [hUvEq] at h1
    let recNm : LkName := vNameToLkName vIt.name.mkRec
    let rvLarge : LkRecursorVal :=
      { toConstantVal :=
          ⟨recNm, uFresh :: lps, v2All5ZeroHyp_vExprToLkExpr (uFresh :: lps)
            (vdC.recTypeExpr 0 vIt)⟩
      , all := [lkIt.name], numParams := params.length, numMotives := 1
      , numMinors := lkIt.ctors.length, numIndices := indices.length, rules := [], k := isKC
      , isUnsafe := false }
    let lkenvC' : LkEnv := lkenv'.setConst (.recInfo rvLarge)
    obtain ⟨hQuotEq, hPresOld, hDomClosed, ⟨iv, hivF, hivNd, hivUv, hivTr⟩, hCtors6, _⟩ := h6
    have hRecNeInd : lkIt.name ≠ recNm := by
      intro hEq
      have h1 := congrArg lkNameToVName hEq
      rw [lkNameToVName_vNameToLkName] at h1
      have hNd := hwfbC.wf.names_nodup
      simp only [VInductDecl.allDeclaredNames, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nodup_cons, List.mem_append, List.mem_singleton] at hNd
      exact hNd.1 (Or.inr h1)
    have hRecNeCtor : ∀ c ∈ lkIt.ctors, c.name ≠ recNm := by
      intro c hc hEq
      have h1 := congrArg lkNameToVName hEq
      rw [lkNameToVName_vNameToLkName] at h1
      have hNd := hwfbC.wf.names_nodup
      simp only [VInductDecl.allDeclaredNames, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nodup_cons, List.nodup_append, List.mem_singleton] at hNd
      have hInV : lkNameToVName c.name ∈ vCtors.map VInductCtor.name := by
        rw [hCMap]; exact List.mem_map_of_mem hc
      exact hNd.2.2.2 (lkNameToVName c.name) hInV _ rfl h1
    have hRecAbsent0 : lkenv.find? recNm = none := by
      cases hf : lkenv.find? recNm with
      | none => rfl
      | some ci =>
        obtain ⟨vc, hvc, _, _, _⟩ := hTr0.consts_tr recNm ci hf
        rw [lkNameToVName_vNameToLkName] at hvc
        have hFreshR := hwfbC.wf.names_fresh vIt.name.mkRec (by
          simp [VInductDecl.allDeclaredNames, vIt])
        rw [hFreshR] at hvc; cases hvc
    have hPresOldC : ∀ nm ci, lkenv.find? nm = some ci → lkenvC'.find? nm = some ci := by
      intro nm ci hf
      have hne : nm ≠ recNm := fun hEq => by subst hEq; rw [hRecAbsent0] at hf; cases hf
      rw [zh_lkenv_setConst_ne hne]; exact hPresOld nm ci hf
    have hSetRecSelf : lkenvC'.find? recNm = some (.recInfo rvLarge) :=
      zh_lkenv_setConst_self (lkenv := lkenv') (ci := .recInfo rvLarge)
    have hDomClosedC : AddInductDomainClosed lkenv lkenvC' [lkIt] := by
      intro nm ci hf
      by_cases hnm : nm = recNm
      · subst hnm; rw [hSetRecSelf] at hf; injection hf with hEq; subst hEq
        exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inr ⟨by
          dsimp only [recNm, vIt], rvLarge, rfl⟩)⟩
      · rw [zh_lkenv_setConst_ne hnm] at hf; exact hDomClosed nm ci hf
    have hIndNeRec : ∀ nm iv0, lkenv'.find? nm = some (.inductInfo iv0) → nm ≠ recNm := by
      intro nm iv0 hf hEq; subst hEq
      rcases hDomClosed recNm (.inductInfo iv0) hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
      · rw [hRecAbsent0] at hold; cases hold
      · cases d0 with
        | succ _ => simp at hIt0
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
          rcases hnew with ⟨h1, _, _⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩
          · exact hRecNeInd h1.symm
          · cases hc
          · cases hc
    have hCtorNeRec : ∀ nm cv0, lkenv'.find? nm = some (.ctorInfo cv0) → nm ≠ recNm := by
      intro nm cv0 hf hEq; subst hEq
      rcases hDomClosed recNm (.ctorInfo cv0) hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
      · rw [hRecAbsent0] at hold; cases hold
      · cases d0 with
        | succ _ => simp at hIt0
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
          rcases hnew with ⟨_, _, hc⟩ | ⟨_, lkC, hlkC, h1, _, _⟩ | ⟨_, _, hc⟩
          · cases hc
          · exact hRecNeCtor lkC (List.mem_of_getElem? hlkC) h1.symm
          · cases hc
    have hEqInd : (vd.addIndTypes env).LE (vdC.addInduct env) := by
      have hSame : vd.addIndTypes env = vdC.addIndTypes env := rfl
      rw [hSame]; exact zh_addIndTypes_le_addInduct hwfbC.wf
    have hCtorsLen : lkIt.ctors.length = vIt.ctors.length := by
      have h := congrArg List.length hCMap; simpa only [vIt, List.length_map] using h.symm
    have hTrC' : TrEnvCastB (fun k => k ≤ 8) (addInductBudget (InBound := fun k => k ≤ 8)
        budSub vdC okInd) (addInductBudget (InBound := fun k => k ≤ 8) bud vdC okInd)
        (vdC.addInduct env) (fun I np ni nf nrecs curIdx =>
          False ∨ DeclOneCtorField (.induct vdC) I np ni nf nrecs curIdx) lkenvC' := by
      refine ⟨hwfC, ?_, ?_, ?_⟩
      · intro nm ci hf
        rcases hDomClosedC nm ci hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
        · obtain ⟨vc, hvc, hnd, huv, htrE⟩ := hTr0.consts_tr nm ci hold
          exact ⟨vc, hleC.1 _ _ hvc, hnd, huv, Env.QuotProofs.trExprS_mono_env hleC hPresOldC htrE⟩
        · cases d0 with
          | succ _ => simp at hIt0
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
            rcases hnew with ⟨rfl, iv0, rfl⟩ | ⟨ciIdx, lkC, hlkC, rfl, cv0, rfl⟩ | ⟨rfl, rv0, rfl⟩
            · have hf1 : lkenvC'.find? lkIt.name = some (.inductInfo iv) := by
                rw [zh_lkenv_setConst_ne hRecNeInd]; exact hivF
              rw [hf1] at hf; injection hf with h1; injection h1 with h2; subst h2
              exact ⟨⟨vdC.uvars, vdC.indTypeExpr vIt⟩,
                by simpa [vdC, vd, vIt] using hLkC.1 0 (by simp),
                hivNd, hivUv, zh_trExprS_setRec (rv := rvLarge) hEqInd hIndNeRec hCtorNeRec hivTr⟩
            · have hcLt : ciIdx < vIt.ctors.length := by
                rw [← hCtorsLen]; exact (List.getElem?_eq_some_iff.mp hlkC).1
              let vC := vIt.ctors[ciIdx]'hcLt
              have hvC : vIt.ctors[ciIdx]? = some vC := List.getElem?_eq_getElem hcLt
              obtain ⟨hNmC, cv, hcvF, hcvNd, hcvUv, hcvTr⟩ := hCtors6 ciIdx lkC vC hlkC hvC
              have hf1 : lkenvC'.find? lkC.name = some (.ctorInfo cv) := by
                rw [zh_lkenv_setConst_ne (hRecNeCtor lkC (List.mem_of_getElem? hlkC))]; exact hcvF
              rw [hf1] at hf; injection hf with h1; injection h1 with h2; subst h2
              exact ⟨⟨vdC.uvars, vdC.ctorTypeExpr vIt vC⟩,
                by rw [hNmC]; simpa [vdC, vd, vIt, vC] using
                  hLkC.2.1 0 (by simp) ciIdx (by simpa [vdC, vd, vIt] using hcLt),
                hcvNd, hcvUv, zh_trExprS_setRec (rv := rvLarge) hEqInd hIndNeRec hCtorNeRec hcvTr⟩
            · have hf1 : lkenvC'.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) =
                  some (.recInfo rvLarge) := hSetRecSelf
              rw [hf1] at hf; injection hf with h1; injection h1 with h2; subst h2
              have hEmpBv : ∀ i < VLCtx.empty.entries.length,
                  VLCtx.empty.lookupBVar i = some (.bvar i) := fun _ hi => nomatch hi
              have hRecIn : (vdC.addInduct env).constants
                  (lkNameToVName (vNameToLkName (lkNameToVName lkIt.name).mkRec)) =
                  some ⟨vdC.recUvars, vdC.recTypeExpr 0 vIt⟩ := by
                rw [lkNameToVName_vNameToLkName]
                simpa [vdC, vd, vIt] using hLkC.2.2 0 (by simp)
              exact ⟨⟨vdC.recUvars, vdC.recTypeExpr 0 vIt⟩, hRecIn, hLpsC,
                by simp [VInductDecl.recUvars, vdC, vd, rvLarge, LkConstInfo.toConstantVal],
                zh_vExprToLkExpr_tr hLpsC hRecWf hEmpBv⟩
      · intro hq'
        have hQiEq : lkenvC'.quotInit = lkenv.quotInit := hQuotEq
        rw [hQiEq] at hq'; have hq0 := hTr0.quot_tr hq'
        exact ⟨hleC.1 _ _ hq0.1, hleC.1 _ _ hq0.2.1, hleC.1 _ _ hq0.2.2.1, hleC.1 _ _ hq0.2.2.2.1,
          hleC.2 _ hq0.2.2.2.2.1, hleC.2 _ hq0.2.2.2.2.2⟩
      · intro nm dv hfd hs
        unfold LkEnv.findDefn? at hfd
        cases hf : lkenvC'.find? nm with
        | none => simp [hf] at hfd
        | some ci =>
          rw [hf] at hfd; cases ci with
          | defnInfo dv0 =>
            simp only [Option.some.injEq] at hfd; subst dv0
            rcases hDomClosedC nm (.defnInfo dv) hf with hold | ⟨_, _, _, hnew⟩
            · have hfd0 : lkenv.findDefn? nm = some dv := by unfold LkEnv.findDefn?; simp [hold]
              obtain ⟨vc, val', hvc, htrV, hdf0⟩ := hTr0.defns_tr nm dv hfd0 hs
              exact ⟨vc, val', hleC.1 _ _ hvc,
                Env.QuotProofs.trExprS_mono_env hleC hPresOldC htrV, hleC.2 _ hdf0⟩
            · rcases hnew with ⟨_, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
          | _ => simp at hfd
    have hfrC' : EnvFreshAligned lkenvC' (vdC.addInduct env) := by
      intro nm hnone
      by_cases hnm : nm = recNm
      · subst hnm; rw [hSetRecSelf] at hnone; cases hnone
      · rw [zh_lkenv_setConst_ne hnm] at hnone; exact hfrC nm hnone
    have ⟨hLkI, hVI⟩ := zh_indDecl_contains_of_vEnv (env := env) (vd := vdC) (vIt := vIt)
      (lps := lps) (np := params.length) hfrC' rfl rfl rfl hCMap
    refine ⟨_, _, _, lkenvC', vdC.addInduct env, hwfC, hTrC', hfrC',
      Spec.VEnv.le_trans hEnvLe0 hleC,
      fun hF => wfStd3CastB_consistent_bounded hwfC hF, fun d hd => ?_⟩
    rcases List.mem_append.mp hd with hOld | hNew
    · obtain ⟨hCLo, hCVo⟩ := hPreCont d hOld
      exact ⟨lkEnvContainsDecl_mono_of_vEnv_le hTr0 hleC hfrC' hCLo,
        vEnvContainsDecl_mono_le hleC hCVo⟩
    · rcases List.mem_singleton.mp hNew with rfl; exact ⟨hLkI, hVI⟩

end

/-! ## 3. Concrete `.lksf` Byte Streams & Decode / Domain Proofs (ALL 10+ Shapes!) -/

public section

/-- Concrete `.lksf` decoded `MyNat : Type` (`zero`, `succ`, wire flags `false`). -/
@[expose] def v2All5ZeroHypMyNatIt : LkInductiveType :=
  let nm := lkStrName1 "MyNat"
  { name := nm, type := .sort (.succ .zero)
  , ctors :=
      [ { name := .str nm "zero".toUTF8.toList, type := .const nm [] }
      , { name := .str nm "succ".toUTF8.toList
        , type := .forallE (lkStrName1 "n") (.const nm []) (.const nm []) .default } ] }

@[expose] def v2All5ZeroHypMyNatDecl : LkDecl := .inductDecl [] 0 [v2All5ZeroHypMyNatIt] false

/-- Concrete `.lksf` decoded `False : Prop` (`0` ctors, wire flags `false`). -/
@[expose] def v2All5ZeroHypFalseIt : LkInductiveType :=
  { name := lkStrName1 "False", type := .sort .zero, ctors := [] }

@[expose] def v2All5ZeroHypFalseDecl : LkDecl := .inductDecl [] 0 [v2All5ZeroHypFalseIt] false

/-- Concrete `.lksf` decoded `True : Prop` (`intro`, wire flags `false`). -/
@[expose] def v2All5ZeroHypTrueIt : LkInductiveType :=
  let nm := lkStrName1 "True"
  { name := nm, type := .sort .zero
  , ctors := [{ name := .str nm "intro".toUTF8.toList, type := .const nm [] }] }

@[expose] def v2All5ZeroHypTrueDecl : LkDecl := .inductDecl [] 0 [v2All5ZeroHypTrueIt] false

/-- Concrete `.lksf` decoded `PUnit.{u} : Sort u` (`unit`, wire flags `false`). -/
@[expose] def v2All5ZeroHypPUnitIt : LkInductiveType :=
  let u := lkStrName1 "u"; let nm := lkStrName1 "PUnit"
  { name := nm, type := .sort (.param u)
  , ctors := [{ name := .str nm "unit".toUTF8.toList, type := .const nm [.param u] }] }

@[expose] def v2All5ZeroHypPUnitDecl : LkDecl :=
  .inductDecl [lkStrName1 "u"] 0 [v2All5ZeroHypPUnitIt] false

/-- Concrete `.lksf` decoded `MyBool : Type` (`ff`, `tt`, wire flags `false`). -/
@[expose] def v2All5ZeroHypMyBoolIt : LkInductiveType :=
  let nm := lkStrName1 "MyBool"
  { name := nm, type := .sort (.succ .zero)
  , ctors :=
      [ { name := .str nm "ff".toUTF8.toList, type := .const nm [] }
      , { name := .str nm "tt".toUTF8.toList, type := .const nm [] } ] }

@[expose] def v2All5ZeroHypMyBoolDecl : LkDecl := .inductDecl [] 0 [v2All5ZeroHypMyBoolIt] false

/-- Mixed all-5 stream bytes `[idProp, idPropThm, MyNat]`. -/
@[expose] def v2All5ZeroHypBothMyNatLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "MyNat", .str 1 "zero", .str 1 "succ", .str 0 "n",
     .str 0 "idProp", .str 0 "idPropThm", .str 0 "P", .str 0 "h"]
    [.zero, .succ 0]
    [.sort 0, .sort 1, .const 1 [], .forallE 4 2 2 0,
     .bvar 0, .bvar 1, .forallE 7 0 0 0, .lam 7 0 4 0,
     .forallE 8 4 5 0, .forallE 7 0 8 0, .lam 8 4 4 0, .lam 7 0 10 0]
    [.defnDecl 5 [] 6 7 0 0 1,
     .thmDecl 6 [] 9 11,
     .inductDecl [] 0 0 [(1, 1, [(2, 2), (3, 3)])]]

/-- Mixed all-5 stream bytes `[idProp, idPropThm, PUnit.{u}]`. -/
@[expose] def v2All5ZeroHypBothPUnitLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "u", .str 0 "PUnit", .str 2 "unit",
     .str 0 "idProp", .str 0 "idPropThm", .str 0 "P", .str 0 "h"]
    [.zero, .param 1]
    [.sort 0, .sort 1, .const 2 [1],
     .bvar 0, .bvar 1, .forallE 6 0 0 0, .lam 6 0 3 0,
     .forallE 7 3 4 0, .forallE 6 0 7 0, .lam 7 3 3 0, .lam 6 0 9 0]
    [.defnDecl 4 [] 5 6 0 0 1,
     .thmDecl 5 [] 8 10,
     .inductDecl [1] 0 0 [(2, 1, [(3, 2)])]]

/-- Mixed all-5 stream bytes `[idProp, idPropThm, MyList.{u}]`. -/
@[expose] def v2All5ZeroHypBothMyListLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "u", .str 0 "MyList", .str 2 "nil", .str 2 "cons",
     .str 0 "α", .str 0 "hd", .str 0 "tl",
     .str 0 "idProp", .str 0 "idPropThm", .str 0 "P", .str 0 "h"]
    [.zero, .param 1, .succ 1]
    [.sort 0, .sort 2, .const 2 [1], .bvar 0, .bvar 1, .bvar 2,
     .app 2 3, .app 2 4, .app 2 5,
     .forallE 5 1 1 0,
     .forallE 5 1 6 1,
     .forallE 7 7 8 0, .forallE 6 3 11 0, .forallE 5 1 12 1,
     .forallE 10 0 0 0, .lam 10 0 3 0,
     .forallE 11 3 4 0, .forallE 10 0 16 0, .lam 11 3 3 0, .lam 10 0 18 0]
    [.defnDecl 8 [] 14 15 0 0 1,
     .thmDecl 9 [] 17 19,
     .inductDecl [1] 1 0 [(2, 9, [(3, 10), (4, 13)])]]

/-- Mixed all-5 stream bytes `[idProp, idPropThm, MyEq.{u}]`. -/
@[expose] def v2All5ZeroHypBothMyEqLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "u", .str 0 "MyEq", .str 2 "refl",
     .str 0 "α", .str 0 "a", .str 0 "b",
     .str 0 "idProp", .str 0 "idPropThm", .str 0 "P", .str 0 "h"]
    [.zero, .param 1]
    [.sort 0, .sort 1, .const 2 [1], .bvar 0, .bvar 1,
     .forallE 6 4 0 0, .forallE 5 3 5 0, .forallE 4 1 6 0,
     .app 2 4, .app 8 3, .app 9 3,
     .forallE 5 3 10 0, .forallE 4 1 11 1,
     .forallE 9 0 0 0, .lam 9 0 3 0,
     .forallE 10 3 4 0, .forallE 9 0 15 0, .lam 10 3 3 0, .lam 9 0 17 0]
    [.defnDecl 7 [] 13 14 0 0 1,
     .thmDecl 8 [] 16 18,
     .inductDecl [1] 2 0 [(2, 7, [(3, 12)])]]

/-- Standalone `[MyNat]` `.lksf` bytes. -/
@[expose] def v2All5ZeroHypMyNatLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "MyNat", .str 1 "zero", .str 1 "succ", .str 0 "n"]
    [.zero, .succ 0]
    [.sort 1, .const 1 [], .forallE 4 1 1 0]
    [.inductDecl [] 0 0 [(1, 0, [(2, 1), (3, 2)])]]

/-- Standalone `[False]` `.lksf` bytes. -/
@[expose] def v2All5ZeroHypFalseLksfBytes : List UInt8 :=
  encLksfStream [.anon, .str 0 "False"] [.zero] [.sort 0] [.inductDecl [] 0 0 [(1, 0, [])]]

/-- Standalone `[True]` `.lksf` bytes. -/
@[expose] def v2All5ZeroHypTrueLksfBytes : List UInt8 :=
  encLksfStream [.anon, .str 0 "True", .str 1 "intro"] [.zero] [.sort 0, .const 1 []]
    [.inductDecl [] 0 0 [(1, 0, [(2, 1)])]]

/-- Standalone `[PUnit.{u}]` `.lksf` bytes. -/
@[expose] def v2All5ZeroHypPUnitLksfBytes : List UInt8 :=
  encLksfStream [.anon, .str 0 "u", .str 0 "PUnit", .str 2 "unit"] [.param 1]
    [.sort 0, .const 2 [0]] [.inductDecl [1] 0 0 [(2, 0, [(3, 1)])]]

/-- Standalone `[And]` `.lksf` bytes. -/
@[expose] def v2All5ZeroHypAndLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "And", .str 1 "intro", .str 0 "a", .str 0 "b",
     .str 0 "left", .str 0 "right"]
    [.zero]
    [.sort 0, .const 1 [], .bvar 1, .bvar 2, .bvar 3,
     .app 1 4, .app 5 3,
     .forallE 4 0 0 0, .forallE 3 0 7 0,
     .forallE 6 2 6 0, .forallE 5 2 9 0, .forallE 4 0 10 0, .forallE 3 0 11 0]
    [.inductDecl [] 2 0 [(1, 8, [(2, 12)])]]

/-- Standalone `[Or]` `.lksf` bytes. -/
@[expose] def v2All5ZeroHypOrLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "Or", .str 1 "inl", .str 1 "inr", .str 0 "a", .str 0 "b", .str 0 "h"]
    [.zero]
    [.sort 0, .const 1 [], .bvar 0, .bvar 1, .bvar 2,
     .app 1 4, .app 5 3,
     .forallE 5 0 0 0, .forallE 4 0 7 0,
     .forallE 6 3 6 0, .forallE 5 0 9 0, .forallE 4 0 10 0,
     .forallE 6 2 6 0, .forallE 5 0 12 0, .forallE 4 0 13 0]
    [.inductDecl [] 2 0 [(1, 8, [(2, 11), (3, 14)])]]

/-- Standalone `[MyList.{u}]` `.lksf` bytes. -/
@[expose] def v2All5ZeroHypMyListLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "u", .str 0 "MyList", .str 2 "nil", .str 2 "cons",
     .str 0 "α", .str 0 "hd", .str 0 "tl"]
    [.param 1, .succ 0]
    [.sort 1, .const 2 [0], .bvar 0, .bvar 1, .bvar 2,
     .app 1 2, .app 1 3, .app 1 4,
     .forallE 5 0 0 0, .forallE 5 0 5 1,
     .forallE 7 6 7 0, .forallE 6 2 10 0, .forallE 5 0 11 1]
    [.inductDecl [1] 1 0 [(2, 8, [(3, 9), (4, 12)])]]

/-- Standalone `[Option.{u}]` `.lksf` bytes. -/
@[expose] def v2All5ZeroHypOptionLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "u", .str 0 "Option", .str 2 "none", .str 2 "some",
     .str 0 "α", .str 0 "val"]
    [.param 1, .succ 0]
    [.sort 1, .const 2 [0], .bvar 0, .bvar 1,
     .app 1 2, .app 1 3,
     .forallE 5 0 0 0, .forallE 5 0 4 1,
     .forallE 6 2 5 0, .forallE 5 0 8 1]
    [.inductDecl [1] 1 0 [(2, 6, [(3, 7), (4, 9)])]]

/-- Standalone `[MyProd.{u, v}]` `.lksf` bytes (includes `Level.max`, tag 2). -/
@[expose] def v2All5ZeroHypMyProdLksfBytes : List UInt8 :=
  let names : List SfNameEnc :=
    [.anon, .str 0 "u", .str 0 "v", .str 0 "MyProd", .str 3 "mk",
     .str 0 "α", .str 0 "β", .str 0 "fst", .str 0 "snd"]
  let lvlsBytes : List UInt8 :=
    sfEncLevel (.param 1) ++ sfEncLevel (.param 2) ++ sfEncLevel (.succ 0) ++
    sfEncLevel (.succ 1) ++ (sfPu8 2 ++ sfPu32 0 ++ sfPu32 1) ++ sfEncLevel (.succ 4)
  let exprs : List SfExprEnc :=
    [.sort 2, .sort 3, .sort 5, .const 3 [0, 1], .bvar 1, .bvar 2, .bvar 3,
     .app 3 6, .app 7 5,
     .forallE 6 1 2 0, .forallE 5 0 9 0,
     .forallE 8 4 8 0, .forallE 7 4 11 0, .forallE 6 1 12 0, .forallE 5 0 13 0]
  let decls : List SfDeclEnc := [.inductDecl [1, 2] 2 0 [(3, 10, [(4, 14)])]]
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 6 ++
    sfPu32 exprs.length ++ sfPu32 decls.length ++
    names.flatMap sfEncName ++ lvlsBytes ++ exprs.flatMap sfEncExpr ++ decls.flatMap sfEncDecl

/-- Standalone `[MyEq.{u}]` `.lksf` bytes. -/
@[expose] def v2All5ZeroHypMyEqLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "u", .str 0 "MyEq", .str 2 "refl", .str 0 "α", .str 0 "a", .str 0 "b"]
    [.zero, .param 1]
    [.sort 0, .sort 1, .const 2 [1], .bvar 0, .bvar 1,
     .forallE 6 4 0 0, .forallE 5 3 5 0, .forallE 4 1 6 0,
     .app 2 4, .app 8 3, .app 9 3,
     .forallE 5 3 10 0, .forallE 4 1 11 1]
    [.inductDecl [1] 2 0 [(2, 7, [(3, 12)])]]

/-- Standalone `[MyBool]` `.lksf` bytes. -/
@[expose] def v2All5ZeroHypMyBoolLksfBytes : List UInt8 :=
  encLksfStream [.anon, .str 0 "MyBool", .str 1 "ff", .str 1 "tt"] [.zero, .succ 0]
    [.sort 1, .const 1 []] [.inductDecl [] 0 0 [(1, 0, [(2, 1), (3, 1)])]]

/-- Malformed `.lksf` bytes (invalid magic). -/
@[expose] def v2All5ZeroHypBadLksfBytes : List UInt8 := [0, 1, 2, 3]

theorem v2All5ZeroHyp_bothMyNat_decode :
    sfDecodeFilePure v2All5ZeroHypBothMyNatLksfBytes =
      some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2All5ZeroHypMyNatDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_bothPUnit_decode :
    sfDecodeFilePure v2All5ZeroHypBothPUnitLksfBytes =
      some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2All5ZeroHypPUnitDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_bothMyList_decode :
    sfDecodeFilePure v2All5ZeroHypBothMyListLksfBytes =
      some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2All5ZeroHypMyListDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_bothMyEq_decode :
    sfDecodeFilePure v2All5ZeroHypBothMyEqLksfBytes =
      some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2All5ZeroHypMyEqDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_myNat_decode :
    sfDecodeFilePure v2All5ZeroHypMyNatLksfBytes = some [v2All5ZeroHypMyNatDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_false_decode :
    sfDecodeFilePure v2All5ZeroHypFalseLksfBytes = some [v2All5ZeroHypFalseDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_true_decode :
    sfDecodeFilePure v2All5ZeroHypTrueLksfBytes = some [v2All5ZeroHypTrueDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_punit_decode :
    sfDecodeFilePure v2All5ZeroHypPUnitLksfBytes = some [v2All5ZeroHypPUnitDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_and_decode :
    sfDecodeFilePure v2All5ZeroHypAndLksfBytes = some [v2All5ZeroHypAndDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_or_decode :
    sfDecodeFilePure v2All5ZeroHypOrLksfBytes = some [v2All5ZeroHypOrDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_myList_decode :
    sfDecodeFilePure v2All5ZeroHypMyListLksfBytes = some [v2All5ZeroHypMyListDecl] := by
  t_kernel_rfl

theorem v2All5ZeroHyp_option_decode :
    sfDecodeFilePure v2All5ZeroHypOptionLksfBytes = some [v2All5ZeroHypOptionDecl] := by
  t_kernel_rfl

theorem v2All5ZeroHyp_myProd_decode :
    sfDecodeFilePure v2All5ZeroHypMyProdLksfBytes = some [v2All5ZeroHypMyProdDecl] := by
  t_kernel_rfl

theorem v2All5ZeroHyp_myEq_decode :
    sfDecodeFilePure v2All5ZeroHypMyEqLksfBytes = some [v2All5ZeroHypMyEqDecl] := by t_kernel_rfl

theorem v2All5ZeroHyp_myBool_decode :
    sfDecodeFilePure v2All5ZeroHypMyBoolLksfBytes = some [v2All5ZeroHypMyBoolDecl] := by
  t_kernel_rfl

theorem v2All5ZeroHyp_bad_decode :
    sfDecodeFilePure v2All5ZeroHypBadLksfBytes = none := by t_kernel_rfl

theorem v2All5ZeroHyp_dom_of_decode_some {bs : List UInt8} {ds : List LkDecl}
    (hNoMd : lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs] = true)
    (hDec : sfDecodeFilePure bs = some ds)
    (hStr : v2All5ZeroHypStream ds = true) :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes #[bs] = true := by
  unfold lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom
  rw [hNoMd, show (#[bs] : NativeInputs)[0]? = some bs from rfl]; dsimp only; rw [hDec]; exact hStr

theorem v2All5ZeroHyp_dom_of_decode_none {bs : List UInt8}
    (hNoMd : lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs] = true)
    (hDec : sfDecodeFilePure bs = none) :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes #[bs] = true := by
  unfold lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom
  rw [hNoMd, show (#[bs] : NativeInputs)[0]? = some bs from rfl]; dsimp only; rw [hDec]; rfl

theorem v2All5ZeroHyp_bothMyNat_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypBothMyNatLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl)
    v2All5ZeroHyp_bothMyNat_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_bothPUnit_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypBothPUnitLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl)
    v2All5ZeroHyp_bothPUnit_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_bothMyList_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypBothMyListLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_bothMyList_decode
    (by t_kernel_rfl)

theorem v2All5ZeroHyp_bothMyEq_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypBothMyEqLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_bothMyEq_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_myNat_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypMyNatLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_myNat_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_false_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypFalseLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_false_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_true_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypTrueLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_true_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_punit_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypPUnitLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_punit_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_and_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypAndLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_and_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_or_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypOrLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_or_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_myList_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypMyListLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_myList_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_option_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypOptionLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_option_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_myProd_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypMyProdLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_myProd_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_myEq_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypMyEqLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_myEq_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_myBool_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypMyBoolLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_some (by t_kernel_rfl) v2All5ZeroHyp_myBool_decode (by t_kernel_rfl)

theorem v2All5ZeroHyp_bad_dom :
    lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5ZeroHypBadLksfBytes] = true :=
  v2All5ZeroHyp_dom_of_decode_none (by t_kernel_rfl) v2All5ZeroHyp_bad_decode

end

#assert_std3 v2All5ZeroHypWireFlags
#assert_std3 v2All5ZeroHypAndDecl
#assert_std3 v2All5ZeroHypOrDecl
#assert_std3 v2All5ZeroHypMyListDecl
#assert_std3 v2All5ZeroHypOptionDecl
#assert_std3 v2All5ZeroHypMyProdDecl
#assert_std3 v2All5ZeroHypMyEqDecl
#assert_std3 v2All5ZeroHypNameEq
#assert_std3 v2All5ZeroHypVNameEq
#assert_std3 v2All5ZeroHypLevelEq
#assert_std3 v2All5ZeroHypLevelsEq
#assert_std3 v2All5ZeroHypNamesEq
#assert_std3 v2All5ZeroHypBiEq
#assert_std3 v2All5ZeroHypExprEq
#assert_std3 v2All5ZeroHypCtorsEq
#assert_std3 v2All5ZeroHypIndDeclEq
#assert_std3 v2All5ZeroHypCtorOk
#assert_std3 v2All5ZeroHypNoStdHook
#assert_std3 v2All5ZeroHypIsFalse
#assert_std3 v2All5ZeroHypLevelInParams
#assert_std3 v2All5ZeroHypZeroParamInd
#assert_std3 v2All5ZeroHypParam6Ind
#assert_std3 v2All5ZeroHypIndDecl
#assert_std3 v2All5ZeroHypTailDecl
#assert_std3 v2All5ZeroHypStream
#assert_std3 lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom
#assert_std3 lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom_props
#assert_std3 v2All5ZeroHypStream_of_all_nonInd
#assert_std3 v2All5ZeroHypStream_to_all5Fused
#assert_std3 lkSfV2SingleFileStd3NoMDataNoIndBound8Dom_sub_all5ZeroHyp
#assert_std3 lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom_sub_all5Fused
#assert_std3 v2All5ZeroHyp_vLevelToLkLevel
#assert_std3 v2All5ZeroHyp_vExprToLkExpr
#assert_std3 v2All5ZeroHyp_indExtract_to_streamSound
#assert_std3 v2All5ZeroHypMyNatIt
#assert_std3 v2All5ZeroHypMyNatDecl
#assert_std3 v2All5ZeroHypFalseIt
#assert_std3 v2All5ZeroHypFalseDecl
#assert_std3 v2All5ZeroHypTrueIt
#assert_std3 v2All5ZeroHypTrueDecl
#assert_std3 v2All5ZeroHypPUnitIt
#assert_std3 v2All5ZeroHypPUnitDecl
#assert_std3 v2All5ZeroHypMyBoolIt
#assert_std3 v2All5ZeroHypMyBoolDecl
#assert_std3 v2All5ZeroHypBothMyNatLksfBytes
#assert_std3 v2All5ZeroHypBothPUnitLksfBytes
#assert_std3 v2All5ZeroHypBothMyListLksfBytes
#assert_std3 v2All5ZeroHypBothMyEqLksfBytes
#assert_std3 v2All5ZeroHypMyNatLksfBytes
#assert_std3 v2All5ZeroHypFalseLksfBytes
#assert_std3 v2All5ZeroHypTrueLksfBytes
#assert_std3 v2All5ZeroHypPUnitLksfBytes
#assert_std3 v2All5ZeroHypAndLksfBytes
#assert_std3 v2All5ZeroHypOrLksfBytes
#assert_std3 v2All5ZeroHypMyListLksfBytes
#assert_std3 v2All5ZeroHypOptionLksfBytes
#assert_std3 v2All5ZeroHypMyProdLksfBytes
#assert_std3 v2All5ZeroHypMyEqLksfBytes
#assert_std3 v2All5ZeroHypMyBoolLksfBytes
#assert_std3 v2All5ZeroHypBadLksfBytes
#assert_std3 v2All5ZeroHyp_bothMyNat_decode
#assert_std3 v2All5ZeroHyp_bothPUnit_decode
#assert_std3 v2All5ZeroHyp_bothMyList_decode
#assert_std3 v2All5ZeroHyp_bothMyEq_decode
#assert_std3 v2All5ZeroHyp_myNat_decode
#assert_std3 v2All5ZeroHyp_false_decode
#assert_std3 v2All5ZeroHyp_true_decode
#assert_std3 v2All5ZeroHyp_punit_decode
#assert_std3 v2All5ZeroHyp_and_decode
#assert_std3 v2All5ZeroHyp_or_decode
#assert_std3 v2All5ZeroHyp_myList_decode
#assert_std3 v2All5ZeroHyp_option_decode
#assert_std3 v2All5ZeroHyp_myProd_decode
#assert_std3 v2All5ZeroHyp_myEq_decode
#assert_std3 v2All5ZeroHyp_myBool_decode
#assert_std3 v2All5ZeroHyp_bad_decode
#assert_std3 v2All5ZeroHyp_dom_of_decode_some
#assert_std3 v2All5ZeroHyp_dom_of_decode_none
#assert_std3 v2All5ZeroHyp_bothMyNat_dom
#assert_std3 v2All5ZeroHyp_bothPUnit_dom
#assert_std3 v2All5ZeroHyp_bothMyList_dom
#assert_std3 v2All5ZeroHyp_bothMyEq_dom
#assert_std3 v2All5ZeroHyp_myNat_dom
#assert_std3 v2All5ZeroHyp_false_dom
#assert_std3 v2All5ZeroHyp_true_dom
#assert_std3 v2All5ZeroHyp_punit_dom
#assert_std3 v2All5ZeroHyp_and_dom
#assert_std3 v2All5ZeroHyp_or_dom
#assert_std3 v2All5ZeroHyp_myList_dom
#assert_std3 v2All5ZeroHyp_option_dom
#assert_std3 v2All5ZeroHyp_myProd_dom
#assert_std3 v2All5ZeroHyp_myEq_dom
#assert_std3 v2All5ZeroHyp_myBool_dom
#assert_std3 v2All5ZeroHyp_bad_dom

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypDom
