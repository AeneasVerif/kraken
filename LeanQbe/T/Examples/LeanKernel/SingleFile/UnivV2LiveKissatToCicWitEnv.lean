/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete 12-Pin `TrEnvCastB` + `StdStringPreludeOk` Kissat Witness Environment
(`SingleFile/UnivV2LiveKissatToCicWitEnv`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Constructs the FIRST concrete `WFStd3CastB (fun k => k ≤ 8)` + `TrEnvCastB`
environment `(budKissatStrLit, envKissatStrLit, ocKissat10, lkenvKissatStrLit)` that
simultaneously:
1. Extends `envKissat6` (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`) with the 6-defn
   canonical Lean 4 `String`-literal prelude `StdStringPreludeOk` (`Char := Nat`,
   `Char.ofNat := fun n => n`, `List.{u} α := α → α`, `List.nil.{u} α := fun x => x`,
   `List.cons.{u} α _ xs := xs`, `String.ofList _ := String.mk Nat.zero`) + real 4-index
   `inductive NativeBinWp` at raw `trStrLit "bv_solve_bytes_buf"` / `kissatUnsatProgNat` /
   `kissatFuelNat` / `8192` + `def evalNativeBinRc := 20` + `def bvSolveRc`,
2. Satisfies **`lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20)`** (ALL `12`
   pins of CIC-faithful `mv_kissat_cic`!),
3. Satisfies **`V2KissatPinnedEnvRecsOk bud8 envKissatStrLit`** (`StdStringPreludeOk` +
   `VEnvHasNatRec1` + `VEnvHasByteArrayRec1` + `VEnvHasNativeBinWpRec0` +
   `bud8.okDefEq (vEvalBinDf 20) []`),
4. Constructively inhabits **`v2KissatToCic_of_trEnvCastB_pins_ctorProof`** AND
   **`v2MvKissatCicHitB8_to_dynHitSound`** on `eUnsat` (`∀ x y : BitVec 1, ((x &&& y) ||| x) = x`)
   with **ZERO hypotheses** (`v2KissatToCic_concrete_inhabited`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWitEnv

open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.ProofsWhnf Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Cert Spec.Consistency Spec.TcEnvMetaCastCore
open KissatWitness NativeBinWp
open UnivDecodeHelpersWp (UnivModeVBlob)
open UnivKissat10ModeVStepsAccel
open UnivTcFullCicBase (WFStd3CastB)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMetaIndPreserveBase UnivMetaIndPreserveStepCore
open UnivMetaIndPreserveWitnessHelpers UnivMetaIndPreserveWitness
open UnivMetaCicCore (StdStringPreludeOk)
open UnivKissatGEnvEnv UnivKissatGEnvTrEnv
open UnivV2AccelSoundBase (lkV2BaMkApp lkV2Nb5TriggerExpr)
open UnivV2PinDynSem
open UnivV2PinDynCb (V2DynHitSoundB8)
open UnivV2PinDynKissat
open UnivV2KissatSoundCb (V2KissatLiveNb5Hit)
open UnivV2LiveKissatToCicBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatToCicWitEnv leaked arch imports: {arch.toList}"

/-! ## 1. Symbolic `String`-Literal Prelude (`envStr1..6`) + 12-Pin Kissat Extensions -/

public section

@[expose] def vCharTyW : VExpr := .sort (.succ .zero)
@[expose] def vCharValW : VExpr := .const vNameNat []
@[expose] def vCharDfW : VDefEq := ⟨0, .const vNameChar [], vCharValW, vCharTyW⟩
@[expose] def vCharOfNatTyW : VExpr := .forallE (.const vNameNat []) (.const vNameChar [])
@[expose] def vCharOfNatValW : VExpr := .lam (.const vNameNat []) (.bvar 0)
@[expose] def vCharOfNatDfW : VDefEq := ⟨0, .const vNameCharOfNat [], vCharOfNatValW, vCharOfNatTyW⟩
@[expose] def vListTyW : VExpr := .forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))
@[expose] def vListValW : VExpr := .lam (.sort (.succ (.param 0))) (.forallE (.bvar 0) (.bvar 1))
@[expose] def vListDfW : VDefEq := ⟨1, .const vNameList [.param 0], vListValW, vListTyW⟩
@[expose] def vListNilTyW : VExpr :=
  .forallE (.sort (.succ (.param 0))) (.app (.const vNameList [.param 0]) (.bvar 0))
@[expose] def vListNilValW : VExpr := .lam (.sort (.succ (.param 0))) (.lam (.bvar 0) (.bvar 0))
@[expose] def vListNilDfW : VDefEq := ⟨1, .const vNameListNil [.param 0], vListNilValW, vListNilTyW⟩
@[expose] def vListConsTyW : VExpr :=
  .forallE (.sort (.succ (.param 0))) (.forallE (.bvar 0)
    (.forallE (.app (.const vNameList [.param 0]) (.bvar 1))
      (.app (.const vNameList [.param 0]) (.bvar 2))))
@[expose] def vListConsValW : VExpr :=
  .lam (.sort (.succ (.param 0)))
    (.lam (.bvar 0) (.lam (.app (.const vNameList [.param 0]) (.bvar 1)) (.bvar 0)))
@[expose] def vListConsDfW : VDefEq :=
  ⟨1, .const vNameListCons [.param 0], vListConsValW, vListConsTyW⟩
@[expose] def vStrOfListTyW : VExpr :=
  .forallE (.app (.const vNameList [.zero]) (.const vNameChar [])) (.const vNameString [])
@[expose] def vStrOfListValW : VExpr :=
  .lam (.app (.const vNameList [.zero]) (.const vNameChar []))
    (.app (.const vNameStringMk []) (.const vNameNatZero []))
@[expose] def vStrOfListDfW : VDefEq :=
  ⟨0, .const vNameStringOfList [], vStrOfListValW, vStrOfListTyW⟩
@[expose] def envStr1 : Spec.VEnv :=
  (envKissat6.addConstRaw vNameChar ⟨0, vCharTyW⟩).addDefEq vCharDfW
@[expose] def budStr1 : VBudget := budAddDefn budKissat6 vNameChar vCharDfW (fun _ => True)
@[expose] def envStr2 : Spec.VEnv :=
  (envStr1.addConstRaw vNameCharOfNat ⟨0, vCharOfNatTyW⟩).addDefEq vCharOfNatDfW
@[expose] def budStr2 : VBudget := budAddDefn budStr1 vNameCharOfNat vCharOfNatDfW (fun _ => True)
@[expose] def envStr3 : Spec.VEnv :=
  (envStr2.addConstRaw vNameList ⟨1, vListTyW⟩).addDefEq vListDfW
@[expose] def budStr3 : VBudget := budAddDefn budStr2 vNameList vListDfW (fun us => us = [0])
@[expose] def envStr4 : Spec.VEnv :=
  (envStr3.addConstRaw vNameListNil ⟨1, vListNilTyW⟩).addDefEq vListNilDfW
@[expose] def budStr4 : VBudget := budAddDefn budStr3 vNameListNil vListNilDfW (fun us => us = [0])
@[expose] def envStr5 : Spec.VEnv :=
  (envStr4.addConstRaw vNameListCons ⟨1, vListConsTyW⟩).addDefEq vListConsDfW
@[expose] def budStr5 : VBudget :=
  budAddDefn budStr4 vNameListCons vListConsDfW (fun us => us = [0])
@[expose] def envStr6 : Spec.VEnv :=
  (envStr5.addConstRaw vNameStringOfList ⟨0, vStrOfListTyW⟩).addDefEq vStrOfListDfW
@[expose] def budStr6 : VBudget :=
  budAddDefn budStr5 vNameStringOfList vStrOfListDfW (fun _ => True)

/-- Symbolic 4-index Prop K-target inductive `NativeBinWp` parameterized by raw `symBs`,
`b0Nat`, `b1Nat`, `workCap` (uses `trStrLit symBs` matching `kwPinWpCtorType`!). -/
@[expose] def vWpDeclStrLit (symBs : List UInt8) (b0Nat b1Nat workCap : Nat) : VInductDecl :=
  { uvars := 0
  , params := []
  , level := .zero
  , largeElim := true
  , isK := true
  , types :=
      [ { name := vNameNativeBinWp
        , indices := [.const vNameString [], .const vNameByteArray [],
                      .const vNameByteArray [], .const vNameUInt64W []]
        , ctors :=
            [ { name := vNameNativeBinWpCtor
              , fields := []
              , fieldSorts := []
              , indices := [trStrLit symBs, vBAExpr b0Nat, vBAExpr b1Nat,
                  trNatLit workCap] } ] } ] }

@[expose] def vBvSolveStrTy (symBs : List UInt8) : VExpr :=
  .forallE (.const vNameByteArray [])
    (.forallE (.const vNameByteArray [])
      (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp [])
          [trStrLit symBs, .bvar 2, .bvar 1, .bvar 0])
          (.const vNameUInt64W []))))

@[expose] def vBvSolveStrVal (symBs : List UInt8) : VExpr :=
  .lam (.const vNameByteArray [])
    (.lam (.const vNameByteArray [])
      (.lam (.const vNameUInt64W [])
        (.lam (VExpr.apps (.const vNameNativeBinWp [])
          [trStrLit symBs, .bvar 2, .bvar 1, .bvar 0])
          (VExpr.apps (.const vNameEvalNativeBinRc [])
            [trStrLit symBs, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))

@[expose] def vBvSolveStrDf (symBs : List UInt8) : VDefEq :=
  ⟨0, .const vNameBvSolveRc [], vBvSolveStrVal symBs, vBvSolveStrTy symBs⟩

@[expose] def envStr7Param (symBs : List UInt8) (b0Nat b1Nat workCap : Nat) : Spec.VEnv :=
  (vWpDeclStrLit symBs b0Nat b1Nat workCap).addInduct envStr6

@[expose] def budStr7Param (symBs : List UInt8) (b0Nat b1Nat workCap : Nat) : VBudget :=
  addInductBudget (InBound := InBound7) budStr6 (vWpDeclStrLit symBs b0Nat b1Nat workCap)
    (fun _ => True)

@[expose] def envStr8Param (symBs : List UInt8) (b0Nat b1Nat workCap stubRet : Nat) : Spec.VEnv :=
  ((envStr7Param symBs b0Nat b1Nat workCap).addConstRaw vNameEvalNativeBinRc
    ⟨0, vEvalBinTy⟩).addDefEq (vEvalBinDf stubRet)

@[expose] def budStr8Param (symBs : List UInt8) (b0Nat b1Nat workCap stubRet : Nat) : VBudget :=
  budAddDefn (budStr7Param symBs b0Nat b1Nat workCap) vNameEvalNativeBinRc (vEvalBinDf stubRet)
    (fun _ => True)

@[expose] def envStr9Param (symBs : List UInt8) (b0Nat b1Nat workCap stubRet : Nat) : Spec.VEnv :=
  ((envStr8Param symBs b0Nat b1Nat workCap stubRet).addConstRaw vNameBvSolveRc
    ⟨0, vBvSolveStrTy symBs⟩).addDefEq (vBvSolveStrDf symBs)

@[expose] def budStr9Param (symBs : List UInt8) (b0Nat b1Nat workCap stubRet : Nat) : VBudget :=
  budAddDefn (budStr8Param symBs b0Nat b1Nat workCap stubRet) vNameBvSolveRc (vBvSolveStrDf symBs)
    (fun _ => True)

/-- Concrete 15-declaration `Spec.VEnv` passing ALL `12` pins of `mv_kissat_cic` (`8192, 20`)
with raw `trStrLit "bv_solve_bytes_buf"`! -/
@[expose] def envKissatStrLit : Spec.VEnv :=
  envStr9Param "bv_solve_bytes_buf".toUTF8.data.toList
    kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20

/-- Concrete headroom-7 `VBudget` for `envKissatStrLit`. -/
@[expose] def budKissatStrLit : VBudget :=
  budStr9Param "bv_solve_bytes_buf".toUTF8.data.toList
    kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20

/-- Normalize `lkenvKissat6` entries (`Nat.succ`/`String.mk`/`ByteArray.mk` binder `"x"` → `"a"`,
and `UInt64` `hints`/`all`) so `lkenvKissatStrLit` matches `kwPinSpecs` literally. -/
@[expose] def we_renameCtor1XtoA : LkName × LkConstInfo → LkName × LkConstInfo
  | (nm, .ctorInfo cv) =>
    match cv.numFields, cv.toConstantVal.type with
    | 1, .forallE _ dom body bi =>
      (nm, .ctorInfo { cv with toConstantVal := { cv.toConstantVal with
        type := .forallE (lkStrName1 "a") dom body bi } })
    | _, _ => (nm, .ctorInfo cv)
  | (nm, .defnInfo dv) =>
    (nm, .defnInfo { dv with hints := .regularHint 1#32, all := [] })
  | p => p

/-- Exact `LkEnv` counterpart of `envKissatStrLit` (contains all 6 `String`-literal prelude defs +
`lkenvKissat6` + exact `NativeBinWp`, `NativeBinWp.mk_bv_unsat`, `NativeBinWp.rec`,
`evalNativeBinRc`, `bvSolveRc` matching `kwPinSpecs kissatWorkCap8K 20`!). -/
@[expose] def lkenvKissatStrLit : LkEnv :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  let eStr := LkExpr.const (lkStrName1 "String") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eCh := LkExpr.const (lkStrName1 "Char") []
  let eWp := LkExpr.const (lkStrName1 "NativeBinWp") []
  let eSym := LkExpr.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)
  let uP := LkLevel.param (lkStrName1 "u")
  let eListU := LkExpr.const (lkStrName1 "List") [uP]
  let eList0 := LkExpr.const (lkStrName1 "List") [.zero]
  let eWp4 := LkExpr.app (.app (.app (.app eWp (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let eWp3 := LkExpr.app (.app (.app (.app eWp eSym) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let eEvBody := LkExpr.app (.app (.app (.app (.app (.const (lkStrName1 "evalNativeBinRc") [])
    eSym) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let eMotTy := LkExpr.forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
    (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64
      (.forallE (lkStrName1 "h") eWp4 (.sort uP) .default) .default) .default) .default) .default
  let eMinTy := LkExpr.app (.app (.app (.app (.app (.bvar 0) eSym)
    (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatUnsatProgNat))))
    (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatFuelNat))))
    (.lit (.natVal kissatWorkCap8K))) (.const (lkStrName2 "NativeBinWp" "mk_bv_unsat") [])
  let eRecTy := LkExpr.forallE (lkStrName1 "m") eMotTy (.forallE (lkStrName1 "c") eMinTy
    (.forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
      (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64
        (.forallE (lkStrName1 "h") eWp4
          (.app (.app (.app (.app (.app (.bvar 6) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))
            (.bvar 0)) .default) .default) .default) .default) .default) .default) .default
  { constants :=
    [ (lkStrName1 "bvSolveRc", .defnInfo
        { toConstantVal :=
            { name := lkStrName1 "bvSolveRc", levelParams := []
            , type := .forallE (lkStrName1 "b0") eBA (.forallE (lkStrName1 "b1") eBA
                (.forallE (lkStrName1 "w") eU64 (.forallE (lkStrName1 "h") eWp3 eU64 .default)
                  .default) .default) .default }
        , value := .lam (lkStrName1 "b0") eBA (.lam (lkStrName1 "b1") eBA
            (.lam (lkStrName1 "w") eU64 (.lam (lkStrName1 "h") eWp3 eEvBody .default)
              .default) .default) .default
        , hints := .regularHint 3#32, safety := .safeDef, all := [] })
    , (lkStrName1 "evalNativeBinRc", .defnInfo
        { toConstantVal :=
            { name := lkStrName1 "evalNativeBinRc", levelParams := [], type := kwPinEvalNbType }
        , value := kwPinEvalNbVal 20, hints := .regularHint 2#32, safety := .safeDef, all := [] })
    , (lkStrName2 "NativeBinWp" "rec", .recInfo
        { toConstantVal :=
            { name := lkStrName2 "NativeBinWp" "rec", levelParams := [lkStrName1 "u"]
            , type := eRecTy }
        , all := [lkStrName1 "NativeBinWp"], numParams := 0, numIndices := 4, numMotives := 1
        , numMinors := 1, rules := [], k := true, isUnsafe := false })
    , (lkStrName2 "NativeBinWp" "mk_bv_unsat", .ctorInfo
        { toConstantVal :=
            { name := lkStrName2 "NativeBinWp" "mk_bv_unsat", levelParams := []
            , type := kwPinWpCtorType kissatWorkCap8K }
        , induct := lkStrName1 "NativeBinWp", cidx := 0, numParams := 0, numFields := 0
        , isUnsafe := false })
    , (lkStrName1 "NativeBinWp", .inductInfo
        { toConstantVal :=
            { name := lkStrName1 "NativeBinWp", levelParams := []
            , type := .forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
                (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64 (.sort .zero)
                  .default) .default) .default) .default }
        , numParams := 0, numIndices := 4, all := [lkStrName1 "NativeBinWp"]
        , ctors := [lkStrName2 "NativeBinWp" "mk_bv_unsat"]
        , numNested := 0, isRec := false, isUnsafe := false, isReflexive := false })
    , (lkStrName2 "String" "ofList", .defnInfo
        { toConstantVal :=
            { name := lkStrName2 "String" "ofList", levelParams := []
            , type := .forallE (lkStrName1 "a") (.app eList0 eCh) eStr .default }
        , value := .lam (lkStrName1 "a") (.app eList0 eCh)
            (.app (.const (lkStrName2 "String" "mk") []) (.const (lkStrName2 "Nat" "zero") []))
            .default
        , hints := .regularHint 1#32, safety := .safeDef, all := [] })
    , (lkStrName2 "List" "cons", .defnInfo
        { toConstantVal :=
            { name := lkStrName2 "List" "cons", levelParams := [lkStrName1 "u"]
            , type := .forallE (lkStrName1 "α") (.sort (.succ uP))
                (.forallE (lkStrName1 "a") (.bvar 0)
                  (.forallE (lkStrName1 "b") (.app eListU (.bvar 1))
                    (.app eListU (.bvar 2)) .default) .default) .default }
        , value := .lam (lkStrName1 "α") (.sort (.succ uP))
            (.lam (lkStrName1 "a") (.bvar 0)
              (.lam (lkStrName1 "b") (.app eListU (.bvar 1)) (.bvar 0) .default) .default) .default
        , hints := .regularHint 1#32, safety := .safeDef, all := [] })
    , (lkStrName2 "List" "nil", .defnInfo
        { toConstantVal :=
            { name := lkStrName2 "List" "nil", levelParams := [lkStrName1 "u"]
            , type := .forallE (lkStrName1 "α") (.sort (.succ uP))
                (.app eListU (.bvar 0)) .default }
        , value := .lam (lkStrName1 "α") (.sort (.succ uP))
            (.lam (lkStrName1 "a") (.bvar 0) (.bvar 0) .default) .default
        , hints := .regularHint 1#32, safety := .safeDef, all := [] })
    , (lkStrName1 "List", .defnInfo
        { toConstantVal :=
            { name := lkStrName1 "List", levelParams := [lkStrName1 "u"]
            , type := .forallE (lkStrName1 "α") (.sort (.succ uP)) (.sort (.succ uP)) .default }
        , value := .lam (lkStrName1 "α") (.sort (.succ uP))
            (.forallE (lkStrName1 "a") (.bvar 0) (.bvar 1) .default) .default
        , hints := .regularHint 1#32, safety := .safeDef, all := [] })
    , (lkStrName2 "Char" "ofNat", .defnInfo
        { toConstantVal :=
            { name := lkStrName2 "Char" "ofNat", levelParams := []
            , type := .forallE (lkStrName1 "a") eNat eCh .default }
        , value := .lam (lkStrName1 "a") eNat (.bvar 0) .default
        , hints := .regularHint 1#32, safety := .safeDef, all := [] })
    , (lkStrName1 "Char", .defnInfo
        { toConstantVal :=
            { name := lkStrName1 "Char", levelParams := [], type := .sort (.succ .zero) }
        , value := eNat, hints := .regularHint 1#32, safety := .safeDef, all := [] })
    ] ++ lkenvKissat6.constants.map we_renameCtor1XtoA
  , quotInit := false }

end

/-! ## 2. Private Symbolic Helpers for `trStrLit` and `envStr1..9` -/

private theorem we_vName_ne_root {a b : VName} {ra rb : String}
    (ha : vNameRoot a = some ra.toUTF8.toList) (hb : vNameRoot b = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : a ≠ b :=
  fun heq => hne (String.toUTF8_toList_inj (Option.some.inj (ha.symm.trans (heq ▸ hb))))

private theorem we_not_mem_decl_of_root {nm : VName} {r1 r2 : String} {ns : List VName}
    (h1 : vNameRoot nm = some r1.toUTF8.toList)
    (h2 : ∀ x ∈ ns, vNameRoot x = some r2.toUTF8.toList) (hne : r1 ≠ r2) : nm ∉ ns :=
  fun hm => we_vName_ne_root h1 (h2 nm hm) hne rfl

private theorem we_isDefEqB_mono_inBound {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {e1 e2 T : VExpr}
    (h : IsDefEqB IB1 bud env U v Γ e1 e2 T) : IsDefEqB IB2 bud env U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq (hIB _ hB)
  | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hB _ _ ih1 ih2 => exact .lamDF (hIB _ hB) ih1 ih2
  | forallEDF hB1 hB2 _ _ ih1 ih2 => exact .forallEDF (hIB _ hB1) (hIB _ hB2) ih1 ih2
  | defeq hB _ _ ih1 ih2 => exact .defeq (hIB _ hB) ih1 ih2
  | beta hB _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hB) ih1 ih2 ih3
  | eta hB _ _ ih1 ih2 => exact .eta (hIB _ hB) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw hok

private theorem we_trStrLit_liftN (bs : List UInt8) (n c : Nat) :
    (trStrLit bs).liftN n c = trStrLit bs :=
  VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le c) (trStrLit_wf 0 0 bs).2)

private theorem we_trStrLit_inst (bs : List UInt8) (a : VExpr) (k : Nat) :
    (trStrLit bs).inst a k = trStrLit bs := by
  unfold trStrLit
  dsimp only
  simp only [VExpr.inst]
  congr 1
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.inst, trNatLit_inst, ih]

private theorem we_trStrLit_instL (bs : List UInt8) (ls : List VLevel) :
    (trStrLit bs).instL ls = trStrLit bs := by
  unfold trStrLit
  dsimp only
  simp only [VExpr.instL, List.map_nil]
  congr 1
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.instL, VLevel.inst, trNatLit_instL, ih]

private theorem we_trStrLit_hasConst {p : VName → Bool}
    (hZ : p vNameNatZero = false) (hS : p vNameNatSucc = false)
    (hCh : p vNameChar = false) (hOfN : p vNameCharOfNat = false)
    (hNil : p vNameListNil = false) (hCons : p vNameListCons = false)
    (hOfL : p vNameStringOfList = false) (bs : List UInt8) :
    (trStrLit bs).hasConst p = false := by
  unfold trStrLit
  dsimp only
  simp only [VExpr.hasConst, hOfL, Bool.false_or]
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => simp [VExpr.hasConst, hNil, hCh]
  | cons cp rest ih => simp [VExpr.hasConst, hCons, hCh, hOfN, trNatLit_hasConst hZ hS, ih]

private theorem we_trStrLit_levelWFBool (U : Nat) (bs : List UInt8) :
    (trStrLit bs).levelWFBool U = true := by
  unfold trStrLit
  dsimp only
  simp only [VExpr.levelWFBool, List.all_nil, Bool.true_and]
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih =>
    simp [VExpr.levelWFBool, VLevel.wfBool, trNatLit_levelWFBool, ih]

private theorem we_trStrLit_closedNBool (n : Nat) (bs : List UInt8) :
    (trStrLit bs).closedNBool n = true := by
  unfold trStrLit
  dsimp only
  simp only [VExpr.closedNBool, Bool.true_and]
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.closedNBool, trNatLit_closedNBool, ih]

private theorem we_trNatLit_hasType_gen {env : Spec.VEnv} {U : Nat} {Γ : List VExpr}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩) :
    ∀ n : Nat, env.HasType U Γ (trNatLit n) (.const vNameNat [])
  | 0 => .constDF hZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  | n + 1 => by
    have hS' : env.HasType U Γ vNatSucc (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
    simpa [Spec.VEnv.HasType, trNatLit, VExpr.inst] using
      Spec.VEnv.IsDefEq.appDF hS' (we_trNatLit_hasType_gen hZ hS n)

private theorem we_trNatLit_hasTypeB_gen {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokZ : bud.okConst vNameNatZero []) (hokS : bud.okConst vNameNatSucc []) :
    ∀ n : Nat, HasTypeB InBound bud env U v Γ (trNatLit n) (.const vNameNat [])
  | 0 => .constDF hZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  | n + 1 => by
    have hS' : HasTypeB InBound bud env U v Γ vNatSucc
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
    simpa [HasTypeB, trNatLit, VExpr.inst] using
      IsDefEqB.appDF hS' (we_trNatLit_hasTypeB_gen hZ hS hokZ hokS n)

private theorem we_trStrLit_hasType_gen {env : Spec.VEnv} {U : Nat} {Γ : List VExpr}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hCh : env.constants vNameChar = some ⟨0, vCharTyW⟩)
    (hOfN : env.constants vNameCharOfNat = some ⟨0, vCharOfNatTyW⟩)
    (hNil : env.constants vNameListNil = some ⟨1, vListNilTyW⟩)
    (hCons : env.constants vNameListCons = some ⟨1, vListConsTyW⟩)
    (hOfL : env.constants vNameStringOfList = some ⟨0, vStrOfListTyW⟩)
    (bs : List UInt8) :
    env.HasType U Γ (trStrLit bs) (.const vNameString []) := by
  have hwf0 : ∀ l ∈ ([VLevel.zero] : List VLevel), l.WF U := fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial
  have hChT : env.HasType U Γ (.const vNameChar []) (.sort (.succ .zero)) :=
    .constDF hCh rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hOfNT : env.HasType U Γ (.const vNameCharOfNat [])
      (.forallE (.const vNameNat []) (.const vNameChar [])) :=
    .constDF hOfN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hNilC : env.HasType U Γ (.app (.const vNameListNil [.zero]) (.const vNameChar []))
      (.app (.const vNameList [.zero]) (.const vNameChar [])) := by
    have h0 : env.HasType U Γ (.const vNameListNil [.zero])
        (.forallE (.sort (.succ .zero)) (.app (.const vNameList [.zero]) (.bvar 0))) := by
      simpa [Spec.VEnv.HasType, vListNilTyW, VExpr.instL, VLevel.inst] using
        Spec.VEnv.IsDefEq.constDF (U := U) (Γ := Γ) (ls1 := [.zero]) (ls2 := [.zero])
          hNil rfl rfl hwf0 hwf0 (VLevel.listEquiv_refl _)
    simpa [Spec.VEnv.HasType, VExpr.inst, VExpr.liftN] using Spec.VEnv.IsDefEq.appDF h0 hChT
  have hConsC : env.HasType U Γ (.app (.const vNameListCons [.zero]) (.const vNameChar []))
      (.forallE (.const vNameChar [])
        (.forallE (.app (.const vNameList [.zero]) (.const vNameChar []))
          (.app (.const vNameList [.zero]) (.const vNameChar [])))) := by
    have h0 : env.HasType U Γ (.const vNameListCons [.zero])
        (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
          (.forallE (.app (.const vNameList [.zero]) (.bvar 1))
            (.app (.const vNameList [.zero]) (.bvar 2))))) := by
      simpa [Spec.VEnv.HasType, vListConsTyW, VExpr.instL, VLevel.inst] using
        Spec.VEnv.IsDefEq.constDF (U := U) (Γ := Γ) (ls1 := [.zero]) (ls2 := [.zero])
          hCons rfl rfl hwf0 hwf0 (VLevel.listEquiv_refl _)
    simpa [Spec.VEnv.HasType, VExpr.inst, VExpr.liftN] using Spec.VEnv.IsDefEq.appDF h0 hChT
  have hListT : ∀ cps : List Nat, env.HasType U Γ
        (cps.foldr (fun cp acc => .app (.app (.app (.const vNameListCons [.zero])
          (.const vNameChar [])) (.app (.const vNameCharOfNat []) (trNatLit cp))) acc)
          (.app (.const vNameListNil [.zero]) (.const vNameChar [])))
        (.app (.const vNameList [.zero]) (.const vNameChar [])) := fun cps => by
    induction cps with
    | nil => exact hNilC
    | cons cp rest ih =>
      have h1 := Spec.VEnv.IsDefEq.appDF hConsC
        (by simpa [Spec.VEnv.HasType, VExpr.inst] using
          Spec.VEnv.IsDefEq.appDF hOfNT (we_trNatLit_hasType_gen hZ hS cp))
      simp only [VExpr.inst] at h1
      simpa [Spec.VEnv.HasType, VExpr.inst] using Spec.VEnv.IsDefEq.appDF h1 ih
  have hOfLT : env.HasType U Γ (.const vNameStringOfList []) vStrOfListTyW :=
    .constDF hOfL rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  unfold trStrLit
  simpa [Spec.VEnv.HasType, vStrOfListTyW, VExpr.inst] using
    Spec.VEnv.IsDefEq.appDF hOfLT (hListT (lkUtf8CodePoints bs))

private theorem we_trStrLit_hasTypeB_gen {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hCh : env.constants vNameChar = some ⟨0, vCharTyW⟩)
    (hOfN : env.constants vNameCharOfNat = some ⟨0, vCharOfNatTyW⟩)
    (hNil : env.constants vNameListNil = some ⟨1, vListNilTyW⟩)
    (hCons : env.constants vNameListCons = some ⟨1, vListConsTyW⟩)
    (hOfL : env.constants vNameStringOfList = some ⟨0, vStrOfListTyW⟩)
    (hokZ : bud.okConst vNameNatZero []) (hokS : bud.okConst vNameNatSucc [])
    (hokCh : bud.okConst vNameChar []) (hokOfN : bud.okConst vNameCharOfNat [])
    (hokNil : bud.okConst vNameListNil [0]) (hokCons : bud.okConst vNameListCons [0])
    (hokOfL : bud.okConst vNameStringOfList [])
    (bs : List UInt8) :
    HasTypeB InBound bud env U v Γ (trStrLit bs) (.const vNameString []) := by
  have hwf0 : ∀ l ∈ ([VLevel.zero] : List VLevel), l.WF U := fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial
  have hChT : HasTypeB InBound bud env U v Γ (.const vNameChar []) (.sort (.succ .zero)) :=
    .constDF hCh rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokCh
  have hOfNT : HasTypeB InBound bud env U v Γ (.const vNameCharOfNat [])
      (.forallE (.const vNameNat []) (.const vNameChar [])) :=
    .constDF hOfN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokOfN
  have hNilC : HasTypeB InBound bud env U v Γ
      (.app (.const vNameListNil [.zero]) (.const vNameChar []))
      (.app (.const vNameList [.zero]) (.const vNameChar [])) := by
    have h0 : HasTypeB InBound bud env U v Γ (.const vNameListNil [.zero])
        (.forallE (.sort (.succ .zero)) (.app (.const vNameList [.zero]) (.bvar 0))) := by
      simpa [HasTypeB, vListNilTyW, VExpr.instL, VLevel.inst] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ)
          (ls1 := [.zero]) (ls2 := [.zero]) hNil rfl rfl hwf0 hwf0 (VLevel.listEquiv_refl _) hokNil
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF h0 hChT
  have hConsC : HasTypeB InBound bud env U v Γ
      (.app (.const vNameListCons [.zero]) (.const vNameChar []))
      (.forallE (.const vNameChar [])
        (.forallE (.app (.const vNameList [.zero]) (.const vNameChar []))
          (.app (.const vNameList [.zero]) (.const vNameChar [])))) := by
    have h0 : HasTypeB InBound bud env U v Γ (.const vNameListCons [.zero])
        (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
          (.forallE (.app (.const vNameList [.zero]) (.bvar 1))
            (.app (.const vNameList [.zero]) (.bvar 2))))) := by
      simpa [HasTypeB, vListConsTyW, VExpr.instL, VLevel.inst] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ)
          (ls1 := [.zero]) (ls2 := [.zero]) hCons rfl rfl hwf0 hwf0 (VLevel.listEquiv_refl _)
          hokCons
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF h0 hChT
  have hListT : ∀ cps : List Nat, HasTypeB InBound bud env U v Γ
        (cps.foldr (fun cp acc => .app (.app (.app (.const vNameListCons [.zero])
          (.const vNameChar [])) (.app (.const vNameCharOfNat []) (trNatLit cp))) acc)
          (.app (.const vNameListNil [.zero]) (.const vNameChar [])))
        (.app (.const vNameList [.zero]) (.const vNameChar [])) := fun cps => by
    induction cps with
    | nil => exact hNilC
    | cons cp rest ih =>
      have h1 := IsDefEqB.appDF hConsC
        (by simpa [HasTypeB, VExpr.inst] using
          IsDefEqB.appDF hOfNT (we_trNatLit_hasTypeB_gen hZ hS hokZ hokS cp))
      simp only [VExpr.inst] at h1
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h1 ih
  have hOfLT : HasTypeB InBound bud env U v Γ (.const vNameStringOfList []) vStrOfListTyW :=
    .constDF hOfL rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokOfL
  unfold trStrLit
  simpa [HasTypeB, vStrOfListTyW, VExpr.inst] using
    IsDefEqB.appDF hOfLT (hListT (lkUtf8CodePoints bs))

private theorem we_envKissat6_fresh_strOfList : envKissat6.constants vNameStringOfList = none := by
  have h1 : vNameStringOfList ≠ vNameString :=
    VName.mkStr2_ne_mkStr1 "String" "ofList" "String"
  have h2 : vNameStringOfList ≠ vNameStringMk := VName.mkStr2_ne_of_snd_ne (by decide)
  have h3 : vNameStringOfList ≠ vNameString.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  rw [envKissat6_const_eq, envKissat5_const_eq, envKissat4_const_eq, envKissat3_const_eq,
    envKissat2_const_eq, envKissat1_const_eq]
  repeat rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]
  rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
  repeat rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]

private theorem we_envStr6_wf_and_le :
    WFStd3CastB7 budStr6 budStr6 envStr6 ocKissat10 ∧
    envKissat6.LE envStr6 ∧
    (∀ c us, c ≠ vNameChar → c ≠ vNameCharOfNat → c ≠ vNameList → c ≠ vNameListNil →
      c ≠ vNameListCons → c ≠ vNameStringOfList → budKissat6.okConst c us → budStr6.okConst c us) ∧
    (∀ df us, df ≠ vCharDfW → df ≠ vCharOfNatDfW → df ≠ vListDfW → df ≠ vListNilDfW →
      df ≠ vListConsDfW → df ≠ vStrOfListDfW → budKissat6.okDefEq df us → budStr6.okDefEq df us) ∧
    (envStr6.constants vNameChar = some ⟨0, vCharTyW⟩ ∧ budStr6.okConst vNameChar [] ∧
     envStr6.constants vNameCharOfNat = some ⟨0, vCharOfNatTyW⟩ ∧
       budStr6.okConst vNameCharOfNat [] ∧
     envStr6.constants vNameList = some ⟨1, vListTyW⟩ ∧ budStr6.okConst vNameList [0] ∧
     envStr6.constants vNameListNil = some ⟨1, vListNilTyW⟩ ∧ budStr6.okConst vNameListNil [0] ∧
     envStr6.constants vNameListCons = some ⟨1, vListConsTyW⟩ ∧
       budStr6.okConst vNameListCons [0] ∧
     envStr6.constants vNameStringOfList = some ⟨0, vStrOfListTyW⟩ ∧
       budStr6.okConst vNameStringOfList []) := by
  have hK6 := envKissat6_const_lookups
  have hB6 := budKissat6_ok_lookups
  have hStepDefn : ∀ {bud : VBudget} {env : Spec.VEnv} {nm : VName} {uv : Nat} {ty val : VExpr}
      {okV : List Nat → Prop},
      WFStd3CastB7 bud bud env ocKissat10 →
      env.constants nm = none →
      RespectsStdHooks (.defn nm uv ty val) →
      ty.WF uv 0 → val.WF uv 0 →
      ty.hasConst (fun n => (env.constants n).isNone) = false →
      val.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = uv → okV us →
        HasTypeB InBound7 bud env uv (fun i => us.getD i 0) [] val ty) →
      let df : VDefEq := ⟨uv, .const nm (VLevel.params uv), val, ty⟩
      let bud' := budAddDefn bud nm df okV
      let env' := (env.addConstRaw nm ⟨uv, ty⟩).addDefEq df
      WFStd3CastB7 bud' bud' env' ocKissat10 := by
    intro bud env nm uv ty val okV hWF hfr hhk htw hvw htu hvu hty df bud' env'
    have hoc : (fun I np ni nf nrecs curIdx =>
        ocKissat10 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.defn nm uv ty val) I np ni nf nrecs curIdx) = ocKissat10 := by
      funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
    exact hoc ▸ .decl hWF (.defn hfr hhk htw hvw htu hvu rfl (fun _ _ h => h)
      (fun c us hc hok => by dsimp only [bud', budAddDefn] at hok; rwa [ite_eq_right hc] at hok)
      (fun d us hd hok => by dsimp only [bud', budAddDefn] at hok; rwa [ite_eq_right hd] at hok)
      (fun d us hd hok => by dsimp only [bud', budAddDefn] at hok; rwa [ite_eq_right hd] at hok)
      (fun us hl hok => by
        have hok' : okV us := hok.elim
          (fun h => by dsimp only [bud', budAddDefn] at h; simpa using h)
          (fun h => by dsimp only [bud', budAddDefn, df] at h; simpa using h)
        exact isDefEqB_to_castB (we_isDefEqB_mono_inBound (fun _ => inBound7_to_inBound8)
          (hty us hl hok')))
      (fun us hl hok => hty us hl (by dsimp only [bud', budAddDefn, df] at hok; simpa using hok)))
  -- Step 1: Char := Nat
  have hFr1 : envKissat6.constants vNameChar = none :=
    envKissat6_fresh_of_root (r := "Char") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hWF1 : WFStd3CastB7 budStr1 budStr1 envStr1 ocKissat10 :=
    hStepDefn wfStd3CastB7_kissat6 hFr1
      (respectsStdHooks_of_root_w (r := "Char")
        (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
      rfl (by simp [vCharValW, VExpr.hasConst, hK6.2.1])
      (fun _ _ _ => .constDF hK6.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hB6.2.1)
  have hLe01 : envKissat6.LE envStr1 := ⟨(Spec.VEnv.le_addConstRaw hFr1).1, fun _ h => Or.inl h⟩
  -- Step 2: Char.ofNat := fun (n : Nat) => n
  have hFr2 : envStr1.constants vNameCharOfNat = none := by
    have hne : vNameCharOfNat ≠ vNameChar := VName.mkStr2_ne_mkStr1 "Char" "ofNat" "Char"
    simp [envStr1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne]
    exact envKissat6_fresh_of_root (r := "Char") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hNat1 : envStr1.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := hLe01.1 _ _ hK6.2.1
  have hCh1 : envStr1.constants vNameChar = some ⟨0, .sort (.succ .zero)⟩ := by
    simp [envStr1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, vCharTyW]
  have hokNat1 : budStr1.okConst vNameNat [] := by
    dsimp only [budStr1, budAddDefn]
    rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]; exact hB6.2.1
  have hWF2 : WFStd3CastB7 budStr2 budStr2 envStr2 ocKissat10 :=
    hStepDefn hWF1 hFr2
      (respectsStdHooks_of_root_w (r := "Char")
        (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
      (by simp [vCharOfNatTyW, VExpr.hasConst, hNat1, hCh1])
      (by simp [vCharOfNatValW, VExpr.hasConst, hNat1])
      (fun us _ _ => by
        have hB1 : InBound7 ((VLevel.succ .zero).eval (fun i => us.getD i 0)) := by
          simp [VLevel.eval, InBound7]
        have hChEq : IsDefEqB InBound7 budStr1 envStr1 0 (fun i => us.getD i 0)
            [.const vNameNat []] (.const vNameChar []) (.const vNameNat []) (.sort (.succ .zero)) :=
          by simpa [vCharDfW, vCharValW, vCharTyW, VExpr.instL, VLevel.inst] using
            IsDefEqB.extra (InBound := InBound7) (bud := budStr1) (env := envStr1) (U := 0)
              (v := fun i => us.getD i 0) (Γ := [.const vNameNat []]) (ls := [])
              (Or.inr rfl) rfl (fun _ h => nomatch h) (by simp [budStr1, budAddDefn])
        exact .lamDF hB1 (.constDF hNat1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
          .nil hokNat1) (.defeq hB1 (.symm hChEq) (.bvar .zero)))
  have hLe12 : envStr1.LE envStr2 := ⟨(Spec.VEnv.le_addConstRaw hFr2).1, fun _ h => Or.inl h⟩
  -- Step 3: List.{u} := fun α => α → α
  have hFr3 : envStr2.constants vNameList = none := by
    simp [envStr2, envStr1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
      we_vName_ne_root (a := vNameList) (b := vNameCharOfNat) rfl rfl (by decide),
      we_vName_ne_root (a := vNameList) (b := vNameChar) rfl rfl (by decide)]
    exact envKissat6_fresh_of_root (r := "List") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hWF3 : WFStd3CastB7 budStr3 budStr3 envStr3 ocKissat10 :=
    hStepDefn hWF2 hFr3
      (respectsStdHooks_of_root_w (r := "List")
        (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
      rfl rfl
      (fun us _ hus => by
        subst hus
        have hB2 : InBound7 ((VLevel.succ (.succ (.param 0))).eval (fun i => [0].getD i 0)) := by
          simp [VLevel.eval, InBound7]
        have hB1 : InBound7 ((VLevel.succ (.param 0)).eval (fun i => [0].getD i 0)) := by
          simp [VLevel.eval, InBound7]
        have hS1 : HasTypeB InBound7 budStr2 envStr2 1 (fun i => [0].getD i 0) []
            (.sort (.succ (.param 0))) (.sort (.succ (.succ (.param 0)))) :=
          .sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) hB2
        have hBody : HasTypeB InBound7 budStr2 envStr2 1 (fun i => [0].getD i 0)
            [.sort (.succ (.param 0))] (.forallE (.bvar 0) (.bvar 1))
            (.sort (.succ (.param 0))) := by
          have hA : HasTypeB InBound7 budStr2 envStr2 1 (fun i => [0].getD i 0)
              [.sort (.succ (.param 0))] (.bvar 0) (.sort (.succ (.param 0))) := .bvar .zero
          have hB : HasTypeB InBound7 budStr2 envStr2 1 (fun i => [0].getD i 0)
              [.bvar 0, .sort (.succ (.param 0))] (.bvar 1) (.sort (.succ (.param 0))) :=
            .bvar (.succ .zero)
          have hf := IsDefEqB.forallEDF hB1 hB1 hA hB
          have hImax : VLevel.Equiv (.imax (.succ (.param 0)) (.succ (.param 0)))
              (.succ (.param 0)) := fun w => by simp [VLevel.eval]
          exact .defeq (u := .succ (.imax (.succ (.param 0)) (.succ (.param 0))))
            (by simp [VLevel.eval, InBound7])
            (IsDefEqB.sortDF (l1 := .imax (.succ (.param 0)) (.succ (.param 0)))
              (l2 := .succ (.param 0)) ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩ Nat.zero_lt_one hImax
              (by simp [VLevel.eval, InBound7])) hf
        exact .lamDF hB2 hS1 hBody)
  have hLe23 : envStr2.LE envStr3 := ⟨(Spec.VEnv.le_addConstRaw hFr3).1, fun _ h => Or.inl h⟩
  -- Step 4: List.nil.{u} := fun α (x : α) => x
  have hFr4 : envStr3.constants vNameListNil = none := by
    have hneL : vNameListNil ≠ vNameList := VName.mkStr2_ne_mkStr1 "List" "nil" "List"
    simp [envStr3, envStr2, envStr1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hneL,
      we_vName_ne_root (a := vNameListNil) (b := vNameCharOfNat) rfl rfl (by decide),
      we_vName_ne_root (a := vNameListNil) (b := vNameChar) rfl rfl (by decide)]
    exact envKissat6_fresh_of_root (r := "List") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hList3 : envStr3.constants vNameList = some ⟨1, vListTyW⟩ := by
    simp [envStr3, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hWF4 : WFStd3CastB7 budStr4 budStr4 envStr4 ocKissat10 :=
    hStepDefn hWF3 hFr4
      (respectsStdHooks_of_root_w (r := "List")
        (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
      (by simp [vListNilTyW, VExpr.hasConst, hList3]) rfl
      (fun us _ hus => by
        subst hus
        have hB2 : InBound7 ((VLevel.succ (.succ (.param 0))).eval (fun i => [0].getD i 0)) := by
          simp [VLevel.eval, InBound7]
        have hB1 : InBound7 ((VLevel.succ (.param 0)).eval (fun i => [0].getD i 0)) := by
          simp [VLevel.eval, InBound7]
        have hS1 : HasTypeB InBound7 budStr3 envStr3 1 (fun i => [0].getD i 0) []
            (.sort (.succ (.param 0))) (.sort (.succ (.succ (.param 0)))) :=
          .sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) hB2
        have hId : HasTypeB InBound7 budStr3 envStr3 1 (fun i => [0].getD i 0)
            [.sort (.succ (.param 0))] (.lam (.bvar 0) (.bvar 0))
            (.forallE (.bvar 0) (.bvar 1)) :=
          .lamDF hB1 (.bvar .zero) (.bvar .zero)
        have hListDelta : IsDefEqB InBound7 budStr3 envStr3 1 (fun i => [0].getD i 0)
            [.sort (.succ (.param 0))] (.const vNameList [.param 0]) vListValW vListTyW := by
          simpa [vListDfW, vListValW, vListTyW, VExpr.instL, VLevel.inst] using
            IsDefEqB.extra (InBound := InBound7) (bud := budStr3) (env := envStr3) (U := 1)
              (v := fun i => [0].getD i 0) (Γ := [.sort (.succ (.param 0))]) (ls := [.param 0])
              (Or.inr rfl) rfl (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
              (by simp [budStr3, budAddDefn, VLevel.eval])
        have hAppD : IsDefEqB InBound7 budStr3 envStr3 1 (fun i => [0].getD i 0)
            [.sort (.succ (.param 0))] (.app (.const vNameList [.param 0]) (.bvar 0))
            (.app vListValW (.bvar 0)) (.sort (.succ (.param 0))) := by
          simpa [VExpr.inst] using IsDefEqB.appDF hListDelta (.bvar .zero)
        have hBeta : IsDefEqB InBound7 budStr3 envStr3 1 (fun i => [0].getD i 0)
            [.sort (.succ (.param 0))] (.app vListValW (.bvar 0))
            (.forallE (.bvar 0) (.bvar 1)) (.sort (.succ (.param 0))) := by
          have hS1' : HasTypeB InBound7 budStr3 envStr3 1 (fun i => [0].getD i 0)
              [.sort (.succ (.param 0))] (.sort (.succ (.param 0)))
              (.sort (.succ (.succ (.param 0)))) :=
            .sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) hB2
          have hBdy : HasTypeB InBound7 budStr3 envStr3 1 (fun i => [0].getD i 0)
              [.sort (.succ (.param 0)), .sort (.succ (.param 0))]
              (.forallE (.bvar 0) (.bvar 1)) (.sort (.succ (.param 0))) := by
            have hA1 : HasTypeB InBound7 budStr3 envStr3 1 (fun i => [0].getD i 0)
                [.sort (.succ (.param 0)), .sort (.succ (.param 0))] (.bvar 0)
                (.sort (.succ (.param 0))) := .bvar .zero
            have hB1' : HasTypeB InBound7 budStr3 envStr3 1 (fun i => [0].getD i 0)
                [.bvar 0, .sort (.succ (.param 0)), .sort (.succ (.param 0))] (.bvar 1)
                (.sort (.succ (.param 0))) := .bvar (.succ .zero)
            have hf := IsDefEqB.forallEDF hB1 hB1 hA1 hB1'
            have hImax : VLevel.Equiv (.imax (.succ (.param 0)) (.succ (.param 0)))
                (.succ (.param 0)) := fun w => by simp [VLevel.eval]
            exact .defeq (u := .succ (.imax (.succ (.param 0)) (.succ (.param 0))))
              (by simp [VLevel.eval, InBound7])
              (IsDefEqB.sortDF (l1 := .imax (.succ (.param 0)) (.succ (.param 0)))
                (l2 := .succ (.param 0)) ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩ Nat.zero_lt_one hImax
                (by simp [VLevel.eval, InBound7])) hf
          have hb := IsDefEqB.beta hB2 hS1' hBdy (.bvar .zero)
          simpa [vListValW, VExpr.inst, VExpr.liftN] using hb
        exact .lamDF hB2 hS1 (.defeq hB1 (.symm (.trans hAppD hBeta)) hId))
  have hLe34 : envStr3.LE envStr4 := ⟨(Spec.VEnv.le_addConstRaw hFr4).1, fun _ h => Or.inl h⟩
  -- Step 5: List.cons.{u} := fun α (_ : α) (xs : List α) => xs
  have hFr5 : envStr4.constants vNameListCons = none := by
    have hneN : vNameListCons ≠ vNameListNil := VName.mkStr2_ne_of_snd_ne (by decide)
    have hneL : vNameListCons ≠ vNameList := VName.mkStr2_ne_mkStr1 "List" "cons" "List"
    simp [envStr4, envStr3, envStr2, envStr1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hneN,
      hneL, we_vName_ne_root (a := vNameListCons) (b := vNameCharOfNat) rfl rfl (by decide),
      we_vName_ne_root (a := vNameListCons) (b := vNameChar) rfl rfl (by decide)]
    exact envKissat6_fresh_of_root (r := "List") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hList4 : envStr4.constants vNameList = some ⟨1, vListTyW⟩ := hLe34.1 _ _ hList3
  have hokList4 : budStr4.okConst vNameList [0] := by
    dsimp only [budStr4, budStr3, budAddDefn]
    have hne : vNameList ≠ vNameListNil := VName.mkStr1_ne_mkStr2 "List" "List" "nil"
    rw [ite_eq_right hne]
    simp
  have hWF5 : WFStd3CastB7 budStr5 budStr5 envStr5 ocKissat10 :=
    hStepDefn hWF4 hFr5
      (respectsStdHooks_of_root_w (r := "List")
        (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
      (by simp [vListConsTyW, VExpr.hasConst, hList4])
      (by simp [vListConsValW, VExpr.hasConst, hList4])
      (fun us _ hus => by
        subst hus
        have hB2 : InBound7 ((VLevel.succ (.succ (.param 0))).eval (fun i => [0].getD i 0)) := by
          simp [VLevel.eval, InBound7]
        have hB1 : InBound7 ((VLevel.succ (.param 0)).eval (fun i => [0].getD i 0)) := by
          simp [VLevel.eval, InBound7]
        have hS1 : HasTypeB InBound7 budStr4 envStr4 1 (fun i => [0].getD i 0) []
            (.sort (.succ (.param 0))) (.sort (.succ (.succ (.param 0)))) :=
          .sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) hB2
        have hListApp : HasTypeB InBound7 budStr4 envStr4 1 (fun i => [0].getD i 0)
            [.bvar 0, .sort (.succ (.param 0))]
            (.app (.const vNameList [.param 0]) (.bvar 1)) (.sort (.succ (.param 0))) := by
          have hLC : HasTypeB InBound7 budStr4 envStr4 1 (fun i => [0].getD i 0)
              [.bvar 0, .sort (.succ (.param 0))] (.const vNameList [.param 0]) vListTyW := by
            simpa [HasTypeB, vListTyW, VExpr.instL, VLevel.inst] using
              IsDefEqB.constDF (InBound := InBound7) (bud := budStr4) (env := envStr4) (U := 1)
                (v := fun i => [0].getD i 0) (Γ := [.bvar 0, .sort (.succ (.param 0))])
                (ls1 := [.param 0]) (ls2 := [.param 0]) hList4 rfl rfl
                (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
                (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
                (VLevel.listEquiv_refl _) (by simpa [VLevel.eval] using hokList4)
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hLC (.bvar (.succ .zero))
        exact .lamDF hB2 hS1 (.lamDF hB1 (.bvar .zero) (.lamDF hB1 hListApp (.bvar .zero))))
  have hLe45 : envStr4.LE envStr5 := ⟨(Spec.VEnv.le_addConstRaw hFr5).1, fun _ h => Or.inl h⟩
  -- Step 6: String.ofList := fun (_ : List Char) => String.mk Nat.zero
  have hFr6 : envStr5.constants vNameStringOfList = none := by
    simp [envStr5, envStr4, envStr3, envStr2, envStr1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
      we_vName_ne_root (a := vNameStringOfList) (b := vNameListCons) rfl rfl (by decide),
      we_vName_ne_root (a := vNameStringOfList) (b := vNameListNil) rfl rfl (by decide),
      we_vName_ne_root (a := vNameStringOfList) (b := vNameList) rfl rfl (by decide),
      we_vName_ne_root (a := vNameStringOfList) (b := vNameCharOfNat) rfl rfl (by decide),
      we_vName_ne_root (a := vNameStringOfList) (b := vNameChar) rfl rfl (by decide)]
    exact we_envKissat6_fresh_strOfList
  have hLe05 : envKissat6.LE envStr5 :=
    Spec.VEnv.le_trans hLe01 (Spec.VEnv.le_trans hLe12 (Spec.VEnv.le_trans hLe23
      (Spec.VEnv.le_trans hLe34 hLe45)))
  have hLe15 : envStr1.LE envStr5 :=
    Spec.VEnv.le_trans hLe12 (Spec.VEnv.le_trans hLe23 (Spec.VEnv.le_trans hLe34 hLe45))
  have hList5 : envStr5.constants vNameList = some ⟨1, vListTyW⟩ := hLe45.1 _ _ hList4
  have hCh5 : envStr5.constants vNameChar = some ⟨0, vCharTyW⟩ := hLe15.1 _ _ hCh1
  have hStr5 : envStr5.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ :=
    hLe05.1 _ _ hK6.2.2.2.2.1
  have hSMk5 : envStr5.constants vNameStringMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ :=
    hLe05.1 _ _ hK6.2.2.2.2.2.1
  have hZ5 : envStr5.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ :=
    hLe05.1 _ _ hK6.2.2.1
  have hokList5 : budStr5.okConst vNameList [0] := by
    dsimp only [budStr5, budAddDefn]
    have hne : vNameList ≠ vNameListCons := VName.mkStr1_ne_mkStr2 "List" "List" "cons"
    rw [ite_eq_right hne]
    exact hokList4
  have hokCh5 : budStr5.okConst vNameChar [] := by
    dsimp only [budStr5, budStr4, budStr3, budStr2, budStr1, budAddDefn]
    repeat rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]
    rw [ite_eq_right (show vNameChar ≠ vNameCharOfNat from
      VName.mkStr1_ne_mkStr2 "Char" "Char" "ofNat")]; simp
  have hokSMk5 : budStr5.okConst vNameStringMk [] := by
    dsimp only [budStr5, budStr4, budStr3, budStr2, budStr1, budAddDefn]
    repeat rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]
    exact hB6.2.2.2.2.2.1
  have hokZ5 : budStr5.okConst vNameNatZero [] := by
    dsimp only [budStr5, budStr4, budStr3, budStr2, budStr1, budAddDefn]
    repeat rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]
    exact hB6.2.2.1
  have hWF6 : WFStd3CastB7 budStr6 budStr6 envStr6 ocKissat10 :=
    hStepDefn hWF5 hFr6
      (respectsStdHooks_of_root_w (r := "String")
        (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
      (by simp [vStrOfListTyW, VExpr.hasConst, hList5, hCh5, hStr5])
      (by simp [vStrOfListValW, VExpr.hasConst, hList5, hCh5, hSMk5, hZ5])
      (fun us _ _ => by
        have hB1 : InBound7 ((VLevel.succ .zero).eval (fun i => us.getD i 0)) := by
          simp [VLevel.eval, InBound7]
        have hDom : HasTypeB InBound7 budStr5 envStr5 0 (fun i => us.getD i 0) []
            (.app (.const vNameList [.zero]) (.const vNameChar [])) (.sort (.succ .zero)) := by
          have hL0 : HasTypeB InBound7 budStr5 envStr5 0 (fun i => us.getD i 0) []
              (.const vNameList [.zero]) (.forallE (.sort (.succ .zero)) (.sort (.succ .zero))) :=
            by simpa [HasTypeB, vListTyW, VExpr.instL, VLevel.inst] using
              IsDefEqB.constDF (InBound := InBound7) (bud := budStr5) (env := envStr5) (U := 0)
                (v := fun i => us.getD i 0) (Γ := []) (ls1 := [.zero]) (ls2 := [.zero]) hList5 rfl
                rfl (fun l hl => by simp at hl; subst hl; trivial)
                (fun l hl => by simp at hl; subst hl; trivial) (VLevel.listEquiv_refl _) hokList5
          have hChT : HasTypeB InBound7 budStr5 envStr5 0 (fun i => us.getD i 0) []
              (.const vNameChar []) (.sort (.succ .zero)) :=
            .constDF hCh5 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokCh5
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hL0 hChT
        have hBody : HasTypeB InBound7 budStr5 envStr5 0 (fun i => us.getD i 0)
            [.app (.const vNameList [.zero]) (.const vNameChar [])]
            (.app (.const vNameStringMk []) (.const vNameNatZero [])) (.const vNameString []) := by
          have hM : HasTypeB InBound7 budStr5 envStr5 0 (fun i => us.getD i 0)
              [.app (.const vNameList [.zero]) (.const vNameChar [])]
              (.const vNameStringMk []) (.forallE (.const vNameNat []) (.const vNameString [])) :=
            .constDF hSMk5 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokSMk5
          have hZ : HasTypeB InBound7 budStr5 envStr5 0 (fun i => us.getD i 0)
              [.app (.const vNameList [.zero]) (.const vNameChar [])]
              (.const vNameNatZero []) (.const vNameNat []) :=
            .constDF hZ5 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ5
          simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hM hZ
        exact .lamDF hB1 hDom hBody)
  have hLe56 : envStr5.LE envStr6 := ⟨(Spec.VEnv.le_addConstRaw hFr6).1, fun _ h => Or.inl h⟩
  have hLe06 : envKissat6.LE envStr6 := Spec.VEnv.le_trans hLe05 hLe56
  have hB06C : ∀ c us, c ≠ vNameChar → c ≠ vNameCharOfNat → c ≠ vNameList → c ≠ vNameListNil →
      c ≠ vNameListCons → c ≠ vNameStringOfList → budKissat6.okConst c us → budStr6.okConst c us :=
    fun c us h1 h2 h3 h4 h5 h6 hok => by
      dsimp only [budStr6, budStr5, budStr4, budStr3, budStr2, budStr1, budAddDefn]
      rw [ite_eq_right h6, ite_eq_right h5, ite_eq_right h4, ite_eq_right h3, ite_eq_right h2,
        ite_eq_right h1]; exact hok
  have hB06D : ∀ df us, df ≠ vCharDfW → df ≠ vCharOfNatDfW → df ≠ vListDfW → df ≠ vListNilDfW →
      df ≠ vListConsDfW → df ≠ vStrOfListDfW → budKissat6.okDefEq df us → budStr6.okDefEq df us :=
    fun df us h1 h2 h3 h4 h5 h6 hok => by
      dsimp only [budStr6, budStr5, budStr4, budStr3, budStr2, budStr1, budAddDefn]
      rw [ite_eq_right h6, ite_eq_right h5, ite_eq_right h4, ite_eq_right h3, ite_eq_right h2,
        ite_eq_right h1]; exact hok
  refine ⟨hWF6, hLe06, hB06C, hB06D,
    hLe56.1 _ _ hCh5,
    by dsimp only [budStr6, budAddDefn]; rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]
       exact hokCh5,
    hLe56.1 _ _ (hLe45.1 _ _ (hLe34.1 _ _ (hLe23.1 _ _ (by
      simp [envStr2, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw])))),
    by dsimp only [budStr6, budStr5, budStr4, budStr3, budStr2, budAddDefn]
       repeat rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]
       simp,
    hLe56.1 _ _ hList5,
    by dsimp only [budStr6, budAddDefn]; rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]
       exact hokList5,
    hLe56.1 _ _ (hLe45.1 _ _ (by simp [envStr4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw])),
    by dsimp only [budStr6, budStr5, budStr4, budAddDefn]
       rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide)),
         ite_eq_right (show vNameListNil ≠ vNameListCons from
           VName.mkStr2_ne_of_snd_ne (by decide))]; simp,
    hLe56.1 _ _ (by simp [envStr5, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]),
    by dsimp only [budStr6, budStr5, budAddDefn]
       rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]; simp,
    by simp [envStr6, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
    by simp [budStr6, budAddDefn]⟩

private theorem we_envStr6_fresh_of_root {nm : VName} {r : String}
    (hrt : vNameRoot nm = some r.toUTF8.toList)
    (h1 : r ≠ "False") (h2 : r ≠ "Nat") (h3 : r ≠ "String") (h4 : r ≠ "UInt64")
    (h5 : r ≠ "ByteArray") (h6 : r ≠ "Eq") (h7 : r ≠ "Char") (h8 : r ≠ "List") :
    envStr6.constants nm = none := by
  simp [envStr6, envStr5, envStr4, envStr3, envStr2, envStr1, Spec.VEnv.addDefEq,
    Spec.VEnv.addConstRaw,
    we_vName_ne_root (b := vNameStringOfList) hrt rfl h3,
    we_vName_ne_root (b := vNameListCons) hrt rfl h8,
    we_vName_ne_root (b := vNameListNil) hrt rfl h8,
    we_vName_ne_root (b := vNameList) hrt rfl h8,
    we_vName_ne_root (b := vNameCharOfNat) hrt rfl h7,
    we_vName_ne_root (b := vNameChar) hrt rfl h7]
  exact envKissat6_fresh_of_root hrt h1 h2 h3 h4 h5 h6

private theorem we_root_vWpStr (symBs : List UInt8) (b0Nat b1Nat workCap : Nat) :
    ∀ x ∈ (vWpDeclStrLit symBs b0Nat b1Nat workCap).allDeclaredNames,
      vNameRoot x = some "NativeBinWp".toUTF8.toList := by
  intro x hx
  simp only [VInductDecl.allDeclaredNames, vWpDeclStrLit, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

private theorem we_wpDeclStrLit_wf_and_wfb (symBs : List UInt8) (b0Nat b1Nat workCap : Nat) :
    (vWpDeclStrLit symBs b0Nat b1Nat workCap).WF envStr6 ∧
    InductWFB InBound7 budStr6 envStr6
      (vWpDeclStrLit symBs b0Nat b1Nat workCap) (fun _ => True) := by
  let d := vWpDeclStrLit symBs b0Nat b1Nat workCap
  obtain ⟨_, hLe06, hB06C, hB06D, hCh6, hokCh6, hOfN6, hokOfN6, _, _, hNil6, hokNil6,
    hCons6, hokCons6, hOfL6, hokOfL6⟩ := we_envStr6_wf_and_le
  have hK6 := envKissat6_const_lookups
  have hB6 := budKissat6_ok_lookups
  have hNeWp : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "NativeBinWp" → nm ≠ vNameNativeBinWp := fun _ _ hrt hr => we_vName_ne_root hrt rfl hr
  have hAddInd : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "NativeBinWp" → (d.addIndTypes envStr6).constants nm = envStr6.constants nm :=
    fun nm r hrt hr => by
      simp [VInductDecl.addIndTypes, d, vWpDeclStrLit, Spec.VEnv.addConstRaw, hNeWp nm r hrt hr]
  have hBudInd : ∀ (nm : VName) (r : String) (us : List Nat),
      vNameRoot nm = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      (addIndTypesBudget budStr6 d (fun _ => True)).okConst nm us = budStr6.okConst nm us :=
    fun nm r us hrt hr => by
      dsimp only [addIndTypesBudget, VInductDecl.indNames, d, vWpDeclStrLit]
      simp [List.contains_eq_mem, hNeWp nm r hrt hr]
  have hDefU : (d.addIndTypes envStr6).defeqs vUInt64DfW := by
    simpa [VInductDecl.addIndTypes, d, vWpDeclStrLit, Spec.VEnv.addConstRaw] using
      hLe06.2 _ hK6.2.2.2.2.2.2.2.2.2.2.2
  have hSynth : d.SynthClosed := by
    apply VInductDecl.synthClosed_of_bool
    simp [VInductDecl.synthClosedBool, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr,
      VInductDecl.recTypeExpr, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
      VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
      VInductDecl.elimLevel, VInductDecl.isRec, VInductDecl.isNonRecStruct,
      VInductDecl.isUnitStruct, VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?,
      VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.indLvls, VInductDecl.numParams, VExpr.wfBool, VExpr.levelWFBool,
      VExpr.closedNBool, VLevel.wfBool, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
      VExpr.liftN, VExpr.instL, VLevel.params, d, vWpDeclStrLit,
      we_trStrLit_instL, we_trStrLit_liftN, we_trStrLit_levelWFBool, we_trStrLit_closedNBool,
      vBAExpr, trNatLit_instL, trNatLit_liftN, trNatLit_levelWFBool, trNatLit_closedNBool]
  have hZ : (d.addIndTypes envStr6).constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    rw [hAddInd _ "Nat" rfl (by decide)]; exact hLe06.1 _ _ hK6.2.2.1
  have hS : (d.addIndTypes envStr6).constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    rw [hAddInd _ "Nat" rfl (by decide)]; exact hLe06.1 _ _ hK6.2.2.2.1
  have hBMk : (d.addIndTypes envStr6).constants vNameByteArrayMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ := by
    rw [hAddInd _ "ByteArray" rfl (by decide)]; exact hLe06.1 _ _ hK6.2.2.2.2.2.2.2.2.1
  have hChA : (d.addIndTypes envStr6).constants vNameChar = some ⟨0, vCharTyW⟩ := by
    rw [hAddInd _ "Char" rfl (by decide)]; exact hCh6
  have hOfNA : (d.addIndTypes envStr6).constants vNameCharOfNat = some ⟨0, vCharOfNatTyW⟩ := by
    rw [hAddInd _ "Char" rfl (by decide)]; exact hOfN6
  have hNilA : (d.addIndTypes envStr6).constants vNameListNil = some ⟨1, vListNilTyW⟩ := by
    rw [hAddInd _ "List" rfl (by decide)]; exact hNil6
  have hConsA : (d.addIndTypes envStr6).constants vNameListCons = some ⟨1, vListConsTyW⟩ := by
    rw [hAddInd _ "List" rfl (by decide)]; exact hCons6
  have hOfLA : (d.addIndTypes envStr6).constants vNameStringOfList = some ⟨0, vStrOfListTyW⟩ := by
    rw [hAddInd _ "String" rfl (by decide)]; exact hOfL6
  have hWF : d.WF envStr6 := by
    refine
      { nonempty := by simp [d, vWpDeclStrLit]
      , level_wf := trivial
      , names_nodup := by
          simp only [VInductDecl.allDeclaredNames, d, vWpDeclStrLit, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
            List.nodup_nil, and_true]
          exact ⟨⟨VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "mk_bv_unsat",
              VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "rec"⟩,
            VName.mkStr2_ne_of_snd_ne (by decide)⟩
      , names_fresh := fun nm hnm =>
          we_envStr6_fresh_of_root (we_root_vWpStr symBs b0Nat b1Nat workCap nm hnm)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)
      , params_wf := .nil
      , indices_wf := ?_
      , ctors_wf := ?_
      , largeElim_iff := ⟨fun _ => Or.inr (fun _ h => nomatch h), fun _ => rfl⟩
      , isK_iff := ⟨fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl⟩
      , synth_closed := hSynth }
    · intro it hit
      simp only [d, vWpDeclStrLit, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact .cons (.constDF (hLe06.1 _ _ hK6.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
          (fun _ h => nomatch h) .nil)
        (.cons (.constDF (hLe06.1 _ _ hK6.2.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
            (fun _ h => nomatch h) .nil)
          (.cons (.constDF (hLe06.1 _ _ hK6.2.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
              (fun _ h => nomatch h) .nil)
            (.cons (.constDF (hLe06.1 _ _ hK6.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
                (fun _ h => nomatch h) .nil) .nil)))
    · intro it hit c hc
      simp only [d, vWpDeclStrLit, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      have hSymT := we_trStrLit_hasType_gen (U := 0) (Γ := []) hZ hS hChA hOfNA hNilA hConsA hOfLA
        symBs
      have hBAT : ∀ n, (d.addIndTypes envStr6).HasType 0 [] (vBAExpr n)
          (.const vNameByteArray []) := fun n => by
        have hC : (d.addIndTypes envStr6).HasType 0 [] (.const vNameByteArrayMk [])
            (.forallE (.const vNameNat []) (.const vNameByteArray [])) := by
          simpa [Spec.VEnv.HasType, VExpr.instL] using
            Spec.VEnv.IsDefEq.constDF (U := 0) (Γ := []) (ls1 := []) (ls2 := []) hBMk rfl rfl
              (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        simpa [Spec.VEnv.HasType, vBAExpr, VExpr.inst] using
          Spec.VEnv.IsDefEq.appDF hC (we_trNatLit_hasType_gen hZ hS n)
      have hWorkT : (d.addIndTypes envStr6).HasType 0 [] (trNatLit workCap)
          (.const vNameUInt64W []) :=
        .defeq (.symm (by
          simpa [vUInt64DfW, VExpr.instL] using
            Spec.VEnv.IsDefEq.extra (U := 0) (Γ := []) (ls := []) hDefU rfl (fun _ h => nomatch h)))
          (we_trNatLit_hasType_gen hZ hS workCap)
      have hNoInd : ∀ idx ∈ [trStrLit symBs, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap],
          d.hasIndOcc idx = false := by
        have hIndEq : d.indNames = [vNameNativeBinWp] := rfl
        have hNot : ∀ nm (r : String), vNameRoot nm = some r.toUTF8.toList → r ≠ "NativeBinWp" →
            ([vNameNativeBinWp].contains nm) = false := fun nm r hrt hr => by
          simp [List.contains_eq_mem, hNeWp nm r hrt hr]
        intro idx hidx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
        unfold VInductDecl.hasIndOcc; rw [hIndEq]
        rcases hidx with rfl | rfl | rfl | rfl
        · exact we_trStrLit_hasConst (hNot _ "Nat" rfl (by decide)) (hNot _ "Nat" rfl (by decide))
            (hNot _ "Char" rfl (by decide)) (hNot _ "Char" rfl (by decide))
            (hNot _ "List" rfl (by decide)) (hNot _ "List" rfl (by decide))
            (hNot _ "String" rfl (by decide)) symBs
        · unfold vBAExpr
          simp only [VExpr.hasConst, hNot vNameByteArrayMk "ByteArray" rfl (by decide),
            trNatLit_hasConst (hNot vNameNatZero "Nat" rfl (by decide))
              (hNot vNameNatSucc "Nat" rfl (by decide))]; rfl
        · unfold vBAExpr
          simp only [VExpr.hasConst, hNot vNameByteArrayMk "ByteArray" rfl (by decide),
            trNatLit_hasConst (hNot vNameNatZero "Nat" rfl (by decide))
              (hNot vNameNatSucc "Nat" rfl (by decide))]; rfl
        · exact trNatLit_hasConst (hNot _ "Nat" rfl (by decide)) (hNot _ "Nat" rfl (by decide))
            workCap
      exact ⟨.nil, hNoInd,
        .cons hSymT (.cons (hBAT b0Nat) (.cons (hBAT b1Nat) (.cons hWorkT .nil)))⟩
  refine ⟨hWF, ⟨hWF, fun us hl _ => ?_⟩⟩
  have hnil := List.eq_nil_of_length_eq_zero hl; subst hnil
  have hB1 : InBound7 ((VLevel.succ .zero).eval (fun i => [].getD i 0)) := by
    simp [VLevel.eval, InBound7]
  have hokStr6 : budStr6.okConst vNameString [] :=
    hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (VName.mkStr1_ne_mkStr2 "String" "String" "ofList")
      hB6.2.2.2.2.1
  have hokBA6 : budStr6.okConst vNameByteArray [] :=
    hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      hB6.2.2.2.2.2.2.2.1
  have hokU6 : budStr6.okConst vNameUInt64W [] :=
    hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      hB6.2.2.2.2.2.2.1
  have hokUdf6 : budStr6.okDefEq vUInt64DfW [] := by
    have hNeDf : ∀ {df : VDefEq}, df.lhs ≠ vUInt64DfW.lhs → vUInt64DfW ≠ df :=
      fun h heq => h (by rw [← heq])
    exact hB06D _ _
      (hNeDf fun h => we_vName_ne_root (a := vNameChar) (b := vNameUInt64W) rfl rfl (by decide)
        (by injection h))
      (hNeDf fun h => we_vName_ne_root (a := vNameCharOfNat) (b := vNameUInt64W) rfl rfl (by decide)
        (by injection h))
      (hNeDf fun h => we_vName_ne_root (a := vNameList) (b := vNameUInt64W) rfl rfl (by decide)
        (by injection h))
      (hNeDf fun h => we_vName_ne_root (a := vNameListNil) (b := vNameUInt64W) rfl rfl (by decide)
        (by injection h))
      (hNeDf fun h => we_vName_ne_root (a := vNameListCons) (b := vNameUInt64W) rfl rfl (by decide)
        (by injection h))
      (hNeDf fun h => we_vName_ne_root (a := vNameStringOfList) (b := vNameUInt64W) rfl rfl
        (by decide) (by injection h))
      hB6.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨by simp [vWpDeclStrLit, VLevel.eval, InBound7], .nil, ?_, ?_⟩
  · intro it hit
    simp only [vWpDeclStrLit, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact .cons hB1 (.constDF (hLe06.1 _ _ hK6.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil hokStr6)
      (.cons hB1 (.constDF (hLe06.1 _ _ hK6.2.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
          (fun _ h => nomatch h) .nil hokBA6)
        (.cons hB1 (.constDF (hLe06.1 _ _ hK6.2.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
            (fun _ h => nomatch h) .nil hokBA6)
          (.cons hB1 (.constDF (hLe06.1 _ _ hK6.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
              (fun _ h => nomatch h) .nil hokU6) .nil)))
  · intro it hit c hc
    simp only [vWpDeclStrLit, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hokZ : (addIndTypesBudget budStr6 d (fun _ => True)).okConst vNameNatZero [] := by
      rw [hBudInd _ "Nat" [] rfl (by decide)]
      exact hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
        (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
        (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide)) hB6.2.2.1
    have hokS : (addIndTypesBudget budStr6 d (fun _ => True)).okConst vNameNatSucc [] := by
      rw [hBudInd _ "Nat" [] rfl (by decide)]
      exact hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
        (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
        (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide)) hB6.2.2.2.1
    have hokBMk : (addIndTypesBudget budStr6 d (fun _ => True)).okConst vNameByteArrayMk [] := by
      rw [hBudInd _ "ByteArray" [] rfl (by decide)]
      exact hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
        (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
        (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
        hB6.2.2.2.2.2.2.2.2.1
    have hSymT := we_trStrLit_hasTypeB_gen (InBound := InBound7)
      (bud := addIndTypesBudget budStr6 d (fun _ => True)) (env := d.addIndTypes envStr6)
      (U := 0) (v := fun i => [].getD i 0) (Γ := [])
      hZ hS hChA hOfNA hNilA hConsA hOfLA hokZ hokS
      (by rw [hBudInd _ "Char" [] rfl (by decide)]; exact hokCh6)
      (by rw [hBudInd _ "Char" [] rfl (by decide)]; exact hokOfN6)
      (by rw [hBudInd _ "List" [0] rfl (by decide)]; exact hokNil6)
      (by rw [hBudInd _ "List" [0] rfl (by decide)]; exact hokCons6)
      (by rw [hBudInd _ "String" [] rfl (by decide)]; exact hokOfL6) symBs
    have hBAT : ∀ n, HasTypeB InBound7 (addIndTypesBudget budStr6 d (fun _ => True))
        (d.addIndTypes envStr6) 0 (fun i => [].getD i 0) [] (vBAExpr n)
        (.const vNameByteArray []) := fun n => by
      have hC : HasTypeB InBound7 (addIndTypesBudget budStr6 d (fun _ => True))
          (d.addIndTypes envStr6) 0 (fun i => [].getD i 0) [] (.const vNameByteArrayMk [])
          (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
        .constDF hBMk rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokBMk
      simpa [HasTypeB, vBAExpr, VExpr.inst] using
        IsDefEqB.appDF hC (we_trNatLit_hasTypeB_gen hZ hS hokZ hokS n)
    have hWorkT : HasTypeB InBound7 (addIndTypesBudget budStr6 d (fun _ => True))
        (d.addIndTypes envStr6) 0 (fun i => [].getD i 0) [] (trNatLit workCap)
        (.const vNameUInt64W []) :=
      .defeq hB1 (.symm (by
        simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
          IsDefEqB.extra (InBound := InBound7)
            (bud := addIndTypesBudget budStr6 d (fun _ => True))
            (U := 0) (v := fun i => [].getD i 0) (Γ := []) (ls := [])
            hDefU rfl (fun _ h => nomatch h) hokUdf6))
        (we_trNatLit_hasTypeB_gen hZ hS hokZ hokS workCap)
    exact ⟨.nil, .cons hSymT (.cons (hBAT b0Nat) (.cons (hBAT b1Nat) (.cons hWorkT .nil)))⟩

/-! ## 3. Public `WFStd3CastB7`, `TrEnvCastB`, `V2KissatPinnedEnvRecsOk`, &
Constructive `v2KissatToCic_of_trEnvCastB_pins_ctorProof` Inhabitation -/

public section

/-- Concrete `WFStd3CastB7` for `envStr9Param` (`<= std3`, symbolic in `(symBs, b0Nat, b1Nat,
workCap, stubRet)`!). -/
theorem wfStd3CastB7_envStr9Param (symBs : List UInt8) (b0Nat b1Nat workCap stubRet : Nat) :
    WFStd3CastB7 (budStr9Param symBs b0Nat b1Nat workCap stubRet)
      (budStr9Param symBs b0Nat b1Nat workCap stubRet)
      (envStr9Param symBs b0Nat b1Nat workCap stubRet) ocKissat10 := by
  let d := vWpDeclStrLit symBs b0Nat b1Nat workCap
  let e7 := envStr7Param symBs b0Nat b1Nat workCap
  let b7 := budStr7Param symBs b0Nat b1Nat workCap
  let e8 := envStr8Param symBs b0Nat b1Nat workCap stubRet
  let b8 := budStr8Param symBs b0Nat b1Nat workCap stubRet
  let e9 := envStr9Param symBs b0Nat b1Nat workCap stubRet
  let b9 := budStr9Param symBs b0Nat b1Nat workCap stubRet
  obtain ⟨hWF6, hLe06, hB06C, hB06D, hCh6, hokCh6, hOfN6, hokOfN6, _, _, hNil6, hokNil6,
    hCons6, hokCons6, hOfL6, hokOfL6⟩ := we_envStr6_wf_and_le
  obtain ⟨hWpWf, hWpWfb⟩ := we_wpDeclStrLit_wf_and_wfb symBs b0Nat b1Nat workCap
  have hK6 := envKissat6_const_lookups
  have hB6 := budKissat6_ok_lookups
  have hLe67 : envStr6.LE e7 := VInductDecl.le_addInduct hWpWf
  have hLe07 : envKissat6.LE e7 := Spec.VEnv.le_trans hLe06 hLe67
  -- Step 7: NativeBinWp
  have hWF7 : WFStd3CastB7 b7 b7 e7 ocKissat10 := by
    have hHooks : RespectsStdHooks (.induct d) :=
      respectsStdHooks_of_root_w (r := "NativeBinWp") (we_root_vWpStr symBs b0Nat b1Nat workCap)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hoc : (fun I np ni nf nrecs curIdx =>
        ocKissat10 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.induct d) I np ni nf nrecs curIdx) = ocKissat10 := by
      funext I np ni nf nrecs curIdx
      exact propext ⟨fun h => h.elim id (fun ⟨it, c, hts, hcs, _, _, _, _, _, hlt, _, _⟩ => by
        simp only [d, vWpDeclStrLit, List.cons.injEq, and_true] at hts; subst hts
        simp only [List.cons.injEq, and_true] at hcs; subst hcs; simp at hlt), Or.inl⟩
    exact hoc ▸ .decl hWF6 (.induct hWpWfb hHooks)
  have hStepB7 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      budStr6.okConst c us → b7.okConst c us := by
    intro c us r hrt hr hok
    have hnm := we_not_mem_decl_of_root hrt (we_root_vWpStr symBs b0Nat b1Nat workCap) hr
    have c1 : d.indNames.contains c = false := by
      cases h : d.indNames.contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
    have c2 : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
      cases h : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
    have c3 : (d.types.map fun it => it.name.mkRec).contains c = false := by
      cases h : (d.types.map fun it => it.name.mkRec).contains c
      · rfl
      · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
    dsimp only [b7, budStr7Param, addInductBudget]; rw [c1, c2, c3]; exact hok
  have hokStr6 : budStr6.okConst vNameString [] :=
    hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (VName.mkStr1_ne_mkStr2 "String" "String" "ofList")
      hB6.2.2.2.2.1
  have hokBA6 : budStr6.okConst vNameByteArray [] :=
    hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      hB6.2.2.2.2.2.2.2.1
  have hokU6 : budStr6.okConst vNameUInt64W [] :=
    hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      hB6.2.2.2.2.2.2.1
  have hokZ6 : budStr6.okConst vNameNatZero [] :=
    hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide)) hB6.2.2.1
  have hokS6 : budStr6.okConst vNameNatSucc [] :=
    hB06C _ _ (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide))
      (we_vName_ne_root rfl rfl (by decide)) (we_vName_ne_root rfl rfl (by decide)) hB6.2.2.2.1
  have hokUdf6 : budStr6.okDefEq vUInt64DfW [] := by
    have hNeDf : ∀ {df : VDefEq}, df.lhs ≠ vUInt64DfW.lhs → vUInt64DfW ≠ df :=
      fun h heq => h (by rw [← heq])
    exact hB06D _ _
      (hNeDf fun h => we_vName_ne_root (a := vNameChar) (b := vNameUInt64W) rfl rfl (by decide)
        (by injection h))
      (hNeDf fun h => we_vName_ne_root (a := vNameCharOfNat) (b := vNameUInt64W) rfl rfl (by decide)
        (by injection h))
      (hNeDf fun h => we_vName_ne_root (a := vNameList) (b := vNameUInt64W) rfl rfl (by decide)
        (by injection h))
      (hNeDf fun h => we_vName_ne_root (a := vNameListNil) (b := vNameUInt64W) rfl rfl (by decide)
        (by injection h))
      (hNeDf fun h => we_vName_ne_root (a := vNameListCons) (b := vNameUInt64W) rfl rfl (by decide)
        (by injection h))
      (hNeDf fun h => we_vName_ne_root (a := vNameStringOfList) (b := vNameUInt64W) rfl rfl
        (by decide) (by injection h))
      hB6.2.2.2.2.2.2.2.2.2.2.2
  have hUdf7 : b7.okDefEq vUInt64DfW [] := by
    dsimp only [b7, budStr7Param, addInductBudget]
    have hNot7 : ∀ df, df ∈ d.iotaDefEqs ∨ df ∈ d.kDefEq?.toList ∨
        df ∈ d.structEtaDefEq?.toList ∨ df ∈ d.projRedDefEqs ∨
        df ∈ d.unitEqDefEq?.toList → df ≠ vUInt64DfW := by
      intro df hdf heq; subst heq
      rcases hdf with h | h | h | h | h
      · simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
          VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
          d, vWpDeclStrLit, vUInt64DfW] at h
      · simp [VInductDecl.kDefEq?, VInductDecl.recUvars, d, vWpDeclStrLit, vUInt64DfW] at h
      · simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, d, vWpDeclStrLit] at h
      · simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, d, vWpDeclStrLit] at h
      · simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, d, vWpDeclStrLit] at h
    split
    · next h1 => exact False.elim (hNot7 _ (h1.elim Or.inl (Or.inr ∘ Or.inl)) rfl)
    · split
      · next h2 => exact False.elim (hNot7 _ (Or.inr (Or.inr h2)) rfl)
      · exact hokUdf6
  -- Step 8: evalNativeBinRc := fun _ _ _ _ _ => stubRet
  have hFresh8 : e7.constants vNameEvalNativeBinRc = none := by
    rw [show e7 = d.addInduct envStr6 from rfl,
      addInduct_lookup_old (we_not_mem_decl_of_root (r1 := "evalNativeBinRc") rfl
        (we_root_vWpStr symBs b0Nat b1Nat workCap) (by decide))]
    exact we_envStr6_fresh_of_root (r := "evalNativeBinRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hWp7 : e7.constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩ := by
    have h0 := (addInduct_const_lookup hWpWf).1 0 (by simp [vWpDeclStrLit])
    change (d.addInduct envStr6).constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩
    dsimp only [d, vWpDeclStrLit, VInductDecl.indTypeExpr, VExpr.foralls, List.foldr,
      wpIndTyK] at h0 ⊢
    exact h0
  have hokWp7 : b7.okConst vNameNativeBinWp [] := by
    simp [b7, budStr7Param, addInductBudget, VInductDecl.indNames, vWpDeclStrLit]
  have hVal8 : ∀ v, HasTypeB InBound7 b7 e7 0 v [] (vEvalBinVal stubRet) vEvalBinTy := by
    intro v
    have hB1 : InBound7 ((VLevel.succ .zero).eval v) := by simp [VLevel.eval, InBound7]
    have hB0 : InBound7 (VLevel.zero.eval v) := by simp [VLevel.eval, InBound7]
    have hStr7 : ∀ Γ, HasTypeB InBound7 b7 e7 0 v Γ (.const vNameString []) (.sort (.succ .zero)) :=
      fun _ => .constDF (hLe07.1 _ _ hK6.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil (hStepB7 rfl (by decide) hokStr6)
    have hBA7 : ∀ Γ, HasTypeB InBound7 b7 e7 0 v Γ (.const vNameByteArray [])
        (.sort (.succ .zero)) :=
      fun _ => .constDF (hLe07.1 _ _ hK6.2.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil (hStepB7 rfl (by decide) hokBA6)
    have hU7 : ∀ Γ, HasTypeB InBound7 b7 e7 0 v Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
      fun _ => .constDF (hLe07.1 _ _ hK6.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil (hStepB7 rfl (by decide) hokU6)
    let Γ4 : List VExpr :=
      [.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray [],
       .const vNameString []]
    have hWpT : HasTypeB InBound7 b7 e7 0 v Γ4
        (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        (.sort .zero) := by
      have h0 : HasTypeB InBound7 b7 e7 0 v Γ4 (.const vNameNativeBinWp []) wpIndTyK :=
        .constDF hWp7 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokWp7
      exact .appDF (.appDF (.appDF (.appDF h0 (.bvar (.succ (.succ (.succ .zero)))))
        (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)
    have hRetT : HasTypeB InBound7 b7 e7 0 v
        (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0] :: Γ4)
        (trNatLit stubRet) (.const vNameUInt64W []) :=
      .defeq hB1 (.symm (by
        simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
          IsDefEqB.extra (InBound := InBound7) (bud := b7) (env := e7) (U := 0) (v := v)
            (Γ := VExpr.apps (.const vNameNativeBinWp [])
              [.bvar 3, .bvar 2, .bvar 1, .bvar 0] :: Γ4)
            (ls := []) (hLe07.2 _ hK6.2.2.2.2.2.2.2.2.2.2.2) rfl (fun _ h => nomatch h) hUdf7))
        (we_trNatLit_hasTypeB_gen (hLe07.1 _ _ hK6.2.2.1) (hLe07.1 _ _ hK6.2.2.2.1)
          (hStepB7 rfl (by decide) hokZ6) (hStepB7 rfl (by decide) hokS6) stubRet)
    exact .lamDF hB1 (hStr7 _) (.lamDF hB1 (hBA7 _) (.lamDF hB1 (hBA7 _)
      (.lamDF hB1 (hU7 _) (.lamDF hB0 hWpT hRetT))))
  have hWF8 : WFStd3CastB7 b8 b8 e8 ocKissat10 := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        ocKissat10 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.defn vNameEvalNativeBinRc 0 vEvalBinTy (vEvalBinVal stubRet))
            I np ni nf nrecs curIdx) = ocKissat10 := by
      funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
    have hNatU : (trNatLit stubRet).hasConst (fun n => (e7.constants n).isNone) = false :=
      trNatLit_hasConst (by simp [hLe07.1 _ _ hK6.2.2.1])
        (by simp [hLe07.1 _ _ hK6.2.2.2.1]) stubRet
    exact hoc ▸ .decl hWF7 (.defn hFresh8
      (respectsStdHooks_of_root_w (r := "evalNativeBinRc")
        (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (VExpr.wf_of_wfBool (by decide))
      (VExpr.wf_of_wfBool (by
        simp [vEvalBinVal, VExpr.apps, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
          trNatLit_levelWFBool, trNatLit_closedNBool]))
      (by simp [vEvalBinTy, VExpr.apps, VExpr.hasConst, hLe07.1 _ _ hK6.2.2.2.2.1,
        hLe07.1 _ _ hK6.2.2.2.2.2.2.2.1, hLe07.1 _ _ hK6.2.2.2.2.2.2.1, hWp7])
      (by simp [vEvalBinVal, VExpr.apps, VExpr.hasConst, hLe07.1 _ _ hK6.2.2.2.2.1,
        hLe07.1 _ _ hK6.2.2.2.2.2.2.2.1, hLe07.1 _ _ hK6.2.2.2.2.2.2.1, hWp7, hNatU])
      rfl (fun _ _ h => h)
      (fun c us hc hok => by dsimp only [b8, budStr8Param, budAddDefn] at hok
                             rwa [ite_eq_right hc] at hok)
      (fun df us hd hok => by
        change df ≠ vEvalBinDf stubRet at hd
        dsimp only [b8, budStr8Param, budAddDefn] at hok; rwa [ite_eq_right hd] at hok)
      (fun df us hd hok => by
        change df ≠ vEvalBinDf stubRet at hd
        dsimp only [b8, budStr8Param, budAddDefn] at hok; rwa [ite_eq_right hd] at hok)
      (fun us _ _ => isDefEqB_to_castB (we_isDefEqB_mono_inBound (fun _ => inBound7_to_inBound8)
        (hVal8 (fun i => us.getD i 0))))
      (fun us _ _ => hVal8 (fun i => us.getD i 0)))
  -- Step 9: bvSolveRc
  have hLe78 : e7.LE e8 := ⟨(Spec.VEnv.le_addConstRaw hFresh8).1, fun _ h => Or.inl h⟩
  have hLe68 : envStr6.LE e8 := Spec.VEnv.le_trans hLe67 hLe78
  have hLe08 : envKissat6.LE e8 := Spec.VEnv.le_trans hLe06 hLe68
  have hB78 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "evalNativeBinRc" → b7.okConst c us →
      b8.okConst c us := fun hrt hr hok => by
    dsimp only [b8, budStr8Param, budAddDefn]
    rw [ite_eq_right (we_vName_ne_root (b := vNameEvalNativeBinRc) hrt rfl hr)]; exact hok
  have hFresh9 : e8.constants vNameBvSolveRc = none := by
    have hne : vNameBvSolveRc ≠ vNameEvalNativeBinRc := we_vName_ne_root rfl rfl (by decide)
    simp only [e8, envStr8Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, ↓reduceIte]
    rw [envStr7Param, addInduct_lookup_old (we_not_mem_decl_of_root (r1 := "bvSolveRc") rfl
      (we_root_vWpStr symBs b0Nat b1Nat workCap) (by decide))]
    exact we_envStr6_fresh_of_root (r := "bvSolveRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hEv8 : e8.constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩ := by
    simp [e8, envStr8Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hokEv8 : b8.okConst vNameEvalNativeBinRc [] := by simp [b8, budStr8Param, budAddDefn]
  have hWp8 : e8.constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩ := hLe78.1 _ _ hWp7
  have hokWp8 : b8.okConst vNameNativeBinWp [] := hB78 rfl (by decide) hokWp7
  have hVal9 : ∀ v, HasTypeB InBound7 b8 e8 0 v []
      (vBvSolveStrVal symBs) (vBvSolveStrTy symBs) := by
    intro v
    have hB1 : InBound7 ((VLevel.succ .zero).eval v) := by simp [VLevel.eval, InBound7]
    have hB0 : InBound7 (VLevel.zero.eval v) := by simp [VLevel.eval, InBound7]
    have hSymT : ∀ Γ, HasTypeB InBound7 b8 e8 0 v Γ (trStrLit symBs) (.const vNameString []) :=
      fun Γ => we_trStrLit_hasTypeB_gen (hLe08.1 _ _ hK6.2.2.1) (hLe08.1 _ _ hK6.2.2.2.1)
        (hLe68.1 _ _ hCh6) (hLe68.1 _ _ hOfN6) (hLe68.1 _ _ hNil6) (hLe68.1 _ _ hCons6)
        (hLe68.1 _ _ hOfL6)
        (hB78 rfl (by decide) (hStepB7 rfl (by decide) hokZ6))
        (hB78 rfl (by decide) (hStepB7 rfl (by decide) hokS6))
        (hB78 rfl (by decide) (hStepB7 rfl (by decide) hokCh6))
        (hB78 rfl (by decide) (hStepB7 rfl (by decide) hokOfN6))
        (hB78 rfl (by decide) (hStepB7 rfl (by decide) hokNil6))
        (hB78 rfl (by decide) (hStepB7 rfl (by decide) hokCons6))
        (hB78 rfl (by decide) (hStepB7 rfl (by decide) hokOfL6)) symBs
    let Γ3 : List VExpr :=
      [.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray []]
    have hWpT : HasTypeB InBound7 b8 e8 0 v Γ3
        (VExpr.apps (.const vNameNativeBinWp []) [trStrLit symBs, .bvar 2, .bvar 1, .bvar 0])
        (.sort .zero) := by
      have h0 : HasTypeB InBound7 b8 e8 0 v Γ3 (.const vNameNativeBinWp []) wpIndTyK :=
        .constDF hWp8 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokWp8
      exact .appDF (.appDF (.appDF (.appDF h0 (hSymT Γ3)) (.bvar (.succ (.succ .zero))))
        (.bvar (.succ .zero))) (.bvar .zero)
    let Γ4 : List VExpr :=
      VExpr.apps (.const vNameNativeBinWp []) [trStrLit symBs, .bvar 2, .bvar 1, .bvar 0] :: Γ3
    have hBody : HasTypeB InBound7 b8 e8 0 v Γ4
        (VExpr.apps (.const vNameEvalNativeBinRc [])
          [trStrLit symBs, .bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W []) := by
      have h0 : HasTypeB InBound7 b8 e8 0 v Γ4 (.const vNameEvalNativeBinRc []) vEvalBinTy :=
        .constDF hEv8 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokEv8
      have h1 := IsDefEqB.appDF h0 (hSymT Γ4)
      simp [VExpr.apps, VExpr.inst, we_trStrLit_liftN] at h1
      have h2 := IsDefEqB.appDF h1 (.bvar (.succ (.succ (.succ .zero))))
      simp [VExpr.inst, VExpr.liftN, we_trStrLit_inst] at h2
      have h3 := IsDefEqB.appDF h2 (.bvar (.succ (.succ .zero)))
      simp [VExpr.inst, VExpr.liftN, we_trStrLit_inst] at h3
      have h4 := IsDefEqB.appDF h3 (.bvar (.succ .zero))
      simp [VExpr.inst, VExpr.liftN, we_trStrLit_inst] at h4
      have h5 := IsDefEqB.appDF h4 (by
        have hbv : HasTypeB InBound7 b8 e8 0 v Γ4 (.bvar 0)
            ((VExpr.apps (.const vNameNativeBinWp [])
              [trStrLit symBs, .bvar 2, .bvar 1, .bvar 0]).liftN 1 0) := .bvar .zero
        simpa [HasTypeB, VExpr.apps, VExpr.liftN, we_trStrLit_liftN] using hbv)
      simpa [HasTypeB, VExpr.apps, VExpr.inst] using h5
    have hBA : ∀ Γ, HasTypeB InBound7 b8 e8 0 v Γ (.const vNameByteArray [])
        (.sort (.succ .zero)) := fun _ =>
      .constDF (hLe08.1 _ _ hK6.2.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil (hB78 rfl (by decide) (hStepB7 rfl (by decide) hokBA6))
    have hU : ∀ Γ, HasTypeB InBound7 b8 e8 0 v Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
      fun _ => .constDF (hLe08.1 _ _ hK6.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil (hB78 rfl (by decide) (hStepB7 rfl (by decide) hokU6))
    exact .lamDF hB1 (hBA _) (.lamDF hB1 (hBA _) (.lamDF hB1 (hU _) (.lamDF hB0 hWpT hBody)))
  have hSymUses : (trStrLit symBs).hasConst (fun n => (e8.constants n).isNone) = false :=
    we_trStrLit_hasConst (by simp [hLe08.1 _ _ hK6.2.2.1]) (by simp [hLe08.1 _ _ hK6.2.2.2.1])
      (by simp [hLe68.1 _ _ hCh6]) (by simp [hLe68.1 _ _ hOfN6]) (by simp [hLe68.1 _ _ hNil6])
      (by simp [hLe68.1 _ _ hCons6]) (by simp [hLe68.1 _ _ hOfL6]) symBs
  have hoc : (fun I np ni nf nrecs curIdx =>
      ocKissat10 I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn vNameBvSolveRc 0 (vBvSolveStrTy symBs) (vBvSolveStrVal symBs))
          I np ni nf nrecs curIdx) = ocKissat10 := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact hoc ▸ .decl hWF8 (.defn hFresh9
    (respectsStdHooks_of_root_w (r := "bvSolveRc")
      (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (VExpr.wf_of_wfBool (by
      simp [vBvSolveStrTy, VExpr.apps, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
        we_trStrLit_levelWFBool, we_trStrLit_closedNBool]))
    (VExpr.wf_of_wfBool (by
      simp [vBvSolveStrVal, VExpr.apps, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
        we_trStrLit_levelWFBool, we_trStrLit_closedNBool]))
    (by simp [vBvSolveStrTy, VExpr.apps, VExpr.hasConst, hLe08.1 _ _ hK6.2.2.2.2.2.2.2.1,
      hLe08.1 _ _ hK6.2.2.2.2.2.2.1, hWp8, hSymUses])
    (by simp [vBvSolveStrVal, VExpr.apps, VExpr.hasConst, hLe08.1 _ _ hK6.2.2.2.2.2.2.2.1,
      hLe08.1 _ _ hK6.2.2.2.2.2.2.1, hWp8, hEv8, hSymUses])
    rfl (fun _ _ h => h)
    (fun c us hc hok => by dsimp only [b9, budStr9Param, budAddDefn] at hok
                           rwa [ite_eq_right hc] at hok)
    (fun df us hd hok => by
      change df ≠ vBvSolveStrDf symBs at hd
      dsimp only [b9, budStr9Param, budAddDefn] at hok; rwa [ite_eq_right hd] at hok)
    (fun df us hd hok => by
      change df ≠ vBvSolveStrDf symBs at hd
      dsimp only [b9, budStr9Param, budAddDefn] at hok; rwa [ite_eq_right hd] at hok)
    (fun us _ _ => isDefEqB_to_castB (we_isDefEqB_mono_inBound (fun _ => inBound7_to_inBound8)
      (hVal9 (fun i => us.getD i 0))))
    (fun us _ _ => hVal9 (fun i => us.getD i 0)))

theorem wfStd3CastB7_kissatStrLit :
    WFStd3CastB7 budKissatStrLit budKissatStrLit envKissatStrLit ocKissat10 :=
  wfStd3CastB7_envStr9Param _ _ _ _ _

end

private theorem we_envStr7_le_strLit :
    (envStr7Param "bv_solve_bytes_buf".toUTF8.data.toList
      kissatUnsatProgNat kissatFuelNat kissatWorkCap8K).LE envKissatStrLit := by
  have hFr8 : (envStr7Param "bv_solve_bytes_buf".toUTF8.data.toList
      kissatUnsatProgNat kissatFuelNat kissatWorkCap8K).constants vNameEvalNativeBinRc = none := by
    rw [envStr7Param, addInduct_lookup_old (we_not_mem_decl_of_root (r1 := "evalNativeBinRc") rfl
      (we_root_vWpStr _ _ _ _) (by decide))]
    exact we_envStr6_fresh_of_root (r := "evalNativeBinRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have h78 : (envStr7Param "bv_solve_bytes_buf".toUTF8.data.toList
      kissatUnsatProgNat kissatFuelNat kissatWorkCap8K).LE
      (envStr8Param "bv_solve_bytes_buf".toUTF8.data.toList
        kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) :=
    ⟨(Spec.VEnv.le_addConstRaw hFr8).1, fun _ h => Or.inl h⟩
  have hFr9 : (envStr8Param "bv_solve_bytes_buf".toUTF8.data.toList
      kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20).constants vNameBvSolveRc = none := by
    have hne : vNameBvSolveRc ≠ vNameEvalNativeBinRc := we_vName_ne_root rfl rfl (by decide)
    simp only [envStr8Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, ↓reduceIte]
    rw [envStr7Param, addInduct_lookup_old (we_not_mem_decl_of_root (r1 := "bvSolveRc") rfl
      (we_root_vWpStr _ _ _ _) (by decide))]
    exact we_envStr6_fresh_of_root (r := "bvSolveRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  exact Spec.VEnv.le_trans h78 ⟨(Spec.VEnv.le_addConstRaw hFr9).1, fun _ h => Or.inl h⟩

private theorem we_envStr6_le_strLit : envStr6.LE envKissatStrLit :=
  Spec.VEnv.le_trans
    (VInductDecl.le_addInduct (we_wpDeclStrLit_wf_and_wfb "bv_solve_bytes_buf".toUTF8.data.toList
      kissatUnsatProgNat kissatFuelNat kissatWorkCap8K).1)
    we_envStr7_le_strLit

private theorem we_envKissat6_le_strLit : envKissat6.LE envKissatStrLit :=
  Spec.VEnv.le_trans we_envStr6_wf_and_le.2.1 we_envStr6_le_strLit

private theorem we_lkEnv_find?_mem {lkenv : LkEnv} {nm : LkName} {ci : LkConstInfo}
    (hf : lkenv.find? nm = some ci) : (nm, ci) ∈ lkenv.constants := by
  obtain ⟨⟨nm', ci'⟩, hlf, hci⟩ := Option.map_eq_some_iff.mp hf
  have hbeq := List.find?_some hlf
  dsimp only at hbeq
  have hnm : nm' = nm := beq_iff_eq.mp hbeq
  subst hnm; cases hci; exact List.mem_of_find?_eq_some hlf

private def we_mkLkN : List String → LkName
  | [] => .anonymous
  | s :: rest => .str (we_mkLkN rest) s.toUTF8.toList

private theorem we_mkLkN_inj : Function.Injective we_mkLkN := by
  intro l1 l2 h
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp [we_mkLkN] at h
  | cons a as ih =>
    cases l2 with
    | nil => simp [we_mkLkN] at h
    | cons b bs =>
      simp only [we_mkLkN] at h; injection h with h1 h2
      exact congr (congrArg List.cons (String.toUTF8_toList_inj h2)) (ih h1)

private theorem we_list_nodup_map {α β : Type} {f : α → β} (hf : Function.Injective f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨x, hx, hfx⟩ => hl.1 (hf hfx ▸ hx), ih hl.2⟩

private theorem we_lkEnv_find?_of_mem_nodup {cs : List (LkName × LkConstInfo)} {qi : Bool}
    {tl : Nat} (hnd : (cs.map Prod.fst).Nodup) {nm : LkName} {ci : LkConstInfo}
    (hm : (nm, ci) ∈ cs) :
    ({ constants := cs, quotInit := qi, trustLevel := tl } : LkEnv).find? nm =
      some ci := by
  induction cs with
  | nil => cases hm
  | cons hd rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [LkEnv.find?, List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · simp
    · have hne : hd.1 ≠ nm := fun heq => hnd.1 ⟨(nm, ci), htl, heq.symm⟩
      simp only [beq_eq_false_iff_ne.mpr hne]; exact ih hnd.2 htl

private theorem we_lkenvKissatStrLit_nodup :
    (lkenvKissatStrLit.constants.map Prod.fst).Nodup := by
  have htags : ([["bvSolveRc"], ["evalNativeBinRc"], ["rec", "NativeBinWp"],
      ["mk_bv_unsat", "NativeBinWp"], ["NativeBinWp"], ["ofList", "String"],
      ["cons", "List"], ["nil", "List"], ["List"], ["ofNat", "Char"], ["Char"],
      ["rec", "Eq"], ["refl", "Eq"], ["Eq"], ["rec", "ByteArray"], ["mk", "ByteArray"],
      ["ByteArray"], ["UInt64"], ["rec", "String"], ["mk", "String"], ["String"],
      ["rec", "Nat"], ["succ", "Nat"], ["zero", "Nat"], ["Nat"],
      ["rec", "False"], ["False"]] : List (List String)).Nodup := by decide
  have hf : ∀ p, (we_renameCtor1XtoA p).1 = p.1 := fun ⟨nm, ci⟩ => by
    cases ci with
    | ctorInfo cv =>
      dsimp only [we_renameCtor1XtoA]
      cases cv.numFields with
      | zero => rfl
      | succ k => cases k with | zero => cases cv.toConstantVal.type <;> rfl | succ _ => rfl
    | defnInfo _ | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | recInfo _ =>
      rfl
  have hmap : lkenvKissatStrLit.constants.map Prod.fst =
      ([["bvSolveRc"], ["evalNativeBinRc"], ["rec", "NativeBinWp"],
        ["mk_bv_unsat", "NativeBinWp"], ["NativeBinWp"], ["ofList", "String"],
        ["cons", "List"], ["nil", "List"], ["List"], ["ofNat", "Char"], ["Char"],
        ["rec", "Eq"], ["refl", "Eq"], ["Eq"], ["rec", "ByteArray"], ["mk", "ByteArray"],
        ["ByteArray"], ["UInt64"], ["rec", "String"], ["mk", "String"], ["String"],
        ["rec", "Nat"], ["succ", "Nat"], ["zero", "Nat"], ["Nat"],
        ["rec", "False"], ["False"]] : List (List String)).map we_mkLkN := by
    simp only [lkenvKissatStrLit, List.map_append, List.map_map, Function.comp_def, hf]
    rfl
  rw [hmap]; exact we_list_nodup_map we_mkLkN_inj htags

private theorem we_lkenvKissat6_nodup :
    (lkenvKissat6.constants.map Prod.fst).Nodup := by
  have htags : ([["rec", "Eq"], ["refl", "Eq"], ["Eq"], ["rec", "ByteArray"], ["mk", "ByteArray"],
      ["ByteArray"], ["UInt64"], ["rec", "String"], ["mk", "String"], ["String"],
      ["rec", "Nat"], ["succ", "Nat"], ["zero", "Nat"], ["Nat"],
      ["rec", "False"], ["False"]] : List (List String)).Nodup := by decide
  exact we_list_nodup_map we_mkLkN_inj htags

private theorem we_wpDeclStrLit_recTy_eq (symBs : List UInt8) (b0Nat b1Nat workCap : Nat) :
    let d := vWpDeclStrLit symBs b0Nat b1Nat workCap
    d.recTypeExpr 0 (d.types[0]'(by simp [d, vWpDeclStrLit])) =
      let motTy : VExpr :=
        .forallE (.const vNameString [])
          (.forallE (.const vNameByteArray [])
            (.forallE (.const vNameByteArray [])
              (.forallE (.const vNameUInt64W [])
                (.forallE (VExpr.apps (.const vNameNativeBinWp [])
                  [.bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))))
      let minorTy : VExpr :=
        VExpr.apps (.bvar 0)
          [trStrLit symBs, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
           .const vNameNativeBinWpCtor []]
      .forallE motTy (.forallE minorTy
        (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp [])
              [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
              (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))))) := by
  simp [vWpDeclStrLit, VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
    VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors, VInductDecl.allCtors.go,
    VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.elimLevel,
    VInductDecl.indLvlsInRec, VInductDecl.numParams, VInductDecl.shiftRec,
    VExpr.foralls, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params,
    we_trStrLit_liftN, we_trStrLit_instL, vBAExpr_liftN, vBAExpr_instL,
    trNatLit_liftN, trNatLit_instL]

private def we_isSimpleExpr : LkExpr → Prop
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a | .lam _ f a _ | .forallE _ f a _ => we_isSimpleExpr f ∧ we_isSimpleExpr a
  | .mdata _ e => we_isSimpleExpr e
  | .mvar _ | .letE _ _ _ _ _ | .proj _ _ _ => False

private theorem we_trExprS_simple_mono {env1 env2 : Spec.VEnv} {lkenv1 lkenv2 : LkEnv}
    {lps Δ e v} (hs : we_isSimpleExpr e) (h : TrExprS env1 lkenv1 lps Δ e v) :
    TrExprS env2 lkenv2 lps Δ e v := by
  induction h with
  | bvar h1 => exact .bvar h1
  | fvar h1 => exact .fvar h1
  | sort h1 => exact .sort h1
  | const h1 => exact .const h1
  | app _ _ ih1 ih2 => exact .app (ih1 hs.1) (ih2 hs.2)
  | lam _ _ ih1 ih2 => exact .lam (ih1 hs.1) (ih2 hs.2)
  | forallE _ _ ih1 ih2 => exact .forallE (ih1 hs.1) (ih2 hs.2)
  | letE _ _ _ _ _ => exact hs.elim
  | lit => exact .lit
  | mdata _ ih => exact .mdata (ih hs)
  | proj _ _ _ => exact hs.elim

private theorem we_trExprS_kissat6_in_strLit :
    ∀ nm ci, (nm, ci) ∈ lkenvKissat6.constants.map we_renameCtor1XtoA →
      ∃ vc : VConstant, envKissatStrLit.constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧
        vc.uvars = ci.toConstantVal.levelParams.length ∧
        TrExprS envKissatStrLit lkenvKissatStrLit ci.toConstantVal.levelParams .empty
          ci.toConstantVal.type vc.type := by
  obtain ⟨_, _, _, _, hTr6⟩ := trEnvCastB_kissat6
  have hle := we_envKissat6_le_strLit
  have hSimp6 : ∀ nm0 ci0, (nm0, ci0) ∈ lkenvKissat6.constants →
      we_isSimpleExpr ci0.toConstantVal.type := by
    intro nm0 ci0 hm0
    simp only [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3, lkenvKissat2, lkenvKissat1,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm0
    rcases hm0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ <;> simp [we_isSimpleExpr, LkConstInfo.toConstantVal, lkNatIndValW, lkNatZeroValW,
        lkNatSuccValW, lkNatRecValW, lkStruct1IndValK, lkStruct1MkValK, lkStruct1RecValK,
        lkUInt64DefnValK, lkEqRecValW, lkEqReflValW, lkEqIndValW, lkFalseRecValK, lkFalseIndValK]
  intro nm ci hmem
  obtain ⟨⟨nm0, ci0⟩, hmem0, hEq⟩ := List.mem_map.mp hmem
  obtain ⟨vc, hvc, hnd, huv, htr⟩ :=
    hTr6.consts_tr nm0 ci0 (we_lkEnv_find?_of_mem_nodup we_lkenvKissat6_nodup hmem0)
  have htr' := we_trExprS_simple_mono (env2 := envKissatStrLit) (lkenv2 := lkenvKissatStrLit)
    (hSimp6 nm0 ci0 hmem0) htr
  cases ci0 with
  | ctorInfo cv =>
    dsimp only [we_renameCtor1XtoA] at hEq
    cases hnf : cv.numFields with
    | zero => rw [hnf] at hEq; injection hEq with h1 h2; subst h1; subst h2
              exact ⟨vc, hle.1 _ _ hvc, hnd, huv, htr'⟩
    | succ k =>
      cases k with
      | zero =>
        rw [hnf] at hEq
        cases hty : cv.toConstantVal.type with
        | forallE _ dom body bi =>
          rw [hty] at hEq; injection hEq with h1 h2; subst h1; subst h2
          dsimp only [LkConstInfo.toConstantVal] at htr'; rw [hty] at htr'
          rcases vc with ⟨u, ty⟩; dsimp only at huv htr'
          cases htr' with | forallE hA hB =>
            exact ⟨⟨u, _⟩, hle.1 _ _ hvc, hnd, huv, .forallE hA hB⟩
        | _ => rw [hty] at hEq; injection hEq with h1 h2; subst h1; subst h2
               exact ⟨vc, hle.1 _ _ hvc, hnd, huv, htr'⟩
      | succ _ => rw [hnf] at hEq; injection hEq with h1 h2; subst h1; subst h2
                  exact ⟨vc, hle.1 _ _ hvc, hnd, huv, htr'⟩
  | defnInfo dv =>
    dsimp only [we_renameCtor1XtoA] at hEq; injection hEq with h1 h2; subst h1; subst h2
    exact ⟨vc, hle.1 _ _ hvc, hnd, huv, htr'⟩
  | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | recInfo _ =>
    dsimp only [we_renameCtor1XtoA] at hEq; injection hEq with h1 h2; subst h1; subst h2
    exact ⟨vc, hle.1 _ _ hvc, hnd, huv, htr'⟩

public section

/-- Concrete `TrEnvCastB (fun k => k ≤ 8)` for `envKissatStrLit` & `lkenvKissatStrLit`! -/
theorem trEnvCastB_kissatStrLit :
    ∃ budSub8 bud8, budKissatStrLit.LE budSub8 ∧ budKissatStrLit.LE bud8 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 envKissatStrLit ocKissat10 lkenvKissatStrLit := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ :=
    wfStd3CastB7_to_wfStd3CastB8 wfStd3CastB7_kissatStrLit
  obtain ⟨_, hLe06, _, _, hCh6, _, hOfN6, _, hList6, _, hNil6, _, hCons6, _, hOfL6, _⟩ :=
    we_envStr6_wf_and_le
  have hLe69 := we_envStr6_le_strLit
  have hLe09 := we_envKissat6_le_strLit
  obtain ⟨hWpWf, _⟩ := we_wpDeclStrLit_wf_and_wfb "bv_solve_bytes_buf".toUTF8.data.toList
    kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
  have hWp7C := addInduct_const_lookup hWpWf
  have hLe79 := we_envStr7_le_strLit
  have hBvC : envKissatStrLit.constants vNameBvSolveRc =
      some ⟨0, vBvSolveStrTy "bv_solve_bytes_buf".toUTF8.data.toList⟩ := by
    simp [envKissatStrLit, envStr9Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hEvC : envKissatStrLit.constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩ := by
    have hne : vNameEvalNativeBinRc ≠ vNameBvSolveRc := we_vName_ne_root rfl rfl (by decide)
    simp [envKissatStrLit, envStr9Param, envStr8Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
      hne]
  have hWpRecC : envKissatStrLit.constants vNameNativeBinWp.mkRec =
      some ⟨1, (vWpDeclStrLit "bv_solve_bytes_buf".toUTF8.data.toList
        kissatUnsatProgNat kissatFuelNat kissatWorkCap8K).recTypeExpr 0
        ((vWpDeclStrLit "bv_solve_bytes_buf".toUTF8.data.toList
          kissatUnsatProgNat kissatFuelNat kissatWorkCap8K).types[0]'(by simp [vWpDeclStrLit]))⟩ :=
    hLe79.1 _ _ (hWp7C.2.2 0 (by simp [vWpDeclStrLit]))
  have hWpCtorC : envKissatStrLit.constants vNameNativeBinWpCtor =
      some ⟨0, VExpr.apps (.const vNameNativeBinWp [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K]⟩ := by
    have h0 := hWp7C.2.1 0 (by simp [vWpDeclStrLit]) 0 (by simp [vWpDeclStrLit])
    have h1 := hLe79.1 _ _ h0
    dsimp only [vWpDeclStrLit, VInductDecl.ctorTypeExpr, VExpr.foralls, VInductDecl.indLvls,
      VLevel.params, VInductDecl.numParams, List.getElem_cons_zero, List.foldr,
      VExpr.apps, List.foldl] at h1 ⊢
    exact h1
  have hWpIndC : envKissatStrLit.constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩ := by
    have h0 := hWp7C.1 0 (by simp [vWpDeclStrLit])
    have h1 := hLe79.1 _ _ h0
    dsimp only [vWpDeclStrLit, VInductDecl.indTypeExpr, VExpr.foralls, List.getElem_cons_zero,
      List.foldr, wpIndTyK] at h1 ⊢
    exact h1
  have hLvlU : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hLvlSU : lkLevelToVLevel [lkStrName1 "u"] (.succ (.param (lkStrName1 "u"))) =
      some (.succ (.param 0)) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hLvlsU : lkLevelsToVLevels [lkStrName1 "u"] [.param (lkStrName1 "u")] = some [.param 0] := by
    simp [lkLevelsToVLevels, hLvlU]
  have hLvls0 : lkLevelsToVLevels [] [.zero] = some [.zero] := rfl
  refine ⟨budSub8, bud8, hSubLE, hBudLE, ⟨hwf8, ?_, (fun h => by cases h), ?_⟩⟩
  · intro nm ci hf
    have hmem := we_lkEnv_find?_mem hf
    simp only [lkenvKissatStrLit, List.cons_append, List.nil_append, List.mem_cons,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h6
    · -- bvSolveRc
      refine ⟨⟨0, vBvSolveStrTy "bv_solve_bytes_buf".toUTF8.data.toList⟩, hBvC, .nil, rfl, ?_⟩
      exact .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
        (.forallE (.app (.app (.app (.app (.const rfl) .lit) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
          (.const rfl))))
    · -- evalNativeBinRc
      refine ⟨⟨0, vEvalBinTy⟩, hEvC, .nil, rfl, ?_⟩
      exact .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
        (.forallE (.const rfl) (.forallE (.app (.app (.app (.app (.const rfl) (.bvar rfl))
          (.bvar rfl)) (.bvar rfl)) (.bvar rfl)) (.const rfl)))))
    · -- NativeBinWp.rec
      refine ⟨_, hWpRecC, List.Pairwise.cons (fun _ h => (List.not_mem_nil h).elim) .nil, rfl, ?_⟩
      rw [we_wpDeclStrLit_recTy_eq]
      exact .forallE
        (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
          (.forallE (.const rfl) (.forallE (.app (.app (.app (.app (.const rfl) (.bvar rfl))
            (.bvar rfl)) (.bvar rfl)) (.bvar rfl)) (.sort hLvlU))))))
        (.forallE (.app (.app (.app (.app (.app (.bvar rfl) .lit) (.app (.const rfl) .lit))
            (.app (.const rfl) .lit)) .lit) (.const rfl))
          (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
            (.forallE (.const rfl) (.forallE (.app (.app (.app (.app (.const rfl) (.bvar rfl))
              (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
              (.app (.app (.app (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
                (.bvar rfl)) (.bvar rfl))))))))
    · -- NativeBinWp.mk_bv_unsat
      refine ⟨_, hWpCtorC, .nil, rfl, ?_⟩
      exact .app (.app (.app (.app (.const rfl) .lit) (.app (.const rfl) .lit))
        (.app (.const rfl) .lit)) .lit
    · -- NativeBinWp
      refine ⟨_, hWpIndC, .nil, rfl,
        .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
          (.forallE (.const rfl) (.sort rfl))))⟩
    · -- String.ofList
      exact ⟨⟨0, vStrOfListTyW⟩, hLe69.1 _ _ hOfL6, .nil, rfl,
        .forallE (.app (.const hLvls0) (.const rfl)) (.const rfl)⟩
    · -- List.cons
      exact ⟨⟨1, vListConsTyW⟩, hLe69.1 _ _ hCons6,
        List.Pairwise.cons (fun _ h => (List.not_mem_nil h).elim) .nil, rfl,
        .forallE (.sort hLvlSU) (.forallE (.bvar rfl)
          (.forallE (.app (.const hLvlsU) (.bvar rfl)) (.app (.const hLvlsU) (.bvar rfl))))⟩
    · -- List.nil
      exact ⟨⟨1, vListNilTyW⟩, hLe69.1 _ _ hNil6,
        List.Pairwise.cons (fun _ h => (List.not_mem_nil h).elim) .nil, rfl,
        .forallE (.sort hLvlSU) (.app (.const hLvlsU) (.bvar rfl))⟩
    · -- List
      exact ⟨⟨1, vListTyW⟩, hLe69.1 _ _ hList6,
        List.Pairwise.cons (fun _ h => (List.not_mem_nil h).elim) .nil, rfl,
        .forallE (.sort hLvlSU) (.sort hLvlSU)⟩
    · -- Char.ofNat
      exact ⟨⟨0, vCharOfNatTyW⟩, hLe69.1 _ _ hOfN6, .nil, rfl,
        .forallE (.const rfl) (.const rfl)⟩
    · -- Char
      exact ⟨⟨0, vCharTyW⟩, hLe69.1 _ _ hCh6, .nil, rfl, .sort rfl⟩
    · -- lkenvKissat6
      exact we_trExprS_kissat6_in_strLit nm ci h6
  · intro nm dv hfd _
    unfold LkEnv.findDefn? at hfd
    cases hfind : lkenvKissatStrLit.find? nm with
    | none => rw [hfind] at hfd; cases hfd
    | some ci =>
      rw [hfind] at hfd
      cases ci with
      | defnInfo dv' =>
        simp only [Option.some.injEq] at hfd; subst hfd
        have hmem := we_lkEnv_find?_mem hfind
        simp only [lkenvKissatStrLit, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
          lkenvKissat2, lkenvKissat1, List.cons_append, List.nil_append, List.map_cons,
          List.map_nil, we_renameCtor1XtoA, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · -- bvSolveRc
          refine ⟨⟨0, vBvSolveStrTy "bv_solve_bytes_buf".toUTF8.data.toList⟩,
            vBvSolveStrVal "bv_solve_bytes_buf".toUTF8.data.toList, hBvC, ?_, Or.inr rfl⟩
          exact .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
            (.lam (.app (.app (.app (.app (.const rfl) .lit) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
              (.app (.app (.app (.app (.app (.const rfl) .lit) (.bvar rfl)) (.bvar rfl))
                (.bvar rfl)) (.bvar rfl)))))
        · -- evalNativeBinRc
          refine ⟨⟨0, vEvalBinTy⟩, vEvalBinVal 20, hEvC, ?_, Or.inl (Or.inr rfl)⟩
          exact .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
            (.lam (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
              (.bvar rfl)) .lit))))
        · -- String.ofList
          exact ⟨⟨0, vStrOfListTyW⟩, vStrOfListValW, hLe69.1 _ _ hOfL6,
            .lam (.app (.const hLvls0) (.const rfl)) (.app (.const rfl) (.const rfl)),
            hLe69.2 _ (Or.inr rfl)⟩
        · -- List.cons
          exact ⟨⟨1, vListConsTyW⟩, vListConsValW, hLe69.1 _ _ hCons6,
            .lam (.sort hLvlSU) (.lam (.bvar rfl)
              (.lam (.app (.const hLvlsU) (.bvar rfl)) (.bvar rfl))),
            hLe69.2 _ (Or.inl (Or.inr rfl))⟩
        · -- List.nil
          exact ⟨⟨1, vListNilTyW⟩, vListNilValW, hLe69.1 _ _ hNil6,
            .lam (.sort hLvlSU) (.lam (.bvar rfl) (.bvar rfl)),
            hLe69.2 _ (Or.inl (Or.inl (Or.inr rfl)))⟩
        · -- List
          exact ⟨⟨1, vListTyW⟩, vListValW, hLe69.1 _ _ hList6,
            .lam (.sort hLvlSU) (.forallE (.bvar rfl) (.bvar rfl)),
            hLe69.2 _ (Or.inl (Or.inl (Or.inl (Or.inr rfl))))⟩
        · -- Char.ofNat
          exact ⟨⟨0, vCharOfNatTyW⟩, vCharOfNatValW, hLe69.1 _ _ hOfN6,
            .lam (.const rfl) (.bvar rfl),
            hLe69.2 _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))⟩
        · -- Char
          exact ⟨⟨0, vCharTyW⟩, vCharValW, hLe69.1 _ _ hCh6, .const rfl,
            hLe69.2 _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))⟩
        · -- UInt64
          exact ⟨⟨0, .sort (.succ .zero)⟩, .const vNameNat [],
            hLe09.1 _ _ envKissat6_const_lookups.2.2.2.2.2.2.1, .const rfl,
            hLe09.2 _ envKissat6_const_lookups.2.2.2.2.2.2.2.2.2.2.2⟩
      | _ => cases hfd

/-- `lkenvKissatStrLit` dynamically passes ALL `12` pins of `mv_kissat_cic` (`8192, 20`)! -/
theorem lkenvKissatStrLit_passes_pins :
    lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20) := by
  have hFind : ∀ nm ci, (nm, ci) ∈ lkenvKissatStrLit.constants →
      lkenvKissatStrLit.find? nm = some ci := fun _ _ hm =>
    we_lkEnv_find?_of_mem_nodup we_lkenvKissatStrLit_nodup hm
  refine ⟨by simp [kwPinSpecs], fun p hp => ?_⟩
  simp only [kwPinSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, hFind _ _ (by
      dsimp only [lkenvKissatStrLit, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
        lkenvKissat2, lkenvKissat1, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        we_renameCtor1XtoA, lkNatSuccValW, lkStruct1MkValK, lkUInt64DefnValK]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
      by simp [lkSfPinMatchesInfo, lkNatIndValW, lkNatZeroValW, lkStruct1IndValK]⟩

/-- Any super-budget `bud8 ≥ budKissatStrLit` satisfies `V2KissatPinnedEnvRecsOk bud8
envKissatStrLit` (`StdStringPreludeOk` + `VEnvHasNatRec1` + `VEnvHasByteArrayRec1` +
`VEnvHasNativeBinWpRec0` + `bud8.okDefEq (vEvalBinDf 20) []`)! -/
theorem v2KissatPinnedEnvRecsOk_kissatStrLit {bud8 : VBudget}
    (hLE : budKissatStrLit.LE bud8) :
    V2KissatPinnedEnvRecsOk bud8 envKissatStrLit := by
  obtain ⟨_, _, hB06C, hB06D, hCh6, hokCh6, hOfN6, hokOfN6, hList6, hokList6, hNil6, hokNil6,
    hCons6, hokCons6, hOfL6, hokOfL6⟩ := we_envStr6_wf_and_le
  have hLe69 := we_envStr6_le_strLit
  have hLe09 := we_envKissat6_le_strLit
  have hK6 := envKissat6_const_lookups
  have hB6 := budKissat6_ok_lookups
  let d := vWpDeclStrLit "bv_solve_bytes_buf".toUTF8.data.toList
    kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
  have hStepB7 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      budStr6.okConst c us → (budStr7Param "bv_solve_bytes_buf".toUTF8.data.toList
        kissatUnsatProgNat kissatFuelNat kissatWorkCap8K).okConst c us := by
    intro c us r hrt hr hok
    have hnm := we_not_mem_decl_of_root hrt
      (we_root_vWpStr "bv_solve_bytes_buf".toUTF8.data.toList
        kissatUnsatProgNat kissatFuelNat kissatWorkCap8K) hr
    have c1 : d.indNames.contains c = false := by
      cases h : d.indNames.contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
    have c2 : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
      cases h : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
    have c3 : (d.types.map fun it => it.name.mkRec).contains c = false := by
      cases h : (d.types.map fun it => it.name.mkRec).contains c
      · rfl
      · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
    dsimp only [budStr7Param, addInductBudget]; rw [c1, c2, c3]; exact hok
  have hL69C : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      r ≠ "evalNativeBinRc" → r ≠ "bvSolveRc" →
      budStr6.okConst c us → bud8.okConst c us := fun hrt h1 h2 h3 hok => by
    refine hLE.1 _ _ ?_
    dsimp only [budKissatStrLit, budStr9Param, budStr8Param, budAddDefn]
    rw [ite_eq_right (we_vName_ne_root hrt rfl h3), ite_eq_right (we_vName_ne_root hrt rfl h2)]
    exact hStepB7 hrt h1 hok
  have hL09C : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "Char" → r ≠ "List" →
      c ≠ vNameStringOfList → r ≠ "NativeBinWp" → r ≠ "evalNativeBinRc" → r ≠ "bvSolveRc" →
      budKissat6.okConst c us → bud8.okConst c us := fun hrt hCh hLi hOfL h1 h2 h3 hok =>
    hL69C hrt h1 h2 h3 (hB06C _ _ (we_vName_ne_root hrt rfl hCh) (we_vName_ne_root hrt rfl hCh)
      (we_vName_ne_root hrt rfl hLi) (we_vName_ne_root hrt rfl hLi)
      (we_vName_ne_root hrt rfl hLi) hOfL hok)
  have h09Nat : ∀ {c : VName} {us}, vNameRoot c = some "Nat".toUTF8.toList →
      budKissat6.okConst c us → bud8.okConst c us := fun hrt hok =>
    hL09C hrt (by decide) (by decide) (we_vName_ne_root hrt rfl (by decide))
      (by decide) (by decide) (by decide) hok
  have h09BA : ∀ {c : VName} {us}, vNameRoot c = some "ByteArray".toUTF8.toList →
      budKissat6.okConst c us → bud8.okConst c us := fun hrt hok =>
    hL09C hrt (by decide) (by decide) (we_vName_ne_root hrt rfl (by decide))
      (by decide) (by decide) (by decide) hok
  have hStrOk : StdStringPreludeOk bud8 envKissatStrLit := fun _ =>
    ⟨fun _ => ⟨hLe09.1 _ _ hK6.2.1, h09Nat rfl hB6.2.1, hLe09.1 _ _ hK6.2.2.1,
      h09Nat rfl hB6.2.2.1, hLe09.1 _ _ hK6.2.2.2.1, h09Nat rfl hB6.2.2.2.1⟩,
     by simp [hLe09.1 _ _ hK6.2.1], hLe09.1 _ _ hK6.2.2.2.2.1,
     hL09C rfl (by decide) (by decide) (VName.mkStr1_ne_mkStr2 "String" "String" "ofList")
       (by decide) (by decide) (by decide) hB6.2.2.2.2.1,
     hLe69.1 _ _ hCh6, hL69C rfl (by decide) (by decide) (by decide) hokCh6,
     hLe69.1 _ _ hOfN6, hL69C rfl (by decide) (by decide) (by decide) hokOfN6,
     hLe69.1 _ _ hList6, hL69C rfl (by decide) (by decide) (by decide) hokList6,
     hLe69.1 _ _ hNil6, hL69C rfl (by decide) (by decide) (by decide) hokNil6,
     hLe69.1 _ _ hCons6, hL69C rfl (by decide) (by decide) (by decide) hokCons6,
     hLe69.1 _ _ hOfL6, hL69C rfl (by decide) (by decide) (by decide) hokOfL6⟩
  have hL09D : ∀ {df : VDefEq} {us : List Nat},
      df ≠ vCharDfW → df ≠ vCharOfNatDfW → df ≠ vListDfW → df ≠ vListNilDfW →
      df ≠ vListConsDfW → df ≠ vStrOfListDfW →
      (df ∉ d.iotaDefEqs ∧ df ∉ d.kDefEq?.toList ∧ df ∉ d.structEtaDefEq?.toList ∧
        df ∉ d.projRedDefEqs ∧ df ∉ d.unitEqDefEq?.toList) →
      df ≠ vEvalBinDf 20 → df ≠ vBvSolveStrDf "bv_solve_bytes_buf".toUTF8.data.toList →
      budKissat6.okDefEq df us → bud8.okDefEq df us :=
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 hok => by
      refine hLE.2 _ _ ?_
      dsimp only [budKissatStrLit, budStr9Param, budStr8Param, budStr7Param, budAddDefn,
        addInductBudget]
      rw [ite_eq_right h9, ite_eq_right h8]
      rw [ite_eq_right (fun hx => hx.elim h7.1 h7.2.1),
        ite_eq_right (fun hx => hx.elim h7.2.2.1 (fun hx2 => hx2.elim h7.2.2.2.1 h7.2.2.2.2))]
      exact hB06D _ _ h1 h2 h3 h4 h5 h6 hok
  have hNotD7Uvars0 : ∀ {df : VDefEq}, df.uvars ≠ 1 →
      (df ∉ d.iotaDefEqs ∧ df ∉ d.kDefEq?.toList ∧ df ∉ d.structEtaDefEq?.toList ∧
        df ∉ d.projRedDefEqs ∧ df ∉ d.unitEqDefEq?.toList) := fun hu =>
    ⟨fun hm => by simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recUvars, d,
        vWpDeclStrLit] at hm; exact hu (by rw [hm]),
     fun hm => by simp [VInductDecl.kDefEq?, VInductDecl.recUvars, d, vWpDeclStrLit] at hm
                  exact hu (by rw [hm]),
     by simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, d, vWpDeclStrLit],
     by simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, d, vWpDeclStrLit],
     by simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, d, vWpDeclStrLit]⟩
  have hNotD7LamDom : ∀ {df : VDefEq} {r : String} {c : VName} {B1 B2 : VExpr},
      df.lhs = .lam (.forallE (.const c []) B1) B2 →
      vNameRoot c = some r.toUTF8.toList → r ≠ "String" →
      (df ∉ d.iotaDefEqs ∧ df ∉ d.kDefEq?.toList ∧ df ∉ d.structEtaDefEq?.toList ∧
        df ∉ d.projRedDefEqs ∧ df ∉ d.unitEqDefEq?.toList) := fun hlam hrt hne =>
    ⟨fun hm => by
        simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
          VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
          VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele,
          VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
          VInductDecl.elimLevel, VInductDecl.indLvlsInRec, VInductDecl.numParams,
          VInductDecl.shiftRec, VExpr.lams, VExpr.apps, d, vWpDeclStrLit] at hm
        rw [hm] at hlam; injection hlam with hdom _; injection hdom with hc _
        injection hc with hcn _; exact we_vName_ne_root hrt (b := vNameString) rfl hne hcn.symm,
     fun hm => by
        simp [VInductDecl.kDefEq?, VInductDecl.recUvars, VInductDecl.motiveBase,
          VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
          VInductDecl.elimLevel, VInductDecl.indLvlsInRec, VInductDecl.numParams,
          VInductDecl.shiftRec, VExpr.lams, VExpr.apps, d, vWpDeclStrLit] at hm
        rw [hm] at hlam; injection hlam with hdom _; injection hdom with hc _
        injection hc with hcn _; exact we_vName_ne_root hrt (b := vNameString) rfl hne hcn.symm,
     by simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, d, vWpDeclStrLit],
     by simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, d, vWpDeclStrLit],
     by simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, d, vWpDeclStrLit]⟩
  have hNeDfLhs : ∀ {df1 df2 : VDefEq}, df1.lhs ≠ df2.lhs → df1 ≠ df2 :=
    fun h heq => h (by rw [heq])
  -- Nat.rec & ByteArray.rec in envKissat6 / budKissat6
  have hNatRec6 : envKissat6.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩ := by
    rw [envKissat6_const_eq, envKissat5_const_eq, envKissat4_const_eq, envKissat3_const_eq,
      envKissat2_const_eq]
    repeat rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]
    simp
  have hBaRec6 : envKissat6.constants vNameByteArray.mkRec =
      some ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩ := by
    rw [envKissat6_const_eq, envKissat5_const_eq]
    repeat rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]
    simp
  have hNatDf6 : envKissat6.defeqs natIotaZeroDfK ∧ envKissat6.defeqs natIotaSuccDfK := by
    refine ⟨?_, ?_⟩ <;>
    · rw [envKissat6_defeqs_iff, envKissat5_defeqs_iff, envKissat4_defeqs_iff,
        envKissat3_defeqs_iff, envKissat2_defeqs_iff]; simp
  have hBaDf6 : envKissat6.defeqs (struct1IotaDfK vNameByteArray vNameByteArrayMk) := by
    rw [envKissat6_defeqs_iff, envKissat5_defeqs_iff]; simp
  have hOkRec6 : budKissat6.okConst vNameNat.mkRec [1] ∧
      budKissat6.okDefEq natIotaZeroDfK [1] ∧ budKissat6.okDefEq natIotaSuccDfK [1] ∧
      budKissat6.okConst vNameByteArray.mkRec [1] ∧
      budKissat6.okDefEq (struct1IotaDfK vNameByteArray vNameByteArrayMk) [1] := by
    have h1le7 : InBound7 1 := show (1 : Nat) ≤ 7 by decide
    have hNatRest : vNatDecl.kDefEq? = none ∧ vNatDecl.structEtaDefEq? = none ∧
        vNatDecl.projRedDefEqs = [] ∧ vNatDecl.unitEqDefEq? = none := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?,
          VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct, vNatDecl]
    have hNatIota : vNatDecl.iotaDefEqs = [natIotaZeroDfK, natIotaSuccDfK] := by
      have h := vNatDecl_allDefEqs_eq
      simpa [VInductDecl.allDefEqs, hNatRest.1, hNatRest.2.1, hNatRest.2.2.1, hNatRest.2.2.2]
        using h
    have hNat2 : budKissat2.okConst vNameNat.mkRec [1] ∧
        budKissat2.okDefEq natIotaZeroDfK [1] ∧ budKissat2.okDefEq natIotaSuccDfK [1] := by
      refine ⟨?_, ?_, ?_⟩
      · simp [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl, elimUnivOfRec,
          vNameNat, vNameNatZero, vNameNatSucc, VName.mkRec, VName.appendStr, VName.mkStr1,
          VName.mkStr2, h1le7]
      · dsimp only [budKissat2, addInductBudget]
        rw [hNatIota, hNatRest.1, hNatRest.2.1, hNatRest.2.2.1, hNatRest.2.2.2]
        simp [elimUnivOfRec, vNatDecl, h1le7]
      · dsimp only [budKissat2, addInductBudget]
        rw [hNatIota, hNatRest.1, hNatRest.2.1, hNatRest.2.2.1, hNatRest.2.2.2]
        simp [elimUnivOfRec, vNatDecl, h1le7]
    have hneNB : vNameNat ≠ VName.mkStr1 "ByteArray" := VName.mkStr1_ne_of_ne (by decide)
    have hBaRest : vByteArrayDeclKw.kDefEq? = none ∧ vByteArrayDeclKw.unitEqDefEq? = none ∧
        vByteArrayDeclKw.structEtaDefEq? = some (struct1EtaDfK vNameByteArray vNameByteArrayMk) ∧
        vByteArrayDeclKw.projRedDefEqs = [struct1ProjRedDfK vNameByteArray vNameByteArrayMk] := by
      refine ⟨rfl, by simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vByteArrayDeclKw],
        ?_, ?_⟩
      · simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.isRec,
          VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.numParams, VInductDecl.indLvls,
          mkStructProjs, VExpr.hasConst, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
          VExpr.instL, VExpr.instList, VLevel.params, VLevel.inst, vByteArrayDeclKw, struct1EtaDfK,
          struct1Proj0, vNameByteArray, vNameByteArrayMk, hneNB]
      · simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, VInductDecl.isRec,
          VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.numParams, VInductDecl.indLvls,
          mkStructProjs, mkStructProj, VExpr.hasConst, VExpr.foralls, VExpr.lams, VExpr.apps,
          VExpr.bvars, VExpr.liftN, VExpr.instL, VExpr.instList, VLevel.params, VLevel.inst,
          vByteArrayDeclKw, struct1ProjRedDfK, struct1Proj0, vNameByteArray, vNameByteArrayMk,
          hneNB]
    have hBaIota : vByteArrayDeclKw.iotaDefEqs =
        [struct1IotaDfK vNameByteArray vNameByteArrayMk] := by
      have h := vByteArrayDeclKw_allDefEqs_eq
      simp only [VInductDecl.allDefEqs, hBaRest.1, hBaRest.2.1, hBaRest.2.2.1, hBaRest.2.2.2,
        Option.toList, List.append_nil] at h
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      match hi : vByteArrayDeclKw.iotaDefEqs with
      | [x] => rw [hi] at h; injection h with h1 _; subst h1; rfl
      | [] => rw [hi] at hlen; simp at hlen
      | _ :: _ :: _ => rw [hi] at hlen; simp at hlen
    have hBa5 : budKissat5.okConst vNameByteArray.mkRec [1] ∧
        budKissat5.okDefEq (struct1IotaDfK vNameByteArray vNameByteArrayMk) [1] := by
      refine ⟨?_, ?_⟩
      · simp [budKissat5, addInductBudget, VInductDecl.indNames, vByteArrayDeclKw, elimUnivOfRec,
          vNameByteArray, VName.mkRec, VName.appendStr, VName.mkStr1, h1le7]
      · dsimp only [budKissat5, addInductBudget]
        rw [hBaIota, hBaRest.1, hBaRest.2.1, hBaRest.2.2.1, hBaRest.2.2.2]
        simp [elimUnivOfRec, vByteArrayDeclKw, h1le7]
    have hLiftInd : ∀ {bud : VBudget} {decl : VInductDecl} {P : List Nat → Prop} {c : VName}
        {us : List Nat} {r1 r2 : String}, vNameRoot c = some r1.toUTF8.toList →
        (∀ x ∈ decl.allDeclaredNames, vNameRoot x = some r2.toUTF8.toList) → r1 ≠ r2 →
        bud.okConst c us → (addInductBudget (InBound := InBound7) bud decl P).okConst c us := by
      intro bud decl P c us r1 r2 h1 h2 hne hok
      have hnm := we_not_mem_decl_of_root h1 h2 hne
      have c1 : decl.indNames.contains c = false := by
        cases h : decl.indNames.contains c
        · rfl
        · exact (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h)))).elim
      have c2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c =
          false := by
        cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c
        · rfl
        · exact (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h)))).elim
      have c3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
        cases h : (decl.types.map fun it => it.name.mkRec).contains c
        · rfl
        · exact (hnm (List.mem_append_right _ (List.elem_iff.mp h))).elim
      dsimp only [addInductBudget]; rw [c1, c2, c3]; exact hok
    have hLiftIndDf : ∀ {bud : VBudget} {decl : VInductDecl} {P : List Nat → Prop} {df : VDefEq}
        {us : List Nat}, df ∉ decl.allDefEqs → bud.okDefEq df us →
        (addInductBudget (InBound := InBound7) bud decl P).okDefEq df us :=
      fun {bud decl P df us} hnm hok => by
      have h1 : ¬ (df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) := fun h =>
        hnm (by unfold VInductDecl.allDefEqs; rcases h with h | h <;> simp [h])
      have h2 : ¬ (df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
          df ∈ decl.unitEqDefEq?.toList) := fun h =>
        hnm (by unfold VInductDecl.allDefEqs; rcases h with h | h | h <;> simp [h])
      dsimp only [addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok
    have hNeDom : ∀ {df1 df2 : VDefEq} {c1 c2 : VName} {B1 B2 E1 E2 : VExpr} {r1 r2 : String},
        df1.lhs = .lam (.forallE (.const c1 []) B1) E1 →
        df2.lhs = .lam (.forallE (.const c2 []) B2) E2 →
        vNameRoot c1 = some r1.toUTF8.toList → vNameRoot c2 = some r2.toUTF8.toList →
        r1 ≠ r2 → df1 ≠ df2 := fun h1 h2 hr1 hr2 hne heq => by
      subst heq; rw [h1] at h2; injection h2 with hd _; injection hd with hc _
      injection hc with hcn _; exact we_vName_ne_root hr1 hr2 hne hcn
    have hNat3 : budKissat3.okConst vNameNat.mkRec [1] ∧
        budKissat3.okDefEq natIotaZeroDfK [1] ∧ budKissat3.okDefEq natIotaSuccDfK [1] :=
      have hNotStr : ∀ {df : VDefEq} {B E : VExpr},
          df.lhs = .lam (.forallE (.const vNameNat []) B) E → df ∉ vStringDeclKw.allDefEqs := by
        intro df B E hlam hm; rw [vStringDeclKw_allDefEqs_eq] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h
        · exact hNeDom hlam rfl (r1 := "Nat") (r2 := "String") rfl rfl (by decide) h
        · rw [h] at hlam; cases hlam
        · rw [h] at hlam; cases hlam
      ⟨hLiftInd rfl (fun x hx => by
          simp [VInductDecl.allDeclaredNames, vStringDeclKw] at hx
          rcases hx with rfl | rfl | rfl <;> rfl) (by decide) hNat2.1,
       hLiftIndDf (hNotStr rfl) hNat2.2.1, hLiftIndDf (hNotStr rfl) hNat2.2.2⟩
    have hNat4 : budKissat4.okConst vNameNat.mkRec [1] ∧
        budKissat4.okDefEq natIotaZeroDfK [1] ∧ budKissat4.okDefEq natIotaSuccDfK [1] :=
      ⟨by dsimp only [budKissat4, budAddDefn]
          rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]; exact hNat3.1,
       by dsimp only [budKissat4, budAddDefn]
          rw [ite_eq_right (fun h => by cases h)]; exact hNat3.2.1,
       by dsimp only [budKissat4, budAddDefn]
          rw [ite_eq_right (fun h => by cases h)]; exact hNat3.2.2⟩
    have hNat5 : budKissat5.okConst vNameNat.mkRec [1] ∧
        budKissat5.okDefEq natIotaZeroDfK [1] ∧ budKissat5.okDefEq natIotaSuccDfK [1] :=
      have hNotBA : ∀ {df : VDefEq} {B E : VExpr},
          df.lhs = .lam (.forallE (.const vNameNat []) B) E → df ∉ vByteArrayDeclKw.allDefEqs := by
        intro df B E hlam hm; rw [vByteArrayDeclKw_allDefEqs_eq] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h
        · exact hNeDom hlam rfl (r1 := "Nat") (r2 := "ByteArray") rfl rfl (by decide) h
        · rw [h] at hlam; cases hlam
        · rw [h] at hlam; cases hlam
      ⟨hLiftInd rfl (fun x hx => by
          simp [VInductDecl.allDeclaredNames, vByteArrayDeclKw] at hx
          rcases hx with rfl | rfl | rfl <;> rfl) (by decide) hNat4.1,
       hLiftIndDf (hNotBA rfl) hNat4.2.1, hLiftIndDf (hNotBA rfl) hNat4.2.2⟩
    have hEqRoot : ∀ x ∈ vEqDecl.allDeclaredNames, vNameRoot x = some "Eq".toUTF8.toList :=
      fun x hx => by
        simp [VInductDecl.allDeclaredNames, vEqDecl] at hx; rcases hx with rfl | rfl | rfl <;> rfl
    have hNeEq : ∀ {df : VDefEq}, df.uvars = 1 → df ∉ vEqDecl.allDefEqs := fun hu => by
      rw [vEqDecl_allDefEqs_eq]; simp
      exact ⟨(fun h => by rw [h] at hu; cases hu), (fun h => by rw [h] at hu; cases hu)⟩
    exact ⟨hLiftInd rfl hEqRoot (by decide) hNat5.1, hLiftIndDf (hNeEq rfl) hNat5.2.1,
      hLiftIndDf (hNeEq rfl) hNat5.2.2, hLiftInd rfl hEqRoot (by decide) hBa5.1,
      hLiftIndDf (hNeEq rfl) hBa5.2⟩
  obtain ⟨_, _, _, _, hTrS⟩ := trEnvCastB_kissatStrLit
  obtain ⟨hWpWf, _⟩ := we_wpDeclStrLit_wf_and_wfb "bv_solve_bytes_buf".toUTF8.data.toList
    kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
  have hWpRecC : envKissatStrLit.constants vNameNativeBinWp.mkRec =
      some ⟨1, d.recTypeExpr 0 (d.types[0]'(by simp [d, vWpDeclStrLit]))⟩ :=
    we_envStr7_le_strLit.1 _ _ ((addInduct_const_lookup hWpWf).2.2 0 (by simp [vWpDeclStrLit]))
  have hWpRecInst : (d.recTypeExpr 0 (d.types[0]'(by simp [d, vWpDeclStrLit]))).instL [.zero] =
      vWpRecPropTy (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList)
        kissatUnsatProgNat kissatFuelNat kissatWorkCap8K := by
    rw [we_wpDeclStrLit_recTy_eq]
    simp [vWpRecPropTy, VExpr.apps, VExpr.instL, VLevel.inst,
      we_trStrLit_instL, vBAExpr_instL, trNatLit_instL]
  have hWpOk : bud8.okConst vNameNativeBinWp [] ∧ bud8.okConst vNameNativeBinWpCtor [] ∧
      bud8.okConst vNameNativeBinWp.mkRec [0] := by
    have h0le7 : InBound7 0 := show (0 : Nat) ≤ 7 by decide
    have hL7 : ∀ {c us}, vNameRoot c = some "NativeBinWp".toUTF8.toList →
        (budStr7Param "bv_solve_bytes_buf".toUTF8.data.toList
          kissatUnsatProgNat kissatFuelNat kissatWorkCap8K).okConst c us →
        bud8.okConst c us := fun hrt h => by
      refine hLE.1 _ _ ?_
      dsimp only [budKissatStrLit, budStr9Param, budStr8Param, budAddDefn]
      rw [ite_eq_right (we_vName_ne_root hrt rfl (by decide)),
        ite_eq_right (we_vName_ne_root hrt rfl (by decide))]; exact h
    refine ⟨hL7 rfl ?_, hL7 rfl ?_, hL7 rfl ?_⟩ <;>
      simp [budStr7Param, addInductBudget, VInductDecl.indNames, vWpDeclStrLit, elimUnivOfRec,
        vNameNativeBinWp, vNameNativeBinWpCtor, VName.mkRec, VName.appendStr, VName.mkStr1,
        VName.mkStr2, h0le7]
  have hOkDf20 : bud8.okDefEq (vEvalBinDf 20) [] := by
    refine hLE.2 _ _ ?_
    dsimp only [budKissatStrLit, budStr9Param, budStr8Param, budAddDefn]
    rw [ite_eq_right (hNeDfLhs fun h => we_vName_ne_root
      (a := vNameEvalNativeBinRc) (b := vNameBvSolveRc) rfl rfl (by decide) (by injection h))]
    simp
  have hF := trEnvCastB_kwPinSpecs_env_facts hTrS lkenvKissatStrLit_passes_pins
  have hSP := hStrOk (by simp [hF.2.2.2.1])
  have hNP := hSP.1 (Or.inl hSP.2.1)
  have hLamD : ∀ {df : VDefEq} {r : String} {c : VName} {B1 B2 : VExpr},
      df.lhs = .lam (.forallE (.const c []) B1) B2 →
      vNameRoot c = some r.toUTF8.toList → r ≠ "String" →
      budKissat6.okDefEq df [1] → bud8.okDefEq df [1] :=
    fun {df r c B1 B2} hlam hrt hne hok =>
    have hnd : ∀ {df2 : VDefEq} {nm ls}, df2.lhs = .const nm ls → df ≠ df2 := fun h2 heq => by
      subst heq; rw [hlam] at h2; cases h2
    hL09D (hnd rfl) (hnd rfl) (hnd rfl) (hnd rfl) (hnd rfl) (hnd rfl)
      (hNotD7LamDom hlam hrt hne) (hnd rfl) (hnd rfl) hok
  have hU64Df : bud8.okDefEq vUInt64DfW [] :=
    have hneU : ∀ {df2 : VDefEq} {nm : VName} {r : String}, df2.lhs = .const nm [] →
        vNameRoot nm = some r.toUTF8.toList → r ≠ "UInt64" → vUInt64DfW ≠ df2 :=
      fun h2 hrt hr heq => we_vName_ne_root (a := vNameUInt64W) rfl hrt hr.symm (by
        have h := congrArg VDefEq.lhs heq; rw [h2] at h; injection h)
    hL09D (hneU rfl rfl (by decide)) (hneU rfl rfl (by decide)) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) (hneU rfl rfl (by decide))
      (hNotD7Uvars0 (by decide)) (hneU rfl rfl (by decide)) (hneU rfl rfl (by decide))
      hB6.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hStrOk,
    ⟨hF.1, hF.2.1, hF.2.2.1, hLe09.1 _ _ hNatRec6, hLe09.2 _ hNatDf6.1, hLe09.2 _ hNatDf6.2,
     hNP.2.1, hNP.2.2.2.1, hNP.2.2.2.2.2, h09Nat rfl hOkRec6.1,
     hLamD rfl (r := "Nat") rfl (by decide) hOkRec6.2.1,
     hLamD rfl (r := "Nat") rfl (by decide) hOkRec6.2.2.1⟩,
    ⟨hF.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1, hLe09.1 _ _ hBaRec6, hLe09.2 _ hBaDf6,
     hNP.2.1, h09BA rfl hB6.2.2.2.2.2.2.2.1, h09BA rfl hB6.2.2.2.2.2.2.2.2.1,
     h09BA rfl hOkRec6.2.2.2.1, hLamD rfl (r := "ByteArray") rfl (by decide) hOkRec6.2.2.2.2⟩,
    ⟨hF.2.2.2.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
     hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.1, hSP.2.2.2.1,
     h09BA rfl hB6.2.2.2.2.2.2.2.1,
     hL09C rfl (by decide) (by decide) (we_vName_ne_root rfl rfl (by decide)) (by decide)
       (by decide) (by decide) hB6.2.2.2.2.2.2.1,
     hU64Df, hWpOk.1, hWpOk.2.1,
     ⟨1, d.recTypeExpr 0 (d.types[0]'(by simp [d, vWpDeclStrLit])), [0], rfl, hWpRecC, hWpRecInst,
      fun _ hl => by simpa using hl, hWpOk.2.2⟩⟩,
    hOkDf20⟩

/-- **ZERO-Hypothesis Constructive Inhabitation of `v2KissatToCic_of_trEnvCastB_pins_ctorProof` on
Concrete 12-Pin `(envKissatStrLit, lkenvKissatStrLit)` + `eUnsat` (`∀ x y : BitVec 1,
((x &&& y) ||| x) = x`)!**
Proves with **0 hypotheses**:
1. `WFStd3CastB (fun k => k ≤ 8)`, `TrEnvCastB`, `lkSfEnvPassesPins (kwPinSpecs 8192 20)`, and
   `V2KissatPinnedEnvRecsOk` all hold on `(bud8, envKissatStrLit, lkenvKissatStrLit)`,
2. `eUnsat` translates to `eUnsatV` with `HasTypeCastB ... eUnsatV UInt64`,
3. Calling `v2KissatToCic_of_trEnvCastB_pins_ctorProof` on any live hit `V2KissatLiveNb5Hit` on
   `eUnsat` constructs `V2MvKissatCicHitB8`, `V2DynHitSoundB8`, `IsDefEqCastB ... eUnsatV
   (trNatLit 20) Nat`, AND `LkDefEqRel lkenvKissatStrLit eUnsat (.lit (.natVal 20))`! -/
theorem v2KissatToCic_concrete_inhabited :
    let eUnsat : LkExpr := lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
      [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
       lkV2BaMkApp (.lit (.natVal kissatUnsatProgNat)),
       lkV2BaMkApp (.lit (.natVal kissatFuelNat)),
       .lit (.natVal kissatWorkCap8K),
       .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []]
    let eUnsatV : VExpr := VExpr.apps (.const vNameEvalNativeBinRc [])
      [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
       vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K,
       .const vNameNativeBinWpCtor []]
    let mvM : UnivModeVBlob :=
      { rslWpName := none, evalWpName := some (lkStrName1 "evalNativeBinRc")
      , resOkHead := none, prodMkHead := none, csWithinHead := none
      , csHead := some (.const (lkStrName1 "NativeBinWp") [])
      , pins := (kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
    ∃ budSub8 bud8,
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 envKissatStrLit ocKissat10 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 envKissatStrLit ocKissat10 lkenvKissatStrLit ∧
      lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20) ∧
      V2KissatPinnedEnvRecsOk bud8 envKissatStrLit ∧
      TrExprS envKissatStrLit lkenvKissatStrLit [] .empty eUnsat eUnsatV ∧
      HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
        eUnsatV (.const vNameUInt64W []) ∧
      IsDefEqCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
        eUnsatV (trNatLit 20) (.const vNameNat []) ∧
      LkDefEqRel lkenvKissatStrLit eUnsat (.lit (.natVal 20)) ∧
      (∀ H' res, V2KissatLiveNb5Hit lkenvKissatStrLit mvM H' eUnsat res →
        V2MvKissatCicHitB8 v2KissatLitNbCodec bud8 envKissatStrLit ocKissat10
          lkenvKissatStrLit (fun _ => 0) [] .empty
          (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eUnsat res ∧
        V2DynHitSoundB8 (bud := bud8) (env := envKissatStrLit) (oc := ocKissat10)
          (lkenv := lkenvKissatStrLit) (v := fun _ => 0) (lps := []) (Δ := .empty)
          (lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20)) H' eUnsat res) := by
  dsimp only
  obtain ⟨budSub8, bud8, _, hBudLE, hTr⟩ := trEnvCastB_kissatStrLit
  have hPass := lkenvKissatStrLit_passes_pins
  have hRecs := v2KissatPinnedEnvRecsOk_kissatStrLit hBudLE
  have htrU : TrExprS envKissatStrLit lkenvKissatStrLit [] .empty
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
        [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
         lkV2BaMkApp (.lit (.natVal kissatUnsatProgNat)),
         lkV2BaMkApp (.lit (.natVal kissatFuelNat)),
         .lit (.natVal kissatWorkCap8K),
         .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []])
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K,
         .const vNameNativeBinWpCtor []]) :=
    .app (.app (.app (.app (.app (.const rfl) .lit) (.app (.const rfl) .lit))
      (.app (.const rfl) .lit)) .lit) (.const rfl)
  have hStr := hRecs.1
  have hNat := hRecs.2.1
  have hBa := hRecs.2.2.1
  have hWp := hRecs.2.2.2.1
  have hF := trEnvCastB_kwPinSpecs_env_facts hTr hPass
  have hOkEv8 : bud8.okConst vNameEvalNativeBinRc [] := by
    refine hBudLE.1 _ _ ?_
    dsimp only [budKissatStrLit, budStr9Param, budStr8Param, budAddDefn]
    rw [ite_eq_right (we_vName_ne_root rfl rfl (by decide))]; simp
  have hEvT : HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (.const vNameEvalNativeBinRc []) vEvalBinTy :=
    .constDF hF.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
      .nil hOkEv8
  have hSymT : HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) (.const vNameString []) :=
    UnivMetaCicCore.str_lit_ty_of_stdString hStr (by simp [hWp.1]) _ (fun _ => 0)
  have hNatT : ∀ n, HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (trNatLit n) (.const vNameNat []) := fun n => by
    induction n with
    | zero =>
      exact .constDF hNat.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) .nil hNat.2.2.2.2.2.2.2.1
    | succ k ih =>
      exact .appDF (.constDF hNat.2.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) .nil hNat.2.2.2.2.2.2.2.2.1) ih
  have hBaT : ∀ n, HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (vBAExpr n) (.const vNameByteArray []) := fun n =>
    .appDF (.constDF hBa.2.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
      (fun _ h => (List.not_mem_nil h).elim) .nil hBa.2.2.2.2.2.2.2.1) (hNatT n)
  have hU64EqNat : IsDefEqCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
    simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
      IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud8) (env := envKissatStrLit)
        (oneCtor := ocKissat10) (U := 0) (v := fun _ => 0) (Γ := []) (ls := [])
        hWp.2.2.2.1 rfl (fun _ h => (List.not_mem_nil h).elim) hWp.2.2.2.2.2.2.2.2.2.1
  have hWT : HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (trNatLit kissatWorkCap8K) (.const vNameUInt64W []) :=
    .defeq (u := .succ .zero) (by simp [VLevel.eval]) (.symm hU64EqNat) (hNatT kissatWorkCap8K)
  have hCtorT : HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (.const vNameNativeBinWpCtor [])
      (VExpr.apps (.const vNameNativeBinWp [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K]) := by
    simpa [HasTypeCastB, VExpr.apps, VExpr.instL, we_trStrLit_instL, vBAExpr_instL,
      trNatLit_instL] using
      IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := bud8) (env := envKissatStrLit)
        (oneCtor := ocKissat10) (U := 0) (v := fun _ => 0) (Γ := []) (ls1 := []) (ls2 := [])
        hWp.2.2.2.2.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) .nil hWp.2.2.2.2.2.2.2.2.2.2.2.1
  have hEUnsatTy : HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K,
         .const vNameNativeBinWpCtor []]) (.const vNameUInt64W []) := by
    have h1 := IsDefEqCastB.appDF hEvT hSymT
    simp [VExpr.apps, VExpr.inst, we_trStrLit_liftN] at h1
    have h2 := IsDefEqCastB.appDF h1 (hBaT kissatUnsatProgNat)
    simp [VExpr.inst, we_trStrLit_inst, vBAExpr_liftN] at h2
    have h3 := IsDefEqCastB.appDF h2 (hBaT kissatFuelNat)
    simp [VExpr.inst, we_trStrLit_inst, vBAExpr_inst, vBAExpr_liftN] at h3
    have h4 := IsDefEqCastB.appDF h3 hWT
    simp [VExpr.inst, we_trStrLit_inst, vBAExpr_inst, trNatLit_liftN] at h4
    have h5 := IsDefEqCastB.appDF h4 hCtorT
    simpa [HasTypeCastB, VExpr.apps, VExpr.inst] using h5
  have hDef20 : IsDefEqCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K,
         .const vNameNativeBinWpCtor []]) (trNatLit 20) (.const vNameNat []) :=
    v2Nb5_evalNativeBinRc_delta_beta_castB hTr hNat hWp hPass hRecs.2.2.2.2 hSymT
      (hBaT kissatUnsatProgNat) (hBaT kissatFuelNat) hWT hCtorT
  refine ⟨budSub8, bud8, hTr.wf_cast, hTr, hPass, hRecs, htrU, hEUnsatTy, hDef20,
    v2Nb5_evalNativeBinRc_lkDefEqRel hPass _ _ _ _ _, fun H' res hLiveHit => ?_⟩
  have hCic := v2KissatToCic_of_trEnvCastB_pins_ctorProof hTr hPass hRecs rfl hLiveHit htrU
    hEUnsatTy (Or.inl rfl) fun symBs b0 b1 workCap proofExpr heEq => by
      dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
        lkV2BaMkApp] at heEq
      injection heEq with h1 hPrf; injection h1 with h2 _; injection h2 with h3 _
      injection h3 with h4 _; injection h4 with _ hSym; injection hSym with hLit
      injection hLit with hBs; exact ⟨hBs.symm, hPrf.symm⟩
  exact ⟨hCic, (v2MvKissatCicHitB8_to_dynHitSound hTr hCic).1⟩

end

#assert_std3 vCharTyW
#assert_std3 vCharValW
#assert_std3 vCharDfW
#assert_std3 vCharOfNatTyW
#assert_std3 vCharOfNatValW
#assert_std3 vCharOfNatDfW
#assert_std3 vListTyW
#assert_std3 vListValW
#assert_std3 vListDfW
#assert_std3 vListNilTyW
#assert_std3 vListNilValW
#assert_std3 vListNilDfW
#assert_std3 vListConsTyW
#assert_std3 vListConsValW
#assert_std3 vListConsDfW
#assert_std3 vStrOfListTyW
#assert_std3 vStrOfListValW
#assert_std3 vStrOfListDfW
#assert_std3 envStr1
#assert_std3 budStr1
#assert_std3 envStr2
#assert_std3 budStr2
#assert_std3 envStr3
#assert_std3 budStr3
#assert_std3 envStr4
#assert_std3 budStr4
#assert_std3 envStr5
#assert_std3 budStr5
#assert_std3 envStr6
#assert_std3 budStr6
#assert_std3 vWpDeclStrLit
#assert_std3 vBvSolveStrTy
#assert_std3 vBvSolveStrVal
#assert_std3 vBvSolveStrDf
#assert_std3 envStr7Param
#assert_std3 budStr7Param
#assert_std3 envStr8Param
#assert_std3 budStr8Param
#assert_std3 envStr9Param
#assert_std3 budStr9Param
#assert_std3 envKissatStrLit
#assert_std3 budKissatStrLit
#assert_std3 we_renameCtor1XtoA
#assert_std3 lkenvKissatStrLit
#assert_std3 wfStd3CastB7_envStr9Param
#assert_std3 wfStd3CastB7_kissatStrLit
#assert_std3 trEnvCastB_kissatStrLit
#assert_std3 lkenvKissatStrLit_passes_pins
#assert_std3 v2KissatPinnedEnvRecsOk_kissatStrLit
#assert_std3 v2KissatToCic_concrete_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWitEnv
