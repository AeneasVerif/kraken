/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWitEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiDom
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Constructive 15-Decl Witness Environment & 3-Circuit 0-Hyp Instantiations
(`SingleFile/UnivV2ArbCircuitKissatWitEnv`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Arbitrary-Circuit 15-Decl Prelude Environment (`budArbKissat`, `envArbKissat`,
   `lkenvArbKissat`):**
   parameterized by ANY `(progNat fuelNat workCap stubRet : Nat)` and proved to satisfy:
   - `WFStd3CastB7` (`wfStd3CastB7_arbKissat`) & unconditional `<= std3` consistency
     `¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) ... (.const stdFalseName [])`
     (`wfStd3CastB7_arbKissat_consistent`),
   - `TrEnvCastB (fun k => k ≤ 8)` (`trEnvCastB_arbKissat`),
   - `EnvFreshAligned` (`envFreshAligned_arbKissat`),
   - `lkSfEnvPassesPins (kwPinSpecsArb ...)` (`lkenvArbKissat_passes_pins`),
   - `V2ArbKissatPinnedEnvRecsOk` (`v2ArbKissatPinnedEnvRecsOk_arbKissat`),
   - `v2ArbKissat_concrete_inhabited`: constructive inhabitation of
     `v2ArbKissatToCic_of_trEnvCastB_pins_ctorProof` + `v2ArbKissatHitB8_to_dynHitSound` for
     ANY fitting `(progBytes, fuelBytes, workCap)`!
2. **Concrete 0-Hyp Instantiations on ALL THREE Real Circuits (`workCap = 8192`):**
   - **`v2ArbKissat_xorSelf_0hyp`**: `kissatXorSelfProgBytes` (`144` B,
     `¬((x : BitVec 8) ^ x = 0#8)` — real 8-bit BitVec XOR-self UNSAT identity!),
   - **`v2ArbKissat_unsat_0hyp`**: `kissatUnsatProgBytes` (`168` B,
     `¬(((x : BitVec 1) &&& y) ||| x = x)` — UNSAT with `rc = 20#64` pinned!),
   - **`v2ArbKissat_sat_negControl_0hyp`**: `kissatSatProgBytes` (`104` B, `(x : BitVec 8) = 0#8`
     — real SAT negative control proving `¬ kissatSatExpr.Unsat`, `rc ≠ 20#64`, and
     `¬ IsDefEqCastB ... eSatV (trNatLit 20) Nat`!).
3. **MR 223 / MR 226 `v2PiLpiStream` Arbitrary-Circuit Prelude Acceptance:**
   - `v2ArbKissatPreludeDecls`, `v2ArbKissatPreludeLksfBytes`, and
     `v2ArbKissatPrelude_decode_and_v2PiLpiStream` proving `decodeLksfStream` + `v2PiLpiStream`
     acceptance for ANY `(progNat, fuelNat, workCap, stubRet)` — instantiated concretely on
     `kissatXorSelfProgBytes`, `kissatUnsatProgBytes`, AND `kissatSatProgBytes`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatWitEnv

open Std.Tactic.BVDecide
open LeanQbe.T hiding VEnv
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open Core.Spec Env.Spec Env.ProofsWhnf Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Cert Spec.Consistency Spec.TcEnvMetaCastCore
open ByteSemBridge
open ConcreteWitnesses
open KissatWitness
open NativeBinWp NativeBinMulti
open UnivDecodeHelpersWp (UnivModeVBlob)
open UnivKissat10ModeVStepsAccel
open UnivTcFullCicBase (WFStd3CastB wfStd3CastB_consistent_bounded)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMetaIndPreserveBase UnivMetaIndPreserveStepCore
open UnivMetaIndPreserveWitnessHelpers
open UnivMetaIndPreserveWitness
open UnivMetaCicCore (StdStringPreludeOk)
open UnivKissatGEnvEnv UnivKissatGEnvTrEnv
open UnivV2AccelSoundBase (lkV2BaMkApp lkV2Nb5TriggerExpr)
open UnivV2PinDynSem
open UnivV2PinDynCb (V2DynHitSoundB8)
open UnivV2KissatSoundCb (V2KissatLiveNb5Hit)
open UnivV2LiveKissatToCicBase (v2KissatLitNbCodec)
open UnivV2LiveKissatToCicWitEnv
open UnivV2All5ZeroHypDom (v2All5ZeroHypFalseDecl)
open UnivV2MultiIndQuotDom
  (v2MiqNatDecl v2MiqStringDecl v2MiqByteArrayDecl v2MiqEqDecl)
open UnivV2PostIndDom (v2PiUInt64Decl)
open UnivV2PostIndLitDom
  (v2LitCharDecl v2LitCharOfNatDecl v2LitListDecl v2LitListNilDecl
   v2LitListConsDecl v2LitStringOfListDecl v2LitBvSolveRcDecl
   v2LitKissatNames v2LitKissatLevels v2LitKissatFullPreludeDeclEncs)
open UnivV2PostIndLpiDom (v2PiLpiStream)
open UnivV2ArbCircuitKissatPin
open UnivV2ArbCircuitKissatBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitKissatWitEnv leaked arch imports: {arch.toList}"

/-! ## 1. Parameterized 15-Decl Environment Definitions -/

public section

/-- Parameterized 15-declaration `Spec.VEnv` passing ALL `12` pins of
`mvKissatCicArb progNat fuelNat workCap stubRet` with raw `trStrLit "bv_solve_bytes_buf"`. -/
@[expose] def envArbKissat (progNat fuelNat workCap stubRet : Nat) : Spec.VEnv :=
  envStr9Param "bv_solve_bytes_buf".toUTF8.data.toList progNat fuelNat workCap stubRet

/-- Parameterized headroom-7 `VBudget` for `envArbKissat progNat fuelNat workCap stubRet`. -/
@[expose] def budArbKissat (progNat fuelNat workCap stubRet : Nat) : VBudget :=
  budStr9Param "bv_solve_bytes_buf".toUTF8.data.toList progNat fuelNat workCap stubRet

/-- Parameterized `LkEnv` counterpart of `envArbKissat progNat fuelNat workCap stubRet`. -/
@[expose] def lkenvArbKissat (progNat fuelNat workCap stubRet : Nat) : LkEnv :=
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
    (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal progNat))))
    (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal fuelNat))))
    (.lit (.natVal workCap))) (.const (lkStrName2 "NativeBinWp" "mk_bv_unsat") [])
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
        , value := kwPinEvalNbVal stubRet, hints := .regularHint 2#32, safety := .safeDef
        , all := [] })
    , (lkStrName2 "NativeBinWp" "rec", .recInfo
        { toConstantVal :=
            { name := lkStrName2 "NativeBinWp" "rec", levelParams := [lkStrName1 "u"]
            , type := eRecTy }
        , all := [lkStrName1 "NativeBinWp"], numParams := 0, numIndices := 4, numMotives := 1
        , numMinors := 1, rules := [], k := true, isUnsafe := false })
    , (lkStrName2 "NativeBinWp" "mk_bv_unsat", .ctorInfo
        { toConstantVal :=
            { name := lkStrName2 "NativeBinWp" "mk_bv_unsat", levelParams := []
            , type := kwPinWpCtorTypeArb progNat fuelNat workCap }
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

/-- Parameterized 15-declaration `bs_kissat_strlit_prelude` list for arbitrary
`(progNat fuelNat workCap stubRet : Nat)`. -/
@[expose] def v2ArbKissatPreludeDecls (progNat fuelNat workCap stubRet : Nat) : List LkDecl :=
  let eStr := LkExpr.const (lkStrName1 "String") []
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let dWp : LkDecl := .inductDecl [] 0
    [{ name := lkStrName1 "NativeBinWp"
     , type := .forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
         (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64 (.sort .zero) .default)
           .default) .default) .default
     , ctors := [{ name := lkStrName2 "NativeBinWp" "mk_bv_unsat"
                 , type := kwPinWpCtorTypeArb progNat fuelNat workCap }] }] false
  let dEv : LkDecl := .defnDecl
    { toConstantVal :=
        { name := lkStrName1 "evalNativeBinRc", levelParams := [], type := kwPinEvalNbType }
    , value := kwPinEvalNbVal stubRet, hints := .regularHint 2#32, safety := .safeDef, all := [] }
  [ v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2PiUInt64Decl,
    v2MiqByteArrayDecl, v2MiqEqDecl, v2LitCharDecl, v2LitCharOfNatDecl,
    v2LitListDecl, v2LitListNilDecl, v2LitListConsDecl, v2LitStringOfListDecl,
    dWp, dEv, v2LitBvSolveRcDecl ]

/-- Parameterized 15-declaration `bs_kissat_strlit_prelude` `.lksf` stream bytes. -/
@[expose] def v2ArbKissatPreludeLksfBytes (progNat fuelNat workCap stubRet : Nat) : List UInt8 :=
  let exprs : List KwExprEnc :=
    kwBaseExprs "bv_solve_bytes_buf" progNat fuelNat workCap stubRet stubRet ++
      [ .base (.const 26 []), .base (.forallE 17 2 84), .base (.lam 17 2 10)
      , .base (.sort 3), .base (.forallE 25 87 87), .base (.forallE 17 10 11)
      , .base (.lam 25 87 89), .base (.const 28 [2]), .base (.app 91 10)
      , .base (.forallE 25 87 92), .base (.lam 17 10 10), .base (.lam 25 87 94)
      , .base (.app 91 11), .base (.app 91 12), .base (.forallE 18 96 97)
      , .base (.forallE 17 10 98), .base (.forallE 25 87 99), .base (.lam 18 96 10)
      , .base (.lam 17 10 101), .base (.lam 25 87 102), .base (.const 28 [0])
      , .base (.app 104 84), .base (.forallE 17 105 4), .base (.const 3 [])
      , .base (.const 6 []), .base (.app 108 107), .base (.lam 17 105 109) ]
  kwEncLksfStream v2LitKissatNames v2LitKissatLevels exprs v2LitKissatFullPreludeDeclEncs

end

/-! ## 2. Private Symbolic Helpers for `envArbKissat`, `lkenvArbKissat`, & `v2ArbKissatPrelude` -/

private theorem akw_vName_ne_root {a b : VName} {ra rb : String}
    (ha : vNameRoot a = some ra.toUTF8.toList) (hb : vNameRoot b = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : a ≠ b :=
  fun heq => hne (String.toUTF8_toList_inj (Option.some.inj (ha.symm.trans (heq ▸ hb))))

private theorem akw_trStrLit_liftN (bs : List UInt8) (n c : Nat) :
    (trStrLit bs).liftN n c = trStrLit bs :=
  VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le c) (trStrLit_wf 0 0 bs).2)

private theorem akw_trStrLit_inst (bs : List UInt8) (a : VExpr) (k : Nat) :
    (trStrLit bs).inst a k = trStrLit bs := by
  unfold trStrLit; dsimp only; simp only [VExpr.inst]; congr 1
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.inst, UnivKissatGEnvEnv.trNatLit_inst, ih]

private theorem akw_trStrLit_instL (bs : List UInt8) (ls : List VLevel) :
    (trStrLit bs).instL ls = trStrLit bs := by
  unfold trStrLit; dsimp only; simp only [VExpr.instL, List.map_nil]; congr 1
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.instL, VLevel.inst, UnivKissatGEnvEnv.trNatLit_instL, ih]

private theorem akw_envStr7_const_eq (progNat fuelNat workCap : Nat) (nm : VName) :
    let d := vWpDeclStrLit "bv_solve_bytes_buf".toUTF8.data.toList progNat fuelNat workCap
    (envStr7Param "bv_solve_bytes_buf".toUTF8.data.toList progNat fuelNat workCap).constants nm =
      if nm = vNameNativeBinWp.mkRec then
        some ⟨1, d.recTypeExpr 0 (d.types[0]'(by simp [d, vWpDeclStrLit]))⟩
      else if nm = vNameNativeBinWpCtor then
        some ⟨0, VExpr.apps (.const vNameNativeBinWp [])
          [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
           vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap]⟩
      else if nm = vNameNativeBinWp then
        some ⟨0, wpIndTyK⟩
      else
        envStr6.constants nm := rfl

private theorem akw_envArb_const_eq (progNat fuelNat workCap stubRet : Nat) (nm : VName) :
    let d := vWpDeclStrLit "bv_solve_bytes_buf".toUTF8.data.toList progNat fuelNat workCap
    (envArbKissat progNat fuelNat workCap stubRet).constants nm =
      if nm = vNameBvSolveRc then
        some ⟨0, vBvSolveStrTy "bv_solve_bytes_buf".toUTF8.data.toList⟩
      else if nm = vNameEvalNativeBinRc then
        some ⟨0, vEvalBinTy⟩
      else if nm = vNameNativeBinWp.mkRec then
        some ⟨1, d.recTypeExpr 0 (d.types[0]'(by simp [d, vWpDeclStrLit]))⟩
      else if nm = vNameNativeBinWpCtor then
        some ⟨0, VExpr.apps (.const vNameNativeBinWp [])
          [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
           vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap]⟩
      else if nm = vNameNativeBinWp then
        some ⟨0, wpIndTyK⟩
      else if nm = vNameStringOfList then some ⟨0, vStrOfListTyW⟩
      else if nm = vNameListCons then some ⟨1, vListConsTyW⟩
      else if nm = vNameListNil then some ⟨1, vListNilTyW⟩
      else if nm = vNameList then some ⟨1, vListTyW⟩
      else if nm = vNameCharOfNat then some ⟨0, vCharOfNatTyW⟩
      else if nm = vNameChar then some ⟨0, vCharTyW⟩
      else envKissat6.constants nm := by
  dsimp only [envArbKissat, envStr9Param, envStr8Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  by_cases h1 : nm = vNameBvSolveRc
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : nm = vNameEvalNativeBinRc
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      rw [akw_envStr7_const_eq]
      by_cases h3 : nm = vNameNativeBinWp.mkRec
      · simp [h3]
      · by_cases h4 : nm = vNameNativeBinWpCtor
        · simp [h4]
        · by_cases h5 : nm = vNameNativeBinWp
          · simp [h5]
          · simp [h3, h4, h5, envStr6, envStr5, envStr4, envStr3, envStr2, envStr1,
              Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]

private theorem akw_envArb_defeqs_of_str6 (progNat fuelNat workCap stubRet : Nat)
    {df : VDefEq} (h : envStr6.defeqs df) :
    (envArbKissat progNat fuelNat workCap stubRet).defeqs df := by
  have h7 : (envStr7Param "bv_solve_bytes_buf".toUTF8.data.toList progNat fuelNat workCap).defeqs
      df :=
    Or.inl h
  exact Or.inl (Or.inl h7)

private theorem akw_envArb_defeqs_of_kissat6 (progNat fuelNat workCap stubRet : Nat)
    {df : VDefEq} (h : envKissat6.defeqs df) :
    (envArbKissat progNat fuelNat workCap stubRet).defeqs df :=
  akw_envArb_defeqs_of_str6 progNat fuelNat workCap stubRet
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))

private theorem akw_wpDeclStrLit_recTy_eq (progNat fuelNat workCap : Nat) :
    let d := vWpDeclStrLit "bv_solve_bytes_buf".toUTF8.data.toList progNat fuelNat workCap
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
          [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList, vBAExpr progNat, vBAExpr fuelNat,
           trNatLit workCap, .const vNameNativeBinWpCtor []]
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
    akw_trStrLit_liftN, akw_trStrLit_instL, vBAExpr_liftN, vBAExpr_instL,
    UnivKissatGEnvEnv.trNatLit_liftN, UnivKissatGEnvEnv.trNatLit_instL]

private theorem akw_lkEnv_find?_mem {lkenv : LkEnv} {nm : LkName} {ci : LkConstInfo}
    (hf : lkenv.find? nm = some ci) : (nm, ci) ∈ lkenv.constants := by
  obtain ⟨⟨nm', ci'⟩, hlf, hci⟩ := Option.map_eq_some_iff.mp hf
  have hbeq := List.find?_some hlf; dsimp only at hbeq
  have hnm : nm' = nm := beq_iff_eq.mp hbeq
  subst hnm; cases hci; exact List.mem_of_find?_eq_some hlf

private theorem akw_lkEnv_find?_none_ne {lkenv : LkEnv} {nm k : LkName} {ci : LkConstInfo}
    (hf : lkenv.find? nm = none) (hm : (k, ci) ∈ lkenv.constants) : nm ≠ k := by
  intro heq; subst heq
  unfold LkEnv.find? at hf
  cases hlf : lkenv.constants.find? (fun p => p.1 == nm) with
  | some p => rw [hlf] at hf; cases hf
  | none =>
    have := List.find?_eq_none.mp hlf (nm, ci) hm
    simp at this

private def akw_mkLkN : List String → LkName
  | [] => .anonymous
  | s :: rest => .str (akw_mkLkN rest) s.toUTF8.toList

private theorem akw_mkLkN_inj : Function.Injective akw_mkLkN := by
  intro l1 l2 h
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp [akw_mkLkN] at h
  | cons a as ih =>
    cases l2 with
    | nil => simp [akw_mkLkN] at h
    | cons b bs =>
      simp only [akw_mkLkN] at h; injection h with h1 h2
      exact congr (congrArg List.cons (String.toUTF8_toList_inj h2)) (ih h1)

private theorem akw_list_nodup_map {α β : Type} {f : α → β} (hf : Function.Injective f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨x, hx, hfx⟩ => hl.1 (hf hfx ▸ hx), ih hl.2⟩

private theorem akw_lkEnv_find?_of_mem_nodup {cs : List (LkName × LkConstInfo)} {qi : Bool}
    {tl : Nat} (hnd : (cs.map Prod.fst).Nodup) {nm : LkName} {ci : LkConstInfo}
    (hm : (nm, ci) ∈ cs) :
    ({ constants := cs, quotInit := qi, trustLevel := tl } : LkEnv).find? nm = some ci := by
  induction cs with
  | nil => cases hm
  | cons hd rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [LkEnv.find?, List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · simp
    · have hne : hd.1 ≠ nm := fun heq => hnd.1 ⟨(nm, ci), htl, heq.symm⟩
      simp only [beq_eq_false_iff_ne.mpr hne]; exact ih hnd.2 htl

private theorem akw_lkenvArbKissat_nodup (progNat fuelNat workCap stubRet : Nat) :
    ((lkenvArbKissat progNat fuelNat workCap stubRet).constants.map Prod.fst).Nodup := by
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
  have hmap : (lkenvArbKissat progNat fuelNat workCap stubRet).constants.map Prod.fst =
      ([["bvSolveRc"], ["evalNativeBinRc"], ["rec", "NativeBinWp"],
        ["mk_bv_unsat", "NativeBinWp"], ["NativeBinWp"], ["ofList", "String"],
        ["cons", "List"], ["nil", "List"], ["List"], ["ofNat", "Char"], ["Char"],
        ["rec", "Eq"], ["refl", "Eq"], ["Eq"], ["rec", "ByteArray"], ["mk", "ByteArray"],
        ["ByteArray"], ["UInt64"], ["rec", "String"], ["mk", "String"], ["String"],
        ["rec", "Nat"], ["succ", "Nat"], ["zero", "Nat"], ["Nat"],
        ["rec", "False"], ["False"]] : List (List String)).map akw_mkLkN := by
    simp only [lkenvArbKissat, List.map_append, List.map_map, Function.comp_def, hf]
    rfl
  rw [hmap]; exact akw_list_nodup_map akw_mkLkN_inj htags

private theorem akw_lkenvKissat6_nodup :
    (lkenvKissat6.constants.map Prod.fst).Nodup := by
  have htags : ([["rec", "Eq"], ["refl", "Eq"], ["Eq"], ["rec", "ByteArray"], ["mk", "ByteArray"],
      ["ByteArray"], ["UInt64"], ["rec", "String"], ["mk", "String"], ["String"],
      ["rec", "Nat"], ["succ", "Nat"], ["zero", "Nat"], ["Nat"],
      ["rec", "False"], ["False"]] : List (List String)).Nodup := by decide
  exact akw_list_nodup_map akw_mkLkN_inj htags

private def akw_isSimpleExpr : LkExpr → Prop
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a | .lam _ f a _ | .forallE _ f a _ => akw_isSimpleExpr f ∧ akw_isSimpleExpr a
  | .mdata _ e => akw_isSimpleExpr e
  | .mvar _ | .letE _ _ _ _ _ | .proj _ _ _ => False

private theorem akw_trExprS_simple_mono {env1 env2 : Spec.VEnv} {lkenv1 lkenv2 : LkEnv}
    {lps Δ e v} (hs : akw_isSimpleExpr e) (h : TrExprS env1 lkenv1 lps Δ e v) :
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

private theorem akw_envKissat6_le_arb (progNat fuelNat workCap stubRet : Nat) :
    envKissat6.LE (envArbKissat progNat fuelNat workCap stubRet) := by
  refine ⟨fun c ci hc => ?_, fun df hd => akw_envArb_defeqs_of_kissat6 _ _ _ _ hd⟩
  have hNe : ∀ (x : VName), envKissat6.constants x = none → c ≠ x := fun x hx heq => by
    subst heq; rw [hx] at hc; cases hc
  have hFrStrOfL : envKissat6.constants vNameStringOfList = none := by
    have h1 : vNameStringOfList ≠ vNameString :=
      VName.mkStr2_ne_mkStr1 "String" "ofList" "String"
    have h2 : vNameStringOfList ≠ vNameStringMk := VName.mkStr2_ne_of_snd_ne (by decide)
    have h3 : vNameStringOfList ≠ vNameString.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    rw [envKissat6_const_eq, envKissat5_const_eq, envKissat4_const_eq, envKissat3_const_eq,
      envKissat2_const_eq, envKissat1_const_eq]
    repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
    rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
    repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
  have hFrRoot : ∀ (x : VName) (r : String), vNameRoot x = some r.toUTF8.toList →
      r ≠ "False" → r ≠ "Nat" → r ≠ "String" → r ≠ "UInt64" → r ≠ "ByteArray" → r ≠ "Eq" →
      envKissat6.constants x = none := fun x r hr h1 h2 h3 h4 h5 h6 =>
    envKissat6_fresh_of_root hr h1 h2 h3 h4 h5 h6
  rw [akw_envArb_const_eq]
  rw [ite_eq_right (hNe _ (hFrRoot _ "bvSolveRc" rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))),
      ite_eq_right (hNe _ (hFrRoot _ "evalNativeBinRc" rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))),
      ite_eq_right (hNe _ (hFrRoot _ "NativeBinWp" rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))),
      ite_eq_right (hNe _ (hFrRoot _ "NativeBinWp" rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))),
      ite_eq_right (hNe _ (hFrRoot _ "NativeBinWp" rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))),
      ite_eq_right (hNe _ hFrStrOfL),
      ite_eq_right (hNe _ (hFrRoot _ "List" rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))),
      ite_eq_right (hNe _ (hFrRoot _ "List" rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))),
      ite_eq_right (hNe _ (hFrRoot _ "List" rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))),
      ite_eq_right (hNe _ (hFrRoot _ "Char" rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))),
      ite_eq_right (hNe _ (hFrRoot _ "Char" rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)))]
  exact hc

private theorem akw_trExprS_kissat6_in_arb (progNat fuelNat workCap stubRet : Nat) :
    ∀ nm ci, (nm, ci) ∈ lkenvKissat6.constants.map we_renameCtor1XtoA →
      ∃ vc : VConstant,
        (envArbKissat progNat fuelNat workCap stubRet).constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧
        vc.uvars = ci.toConstantVal.levelParams.length ∧
        TrExprS (envArbKissat progNat fuelNat workCap stubRet)
          (lkenvArbKissat progNat fuelNat workCap stubRet)
          ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type := by
  obtain ⟨_, _, _, _, hTr6⟩ := trEnvCastB_kissat6
  have hle := akw_envKissat6_le_arb progNat fuelNat workCap stubRet
  have hSimp6 : ∀ nm0 ci0, (nm0, ci0) ∈ lkenvKissat6.constants →
      akw_isSimpleExpr ci0.toConstantVal.type := by
    intro nm0 ci0 hm0
    simp only [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3, lkenvKissat2, lkenvKissat1,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm0
    rcases hm0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ <;> simp [akw_isSimpleExpr, LkConstInfo.toConstantVal, lkNatIndValW, lkNatZeroValW,
        lkNatSuccValW, lkNatRecValW, lkStruct1IndValK, lkStruct1MkValK, lkStruct1RecValK,
        lkUInt64DefnValK, lkEqRecValW, lkEqReflValW, lkEqIndValW, lkFalseRecValK, lkFalseIndValK]
  intro nm ci hmem
  obtain ⟨⟨nm0, ci0⟩, hmem0, hEq⟩ := List.mem_map.mp hmem
  obtain ⟨vc, hvc, hnd, huv, htr⟩ :=
    hTr6.consts_tr nm0 ci0 (akw_lkEnv_find?_of_mem_nodup akw_lkenvKissat6_nodup hmem0)
  have htr' := akw_trExprS_simple_mono
    (env2 := envArbKissat progNat fuelNat workCap stubRet)
    (lkenv2 := lkenvArbKissat progNat fuelNat workCap stubRet) (hSimp6 nm0 ci0 hmem0) htr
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

private theorem akw_opt_bind_eq {α β : Type _} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem akw_sfEvalExprsRev_one_len (ns : List LkName) (ls : List LkLevel)
    (e : SfExprEnc) (len : Nat) (acc r : List LkExpr)
    (h : sfEvalExprsRev ns ls [e] len acc = some r) : r.length = acc.length + 1 := by
  cases e with
  | bvar _ => simp [sfEvalExprsRev] at h; subst h; rfl
  | sort li =>
    simp only [sfEvalExprsRev] at h
    rcases akw_opt_bind_eq h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | const ni lvs =>
    simp only [sfEvalExprsRev] at h
    rcases akw_opt_bind_eq h with ⟨_, _, h⟩
    by_cases hgt : lvs.length > 256
    · simp only [hgt, ↓reduceIte] at h; cases h
    · simp only [hgt, ↓reduceIte] at h
      rcases akw_opt_bind_eq h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | app fi ai =>
    simp only [sfEvalExprsRev] at h
    rcases akw_opt_bind_eq h with ⟨_, _, h⟩; rcases akw_opt_bind_eq h with ⟨_, _, h⟩
    injection h with h; subst h; rfl
  | lam ni ti bi _ | forallE ni ti bi _ =>
    simp only [sfEvalExprsRev] at h
    rcases akw_opt_bind_eq h with ⟨_, _, h⟩; rcases akw_opt_bind_eq h with ⟨_, _, h⟩
    rcases akw_opt_bind_eq h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | litNat _ | litNatBig _ => simp [sfEvalExprsRev] at h; subst h; rfl

private theorem akw_kwEvalExprsAux_eq_rev (ns : List LkName) (ls : List LkLevel)
    (exprs : List KwExprEnc) (acc : List LkExpr) :
    kwEvalExprsAux (Array.mk ns) (Array.mk ls) exprs (Array.mk acc) =
      (kwEvalExprsRev ns ls exprs acc.length acc.reverse).map (fun r => Array.mk r.reverse) := by
  induction exprs generalizing acc with
  | nil => simp [kwEvalExprsAux, kwEvalExprsRev]
  | cons ex rest ih =>
    cases ex with
    | base e =>
      simp only [kwEvalExprsAux, kwEvalExprsRev, sfEvalExprsAux_eq_rev]
      cases h1 : sfEvalExprsRev ns ls [e] acc.length acc.reverse with
      | none => rfl
      | some r1 =>
        simp only [Option.map_some]
        have hlen : r1.reverse.length = acc.length + 1 := by
          rw [List.length_reverse, akw_sfEvalExprsRev_one_len ns ls e acc.length acc.reverse r1 h1,
            List.length_reverse]
        change kwEvalExprsAux _ _ _ _ = _
        rw [ih r1.reverse, hlen, List.reverse_reverse]
        rfl
    | litStr s =>
      simp only [kwEvalExprsAux, kwEvalExprsRev, sf_arr_push_mk]
      have h := ih (acc ++ [.lit (.strVal s.toUTF8.data.toList)])
      simpa [List.reverse_append] using h

private theorem akw_encodeBytes_lt_pow64_64 {bs : List UInt8} (hle : bs.length ≤ 510) :
    encodeBytes bs < (2 ^ 64) ^ 64 := by
  have hb := encodeBytes_bounds bs
  calc encodeBytes bs
      < 2 ^ (8 * bs.length + 1) := hb.2
    _ ≤ 2 ^ (64 * 64) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (2 ^ 64) ^ 64 := Nat.pow_mul 2 64 64

/-! ## 3. Parameterized `WFStd3CastB7`, Consistency, `TrEnvCastB`, `EnvFreshAligned`, & Pins -/

public section

/-- Arbitrary-circuit `WFStd3CastB7` (`<= std3`, symbolic in `(progNat, fuelNat, workCap,
stubRet)`). -/
theorem wfStd3CastB7_arbKissat (progNat fuelNat workCap stubRet : Nat) :
    WFStd3CastB7 (budArbKissat progNat fuelNat workCap stubRet)
      (budArbKissat progNat fuelNat workCap stubRet)
      (envArbKissat progNat fuelNat workCap stubRet) ocKissat10 :=
  wfStd3CastB7_envStr9Param "bv_solve_bytes_buf".toUTF8.data.toList
    progNat fuelNat workCap stubRet

/-- Arbitrary-circuit unconditional `<= std3` consistency: `¬ ∃ t, HasTypeCastB ... False`! -/
theorem wfStd3CastB7_arbKissat_consistent (progNat fuelNat workCap stubRet : Nat) :
    ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budArbKissat progNat fuelNat workCap stubRet)
      (envArbKissat progNat fuelNat workCap stubRet) ocKissat10 0 (fun _ => 0) []
      t (.const stdFalseName []) := by
  have hFalse : (envArbKissat progNat fuelNat workCap stubRet).constants stdFalseName =
      some ⟨0, .sort .zero⟩ :=
    (akw_envKissat6_le_arb progNat fuelNat workCap stubRet).1 _ _ envKissat6_const_lookups.1
  exact wfStd3CastB7_consistent (wfStd3CastB7_arbKissat progNat fuelNat workCap stubRet) hFalse

/-- Arbitrary-circuit `TrEnvCastB (fun k => k ≤ 8)` for `envArbKissat` & `lkenvArbKissat`! -/
theorem trEnvCastB_arbKissat (progNat fuelNat workCap stubRet : Nat) :
    ∃ budSub8 bud8,
      (budArbKissat progNat fuelNat workCap stubRet).LE budSub8 ∧
      (budArbKissat progNat fuelNat workCap stubRet).LE bud8 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub8 bud8
        (envArbKissat progNat fuelNat workCap stubRet) ocKissat10
        (lkenvArbKissat progNat fuelNat workCap stubRet) := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ :=
    wfStd3CastB7_to_wfStd3CastB8 (wfStd3CastB7_arbKissat progNat fuelNat workCap stubRet)
  have hLe09 := akw_envKissat6_le_arb progNat fuelNat workCap stubRet
  let d := vWpDeclStrLit "bv_solve_bytes_buf".toUTF8.data.toList progNat fuelNat workCap
  have hBvC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameBvSolveRc =
      some ⟨0, vBvSolveStrTy "bv_solve_bytes_buf".toUTF8.data.toList⟩ := by
    rw [akw_envArb_const_eq]; simp
  have hEvC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameEvalNativeBinRc =
      some ⟨0, vEvalBinTy⟩ := by
    rw [akw_envArb_const_eq]
    rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]; simp
  have hWpRecC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameNativeBinWp.mkRec =
      some ⟨1, d.recTypeExpr 0 (d.types[0]'(by simp [d, vWpDeclStrLit]))⟩ := by
    rw [akw_envArb_const_eq]
    rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide)),
      ite_eq_right (akw_vName_ne_root rfl rfl (by decide)), ite_eq_left rfl]
  have hWpCtorC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameNativeBinWpCtor =
      some ⟨0, VExpr.apps (.const vNameNativeBinWp [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap]⟩ := by
    rw [akw_envArb_const_eq]
    rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide)),
      ite_eq_right (akw_vName_ne_root rfl rfl (by decide)),
      ite_eq_right (show vNameNativeBinWpCtor ≠ vNameNativeBinWp.mkRec from
        VName.mkStr2_ne_of_snd_ne (by decide))]; simp
  have hWpIndC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameNativeBinWp =
      some ⟨0, wpIndTyK⟩ := by
    rw [akw_envArb_const_eq]
    rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide)),
      ite_eq_right (akw_vName_ne_root rfl rfl (by decide)),
      ite_eq_right (show vNameNativeBinWp ≠ vNameNativeBinWp.mkRec from
        VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "rec"),
      ite_eq_right (show vNameNativeBinWp ≠ vNameNativeBinWpCtor from
        VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "mk_bv_unsat")]; simp
  have hOfLC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameStringOfList =
      some ⟨0, vStrOfListTyW⟩ := by
    rw [akw_envArb_const_eq]
    repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
    simp
  have hConsC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameListCons =
      some ⟨1, vListConsTyW⟩ := by
    rw [akw_envArb_const_eq]
    repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
    simp
  have hNilC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameListNil =
      some ⟨1, vListNilTyW⟩ := by
    rw [akw_envArb_const_eq]
    repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
    rw [ite_eq_right (show vNameListNil ≠ vNameListCons from
      VName.mkStr2_ne_of_snd_ne (by decide))]; simp
  have hListC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameList =
      some ⟨1, vListTyW⟩ := by
    rw [akw_envArb_const_eq]
    repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
    rw [ite_eq_right (show vNameList ≠ vNameListCons from
        VName.mkStr1_ne_mkStr2 "List" "List" "cons"),
      ite_eq_right (show vNameList ≠ vNameListNil from
        VName.mkStr1_ne_mkStr2 "List" "List" "nil")]; simp
  have hOfNC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameCharOfNat =
      some ⟨0, vCharOfNatTyW⟩ := by
    rw [akw_envArb_const_eq]
    repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
    simp
  have hChC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameChar =
      some ⟨0, vCharTyW⟩ := by
    rw [akw_envArb_const_eq]
    repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
    rw [ite_eq_right (show vNameChar ≠ vNameCharOfNat from
      VName.mkStr1_ne_mkStr2 "Char" "Char" "ofNat")]; simp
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
    have hmem := akw_lkEnv_find?_mem hf
    simp only [lkenvArbKissat, List.cons_append, List.nil_append, List.mem_cons,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h6
    · refine ⟨⟨0, vBvSolveStrTy "bv_solve_bytes_buf".toUTF8.data.toList⟩, hBvC, .nil, rfl, ?_⟩
      exact .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
        (.forallE (.app (.app (.app (.app (.const rfl) .lit) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
          (.const rfl))))
    · refine ⟨⟨0, vEvalBinTy⟩, hEvC, .nil, rfl, ?_⟩
      exact .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
        (.forallE (.const rfl) (.forallE (.app (.app (.app (.app (.const rfl) (.bvar rfl))
          (.bvar rfl)) (.bvar rfl)) (.bvar rfl)) (.const rfl)))))
    · refine ⟨_, hWpRecC, List.Pairwise.cons (fun _ h => (List.not_mem_nil h).elim) .nil, rfl, ?_⟩
      rw [akw_wpDeclStrLit_recTy_eq]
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
    · refine ⟨_, hWpCtorC, .nil, rfl, ?_⟩
      exact .app (.app (.app (.app (.const rfl) .lit) (.app (.const rfl) .lit))
        (.app (.const rfl) .lit)) .lit
    · refine ⟨_, hWpIndC, .nil, rfl,
        .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
          (.forallE (.const rfl) (.sort rfl))))⟩
    · exact ⟨⟨0, vStrOfListTyW⟩, hOfLC, .nil, rfl,
        .forallE (.app (.const hLvls0) (.const rfl)) (.const rfl)⟩
    · exact ⟨⟨1, vListConsTyW⟩, hConsC,
        List.Pairwise.cons (fun _ h => (List.not_mem_nil h).elim) .nil, rfl,
        .forallE (.sort hLvlSU) (.forallE (.bvar rfl)
          (.forallE (.app (.const hLvlsU) (.bvar rfl)) (.app (.const hLvlsU) (.bvar rfl))))⟩
    · exact ⟨⟨1, vListNilTyW⟩, hNilC,
        List.Pairwise.cons (fun _ h => (List.not_mem_nil h).elim) .nil, rfl,
        .forallE (.sort hLvlSU) (.app (.const hLvlsU) (.bvar rfl))⟩
    · exact ⟨⟨1, vListTyW⟩, hListC,
        List.Pairwise.cons (fun _ h => (List.not_mem_nil h).elim) .nil, rfl,
        .forallE (.sort hLvlSU) (.sort hLvlSU)⟩
    · exact ⟨⟨0, vCharOfNatTyW⟩, hOfNC, .nil, rfl, .forallE (.const rfl) (.const rfl)⟩
    · exact ⟨⟨0, vCharTyW⟩, hChC, .nil, rfl, .sort rfl⟩
    · exact akw_trExprS_kissat6_in_arb progNat fuelNat workCap stubRet nm ci h6
  · intro nm dv hfd _
    unfold LkEnv.findDefn? at hfd
    cases hfind : (lkenvArbKissat progNat fuelNat workCap stubRet).find? nm with
    | none => rw [hfind] at hfd; cases hfd
    | some ci =>
      rw [hfind] at hfd
      cases ci with
      | defnInfo dv' =>
        simp only [Option.some.injEq] at hfd; subst hfd
        have hmem := akw_lkEnv_find?_mem hfind
        simp only [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
          lkenvKissat2, lkenvKissat1, List.cons_append, List.nil_append, List.map_cons,
          List.map_nil, we_renameCtor1XtoA, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · refine ⟨⟨0, vBvSolveStrTy "bv_solve_bytes_buf".toUTF8.data.toList⟩,
            vBvSolveStrVal "bv_solve_bytes_buf".toUTF8.data.toList, hBvC, ?_, Or.inr rfl⟩
          exact .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
            (.lam (.app (.app (.app (.app (.const rfl) .lit) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
              (.app (.app (.app (.app (.app (.const rfl) .lit) (.bvar rfl)) (.bvar rfl))
                (.bvar rfl)) (.bvar rfl)))))
        · refine ⟨⟨0, vEvalBinTy⟩, vEvalBinVal stubRet, hEvC, ?_, Or.inl (Or.inr rfl)⟩
          exact .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
            (.lam (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
              (.bvar rfl)) .lit))))
        · exact ⟨⟨0, vStrOfListTyW⟩, vStrOfListValW, hOfLC,
            .lam (.app (.const hLvls0) (.const rfl)) (.app (.const rfl) (.const rfl)),
            akw_envArb_defeqs_of_str6 _ _ _ _ (Or.inr rfl)⟩
        · exact ⟨⟨1, vListConsTyW⟩, vListConsValW, hConsC,
            .lam (.sort hLvlSU) (.lam (.bvar rfl)
              (.lam (.app (.const hLvlsU) (.bvar rfl)) (.bvar rfl))),
            akw_envArb_defeqs_of_str6 _ _ _ _ (Or.inl (Or.inr rfl))⟩
        · exact ⟨⟨1, vListNilTyW⟩, vListNilValW, hNilC,
            .lam (.sort hLvlSU) (.lam (.bvar rfl) (.bvar rfl)),
            akw_envArb_defeqs_of_str6 _ _ _ _ (Or.inl (Or.inl (Or.inr rfl)))⟩
        · exact ⟨⟨1, vListTyW⟩, vListValW, hListC,
            .lam (.sort hLvlSU) (.forallE (.bvar rfl) (.bvar rfl)),
            akw_envArb_defeqs_of_str6 _ _ _ _ (Or.inl (Or.inl (Or.inl (Or.inr rfl))))⟩
        · exact ⟨⟨0, vCharOfNatTyW⟩, vCharOfNatValW, hOfNC, .lam (.const rfl) (.bvar rfl),
            akw_envArb_defeqs_of_str6 _ _ _ _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))⟩
        · exact ⟨⟨0, vCharTyW⟩, vCharValW, hChC, .const rfl,
            akw_envArb_defeqs_of_str6 _ _ _ _
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))⟩
        · exact ⟨⟨0, .sort (.succ .zero)⟩, .const vNameNat [],
            hLe09.1 _ _ envKissat6_const_lookups.2.2.2.2.2.2.1, .const rfl,
            hLe09.2 _ envKissat6_const_lookups.2.2.2.2.2.2.2.2.2.2.2⟩
      | _ => cases hfd

/-- Arbitrary-circuit `EnvFreshAligned` between `lkenvArbKissat` and `envArbKissat`! -/
theorem envFreshAligned_arbKissat (progNat fuelNat workCap stubRet : Nat) :
    EnvFreshAligned (lkenvArbKissat progNat fuelNat workCap stubRet)
      (envArbKissat progNat fuelNat workCap stubRet) := by
  intro nm hNone
  have hNeV : ∀ (k : LkName) (ci : LkConstInfo),
      (k, ci) ∈ (lkenvArbKissat progNat fuelNat workCap stubRet).constants →
      lkNameToVName nm ≠ lkNameToVName k := fun k ci hm heq =>
    akw_lkEnv_find?_none_ne hNone hm (lkNameToVName_inj heq)
  have hNeAt : ∀ (i : Nat)
      (hi : i < (lkenvArbKissat progNat fuelNat workCap stubRet).constants.length),
      lkNameToVName nm ≠
        lkNameToVName ((lkenvArbKissat progNat fuelNat workCap stubRet).constants[i]'hi).1 :=
    fun i hi => hNeV _ _ (List.getElem_mem hi)
  have h0 : lkNameToVName nm ≠ vNameBvSolveRc := hNeAt 0 (by simp [lkenvArbKissat])
  have h1 : lkNameToVName nm ≠ vNameEvalNativeBinRc := hNeAt 1 (by simp [lkenvArbKissat])
  have h2 : lkNameToVName nm ≠ vNameNativeBinWp.mkRec := hNeAt 2 (by simp [lkenvArbKissat])
  have h3 : lkNameToVName nm ≠ vNameNativeBinWpCtor := hNeAt 3 (by simp [lkenvArbKissat])
  have h4 : lkNameToVName nm ≠ vNameNativeBinWp := hNeAt 4 (by simp [lkenvArbKissat])
  have h5 : lkNameToVName nm ≠ vNameStringOfList := hNeAt 5 (by simp [lkenvArbKissat])
  have h6 : lkNameToVName nm ≠ vNameListCons := hNeAt 6 (by simp [lkenvArbKissat])
  have h7 : lkNameToVName nm ≠ vNameListNil := hNeAt 7 (by simp [lkenvArbKissat])
  have h8 : lkNameToVName nm ≠ vNameList := hNeAt 8 (by simp [lkenvArbKissat])
  have h9 : lkNameToVName nm ≠ vNameCharOfNat := hNeAt 9 (by simp [lkenvArbKissat])
  have h10 : lkNameToVName nm ≠ vNameChar := hNeAt 10 (by simp [lkenvArbKissat])
  have h11 : lkNameToVName nm ≠ vNameEq.mkRec := hNeAt 11 (by simp [lkenvArbKissat, lkenvKissat6])
  have h12 : lkNameToVName nm ≠ vNameEqRefl := hNeAt 12 (by simp [lkenvArbKissat, lkenvKissat6])
  have h13 : lkNameToVName nm ≠ vNameEq := hNeAt 13 (by simp [lkenvArbKissat, lkenvKissat6])
  have h14 : lkNameToVName nm ≠ vNameByteArray.mkRec :=
    hNeAt 14 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5])
  have h15 : lkNameToVName nm ≠ vNameByteArrayMk :=
    hNeAt 15 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5])
  have h16 : lkNameToVName nm ≠ vNameByteArray :=
    hNeAt 16 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5])
  have h17 : lkNameToVName nm ≠ vNameUInt64W :=
    hNeAt 17 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4])
  have h18 : lkNameToVName nm ≠ vNameString.mkRec :=
    hNeAt 18 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3])
  have h19 : lkNameToVName nm ≠ vNameStringMk :=
    hNeAt 19 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3])
  have h20 : lkNameToVName nm ≠ vNameString :=
    hNeAt 20 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3])
  have h21 : lkNameToVName nm ≠ vNameNat.mkRec :=
    hNeAt 21 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
      lkenvKissat2])
  have h22 : lkNameToVName nm ≠ vNameNatSucc :=
    hNeAt 22 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
      lkenvKissat2])
  have h23 : lkNameToVName nm ≠ vNameNatZero :=
    hNeAt 23 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
      lkenvKissat2])
  have h24 : lkNameToVName nm ≠ vNameNat :=
    hNeAt 24 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
      lkenvKissat2])
  have h25 : lkNameToVName nm ≠ vNameFalse.mkRec :=
    hNeAt 25 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
      lkenvKissat2, lkenvKissat1])
  have h26 : lkNameToVName nm ≠ vNameFalse :=
    hNeAt 26 (by simp [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
      lkenvKissat2, lkenvKissat1])
  rw [akw_envArb_const_eq, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8,
    ite_eq_right h9, ite_eq_right h10, envKissat6_const_eq, envKissat5_const_eq,
    envKissat4_const_eq, envKissat3_const_eq, envKissat2_const_eq, envKissat1_const_eq]
  simp only [h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26,
    ↓reduceIte]

/-- `lkenvArbKissat` dynamically passes ALL `12` pins of `kwPinSpecsArb` for ANY
`(progNat fuelNat workCap stubRet : Nat)`! -/
theorem lkenvArbKissat_passes_pins (progNat fuelNat workCap stubRet : Nat) :
    lkSfEnvPassesPins (lkenvArbKissat progNat fuelNat workCap stubRet)
      (kwPinSpecsArb progNat fuelNat workCap stubRet) := by
  have hFind : ∀ nm ci, (nm, ci) ∈ (lkenvArbKissat progNat fuelNat workCap stubRet).constants →
      (lkenvArbKissat progNat fuelNat workCap stubRet).find? nm = some ci := fun _ _ hm =>
    akw_lkEnv_find?_of_mem_nodup (akw_lkenvArbKissat_nodup progNat fuelNat workCap stubRet) hm
  refine ⟨by simp [kwPinSpecsArb], fun p hp => ?_⟩
  simp only [kwPinSpecsArb, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, hFind _ _ (by
      dsimp only [lkenvArbKissat, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
        lkenvKissat2, lkenvKissat1, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        we_renameCtor1XtoA, lkNatSuccValW, lkStruct1MkValK, lkUInt64DefnValK]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
      by simp [lkSfPinMatchesInfo, lkNatIndValW, lkNatZeroValW, lkStruct1IndValK]⟩

/-- Any super-budget `bud8 ≥ budArbKissat` satisfies `V2ArbKissatPinnedEnvRecsOk` for ANY
`(progNat fuelNat workCap stubRet : Nat)`! -/
theorem v2ArbKissatPinnedEnvRecsOk_arbKissat {progNat fuelNat workCap stubRet : Nat}
    {bud8 : VBudget} (hLE : (budArbKissat progNat fuelNat workCap stubRet).LE bud8) :
    V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud8
      (envArbKissat progNat fuelNat workCap stubRet) := by
  have hLe09 := akw_envKissat6_le_arb progNat fuelNat workCap stubRet
  have hK6 := envKissat6_const_lookups
  have hB6 := budKissat6_ok_lookups
  let d := vWpDeclStrLit "bv_solve_bytes_buf".toUTF8.data.toList progNat fuelNat workCap
  have hRootWp : ∀ x ∈ d.allDeclaredNames, vNameRoot x = some "NativeBinWp".toUTF8.toList :=
    fun x hx => by
      simp [VInductDecl.allDeclaredNames, d, vWpDeclStrLit] at hx
      rcases hx with rfl | rfl | rfl <;> rfl
  have hStepB7 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      budStr6.okConst c us →
      (budStr7Param "bv_solve_bytes_buf".toUTF8.data.toList progNat fuelNat workCap).okConst
        c us := by
    intro c us r hrt hr hok
    have hnm : c ∉ d.allDeclaredNames := fun hm =>
      akw_vName_ne_root hrt (hRootWp c hm) hr rfl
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
    dsimp only [budArbKissat, budStr9Param, budStr8Param, budAddDefn]
    rw [ite_eq_right (akw_vName_ne_root hrt rfl h3), ite_eq_right (akw_vName_ne_root hrt rfl h2)]
    exact hStepB7 hrt h1 hok
  have hB06C : ∀ {c : VName} {us : List Nat},
      c ≠ vNameChar → c ≠ vNameCharOfNat → c ≠ vNameList → c ≠ vNameListNil →
      c ≠ vNameListCons → c ≠ vNameStringOfList →
      budKissat6.okConst c us → budStr6.okConst c us := fun h1 h2 h3 h4 h5 h6 hok => by
    dsimp only [budStr6, budStr5, budStr4, budStr3, budStr2, budStr1, budAddDefn]
    rw [ite_eq_right h6, ite_eq_right h5, ite_eq_right h4, ite_eq_right h3,
      ite_eq_right h2, ite_eq_right h1]; exact hok
  have hB06D : ∀ {df : VDefEq} {us : List Nat},
      df ≠ vCharDfW → df ≠ vCharOfNatDfW → df ≠ vListDfW → df ≠ vListNilDfW →
      df ≠ vListConsDfW → df ≠ vStrOfListDfW →
      budKissat6.okDefEq df us → budStr6.okDefEq df us := fun h1 h2 h3 h4 h5 h6 hok => by
    dsimp only [budStr6, budStr5, budStr4, budStr3, budStr2, budStr1, budAddDefn]
    rw [ite_eq_right h6, ite_eq_right h5, ite_eq_right h4, ite_eq_right h3,
      ite_eq_right h2, ite_eq_right h1]; exact hok
  have hL09C : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "Char" → r ≠ "List" →
      c ≠ vNameStringOfList → r ≠ "NativeBinWp" → r ≠ "evalNativeBinRc" → r ≠ "bvSolveRc" →
      budKissat6.okConst c us → bud8.okConst c us := fun hrt hCh hLi hOfL h1 h2 h3 hok =>
    hL69C hrt h1 h2 h3 (hB06C (akw_vName_ne_root hrt rfl hCh) (akw_vName_ne_root hrt rfl hCh)
      (akw_vName_ne_root hrt rfl hLi) (akw_vName_ne_root hrt rfl hLi)
      (akw_vName_ne_root hrt rfl hLi) hOfL hok)
  have h09Nat : ∀ {c : VName} {us}, vNameRoot c = some "Nat".toUTF8.toList →
      budKissat6.okConst c us → bud8.okConst c us := fun hrt hok =>
    hL09C hrt (by decide) (by decide) (akw_vName_ne_root hrt rfl (by decide))
      (by decide) (by decide) (by decide) hok
  have h09BA : ∀ {c : VName} {us}, vNameRoot c = some "ByteArray".toUTF8.toList →
      budKissat6.okConst c us → bud8.okConst c us := fun hrt hok =>
    hL09C hrt (by decide) (by decide) (akw_vName_ne_root hrt rfl (by decide))
      (by decide) (by decide) (by decide) hok
  have hStr6C :
      (envArbKissat progNat fuelNat workCap stubRet).constants vNameChar = some ⟨0, vCharTyW⟩ ∧
      budStr6.okConst vNameChar [] ∧
      (envArbKissat progNat fuelNat workCap stubRet).constants vNameCharOfNat =
        some ⟨0, vCharOfNatTyW⟩ ∧ budStr6.okConst vNameCharOfNat [] ∧
      (envArbKissat progNat fuelNat workCap stubRet).constants vNameList = some ⟨1, vListTyW⟩ ∧
      budStr6.okConst vNameList [0] ∧
      (envArbKissat progNat fuelNat workCap stubRet).constants vNameListNil =
        some ⟨1, vListNilTyW⟩ ∧ budStr6.okConst vNameListNil [0] ∧
      (envArbKissat progNat fuelNat workCap stubRet).constants vNameListCons =
        some ⟨1, vListConsTyW⟩ ∧ budStr6.okConst vNameListCons [0] ∧
      (envArbKissat progNat fuelNat workCap stubRet).constants vNameStringOfList =
        some ⟨0, vStrOfListTyW⟩ ∧ budStr6.okConst vNameStringOfList [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [akw_envArb_const_eq]; repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
      rw [ite_eq_right (show vNameChar ≠ vNameCharOfNat from
        VName.mkStr1_ne_mkStr2 "Char" "Char" "ofNat")]; simp
    · dsimp only [budStr6, budStr5, budStr4, budStr3, budStr2, budStr1, budAddDefn]
      repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
      rw [ite_eq_right (show vNameChar ≠ vNameCharOfNat from
        VName.mkStr1_ne_mkStr2 "Char" "Char" "ofNat")]; simp
    · rw [akw_envArb_const_eq]; repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
      simp
    · dsimp only [budStr6, budStr5, budStr4, budStr3, budStr2, budAddDefn]
      repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
      simp
    · rw [akw_envArb_const_eq]; repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
      rw [ite_eq_right (show vNameList ≠ vNameListCons from
          VName.mkStr1_ne_mkStr2 "List" "List" "cons"),
        ite_eq_right (show vNameList ≠ vNameListNil from
          VName.mkStr1_ne_mkStr2 "List" "List" "nil")]; simp
    · dsimp only [budStr6, budStr5, budStr4, budStr3, budAddDefn]
      rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide)),
        ite_eq_right (show vNameList ≠ vNameListCons from
          VName.mkStr1_ne_mkStr2 "List" "List" "cons"),
        ite_eq_right (show vNameList ≠ vNameListNil from
          VName.mkStr1_ne_mkStr2 "List" "List" "nil")]; simp
    · rw [akw_envArb_const_eq]; repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
      rw [ite_eq_right (show vNameListNil ≠ vNameListCons from
        VName.mkStr2_ne_of_snd_ne (by decide))]; simp
    · dsimp only [budStr6, budStr5, budStr4, budAddDefn]
      rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide)),
        ite_eq_right (show vNameListNil ≠ vNameListCons from
          VName.mkStr2_ne_of_snd_ne (by decide))]; simp
    · rw [akw_envArb_const_eq]; repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
      simp
    · dsimp only [budStr6, budStr5, budAddDefn]
      rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]; simp
    · rw [akw_envArb_const_eq]; repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
      simp
    · simp [budStr6, budAddDefn]
  have hStrOk : StdStringPreludeOk bud8 (envArbKissat progNat fuelNat workCap stubRet) := fun _ =>
    ⟨fun _ => ⟨hLe09.1 _ _ hK6.2.1, h09Nat rfl hB6.2.1, hLe09.1 _ _ hK6.2.2.1,
      h09Nat rfl hB6.2.2.1, hLe09.1 _ _ hK6.2.2.2.1, h09Nat rfl hB6.2.2.2.1⟩,
     by simp [hLe09.1 _ _ hK6.2.1], hLe09.1 _ _ hK6.2.2.2.2.1,
     hL09C rfl (by decide) (by decide) (VName.mkStr1_ne_mkStr2 "String" "String" "ofList")
       (by decide) (by decide) (by decide) hB6.2.2.2.2.1,
     hStr6C.1, hL69C rfl (by decide) (by decide) (by decide) hStr6C.2.1,
     hStr6C.2.2.1, hL69C rfl (by decide) (by decide) (by decide) hStr6C.2.2.2.1,
     hStr6C.2.2.2.2.1, hL69C rfl (by decide) (by decide) (by decide) hStr6C.2.2.2.2.2.1,
     hStr6C.2.2.2.2.2.2.1, hL69C rfl (by decide) (by decide) (by decide) hStr6C.2.2.2.2.2.2.2.1,
     hStr6C.2.2.2.2.2.2.2.2.1,
     hL69C rfl (by decide) (by decide) (by decide) hStr6C.2.2.2.2.2.2.2.2.2.1,
     hStr6C.2.2.2.2.2.2.2.2.2.2.1,
     hL69C rfl (by decide) (by decide) (by decide) hStr6C.2.2.2.2.2.2.2.2.2.2.2⟩
  have hL09D : ∀ {df : VDefEq} {us : List Nat},
      df ≠ vCharDfW → df ≠ vCharOfNatDfW → df ≠ vListDfW → df ≠ vListNilDfW →
      df ≠ vListConsDfW → df ≠ vStrOfListDfW →
      (df ∉ d.iotaDefEqs ∧ df ∉ d.kDefEq?.toList ∧ df ∉ d.structEtaDefEq?.toList ∧
        df ∉ d.projRedDefEqs ∧ df ∉ d.unitEqDefEq?.toList) →
      df ≠ vEvalBinDf stubRet → df ≠ vBvSolveStrDf "bv_solve_bytes_buf".toUTF8.data.toList →
      budKissat6.okDefEq df us → bud8.okDefEq df us :=
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 hok => by
      refine hLE.2 _ _ ?_
      dsimp only [budArbKissat, budStr9Param, budStr8Param, budStr7Param, budAddDefn,
        addInductBudget]
      rw [ite_eq_right h9, ite_eq_right h8]
      rw [ite_eq_right (fun hx => hx.elim h7.1 h7.2.1),
        ite_eq_right (fun hx => hx.elim h7.2.2.1 (fun hx2 => hx2.elim h7.2.2.2.1 h7.2.2.2.2))]
      exact hB06D h1 h2 h3 h4 h5 h6 hok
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
        injection hc with hcn _; exact akw_vName_ne_root hrt (b := vNameString) rfl hne hcn.symm,
     fun hm => by
        simp [VInductDecl.kDefEq?, VInductDecl.recUvars, VInductDecl.motiveBase,
          VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
          VInductDecl.elimLevel, VInductDecl.indLvlsInRec, VInductDecl.numParams,
          VInductDecl.shiftRec, VExpr.lams, VExpr.apps, d, vWpDeclStrLit] at hm
        rw [hm] at hlam; injection hlam with hdom _; injection hdom with hc _
        injection hc with hcn _; exact akw_vName_ne_root hrt (b := vNameString) rfl hne hcn.symm,
     by simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, d, vWpDeclStrLit],
     by simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, d, vWpDeclStrLit],
     by simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, d, vWpDeclStrLit]⟩
  have hNeDfLhs : ∀ {df1 df2 : VDefEq}, df1.lhs ≠ df2.lhs → df1 ≠ df2 :=
    fun h heq => h (by rw [heq])
  have hNatRec6 : envKissat6.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩ := by
    rw [envKissat6_const_eq, envKissat5_const_eq, envKissat4_const_eq, envKissat3_const_eq,
      envKissat2_const_eq]
    repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
    simp
  have hBaRec6 : envKissat6.constants vNameByteArray.mkRec =
      some ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩ := by
    rw [envKissat6_const_eq, envKissat5_const_eq]
    repeat rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]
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
    -- Extract directly from `v2KissatPinnedEnvRecsOk_kissatStrLit` via `budKissat6` monotonicity?
    -- No: `budKissat6` is fixed, so prove directly in ~30 lines!
    have h1le7 : InBound7 1 := show (1 : Nat) ≤ 7 by decide
    have hNatRest : vNatDecl.kDefEq? = none ∧ vNatDecl.structEtaDefEq? = none ∧
        vNatDecl.projRedDefEqs = [] ∧ vNatDecl.unitEqDefEq? = none := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?,
          VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct, vNatDecl]
    have hNatIota : vNatDecl.iotaDefEqs = [natIotaZeroDfK, natIotaSuccDfK] := by
      simpa [VInductDecl.allDefEqs, hNatRest.1, hNatRest.2.1, hNatRest.2.2.1, hNatRest.2.2.2]
        using vNatDecl_allDefEqs_eq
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
      have hnm : c ∉ decl.allDeclaredNames := fun hm => akw_vName_ne_root h1 (h2 c hm) hne rfl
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
      injection hc with hcn _; exact akw_vName_ne_root hr1 hr2 hne hcn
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
          rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]; exact hNat3.1,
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
  obtain ⟨_, _, _, _, hTrS⟩ := trEnvCastB_arbKissat progNat fuelNat workCap stubRet
  have hWpRecC : (envArbKissat progNat fuelNat workCap stubRet).constants vNameNativeBinWp.mkRec =
      some ⟨1, d.recTypeExpr 0 (d.types[0]'(by simp [d, vWpDeclStrLit]))⟩ := by
    rw [akw_envArb_const_eq]
    rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide)),
      ite_eq_right (akw_vName_ne_root rfl rfl (by decide)), ite_eq_left rfl]
  have hWpRecInst : (d.recTypeExpr 0 (d.types[0]'(by simp [d, vWpDeclStrLit]))).instL [.zero] =
      vWpRecPropTy (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList)
        progNat fuelNat workCap := by
    rw [akw_wpDeclStrLit_recTy_eq]
    simp [vWpRecPropTy, VExpr.apps, VExpr.instL, VLevel.inst,
      akw_trStrLit_instL, vBAExpr_instL, UnivKissatGEnvEnv.trNatLit_instL]
  have hWpOk : bud8.okConst vNameNativeBinWp [] ∧ bud8.okConst vNameNativeBinWpCtor [] ∧
      bud8.okConst vNameNativeBinWp.mkRec [0] := by
    have h0le7 : InBound7 0 := show (0 : Nat) ≤ 7 by decide
    have hL7 : ∀ {c us}, vNameRoot c = some "NativeBinWp".toUTF8.toList →
        (budStr7Param "bv_solve_bytes_buf".toUTF8.data.toList
          progNat fuelNat workCap).okConst c us →
        bud8.okConst c us := fun hrt h => by
      refine hLE.1 _ _ ?_
      dsimp only [budArbKissat, budStr9Param, budStr8Param, budAddDefn]
      rw [ite_eq_right (akw_vName_ne_root hrt rfl (by decide)),
        ite_eq_right (akw_vName_ne_root hrt rfl (by decide))]; exact h
    refine ⟨hL7 rfl ?_, hL7 rfl ?_, hL7 rfl ?_⟩ <;>
      simp [budStr7Param, addInductBudget, VInductDecl.indNames, vWpDeclStrLit, elimUnivOfRec,
        vNameNativeBinWp, vNameNativeBinWpCtor, VName.mkRec, VName.appendStr, VName.mkStr1,
        VName.mkStr2, h0le7]
  have hOkDf : bud8.okDefEq (vEvalBinDf stubRet) [] := by
    refine hLE.2 _ _ ?_
    dsimp only [budArbKissat, budStr9Param, budStr8Param, budAddDefn]
    rw [ite_eq_right (hNeDfLhs fun h => akw_vName_ne_root
      (a := vNameEvalNativeBinRc) (b := vNameBvSolveRc) rfl rfl (by decide) (by injection h))]
    simp
  have hF := trEnvCastB_kwPinSpecsArb_env_facts hTrS
    (lkenvArbKissat_passes_pins progNat fuelNat workCap stubRet)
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
      fun h2 hrt hr heq => akw_vName_ne_root (a := vNameUInt64W) rfl hrt hr.symm (by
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
     hL09C rfl (by decide) (by decide) (akw_vName_ne_root rfl rfl (by decide)) (by decide)
       (by decide) (by decide) hB6.2.2.2.2.2.2.1,
     hU64Df, hWpOk.1, hWpOk.2.1,
     ⟨1, d.recTypeExpr 0 (d.types[0]'(by simp [d, vWpDeclStrLit])), [0], rfl, hWpRecC, hWpRecInst,
      fun _ hl => by simpa using hl, hWpOk.2.2⟩⟩,
    hOkDf⟩

/-! ## 4. Arbitrary-Circuit Constructive Inhabitation & MR 223/226 `v2PiLpiStream` Prelude -/

/-- **Arbitrary-Circuit Constructive Inhabitation (`v2ArbKissat_concrete_inhabited`):**
for ANY `(progBytes fuelBytes : List UInt8) (workCap : Nat)` with
`progBytes.length + fuelBytes.length + workCap ≤ qbe3MaxBytes`, picks the unique `rc : UInt64`
from `bvSolve_arbCircuit_slabIndep_sound`, instantiates the 15-decl environment at
`stubRet := rc.toNat`, and proves `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`,
`lkSfEnvPassesPins`, `V2ArbKissatPinnedEnvRecsOk`, `¬ ∃ t, HasTypeCastB ... False`,
`HasTypeCastB ... eV UInt64`, `IsDefEqCastB ... eV (trNatLit rc.toNat) Nat`, `LkDefEqRel`,
live HIT → `V2ArbKissatCicHitB8 ∧ V2DynHitSoundB8`, UNSAT soundness (`rc = 20#64 → e.Unsat`),
AND SAT non-forgeability (`(∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) →
rc ≠ 20#64 ∧ ¬ IsDefEqCastB ... eV (trNatLit 20) Nat`)! -/
theorem v2ArbKissat_concrete_inhabited
    (progBytes fuelBytes : List UInt8) (workCap : Nat)
    (hFit : progBytes.length + fuelBytes.length + workCap ≤ qbe3MaxBytes) :
    let progNat := encodeBytes progBytes
    let fuelNat := encodeBytes fuelBytes
    let eCall : LkExpr := lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
      [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
       lkV2BaMkApp (.lit (.natVal progNat)),
       lkV2BaMkApp (.lit (.natVal fuelNat)),
       .lit (.natVal workCap),
       .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []]
    let eCallV : VExpr := VExpr.apps (.const vNameEvalNativeBinRc [])
      [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
       vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap,
       .const vNameNativeBinWpCtor []]
    ∃ (rc : UInt64) (budSub8 bud8 : VBudget),
      let stubRet := rc.toNat
      let env := envArbKissat progNat fuelNat workCap stubRet
      let lkenv := lkenvArbKissat progNat fuelNat workCap stubRet
      let mvM : UnivModeVBlob :=
        { rslWpName := none, evalWpName := some (lkStrName1 "evalNativeBinRc")
        , resOkHead := none, prodMkHead := none, csWithinHead := none
        , csHead := some (.const (lkStrName1 "NativeBinWp") [])
        , pins := (kwPinSpecsArb progNat fuelNat workCap stubRet).map
            fun p => ⟨p.name, p.expected, p.pinKind⟩ }
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) workCap rc ∧
      (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) workCap rc' →
        rc' = rc) ∧
      (rc = (20 : UInt64) → ∀ e, BVProg.parse progBytes = some e → e.Unsat) ∧
      ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → rc ≠ (20 : UInt64)) ∧
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 lkenv ∧
      EnvFreshAligned lkenv env ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
        t (.const stdFalseName [])) ∧
      lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet) ∧
      V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud8 env ∧
      TrExprS env lkenv [] .empty eCall eCallV ∧
      HasTypeCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
        eCallV (.const vNameUInt64W []) ∧
      IsDefEqCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
        eCallV (trNatLit stubRet) (.const vNameNat []) ∧
      LkDefEqRel lkenv eCall (.lit (.natVal stubRet)) ∧
      ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) →
        ¬ IsDefEqCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
          eCallV (trNatLit 20) (.const vNameNat [])) ∧
      (∀ H' res, V2KissatLiveNb5Hit lkenv mvM H' eCall res →
        V2ArbKissatCicHitB8 v2KissatLitNbCodec progBytes fuelBytes workCap stubRet
          bud8 env ocKissat10 lkenv (fun _ => 0) [] .empty
          (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eCall res ∧
        V2DynHitSoundB8 (bud := bud8) (env := env) (oc := ocKissat10)
          (lkenv := lkenv) (v := fun _ => 0) (lps := []) (Δ := .empty)
          (lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
          H' eCall res) := by
  dsimp only
  let progNat := encodeBytes progBytes
  let fuelNat := encodeBytes fuelBytes
  obtain ⟨_, rc, _, hSi, hUniq, hUnsat, hSat⟩ :=
    bvSolve_arbCircuit_slabIndep_sound progBytes fuelBytes workCap hFit
  have hStub : ∀ rc' : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) workCap rc' →
      rc'.toNat = rc.toNat := fun rc' hsi' => congrArg UInt64.toNat (hUniq rc' hsi')
  obtain ⟨budSub8, bud8, _, hBudLE, hTr⟩ := trEnvCastB_arbKissat progNat fuelNat workCap rc.toNat
  have hPass := lkenvArbKissat_passes_pins progNat fuelNat workCap rc.toNat
  have hRecs := v2ArbKissatPinnedEnvRecsOk_arbKissat hBudLE
  have hAl := envFreshAligned_arbKissat progNat fuelNat workCap rc.toNat
  have hCons : ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud8
      (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
      t (.const stdFalseName []) := by
    have hFalse : (envArbKissat progNat fuelNat workCap rc.toNat).constants stdFalseName =
        some ⟨0, .sort .zero⟩ :=
      (akw_envKissat6_le_arb progNat fuelNat workCap rc.toNat).1 _ _ envKissat6_const_lookups.1
    exact wfStd3CastB_consistent_bounded hTr.wf_cast hFalse
  have htrU : TrExprS (envArbKissat progNat fuelNat workCap rc.toNat)
      (lkenvArbKissat progNat fuelNat workCap rc.toNat) [] .empty
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
        [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
         lkV2BaMkApp (.lit (.natVal progNat)),
         lkV2BaMkApp (.lit (.natVal fuelNat)),
         .lit (.natVal workCap),
         .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []])
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap,
         .const vNameNativeBinWpCtor []]) :=
    .app (.app (.app (.app (.app (.const rfl) .lit) (.app (.const rfl) .lit))
      (.app (.const rfl) .lit)) .lit) (.const rfl)
  have hStr := hRecs.1
  have hNat := hRecs.2.1
  have hBa := hRecs.2.2.1
  have hWp := hRecs.2.2.2.1
  have hF := trEnvCastB_kwPinSpecsArb_env_facts hTr hPass
  have hOkEv8 : bud8.okConst vNameEvalNativeBinRc [] := by
    refine hBudLE.1 _ _ ?_
    dsimp only [budArbKissat, budStr9Param, budStr8Param, budAddDefn]
    rw [ite_eq_right (akw_vName_ne_root rfl rfl (by decide))]; simp
  have hEvT : HasTypeCastB (fun k => k ≤ 8) bud8
      (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
      (.const vNameEvalNativeBinRc []) vEvalBinTy :=
    .constDF hF.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
      .nil hOkEv8
  have hSymT : HasTypeCastB (fun k => k ≤ 8) bud8
      (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) (.const vNameString []) :=
    UnivMetaCicCore.str_lit_ty_of_stdString hStr (by simp [hWp.1]) _ (fun _ => 0)
  have hNatT : ∀ n, HasTypeCastB (fun k => k ≤ 8) bud8
      (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
      (trNatLit n) (.const vNameNat []) := fun n => by
    induction n with
    | zero =>
      exact .constDF hNat.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) .nil hNat.2.2.2.2.2.2.2.1
    | succ k ih =>
      exact .appDF (.constDF hNat.2.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) .nil hNat.2.2.2.2.2.2.2.2.1) ih
  have hBaT : ∀ n, HasTypeCastB (fun k => k ≤ 8) bud8
      (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
      (vBAExpr n) (.const vNameByteArray []) := fun n =>
    .appDF (.constDF hBa.2.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
      (fun _ h => (List.not_mem_nil h).elim) .nil hBa.2.2.2.2.2.2.2.1) (hNatT n)
  have hU64EqNat : IsDefEqCastB (fun k => k ≤ 8) bud8
      (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
    simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
      IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud8)
        (env := envArbKissat progNat fuelNat workCap rc.toNat)
        (oneCtor := ocKissat10) (U := 0) (v := fun _ => 0) (Γ := []) (ls := [])
        hWp.2.2.2.1 rfl (fun _ h => (List.not_mem_nil h).elim) hWp.2.2.2.2.2.2.2.2.2.1
  have hWT : HasTypeCastB (fun k => k ≤ 8) bud8
      (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
      (trNatLit workCap) (.const vNameUInt64W []) :=
    .defeq (u := .succ .zero) (by simp [VLevel.eval]) (.symm hU64EqNat) (hNatT workCap)
  have hCtorT : HasTypeCastB (fun k => k ≤ 8) bud8
      (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
      (.const vNameNativeBinWpCtor [])
      (VExpr.apps (.const vNameNativeBinWp [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap]) := by
    simpa [HasTypeCastB, VExpr.apps, VExpr.instL, akw_trStrLit_instL, vBAExpr_instL,
      UnivKissatGEnvEnv.trNatLit_instL] using
      IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := bud8)
        (env := envArbKissat progNat fuelNat workCap rc.toNat)
        (oneCtor := ocKissat10) (U := 0) (v := fun _ => 0) (Γ := []) (ls1 := []) (ls2 := [])
        hWp.2.2.2.2.2.1 rfl rfl (fun _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) .nil hWp.2.2.2.2.2.2.2.2.2.2.2.1
  have hECallTy : HasTypeCastB (fun k => k ≤ 8) bud8
      (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap,
         .const vNameNativeBinWpCtor []]) (.const vNameUInt64W []) := by
    have h1 := IsDefEqCastB.appDF hEvT hSymT
    simp [VExpr.apps, VExpr.inst, akw_trStrLit_liftN] at h1
    have h2 := IsDefEqCastB.appDF h1 (hBaT progNat)
    simp [VExpr.inst, akw_trStrLit_inst, vBAExpr_liftN] at h2
    have h3 := IsDefEqCastB.appDF h2 (hBaT fuelNat)
    simp [VExpr.inst, akw_trStrLit_inst, vBAExpr_inst, vBAExpr_liftN] at h3
    have h4 := IsDefEqCastB.appDF h3 hWT
    simp [VExpr.inst, akw_trStrLit_inst, vBAExpr_inst, UnivKissatGEnvEnv.trNatLit_liftN] at h4
    have h5 := IsDefEqCastB.appDF h4 hCtorT
    simpa [HasTypeCastB, VExpr.apps, VExpr.inst] using h5
  have hDefRc : IsDefEqCastB (fun k => k ≤ 8) bud8
      (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap,
         .const vNameNativeBinWpCtor []]) (trNatLit rc.toNat) (.const vNameNat []) :=
    v2Nb5_evalNativeBinRc_delta_beta_castB_arb hTr hNat hWp hPass hRecs.2.2.2.2 hSymT
      (hBaT progNat) (hBaT fuelNat) hWT hCtorT
  have hSatRef : (∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) →
      ¬ IsDefEqCastB (fun k => k ≤ 8) bud8
        (envArbKissat progNat fuelNat workCap rc.toNat) ocKissat10 0 (fun _ => 0) []
        (VExpr.apps (.const vNameEvalNativeBinRc [])
          [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
           vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap,
           .const vNameNativeBinWpCtor []]) (trNatLit 20) (.const vNameNat []) :=
    (v2ArbKissat_isDefEq20_implies_unsat hFit hStub hTr hPass hRecs (Or.inr rfl)).2
  refine ⟨rc, budSub8, bud8, hSi, hUniq, hUnsat, hSat, hTr.wf_cast, hTr, hAl, hCons, hPass,
    hRecs, htrU, hECallTy, hDefRc, v2Nb5_evalNativeBinRc_lkDefEqRel_arb hPass _ _ _ _ _,
    hSatRef, fun H' res hLiveHit => ?_⟩
  have hCic := v2ArbKissatToCic_of_trEnvCastB_pins_ctorProof hTr hPass hRecs rfl hLiveHit htrU
    hECallTy (Or.inl rfl) fun symBs b0 b1 workCap' proofExpr heEq => by
      dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
        lkV2BaMkApp] at heEq
      injection heEq with h1 hPrf; injection h1 with h2 _; injection h2 with h3 _
      injection h3 with h4 _; injection h4 with _ hSym; injection hSym with hLit
      injection hLit with hBs; exact ⟨hBs.symm, hPrf.symm⟩
  obtain ⟨_, _, _, _, _, _, _, _, hDyn, _⟩ :=
    v2ArbKissatHitB8_to_dynHitSound hFit hStub hTr hCic
  exact ⟨hCic, hDyn⟩

/-- **Arbitrary-Circuit 15-Decl Prelude Decode & MR 223/226 `v2PiLpiStream` Acceptance
(`v2ArbKissatPrelude_decode_and_v2PiLpiStream`):**
for ANY `(progNat fuelNat workCap stubRet : Nat)` within `litNatBig`/`u64` bounds,
`v2ArbKissatPreludeLksfBytes` decodes via `decodeLksfStream` to `v2ArbKissatPreludeDecls`, AND
`v2PiLpiStream (v2ArbKissatPreludeDecls progNat fuelNat workCap stubRet) = true`! -/
theorem v2ArbKissatPrelude_decode_and_v2PiLpiStream (progNat fuelNat workCap stubRet : Nat)
    (hp : progNat < (2 ^ 64) ^ 64) (hf : fuelNat < (2 ^ 64) ^ 64)
    (hw : workCap < 2 ^ 64) (hs : stubRet < 2 ^ 64) :
    decodeLksfStream (v2ArbKissatPreludeLksfBytes progNat fuelNat workCap stubRet) =
      some (v2ArbKissatPreludeDecls progNat fuelNat workCap stubRet) ∧
    v2PiLpiStream (v2ArbKissatPreludeDecls progNat fuelNat workCap stubRet) = true := by
  have hStr : v2PiLpiStream (v2ArbKissatPreludeDecls progNat fuelNat workCap stubRet) = true := by
    unfold v2ArbKissatPreludeDecls kwPinWpCtorTypeArb kwPinEvalNbType kwPinEvalNbVal
    t_kernel_rfl
  refine ⟨?_, hStr⟩
  unfold v2ArbKissatPreludeLksfBytes
  dsimp only
  let exprs : List KwExprEnc :=
    kwBaseExprs "bv_solve_bytes_buf" progNat fuelNat workCap stubRet stubRet ++
      [ .base (.const 26 []), .base (.forallE 17 2 84), .base (.lam 17 2 10)
      , .base (.sort 3), .base (.forallE 25 87 87), .base (.forallE 17 10 11)
      , .base (.lam 25 87 89), .base (.const 28 [2]), .base (.app 91 10)
      , .base (.forallE 25 87 92), .base (.lam 17 10 10), .base (.lam 25 87 94)
      , .base (.app 91 11), .base (.app 91 12), .base (.forallE 18 96 97)
      , .base (.forallE 17 10 98), .base (.forallE 25 87 99), .base (.lam 18 96 10)
      , .base (.lam 17 10 101), .base (.lam 25 87 102), .base (.const 28 [0])
      , .base (.app 104 84), .base (.forallE 17 105 4), .base (.const 3 [])
      , .base (.const 6 []), .base (.app 108 107), .base (.lam 17 105 109) ]
  change decodeLksfStream
    (kwEncLksfStream v2LitKissatNames v2LitKissatLevels exprs v2LitKissatFullPreludeDeclEncs) =
    some (v2ArbKissatPreludeDecls progNat fuelNat workCap stubRet)
  have hNmOk : v2LitKissatNames.all sfNameEncOkB = true := by
    simp only [v2LitKissatNames, kwBaseNames, List.cons_append, List.nil_append,
      List.all_cons, List.all_nil, sfNameEncOkB]
    decide
  have hLvOk : v2LitKissatLevels.all sfLevelEncOkB = true := by decide
  have hExOk : exprs.all kwExprEncOkB = true := by
    simp only [exprs, kwBaseExprs, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      kwExprEncOkB, sfExprEncOkB, decide_eq_true hp, decide_eq_true hf, decide_eq_true hw,
      decide_eq_true hs]
    decide
  have hDcOk : v2LitKissatFullPreludeDeclEncs.all sfDeclEncOkB = true := by decide
  rw [decodeLksfStream_kwEncLksfStream _ _ _ _ hNmOk hLvOk hExOk hDcOk
    ⟨by decide, by decide, by simp [exprs, kwBaseExprs], by decide⟩]
  unfold kwEvalLksf v2ArbKissatPreludeDecls kwPinWpCtorTypeArb kwPinEvalNbType kwPinEvalNbVal
  have hG : (v2LitKissatNames.length > 65536 || v2LitKissatLevels.length > 65536 ||
      exprs.length > 65536 || v2LitKissatFullPreludeDeclEncs.length > 65536) = false := by
    simp [exprs, v2LitKissatNames, kwBaseNames, v2LitKissatLevels, kwBaseLevels, kwBaseExprs,
      v2LitKissatFullPreludeDeclEncs]
  simp only [hG, Bool.false_eq_true, ↓reduceIte]
  have hNmEv : sfEvalNamesAux v2LitKissatNames #[] =
      some #[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
            , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
            , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
            , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
            , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
            , lkStrName1 "bvSolveRc", lkStrName1 "kissat_unsat_ok", lkStrName1 "a"
            , lkStrName1 "b", lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1"
            , lkStrName1 "w", lkStrName1 "h", lkStrName1 "u", lkStrName1 "α"
            , lkStrName1 "Char", lkStrName2 "Char" "ofNat", lkStrName1 "List"
            , lkStrName2 "List" "nil", lkStrName2 "List" "cons"
            , lkStrName2 "String" "ofList" ] := by
    simp only [v2LitKissatNames, kwBaseNames, lkStrName1, lkStrName2,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]
    rfl
  simp only [hNmEv, bind, Option.bind]
  rw [show sfEvalLevelsAux _ v2LitKissatLevels #[] =
    some #[.zero, .succ .zero, .param (lkStrName1 "u"), .succ (.param (lkStrName1 "u"))] from rfl]
  dsimp only [Option.bind]
  rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, akw_kwEvalExprsAux_eq_rev]
  rfl

/-! ## 5. Concrete 0-Hyp Instantiations on ALL THREE Real Circuits -/

/-- **0-Hyp Circuit #1 (`kissatXorSelfProgBytes`, `144` B, `¬((x : BitVec 8) ^ x = 0#8)`,
`workCap = 8192`):**
full 15-decl `WFStd3CastB` + `TrEnvCastB` + `EnvFreshAligned` + consistency + 12-pin
`mvKissatCicArb` decode + `v2PiLpiStream` prelude + `BVProg.parse` + `kissatXorSelfExpr.Unsat` +
`NativeBinAlignedSlabIndep` + `rc = 20 → kissatXorSelfExpr.Unsat` (live HIT → `V2DynHitSoundB8`
is proved universally in `v2ArbKissat_concrete_inhabited`). -/
theorem v2ArbKissat_xorSelf_0hyp :
    BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr ∧
    kissatXorSelfExpr.Unsat ∧
    ∃ (rc : UInt64) (budSub8 bud8 : VBudget),
      let env := envArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat
      let lkenv := lkenvArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk kissatXorSelfProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
      (rc = (20 : UInt64) → kissatXorSelfExpr.Unsat) ∧
      decodeLkmvBlob (mvKissatCicArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat) =
        some (kwPinBlobArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
      decodeLksfStream
        (v2ArbKissatPreludeLksfBytes kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat) =
        some (v2ArbKissatPreludeDecls kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
      v2PiLpiStream
        (v2ArbKissatPreludeDecls kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat) =
        true ∧
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 lkenv ∧
      EnvFreshAligned lkenv env ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
        t (.const stdFalseName [])) ∧
      lkSfEnvPassesPins lkenv
        (kwPinSpecsArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat) := by
  have hFit : kissatXorSelfProgBytes.length + kissatFuelBytes.length + kissatWorkCap8K ≤
      qbe3MaxBytes := by
    rw [kissatXorSelfProgBytes_length, kissatFuelBytes_length]; unfold kissatWorkCap8K qbe3MaxBytes
    decide
  obtain ⟨rc, budSub8, bud8, hSi, _, hU, _, hWf, hTr, hAl, hCons, hPass, _⟩ :=
    v2ArbKissat_concrete_inhabited kissatXorSelfProgBytes kissatFuelBytes kissatWorkCap8K hFit
  have hP : kissatXorSelfProgNat < (2 ^ 64) ^ 64 :=
    akw_encodeBytes_lt_pow64_64 (by rw [kissatXorSelfProgBytes_length]; decide)
  have hF : kissatFuelNat < (2 ^ 64) ^ 64 :=
    akw_encodeBytes_lt_pow64_64 (by rw [kissatFuelBytes_length]; decide)
  have hDecMv := mvKissatCicArb_decode_exact kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
    rc.toNat hP hF (by decide) rc.toBitVec.isLt
  have hPre := v2ArbKissatPrelude_decode_and_v2PiLpiStream kissatXorSelfProgNat kissatFuelNat
    kissatWorkCap8K rc.toNat hP hF (by decide) rc.toBitVec.isLt
  exact ⟨kissatXorSelfProgBytes_parse, kissatXorSelfExpr_unsat, rc, budSub8, bud8, hSi,
    fun h20 => hU h20 kissatXorSelfExpr kissatXorSelfProgBytes_parse, hDecMv.2.2,
    hPre.1, hPre.2, hWf, hTr, hAl, hCons, hPass⟩

/-- **0-Hyp Circuit #2 (`kissatUnsatProgBytes`, `168` B, `¬(((x : BitVec 1) &&& y) ||| x = x)`,
`workCap = 8192`, `rc = 20#64` pinned):**
full 15-decl `WFStd3CastB` + `TrEnvCastB` + `EnvFreshAligned` + consistency + `mv_kissat_cic`
decode + `v2PiLpiStream` prelude + `rc = 20#64`! -/
theorem v2ArbKissat_unsat_0hyp :
    BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧
    kissatUnsatExpr.Unsat ∧
    NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA kissatWorkCap8K 20 ∧
    decodeLkmvBlob (mvKissatCicArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) =
      some (kwPinBlobArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) ∧
    decodeLksfStream
      (v2ArbKissatPreludeLksfBytes kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) =
      some (v2ArbKissatPreludeDecls kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) ∧
    v2PiLpiStream
      (v2ArbKissatPreludeDecls kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) = true ∧
    ∃ budSub8 bud8,
      let env := envArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
      let lkenv := lkenvArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 lkenv ∧
      EnvFreshAligned lkenv env ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
        t (.const stdFalseName [])) ∧
      lkSfEnvPassesPins lkenv
        (kwPinSpecsArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) := by
  have hFit : kissatUnsatProgBytes.length + kissatFuelBytes.length + kissatWorkCap8K ≤
      qbe3MaxBytes := by
    rw [kissatUnsatProgBytes_length, kissatFuelBytes_length]; unfold kissatWorkCap8K qbe3MaxBytes
    decide
  obtain ⟨rc, budSub8, bud8, _, hUniq, _, _, hWf, hTr, hAl, hCons, hPass, _⟩ :=
    v2ArbKissat_concrete_inhabited kissatUnsatProgBytes kissatFuelBytes kissatWorkCap8K hFit
  have hrc20 : rc = 20 := (hUniq 20 bvSolve_kissatUnsat_alignedSlabIndep_20).symm
  subst hrc20
  have hP : kissatUnsatProgNat < (2 ^ 64) ^ 64 :=
    akw_encodeBytes_lt_pow64_64 (by rw [kissatUnsatProgBytes_length]; decide)
  have hF : kissatFuelNat < (2 ^ 64) ^ 64 :=
    akw_encodeBytes_lt_pow64_64 (by rw [kissatFuelBytes_length]; decide)
  have hDecMv := mvKissatCicArb_decode_exact kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
    20 hP hF (by decide) (by decide)
  have hPre := v2ArbKissatPrelude_decode_and_v2PiLpiStream kissatUnsatProgNat kissatFuelNat
    kissatWorkCap8K 20 hP hF (by decide) (by decide)
  exact ⟨kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat, bvSolve_kissatUnsat_alignedSlabIndep_20,
    hDecMv.2.2, hPre.1, hPre.2, budSub8, bud8, hWf, hTr, hAl, hCons, hPass⟩

/-- **0-Hyp Circuit #3 — Real SAT Negative Control (`kissatSatProgBytes`, `104` B,
`(x : BitVec 8) = 0#8`, `workCap = 8192`):**
proves `¬ kissatSatExpr.Unsat`, `rc ≠ 20#64` (compiled `bv_solve_bytes_buf` CANNOT return `20#64`!),
`¬ IsDefEqCastB ... eSatV (trNatLit 20) Nat` (CANNOT forge `claimRet = 20`!), `mvKissatCicArb`
decode, `v2PiLpiStream` prelude acceptance, `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, and
consistency! -/
theorem v2ArbKissat_sat_negControl_0hyp :
    BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧
    ¬ kissatSatExpr.Unsat ∧
    ∃ (rc : UInt64) (budSub8 bud8 : VBudget),
      let env := envArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
      let lkenv := lkenvArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
      let eSatV : VExpr := VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr kissatSatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K,
         .const vNameNativeBinWpCtor []]
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk kissatSatProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
      rc ≠ (20 : UInt64) ∧
      decodeLkmvBlob (mvKissatCicArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) =
        some (kwPinBlobArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
      decodeLksfStream
        (v2ArbKissatPreludeLksfBytes kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) =
        some (v2ArbKissatPreludeDecls kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
      v2PiLpiStream
        (v2ArbKissatPreludeDecls kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) = true ∧
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 lkenv ∧
      EnvFreshAligned lkenv env ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
        t (.const stdFalseName [])) ∧
      lkSfEnvPassesPins lkenv
        (kwPinSpecsArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
      (¬ IsDefEqCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
        eSatV (trNatLit 20) (.const vNameNat [])) := by
  have hFit : kissatSatProgBytes.length + kissatFuelBytes.length + kissatWorkCap8K ≤
      qbe3MaxBytes := by
    rw [kissatSatProgBytes_length, kissatFuelBytes_length]; unfold kissatWorkCap8K qbe3MaxBytes
    decide
  obtain ⟨rc, budSub8, bud8, hSi, _, _, hSat, hWf, hTr, hAl, hCons, hPass, _, _, _, _, _,
      hSatRef, _⟩ :=
    v2ArbKissat_concrete_inhabited kissatSatProgBytes kissatFuelBytes kissatWorkCap8K hFit
  have hSatWit : ∃ e, BVProg.parse kissatSatProgBytes = some e ∧ ¬ e.Unsat :=
    ⟨kissatSatExpr, kissatSatProgBytes_parse, kissatSatExpr_not_unsat⟩
  have hP : kissatSatProgNat < (2 ^ 64) ^ 64 :=
    akw_encodeBytes_lt_pow64_64 (by rw [kissatSatProgBytes_length]; decide)
  have hF : kissatFuelNat < (2 ^ 64) ^ 64 :=
    akw_encodeBytes_lt_pow64_64 (by rw [kissatFuelBytes_length]; decide)
  have hDecMv := mvKissatCicArb_decode_exact kissatSatProgNat kissatFuelNat kissatWorkCap8K
    rc.toNat hP hF (by decide) rc.toBitVec.isLt
  have hPre := v2ArbKissatPrelude_decode_and_v2PiLpiStream kissatSatProgNat kissatFuelNat
    kissatWorkCap8K rc.toNat hP hF (by decide) rc.toBitVec.isLt
  exact ⟨kissatSatProgBytes_parse, kissatSatExpr_not_unsat, rc, budSub8, bud8, hSi,
    hSat hSatWit, hDecMv.2.2, hPre.1, hPre.2, hWf, hTr, hAl, hCons, hPass, hSatRef hSatWit⟩

end

#assert_std3 envArbKissat
#assert_std3 budArbKissat
#assert_std3 lkenvArbKissat
#assert_std3 v2ArbKissatPreludeDecls
#assert_std3 v2ArbKissatPreludeLksfBytes
#assert_std3 wfStd3CastB7_arbKissat
#assert_std3 wfStd3CastB7_arbKissat_consistent
#assert_std3 trEnvCastB_arbKissat
#assert_std3 envFreshAligned_arbKissat
#assert_std3 lkenvArbKissat_passes_pins
#assert_std3 v2ArbKissatPinnedEnvRecsOk_arbKissat
#assert_std3 v2ArbKissat_concrete_inhabited
#assert_std3 v2ArbKissatPrelude_decode_and_v2PiLpiStream
#assert_std3 v2ArbKissat_xorSelf_0hyp
#assert_std3 v2ArbKissat_unsat_0hyp
#assert_std3 v2ArbKissat_sat_negControl_0hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatWitEnv
