/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.SpecEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp

/-!
# Formal Read-Only Specs for `ProofGate` & `DispatchWp` (`Accel/Hook/ProofGateSpec`)

Extends `Hook/SpecEnv` **without modifying any existing `Hook/` file**:
1. **Exact `<= std3` Axiom, `Quot` Whitelist, & Declaration Safety Models**:
   - `std3PropextBytes`, `std3QuotBytes`, `std3SoundBytes`, `std3ClassicalBytes`,
     `std3ChoiceBytes`, `stdQuotMkBytes`, `stdQuotLiftBytes`, `stdQuotIndBytes`, `packedBytes`,
     `roNameIsStd3AxiomPure`, `roStdQuotTagPure`, `roNameIsStdQuotPure`, `roConstInfoIsSafeDecl`.
2. **Read-Only `TheoremVal.value` & `QuotVal.kind` Companions & Closure Model (`RoProofEnv`)**:
   - `RoThmValAt`: reads `TheoremVal.value` at `v + 16#64`; `RoQuotKindAt`: reads `QuotVal.kind`
     at `v + 16#64`, alongside untouched `SpecEnv.RoConstInfo`.
   - `roConstInfoDeclNames` (`InductiveVal.{all, ctors}`, `ConstructorVal.induct`,
     `RecursorVal.{all, rules[].ctor}`), `roExprConsts` (including `Expr.proj.typeName`),
     `roExprNodesSafe` (structural non-`fvar`/`mvar` + child `Expr.Data` mask check).
   - `RoExprClosedStd3 pe e`: pure transitive-closure soundness predicate matching `CollectAxioms`
     parity + defense-in-depth `Expr.Data` child flag checks + `quotInfo` whitelist + `<= std3`.
3. **Caller Scratch & Config Layouts**:
   - `proofGateScratchHdrMem`, `proofGateScratchMem` (80 B + buffers), `RoWpHookConfig` (32 B).
4. **All `17` Read-Only `WP` Function Specifications (`XPost := False`, `Eq m_ro` preserved)**:
   - `lkRoStrEqPackedSpec`, `lkRoNameIsStd3AxiomSpec`, `lkRoStdQuotTagSpec`,
     `lkRoNameIsStdQuotSpec`, `lkRoCinfoIsSafeDeclSpec`, `lkRoVisContainsSpec`,
     `lkRoVisEnqueueSpec`, `lkRoEnqueueNameListSpec`, `lkRoEnqueueRecCtorsSpec`,
     `lkRoEnqueueCinfoNamesSpec`, `lkRoPushRecRulesSpec`, `lkRoPushCinfoExprsSpec`,
     `lkRoScanExprStkSpec`, `lkRoCheckExprStd3Spec`, `lkRoFillWpBaseSpec`,
     `lkRoRecognizeWpTriggerSpec`, `lkHookPrepareWpRoSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec

@[expose] public section

/-! ## 1. Pure `<= std3` Axiom, Safe-Decl, & Packed-Byte Models -/

/-- NUL-terminated UTF-8 byte lists matching Lean `4.37.0` `lean_string_object`
(`m_size = len + 1`). -/
def std3PropextBytes : List UInt8 := [0x70, 0x72, 0x6F, 0x70, 0x65, 0x78, 0x74, 0x00]
def std3QuotBytes : List UInt8 := [0x51, 0x75, 0x6F, 0x74, 0x00]
def std3SoundBytes : List UInt8 := [0x73, 0x6F, 0x75, 0x6E, 0x64, 0x00]
def std3ClassicalBytes : List UInt8 :=
  [0x43, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x63, 0x61, 0x6C, 0x00]
def std3ChoiceBytes : List UInt8 := [0x63, 0x68, 0x6F, 0x69, 0x63, 0x65, 0x00]
def stdQuotMkBytes : List UInt8 := [0x6D, 0x6B, 0x00]
def stdQuotLiftBytes : List UInt8 := [0x6C, 0x69, 0x66, 0x74, 0x00]
def stdQuotIndBytes : List UInt8 := [0x69, 0x6E, 0x64, 0x00]

/-- Bits `40..42` of `Expr.Data`: `hasFVar | hasExprMVar | hasLevelMVar`. -/
def lkNoFVarMVarMask : BitVec 64 := 0x0000070000000000#64

/-- Bits `40..43` of `Expr.Data`: `hasFVar | hasExprMVar | hasLevelMVar | hasLevelParam`. -/
def lkNoFVarMVarLParamMask : BitVec 64 := 0x00000F0000000000#64

/-- Unpack `sz` little-endian bytes (`0 ≤ sz ≤ 16`) from `(w0, w1)`. -/
def packedBytes (sz : Nat) (w0 w1 : BitVec 64) : List UInt8 :=
  (List.range sz).map fun i =>
    let w := if i < 8 then w0 else w1
    let sh := if i < 8 then i * 8 else (i - 8) * 8
    UInt8.ofNat (((w >>> (BitVec.ofNat 64 sh)) &&& 255#64).toNat)

/-- Pure predicate characterizing the exact three Lean 4 standard axioms (`propext`, `Quot.sound`,
`Classical.choice`), independent of `Name` hash. -/
def roNameIsStd3AxiomPure : RoNameVal → Bool
  | .str .anon s _ => s == std3PropextBytes
  | .str (.str .anon p _) s _ =>
    (p == std3QuotBytes && s == std3SoundBytes) ||
    (p == std3ClassicalBytes && s == std3ChoiceBytes)
  | _ => false

/-- Pure tag (`1 = Quot`, `2 = Quot.mk`, `3 = Quot.lift`, `4 = Quot.ind`, `0 = none`) matching
`lk_ro_std_quot_tag`. -/
def roStdQuotTagPure : RoNameVal → BitVec 32
  | .str .anon s _ => if s == std3QuotBytes then 1#32 else 0#32
  | .str (.str .anon p _) s _ =>
    if p == std3QuotBytes then
      if s == stdQuotMkBytes then 2#32
      else if s == stdQuotLiftBytes then 3#32
      else if s == stdQuotIndBytes then 4#32
      else 0#32
    else 0#32
  | _ => 0#32

/-- Pure predicate characterizing the exact four Lean 4 primitive quotient constants
`{Quot, Quot.mk, Quot.lift, Quot.ind}`. -/
def roNameIsStdQuotPure (nm : RoNameVal) : Bool :=
  roStdQuotTagPure nm != 0#32

/-- Pure single-declaration safety predicate matching `lk_ro_cinfo_is_safe_decl` (`tags 0..7`).
For `quotInfo`, requires `cval.name ∈ {Quot, Quot.mk, Quot.lift, Quot.ind}` matching
`QuotVal.kind` (`0 = Quot`, `1 = Quot.mk`, `2 = Quot.lift`, `3 = Quot.ind`). -/
def roConstInfoIsSafeDecl (ci : RoConstInfoVal) (quotKindOpt : Option (BitVec 8) := none) : Bool :=
  match ci with
  | .axInfo cv isU => isU == 0#8 && roNameIsStd3AxiomPure cv.name
  | .defnInfo _ _ _ saf _ => saf == 1#8
  | .thmInfo _ => true
  | .opaqueInfo _ => false
  | .quotInfo cv =>
    match quotKindOpt with
    | some qk =>
      let qt := roStdQuotTagPure cv.name
      qt != 0#32 && qt == qk.setWidth 32 + 1#32
    | none => false
  | .inductInfo _ _ _ _ _ _ _ isU _ => isU == 0#8
  | .ctorInfo _ _ _ _ _ isU => isU == 0#8
  | .recInfo _ _ _ _ _ _ _ _ isU => isU == 0#8

/-! ## 2. Transitive Proof-Term Closure Model (`RoProofEnv`, `RoExprClosedStd3`) -/

/-- Pure child `Expr`s extracted from a `ConstantInfo` (with optional `TheoremVal.value`). -/
def roConstInfoDeclExprs (ci : RoConstInfoVal) (thmValOpt : Option RoExprVal) : List RoExprVal :=
  match ci with
  | .axInfo cv _ => [cv.type]
  | .defnInfo cv val _ _ _ => [cv.type, val]
  | .thmInfo cv =>
    match thmValOpt with
    | some val => [cv.type, val]
    | none => [cv.type]
  | .opaqueInfo cv => [cv.type]
  | .quotInfo cv => [cv.type]
  | .inductInfo cv _ _ _ _ _ _ _ _ => [cv.type]
  | .ctorInfo cv _ _ _ _ _ => [cv.type]
  | .recInfo cv _ _ _ _ _ rules _ _ => cv.type :: rules.map RoRecRuleVal.rhs

/-- Pure constant `Name`s directly referenced by `ConstantInfo` metadata fields
(`InductiveVal.{all, ctors}`, `ConstructorVal.induct`, `RecursorVal.{all, rules[].ctor}`). -/
def roConstInfoDeclNames : RoConstInfoVal → List RoNameVal
  | .inductInfo _ _ _ _ all ctors _ _ _ => all ++ ctors
  | .ctorInfo _ ind _ _ _ _ => [ind]
  | .recInfo _ all _ _ _ _ rules _ _ => all ++ rules.map RoRecRuleVal.ctor
  | _ => []

/-- Expected `Expr.Data` defense-in-depth mask for a declaration's expressions: bits `40..43` for
monomorphic declarations (`levelParams = []`), bits `40..42` for universe-polymorphic ones. -/
def roDeclDataMask : RoConstInfoVal → BitVec 64
  | .axInfo cv _ | .defnInfo cv _ _ _ _ | .thmInfo cv | .opaqueInfo cv
  | .quotInfo cv | .inductInfo cv _ _ _ _ _ _ _ _ | .ctorInfo cv _ _ _ _ _
  | .recInfo cv _ _ _ _ _ _ _ _ =>
    if cv.levelParams.isEmpty then lkNoFVarMVarLParamMask else lkNoFVarMVarMask

/-- Pure syntactic absence of `Expr.fvar` and `Expr.mvar` anywhere in `e`. -/
def roExprNoFVarMVar : RoExprVal → Prop
  | .bvar _ _ | .sort _ _ | .const _ _ _ | .lit _ _ => True
  | .fvar _ _ | .mvar _ _ => False
  | .app _ fn arg => roExprNoFVarMVar fn ∧ roExprNoFVarMVar arg
  | .lam _ _ _ ty bd => roExprNoFVarMVar ty ∧ roExprNoFVarMVar bd
  | .forallE _ _ _ ty bd => roExprNoFVarMVar ty ∧ roExprNoFVarMVar bd
  | .letE _ _ _ ty val bd => roExprNoFVarMVar ty ∧ roExprNoFVarMVar val ∧ roExprNoFVarMVar bd
  | .mdata _ inner => roExprNoFVarMVar inner
  | .proj _ _ _ st => roExprNoFVarMVar st

/-- Pure syntactic non-`fvar`/`mvar` AND per-node `Expr.Data` mask check across every
subexpression of `e` (excluding `looseBVarRange[44..63]`, so bound variables inside binders pass
while forged root-only `Expr.Data = 0` with dirty child flags is caught!). -/
def roExprNodesSafe (mask : BitVec 64) : RoExprVal → Prop
  | .bvar d _ | .sort d _ | .const d _ _ | .lit d _ => (d &&& mask) = 0#64
  | .fvar _ _ | .mvar _ _ => False
  | .app d fn arg => (d &&& mask) = 0#64 ∧ roExprNodesSafe mask fn ∧ roExprNodesSafe mask arg
  | .lam d _ _ ty bd => (d &&& mask) = 0#64 ∧ roExprNodesSafe mask ty ∧ roExprNodesSafe mask bd
  | .forallE d _ _ ty bd =>
    (d &&& mask) = 0#64 ∧ roExprNodesSafe mask ty ∧ roExprNodesSafe mask bd
  | .letE d _ _ ty val bd =>
    (d &&& mask) = 0#64 ∧ roExprNodesSafe mask ty ∧ roExprNodesSafe mask val ∧
      roExprNodesSafe mask bd
  | .mdata d inner => (d &&& mask) = 0#64 ∧ roExprNodesSafe mask inner
  | .proj d _ _ st => (d &&& mask) = 0#64 ∧ roExprNodesSafe mask st

/-- All constant names syntactically occurring in `e` (including `Expr.proj.typeName`). -/
def roExprConsts : RoExprVal → List RoNameVal
  | .bvar _ _ | .fvar _ _ | .mvar _ _ | .sort _ _ | .lit _ _ => []
  | .const _ nm _ => [nm]
  | .app _ fn arg => roExprConsts fn ++ roExprConsts arg
  | .lam _ _ _ ty bd => roExprConsts ty ++ roExprConsts bd
  | .forallE _ _ _ ty bd => roExprConsts ty ++ roExprConsts bd
  | .letE _ _ _ ty val bd => roExprConsts ty ++ roExprConsts val ++ roExprConsts bd
  | .mdata _ inner => roExprConsts inner
  | .proj _ tnm _ st => tnm :: roExprConsts st

/-- Every constant name referenced in `e` satisfies the `LK_H_MAX_NAME_DEPTH = 64` bound. -/
def roExprNamesDepthOk (e : RoExprVal) : Prop :=
  ∀ nm ∈ roExprConsts e, nm.depth ≤ 64

/-- Full proof-gate environment model: `RoEnvModel` plus `TheoremVal.value` and `QuotVal.kind`. -/
structure RoProofEnv where
  base : RoEnvModel
  thmVal : RoNameVal → Option RoExprVal
  quotKind : RoNameVal → Option (BitVec 8) := fun _ => none

/-- Child `Expr`s of declaration `nm` in `pe`. -/
def roProofEnvDeclExprs (pe : RoProofEnv) (nm : RoNameVal) (ci : RoConstInfoVal) :
    List RoExprVal :=
  roConstInfoDeclExprs ci (pe.thmVal nm)

/-- Single-step constant dependency in `pe` (both `ConstantInfo` metadata names and `Expr`
constants, matching `CollectAxioms` parity). -/
def RoConstStep (pe : RoProofEnv) (nm nm' : RoNameVal) : Prop :=
  ∃ ci, roEnvFindPure pe.base nm = some ci ∧
    (nm' ∈ roConstInfoDeclNames ci ∨
     ∃ e ∈ roProofEnvDeclExprs pe nm ci, nm' ∈ roExprConsts e)

/-- Reflexive-transitive closure of constant dependencies in `pe`. -/
inductive RoConstReach (pe : RoProofEnv) : RoNameVal → RoNameVal → Prop where
  | refl (nm : RoNameVal) : RoConstReach pe nm nm
  | step {a b c : RoNameVal} : RoConstStep pe a b → RoConstReach pe b c → RoConstReach pe a c

/-- Constant `nm` is transitively reachable from expression `e` in `pe`. -/
def RoExprReachesConst (pe : RoProofEnv) (e : RoExprVal) (nm : RoNameVal) : Prop :=
  ∃ nm0 ∈ roExprConsts e, RoConstReach pe nm0 nm

/-- Declaration `nm` exists in `pe`, is safe (non-opaque, non-partial, non-unsafe, std3-only for
axioms on both `cval.name` and key `nm`, whitelisted `Quot` primitives with matching `kind` on
both `cval.name` and key `nm`), and all its `Expr`s pass `roExprNodesSafe`. -/
def RoConstSafeStd3 (pe : RoProofEnv) (nm : RoNameVal) : Prop :=
  ∃ ci,
    roEnvFindPure pe.base nm = some ci ∧
    roConstInfoIsSafeDecl ci (pe.quotKind nm) = true ∧
    (∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true) ∧
    (∀ cv, ci = .quotInfo cv → roNameIsStdQuotPure nm = true) ∧
    (∀ e ∈ roProofEnvDeclExprs pe nm ci, roExprNodesSafe (roDeclDataMask ci) e)

/-- **Master Pure Proof-Gate Soundness Predicate (`RoExprClosedStd3`)**:
`e` passes `roExprNodesSafe lkNoFVarMVarLParamMask` (no `fvar`/`mvar` and clean child `Expr.Data`
bits `40..43`), and every transitively reachable constant `nm` (through `Expr.const`,
`Expr.proj.typeName`, `type`, `defn.value`, `thm.value`, `InductiveVal.{all, ctors}`,
`ConstructorVal.induct`, and `RecursorVal.{all, rules[].ctor, rules[].rhs}`) satisfies
`RoConstSafeStd3 pe nm`. -/
def RoExprClosedStd3 (pe : RoProofEnv) (e : RoExprVal) : Prop :=
  roExprNodesSafe lkNoFVarMVarLParamMask e ∧
  ∀ nm, RoExprReachesConst pe e nm → RoConstSafeStd3 pe nm

/-! ## 3. Read-Only `TheoremVal.value` / `QuotVal.kind` Companions & `Wp` Trigger Models -/

/-- Companion read-only heap predicate reading `TheoremVal.value` at `v + 16#64` (field 1 of
`TheoremVal`, where `v = ctor_get(ciPtr, 0)`), keeping `SpecEnv.RoConstInfo` untouched. -/
def RoThmValAt (m_ro : Mem 64) (ciPtr : BitVec 64) (val : RoExprVal) : Prop :=
  ∃ (v valP : BitVec 64),
    RoCell64 m_ro (ciPtr + 8#64) v ∧
    RoCell64 m_ro (v + 16#64) valP ∧
    RoExpr m_ro valP val

/-- Companion read-only heap predicate reading `QuotVal.kind` at `v + 16#64` (scalar byte offset 8
after `toConstantVal` in `QuotVal`, where `v = ctor_get(ciPtr, 0)`), keeping `SpecEnv.RoConstInfo`
untouched. -/
def RoQuotKindAt (m_ro : Mem 64) (ciPtr : BitVec 64) (kind : BitVec 8) : Prop :=
  ∃ (v : BitVec 64),
    RoCell64 m_ro (ciPtr + 8#64) v ∧
    RoCell8 m_ro (v + 16#64) kind

/-- All constant names referenced by a `ConstantInfo` (metadata names and child `Expr`s) have
`depth ≤ 64`. -/
def roConstInfoNamesDepthOk (pe : RoProofEnv) (nm : RoNameVal) (ci : RoConstInfoVal) : Prop :=
  (∀ nm' ∈ roConstInfoDeclNames ci, nm'.depth ≤ 64) ∧
  (∀ e ∈ roProofEnvDeclExprs pe nm ci, roExprNamesDepthOk e)

/-- Read-only realization of `RoProofEnv` inside `m_ro` (extends `SpecEnv.RoEnv` with
`TheoremVal.value`, `QuotVal.kind`, and `depth ≤ 64` name hygiene). -/
def RoProofEnvRep (m_ro : Mem 64) (env : BitVec 64) (pe : RoProofEnv) : Prop :=
  Spec.RoEnv m_ro env pe.base ∧
  (∀ (nm : RoNameVal) (ci : RoConstInfoVal),
    roEnvFindPure pe.base nm = some ci →
    roConstInfoNamesDepthOk pe nm ci ∧
    match ci with
    | .thmInfo cv =>
      ∃ (val : RoExprVal),
        pe.thmVal nm = some val ∧
        ∀ (ciPtr : BitVec 64), RoConstInfo m_ro ciPtr (.thmInfo cv) →
          RoThmValAt m_ro ciPtr val
    | .quotInfo cv =>
      ∃ (qk : BitVec 8),
        pe.quotKind nm = some qk ∧
        ∀ (ciPtr : BitVec 64), RoConstInfo m_ro ciPtr (.quotInfo cv) →
          RoQuotKindAt m_ro ciPtr qk
    | _ => True)

/-- Pure recognized `Wp` trigger descriptor (`kind = 2` for 5-arg `runSafeLqb0Wp`,
`kind = 3` for 4-arg `evalWpLqb0`). -/
structure RoWpTrigVal where
  kind : BitVec 32
  progNat : Nat
  inBufNat : Nat
  scrLen : Nat
  fuel : Nat
  proofExpr : RoExprVal
  deriving DecidableEq

/-- Pure `Wp` trigger recognizer matching `lk_ro_recognize_wp_trigger`. -/
def roRecognizeWpTriggerPure (ex : RoExprVal) (rslOpt evalOpt : Option RoNameVal) :
    Option RoWpTrigVal :=
  if exprDataIsGround ex.data then
    match ex with
    | .app _ (.app _ (.app _ (.app _ (.const _ hnm [])
        (.lit _ (.natVal progNat))) (.lit _ (.natVal inBufNat)))
        (.lit _ (.natVal scrLen))) proofExpr =>
      if evalOpt == some hnm ∧ scrLen ≤ maxArenaLen ∧ exprDataIsGround proofExpr.data then
        some ⟨3#32, progNat, inBufNat, scrLen, 0, proofExpr⟩
      else none
    | .app _ (.app _ (.app _ (.app _ (.app _ (.const _ hnm [])
        (.lit _ (.natVal progNat))) (.lit _ (.natVal inBufNat)))
        (.lit _ (.natVal scrLen))) (.lit _ (.natVal fuel))) proofExpr =>
      if rslOpt == some hnm ∧ scrLen ≤ maxArenaLen ∧ fuel < u64Mod ∧
          exprDataIsGround proofExpr.data then
        some ⟨2#32, progNat, inBufNat, scrLen, fuel, proofExpr⟩
      else none
    | _ => none
  else none

/-! ## 4. Caller Scratch & Config Layouts (`LkProofGateScratch`, `LkWpHookConfig`) -/

/-- Caller-owned 56-byte header of `LkProofGateScratch` (preceding `wl` at `+56`). -/
def proofGateScratchHdrMem
    (scPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps : BitVec 64) :
    Mem 64 → Prop :=
  cell64 scPtr exprStk ⋆
  cell64 (scPtr + 8#64) exprCap ⋆
  cell64 (scPtr + 16#64) exprSp ⋆
  cell64 (scPtr + 24#64) visBuf ⋆
  cell64 (scPtr + 32#64) visCap ⋆
  cell64 (scPtr + 40#64) visLen ⋆
  cell64 (scPtr + 48#64) maxSteps

/-- Complete caller-owned `LkProofGateScratch` (80 B struct + `expr_stk`, `vis_buf`, `wl.pairs`). -/
def proofGateScratchMem (scPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps
    pairsPtr capPairs wlMaxSteps : BitVec 64)
    (stkWs visWs wlWs : List (BitVec 64)) : Mem 64 → Prop :=
  proofGateScratchHdrMem scPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps ⋆
  worklistMem (scPtr + 56#64) pairsPtr capPairs wlMaxSteps wlWs ⋆
  array64 exprStk stkWs ⋆
  array64 visBuf visWs

/-- Read-only 32-byte `LkWpHookConfig` struct inside `m_ro`. -/
def RoWpHookConfig (m_ro : Mem 64) (cfgPtr : BitVec 64)
    (rslOpt evalOpt : Option RoNameVal) (pins : List RoPinSpec) : Prop :=
  ∃ (rslPtr evalPtr pinsPtr : BitVec 64),
    cfgPtr ≠ 0#64 ∧
    RoCell64 m_ro cfgPtr rslPtr ∧
    RoCell64 m_ro (cfgPtr + 8#64) evalPtr ∧
    RoCell64 m_ro (cfgPtr + 16#64) pinsPtr ∧
    RoCell64 m_ro (cfgPtr + 24#64) (BitVec.ofNat 64 pins.length) ∧
    (match rslOpt with
     | none => rslPtr = 0#64
     | some nm => rslPtr ≠ 0#64 ∧ RoName m_ro rslPtr nm ∧ nm.depth ≤ 64) ∧
    (match evalOpt with
     | none => evalPtr = 0#64
     | some nm => evalPtr ≠ 0#64 ∧ RoName m_ro evalPtr nm ∧ nm.depth ≤ 64) ∧
    (pins.length > 0 → pinsPtr ≠ 0#64) ∧
    RoPinEntries m_ro pinsPtr pins

/-! ## 5. All `17` Strictly Read-Only `WP` Function Specifications (`XPost := False`) -/

/-- Read-only invariant on visited/BFS-queue prefix `visWs[0..visLen-1]` storing `visNms`. -/
def PgVisOk (m_ro : Mem 64) (visWs : List (BitVec 64)) (visLen : Nat)
    (visNms : List RoNameVal) : Prop :=
  visLen ≤ visWs.length ∧
  visNms.length = visLen ∧
  ∀ (k : Nat) (p : BitVec 64) (nm : RoNameVal),
    k < visLen → visWs[k]? = some p → visNms[k]? = some nm →
    RoName m_ro p nm ∧ nm.depth ≤ 64

/-- Read-only invariant on expression worklist stack `stkWs[0..sp-1]` storing `stkExprs`. -/
def PgExprStkOk (m_ro : Mem 64) (stkWs : List (BitVec 64)) (sp : Nat)
    (stkExprs : List RoExprVal) : Prop :=
  sp ≤ stkWs.length ∧
  stkExprs.length = sp ∧
  ∀ (k : Nat) (p : BitVec 64) (e : RoExprVal),
    k < sp → stkWs[k]? = some p → stkExprs[k]? = some e →
    RoExpr m_ro p e ∧ roExprNamesDepthOk e

def lkRoStrEqPackedSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (sPtr, sz, w0, w1, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (bs : List UInt8) (R : Mem 64 → Prop),
      RoString m_ro sPtr bs ∧
      (Eq m_ro ⋆ R) m ∧
      Q (if 1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧ bs == packedBytes sz.toNat w0 w1
         then 1#32 else 0#32, ()) m

def lkRoNameIsStd3AxiomSpec : Spec [i64] [i32] :=
  fun (nmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (nm : RoNameVal) (R : Mem 64 → Prop),
      RoName m_ro nmPtr nm ∧
      (Eq m_ro ⋆ R) m ∧
      Q (if roNameIsStd3AxiomPure nm then 1#32 else 0#32, ()) m

def lkRoStdQuotTagSpec : Spec [i64] [i32] :=
  fun (nmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (nm : RoNameVal) (R : Mem 64 → Prop),
      RoName m_ro nmPtr nm ∧
      (Eq m_ro ⋆ R) m ∧
      Q (roStdQuotTagPure nm, ()) m

def lkRoNameIsStdQuotSpec : Spec [i64] [i32] :=
  fun (nmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (nm : RoNameVal) (R : Mem 64 → Prop),
      RoName m_ro nmPtr nm ∧
      (Eq m_ro ⋆ R) m ∧
      Q (if roNameIsStdQuotPure nm then 1#32 else 0#32, ()) m

def lkRoCinfoIsSafeDeclSpec : Spec [i64] [i32] :=
  fun (ciPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ci : RoConstInfoVal) (quotKindOpt : Option (BitVec 8))
      (R : Mem 64 → Prop),
      RoConstInfo m_ro ciPtr ci ∧
      (∀ cv, ci = .quotInfo cv → ∃ qk, quotKindOpt = some qk ∧ RoQuotKindAt m_ro ciPtr qk) ∧
      (Eq m_ro ⋆ R) m ∧
      Q (if roConstInfoIsSafeDecl ci quotKindOpt then 1#32 else 0#32, ()) m

def lkRoVisContainsSpec : Spec [i64, i64, i64] [i32] :=
  fun (visPtr, visLen, nmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (visWs : List (BitVec 64)) (visNms : List RoNameVal)
      (nm : RoNameVal) (R : Mem 64 → Prop),
      visLen.toNat ≤ visWs.length ∧
      visWs.length * 8 < 2 ^ 64 ∧
      visNms.length = visLen.toNat ∧
      (∀ (k : Nat) (p : BitVec 64) (knm : RoNameVal),
        k < visLen.toNat → visWs[k]? = some p → visNms[k]? = some knm → RoName m_ro p knm) ∧
      RoName m_ro nmPtr nm ∧
      (Eq m_ro ⋆ array64 visPtr visWs ⋆ R) m ∧
      ∀ (r : BitVec 32),
        (r = 1#32 → nm ∈ visNms) →
        (r = 0#32 ∨ r = 1#32) →
        Q (r, ()) m

def lkRoVisEnqueueSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (visPtr, visCap, visLenOutPtr, nmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (visWs : List (BitVec 64)) (visLen0 : BitVec 64)
      (visNms0 : List RoNameVal) (nm : RoNameVal) (R : Mem 64 → Prop),
      visWs.length = visCap.toNat ∧
      visCap.toNat * 8 < 2 ^ 64 ∧
      PgVisOk m_ro visWs visLen0.toNat visNms0 ∧
      RoName m_ro nmPtr nm ∧
      nm.depth ≤ 64 ∧
      (Eq m_ro ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen1 : BitVec 64)
        (visNms1 : List RoNameVal) (m' : Mem 64),
        visWs'.length = visWs.length →
        (r = 0#32 ∨ r = 1#32) →
        PgVisOk m_ro visWs' visLen1.toNat visNms1 →
        (∃ extra, visNms1 = visNms0 ++ extra) →
        (r = 1#32 → nm ∈ visNms1) →
        (Eq m_ro ⋆ array64 visPtr visWs' ⋆ cell64 visLenOutPtr visLen1 ⋆ R) m' →
        Q (r, ()) m'

def lkRoEnqueueNameListSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (nmsPtr, visPtr, visCap, visLenOutPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (nms : List RoNameVal) (visWs : List (BitVec 64)) (visLen0 : BitVec 64)
      (visNms0 : List RoNameVal) (R : Mem 64 → Prop),
      RoListName m_ro nmsPtr nms ∧
      (∀ nm ∈ nms, nm.depth ≤ 64) ∧
      visWs.length = visCap.toNat ∧
      visCap.toNat * 8 < 2 ^ 64 ∧
      PgVisOk m_ro visWs visLen0.toNat visNms0 ∧
      (Eq m_ro ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen1 : BitVec 64)
        (visNms1 : List RoNameVal) (m' : Mem 64),
        visWs'.length = visWs.length →
        (r = 0#32 ∨ r = 1#32) →
        PgVisOk m_ro visWs' visLen1.toNat visNms1 →
        (∃ extra, visNms1 = visNms0 ++ extra) →
        (r = 1#32 → ∀ nm ∈ nms, nm ∈ visNms1) →
        (Eq m_ro ⋆ array64 visPtr visWs' ⋆ cell64 visLenOutPtr visLen1 ⋆ R) m' →
        Q (r, ()) m'

def lkRoEnqueueRecCtorsSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rulesPtr, visPtr, visCap, visLenOutPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (rules : List RoRecRuleVal) (visWs : List (BitVec 64))
      (visLen0 : BitVec 64) (visNms0 : List RoNameVal) (R : Mem 64 → Prop),
      RoRecRulesRep m_ro rulesPtr rules ∧
      (∀ rr ∈ rules, rr.ctor.depth ≤ 64) ∧
      visWs.length = visCap.toNat ∧
      visCap.toNat * 8 < 2 ^ 64 ∧
      PgVisOk m_ro visWs visLen0.toNat visNms0 ∧
      (Eq m_ro ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen1 : BitVec 64)
        (visNms1 : List RoNameVal) (m' : Mem 64),
        visWs'.length = visWs.length →
        (r = 0#32 ∨ r = 1#32) →
        PgVisOk m_ro visWs' visLen1.toNat visNms1 →
        (∃ extra, visNms1 = visNms0 ++ extra) →
        (r = 1#32 → ∀ rr ∈ rules, rr.ctor ∈ visNms1) →
        (Eq m_ro ⋆ array64 visPtr visWs' ⋆ cell64 visLenOutPtr visLen1 ⋆ R) m' →
        Q (r, ()) m'

def lkRoEnqueueCinfoNamesSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (ciPtr, visPtr, visCap, visLenOutPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ci : RoConstInfoVal) (visWs : List (BitVec 64))
      (visLen0 : BitVec 64) (visNms0 : List RoNameVal) (R : Mem 64 → Prop),
      RoConstInfo m_ro ciPtr ci ∧
      (∀ nm ∈ roConstInfoDeclNames ci, nm.depth ≤ 64) ∧
      visWs.length = visCap.toNat ∧
      visCap.toNat * 8 < 2 ^ 64 ∧
      PgVisOk m_ro visWs visLen0.toNat visNms0 ∧
      (Eq m_ro ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen1 : BitVec 64)
        (visNms1 : List RoNameVal) (m' : Mem 64),
        visWs'.length = visWs.length →
        (r = 0#32 ∨ r = 1#32) →
        PgVisOk m_ro visWs' visLen1.toNat visNms1 →
        (∃ extra, visNms1 = visNms0 ++ extra) →
        (r = 1#32 → ∀ nm ∈ roConstInfoDeclNames ci, nm ∈ visNms1) →
        (Eq m_ro ⋆ array64 visPtr visWs' ⋆ cell64 visLenOutPtr visLen1 ⋆ R) m' →
        Q (r, ()) m'

def lkRoPushRecRulesSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rulesPtr, stkPtr, cap, spOutPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (rules : List RoRecRuleVal) (ws : List (BitVec 64)) (sp0 : BitVec 64)
      (R : Mem 64 → Prop),
      RoRecRulesRep m_ro rulesPtr rules ∧
      ws.length = cap.toNat ∧
      cap.toNat * 8 < 2 ^ 64 ∧
      sp0.toNat ≤ cap.toNat ∧
      (Eq m_ro ⋆ array64 stkPtr ws ⋆ cell64 spOutPtr sp0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (sp1 : BitVec 64) (m' : Mem 64),
        ws'.length = ws.length →
        (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 →
          sp1.toNat = sp0.toNat + rules.length ∧
          sp1.toNat ≤ cap.toNat ∧
          (∀ k, k < sp0.toNat → ws'[k]? = ws[k]?) ∧
          (∀ (j : Nat) (p : BitVec 64) (rr : RoRecRuleVal),
            ws'[sp0.toNat + j]? = some p → rules[j]? = some rr → RoExpr m_ro p rr.rhs)) →
        (Eq m_ro ⋆ array64 stkPtr ws' ⋆ cell64 spOutPtr sp1 ⋆ R) m' →
        Q (r, ()) m'

def lkRoPushCinfoExprsSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (ciPtr, stkPtr, cap, spOutPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ci : RoConstInfoVal) (thmValOpt : Option RoExprVal)
      (ws : List (BitVec 64)) (sp0 : BitVec 64) (R : Mem 64 → Prop),
      RoConstInfo m_ro ciPtr ci ∧
      (∀ cv, ci = .thmInfo cv → ∃ val, thmValOpt = some val ∧ RoThmValAt m_ro ciPtr val) ∧
      ws.length = cap.toNat ∧
      cap.toNat * 8 < 2 ^ 64 ∧
      sp0.toNat ≤ cap.toNat ∧
      (Eq m_ro ⋆ array64 stkPtr ws ⋆ cell64 spOutPtr sp0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (sp1 : BitVec 64) (m' : Mem 64),
        ws'.length = ws.length →
        (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 →
          let pushed := roConstInfoDeclExprs ci thmValOpt
          sp1.toNat = sp0.toNat + pushed.length ∧
          sp1.toNat ≤ cap.toNat ∧
          (∀ k, k < sp0.toNat → ws'[k]? = ws[k]?) ∧
          (∀ (j : Nat) (p : BitVec 64) (ex : RoExprVal),
            ws'[sp0.toNat + j]? = some p → pushed[j]? = some ex → RoExpr m_ro p ex)) →
        (Eq m_ro ⋆ array64 stkPtr ws' ⋆ cell64 spOutPtr sp1 ⋆ R) m' →
        Q (r, ()) m'

def lkRoScanExprStkSpec : Spec [i64, i64, i64] [i64] :=
  fun (scPtr, dataMask, steps0, ()) m Q _ =>
    ∃ (m_ro : Mem 64)
      (exprStk exprCap exprSp0 visBuf visCap visLen0 maxSteps : BitVec 64)
      (stkWs visWs : List (BitVec 64))
      (stkExprs0 : List RoExprVal) (visNms0 : List RoNameVal) (R : Mem 64 → Prop),
      stkWs.length = exprCap.toNat ∧ exprCap.toNat * 8 < 2 ^ 64 ∧
      visWs.length = visCap.toNat ∧ visCap.toNat * 8 < 2 ^ 64 ∧
      steps0.toNat ≤ maxSteps.toNat ∧
      PgExprStkOk m_ro stkWs exprSp0.toNat stkExprs0 ∧
      PgVisOk m_ro visWs visLen0.toNat visNms0 ∧
      (Eq m_ro ⋆
        proofGateScratchHdrMem scPtr exprStk exprCap exprSp0 visBuf visCap visLen0 maxSteps ⋆
        array64 exprStk stkWs ⋆ array64 visBuf visWs ⋆ R) m ∧
      ∀ (steps1 exprSp1 visLen1 : BitVec 64)
        (stkWs' visWs' : List (BitVec 64)) (visNms1 : List RoNameVal) (m' : Mem 64),
        stkWs'.length = stkWs.length →
        visWs'.length = visWs.length →
        steps0.toNat ≤ steps1.toNat →
        steps1.toNat ≤ maxSteps.toNat →
        PgVisOk m_ro visWs' visLen1.toNat visNms1 →
        (∃ extra, visNms1 = visNms0 ++ extra) →
        (exprSp1 = 0#64 →
          ∀ e ∈ stkExprs0,
            roExprNodesSafe dataMask e ∧ ∀ nm ∈ roExprConsts e, nm ∈ visNms1) →
        (Eq m_ro ⋆
          proofGateScratchHdrMem scPtr exprStk exprCap exprSp1 visBuf visCap visLen1 maxSteps ⋆
          array64 exprStk stkWs' ⋆ array64 visBuf visWs' ⋆ R) m' →
        Q (steps1, ()) m'

def lkRoCheckExprStd3Spec : Spec [i64, i64, i64] [i32] :=
  fun (env, proofPtr, scPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (pe : RoProofEnv) (proofVal : RoExprVal)
      (exprStk exprCap exprSp visBuf visCap visLen maxSteps
        pairsPtr capPairs wlMaxSteps : BitVec 64)
      (stkWs visWs wlWs : List (BitVec 64)) (R : Mem 64 → Prop),
      RoProofEnvRep m_ro env pe ∧
      RoExpr m_ro proofPtr proofVal ∧
      roExprNamesDepthOk proofVal ∧
      scPtr ≠ 0#64 ∧
      stkWs.length = exprCap.toNat ∧ exprCap.toNat * 8 < 2 ^ 64 ∧
      visWs.length = visCap.toNat ∧ visCap.toNat * 8 < 2 ^ 64 ∧
      wlWs.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq m_ro ⋆
        proofGateScratchMem scPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps
          pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆ R) m ∧
      ∀ (r : BitVec 32) (exprSp' visLen' : BitVec 64)
        (stkWs' visWs' wlWs' : List (BitVec 64)) (m' : Mem 64),
        stkWs'.length = stkWs.length →
        visWs'.length = visWs.length →
        wlWs'.length = wlWs.length →
        (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → exprDataIsGround proofVal.data = true ∧ RoExprClosedStd3 pe proofVal) →
        (Eq m_ro ⋆
          proofGateScratchMem scPtr exprStk exprCap exprSp' visBuf visCap visLen' maxSteps
            pairsPtr capPairs wlMaxSteps stkWs' visWs' wlWs' ⋆ R) m' →
        Q (r, ()) m'

def lkRoFillWpBaseSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (aProg, aInBuf, aScr, aProof, outPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (eProg eInBuf eScr eProof : RoExprVal)
      (tK tP : BitVec 32) (tPr tIn tSc tFu tPf : BitVec 64) (R : Mem 64 → Prop),
      RoExpr m_ro aProg eProg ∧
      RoExpr m_ro aInBuf eInBuf ∧
      RoExpr m_ro aScr eScr ∧
      RoExpr m_ro aProof eProof ∧
      (Eq m_ro ⋆ triggerMem outPtr tK tP tPr tIn tSc tFu tPf ⋆ R) m ∧
      ∀ (rc : BitVec 32) (tPr' tIn' tSc' tPf' : BitVec 64) (m' : Mem 64),
        (rc = 0#32 →
          ∃ dP dI dS progNat inBufNat scrLen,
            eProg = .lit dP (.natVal progNat) ∧
            eInBuf = .lit dI (.natVal inBufNat) ∧
            eScr = .lit dS (.natVal scrLen) ∧
            scrLen ≤ maxArenaLen ∧
            exprDataIsGround eProof.data = true ∧
            RoNat m_ro tPr' progNat ∧
            RoNat m_ro tIn' inBufNat ∧
            tSc'.toNat = scrLen ∧
            tPf' = aProof) →
        (Eq m_ro ⋆ triggerMem outPtr tK tP tPr' tIn' tSc' tFu tPf' ⋆ R) m' →
        Q (rc, ()) m'

def lkRoRecognizeWpTriggerSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (exprPtr, rslPtr, evalPtr, outPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ex : RoExprVal) (rslOpt evalOpt : Option RoNameVal)
      (tK tP : BitVec 32) (tPr tIn tSc tFu tPf : BitVec 64) (R : Mem 64 → Prop),
      RoExpr m_ro exprPtr ex ∧
      (match rslOpt with
       | none => rslPtr = 0#64
       | some nm => rslPtr ≠ 0#64 ∧ RoName m_ro rslPtr nm ∧ nm.depth ≤ 64) ∧
      (match evalOpt with
       | none => evalPtr = 0#64
       | some nm => evalPtr ≠ 0#64 ∧ RoName m_ro evalPtr nm ∧ nm.depth ≤ 64) ∧
      outPtr ≠ 0#64 ∧
      (Eq m_ro ⋆ triggerMem outPtr tK tP tPr tIn tSc tFu tPf ⋆ R) m ∧
      ∀ (rc : BitVec 32) (tK' : BitVec 32) (tPr' tIn' tSc' tFu' tPf' : BitVec 64) (m' : Mem 64),
        (rc = 0#32 →
          ∃ tr : RoWpTrigVal,
            roRecognizeWpTriggerPure ex rslOpt evalOpt = some tr ∧
            tK' = tr.kind ∧
            RoNat m_ro tPr' tr.progNat ∧
            RoNat m_ro tIn' tr.inBufNat ∧
            tSc'.toNat = tr.scrLen ∧
            tFu'.toNat = tr.fuel ∧
            RoExpr m_ro tPf' tr.proofExpr) →
        (Eq m_ro ⋆ triggerMem outPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R) m' →
        Q (rc, ()) m'

def lkHookPrepareWpRoSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (env, exprPtr, cfgPtr, pgPtr, trigPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (pe : RoProofEnv) (ex : RoExprVal)
      (rslOpt evalOpt : Option RoNameVal) (pins : List RoPinSpec)
      (exprStk exprCap exprSp visBuf visCap visLen maxSteps
        pairsPtr capPairs wlMaxSteps : BitVec 64)
      (stkWs visWs wlWs : List (BitVec 64))
      (tK tP : BitVec 32) (tPr tIn tSc tFu tPf : BitVec 64) (R : Mem 64 → Prop),
      RoProofEnvRep m_ro env pe ∧
      RoExpr m_ro exprPtr ex ∧
      roExprNamesDepthOk ex ∧
      RoWpHookConfig m_ro cfgPtr rslOpt evalOpt pins ∧
      pgPtr ≠ 0#64 ∧ pgPtr + 56#64 ≠ 0#64 ∧ trigPtr ≠ 0#64 ∧
      stkWs.length = exprCap.toNat ∧ exprCap.toNat * 8 < 2 ^ 64 ∧
      visWs.length = visCap.toNat ∧ visCap.toNat * 8 < 2 ^ 64 ∧
      wlWs.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq m_ro ⋆
        proofGateScratchMem pgPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps
          pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆
        triggerMem trigPtr tK tP tPr tIn tSc tFu tPf ⋆ R) m ∧
      ∀ (rc : BitVec 32) (exprSp' visLen' : BitVec 64)
        (stkWs' visWs' wlWs' : List (BitVec 64))
        (tK' : BitVec 32) (tPr' tIn' tSc' tFu' tPf' : BitVec 64) (m' : Mem 64),
        stkWs'.length = stkWs.length →
        visWs'.length = visWs.length →
        wlWs'.length = wlWs.length →
        (rc = 0#32 →
          roVerifyEnvPinnedPure pe.base pins = true ∧
          ∃ tr : RoWpTrigVal,
            roRecognizeWpTriggerPure ex rslOpt evalOpt = some tr ∧
            exprDataIsGround ex.data = true ∧
            exprDataIsGround tr.proofExpr.data = true ∧
            RoExprClosedStd3 pe tr.proofExpr ∧
            tK' = tr.kind ∧
            RoNat m_ro tPr' tr.progNat ∧
            RoNat m_ro tIn' tr.inBufNat ∧
            tSc'.toNat = tr.scrLen ∧
            tFu'.toNat = tr.fuel ∧
            RoExpr m_ro tPf' tr.proofExpr) →
        (Eq m_ro ⋆
          proofGateScratchMem pgPtr exprStk exprCap exprSp' visBuf visCap visLen' maxSteps
            pairsPtr capPairs wlMaxSteps stkWs' visWs' wlWs' ⋆
          triggerMem trigPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R) m' →
        Q (rc, ()) m'

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
