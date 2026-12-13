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
1. **Exact `<= std3` Axiom & Declaration Safety Models**:
   - `std3PropextBytes`, `std3QuotBytes`, `std3SoundBytes`, `std3ClassicalBytes`,
     `std3ChoiceBytes`, `packedBytes`, `roNameIsStd3AxiomPure`, `roConstInfoIsSafeDecl`.
2. **Read-Only `TheoremVal.value` Companion & Transitive Closure Model (`RoProofEnv`)**:
   - `RoThmValAt`: reads `TheoremVal.value` at `v + 16#64` (field 1 of `TheoremVal`, matching
     `LeanKernel/Env/Decl.lean` & `Spec.lean`) alongside untouched `SpecEnv.RoConstInfo`.
   - `RoProofEnv`, `RoProofEnvRep`, `roExprNamesDepthOk`, `roConstInfoNamesDepthOk`.
   - `RoExprClosedStd3 pe e`: pure transitive-closure soundness predicate guaranteeing that `e`
     has no `fvar`/`mvar` and every transitively reachable constant exists in `pe` (no missing
     constants or unforced `Thunk`s), is safe (no `opaque`, `partial`, `unsafe`), has
     `fvar`/`mvar`-free `type`/`value`/`rec` rules, and uses only
     `{propext, Quot.sound, Classical.choice}` axioms.
3. **Caller Scratch & Config Layouts**:
   - `proofGateScratchHdrMem`, `proofGateScratchMem` (80 B + buffers), `RoWpHookConfig` (32 B).
4. **All `10` Read-Only `WP` Function Specifications (`XPost := False`, `Eq m_ro` preserved)**:
   - `lkRoStrEqPackedSpec`, `lkRoNameIsStd3AxiomSpec`, `lkRoCinfoIsSafeDeclSpec`,
     `lkRoVisContainsSpec`, `lkRoPushRecRulesSpec`, `lkRoPushCinfoExprsSpec`,
     `lkRoCheckExprStd3Spec`, `lkRoFillWpBaseSpec`, `lkRoRecognizeWpTriggerSpec`,
     `lkHookPrepareWpRoSpec`.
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

/-- Pure single-declaration safety predicate matching `lk_ro_cinfo_is_safe_decl` (`tags 0..7`). -/
def roConstInfoIsSafeDecl : RoConstInfoVal → Bool
  | .axInfo cv isU => isU == 0#8 && roNameIsStd3AxiomPure cv.name
  | .defnInfo _ _ _ saf _ => saf == 1#8
  | .thmInfo _ => true
  | .opaqueInfo _ => false
  | .quotInfo _ => true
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

/-- All constant names syntactically occurring in `e`. -/
def roExprConsts : RoExprVal → List RoNameVal
  | .bvar _ _ | .fvar _ _ | .mvar _ _ | .sort _ _ | .lit _ _ => []
  | .const _ nm _ => [nm]
  | .app _ fn arg => roExprConsts fn ++ roExprConsts arg
  | .lam _ _ _ ty bd => roExprConsts ty ++ roExprConsts bd
  | .forallE _ _ _ ty bd => roExprConsts ty ++ roExprConsts bd
  | .letE _ _ _ ty val bd => roExprConsts ty ++ roExprConsts val ++ roExprConsts bd
  | .mdata _ inner => roExprConsts inner
  | .proj _ _ _ st => roExprConsts st

/-- Every constant name referenced in `e` satisfies the `LK_H_MAX_NAME_DEPTH = 64` bound. -/
def roExprNamesDepthOk (e : RoExprVal) : Prop :=
  ∀ nm ∈ roExprConsts e, nm.depth ≤ 64

/-- Full proof-gate environment model: `RoEnvModel` plus `TheoremVal.value` map for `thmInfo`. -/
structure RoProofEnv where
  base : RoEnvModel
  thmVal : RoNameVal → Option RoExprVal

/-- Child `Expr`s of declaration `nm` in `pe`. -/
def roProofEnvDeclExprs (pe : RoProofEnv) (nm : RoNameVal) (ci : RoConstInfoVal) :
    List RoExprVal :=
  roConstInfoDeclExprs ci (pe.thmVal nm)

/-- Single-step constant dependency in `pe`. -/
def RoConstStep (pe : RoProofEnv) (nm nm' : RoNameVal) : Prop :=
  ∃ ci, roEnvFindPure pe.base nm = some ci ∧
    ∃ e ∈ roProofEnvDeclExprs pe nm ci, nm' ∈ roExprConsts e

/-- Reflexive-transitive closure of constant dependencies in `pe`. -/
inductive RoConstReach (pe : RoProofEnv) : RoNameVal → RoNameVal → Prop where
  | refl (nm : RoNameVal) : RoConstReach pe nm nm
  | step {a b c : RoNameVal} : RoConstStep pe a b → RoConstReach pe b c → RoConstReach pe a c

/-- Constant `nm` is transitively reachable from expression `e` in `pe`. -/
def RoExprReachesConst (pe : RoProofEnv) (e : RoExprVal) (nm : RoNameVal) : Prop :=
  ∃ nm0 ∈ roExprConsts e, RoConstReach pe nm0 nm

/-- Declaration `nm` exists in `pe`, is safe (non-opaque, non-partial, non-unsafe, std3-only for
axioms on both `cval.name` and key `nm`), and all its `Expr`s are `fvar`/`mvar`-free. -/
def RoConstSafeStd3 (pe : RoProofEnv) (nm : RoNameVal) : Prop :=
  ∃ ci,
    roEnvFindPure pe.base nm = some ci ∧
    roConstInfoIsSafeDecl ci = true ∧
    (∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true) ∧
    (∀ e ∈ roProofEnvDeclExprs pe nm ci, roExprNoFVarMVar e)

/-- **Master Pure Proof-Gate Soundness Predicate (`RoExprClosedStd3`)**:
`e` contains no `fvar`/`mvar`, and every transitively reachable constant `nm` (through `type`,
`defn.value`, `thm.value`, and `rec.rules[].rhs`) satisfies `RoConstSafeStd3 pe nm`. -/
def RoExprClosedStd3 (pe : RoProofEnv) (e : RoExprVal) : Prop :=
  roExprNoFVarMVar e ∧
  ∀ nm, RoExprReachesConst pe e nm → RoConstSafeStd3 pe nm

/-! ## 3. Read-Only `TheoremVal.value` Companion & `Wp` Trigger Value Models -/

/-- Companion read-only heap predicate reading `TheoremVal.value` at `v + 16#64` (field 1 of
`TheoremVal`, where `v = ctor_get(ciPtr, 0)`), keeping `SpecEnv.RoConstInfo` untouched. -/
def RoThmValAt (m_ro : Mem 64) (ciPtr : BitVec 64) (val : RoExprVal) : Prop :=
  ∃ (v valP : BitVec 64),
    RoCell64 m_ro (ciPtr + 8#64) v ∧
    RoCell64 m_ro (v + 16#64) valP ∧
    RoExpr m_ro valP val

/-- All `Expr`s inside a `ConstantInfo` have constant names with `depth ≤ 64`. -/
def roConstInfoNamesDepthOk (pe : RoProofEnv) (nm : RoNameVal) (ci : RoConstInfoVal) : Prop :=
  ∀ e ∈ roProofEnvDeclExprs pe nm ci, roExprNamesDepthOk e

/-- Read-only realization of `RoProofEnv` inside `m_ro` (extends `SpecEnv.RoEnv` with
`TheoremVal.value` access and `depth ≤ 64` name hygiene). -/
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

/-! ## 5. All `10` Strictly Read-Only `WP` Function Specifications (`XPost := False`) -/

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

def lkRoCinfoIsSafeDeclSpec : Spec [i64] [i32] :=
  fun (ciPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ci : RoConstInfoVal) (R : Mem 64 → Prop),
      RoConstInfo m_ro ciPtr ci ∧
      (Eq m_ro ⋆ R) m ∧
      Q (if roConstInfoIsSafeDecl ci then 1#32 else 0#32, ()) m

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
