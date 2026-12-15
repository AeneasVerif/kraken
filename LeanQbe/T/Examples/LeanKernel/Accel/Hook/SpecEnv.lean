/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec

/-!
# Read-Only Structural Heap Model & `EnvPinned`/`Dispatch` Specs (`Accel/Hook/SpecEnv`)

Defines the complete read-only separation-logic model over a fixed upstream Lean `4.37.0`
memory snapshot `m_ro : Mem 64` (preserving `Eq m_ro` identically across every lookup, structural
equality check, trigger check, and `CoreVM.lqb0_exec` invocation, `m_rc == 0` persistent-safe):
1. Pure structural Lean `4.37.0` AST & environment value models (`RoNameVal`, `RoLevelVal`,
   `RoLitVal`, `RoExprVal`, `RoConstVal`, `RoRecRuleVal`, `RoConstInfoVal`, `RoEnvModel`,
   `roEnvFindPure`, `roCheckPinEntryPure`, `roVerifyEnvPinnedPure`).
2. Read-only heap realization predicates (`RoName`, `RoListName`, `RoLevel`, `RoListLevel`,
   `RoLit`, `RoExpr`, `RoConstValRep`, `RoRecRulesRep`, `RoConstInfo`, `RoPHashMap`, `RoCTrie`,
   `RoITree`, `RoEnv`).
3. Caller mutable scratch layouts (`worklistMem`, `pinEntriesMem`, `triggerMem`, `hookCfgMem`,
   `hookOutMem`, `lqb0ScratchMem`).
4. All `17` remaining `EnvPinned` `Spec` contracts and all `3` remaining `Dispatch` `Spec`
   contracts (`lkRoRecognizeTriggerSpec`, `lkHookPrepareRoSpec`, `lkHookEvalRoSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch

@[expose] public section

/-! ## 1. Pure Structural Value Models (Names, Levels, Exprs, ConstantInfos, Env) -/

/-- Pure structural model of Lean `4.37.0` `Name` (carrying stored 64-bit hash). -/
inductive RoNameVal where
  | anon
  | str (pre : RoNameVal) (s : List UInt8) (hash : BitVec 64)
  | num (pre : RoNameVal) (n : Nat) (hash : BitVec 64)
  deriving DecidableEq

def RoNameVal.hash : RoNameVal → BitVec 64
  | .anon => 1723#64
  | .str _ _ h => h
  | .num _ _ h => h

def RoNameVal.depth : RoNameVal → Nat
  | .anon => 0
  | .str pre _ _ => pre.depth + 1
  | .num pre _ _ => pre.depth + 1

def RoNameVal.parent : RoNameVal → RoNameVal
  | .anon => .anon
  | .str pre _ _ => pre
  | .num pre _ _ => pre

def RoNameVal.lastPartEq : RoNameVal → RoNameVal → Bool
  | .anon, .anon => true
  | .str _ sa _, .str _ sb _ => sa == sb
  | .num _ na _, .num _ nb _ => na == nb
  | _, _ => false

/-- Non-empty ancestor suffixes `[nm, nm.parent, ..., topComponent]` of length `nm.depth`. -/
def RoNameVal.suffixes : RoNameVal → List RoNameVal
  | .anon => []
  | .str pre s h => .str pre s h :: pre.suffixes
  | .num pre n h => .num pre n h :: pre.suffixes

/-- Pure structural model of Lean `4.37.0` `Level` (all 6 constructors `0..5`). -/
inductive RoLevelVal where
  | zero
  | succ (u : RoLevelVal)
  | max (u v : RoLevelVal)
  | imax (u v : RoLevelVal)
  | param (n : RoNameVal)
  | mvar (n : RoNameVal)
  deriving DecidableEq

/-- Pure structural model of Lean `4.37.0` `Literal` (`natVal = 0`, `strVal = 1`). -/
inductive RoLitVal where
  | natVal (n : Nat)
  | strVal (bs : List UInt8)
  deriving DecidableEq

/-- Pure structural model of Lean `4.37.0` `Expr` (all 12 constructors `0..11`, carrying exact
64-bit `Expr.Data`, binderInfo / nonDep flags, and `mdata` payload pointer). -/
inductive RoExprVal where
  | bvar (data : BitVec 64) (idx : Nat)
  | fvar (data : BitVec 64) (id : RoNameVal)
  | mvar (data : BitVec 64) (id : RoNameVal)
  | sort (data : BitVec 64) (u : RoLevelVal)
  | const (data : BitVec 64) (declName : RoNameVal) (us : List RoLevelVal)
  | app (data : BitVec 64) (fn arg : RoExprVal)
  | lam (data : BitVec 64) (bi : BitVec 8) (nm : RoNameVal) (ty body : RoExprVal)
  | forallE (data : BitVec 64) (bi : BitVec 8) (nm : RoNameVal) (ty body : RoExprVal)
  | letE (data : BitVec 64) (nonDep : BitVec 8) (nm : RoNameVal) (ty val body : RoExprVal)
  | lit (data : BitVec 64) (l : RoLitVal)
  | mdata (data : BitVec 64) (inner : RoExprVal)
  | proj (data : BitVec 64) (typeName : RoNameVal) (idx : Nat) (struct : RoExprVal)
  deriving DecidableEq

def RoExprVal.data : RoExprVal → BitVec 64
  | .bvar d _ | .fvar d _ | .mvar d _ | .sort d _ | .const d _ _ | .app d _ _
  | .lam d _ _ _ _ | .forallE d _ _ _ _ | .letE d _ _ _ _ _
  | .lit d _ | .mdata d _ | .proj d _ _ _ => d

/-- Pure structural `ConstantVal` (`name`, `levelParams`, `type`). -/
structure RoConstVal where
  name : RoNameVal
  levelParams : List RoNameVal
  type : RoExprVal
  deriving DecidableEq

/-- Pure structural `RecursorRule` (`ctor`, `nfields`, `rhs`). -/
structure RoRecRuleVal where
  ctor : RoNameVal
  nfields : Nat
  rhs : RoExprVal
  deriving DecidableEq

/-- Pure structural `ReducibilityHints` (`opaque = 1`, `abbrev = 3`, `regular b0..b3`). -/
inductive RoHintsVal where
  | opaque_
  | abbrev_
  | regular (b0 b1 b2 b3 : BitVec 8)
  deriving DecidableEq

/-- Pure structural Lean `4.38.0` `ConstantInfo` (`0..7`). For `inductInfo`, `flags5` packs the 5
extra `InductiveVal` scalar booleans (`+50..+54`: `isImpredicative`, `isK`, `hasProjections`,
`hasEta`, `hasLargeElim`) into bits `0..4` (bits `5..7` zero). -/
inductive RoConstInfoVal where
  | axInfo (cval : RoConstVal) (isUnsafe : BitVec 8)
  | defnInfo (cval : RoConstVal) (val : RoExprVal) (hints : RoHintsVal)
      (safety : BitVec 8) (all : List RoNameVal)
  | thmInfo (cval : RoConstVal)
  | opaqueInfo (cval : RoConstVal)
  | quotInfo (cval : RoConstVal) (kind : BitVec 8 := 0#8)
  | inductInfo (cval : RoConstVal) (numParams numIndices numNested : Nat)
      (all ctors : List RoNameVal) (isRec isUnsafe flags5 : BitVec 8)
  | ctorInfo (cval : RoConstVal) (induct : RoNameVal) (cidx numParams numFields : Nat)
      (isUnsafe : BitVec 8)
  | recInfo (cval : RoConstVal) (all : List RoNameVal)
      (numParams numIndices numMotives numMinors : Nat)
      (rules : List RoRecRuleVal) (k isUnsafe : BitVec 8)
  deriving DecidableEq

/-- Pure pin entry specification matching `LkPinEntry`. -/
structure RoPinSpec where
  name : RoNameVal
  expected : RoConstInfoVal
  kind : BitVec 32
  deriving DecidableEq

/-- Pure `ImportedTree` read-only lookup result (`unforcedThunk` fails closed). -/
inductive RoImportedResult where
  | found (ci : RoConstInfoVal)
  | missing
  | unforcedThunk
  deriving DecidableEq

/-- Pure structural `Kernel.Environment` model (`localMap` overrides `importedLookup`). -/
structure RoEnvModel where
  localMap : RoNameVal → Option RoConstInfoVal
  importedLookup : RoNameVal → RoImportedResult

def roEnvFindPure (env : RoEnvModel) (nm : RoNameVal) : Option RoConstInfoVal :=
  match env.localMap nm with
  | some ci => some ci
  | none =>
    match env.importedLookup nm with
    | .found ci => some ci
    | .missing => none
    | .unforcedThunk => none

/-- Exact `EnvPinned` entry predicate matching `lk_ro_check_pin_entry` (`pin_kind ∈ 0..5`,
including `LK_PIN_KIND_QUOT = 5` verifying `.quotInfo` tag, `QuotVal.kind ≤ 3`, and exact
`ConstantVal`). -/
def roCheckPinEntryPure (got exp : RoConstInfoVal) (kind : BitVec 32) : Bool :=
  if kind == 0#32 then
    match got, exp with
    | .thmInfo gcv, .thmInfo ecv => gcv == ecv
    | .axInfo gcv 0#8, .thmInfo ecv => gcv == ecv
    | .thmInfo gcv, .axInfo ecv 0#8 => gcv == ecv
    | .axInfo gcv 0#8, .axInfo ecv 0#8 => gcv == ecv
    | _, _ => false
  else if kind == 1#32 then
    match got, exp with
    | .defnInfo gcv gv gh 1#8 gall, .defnInfo ecv ev eh 1#8 eall =>
      gcv == ecv && gv == ev && gh == eh && gall == eall
    | _, _ => false
  else if kind == 2#32 then
    match got, exp with
    | .inductInfo gcv gp gi gn gall gct grec 0#8 gfl,
      .inductInfo ecv ep ei en eall ect erec 0#8 efl =>
      gcv == ecv && gp == ep && gi == ei && gn == en &&
      gall == eall && gct == ect && grec == erec && gfl == efl
    | _, _ => false
  else if kind == 3#32 then
    match got, exp with
    | .ctorInfo gcv gind gcidx gp gf 0#8, .ctorInfo ecv eind ecidx ep ef 0#8 =>
      gcv == ecv && gind == eind && gcidx == ecidx && gp == ep && gf == ef
    | _, _ => false
  else if kind == 4#32 then
    match got, exp with
    | .recInfo gcv gall gp gi gm gmin gr gk 0#8,
      .recInfo ecv eall ep ei em emin er ek 0#8 =>
      gcv == ecv && gall == eall && gp == ep && gi == ei &&
      gm == em && gmin == emin && gr == er && gk == ek
    | _, _ => false
  else if kind == 5#32 then
    match got, exp with
    | .quotInfo gcv gqk, .quotInfo ecv eqk =>
      gcv == ecv && gqk == eqk && gqk.toNat ≤ 3
    | _, _ => false
  else
    false

/-- Exact whole-table `EnvPinned` check matching `lk_ro_verify_env_pinned` (fail-closed on
empty `pins = []`!). -/
def roVerifyEnvPinnedPure (env : RoEnvModel) (pins : List RoPinSpec) : Bool :=
  !pins.isEmpty &&
  pins.all fun p =>
    match roEnvFindPure env p.name with
    | none => false
    | some got => roCheckPinEntryPure got p.expected p.kind

/-- Pure recognized trigger descriptor for `Kernel_0`-reducible `runSafeLqb0` (`kind = 1`). -/
structure RoTrigVal where
  kind : BitVec 32
  progNat : Nat
  inBufNat : Nat
  scrLen : Nat
  fuel : Nat
  deriving DecidableEq

/-- Pure trigger specification matching `lk_ro_recognize_trigger`. -/
def roRecognizeTriggerPure (ex : RoExprVal) (rslOpt : Option RoNameVal) :
    Option RoTrigVal :=
  if exprDataIsGround ex.data then
    match ex with
    | .app _ (.app _ (.app _ (.app _ (.const _ hnm []) (.lit _ (.natVal progNat)))
        (.lit _ (.natVal inBufNat))) (.lit _ (.natVal scrLen))) (.lit _ (.natVal fuel)) =>
      if scrLen ≤ maxArenaLen ∧ fuel < u64Mod then
        if rslOpt == some hnm then
          some ⟨1#32, progNat, inBufNat, scrLen, fuel⟩
        else none
      else none
    | _ => none
  else none

/-! ## 2. Read-Only Heap Realizations over Fixed Snapshot `m_ro : Mem 64` -/

/-- Read-only Lean `4.37.0` `Name` representation inside `m_ro` (bounded depth `≤ 64`). -/
def RoName (m_ro : Mem 64) (o : BitVec 64) : RoNameVal → Prop
  | .anon => o = 1#64
  | .str pre s h =>
    ∃ (hdr prePtr strPtr : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      hdrTag hdr = 1#32 ∧
      RoCell64 m_ro o hdr ∧
      RoCell64 m_ro (o + 8#64) prePtr ∧
      RoCell64 m_ro (o + 16#64) strPtr ∧
      RoCell64 m_ro (o + 24#64) h ∧
      RoName m_ro prePtr pre ∧
      RoString m_ro strPtr s
  | .num pre n h =>
    ∃ (hdr prePtr natPtr : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      hdrTag hdr = 2#32 ∧
      RoCell64 m_ro o hdr ∧
      RoCell64 m_ro (o + 8#64) prePtr ∧
      RoCell64 m_ro (o + 16#64) natPtr ∧
      RoCell64 m_ro (o + 24#64) h ∧
      RoName m_ro prePtr pre ∧
      RoNat m_ro natPtr n

/-- Read-only `List Name` representation inside `m_ro`. -/
def RoListName (m_ro : Mem 64) (o : BitVec 64) : List RoNameVal → Prop
  | [] => o = 1#64
  | nm :: rest =>
    ∃ (hdr hdPtr tlPtr : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      hdrTag hdr = 1#32 ∧
      RoCell64 m_ro o hdr ∧
      RoCell64 m_ro (o + 8#64) hdPtr ∧
      RoCell64 m_ro (o + 16#64) tlPtr ∧
      RoName m_ro hdPtr nm ∧
      RoListName m_ro tlPtr rest

/-- Read-only Lean `4.37.0` `Level` representation inside `m_ro` (all 6 ctors `0..5`). -/
def RoLevel (m_ro : Mem 64) (o : BitVec 64) : RoLevelVal → Prop
  | .zero => o = 1#64
  | .succ u =>
    ∃ (hdr uPtr : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 1#32 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) uPtr ∧ RoLevel m_ro uPtr u
  | .max u v =>
    ∃ (hdr uPtr vPtr : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 2#32 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) uPtr ∧ RoCell64 m_ro (o + 16#64) vPtr ∧
      RoLevel m_ro uPtr u ∧ RoLevel m_ro vPtr v
  | .imax u v =>
    ∃ (hdr uPtr vPtr : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 3#32 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) uPtr ∧ RoCell64 m_ro (o + 16#64) vPtr ∧
      RoLevel m_ro uPtr u ∧ RoLevel m_ro vPtr v
  | .param nm =>
    ∃ (hdr nPtr : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 4#32 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) nPtr ∧ RoName m_ro nPtr nm
  | .mvar nm =>
    ∃ (hdr nPtr : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 5#32 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) nPtr ∧ RoName m_ro nPtr nm

/-- Read-only `List Level` representation inside `m_ro`. -/
def RoListLevel (m_ro : Mem 64) (o : BitVec 64) : List RoLevelVal → Prop
  | [] => o = 1#64
  | lv :: rest =>
    ∃ (hdr hdPtr tlPtr : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 1#32 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) hdPtr ∧ RoCell64 m_ro (o + 16#64) tlPtr ∧
      RoLevel m_ro hdPtr lv ∧ RoListLevel m_ro tlPtr rest

/-- Read-only `Literal` representation inside `m_ro`. -/
def RoLit (m_ro : Mem 64) (o : BitVec 64) : RoLitVal → Prop
  | .natVal n =>
    ∃ (hdr p : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 0#32 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) p ∧ RoNat m_ro p n
  | .strVal bs =>
    ∃ (hdr p : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 1#32 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) p ∧ RoString m_ro p bs

/-- Helper: read-only `Expr` header + `Expr.Data` cell at `o + 8 + numObjs * 8`. -/
def RoExprHdr (m_ro : Mem 64) (o : BitVec 64) (tag numObjs : BitVec 32) (d : BitVec 64) : Prop :=
  ∃ hdr : BitVec 64,
    o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
    hdrTag hdr = tag ∧ hdrNumObjs hdr = numObjs ∧
    RoCell64 m_ro o hdr ∧
    RoCell64 m_ro (o + 8#64 + (numObjs.setWidth 64 <<< (3 : BitVec 64))) d

/-- Read-only Lean `4.37.0` `Expr` representation inside `m_ro` across all `12` ctors (`0..11`). -/
def RoExpr (m_ro : Mem 64) (o : BitVec 64) : RoExprVal → Prop
  | .bvar d idx =>
    ∃ p : BitVec 64, RoExprHdr m_ro o 0#32 1#32 d ∧ RoCell64 m_ro (o + 8#64) p ∧ RoNat m_ro p idx
  | .fvar d id =>
    ∃ p : BitVec 64, RoExprHdr m_ro o 1#32 1#32 d ∧ RoCell64 m_ro (o + 8#64) p ∧ RoName m_ro p id
  | .mvar d id =>
    ∃ p : BitVec 64, RoExprHdr m_ro o 2#32 1#32 d ∧ RoCell64 m_ro (o + 8#64) p ∧ RoName m_ro p id
  | .sort d u =>
    ∃ p : BitVec 64, RoExprHdr m_ro o 3#32 1#32 d ∧ RoCell64 m_ro (o + 8#64) p ∧ RoLevel m_ro p u
  | .const d nm us =>
    ∃ p0 p1 : BitVec 64,
      RoExprHdr m_ro o 4#32 2#32 d ∧
      RoCell64 m_ro (o + 8#64) p0 ∧ RoCell64 m_ro (o + 16#64) p1 ∧
      RoName m_ro p0 nm ∧ RoListLevel m_ro p1 us
  | .app d fn arg =>
    ∃ p0 p1 : BitVec 64,
      RoExprHdr m_ro o 5#32 2#32 d ∧
      RoCell64 m_ro (o + 8#64) p0 ∧ RoCell64 m_ro (o + 16#64) p1 ∧
      RoExpr m_ro p0 fn ∧ RoExpr m_ro p1 arg
  | .lam d bi nm ty body =>
    ∃ p0 p1 p2 : BitVec 64,
      RoExprHdr m_ro o 6#32 3#32 d ∧
      RoCell64 m_ro (o + 8#64) p0 ∧ RoCell64 m_ro (o + 16#64) p1 ∧
      RoCell64 m_ro (o + 24#64) p2 ∧ RoCell8 m_ro (o + 40#64) bi ∧
      RoName m_ro p0 nm ∧ RoExpr m_ro p1 ty ∧ RoExpr m_ro p2 body
  | .forallE d bi nm ty body =>
    ∃ p0 p1 p2 : BitVec 64,
      RoExprHdr m_ro o 7#32 3#32 d ∧
      RoCell64 m_ro (o + 8#64) p0 ∧ RoCell64 m_ro (o + 16#64) p1 ∧
      RoCell64 m_ro (o + 24#64) p2 ∧ RoCell8 m_ro (o + 40#64) bi ∧
      RoName m_ro p0 nm ∧ RoExpr m_ro p1 ty ∧ RoExpr m_ro p2 body
  | .letE d nd nm ty val body =>
    ∃ p0 p1 p2 p3 : BitVec 64,
      RoExprHdr m_ro o 8#32 4#32 d ∧
      RoCell64 m_ro (o + 8#64) p0 ∧ RoCell64 m_ro (o + 16#64) p1 ∧
      RoCell64 m_ro (o + 24#64) p2 ∧ RoCell64 m_ro (o + 32#64) p3 ∧
      RoCell8 m_ro (o + 48#64) nd ∧
      RoName m_ro p0 nm ∧ RoExpr m_ro p1 ty ∧ RoExpr m_ro p2 val ∧ RoExpr m_ro p3 body
  | .lit d l =>
    ∃ p : BitVec 64, RoExprHdr m_ro o 9#32 1#32 d ∧ RoCell64 m_ro (o + 8#64) p ∧ RoLit m_ro p l
  | .mdata d inner =>
    ∃ p1 mdPtr : BitVec 64,
      RoExprHdr m_ro o 10#32 2#32 d ∧
      RoCell64 m_ro (o + 8#64) mdPtr ∧ RoCell64 m_ro (o + 16#64) p1 ∧ RoExpr m_ro p1 inner
  | .proj d tnm idx st =>
    ∃ p0 p1 p2 : BitVec 64,
      RoExprHdr m_ro o 11#32 3#32 d ∧
      RoCell64 m_ro (o + 8#64) p0 ∧ RoCell64 m_ro (o + 16#64) p1 ∧
      RoCell64 m_ro (o + 24#64) p2 ∧
      RoName m_ro p0 tnm ∧ RoNat m_ro p1 idx ∧ RoExpr m_ro p2 st

/-- Read-only `ConstantVal` representation inside `m_ro`. -/
def RoConstValRep (m_ro : Mem 64) (o : BitVec 64) (cv : RoConstVal) : Prop :=
  ∃ p0 p1 p2 : BitVec 64,
    o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
    RoCell64 m_ro (o + 8#64) p0 ∧ RoCell64 m_ro (o + 16#64) p1 ∧ RoCell64 m_ro (o + 24#64) p2 ∧
    RoName m_ro p0 cv.name ∧ RoListName m_ro p1 cv.levelParams ∧ RoExpr m_ro p2 cv.type

/-- Read-only `RecursorRule` representation inside `m_ro`. -/
def RoRecRuleRep (m_ro : Mem 64) (o : BitVec 64) (rr : RoRecRuleVal) : Prop :=
  ∃ p0 p1 p2 : BitVec 64,
    o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
    RoCell64 m_ro (o + 8#64) p0 ∧ RoCell64 m_ro (o + 16#64) p1 ∧ RoCell64 m_ro (o + 24#64) p2 ∧
    RoName m_ro p0 rr.ctor ∧ RoNat m_ro p1 rr.nfields ∧ RoExpr m_ro p2 rr.rhs

/-- Read-only `List RecursorRule` representation inside `m_ro`. -/
def RoRecRulesRep (m_ro : Mem 64) (o : BitVec 64) : List RoRecRuleVal → Prop
  | [] => o = 1#64
  | rr :: rest =>
    ∃ (hdr hdPtr tlPtr : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 1#32 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) hdPtr ∧ RoCell64 m_ro (o + 16#64) tlPtr ∧
      RoRecRuleRep m_ro hdPtr rr ∧ RoRecRulesRep m_ro tlPtr rest

/-- Read-only `ReducibilityHints` representation inside `m_ro`. -/
def RoHints (m_ro : Mem 64) (o : BitVec 64) : RoHintsVal → Prop
  | .opaque_ => o = 1#64
  | .abbrev_ => o = 3#64
  | .regular b0 b1 b2 b3 =>
    ∃ hdr : BitVec 64,
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 2#32 ∧
      RoCell64 m_ro o hdr ∧
      RoCell8 m_ro (o + 8#64) b0 ∧ RoCell8 m_ro (o + 9#64) b1 ∧
      RoCell8 m_ro (o + 10#64) b2 ∧ RoCell8 m_ro (o + 11#64) b3

/-- Read-only realization of the 5 Lean `4.38.0` extra `InductiveVal` scalar booleans
(`+50..+54` relative to `m_objs`, i.e., `v + 58..62`), bit-packed into `fl : BitVec 8`
(bit 0 = `isImpredicative`, bit 1 = `isK`, bit 2 = `hasProjections`, bit 3 = `hasEta`,
bit 4 = `hasLargeElim`, bits 5..7 = `0`). -/
def RoInductFlags5 (m_ro : Mem 64) (v : BitVec 64) (fl : BitVec 8) : Prop :=
  (fl &&& 0xe0#8) = 0#8 ∧
  RoCell8 m_ro (v + 58#64) (fl &&& 1#8) ∧
  RoCell8 m_ro (v + 59#64) ((fl >>> 1#8) &&& 1#8) ∧
  RoCell8 m_ro (v + 60#64) ((fl >>> 2#8) &&& 1#8) ∧
  RoCell8 m_ro (v + 61#64) ((fl >>> 3#8) &&& 1#8) ∧
  RoCell8 m_ro (v + 62#64) ((fl >>> 4#8) &&& 1#8)

/-- Read-only Lean `4.38.0` `ConstantInfo` representation inside `m_ro` (`tags 0..7`). -/
def RoConstInfo (m_ro : Mem 64) (o : BitVec 64) : RoConstInfoVal → Prop
  | .axInfo cv isU =>
    ∃ (hdr v cvP : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 0#32 ∧
      v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) v ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell8 m_ro (v + 16#64) isU ∧
      RoConstValRep m_ro cvP cv
  | .defnInfo cv val hints saf all =>
    ∃ (hdr v cvP valP hintsP allP : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 1#32 ∧
      v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) v ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell64 m_ro (v + 16#64) valP ∧
      RoCell64 m_ro (v + 24#64) hintsP ∧ RoCell64 m_ro (v + 32#64) allP ∧
      RoCell8 m_ro (v + 40#64) saf ∧
      RoConstValRep m_ro cvP cv ∧ RoExpr m_ro valP val ∧
      RoHints m_ro hintsP hints ∧ RoListName m_ro allP all
  | .thmInfo cv =>
    ∃ (hdr v cvP : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 2#32 ∧
      v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) v ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoConstValRep m_ro cvP cv
  | .opaqueInfo cv =>
    ∃ (hdr v cvP : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 3#32 ∧
      v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) v ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoConstValRep m_ro cvP cv
  | .quotInfo cv qk =>
    ∃ (hdr v cvP : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 4#32 ∧
      v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) v ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell8 m_ro (v + 16#64) qk ∧
      RoConstValRep m_ro cvP cv
  | .inductInfo cv np ni nn all ct isRec isU fl =>
    ∃ (hdr v cvP npP niP allP ctP nnP : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 5#32 ∧
      v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) v ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell64 m_ro (v + 16#64) npP ∧
      RoCell64 m_ro (v + 24#64) niP ∧ RoCell64 m_ro (v + 32#64) allP ∧
      RoCell64 m_ro (v + 40#64) ctP ∧ RoCell64 m_ro (v + 48#64) nnP ∧
      RoCell8 m_ro (v + 56#64) isRec ∧ RoCell8 m_ro (v + 57#64) isU ∧
      RoInductFlags5 m_ro v fl ∧
      RoConstValRep m_ro cvP cv ∧ RoNat m_ro npP np ∧ RoNat m_ro niP ni ∧
      RoListName m_ro allP all ∧ RoListName m_ro ctP ct ∧ RoNat m_ro nnP nn
  | .ctorInfo cv ind cidx np nf isU =>
    ∃ (hdr v cvP indP cidxP npP nfP : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 6#32 ∧
      v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) v ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell64 m_ro (v + 16#64) indP ∧
      RoCell64 m_ro (v + 24#64) cidxP ∧ RoCell64 m_ro (v + 32#64) npP ∧
      RoCell64 m_ro (v + 40#64) nfP ∧ RoCell8 m_ro (v + 48#64) isU ∧
      RoConstValRep m_ro cvP cv ∧ RoName m_ro indP ind ∧
      RoNat m_ro cidxP cidx ∧ RoNat m_ro npP np ∧ RoNat m_ro nfP nf
  | .recInfo cv all np ni nmo nmi rules k isU =>
    ∃ (hdr v cvP allP npP niP nmoP nmiP rulesP : BitVec 64),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = 7#32 ∧
      v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) v ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell64 m_ro (v + 16#64) allP ∧
      RoCell64 m_ro (v + 24#64) npP ∧ RoCell64 m_ro (v + 32#64) niP ∧
      RoCell64 m_ro (v + 40#64) nmoP ∧ RoCell64 m_ro (v + 48#64) nmiP ∧
      RoCell64 m_ro (v + 56#64) rulesP ∧
      RoCell8 m_ro (v + 64#64) k ∧ RoCell8 m_ro (v + 65#64) isU ∧
      RoConstValRep m_ro cvP cv ∧ RoListName m_ro allP all ∧
      RoNat m_ro npP np ∧ RoNat m_ro niP ni ∧
      RoNat m_ro nmoP nmo ∧ RoNat m_ro nmiP nmi ∧ RoRecRulesRep m_ro rulesP rules

/-- Read-only `LkHookArray` representation (`tag = 246`, `m_size = elems.length`, `m_data = elems`)
inside `m_ro`. -/
def RoArray (m_ro : Mem 64) (arrPtr : BitVec 64) (elems : List (BitVec 64)) : Prop :=
  ∃ hdr : BitVec 64,
    arrPtr ≠ 0#64 ∧ (arrPtr &&& 1#64) = 0#64 ∧ hdrTag hdr = 246#32 ∧
    elems.length * 8 < 2 ^ 64 ∧
    RoCell64 m_ro arrPtr hdr ∧
    RoCell64 m_ro (arrPtr + 8#64) (BitVec.ofNat 64 elems.length) ∧
    RoArray64 m_ro (arrPtr + 24#64) elems

/-- Helper: read-only key extraction for a `ConstTrie` (`isItree = false`) or `ImportedTree`
(`isItree = true`) child element. -/
def RoTrieElemKey (m_ro : Mem 64) (isItree : Bool) (elem : BitVec 64) (kPtr : BitVec 64)
    (knm : RoNameVal) : Prop :=
  ∃ hdr : BitVec 64,
    elem ≠ 0#64 ∧ (elem &&& 1#64) = 0#64 ∧
    RoCell64 m_ro elem hdr ∧
    if isItree && hdrTag hdr == 0#32 then
      ∃ tr : BitVec 64,
        tr ≠ 0#64 ∧ (tr &&& 1#64) = 0#64 ∧
        RoCell64 m_ro (elem + 16#64) tr ∧
        RoCell64 m_ro (tr + 8#64) kPtr ∧
        RoName m_ro kPtr knm
    else
      RoCell64 m_ro (elem + 8#64) kPtr ∧
      RoName m_ro kPtr knm

/-- Read-only Lean `4.37.0` `PersistentHashMap` (`Node.entries` / `Node.collision`) with exact
lookup agreement (sound AND complete so local shadow tampering is always detected!). -/
def RoPHashMapAux (m_ro : Mem 64) :
    Nat → Nat → BitVec 64 → (RoNameVal → Option RoConstInfoVal) → Prop
  | 0, _, _, mp => ∀ nm, mp nm = none
  | rem + 1, depth, node, mp =>
    ((node = 0#64 ∨ (node &&& 1#64) = 1#64) ∧ ∀ nm, mp nm = none) ∨
    (∃ (hdr arrPtr : BitVec 64) (entries : List (BitVec 64)),
      node ≠ 0#64 ∧ (node &&& 1#64) = 0#64 ∧ hdrTag hdr = 0#32 ∧
      RoCell64 m_ro node hdr ∧ RoCell64 m_ro (node + 8#64) arrPtr ∧
      RoArray m_ro arrPtr entries ∧
      (∀ (nm : RoNameVal),
        let j := ((nm.hash >>> (BitVec.ofNat 64 (5 * depth))) &&& 31#64).toNat
        entries.length ≤ j → mp nm = none) ∧
      (∀ (j : Nat) (hj : j < entries.length),
        let entry := entries[j]
        ((entry = 0#64 ∨ (entry &&& 1#64) = 1#64) ∧
          ∀ nm, ((nm.hash >>> (BitVec.ofNat 64 (5 * depth))) &&& 31#64).toNat = j →
            mp nm = none) ∨
        (∃ (ehdr kPtr vPtr : BitVec 64) (knm : RoNameVal) (ci : RoConstInfoVal),
          entry ≠ 0#64 ∧ (entry &&& 1#64) = 0#64 ∧ hdrTag ehdr = 0#32 ∧
          RoCell64 m_ro entry ehdr ∧ RoCell64 m_ro (entry + 8#64) kPtr ∧
          RoCell64 m_ro (entry + 16#64) vPtr ∧
          RoName m_ro kPtr knm ∧ RoConstInfo m_ro vPtr ci ∧
          ∀ nm, ((nm.hash >>> (BitVec.ofNat 64 (5 * depth))) &&& 31#64).toNat = j →
            mp nm = if nm == knm then some ci else none) ∨
        (∃ (ehdr child : BitVec 64),
          entry ≠ 0#64 ∧ (entry &&& 1#64) = 0#64 ∧ hdrTag ehdr = 1#32 ∧
          RoCell64 m_ro entry ehdr ∧ RoCell64 m_ro (entry + 8#64) child ∧
          RoPHashMapAux m_ro rem (depth + 1) child (fun nm =>
            if ((nm.hash >>> (BitVec.ofNat 64 (5 * depth))) &&& 31#64).toNat == j then
              mp nm
            else none)))) ∨
    (∃ (hdr ksPtr vsPtr : BitVec 64) (ks vs : List (BitVec 64))
        (knms : List RoNameVal) (cis : List RoConstInfoVal),
      node ≠ 0#64 ∧ (node &&& 1#64) = 0#64 ∧ hdrTag hdr = 1#32 ∧
      RoCell64 m_ro node hdr ∧ RoCell64 m_ro (node + 8#64) ksPtr ∧
      RoCell64 m_ro (node + 16#64) vsPtr ∧
      RoArray m_ro ksPtr ks ∧ RoArray m_ro vsPtr vs ∧
      ks.length = vs.length ∧ knms.length = ks.length ∧ cis.length = vs.length ∧
      (∀ (i : Nat) (kPtr vPtr : BitVec 64) (knm : RoNameVal) (ci : RoConstInfoVal),
        ks[i]? = some kPtr → vs[i]? = some vPtr →
        knms[i]? = some knm → cis[i]? = some ci →
        RoName m_ro kPtr knm ∧ RoConstInfo m_ro vPtr ci) ∧
      ∀ nm,
        mp nm = (knms.zip cis).findSome? fun p => if p.1 == nm then some p.2 else none)

def RoPHashMap (m_ro : Mem 64) (root : BitVec 64)
    (mp : RoNameVal → Option RoConstInfoVal) : Prop :=
  RoPHashMapAux m_ro 13 0 root mp

/-- Read-only `ConstTrie` rooted at prefix `curPrefix`, bounded by `remDepth`. -/
def RoCTrie (m_ro : Mem 64) :
    Nat → BitVec 64 → RoNameVal → (RoNameVal → Option RoConstInfoVal) → Prop
  | 0, tr, cur, mp =>
    ∃ hdr : BitVec 64,
      tr ≠ 0#64 ∧ (tr &&& 1#64) = 0#64 ∧ RoCell64 m_ro tr hdr ∧
      ((hdrTag hdr = 0#32 ∧
          ∃ (vPtr : BitVec 64) (ci : RoConstInfoVal),
            RoCell64 m_ro (tr + 16#64) vPtr ∧ RoConstInfo m_ro vPtr ci ∧
            mp cur = some ci) ∨
       (hdrTag hdr = 1#32) ∨
       (hdrTag hdr = 2#32 ∧
          ∃ (vPtr : BitVec 64) (ci : RoConstInfoVal),
            RoCell64 m_ro (tr + 16#64) vPtr ∧ RoConstInfo m_ro vPtr ci ∧
            mp cur = some ci))
  | rem + 1, tr, cur, mp =>
    ∃ hdr : BitVec 64,
      tr ≠ 0#64 ∧ (tr &&& 1#64) = 0#64 ∧ RoCell64 m_ro tr hdr ∧
      ((hdrTag hdr = 0#32 ∧
          ∃ (vPtr : BitVec 64) (ci : RoConstInfoVal),
            RoCell64 m_ro (tr + 16#64) vPtr ∧ RoConstInfo m_ro vPtr ci ∧
            mp cur = some ci) ∨
       (hdrTag hdr = 1#32 ∧
          ∃ (csPtr : BitVec 64) (cs : List (BitVec 64)),
            RoCell64 m_ro (tr + 16#64) csPtr ∧ RoArray m_ro csPtr cs ∧
            ∀ (ch : BitVec 64), ch ∈ cs →
              ∃ (kPtr : BitVec 64) (knm : RoNameVal),
                knm.parent = cur ∧
                RoTrieElemKey m_ro false ch kPtr knm ∧
                RoCTrie m_ro rem ch knm mp) ∨
       (hdrTag hdr = 2#32 ∧
          ∃ (vPtr csPtr : BitVec 64) (ci : RoConstInfoVal) (cs : List (BitVec 64)),
            RoCell64 m_ro (tr + 16#64) vPtr ∧ RoConstInfo m_ro vPtr ci ∧
            mp cur = some ci ∧
            RoCell64 m_ro (tr + 24#64) csPtr ∧ RoArray m_ro csPtr cs ∧
            ∀ (ch : BitVec 64), ch ∈ cs →
              ∃ (kPtr : BitVec 64) (knm : RoNameVal),
                knm.parent = cur ∧
                RoTrieElemKey m_ro false ch kPtr knm ∧
                RoCTrie m_ro rem ch knm mp))

/-- Read-only `Option (ConstantInfo × _)` at `ImportedTree` node value slot. -/
def RoOptCInfoPair (m_ro : Mem 64) (optPtr : BitVec 64) (res : RoImportedResult) : Prop :=
  (optPtr = 1#64) ∨
  (∃ (ohdr pairPtr vPtr : BitVec 64) (ci : RoConstInfoVal),
    optPtr ≠ 0#64 ∧ (optPtr &&& 1#64) = 0#64 ∧ hdrTag ohdr = 1#32 ∧
    pairPtr ≠ 0#64 ∧ (pairPtr &&& 1#64) = 0#64 ∧
    RoCell64 m_ro optPtr ohdr ∧ RoCell64 m_ro (optPtr + 8#64) pairPtr ∧
    RoCell64 m_ro (pairPtr + 8#64) vPtr ∧
    RoConstInfo m_ro vPtr ci ∧ res = .found ci)

/-- Read-only `ImportedTree` (`mod` / `merged` / `lazy`, failing closed on unforced `Thunk`). -/
def RoITree (m_ro : Mem 64) :
    Nat → BitVec 64 → RoNameVal → (RoNameVal → RoImportedResult) → Prop
  | 0, tree, cur, imp =>
    ∃ hdr : BitVec 64,
      tree ≠ 0#64 ∧ (tree &&& 1#64) = 0#64 ∧ RoCell64 m_ro tree hdr ∧
      ((hdrTag hdr = 0#32 ∧
          ∃ (tr : BitVec 64) (mp : RoNameVal → Option RoConstInfoVal),
            RoCell64 m_ro (tree + 16#64) tr ∧
            RoCTrie m_ro 0 tr cur mp ∧
            ∀ nm ci, mp nm = some ci → imp nm = .found ci) ∨
       ((hdrTag hdr = 1#32 ∨ hdrTag hdr = 2#32) ∧
          ∃ optPtr : BitVec 64,
            RoCell64 m_ro (tree + 16#64) optPtr ∧
            RoOptCInfoPair m_ro optPtr (imp cur)))
  | rem + 1, tree, cur, imp =>
    ∃ hdr : BitVec 64,
      tree ≠ 0#64 ∧ (tree &&& 1#64) = 0#64 ∧ RoCell64 m_ro tree hdr ∧
      ((hdrTag hdr = 0#32 ∧
          ∃ (tr : BitVec 64) (mp : RoNameVal → Option RoConstInfoVal),
            RoCell64 m_ro (tree + 16#64) tr ∧
            RoCTrie m_ro (rem + 1) tr cur mp ∧
            ∀ nm ci, mp nm = some ci → imp nm = .found ci) ∨
       (hdrTag hdr = 1#32 ∧
          ∃ (optPtr csPtr : BitVec 64) (cs : List (BitVec 64)),
            RoCell64 m_ro (tree + 16#64) optPtr ∧
            RoOptCInfoPair m_ro optPtr (imp cur) ∧
            RoCell64 m_ro (tree + 24#64) csPtr ∧ RoArray m_ro csPtr cs ∧
            ∀ (ch : BitVec 64), ch ∈ cs →
              ∃ (kPtr : BitVec 64) (knm : RoNameVal),
                knm.parent = cur ∧
                RoTrieElemKey m_ro true ch kPtr knm ∧
                RoITree m_ro rem ch knm imp) ∨
       (hdrTag hdr = 2#32 ∧
          ∃ (optPtr thPtr thHdr forced : BitVec 64),
            RoCell64 m_ro (tree + 16#64) optPtr ∧
            RoOptCInfoPair m_ro optPtr (imp cur) ∧
            RoCell64 m_ro (tree + 24#64) thPtr ∧
            thPtr ≠ 0#64 ∧ (thPtr &&& 1#64) = 0#64 ∧ hdrTag thHdr = 251#32 ∧
            RoCell64 m_ro thPtr thHdr ∧ RoCell64 m_ro (thPtr + 8#64) forced ∧
            (forced = 0#64 ∨
              ∃ (cs : List (BitVec 64)),
                RoArray m_ro forced cs ∧
                ∀ (ch : BitVec 64), ch ∈ cs →
                  ∃ (kPtr : BitVec 64) (knm : RoNameVal),
                    knm.parent = cur ∧
                    RoTrieElemKey m_ro true ch kPtr knm ∧
                    RoITree m_ro rem ch knm imp)))

/-- Read-only `Kernel.Environment` representation inside `m_ro` (`map₂ <|> map₁.tree`).
Host-boundary note: the C++ shim (`lk_kernel_shim.cpp`) forces lazy `ImportedTree` thunks with
release-acquire synchronization (`lean_thunk_get` + acquire fence) and verifies
`ImportedConsts.cache?` (`LookupCache`) parity via `lean_environment_find` before invoking
`lk_hook_eval_ro`. -/
def RoEnv (m_ro : Mem 64) (env : BitVec 64) (em : RoEnvModel) : Prop :=
  ∃ (cmap localRoot iconsts tree : BitVec 64),
    env ≠ 0#64 ∧ (env &&& 1#64) = 0#64 ∧
    cmap ≠ 0#64 ∧ (cmap &&& 1#64) = 0#64 ∧
    iconsts ≠ 0#64 ∧ (iconsts &&& 1#64) = 0#64 ∧
    tree ≠ 0#64 ∧ (tree &&& 1#64) = 0#64 ∧
    RoCell64 m_ro (env + 8#64) cmap ∧
    RoCell64 m_ro (cmap + 8#64) iconsts ∧
    RoCell64 m_ro (cmap + 16#64) localRoot ∧
    RoCell64 m_ro (iconsts + 16#64) tree ∧
    RoPHashMap m_ro localRoot em.localMap ∧
    RoITree m_ro 64 tree .anon em.importedLookup

/-! ## 3. Caller Struct Layouts (`LkHookWorklist`, `LkPinEntry`, `LkHookTrigger`, `LkHookOut`) -/

/-- Caller-owned `LkHookWorklist` (24 B) + mutable `pairs` buffer (`2 * capPairs` `u64` words). -/
def worklistMem (wlPtr pairsPtr : BitVec 64) (capPairs maxSteps : BitVec 64)
    (ws : List (BitVec 64)) : Mem 64 → Prop :=
  cell64 wlPtr pairsPtr ⋆
  cell64 (wlPtr + 8#64) capPairs ⋆
  cell64 (wlPtr + 16#64) maxSteps ⋆
  array64 pairsPtr ws

/-- Read-only `LkPinEntry[i]` array inside `m_ro` (32 bytes per entry). -/
def RoPinEntries (m_ro : Mem 64) (pinsPtr : BitVec 64) (pins : List RoPinSpec) : Prop :=
  pins.length * 32 < 2 ^ 64 ∧
  ∀ (i : Nat) (hi : i < pins.length),
    let base := pinsPtr + BitVec.ofNat 64 (i * 32)
    let p := pins[i]
    ∃ (nmPtr expPtr : BitVec 64),
      RoCell64 m_ro base nmPtr ∧
      RoCell64 m_ro (base + 8#64) expPtr ∧
      RoCell32 m_ro (base + 16#64) p.kind ∧
      RoName m_ro nmPtr p.name ∧ p.name.depth ≤ 64 ∧
      RoConstInfo m_ro expPtr p.expected

/-- Caller-owned 48-byte `LkHookTrigger` struct. -/
def triggerMem (p : BitVec 64) (kind pad : BitVec 32)
    (progNat inbufNat scrLen fuel proofArg : BitVec 64) : Mem 64 → Prop :=
  cell (t := i32) p kind ⋆
  cell (t := i32) (p + 4#64) pad ⋆
  cell64 (p + 8#64) progNat ⋆
  cell64 (p + 16#64) inbufNat ⋆
  cell64 (p + 24#64) scrLen ⋆
  cell64 (p + 32#64) fuel ⋆
  cell64 (p + 40#64) proofArg

/-- Caller-owned 32-byte `LkHookOut` struct. -/
def hookOutMem (p : BitVec 64) (ok errCode : BitVec 32)
    (rc outLen rsvd : BitVec 64) : Mem 64 → Prop :=
  cell (t := i32) p ok ⋆
  cell (t := i32) (p + 4#64) errCode ⋆
  cell64 (p + 8#64) rc ⋆
  cell64 (p + 16#64) outLen ⋆
  cell64 (p + 24#64) rsvd

/-- Read-only 24-byte `LkHookConfig` struct inside `m_ro`. -/
def RoHookConfig (m_ro : Mem 64) (cfgPtr : BitVec 64)
    (rslOpt : Option RoNameVal) (pins : List RoPinSpec) : Prop :=
  ∃ (rslPtr pinsPtr : BitVec 64),
    cfgPtr ≠ 0#64 ∧
    RoCell64 m_ro cfgPtr rslPtr ∧
    RoCell64 m_ro (cfgPtr + 8#64) pinsPtr ∧
    RoCell64 m_ro (cfgPtr + 16#64) (BitVec.ofNat 64 pins.length) ∧
    (match rslOpt with
     | none => rslPtr = 0#64
     | some nm => rslPtr ≠ 0#64 ∧ RoName m_ro rslPtr nm ∧ nm.depth ≤ 64) ∧
    (pins.length > 0 → pinsPtr ≠ 0#64) ∧
    RoPinEntries m_ro pinsPtr pins

/-- Caller-owned 144-byte `LkLqb0Scratch` struct header (96 B fields + 48 B `LkHookTrigger`). -/
def lqb0ScratchHdrMem (sc : BitVec 64)
    (progBuf progCap progLen inBuf inCap inLen workBuf workCap : BitVec 64)
    (cfgScr cfgFuel cfgWork outOff : BitVec 64)
    (tKind tPad : BitVec 32) (tProg tIn tScr tFuel tProof : BitVec 64) : Mem 64 → Prop :=
  cell64 sc progBuf ⋆
  cell64 (sc + 8#64) progCap ⋆
  cell64 (sc + 16#64) progLen ⋆
  cell64 (sc + 24#64) inBuf ⋆
  cell64 (sc + 32#64) inCap ⋆
  cell64 (sc + 40#64) inLen ⋆
  cell64 (sc + 48#64) workBuf ⋆
  cell64 (sc + 56#64) workCap ⋆
  cell64 (sc + 64#64) cfgScr ⋆
  cell64 (sc + 72#64) cfgFuel ⋆
  cell64 (sc + 80#64) cfgWork ⋆
  cell64 (sc + 88#64) outOff ⋆
  triggerMem (sc + 96#64) tKind tPad tProg tIn tScr tFuel tProof

/-! ## 4. All `17` Remaining `EnvPinned` `WP` Function Specifications (`XPost := False`) -/

def lkRoNameLastPartEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (na nb : RoNameVal) (R : Mem 64 → Prop),
      RoName m_ro a na ∧ RoName m_ro b nb ∧
      (Eq m_ro ⋆ R) m ∧
      Q (if na.lastPartEq nb then 1#32 else 0#32, ()) m

def lkRoNameEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (na nb : RoNameVal) (R : Mem 64 → Prop),
      RoName m_ro a na ∧ RoName m_ro b nb ∧
      (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32),
        (r = 1#32 → na = nb) →
        (na.depth ≤ 64 → nb.depth ≤ 64 → (r = 1#32 ↔ na = nb)) →
        (r = 0#32 ∨ r = 1#32) →
        Q (r, ()) m

def lkRoListNameEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (la lb : List RoNameVal) (R : Mem 64 → Prop),
      RoListName m_ro a la ∧ RoListName m_ro b lb ∧
      (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32), (r = 1#32 → la = lb) → (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

def lkRoLevelEqBufSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (a, b, stkPtr, cap, _maxSteps, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (la lb : RoLevelVal) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      RoLevel m_ro a la ∧ RoLevel m_ro b lb ∧
      ws.length = 2 * cap.toNat ∧
      16 * cap.toNat < 2 ^ 64 ∧
      (Eq m_ro ⋆ array64 stkPtr ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length →
        (r = 1#32 → la = lb) →
        (r = 0#32 ∨ r = 1#32) →
        (Eq m_ro ⋆ array64 stkPtr ws' ⋆ R) m' →
        Q (r, ()) m'

def lkRoListLevelEqBufSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (a, b, stkPtr, cap, _maxSteps, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (la lb : List RoLevelVal) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      RoListLevel m_ro a la ∧ RoListLevel m_ro b lb ∧
      ws.length = 2 * cap.toNat ∧
      16 * cap.toNat < 2 ^ 64 ∧
      (Eq m_ro ⋆ array64 stkPtr ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length →
        (r = 1#32 → la = lb) →
        (r = 0#32 ∨ r = 1#32) →
        (Eq m_ro ⋆ array64 stkPtr ws' ⋆ R) m' →
        Q (r, ()) m'

def lkRoLitEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (la lb : RoLitVal) (R : Mem 64 → Prop),
      RoLit m_ro a la ∧ RoLit m_ro b lb ∧
      (Eq m_ro ⋆ R) m ∧
      Q (if la == lb then 1#32 else 0#32, ()) m

def lkRoExprLeafEqSpec : Spec [i64, i64, i32, i64, i64, i64] [i32] :=
  fun (x, y, tx, lvlStk, lvlCap, _maxSteps, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ex ey : RoExprVal) (wsL : List (BitVec 64)) (R : Mem 64 → Prop),
      RoExpr m_ro x ex ∧ RoExpr m_ro y ey ∧
      ex.data = ey.data ∧
      (∃ numX, RoExprHdr m_ro x tx numX ex.data) ∧
      (∃ numY, RoExprHdr m_ro y tx numY ey.data) ∧
      wsL.length = 2 * lvlCap.toNat ∧
      16 * lvlCap.toNat < 2 ^ 64 ∧
      (Eq m_ro ⋆ array64 lvlStk wsL ⋆ R) m ∧
      ∀ (r : BitVec 32) (wsL' : List (BitVec 64)) (m' : Mem 64),
        wsL'.length = wsL.length →
        (r = 1#32 → ex = ey) →
        (r = 0#32 ∨ r = 1#32) →
        (Eq m_ro ⋆ array64 lvlStk wsL' ⋆ R) m' →
        Q (r, ()) m'

def lkRoExprEqSpec : Spec [i64, i64, i64] [i32] :=
  fun (a, b, wlPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ea eb : RoExprVal) (pairsPtr capPairs maxSteps : BitVec 64)
      (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      RoExpr m_ro a ea ∧ RoExpr m_ro b eb ∧
      (wlPtr = 0#64 → (Eq m_ro ⋆ R) m ∧ ∀ r, (r = 1#32 → ea = eb) → Q (r, ()) m) ∧
      (wlPtr ≠ 0#64 →
        ws.length = 2 * capPairs.toNat ∧
        16 * capPairs.toNat < 2 ^ 64 ∧
        (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R) m ∧
        ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
          ws'.length = ws.length →
          (r = 1#32 → ea = eb) →
          (r = 0#32 ∨ r = 1#32) →
          (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' →
          Q (r, ()) m')

def lkRoPhashmapFindSpec : Spec [i64, i64, i64] [i64] :=
  fun (node, key, h, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (knm : RoNameVal) (mp : RoNameVal → Option RoConstInfoVal)
      (R : Mem 64 → Prop),
      RoName m_ro key knm ∧ knm.depth ≤ 64 ∧
      h = knm.hash ∧
      RoPHashMap m_ro node mp ∧
      (Eq m_ro ⋆ R) m ∧
      match mp knm with
      | none => Q (0#64, ()) m
      | some ci => ∀ r, r ≠ 0#64 → RoConstInfo m_ro r ci → Q (r, ()) m

def lkRoTrieElemKeySpec : Spec [i64, i32] [i64] :=
  fun (elem, isItree, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (kPtr : BitVec 64) (knm : RoNameVal) (R : Mem 64 → Prop),
      RoTrieElemKey m_ro (isItree != 0#32) elem kPtr knm ∧
      (Eq m_ro ⋆ R) m ∧
      Q (kPtr, ()) m

def lkRoTrieFindChildSpec : Spec [i64, i64, i32] [i64] :=
  fun (arrPtr, target, isItree, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (elems : List (BitVec 64)) (tnm : RoNameVal) (R : Mem 64 → Prop),
      RoArray m_ro arrPtr elems ∧
      RoName m_ro target tnm ∧
      (∀ ch ∈ elems, ∃ kPtr knm, RoTrieElemKey m_ro (isItree != 0#32) ch kPtr knm) ∧
      (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r ≠ 0#64 →
          r ∈ elems ∧
          ∃ kPtr knm,
            RoTrieElemKey m_ro (isItree != 0#32) r kPtr knm ∧
            knm.hash = tnm.hash ∧ knm.lastPartEq tnm = true) →
        Q (r, ()) m

def lkRoCtrieFindSpec : Spec [i64, i64, i64] [i64] :=
  fun (tr, pathPtr, idx, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (cur : RoNameVal) (mp : RoNameVal → Option RoConstInfoVal)
      (pathWs : List (BitVec 64)) (pathNms : List RoNameVal) (rem : Nat)
      (R : Mem 64 → Prop),
      idx.toNat ≤ rem ∧
      idx.toNat ≤ pathWs.length ∧ pathWs.length * 8 < 2 ^ 64 ∧
      pathNms.length = idx.toNat ∧
      RoCTrie m_ro rem tr cur mp ∧
      (∀ (k : Nat) (p : BitVec 64) (nm : RoNameVal),
        k < idx.toNat → pathWs[k]? = some p → pathNms[k]? = some nm →
        RoName m_ro p nm ∧ nm.parent = (pathNms[k + 1]?.getD cur)) ∧
      (Eq m_ro ⋆ array64 pathPtr pathWs ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r ≠ 0#64 →
          let target := pathNms[0]?.getD cur
          ∃ ci, mp target = some ci ∧ RoConstInfo m_ro r ci) →
        Q (r, ()) m

def lkRoItreeFindSpec : Spec [i64, i64, i64] [i64] :=
  fun (tree, pathPtr, idx, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (cur : RoNameVal) (imp : RoNameVal → RoImportedResult)
      (pathWs : List (BitVec 64)) (pathNms : List RoNameVal) (rem : Nat)
      (R : Mem 64 → Prop),
      idx.toNat ≤ rem ∧
      idx.toNat ≤ pathWs.length ∧ pathWs.length * 8 < 2 ^ 64 ∧
      pathNms.length = idx.toNat ∧
      RoITree m_ro rem tree cur imp ∧
      (∀ (k : Nat) (p : BitVec 64) (nm : RoNameVal),
        k < idx.toNat → pathWs[k]? = some p → pathNms[k]? = some nm →
        RoName m_ro p nm ∧ nm.parent = (pathNms[k + 1]?.getD cur)) ∧
      (Eq m_ro ⋆ array64 pathPtr pathWs ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r ≠ 0#64 →
          let target := pathNms[0]?.getD cur
          ∃ ci, imp target = .found ci ∧ RoConstInfo m_ro r ci) →
        Q (r, ()) m

def lkRoEnvFindSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (env, namePtr, pathPtr, pathCap, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (em : RoEnvModel) (nm : RoNameVal)
      (pathWs : List (BitVec 64)) (R : Mem 64 → Prop),
      RoEnv m_ro env em ∧
      RoName m_ro namePtr nm ∧ nm.depth ≤ 64 ∧
      pathWs.length = pathCap.toNat ∧ pathWs.length * 8 < 2 ^ 64 ∧
      (Eq m_ro ⋆ array64 pathPtr pathWs ⋆ R) m ∧
      ∀ (r : BitVec 64) (pathWs' : List (BitVec 64)) (m' : Mem 64),
        pathWs'.length = pathWs.length →
        (r ≠ 0#64 → ∃ ci, roEnvFindPure em nm = some ci ∧ RoConstInfo m_ro r ci) →
        (Eq m_ro ⋆ array64 pathPtr pathWs' ⋆ R) m' →
        Q (r, ()) m'

def lkRoCheckCvalSpec : Spec [i64, i64, i64] [i32] :=
  fun (gotCv, expCv, wlPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (gcv ecv : RoConstVal) (pairsPtr capPairs maxSteps : BitVec 64)
      (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      RoConstValRep m_ro gotCv gcv ∧ RoConstValRep m_ro expCv ecv ∧
      wlPtr ≠ 0#64 ∧
      ws.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length →
        (r = 1#32 → gcv = ecv) →
        (r = 0#32 ∨ r = 1#32) →
        (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' →
        Q (r, ()) m'

def lkRoCheckRecRulesSpec : Spec [i64, i64, i64] [i32] :=
  fun (a, b, wlPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ra rb : List RoRecRuleVal) (pairsPtr capPairs maxSteps : BitVec 64)
      (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      RoRecRulesRep m_ro a ra ∧ RoRecRulesRep m_ro b rb ∧
      wlPtr ≠ 0#64 ∧
      ws.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length →
        (r = 1#32 → ra = rb) →
        (r = 0#32 ∨ r = 1#32) →
        (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' →
        Q (r, ()) m'

def lkRoCheckPinEntrySpec : Spec [i64, i64, i32, i64] [i32] :=
  fun (gotCi, expCi, pinKind, wlPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (gci eci : RoConstInfoVal) (pairsPtr capPairs maxSteps : BitVec 64)
      (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      RoConstInfo m_ro gotCi gci ∧ RoConstInfo m_ro expCi eci ∧
      wlPtr ≠ 0#64 ∧
      ws.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length →
        (r = 1#32 → roCheckPinEntryPure gci eci pinKind = true) →
        (r = 0#32 ∨ r = 1#32) →
        (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' →
        Q (r, ()) m'

def lkRoVerifyEnvPinnedSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (env, pinsPtr, numPins, wlPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (em : RoEnvModel) (pins : List RoPinSpec)
      (pairsPtr capPairs maxSteps : BitVec 64) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      RoEnv m_ro env em ∧
      RoPinEntries m_ro pinsPtr pins ∧
      pins.length = numPins.toNat ∧
      (pins.length > 0 → pinsPtr ≠ 0#64) ∧
      wlPtr ≠ 0#64 ∧
      ws.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length →
        (r = 1#32 → roVerifyEnvPinnedPure em pins = true) →
        (r = 0#32 ∨ r = 1#32) →
        (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' →
        Q (r, ()) m'

/-! ## 5. All `3` Remaining `Dispatch` `WP` Function Specifications (`XPost := False`) -/

def lkRoRecognizeTriggerSpec : Spec [i64, i64, i64] [i32] :=
  fun (exprPtr, rslPtr, outPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ex : RoExprVal) (rslOpt : Option RoNameVal)
      (tK tP : BitVec 32) (tPr tIn tSc tFu tPf : BitVec 64) (R : Mem 64 → Prop),
      RoExpr m_ro exprPtr ex ∧
      (match rslOpt with
       | none => rslPtr = 0#64
       | some nm => rslPtr ≠ 0#64 ∧ RoName m_ro rslPtr nm ∧ nm.depth ≤ 64) ∧
      outPtr ≠ 0#64 ∧
      (Eq m_ro ⋆ triggerMem outPtr tK tP tPr tIn tSc tFu tPf ⋆ R) m ∧
      ∀ (rc : BitVec 32) (tK' : BitVec 32) (tPr' tIn' tSc' tFu' tPf' : BitVec 64) (m' : Mem 64),
        (rc = 0#32 →
          ∃ tr : RoTrigVal,
            roRecognizeTriggerPure ex rslOpt = some tr ∧
            tK' = tr.kind ∧
            RoNat m_ro tPr' tr.progNat ∧
            RoNat m_ro tIn' tr.inBufNat ∧
            tSc'.toNat = tr.scrLen ∧
            tFu'.toNat = tr.fuel) →
        (Eq m_ro ⋆ triggerMem outPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R) m' →
        Q (rc, ()) m'

def lkHookPrepareRoSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (env, exprPtr, cfgPtr, wlPtr, trigPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (em : RoEnvModel) (ex : RoExprVal)
      (rslOpt : Option RoNameVal) (pins : List RoPinSpec)
      (pairsPtr capPairs maxSteps : BitVec 64) (ws : List (BitVec 64))
      (tK tP : BitVec 32) (tPr tIn tSc tFu tPf : BitVec 64) (R : Mem 64 → Prop),
      RoEnv m_ro env em ∧
      RoExpr m_ro exprPtr ex ∧
      RoHookConfig m_ro cfgPtr rslOpt pins ∧
      wlPtr ≠ 0#64 ∧
      ws.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆
        triggerMem trigPtr tK tP tPr tIn tSc tFu tPf ⋆ R) m ∧
      ∀ (rc : BitVec 32) (ws' : List (BitVec 64))
        (tK' : BitVec 32) (tPr' tIn' tSc' tFu' tPf' : BitVec 64) (m' : Mem 64),
        ws'.length = ws.length →
        (rc = 0#32 →
          roVerifyEnvPinnedPure em pins = true ∧
          ∃ tr : RoTrigVal,
            roRecognizeTriggerPure ex rslOpt = some tr ∧
            tK' = tr.kind ∧
            RoNat m_ro tPr' tr.progNat ∧
            RoNat m_ro tIn' tr.inBufNat ∧
            tSc'.toNat = tr.scrLen ∧
            tFu'.toNat = tr.fuel) →
        (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆
          triggerMem trigPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R) m' →
        Q (rc, ()) m'

/-- End-to-end strictly read-only upstream hook specification (`lk_hook_eval_ro`) refining
`EnvPinned` + ground trigger recognition + `CoreVM.lqb0_exec` + `InterpSpec.runSafeLqb0`! -/
def lkHookEvalRoSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (env, exprPtr, cfgPtr, wlPtr, scPtr, outPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (em : RoEnvModel) (ex : RoExprVal)
      (rslOpt : Option RoNameVal) (pins : List RoPinSpec)
      (pairsPtr capPairs maxSteps : BitVec 64) (ws : List (BitVec 64))
      (progBuf progCap progLen inBuf inCap inLen workBuf workCap : BitVec 64)
      (cfgScr cfgFuel cfgWork outOff : BitVec 64)
      (tK tP : BitVec 32) (tPr tIn tSc tFu tPf : BitVec 64)
      (progBs inBs workBs : List UInt8)
      (oOk oErr : BitVec 32) (oRc oLen oRsvd : BitVec 64) (R : Mem 64 → Prop),
      RoEnv m_ro env em ∧
      RoExpr m_ro exprPtr ex ∧
      RoHookConfig m_ro cfgPtr rslOpt pins ∧
      wlPtr ≠ 0#64 ∧ scPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      progBuf ≠ 0#64 ∧ inBuf ≠ 0#64 ∧ workBuf ≠ 0#64 ∧
      ws.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      progBs.length = progCap.toNat ∧
      inBs.length = inCap.toNat ∧
      workBs.length = workCap.toNat ∧ workBs.length < 2 ^ 64 ∧
      (Eq m_ro ⋆
        worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆
        lqb0ScratchHdrMem scPtr progBuf progCap progLen inBuf inCap inLen workBuf workCap
          cfgScr cfgFuel cfgWork outOff tK tP tPr tIn tSc tFu tPf ⋆
        Eq (progBs.At progBuf) ⋆ Eq (inBs.At inBuf) ⋆ Eq (workBs.At workBuf) ⋆
        hookOutMem outPtr oOk oErr oRc oLen oRsvd ⋆ R) m ∧
      ∀ (ret : BitVec 32) (ws' : List (BitVec 64))
        (progLen' inLen' cfgScr' cfgFuel' cfgWork' outOff' : BitVec 64)
        (tK' : BitVec 32) (tPr' tIn' tSc' tFu' tPf' : BitVec 64)
        (progBs' inBs' workBs' : List UInt8)
        (oOk' oErr' : BitVec 32) (oRc' oLen' : BitVec 64) (m' : Mem 64),
        ws'.length = ws.length →
        progBs'.length = progBs.length →
        inBs'.length = inBs.length →
        workBs'.length = workBs.length →
        (ret = 1#32 ∨ ret = 0#32) →
        (ret = 1#32 ↔ oOk' = 1#32) →
        (ret = 0#32 → oOk' = 0#32 ∧ oErr' ≠ 0#32) →
        (ret = 1#32 →
          oOk' = 1#32 ∧ oErr' = 0#32 ∧
          roVerifyEnvPinnedPure em pins = true ∧
          ∃ tr : RoTrigVal,
            roRecognizeTriggerPure ex rslOpt = some tr ∧
            runSafeLqb0 tr.progNat tr.inBufNat tr.scrLen tr.fuel =
              .ok (oRc'.toNat,
                encodeBytesU8 ((workBs'.drop outOff'.toNat).take oLen'.toNat))) →
        (Eq m_ro ⋆
          worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆
          lqb0ScratchHdrMem scPtr progBuf progCap progLen' inBuf inCap inLen' workBuf workCap
            cfgScr' cfgFuel' cfgWork' outOff' tK' tP tPr' tIn' tSc' tFu' tPf' ⋆
          Eq (progBs'.At progBuf) ⋆ Eq (inBs'.At inBuf) ⋆ Eq (workBs'.At workBuf) ⋆
          hookOutMem outPtr oOk' oErr' oRc' oLen' 0#64 ⋆ R) m' →
        Q (ret, ()) m'

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
