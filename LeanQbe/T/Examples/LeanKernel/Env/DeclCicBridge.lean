/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `AddDecl` / `Quot` / `Inductive` CPS-Spec → Declarative-CIC Soundness Bridge (`S2b`)
(`Env/DeclCicBridge`)

Architecture-isolated (`0` X64/Arm64 imports, `0` `Accel/` imports, `XPost := False`, `<= std3`,
`0` `sorry`) end-to-end semantic refinement bridging the compiled `600`-fn `c0++1`
declaration-checking layer (`lkAddDeclIndFullMod`) to declarative CIC (`Spec.VEnv.WFStd3`,
`WFStd3B (fun k => k ≤ 8)` with `0` extra hyps beyond `std3`, `WFStd3StdHooks` parametric only
in `OmegaInaccessible`, and logical consistency `¬ HasType ... False`):

1. **Core Lemmas & Direct CPS-Walking Theorems (re-exported from `Env/DeclCicBridgeCore`)**:
   - `EnvFreshAligned`, `RespectsStdHooks` lemmas, bounded `VBudget` constructors,
     `trEnv'_addConst_cic`,
   - `lkLeanCheckConstantValSpec_cic_sound` & `lkLeanCheckConstantValSpec_cic_sound_bounded`,
   - `lkLeanCheckValHasTypeSpec_cic_sound` & `lkLeanCheckValHasTypeSpec_cic_sound_bounded`,
   - `lkLeanAddMutualSpec_rejects_safe` & `lkEnvAddQuotSpec_cic_sound`.
2. **All `7/7` Declaration Kinds (`lk_env_add_decl_cic_sound_bounded` & `_unbounded`)**:
   Genuinely unwraps `lkAddDeclIndFullEnv_unwrap_add_decl` → `lkLeanAddDeclSpec` and walks each
   dispatched compiled CPS spec using LIVE `TcSoundOps[B]` and pure heap-layout contracts
   (`CValHeapFaithful`, `AddConstFaithful`, `QuotHeapFaithful`) with ZERO black-box `HasType`,
   `HasTypeB`, `IsDefEq`, or `False` assumptions:
   - `axDecl`: walks `lkLeanAddAxiomSpec` via `lkLeanCheckConstantValSpec_cic_sound[_bounded]` +
     canonical `std3` axiom gating (`VDecl.IsStd3Safe`) + `AddConstFaithful`,
   - `defnDecl`: walks `lkLeanAddDefnSpec` (`safety = .safeDef`) via
     `lkLeanCheckConstantValSpec_cic_sound[_bounded]` +
     `lkLeanCheckValHasTypeSpec_cic_sound[_bounded]` + `AddConstFaithful`,
   - `thmDecl`: walks `lkLeanAddThmSpec` via `lkLeanCheckConstantValSpec_cic_sound[_bounded]` +
     `TcSoundOps.is_prop_sound` + `lkLeanCheckValHasTypeSpec_cic_sound[_bounded]` +
     `AddConstFaithful`,
   - `opaqueDecl`: walks `lkLeanAddOpaqueSpec` via
     `lkLeanCheckConstantValSpec_cic_sound[_bounded]` +
     `lkLeanCheckValHasTypeSpec_cic_sound[_bounded]` + conservative `VDecl.defn` embedding
     preserving `WFStd3B` / `WFStd3StdHooks` + `AddConstFaithful` (pure `AddOpaque` for
     `Spec.VEnv.WF` is in `Env/AddDeclProofs.lkEnvAddOpaquePure_sound`),
   - `quotDecl`: walks `lkEnvAddQuotSpec_cic_sound` → `lkEnvAddQuotPure_idempotent` /
     `lkEnvAddQuotPure_sound_trEnv` → `WFStd3B` / `WFStd3StdHooks`,
   - `mutualDefnDecl`: walks `lkLeanAddMutualSpec` via `lkLeanAddMutualSpec_rejects_safe`,
     proving `vs = []` and `safety = .safeDef` return `rc = 13#32 ≠ 0#32` (pure header invariants
     are in `Env/AddDeclProofs.lkEnvAddMutualPure_checked_inv`),
   - `inductDecl`: walks `lkTcAddInductiveSpec` → `Ψ ro addrs.addIndFn` via the modular inductive
     staging contract aligned 1:1 with `Env/InductiveCicBridge`: Phase 1 (`AddInduct`,
     `TrEnv'`-preserving) OR Phase 2 (`NestedInductReduction`, returning the equiconsistent
     auxiliary environment `auxEnv := red.auxDecl.addInduct env` WITHOUT demanding `TrEnv'` on
     restored nested types).
3. **Phase 2 Nested Inductive Corollaries & Multi-Declaration Fold from Empty `Spec.VEnv`**:
   - `lk_env_add_decl_tr_cic_sound_{bounded,unbounded}` (`TrEnv'`-preserving single-step),
   - `lk_env_add_decl_nested_sound_{bounded,unbounded}` (Phase 2 nested inductive soundness &
     `¬ HasType ... False` on `auxEnv`),
   - `lk_env_add_decl_seq_cic_sound_bounded` (`0` hyps beyond `std3`!) &
     `lk_env_add_decl_seq_cic_sound_unbounded` (parametric only in `OmegaInaccessible`) over
     `TrEnv'`-preserving declaration chains from empty `Spec.VEnv.empty`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.DeclCicBridge leaked forbidden imports: {bad.toList}"

/-! ## 1. Unified `<= std3` Policy, Honest Single-Step Outcomes, & Pure Heap Payloads -/

public section

/-- Exact `<= std3` declaration policy governing logical soundness (`WFStd3B` & `WFStd3StdHooks`):
- `axDecl av`: strictly safe (`av.isUnsafe = false`) AND canonical `std3` axiom (`propext`,
  `Quot.sound`, `Classical.choice` with exact canonical `(name, uvars, type)`),
- `defnDecl dv`: strictly safe (`dv.safety = .safeDef`) and non-hook name (`RespectsStdHooks`),
- `thmDecl tv`: non-hook name (`RespectsStdHooks`),
- `opaqueDecl ov`: safe (`ov.isUnsafe = false`) and non-hook name (conservatively embedded via
  `VDecl.defn` for `WFStd3`),
- `quotDecl`: `Eq` has canonical single constructor `Eq.refl` (`RespectsStdHooks .quot` is proved
  unconditionally!),
- `mutualDefnDecl vs`: safe/empty mutual definitions (`vs = []` or `first.safety = .safeDef`,
  unconditionally rejected by `lk_env_add_decl` with `rc = 13#32 ≠ 0#32`),
- `inductDecl lps np tys isU`: strictly safe (`isU = false`). -/
@[expose] def Std3DeclPolicy (env : Spec.VEnv) (lkenv : LkEnv) : LkDecl → Prop
  | .axDecl av =>
      av.isUnsafe = false ∧
      ∀ ty', TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' →
        (VDecl.ax (lkNameToVName av.toConstantVal.name)
          av.toConstantVal.levelParams.length ty').IsStd3Safe
  | .defnDecl dv =>
      dv.safety = .safeDef ∧
      ∀ ty' val', RespectsStdHooks (.defn (lkNameToVName dv.toConstantVal.name)
        dv.toConstantVal.levelParams.length ty' val')
  | .thmDecl tv =>
      ∀ ty' val', RespectsStdHooks (.thm (lkNameToVName tv.toConstantVal.name)
        tv.toConstantVal.levelParams.length ty' val')
  | .opaqueDecl ov =>
      ov.isUnsafe = false ∧
      ∀ ty' val', RespectsStdHooks (.defn (lkNameToVName ov.toConstantVal.name)
        ov.toConstantVal.levelParams.length ty' val')
  | .quotDecl =>
      ∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "Eq" "refl"]
  | .mutualDefnDecl vs =>
      match vs with
      | [] => True
      | first :: _ => first.safety = .safeDef
  | .inductDecl _ _ _ isU => isU = false

/-- Honest `TrEnvStd3`-preserving semantic outcome of a single `lk_env_add_decl`-accepted
declaration (unbounded `WFStd3StdHooks`): covers all 6 non-nested declaration kinds + Phase 1
(`nnested = 0`) direct/mutual inductives. -/
@[expose] def DeclAddOutcomeUnbounded (lkenv : LkEnv) (env : Spec.VEnv) (decl : LkDecl)
    (lkenv' : LkEnv) (env' : Spec.VEnv) : Prop :=
  WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧
  EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
  match decl with
  | .axDecl av => AddAxiom lkenv env av lkenv' env'
  | .defnDecl dv => AddDefn lkenv env dv lkenv' env'
  | .thmDecl tv => AddThm lkenv env tv lkenv' env'
  | .opaqueDecl ov =>
      ov.isUnsafe = false ∧ ov.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
        Spec.VEnv.AddDecl env (.defn (lkNameToVName ov.toConstantVal.name)
          ov.toConstantVal.levelParams.length ty' val') env'
  | .quotDecl => AddQuot lkenv env lkenv' env'
  | .mutualDefnDecl _ => False
  | .inductDecl lps np tys _ =>
      ∃ vd : VInductDecl,
        AddInduct lkenv env lps np tys false lkenv' env' ∧
        Spec.VEnv.AddDecl env (.induct vd) env'

/-- Bounded (`Sort 0 .. Sort 8`, `0` extra hyps beyond `std3`!) `TrEnv'`-preserving semantic
outcome of a single `lk_env_add_decl`-accepted declaration (all 6 non-nested kinds + Phase 1
direct/mutual inductives). -/
@[expose] def DeclAddOutcomeBounded (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv)
    (decl : LkDecl) (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) : Prop :=
  WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' lkenv' env' ∧
  EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
  match decl with
  | .axDecl av => AddAxiom lkenv env av lkenv' env'
  | .defnDecl dv => AddDefn lkenv env dv lkenv' env'
  | .thmDecl tv => AddThm lkenv env tv lkenv' env'
  | .opaqueDecl ov =>
      ov.isUnsafe = false ∧ ov.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
        AddDeclB (fun k => k ≤ 8) bud env (.defn (lkNameToVName ov.toConstantVal.name)
          ov.toConstantVal.levelParams.length ty' val') bud' env'
  | .quotDecl => AddQuot lkenv env lkenv' env'
  | .mutualDefnDecl _ => False
  | .inductDecl lps np tys _ =>
      ∃ vd : VInductDecl,
        AddInduct lkenv env lps np tys false lkenv' env' ∧
        AddDeclB (fun k => k ≤ 8) bud env (.induct vd) bud' env'

/-- Complete single-step semantic outcome of `lk_env_add_decl` (unbounded `WFStd3StdHooks`),
aligned 1:1 with `IndAddOutcomeUnbounded`:
- Either a `TrEnvStd3`-preserving declaration step (`DeclAddOutcomeUnbounded`), OR
- For Phase 2 nested inductives (`allowNested = true`), a `NestedInductReduction env` whose
  eliminated auxiliary mutual inductive environment `auxEnv := red.auxDecl.addInduct env` satisfies
  `WFStd3StdHooks auxEnv ∧ auxEnv.WFStd3 ∧ auxEnv.Closed ∧ env.LE auxEnv` WITHOUT demanding
  unsatisfiable `TrEnv'`/`EnvFreshAligned` between the restored runtime `LkEnv` (where
  `restore_nested` drops `_nested.<J>_k`) and `auxEnv`. -/
@[expose] def DeclAddFullOutcomeUnbounded (allowNested : Bool) (den : LkHeapDen)
    (envPtr : BitVec 64) (lkenv : LkEnv) (env : Spec.VEnv) (decl : LkDecl) (m' : Mem 64) : Prop :=
  (∃ (lkenv' : LkEnv) (env' : Spec.VEnv),
    den.denEnv m' envPtr lkenv' ∧ DeclAddOutcomeUnbounded lkenv env decl lkenv' env') ∨
  (allowNested = true ∧
    match decl with
    | .inductDecl _ _ _ _ =>
        ∃ (red : NestedInductReduction env) (auxEnv : Spec.VEnv),
          Spec.VEnv.AddDecl env (.induct red.auxDecl) auxEnv ∧
          WFStd3StdHooks auxEnv ∧ auxEnv.WFStd3 ∧ auxEnv.Closed ∧ env.LE auxEnv
    | _ => False)

/-- Complete bounded (`Sort 0 .. Sort 8`, `0` extra hyps beyond `std3`!) single-step semantic
outcome of `lk_env_add_decl`, aligned 1:1 with `IndAddOutcomeBounded`. -/
@[expose] def DeclAddFullOutcomeBounded (allowNested : Bool) (den : LkHeapDen)
    (envPtr : BitVec 64) (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (decl : LkDecl)
    (m' : Mem 64) : Prop :=
  (∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
    den.denEnv m' envPtr lkenv' ∧ DeclAddOutcomeBounded bud lkenv env decl bud' lkenv' env') ∨
  (allowNested = true ∧
    match decl with
    | .inductDecl _ _ _ _ =>
        ∃ (bud' : VBudget) (red : NestedInductReduction env) (auxEnv : Spec.VEnv),
          AddDeclB (fun k => k ≤ 8) bud env (.induct red.auxDecl) bud' auxEnv ∧
          WFStd3B (fun k => k ≤ 8) bud' auxEnv ∧ auxEnv.Closed ∧ env.LE auxEnv
    | _ => False)

/-- Pure heap-layout & modular inductive staging payload for a single compiled `lk_env_add_decl`
call (unbounded):
- `axDecl` / `defnDecl` / `thmDecl` / `opaqueDecl`: PURE C0 heap layout + `CValHeapFaithful` +
  `AddConstFaithful` — ZERO `HasType`, `IsDefEq`, or `WFStd3` assumptions!
- `quotDecl`: PURE `declPtr = 9#64` + `QuotHeapFaithful` — ZERO `Spec.VEnv` / `WFStd3` assumptions!
- `mutualDefnDecl`: PURE C0 list/safety-byte layout — ZERO `False` assumptions!
- `inductDecl`: PURE C0 tag + `ops` slot layout + explicit modular inductive staging contract on
  `Ψ ro addrs.addIndFn` (aligned 1:1 with `Env/InductiveCicBridge`). -/
@[expose] def AddDeclPayloadU (allowNested : Bool) (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (ro : RoState) (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr opsPtr : BitVec 64) (decl : LkDecl) (m : Mem 64) : Prop :=
  let Γb := lkFullLayer3Base Γext Ψ ro
  let S_st := cSpec Γb "lk_expr_check_structural" t2 [i32]
  match decl with
  | .axDecl av =>
      isTaggedScalar declPtr = false ∧
      (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 0#8) ∧
      (∀ v Rv cv Rcv iu Riu,
        (cell64 (declPtr + 8#64) v ⋆ Rv) m →
        (cell64 (v + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3)) cv ⋆ Rcv) m →
        (cell (t := i8) (v + 16#64) iu ⋆ Riu) m →
        (av.isUnsafe = false → iu = 0#8) ∧
        CValHeapFaithful den addrs S_st rt pool envPtr cv opsPtr env lkenv av.toConstantVal) ∧
      AddConstFaithful den rt pool envPtr declPtr lkenv (.axInfo av) ∧
      CleanUpdFaithful den (cSpec Γb "lk_env_update_clean_single" t4 [i32]) rt pool envPtr declPtr
  | .defnDecl dv =>
      isTaggedScalar declPtr = false ∧
      (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 1#8) ∧
      (∀ v Rv cv Rcv val Rval saf Rsaf,
        (cell64 (declPtr + 8#64) v ⋆ Rv) m →
        (cell64 (v + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3)) cv ⋆ Rcv) m →
        (cell64 (v + 16#64) val ⋆ Rval) m →
        (cell (t := i8) (v + 40#64) saf ⋆ Rsaf) m →
        (dv.safety = .safeDef → saf = 1#8) ∧
        den.denExpr m val dv.value ∧
        CValHeapFaithful den addrs S_st rt pool envPtr cv opsPtr env lkenv dv.toConstantVal) ∧
      AddConstFaithful den rt pool envPtr declPtr lkenv (.defnInfo dv) ∧
      CleanUpdFaithful den (cSpec Γb "lk_env_update_clean_single" t4 [i32]) rt pool envPtr declPtr
  | .thmDecl tv =>
      isTaggedScalar declPtr = false ∧
      (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 2#8) ∧
      (∀ v Rv cv Rcv ty Rty val Rval,
        (cell64 (declPtr + 8#64) v ⋆ Rv) m →
        (cell64 (v + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3)) cv ⋆ Rcv) m →
        (cell64 (cv + 24#64) ty ⋆ Rty) m →
        (cell64 (v + 16#64) val ⋆ Rval) m →
        den.denExpr m ty tv.toConstantVal.type ∧
        den.denExpr m val tv.value ∧
        CValHeapFaithful den addrs S_st rt pool envPtr cv opsPtr env lkenv tv.toConstantVal) ∧
      AddConstFaithful den rt pool envPtr declPtr lkenv (.thmInfo tv) ∧
      CleanUpdFaithful den (cSpec Γb "lk_env_update_clean_single" t4 [i32]) rt pool envPtr declPtr
  | .opaqueDecl ov =>
      isTaggedScalar declPtr = false ∧
      (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 3#8) ∧
      (∀ v Rv cv Rcv val Rval,
        (cell64 (declPtr + 8#64) v ⋆ Rv) m →
        (cell64 (v + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3)) cv ⋆ Rcv) m →
        (cell64 (v + 16#64) val ⋆ Rval) m →
        den.denExpr m val ov.value ∧
        CValHeapFaithful den addrs S_st rt pool envPtr cv opsPtr env lkenv ov.toConstantVal) ∧
      AddConstFaithful den rt pool envPtr declPtr lkenv (.opaqueInfo ov) ∧
      CleanUpdFaithful den (cSpec Γb "lk_env_update_clean_single" t4 [i32]) rt pool envPtr declPtr
  | .quotDecl =>
      declPtr = 9#64 ∧
      QuotHeapFaithful den (cSpec Γb "lk_expr_eqv" t4 [i32])
        (cSpec Γb "lk_env_add_const" t4 [i32]) (cSpec Γb "lk_env_find_rt" t4 t1)
        rt pool envPtr lkenv
  | .mutualDefnDecl vs =>
      isTaggedScalar declPtr = false ∧
      (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 5#8) ∧
      match vs with
      | [] =>
          ∀ vsP R0, (cell64 (declPtr + 8#64) vsP ⋆ R0) m →
            vsP = 0#64 ∨ isTaggedScalar vsP = true
      | first :: _ =>
          ∀ vsP R0 hd R1 saf R2,
            (cell64 (declPtr + 8#64) vsP ⋆ R0) m →
            (cell64 (vsP + 8#64) hd ⋆ R1) m →
            (cell (t := i8) (hd + 40#64) saf ⋆ R2) m →
            first.safety = .safeDef → saf.setWidth 32 = 1#32
  | .inductDecl lps np tys isU =>
      isTaggedScalar declPtr = false ∧
      (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 6#8) ∧
      (∀ indFn Ri, (cell64 (opsPtr + 32#64) indFn ⋆ Ri) m → indFn = addrs.addIndFn) ∧
      (∀ tcCtx oldE R1,
        (cell64 (opsPtr + 40#64) tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) oldE ⋆ R1) m →
        tcCtx = addrs.tcCtx) ∧
      (∀ (mR mw : Mem 64) (oldE : BitVec 32),
        (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m →
        (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw →
        den.denEnv mw envPtr lkenv) ∧
      ∀ {mw : Mem 64} {Q : Post [i32]},
        den.denEnv mw envPtr lkenv → isU = false →
        Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
          (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q
          (fun _ _ _ _ => False) →
        Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
          (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
          (fun (rc, ()) m1 =>
            Q (rc, ()) m1 ∧
            (rc = 0#32 → (∃ R2, (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ R2) m1) →
              (∃ (lkenv' : LkEnv) (vd : VInductDecl),
                den.denEnv m1 envPtr lkenv' ∧
                AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
                AddInductDomainClosed lkenv lkenv' tys ∧
                Spec.VEnv.AddDecl env (.induct vd) (vd.addInduct env) ∧
                RespectsStdHooks (.induct vd)) ∨
              (allowNested = true ∧
                ∃ red : NestedInductReduction env,
                  RespectsStdHooks (.induct red.auxDecl))))
          (fun _ _ _ _ => False)

/-- Bounded (`Sort 0 .. Sort 8`) counterpart of `AddDeclPayloadU`: identical pure heap-layout
contracts on all 6 non-inductive variants, with `InductWFB (fun k => k ≤ 8)` in the modular
inductive staging branch. -/
@[expose] def AddDeclPayloadB (allowNested : Bool) (bud : VBudget) (Γext : Env)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (den : LkHeapDen) (addrs : LkTcCallbackAddrs)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (decl : LkDecl) (m : Mem 64) : Prop :=
  match decl with
  | .inductDecl lps np tys isU =>
      isTaggedScalar declPtr = false ∧
      (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 6#8) ∧
      (∀ indFn Ri, (cell64 (opsPtr + 32#64) indFn ⋆ Ri) m → indFn = addrs.addIndFn) ∧
      (∀ tcCtx oldE R1,
        (cell64 (opsPtr + 40#64) tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) oldE ⋆ R1) m →
        tcCtx = addrs.tcCtx) ∧
      (∀ (mR mw : Mem 64) (oldE : BitVec 32),
        (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m →
        (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw →
        den.denEnv mw envPtr lkenv) ∧
      ∀ {mw : Mem 64} {Q : Post [i32]},
        den.denEnv mw envPtr lkenv → isU = false →
        Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
          (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q
          (fun _ _ _ _ => False) →
        Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
          (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
          (fun (rc, ()) m1 =>
            Q (rc, ()) m1 ∧
            (rc = 0#32 → (∃ R2, (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ R2) m1) →
              (∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
                den.denEnv m1 envPtr lkenv' ∧
                AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
                AddInductDomainClosed lkenv lkenv' tys ∧
                InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
                RespectsStdHooks (.induct vd)) ∨
              (allowNested = true ∧
                ∃ (red : NestedInductReduction env) (okInd : List Nat → Prop),
                  InductWFB (fun k => k ≤ 8) bud env red.auxDecl okInd ∧
                  RespectsStdHooks (.induct red.auxDecl))))
          (fun _ _ _ _ => False)
  | d => AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr d m

/-- Complete per-step contract for compiled `lk_env_add_decl` (unbounded): pairs LIVE
`TcSoundOps` (genuinely consumed by `lkLeanCheckConstantValSpec_cic_sound`, `is_prop_sound`, and
`lkLeanCheckValHasTypeSpec_cic_sound`) with `AddDeclPayloadU`. ZERO black-box `HasType`/`IsDefEq`/
`WFStd3`/`False` assumptions! -/
structure AddDeclStepFaithful (allowNested : Bool) (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (ro : RoState) (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr opsPtr : BitVec 64) (decl : LkDecl) (m : Mem 64) : Prop where
  tc_sound : TcSoundOps den addrs (Ψ ro) env lkenv envPtr
  payload  : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
    opsPtr decl m

/-- Bounded (`Sort 0 .. Sort 8`, `0` hyps beyond `std3`!) counterpart of `AddDeclStepFaithful`
carrying LIVE `TcSoundOpsB (fun k => k ≤ 8) bud`. -/
structure AddDeclStepFaithfulB (allowNested : Bool) (bud : VBudget) (Γext : Env)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (den : LkHeapDen) (addrs : LkTcCallbackAddrs)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (decl : LkDecl) (m : Mem 64) : Prop where
  tc_sound_b : ∃ okVal, TcSoundOpsB (fun k => k ≤ 8) bud okVal den addrs (Ψ ro) env lkenv envPtr
  payload_b  : AddDeclPayloadB allowNested bud Γext Ψ ro den addrs env lkenv rt pool envPtr
    declPtr opsPtr decl m

end

/-! ## 2. Per-Kind Compiled CPS-Spec Walkers (`ax`, `defn`, `thm`, `opaque`, `quot`, `mutual`,
`induct`) -/

private theorem cSpec_mono_cic {Γ : Env} {f : Sym} {as bs : List Ty} :
    SpecMono (cSpec Γ f as bs) :=
  fun _ _ _ _ _ _ ⟨Q', h', hq'⟩ hi => ⟨Q', h', fun r m' hx => hi r m' (hq' r m' hx)⟩

private theorem addStoreConst_cic_walk {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : LkHeapDen} {rt pool envPtr declPtr : BitVec 64} {lkenv : LkEnv} {ci : LkConstInfo}
    {m1 : Mem 64} {Q2 Q2' : Post [.bool, i32]}
    (hAddF : AddConstFaithful den rt pool envPtr declPtr lkenv ci)
    (hUpdF : CleanUpdFaithful den
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      rt pool envPtr declPtr)
    (hEnv1 : den.denEnv m1 envPtr lkenv) (hFresh : lkenv.find? ci.name = none)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ lkenv' m', den.denEnv m' envPtr lkenv' → lkenv.addConst ci = some lkenv' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkEnvStoreConstSpec
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      (rt, pool, envPtr, declPtr, 1#32, ()) m1 Q2 (fun _ _ _ _ => False)) :
    lkEnvStoreConstSpec
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      (rt, pool, envPtr, declPtr, 1#32, ()) m1 Q2' (fun _ _ _ _ => False) := by
  dsimp only [lkEnvStoreConstSpec, lkCps, cSpec, InductiveNestedWp2.cCall] at hSpec ⊢
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hSpec ⊢
  rcases hSpec with ⟨Qb, hAdd, hQb⟩
  obtain ⟨Q3, hIns, hQ3⟩ := lkFullLayer3Base_unwrap_add_const hAdd
  refine ⟨_, lkFullLayer3Base_enter_add_const (hAddF hEnv1 hFresh hIns), ?_⟩
  rintro ⟨rc, ⟨⟩⟩ m2 ⟨hq3, hres⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]
    exact hErr (lkQuotErrOfEnvRc rc) m2 (lkQuotErrOfEnvRc_ne_zero hrc)
      (by simpa only [ite_eq_left hrc] using hQb (rc, ()) m2 (hQ3 (rc, ()) m2 hq3))
  · have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    obtain ⟨lkenv', hDen', hAddLk⟩ := hres rfl
    have hUpd0 : cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]
        (rt, pool, envPtr, declPtr, ()) m2 (fun _ m3 => Q2 (true, 0#32, ()) m3)
        (fun _ _ _ _ => False) := by
      simpa only [cSpec, InductiveNestedWp2.cCall,
        ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
        ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        using hQb (0#32, ()) m2 (hQ3 (0#32, ()) m2 hq3)
    exact cSpec_mono_cic _ _ _ _ _ (fun _ _ _ _ => False) (hUpdF hDen' hUpd0)
      fun _ m3 ⟨hq2, hDen3⟩ => hOk lkenv' m3 hDen3 hAddLk hq2

private theorem addDecl_ax_cic_u {allowNested : Bool} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {av : LkAxiomVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]}
    (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.axDecl av))
    (htc : TcSoundOps den addrs (Ψ ro) env lkenv envPtr)
    (hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.axDecl av) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ lkenv' env' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeUnbounded lkenv env (.axDecl av) lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddAxiomSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddAxiomSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hsafeFlag, hStd3Ax⟩ := hpol
  obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddAxiomSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
    lkScalarU8GetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (0#8 : BitVec 8).setWidth 32 ≠ 0#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr1 ⊢
  rcases hbr1 with ⟨cv, Rcv, hmcv, iu, Riu, hmiu, hCv⟩
  obtain ⟨hiu0, hfh⟩ := hfields v Rv cv Rcv iu Riu hmv hmcv hmiu
  refine ⟨cv, Rcv, hmcv, iu, Riu, hmiu, ?_⟩
  rw [hiu0 hsafeFlag, ite_eq_right (by decide : ¬ (0#8 : BitVec 8).setWidth 32 ≠ 0#32)] at hCv ⊢
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_cic_sound cSpec_mono_cic htc hfh hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_cic
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hEnv1, _, ty', u, htrTy, hHasTy, hTyWf⟩ := hres1 rfl
  refine addStoreConst_cic_walk hAddF hUpdF hEnv1 hFresh hErr
    (fun lkenv' m2 hDen' hadd hq2 => ?_) h1
  have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hFresh
  let env' := env.addConstRaw (lkNameToVName av.toConstantVal.name)
    ⟨av.toConstantVal.levelParams.length, ty'⟩
  have hvd : Spec.VEnv.AddDecl env
      (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty') env' :=
    .ax hFreshV hHasTy hTyWf
  have hSafe3 := hStd3Ax ty' htrTy
  have hsh' : WFStd3StdHooks env' :=
    .decl hhooks hSafe3 (isStd3Safe_ax_respectsStdHooks hSafe3) hvd
  have hle : env.LE env' := hvd.le
  have htr' : TrEnv' lkenv' env' :=
    trEnv'_addConst_cic htr.toTrEnv' hsh'.toWFStd3.toWF hle hadd hnd htrTy
      ⟨u, hHasTy.mono_env hle⟩
      (by simp [env', Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
  exact hOk lkenv' env' m2 hDen' ⟨hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩,
    envFreshAligned_addConstRaw hal hadd, hle, hsafeFlag, hnd, hadd, ty', htrTy, hvd⟩ hq2

private theorem addDecl_ax_cic_b {allowNested : Bool} {bud : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {av : LkAxiomVal} {m : Mem 64} {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv (.axDecl av))
    (htc : TcSoundOpsB (fun k => k ≤ 8) bud okVal den addrs (Ψ ro) env lkenv envPtr)
    (hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.axDecl av) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ bud' lkenv' env' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeBounded bud lkenv env (.axDecl av) bud' lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddAxiomSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddAxiomSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hsafeFlag, hStd3Ax⟩ := hpol
  obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddAxiomSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
    lkScalarU8GetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (0#8 : BitVec 8).setWidth 32 ≠ 0#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr1 ⊢
  rcases hbr1 with ⟨cv, Rcv, hmcv, iu, Riu, hmiu, hCv⟩
  obtain ⟨hiu0, hfh⟩ := hfields v Rv cv Rcv iu Riu hmv hmcv hmiu
  refine ⟨cv, Rcv, hmcv, iu, Riu, hmiu, ?_⟩
  rw [hiu0 hsafeFlag, ite_eq_right (by decide : ¬ (0#8 : BitVec 8).setWidth 32 ≠ 0#32)] at hCv ⊢
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_cic_sound_bounded cSpec_mono_cic okVal htc hfh hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_cic
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hEnv1, _, ty', u, htrTy, hHasTy, hTyWf, hTyUses⟩ := hres1 rfl
  refine addStoreConst_cic_walk hAddF hUpdF hEnv1 hFresh hErr
    (fun lkenv' m2 hDen' hadd hq2 => ?_) h1
  have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hFresh
  let env' := env.addConstRaw (lkNameToVName av.toConstantVal.name)
    ⟨av.toConstantVal.levelParams.length, ty'⟩
  have hvd : Spec.VEnv.AddDecl env
      (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty') env' :=
    .ax hFreshV hHasTy hTyWf
  have hstepB := addDeclB_ax8 (bud := bud) hFreshV (hStd3Ax ty' htrTy) hTyUses
  have hle : env.LE env' := hvd.le
  have htr' : TrEnv' lkenv' env' :=
    trEnv'_addConst_cic htr (.decl htr.env_wf hvd) hle hadd hnd htrTy
      ⟨u, hHasTy.mono_env hle⟩
      (by simp [env', Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
  exact hOk (budAx8 bud (lkNameToVName av.toConstantVal.name)) lkenv' env' m2 hDen'
    ⟨.decl hwfB hstepB, htr', envFreshAligned_addConstRaw hal hadd, hle,
     hsafeFlag, hnd, hadd, ty', htrTy, hvd⟩ hq2

private theorem addDecl_defn_cic_u {allowNested : Bool} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {dv : LkDefinitionVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]}
    (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.defnDecl dv))
    (htc : TcSoundOps den addrs (Ψ ro) env lkenv envPtr)
    (hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.defnDecl dv) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ lkenv' env' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeUnbounded lkenv env (.defnDecl dv) lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddDefnSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddDefnSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hsafeDef, hHooksDef⟩ := hpol
  obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddDefnSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
    lkScalarU8GetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (1#8 : BitVec 8).setWidth 32 ≠ 1#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, cv, Rcv, hmcv, val, Rval, hmval, saf, Rsaf, hmsaf, hCv⟩
  obtain ⟨hsaf1, hVal0, hfh⟩ := hfields v Rv cv Rcv val Rval saf Rsaf hmv hmcv hmval hmsaf
  refine ⟨v, Rv, hmv, cv, Rcv, hmcv, val, Rval, hmval, saf, Rsaf, hmsaf, ?_⟩
  rw [hsaf1 hsafeDef, ite_eq_right (by decide : ¬ (1#8 : BitVec 8).setWidth 32 = 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hCv ⊢
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_cic_sound cSpec_mono_cic htc hfh hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_cic
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hEnv1, hExpr1Fn, ty', u, htrTy, hHasTy, hTyWf⟩ := hres1 rfl
  have hVal' := lkLeanCheckValHasTypeSpec_cic_sound cSpec_mono_cic htc hfh hnd htrTy hHasTy
    hEnv1 (hExpr1Fn val dv.value hVal0) h1
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_cic _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m2 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, val', htrVal, hHasVal, hValWf⟩ := hres2 rfl
  refine addStoreConst_cic_walk hAddF hUpdF hEnv2 hFresh hErr
    (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName dv.toConstantVal.name) = none := hal _ hFresh
  let df : VDefEq := ⟨dv.toConstantVal.levelParams.length,
    .const (lkNameToVName dv.toConstantVal.name)
      (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩
  let env' := (env.addConstRaw (lkNameToVName dv.toConstantVal.name)
    ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq df
  have hvd : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      env' := .defn hFreshV hHasTy hHasVal hTyWf hValWf
  have hsh' : WFStd3StdHooks env' :=
    .decl (d := .defn _ _ _ _) hhooks trivial (hHooksDef ty' val') hvd
  have hle : env.LE env' := hvd.le
  have hpres := (lkEnv_addConst_props hadd).2.2.2.2.1
  have htr' : TrEnv' lkenv' env' :=
    trEnv'_addConst_cic htr.toTrEnv' hsh'.toWFStd3.toWF hle hadd hnd htrTy
      ⟨u, hHasTy.mono_env hle⟩
      (by simp [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
        LkConstInfo.toConstantVal])
      (fun dv0 hci _ => by
        cases hci; refine ⟨val', trExprS_mono_env hle hpres htrVal, ?_⟩
        have hEx := Spec.VEnv.IsDefEq.extra (env := env')
          (U := dv.toConstantVal.levelParams.length) (Γ := []) (df := df)
          (ls := VLevel.params dv.toConstantVal.levelParams.length)
          (Or.inr rfl) (VLevel.params_length _) (VLevel.params_wf _)
        have hCId : (VExpr.const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length)).instL
            (VLevel.params dv.toConstantVal.levelParams.length) =
            .const (lkNameToVName dv.toConstantVal.name)
              (VLevel.params dv.toConstantVal.levelParams.length) :=
          VExpr.instL_id (VLevel.params_wf _)
        simpa only [df, hCId, VExpr.instL_id hValWf.1, VExpr.instL_id hTyWf.1] using hEx)
  exact hOk lkenv' env' m3 hDen' ⟨hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩,
    envFreshAligned_addDefn hal hadd, hle, hsafeDef, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩ hq3

private theorem addDecl_defn_cic_b {allowNested : Bool} {bud : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {dv : LkDefinitionVal} {m : Mem 64} {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv (.defnDecl dv))
    (htc : TcSoundOpsB (fun k => k ≤ 8) bud okVal den addrs (Ψ ro) env lkenv envPtr)
    (hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.defnDecl dv) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ bud' lkenv' env' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeBounded bud lkenv env (.defnDecl dv) bud' lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddDefnSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddDefnSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hsafeDef, hHooksDef⟩ := hpol
  obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddDefnSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
    lkScalarU8GetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (1#8 : BitVec 8).setWidth 32 ≠ 1#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, cv, Rcv, hmcv, val, Rval, hmval, saf, Rsaf, hmsaf, hCv⟩
  obtain ⟨hsaf1, hVal0, hfh⟩ := hfields v Rv cv Rcv val Rval saf Rsaf hmv hmcv hmval hmsaf
  refine ⟨v, Rv, hmv, cv, Rcv, hmcv, val, Rval, hmval, saf, Rsaf, hmsaf, ?_⟩
  rw [hsaf1 hsafeDef, ite_eq_right (by decide : ¬ (1#8 : BitVec 8).setWidth 32 = 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hCv ⊢
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_cic_sound_bounded cSpec_mono_cic okVal htc hfh hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_cic
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hEnv1, hExpr1Fn, ty', u, htrTy, hHasTy, hTyWf, hTyUses⟩ := hres1 rfl
  have hVal' := lkLeanCheckValHasTypeSpec_cic_sound_bounded cSpec_mono_cic okVal htc hfh hnd htrTy
    hHasTy hEnv1 (hExpr1Fn val dv.value hVal0) h1
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_cic _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m2 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, val', htrVal, hHasVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine addStoreConst_cic_walk hAddF hUpdF hEnv2 hFresh hErr
    (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName dv.toConstantVal.name) = none := hal _ hFresh
  let nm := lkNameToVName dv.toConstantVal.name
  let uv := dv.toConstantVal.levelParams.length
  let df : VDefEq := ⟨uv, .const nm (VLevel.params uv), val', ty'⟩
  let env' := (env.addConstRaw nm ⟨uv, ty'⟩).addDefEq df
  have hvd : Spec.VEnv.AddDecl env (.defn nm uv ty' val') env' :=
    .defn hFreshV hHasTy hHasVal hTyWf hValWf
  let bud' := budDefn8 bud nm uv ty' val' okVal
  have hstepB : AddDeclB (fun k => k ≤ 8) bud env (.defn nm uv ty' val') bud' env' :=
    .defn hFreshV (hHooksDef ty' val') hTyWf hValWf hTyUses hValUses
      (fun c us hne hok => by dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right hne] at hok)
      (fun d us hne hok => by dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right hne] at hok)
      (fun us hlen hok => by
        apply hValB us hlen
        rcases hok with hc | hd
        · dsimp only [bud', budDefn8] at hc; rwa [ite_eq_left rfl] at hc
        · dsimp only [bud', budDefn8] at hd; rwa [ite_eq_left rfl] at hd)
  have hle : env.LE env' := hvd.le
  have hpres := (lkEnv_addConst_props hadd).2.2.2.2.1
  have htr' : TrEnv' lkenv' env' :=
    trEnv'_addConst_cic htr (.decl htr.env_wf hvd) hle hadd hnd htrTy ⟨u, hHasTy.mono_env hle⟩
      (by simp [env', nm, uv, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
        LkConstInfo.toConstantVal])
      (fun dv0 hci _ => by
        cases hci; refine ⟨val', trExprS_mono_env hle hpres htrVal, ?_⟩
        have hEx := Spec.VEnv.IsDefEq.extra (env := env') (U := uv) (Γ := []) (df := df)
          (ls := VLevel.params uv) (Or.inr rfl) (VLevel.params_length _) (VLevel.params_wf _)
        have hCId : (VExpr.const nm (VLevel.params uv)).instL (VLevel.params uv) =
            .const nm (VLevel.params uv) := VExpr.instL_id (VLevel.params_wf _)
        simpa only [df, nm, uv, hCId, VExpr.instL_id hValWf.1, VExpr.instL_id hTyWf.1] using hEx)
  exact hOk bud' lkenv' env' m3 hDen' ⟨.decl hwfB hstepB, htr', envFreshAligned_addDefn hal hadd,
    hle, hsafeDef, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩ hq3

private theorem addDecl_thm_cic_u {allowNested : Bool} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {tv : LkTheoremVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]}
    (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.thmDecl tv))
    (htc : TcSoundOps den addrs (Ψ ro) env lkenv envPtr)
    (hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.thmDecl tv) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ lkenv' env' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeUnbounded lkenv env (.thmDecl tv) lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddThmSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddThmSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddThmSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (2#8 : BitVec 8).setWidth 32 ≠ 2#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr1 ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hbr1 ⊢; exact hErr 13#32 m (by decide) hbr1
  rw [ite_eq_right hops] at hbr1 ⊢
  rcases hbr1 with ⟨ipFn, Rip, hmip, hbr2⟩; refine ⟨ipFn, Rip, hmip, ?_⟩
  by_cases hip : ipFn = 0#64
  · rw [ite_eq_left hip] at hbr2 ⊢; exact hErr 13#32 m (by decide) hbr2
  rw [ite_eq_right hip] at hbr2 ⊢
  rcases hbr2 with ⟨cv, Rcv, hmcv, ty, Rty, hmty, val, Rval, hmval, hCv⟩
  obtain ⟨hTy0, hVal0, hfh⟩ := hfields v Rv cv Rcv ty Rty val Rval hmv hmcv hmty hmval
  refine ⟨cv, Rcv, hmcv, ty, Rty, hmty, val, Rval, hmval, ?_⟩
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_cic_sound cSpec_mono_cic htc hfh hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_cic
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hEnv1, hExpr1Fn, ty', _, htrTy, _, hTyWf⟩ := hres1 rfl
  have hTy1 := hExpr1Fn ty tv.toConstantVal.type hTy0
  have hVal1 := hExpr1Fn val tv.value hVal0
  dsimp only [lkExpBoolCps, lkTcIsPropSpec, lkCps] at h1 ⊢
  rcases h1 with ⟨pFn, tcP, oeP, RP, hmP, hkP⟩
  obtain ⟨hpFns, rfl⟩ := ops_slot_fn_ctx hfh hEnv1 hmP
  have rflPFn : pFn = addrs.isPropFn := hpFns.2.2.1 rfl; subst rflPFn
  obtain ⟨mRP, mOP, hmPT, hmOP, hFrameP⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hmP)
  refine ⟨addrs.isPropFn, addrs.tcCtx, oeP, Eq mRP, by simpa only [sep_assoc] using hmPT,
    fun mwP hmwP => ?_⟩
  obtain ⟨hmwPR, hmwPO⟩ := hFrameP mwP (by simpa only [sep_assoc] using hmwP)
  obtain ⟨hEnvW, hExprW, _, _⟩ := hfh.err_zero_stable hEnv1 hmOP hmwPO
  have hCallP := htc.is_prop_sound hEnvW (hExprW ty tv.toConstantVal.type hTy1) htrTy
    (hkP mwP (by simpa only [sep_assoc] using hmwPR))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCallP
    fun ⟨rP, ⟨⟩⟩ m2 ⟨⟨eP, ReP, hmeP, hbrP⟩, hSP⟩ => ?_
  refine ⟨eP, ReP, hmeP, ?_⟩
  by_cases heP : eP ≠ 0#32
  · rw [ite_eq_left heP] at hbrP ⊢; exact hErr eP m2 heP hbrP
  rw [ite_eq_right heP] at hbrP ⊢
  have heP0 : eP = 0#32 := Classical.not_not.mp heP; subst heP0
  by_cases hrP : rP = 0#32
  · subst hrP
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
    exact hErr 12#32 m2 (by decide) hbrP
  simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
  obtain ⟨hPropTy, hEnv2, hExpr2Fn⟩ := hSP ⟨ReP, hmeP⟩ hrP
  have hVal' := lkLeanCheckValHasTypeSpec_cic_sound cSpec_mono_cic htc hfh hnd htrTy hPropTy
    hEnv2 (hExpr2Fn val tv.value (hExprW val tv.value hVal1)) hbrP
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_cic _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m3 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m3 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv3, val', htrVal, hHasVal, hValWf⟩ := hres2 rfl
  refine addStoreConst_cic_walk hAddF hUpdF hEnv3 hFresh hErr
    (fun lkenv' m4 hDen' hadd hq4 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
  let env' := env.addConstRaw (lkNameToVName tv.toConstantVal.name)
    ⟨tv.toConstantVal.levelParams.length, ty'⟩
  have hvd : Spec.VEnv.AddDecl env
      (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val')
      env' := .thm hFreshV hPropTy hHasVal hTyWf hValWf
  have hsh' : WFStd3StdHooks env' := .decl (d := .thm _ _ _ _) hhooks trivial (hpol ty' val') hvd
  have hle : env.LE env' := hvd.le
  have htr' : TrEnv' lkenv' env' :=
    trEnv'_addConst_cic htr.toTrEnv' hsh'.toWFStd3.toWF hle hadd hnd htrTy
      ⟨.zero, hPropTy.mono_env hle⟩
      (by simp [env', Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
  exact hOk lkenv' env' m4 hDen' ⟨hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩,
    envFreshAligned_addConstRaw hal hadd, hle, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩ hq4

private theorem addDecl_thm_cic_b {allowNested : Bool} {bud : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {tv : LkTheoremVal} {m : Mem 64} {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv (.thmDecl tv))
    (htc : TcSoundOpsB (fun k => k ≤ 8) bud okVal den addrs (Ψ ro) env lkenv envPtr)
    (hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.thmDecl tv) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ bud' lkenv' env' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeBounded bud lkenv env (.thmDecl tv) bud' lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddThmSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddThmSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddThmSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (2#8 : BitVec 8).setWidth 32 ≠ 2#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr1 ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hbr1 ⊢; exact hErr 13#32 m (by decide) hbr1
  rw [ite_eq_right hops] at hbr1 ⊢
  rcases hbr1 with ⟨ipFn, Rip, hmip, hbr2⟩; refine ⟨ipFn, Rip, hmip, ?_⟩
  by_cases hip : ipFn = 0#64
  · rw [ite_eq_left hip] at hbr2 ⊢; exact hErr 13#32 m (by decide) hbr2
  rw [ite_eq_right hip] at hbr2 ⊢
  rcases hbr2 with ⟨cv, Rcv, hmcv, ty, Rty, hmty, val, Rval, hmval, hCv⟩
  obtain ⟨hTy0, hVal0, hfh⟩ := hfields v Rv cv Rcv ty Rty val Rval hmv hmcv hmty hmval
  refine ⟨cv, Rcv, hmcv, ty, Rty, hmty, val, Rval, hmval, ?_⟩
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_cic_sound_bounded cSpec_mono_cic okVal htc hfh hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_cic
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hEnv1, hExpr1Fn, ty', _, htrTy, _, hTyWf, hTyUses⟩ := hres1 rfl
  have hTy1 := hExpr1Fn ty tv.toConstantVal.type hTy0
  have hVal1 := hExpr1Fn val tv.value hVal0
  dsimp only [lkExpBoolCps, lkTcIsPropSpec, lkCps] at h1 ⊢
  rcases h1 with ⟨pFn, tcP, oeP, RP, hmP, hkP⟩
  obtain ⟨hpFns, rfl⟩ := ops_slot_fn_ctx hfh hEnv1 hmP
  have rflPFn : pFn = addrs.isPropFn := hpFns.2.2.1 rfl; subst rflPFn
  obtain ⟨mRP, mOP, hmPT, hmOP, hFrameP⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hmP)
  refine ⟨addrs.isPropFn, addrs.tcCtx, oeP, Eq mRP, by simpa only [sep_assoc] using hmPT,
    fun mwP hmwP => ?_⟩
  obtain ⟨hmwPR, hmwPO⟩ := hFrameP mwP (by simpa only [sep_assoc] using hmwP)
  obtain ⟨hEnvW, hExprW, _, _⟩ := hfh.err_zero_stable hEnv1 hmOP hmwPO
  have hCallP := htc.is_prop_sound hEnvW (hExprW ty tv.toConstantVal.type hTy1) htrTy
    (hkP mwP (by simpa only [sep_assoc] using hmwPR))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCallP
    fun ⟨rP, ⟨⟩⟩ m2 ⟨⟨eP, ReP, hmeP, hbrP⟩, hSP⟩ => ?_
  refine ⟨eP, ReP, hmeP, ?_⟩
  by_cases heP : eP ≠ 0#32
  · rw [ite_eq_left heP] at hbrP ⊢; exact hErr eP m2 heP hbrP
  rw [ite_eq_right heP] at hbrP ⊢
  have heP0 : eP = 0#32 := Classical.not_not.mp heP; subst heP0
  by_cases hrP : rP = 0#32
  · subst hrP
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
    exact hErr 12#32 m2 (by decide) hbrP
  simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
  obtain ⟨hPropTy, hEnv2, hExpr2Fn⟩ := hSP ⟨ReP, hmeP⟩ hrP
  have hVal' := lkLeanCheckValHasTypeSpec_cic_sound_bounded cSpec_mono_cic okVal htc hfh hnd htrTy
    hPropTy hEnv2 (hExpr2Fn val tv.value (hExprW val tv.value hVal1)) hbrP
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_cic _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m3 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m3 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv3, val', htrVal, hHasVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine addStoreConst_cic_walk hAddF hUpdF hEnv3 hFresh hErr
    (fun lkenv' m4 hDen' hadd hq4 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
  let nm := lkNameToVName tv.toConstantVal.name
  let uv := tv.toConstantVal.levelParams.length
  let env' := env.addConstRaw nm ⟨uv, ty'⟩
  have hvd : Spec.VEnv.AddDecl env (.thm nm uv ty' val') env' :=
    .thm hFreshV hPropTy hHasVal hTyWf hValWf
  let bud' := budThm8 bud nm okVal
  have hstepB : AddDeclB (fun k => k ≤ 8) bud env (.thm nm uv ty' val') bud' env' :=
    .thm hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses
      (fun c us hne hok => by dsimp only [bud', budThm8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h)
      (fun us hlen hok => by
        dsimp only [bud', budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hValB us hlen hok)
  have hle : env.LE env' := hvd.le
  have htr' : TrEnv' lkenv' env' :=
    trEnv'_addConst_cic htr (.decl htr.env_wf hvd) hle hadd hnd htrTy ⟨.zero, hPropTy.mono_env hle⟩
      (by simp [env', nm, uv, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
  exact hOk bud' lkenv' env' m4 hDen'
    ⟨.decl hwfB hstepB, htr', envFreshAligned_addConstRaw hal hadd,
    hle, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩ hq4

private theorem addDecl_opaque_cic_u {allowNested : Bool} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {ov : LkOpaqueVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]}
    (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.opaqueDecl ov))
    (htc : TcSoundOps den addrs (Ψ ro) env lkenv envPtr)
    (hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.opaqueDecl ov) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ lkenv' env' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeUnbounded lkenv env (.opaqueDecl ov) lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddOpaqueSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddOpaqueSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hsafeOp, hHooksOp⟩ := hpol
  obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddOpaqueSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (3#8 : BitVec 8).setWidth 32 ≠ 3#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr1 ⊢
  rcases hbr1 with ⟨cv, Rcv, hmcv, val, Rval, hmval, hCv⟩
  obtain ⟨hVal0, hfh⟩ := hfields v Rv cv Rcv val Rval hmv hmcv hmval
  refine ⟨cv, Rcv, hmcv, val, Rval, hmval, ?_⟩
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_cic_sound cSpec_mono_cic htc hfh hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_cic
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hEnv1, hExpr1Fn, ty', u, htrTy, hHasTy, hTyWf⟩ := hres1 rfl
  have hVal' := lkLeanCheckValHasTypeSpec_cic_sound cSpec_mono_cic htc hfh hnd htrTy hHasTy
    hEnv1 (hExpr1Fn val ov.value hVal0) h1
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_cic _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m2 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, val', htrVal, hHasVal, hValWf⟩ := hres2 rfl
  refine addStoreConst_cic_walk hAddF hUpdF hEnv2 hFresh hErr
    (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName ov.toConstantVal.name) = none := hal _ hFresh
  let df : VDefEq := ⟨ov.toConstantVal.levelParams.length,
    .const (lkNameToVName ov.toConstantVal.name)
      (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩
  let env' := (env.addConstRaw (lkNameToVName ov.toConstantVal.name)
    ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq df
  have hvd : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
      env' := .defn hFreshV hHasTy hHasVal hTyWf hValWf
  have hsh' : WFStd3StdHooks env' :=
    .decl (d := .defn _ _ _ _) hhooks trivial (hHooksOp ty' val') hvd
  have hle : env.LE env' := hvd.le
  have htr' : TrEnv' lkenv' env' :=
    trEnv'_addConst_cic htr.toTrEnv' hsh'.toWFStd3.toWF hle hadd hnd htrTy
      ⟨u, hHasTy.mono_env hle⟩
      (by simp [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
        LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
  exact hOk lkenv' env' m3 hDen' ⟨hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩,
    envFreshAligned_addDefn hal hadd, hle, hsafeOp, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩ hq3

private theorem addDecl_opaque_cic_b {allowNested : Bool} {bud : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {ov : LkOpaqueVal} {m : Mem 64} {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv (.opaqueDecl ov))
    (htc : TcSoundOpsB (fun k => k ≤ 8) bud okVal den addrs (Ψ ro) env lkenv envPtr)
    (hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.opaqueDecl ov) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ bud' lkenv' env' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeBounded bud lkenv env (.opaqueDecl ov) bud' lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddOpaqueSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddOpaqueSpec (Ψ ro)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hsafeOp, hHooksOp⟩ := hpol
  obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddOpaqueSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (3#8 : BitVec 8).setWidth 32 ≠ 3#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr1 ⊢
  rcases hbr1 with ⟨cv, Rcv, hmcv, val, Rval, hmval, hCv⟩
  obtain ⟨hVal0, hfh⟩ := hfields v Rv cv Rcv val Rval hmv hmcv hmval
  refine ⟨cv, Rcv, hmcv, val, Rval, hmval, ?_⟩
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_cic_sound_bounded cSpec_mono_cic okVal htc hfh hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_cic
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hEnv1, hExpr1Fn, ty', u, htrTy, hHasTy, hTyWf, hTyUses⟩ := hres1 rfl
  have hVal' := lkLeanCheckValHasTypeSpec_cic_sound_bounded cSpec_mono_cic okVal htc hfh hnd htrTy
    hHasTy hEnv1 (hExpr1Fn val ov.value hVal0) h1
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_cic _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m2 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, val', htrVal, hHasVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine addStoreConst_cic_walk hAddF hUpdF hEnv2 hFresh hErr
    (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName ov.toConstantVal.name) = none := hal _ hFresh
  let nm := lkNameToVName ov.toConstantVal.name
  let uv := ov.toConstantVal.levelParams.length
  let df : VDefEq := ⟨uv, .const nm (VLevel.params uv), val', ty'⟩
  let env' := (env.addConstRaw nm ⟨uv, ty'⟩).addDefEq df
  have hvd : Spec.VEnv.AddDecl env (.defn nm uv ty' val') env' :=
    .defn hFreshV hHasTy hHasVal hTyWf hValWf
  let bud' := budDefn8 bud nm uv ty' val' okVal
  have hstepB : AddDeclB (fun k => k ≤ 8) bud env (.defn nm uv ty' val') bud' env' :=
    .defn hFreshV (hHooksOp ty' val') hTyWf hValWf hTyUses hValUses
      (fun c us hne hok => by dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right hne] at hok)
      (fun d us hne hok => by dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right hne] at hok)
      (fun us hlen hok => by
        apply hValB us hlen
        rcases hok with hc | hd
        · dsimp only [bud', budDefn8] at hc; rwa [ite_eq_left rfl] at hc
        · dsimp only [bud', budDefn8] at hd; rwa [ite_eq_left rfl] at hd)
  have hle : env.LE env' := hvd.le
  have htr' : TrEnv' lkenv' env' :=
    trEnv'_addConst_cic htr (.decl htr.env_wf hvd) hle hadd hnd htrTy ⟨u, hHasTy.mono_env hle⟩
      (by simp [env', nm, uv, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
        LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
  exact hOk bud' lkenv' env' m3 hDen' ⟨.decl hwfB hstepB, htr', envFreshAligned_addDefn hal hadd,
    hle, hsafeOp, hnd, hadd, ty', val', htrTy, htrVal, hstepB⟩ hq3

private theorem addDecl_quot_fresh {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    (hal : EnvFreshAligned lkenv env) (hqi : lkenv.quotInit = false)
    (hqOk : lkEnvAddQuotPure lkenv = .ok lkenv') :
    env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
    env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none := by
  unfold lkEnvAddQuotPure at hqOk; simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
  cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hqOk
  simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
  by_cases hdup : lkenv.contains (lkStrName1 "Quot") || lkenv.contains (lkStrName2 "Quot" "mk") ||
      lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
  · simp [hdup] at hqOk
  have hdupF := Bool.eq_false_iff.mpr hdup
  simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hdupF
  exact ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hal _ hdupF.1.1.1,
         by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hal _ hdupF.1.1.2,
         by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hal _ hdupF.1.2,
         by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hal _ hdupF.2⟩

private theorem addDecl_induct_cic_u {allowNested : Bool} {Ψ : CodeSpecEnv} {den : LkHeapDen}
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool} {m : Mem 64} {Q2 Q2' : Post [.bool, i32]}
    (hΨm : CodeSpecMono Ψ) (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env)
    (hal : EnvFreshAligned lkenv env) (hpol : isU = false)
    (hSlot : ∀ indFn Ri, (cell64 (opsPtr + 32#64) indFn ⋆ Ri) m → indFn = addrs.addIndFn)
    (hCtx : ∀ tcCtx oldE R1,
      (cell64 (opsPtr + 40#64) tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) oldE ⋆ R1) m →
      tcCtx = addrs.tcCtx)
    (hErrZ : ∀ (mR mw : Mem 64) (oldE : BitVec 32),
      (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m →
      (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw →
      den.denEnv mw envPtr lkenv)
    (hIndStage :
      ∀ {mw : Mem 64} {Q : Post [i32]},
        den.denEnv mw envPtr lkenv → isU = false →
        Ψ addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
          (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q
          (fun _ _ _ _ => False) →
        Ψ addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
          (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
          (fun (rc, ()) m1 =>
            Q (rc, ()) m1 ∧
            (rc = 0#32 → (∃ R2, (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ R2) m1) →
              (∃ (lkenv' : LkEnv) (vd : VInductDecl),
                den.denEnv m1 envPtr lkenv' ∧
                AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
                AddInductDomainClosed lkenv lkenv' tys ∧
                Spec.VEnv.AddDecl env (.induct vd) (vd.addInduct env) ∧
                RespectsStdHooks (.induct vd)) ∨
              (allowNested = true ∧
                ∃ red : NestedInductReduction env,
                  RespectsStdHooks (.induct red.auxDecl))))
          (fun _ _ _ _ => False))
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ m', DeclAddFullOutcomeUnbounded allowNested den envPtr lkenv env
        (.inductDecl lps np tys isU) m' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkTcAddInductiveSpec Ψ (rt, opsPtr, pool, envPtr, declPtr, ()) m Q2
      (fun _ _ _ _ => False)) :
    lkTcAddInductiveSpec Ψ (rt, opsPtr, pool, envPtr, declPtr, ()) m Q2'
      (fun _ _ _ _ => False) := by
  dsimp only [lkTcAddInductiveSpec] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨indFn, Ri, hmi, hbr⟩; refine ⟨indFn, Ri, hmi, ?_⟩
  by_cases hi0 : indFn = 0#64
  · rw [ite_eq_left hi0] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hi0] at hbr ⊢
  have rflInd : indFn = addrs.addIndFn := hSlot indFn Ri hmi; subst rflInd
  rcases hbr with ⟨tcCtx, oldE, R1, hm1, hk1⟩
  have rflTc : tcCtx = addrs.tcCtx := hCtx tcCtx oldE R1 hm1; subst rflTc
  obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame
    (fun _ _ h1 h2 => h1.symm.trans h2) hm1
  refine ⟨addrs.tcCtx, oldE, Eq mR1, hm1T, fun mw hmw => ?_⟩
  obtain ⟨hmwR, hmwO⟩ := hFrame1 mw hmw
  refine hΨm _ _ _ _ _ _ _ (hIndStage (hErrZ mO1 mw oldE hmO1 hmwO) hpol (hk1 mw hmwR)) ?_
  rintro ⟨rc, ⟨⟩⟩ m1 ⟨h1, hres⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at h1 ⊢; exact hErr rc m1 hrc h1
  rw [ite_eq_right hrc] at h1 ⊢
  have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  rcases h1 with ⟨eb, R2, hm2, hbr2⟩; refine ⟨eb, R2, hm2, ?_⟩
  by_cases heb : eb ≠ 0#32
  · rw [ite_eq_left heb] at hbr2 ⊢; exact hErr eb m1 heb hbr2
  rw [ite_eq_right heb] at hbr2 ⊢
  have heb0 : eb = 0#32 := Classical.not_not.mp heb; subst heb0
  rcases hres rfl ⟨R2, hm2⟩ with ⟨lkenv', vd, hDen', hadd, hdom, hvd, hsh⟩ | ⟨hAllow, red, hsh⟩
  · obtain ⟨hsh', hwf3', htr', hle⟩ := addInduct_wfStd3StdHooks htr hhooks hadd hdom hvd hsh
    exact hOk m1 (Or.inl ⟨lkenv', vd.addInduct env, hDen', hsh', hwf3', htr',
      envFreshAligned_addInduct hal hadd, hle, vd, hadd, hvd⟩) hbr2
  · obtain ⟨auxEnv, hvd, hsh', hwf3', hcl', hle⟩ :=
      nestedInductReduction_wfStd3StdHooks hhooks red hsh
    exact hOk m1 (Or.inr ⟨hAllow, red, auxEnv, hvd, hsh', hwf3', hcl', hle⟩) hbr2

private theorem addDecl_induct_cic_b {allowNested : Bool} {bud : VBudget} {Ψ : CodeSpecEnv}
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool} {m : Mem 64} {Q2 Q2' : Post [.bool, i32]}
    (hΨm : CodeSpecMono Ψ) (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hal : EnvFreshAligned lkenv env) (hpol : isU = false)
    (hSlot : ∀ indFn Ri, (cell64 (opsPtr + 32#64) indFn ⋆ Ri) m → indFn = addrs.addIndFn)
    (hCtx : ∀ tcCtx oldE R1,
      (cell64 (opsPtr + 40#64) tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) oldE ⋆ R1) m →
      tcCtx = addrs.tcCtx)
    (hErrZ : ∀ (mR mw : Mem 64) (oldE : BitVec 32),
      (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m →
      (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw →
      den.denEnv mw envPtr lkenv)
    (hIndStage :
      ∀ {mw : Mem 64} {Q : Post [i32]},
        den.denEnv mw envPtr lkenv → isU = false →
        Ψ addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
          (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q
          (fun _ _ _ _ => False) →
        Ψ addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
          (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
          (fun (rc, ()) m1 =>
            Q (rc, ()) m1 ∧
            (rc = 0#32 → (∃ R2, (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ R2) m1) →
              (∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
                den.denEnv m1 envPtr lkenv' ∧
                AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
                AddInductDomainClosed lkenv lkenv' tys ∧
                InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
                RespectsStdHooks (.induct vd)) ∨
              (allowNested = true ∧
                ∃ (red : NestedInductReduction env) (okInd : List Nat → Prop),
                  InductWFB (fun k => k ≤ 8) bud env red.auxDecl okInd ∧
                  RespectsStdHooks (.induct red.auxDecl))))
          (fun _ _ _ _ => False))
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ m', DeclAddFullOutcomeBounded allowNested den envPtr bud lkenv env
        (.inductDecl lps np tys isU) m' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkTcAddInductiveSpec Ψ (rt, opsPtr, pool, envPtr, declPtr, ()) m Q2
      (fun _ _ _ _ => False)) :
    lkTcAddInductiveSpec Ψ (rt, opsPtr, pool, envPtr, declPtr, ()) m Q2'
      (fun _ _ _ _ => False) := by
  dsimp only [lkTcAddInductiveSpec] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨indFn, Ri, hmi, hbr⟩; refine ⟨indFn, Ri, hmi, ?_⟩
  by_cases hi0 : indFn = 0#64
  · rw [ite_eq_left hi0] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hi0] at hbr ⊢
  have rflInd : indFn = addrs.addIndFn := hSlot indFn Ri hmi; subst rflInd
  rcases hbr with ⟨tcCtx, oldE, R1, hm1, hk1⟩
  have rflTc : tcCtx = addrs.tcCtx := hCtx tcCtx oldE R1 hm1; subst rflTc
  obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame
    (fun _ _ h1 h2 => h1.symm.trans h2) hm1
  refine ⟨addrs.tcCtx, oldE, Eq mR1, hm1T, fun mw hmw => ?_⟩
  obtain ⟨hmwR, hmwO⟩ := hFrame1 mw hmw
  refine hΨm _ _ _ _ _ _ _ (hIndStage (hErrZ mO1 mw oldE hmO1 hmwO) hpol (hk1 mw hmwR)) ?_
  rintro ⟨rc, ⟨⟩⟩ m1 ⟨h1, hres⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at h1 ⊢; exact hErr rc m1 hrc h1
  rw [ite_eq_right hrc] at h1 ⊢
  have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  rcases h1 with ⟨eb, R2, hm2, hbr2⟩; refine ⟨eb, R2, hm2, ?_⟩
  by_cases heb : eb ≠ 0#32
  · rw [ite_eq_left heb] at hbr2 ⊢; exact hErr eb m1 heb hbr2
  rw [ite_eq_right heb] at hbr2 ⊢
  have heb0 : eb = 0#32 := Classical.not_not.mp heb; subst heb0
  rcases hres rfl ⟨R2, hm2⟩ with ⟨lkenv', vd, okInd, hDen', hadd, hdom, hwfb, hsh⟩ |
      ⟨hAllow, red, okInd, hwfb, hsh⟩
  · obtain ⟨hstepB, hwfB', htr', hle⟩ := addInduct_wfStd3B8 htr hwfB hadd hdom rfl hwfb hsh
    exact hOk m1 (Or.inl ⟨addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd, lkenv',
      vd.addInduct env, hDen', hwfB', htr', envFreshAligned_addInduct hal hadd, hle, vd, hadd,
      hstepB⟩) hbr2
  · obtain ⟨bud', auxEnv, hstepB, hwfB', hcl', hle⟩ :=
      nestedInductReduction_wfStd3B8 hwfB red hwfb hsh
    exact hOk m1 (Or.inr ⟨hAllow, bud', red, auxEnv, hstepB, hwfB', hcl', hle⟩) hbr2

private theorem cSpec22_quot_map {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q1 Q2 : Post [i32]} {P : Post [i32]}
    (hf : ∀ Q',
      lkEnvAddQuotSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1)
        xs m Q' (fun _ _ _ _ => False) →
      lkEnvAddQuotSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1)
        xs m (fun r m' => Q' r m' ∧ P r m') (fun _ _ _ _ => False))
    (himp : ∀ r m', Q1 r m' → P r m' → Q2 r m')
    (h : cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lk_env_add_quot" [i64, i64, i64] [i32] xs m Q1 (fun _ _ _ _ => False)) :
    cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
      "lk_env_add_quot" [i64, i64, i64] [i32] xs m Q2 (fun _ _ _ _ => False) := by
  rcases h with ⟨Qb, hFold, hQb⟩
  rw [lkQuotAddDeclCoreSteps_take22_7] at hFold ⊢
  obtain ⟨Q3, hQt, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_7_ni _ _) hFold
  exact ⟨fun r m' => Q3 r m' ∧ P r m',
    envFold_bind_at (lkQuotAddDeclCoreSteps_take22_7_ni _ _) (hf Q3 hQt),
    fun r m' ⟨hq3, hp⟩ => himp r m' (hQb r m' (hQ3 r m' hq3)) hp⟩

private theorem cSpec22_ax_map {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val [i64, i64, i64, i64, i32, i64]} {m : Mem 64} {Q1 Q2 : Post [.bool, i32]}
    (hf : ∀ Q',
      lkLeanAddAxiomSpec (Ψ ro)
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
        (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
        xs m Q' (fun _ _ _ _ => False) →
      (∀ r m', Q' r m' → Q1 r m') →
      lkLeanAddAxiomSpec (Ψ ro)
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
        (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
        xs m Q2 (fun _ _ _ _ => False))
    (h : cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lean__add_axiom" [i64, i64, i64, i64, i32, i64] [.bool, i32]
        xs m Q1 (fun _ _ _ _ => False)) :
    cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
      "lean__add_axiom" [i64, i64, i64, i64, i32, i64] [.bool, i32]
      xs m Q2 (fun _ _ _ _ => False) := by
  rcases h with ⟨Qb, hFold, hQb⟩
  rw [lkQuotAddDeclCoreSteps_take22_17] at hFold ⊢
  obtain ⟨Q3, hAx, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_17_ni _ _) hFold
  exact ⟨Q2, envFold_bind_at (lkQuotAddDeclCoreSteps_take22_17_ni _ _)
    (hf Q3 hAx fun r m' hq => hQb r m' (hQ3 r m' hq)), fun _ _ hx => hx⟩

private theorem cSpec22_defn_map {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val [i64, i64, i64, i64, i32, i64]} {m : Mem 64} {Q1 Q2 : Post [.bool, i32]}
    (hf : ∀ Q',
      lkLeanAddDefnSpec (Ψ ro)
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
        (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
        xs m Q' (fun _ _ _ _ => False) →
      (∀ r m', Q' r m' → Q1 r m') →
      lkLeanAddDefnSpec (Ψ ro)
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
        (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
        xs m Q2 (fun _ _ _ _ => False))
    (h : cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lean__add_defn" [i64, i64, i64, i64, i32, i64] [.bool, i32]
        xs m Q1 (fun _ _ _ _ => False)) :
    cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
      "lean__add_defn" [i64, i64, i64, i64, i32, i64] [.bool, i32]
      xs m Q2 (fun _ _ _ _ => False) := by
  rcases h with ⟨Qb, hFold, hQb⟩
  rw [lkQuotAddDeclCoreSteps_take22_18] at hFold ⊢
  obtain ⟨Q3, hDf, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_18_ni _ _) hFold
  exact ⟨Q2, envFold_bind_at (lkQuotAddDeclCoreSteps_take22_18_ni _ _)
    (hf Q3 hDf fun r m' hq => hQb r m' (hQ3 r m' hq)), fun _ _ hx => hx⟩

private theorem cSpec22_thm_map {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val [i64, i64, i64, i64, i32, i64]} {m : Mem 64} {Q1 Q2 : Post [.bool, i32]}
    (hf : ∀ Q',
      lkLeanAddThmSpec (Ψ ro)
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
        (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
        xs m Q' (fun _ _ _ _ => False) →
      (∀ r m', Q' r m' → Q1 r m') →
      lkLeanAddThmSpec (Ψ ro)
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
        (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
        xs m Q2 (fun _ _ _ _ => False))
    (h : cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lean__add_thm" [i64, i64, i64, i64, i32, i64] [.bool, i32]
        xs m Q1 (fun _ _ _ _ => False)) :
    cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
      "lean__add_thm" [i64, i64, i64, i64, i32, i64] [.bool, i32]
      xs m Q2 (fun _ _ _ _ => False) := by
  rcases h with ⟨Qb, hFold, hQb⟩
  rw [lkQuotAddDeclCoreSteps_take22_19] at hFold ⊢
  obtain ⟨Q3, hTh, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_19_ni _ _) hFold
  exact ⟨Q2, envFold_bind_at (lkQuotAddDeclCoreSteps_take22_19_ni _ _)
    (hf Q3 hTh fun r m' hq => hQb r m' (hQ3 r m' hq)), fun _ _ hx => hx⟩

private theorem cSpec22_opaque_map {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val [i64, i64, i64, i64, i32, i64]} {m : Mem 64} {Q1 Q2 : Post [.bool, i32]}
    (hf : ∀ Q',
      lkLeanAddOpaqueSpec (Ψ ro)
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
        (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
        xs m Q' (fun _ _ _ _ => False) →
      (∀ r m', Q' r m' → Q1 r m') →
      lkLeanAddOpaqueSpec (Ψ ro)
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
        (lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
          (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]))
        xs m Q2 (fun _ _ _ _ => False))
    (h : cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lean__add_opaque" [i64, i64, i64, i64, i32, i64] [.bool, i32]
        xs m Q1 (fun _ _ _ _ => False)) :
    cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
      "lean__add_opaque" [i64, i64, i64, i64, i32, i64] [.bool, i32]
      xs m Q2 (fun _ _ _ _ => False) := by
  rcases h with ⟨Qb, hFold, hQb⟩
  rw [lkQuotAddDeclCoreSteps_take22_20] at hFold ⊢
  obtain ⟨Q3, hOp, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_20_ni _ _) hFold
  exact ⟨Q2, envFold_bind_at (lkQuotAddDeclCoreSteps_take22_20_ni _ _)
    (hf Q3 hOp fun r m' hq => hQb r m' (hQ3 r m' hq)), fun _ _ hx => hx⟩

private theorem cSpec22_mutual_rejects_safe {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {check : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post [.bool, i32]}
    (hSafeOrEmpty :
      ∀ vsP R0 hd R1 saf R2,
        (cell64 (declPtr + 8#64) vsP ⋆ R0) m →
        (vsP = 0#64 ∨ isTaggedScalar vsP = true) ∨
        ((cell64 (vsP + 8#64) hd ⋆ R1) m →
          (cell (t := i8) (hd + 40#64) saf ⋆ R2) m → saf.setWidth 32 = 1#32))
    (hErr : ∀ m', Q1 (false, 13#32, ()) m' → Q2 (false, 13#32, ()) m')
    (h : cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lean__add_mutual" [i64, i64, i64, i64, i32, i64] [.bool, i32]
        (rt, pool, envPtr, declPtr, check, opsPtr, ()) m Q1 (fun _ _ _ _ => False)) :
    cSpec (envFold (lkFullLayer3Base Γext Ψ ro)
          ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
      "lean__add_mutual" [i64, i64, i64, i64, i32, i64] [.bool, i32]
      (rt, pool, envPtr, declPtr, check, opsPtr, ()) m Q2 (fun _ _ _ _ => False) := by
  rcases h with ⟨Qb, hFold, hQb⟩
  rw [lkQuotAddDeclCoreSteps_take22_21] at hFold ⊢
  obtain ⟨Q3, hMt, hQ3⟩ := envFold_extract_at (by simp) hFold
  have hMt' := lkLeanAddMutualSpec_rejects_safe hSafeOrEmpty hMt
  refine ⟨_, envFold_bind_at (by simp) hMt', ?_⟩
  rintro ⟨ok, err, ⟨⟩⟩ m' ⟨hq3, rfl, rfl⟩
  exact hErr m' (hQb _ _ (hQ3 _ _ hq3))

/-! ## 3. Headline All-`7/7`-Kinds `lk_env_add_decl` Soundness Theorems & Nested Corollaries -/

public section

/-- **Headline Single-Step Theorem 1 (`lk_env_add_decl_cic_sound_unbounded`, `<= std3`)**:
genuinely unwraps `lkAddDeclIndFullEnv_unwrap_add_decl` → `lkLeanAddDeclSpec` and executes compiled
**`lk_env_add_decl.body`** inside `600`-fn **`lkAddDeclIndFullMod`** across ALL `7/7` declaration
kinds via LIVE `TcSoundOps` and the 6 CPS-walking theorems! On `rc = 0#32`, proves
`DeclAddFullOutcomeUnbounded` (either `TrEnvStd3`-preserving `DeclAddOutcomeUnbounded` or Phase 2
`NestedInductReduction` yielding equiconsistent `WFStd3StdHooks auxEnv`). -/
theorem lk_env_add_decl_cic_sound_unbounded {allowNested : Bool}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv decl)
    (hstep : AddDeclStepFaithful allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
      opsPtr decl m)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 → DeclAddFullOutcomeUnbounded allowNested den envPtr lkenv env decl m'))
      (fun _ _ _ _ => False) := by
  obtain ⟨Q2, hDecl, hQ2⟩ := lkAddDeclIndFullEnv_unwrap_add_decl hPre
  refine lk_env_add_decl_full_wpRoInd Γext Ψ hΨm ro hcs (lkAddDeclIndFullEnv_enter_add_decl ?_)
  let Q2' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (if ok then 0#32 else err, ()) m' ∧
    ((if ok then 0#32 else err) = 0#32 →
      DeclAddFullOutcomeUnbounded allowNested den envPtr lkenv env decl m')
  have hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m' :=
    fun e m' he hq => ⟨hQ2 false e m' hq, fun h => absurd h he⟩
  have hOkF : ∀ m', DeclAddFullOutcomeUnbounded allowNested den envPtr lkenv env decl m' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m' :=
    fun m' hout hq => ⟨hQ2 true 0#32 m' hq, fun _ => hout⟩
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; exact hErr 13#32 m (by decide) hDecl
  rw [ite_eq_right h0] at hDecl ⊢
  cases decl with
  | axDecl av =>
    have hpay := hstep.payload; rw [hpay.1] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    exact cSpec22_ax_map (fun Q3 hAx hQ3 =>
      addDecl_ax_cic_u htr hhooks hal hpol hstep.tc_sound hpay hDen
        (fun e m' he hq => hErr e m' he (hQ3 _ _ hq))
        (fun lk' env' m' hD' ho hq => hOkF m' (Or.inl ⟨lk', env', hD', ho⟩) (hQ3 _ _ hq)) hAx) hbr
  | defnDecl dv =>
    have hpay := hstep.payload; rw [hpay.1] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    exact cSpec22_defn_map (fun Q3 hDf hQ3 =>
      addDecl_defn_cic_u htr hhooks hal hpol hstep.tc_sound hpay hDen
        (fun e m' he hq => hErr e m' he (hQ3 _ _ hq))
        (fun lk' env' m' hD' ho hq => hOkF m' (Or.inl ⟨lk', env', hD', ho⟩) (hQ3 _ _ hq)) hDf) hbr
  | thmDecl tv =>
    have hpay := hstep.payload; rw [hpay.1] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide)] at hbr ⊢
    exact cSpec22_thm_map (fun Q3 hTh hQ3 =>
      addDecl_thm_cic_u htr hhooks hal hpol hstep.tc_sound hpay hDen
        (fun e m' he hq => hErr e m' he (hQ3 _ _ hq))
        (fun lk' env' m' hD' ho hq => hOkF m' (Or.inl ⟨lk', env', hD', ho⟩) (hQ3 _ _ hq)) hTh) hbr
  | opaqueDecl ov =>
    have hpay := hstep.payload; rw [hpay.1] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    exact cSpec22_opaque_map (fun Q3 hOp hQ3 =>
      addDecl_opaque_cic_u htr hhooks hal hpol hstep.tc_sound hpay hDen
        (fun e m' he hq => hErr e m' he (hQ3 _ _ hq))
        (fun lk' env' m' hD' ho hq => hOkF m' (Or.inl ⟨lk', env', hD', ho⟩) (hQ3 _ _ hq)) hOp) hbr
  | quotDecl =>
    obtain ⟨rfl, hqf⟩ := hstep.payload
    rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true),
        ite_eq_left (by decide : (lkUnbox 9#64).setWidth 32 = 4#32),
        ite_eq_right (by decide : ¬ (9#64 : BitVec 64) ≠ 9#64)] at hDecl ⊢
    refine cSpec22_quot_map (fun _ hQt => lkEnvAddQuotSpec_cic_sound hqf hDen hQt) ?_ hDecl
    rintro ⟨rc, ⟨⟩⟩ m' hExp hres
    dsimp only [lkCps, lkExpectOkRcSpec] at hExp ⊢
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at hExp ⊢; exact hErr rc m' hrc hExp
    rw [ite_eq_right hrc] at hExp ⊢
    have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    obtain ⟨lkenv', hDen', hqOk⟩ := hres rfl
    cases hqi : lkenv.quotInit with
    | true =>
      obtain ⟨hqEq, hAddQ, _⟩ := lkEnvAddQuotPure_idempotent hqi htr.toTrEnv'
      rw [hqEq] at hqOk; injection hqOk with hEqLk; subst hEqLk
      exact hOkF m' (Or.inl ⟨lkenv, env, hDen', hhooks, htr.env_wfStd3, htr, hal,
        Spec.VEnv.le_refl _, hAddQ⟩) hExp
    | false =>
      obtain ⟨_, hAddV, hAddQ, htr', _, hle⟩ :=
        lkEnvAddQuotPure_sound_trEnv htr.toTrEnv' hqi hpol (addDecl_quot_fresh hal hqi hqOk) hqOk
      have hsh' : WFStd3StdHooks env.addQuot :=
        .decl (d := .quot) hhooks trivial quot_respectsStdHooks hAddV
      exact hOkF m' (Or.inl ⟨lkenv', env.addQuot, hDen', hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩,
        envFreshAligned_addQuot hal hAddQ, hle, hAddQ⟩) hExp
  | mutualDefnDecl vs =>
    obtain ⟨hns, htag, hmut⟩ := hstep.payload; rw [hns] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    have hSafeOrEmpty : ∀ vsP R0 hd R1 saf R2, (cell64 (declPtr + 8#64) vsP ⋆ R0) m →
        (vsP = 0#64 ∨ isTaggedScalar vsP = true) ∨
        ((cell64 (vsP + 8#64) hd ⋆ R1) m →
          (cell (t := i8) (hd + 40#64) saf ⋆ R2) m → saf.setWidth 32 = 1#32) := by
      cases vs with
      | nil => intro vsP R0 _ _ _ _ hm0; exact Or.inl (hmut vsP R0 hm0)
      | cons first _ =>
        intro vsP R0 hd R1 saf R2 hm0
        exact Or.inr fun hm1 hm2 => hmut vsP R0 hd R1 saf R2 hm0 hm1 hm2 hpol
    exact cSpec22_mutual_rejects_safe hSafeOrEmpty (fun m' hq => hErr 13#32 m' (by decide) hq) hbr
  | inductDecl lps np tys isU =>
    obtain ⟨hns, htag, hSlot, hCtx, hErrZ, hIndStage⟩ := hstep.payload; rw [hns] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide)] at hbr ⊢
    exact addDecl_induct_cic_u (hΨm ro) htr hhooks hal hpol hSlot hCtx hErrZ hIndStage hErr hOkF hbr

/-- **Headline Single-Step Theorem 2 (`lk_env_add_decl_cic_sound_bounded`, `0` extra hyps beyond
`std3`!)**: genuinely unwraps `lkAddDeclIndFullEnv_unwrap_add_decl` → `lkLeanAddDeclSpec` and
executes compiled **`lk_env_add_decl.body`** inside `600`-fn **`lkAddDeclIndFullMod`** across ALL
`7/7` declaration kinds via LIVE `TcSoundOpsB (fun k => k ≤ 8) bud`, proving
`DeclAddFullOutcomeBounded` on `rc = 0#32`! -/
theorem lk_env_add_decl_cic_sound_bounded {allowNested : Bool}
    {bud : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hstep : AddDeclStepFaithfulB allowNested bud Γext Ψ ro den addrs env lkenv rt pool envPtr
      declPtr opsPtr decl m)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 → DeclAddFullOutcomeBounded allowNested den envPtr bud lkenv env decl m'))
      (fun _ _ _ _ => False) := by
  obtain ⟨okVal, htc⟩ := hstep.tc_sound_b
  obtain ⟨Q2, hDecl, hQ2⟩ := lkAddDeclIndFullEnv_unwrap_add_decl hPre
  refine lk_env_add_decl_full_wpRoInd Γext Ψ hΨm ro hcs (lkAddDeclIndFullEnv_enter_add_decl ?_)
  let Q2' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (if ok then 0#32 else err, ()) m' ∧
    ((if ok then 0#32 else err) = 0#32 →
      DeclAddFullOutcomeBounded allowNested den envPtr bud lkenv env decl m')
  have hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m' :=
    fun e m' he hq => ⟨hQ2 false e m' hq, fun h => absurd h he⟩
  have hOkF : ∀ m', DeclAddFullOutcomeBounded allowNested den envPtr bud lkenv env decl m' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m' :=
    fun m' hout hq => ⟨hQ2 true 0#32 m' hq, fun _ => hout⟩
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; exact hErr 13#32 m (by decide) hDecl
  rw [ite_eq_right h0] at hDecl ⊢
  cases decl with
  | axDecl av =>
    have hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
        opsPtr (.axDecl av) m := hstep.payload_b
    rw [hpay.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    exact cSpec22_ax_map (fun Q3 hAx hQ3 =>
      addDecl_ax_cic_b htr hwfB hal hpol htc hpay hDen
        (fun e m' he hq => hErr e m' he (hQ3 _ _ hq))
        (fun b' lk' env' m' hD' ho hq =>
          hOkF m' (Or.inl ⟨b', lk', env', hD', ho⟩) (hQ3 _ _ hq)) hAx) hbr
  | defnDecl dv =>
    have hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
        opsPtr (.defnDecl dv) m := hstep.payload_b
    rw [hpay.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    exact cSpec22_defn_map (fun Q3 hDf hQ3 =>
      addDecl_defn_cic_b htr hwfB hal hpol htc hpay hDen
        (fun e m' he hq => hErr e m' he (hQ3 _ _ hq))
        (fun b' lk' env' m' hD' ho hq =>
          hOkF m' (Or.inl ⟨b', lk', env', hD', ho⟩) (hQ3 _ _ hq)) hDf) hbr
  | thmDecl tv =>
    have hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
        opsPtr (.thmDecl tv) m := hstep.payload_b
    rw [hpay.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide)] at hbr ⊢
    exact cSpec22_thm_map (fun Q3 hTh hQ3 =>
      addDecl_thm_cic_b htr hwfB hal hpol htc hpay hDen
        (fun e m' he hq => hErr e m' he (hQ3 _ _ hq))
        (fun b' lk' env' m' hD' ho hq =>
          hOkF m' (Or.inl ⟨b', lk', env', hD', ho⟩) (hQ3 _ _ hq)) hTh) hbr
  | opaqueDecl ov =>
    have hpay : AddDeclPayloadU allowNested Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
        opsPtr (.opaqueDecl ov) m := hstep.payload_b
    rw [hpay.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    exact cSpec22_opaque_map (fun Q3 hOp hQ3 =>
      addDecl_opaque_cic_b htr hwfB hal hpol htc hpay hDen
        (fun e m' he hq => hErr e m' he (hQ3 _ _ hq))
        (fun b' lk' env' m' hD' ho hq =>
          hOkF m' (Or.inl ⟨b', lk', env', hD', ho⟩) (hQ3 _ _ hq)) hOp) hbr
  | quotDecl =>
    obtain ⟨rfl, hqf⟩ := hstep.payload_b
    rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true),
        ite_eq_left (by decide : (lkUnbox 9#64).setWidth 32 = 4#32),
        ite_eq_right (by decide : ¬ (9#64 : BitVec 64) ≠ 9#64)] at hDecl ⊢
    refine cSpec22_quot_map (fun _ hQt => lkEnvAddQuotSpec_cic_sound hqf hDen hQt) ?_ hDecl
    rintro ⟨rc, ⟨⟩⟩ m' hExp hres
    dsimp only [lkCps, lkExpectOkRcSpec] at hExp ⊢
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at hExp ⊢; exact hErr rc m' hrc hExp
    rw [ite_eq_right hrc] at hExp ⊢
    have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    obtain ⟨lkenv', hDen', hqOk⟩ := hres rfl
    cases hqi : lkenv.quotInit with
    | true =>
      obtain ⟨hqEq, hAddQ, _⟩ := lkEnvAddQuotPure_idempotent hqi htr
      rw [hqEq] at hqOk; injection hqOk with hEqLk; subst hEqLk
      exact hOkF m' (Or.inl ⟨bud, lkenv, env, hDen', hwfB, htr, hal,
        Spec.VEnv.le_refl _, hAddQ⟩) hExp
    | false =>
      obtain ⟨hPreQ, _, hAddQ, htr', _, hle⟩ :=
        lkEnvAddQuotPure_sound_trEnv htr hqi hpol (addDecl_quot_fresh hal hqi hqOk) hqOk
      have hstepB := addDeclB_quot8 (bud := bud) hPreQ
      exact hOkF m' (Or.inl ⟨budQuot8 bud, lkenv', env.addQuot, hDen', .decl hwfB hstepB, htr',
        envFreshAligned_addQuot hal hAddQ, hle, hAddQ⟩) hExp
  | mutualDefnDecl vs =>
    obtain ⟨hns, htag, hmut⟩ := hstep.payload_b; rw [hns] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    have hSafeOrEmpty : ∀ vsP R0 hd R1 saf R2, (cell64 (declPtr + 8#64) vsP ⋆ R0) m →
        (vsP = 0#64 ∨ isTaggedScalar vsP = true) ∨
        ((cell64 (vsP + 8#64) hd ⋆ R1) m →
          (cell (t := i8) (hd + 40#64) saf ⋆ R2) m → saf.setWidth 32 = 1#32) := by
      cases vs with
      | nil => intro vsP R0 _ _ _ _ hm0; exact Or.inl (hmut vsP R0 hm0)
      | cons first _ =>
        intro vsP R0 hd R1 saf R2 hm0
        exact Or.inr fun hm1 hm2 => hmut vsP R0 hd R1 saf R2 hm0 hm1 hm2 hpol
    exact cSpec22_mutual_rejects_safe hSafeOrEmpty (fun m' hq => hErr 13#32 m' (by decide) hq) hbr
  | inductDecl lps np tys isU =>
    obtain ⟨hns, htag, hSlot, hCtx, hErrZ, hIndStage⟩ := hstep.payload_b; rw [hns] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide)] at hbr ⊢
    exact addDecl_induct_cic_b (hΨm ro) htr hwfB hal hpol hSlot hCtx hErrZ hIndStage hErr hOkF hbr

/-- `TrEnvStd3`-preserving single-step specialization (`allowNested = false`, all 6 non-nested
declaration kinds + Phase 1 direct/mutual inductives). -/
theorem lk_env_add_decl_tr_cic_sound_unbounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv decl)
    (hstep : AddDeclStepFaithful false Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
      opsPtr decl m)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (env' : Spec.VEnv),
            den.denEnv m' envPtr lkenv' ∧ DeclAddOutcomeUnbounded lkenv env decl lkenv' env'))
      (fun _ _ _ _ => False) := by
  have hwp := lk_env_add_decl_cic_sound_unbounded hΨm hcs htr hhooks hal hpol hstep hDen hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  exact ⟨hq, fun hrc => by rcases hres hrc with h | ⟨hf, _⟩; exact h; cases hf⟩

/-- Bounded (`Sort 0 .. Sort 8`) `TrEnv'`-preserving single-step specialization
(`allowNested = false`). -/
theorem lk_env_add_decl_tr_cic_sound_bounded
    {bud : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hstep : AddDeclStepFaithfulB false bud Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
      opsPtr decl m)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
            den.denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeBounded bud lkenv env decl bud' lkenv' env'))
      (fun _ _ _ _ => False) := by
  have hwp := lk_env_add_decl_cic_sound_bounded hΨm hcs htr hwfB hal hpol hstep hDen hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  exact ⟨hq, fun hrc => by rcases hres hrc with h | ⟨hf, _⟩; exact h; cases hf⟩

/-- **Dedicated Phase 2 Nested-Inductive Soundness & Consistency Corollary (Unbounded, parametric
only in `H : OmegaInaccessible`)**:
for any `inductDecl` (Phase 1 direct/mutual OR Phase 2 nested via `NestedInductReduction`),
`restore_nested` drops `_nested.<J>_k` from the runtime `LkEnv` so the `TrEnv'` chain terminates
cleanly into the equiconsistent auxiliary environment `auxEnv` (`WFStd3StdHooks auxEnv`,
`auxEnv.WFStd3`, `auxEnv.Closed`, `env.LE auxEnv`, and `¬ ∃ p, auxEnv.HasType 0 [] p False`)
WITHOUT demanding unsatisfiable `TrEnv'` or `EnvFreshAligned` between runtime `LkEnv` and `auxEnv`!
-/
theorem lk_env_add_decl_nested_sound_unbounded (H : OmegaInaccessible)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env) (hal : EnvFreshAligned lkenv env)
    (hstep : AddDeclStepFaithful true Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.inductDecl lps np tys false) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ auxEnv : Spec.VEnv,
            WFStd3StdHooks auxEnv ∧ auxEnv.WFStd3 ∧ auxEnv.Closed ∧ env.LE auxEnv ∧
            (auxEnv.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ p, auxEnv.HasType 0 [] p (.const stdFalseName []))))
      (fun _ _ _ _ => False) := by
  have hwp := lk_env_add_decl_cic_sound_unbounded (decl := .inductDecl lps np tys false)
    hΨm hcs htr hhooks hal rfl hstep hDen hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  refine ⟨hq, fun hrc => ?_⟩
  rcases hres hrc with ⟨_, env', _, hsh', hwf3', _, _, hle, _⟩ |
      ⟨_, _, auxEnv, _, hsh', hwf3', hcl', hle⟩
  · exact ⟨env', hsh', hwf3', hsh'.closed, hle,
      fun hF => venv_wfStd3_consistent_unbounded H hsh' hF⟩
  · exact ⟨auxEnv, hsh', hwf3', hcl', hle, fun hF => venv_wfStd3_consistent_unbounded H hsh' hF⟩

/-- **Dedicated Phase 2 Nested-Inductive Soundness & Consistency Corollary (Bounded `Sort 0 .. 8`,
`0` extra hyps beyond `std3`!)**:
terminates any valid `(bud, lkenv, env)` state cleanly into an equiconsistent auxiliary environment
`auxEnv` satisfying `WFStd3B (fun k => k ≤ 8) bud' auxEnv`, `auxEnv.Closed`, `env.LE auxEnv`, and
`¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' auxEnv 0 (fun _ => 0) [] p (.const stdFalseName [])`. -/
theorem lk_env_add_decl_nested_sound_bounded
    {bud : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hal : EnvFreshAligned lkenv env)
    (hstep : AddDeclStepFaithfulB true bud Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
      opsPtr (.inductDecl lps np tys false) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (auxEnv : Spec.VEnv),
            WFStd3B (fun k => k ≤ 8) bud' auxEnv ∧ auxEnv.Closed ∧ env.LE auxEnv ∧
            (auxEnv.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' auxEnv 0 (fun _ => 0) [] p
                (.const stdFalseName []))))
      (fun _ _ _ _ => False) := by
  have hwp := lk_env_add_decl_cic_sound_bounded (decl := .inductDecl lps np tys false)
    hΨm hcs htr hwfB hal rfl hstep hDen hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  refine ⟨hq, fun hrc => ?_⟩
  rcases hres hrc with ⟨bud', _, env', _, hwfB', _, _, hle, _⟩ |
      ⟨_, bud', _, auxEnv, _, hwfB', hcl', hle⟩
  · exact ⟨bud', env', hwfB', wfStd3B_closed hwfB', hle,
      fun hF => venv_wfStd3_consistent_bounded hwfB' hF⟩
  · exact ⟨bud', auxEnv, hwfB', hcl', hle, fun hF => venv_wfStd3_consistent_bounded hwfB' hF⟩

/-! ## 4. Oracle-Free CPS-Chained Multi-Declaration Fold from Empty `Spec.VEnv` & Consistency -/

/-- Nested CPS weakest-precondition execution of a sequence of compiled `lk_env_add_decl` calls
inside `600`-fn `lkAddDeclIndFullMod`: every accepted step (`rc = 0#32`) threads the resulting
`Mem 64` directly into the next `lk_env_add_decl.body` execution until `Qfinal` holds! -/
@[expose] def lkAddDeclSeqWpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (rt pool envPtr opsPtr : BitVec 64)
    (stepQ : BitVec 64 → Post [i32]) (Qfinal : Mem 64 → Prop) :
    List (BitVec 64) → Mem 64 → Prop
  | [], m => Qfinal m
  | declPtr :: rest, m =>
      Func.wpRoInd ro Γ Ψ lk_env_add_decl.body
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          stepQ declPtr (rc, ()) m' ∧
          (rc = 0#32 → lkAddDeclSeqWpRoInd ro Γ Ψ rt pool envPtr opsPtr stepQ Qfinal rest m'))
        (fun _ _ _ _ => False)

/-- CPS precondition chain for folding a `TrEnv'`-preserving sequence of `(declPtr, decl)` pairs
(all 6 non-nested decl kinds + Phase 1 direct/mutual inductives) via compiled `lk_env_add_decl`
inside `600`-fn `lkAddDeclIndFullMod` (unbounded `WFStd3StdHooks`), parametric over live
`TcSoundOps` and `Std3DeclPolicy` — ZERO external execution oracles! -/
@[expose] def LkAddDeclSeqPreU (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (rt pool envPtr opsPtr : BitVec 64)
    (stepQ : BitVec 64 → Post [i32]) (Qfinal : Mem 64 → Prop) :
    List (BitVec 64 × LkDecl) → LkEnv → Spec.VEnv → Mem 64 → Prop
  | [], _, _, m => Qfinal m
  | (declPtr, decl) :: rest, lkenv, env, m =>
      Std3DeclPolicy env lkenv decl ∧
      AddDeclStepFaithful false Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr decl m ∧
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          stepQ declPtr (rc, ()) m' ∧
          (rc = 0#32 →
            ∀ lkenv' env', den.denEnv m' envPtr lkenv' →
              DeclAddOutcomeUnbounded lkenv env decl lkenv' env' →
              LkAddDeclSeqPreU Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
                rest lkenv' env' m'))
        (fun _ _ _ _ => False)

/-- CPS precondition chain for folding a `TrEnv'`-preserving sequence of `(declPtr, decl)` pairs
via compiled `lk_env_add_decl` inside `600`-fn `lkAddDeclIndFullMod` (bounded `Sort 0 .. Sort 8`,
`0` extra hyps beyond `std3`!). -/
@[expose] def LkAddDeclSeqPreB (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (rt pool envPtr opsPtr : BitVec 64)
    (stepQ : BitVec 64 → Post [i32]) (Qfinal : Mem 64 → Prop) :
    List (BitVec 64 × LkDecl) → VBudget → LkEnv → Spec.VEnv → Mem 64 → Prop
  | [], _, _, _, m => Qfinal m
  | (declPtr, decl) :: rest, bud, lkenv, env, m =>
      Std3DeclPolicy env lkenv decl ∧
      AddDeclStepFaithfulB false bud Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
        decl m ∧
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          stepQ declPtr (rc, ()) m' ∧
          (rc = 0#32 →
            ∀ bud' lkenv' env', den.denEnv m' envPtr lkenv' →
              DeclAddOutcomeBounded bud lkenv env decl bud' lkenv' env' →
              LkAddDeclSeqPreB Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
                rest bud' lkenv' env' m'))
        (fun _ _ _ _ => False)

private theorem lk_env_add_decl_seq_aux_unbounded (H : OmegaInaccessible)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {rt pool envPtr opsPtr : BitVec 64}
    {stepQ : BitVec 64 → Post [i32]} {Qfinal : Mem 64 → Prop} :
    ∀ (ds : List (BitVec 64 × LkDecl)) (lkenv : LkEnv) (env : Spec.VEnv) (m : Mem 64),
      den.denEnv m envPtr lkenv →
      TrEnvStd3 lkenv env → WFStd3StdHooks env → EnvFreshAligned lkenv env →
      Spec.VEnv.empty.LE env →
      LkAddDeclSeqPreU Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal ds lkenv env m →
      lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
        (fun mEnd =>
          Qfinal mEnd ∧
          ∃ (lkenv' : LkEnv) (env' : Spec.VEnv),
            den.denEnv mEnd envPtr lkenv' ∧
            WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ p, env'.HasType 0 [] p (.const stdFalseName [])))
        (ds.map Prod.fst) m
  | [], lkenv, env, m, hDen, htr, hsh, hal, hle, hQ =>
      ⟨hQ, lkenv, env, hDen, hsh, htr.env_wfStd3, htr, hal, hle,
        fun hF => venv_wfStd3_consistent_unbounded H hsh hF⟩
  | (declPtr, decl) :: rest, lkenv, env, m, hDen, htr, hsh, hal, hle, ⟨hpol, hstep, hPre⟩ => by
      have hwp := lk_env_add_decl_tr_cic_sound_unbounded hΨm hcs htr hsh hal hpol hstep hDen hPre
      refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
      rintro ⟨rc, ⟨⟩⟩ m' ⟨⟨hSq, hNext⟩, hOut⟩
      refine ⟨hSq, fun hrc => ?_⟩
      obtain ⟨lkenv', env', hDen', hout⟩ := hOut hrc
      exact lk_env_add_decl_seq_aux_unbounded H hΨm hcs rest lkenv' env' m' hDen'
        hout.2.2.1 hout.1 hout.2.2.2.1 (Spec.VEnv.le_trans hle hout.2.2.2.2.1)
        (hNext hrc lkenv' env' hDen' hout)

/-- **Master Folded Soundness & Consistency Theorem (Unbounded, parametric ONLY in
`H : OmegaInaccessible`, `<= std3`)**:
starting from empty `LkEnv` (`{}`) and `Spec.VEnv.empty` (`upstream_env == NULL`) and folding ANY
`TrEnv'`-preserving sequence `ds` of compiled `lk_env_add_decl` calls inside `600`-fn
`lkAddDeclIndFullMod`, whenever every declaration is accepted (`rc = 0#32`), the final state
satisfies `WFStd3StdHooks env'`, `env'.WFStd3`, `TrEnvStd3 lkenv' env'`, `EnvFreshAligned`, and
`¬ ∃ p, env'.HasType 0 [] p (.const stdFalseName [])`. For Phase 2 nested inductives, compose the
final state with `lk_env_add_decl_nested_sound_unbounded`. -/
theorem lk_env_add_decl_seq_cic_sound_unbounded (H : OmegaInaccessible)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {rt pool envPtr opsPtr : BitVec 64}
    {stepQ : BitVec 64 → Post [i32]} {Qfinal : Mem 64 → Prop}
    {ds : List (BitVec 64 × LkDecl)} {m0 : Mem 64}
    (hDen0 : den.denEnv m0 envPtr {})
    (hPre : LkAddDeclSeqPreU Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
      ds {} Spec.VEnv.empty m0) :
    lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
      (fun mEnd =>
        Qfinal mEnd ∧
        ∃ (lkenv' : LkEnv) (env' : Spec.VEnv),
          den.denEnv mEnd envPtr lkenv' ∧
          WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ p, env'.HasType 0 [] p (.const stdFalseName [])))
      (ds.map Prod.fst) m0 :=
  lk_env_add_decl_seq_aux_unbounded H hΨm hcs ds {} Spec.VEnv.empty m0 hDen0
    trEnvStd3_empty .empty envFreshAligned_empty (Spec.VEnv.le_refl _) hPre

private theorem lk_env_add_decl_seq_aux_bounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {rt pool envPtr opsPtr : BitVec 64}
    {stepQ : BitVec 64 → Post [i32]} {Qfinal : Mem 64 → Prop} :
    ∀ (ds : List (BitVec 64 × LkDecl)) (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv)
      (m : Mem 64),
      den.denEnv m envPtr lkenv →
      TrEnv' lkenv env → WFStd3B (fun k => k ≤ 8) bud env → EnvFreshAligned lkenv env →
      Spec.VEnv.empty.LE env →
      LkAddDeclSeqPreB Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal ds bud lkenv env m →
      lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
        (fun mEnd =>
          Qfinal mEnd ∧
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
            den.denEnv mEnd envPtr lkenv' ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] p
                (.const stdFalseName [])))
        (ds.map Prod.fst) m
  | [], bud, lkenv, env, m, hDen, htr, hwfB, hal, hle, hQ =>
      ⟨hQ, bud, lkenv, env, hDen, hwfB, htr, hal, hle,
        fun hF => venv_wfStd3_consistent_bounded hwfB hF⟩
  | (declPtr, decl) :: rest, bud, lkenv, env, m, hDen, htr, hwfB, hal, hle,
      ⟨hpol, hstep, hPre⟩ => by
      have hwp := lk_env_add_decl_tr_cic_sound_bounded hΨm hcs htr hwfB hal hpol hstep hDen hPre
      refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
      rintro ⟨rc, ⟨⟩⟩ m' ⟨⟨hSq, hNext⟩, hOut⟩
      refine ⟨hSq, fun hrc => ?_⟩
      obtain ⟨bud', lkenv', env', hDen', hout⟩ := hOut hrc
      exact lk_env_add_decl_seq_aux_bounded hΨm hcs rest bud' lkenv' env' m' hDen'
        hout.2.1 hout.1 hout.2.2.1 (Spec.VEnv.le_trans hle hout.2.2.2.1)
        (hNext hrc bud' lkenv' env' hDen' hout)

/-- **Master Folded Soundness & Consistency Theorem (Bounded `Sort 0 .. Sort 8`, `0` EXTRA
HYPOTHESES BEYOND `std3`!)**:
starting from empty `LkEnv` (`{}`) and `Spec.VEnv.empty` (`upstream_env == NULL`) and folding ANY
`TrEnv'`-preserving sequence `ds` of compiled `lk_env_add_decl` calls inside `600`-fn
`lkAddDeclIndFullMod`, whenever every declaration is accepted (`rc = 0#32`), the final state
satisfies `WFStd3B (fun k => k ≤ 8) bud' env'`, `TrEnv' lkenv' env'`, `EnvFreshAligned`, and
`¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] p (.const stdFalseName [])`.
For Phase 2 nested inductives, compose the final state with
`lk_env_add_decl_nested_sound_bounded`. -/
theorem lk_env_add_decl_seq_cic_sound_bounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {rt pool envPtr opsPtr : BitVec 64}
    {stepQ : BitVec 64 → Post [i32]} {Qfinal : Mem 64 → Prop}
    {ds : List (BitVec 64 × LkDecl)} {m0 : Mem 64}
    (hDen0 : den.denEnv m0 envPtr {})
    (hPre : LkAddDeclSeqPreB Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
      ds VBudget.empty {} Spec.VEnv.empty m0) :
    lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
      (fun mEnd =>
        Qfinal mEnd ∧
        ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
          den.denEnv mEnd envPtr lkenv' ∧
          WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' lkenv' env' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] p
              (.const stdFalseName [])))
      (ds.map Prod.fst) m0 :=
  lk_env_add_decl_seq_aux_bounded hΨm hcs ds VBudget.empty {} Spec.VEnv.empty m0 hDen0
    trEnv'_empty .empty envFreshAligned_empty (Spec.VEnv.le_refl _) hPre

/-- Postcondition monotonicity of `lkAddDeclSeqWpRoInd`. -/
theorem lkAddDeclSeqWpRoInd_mono {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rt pool envPtr opsPtr : BitVec 64} {stepQ : BitVec 64 → Post [i32]}
    {Q1 Q2 : Mem 64 → Prop} {ds : List (BitVec 64)} {m : Mem 64}
    (hQ : ∀ m', Q1 m' → Q2 m')
    (h : lkAddDeclSeqWpRoInd ro Γ Ψ rt pool envPtr opsPtr stepQ Q1 ds m) :
    lkAddDeclSeqWpRoInd ro Γ Ψ rt pool envPtr opsPtr stepQ Q2 ds m := by
  induction ds generalizing m with
  | nil => exact hQ m h
  | cons _ _ ih =>
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ x => x)
      (fun _ _ _ _ _ _ _ x => x) (fun ⟨rc, ⟨⟩⟩ m' ⟨hs, hn⟩ => ⟨hs, fun hr => ih (hn hr)⟩)
      (fun _ _ _ _ x => x) _ _ h

end

private theorem lkDeclCicBridge_std3_bundle : True := by
  let _ := @lk_env_add_decl_cic_sound_unbounded
  let _ := @lk_env_add_decl_cic_sound_bounded
  let _ := @lk_env_add_decl_tr_cic_sound_unbounded
  let _ := @lk_env_add_decl_tr_cic_sound_bounded
  let _ := @lk_env_add_decl_nested_sound_unbounded.{0}
  let _ := @lk_env_add_decl_nested_sound_bounded
  let _ := @lk_env_add_decl_seq_cic_sound_unbounded.{0}
  let _ := @lk_env_add_decl_seq_cic_sound_bounded
  let _ := @lkAddDeclSeqWpRoInd_mono
  trivial

#assert_std3 lkDeclCicBridge_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
