/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpLift
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Real-`sfDecRealSpec` `sf3bEnvAt` Lifting, Zone `AddDecl` Walkers & Decode↔Sem Reconciliation
(`SingleFile/UnivArenaSnapWpZoneLift`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) Round-3 bridge closing `[P0-R2-2]` & `[P0-R2-3]`:

1. **Real-`sfDecRealSpec` `sf3bEnvAt` Lifting & `sfCheckDeclHooksInSpec_le_realOut`:**
   - Lifts `lean__add_decl_tc_{check,ensure_sort}`, `lean__check_constant_val`,
     `lean__check_val_has_type`, `lean__add_{axiom,defn,thm}`, and `lk_env_add_quot`
     (`sfEnvAddQuot0Spec`) into `sf3bEnvAt ... sfAdPre20` using real conjunctive `sfDecRealSpec`.
   - Proves `sf3bEnvAt_has_env_add_decl0` and unconditional `sfCheckDeclHooksInSpec_le_realOut`
     with **ZERO `SfDeclStepWfAt`**, **ZERO `ExtraLivePinSafe`**, **ZERO universal `(H, Frame)`**,
     and **ZERO `c0MheapFreeCap64Spec`**!
2. **Zone `axDecl`/`defnDecl`/`thmDecl` Soundness (`0` `ExtraLivePinSafe`!):**
   - `sfOpsDenZone_dec_preserves_env`, `sfLeanCheckConstantValRealSpec_castB_sound_zone`,
     `sfLeanCheckValHasTypeRealSpec_castB_sound_zone`, and `sfEnvStoreConst0_walk_zone`.
3. **Decode↔Semantic Reconciliation (`sfJointDecodeSem_reconcile`):**
   - Given `lkDecodeModel.inv rt st' ... ⋆ envData'.mem st' envRaw` (from `SF-E2b`'s `Q_safe`) AND
     `SfEnvLiveCoreAt rt H_sem' envRaw lkenv' ...` at the SAME memory `m'`, reconciles
     `envData'.slots = slots'`, `allocSz = allocCap (cap' * 32)`, and transfers `LiveNameIn` /
     `LiveCInfoIn` into `st'.1` to produce `SfZoneEnvCoreAt rt st'.1 st'.2 envRaw lkenv' ...`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneLift

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Spec Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsCoreAlgExprEq2 Core.Abstract Core.Cert Core.FullCert
open Env.Decl Env.Environment Env.Quot Env.AddDecl Env.Spec Env.ProofsDecl Env.ProofsUpstreamBase
open Env.ProofsEnv Env.ProofsEnvMut Env.Cert Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Env.QuotProofs Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveWp5 Env.InductiveCicBridge
open Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.State
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono
open Kernel Wp Wp2 FullWpBadHdr FullWpL1Env FullWpL1Check FullWpL2Api
open FullWpCanon hiding sfCanonΓ_of_L1
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclCoreWpBase
open UnivAddDeclCoreWpQuotWl
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpDec
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaSnapWpExprBase UnivArenaSnapWpExpr
open UnivArenaSnapWpCleanCore UnivArenaSnapWpBase UnivArenaSnapWpLift
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpZoneLift leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfQuotWpEnv sfCanonΓL1 sfCanonΓ1b sfCanonΓ2
  sfCanonΓ3aPre sfCanonΓ3a sfCanonΓ3bPre sfCanonΓ sfDecRealSpec

private theorem qCps_to_spec_l {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : Env.QuotProofs.lkCps S xs K m) : S xs m K (fun _ _ _ _ => False) := h

private theorem spec_to_qCps_l {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : S xs m K (fun _ _ _ _ => False)) : Env.QuotProofs.lkCps S xs K m := h

private theorem tCps_to_spec_l {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : TypeChecker.EngineWpState.lkCps S xs K m) :
    S xs m K (fun _ _ _ _ => False) := h

private theorem spec_to_tCps_l {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : S xs m K (fun _ _ _ _ => False)) :
    TypeChecker.EngineWpState.lkCps S xs K m := h

private meta def elemMatchesL (h target : Lean.Expr) : Lean.MetaM Bool := do
  let h' := h.consumeMData; let t' := target.consumeMData
  if h' == t' then return true
  if t'.isAppOfArity ``SpecEntry.mk 5 then
    let tNm := (t'.getArg! 0).consumeMData
    let hU ← if h'.isConst then do
        match ← Lean.Meta.unfoldDefinition? h' with
        | some e => pure e.consumeMData
        | none => pure h'
      else pure h'
    if hU.isAppOfArity ``SpecEntry.mk 5 && (hU.getArg! 0).consumeMData == tNm then return true
  return false

private meta def findMemProofL (u : Lean.Level) (elTy target : Lean.Expr) :
    Nat → Lean.Expr → Lean.MetaM (Option Lean.Expr)
  | 0, _ => return none
  | fuel + 1, l0 => do
    let l := l0.consumeMData
    if let .letE _ _ val body _ := l then
      return ← findMemProofL u elTy target fuel (body.instantiate1 val)
    else if l.isAppOfArity ``HAppend.hAppend 6 then
      let a := l.getArg! 4; let b := l.getArg! 5
      if let some p ← findMemProofL u elTy target fuel a then
        return some (Lean.mkApp5 (.const ``List.mem_append_left [u]) elTy target a b p)
      if let some p ← findMemProofL u elTy target fuel b then
        return some (Lean.mkApp5 (.const ``List.mem_append_right [u]) elTy target a b p)
      return none
    else if l.isAppOfArity ``List.append 3 then
      let a := l.getArg! 1; let b := l.getArg! 2
      if let some p ← findMemProofL u elTy target fuel a then
        return some (Lean.mkApp5 (.const ``List.mem_append_left [u]) elTy target a b p)
      if let some p ← findMemProofL u elTy target fuel b then
        return some (Lean.mkApp5 (.const ``List.mem_append_right [u]) elTy target a b p)
      return none
    else if l.isAppOfArity ``List.cons 3 then
      let h := l.getArg! 1; let t := l.getArg! 2
      if ← elemMatchesL h target then
        return some (Lean.mkApp3 (.const ``List.mem_cons_self [u]) elTy target t)
      if let some p ← findMemProofL u elTy target fuel t then
        return some (Lean.mkApp5 (.const ``List.mem_cons_of_mem [u]) elTy h target t p)
      return none
    else if l.isAppOf ``List.nil then return none
    else if l.isAppOfArity ``LeanQbe.T.Module.fns 1 then
      if let some m' ← Lean.Meta.unfoldDefinition? (l.getArg! 0) then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← findMemProofL u elTy target fuel (m'.getAppArgs[0]!)
      return none
    else if let .proj _ 0 m := l then
      if let some m' ← Lean.Meta.unfoldDefinition? m then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← findMemProofL u elTy target fuel (m'.getAppArgs[0]!)
      return none
    else if l.isConst then
      if let some l' ← Lean.Meta.unfoldDefinition? l then
        return ← findMemProofL u elTy target fuel l'
      return none
    else return none

private meta def flattenConsL (fuel : Nat) (e0 : Lean.Expr) :
    Lean.MetaM (Option (List Lean.Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let e := e0.consumeMData
    if e.isAppOf ``List.nil then return some []
    else if e.isAppOfArity ``List.cons 3 then
      let some tl ← flattenConsL fuel (e.getArg! 2) | return none
      return some (e.getArg! 1 :: tl)
    else if e.isAppOfArity ``HAppend.hAppend 6 then
      let some a ← flattenConsL fuel (e.getArg! 4) | return none
      let some b ← flattenConsL fuel (e.getArg! 5) | return none
      return some (a ++ b)
    else if e.isAppOfArity ``List.append 3 then
      let some a ← flattenConsL fuel (e.getArg! 1) | return none
      let some b ← flattenConsL fuel (e.getArg! 2) | return none
      return some (a ++ b)
    else if e.isConst then
      if let some e' ← Lean.Meta.unfoldDefinition? e then
        return ← flattenConsL fuel e'
      return none
    else return none

private meta def mkListExprL (u : Lean.Level) (elTy : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => Lean.mkApp (.const ``List.nil [u]) elTy
  | x :: xs => Lean.mkApp3 (.const ``List.cons [u]) elTy x (mkListExprL u elTy xs)

private meta def proveSublistLinearL (u : Lean.Level) (elTy : Lean.Expr) :
    List Lean.Expr → List Lean.Expr → Option Lean.Expr
  | [], [] => some (Lean.mkApp (.const ``List.Sublist.slnil [u]) elTy)
  | [], y :: ys => do
    let p ← proveSublistLinearL u elTy [] ys
    return Lean.mkApp5 (.const ``List.Sublist.cons [u]) elTy
      (mkListExprL u elTy []) (mkListExprL u elTy ys) y p
  | _ :: _, [] => none
  | x :: xs, y :: ys =>
    if x.consumeMData == y.consumeMData then do
      let p ← proveSublistLinearL u elTy xs ys
      return Lean.mkApp5 (.const ``List.Sublist.cons_cons [u]) elTy
        (mkListExprL u elTy xs) (mkListExprL u elTy ys) y p
    else do
      let p ← proveSublistLinearL u elTy (x :: xs) ys
      return Lean.mkApp5 (.const ``List.Sublist.cons [u]) elTy
        (mkListExprL u elTy (x :: xs)) (mkListExprL u elTy ys) y p

local elab "sub_spine_l" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  if !ty.isAppOfArity ``List.Sublist 3 then
    throwError "sub_spine_l: expected List.Sublist, got {ty}"
  let elTy := ty.getArg! 0; let lhs := ty.getArg! 1; let rhs := ty.getArg! 2
  let u ← Lean.Meta.getLevel elTy
  let u' := match u with | .succ v => v | _ => .zero
  let some xs ← flattenConsL 200 lhs | throwError "sub_spine_l: cannot flatten lhs"
  let some ys ← flattenConsL 200 rhs | throwError "sub_spine_l: cannot flatten rhs"
  let some pf ← pure (proveSublistLinearL u' elTy xs ys)
    | throwError "sub_spine_l: lhs is not an ordered sublist of rhs"
  g.assign pf

local elab "tbl_mem_l" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  if !ty.isAppOfArity ``Membership.mem 5 then
    throwError "tbl_mem_l: expected membership goal, got {ty}"
  let elTy := ty.getArg! 0; let listExpr := ty.getArg! 3; let target := ty.getArg! 4
  let u ← Lean.Meta.getLevel elTy
  let u' := match u with | .succ v => v | _ => .zero
  let some proof ← findMemProofL u' elTy target 500 listExpr
    | throwError "tbl_mem_l: could not find {target} in {listExpr}"
  g.assign proof

/-! ## 1. Real-`sfDecRealSpec` `AddDecl` C0 WPs & `sf3bEnvAt` Lifting -/

private theorem sf_ad_guard4_split_l {rt env decl : BitVec 64} {P Q G : Prop}
    (h : if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then P else Q)
    (h1 : rt = 0#64 → P → G) (h2 : rt ≠ 0#64 → env = 0#64 → P → G)
    (h3 : rt ≠ 0#64 → env ≠ 0#64 → decl = 0#64 → P → G)
    (h4 : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 ≠ 0#64 → P → G)
    (hok : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 = 0#64 → Q → G) : G := by
  by_cases hr : rt = 0#64; · exact h1 hr (by rwa [ite_eq_left (Or.inl hr)] at h)
  by_cases he : env = 0#64; · exact h2 hr he (by rwa [ite_eq_left (Or.inr (.inl he))] at h)
  by_cases hd : decl = 0#64
  · exact h3 hr he hd (by rwa [ite_eq_left (Or.inr (.inr (.inl hd)))] at h)
  by_cases hs : isTaggedScalar decl = true
  · exact h4 hr he hd ((isTaggedScalar_iff_and1_ne decl).mp hs)
      (by rwa [ite_eq_left (Or.inr (.inr (.inr hs)))] at h)
  have hnot : ¬ (rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true) := by
    rintro (rfl | rfl | rfl | hs') <;>
      first | exact hr rfl | exact he rfl | exact hd rfl | exact hs hs'
  exact hok hr he hd ((isTaggedScalar_false_iff_and1_eq decl).mp (Bool.eq_false_iff.mpr hs))
    (by rwa [ite_eq_right hnot] at h)

local macro "lad_guard4" h:ident : tactic =>
  `(tactic|
    (refine sf_ad_guard4_split_l $h (fun hr hp => by subst hr; sym => fsteps)
       (fun h1 he hp => by subst he; sym => fsteps)
       (fun h1 h2 hd hp => by subst hd; sym => fsteps)
       (fun h1 h2 h3 hand hp => by sym => fsteps) ?_;
     clear $h; intro h1 h2 h3 h4 $h:ident))
local macro "lrstep" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro _ _ $h))
local macro "lrbind" hFn:ident hM:term:max h:ident v:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨$v, ⟨⟩⟩ _ $h))
local macro "lrtry_void" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "lrtry_val" hFn:ident hM:term:max h:ident v:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $v, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "lrtry_bool" hFn:ident hM:term:max h:ident b:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $b, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))

private theorem lkFieldGetSpec_mono_l (i : Nat) : SpecMono (lkFieldGetSpec i) := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkCtorGetSpec_mono_l : SpecMono lkCtorGetSpec := by
  rintro ⟨p, i, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkScalarU8GetSpec_mono_l (off : Nat) : SpecMono (lkScalarU8GetSpec off) := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkExpectOkRcSpec_mono_l : SpecMono lkExpectOkRcSpec := by
  rintro ⟨_, e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkExpectOkRcSpec] at h ⊢
  by_cases he : e ≠ 0#32
  · rw [ite_eq_left he] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right he] at h ⊢; exact hi _ _ h

private theorem lkCheckDupUnivParamsSpec_mono_l : SpecMono lkCheckDupUnivParamsSpec := by
  rintro ⟨p, l, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckDupUnivParamsSpec] at h ⊢
  by_cases hl : l = 0#64
  · rw [ite_eq_left hl] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hl] at h ⊢; rcases h with ⟨xs, hxs, hq⟩; exact ⟨xs, hxs, hi _ _ hq⟩

private theorem lkCheckNoMVarNoFVarSpec_mono_l : SpecMono lkCheckNoMVarNoFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoMVarNoFVarSpec] at h ⊢
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨hdr, Rh, hm, hbr⟩; refine ⟨hdr, Rh, hm, ?_⟩
  by_cases h2 : hdr.tag.setWidth 32 = 2#32; · rw [ite_eq_left h2] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right h2] at hbr ⊢
  by_cases h11 : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h11] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right h11] at hbr ⊢
  by_cases hsz : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hsz] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hsz] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, hq⟩; exact ⟨d, Rd, hmd, hi _ _ hq⟩

private theorem lkCheckNoLooseBVarsSpec_mono_l : SpecMono lkCheckNoLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoLooseBVarsSpec] at h ⊢
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨hdr, Rh, hm, hbr⟩; refine ⟨hdr, Rh, hm, ?_⟩
  by_cases h1 : hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h1] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right h1] at hbr ⊢
  by_cases hsz : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hsz] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hsz] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, hq⟩; exact ⟨d, Rd, hmd, hi _ _ hq⟩

private theorem lkTcIsPropSpec_mono_l {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (Env.AddDeclProofs.lkTcIsPropSpec Ψ) := by
  rintro ⟨rt, ops, env, saf, ty, ⟨⟩⟩ m Q1 Q2 _ _ ⟨f, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨f, tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk1 mw hmw) ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩; refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr

private theorem lkTcIsDefEqSpec_mono_l {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (Env.AddDeclProofs.lkTcIsDefEqSpec Ψ) := by
  rintro ⟨rt, ops, env, saf, t, s, ⟨⟩⟩ m Q1 Q2 _ _ ⟨f, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨f, tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk1 mw hmw) ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩; refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr

private theorem sf_lean__add_decl_tc_check_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" sfDecRealSpec) :
    ∀ xs m Q X, sfTcExprCallRealSpec Ψ 0#64 13#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_check.body xs m Q X := by
  dsimp [lean__add_decl_tc_check]; rintro ⟨rt, ops, env, safety, e, lps, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_check_body
  rcases h with ⟨chkFn, tcCtx, oldE, R1, hm1, hk1⟩; rw [BitVec.add_zero] at hm1
  sym => fsteps; ftactic =>
  rename_i mw hmw
  refine wpRoInd_callInd (hk1 mw (by rw [BitVec.add_zero]; framecalc using hmw)) ?_
  clear hk1 hm1 hmw R1 tcCtx oldE chkFn; rintro ⟨raw, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

private theorem sf_lean__add_decl_tc_ensure_sort_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" sfDecRealSpec) :
    ∀ xs m Q X, sfTcExprCallRealSpec Ψ 8#64 7#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_ensure_sort.body xs m Q X := by
  dsimp [lean__add_decl_tc_ensure_sort]; rintro ⟨rt, ops, env, safety, se, oe, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_ensure_sort_body
  rcases h with ⟨esFn, tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  rename_i mw hmw; refine wpRoInd_callInd (hk1 mw (by framecalc using hmw)) ?_
  clear hk1 hm1 hmw R1 tcCtx oldE esFn; rintro ⟨raw, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

private theorem sf_lean__check_constant_val_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hDec : Γ.Has "lk_dec" sfDecRealSpec) (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hChkNm : Γ.Has "lk_check_name" sfCheckNameLocalSpec)
    (hDup : Γ.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec)
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" sfExprCheckStructuralGenSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (sfTcExprCallRealSpec Ψ 0#64 13#32))
    (hEs : Γ.Has "lean__add_decl_tc_ensure_sort" (sfTcExprCallRealSpec Ψ 8#64 7#32)) :
    ∀ xs m Q X, sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_constant_val.body xs m Q X := by
  dsimp [lean__check_constant_val]; rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_constant_val_body
  dsimp only [sfLeanCheckConstantValRealSpec] at h
  lad_guard4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, esFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hef : esFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  lrstep hNm (lkFieldGetSpec_mono_l 0) hbr; lrstep hLps (lkFieldGetSpec_mono_l 1) hbr
  lrstep hTy (lkFieldGetSpec_mono_l 2) hbr; lrstep hChkNm sfCheckNameLocalSpec_mono hbr
  lrtry_void hOk lkExpectOkRcSpec_mono_l hbr; sym => fsteps; ftactic =>
  lrstep hDup lkCheckDupUnivParamsSpec_mono_l hbr
  lrtry_void hOk lkExpectOkRcSpec_mono_l hbr; sym => fsteps; ftactic =>
  lrstep hStruct sfExprCheckStructuralGenSpec_mono hbr
  lrtry_void hOk lkExpectOkRcSpec_mono_l hbr; sym => fsteps; ftactic =>
  lrstep hMv lkCheckNoMVarNoFVarSpec_mono_l hbr
  lrtry_void hOk lkExpectOkRcSpec_mono_l hbr; sym => fsteps; ftactic =>
  lrstep hLb lkCheckNoLooseBVarsSpec_mono_l hbr
  lrtry_void hOk lkExpectOkRcSpec_mono_l hbr; sym => fsteps; ftactic =>
  lrtry_val hChk (sfTcExprCallRealSpec_mono hΨm 0#64 13#32) hbr sortE; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hEs (sfTcExprCallRealSpec_mono hΨm 8#64 7#32) hbr ?_; clear hbr
  rintro ⟨ok2, ens, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  lrstep hDec sfDecRealSpec_mono hbr
  exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ _ => by sym => fsteps

private theorem sf_lean__check_val_has_type_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hDec : Γ.Has "lk_dec" sfDecRealSpec) (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" sfExprCheckStructuralGenSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (sfTcExprCallRealSpec Ψ 0#64 13#32))
    (hDeq : Γ.Has "lean__add_decl_tc_is_def_eq" (Env.AddDeclProofs.lkTcIsDefEqSpec Ψ)) :
    ∀ xs m Q X, sfLeanCheckValHasTypeRealSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_val_has_type.body xs m Q X := by
  dsimp [lean__check_val_has_type]; rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_val_has_type_body; dsimp only [sfLeanCheckValHasTypeRealSpec] at h
  lad_guard4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hdf : deqFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  lrstep hStruct sfExprCheckStructuralGenSpec_mono hbr
  lrtry_void hOk lkExpectOkRcSpec_mono_l hbr; sym => fsteps; ftactic =>
  lrstep hMv lkCheckNoMVarNoFVarSpec_mono_l hbr
  lrtry_void hOk lkExpectOkRcSpec_mono_l hbr; sym => fsteps; ftactic =>
  lrstep hLb lkCheckNoLooseBVarsSpec_mono_l hbr
  lrtry_void hOk lkExpectOkRcSpec_mono_l hbr; sym => fsteps; ftactic =>
  lrstep hLps (lkFieldGetSpec_mono_l 1) hbr; lrstep hTy (lkFieldGetSpec_mono_l 2) hbr
  lrtry_val hChk (sfTcExprCallRealSpec_mono hΨm 0#64 13#32) hbr valTy; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDeq (lkTcIsDefEqSpec_mono_l hΨm) hbr ?_; clear hbr
  rintro ⟨ok2, deq, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; cases deq
  · sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ hq => by
        simp only [↓reduceIte] at hq; sym => fsteps
  sym => fsteps; ftactic =>
    exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ hq => by
      simp only [Bool.true_eq_false, ↓reduceIte] at hq; sym => fsteps

private theorem sf_lean__add_axiom_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAxU : Γ.Has "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" sfEnvStoreConstLocalSpec)
    (hChkCv : Γ.Has "lean__check_constant_val"
      (sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec)) :
    ∀ xs m Q X,
      sfLeanAddAxiomGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_axiom.body xs m Q X := by
  dsimp [lean__add_axiom]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_axiom_body; dsimp only [sfLeanAddAxiomGenRealSpec] at h
  lad_guard4 h; sym => fsteps; ftactic =>
  lrbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 0#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk0 : k = 0#32 := Classical.not_not.mp hk; subst hk0
  sym => fsteps; ftactic =>
  lrstep hVal (lkFieldGetSpec_mono_l 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    lrstep hGet lkCtorGetSpec_mono_l h; sym => fsteps; ftactic =>
    lrbind hAxU (lkScalarU8GetSpec_mono_l 8) h iu
    by_cases hiu : iu ≠ 0#32
    · rw [ite_eq_left hiu] at h; sym => fsteps; ftactic =>
      lrtry_void hChkCv (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono) h
      sym => fsteps; ftactic =>
      exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq
    rw [ite_eq_right hiu] at h; have hiu0 : iu = 0#32 := Classical.not_not.mp hiu; subst hiu0
    sym => fsteps; ftactic =>
    lrtry_void hChkCv (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono) h
    sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
  subst hchk0; sym => fsteps; ftactic =>
  exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq

private theorem sf_lean__add_defn_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" sfEnvStoreConstLocalSpec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec)
    (hChkCv : Γ.Has "lean__check_constant_val"
      (sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec))
    (hChkVal : Γ.Has "lean__check_val_has_type" (sfLeanCheckValHasTypeRealSpec Ψ)) :
    ∀ xs m Q X,
      sfLeanAddDefnGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_defn.body xs m Q X := by
  dsimp [lean__add_defn]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_defn_body; dsimp only [sfLeanAddDefnGenRealSpec] at h
  lad_guard4 h; sym => fsteps; ftactic =>
  lrbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 1#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk1 : k = 1#32 := Classical.not_not.mp hk; subst hk1
  sym => fsteps; ftactic =>
  lrstep hVal (lkFieldGetSpec_mono_l 0) h; lrstep hGet lkCtorGetSpec_mono_l h
  lrstep hDefV (lkFieldGetSpec_mono_l 1) h; lrbind hSaf (lkScalarU8GetSpec_mono_l 32) h safety
  by_cases hs0 : safety = 0#32
  · rw [ite_eq_left hs0] at h; subst hs0
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
      lrtry_void hChkCv (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono) h
      sym => fsteps; ftactic =>
      lrtry_void hStore sfEnvStoreConstLocalSpec_mono h; rw [ite_eq_left hchk] at h
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hChkVal (sfLeanCheckValHasTypeRealSpec_mono hΨm) h ?_; clear h
      rintro ⟨ok, e, ⟨⟩⟩ _ h; cases ok
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
          lrstep hCvNm (lkFieldGetSpec_mono_l 0) h
          exact wpRoInd_call_m hErase lkEnvEraseSpec_mono h fun _ _ _ => by sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps
    rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
    sym => fsteps; ftactic =>
    lrtry_void hStore sfEnvStoreConstLocalSpec_mono h
    simp only [not_true_eq_false, ↓reduceIte] at h; sym => fsteps
  rw [ite_eq_right hs0] at h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    lrtry_void hChkCv (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono) h
    sym => fsteps; ftactic =>
    lrtry_void hChkVal (sfLeanCheckValHasTypeRealSpec_mono hΨm) h; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq

private theorem sf_lean__add_thm_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hCvTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" sfEnvStoreConstLocalSpec)
    (hIsProp : Γ.Has "lean__add_decl_tc_is_prop" (Env.AddDeclProofs.lkTcIsPropSpec Ψ))
    (hChkCv : Γ.Has "lean__check_constant_val"
      (sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec))
    (hChkVal : Γ.Has "lean__check_val_has_type" (sfLeanCheckValHasTypeRealSpec Ψ)) :
    ∀ xs m Q X,
      sfLeanAddThmGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_thm.body xs m Q X := by
  dsimp [lean__add_thm]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_thm_body; dsimp only [sfLeanAddThmGenRealSpec] at h
  lad_guard4 h; sym => fsteps; ftactic =>
  lrbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk2 : k = 2#32 := Classical.not_not.mp hk; subst hk2
  sym => fsteps; ftactic =>
  lrstep hVal (lkFieldGetSpec_mono_l 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h
    by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
    rw [ite_eq_right ho] at h; rcases h with ⟨ipFn, R0, hm0, hbr⟩
    by_cases hip : ipFn = 0#64; · rw [ite_eq_left hip] at hbr; subst hip; sym => fsteps
    rw [ite_eq_right hip] at hbr; sym => fsteps; ftactic =>
    clear R0 hm0
    lrstep hGet lkCtorGetSpec_mono_l hbr; lrstep hCvTy (lkFieldGetSpec_mono_l 2) hbr
    lrstep hThmV (lkFieldGetSpec_mono_l 1) hbr
    lrtry_void hChkCv (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono) hbr
    sym => fsteps; ftactic =>
    lrtry_bool hIsProp (lkTcIsPropSpec_mono_l hΨm) hbr isP
    cases isP
    · simp only [↓reduceIte] at hbr; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
    lrtry_void hChkVal (sfLeanCheckValHasTypeRealSpec_mono hΨm) hbr; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono hbr fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq

-- `sfQuotWpEnv` & `sfL1WpEnv` lookups for `sf3bEnvAt` lifting
private theorem qHasCore_l (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn)
    (hf1 : f ∈ sfCoreNoEmFns) (hf2 : !sfCoreDead25.contains f.name = true)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : f.name = nm) (ha : f.as = as) (hb : f.rs = bs)
    (hs : (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkCoreFullCertSpecs) :
    sfQuotWpEnv.Has nm S := by
  subst hn; subst ha; subst hb
  exact fun xs m Q X h => sfQuotWpEnv_embeds_coreFullCert hnd f (List.mem_filter.mpr ⟨hf1, hf2⟩)
    xs m Q X X (Env.Sat.has_of_noExit_false lkCoreFullCertEnv_sat hs rfl xs m Q X h)

private theorem qHasDecl_l (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn)
    (hf1 : f ∈ sfEnvDeclPrefixFns) (hf2 : !sfEnvDeclDead26.contains f.name = true)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : f.name = nm) (ha : f.as = as) (hb : f.rs = bs)
    (hs : (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkEnvCertSpecs) :
    sfQuotWpEnv.Has nm S := by
  subst hn; subst ha; subst hb
  exact fun xs m Q X h => sfQuotWpEnv_embeds_envDeclCert hnd f (List.mem_filter.mpr ⟨hf1, hf2⟩)
    xs m Q X X (Env.Sat.has_of_noExit_false lkEnvCertEnv_sat hs rfl xs m Q X h)

private theorem qHasQb_l (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn)
    (hf1 : f ∈ lkQuotBuildCertMod.fns) (hf2 : !sfCoreDead25.contains f.name = true)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : f.name = nm) (ha : f.as = as) (hb : f.rs = bs)
    (hs : (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkQuotBuildCertSpecs) :
    sfQuotWpEnv.Has nm S := by
  subst hn; subst ha; subst hb
  have hSat : lkQuotBuildCertEnv.Sat lkQuotBuildCertSpecs :=
    Env.Sat.ofTable
      (nodup_of_checkAcyclicTrie lkQuotBuildCertMod_checkAcyclicTrie
        (by have h := congrArg (List.map Prod.fst) lkQuotBuildCertSpecs_sigs
            simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))
      fun _ h => h
  exact fun xs m Q X h => sfQuotWpEnv_embeds_quotBuildCert hnd f (List.mem_filter.mpr ⟨hf1, hf2⟩)
    xs m Q X X (Env.Sat.has_of_noExit_false hSat hs rfl xs m Q X h)

private theorem list_sub_filt_l {α : Type _} (p : α → Bool) (a : List α) {b : List α}
    (h : b.filter p = a) : List.Sublist a b := h ▸ List.filter_sublist

private theorem quotPre_sub6_l {c d ec er sc q : List Fn}
    (hC : List.Sublist c lkCoreFullMod.fns) (hD : List.Sublist d lkDecl_fns)
    (hEC : List.Sublist ec lkSfEnvLocalCore_fns) (hER : List.Sublist er lkSfEnvLocalRt_fns)
    (hS : List.Sublist sc lkStd3CleanCache_fns) (hQ : List.Sublist q lkQuot_fns) :
    List.Sublist (c ++ d ++ ec ++ er ++ sc ++ q) sfQuotPrefixRawFns :=
  ((((hC.append hD).append hEC).append hER).append hS).append hQ

private theorem core_sub3_l {mh obj nm : List Fn} (h1 : List.Sublist mh c0MultiHeapMod.fns)
    (h2 : List.Sublist obj lkObj_fns) (h3 : List.Sublist nm lkName_fns) :
    List.Sublist (mh ++ obj ++ nm) lkCoreFullMod.fns := by
  have hM : List.Sublist (mh ++ obj) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have hL := (h1.append (List.nil_sublist lkMpzLimbPrims)).append h2
    rw [List.append_nil] at hL; exact hL.trans (List.sublist_append_left _ _)
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  refine List.Sublist.trans (hM.append h3) ?_
  iterate 7 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.refl _

private theorem core_sub5_l {mh obj mpz nm lvl exprEq : List Fn}
    (h1 : List.Sublist mh c0MultiHeapMod.fns) (h2 : List.Sublist obj lkObj_fns)
    (h3 : List.Sublist mpz lkMpz_fns) (h4 : List.Sublist nm lkName_fns)
    (h5 : List.Sublist lvl lkLevel_fns) (h6 : List.Sublist exprEq lkExprEq_fns) :
    List.Sublist (mh ++ obj ++ mpz ++ nm ++ lvl ++ exprEq) lkCoreFullMod.fns := by
  have hM : List.Sublist (mh ++ obj ++ mpz) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have hL := (h1.append (List.nil_sublist lkMpzLimbPrims)).append h2
    rw [List.append_nil] at hL; exact hL.append h3
  have hL : List.Sublist (mh ++ obj ++ mpz ++ nm ++ lvl) lkLevelMod.fns := by
    dsimp only [lkLevelMod, lkNameMod]; exact (hM.append h4).append h5
  have hE : List.Sublist (mh ++ obj ++ mpz ++ nm ++ lvl) lkExprMod.fns := by
    dsimp only [lkExprMod]; exact hL.trans (List.sublist_append_left _ _)
  have hEq : List.Sublist (mh ++ obj ++ mpz ++ nm ++ lvl ++ exprEq) lkExprEqMod.fns := by
    dsimp only [lkExprEqMod]; exact (hE.trans (List.sublist_append_left _ _)).append h6
  dsimp only [lkCoreFullMod]
  refine List.Sublist.trans hEq ?_
  iterate 3 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.refl _

private theorem sc_flag_sub_l {fs : List Fn} (h : List.Sublist fs lkStd3CleanFlags_fns) :
    List.Sublist fs lkStd3CleanCache_fns :=
  (h.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)

private def sfEnvFindRawFn_l : Fn := { lk_sf_env_find_local with name := "lk_env_find_raw" }
private def sfEnvInsertCoreFn_l : Fn :=
  { lk_sf_env_insert_core_local with name := "lk_env_insert_core" }

private def sfEnvFilter_l (f : Fn) : Bool :=
  f.name != "lk_env_attach_upstream" && f.name != "lk_env_detach_upstream"

private def sfEnvMap_l (f : Fn) : Fn :=
  if f.name == "lk_env_is_quot_init" then { lk_sf_env_is_quot_init with name := f.name }
  else if f.name == "lk_env_trust_level" then { lk_sf_env_trust_level with name := f.name }
  else if f.name == "lk_env_find_raw" then { lk_sf_env_find_local with name := f.name }
  else if f.name == "lk_env_insert_core" then
    { lk_sf_env_insert_core_local with name := f.name }
  else f

private theorem sfEnvCore_sub_of_env_l {xs ys : List Fn}
    (hsub : List.Sublist xs lkEnv_fns) (hfilt : xs.filter sfEnvFilter_l = xs)
    (hmap : xs.map sfEnvMap_l = ys) : List.Sublist ys lkSfEnvLocalCore_fns := by
  have h1 := (hsub.filter sfEnvFilter_l).map sfEnvMap_l
  rw [hfilt, hmap] at h1
  exact h1.trans (List.sublist_append_right _ _)

private theorem q_name_eq_l (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec := by
  have hMpz : List.Sublist [lk_nat_beq] lkMpz_fns := by sub_spine_l
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns := by sub_spine_l
  have hNm : List.Sublist [lk_string_eq, lk_name_hash, lk_name_eq] lkName_fns := by sub_spine_l
  have hNb : sfQuotWpEnv.Has "lk_nat_beq" lkNatBeqRoSpec :=
    sfQuotWp_has_of_sub hnd (callees := []) (f := lk_nat_beq)
      (by simpa only [List.nil_append, List.append_nil, List.cons_append] using
        (quotPre_sub6_l (core_sub5_l (List.nil_sublist _) (List.nil_sublist _)
          hMpz (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _))
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _)))
      (by t_kernel_rfl) lk_nat_beq_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_nat_beq_ro_wp _ xs m Q _ hs)
  exact sfQuotWp_has_of_sub hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq, lk_name_hash]) (f := lk_name_eq)
    (by simpa only [List.nil_append, List.append_nil, List.cons_append] using
      (quotPre_sub6_l (core_sub5_l (List.nil_sublist _) hObj hMpz hNm
          (List.nil_sublist _) (List.nil_sublist _))
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _)))
    (by t_kernel_rfl) lk_name_eq_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => Env.ProofsUpstreamBase.lk_name_eq_wp _
      (qHasCore_l hnd lk_name_hash (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
      (qHasCore_l hnd lk_obj_tag (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
      (qHasCore_l hnd lk_ctor_get (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
      (qHasCore_l hnd lk_string_eq (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
      hNb xs m Q _ hs)

private theorem q_contains_l (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_contains" lkSfEnvContainsLocalSpec := by
  have hnF : lk_env_find_raw.name = "lk_env_find_raw" := rfl
  have hnC : lk_env_contains.name = "lk_env_contains" := rfl
  have hNm2 : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns := by sub_spine_l
  have hSubF : List.Sublist [sfEnvFindRawFn_l] lkSfEnvLocalCore_fns :=
    sfEnvCore_sub_of_env_l (xs := [lk_env_find_raw]) (by sub_spine_l)
      (by simp only [List.filter_cons, List.filter_nil, sfEnvFilter_l, hnF]; rfl)
      (by simp only [List.map_cons, List.map_nil, sfEnvMap_l, hnF]; rfl)
  have hSubFC : List.Sublist [sfEnvFindRawFn_l, lk_env_contains] lkSfEnvLocalCore_fns :=
    sfEnvCore_sub_of_env_l (xs := [lk_env_find_raw, lk_env_contains]) (by sub_spine_l)
      (by simp only [List.filter_cons, List.filter_nil, sfEnvFilter_l, hnF, hnC]; rfl)
      (by simp only [List.map_cons, List.map_nil, sfEnvMap_l, hnF, hnC]; rfl)
  have hFd : sfQuotWpEnv.Has "lk_env_find_raw" lkSfEnvFindLocalSpec :=
    sfQuotWp_has_of_sub hnd (callees := [lk_name_hash, lk_name_eq]) (f := sfEnvFindRawFn_l)
      (by simpa only [List.nil_append, List.append_nil, List.cons_append] using
        (quotPre_sub6_l (core_sub3_l (List.nil_sublist _) (List.nil_sublist _) hNm2)
          (List.nil_sublist _) hSubF (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _)))
      (by t_kernel_rfl) lk_sf_env_find_local_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_env_find_local_wp _
        (qHasCore_l hnd lk_name_hash (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (q_name_eq_l hnd) xs m Q _ hs)
  exact sfQuotWp_has_of_sub hnd (callees := [sfEnvFindRawFn_l]) (f := lk_env_contains)
    (by simpa only [List.nil_append, List.append_nil, List.cons_append] using
      (quotPre_sub6_l (List.nil_sublist _) (List.nil_sublist _) hSubFC
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)))
    (by t_kernel_rfl) lk_env_contains_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => sf_lk_env_contains_local_wp _ hFd xs m Q _ hs)

private theorem q_ins_core_l (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_insert_core" lkSfEnvInsertCoreLocalSpec := by
  have hnR : lk_env_rehash.name = "lk_env_rehash" := rfl
  have hnS : lk_env_insert_slot.name = "lk_env_insert_slot" := rfl
  have hnI : lk_env_insert_core.name = "lk_env_insert_core" := rfl
  have hMh2 : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
    list_sub_filt_l (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free")
      [c0_mheap_malloc, c0_mheap_free] rfl
  have hInc1 : List.Sublist [lk_inc] lkObj_fns := by sub_spine_l
  have hObj2 : List.Sublist [lk_inc, lk_dec] lkObj_fns := by sub_spine_l
  have hNm2 : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns := by sub_spine_l
  have hDecl2 : List.Sublist [lk_cinfo_kind, lk_cinfo_name] lkDecl_fns := by sub_spine_l
  have hSubR : List.Sublist [lk_env_rehash] lkSfEnvLocalCore_fns :=
    sfEnvCore_sub_of_env_l (xs := [lk_env_rehash]) (by sub_spine_l)
      (by simp only [List.filter_cons, List.filter_nil, sfEnvFilter_l, hnR]; rfl)
      (by simp only [List.map_cons, List.map_nil, sfEnvMap_l, hnR]; rfl)
  have hSubS : List.Sublist [lk_env_insert_slot] lkSfEnvLocalCore_fns :=
    sfEnvCore_sub_of_env_l (xs := [lk_env_insert_slot]) (by sub_spine_l)
      (by simp only [List.filter_cons, List.filter_nil, sfEnvFilter_l, hnS]; rfl)
      (by simp only [List.map_cons, List.map_nil, sfEnvMap_l, hnS]; rfl)
  have hSubRSI : List.Sublist [lk_env_rehash, lk_env_insert_slot, sfEnvInsertCoreFn_l]
      lkSfEnvLocalCore_fns :=
    sfEnvCore_sub_of_env_l (xs := [lk_env_rehash, lk_env_insert_slot, lk_env_insert_core])
      (by sub_spine_l)
      (by simp only [List.filter_cons, List.filter_nil, sfEnvFilter_l, hnR, hnS, hnI]; rfl)
      (by simp only [List.map_cons, List.map_nil, sfEnvMap_l, hnR, hnS, hnI]; rfl)
  have hReh : sfQuotWpEnv.Has "lk_env_rehash" lkEnvRehashSpec :=
    sfQuotWp_has_of_sub hnd (callees := [c0_mheap_malloc, c0_mheap_free]) (f := lk_env_rehash)
      (by simpa only [List.nil_append, List.append_nil, List.cons_append] using
        (quotPre_sub6_l (core_sub3_l hMh2 (List.nil_sublist _) (List.nil_sublist _))
          (List.nil_sublist _) hSubR (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _)))
      (by t_kernel_rfl) lk_env_rehash_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_env_rehash_wp _
        (qHasCore_l hnd c0_mheap_malloc (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (qHasCore_l hnd c0_mheap_free (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        xs m Q _ hs)
  have hIns : sfQuotWpEnv.Has "lk_env_insert_slot" lkEnvInsertSlotSpec :=
    sfQuotWp_has_of_sub hnd (callees := [lk_inc]) (f := lk_env_insert_slot)
      (by simpa only [List.nil_append, List.append_nil, List.cons_append] using
        (quotPre_sub6_l (core_sub3_l (List.nil_sublist _) hInc1 (List.nil_sublist _))
          (List.nil_sublist _) hSubS (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _)))
      (by t_kernel_rfl) lk_env_insert_slot_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_env_insert_slot_wp _ (sfQuotWp_quot_deps_bundle hnd).1 xs m Q _ hs)
  exact sfQuotWp_has_of_sub hnd
    (callees := [lk_inc, lk_dec, lk_name_hash, lk_name_eq, lk_cinfo_kind, lk_cinfo_name,
      lk_env_rehash, lk_env_insert_slot]) (f := sfEnvInsertCoreFn_l)
    (by simpa only [List.nil_append, List.append_nil, List.cons_append] using
      (quotPre_sub6_l (core_sub3_l (List.nil_sublist _) hObj2 hNm2)
        hDecl2 hSubRSI (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)))
    (by t_kernel_rfl) lk_sf_env_insert_core_local_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_env_insert_core_local_wp _
      (qHasDecl_l hnd lk_cinfo_kind (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
      (qHasDecl_l hnd lk_cinfo_name (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
      (qHasCore_l hnd lk_name_hash (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
      (q_name_eq_l hnd) (sfQuotWp_quot_deps_bundle hnd).1 (sfQuotWp_quot_deps_bundle hnd).2.1
      hReh hIns xs m Q _ hs)

private theorem q_add_const_l (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_add_const" sfEnvAddConstLocalSpec := by
  have hnI : lk_env_insert_core.name = "lk_env_insert_core" := rfl
  have hnA : lk_env_add_const.name = "lk_env_add_const" := rfl
  have hSubA : List.Sublist [sfEnvInsertCoreFn_l, lk_env_add_const] lkSfEnvLocalCore_fns :=
    sfEnvCore_sub_of_env_l (xs := [lk_env_insert_core, lk_env_add_const]) (by sub_spine_l)
      (by simp only [List.filter_cons, List.filter_nil, sfEnvFilter_l, hnI, hnA]; rfl)
      (by simp only [List.map_cons, List.map_nil, sfEnvMap_l, hnI, hnA]; rfl)
  exact sfQuotWp_has_of_sub hnd (callees := [sfEnvInsertCoreFn_l]) (f := lk_env_add_const)
    (by simpa only [List.nil_append, List.append_nil, List.cons_append] using
      (quotPre_sub6_l (List.nil_sublist _) (List.nil_sublist _) hSubA
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)))
    (by t_kernel_rfl) lk_env_add_const_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ hs => by
      dsimp [lk_env_add_const]; unfold Func.wp lk_env_add_const_body
      apply wp_call_of_spec; apply q_ins_core_l hnd; exact hs)

private theorem q_set_const_l (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_set_const" sfEnvSetConstLocalSpec := by
  have hnI : lk_env_insert_core.name = "lk_env_insert_core" := rfl
  have hnS : lk_env_set_const.name = "lk_env_set_const" := rfl
  have hSubS : List.Sublist [sfEnvInsertCoreFn_l, lk_env_set_const] lkSfEnvLocalCore_fns :=
    sfEnvCore_sub_of_env_l (xs := [lk_env_insert_core, lk_env_set_const]) (by sub_spine_l)
      (by simp only [List.filter_cons, List.filter_nil, sfEnvFilter_l, hnI, hnS]; rfl)
      (by simp only [List.map_cons, List.map_nil, sfEnvMap_l, hnI, hnS]; rfl)
  exact sfQuotWp_has_of_sub hnd (callees := [sfEnvInsertCoreFn_l]) (f := lk_env_set_const)
    (by simpa only [List.nil_append, List.append_nil, List.cons_append] using
      (quotPre_sub6_l (List.nil_sublist _) (List.nil_sublist _) hSubS
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)))
    (by t_kernel_rfl) lk_env_set_const_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ hs => by
      dsimp [lk_env_set_const]; unfold Func.wp lk_env_set_const_body
      apply wp_call_of_spec; apply q_ins_core_l hnd; exact hs)

private theorem q_inv_clean_l (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_invalidate_clean" lkEnvInvalidateCleanSpec := by
  have hFl : List.Sublist [lk_env_invalidate_clean] lkStd3CleanFlags_fns := by sub_spine_l
  exact sfQuotWp_has_of_sub hnd (callees := []) (f := lk_env_invalidate_clean)
    (by simpa only [List.nil_append, List.append_nil, List.cons_append] using
      (quotPre_sub6_l (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) (sc_flag_sub_l hFl) (List.nil_sublist _)))
    (by t_kernel_rfl) lk_env_invalidate_clean_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_invalidate_clean_wp _ xs m Q _ hs)

private def sfAdPre6_l : List Fn := lkAddDeclChecks_fns
private def sfAdPre11_l : List Fn :=
  sfAdPre6_l ++ [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
    lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive]
private def sfAdPre12_l : List Fn := sfAdPre11_l ++ [lean__expect_ok_rc]
private def sfAdPre13_l : List Fn := sfAdPre12_l ++ [lean__env_store_const]
private def sfAdPre14_l : List Fn := sfAdPre13_l ++ [lean__check_constant_val]
private def sfAdPre15_l : List Fn := sfAdPre14_l ++ [lean__check_val_has_type]

section Sf3bRealLift
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
  (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀))
  (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)

local notation "A3r" => sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
local notation "Ψ3r" => sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro

private theorem s3r_sp {pre post : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hn : f.name ∉ post.map Fn.name) (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro (A3r pre) Ψ3r f.body xs m Q (fun _ _ _ _ => False)) :
    (A3r (pre ++ f :: post)).Has f.name S :=
  foldFnEnv_has_of_wpRoInd_split (by unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _)
    hn hWp hxf

include deps hL1Le hndRt in
private theorem s3r_l1 {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b}
    (h1w : sfL1WpEnv.Has g S)
    (h1 : g ∉ lkSfIndHelperSrc_fns.map Fn.name) (h2 : g ∉ sf3aPostFns.map Fn.name)
    (h3 : g ∉ lkSfAdCbSrc_fns.map Fn.name) (h4 : g ∉ pre.map Fn.name) : (A3r pre).Has g S :=
  sf3b_prefix_of_L1 deps modeV ro hL1Le
    (fun xs m Q X hs => sfL1WpEnv_le_sfCanonΓL1 ro hndRt _ _ _ _ _ _ _ (h1w xs m Q X hs))
    h1 h2 h3 h4

include deps hL1Le hndRt in
private theorem s3r_q {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b}
    (hq : sfQuotWpEnv.Has g S)
    (h1 : g ∉ lkSfIndHelperSrc_fns.map Fn.name) (h2 : g ∉ sf3aPostFns.map Fn.name)
    (h3 : g ∉ lkSfAdCbSrc_fns.map Fn.name) (h4 : g ∉ pre.map Fn.name) : (A3r pre).Has g S :=
  sf3b_prefix_of_L1 deps modeV ro hL1Le
    (fun xs m Q X hs => sfQuotWpEnv_le_sfCanonΓL1 ro hndRt _ _ _ _ _ _ _ (hq xs m Q X hs))
    h1 h2 h3 h4

private theorem has_of_list_eq_l {Γ : List Fn → Env} {l1 l2 : List Fn} {f : Sym} {a b : List Ty}
    {S : Spec a b} (hEq : l1 = l2) (h : (Γ l2).Has f S) : (Γ l1).Has f S := hEq ▸ h

include deps hL1Le hndRt in
private theorem s3r_dec {pre : List Fn} (h4 : "lk_dec" ∉ pre.map Fn.name) :
    (A3r pre).Has "lk_dec" sfDecRealSpec :=
  s3r_l1 deps modeV ro hL1Le hndRt
    (fun xs m Q X h => sfL1WpEnv_xFree "lk_dec" [i64, i64] [i32] xs m Q (fun _ _ _ _ => False) X
      (by unfold sfDecRealSpec at h; exact h))
    (by decide) (by decide) (by decide) h4

include deps hL1Le hndRt in
private theorem s3r_chkNm {r : List Fn} (hn : "lk_check_name" ∉ r.map Fn.name) :
    (A3r ([] ++ lk_check_name :: r)).Has "lk_check_name" sfCheckNameLocalSpec :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    FullWpCanon.func_wp_to_wpRoInd
      (sf_lk_check_name_local_wp _
        (s3r_q deps modeV ro hL1Le hndRt (q_contains_l hndRt)
          (by decide) (by decide) (by decide) (by decide)) xs m Q _ hs)

include deps hL1Le hndRt in
private theorem s3r_dup {r : List Fn} (hn : "lk_check_dup_univ_params" ∉ r.map Fn.name) :
    (A3r ([lk_check_name] ++ lk_check_dup_univ_params :: r)).Has "lk_check_dup_univ_params"
      lkCheckDupUnivParamsSpec :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
    (lk_check_dup_univ_params_wp _
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasCore_l hndRt lk_list_head (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasCore_l hndRt lk_list_tail (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt (q_name_eq_l hndRt)
        (by decide) (by decide) (by decide) (by decide))
      xs m Q _ hs)

include deps hL1Le hndRt in
private theorem s3r_noMv {r : List Fn} (hn : "lk_check_no_mvar_no_fvar" ∉ r.map Fn.name) :
    (A3r ([lk_check_name, lk_check_dup_univ_params] ++ lk_check_no_mvar_no_fvar :: r)).Has
      "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
    (lk_check_no_mvar_no_fvar_wp _
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasCore_l hndRt lk_expr_has_mvar (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasCore_l hndRt lk_expr_has_fvar (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      xs m Q _ hs)

include deps hL1Le hndRt in
private theorem s3r_noLb {r : List Fn} (hn : "lk_check_no_loose_bvars" ∉ r.map Fn.name) :
    (A3r ([lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar] ++
      lk_check_no_loose_bvars :: r)).Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
    (lk_check_no_loose_bvars_wp _
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasCore_l hndRt lk_expr_has_loose_bvars (by tbl_mem_l) (by decide) rfl rfl rfl
          (by tbl_mem_l)) (by decide) (by decide) (by decide) (by decide))
      xs m Q _ hs)

include deps hL1Le hndRt in
private theorem s3r_tcChk {r : List Fn} (hn : "lean__add_decl_tc_check" ∉ r.map Fn.name) :
    (A3r (sfAdPre6_l ++ lean__add_decl_tc_check :: r)).Has "lean__add_decl_tc_check"
      (sfTcExprCallRealSpec Ψ3r 0#64 13#32) :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__add_decl_tc_check_real_wp ro _ _
      (s3r_dec deps modeV ro hL1Le hndRt (by decide)) xs m Q _ hs

include deps hL1Le hndRt in
private theorem s3r_tcEs {r : List Fn} (hn : "lean__add_decl_tc_ensure_sort" ∉ r.map Fn.name) :
    (A3r ((sfAdPre6_l ++ [lean__add_decl_tc_check]) ++ lean__add_decl_tc_ensure_sort :: r)).Has
      "lean__add_decl_tc_ensure_sort" (sfTcExprCallRealSpec Ψ3r 8#64 7#32) :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__add_decl_tc_ensure_sort_real_wp ro _ _
      (s3r_dec deps modeV ro hL1Le hndRt (by decide)) xs m Q _ hs

private theorem s3r_tcIp {r : List Fn} (hn : "lean__add_decl_tc_is_prop" ∉ r.map Fn.name) :
    (A3r ((sfAdPre6_l ++ [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort]) ++
      lean__add_decl_tc_is_prop :: r)).Has "lean__add_decl_tc_is_prop"
      (Env.AddDeclProofs.lkTcIsPropSpec Ψ3r) :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__add_decl_tc_is_prop_wp ro _ _ xs m Q _ hs

private theorem s3r_tcDe {r : List Fn} (hn : "lean__add_decl_tc_is_def_eq" ∉ r.map Fn.name) :
    (A3r ((sfAdPre6_l ++ [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
      lean__add_decl_tc_is_prop]) ++ lean__add_decl_tc_is_def_eq :: r)).Has
      "lean__add_decl_tc_is_def_eq" (Env.AddDeclProofs.lkTcIsDefEqSpec Ψ3r) :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__add_decl_tc_is_def_eq_wp ro _ _ xs m Q _ hs

private theorem s3r_okRc {r : List Fn} (hn : "lean__expect_ok_rc" ∉ r.map Fn.name) :
    (A3r (sfAdPre11_l ++ lean__expect_ok_rc :: r)).Has "lean__expect_ok_rc" lkExpectOkRcSpec :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__expect_ok_rc_wp ro _ _ xs m Q _ hs

include deps hL1Le hndRt in
private theorem s3r_store {r : List Fn} (hn : "lean__env_store_const" ∉ r.map Fn.name) :
    (A3r (sfAdPre12_l ++ lean__env_store_const :: r)).Has "lean__env_store_const"
      sfEnvStoreConstLocalSpec :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__env_store_const_wp ro _ _ sfEnvAddConstLocalSpec sfEnvSetConstLocalSpec
      sfEnvUpdateCleanSingleGenSpec sfEnvAddConstLocalSpec_mono sfEnvSetConstLocalSpec_mono
      sfEnvUpdateCleanSingleGenSpec_mono
      (s3r_q deps modeV ro hL1Le hndRt (q_add_const_l hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt (q_set_const_l hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_env_update_clean_single_gen ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt (q_inv_clean_l hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasQb_l hndRt lk_quot_err_of_env_rc (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3r_chkCv {r : List Fn} (hn : "lean__check_constant_val" ∉ r.map Fn.name) :
    (A3r (sfAdPre13_l ++ lean__check_constant_val :: r)).Has "lean__check_constant_val"
      (sfLeanCheckConstantValRealSpec Ψ3r sfCheckNameLocalSpec) :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__check_constant_val_real_wp ro _ _ (sf3bAdCode_codeSpecMono hSP hS modeV ro)
      (s3r_dec deps modeV ro hL1Le hndRt (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_cval_name (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_cval_lparams (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_cval_type (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_chkNm deps modeV ro hL1Le hndRt (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_dup deps modeV ro hL1Le hndRt (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_noMv deps modeV ro hL1Le hndRt (by decide)))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_expr_check_structural_gen ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_noLb deps modeV ro hL1Le hndRt (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_okRc modeV ro (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_tcChk deps modeV ro hL1Le hndRt (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_tcEs deps modeV ro hL1Le hndRt (by decide)))
      xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3r_chkVal {r : List Fn} (hn : "lean__check_val_has_type" ∉ r.map Fn.name) :
    (A3r (sfAdPre14_l ++ lean__check_val_has_type :: r)).Has "lean__check_val_has_type"
      (sfLeanCheckValHasTypeRealSpec Ψ3r) :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__check_val_has_type_real_wp ro _ _ (sf3bAdCode_codeSpecMono hSP hS modeV ro)
      (s3r_dec deps modeV ro hL1Le hndRt (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_cval_lparams (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_cval_type (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_noMv deps modeV ro hL1Le hndRt (by decide)))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_expr_check_structural_gen ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_noLb deps modeV ro hL1Le hndRt (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_okRc modeV ro (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_tcChk deps modeV ro hL1Le hndRt (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_tcDe modeV ro (by decide)))
      xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3r_addAx {r : List Fn} (hn : "lean__add_axiom" ∉ r.map Fn.name) :
    (A3r (sfAdPre15_l ++ lean__add_axiom :: r)).Has "lean__add_axiom"
      (sfLeanAddAxiomGenRealSpec Ψ3r sfCheckNameLocalSpec sfEnvStoreConstLocalSpec) :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__add_axiom_real_wp ro _ _ (sf3bAdCode_codeSpecMono hSP hS modeV ro)
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasCore_l hndRt lk_ctor_get (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_ax_val_is_unsafe (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_decl_kind (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_decl_val (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_store deps modeV ro hL1Le hndRt (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_chkCv deps hSP hS modeV ro hL1Le hndRt (by decide)))
      xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3r_addDef {r : List Fn} (hn : "lean__add_defn" ∉ r.map Fn.name) :
    (A3r ((sfAdPre15_l ++ [lean__add_axiom]) ++ lean__add_defn :: r)).Has "lean__add_defn"
      (sfLeanAddDefnGenRealSpec Ψ3r sfCheckNameLocalSpec sfEnvStoreConstLocalSpec) :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__add_defn_real_wp ro _ _ (sf3bAdCode_codeSpecMono hSP hS modeV ro)
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasCore_l hndRt lk_ctor_get (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_cval_name (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_defn_val_value (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_defn_val_safety (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_decl_kind (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_decl_val (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_store deps modeV ro hL1Le hndRt (by decide)))
      (s3r_q deps modeV ro hL1Le hndRt (sfQuotWp_quot_deps_bundle hndRt).2.2.2.2.2.2.2.2.1
        (by decide) (by decide) (by decide) (by decide))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_chkCv deps hSP hS modeV ro hL1Le hndRt (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_chkVal deps hSP hS modeV ro hL1Le hndRt (by decide)))
      xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3r_addThm {r : List Fn} (hn : "lean__add_thm" ∉ r.map Fn.name) :
    (A3r ((sfAdPre15_l ++ [lean__add_axiom, lean__add_defn]) ++ lean__add_thm :: r)).Has
      "lean__add_thm"
      (sfLeanAddThmGenRealSpec Ψ3r sfCheckNameLocalSpec sfEnvStoreConstLocalSpec) :=
  s3r_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__add_thm_real_wp ro _ _ (sf3bAdCode_codeSpecMono hSP hS modeV ro)
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasCore_l hndRt lk_ctor_get (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_cval_type (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_thm_val_value (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_decl_kind (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (s3r_q deps modeV ro hL1Le hndRt
        (qHasDecl_l hndRt lk_decl_val (by tbl_mem_l) (by decide) rfl rfl rfl (by tbl_mem_l))
        (by decide) (by decide) (by decide) (by decide))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_store deps modeV ro hL1Le hndRt (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_tcIp modeV ro (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_chkCv deps hSP hS modeV ro hL1Le hndRt (by decide)))
      (has_of_list_eq_l (Γ := A3r) rfl (s3r_chkVal deps hSP hS modeV ro hL1Le hndRt (by decide)))
      xs m Q _ hs

public section

include deps hSP hS hL1Le hndRt in
/-- Real-`sfDecRealSpec` `sf3bEnvAt ... sfAdPre20` bundle (`ax`/`defn`/`thm` on `sfDecRealSpec`,
`opaque`/`mutual` from `Lift`, and arbitrary `sfL1WpEnv` lifting for `lk_env_add_quot`)! -/
theorem sf3bEnvAt_add20_real_bundle :
    let Γ20 := sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sfAdPre20
    let Ψ3 := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
    Γ20.Has "lean__add_axiom"
      (sfLeanAddAxiomGenRealSpec Ψ3 sfCheckNameLocalSpec sfEnvStoreConstLocalSpec) ∧
    Γ20.Has "lean__add_defn"
      (sfLeanAddDefnGenRealSpec Ψ3 sfCheckNameLocalSpec sfEnvStoreConstLocalSpec) ∧
    Γ20.Has "lean__add_thm"
      (sfLeanAddThmGenRealSpec Ψ3 sfCheckNameLocalSpec sfEnvStoreConstLocalSpec) ∧
    Γ20.Has "lean__add_opaque" (sfLeanAddOpaqueLocalSpec Ψ3) ∧
    Γ20.Has "lean__add_mutual" (sfLeanAddMutualLocalSpec Ψ3) ∧
    (∀ {S : Spec [i64, i64, i64] [i32]}, sfL1WpEnv.Has "lk_env_add_quot" S →
      Γ20.Has "lk_env_add_quot" S) := by
  obtain ⟨_, _, _, hOpq, hMut, _⟩ := sf3bEnvAt_add20_local_bundle deps hSP hS modeV ro hL1Le hndRt
  exact
    ⟨has_of_list_eq_l (Γ := A3r) rfl (s3r_addAx deps hSP hS modeV ro hL1Le hndRt (by decide)),
     has_of_list_eq_l (Γ := A3r) rfl (s3r_addDef deps hSP hS modeV ro hL1Le hndRt (by decide)),
     has_of_list_eq_l (Γ := A3r) rfl (s3r_addThm deps hSP hS modeV ro hL1Le hndRt (by decide)),
     hOpq, hMut, fun hQ =>
       s3r_l1 deps modeV ro hL1Le hndRt hQ (by decide) (by decide) (by decide) (by decide)⟩

end
end Sf3bRealLift

-- `0`-upstream converters for `sf3bEnvAt_has_env_add_decl0`
private theorem lkCheckName_to_sfLocal_l {pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkCheckNameSpec (pool, env, nm, ()) m Q X) :
    sfCheckNameLocalSpec (pool, env, nm, ()) m Q X := by
  dsimp only [lkCheckNameSpec, sfCheckNameLocalSpec, lkEnvContainsSpec, lkSfEnvContainsLocalSpec,
    lkCps, TypeChecker.EngineWpState.lkCps] at h ⊢
  by_cases hb : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left hb] at h ⊢; exact h
  rw [ite_eq_right hb] at h ⊢
  have hne : env ≠ 0#64 := fun hx => hb (Or.inl hx)
  dsimp only [lkEnvFindRawSpec, lkSfEnvFindLocalSpec] at h ⊢
  rw [ite_eq_right hb] at h ⊢
  rcases h with ⟨es, cap, up, R1, hm1, hbr⟩
  have hEq : up = 0#64 := upCell64_det
    ⟨cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1, by fperm hm1⟩ (hup hne)
  subst hEq; refine ⟨es, cap, cell64 (env + 48#64) 0#64 ⋆ R1, by fperm hm1, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr ⊢
    rcases hbr with ⟨sl, kns, qnm, Rs, hp, hlt, hl, hms, hQ, hM, hR⟩
    refine ⟨sl, kns, qnm, Rs, hp, hlt, hl, hms, hQ, hM, ?_⟩
    cases hpr : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
        cap.toNat with
    | some j => rw [hpr] at hR; exact hR
    | none => rw [hpr, ite_eq_left rfl] at hR; exact hR
  · rw [ite_eq_right hloc] at hbr ⊢; rw [ite_eq_left rfl] at hbr; exact hbr

private theorem sfChkCvReal_to_sfLocal_l {Ψ : CodeSpecEnv}
    {rt pool env cval ops : BitVec 64} {saf : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : sfLeanCheckConstantValRealSpec Ψ lkCheckNameSpec
      (rt, pool, env, cval, saf, ops, ()) m Q X) :
    sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec
      (rt, pool, env, cval, saf, ops, ()) m Q X := by
  dsimp only [sfLeanCheckConstantValRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h ⊢; exact h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, eF, R0, hm0, hbr⟩; refine ⟨cF, eF, R0, hm0, ?_⟩
  by_cases hfn : cF = 0#64 ∨ eF = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact hbr
  rw [ite_eq_right hfn] at hbr ⊢
  rcases hbr with ⟨nm, R1, hm1, lps, R2, hm2, ty, R3, hm3, hChkNm⟩
  exact ⟨nm, R1, hm1, lps, R2, hm2, ty, R3, hm3, lkCheckName_to_sfLocal_l hup hChkNm⟩

private theorem lkChkCv_to_sfLocal_l {Ψ : CodeSpecEnv}
    {rt pool env cval ops : BitVec 64} {saf : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkLeanCheckConstantValSpec Ψ sfExprCheckStructuralGenSpec
      (rt, pool, env, cval, saf, ops, ()) m Q X) :
    sfLeanCheckConstantValLocalSpec Ψ (rt, pool, env, cval, saf, ops, ()) m Q X := by
  dsimp only [lkLeanCheckConstantValSpec, sfLeanCheckConstantValLocalSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h ⊢; exact h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, eF, R0, hm0, hbr⟩; refine ⟨cF, eF, R0, hm0, ?_⟩
  by_cases hfn : cF = 0#64 ∨ eF = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact hbr
  rw [ite_eq_right hfn] at hbr ⊢
  rcases hbr with ⟨nm, R1, hm1, lps, R2, hm2, ty, R3, hm3, hChkNm⟩
  exact ⟨nm, R1, hm1, lps, R2, hm2, ty, R3, hm3, lkCheckName_to_sfLocal_l hup hChkNm⟩

private theorem ro_tag_imp_l {p : BitVec 64} {m : Mem 64} {P1 P2 : Post [i32]}
    (h : lkCps lkObjTagSpec (p, ()) P1 m) (hi : ∀ r, P1 r m → P2 r m) :
    lkCps lkObjTagSpec (p, ()) P2 m := by
  dsimp only [lkCps, lkObjTagSpec] at h ⊢; by_cases hs : isTaggedScalar p = true
  · rw [ite_eq_left hs] at h ⊢; exact hi _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨hd, Rh, hm, hq⟩; exact ⟨hd, Rh, hm, hi _ hq⟩

private theorem ro_fg_imp_l {idx : Nat} {p : BitVec 64} {m : Mem 64} {P1 P2 : Post [i64]}
    (h : lkCps (lkFieldGetSpec idx) (p, ()) P1 m) (hi : ∀ r, P1 r m → P2 r m) :
    lkCps (lkFieldGetSpec idx) (p, ()) P2 m :=
  let ⟨v, R, hm, hq⟩ := h; ⟨v, R, hm, hi _ hq⟩

private theorem ro_cg_imp_l {p : BitVec 64} {i : BitVec 32} {m : Mem 64} {P1 P2 : Post [i64]}
    (h : lkCps lkCtorGetSpec (p, i, ()) P1 m) (hi : ∀ r, P1 r m → P2 r m) :
    lkCps lkCtorGetSpec (p, i, ()) P2 m :=
  let ⟨v, R, hm, hq⟩ := h; ⟨v, R, hm, hi _ hq⟩

private theorem ro_u8_imp_l {off : Nat} {p : BitVec 64} {m : Mem 64} {P1 P2 : Post [i32]}
    (h : lkCps (lkScalarU8GetSpec off) (p, ()) P1 m) (hi : ∀ r, P1 r m → P2 r m) :
    lkCps (lkScalarU8GetSpec off) (p, ()) P2 m :=
  let ⟨v, R, hm, hq⟩ := h; ⟨v, R, hm, hi _ hq⟩

private theorem expVoid_imp_mono_l {as : List Ty} {S1 S2 : Spec as [.bool, i32]}
    (hM : SpecMono S2) {args : Tup Val as} {m : Mem 64} {err : BitVec 32 → Mem 64 → Prop}
    {k1 k2 : Mem 64 → Prop}
    (hImp : ∀ P, S1 args m P (fun _ _ _ _ => False) → S2 args m P (fun _ _ _ _ => False))
    (h : lkExpVoidCps S1 args err k1 m) (hk : ∀ m', k1 m' → k2 m') :
    lkExpVoidCps S2 args err k2 m :=
  hM args m _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (hImp _ h) fun ⟨ok, e, ⟨⟩⟩ m' hq => by
    dsimp only at hq ⊢; cases ok
    · simp only [↓reduceIte] at hq ⊢; exact hq
    · simp only [Bool.true_eq_false, ↓reduceIte] at hq ⊢; exact hk m' hq

private theorem expBool_imp_mono_l {a : List Ty} {S : Spec a [.bool, .bool, i32]} (hM : SpecMono S)
    {xs : Tup Val a} {m : Mem 64} {E : BitVec 32 → Mem 64 → Prop}
    {K1 K2 : Bool → Mem 64 → Prop} (h : lkExpBoolCps S xs E K1 m)
    (hk : ∀ b m', K1 b m' → K2 b m') : lkExpBoolCps S xs E K2 m :=
  hM _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) h fun ⟨ok, b, e, ⟨⟩⟩ m' hb => by
    dsimp only at hb ⊢; cases ok
    · simp only [↓reduceIte] at hb ⊢; exact hb
    · simp only [Bool.true_eq_false, ↓reduceIte] at hb ⊢; exact hk b m' hb

private theorem sfAddAx0Real_to_local {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {rt pool env decl ops : BitVec 64} {chk : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : sfLeanAddAxiomGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec
      (rt, pool, env, decl, chk, ops, ()) m Q X) :
    sfLeanAddAxiomGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec
      (rt, pool, env, decl, chk, ops, ()) m Q X := by
  dsimp only [sfLeanAddAxiomGenRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  refine ro_tag_imp_l h fun ⟨k, ⟨⟩⟩ h1 => ?_; dsimp only at h1 ⊢
  by_cases hk : k ≠ 0#32; · rw [ite_eq_left hk] at h1 ⊢; exact h1
  rw [ite_eq_right hk] at h1 ⊢; refine ro_fg_imp_l h1 fun ⟨v, ⟨⟩⟩ h2 => ?_; dsimp only at h2 ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h2 ⊢
    refine ro_cg_imp_l h2 fun ⟨cv, ⟨⟩⟩ h3 => ro_u8_imp_l h3 fun ⟨iu, ⟨⟩⟩ hCv => ?_
    exact expVoid_imp_mono_l (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono)
      (fun _ => sfChkCvReal_to_sfLocal_l hup) hCv (fun _ hs => sfEnvStoreConst0_to_local hs)
  · rw [ite_eq_right hc] at h2 ⊢; exact sfEnvStoreConst0_to_local h2

private theorem sfAddDef0Real_to_local {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {rt pool env decl ops : BitVec 64} {chk : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : sfLeanAddDefnGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec
      (rt, pool, env, decl, chk, ops, ()) m Q X) :
    sfLeanAddDefnGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec
      (rt, pool, env, decl, chk, ops, ()) m Q X := by
  dsimp only [sfLeanAddDefnGenRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  refine ro_tag_imp_l h fun ⟨k, ⟨⟩⟩ h1 => ?_; dsimp only at h1 ⊢
  by_cases hk : k ≠ 1#32; · rw [ite_eq_left hk] at h1 ⊢; exact h1
  rw [ite_eq_right hk] at h1 ⊢
  refine ro_fg_imp_l h1 fun ⟨v, ⟨⟩⟩ h2 => ro_cg_imp_l h2 fun ⟨cv, ⟨⟩⟩ h3 =>
    ro_fg_imp_l h3 fun ⟨val, ⟨⟩⟩ h4 => ro_u8_imp_l h4 fun ⟨saf, ⟨⟩⟩ h5 => ?_
  dsimp only at h5 ⊢
  by_cases hs0 : saf = 0#32
  · rw [ite_eq_left hs0] at h5 ⊢
    by_cases hc : chk ≠ 0#32
    · rw [ite_eq_left hc] at h5 ⊢
      exact expVoid_imp_mono_l (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono)
        (fun _ => sfChkCvReal_to_sfLocal_l hup) h5
        (fun _ hs => expVoid_imp_mono_l sfEnvStoreConstLocalSpec_mono
          (fun _ => sfEnvStoreConst0_to_local) hs (fun _ hx => hx))
    · rw [ite_eq_right hc] at h5 ⊢
      exact expVoid_imp_mono_l sfEnvStoreConstLocalSpec_mono
        (fun _ => sfEnvStoreConst0_to_local) h5 (fun _ hx => hx)
  · rw [ite_eq_right hs0] at h5 ⊢
    by_cases hc : chk ≠ 0#32
    · rw [ite_eq_left hc] at h5 ⊢
      exact expVoid_imp_mono_l (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono)
        (fun _ => sfChkCvReal_to_sfLocal_l hup) h5
        (fun _ hv => expVoid_imp_mono_l (sfLeanCheckValHasTypeRealSpec_mono hΨm) (fun _ hx => hx) hv
          (fun _ hs => sfEnvStoreConst0_to_local hs))
    · rw [ite_eq_right hc] at h5 ⊢; exact sfEnvStoreConst0_to_local h5

private theorem sfAddThm0Real_to_local {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {rt pool env decl ops : BitVec 64} {chk : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec
      (rt, pool, env, decl, chk, ops, ()) m Q X) :
    sfLeanAddThmGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec
      (rt, pool, env, decl, chk, ops, ()) m Q X := by
  dsimp only [sfLeanAddThmGenRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  refine ro_tag_imp_l h fun ⟨k, ⟨⟩⟩ h1 => ?_; dsimp only at h1 ⊢
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h1 ⊢; exact h1
  rw [ite_eq_right hk] at h1 ⊢; refine ro_fg_imp_l h1 fun ⟨v, ⟨⟩⟩ h2 => ?_; dsimp only at h2 ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h2 ⊢
    by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
    rw [ite_eq_right ho] at h2 ⊢; rcases h2 with ⟨pF, Rp, hmp, hbr2⟩; refine ⟨pF, Rp, hmp, ?_⟩
    by_cases hp : pF = 0#64; · rw [ite_eq_left hp] at hbr2 ⊢; exact hbr2
    rw [ite_eq_right hp] at hbr2 ⊢
    refine ro_cg_imp_l hbr2 fun ⟨cv, ⟨⟩⟩ h3 => ro_fg_imp_l h3 fun ⟨ty, ⟨⟩⟩ h4 =>
      ro_fg_imp_l h4 fun ⟨val, ⟨⟩⟩ hCv => ?_
    refine expVoid_imp_mono_l (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono)
      (fun _ => sfChkCvReal_to_sfLocal_l hup) hCv fun m2 hIp =>
      expBool_imp_mono_l (lkTcIsPropSpec_mono_l hΨm) hIp fun isP m3 hbrI => ?_
    by_cases hri : isP = false
    · rw [ite_eq_left hri] at hbrI ⊢; exact hbrI
    · rw [ite_eq_right hri] at hbrI ⊢
      exact expVoid_imp_mono_l (sfLeanCheckValHasTypeRealSpec_mono hΨm) (fun _ hx => hx) hbrI
        (fun _ hs => sfEnvStoreConst0_to_local hs)
  · rw [ite_eq_right hc] at h2 ⊢; exact sfEnvStoreConst0_to_local h2

private theorem sfAddOpq0_to_local_l {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {rt pool env decl ops : BitVec 64} {chk : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralGenSpec sfEnvStoreConst0Spec
      (rt, pool, env, decl, chk, ops, ()) m Q X) :
    sfLeanAddOpaqueLocalSpec Ψ (rt, pool, env, decl, chk, ops, ()) m Q X := by
  dsimp only [lkLeanAddOpaqueSpec, sfLeanAddOpaqueLocalSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  refine ro_tag_imp_l h fun ⟨k, ⟨⟩⟩ h1 => ?_; dsimp only at h1 ⊢
  by_cases hk : k ≠ 3#32; · rw [ite_eq_left hk] at h1 ⊢; exact h1
  rw [ite_eq_right hk] at h1 ⊢; refine ro_fg_imp_l h1 fun ⟨v, ⟨⟩⟩ h2 => ?_; dsimp only at h2 ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h2 ⊢
    refine ro_cg_imp_l h2 fun ⟨cv, ⟨⟩⟩ h3 => ro_fg_imp_l h3 fun ⟨val, ⟨⟩⟩ hCv => ?_
    exact expVoid_imp_mono_l (sfLeanCheckConstantValLocalSpec_mono hΨm)
      (fun _ => lkChkCv_to_sfLocal_l hup) hCv
      (fun _ hv => expVoid_imp_mono_l (lkLeanCheckValHasTypeSpec_mono_s hΨm) (fun _ hx => hx) hv
        (fun _ hs => sfEnvStoreConst0_to_local hs))
  · rw [ite_eq_right hc] at h2 ⊢; exact sfEnvStoreConst0_to_local h2

public section

/-- Real-`sfDecRealSpec` `0`-upstream `lk_env_add_decl` lift into `sf3bEnvAt ... sf3bPreDeclHooks`
(`0` `ExtraLivePinSafe`!) -/
theorem sf3bEnvAt_has_env_add_decl0 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclHooks).Has
      "lk_env_add_decl"
      (sfEnvAddDecl0Spec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) := by
  have hD := sf3bEnvAt_has_add_decl_real_dispatch deps hSP hS modeV ro hL1Le hndRt
  obtain ⟨hAx, hDef, hThm, hOpq, hMut, hQuot⟩ :=
    sf3bEnvAt_add20_real_bundle deps hSP hS modeV ro hL1Le hndRt
  have hΨm := sf3bAdCode_codeSpecMono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
    hSP hS modeV ro
  rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q X ⟨hup, hs⟩; refine hD _ m Q X ?_
  dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps] at hs ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64; · rw [ite_eq_left h0] at hs ⊢; exact hs
  rw [ite_eq_right h0] at hs ⊢
  have hTag : ∀ {P1 P2 : Post [i32]},
      (∀ r, P1 r m → P2 r m) → lkObjTagSpec (decl, ()) m P1 (fun _ _ _ _ => False) →
      lkObjTagSpec (decl, ()) m P2 (fun _ _ _ _ => False) := fun hi ho => by
    dsimp only [lkObjTagSpec] at ho ⊢; by_cases hsc : isTaggedScalar decl = true
    · rw [ite_eq_left hsc] at ho ⊢; exact hi _ ho
    · rw [ite_eq_right hsc] at ho ⊢; rcases ho with ⟨hd, Rh, hm, hq⟩; exact ⟨hd, Rh, hm, hi _ hq⟩
  refine hTag (fun ⟨k, ⟨⟩⟩ h1 => ?_) hs; dsimp only at h1 ⊢
  by_cases hk4 : k = 4#32
  · rw [ite_eq_left hk4] at h1 ⊢
    by_cases hd9 : decl ≠ 9#64; · rw [ite_eq_left hd9] at h1 ⊢; exact h1
    rw [ite_eq_right hd9] at h1 ⊢
    exact hQuot (sfL1WpEnv_has_env_add_quot0 hndRt) _ _ _ _ h1
  rw [ite_eq_right hk4] at h1 ⊢; by_cases hsc : isTaggedScalar decl = true
  · rw [ite_eq_left hsc] at h1 ⊢; exact h1
  rw [ite_eq_right hsc] at h1 ⊢
  by_cases hk0 : k = 0#32
  · rw [ite_eq_left hk0] at h1 ⊢; exact hAx _ _ _ _ (sfAddAx0Real_to_local hΨm hup h1)
  rw [ite_eq_right hk0] at h1 ⊢; by_cases hk1 : k = 1#32
  · rw [ite_eq_left hk1] at h1 ⊢; exact hDef _ _ _ _ (sfAddDef0Real_to_local hΨm hup h1)
  rw [ite_eq_right hk1] at h1 ⊢; by_cases hk2 : k = 2#32
  · rw [ite_eq_left hk2] at h1 ⊢; exact hThm _ _ _ _ (sfAddThm0Real_to_local hΨm hup h1)
  rw [ite_eq_right hk2] at h1 ⊢; by_cases hk3 : k = 3#32
  · rw [ite_eq_left hk3] at h1 ⊢; exact hOpq _ _ _ _ (sfAddOpq0_to_local_l hΨm hup h1)
  rw [ite_eq_right hk3] at h1 ⊢; by_cases hk5 : k = 5#32
  · rw [ite_eq_left hk5] at h1 ⊢; exact hMut _ _ _ _ h1
  rw [ite_eq_right hk5] at h1 ⊢; exact h1

/-- **Clean Spec Refinement `sfCheckDeclHooksInSpec ≤ S_declOut` (`[P0-R2-2]` & `[P0-R2-3]`):**
ZERO `SfDeclStepWfAt`, ZERO `ExtraLivePinSafe`, ZERO universal `(H, Frame)`, ZERO
`c0MheapFreeCap64Spec`! -/
theorem sfCheckDeclHooksInSpec_le_realOut {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ xs m Q X,
      sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
        xs m Q X →
      lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) xs m Q X := by
  have hAd0 := sf3bEnvAt_has_env_add_decl0 deps hSP hS modeV ro hL1Le hndRt
  rintro ⟨rt, pool, st, decl, chk, hooks, ⟨⟩⟩ m Q X h
  dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec, lkCps] at h ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64; · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨envP, upEnv, R0, hm0, hbr⟩
  refine ⟨envP, upEnv, R0, hm0, ?_⟩
  by_cases hb : envP = 0#64 ∨ decl = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hb] at hbr ⊢; exact hbr
  rw [ite_eq_right hb] at hbr ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hbr fun ⟨ctxRaw, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases hcx : ctxRaw = 0#64; · rw [ite_eq_left hcx] at h1 ⊢; exact h1
  rw [ite_eq_right hcx] at h1 ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h1 fun ⟨opsRaw, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢; by_cases hop : opsRaw = 0#64; · rw [ite_eq_left hop] at h2 ⊢; exact h2
  rw [ite_eq_right hop] at h2 ⊢
  rcases h2 with ⟨p1, p2, p3, p4, p5, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, Rm,
    h1a, h2a, h3a, h4a, h5a, hm2, hk3⟩
  refine ⟨p1, p2, p3, p4, p5, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, Rm,
    h1a, h2a, h3a, h4a, h5a, hm2, fun m3 hm3 => hAd0 _ _ _ _ (hk3 m3 hm3)⟩


end

#assert_std3 sf3bEnvAt_add20_real_bundle
#assert_std3 sf3bEnvAt_has_env_add_decl0
#assert_std3 sfCheckDeclHooksInSpec_le_realOut

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneLift
