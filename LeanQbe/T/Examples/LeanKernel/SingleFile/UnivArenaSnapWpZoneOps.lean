/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpLift
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Real-`sfDecRealSpec` `AddDecl` Specs & `sfL1WpEnv`/`sf3bEnvAt` Lifting
(`SingleFile/UnivArenaSnapWpZoneOps`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) Round-3 foundation for `[P0-R2-2]` & `[P0-R2-3]`:

1. **`0`-Upstream + Real-`sfDecRealSpec` `AddDecl` Specs (`0` `ExtraLivePinSafe`):**
   - Replaces every `lkDecCoreSpec` inside `lk_quot_mk_name`, `lean__check_eq_type`,
     `lean__env_add_quot`, `lean__add_decl_tc_{check,ensure_sort}`, `lean__check_constant_val`, and
     `lean__check_val_has_type` with real conjunctive `sfDecRealSpec` / `lkNameMkStrExtDecSpec`
     (refined unconditionally by BOTH `lkDecDisjSpec` AND `lkDecCoreSpec`!).
   - Defines `sfCheckDeclHooksInSpec ro Ψ := lkSfCheckDeclHooksSpec ro c0MheapMallocSpec
     c0MheapFreeSpec (sfEnvAddDecl0Spec Ψ)` — **ZERO `SfDeclStepWfAt`**, **ZERO
     `ExtraLivePinSafe`**, **ZERO universal `(H, Frame)`**, **ZERO `c0MheapFreeCap64Spec`**!
2. **Direct `sfL1WpEnv` & `sf3bEnvAt` Lifting:**
   - `sfL1WpEnv_has_quot_mk_name_exp_real`, `sfL1WpEnv_has_check_eq_type_real`,
     `sfL1WpEnv_has_env_add_quot0`, `sf3bEnvAt_add20_real_bundle`, `sf3bEnvAt_has_env_add_decl0`,
     and `sfCheckDeclHooksInSpec_le_realOut`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Spec Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsCoreAlgExprEq2 Core.Abstract Core.Cert Core.FullCert
open Env.Decl Env.Environment Env.Quot Env.AddDecl Env.Spec Env.ProofsDecl Env.ProofsUpstreamBase
open Env.ProofsEnv Env.ProofsEnvMut Env.Cert Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Env.QuotProofs Env.AddDeclProofs Env.AddDeclFullCert
open Kernel Wp Wp2 FullWpBadHdr FullWpL1Env FullWpL1Check FullWpL2Api
open FullWpCanon hiding sfCanonΓ_of_L1
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpDec UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaSnapWpBase UnivArenaSnapWpLift UnivArenaSnapWpExprBase UnivArenaSnapWpCleanCore
open UnivArenaSnapWpZone
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpZoneOps leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfQuotWpEnv sfCanonΓL1 sfCanonΓ1b sfCanonΓ2
  sfCanonΓ3aPre sfCanonΓ3a sfCanonΓ3bPre sfCanonΓ

private meta def elemMatchesO (h target : Lean.Expr) : Lean.MetaM Bool := do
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

private meta def findMemProofO (u : Lean.Level) (elTy target : Lean.Expr) :
    Nat → Lean.Expr → Lean.MetaM (Option Lean.Expr)
  | 0, _ => return none
  | fuel + 1, l0 => do
    let l := l0.consumeMData
    if let .letE _ _ val body _ := l then
      return ← findMemProofO u elTy target fuel (body.instantiate1 val)
    else if l.isAppOfArity ``HAppend.hAppend 6 then
      let a := l.getArg! 4; let b := l.getArg! 5
      if let some p ← findMemProofO u elTy target fuel a then
        return some (Lean.mkApp5 (.const ``List.mem_append_left [u]) elTy target a b p)
      if let some p ← findMemProofO u elTy target fuel b then
        return some (Lean.mkApp5 (.const ``List.mem_append_right [u]) elTy target a b p)
      return none
    else if l.isAppOfArity ``List.append 3 then
      let a := l.getArg! 1; let b := l.getArg! 2
      if let some p ← findMemProofO u elTy target fuel a then
        return some (Lean.mkApp5 (.const ``List.mem_append_left [u]) elTy target a b p)
      if let some p ← findMemProofO u elTy target fuel b then
        return some (Lean.mkApp5 (.const ``List.mem_append_right [u]) elTy target a b p)
      return none
    else if l.isAppOfArity ``List.cons 3 then
      let h := l.getArg! 1; let t := l.getArg! 2
      if ← elemMatchesO h target then
        return some (Lean.mkApp3 (.const ``List.mem_cons_self [u]) elTy target t)
      if let some p ← findMemProofO u elTy target fuel t then
        return some (Lean.mkApp5 (.const ``List.mem_cons_of_mem [u]) elTy h target t p)
      return none
    else if l.isAppOf ``List.nil then return none
    else if l.isAppOfArity ``LeanQbe.T.Module.fns 1 then
      if let some m' ← Lean.Meta.unfoldDefinition? (l.getArg! 0) then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← findMemProofO u elTy target fuel (m'.getAppArgs[0]!)
      return none
    else if let .proj _ 0 m := l then
      if let some m' ← Lean.Meta.unfoldDefinition? m then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← findMemProofO u elTy target fuel (m'.getAppArgs[0]!)
      return none
    else if l.isConst then
      if let some l' ← Lean.Meta.unfoldDefinition? l then
        return ← findMemProofO u elTy target fuel l'
      return none
    else return none

private meta def flattenConsO (fuel : Nat) (e0 : Lean.Expr) :
    Lean.MetaM (Option (List Lean.Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let e := e0.consumeMData
    if e.isAppOf ``List.nil then return some []
    else if e.isAppOfArity ``List.cons 3 then
      let h := e.getArg! 1; let t := e.getArg! 2
      if let some ts ← flattenConsO fuel t then return some (h :: ts)
      return none
    else if e.isAppOfArity ``HAppend.hAppend 6 then
      let a := e.getArg! 4; let b := e.getArg! 5
      if let (some as, some bs) := (← flattenConsO fuel a, ← flattenConsO fuel b) then
        return some (as ++ bs)
      return none
    else if e.isAppOfArity ``List.append 3 then
      let a := e.getArg! 1; let b := e.getArg! 2
      if let (some as, some bs) := (← flattenConsO fuel a, ← flattenConsO fuel b) then
        return some (as ++ bs)
      return none
    else if e.isConst then
      if let some e' ← Lean.Meta.unfoldDefinition? e then
        return ← flattenConsO fuel e'
      return none
    else return none

private meta def mkListExprO (u : Lean.Level) (elTy : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => Lean.mkApp (.const ``List.nil [u]) elTy
  | x :: xs => Lean.mkApp3 (.const ``List.cons [u]) elTy x (mkListExprO u elTy xs)

private meta def proveSublistLinearO (u : Lean.Level) (elTy : Lean.Expr) :
    List Lean.Expr → List Lean.Expr → Option Lean.Expr
  | [], [] => some (Lean.mkApp (.const ``List.Sublist.slnil [u]) elTy)
  | [], y :: ys => do
    let p ← proveSublistLinearO u elTy [] ys
    return Lean.mkApp5 (.const ``List.Sublist.cons [u]) elTy
      (mkListExprO u elTy []) (mkListExprO u elTy ys) y p
  | _ :: _, [] => none
  | x :: xs, y :: ys =>
    if x.consumeMData == y.consumeMData then do
      let p ← proveSublistLinearO u elTy xs ys
      return Lean.mkApp5 (.const ``List.Sublist.cons_cons [u]) elTy
        (mkListExprO u elTy xs) (mkListExprO u elTy ys) y p
    else do
      let p ← proveSublistLinearO u elTy (x :: xs) ys
      return Lean.mkApp5 (.const ``List.Sublist.cons [u]) elTy
        (mkListExprO u elTy (x :: xs)) (mkListExprO u elTy ys) y p

local elab "sub_spine" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  if !ty.isAppOfArity ``List.Sublist 3 then
    throwError "sub_spine: expected List.Sublist, got {ty}"
  let elTy := ty.getArg! 0; let lhs := ty.getArg! 1; let rhs := ty.getArg! 2
  let u ← Lean.Meta.getLevel elTy
  let u' := match u with | .succ v => v | _ => .zero
  let some xs ← flattenConsO 200 lhs | throwError "sub_spine: cannot flatten lhs {lhs}"
  let some ys ← flattenConsO 200 rhs | throwError "sub_spine: cannot flatten rhs {rhs}"
  let some pf ← pure (proveSublistLinearO u' elTy xs ys)
    | throwError "sub_spine: lhs is not an ordered sublist of rhs"
  g.assign pf

local elab "tbl_mem_o" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  if !ty.isAppOfArity ``Membership.mem 5 then
    throwError "tbl_mem_o: expected membership goal, got {ty}"
  let elTy := ty.getArg! 0; let listExpr := ty.getArg! 3; let target := ty.getArg! 4
  let u ← Lean.Meta.getLevel elTy
  let u' := match u with | .succ v => v | _ => .zero
  let some proof ← findMemProofO u' elTy target 500 listExpr
    | throwError "tbl_mem_o: could not find {target} in {listExpr}"
  g.assign proof

/-! ## 1. `0`-Upstream & `sfDecRealSpec` Specs (`0` `SfDeclStepWfAt`, `0` `ExtraLivePinSafe`!) -/

private theorem spec_to_lkCps_o {a b : List Ty} {S : Spec a b} {xs : Tup Val a}
    {m : Mem 64} {K : Post b} (h : S xs m K (fun _ _ _ _ => False)) : lkCps S xs K m := h

private theorem lkCps_to_spec_o {a b : List Ty} {S : Spec a b} {xs : Tup Val a}
    {m : Mem 64} {K : Post b} (h : lkCps S xs K m) : S xs m K (fun _ _ _ _ => False) := h

public section

/-- `0`-upstream `lk_env_is_quot_init` spec (`env ≠ 0 ∧ upEnv = 0`). -/
@[expose] def sfEnvIsQuotInit0Spec : Spec [i64] [i32] :=
  fun (env, ()) m Q X =>
    env ≠ 0#64 ∧ (∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m) ∧ lkEnvIsQuotInitSpec (env, ()) m Q X

/-- `0`-upstream `lk_env_find_raw` spec (`env ≠ 0 → upEnv = 0`). -/
@[expose] def sfEnvFindRaw0Spec : Spec [i64, i64, i64] [i64] :=
  fun (pool, env, nm, ()) m Q X =>
    (env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m) ∧
    lkEnvFindRawSpec (pool, env, nm, ()) m Q X

/-- `0`-upstream `lk_env_contains` spec. -/
@[expose] def sfEnvContains0Spec : Spec [i64, i64, i64] [i32] :=
  fun (pool, env, nm, ()) m Q _ =>
    lkCps sfEnvFindRaw0Spec (pool, env, nm, ())
      (fun (ci, ()) m' => Q (if ci ≠ 0#64 then 1#32 else 0#32, ()) m') m

/-- `0`-upstream `lean::quot_check_fresh` spec. -/
@[expose] def sfQuotCheckFresh0Spec : Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (_rt, pool, env, nm, ()) m Q _ =>
    lkCps sfEnvContains0Spec (pool, env, nm, ())
      (fun (c, ()) m1 => if c ≠ 0#32 then Q (false, 2#32, ()) m1 else Q (true, 0#32, ()) m1) m

/-- `0`-upstream `lk_env_insert_core` spec (`rt ≠ 0 ∧ env ≠ 0 ∧ upEnv = 0`). -/
@[expose] def sfEnvInsertCore0Spec : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (rt, pool, env, ci, ow, ()) m Q X =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ (∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m) ∧
    lkEnvInsertCoreSpec (rt, pool, env, ci, ow, ()) m Q X

/-- `0`-upstream `lk_env_add_const` spec (`allowOw = 0#32`). -/
@[expose] def sfEnvAddConst0Spec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, ci, ()) m Q X => sfEnvInsertCore0Spec (rt, pool, env, ci, 0#32, ()) m Q X

/-- `0`-upstream `lk_env_set_const` spec (`allowOw = 1#32`). -/
@[expose] def sfEnvSetConst0Spec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, ci, ()) m Q X => sfEnvInsertCore0Spec (rt, pool, env, ci, 1#32, ()) m Q X

/-- `0`-upstream `lean::env_store_const` spec (general 8-ctor `sfEnvUpdateCleanSingleGenSpec`). -/
@[expose] def sfEnvStoreConst0Spec : Spec [i64, i64, i64, i64, i32] [.bool, i32] :=
  lkEnvStoreConstSpec sfEnvAddConst0Spec sfEnvSetConst0Spec sfEnvUpdateCleanSingleGenSpec

/-- Real-`sfDecRealSpec` list decrement (`0` `ExtraLivePinSafe`!). -/
@[expose] def sfDecListReal (rt : BitVec 64) : List (BitVec 64) → Post [] → Mem 64 → Prop
  | [], Q, m => Q () m
  | o :: os, Q, m => lkCps sfDecRealSpec (rt, o, ()) (fun _ m' => sfDecListReal rt os Q m') m

theorem sfDecListReal_mono (rt : BitVec 64) :
    ∀ (os : List (BitVec 64)) {m : Mem 64} {Q1 Q2 : Post []},
      sfDecListReal rt os Q1 m → (∀ m', Q1 () m' → Q2 () m') → sfDecListReal rt os Q2 m
  | [], _, _, _, h, hi => hi _ h
  | _ :: rest, _, _, _, h, hi =>
    lkCps_mono sfDecRealSpec_mono h fun _ _ h1 => sfDecListReal_mono rt rest h1 hi

theorem lkDecList_le_sfDecListReal (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (rt : BitVec 64)
    (os : List (BitVec 64)) :
    ∀ {m : Mem 64} {Q : Post []}, lkDecList rt os Q m → sfDecListReal rt os Q m := by
  induction os with
  | nil => intro _ _ h; exact h
  | cons o rest ih =>
    intro m Q h
    exact lkCps_mono sfDecRealSpec_mono
      (spec_to_lkCps_o (lkDecCoreSpec_le_sfDecReal hnd _ _ _ _ (lkCps_to_spec_o h)))
      fun _ _ h1 => ih h1

/-- Real-`sfDecRealSpec` rollback unwind (`0` `ExtraLivePinSafe`!). -/
@[expose] def sfQuotRbUnwindReal (rt pool env n2 n1 n0 : BitVec 64)
    (os : List (BitVec 64)) (Q : Post []) (m : Mem 64) : Prop :=
  lkCps lkEnvEraseSpec (rt, pool, env, n2, ()) (fun _ =>
  lkCps lkEnvEraseSpec (rt, pool, env, n1, ()) (fun _ =>
  lkCps lkEnvEraseSpec (rt, pool, env, n0, ()) (fun _ =>
  sfDecListReal rt os Q))) m

theorem sfQuotRbUnwindReal_mono {rt pool env n2 n1 n0 : BitVec 64} {os : List (BitVec 64)}
    {m : Mem 64} {Q1 Q2 : Post []}
    (h : sfQuotRbUnwindReal rt pool env n2 n1 n0 os Q1 m) (hi : ∀ m', Q1 () m' → Q2 () m') :
    sfQuotRbUnwindReal rt pool env n2 n1 n0 os Q2 m :=
  lkCps_mono lkEnvEraseSpec_mono h fun _ _ h1 =>
  lkCps_mono lkEnvEraseSpec_mono h1 fun _ _ h2 =>
  lkCps_mono lkEnvEraseSpec_mono h2 fun _ _ h3 => sfDecListReal_mono rt os h3 hi

/-- Real-`lkNameMkStrExtDecSpec` `lk_quot_mk_name` spec (uses `lkDecExtOrDecodeSpec` on OOM so
even mid-`lk_name_mk_str` OOM needs ZERO `ExtraLivePinSafe`!). -/
@[expose] def sfQuotMkNameRealSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pre, spec, ()) m Q _ =>
    let blen := spec >>> 48
    let ulen := (spec >>> 32) &&& 0xFFFF#64
    let rawB := spec &&& 0xFFFFFFFF#64
    if 4 < blen.toNat then Q (0#64, ()) m
    else
      let sz := blen + 1#64
      let total := 32 + sz.toNat
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        (∀ m1, MultiMayOom regs total →
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 → Q (0#64, ()) m1) ∧
        (∀ s m1,
          (∃ (regs1 : List RegionEntry) (cap1 : Nat),
            SameRegionsGeom regs regs1 ∧ s ≠ 0#64 ∧ s.toNat % 16 = 0 ∧
            isTaggedScalar s = false ∧ total ≤ cap1 ∧ cap1 = allocCap total ∧ live s = none ∧
            (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
             lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
             LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
             cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sz ⋆ cell64 (s + 24#64) ulen ⋆
             bytes (s + 32#64) (lkQuotPackedBytes blen.toNat rawB ++ [0]) ⋆
             region (s + BitVec.ofNat 64 (32 + sz.toNat)) (cap1 - (32 + sz.toNat)) ⋆ R) m1) →
          lkCps lkIncSpec (pre, ()) (fun () =>
          lkCps lkNameMkStrExtDecSpec (rt, pre, s, ()) Q) m1)

/-- Real-`sfQuotMkNameRealSpec` `lean__quot_mk_name_exp` spec. -/
@[expose] def sfQuotMkNameExpRealSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun (rt, pre, spec, ()) m Q _ =>
    lkCps sfQuotMkNameRealSpec (rt, pre, spec, ())
      (fun (nm, ()) m1 => if nm = 0#64 then Q (false, 0#64, 15#32, ()) m1
        else Q (true, nm, 0#32, ()) m1) m

theorem sfQuotMkNameRealSpec_mono : SpecMono sfQuotMkNameRealSpec := by
  rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [sfQuotMkNameRealSpec] at h ⊢
  by_cases hgt : 4 < (spec >>> 48).toNat
  · rw [ite_eq_left hgt] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hgt] at h ⊢
  rcases h with ⟨regs, live, rm, R, hm, hOom, hCont⟩
  refine ⟨regs, live, rm, R, hm, fun m1 ho hm1 => hi _ _ (hOom m1 ho hm1), fun s m1 hs => ?_⟩
  exact lkCps_mono lkIncSpec_mono (hCont s m1 hs) fun () _ h2 =>
    lkCps_mono lkNameMkStrExtDecSpec_mono h2 fun r m' => hi r m'

theorem sfQuotMkNameExpRealSpec_mono : SpecMono sfQuotMkNameExpRealSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono sfQuotMkNameRealSpec_mono h fun ⟨nm, ⟨⟩⟩ m1 h1 => by
    dsimp only at h1 ⊢
    by_cases h0 : nm = 0#64
    · rw [ite_eq_left h0] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right h0] at h1 ⊢; exact hi _ _ h1

theorem lkQuotMkNameSpec_le_real :
    ∀ xs m Q X, lkQuotMkNameSpec xs m Q X → sfQuotMkNameRealSpec xs m Q X := by
  rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q _ h
  dsimp only [lkQuotMkNameSpec, sfQuotMkNameRealSpec] at h ⊢
  by_cases hgt : 4 < (spec >>> 48).toNat
  · rw [ite_eq_left hgt] at h ⊢; exact h
  rw [ite_eq_right hgt] at h ⊢
  rcases h with ⟨regs, live, rm, R, hm, hOom, hCont⟩
  refine ⟨regs, live, rm, R, hm, hOom, fun s m1 hs =>
    lkCps_mono lkIncSpec_mono (hCont s m1 hs) fun () _ h2 => ?_⟩
  rcases h2 with ⟨pH, bs, rg, lv, rm0, R0, h1, h2, h3, h4, h5⟩
  exact ⟨pH, bs, rg, lv, rm0, R0, h1, h2, h3, fun m2 ho hm2 =>
    Or.inl (Or.inl (lkDecCoreSpec_mono _ _ _ _ _ _ (h4 m2 ho hm2) fun _ _ h6 =>
      Or.inl (Or.inl h6))), h5⟩

theorem lkQuotMkNameExpSpec_le_real :
    ∀ xs m Q X, lkQuotMkNameExpSpec xs m Q X → sfQuotMkNameExpRealSpec xs m Q X :=
  fun _ _ _ _ h => spec_to_lkCps_o (lkQuotMkNameSpec_le_real _ _ _ _ (lkCps_to_spec_o h))

/-- Real-`sfDecRealSpec` `lean__check_eq_type` spec (`0` `ExtraLivePinSafe`!). -/
@[expose] def sfLeanCheckEqTypeRealSpec (S_eqv : Spec [i64, i64, i64, i64] [i32])
    (S_find : Spec [i64, i64, i64, i64] [i64]) : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 then Q (false, 13#32, ()) m
    else lkCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x0002000200007145#64, ())
      (fun (ok, nmEq, err, ()) m1 =>
      if !ok then Q (false, err, ()) m1
      else lkCps S_find (rt, pool, env, nmEq, ()) (fun (eqInfo, ()) m2 =>
      if eqInfo = 0#64 then sfDecListReal rt [nmEq] (fun () m3 => Q (false, 1#32, ()) m3) m2
      else lkCps (lkCinfoIsKindSpec 5#32) (eqInfo, ()) (fun (isInd, ()) m3 =>
      if isInd = 0#32 then sfDecListReal rt [nmEq] (fun () m4 => Q (false, 13#32, ()) m4) m3
      else lkCps (lkCinfoCValFieldSpec 1) (eqInfo, ()) (fun (eqLps, ()) =>
      lkCps lkListLengthSpec (eqLps, ()) (fun (nLps, ()) m4 =>
      if nLps ≠ 1#64 then sfDecListReal rt [nmEq] (fun () m5 => Q (false, 13#32, ()) m5) m4
      else lkCps lkCinfoValSpec (eqInfo, ()) (fun (eqVal, ()) =>
      lkCps (lkFieldGetSpec 4) (eqVal, ()) (fun (eqCtors, ()) =>
      lkCps lkListLengthSpec (eqCtors, ()) (fun (nCt, ()) m5 =>
      if nCt ≠ 1#64 then sfDecListReal rt [nmEq] (fun () m6 => Q (false, 13#32, ()) m6) m5
      else lkCps lkListHeadSpec (eqLps, ()) (fun (uEq, ()) =>
      lkCps lkQuotMkExpectedEqTypeSpec (rt, uEq, ()) (fun (expEq, ()) m6 =>
      if expEq = 0#64 then sfDecListReal rt [nmEq] (fun () m7 => Q (false, 15#32, ()) m7) m6
      else lkCps (lkCinfoCValFieldSpec 2) (eqInfo, ()) (fun (eqTy, ()) =>
      lkCps S_eqv (rt, pool, expEq, eqTy, ()) (fun (eq1, ()) m7 =>
      if eq1 = 2#32 then sfDecListReal rt [expEq, nmEq] (fun () m8 => Q (false, 15#32, ()) m8) m7
      else if eq1 ≠ 1#32 then
        sfDecListReal rt [expEq, nmEq] (fun () m8 => Q (false, 13#32, ()) m8) m7
      else sfDecListReal rt [expEq] (fun () m8 =>
      lkCps lkListHeadSpec (eqCtors, ()) (fun (reflNm, ()) =>
      lkCps S_find (rt, pool, env, reflNm, ()) (fun (rInfo, ()) m9 =>
      if rInfo = 0#64 then sfDecListReal rt [nmEq] (fun () m10 => Q (false, 1#32, ()) m10) m9
      else lkCps (lkCinfoCValFieldSpec 1) (rInfo, ()) (fun (rLps, ()) =>
      lkCps lkListLengthSpec (rLps, ()) (fun (nRL, ()) m10 =>
      if nRL ≠ 1#64 then sfDecListReal rt [nmEq] (fun () m11 => Q (false, 13#32, ()) m11) m10
      else lkCps lkListHeadSpec (rLps, ()) (fun (uRefl, ()) =>
      lkCps lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uRefl, ()) (fun (expR, ()) m11 =>
      if expR = 0#64 then sfDecListReal rt [nmEq] (fun () m12 => Q (false, 15#32, ()) m12) m11
      else lkCps (lkCinfoCValFieldSpec 2) (rInfo, ()) (fun (rTy, ()) =>
      lkCps S_eqv (rt, pool, rTy, expR, ()) (fun (eq2, ()) m12 =>
      if eq2 = 2#32 then sfDecListReal rt [expR, nmEq] (fun () m13 => Q (false, 15#32, ()) m13) m12
      else if eq2 ≠ 1#32 then
        sfDecListReal rt [expR, nmEq] (fun () m13 => Q (false, 13#32, ()) m13) m12
      else sfDecListReal rt [expR, nmEq] (fun () m13 => Q (true, 0#32, ()) m13) m12))
        m11)) m10)) m9)) m8) m7)) m6)) m5))) m4)) m3) m2) m1) m

/-- Real-`sfDecRealSpec` `lean::env_add_quot` spec (`0` `ExtraLivePinSafe`!). -/
@[expose] def sfLeanEnvAddQuotRealSpec
    (S_isQ : Spec [i64] [i32]) (S_fresh : Spec [i64, i64, i64, i64] [.bool, i32])
    (S_add : Spec [i64, i64, i64, i64] [i32])
    (S_eqv : Spec [i64, i64, i64, i64] [i32]) (S_find : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      sfDecListReal rt os (fun () m'' => Q (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
        (m' : Mem 64) : Prop :=
      sfQuotRbUnwindReal rt pool env n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    if rt = 0#64 ∨ env = 0#64 then Q (false, 13#32, ()) m
    else lkCps S_isQ (env, ()) (fun (qi, ()) m1 =>
    if qi ≠ 0#32 then Q (true, 0#32, ()) m1
    else lkExpVoidCps (sfLeanCheckEqTypeRealSpec S_eqv S_find) (rt, pool, env, ()) errQ
    (lkExpValCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x00040004746F7551#64, ()) errQ fun nmQ =>
    lkExpValCps sfQuotMkNameExpRealSpec (rt, nmQ, 0x0002000200006B6D#64, ())
      (decErr [nmQ]) fun nmMk =>
    lkExpValCps sfQuotMkNameExpRealSpec (rt, nmQ, 0x000400047466696C#64, ())
      (decErr [nmMk, nmQ]) fun nmL =>
    lkExpValCps sfQuotMkNameExpRealSpec (rt, nmQ, 0x0003000300646E69#64, ())
      (decErr [nmL, nmMk, nmQ]) fun nmI =>
    let nms4 := [nmI, nmL, nmMk, nmQ]
    lkExpVoidCps S_fresh (rt, pool, env, nmQ, ()) (decErr nms4)
    (lkExpVoidCps S_fresh (rt, pool, env, nmMk, ()) (decErr nms4)
    (lkExpVoidCps S_fresh (rt, pool, env, nmL, ()) (decErr nms4)
    (lkExpVoidCps S_fresh (rt, pool, env, nmI, ()) (decErr nms4)
    (lkExpValCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x0002000200007145#64, ())
      (decErr nms4) fun nmEq =>
    lkExpValCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x0001000100000075#64, ())
      (decErr (nmEq :: nms4)) fun nmU =>
    lkExpValCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x0001000100000076#64, ())
      (decErr (nmU :: nmEq :: nms4)) fun nmV =>
    let nms7 := nmV :: nmU :: nmEq :: nms4
    lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
    if lvlU = 0#64 then decErr nms7 15#32 m14
    else lkCps lkIncSpec (nmV, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
    if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
    else lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkListConsSpec (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
    if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
    else lkCps lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
    let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
    if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
    else lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    let addS := lkQuotAddConstExpSpec S_add
    lkExpVoidCps addS (rt, pool, env, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps addS (rt, pool, env, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps addS (rt, pool, env, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps addS (rt, pool, env, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (env, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, env, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := sfQuotRbUnwindReal rt pool env 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, env, nmQ, nmMk, nmL, nmI, ()) (fun () => kEnd) mC
        else kEnd mC)))))))))) m17) m16)) m15)) m14))))))) m1) m

/-- `0`-upstream real-`sfDecRealSpec` `lk_env_add_quot` spec (`0` `ExtraLivePinSafe`!). -/
@[expose] def sfEnvAddQuot0Spec : Spec [i64, i64, i64] [i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    lkCps (sfLeanEnvAddQuotRealSpec sfEnvIsQuotInit0Spec sfQuotCheckFresh0Spec sfEnvAddConst0Spec
      lkExprEqvSpec sfEnvFindRtLocalSpec)
      (rt, pool, env, ()) (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') m

/-- Real-`sfDecRealSpec` `lean::add_decl_tc_{check,ensure_sort}` spec. -/
@[expose] def sfTcExprCallRealSpec (Ψ : CodeSpecEnv) (slotOff : BitVec 64)
    (nullErr : BitVec 32) : Spec [i64, i64, i64, i32, i64, i64] [.bool, i64, i32] :=
  fun (rt, ops, env, safety, a, b, ()) m Q _ =>
    ∃ (fnPtr tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
      (cell64 (ops + slotOff) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
        cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m ∧
      ∀ mw, (cell64 (ops + slotOff) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
        cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
      Ψ fnPtr [i64, i64, i32, i64, i64, i64] [i64]
        (tcCtx, env, safety, a, b, ops + 48#64, ()) mw
        (fun (raw, ()) m1 =>
          ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
            (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
            if err ≠ 0#32 ∨ raw = 0#64 then
              let ec := if err ≠ 0#32 then err else nullErr
              if raw ≠ 0#64 then
                lkCps sfDecRealSpec (rt, raw, ()) (fun _ m2 => Q (false, 0#64, ec, ()) m2) m1
              else Q (false, 0#64, ec, ()) m1
            else Q (true, raw, 0#32, ()) m1)
        (fun _ _ _ _ => False)

/-- Real-`sfDecRealSpec` `lean::check_constant_val` spec. -/
@[expose] def sfLeanCheckConstantValRealSpec (Ψ : CodeSpecEnv)
    (S_chkNm : Spec [i64, i64, i64] [i32]) : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, cval, safety, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true then Q (false, 13#32, ()) m
    else if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (chkFn esFn : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 ops chkFn ⋆ cell64 (ops + 8#64) esFn ⋆ R0) m ∧
      if chkFn = 0#64 ∨ esFn = 0#64 then Q (false, 13#32, ()) m
      else lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
      lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
      lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
      lkCps S_chkNm (pool, env, nm, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) errQ
      (lkCps lkCheckDupUnivParamsSpec (pool, lps, ()) (fun (e2, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e2, ()) errQ
      (lkCps sfExprCheckStructuralGenSpec (rt, ty, ()) (fun (e3s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e3s, ()) errQ
      (lkCps lkCheckNoMVarNoFVarSpec (ty, ()) (fun (e3, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e3, ()) errQ
      (lkCps lkCheckNoLooseBVarsSpec (ty, ()) (fun (e4, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e4, ()) errQ
      (lkExpValCps (sfTcExprCallRealSpec Ψ 0#64 13#32) (rt, ops, env, safety, ty, lps, ()) errQ
        fun sortE =>
      lkExpValCps (sfTcExprCallRealSpec Ψ 8#64 7#32) (rt, ops, env, safety, sortE, ty, ())
        (fun e m' => lkCps sfDecRealSpec (rt, sortE, ()) (fun _ m'' => Q (false, e, ()) m'') m')
        fun ens =>
          lkCps sfDecRealSpec (rt, ens, ()) (fun _ =>
          lkCps sfDecRealSpec (rt, sortE, ()) (fun _ m'' => Q (true, 0#32, ()) m''))))))))))))))) m

/-- Real-`sfDecRealSpec` `lean::check_val_has_type` spec. -/
@[expose] def sfLeanCheckValHasTypeRealSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, env, cval, val, safety, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true then Q (false, 13#32, ()) m
    else if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (chkFn deqFn : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 ops chkFn ⋆ cell64 (ops + 24#64) deqFn ⋆ R0) m ∧
      if chkFn = 0#64 ∨ deqFn = 0#64 then Q (false, 13#32, ()) m
      else lkCps sfExprCheckStructuralGenSpec (rt, val, ()) (fun (e0s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e0s, ()) errQ
      (lkCps lkCheckNoMVarNoFVarSpec (val, ()) (fun (e0, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e0, ()) errQ
      (lkCps lkCheckNoLooseBVarsSpec (val, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) errQ
      (lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
      lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
      lkExpValCps (sfTcExprCallRealSpec Ψ 0#64 13#32) (rt, ops, env, safety, val, lps, ()) errQ
        fun valTy =>
      lkExpBoolCps (lkTcIsDefEqSpec Ψ) (rt, ops, env, safety, valTy, ty, ())
        (fun e m' => lkCps sfDecRealSpec (rt, valTy, ()) (fun _ m'' => Q (false, e, ()) m'') m')
        fun deq m' =>
          lkCps sfDecRealSpec (rt, valTy, ()) (fun _ m'' =>
            if deq = false then Q (false, 3#32, ()) m'' else Q (true, 0#32, ()) m'') m')))))))) m

/-- Real-`sfDecRealSpec` `lean::add_axiom` spec. -/
@[expose] def sfLeanAddAxiomGenRealSpec (Ψ : CodeSpecEnv)
    (S_chkNm : Spec [i64, i64, i64] [i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 0#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps S_store (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
        lkCps (lkScalarU8GetSpec 8) (v, ()) (fun (iu, ()) =>
        lkExpVoidCps (sfLeanCheckConstantValRealSpec Ψ S_chkNm)
          (rt, pool, env, cval, if iu ≠ 0#32 then 0#32 else 1#32, ops, ())
          (fun e m' => Q (false, e, ()) m') store)) m2
      else store m2) m1) m

/-- Real-`sfDecRealSpec` `lean::add_defn` spec. -/
@[expose] def sfLeanAddDefnGenRealSpec (Ψ : CodeSpecEnv)
    (S_chkNm : Spec [i64, i64, i64] [i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 1#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) =>
    lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
    lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
    lkCps (lkScalarU8GetSpec 32) (v, ()) (fun (safety, ()) m2 =>
      if safety = 0#32 then
        let postHdr := fun m3 =>
          lkExpVoidCps S_store (rt, pool, env, decl, check, ()) errQ
            (fun m4 => if check ≠ 0#32 then
              lkExpVoidCps (sfLeanCheckValHasTypeRealSpec Ψ)
                (rt, env, cval, val, 0#32, ops, ())
                (fun e m5 => lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
                  lkCps lkEnvEraseSpec (rt, pool, env, nm, ()) (fun _ m6 =>
                    Q (false, e, ()) m6)) m5)
                (fun m5 => Q (true, 0#32, ()) m5) m4
            else Q (true, 0#32, ()) m4) m3
        if check ≠ 0#32 then
          lkExpVoidCps (sfLeanCheckConstantValRealSpec Ψ S_chkNm)
            (rt, pool, env, cval, 0#32, ops, ()) errQ postHdr m2
        else postHdr m2
      else
        let store := fun m' => lkCps S_store (rt, pool, env, decl, check, ()) Q m'
        if check ≠ 0#32 then
          lkExpVoidCps (sfLeanCheckConstantValRealSpec Ψ S_chkNm)
            (rt, pool, env, cval, 1#32, ops, ()) errQ
            (fun m3 => lkExpVoidCps (sfLeanCheckValHasTypeRealSpec Ψ)
              (rt, env, cval, val, 1#32, ops, ()) errQ store m3) m2
        else store m2)))) m1) m

/-- Real-`sfDecRealSpec` `lean::add_thm` spec. -/
@[expose] def sfLeanAddThmGenRealSpec (Ψ : CodeSpecEnv)
    (S_chkNm : Spec [i64, i64, i64] [i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 2#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps S_store (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        if ops = 0#64 then Q (false, 13#32, ()) m2
        else ∃ (ipFn : BitVec 64) (R0 : Mem 64 → Prop),
          (cell64 (ops + 16#64) ipFn ⋆ R0) m2 ∧
          if ipFn = 0#64 then Q (false, 13#32, ()) m2
          else lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
          lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
          lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
          lkExpVoidCps (sfLeanCheckConstantValRealSpec Ψ S_chkNm)
            (rt, pool, env, cval, 1#32, ops, ()) errQ
            (fun m3 => lkExpBoolCps (lkTcIsPropSpec Ψ) (rt, ops, env, 1#32, ty, ()) errQ
              (fun isP m4 => if isP = false then Q (false, 12#32, ()) m4
                else lkExpVoidCps (sfLeanCheckValHasTypeRealSpec Ψ)
                  (rt, env, cval, val, 1#32, ops, ()) errQ store m4) m3)))) m2
      else store m2) m1) m

/-- `0`-upstream real-`sfDecRealSpec` `lk_env_add_decl` entry spec (`0` `ExtraLivePinSafe`!). -/
@[expose] def sfEnvAddDecl0Spec (Ψ : CodeSpecEnv) : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q X =>
    (env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m) ∧
    lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuot0Spec
      (sfLeanAddAxiomGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddDefnGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralGenSpec sfEnvStoreConst0Spec)
      (sfLeanAddMutualLocalSpec Ψ)) (rt, pool, env, decl, check, ops, ()) m Q X

/-- **Clean Snapped Input Contract for `lk_sf_check_decl_hooks` (`sfCheckDeclHooksInSpec`):**
literally `lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec (sfEnvAddDecl0Spec Ψ)` —
**ZERO `SfDeclStepWfAt`**, **ZERO `ExtraLivePinSafe`**, **ZERO universal `(H, Frame)`**,
**ZERO `c0MheapFreeCap64Spec`**! -/
@[expose] def sfCheckDeclHooksInSpec (ro : RoState) (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec (sfEnvAddDecl0Spec Ψ)

end

/-! ## 2. Monotonicity & `0`-Upstream Converters -/

private theorem upCell64_det_o {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 a v1 ⋆ R1) m) (h2 : ∃ R2, (cell64 a v2 ⋆ R2) m) : v1 = v2 := by
  obtain ⟨_, hm1⟩ := h1; obtain ⟨_, hm2⟩ := h2
  have e1 := loadVal_cell64 hm1; have e2 := loadVal_cell64 hm2
  rw [e1] at e2; exact Option.some.inj e2

private theorem lkEnvIsQuotInit_to_sfLocal_o {env : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (hne : env ≠ 0#64) (hup : ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkEnvIsQuotInitSpec (env, ()) m Q X) : lkSfEnvIsQuotInitSpec (env, ()) m Q X := by
  rcases h with ⟨q, up, R, hm, hbr⟩
  have hEq : up = 0#64 := upCell64_det_o ⟨cell (t := i32) (env + 32#64) q ⋆ R, by fperm hm⟩ hup
  subst hEq; dsimp only [lkSfEnvIsQuotInitSpec]; rw [ite_eq_right hne]
  refine ⟨q, cell64 (env + 48#64) 0#64 ⋆ R, by fperm hm, ?_⟩
  by_cases hq : (q &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hq] at hbr ⊢; exact hbr
  · rw [ite_eq_right hq, ite_eq_left rfl] at hbr; rw [ite_eq_right hq]; exact hbr

private theorem lkEnvFindRaw_to_sfLocal_o {pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkEnvFindRawSpec (pool, env, nm, ()) m Q X) :
    lkSfEnvFindLocalSpec (pool, env, nm, ()) m Q X := by
  dsimp only [lkEnvFindRawSpec, lkSfEnvFindLocalSpec] at h ⊢
  by_cases hb : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left hb] at h ⊢; exact h
  rw [ite_eq_right hb] at h ⊢; have hne : env ≠ 0#64 := fun hx => hb (Or.inl hx)
  rcases h with ⟨es, cap, up, R1, hm1, hbr⟩
  have hEq : up = 0#64 :=
    upCell64_det_o ⟨cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1, by fperm hm1⟩
    (hup hne)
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

private theorem lkCheckName_to_sfLocal_o {pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkCheckNameSpec (pool, env, nm, ()) m Q X) :
    sfCheckNameLocalSpec (pool, env, nm, ()) m Q X := by
  dsimp only [lkCheckNameSpec, sfCheckNameLocalSpec, lkEnvContainsSpec,
    lkSfEnvContainsLocalSpec, lkCps] at h ⊢
  by_cases hb : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left hb] at h ⊢; exact h
  rw [ite_eq_right hb] at h ⊢; exact lkEnvFindRaw_to_sfLocal_o hup h

private theorem lkEnvRehashSpec_mono_o : SpecMono lkEnvRehashSpec := by
  rintro ⟨mh, env, nc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩ hi
  refine ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
  by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
      0x04000000 < nc.toNat ∨ nc.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
  · rw [ite_eq_right hbad] at hbr ⊢
    rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOk, hm, hOom, hPost⟩
    exact ⟨regs, live, oldSlots, oldAlloc, hOk, hm,
      fun m1 hoom hm1 => hi _ _ (hOom m1 hoom hm1),
      fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1 =>
        hi _ _ (hPost ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1)⟩

private theorem lkEnvInsertCore_to_sfLocal_o {rt pool env ci : BitVec 64} {ow : BitVec 32}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrt : rt ≠ 0#64) (henv : env ≠ 0#64) (hup : ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkEnvInsertCoreSpec (rt, pool, env, ci, ow, ()) m Q X) :
    lkSfEnvInsertCoreLocalSpec (rt, pool, env, ci, ow, ()) m Q X := by
  have hWrap : ∀ (e c n h0 : BitVec 64) (aw : BitVec 32) es cap len tm qi tl ver up ug sl R mx P,
      lkEnvInsertSlotWrap e c n h0 aw es cap len tm qi tl ver up ug sl R mx P →
      lkSfEnvInsertSlotWrap e c n h0 aw mx P := by
    intro e c n h0 aw es cap len tm qi tl ver up ug sl R mx P hw
    dsimp only [lkEnvInsertSlotWrap, lkSfEnvInsertSlotWrap] at hw ⊢
    by_cases ha : aw = 0#32
    · rw [ite_eq_left ha] at hw ⊢; exact ⟨es, cap, len, tm, qi, tl, ver, up, ug, sl, R, hw⟩
    · rw [ite_eq_right ha] at hw ⊢; rcases hw with ⟨hm, hk⟩
      unfold lkEnvFullMem lkEnvStructMem at hm
      refine ⟨qi, cell64 e es ⋆ cell64 (e + 8#64) cap ⋆ cell64 (e + 16#64) len ⋆
        cell64 (e + 24#64) tm ⋆ cell (t := i32) (e + 36#64) tl ⋆ cell64 (e + 40#64) ver ⋆
        cell64 (e + 48#64) up ⋆ cell64 (e + 56#64) ug ⋆ lkEnvSlots es sl ⋆ R, by fperm hm,
        fun m' hm' => ⟨es, cap, len, tm, qi &&& 1#32, tl, ver, up, ug, sl, R,
          hk m' (by unfold lkEnvFullMem lkEnvStructMem; fperm hm')⟩⟩
  have hAfter : ∀ (r e c n h0 : BitVec 64) (aw : BitVec 32) es cap len tm qi tl ver ug sl R mx P,
      lkEnvInsertAfterLocalSpec r e c n h0 aw es cap len tm qi tl ver 0#64 ug sl R mx P →
      lkSfEnvInsertAfterLocalSpec r e c n h0 aw cap len tm mx P := by
    intro r e c n h0 aw es cap len tm qi tl ver ug sl R mx P ha
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec,
      lkSfEnvInsertAfterLocalSpec] at ha ⊢
    rw [ite_eq_right (fun hx => hx.2 rfl)] at ha
    by_cases hc : cap = 0#64
    · rw [ite_eq_left hc] at ha ⊢
      refine lkCps_mono lkEnvRehashSpec_mono_o ha fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
      rw [ite_eq_right ho] at h2 ⊢
      rcases h2 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
      exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    · rw [ite_eq_right hc] at ha ⊢
      by_cases hg : (cap * 3#64).ult ((len + tm + 1#64) * 4#64) = true
      · rw [ite_eq_left hg] at ha ⊢
        refine lkCps_mono lkEnvRehashSpec_mono_o ha fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
        dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
        rw [ite_eq_right ho] at h2 ⊢
        rcases h2 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
        exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
      · rw [ite_eq_right hg] at ha ⊢; exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha
  dsimp only [lkEnvInsertCoreSpec, lkSfEnvInsertCoreLocalSpec] at h ⊢
  by_cases hci : ci = 0#64 ∨ isTaggedScalar ci = true
  · rw [ite_eq_left hci] at h; rw [ite_eq_left (Or.inr (Or.inr hci))]; exact h
  rw [ite_eq_right hci] at h
  rw [ite_eq_right (by rintro (rfl | rfl | hc); exact hrt rfl; exact henv rfl; exact hci hc)]
  have hns : ¬ isTaggedScalar ci = true := fun hs => hci (Or.inr hs)
  dsimp only [TypeChecker.EngineWpState.lkCps, lkCinfoKindSpec, lkObjTagSpec] at h ⊢
  rw [ite_eq_right hns] at h ⊢
  rcases h with ⟨hdr, Rh, hmH, hbr0⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases hk7 : 7 < (hdr.tag.setWidth 32).toNat
  · rw [ite_eq_left hk7] at hbr0 ⊢; exact hbr0
  rw [ite_eq_right hk7] at hbr0 ⊢
  dsimp only [TypeChecker.EngineWpState.lkCps, lkCinfoCValFieldSpec] at hbr0 ⊢
  rcases hbr0 with ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, hbr1⟩
  refine ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, ?_⟩
  by_cases hnm : nm = 0#64; · rw [ite_eq_left hnm] at hbr1 ⊢; exact hbr1
  rw [ite_eq_right hnm] at hbr1 ⊢
  rcases hbr1 with ⟨qnm, es, cap, len, tm, qi, tl, ver, upEnv, upGen, slots, R, hUpNm, hmEnv, hBr⟩
  have hUpEq : upEnv = 0#64 := upCell64_det_o (by
    unfold lkEnvFullMem lkEnvStructMem at hmEnv
    exact ⟨_, (by fperm hmEnv : (cell64 (env + 48#64) upEnv ⋆ _) m)⟩) hup
  subst hUpEq
  refine ⟨qnm, hUpNm, es, cap, len, tm, qi, tl, ver, 0#64, upGen, slots, R, ?_, ?_⟩
  · by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hc] at hmEnv ⊢; exact hmEnv
    · rw [ite_eq_right hc] at hmEnv ⊢; fperm hmEnv
  · by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hc] at hBr ⊢
      rcases hBr with ⟨kns, hpow, hlt, hsl, hms, hpr⟩
      refine ⟨kns, hpow, hlt, hsl, hms, ?_⟩
      cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat with
      | some j => rw [hfs] at hpr; exact hpr
      | none => rw [hfs] at hpr; exact hAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpr
    · rw [ite_eq_right hc] at hBr ⊢; exact hAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBr

public section

theorem sfEnvStoreConst0_to_local {rt pool env ci : BitVec 64} {chk : BitVec 32}
    {m : Mem 64} {Q : Post [.bool, i32]} {X : XPost}
    (h : sfEnvStoreConst0Spec (rt, pool, env, ci, chk, ()) m Q X) :
    sfEnvStoreConstLocalSpec (rt, pool, env, ci, chk, ()) m Q X := by
  dsimp only [sfEnvStoreConst0Spec, sfEnvStoreConstLocalSpec, lkEnvStoreConstSpec, lkCps] at h ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h ⊢; exact lkEnvInsertCore_to_sfLocal_o h.1 h.2.1 h.2.2.1 h.2.2.2
  · rw [ite_eq_right hc] at h ⊢; exact lkEnvInsertCore_to_sfLocal_o h.1 h.2.1 h.2.2.1 h.2.2.2

theorem sfTcExprCallRealSpec_mono {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    (off : BitVec 64) (ne : BitVec 32) : SpecMono (sfTcExprCallRealSpec Ψ off ne) := by
  rintro ⟨rt, ops, env, saf, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨f, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨f, tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk1 mw hmw) ?_⟩
  rintro ⟨raw, ⟨⟩⟩ m1 ⟨e, R2, hm2, hbr⟩; refine ⟨e, R2, hm2, ?_⟩
  by_cases hb : e ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr ⊢
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr] at hbr ⊢
      exact lkCps_mono sfDecRealSpec_mono hbr fun _ _ hq => hi _ _ hq
    · rw [ite_eq_right hr] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right hb] at hbr ⊢; exact hi _ _ hbr

end

private theorem lkFieldGetSpec_mono_o (i : Nat) : SpecMono (lkFieldGetSpec i) := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkCtorGetSpec_mono_o : SpecMono lkCtorGetSpec := by
  rintro ⟨p, i, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkScalarU8GetSpec_mono_o (off : Nat) : SpecMono (lkScalarU8GetSpec off) := by
  rintro ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkExpectOkRcSpec_mono_o : SpecMono lkExpectOkRcSpec := by
  rintro ⟨_, e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkExpectOkRcSpec] at h ⊢
  by_cases he : e ≠ 0#32
  · rw [ite_eq_left he] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right he] at h ⊢; exact hi _ _ h

private theorem lkCheckDupUnivParamsSpec_mono_o : SpecMono lkCheckDupUnivParamsSpec := by
  rintro ⟨p, l, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckDupUnivParamsSpec] at h ⊢
  by_cases hl : l = 0#64
  · rw [ite_eq_left hl] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hl] at h ⊢; rcases h with ⟨xs, hxs, hq⟩; exact ⟨xs, hxs, hi _ _ hq⟩

private theorem lkCheckNoMVarNoFVarSpec_mono_o : SpecMono lkCheckNoMVarNoFVarSpec := by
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

private theorem lkCheckNoLooseBVarsSpec_mono_o : SpecMono lkCheckNoLooseBVarsSpec := by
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

private theorem lkTcIsPropSpec_mono_o {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (lkTcIsPropSpec Ψ) := by
  rintro ⟨rt, ops, env, saf, ty, ⟨⟩⟩ m Q1 Q2 _ _ ⟨f, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨f, tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk1 mw hmw) ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩; refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr

private theorem lkTcIsDefEqSpec_mono_o {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (lkTcIsDefEqSpec Ψ) := by
  rintro ⟨rt, ops, env, saf, t, s, ⟨⟩⟩ m Q1 Q2 _ _ ⟨f, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨f, tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk1 mw hmw) ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩; refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr

public section

theorem sfLeanCheckConstantValRealSpec_mono {Ψ : CodeSpecEnv}
    {S_chkNm : Spec [i64, i64, i64] [i32]} (hΨm : CodeSpecMono Ψ) (hNmM : SpecMono S_chkNm) :
    SpecMono (sfLeanCheckConstantValRealSpec Ψ S_chkNm) := by
  rintro ⟨rt, pool, env, cval, saf, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [sfLeanCheckConstantValRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, eF, R0, hm0, hbr⟩; refine ⟨cF, eF, R0, hm0, ?_⟩
  by_cases hfn : cF = 0#64 ∨ eF = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hfn] at hbr ⊢
  exact lkCps_mono (lkFieldGetSpec_mono_o 0) hbr fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono_o 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono_o 2) h fun _ _ h =>
    lkCps_mono hNmM h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_o h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckDupUnivParamsSpec_mono_o h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_o h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono sfExprCheckStructuralGenSpec_mono h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_o h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoMVarNoFVarSpec_mono_o h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_o h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoLooseBVarsSpec_mono_o h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_o h (fun _ _ => hi _ _) fun _ h =>
    lkExpValCps_mono (sfTcExprCallRealSpec_mono hΨm 0#64 13#32) h (fun _ _ => hi _ _) fun _ _ h =>
    lkExpValCps_mono (sfTcExprCallRealSpec_mono hΨm 8#64 7#32) h
      (fun _ _ h' => lkCps_mono sfDecRealSpec_mono h' fun _ _ => hi _ _)
      fun _ _ h => lkCps_mono sfDecRealSpec_mono h fun _ _ h =>
        lkCps_mono sfDecRealSpec_mono h fun _ _ => hi _ _

theorem sfLeanCheckValHasTypeRealSpec_mono {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (sfLeanCheckValHasTypeRealSpec Ψ) := by
  rintro ⟨rt, env, cval, val, saf, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [sfLeanCheckValHasTypeRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, dF, R0, hm0, hbr⟩; refine ⟨cF, dF, R0, hm0, ?_⟩
  by_cases hfn : cF = 0#64 ∨ dF = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hfn] at hbr ⊢
  exact lkCps_mono sfExprCheckStructuralGenSpec_mono hbr fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_o h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoMVarNoFVarSpec_mono_o h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_o h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoLooseBVarsSpec_mono_o h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_o h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono (lkFieldGetSpec_mono_o 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono_o 2) h fun _ _ h =>
    lkExpValCps_mono (sfTcExprCallRealSpec_mono hΨm 0#64 13#32) h (fun _ _ => hi _ _) fun _ _ h =>
    lkExpBoolCps_mono (lkTcIsDefEqSpec_mono_o hΨm) h
      (fun _ _ h' => lkCps_mono sfDecRealSpec_mono h' fun _ _ => hi _ _)
      fun deq _ h => lkCps_mono sfDecRealSpec_mono h fun _ _ h' => by
        cases deq <;> exact hi _ _ h'

end

/-! ## 3. `sfL1WpEnv` Lifts for Real-`sfDecRealSpec` Quot Helpers & `lk_env_add_quot` -/

private theorem lkCore_sub_rtCoreEnv_o :
    List.Sublist lkCoreFullMod.fns lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  iterate 13 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.refl _

private theorem qsub6_rt_o {a b c d e f : List Fn}
    (ha : List.Sublist a lkCoreFullMod.fns) (hb : List.Sublist b lkDecl_fns)
    (hc : List.Sublist c lkSfEnvLocalCore_fns) (hd : List.Sublist d lkSfEnvLocalRt_fns)
    (he : List.Sublist e lkStd3CleanCache_fns) (hf : List.Sublist f lkQuot_fns) :
    List.Sublist (a ++ b ++ c ++ d ++ e ++ f) lkSfRtCoreEnv_fns := by
  have h1 : List.Sublist (a ++ b ++ c ++ d ++ e)
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
        lkStd3CleanCache_fns) := (((ha.append hb).append hc).append hd).append he
  have h2 : List.Sublist (a ++ b ++ c ++ d ++ e ++ f)
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
        lkStd3CleanCache_fns ++ Env.WhnfCore.lkWhnfCore_fns ++
        Env.C0pp1Prelude.lkC0pp1Util_fns ++ Runtime.RbMap.lkRbMap_fns ++
        lkSfBufferCore_fns ++ Core.ExprMap.lkExprMap_fns ++
        TypeChecker.LocalCtx.lkLocalCtx_fns ++ lkQuot_fns) :=
    List.Sublist.append (by
      refine List.Sublist.trans h1 ?_
      iterate 6 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
      exact List.Sublist.refl _) hf
  dsimp only [lkSfRtCoreEnv_fns]
  refine List.Sublist.trans h2 ?_
  iterate 2 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.refl _

private theorem sfL1HasCore_o (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn)
    (hf1 : f ∈ sfCoreNoEmFns) (hf2 : !sfCoreDead25.contains f.name = true)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : f.name = nm) (ha : f.as = as) (hb : f.rs = bs)
    (hs : (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkCoreFullCertSpecs) :
    sfL1WpEnv.Has nm S := by
  subst hn; subst ha; subst hb
  exact fun xs m Q X h => sfQuotWpEnv_le_sfL1WpEnv hnd f.name f.as f.rs xs m Q X
    (sfQuotWpEnv_embeds_coreFullCert hnd f (List.mem_filter.mpr ⟨hf1, hf2⟩) xs m Q X X
      (Env.Sat.has_of_noExit_false lkCoreFullCertEnv_sat hs rfl xs m Q X h))

private theorem sfL1HasDecl_o (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn)
    (hf1 : f ∈ sfEnvDeclPrefixFns) (hf2 : !sfEnvDeclDead26.contains f.name = true)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : f.name = nm) (ha : f.as = as) (hb : f.rs = bs)
    (hs : (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkEnvCertSpecs) :
    sfL1WpEnv.Has nm S := by
  subst hn; subst ha; subst hb
  exact fun xs m Q X h => sfQuotWpEnv_le_sfL1WpEnv hnd f.name f.as f.rs xs m Q X
    (sfQuotWpEnv_embeds_envDeclCert hnd f (List.mem_filter.mpr ⟨hf1, hf2⟩) xs m Q X X
      (Env.Sat.has_of_noExit_false lkEnvCertEnv_sat hs rfl xs m Q X h))

private theorem lkQuotBuildCertEnv_sat_o : lkQuotBuildCertEnv.Sat lkQuotBuildCertSpecs :=
  Env.Sat.ofTable
    (nodup_of_checkAcyclicTrie lkQuotBuildCertMod_checkAcyclicTrie
      (by have h := congrArg (List.map Prod.fst) lkQuotBuildCertSpecs_sigs
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))
    fun _ h => h

private theorem sfL1HasQb_o (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn)
    (hf1 : f ∈ lkQuotBuildCertMod.fns) (hf2 : !sfCoreDead25.contains f.name = true)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : f.name = nm) (ha : f.as = as) (hb : f.rs = bs)
    (hs : (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkQuotBuildCertSpecs) :
    sfL1WpEnv.Has nm S := by
  subst hn; subst ha; subst hb
  exact fun xs m Q X h => sfQuotWpEnv_le_sfL1WpEnv hnd f.name f.as f.rs xs m Q X
    (sfQuotWpEnv_embeds_quotBuildCert hnd f (List.mem_filter.mpr ⟨hf1, hf2⟩) xs m Q X X
      (Env.Sat.has_of_noExit_false lkQuotBuildCertEnv_sat_o hs rfl xs m Q X h))

private theorem sfL1WpEnv_has_name_mk_str_ext_dec (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_name_mk_str" lkNameMkStrExtDecSpec := by
  have hCore : List.Sublist
      ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash, lk_string_hash,
        lk_name_hash, lk_name_mk_str]) lkCoreFullMod.fns := by
    have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns := by
      sub_spine
    have hN : List.Sublist [lk_mix_hash, lk_string_hash, lk_name_hash, lk_name_mk_str]
        Core.Name.lkName_fns := by sub_spine
    simpa [List.append_assoc] using FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO hN
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  exact sfL1Wp_has_of_sub hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash,
      lk_string_hash, lk_name_hash]) (f := lk_name_mk_str)
    (hCore.trans lkCore_sub_rtCoreEnv_o) (by t_kernel_rfl)
    (lkSfRtCoreEnv_fns_wf lk_name_mk_str ((hCore.trans lkCore_sub_rtCoreEnv_o).subset (by simp)))
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_name_mk_str_ext_dec_wp _ (sfL1WpEnv_has_dec_ext_or_decode hnd)
      (sfL1HasCore_o hnd lk_alloc_ctor (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasCore_o hnd lk_ctor_set (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasCore_o hnd lk_ctor_set_uint64 (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasCore_o hnd lk_mix_hash (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasCore_o hnd lk_name_hash (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasCore_o hnd lk_string_hash (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      xs m Q _ hs)

private theorem region_split_byte_o {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 1 ≤ n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ old : BitVec 8, (cell (t := i8) p old ⋆ region (p + 1#64) (n - 1) ⋆ F) m := by
  rw [region_split_at' (a := 1) hpos hfit] at hm
  obtain ⟨old, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (by fperm hm : (region p 1 ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m))
  exact ⟨old, by fperm h1⟩

private theorem bytes_snoc_o {p : BitVec 64} {bs : List UInt8} {b : BitVec 8}
    (hfit : bs.length + 1 ≤ 2 ^ 64) :
    (bytes p bs ⋆ cell (t := i8) (p + BitVec.ofNat 64 bs.length) b) =
      bytes p (bs ++ [b.toNat.toUInt8]) := by
  have hb1 : cell (t := i8) (p + BitVec.ofNat 64 bs.length) b =
      bytes (p + BitVec.ofNat 64 bs.length) [b.toNat.toUInt8] := by
    unfold cell bytes
    have htb : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by revert b; decide
    change Eq ((Int.toBytes 1 b.toInt).At _) = _; rw [htb]
  rw [hb1]; exact (eq_append_At p bs [b.toNat.toUInt8] (by simpa using hfit)).symm

private theorem lk_quot_mk_name_real_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrExtDecSpec) :
    ∀ xs m Q X, sfQuotMkNameRealSpec xs m Q X → Func.wp Γ lk_quot_mk_name.body xs m Q X := by
  dsimp [lk_quot_mk_name]; rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_quot_mk_name_body; dsimp only [sfQuotMkNameRealSpec] at hspec
  let blen := spec >>> 48; let ulen := (spec >>> 32) &&& 0xFFFF#64
  let rawB := spec &&& 0xFFFFFFFF#64
  by_cases hgt : 4 < blen.toNat
  · rw [ite_eq_left hgt] at hspec
    have hult : (4#64 : BitVec 64).ult blen = true := by simp [BitVec.ult, hgt]
    sym => fsteps
  rw [ite_eq_right hgt] at hspec; have hle4 : blen.toNat ≤ 4 := Nat.le_of_not_lt hgt
  have hult : (4#64 : BitVec 64).ult blen = false := by simp [BitVec.ult, hgt]
  rcases hspec with ⟨regs, live, rm, R, hm, hOom, hCont⟩
  have hsz : (blen + 1#64).toNat = blen.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocStringSpec]
    have hszEq : (spec >>> 48 + 1 : BitVec 64) = blen + 1#64 := rfl
    have hcond : ¬ ((spec >>> 48 + 1 : BitVec 64).toNat = 0 ∨
        (spec >>> 48 + 1 : BitVec 64).toNat < (spec >>> 48 + 1 : BitVec 64).toNat ∨
        0x10000000 < (spec >>> 48 + 1 : BitVec 64).toNat) := by rw [hszEq, hsz]; omega
    rw [ite_eq_right hcond]; refine ⟨regs, live, rm, R, hm, fun s m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs1, cap1, hgeom, hsNe, hsAl, hsNs, htot, hcapAc, _, _, _, hnone, hm1⟩
    · have hq := hOom m1 hoom hm1; clear hOom hCont; sym => fsteps
    clear hOom; rw [hszEq, hsz, show blen.toNat + 1 - 1 = blen.toNat by omega,
      show BitVec.ofNat 64 blen.toNat = blen by simp] at hm1
    let F0 := MultiHeapInv rt regs1 (AllocMap.insert live s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) (blen + 1#64) ⋆ cell64 (s + 16#64) (blen + 1#64) ⋆
      cell64 (s + 24#64) ulen ⋆ cell (t := i8) (s + 32#64 + blen) 0#8 ⋆
      region (s + BitVec.ofNat 64 (32 + (blen.toNat + 1))) (cap1 - (32 + (blen.toNat + 1))) ⋆ R
    have hm1' : (bytes (s + 32#64) (lkQuotPackedBytes 0 rawB) ⋆
        region (s + 32#64 + BitVec.ofNat 64 0) (blen.toNat - 0) ⋆ F0) m1 := by
      rw [show bytes (s + 32#64) (lkQuotPackedBytes 0 rawB) = emp by
            simp [lkQuotPackedBytes, bytes_nil],
          emp_sep, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero]
      dsimp only [F0]; framecalc using hm1
    clear hm1; sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => blen.toNat - i.toNat) (fun i => i.toNat ≤ blen.toNat)
        (fun i m2 => (bytes (s + 32#64) (lkQuotPackedBytes i.toNat rawB) ⋆
          region (s + 32#64 + i) (blen.toNat - i.toNat) ⋆ F0) m2)
        emp (fun _L hL => hL 0#64 m1 (Nat.zero_le _) (by rw [sep_emp]; exact hm1'))
        fun _L i m2 hile hInv ih => ?_
      rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
      by_cases hilt : i.toNat < blen.toNat
      · have hultI : i.ult blen = true := by simp [BitVec.ult, hilt]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        obtain ⟨oldB, hmSplit⟩ := region_split_byte_o (p := s + 32#64 + i) (m := m2)
          (n := blen.toNat - i.toNat) (F := bytes (s + 32#64) (lkQuotPackedBytes i.toNat rawB) ⋆
            F0) (by omega) (by omega) (by framecalc using hInv)
        clear hInv; sym =>
          fsteps
          · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
          · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
          · ftactic =>
              rename_i hm3
              have h3 : (i <<< (3 : BitVec 64)).toNat = i.toNat * 8 := by
                rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                  show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
                  show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
              have hsh : ((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8 =
                  ((rawB >>> (i.toNat * 8)) &&& 255#64).setWidth 8 := by
                rw [BitVec.ushiftRight_eq', h3]
              have hshM : ((rawB >>> ((i <<< (3 : BitVec 64)).toNat % 64)) &&&
                  255#64).setWidth 8 = ((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8 :=
                by rw [Nat.mod_eq_of_lt (by omega : (i <<< (3 : BitVec 64)).toNat < 64), h3, hsh]
              have hpackStep : lkQuotPackedBytes (i.toNat + 1) rawB =
                  lkQuotPackedBytes i.toNat rawB ++
                  [(((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8).toNat.toUInt8] := by
                unfold lkQuotPackedBytes; rw [List.range_succ, List.map_append, List.map_singleton,
                  hsh]; congr 2
                have hlt : ((rawB >>> (i.toNat * 8)) &&& 255#64).toNat < 256 := by
                  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
              have hlenP : (lkQuotPackedBytes i.toNat rawB).length = i.toNat := by
                simp [lkQuotPackedBytes]
              have hsn := bytes_snoc_o (p := s + 32#64) (bs := lkQuotPackedBytes i.toNat rawB)
                (b := ((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8) (by omega)
              rw [hlenP, show BitVec.ofNat 64 i.toNat = i by simp] at hsn
              change (cell (t := i8) (s + 32#64 + i)
                  (((rawB >>> ((i <<< (3 : BitVec 64)).toNat % 64)) &&& 255#64).setWidth 8) ⋆
                (region (s + 32#64 + i + 1#64) (blen.toNat - i.toNat - 1) ⋆
                  (bytes (s + 32#64) (lkQuotPackedBytes i.toNat rawB) ⋆ F0))) _ at hm3
              rw [hshM] at hm3; rw [sep_emp, show (i + 1 : BitVec 64) = i + 1#64 from rfl,
                hi1, hpackStep, ← hsn,
                show blen.toNat - (i.toNat + 1) = blen.toNat - i.toNat - 1 by omega,
                ← BitVec.add_assoc]; framecalc using hm3
      · have hultI : i.ult blen = false := by simp [BitVec.ult, hilt]
        have hiEq : i = blen := BitVec.eq_of_toNat_eq (by omega)
        subst hiEq; rw [Nat.sub_self, region_zero, sep_emp] at hInv; dsimp only [F0] at hInv
        clear ih; sym => fsteps; ftactic =>
          rename_i m3 hm3
          have hlenB : (lkQuotPackedBytes blen.toNat rawB).length = blen.toNat := by
            simp [lkQuotPackedBytes]
          have hsn0 := bytes_snoc_o (p := s + 32#64) (bs := lkQuotPackedBytes blen.toNat rawB)
            (b := 0#8) (by omega)
          rw [hlenB, show BitVec.ofNat 64 blen.toNat = blen by simp,
            show (0#8 : BitVec 8).toNat.toUInt8 = (0 : UInt8) from rfl] at hsn0
          have hmFull : (MultiHeapInv rt regs1 (AllocMap.insert live s cap1) ⋆
              lkRtMetaMem rt
                { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
              LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
              cell64 (s + 8#64) (blen + 1#64) ⋆ cell64 (s + 16#64) (blen + 1#64) ⋆
              cell64 (s + 24#64) ulen ⋆
              bytes (s + 32#64) (lkQuotPackedBytes blen.toNat rawB ++ [0]) ⋆
              region (s + BitVec.ofNat 64 (32 + (blen + 1#64).toNat))
                (cap1 - (32 + (blen + 1#64).toNat)) ⋆ R) m3 := by
            rw [← hsn0, hsz]; framecalc using hm3
          refine wp_call_m hInc lkIncSpec_mono (hCont s m3
            ⟨regs1, cap1, hgeom, hsNe, hsAl, hsNs, htot, hcapAc, hnone, hmFull⟩) fun () _ h4 => ?_
          apply wp_call_of_spec; apply hMkStr; exact h4

public section

theorem sfL1WpEnv_has_quot_mk_name_real (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_quot_mk_name" sfQuotMkNameRealSpec := by
  have hCore : List.Sublist [lk_inc, lk_alloc_string, lk_name_mk_str] lkCoreFullMod.fns := by
    have hO : List.Sublist [lk_inc, lk_alloc_string] lkObj_fns := by sub_spine
    have hN : List.Sublist [lk_name_mk_str] Core.Name.lkName_fns := by sub_spine
    simpa [List.append_assoc] using FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO hN
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hQ : List.Sublist [lk_quot_mk_name] lkQuot_fns := by sub_spine
  have hSub : List.Sublist ([lk_inc, lk_alloc_string, lk_name_mk_str] ++ [lk_quot_mk_name])
      lkSfRtCoreEnv_fns := by
    simpa [List.append_assoc] using qsub6_rt_o hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
  exact sfL1Wp_has_of_sub hnd (callees := [lk_inc, lk_alloc_string, lk_name_mk_str])
    (f := lk_quot_mk_name) hSub (by t_kernel_rfl)
    (lkSfRtCoreEnv_fns_wf lk_quot_mk_name (hSub.subset (by simp))) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_quot_mk_name_real_wp _
      (sfL1HasCore_o hnd lk_alloc_string (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasCore_o hnd lk_inc (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1WpEnv_has_name_mk_str_ext_dec hnd) xs m Q _ hs)

theorem sfL1WpEnv_has_quot_mk_name_exp_real (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lean__quot_mk_name_exp" sfQuotMkNameExpRealSpec := by
  have hQ : List.Sublist [lk_quot_mk_name, lean__quot_mk_name_exp] lkQuot_fns := by sub_spine
  have hSub : List.Sublist ([lk_quot_mk_name] ++ [lean__quot_mk_name_exp]) lkSfRtCoreEnv_fns := by
    simpa [List.append_assoc] using qsub6_rt_o (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
  exact sfL1Wp_has_of_sub hnd (callees := [lk_quot_mk_name]) (f := lean__quot_mk_name_exp)
    hSub (by t_kernel_rfl) lean__quot_mk_name_exp_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun ⟨rt, pre, spec, ⟨⟩⟩ m Q hs => by
      dsimp [lean__quot_mk_name_exp]; unfold Func.wp lean__quot_mk_name_exp_body
      dsimp only [sfQuotMkNameExpRealSpec] at hs
      refine wp_call_m (sfL1WpEnv_has_quot_mk_name_real hnd) sfQuotMkNameRealSpec_mono hs
        fun ⟨nm, ⟨⟩⟩ _ h1 => ?_
      dsimp only at h1; by_cases h0 : nm = 0#64
      · rw [ite_eq_left h0] at h1; subst h0; sym => fsteps
      · rw [ite_eq_right h0] at h1; sym => fsteps)

end

-- Tacticals mirroring `Env/QuotProofs.lean` & `UnivArenaSnapWpBase.lean` using `sfDecRealSpec`
private theorem wp_call_pm_o {Γ : Env} (hPM : EnvPostMono Γ) (hXF : EnvXFree Γ)
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hHas : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {P : Post bs} {Q : Post rs} {X : XPost}
    (hs : lkCps S (vals args) P m) (hK : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hXF _ _ _ _ _ _ _ _
    (hPM _ _ _ _ _ _ _ _ hK (hHas (vals args) m P (fun _ _ _ _ => False) (lkCps_to_spec_o hs))),
   fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

private theorem wp_call_expVal_pm_o {Γ : Env} (hPM : EnvPostMono Γ) (hXF : EnvXFree Γ)
    {as rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as [.bool, i64, i32]}
    (hHas : Γ.Has f S) {args : Tup (Arg Val) as}
    {k : Tup Val [.bool, i64, i32] → Expr Val Cont rs} {m : Mem 64}
    {E : BitVec 32 → Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop}
    {Q : Post rs} {X : XPost}
    (hs : lkExpValCps S (vals args) E K m)
    (hK : ∀ r m', (if r.1 = false then E r.2.2.1 m' else K r.2.1 m') → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  wp_call_pm_o hPM hXF hHas hs hK

private theorem wp_call_expVoid_pm_o {Γ : Env} (hPM : EnvPostMono Γ) (hXF : EnvXFree Γ)
    {as rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as [.bool, i32]}
    (hHas : Γ.Has f S) {args : Tup (Arg Val) as}
    {k : Tup Val [.bool, i32] → Expr Val Cont rs} {m : Mem 64}
    {E : BitVec 32 → Mem 64 → Prop} {K : Mem 64 → Prop}
    {Q : Post rs} {X : XPost}
    (hs : lkExpVoidCps S (vals args) E K m)
    (hK : ∀ r m', (if r.1 = false then E r.2.1 m' else K m') → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  wp_call_pm_o hPM hXF hHas hs hK

local macro "oqstep" hPM:ident hXF:ident hHas:ident hs:ident : tactic =>
  `(tactic| (refine wp_call_pm_o $hPM $hXF $hHas $hs ?_; clear $hs; rintro _ _ $hs))
local macro "oqbind" hPM:ident hXF:ident hHas:ident hs:ident v:ident : tactic =>
  `(tactic| (refine wp_call_pm_o $hPM $hXF $hHas $hs ?_; clear $hs
             rintro ⟨$v, ⟨⟩⟩ _ $hs; dsimp only at $hs:ident))
local macro "oqunwind" hPM:ident hXF:ident hDec:ident hs:ident : tactic =>
  `(tactic| (try dsimp only [sfDecListReal] at $hs:ident
             repeat (refine wp_call_pm_o $hPM $hXF $hDec $hs ?_; clear $hs; rintro _ _ $hs)
             sym => fsteps))
local macro "oqchk_eq" hPM:ident hXF:ident v:ident c:term:max hDec:ident hs:ident : tactic =>
  `(tactic| (by_cases h_ : $v = $c
             · rw [ite_eq_left h_] at $hs:ident; subst h_; sym => fsteps; ftactic =>
                 oqunwind $hPM $hXF $hDec $hs
             rw [ite_eq_right h_] at $hs:ident))
local macro "oqchk_ne" hPM:ident hXF:ident v:ident c:term:max hDec:ident hs:ident : tactic =>
  `(tactic| (by_cases h_ : $v ≠ $c
             · rw [ite_eq_left h_] at $hs:ident; sym => fsteps; ftactic =>
                 oqunwind $hPM $hXF $hDec $hs
             rw [ite_eq_right h_] at $hs:ident; have h0_ : $v = $c := Classical.not_not.mp h_
             subst h0_))
local macro "oqtry_val" hPM:ident hXF:ident hFn:ident hDec:ident hs:ident v:ident : tactic =>
  `(tactic| (refine wp_call_expVal_pm_o $hPM $hXF $hFn $hs ?_; clear $hs
             rintro ⟨ok_, $v, e_, ⟨⟩⟩ _ $hs; cases ok_
             · simp only [↓reduceIte] at $hs:ident; sym => fsteps; ftactic =>
                 oqunwind $hPM $hXF $hDec $hs
             simp only [Bool.true_eq_false, ↓reduceIte] at $hs:ident))
local macro "oqtry_void" hPM:ident hXF:ident hFn:ident hDec:ident hs:ident : tactic =>
  `(tactic| (refine wp_call_expVoid_pm_o $hPM $hXF $hFn $hs ?_; clear $hs
             rintro ⟨ok_, e_, ⟨⟩⟩ _ $hs; cases ok_
             · simp only [↓reduceIte] at $hs:ident; sym => fsteps; ftactic =>
                 oqunwind $hPM $hXF $hDec $hs
             simp only [Bool.true_eq_false, ↓reduceIte] at $hs:ident))
local macro "oqrb_unwind" hPM:ident hXF:ident hEr:ident hDec:ident hs:ident : tactic =>
  `(tactic| (try dsimp only [sfQuotRbUnwindReal] at $hs:ident
             oqstep $hPM $hXF $hEr $hs; oqstep $hPM $hXF $hEr $hs
             oqstep $hPM $hXF $hEr $hs; oqunwind $hPM $hXF $hDec $hs))
local macro "oqtry_rb" hPM:ident hXF:ident hFn:ident hEr:ident hDec:ident hs:ident : tactic =>
  `(tactic| (refine wp_call_expVoid_pm_o $hPM $hXF $hFn $hs ?_; clear $hs
             rintro ⟨ok_, e_, ⟨⟩⟩ _ $hs; cases ok_
             · simp only [↓reduceIte] at $hs:ident; sym => fsteps; ftactic =>
                 oqrb_unwind $hPM $hXF $hEr $hDec $hs
             simp only [Bool.true_eq_false, ↓reduceIte] at $hs:ident))

public section

theorem sf_lean__check_eq_type_real_wp (Γ : Env) (hPM : EnvPostMono Γ) (hXF : EnvXFree Γ)
    (S_eqv : Spec [i64, i64, i64, i64] [i32]) (S_find : Spec [i64, i64, i64, i64] [i64])
    (hDec : Γ.Has "lk_dec" sfDecRealSpec) (hHead : Γ.Has "lk_list_head" lkListHeadSpec)
    (hLen : Γ.Has "lk_list_length" lkListLengthSpec) (hEqv : Γ.Has "lk_expr_eqv" S_eqv)
    (hIsInd : Γ.Has "lk_cinfo_is_induct" (lkCinfoIsKindSpec 5#32))
    (hVal : Γ.Has "lk_cinfo_val" lkCinfoValSpec)
    (hLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hTy : Γ.Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2))
    (hCtors : Γ.Has "lk_induct_val_ctors" (lkFieldGetSpec 4))
    (hFind : Γ.Has "lk_env_find_rt" S_find)
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" sfQuotMkNameExpRealSpec)
    (hExpEq : Γ.Has "lk_quot_mk_expected_eq_type" lkQuotMkExpectedEqTypeSpec)
    (hExpR : Γ.Has "lk_quot_mk_expected_eq_refl_type" lkQuotMkExpectedEqReflTypeSpec) :
    ∀ xs m Q X, sfLeanCheckEqTypeRealSpec S_eqv S_find xs m Q X →
      Func.wp Γ lean__check_eq_type.body xs m Q X := by
  dsimp [lean__check_eq_type]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__check_eq_type_body; dsimp only [sfLeanCheckEqTypeRealSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases hr0 : rt = 0#64; · subst hr0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hr0 : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have he0 : env ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  refine wp_call_pm_o hPM hXF hMkNmE h ?_; clear h
  rintro ⟨ok, nmEq, err, ⟨⟩⟩ _ h
  cases ok; · simp only [Bool.not_false, ↓reduceIte] at h; sym => fsteps
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; sym => fsteps; ftactic =>
  oqbind hPM hXF hFind h eqInfo; oqchk_eq hPM hXF eqInfo 0#64 hDec h; sym => fsteps; ftactic =>
  oqbind hPM hXF hIsInd h isInd; oqchk_eq hPM hXF isInd 0#32 hDec h; sym => fsteps; ftactic =>
  oqstep hPM hXF hLps h; oqbind hPM hXF hLen h nLps
  oqchk_ne hPM hXF nLps 1#64 hDec h; sym => fsteps; ftactic =>
  oqstep hPM hXF hVal h; oqstep hPM hXF hCtors h; oqbind hPM hXF hLen h nCt
  oqchk_ne hPM hXF nCt 1#64 hDec h; sym => fsteps; ftactic =>
  oqstep hPM hXF hHead h; oqbind hPM hXF hExpEq h expEq
  oqchk_eq hPM hXF expEq 0#64 hDec h; sym => fsteps; ftactic =>
  oqstep hPM hXF hTy h; oqbind hPM hXF hEqv h eq1
  by_cases h2e : eq1 = 2#32
  · rw [ite_eq_left h2e] at h; subst h2e; sym => fsteps; ftactic => oqunwind hPM hXF hDec h
  rw [ite_eq_right h2e] at h; oqchk_ne hPM hXF eq1 1#32 hDec h; sym => fsteps; ftactic =>
  dsimp only [sfDecListReal] at h; oqstep hPM hXF hDec h
  oqstep hPM hXF hHead h; oqbind hPM hXF hFind h rInfo
  oqchk_eq hPM hXF rInfo 0#64 hDec h; sym => fsteps; ftactic =>
  oqstep hPM hXF hLps h; oqbind hPM hXF hLen h nRL
  oqchk_ne hPM hXF nRL 1#64 hDec h; sym => fsteps; ftactic =>
  oqstep hPM hXF hHead h; oqbind hPM hXF hExpR h expR
  oqchk_eq hPM hXF expR 0#64 hDec h; sym => fsteps; ftactic =>
  oqstep hPM hXF hTy h; oqbind hPM hXF hEqv h eq2
  by_cases h2e2 : eq2 = 2#32
  · rw [ite_eq_left h2e2] at h; subst h2e2; sym => fsteps; ftactic => oqunwind hPM hXF hDec h
  rw [ite_eq_right h2e2] at h; oqchk_ne hPM hXF eq2 1#32 hDec h
  sym => fsteps; ftactic => oqunwind hPM hXF hDec h

theorem sf_lean__env_add_quot_real_wp (Γ : Env) (hPM : EnvPostMono Γ) (hXF : EnvXFree Γ)
    (S_isQ : Spec [i64] [i32]) (S_fresh : Spec [i64, i64, i64, i64] [.bool, i32])
    (S_add : Spec [i64, i64, i64, i64] [i32])
    (S_eqv : Spec [i64, i64, i64, i64] [i32]) (S_find : Spec [i64, i64, i64, i64] [i64])
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" sfDecRealSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec)
    (hParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec)
    (hIsQ : Γ.Has "lk_env_is_quot_init" S_isQ)
    (hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec)
    (hIsClean : Γ.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec)
    (hMkQ4 : Γ.Has "lk_env_mark_quot_clean4" lkEnvMarkQuotClean4Spec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec)
    (hLpsUV : Γ.Has "lk_quot_mk_lps_uv" lkQuotMkLpsUVSpec)
    (hMkTy : Γ.Has "lk_quot_mk_type" lkQuotMkTypeSpec)
    (hMkMk : Γ.Has "lk_quot_mk_mk_type" lkQuotMkMkTypeSpec)
    (hMkLift : Γ.Has "lk_quot_mk_lift_type" lkQuotMkLiftTypeSpec)
    (hMkInd : Γ.Has "lk_quot_mk_ind_type" lkQuotMkIndTypeSpec)
    (hFresh : Γ.Has "lean__quot_check_fresh" S_fresh)
    (hAddE : Γ.Has "lean__quot_add_const" (lkQuotAddConstExpSpec S_add))
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" sfQuotMkNameExpRealSpec)
    (hMkCiE : Γ.Has "lean__quot_mk_cinfo_exp" lkQuotMkCinfoExpSpec)
    (hChk : Γ.Has "lean__check_eq_type" (sfLeanCheckEqTypeRealSpec S_eqv S_find)) :
    ∀ xs m Q X, sfLeanEnvAddQuotRealSpec S_isQ S_fresh S_add S_eqv S_find xs m Q X →
      Func.wp Γ lean__env_add_quot.body xs m Q X := by
  dsimp [lean__env_add_quot]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__env_add_quot_body; dsimp only [sfLeanEnvAddQuotRealSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases hr0 : rt = 0#64; · subst hr0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hr0 : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have he0 : env ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  oqbind hPM hXF hIsQ h qi
  by_cases hqi : qi ≠ 0#32; · rw [ite_eq_left hqi] at h; sym => fsteps
  rw [ite_eq_right hqi] at h; have hqi0 : qi = 0#32 := Classical.not_not.mp hqi
  subst hqi0; sym => fsteps; ftactic =>
  refine wp_call_expVoid_pm_o hPM hXF hChk h ?_; clear h; rintro ⟨ok, chk, ⟨⟩⟩ _ h
  cases ok; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; clear hIsQ hChk; sym => fsteps; ftactic =>
  refine wp_call_expVal_pm_o hPM hXF hMkNmE h ?_; clear h; rintro ⟨ok1, nmQ, e1, ⟨⟩⟩ _ h
  cases ok1; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
  oqtry_val hPM hXF hMkNmE hDec h nmMk; sym => fsteps; ftactic =>
  oqtry_val hPM hXF hMkNmE hDec h nmL; sym => fsteps; ftactic =>
  oqtry_val hPM hXF hMkNmE hDec h nmI; sym => fsteps; ftactic =>
  oqtry_void hPM hXF hFresh hDec h; sym => fsteps; ftactic =>
  oqtry_void hPM hXF hFresh hDec h; sym => fsteps; ftactic =>
  oqtry_void hPM hXF hFresh hDec h; sym => fsteps; ftactic =>
  oqtry_void hPM hXF hFresh hDec h; clear hFresh; sym => fsteps; ftactic =>
  oqtry_val hPM hXF hMkNmE hDec h nmEq; sym => fsteps; ftactic =>
  oqtry_val hPM hXF hMkNmE hDec h nmU; sym => fsteps; ftactic =>
  oqtry_val hPM hXF hMkNmE hDec h nmV; clear hMkNmE; sym => fsteps; ftactic =>
  oqstep hPM hXF hInc h; oqbind hPM hXF hParam h lvlU
  oqchk_eq hPM hXF lvlU 0#64 hDec h; sym => fsteps; ftactic =>
  oqstep hPM hXF hInc h; oqbind hPM hXF hParam h lvlV
  oqchk_eq hPM hXF lvlV 0#64 hDec h; sym => fsteps; ftactic =>
  oqstep hPM hXF hInc h; oqbind hPM hXF hCons h lpsU
  oqchk_eq hPM hXF lpsU 0#64 hDec h; sym => fsteps; ftactic =>
  oqbind hPM hXF hLpsUV h lpsUV
  oqchk_eq hPM hXF lpsUV 0#64 hDec h; clear hInc hParam hCons hLpsUV; sym => fsteps; ftactic =>
  oqstep hPM hXF hMkTy h; oqtry_val hPM hXF hMkCiE hDec h ciQ; sym => fsteps; ftactic =>
  oqstep hPM hXF hMkMk h; oqtry_val hPM hXF hMkCiE hDec h ciMk; sym => fsteps; ftactic =>
  oqstep hPM hXF hMkLift h; oqtry_val hPM hXF hMkCiE hDec h ciL; sym => fsteps; ftactic =>
  oqstep hPM hXF hMkInd h; oqtry_val hPM hXF hMkCiE hDec h ciI
  clear hMkTy hMkMk hMkLift hMkInd hMkCiE; sym => fsteps; ftactic =>
  oqtry_rb hPM hXF hAddE hErase hDec h; sym => fsteps; ftactic =>
  oqtry_rb hPM hXF hAddE hErase hDec h; sym => fsteps; ftactic =>
  oqtry_rb hPM hXF hAddE hErase hDec h; sym => fsteps; ftactic =>
  oqtry_rb hPM hXF hAddE hErase hDec h; sym => fsteps; ftactic =>
  oqstep hPM hXF hMarkQ h
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jc, ⟨⟩⟩ ⟨hJc, _⟩; dsimp only [Blocks.get] at hJc
    oqbind hPM hXF hIsClean h ec
    by_cases hec : ec ≠ 0#32
    · rw [ite_eq_left hec] at h; sym => fsteps; ftactic =>
        oqstep hPM hXF hMkQ4 h
        apply hJc; oqrb_unwind hPM hXF hErase hDec h
    · rw [ite_eq_right hec] at h; have hec0 : ec = 0#32 := Classical.not_not.mp hec; subst hec0
      sym => fsteps; ftactic => oqrb_unwind hPM hXF hErase hDec h

private def sfEnvIsQuotInitFn_o : Fn :=
  { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }
private def sfEnvFindRtFn_o : Fn :=
  { lk_sf_env_find_rt_local with name := "lk_env_find_rt" }

theorem sfL1WpEnv_has_check_eq_type_real (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_eqv : Spec [i64, i64, i64, i64] [i32]} {S_find : Spec [i64, i64, i64, i64] [i64]}
    (hEq : sfL1WpEnv.Has "lk_expr_eqv" S_eqv) (hFd : sfL1WpEnv.Has "lk_env_find_rt" S_find) :
    sfL1WpEnv.Has "lean__check_eq_type" (sfLeanCheckEqTypeRealSpec S_eqv S_find) := by
  have hCore : List.Sublist [lk_dec, lk_list_head, lk_expr_eqv] lkCoreFullMod.fns := by
    have hO : List.Sublist [lk_dec] lkObj_fns := by sub_spine
    have hL : List.Sublist [lk_list_head] Core.Level.lkLevel_fns := by sub_spine
    have hE : List.Sublist [lk_expr_eqv] Core.ExprEq.lkExprEq_fns := by sub_spine
    simpa [List.append_assoc] using FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO
      (List.nil_sublist _) hL (List.nil_sublist _) (List.nil_sublist _) hE
  have hDecl : List.Sublist [lk_induct_val_ctors, lk_cinfo_val, lk_cinfo_lparams, lk_cinfo_type,
      lk_list_length, lk_cinfo_is_induct] lkDecl_fns := by sub_spine
  have hRt : List.Sublist [sfEnvFindRtFn_o] lkSfEnvLocalRt_fns := by
    have h0 : List.Sublist [lk_env_find_rt] lkEnvRt_fns := by sub_spine
    let g : Fn → Fn := fun f =>
      if f.name == "lk_env_find_rt" then { lk_sf_env_find_rt_local with name := f.name }
      else if f.name == "lk_env_contains_rt" then
        { lk_sf_env_contains_rt_local with name := f.name }
      else f
    have hg : g lk_env_find_rt = sfEnvFindRtFn_o := by
      have hn : lk_env_find_rt.name = "lk_env_find_rt" := rfl
      dsimp only [g, sfEnvFindRtFn_o]; rw [hn]; rfl
    have h1 := h0.map g
    rw [List.map_cons, List.map_nil, hg] at h1
    exact h1
  have hQ : List.Sublist [lk_quot_mk_expected_eq_type, lk_quot_mk_expected_eq_refl_type,
      lean__quot_mk_name_exp, lean__check_eq_type] lkQuot_fns := by sub_spine
  have hSub : List.Sublist
      ([lk_dec, lk_list_head, lk_expr_eqv, lk_induct_val_ctors, lk_cinfo_val, lk_cinfo_lparams,
        lk_cinfo_type, lk_list_length, lk_cinfo_is_induct, sfEnvFindRtFn_o,
        lk_quot_mk_expected_eq_type, lk_quot_mk_expected_eq_refl_type, lean__quot_mk_name_exp] ++
        [lean__check_eq_type]) lkSfRtCoreEnv_fns := by
    simpa [List.append_assoc] using qsub6_rt_o hCore hDecl (List.nil_sublist _) hRt
      (List.nil_sublist _) hQ
  exact sfL1Wp_has_of_sub hnd
    (callees := [lk_dec, lk_list_head, lk_expr_eqv, lk_induct_val_ctors, lk_cinfo_val,
      lk_cinfo_lparams, lk_cinfo_type, lk_list_length, lk_cinfo_is_induct, sfEnvFindRtFn_o,
      lk_quot_mk_expected_eq_type, lk_quot_mk_expected_eq_refl_type, lean__quot_mk_name_exp])
    (f := lean__check_eq_type) hSub (by t_kernel_rfl) lean__check_eq_type_wf (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => sf_lean__check_eq_type_real_wp _ sfL1WpEnv_postMono sfL1WpEnv_xFree
      S_eqv S_find (fun _ _ _ _ h => sfL1WpEnv_xFree _ _ _ _ _ _ _ _ h)
      (sfL1HasCore_o hnd lk_list_head (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasDecl_o hnd lk_list_length (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      hEq
      (sfL1HasDecl_o hnd lk_cinfo_is_induct (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasDecl_o hnd lk_cinfo_val (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasDecl_o hnd lk_cinfo_lparams (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasDecl_o hnd lk_cinfo_type (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      (sfL1HasDecl_o hnd lk_induct_val_ctors (by tbl_mem_o) (by decide) rfl rfl rfl (by tbl_mem_o))
      hFd (sfL1WpEnv_has_quot_mk_name_exp_real hnd)
      (sfL1HasQb_o hnd lk_quot_mk_expected_eq_type (by tbl_mem_o) (by decide) rfl rfl rfl
        (by tbl_mem_o))
      (sfL1HasQb_o hnd lk_quot_mk_expected_eq_refl_type (by tbl_mem_o) (by decide) rfl rfl rfl
        (by tbl_mem_o))
      xs m Q _ hs)

theorem sfL1WpEnv_has_lean_add_quot_of_wp (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S : Spec [i64, i64, i64] [.bool, i32]} (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp sfL1WpEnv lean__env_add_quot.body xs m Q (fun _ _ _ _ => False)) :
    sfL1WpEnv.Has "lean__env_add_quot" S := by
  have hCore :
      List.Sublist [lk_inc, lk_dec, lk_list_cons, lk_level_mk_param] lkCoreFullMod.fns := by
    have hO : List.Sublist [lk_inc, lk_dec] lkObj_fns := by sub_spine
    have hL : List.Sublist [lk_list_cons, lk_level_mk_param] Core.Level.lkLevel_fns := by sub_spine
    simpa [List.append_assoc] using FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO
      (List.nil_sublist _) hL (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hEnvC : List.Sublist [lk_env_mark_quot_init, sfEnvIsQuotInitFn_o, lk_env_erase]
      lkSfEnvLocalCore_fns := by
    have h0 : List.Sublist [lk_env_mark_quot_init, lk_env_is_quot_init, lk_env_erase]
        lkEnv_fns := by sub_spine
    let p : Fn → Bool := fun f =>
      f.name != "lk_env_attach_upstream" && f.name != "lk_env_detach_upstream"
    let g : Fn → Fn := fun f =>
      if f.name == "lk_env_is_quot_init" then { lk_sf_env_is_quot_init with name := f.name }
      else if f.name == "lk_env_trust_level" then { lk_sf_env_trust_level with name := f.name }
      else if f.name == "lk_env_find_raw" then { lk_sf_env_find_local with name := f.name }
      else if f.name == "lk_env_insert_core" then
        { lk_sf_env_insert_core_local with name := f.name }
      else f
    have hn1 : lk_env_mark_quot_init.name = "lk_env_mark_quot_init" := rfl
    have hn2 : lk_env_is_quot_init.name = "lk_env_is_quot_init" := rfl
    have hn3 : lk_env_erase.name = "lk_env_erase" := rfl
    have hp1 : p lk_env_mark_quot_init = true := by dsimp only [p]; rw [hn1]; rfl
    have hp2 : p lk_env_is_quot_init = true := by dsimp only [p]; rw [hn2]; rfl
    have hp3 : p lk_env_erase = true := by dsimp only [p]; rw [hn3]; rfl
    have hg1 : g lk_env_mark_quot_init = lk_env_mark_quot_init := by dsimp only [g]; rw [hn1]; rfl
    have hg2 : g lk_env_is_quot_init = sfEnvIsQuotInitFn_o := by
      dsimp only [g, sfEnvIsQuotInitFn_o]; rw [hn2]; rfl
    have hg3 : g lk_env_erase = lk_env_erase := by dsimp only [g]; rw [hn3]; rfl
    have h1 := (h0.filter p).map g
    rw [List.filter_cons, hp1, List.filter_cons, hp2, List.filter_cons, hp3, List.filter_nil] at h1
    simp only [↓reduceIte] at h1
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hg1, hg2, hg3] at h1
    exact h1.trans (List.sublist_append_right _ _)
  have hCl :
      List.Sublist [lk_env_is_entry_clean, lk_env_mark_quot_clean4] lkStd3CleanCache_fns := by
    sub_spine
  have hQ : List.Sublist [lk_quot_mk_lps_uv, lk_quot_mk_type, lk_quot_mk_mk_type,
      lk_quot_mk_lift_type, lk_quot_mk_ind_type, lean__quot_check_fresh, lean__quot_add_const,
      lean__quot_mk_name_exp, lean__quot_mk_cinfo_exp, lean__check_eq_type, lean__env_add_quot]
      lkQuot_fns := by sub_spine
  have hSub : List.Sublist
      ([lk_inc, lk_dec, lk_list_cons, lk_level_mk_param, lk_env_mark_quot_init,
        sfEnvIsQuotInitFn_o, lk_env_erase, lk_env_is_entry_clean, lk_env_mark_quot_clean4,
        lk_quot_mk_lps_uv, lk_quot_mk_type, lk_quot_mk_mk_type, lk_quot_mk_lift_type,
        lk_quot_mk_ind_type, lean__quot_check_fresh, lean__quot_add_const, lean__quot_mk_name_exp,
        lean__quot_mk_cinfo_exp, lean__check_eq_type] ++ [lean__env_add_quot])
      lkSfRtCoreEnv_fns := by
    simpa [List.append_assoc] using qsub6_rt_o hCore (List.nil_sublist _) hEnvC
      (List.nil_sublist _) hCl hQ
  exact sfL1Wp_has_of_sub hnd
    (callees := [lk_inc, lk_dec, lk_list_cons, lk_level_mk_param, lk_env_mark_quot_init,
      sfEnvIsQuotInitFn_o, lk_env_erase, lk_env_is_entry_clean, lk_env_mark_quot_clean4,
      lk_quot_mk_lps_uv, lk_quot_mk_type, lk_quot_mk_mk_type, lk_quot_mk_lift_type,
      lk_quot_mk_ind_type, lean__quot_check_fresh, lean__quot_add_const, lean__quot_mk_name_exp,
      lean__quot_mk_cinfo_exp, lean__check_eq_type])
    (f := lean__env_add_quot) hSub (by t_kernel_rfl) lean__env_add_quot_wf (by t_kernel_rfl)
    hxf hWp

theorem sfL1WpEnv_has_env_add_quot_of_lean (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool env : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : sfL1WpEnv "lean__env_add_quot" [i64, i64, i64] [.bool, i32] (rt, pool, env, ()) m
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') (fun _ _ _ _ => False)) :
    sfL1WpEnv "lk_env_add_quot" [i64, i64, i64] [i32] (rt, pool, env, ()) m Q X := by
  have hQ : List.Sublist [lean__env_add_quot, lk_env_add_quot] lkQuot_fns := by sub_spine
  have hSub : List.Sublist ([lean__env_add_quot] ++ [lk_env_add_quot]) lkSfRtCoreEnv_fns := by
    simpa [List.append_assoc] using qsub6_rt_o (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
  have hPoly : ∀ {S_lean : Spec [i64, i64, i64] [.bool, i32]},
      SpecMono S_lean → sfL1WpEnv.Has "lean__env_add_quot" S_lean →
      sfL1WpEnv.Has (as := [i64, i64, i64]) (bs := [i32]) "lk_env_add_quot"
        (fun (r, p, e, ()) m' Q' _ =>
          S_lean (r, p, e, ()) m'
            (fun (ok, err, ()) m'' => Q' (if ok then 0#32 else err, ()) m'')
            (fun _ _ _ _ => False)) := fun {S_lean} hLeanM hLean =>
    sfL1Wp_has_of_sub hnd (callees := [lean__env_add_quot]) (f := lk_env_add_quot)
      hSub (by t_kernel_rfl) lk_env_add_quot_wf (by t_kernel_rfl) (fun _ _ _ _ _ h0 => h0)
      (fun ⟨r, p, e, ⟨⟩⟩ m' Q' hs' => sf_lk_env_add_quot_local_wp_gen _ S_lean hLeanM hLean
        (r, p, e, ()) m' Q' _ hs')
  exact hPoly (S_lean := sfL1WpEnv "lean__env_add_quot" [i64, i64, i64] [.bool, i32])
    (fun _ _ _ _ _ _ h0 hi => sfL1WpEnv_xFree _ _ _ _ _ _ _ _ (sfL1WpEnv_postMono _ _ _ _ _
      _ _ _ hi h0))
    (fun _ _ _ _ h0 => h0) (rt, pool, env, ()) m Q X h

theorem sfL1WpEnv_has_env_add_quot0 (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_env_add_quot" sfEnvAddQuot0Spec := by
  obtain ⟨hInc, _, hCons, hParam, hIsQ, hMarkQ, hIsCl, hMk4, hEr, hLps, hTy, hMk, hLf, hIn,
    hFr, hAd, _, hCiE, _, hEqv, hFindRt⟩ := sfQuotWp_quot_deps_bundle hnd
  have l1 : ∀ {g : Sym} {a b : List Ty} {S : Spec a b}, sfQuotWpEnv.Has g S → sfL1WpEnv.Has g S :=
    fun h xs m Q X hs => sfQuotWpEnv_le_sfL1WpEnv hnd _ _ _ _ _ _ _ (h xs m Q X hs)
  rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h0
  refine sfL1WpEnv_has_env_add_quot_of_lean hnd (sfL1WpEnv_has_lean_add_quot_of_wp hnd
    (S := sfLeanEnvAddQuotRealSpec sfEnvIsQuotInit0Spec sfQuotCheckFresh0Spec sfEnvAddConst0Spec
      lkExprEqvSpec sfEnvFindRtLocalSpec)
    (fun _ _ _ _ _ h => h)
    (fun xs m' Q' h' => sf_lean__env_add_quot_real_wp _ sfL1WpEnv_postMono sfL1WpEnv_xFree
      sfEnvIsQuotInit0Spec sfQuotCheckFresh0Spec sfEnvAddConst0Spec lkExprEqvSpec
      sfEnvFindRtLocalSpec
      (l1 hInc) (fun _ _ _ _ h => sfL1WpEnv_xFree _ _ _ _ _ _ _ _ h) (l1 hCons) (l1 hParam)
      (fun ⟨e, ⟨⟩⟩ m0 P0 X0 hI => l1 hIsQ (e, ()) m0 P0 X0
        (lkEnvIsQuotInit_to_sfLocal_o hI.1 hI.2.1 hI.2.2))
      (l1 hMarkQ) (l1 hIsCl) (l1 hMk4) (l1 hEr) (l1 hLps) (l1 hTy) (l1 hMk) (l1 hLf) (l1 hIn)
      (fun ⟨r, p, e, n, ⟨⟩⟩ m0 P0 X0 hF => l1 hFr (r, p, e, n, ()) m0 P0 X0
        (lkEnvFindRaw_to_sfLocal_o hF.1 hF.2))
      (fun ⟨r, p, e, c, ⟨⟩⟩ m0 P0 X0 hA => l1 hAd (r, p, e, c, ()) m0 P0 X0
        (lkEnvInsertCore_to_sfLocal_o hA.1 hA.2.1 hA.2.2.1 hA.2.2.2))
      (sfL1WpEnv_has_quot_mk_name_exp_real hnd) (l1 hCiE)
      (sfL1WpEnv_has_check_eq_type_real hnd (l1 hEqv) (l1 hFindRt)) xs m' Q' _ h') _ _ _ _ h0)

end


#assert_std3 sfEnvIsQuotInit0Spec
#assert_std3 sfEnvFindRaw0Spec
#assert_std3 sfEnvContains0Spec
#assert_std3 sfQuotCheckFresh0Spec
#assert_std3 sfEnvInsertCore0Spec
#assert_std3 sfEnvAddConst0Spec
#assert_std3 sfEnvSetConst0Spec
#assert_std3 sfEnvStoreConst0Spec
#assert_std3 sfDecListReal
#assert_std3 sfDecListReal_mono
#assert_std3 lkDecList_le_sfDecListReal
#assert_std3 sfQuotRbUnwindReal
#assert_std3 sfQuotRbUnwindReal_mono
#assert_std3 sfQuotMkNameRealSpec
#assert_std3 sfQuotMkNameExpRealSpec
#assert_std3 sfQuotMkNameRealSpec_mono
#assert_std3 sfQuotMkNameExpRealSpec_mono
#assert_std3 lkQuotMkNameSpec_le_real
#assert_std3 lkQuotMkNameExpSpec_le_real
#assert_std3 sfLeanCheckEqTypeRealSpec
#assert_std3 sfLeanEnvAddQuotRealSpec
#assert_std3 sfEnvAddQuot0Spec
#assert_std3 sfTcExprCallRealSpec
#assert_std3 sfLeanCheckConstantValRealSpec
#assert_std3 sfLeanCheckValHasTypeRealSpec
#assert_std3 sfLeanAddAxiomGenRealSpec
#assert_std3 sfLeanAddDefnGenRealSpec
#assert_std3 sfLeanAddThmGenRealSpec
#assert_std3 sfEnvAddDecl0Spec
#assert_std3 sfCheckDeclHooksInSpec
#assert_std3 sfEnvStoreConst0_to_local
#assert_std3 sfTcExprCallRealSpec_mono
#assert_std3 sfLeanCheckConstantValRealSpec_mono
#assert_std3 sfLeanCheckValHasTypeRealSpec_mono
#assert_std3 sfL1WpEnv_has_quot_mk_name_real
#assert_std3 sfL1WpEnv_has_quot_mk_name_exp_real
#assert_std3 sf_lean__check_eq_type_real_wp
#assert_std3 sf_lean__env_add_quot_real_wp
#assert_std3 sfL1WpEnv_has_check_eq_type_real
#assert_std3 sfL1WpEnv_has_lean_add_quot_of_wp
#assert_std3 sfL1WpEnv_has_env_add_quot_of_lean
#assert_std3 sfL1WpEnv_has_env_add_quot0

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
