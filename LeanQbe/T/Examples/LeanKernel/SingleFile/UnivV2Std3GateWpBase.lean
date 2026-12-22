/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Runtime Depth & Zero-MData Guard Total-Safety & Functional-Soundness WPs
(`SingleFile/UnivV2Std3GateWpBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`, `0` new open hypothesis structures) total memory safety
(`DecodeSt` unchanged, `0` leaks) and exact functional soundness for all `4` functions in
`KernelV2.lkSfV2GuardSrc_fns`:
1. `lk_sf_v2_name_depth_ok`
2. `lk_sf_v2_expr_depth_no_mdata` (discharging `lkMDataDepth e = 0 ∧ LkExprEmptyMData e ∧
   roExprNamesDepthOk (lkExprToRo e)`)
3. `lk_sf_v2_cval_depth_no_mdata`
4. `lk_sf_v2_decl_depth_no_mdata` (discharging `M = 0`, `LkExprEmptyMData`, and
   `roExprNamesDepthOk` on EVERY expression inside any `LkDecl`!)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpBase

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgCommon
open Env.Spec Env.Decl Env.ProofsDecl Env.ProofsDeclExtra Env.ProofsUpstreamBase
open TypeChecker.EngineWpFullCic
open Accel.Hook.Spec Accel.Hook.ProofGateSpec
open Kernel KernelV2 Wp FullWpCanon FullWpBadHdr FullWpL1Env
open UnivHeapDen UnivCanonAxiomsWpBase UnivTcCicRuntimeWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivModeVTotalSafeRo
open UnivLeafUpdQuotSafeUpdRo
open UnivAddDeclLeafTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivArenaDriverWpBase
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Std3GateWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure Guard Predicates & `M = 0` / `LkExprEmptyMData` / `roExprNamesDepthOk` Bridges -/

/-- Pure structural depth + zero-`.mdata` + name-depth predicate verified by
`lk_sf_v2_expr_depth_no_mdata` at DFS depth `dep` with bound `maxDepth`. -/
@[expose] def LkExprGuardOk (maxDepth : Nat) : Nat → LkExpr → Prop
  | dep, .bvar _ | dep, .sort _ | dep, .lit _ => dep ≤ maxDepth
  | dep, .fvar nm | dep, .mvar nm | dep, .const nm _ =>
      dep ≤ maxDepth ∧ lkNameDepth nm ≤ maxDepth
  | dep, .app f a =>
      dep < maxDepth ∧ LkExprGuardOk maxDepth (dep + 1) f ∧ LkExprGuardOk maxDepth (dep + 1) a
  | dep, .lam n ty b _ | dep, .forallE n ty b _ =>
      dep < maxDepth ∧ lkNameDepth n ≤ maxDepth ∧
      LkExprGuardOk maxDepth (dep + 1) ty ∧ LkExprGuardOk maxDepth (dep + 1) b
  | dep, .letE n ty v b _ =>
      dep < maxDepth ∧ lkNameDepth n ≤ maxDepth ∧
      LkExprGuardOk maxDepth (dep + 1) ty ∧ LkExprGuardOk maxDepth (dep + 1) v ∧
      LkExprGuardOk maxDepth (dep + 1) b
  | _, .mdata _ _ => False
  | dep, .proj sn _ st =>
      dep < maxDepth ∧ lkNameDepth sn ≤ maxDepth ∧ LkExprGuardOk maxDepth (dep + 1) st

/-- Pure AST tree size of `LkExpr` (strictly positive, used for DFS loop termination). -/
@[expose] def lkExprTreeSize : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a => 1 + lkExprTreeSize f + lkExprTreeSize a
  | .lam _ ty b _ | .forallE _ ty b _ => 1 + lkExprTreeSize ty + lkExprTreeSize b
  | .letE _ ty v b _ => 1 + lkExprTreeSize ty + lkExprTreeSize v + lkExprTreeSize b
  | .mdata _ e | .proj _ _ e => 1 + lkExprTreeSize e

/-- Exact pure AST depth of `LkExpr`. -/
@[expose] def lkExprTreeDepth : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 0
  | .app f a => 1 + max (lkExprTreeDepth f) (lkExprTreeDepth a)
  | .lam _ ty b _ | .forallE _ ty b _ => 1 + max (lkExprTreeDepth ty) (lkExprTreeDepth b)
  | .letE _ ty v b _ =>
      1 + max (lkExprTreeDepth ty) (max (lkExprTreeDepth v) (lkExprTreeDepth b))
  | .mdata _ e | .proj _ _ e => 1 + lkExprTreeDepth e

theorem lkNameToRo_depth_eq (nm : LkName) : (lkNameToRo nm).depth = lkNameDepth nm := by
  induction nm with
  | anonymous => rfl
  | str pre _ ih => simp [lkNameToRo, RoNameVal.depth, lkNameDepth, ih]
  | num pre _ ih => simp [lkNameToRo, RoNameVal.depth, lkNameDepth, ih]

theorem lkExprGuardOk_mdata_zero {maxDepth dep : Nat} {e : LkExpr}
    (h : LkExprGuardOk maxDepth dep e) : lkMDataDepth e = 0 := by
  cases e with
  | mdata _ _ => exact False.elim h
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
  | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | proj _ _ _ => rfl

theorem lkExprGuardOk_empty_mdata {maxDepth dep : Nat} {e : LkExpr}
    (h : LkExprGuardOk maxDepth dep e) : LkExprEmptyMData e := by
  induction e generalizing dep with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial
  | app f a ihf iha => exact ⟨ihf h.2.1, iha h.2.2⟩
  | lam _ ty b _ iht ihb | forallE _ ty b _ iht ihb => exact ⟨iht h.2.2.1, ihb h.2.2.2⟩
  | letE _ ty v b _ iht ihv ihb => exact ⟨iht h.2.2.1, ihv h.2.2.2.1, ihb h.2.2.2.2⟩
  | mdata _ _ _ => exact False.elim h
  | proj _ _ st ih => exact ih h.2.2

theorem lkExprGuardOk_treeDepth_le {maxDepth dep : Nat} {e : LkExpr}
    (h : LkExprGuardOk maxDepth dep e) : lkExprTreeDepth e + dep ≤ maxDepth := by
  induction e generalizing dep with
  | bvar _ | sort _ | lit _ => simp only [lkExprTreeDepth, Nat.zero_add]; exact h
  | fvar _ | mvar _ | const _ _ => simp only [lkExprTreeDepth, Nat.zero_add]; exact h.1
  | app f a ihf iha =>
    have hf := ihf h.2.1; have ha := iha h.2.2; simp only [lkExprTreeDepth]; omega
  | lam _ ty b _ iht ihb | forallE _ ty b _ iht ihb =>
    have ht := iht h.2.2.1; have hb := ihb h.2.2.2; simp only [lkExprTreeDepth]; omega
  | letE _ ty v b _ iht ihv ihb =>
    have ht := iht h.2.2.1; have hv := ihv h.2.2.2.1; have hb := ihb h.2.2.2.2
    simp only [lkExprTreeDepth]; omega
  | mdata _ _ _ => exact False.elim h
  | proj _ _ st ih =>
    have hs := ih h.2.2; simp only [lkExprTreeDepth]; omega

theorem lkExprGuardOk_ro_consts_depth {maxDepth dep : Nat} {e : LkExpr}
    (h : LkExprGuardOk maxDepth dep e) :
    ∀ nm ∈ roExprConsts (lkExprToRo e), nm.depth ≤ maxDepth := by
  induction e generalizing dep with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    intro nm hmem; simp [lkExprToRo, roExprConsts] at hmem
  | const c _ =>
    intro nm hmem; simp only [lkExprToRo, roExprConsts, List.mem_singleton] at hmem
    subst hmem; rw [lkNameToRo_depth_eq]; exact h.2
  | app f a ihf iha =>
    intro nm hmem; simp only [lkExprToRo, roExprConsts, List.mem_append] at hmem
    rcases hmem with hf | ha
    · exact ihf h.2.1 nm hf
    · exact iha h.2.2 nm ha
  | lam _ ty b _ iht ihb | forallE _ ty b _ iht ihb =>
    intro nm hmem; simp only [lkExprToRo, roExprConsts, List.mem_append] at hmem
    rcases hmem with ht | hb
    · exact iht h.2.2.1 nm ht
    · exact ihb h.2.2.2 nm hb
  | letE _ ty v b _ iht ihv ihb =>
    intro nm hmem; simp only [lkExprToRo, roExprConsts, List.mem_append] at hmem
    rcases hmem with (ht | hv) | hb
    · exact iht h.2.2.1 nm ht
    · exact ihv h.2.2.2.1 nm hv
    · exact ihb h.2.2.2.2 nm hb
  | mdata _ _ _ => exact False.elim h
  | proj sn _ st ih =>
    intro nm hmem; simp only [lkExprToRo, roExprConsts, List.mem_cons] at hmem
    rcases hmem with rfl | hs
    · rw [lkNameToRo_depth_eq]; exact h.2.1
    · exact ih h.2.2 nm hs

theorem lkExprGuardOk_ro_names_depth {maxDepth dep : Nat} {e : LkExpr}
    (h : LkExprGuardOk maxDepth dep e) (h64 : maxDepth ≤ 64) :
    roExprNamesDepthOk (lkExprToRo e) :=
  fun nm hmem => Nat.le_trans (lkExprGuardOk_ro_consts_depth h nm hmem) h64

/-- Pure guard predicate verified by `lk_sf_v2_cval_depth_no_mdata`. -/
@[expose] def LkCValGuardOk (maxDepth : Nat) (cv : LkConstantVal) : Prop :=
  lkNameDepth cv.name ≤ maxDepth ∧
  (∀ u ∈ cv.levelParams, lkNameDepth u ≤ maxDepth) ∧
  LkExprGuardOk maxDepth 0 cv.type

/-- Pure guard predicate verified by `lk_sf_v2_decl_depth_no_mdata`. -/
@[expose] def LkDeclGuardOk (maxDepth : Nat) : LkDecl → Prop
  | .quotDecl => 0 < maxDepth
  | .axDecl av => 0 < maxDepth ∧ LkCValGuardOk maxDepth av.toConstantVal
  | .defnDecl dv =>
      0 < maxDepth ∧ LkCValGuardOk maxDepth dv.toConstantVal ∧
      LkExprGuardOk maxDepth 0 dv.value
  | .thmDecl tv =>
      0 < maxDepth ∧ LkCValGuardOk maxDepth tv.toConstantVal ∧
      LkExprGuardOk maxDepth 0 tv.value
  | .opaqueDecl ov =>
      0 < maxDepth ∧ LkCValGuardOk maxDepth ov.toConstantVal ∧
      LkExprGuardOk maxDepth 0 ov.value
  | .mutualDefnDecl vs =>
      0 < maxDepth ∧
      ∀ v ∈ vs, LkCValGuardOk maxDepth v.toConstantVal ∧ LkExprGuardOk maxDepth 0 v.value
  | .inductDecl lps _ tys _ =>
      0 < maxDepth ∧
      (∀ u ∈ lps, lkNameDepth u ≤ maxDepth) ∧
      ∀ it ∈ tys,
        lkNameDepth it.name ≤ maxDepth - 1 ∧
        LkExprGuardOk maxDepth 0 it.type ∧
        ∀ c ∈ it.ctors, lkNameDepth c.name ≤ maxDepth ∧ LkExprGuardOk maxDepth 0 c.type

/-- Every `LkExpr` occurring anywhere inside an `LkDecl`. -/
@[expose] def lkDeclAllExprs : LkDecl → List LkExpr
  | .quotDecl => []
  | .axDecl av => [av.toConstantVal.type]
  | .defnDecl dv => [dv.toConstantVal.type, dv.value]
  | .thmDecl tv => [tv.toConstantVal.type, tv.value]
  | .opaqueDecl ov => [ov.toConstantVal.type, ov.value]
  | .mutualDefnDecl vs => vs.flatMap fun v => [v.toConstantVal.type, v.value]
  | .inductDecl _ _ tys _ => tys.flatMap fun it => it.type :: it.ctors.map LkConstructor.type

theorem lkDeclGuardOk_all_exprs {maxDepth : Nat} {d : LkDecl}
    (h : LkDeclGuardOk maxDepth d) :
    ∀ e ∈ lkDeclAllExprs d,
      lkMDataDepth e = 0 ∧ LkExprEmptyMData e ∧
      (maxDepth ≤ 64 → roExprNamesDepthOk (lkExprToRo e)) := by
  have hOf : ∀ {e}, LkExprGuardOk maxDepth 0 e →
      lkMDataDepth e = 0 ∧ LkExprEmptyMData e ∧
      (maxDepth ≤ 64 → roExprNamesDepthOk (lkExprToRo e)) := fun hg =>
    ⟨lkExprGuardOk_mdata_zero hg, lkExprGuardOk_empty_mdata hg, lkExprGuardOk_ro_names_depth hg⟩
  cases d with
  | quotDecl => intro e he; cases he
  | axDecl av =>
    intro e he; simp only [lkDeclAllExprs, List.mem_singleton] at he; subst he
    exact hOf h.2.2.2
  | defnDecl dv =>
    intro e he; simp only [lkDeclAllExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hOf h.2.1.2.2
    · exact hOf h.2.2
  | thmDecl tv =>
    intro e he; simp only [lkDeclAllExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hOf h.2.1.2.2
    · exact hOf h.2.2
  | opaqueDecl ov =>
    intro e he; simp only [lkDeclAllExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hOf h.2.1.2.2
    · exact hOf h.2.2
  | mutualDefnDecl vs =>
    intro e he; simp only [lkDeclAllExprs, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with ⟨v, hv, rfl | rfl⟩
    · exact hOf (h.2 v hv).1.2.2
    · exact hOf (h.2 v hv).2
  | inductDecl lps np tys isU =>
    intro e he; simp only [lkDeclAllExprs, List.mem_flatMap, List.mem_cons, List.mem_map] at he
    rcases he with ⟨it, hit, rfl | ⟨c, hc, rfl⟩⟩
    · exact hOf (h.2.2 it hit).2.1
    · exact hOf ((h.2.2 it hit).2.2 c hc).2

/-! ## 2. Exact WP Specs & Proofs for All 4 `lkSfV2GuardSrc_fns` -/

/-- Exact read-only WP contract for `lk_sf_v2_name_depth_ok`: zero allocations, memory unchanged,
and returns `1#32` iff `lkNameDepth nmV ≤ maxDepth.toNat`! -/
@[expose] def lkSfV2NameDepthOkSpec : Spec [i64, i64] [i32] :=
  fun (nm, maxDepth, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (nmV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveNameIn H nm nmV ∧ (Eq mObj ⋆ R) m ∧
      Q (if lkNameDepth nmV ≤ maxDepth.toNat then 1#32 else 0#32, ()) m

theorem lkSfV2NameDepthOkSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkSfV2NameDepthOkSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkSfV2NameDepthOkSpec xs m Q2 X2 := by
  rintro ⟨nm, maxDepth, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, mObj, nmV, R, hRo, hnm, hm, hQ⟩ himp
  exact ⟨H, mObj, nmV, R, hRo, hnm, hm, himp _ _ hQ⟩

private theorem g_and1_of_ns {p : BitVec 64} (hns : isTaggedScalar p = false) :
    (p &&& 1#64) = 0#64 := by
  unfold isTaggedScalar at hns; simpa using hns

private theorem g_isScalar_of_liveCtor {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false := by
  obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hc; exact ⟨hne, hns⟩

private theorem g_fieldGet_of_ctor {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (Eq mObj ⋆ R) m) (k : Nat) (hk : k < objs.length) (hk32 : k < 2 ^ 30)
    (hQ : Q (objs[k]'hk, ()) m) : lkFieldGetSpec k (p, ()) m Q X := by
  have hC : lkCtorGetSpec (p, BitVec.ofNat 32 k, ()) m Q X :=
    ro_ctor_get hRo hc hm k hk (by omega) hQ
  dsimp only [lkCtorGetSpec] at hC
  rcases hC with ⟨v, Rf, hmf, hQf⟩
  have hoff : p + 8#64 + (BitVec.ofNat 32 k).setWidth 64 <<< 3 =
      p + BitVec.ofNat 64 (8 + k * 8) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨v, Rf, by rwa [hoff] at hmf, hQf⟩

private theorem g_fieldGet0 {H : LkHeapMap} {mObj m : Mem 64} {p v0 : BitVec 64} {tag : Nat}
    {rest : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v0, ()) m) : lkFieldGetSpec 0 (p, ()) m Q X :=
  g_fieldGet_of_ctor hRo hc hm 0 (Nat.zero_lt_succ _) (by decide) hQ

private theorem g_fieldGet1 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 : BitVec 64} {tag : Nat}
    {rest : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v1, ()) m) : lkFieldGetSpec 1 (p, ()) m Q X :=
  g_fieldGet_of_ctor hRo hc hm 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (by decide) hQ

private theorem g_fieldGet2 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 v2 : BitVec 64} {tag : Nat}
    {rest : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v2, ()) m) : lkFieldGetSpec 2 (p, ()) m Q X :=
  g_fieldGet_of_ctor hRo hc hm 2 (by simp) (by decide) hQ

theorem lk_sf_v2_name_depth_ok_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkSfV2NameDepthOkSpec xs m Q X →
      Func.wp Γ lk_sf_v2_name_depth_ok.body xs m Q X := by
  dsimp [lk_sf_v2_name_depth_ok]
  rintro ⟨nm0, maxD, ⟨⟩⟩ m Q X ⟨H, mObj, nmV0, R, hRo, hnm0, hm, hQ⟩
  unfold Func.wp lk_sf_v2_name_depth_ok_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64])
      (α := BitVec 64 × BitVec 64 × LkName)
      (fun s => (s.1, s.2.1, ())) (fun s => lkNameDepth s.2.2)
      (fun s => LiveNameIn H s.1 s.2.2 ∧ s.2.1.toNat ≤ maxD.toNat ∧
        (lkNameDepth s.2.2 + s.2.1.toNat ≤ maxD.toNat ↔ lkNameDepth nmV0 ≤ maxD.toNat))
      (fun _ => Eq m) emp
      (fun _L hL => hL (nm0, 0#64, nmV0) m ⟨hnm0, by simp, by simp⟩ (by rw [sep_emp]))
      fun _L ⟨cur, d, curV⟩ m1 ⟨hcur, hdle, hiff⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1
    dsimp only [Blocks.get] at hcur hdle hiff ⊢
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      cases curV with
      | anonymous =>
        rw [LiveNameIn, LkName.Realizes] at hcur; subst hcur
        rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
        clear ih
        have hle : lkNameDepth nmV0 ≤ maxD.toNat := hiff.mp (by simpa [lkNameDepth] using hdle)
        rw [ite_eq_left hle] at hQ
        sym => fsteps
      | str pre s =>
        rcases hcur with ⟨pp, sp, hC, hpre, _⟩
        obtain ⟨hne, hns⟩ := g_isScalar_of_liveCtor hC
        rw [ite_eq_right (by simp [hns])]
        by_cases hge : maxD.toNat ≤ d.toNat
        · clear ih
          have hnot : ¬ lkNameDepth nmV0 ≤ maxD.toNat := fun hle => by
            have := hiff.mpr hle; simp [lkNameDepth] at this; omega
          rw [ite_eq_right hnot] at hQ
          have hult : d.ult maxD = false := by simp [BitVec.ult]; omega
          sym => fsteps
        · have hlt : d.toNat < maxD.toNat := by omega
          have hult : d.ult maxD = true := by simp [BitVec.ult, hlt]
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine ro_ctor_tag hRo hC hm ?_
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get0 hRo hC hm ?_
              have hd1 : (d + 1#64).toNat = d.toNat + 1 := by
                have hmlt := maxD.isLt
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              sym => fsteps; ftactic =>
                refine ih (pp, d + 1#64, pre) m (by simp [lkNameDepth])
                  ⟨hpre, by rw [hd1]; omega,
                    by rw [hd1]; simp only [lkNameDepth] at hiff ⊢
                       have hsum : lkNameDepth pre + (d.toNat + 1) =
                           lkNameDepth pre + 1 + d.toNat := by omega
                       rw [hsum]; exact hiff⟩
                  (by rw [sep_emp])
      | num pre k =>
        rcases hcur with ⟨pp, kp, hC, hpre, _⟩
        obtain ⟨hne, hns⟩ := g_isScalar_of_liveCtor hC
        rw [ite_eq_right (by simp [hns])]
        by_cases hge : maxD.toNat ≤ d.toNat
        · clear ih
          have hnot : ¬ lkNameDepth nmV0 ≤ maxD.toNat := fun hle => by
            have := hiff.mpr hle; simp [lkNameDepth] at this; omega
          rw [ite_eq_right hnot] at hQ
          have hult : d.ult maxD = false := by simp [BitVec.ult]; omega
          sym => fsteps
        · have hlt : d.toNat < maxD.toNat := by omega
          have hult : d.ult maxD = true := by simp [BitVec.ult, hlt]
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine ro_ctor_tag hRo hC hm ?_
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get0 hRo hC hm ?_
              have hd1 : (d + 1#64).toNat = d.toNat + 1 := by
                have hmlt := maxD.isLt
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              sym => fsteps; ftactic =>
                refine ih (pp, d + 1#64, pre) m (by simp [lkNameDepth])
                  ⟨hpre, by rw [hd1]; omega,
                    by rw [hd1]; simp only [lkNameDepth] at hiff ⊢
                       have hsum : lkNameDepth pre + (d.toNat + 1) =
                           lkNameDepth pre + 1 + d.toNat := by omega
                       rw [hsum]; exact hiff⟩
                  (by rw [sep_emp])

/-- Total-safety & functional-soundness WP contract for `lk_sf_v2_expr_depth_no_mdata`:
preserves `lkDecodeModel.inv rt st roots` with **exact same `st`**, `0` leaks, `XPost := False`,
and whenever `rc = 1#32` proves `LkExprGuardOk maxDepth.toNat 0 eV` (yielding `M = 0`,
`LkExprEmptyMData eV`, and `roExprNamesDepthOk (lkExprToRo eV)`!). -/
@[expose] def lkSfV2ExprDepthNoMDataSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, e, maxDepth, ()) m Q _ =>
    if rt = 0#64 then Q (0#32, ()) m
    else
      ∃ (st : DecodeSt) (roots : Bag) (eV : LkExpr) (R : Mem 64 → Prop),
        LiveExprIn st.1 e eV ∧ (lkDecodeModel.inv rt st roots ⋆ R) m ∧
        ∀ (rc : BitVec 32) (m' : Mem 64),
          (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
          (rc = 1#32 → LkExprGuardOk maxDepth.toNat 0 eV) →
          (lkDecodeModel.inv rt st roots ⋆ R) m' → Q (rc, ()) m'

theorem lkSfV2ExprDepthNoMDataSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkSfV2ExprDepthNoMDataSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkSfV2ExprDepthNoMDataSpec xs m Q2 X2 := by
  rintro ⟨rt, e, maxDepth, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2ExprDepthNoMDataSpec] at h ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hrt] at h ⊢
    rcases h with ⟨st, roots, eV, R, he, hm, hk⟩
    exact ⟨st, roots, eV, R, he, hm, fun rc m' hrc hok hm' => himp _ _ (hk rc m' hrc hok hm')⟩

private def gWlSize : List (LkExpr × Nat) → Nat
  | [] => 0
  | (e, _) :: tl => lkExprTreeSize e + gWlSize tl

private theorem gWlSize_append (a b : List (LkExpr × Nat)) :
    gWlSize (a ++ b) = gWlSize a + gWlSize b := by
  induction a with
  | nil => simp [gWlSize]
  | cons x xs ih => simp [gWlSize, ih, Nat.add_assoc]

private def gStkInv (H : LkHeapMap) (xs : List (BitVec 64)) (wl : List (LkExpr × Nat)) : Prop :=
  ∃ (hxs : xs.length = 512) (hwl : wl.length ≤ 256),
    ∀ i (hi : i < wl.length),
      LiveExprIn H (xs[2 * i]'(by omega)) (wl[i]'hi).1 ∧
      xs[2 * i + 1]'(by omega) = BitVec.ofNat 64 (wl[i]'hi).2 ∧
      (wl[i]'hi).2 < 2 ^ 64

private theorem gStkInv_pop {H : LkHeapMap} {xs : List (BitVec 64)}
    {wl0 : List (LkExpr × Nat)} {curV : LkExpr} {depN : Nat}
    (h : gStkInv H xs (wl0 ++ [(curV, depN)])) :
    gStkInv H xs wl0 ∧
    LiveExprIn H (xs[2 * wl0.length]'(by obtain ⟨hl, hw, _⟩ := h; simp at hw; omega)) curV ∧
    xs[2 * wl0.length + 1]'(by obtain ⟨hl, hw, _⟩ := h; simp at hw; omega) =
      BitVec.ofNat 64 depN ∧ depN < 2 ^ 64 := by
  obtain ⟨hl, hw, hall⟩ := h
  have hw0 : wl0.length < 256 := by simp at hw; omega
  have htop := hall wl0.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero] at htop
  refine ⟨⟨hl, by omega, fun i hi => ?_⟩, htop⟩
  have h1 := hall i (by simp; omega)
  simpa [List.getElem_append_left hi] using h1

private theorem gStkInv_push1 {H : LkHeapMap} {xs : List (BitVec 64)}
    {wl0 : List (LkExpr × Nat)} {p1 : BitVec 64} {e1 : LkExpr} {nd : Nat}
    (h : gStkInv H xs wl0) (hcap : wl0.length + 1 ≤ 256)
    (he1 : LiveExprIn H p1 e1) (hnd : nd < 2 ^ 64) :
    gStkInv H ((xs.set (2 * wl0.length) p1).set (2 * wl0.length + 1) (BitVec.ofNat 64 nd))
      (wl0 ++ [(e1, nd)]) := by
  obtain ⟨hl, hw, hall⟩ := h
  refine ⟨by simp [hl], by simp; omega, fun i hi => ?_⟩
  by_cases hilt : i < wl0.length
  · have h1 := hall i hilt
    have hne1 : 2 * wl0.length + 1 ≠ 2 * i := by omega
    have hne2 : 2 * wl0.length ≠ 2 * i := by omega
    have hne3 : 2 * wl0.length + 1 ≠ 2 * i + 1 := by omega
    have hne4 : 2 * wl0.length ≠ 2 * i + 1 := by omega
    simp only [List.getElem_append_left hilt, List.getElem_set_ne hne1, List.getElem_set_ne hne2,
      List.getElem_set_ne hne3, List.getElem_set_ne hne4]
    exact h1
  · have hieq : i = wl0.length := by simp at hi; omega
    subst hieq
    have hne : 2 * wl0.length + 1 ≠ 2 * wl0.length := by omega
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
      List.getElem_set_ne hne, List.getElem_set_self]
    exact ⟨he1, trivial, hnd⟩

private theorem gStkInv_push2 {H : LkHeapMap} {xs : List (BitVec 64)}
    {wl0 : List (LkExpr × Nat)} {p1 p2 : BitVec 64} {e1 e2 : LkExpr} {nd : Nat}
    (h : gStkInv H xs wl0) (hcap : wl0.length + 2 ≤ 256)
    (he1 : LiveExprIn H p1 e1) (he2 : LiveExprIn H p2 e2) (hnd : nd < 2 ^ 64) :
    gStkInv H
      ((((xs.set (2 * wl0.length) p1).set (2 * wl0.length + 1) (BitVec.ofNat 64 nd)).set
        (2 * (wl0.length + 1)) p2).set (2 * (wl0.length + 1) + 1) (BitVec.ofNat 64 nd))
      (wl0 ++ [(e1, nd), (e2, nd)]) := by
  have h1 := gStkInv_push1 h (by omega) he1 hnd
  have h2 := gStkInv_push1 h1 (by simp; omega) he2 hnd
  simpa [List.append_assoc] using h2

private theorem gStkInv_push3 {H : LkHeapMap} {xs : List (BitVec 64)}
    {wl0 : List (LkExpr × Nat)} {p1 p2 p3 : BitVec 64} {e1 e2 e3 : LkExpr} {nd : Nat}
    (h : gStkInv H xs wl0) (hcap : wl0.length + 3 ≤ 256)
    (he1 : LiveExprIn H p1 e1) (he2 : LiveExprIn H p2 e2) (he3 : LiveExprIn H p3 e3)
    (hnd : nd < 2 ^ 64) :
    gStkInv H
      ((((((xs.set (2 * wl0.length) p1).set (2 * wl0.length + 1) (BitVec.ofNat 64 nd)).set
        (2 * (wl0.length + 1)) p2).set (2 * (wl0.length + 1) + 1) (BitVec.ofNat 64 nd)).set
        (2 * (wl0.length + 2)) p3).set (2 * (wl0.length + 2) + 1) (BitVec.ofNat 64 nd))
      (wl0 ++ [(e1, nd), (e2, nd), (e3, nd)]) := by
  have h12 := gStkInv_push2 h (by omega) he1 he2 hnd
  have h3 := gStkInv_push1 h12 (by simp; omega) he3 hnd
  simpa [List.append_assoc] using h3

private theorem g_bv64_off_shl1 (k : Nat) (hk : k < 256) :
    ((BitVec.ofNat 64 k <<< 1) * 8) = BitVec.ofNat 64 (8 * (2 * k)) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem g_bv64_off_shl1_p1 (k : Nat) (hk : k < 256) :
    (((BitVec.ofNat 64 k <<< 1) + 1) * 8) = BitVec.ofNat 64 (8 * (2 * k + 1)) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem g_bv64_off_p1_shl1 (k : Nat) (hk : k + 1 < 256) :
    (((BitVec.ofNat 64 k + 1) <<< 1) * 8) = BitVec.ofNat 64 (8 * (2 * (k + 1))) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem g_bv64_off_p1_shl1_p1 (k : Nat) (hk : k + 1 < 256) :
    ((((BitVec.ofNat 64 k + 1) <<< 1) + 1) * 8) = BitVec.ofNat 64 (8 * (2 * (k + 1) + 1)) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem g_bv64_off_p2_shl1 (k : Nat) (hk : k + 2 < 256) :
    (((BitVec.ofNat 64 k + 2) <<< 1) * 8) = BitVec.ofNat 64 (8 * (2 * (k + 2))) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem g_bv64_off_p2_shl1_p1 (k : Nat) (hk : k + 2 < 256) :
    ((((BitVec.ofNat 64 k + 2) <<< 1) + 1) * 8) = BitVec.ofNat 64 (8 * (2 * (k + 2) + 1)) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem g_wp_stk_pair0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {raw val nd : BitVec 64} {xs : List (BitVec 64)} {FL : Mem 64 → Prop} {m : Mem 64}
    {k : Nat} (hk : k < 256) (hxs : xs.length = 512) {cont : Expr Val Cont rs}
    (hm : (array64 raw xs ⋆ FL) m)
    (hk2 : ∀ m', (array64 raw ((xs.set (2 * k) val).set (2 * k + 1) nd) ⋆ FL) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.store (t := i64) (Arg.var val) (Arg.var (raw + (BitVec.ofNat 64 k <<< 1) * 8))
        (.let_ (op2 (OpCode.shl i64) (Arg.var (BitVec.ofNat 64 k)) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.mul i64) (Arg.var p.1) (Arg.imm 8)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var raw) (Arg.var p.1)) fun p =>
          .store (t := i64) (Arg.var nd) (Arg.var p.1) cont)) m := by
  refine wp_store_array64 (base := raw) (xs := xs) (i := 2 * k)
    (by dsimp only [Arg.val]; rw [g_bv64_off_shl1 k hk]) (by omega) hm fun m1 hm1 => ?_
  c0_hsteps_nogrp
  exact wp_store_array64 (base := raw) (xs := xs.set (2 * k) val) (i := 2 * k + 1)
    (by dsimp only [Arg.val]; rw [g_bv64_off_shl1_p1 k hk]) (by simp [hxs]; omega) hm1 hk2

private theorem g_wp_stk_pair1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {raw val nd : BitVec 64} {xs : List (BitVec 64)} {FL : Mem 64 → Prop} {m : Mem 64}
    {k : Nat} (hk : k + 1 < 256) (hxs : xs.length = 512) {cont : Expr Val Cont rs}
    (hm : (array64 raw xs ⋆ FL) m)
    (hk2 : ∀ m', (array64 raw ((xs.set (2 * (k + 1)) val).set (2 * (k + 1) + 1) nd) ⋆ FL) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.store (t := i64) (Arg.var val) (Arg.var (raw + ((BitVec.ofNat 64 k + 1) <<< 1) * 8))
        (.let_ (op2 (OpCode.add i64) (Arg.var (BitVec.ofNat 64 k)) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.shl i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.mul i64) (Arg.var p.1) (Arg.imm 8)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var raw) (Arg.var p.1)) fun p =>
          .store (t := i64) (Arg.var nd) (Arg.var p.1) cont)) m := by
  refine wp_store_array64 (base := raw) (xs := xs) (i := 2 * (k + 1))
    (by dsimp only [Arg.val]; rw [g_bv64_off_p1_shl1 k hk]) (by omega) hm fun m1 hm1 => ?_
  c0_hsteps_nogrp
  exact wp_store_array64 (base := raw) (xs := xs.set (2 * (k + 1)) val) (i := 2 * (k + 1) + 1)
    (by dsimp only [Arg.val]; rw [g_bv64_off_p1_shl1_p1 k hk]) (by simp [hxs]; omega) hm1 hk2

private theorem g_wp_stk_pair2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {raw val nd : BitVec 64} {xs : List (BitVec 64)} {FL : Mem 64 → Prop} {m : Mem 64}
    {k : Nat} (hk : k + 2 < 256) (hxs : xs.length = 512) {cont : Expr Val Cont rs}
    (hm : (array64 raw xs ⋆ FL) m)
    (hk2 : ∀ m', (array64 raw ((xs.set (2 * (k + 2)) val).set (2 * (k + 2) + 1) nd) ⋆ FL) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.store (t := i64) (Arg.var val) (Arg.var (raw + ((BitVec.ofNat 64 k + 2) <<< 1) * 8))
        (.let_ (op2 (OpCode.add i64) (Arg.var (BitVec.ofNat 64 k)) (Arg.imm 2)) fun p =>
          .let_ (op2 (OpCode.shl i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.mul i64) (Arg.var p.1) (Arg.imm 8)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var raw) (Arg.var p.1)) fun p =>
          .store (t := i64) (Arg.var nd) (Arg.var p.1) cont)) m := by
  refine wp_store_array64 (base := raw) (xs := xs) (i := 2 * (k + 2))
    (by dsimp only [Arg.val]; rw [g_bv64_off_p2_shl1 k hk]) (by omega) hm fun m1 hm1 => ?_
  c0_hsteps_nogrp
  exact wp_store_array64 (base := raw) (xs := xs.set (2 * (k + 2)) val) (i := 2 * (k + 2) + 1)
    (by dsimp only [Arg.val]; rw [g_bv64_off_p2_shl1_p1 k hk]) (by simp [hxs]; omega) hm1 hk2

private theorem g_bv64_ofNat_add (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem g_bv64_ofNat_sub1 (k : Nat) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem g_allocMap_insert_erase_self (am : AllocMap) (p : BitVec 64) (c : Nat)
    (hnone : am p = none) : AllocMap.erase (AllocMap.insert am p c) p = am := by
  funext q
  by_cases h : q = p
  · subst h; simp [AllocMap.erase, hnone]
  · rw [AllocMap.erase_ne _ h, AllocMap.insert_ne _ h]

private theorem g_expr_tag_le11 (e : LkExpr) :
    (11#32 : BitVec 32).ult (lkExprTag e) = false := by
  cases e <;> rfl

private theorem g_expr_of_tag_nm {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e)
    (ht : lkExprTag e = 4#32 ∨ lkExprTag e = 1#32 ∨ lkExprTag e = 2#32) :
    ∃ (nmV : LkName) (nmp : BitVec 64) (tag : Nat) (rest : List (BitVec 64)) (sc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty p tag (nmp :: rest) sc ∧
      LiveNameIn H nmp nmV ∧
      ∀ maxD dep, dep ≤ maxD → lkNameDepth nmV ≤ maxD → LkExprGuardOk maxD dep e := by
  cases e with
  | fvar nm | mvar nm =>
    rcases he with ⟨nmp, hC, hnm⟩
    exact ⟨nm, nmp, _, _, _, hC, hnm, fun _ _ h1 h2 => ⟨h1, h2⟩⟩
  | const nm _ =>
    rcases he with ⟨nmp, _, hC, hnm, _, _⟩
    exact ⟨nm, nmp, _, _, _, hC, hnm, fun _ _ h1 h2 => ⟨h1, h2⟩⟩
  | bvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    simp [lkExprTag] at ht

private theorem g_expr_of_tag_binder {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) (ht : lkExprTag e = 6#32 ∨ lkExprTag e = 7#32) :
    ∃ (nmV : LkName) (tyV bV : LkExpr) (nmp typ bp : BitVec 64)
      (tag : Nat) (rest : List (BitVec 64)) (sc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty p tag (nmp :: typ :: bp :: rest) sc ∧
      LiveNameIn H nmp nmV ∧ LiveExprIn H typ tyV ∧ LiveExprIn H bp bV ∧
      lkExprTreeSize tyV + lkExprTreeSize bV < lkExprTreeSize e ∧
      ∀ maxD dep, dep < maxD → lkNameDepth nmV ≤ maxD →
        LkExprGuardOk maxD (dep + 1) tyV → LkExprGuardOk maxD (dep + 1) bV →
        LkExprGuardOk maxD dep e := by
  cases e with
  | lam nm ty b _ | forallE nm ty b _ =>
    rcases he with ⟨nmp, typ, bp, hC, hnm, hty, hb⟩
    exact ⟨nm, ty, b, nmp, typ, bp, _, _, _, hC, hnm, hty, hb,
      by simp [lkExprTreeSize], fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩⟩
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    simp [lkExprTag] at ht

theorem lk_sf_v2_expr_depth_no_mdata_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNmOk : Γ.Has "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkSpec) :
    ∀ xs m Q X, lkSfV2ExprDepthNoMDataSpec xs m Q X →
      Func.wp Γ lk_sf_v2_expr_depth_no_mdata.body xs m Q X := by
  dsimp [lk_sf_v2_expr_depth_no_mdata]
  rintro ⟨rt, e0, maxD, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_v2_expr_depth_no_mdata_body
  dsimp only [lkSfV2ExprDepthNoMDataSpec] at hspec
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hspec; subst hrt; c0_hsteps; exact hspec
  rw [ite_eq_right hrt] at hspec
  rcases hspec with ⟨st, roots, eV0, R, he0, hm0, hQ⟩
  obtain ⟨he0Ne, he0Ev⟩ := ro_liveExpr_ne0_even he0
  have he0Ns : isTaggedScalar e0 = false := by unfold isTaggedScalar; simp [he0Ev]
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj hm0
  let Frest : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mObj ⋆ R
  c0_hsteps
  apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [he0Ns])]
  c0_hsteps
  apply wp_call_of_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
  refine ⟨w.regs, w.live, Frest, by dsimp only [Frest]; framecalc using hmSp,
    fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs1, cap, _, hrawNe, _, hszLe, _, _, _, hfit, hnone, hm1⟩
  · c0_hsteps
    exact hQ 2#32 m1 (Or.inr (Or.inr rfl)) (fun h => by cases h)
      (hRepack w.regs R m1 (by dsimp only [Frest] at hm1; framecalc using hm1))
  · have hcap4096 : 4096 ≤ cap :=
      Nat.le_trans (by decide : 4096 ≤ ((256 : BitVec 64) <<< 4).toNat) hszLe
    have hspReg : region raw cap =
        (region raw 4096 ⋆ region (raw + 4096#64) (cap - 4096)) :=
      (region_merge_eq (by omega : 4096 + (cap - 4096) = cap) (by omega)).symm
    rw [hspReg] at hm1
    let Floop : Mem 64 → Prop :=
      MultiHeapInv rt regs1 (AllocMap.insert w.live raw cap) ⋆
      region (raw + 4096#64) (cap - 4096) ⋆ Frest
    have hmReg : (region raw 4096 ⋆ Floop) m1 := by dsimp only [Floop]; framecalc using hm1
    obtain ⟨mReg, mFl, hu1, hd1, hRegM, hFlM⟩ := sep_iff.mp hmReg
    obtain ⟨xs0, hxs0Len, hArr0⟩ := region_to_array64 512 (by decide) hRegM
    have hmArr0 : (array64 raw xs0 ⋆ Floop) m1 := sep_iff.mpr ⟨mReg, mFl, hu1, hd1, hArr0, hFlM⟩
    have hEqObj : ∀ xsF mF, (array64 raw xsF ⋆ Floop) mF →
        ∃ Robj, (Eq mObj ⋆ Robj) mF := fun xsF mF hmF =>
      ⟨array64 raw xsF ⋆ MultiHeapInv rt regs1 (AllocMap.insert w.live raw cap) ⋆
        region (raw + 4096#64) (cap - 4096) ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
        by dsimp only [Floop, Frest] at hmF; framecalc using hmF⟩
    c0_hsteps
    refine wp_store_array64 (base := raw) (xs := xs0) (i := 0)
      (by dsimp only [Arg.val]; simp) (by omega) hmArr0 fun m2 hm2 => ?_
    c0_hsteps
    refine wp_store_array64 (base := raw) (xs := xs0.set 0 e0) (i := 1)
      (by dsimp only [Arg.val]; simp) (by simp [hxs0Len]) hm2 fun m3 hm3 => ?_
    rintro ⟨Jexit, ⟨⟩⟩ ⟨hJexit, _⟩; dsimp only [Blocks.get] at hJexit
    have hExit : ∀ (spV : BitVec 64) (okV : BitVec 32) (xsF : List (BitVec 64)) (mF : Mem 64),
        xsF.length = 512 → (okV = 0#32 ∨ okV = 1#32) →
        (okV = 1#32 → LkExprGuardOk maxD.toNat 0 eV0) →
        (array64 raw xsF ⋆ Floop) mF → Jexit (spV, okV, ()) mF := by
      intro spV okV xsF mF hlenF hokOr hokSound hmF; apply hJexit
      obtain ⟨mA, mB, huF, hdF, hArrF, hFlF⟩ := sep_iff.mp hmF
      have hRegF : region raw 4096 mA := by
        have h := array64_to_region (by omega : 8 * xsF.length ≤ 2 ^ 64) hArrF
        rwa [hlenF] at h
      have hmF2 : (MultiHeapInv rt regs1 (AllocMap.insert w.live raw cap) ⋆
          region raw cap ⋆ Frest) mF := by
        have h0 : (region raw 4096 ⋆ Floop) mF := sep_iff.mpr ⟨mA, mB, huF, hdF, hRegF, hFlF⟩
        dsimp only [Floop] at h0; rw [hspReg]; framecalc using h0
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
      refine ⟨regs1, AllocMap.insert w.live raw cap, Frest, ?_⟩
      rw [ite_eq_right hrawNe]
      refine ⟨cap, AllocMap.insert_self _ _ _, by framecalc using hmF2, fun regs2 mF' _ hmF' => ?_⟩
      rw [g_allocMap_insert_erase_self w.live raw cap hnone] at hmF'
      have hmRep : (lkDecodeModel.inv rt st roots ⋆ R) mF' :=
        hRepack regs2 R mF' (by dsimp only [Frest] at hmF'; framecalc using hmF')
      have hrc3 : okV = 0#32 ∨ okV = 1#32 ∨ okV = 2#32 := by
        rcases hokOr with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      exact hQ okV mF' hrc3 hokSound hmRep
    clear hJexit hm0 hm1 hmReg hRegM hFlM hArr0 hmArr0 hspReg hcap4096 hszLe hfit hnone hrawNe
      hMal hFree hmSp hRepack
    have hPush0 : gStkInv st.1 ((xs0.set 0 e0).set 1 0#64) [(eV0, 0)] :=
      gStkInv_push1 (wl0 := []) ⟨hxs0Len, by decide, fun _ h => by cases h⟩
        (by decide) he0 (by decide)
    clear hxs0Len hm2 m1 m2 mReg mFl hu1 hd1
    dsimp only [Arg.val] at hm3
    generalize ((xs0.set 0 e0).set 1 0#64) = xsInit at hm3 hPush0
    clear xs0
    generalize Floop = FL at hm3 hExit hEqObj
    clear Floop Frest
    refine wp_while_record (ts := [i64]) (α := List (BitVec 64) × List (LkExpr × Nat))
      (fun s => (BitVec.ofNat 64 s.2.length, ())) (fun s => gWlSize s.2)
      (fun s => gStkInv st.1 s.1 s.2 ∧
        ((∀ p ∈ s.2, LkExprGuardOk maxD.toNat p.2 p.1) → LkExprGuardOk maxD.toNat 0 eV0))
      (fun s => array64 raw s.1 ⋆ FL) emp
      (fun _L hL => hL (xsInit, [(eV0, 0)]) m3
        ⟨hPush0, fun h => h (eV0, 0) List.mem_cons_self⟩ (by rw [sep_emp]; exact hm3))
      fun _L ⟨xs, wl⟩ mCur ⟨hStk, hCont⟩ hmCur ih => ?_
    clear xsInit hm3 hPush0 m3
    rw [sep_emp] at hmCur
    cases hwl : wl.reverse with
    | nil =>
      have hnil : wl = [] := List.reverse_eq_nil_iff.mp hwl
      subst hnil; clear ih; dsimp only; simp only [List.length_nil]
      c0_hsteps
      exact hExit 0#64 1#32 xs mCur hStk.1 (Or.inr rfl)
        (fun _ => hCont fun _ h => by cases h) hmCur
    | cons top rev0 =>
      rcases top with ⟨curV, depN⟩
      have hwlEq : wl = rev0.reverse ++ [(curV, depN)] := by
        have h := congrArg List.reverse hwl; simpa [List.reverse_reverse] using h
      subst hwlEq; generalize rev0.reverse = wl0 at hStk hCont ih ⊢
      have hwl0Lt : wl0.length < 256 := by obtain ⟨_, hw, _⟩ := hStk; simp at hw; omega
      have hspGt0 : (0#64 : BitVec 64).ult
          (BitVec.ofNat 64 (wl0 ++ [(curV, depN)]).length) = true := by
        simp only [BitVec.ult, List.length_append, List.length_singleton,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wl0.length + 1 < 2 ^ 64)]
        exact decide_eq_true (by omega)
      obtain ⟨hStk0, hcurLive, hdepEq, hdepLt⟩ := gStkInv_pop hStk
      have hxsLen : xs.length = 512 := hStk0.1
      have hspSub : BitVec.ofNat 64 (wl0 ++ [(curV, depN)]).length - 1 =
          BitVec.ofNat 64 wl0.length := by
        simpa [List.length_append] using g_bv64_ofNat_sub1 wl0.length (by omega)
      obtain ⟨Robj, hmObj⟩ := hEqObj xs mCur hmCur
      have hFail0 : ∀ (spV : BitVec 64), Jexit (spV, 0#32, ()) mCur := fun spV =>
        hExit spV 0#32 xs mCur hxsLen (Or.inl rfl) (fun h => by cases h) hmCur
      have hUleF : depN < maxD.toNat → maxD.ule (BitVec.ofNat 64 depN) = false := fun hd => by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepLt]
        exact decide_eq_false (by omega)
      have hUleT : ¬ depN < maxD.toNat → maxD.ule (BitVec.ofNat 64 depN) = true := fun hd => by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepLt]
        exact decide_eq_true (by omega)
      have hFailCond : ∀ k : Nat, k ≤ 3 → ¬ (depN < maxD.toNat ∧ wl0.length + k ≤ 256) →
          maxD.ule (BitVec.ofNat 64 depN) = true ∨
          (maxD.ule (BitVec.ofNat 64 depN) = false ∧
           (256#64 : BitVec 64).ult (BitVec.ofNat 64 wl0.length + BitVec.ofNat 64 k) = true) := by
        intro k hk hno; by_cases hd : depN < maxD.toNat
        · right; refine ⟨hUleF hd, ?_⟩
          rw [g_bv64_ofNat_add wl0.length k (by omega)]
          simp only [BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : wl0.length + k < 2 ^ 64)]
          exact decide_eq_true (by omega)
        · left; exact hUleT hd
      have hOkCond : ∀ k : Nat, depN < maxD.toNat → wl0.length + k ≤ 256 →
          depN + 1 < 2 ^ 64 ∧
          BitVec.ofNat 64 depN + 1 = BitVec.ofNat 64 (depN + 1) ∧
          BitVec.ofNat 64 wl0.length + BitVec.ofNat 64 k = BitVec.ofNat 64 (wl0.length + k) ∧
          maxD.ule (BitVec.ofNat 64 depN) = false ∧
          (256#64 : BitVec 64).ult
            (BitVec.ofNat 64 wl0.length + BitVec.ofNat 64 k) = false := by
        intro k hd hk
        have hlt1 : depN + 1 < 2 ^ 64 := by have := maxD.isLt; omega
        have hadd := g_bv64_ofNat_add wl0.length k (by omega)
        refine ⟨hlt1, g_bv64_ofNat_add depN 1 hlt1, hadd, hUleF hd, ?_⟩
        rw [hadd]; simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : wl0.length + k < 2 ^ 64)]
        exact decide_eq_false (by omega)
      dsimp only; c0_hsteps; dsimp only; rw [hspSub]
      refine wp_load_array64 (base := raw) (xs := xs) (i := 2 * wl0.length)
        (by dsimp only [Arg.val]; rw [g_bv64_off_shl1 wl0.length hwl0Lt]) (by omega) hmCur ?_
      c0_hsteps
      refine wp_load_array64 (base := raw) (xs := xs) (i := 2 * wl0.length + 1)
        (by dsimp only [Arg.val]; rw [g_bv64_off_shl1_p1 wl0.length hwl0Lt]) (by omega) hmCur ?_
      rw [hdepEq]
      obtain ⟨hcurNe, hcurEv⟩ := ro_liveExpr_ne0_even hcurLive
      have hcurNs : isTaggedScalar (xs[2 * wl0.length]'(by omega)) = false := by
        unfold isTaggedScalar; simp [hcurEv]
      c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hcurNs])]
      by_cases hdepGt : maxD.toNat < depN
      · clear ih
        have hult : maxD.ult (BitVec.ofNat 64 depN) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepLt]
          exact decide_eq_true hdepGt
        c0_hsteps; exact hFail0 _
      · have hdepLe : depN ≤ maxD.toNat := by omega
        have hult : maxD.ult (BitVec.ofNat 64 depN) = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepLt]
          exact decide_eq_false (by omega)
        c0_hsteps
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_liveExpr_tag_spec hRo hcurLive hmObj ?_
        have hOk0 : ∀ (wl' : List (LkExpr × Nat)) (xs' : List (BitVec 64)) (m' : Mem 64),
            gWlSize wl' < gWlSize (wl0 ++ [(curV, depN)]) → gStkInv st.1 xs' wl' →
            ((∀ p ∈ wl', LkExprGuardOk maxD.toNat p.2 p.1) →
              LkExprGuardOk maxD.toNat depN curV ∧
              ∀ p ∈ wl0, LkExprGuardOk maxD.toNat p.2 p.1) →
            (array64 raw xs' ⋆ FL) m' → _L (BitVec.ofNat 64 wl'.length, ()) m' := by
          intro wl' xs' m' hlt' hstk' hstep hm'
          refine ih (xs', wl') m' hlt' ⟨hstk', fun hall => hCont fun p hp => ?_⟩
            (by rw [sep_emp]; exact hm')
          rcases List.mem_append.mp hp with h0 | h1
          · exact (hstep hall).2 p h0
          · simp only [List.mem_singleton] at h1; subst h1; exact (hstep hall).1
        have hlt11 := g_expr_tag_le11 curV
        by_cases hmd : lkExprTag curV = 10#32
        · clear ih; rw [hmd]; c0_hsteps_nogrp; exact hFail0 _
        c0_hsteps_nogrp
        rintro ⟨Jn1, ⟨⟩⟩ ⟨hJn1, _⟩; dsimp only [Blocks.get] at hJn1
        c0_hsteps_nogrp
        rintro ⟨Jor1, ⟨⟩⟩ ⟨hJor1, _⟩; dsimp only [Blocks.get] at hJor1
        by_cases hnmTag : lkExprTag curV = 4#32 ∨ lkExprTag curV = 1#32 ∨ lkExprTag curV = 2#32
        · obtain ⟨nmV, nmp, _, _, _, hC, hnm, hmk⟩ := g_expr_of_tag_nm hcurLive hnmTag
          have hJor1Ok : Jor1 () mCur := by
            apply hJor1
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get0 hRo hC hmObj ?_
            apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkSpec]
            refine ⟨st.1, mObj, nmV, Robj, hRo, hnm, hmObj, ?_⟩
            by_cases hnd : lkNameDepth nmV ≤ maxD.toNat
            · rw [ite_eq_left hnd]; c0_hsteps_nogrp
              exact hOk0 wl0 xs mCur
                (by rw [gWlSize_append]; cases curV <;> simp [gWlSize, lkExprTreeSize] <;> omega)
                hStk0 (fun h => ⟨hmk maxD.toNat depN hdepLe hnd, h⟩) hmCur
            · rw [ite_eq_right hnd]; clear ih; c0_hsteps_nogrp; exact hFail0 _
          clear hJor1
          rcases hnmTag with h4 | h1 | h2
          · rw [h4]; c0_hsteps_nogrp; exact hJor1Ok
          · rw [h1]; c0_hsteps_nogrp; exact hJor1Ok
          · rw [h2]; c0_hsteps_nogrp; exact hJor1Ok
        have hne4 : lkExprTag curV ≠ 4#32 := fun h => hnmTag (Or.inl h)
        have hne1 : lkExprTag curV ≠ 1#32 := fun h => hnmTag (Or.inr (Or.inl h))
        have hne2 : lkExprTag curV ≠ 2#32 := fun h => hnmTag (Or.inr (Or.inr h))
        clear hJor1
        c0_hsteps_nogrp
        rintro ⟨Jn2, ⟨⟩⟩ ⟨hJn2, _⟩; dsimp only [Blocks.get] at hJn2
        by_cases h5 : lkExprTag curV = 5#32
        · cases curV with
          | app fV aV =>
            dsimp only [lkExprTag] at *; rcases hcurLive with ⟨fp, ap, hC, hf, ha⟩
            wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            by_cases hokPush : depN < maxD.toNat ∧ wl0.length + 2 ≤ 256
            · obtain ⟨hndLt, hndEq, hsp2, huleF, hultS⟩ := hOkCond 2 hokPush.1 hokPush.2
              refine ⟨fun h => (by rw [huleF] at h; cases h),
                fun _ => ⟨fun h => (by rw [show (256 : BitVec 64).ult
                    (BitVec.ofNat 64 wl0.length + 2) = false from hultS] at h; cases h),
                  fun _ => ?_⟩⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get0 hRo hC hmObj ?_
              refine g_wp_stk_pair0 hwl0Lt hxsLen hmCur fun m5 hm5 => ?_; c0_hsteps_nogrp
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              obtain ⟨Robj5, hmObj5⟩ := hEqObj _ m5 hm5
              refine ro_ctor_get1 hRo hC hmObj5 ?_
              refine g_wp_stk_pair1 (by omega) (by simp [hxsLen]) hm5 fun m7 hm7 => ?_
              wp_unfold; apply hJn2; wp_unfold; apply hJn1; wp_unfold; rw [hndEq] at hm7
              have hspEq : BitVec.ofNat 64 wl0.length + 2 =
                  BitVec.ofNat 64 (wl0 ++ [(fV, depN + 1), (aV, depN + 1)]).length := by
                simpa [List.length_append] using hsp2
              rw [hspEq]
              exact hOk0 (wl0 ++ [(fV, depN + 1), (aV, depN + 1)]) _ m7
                (by rw [gWlSize_append, gWlSize_append]; simp [gWlSize, lkExprTreeSize])
                (gStkInv_push2 hStk0 hokPush.2 hf ha hndLt)
                (fun hall => ⟨⟨hokPush.1, hall (fV, depN + 1) (by simp),
                  hall (aV, depN + 1) (by simp)⟩,
                  fun p hp => hall p (List.mem_append_left _ hp)⟩) hm7
            · clear ih; rcases hFailCond 2 (by decide) hokPush with hf1 | ⟨hf1, hf2⟩
              · exact ⟨fun _ => hFail0 _, fun h => (by rw [hf1] at h; cases h)⟩
              · exact ⟨fun h => (by rw [hf1] at h; cases h),
                  fun _ => ⟨fun _ => hFail0 _, fun h => (by rw [show (256 : BitVec 64).ult
                    (BitVec.ofNat 64 wl0.length + 2) = true from hf2] at h; cases h)⟩⟩
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprTag] at h5
        wp_unfold; refine ⟨fun h => absurd h h5, fun _ => ?_⟩
        rintro ⟨Jn3, ⟨⟩⟩ ⟨hJn3, _⟩; dsimp only [Blocks.get] at hJn3
        rintro ⟨Jor2, ⟨⟩⟩ ⟨hJor2, _⟩; dsimp only [Blocks.get] at hJor2
        by_cases h67 : lkExprTag curV = 6#32 ∨ lkExprTag curV = 7#32
        · obtain ⟨nmV, tyV, bV, nmp, typ, bp, _, _, _, hC, hnm, hty, hb, hsz, hmk⟩ :=
            g_expr_of_tag_binder hcurLive h67
          have hJor2Ok : Jor2 () mCur := by
            apply hJor2
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get0 hRo hC hmObj ?_
            apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkSpec]
            refine ⟨st.1, mObj, nmV, Robj, hRo, hnm, hmObj, ?_⟩
            by_cases hndNm : lkNameDepth nmV ≤ maxD.toNat
            · rw [ite_eq_left hndNm]
              wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              by_cases hokPush : depN < maxD.toNat ∧ wl0.length + 2 ≤ 256
              · obtain ⟨hndLt, hndEq, hsp2, huleF, hultS⟩ := hOkCond 2 hokPush.1 hokPush.2
                refine ⟨fun h => (by rw [huleF] at h; cases h),
                  fun _ => ⟨fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 2) = false from hultS] at h; cases h),
                    fun _ => ?_⟩⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get1 hRo hC hmObj ?_
                refine g_wp_stk_pair0 hwl0Lt hxsLen hmCur fun m5 hm5 => ?_; c0_hsteps_nogrp
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                obtain ⟨Robj5, hmObj5⟩ := hEqObj _ m5 hm5
                refine ro_ctor_get2 hRo hC hmObj5 ?_
                refine g_wp_stk_pair1 (by omega) (by simp [hxsLen]) hm5 fun m7 hm7 => ?_
                wp_unfold; apply hJn3; wp_unfold; apply hJn2; wp_unfold; apply hJn1; wp_unfold
                rw [hndEq] at hm7
                have hspEq : BitVec.ofNat 64 wl0.length + 2 =
                    BitVec.ofNat 64 (wl0 ++ [(tyV, depN + 1), (bV, depN + 1)]).length := by
                  simpa [List.length_append] using hsp2
                rw [hspEq]
                exact hOk0 (wl0 ++ [(tyV, depN + 1), (bV, depN + 1)]) _ m7
                  (by rw [gWlSize_append, gWlSize_append]; simp [gWlSize]; omega)
                  (gStkInv_push2 hStk0 hokPush.2 hty hb hndLt)
                  (fun hall => ⟨hmk maxD.toNat depN hokPush.1 hndNm
                    (hall (tyV, depN + 1) (by simp)) (hall (bV, depN + 1) (by simp)),
                    fun p hp => hall p (List.mem_append_left _ hp)⟩) hm7
              · clear ih; rcases hFailCond 2 (by decide) hokPush with hf1 | ⟨hf1, hf2⟩
                · exact ⟨fun _ => hFail0 _, fun h => (by rw [hf1] at h; cases h)⟩
                · exact ⟨fun h => (by rw [hf1] at h; cases h),
                    fun _ => ⟨fun _ => hFail0 _, fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 2) = true from hf2] at h; cases h)⟩⟩
            · rw [ite_eq_right hndNm]; clear ih; wp_unfold
              exact ⟨fun _ => hFail0 _, fun h => absurd rfl h⟩
          clear hJor2
          rcases h67 with h6 | h7
          · rw [h6]; wp_unfold; exact ⟨fun _ => hJor2Ok, fun h => absurd rfl h⟩
          · rw [h7]; wp_unfold
            exact ⟨fun h => absurd h (by decide),
              fun _ => ⟨fun _ => hJor2Ok, fun h => absurd rfl h⟩⟩
        have hne6 : lkExprTag curV ≠ 6#32 := fun h => h67 (Or.inl h)
        have hne7 : lkExprTag curV ≠ 7#32 := fun h => h67 (Or.inr h)
        clear hJor2
        wp_unfold
        refine ⟨fun h => absurd h hne6, fun _ => ⟨fun h => absurd h hne7, fun _ => ?_⟩⟩
        rintro ⟨Jn4, ⟨⟩⟩ ⟨hJn4, _⟩; dsimp only [Blocks.get] at hJn4
        by_cases h8 : lkExprTag curV = 8#32
        · cases curV with
          | letE nmV tyV valV bV _ =>
            dsimp only [lkExprTag] at *
            rcases hcurLive with ⟨nmp, typ, valp, bp, hC, hnm, hty, hval, hb⟩
            wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get0 hRo hC hmObj ?_
            apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkSpec]
            refine ⟨st.1, mObj, nmV, Robj, hRo, hnm, hmObj, ?_⟩
            by_cases hndNm : lkNameDepth nmV ≤ maxD.toNat
            · rw [ite_eq_left hndNm]
              wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              by_cases hokPush : depN < maxD.toNat ∧ wl0.length + 3 ≤ 256
              · obtain ⟨hndLt, hndEq, hsp3, huleF, hultS⟩ := hOkCond 3 hokPush.1 hokPush.2
                refine ⟨fun h => (by rw [huleF] at h; cases h),
                  fun _ => ⟨fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 3) = false from hultS] at h; cases h),
                    fun _ => ?_⟩⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get1 hRo hC hmObj ?_
                refine g_wp_stk_pair0 hwl0Lt hxsLen hmCur fun m5 hm5 => ?_; c0_hsteps_nogrp
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                obtain ⟨Robj5, hmObj5⟩ := hEqObj _ m5 hm5
                refine ro_ctor_get2 hRo hC hmObj5 ?_
                refine g_wp_stk_pair1 (by omega) (by simp [hxsLen]) hm5 fun m7 hm7 => ?_
                c0_hsteps_nogrp
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                obtain ⟨Robj7, hmObj7⟩ := hEqObj _ m7 hm7
                refine ro_ctor_get3 hRo hC hmObj7 ?_
                refine g_wp_stk_pair2 (by omega) (by simp [hxsLen]) hm7 fun m9 hm9 => ?_
                wp_unfold; apply hJn4; wp_unfold; apply hJn3; wp_unfold
                apply hJn2; wp_unfold; apply hJn1; wp_unfold; rw [hndEq] at hm9
                have hspEq : BitVec.ofNat 64 wl0.length + 3 =
                    BitVec.ofNat 64
                      (wl0 ++ [(tyV, depN + 1), (valV, depN + 1), (bV, depN + 1)]).length := by
                  simpa [List.length_append] using hsp3
                rw [hspEq]
                exact hOk0 (wl0 ++ [(tyV, depN + 1), (valV, depN + 1), (bV, depN + 1)]) _ m9
                  (by rw [gWlSize_append, gWlSize_append]; simp [gWlSize, lkExprTreeSize]; omega)
                  (gStkInv_push3 hStk0 hokPush.2 hty hval hb hndLt)
                  (fun hall => ⟨⟨hokPush.1, hndNm, hall (tyV, depN + 1) (by simp),
                    hall (valV, depN + 1) (by simp), hall (bV, depN + 1) (by simp)⟩,
                    fun p hp => hall p (List.mem_append_left _ hp)⟩) hm9
              · clear ih; rcases hFailCond 3 (by decide) hokPush with hf1 | ⟨hf1, hf2⟩
                · exact ⟨fun _ => hFail0 _, fun h => (by rw [hf1] at h; cases h)⟩
                · exact ⟨fun h => (by rw [hf1] at h; cases h),
                    fun _ => ⟨fun _ => hFail0 _, fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 3) = true from hf2] at h; cases h)⟩⟩
            · rw [ite_eq_right hndNm]; clear ih; wp_unfold
              exact ⟨fun _ => hFail0 _, fun h => absurd rfl h⟩
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
          | forallE _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprTag] at h8
        wp_unfold; refine ⟨fun h => absurd h h8, fun _ => ?_⟩
        rintro ⟨Jn5, ⟨⟩⟩ ⟨hJn5, _⟩; dsimp only [Blocks.get] at hJn5
        by_cases h11 : lkExprTag curV = 11#32
        · cases curV with
          | proj snV _ stV =>
            dsimp only [lkExprTag] at *; rcases hcurLive with ⟨snp, _, stp, hC, hsn, _, hst⟩
            wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get0 hRo hC hmObj ?_
            apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkSpec]
            refine ⟨st.1, mObj, snV, Robj, hRo, hsn, hmObj, ?_⟩
            by_cases hndNm : lkNameDepth snV ≤ maxD.toNat
            · rw [ite_eq_left hndNm]
              wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              by_cases hokPush : depN < maxD.toNat ∧ wl0.length + 1 ≤ 256
              · obtain ⟨hndLt, hndEq, hsp1, huleF, hultS⟩ := hOkCond 1 hokPush.1 hokPush.2
                refine ⟨fun h => (by rw [huleF] at h; cases h),
                  fun _ => ⟨fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 1) = false from hultS] at h; cases h),
                    fun _ => ?_⟩⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get2 hRo hC hmObj ?_
                refine g_wp_stk_pair0 hwl0Lt hxsLen hmCur fun m5 hm5 => ?_
                wp_unfold; apply hJn5; wp_unfold; apply hJn4; wp_unfold; apply hJn3; wp_unfold
                apply hJn2; wp_unfold; apply hJn1; wp_unfold
                dsimp only [lift2, Arg.val] at hm5; rw [hndEq] at hm5
                have hspEq : BitVec.ofNat 64 wl0.length + 1 =
                    BitVec.ofNat 64 (wl0 ++ [(stV, depN + 1)]).length := by
                  simpa [List.length_append] using hsp1
                rw [hspEq]
                exact hOk0 (wl0 ++ [(stV, depN + 1)]) _ m5
                  (by rw [gWlSize_append, gWlSize_append]; simp [gWlSize, lkExprTreeSize])
                  (gStkInv_push1 hStk0 hokPush.2 hst hndLt)
                  (fun hall => ⟨⟨hokPush.1, hndNm, hall (stV, depN + 1) (by simp)⟩,
                    fun p hp => hall p (List.mem_append_left _ hp)⟩) hm5
              · clear ih; rcases hFailCond 1 (by decide) hokPush with hf1 | ⟨hf1, hf2⟩
                · exact ⟨fun _ => hFail0 _, fun h => (by rw [hf1] at h; cases h)⟩
                · exact ⟨fun h => (by rw [hf1] at h; cases h),
                    fun _ => ⟨fun _ => hFail0 _, fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 1) = true from hf2] at h; cases h)⟩⟩
            · rw [ite_eq_right hndNm]; clear ih; wp_unfold
              exact ⟨fun _ => hFail0 _, fun h => absurd rfl h⟩
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
          | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ => simp [lkExprTag] at h11
        · wp_unfold; refine ⟨fun h => absurd h h11, fun _ => ?_⟩
          apply hJn5; wp_unfold; apply hJn4; wp_unfold; apply hJn3; wp_unfold
          apply hJn2; wp_unfold; apply hJn1; wp_unfold
          have hLeafOk : LkExprGuardOk maxD.toNat depN curV := by
            cases curV <;>
              simp [lkExprTag, LkExprGuardOk] at hmd hne4 hne1 hne2 h5 hne6 hne7 h8 h11 ⊢ <;>
              exact hdepLe
          exact hOk0 wl0 xs mCur
            (by rw [gWlSize_append]; cases curV <;> simp [gWlSize, lkExprTreeSize] <;> omega)
            hStk0 (fun h => ⟨hLeafOk, h⟩) hmCur

/-- Total-safety & functional-soundness WP contract for `lk_sf_v2_cval_depth_no_mdata`:
preserves `lkDecodeModel.inv rt st roots` with exact same `st`, `0` leaks, `XPost := False`,
and whenever `rc = 1#32` proves `LkCValGuardOk maxDepth.toNat cv`. -/
@[expose] def lkSfV2CValDepthNoMDataSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, cval, maxDepth, ()) m Q _ =>
    ∃ (st : DecodeSt) (roots : Bag) (cv : LkConstantVal) (R : Mem 64 → Prop),
      rt ≠ 0#64 ∧
      LkConstantVal.Realizes st.1 LkPersistMap.empty cv cval ∧
      (lkDecodeModel.inv rt st roots ⋆ R) m ∧
      ∀ (rc : BitVec 32) (m' : Mem 64),
        (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
        (rc = 1#32 → LkCValGuardOk maxDepth.toNat cv) →
        (lkDecodeModel.inv rt st roots ⋆ R) m' → Q (rc, ()) m'

theorem lkSfV2CValDepthNoMDataSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkSfV2CValDepthNoMDataSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkSfV2CValDepthNoMDataSpec xs m Q2 X2 := by
  rintro ⟨rt, cval, maxDepth, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, roots, cv, R, hrt, hcv, hm, hQ⟩ himp
  exact ⟨st, roots, cv, R, hrt, hcv, hm, fun rc m' hrc hok hm' => himp _ _ (hQ rc m' hrc hok hm')⟩

theorem lk_sf_v2_cval_depth_no_mdata_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hCvLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hCvTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hNmOk : Γ.Has "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkSpec)
    (hExprOk : Γ.Has "lk_sf_v2_expr_depth_no_mdata" lkSfV2ExprDepthNoMDataSpec) :
    ∀ xs m Q X, lkSfV2CValDepthNoMDataSpec xs m Q X →
      Func.wp Γ lk_sf_v2_cval_depth_no_mdata.body xs m Q X := by
  dsimp [lk_sf_v2_cval_depth_no_mdata]
  rintro ⟨rt, cvp, maxD, ⟨⟩⟩ m Q X ⟨st, roots, ⟨nmV, lpsV, tyV⟩, R, hrt, hcv, hm, hQ⟩
  unfold Func.wp lk_sf_v2_cval_depth_no_mdata_body
  rcases hcv with ⟨nmp, lpsp, typ, hC, hnm, hlps, hty⟩
  obtain ⟨hcvNe, hcvNs⟩ := g_isScalar_of_liveCtor hC
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj hm
  have hmObj : (Eq mObj ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
    framecalc using hmSp
  c0_hsteps
  apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hcvNs])]
  c0_hsteps
  apply wp_call_of_spec; apply hCvNm; dsimp only [vals, Arg.val]
  refine g_fieldGet0 hRo hC hmObj ?_
  apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkSpec]
  refine ⟨st.1, mObj, nmV, _, hRo, hnm, hmObj, ?_⟩
  by_cases hnmOk : lkNameDepth nmV ≤ maxD.toNat
  · rw [ite_eq_left hnmOk]; c0_hsteps
    apply wp_call_of_spec; apply hCvLps; dsimp only [vals, Arg.val]
    refine g_fieldGet1 hRo hC hmObj ?_; c0_hsteps
    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkName)
      (fun s => (s.1, ())) (fun s => s.2.length)
      (fun s => LkListRealizes st.1 LkPersistMap.empty
          (LkName.Realizes st.1 LkPersistMap.empty) s.2 s.1 ∧
        ((∀ u ∈ s.2, lkNameDepth u ≤ maxD.toNat) →
          ∀ u ∈ lpsV, lkNameDepth u ≤ maxD.toNat))
      (fun _ => Eq m) emp
      (fun _L hL => hL (lpsp, lpsV) m ⟨hlps, fun h => h⟩ (by rw [sep_emp]))
      fun _L ⟨curP, curL⟩ m1 ⟨hcurL, hcontL⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    cases curL with
    | nil =>
      rw [LkListRealizes] at hcurL; subst hcurL; clear ih
      rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
      have hlpsOk : ∀ u ∈ lpsV, lkNameDepth u ≤ maxD.toNat := hcontL fun _ h => by cases h
      c0_hsteps
      apply wp_call_of_spec; apply hCvTy; dsimp only [vals, Arg.val]
      refine g_fieldGet2 hRo hC hmObj ?_
      apply wp_call_of_spec; apply hExprOk
      dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataSpec]; rw [ite_eq_right hrt]
      exact ⟨st, roots, tyV, R, hty, hm, fun rc m' hrc hok hm' =>
        hQ rc m' hrc (fun h1 => ⟨hnmOk, hlpsOk, hok h1⟩) hm'⟩
    | cons u us =>
      rcases hcurL with ⟨up, usp, hCL, hu, hus⟩
      obtain ⟨hLne, hLns⟩ := g_isScalar_of_liveCtor hCL
      rw [ite_eq_right (by simp [hLns])]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCL hmObj ?_
      apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkSpec]
      refine ⟨st.1, mObj, u, _, hRo, hu, hmObj, ?_⟩
      by_cases huOk : lkNameDepth u ≤ maxD.toNat
      · rw [ite_eq_left huOk]; c0_hsteps
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get1 hRo hCL hmObj ?_; c0_hsteps
        refine ih (usp, us) m (by simp)
          ⟨hus, fun husOk x hx => hcontL (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact huOk
            · exact husOk y hy') x hx⟩ (by rw [sep_emp])
      · rw [ite_eq_right huOk]; clear ih; c0_hsteps
        exact hQ 0#32 m (Or.inl rfl) (fun h => by cases h) hm
  · rw [ite_eq_right hnmOk]; c0_hsteps
    exact hQ 0#32 m (Or.inl rfl) (fun h => by cases h) hm

/-- Total-safety & functional-soundness WP contract for `lk_sf_v2_decl_depth_no_mdata`:
preserves `lkDecodeModel.inv rt st roots` with exact same `st`, `0` leaks, `XPost := False`,
and whenever `rc = 1#32` proves `LkDeclGuardOk maxDepth.toNat d` (yielding `M = 0`,
`LkExprEmptyMData`, and `roExprNamesDepthOk` on EVERY expression inside `d`!). -/
@[expose] def lkSfV2DeclDepthNoMDataSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, decl, maxDepth, ()) m Q _ =>
    if rt = 0#64 ∨ decl = 0#64 ∨ maxDepth = 0#64 then Q (0#32, ()) m
    else
      ∃ (st : DecodeSt) (roots : Bag) (d : LkDecl) (R : Mem 64 → Prop),
        LiveDeclIn st.1 decl d ∧ (lkDecodeModel.inv rt st roots ⋆ R) m ∧
        ∀ (rc : BitVec 32) (m' : Mem 64),
          (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
          (rc = 1#32 → LkDeclGuardOk maxDepth.toNat d) →
          (lkDecodeModel.inv rt st roots ⋆ R) m' → Q (rc, ()) m'

theorem lkSfV2DeclDepthNoMDataSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkSfV2DeclDepthNoMDataSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkSfV2DeclDepthNoMDataSpec xs m Q2 X2 := by
  rintro ⟨rt, decl, maxD, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2DeclDepthNoMDataSpec] at h ⊢
  by_cases hbad : rt = 0#64 ∨ decl = 0#64 ∨ maxD = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨st, roots, d, R, hd, hm, hQ⟩
    exact ⟨st, roots, d, R, hd, hm, fun rc m' hrc hok hm' => himp _ _ (hQ rc m' hrc hok hm')⟩

private theorem g_decl_maxD_sub1 (maxD : BitVec 64) (hpos : 0 < maxD.toNat) :
    (maxD - 1).toNat = maxD.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ maxD.toNat; omega)]; rfl

private theorem lk_sf_v2_decl_depth_induct_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hIndLp : Γ.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0))
    (hIndTs : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hItNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hItTy : Γ.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hItCs : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hCdNm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCdTy : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hNmOk : Γ.Has "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkSpec)
    (hExprOk : Γ.Has "lk_sf_v2_expr_depth_no_mdata" lkSfV2ExprDepthNoMDataSpec)
    {rt decl maxD : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {st : DecodeSt} {roots : Bag} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool} {R : Mem 64 → Prop}
    (hrtNe : rt ≠ 0#64) (hdNe : decl ≠ 0#64) (hmdNe : maxD ≠ 0#64)
    (hdLive : LiveDeclIn st.1 decl (.inductDecl lps np tys isU))
    (hm0 : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hQ : ∀ (rc : BitVec 32) (m' : Mem 64),
      (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
      (rc = 1#32 → LkDeclGuardOk maxD.toNat (.inductDecl lps np tys isU)) →
      (lkDecodeModel.inv rt st roots ⋆ R) m' → Q (rc, ()) m') :
    Func.wp Γ lk_sf_v2_decl_depth_no_mdata.body (rt, decl, maxD, ()) m Q X := by
  dsimp [lk_sf_v2_decl_depth_no_mdata]; unfold Func.wp lk_sf_v2_decl_depth_no_mdata_body
  have hmdPos : 0 < maxD.toNat :=
    Classical.byContradiction fun h => hmdNe (BitVec.eq_of_toNat_eq (by simp; omega))
  have hObjAt : ∀ m' : Mem 64, (lkDecodeModel.inv rt st roots ⋆ R) m' →
      ∃ mObj Robj, LkDecodeObjsRo st.1 mObj ∧ (Eq mObj ⋆ Robj) m' := fun m' hm' => by
    obtain ⟨w, mObj, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj hm'
    exact ⟨mObj, _, hRo, by framecalc using hmSp⟩
  rcases hdLive with ⟨lpsp, _, tsp, hCd, hlpsR, _, htysR⟩
  obtain ⟨_, hdns⟩ := g_isScalar_of_liveCtor hCd
  have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
  obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
  c0_hsteps_nogrp; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hdns])]; c0_hsteps_nogrp
  apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
  refine ro_ctor_tag hRo hCd hmObj ?_; c0_hsteps
  apply wp_call_of_spec; apply hIndLp; dsimp only [vals, Arg.val]
  refine g_fieldGet0 hRo hCd hmObj ?_; c0_hsteps_nogrp
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkName)
    (fun s => (s.1, ())) (fun s => s.2.length)
    (fun s => LkListRealizes st.1 LkPersistMap.empty
        (LkName.Realizes st.1 LkPersistMap.empty) s.2 s.1 ∧
      ((∀ u ∈ s.2, lkNameDepth u ≤ maxD.toNat) → ∀ u ∈ lps, lkNameDepth u ≤ maxD.toNat))
    (fun _ => Eq m) emp
    (fun _L hL => hL (lpsp, lps) m ⟨hlpsR, fun h => h⟩ (by rw [sep_emp]))
    fun _L ⟨curLp, curL⟩ m1 ⟨hcurL, hcontL⟩ hm1 ihL => ?_
  rw [sep_emp] at hm1; subst hm1; c0_hsteps_nogrp
  apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  cases curL with
  | cons u us =>
    rcases hcurL with ⟨up, usp, hCL, hu, hus⟩
    obtain ⟨hLne, hLns⟩ := g_isScalar_of_liveCtor hCL
    rw [ite_eq_right (by simp [hLns])]; c0_hsteps_nogrp
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCL hmObj ?_
    apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkSpec]
    refine ⟨st.1, mObj, u, Robj, hRo, hu, hmObj, ?_⟩
    by_cases huOk : lkNameDepth u ≤ maxD.toNat
    · rw [ite_eq_left huOk]; c0_hsteps_nogrp
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hCL hmObj ?_; c0_hsteps_nogrp
      refine ihL (usp, us) m (by simp)
        ⟨hus, fun husOk x hx => hcontL (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact huOk
          · exact husOk y hy') x hx⟩ (by rw [sep_emp])
    · rw [ite_eq_right huOk]; clear ihL; c0_hsteps_nogrp
      exact hQ 0#32 m (Or.inl rfl) (fun h => by cases h) hm0
  | nil =>
    rw [LkListRealizes] at hcurL; subst hcurL; clear ihL hIndLp hlpsR
    rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
    have hlpsOk : ∀ u ∈ lps, lkNameDepth u ≤ maxD.toNat := hcontL fun _ h => by cases h
    c0_hsteps_nogrp; apply wp_call_of_spec; apply hIndTs; dsimp only [vals, Arg.val]
    refine g_fieldGet2 hRo hCd hmObj ?_; c0_hsteps_nogrp
    clear hIndTs hCd hDk hmObj mObj Robj hRo hdns hne9
    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkInductiveType)
      (fun s => (s.1, ())) (fun s => s.2.length)
      (fun s => LkListRealizes st.1 LkPersistMap.empty
          (LkInductiveType.Realizes st.1 LkPersistMap.empty) s.2 s.1 ∧
        ((∀ it ∈ s.2, lkNameDepth it.name ≤ maxD.toNat - 1 ∧
            LkExprGuardOk maxD.toNat 0 it.type ∧
            ∀ c ∈ it.ctors, lkNameDepth c.name ≤ maxD.toNat ∧
              LkExprGuardOk maxD.toNat 0 c.type) →
          ∀ it ∈ tys, lkNameDepth it.name ≤ maxD.toNat - 1 ∧
            LkExprGuardOk maxD.toNat 0 it.type ∧
            ∀ c ∈ it.ctors, lkNameDepth c.name ≤ maxD.toNat ∧
              LkExprGuardOk maxD.toNat 0 c.type))
      (fun _ => lkDecodeModel.inv rt st roots ⋆ R) emp
      (fun _L hL => hL (tsp, tys) m ⟨htysR, fun h => h⟩ (by rw [sep_emp]; exact hm0))
      fun _L ⟨curTs, curT⟩ mT ⟨hcurT, hcontT⟩ hmT ihT => ?_
    rw [sep_emp] at hmT; c0_hsteps_nogrp
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    cases curT with
    | nil =>
      rw [LkListRealizes] at hcurT; subst hcurT; clear ihT
      rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]; c0_hsteps_nogrp
      exact hQ 1#32 mT (Or.inr (Or.inl rfl))
        (fun _ => ⟨hmdPos, hlpsOk, hcontT fun _ h => by cases h⟩) hmT
    | cons it its =>
      rcases hcurT with ⟨itp, itsp, hCT, hitR, hitsR⟩
      rcases hitR with ⟨inmp, ityp, icsp, hCit, hinm, hity, hics⟩
      obtain ⟨hTne, hTns⟩ := g_isScalar_of_liveCtor hCT
      obtain ⟨hitne, hitns⟩ := g_isScalar_of_liveCtor hCit
      obtain ⟨mObjT, RobjT, hRoT, hmObjT⟩ := hObjAt mT hmT
      rw [ite_eq_right (by simp [hTns])]; c0_hsteps_nogrp
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRoT hCT hmObjT ?_; c0_hsteps_nogrp
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hitns])]; c0_hsteps_nogrp
      apply wp_call_of_spec; apply hItNm; dsimp only [vals, Arg.val]
      refine g_fieldGet0 hRoT hCit hmObjT ?_
      apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkSpec]
      refine ⟨st.1, mObjT, it.name, RobjT, hRoT, hinm, hmObjT, ?_⟩
      dsimp only [lift2]; simp only [g_decl_maxD_sub1 maxD hmdPos]
      by_cases hitNmOk : lkNameDepth it.name ≤ maxD.toNat - 1
      · rw [ite_eq_left hitNmOk]; c0_hsteps_nogrp
        apply wp_call_of_spec; apply hItTy; dsimp only [vals, Arg.val]
        refine g_fieldGet1 hRoT hCit hmObjT ?_
        apply wp_call_of_spec; apply hExprOk
        dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataSpec]; rw [ite_eq_right hrtNe]
        refine ⟨st, roots, it.type, R, hity, hmT, fun rT mT1 hrT hokT hmT1 => ?_⟩
        rcases hrT with rfl | rfl | rfl
        · clear ihT; c0_hsteps_nogrp; exact hQ 0#32 mT1 (Or.inl rfl) (fun h => by cases h) hmT1
        · obtain ⟨mObjT1, RobjT1, hRoT1, hmObjT1⟩ := hObjAt mT1 hmT1
          c0_hsteps_nogrp; apply wp_call_of_spec; apply hItCs; dsimp only [vals, Arg.val]
          refine g_fieldGet2 hRoT1 hCit hmObjT1 ?_; c0_hsteps_nogrp
          clear mObjT RobjT hRoT hmObjT mObjT1 RobjT1 hRoT1 hmObjT1 hCit hinm hity hTne hTns
            hitne hitns hmT
          refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkConstructor)
            (fun s => (s.1, ())) (fun s => s.2.length)
            (fun s => LkListRealizes st.1 LkPersistMap.empty
                (LkConstructor.Realizes st.1 LkPersistMap.empty) s.2 s.1 ∧
              ((∀ c ∈ s.2, lkNameDepth c.name ≤ maxD.toNat ∧
                  LkExprGuardOk maxD.toNat 0 c.type) →
                ∀ c ∈ it.ctors, lkNameDepth c.name ≤ maxD.toNat ∧
                  LkExprGuardOk maxD.toNat 0 c.type))
            (fun _ => lkDecodeModel.inv rt st roots ⋆ R) emp
            (fun _L hL => hL (icsp, it.ctors) mT1 ⟨hics, fun h => h⟩
              (by rw [sep_emp]; exact hmT1))
            fun _L ⟨curCs, curC⟩ mC ⟨hcurC, hcontC⟩ hmC ihC => ?_
          rw [sep_emp] at hmC; c0_hsteps_nogrp
          apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
          cases curC with
          | nil =>
            rw [LkListRealizes] at hcurC; subst hcurC; clear ihC
            rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
            have hcsOk := hcontC fun _ h => by cases h
            obtain ⟨mObjC, RobjC, hRoC, hmObjC⟩ := hObjAt mC hmC
            c0_hsteps_nogrp; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRoC hCT hmObjC ?_; c0_hsteps_nogrp
            refine ihT (itsp, its) mC (by simp)
              ⟨hitsR, fun htl x hx => hcontT (fun y hy => by
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact ⟨hitNmOk, hokT rfl, hcsOk⟩
                · exact htl y hy') x hx⟩ (by rw [sep_emp]; exact hmC)
          | cons c cs' =>
            rcases hcurC with ⟨cp, csp', hCC, hcR, hcsR'⟩
            rcases hcR with ⟨cnmp, ctyp, hCcd, hcnm, hcty⟩
            obtain ⟨hCne, hCns⟩ := g_isScalar_of_liveCtor hCC
            obtain ⟨hcdne, hcdns⟩ := g_isScalar_of_liveCtor hCcd
            obtain ⟨mObjC, RobjC, hRoC, hmObjC⟩ := hObjAt mC hmC
            rw [ite_eq_right (by simp [hCns])]; c0_hsteps_nogrp
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get0 hRoC hCC hmObjC ?_; c0_hsteps_nogrp
            apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
            rw [ite_eq_right (by simp [hcdns])]; c0_hsteps_nogrp
            apply wp_call_of_spec; apply hCdNm; dsimp only [vals, Arg.val]
            refine g_fieldGet0 hRoC hCcd hmObjC ?_
            apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkSpec]
            refine ⟨st.1, mObjC, c.name, RobjC, hRoC, hcnm, hmObjC, ?_⟩
            by_cases hcNmOk : lkNameDepth c.name ≤ maxD.toNat
            · rw [ite_eq_left hcNmOk]; c0_hsteps_nogrp
              apply wp_call_of_spec; apply hCdTy; dsimp only [vals, Arg.val]
              refine g_fieldGet1 hRoC hCcd hmObjC ?_
              apply wp_call_of_spec; apply hExprOk
              dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataSpec]; rw [ite_eq_right hrtNe]
              refine ⟨st, roots, c.type, R, hcty, hmC, fun rC mC1 hrC hokC hmC1 => ?_⟩
              rcases hrC with rfl | rfl | rfl
              · clear ihC ihT; c0_hsteps_nogrp
                exact hQ 0#32 mC1 (Or.inl rfl) (fun h => by cases h) hmC1
              · obtain ⟨mObjC1, RobjC1, hRoC1, hmObjC1⟩ := hObjAt mC1 hmC1
                c0_hsteps_nogrp; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get1 hRoC1 hCC hmObjC1 ?_; c0_hsteps_nogrp
                refine ihC (csp', cs') mC1 (by simp)
                  ⟨hcsR', fun htl x hx => hcontC (fun y hy => by
                    rcases List.mem_cons.mp hy with rfl | hy'
                    · exact ⟨hcNmOk, hokC rfl⟩
                    · exact htl y hy') x hx⟩ (by rw [sep_emp]; exact hmC1)
              · clear ihC ihT; c0_hsteps_nogrp
                exact hQ 2#32 mC1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hmC1
            · rw [ite_eq_right hcNmOk]; clear ihC ihT; c0_hsteps_nogrp
              exact hQ 0#32 mC (Or.inl rfl) (fun h => by cases h) hmC
        · clear ihT; c0_hsteps_nogrp
          exact hQ 2#32 mT1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hmT1
      · rw [ite_eq_right hitNmOk]; clear ihT; c0_hsteps_nogrp
        exact hQ 0#32 mT (Or.inl rfl) (fun h => by cases h) hmT

theorem lk_sf_v2_decl_depth_no_mdata_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hDv : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1))
    (hOpqV : Γ.Has "lk_opaque_val_value" (lkFieldGetSpec 1))
    (hIndLp : Γ.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0))
    (hIndTs : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hItNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hItTy : Γ.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hItCs : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hCdNm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCdTy : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hNmOk : Γ.Has "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkSpec)
    (hExprOk : Γ.Has "lk_sf_v2_expr_depth_no_mdata" lkSfV2ExprDepthNoMDataSpec)
    (hCvOk : Γ.Has "lk_sf_v2_cval_depth_no_mdata" lkSfV2CValDepthNoMDataSpec) :
    ∀ xs m Q X, lkSfV2DeclDepthNoMDataSpec xs m Q X →
      Func.wp Γ lk_sf_v2_decl_depth_no_mdata.body xs m Q X := by
  dsimp [lk_sf_v2_decl_depth_no_mdata]
  rintro ⟨rt, decl, maxD, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_v2_decl_depth_no_mdata_body
  dsimp only [lkSfV2DeclDepthNoMDataSpec] at hspec
  by_cases hbad : rt = 0#64 ∨ decl = 0#64 ∨ maxD = 0#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl | rfl
    · c0_hsteps; exact hspec
    · by_cases hrt : rt = 0#64 <;> (try subst hrt) <;> (c0_hsteps; exact hspec)
    · by_cases hrt : rt = 0#64 <;> (try subst hrt)
      · c0_hsteps; exact hspec
      · by_cases hd0 : decl = 0#64 <;> (try subst hd0) <;> (c0_hsteps; exact hspec)
  rw [ite_eq_right hbad] at hspec
  have hrtNe : rt ≠ 0#64 := fun h => hbad (Or.inl h)
  have hdNe : decl ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
  have hmdNe : maxD ≠ 0#64 := fun h => hbad (Or.inr (Or.inr h))
  have hmdPos : 0 < maxD.toNat :=
    Classical.byContradiction fun h => hmdNe (BitVec.eq_of_toNat_eq (by simp; omega))
  rcases hspec with ⟨st, roots, dV, R, hdLive, hm0, hQ⟩
  have hObjAt : ∀ m' : Mem 64, (lkDecodeModel.inv rt st roots ⋆ R) m' →
      ∃ mObj Robj, LkDecodeObjsRo st.1 mObj ∧ (Eq mObj ⋆ Robj) m' := fun m' hm' => by
    obtain ⟨w, mObj, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj hm'
    exact ⟨mObj, _, hRo, by framecalc using hmSp⟩
  cases dV with
  | quotDecl =>
    rw [LiveDeclIn, LkDecl.Realizes] at hdLive; subst hdLive; c0_hsteps
    exact hQ 1#32 m (Or.inr (Or.inl rfl)) (fun _ => hmdPos) hm0
  | axDecl av =>
    rcases hdLive with ⟨vp, hCd, cvp, hCv, hcvR⟩
    obtain ⟨_, hdns⟩ := g_isScalar_of_liveCtor hCd
    obtain ⟨hvne, hvns⟩ := g_isScalar_of_liveCtor hCv
    have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
    obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdns])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hDv; dsimp only [vals, Arg.val]
    refine g_fieldGet0 hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hvns])]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCv hmObj ?_
    apply wp_call_of_spec; apply hCvOk; dsimp only [vals, Arg.val, lkSfV2CValDepthNoMDataSpec]
    exact ⟨st, roots, av.toConstantVal, R, hrtNe, hcvR, hm0, fun rc m' hrc hok hm' =>
      hQ rc m' hrc (fun h1 => ⟨hmdPos, hok h1⟩) hm'⟩
  | defnDecl dv =>
    rcases hdLive with ⟨vp, hCd, cvp, valp, _, _, hCv, hcvR, hvalR, _, _⟩
    obtain ⟨_, hdns⟩ := g_isScalar_of_liveCtor hCd
    obtain ⟨hvne, hvns⟩ := g_isScalar_of_liveCtor hCv
    have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
    obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdns])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hDv; dsimp only [vals, Arg.val]
    refine g_fieldGet0 hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hvns])]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCv hmObj ?_
    apply wp_call_of_spec; apply hCvOk; dsimp only [vals, Arg.val, lkSfV2CValDepthNoMDataSpec]
    refine ⟨st, roots, dv.toConstantVal, R, hrtNe, hcvR, hm0, fun r1 m1 hr1 hok1 hm1 => ?_⟩
    rcases hr1 with rfl | rfl | rfl
    · c0_hsteps; exact hQ 0#32 m1 (Or.inl rfl) (fun h => by cases h) hm1
    · obtain ⟨mObj1, Robj1, hRo1, hmObj1⟩ := hObjAt m1 hm1
      c0_hsteps
      apply wp_call_of_spec; apply hDefV; dsimp only [vals, Arg.val]
      refine g_fieldGet1 hRo1 hCv hmObj1 ?_; c0_hsteps
      apply wp_call_of_spec; apply hExprOk
      dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataSpec]; rw [ite_eq_right hrtNe]
      exact ⟨st, roots, dv.value, R, hvalR, hm1, fun r2 m2 hr2 hok2 hm2 =>
        hQ r2 m2 hr2 (fun h1 => ⟨hmdPos, hok1 rfl, hok2 h1⟩) hm2⟩
    · c0_hsteps; exact hQ 2#32 m1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hm1
  | thmDecl tv =>
    rcases hdLive with ⟨vp, hCd, cvp, valp, _, hCv, hcvR, hvalR, _⟩
    obtain ⟨_, hdns⟩ := g_isScalar_of_liveCtor hCd
    obtain ⟨hvne, hvns⟩ := g_isScalar_of_liveCtor hCv
    have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
    obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdns])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hDv; dsimp only [vals, Arg.val]
    refine g_fieldGet0 hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hvns])]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCv hmObj ?_
    apply wp_call_of_spec; apply hCvOk; dsimp only [vals, Arg.val, lkSfV2CValDepthNoMDataSpec]
    refine ⟨st, roots, tv.toConstantVal, R, hrtNe, hcvR, hm0, fun r1 m1 hr1 hok1 hm1 => ?_⟩
    rcases hr1 with rfl | rfl | rfl
    · c0_hsteps; exact hQ 0#32 m1 (Or.inl rfl) (fun h => by cases h) hm1
    · obtain ⟨mObj1, Robj1, hRo1, hmObj1⟩ := hObjAt m1 hm1
      c0_hsteps
      apply wp_call_of_spec; apply hThmV; dsimp only [vals, Arg.val]
      refine g_fieldGet1 hRo1 hCv hmObj1 ?_; c0_hsteps
      apply wp_call_of_spec; apply hExprOk
      dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataSpec]; rw [ite_eq_right hrtNe]
      exact ⟨st, roots, tv.value, R, hvalR, hm1, fun r2 m2 hr2 hok2 hm2 =>
        hQ r2 m2 hr2 (fun h1 => ⟨hmdPos, hok1 rfl, hok2 h1⟩) hm2⟩
    · c0_hsteps; exact hQ 2#32 m1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hm1
  | opaqueDecl ov =>
    rcases hdLive with ⟨vp, hCd, cvp, valp, _, hCv, hcvR, hvalR, _⟩
    obtain ⟨_, hdns⟩ := g_isScalar_of_liveCtor hCd
    obtain ⟨hvne, hvns⟩ := g_isScalar_of_liveCtor hCv
    have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
    obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdns])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hDv; dsimp only [vals, Arg.val]
    refine g_fieldGet0 hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hvns])]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCv hmObj ?_
    apply wp_call_of_spec; apply hCvOk; dsimp only [vals, Arg.val, lkSfV2CValDepthNoMDataSpec]
    refine ⟨st, roots, ov.toConstantVal, R, hrtNe, hcvR, hm0, fun r1 m1 hr1 hok1 hm1 => ?_⟩
    rcases hr1 with rfl | rfl | rfl
    · c0_hsteps; exact hQ 0#32 m1 (Or.inl rfl) (fun h => by cases h) hm1
    · obtain ⟨mObj1, Robj1, hRo1, hmObj1⟩ := hObjAt m1 hm1
      c0_hsteps
      apply wp_call_of_spec; apply hOpqV; dsimp only [vals, Arg.val]
      refine g_fieldGet1 hRo1 hCv hmObj1 ?_; c0_hsteps
      apply wp_call_of_spec; apply hExprOk
      dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataSpec]; rw [ite_eq_right hrtNe]
      exact ⟨st, roots, ov.value, R, hvalR, hm1, fun r2 m2 hr2 hok2 hm2 =>
        hQ r2 m2 hr2 (fun h1 => ⟨hmdPos, hok1 rfl, hok2 h1⟩) hm2⟩
    · c0_hsteps; exact hQ 2#32 m1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hm1
  | mutualDefnDecl vs =>
    clear hThmV hOpqV hIndLp hIndTs hItNm hItTy hItCs hCdNm hCdTy hNmOk
    rcases hdLive with ⟨vsp, hCd, hvsR⟩
    obtain ⟨_, hdns⟩ := g_isScalar_of_liveCtor hCd
    have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
    obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdns])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hDv; dsimp only [vals, Arg.val]
    refine g_fieldGet0 hRo hCd hmObj ?_; c0_hsteps
    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkDefinitionVal)
      (fun s => (s.1, ())) (fun s => s.2.length)
      (fun s => LkListRealizes st.1 LkPersistMap.empty
          (LkDefinitionVal.Realizes st.1 LkPersistMap.empty) s.2 s.1 ∧
        ((∀ v ∈ s.2, LkCValGuardOk maxD.toNat v.toConstantVal ∧
            LkExprGuardOk maxD.toNat 0 v.value) →
          ∀ v ∈ vs, LkCValGuardOk maxD.toNat v.toConstantVal ∧
            LkExprGuardOk maxD.toNat 0 v.value))
      (fun _ => lkDecodeModel.inv rt st roots ⋆ R) emp
      (fun _L hL => hL (vsp, vs) m ⟨hvsR, fun h => h⟩ (by rw [sep_emp]; exact hm0))
      fun _L ⟨curP, curVs⟩ mCur ⟨hcurL, hcontL⟩ hmCur ih => ?_
    rw [sep_emp] at hmCur; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    cases curVs with
    | nil =>
      rw [LkListRealizes] at hcurL; subst hcurL; clear ih
      rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]; c0_hsteps
      exact hQ 1#32 mCur (Or.inr (Or.inl rfl))
        (fun _ => ⟨hmdPos, hcontL fun _ h => by cases h⟩) hmCur
    | cons v vs' =>
      rcases hcurL with ⟨vp, vsp', hCL, hvR, hvsR'⟩
      rcases hvR with ⟨cvp, valp, _, _, hCv, hcvR, hvalR, _, _⟩
      obtain ⟨hLne, hLns⟩ := g_isScalar_of_liveCtor hCL
      obtain ⟨hvne, hvns⟩ := g_isScalar_of_liveCtor hCv
      obtain ⟨mObjC, RobjC, hRoC, hmObjC⟩ := hObjAt mCur hmCur
      rw [ite_eq_right (by simp [hLns])]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRoC hCL hmObjC ?_; c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hvns])]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRoC hCv hmObjC ?_
      apply wp_call_of_spec; apply hCvOk; dsimp only [vals, Arg.val, lkSfV2CValDepthNoMDataSpec]
      refine ⟨st, roots, v.toConstantVal, R, hrtNe, hcvR, hmCur, fun r1 m1 hr1 hok1 hm1 => ?_⟩
      rcases hr1 with rfl | rfl | rfl
      · clear ih; c0_hsteps; exact hQ 0#32 m1 (Or.inl rfl) (fun h => by cases h) hm1
      · obtain ⟨mObj1, Robj1, hRo1, hmObj1⟩ := hObjAt m1 hm1
        c0_hsteps; apply wp_call_of_spec; apply hDefV; dsimp only [vals, Arg.val]
        refine g_fieldGet1 hRo1 hCv hmObj1 ?_
        apply wp_call_of_spec; apply hExprOk
        dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataSpec]; rw [ite_eq_right hrtNe]
        refine ⟨st, roots, v.value, R, hvalR, hm1, fun r2 m2 hr2 hok2 hm2 => ?_⟩
        rcases hr2 with rfl | rfl | rfl
        · clear ih; c0_hsteps; exact hQ 0#32 m2 (Or.inl rfl) (fun h => by cases h) hm2
        · obtain ⟨mObj2, Robj2, hRo2, hmObj2⟩ := hObjAt m2 hm2
          c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get1 hRo2 hCL hmObj2 ?_; c0_hsteps
          refine ih (vsp', vs') m2 (by simp)
            ⟨hvsR', fun htl x hx => hcontL (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨hok1 rfl, hok2 rfl⟩
              · exact htl y hy') x hx⟩ (by rw [sep_emp]; exact hm2)
        · clear ih; c0_hsteps; exact hQ 2#32 m2 (Or.inr (Or.inr rfl)) (fun h => by cases h) hm2
      · clear ih; c0_hsteps; exact hQ 2#32 m1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hm1
  | inductDecl lps np tys isU =>
    exact lk_sf_v2_decl_depth_induct_wp Γ hSc hGet hDk hIndLp hIndTs hItNm hItTy hItCs hCdNm hCdTy
      hNmOk hExprOk hrtNe hdNe hmdNe hdLive hm0 hQ

private theorem sfCanonΓL1_xFree_g (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _

attribute [local irreducible] sfCanonΓL1

/-! ## 3. Layer-1 Accessor Lifts & Compiled `foldFnEnv` Lifts for All 4 Guard Functions -/

private theorem g_sub_filter (p : Fn → Bool) {xs ys : List Fn} (h : ys.filter p = xs) :
    List.Sublist xs ys := h ▸ List.filter_sublist

private theorem g_mem_of_get {α : Type _} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : x ∈ xs := by
  have ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp h
  exact heq ▸ List.getElem_mem hi

private theorem g_declCinfo_sub_rtCoreEnv {f : Fn} (h : f ∈ lkDeclCInfo_fns) :
    List.Sublist ([lk_ctor_get] ++ [f]) lkSfRtCoreEnv_fns := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    g_sub_filter (·.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_ctor_get] lkCoreFullMod.fns := by
    have h1 := FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h1
  have hD : List.Sublist [f] lkDecl_fns :=
    (List.singleton_sublist.mpr h).trans
      (List.sublist_append_right (lkDeclHints_fns ++ lkDeclVals_fns) lkDeclCInfo_fns)
  simpa only [List.append_nil] using std3Clean_sub_l1 hCore hD (List.nil_sublist _)

theorem sfCanonΓL1_has_is_scalar (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_is_scalar" lkIsScalarSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_is_scalar) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [Runtime.Cert.lkRuntimeCertSpecs, Runtime.Cert.lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_decl_is_unsafe_induct (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get_uint8] lkObj_fns :=
    g_sub_filter (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get_uint8") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get_uint8] lkCoreFullMod.fns := by
    have h1 := FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h1
  have hD : List.Sublist [lk_decl_is_unsafe_induct] lkDecl_fns :=
    (List.singleton_sublist.mpr (g_mem_of_get (i := 41) rfl)).trans
      (List.sublist_append_right (lkDeclHints_fns ++ lkDeclVals_fns) lkDeclCInfo_fns)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get_uint8])
    (f := lk_decl_is_unsafe_induct)
    (by simpa only [List.append_nil] using std3Clean_sub_l1 hCore hD (List.nil_sublist _))
    (by t_kernel_rfl) lk_decl_is_unsafe_induct_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_decl_is_unsafe_induct_wp _
      (sfCanonΓL1_has_obj_tag ro hnd) (sfCanonΓL1_has_ctor_get_u8 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_decl_induct_lparams (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_induct_lparams" (lkFieldGetSpec 0) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_decl_induct_lparams)
    (g_declCinfo_sub_rtCoreEnv (g_mem_of_get (i := 44) rfl))
    (by t_kernel_rfl) lk_decl_induct_lparams_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_decl_induct_lparams_wp _ (sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_decl_induct_types (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_induct_types" (lkFieldGetSpec 2) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_decl_induct_types)
    (g_declCinfo_sub_rtCoreEnv (g_mem_of_get (i := 46) rfl))
    (by t_kernel_rfl) lk_decl_induct_types_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_decl_induct_types_wp _ (sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_indtype_name (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_name" (lkFieldGetSpec 0) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_indtype_name)
    (g_declCinfo_sub_rtCoreEnv (g_mem_of_get (i := 47) rfl))
    (by t_kernel_rfl) lk_indtype_name_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_name_wp _ (sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_indtype_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_type" (lkFieldGetSpec 1) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_indtype_type)
    (g_declCinfo_sub_rtCoreEnv (g_mem_of_get (i := 48) rfl))
    (by t_kernel_rfl) lk_indtype_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_type_wp _ (sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_indtype_ctors (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_ctors" (lkFieldGetSpec 2) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_indtype_ctors)
    (g_declCinfo_sub_rtCoreEnv (g_mem_of_get (i := 49) rfl))
    (by t_kernel_rfl) lk_indtype_ctors_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_ctors_wp _ (sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_ctor_decl_name (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_decl_name" (lkFieldGetSpec 0) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_ctor_decl_name)
    (g_declCinfo_sub_rtCoreEnv (g_mem_of_get (i := 55) rfl))
    (by t_kernel_rfl) lk_ctor_decl_name_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ctor_decl_name_wp _ (sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_ctor_decl_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_decl_type" (lkFieldGetSpec 1) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_ctor_decl_type)
    (g_declCinfo_sub_rtCoreEnv (g_mem_of_get (i := 56) rfl))
    (by t_kernel_rfl) lk_ctor_decl_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ctor_decl_type_wp _ (sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

/-- Compiled semantic environment for all `4` V2 guard functions layered over `sfCanonΓL1`. -/
@[expose] def sfV2GuardEnv (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) lkSfV2GuardSrc_fns

private theorem g_lift_L1 {ro : RoState} {Ψ : CodeSpecEnv} {fs : List Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hg : (sfCanonΓL1 lkSfRtLiveMod ro).Has g S) (hnin : g ∉ fs.map Fn.name) :
    (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) fs).Has g S :=
  fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem hnin]
    exact sfCanonΓL1_xFree_g ro _ _ _ _ _ _ X _ (hg xs m Q X hs)

theorem sfV2GuardEnv_has_all (ro : RoState) (Ψ : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfV2GuardEnv ro Ψ).Has "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkSpec ∧
    (sfV2GuardEnv ro Ψ).Has "lk_sf_v2_expr_depth_no_mdata" lkSfV2ExprDepthNoMDataSpec ∧
    (sfV2GuardEnv ro Ψ).Has "lk_sf_v2_cval_depth_no_mdata" lkSfV2CValDepthNoMDataSpec ∧
    (sfV2GuardEnv ro Ψ).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec := by
  have hL1 := sfCanonΓL1_xFree_g ro
  have hGeq : lkSfV2GuardSrc_fns = [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata,
      lk_sf_v2_cval_depth_no_mdata, lk_sf_v2_decl_depth_no_mdata] := rfl
  have h1 : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro)
      [lk_sf_v2_name_depth_ok]).Has "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := []) (f := lk_sf_v2_name_depth_ok) (post := [])
      hL1 (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd
        (lk_sf_v2_name_depth_ok_wp _
          (g_lift_L1 (fs := []) (sfCanonΓL1_has_is_scalar ro hnd) (by decide))
          (g_lift_L1 (fs := []) (sfCanonΓL1_has_obj_tag ro hnd) (by decide))
          (g_lift_L1 (fs := []) (sfCanonΓL1_has_ctor_get ro hnd) (by decide)) xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  have h2 : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro)
      [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata]).Has
      "lk_sf_v2_expr_depth_no_mdata" lkSfV2ExprDepthNoMDataSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := [lk_sf_v2_name_depth_ok])
      (f := lk_sf_v2_expr_depth_no_mdata) (post := []) hL1 (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd
        (lk_sf_v2_expr_depth_no_mdata_wp _
          (g_lift_L1 (sfCanonΓL1_has_is_scalar ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_mheap_malloc ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_mheap_free ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_obj_tag ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_ctor_get ro hnd) (by decide))
          h1 xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  have h3 : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro)
      [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata,
       lk_sf_v2_cval_depth_no_mdata]).Has
      "lk_sf_v2_cval_depth_no_mdata" lkSfV2CValDepthNoMDataSpec :=
    foldFnEnv_has_of_wpRoInd_split
      (pre := [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata])
      (f := lk_sf_v2_cval_depth_no_mdata) (post := []) hL1 (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd
        (lk_sf_v2_cval_depth_no_mdata_wp _
          (g_lift_L1 (sfCanonΓL1_has_is_scalar ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_ctor_get ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_cval_name ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_cval_lparams ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_cval_type ro hnd) (by decide))
          (fun xs m Q X hs => by
            rw [show [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata] =
              [lk_sf_v2_name_depth_ok] ++ [lk_sf_v2_expr_depth_no_mdata] from rfl,
              foldFnEnv_append ro Ψ hL1, foldFnEnv_eq_of_not_mem (by decide)]
            exact h1 xs m Q _ hs)
          h2 xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  have h4 : (sfV2GuardEnv ro Ψ).Has "lk_sf_v2_decl_depth_no_mdata"
      lkSfV2DeclDepthNoMDataSpec := by
    unfold sfV2GuardEnv; rw [hGeq]
    exact foldFnEnv_has_of_wpRoInd_split
      (pre := [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata,
        lk_sf_v2_cval_depth_no_mdata]) (f := lk_sf_v2_decl_depth_no_mdata) (post := [])
      hL1 (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd
        (lk_sf_v2_decl_depth_no_mdata_wp _
          (g_lift_L1 (sfCanonΓL1_has_is_scalar ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_ctor_get ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_decl_kind ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_decl_val ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_defn_val_value ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_thm_val_value ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_opaque_val_value ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_decl_induct_lparams ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_decl_induct_types ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_indtype_name ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_indtype_type ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_indtype_ctors ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_ctor_decl_name ro hnd) (by decide))
          (g_lift_L1 (sfCanonΓL1_has_ctor_decl_type ro hnd) (by decide))
          (fun xs m Q X hs => by
            rw [show [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata,
                lk_sf_v2_cval_depth_no_mdata] =
              [lk_sf_v2_name_depth_ok] ++ [lk_sf_v2_expr_depth_no_mdata,
                lk_sf_v2_cval_depth_no_mdata] from rfl,
              foldFnEnv_append ro Ψ hL1, foldFnEnv_eq_of_not_mem (by decide)]
            exact h1 xs m Q _ hs)
          (fun xs m Q X hs => by
            rw [show [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata,
                lk_sf_v2_cval_depth_no_mdata] =
              [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata] ++
                [lk_sf_v2_cval_depth_no_mdata] from rfl,
              foldFnEnv_append ro Ψ hL1, foldFnEnv_eq_of_not_mem (by decide)]
            exact h2 xs m Q _ hs)
          h3 xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  refine ⟨?_, ?_, ?_, h4⟩
  · intro xs m Q X hs; unfold sfV2GuardEnv
    rw [show lkSfV2GuardSrc_fns = [lk_sf_v2_name_depth_ok] ++
        [lk_sf_v2_expr_depth_no_mdata, lk_sf_v2_cval_depth_no_mdata,
         lk_sf_v2_decl_depth_no_mdata] from rfl,
      foldFnEnv_append ro Ψ hL1, foldFnEnv_eq_of_not_mem (by decide)]
    exact h1 xs m Q _ hs
  · intro xs m Q X hs; unfold sfV2GuardEnv
    rw [show lkSfV2GuardSrc_fns = [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata] ++
        [lk_sf_v2_cval_depth_no_mdata, lk_sf_v2_decl_depth_no_mdata] from rfl,
      foldFnEnv_append ro Ψ hL1, foldFnEnv_eq_of_not_mem (by decide)]
    exact h2 xs m Q _ hs
  · intro xs m Q X hs; unfold sfV2GuardEnv
    rw [show lkSfV2GuardSrc_fns = [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata,
        lk_sf_v2_cval_depth_no_mdata] ++ [lk_sf_v2_decl_depth_no_mdata] from rfl,
      foldFnEnv_append ro Ψ hL1, foldFnEnv_eq_of_not_mem (by decide)]
    exact h3 xs m Q _ hs

end

/-! ## 4. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 LkExprGuardOk
#assert_std3 lkExprTreeSize
#assert_std3 lkExprTreeDepth
#assert_std3 lkNameToRo_depth_eq
#assert_std3 lkExprGuardOk_mdata_zero
#assert_std3 lkExprGuardOk_empty_mdata
#assert_std3 lkExprGuardOk_treeDepth_le
#assert_std3 lkExprGuardOk_ro_consts_depth
#assert_std3 lkExprGuardOk_ro_names_depth
#assert_std3 LkCValGuardOk
#assert_std3 LkDeclGuardOk
#assert_std3 lkDeclAllExprs
#assert_std3 lkDeclGuardOk_all_exprs
#assert_std3 lkSfV2NameDepthOkSpec
#assert_std3 lkSfV2NameDepthOkSpec_mono
#assert_std3 lk_sf_v2_name_depth_ok_wp
#assert_std3 lkSfV2ExprDepthNoMDataSpec
#assert_std3 lkSfV2ExprDepthNoMDataSpec_mono
#assert_std3 lk_sf_v2_expr_depth_no_mdata_wp
#assert_std3 lkSfV2CValDepthNoMDataSpec
#assert_std3 lkSfV2CValDepthNoMDataSpec_mono
#assert_std3 lk_sf_v2_cval_depth_no_mdata_wp
#assert_std3 lkSfV2DeclDepthNoMDataSpec
#assert_std3 lkSfV2DeclDepthNoMDataSpec_mono
#assert_std3 lk_sf_v2_decl_depth_no_mdata_wp
#assert_std3 sfCanonΓL1_has_is_scalar
#assert_std3 sfCanonΓL1_has_decl_is_unsafe_induct
#assert_std3 sfCanonΓL1_has_decl_induct_lparams
#assert_std3 sfCanonΓL1_has_decl_induct_types
#assert_std3 sfCanonΓL1_has_indtype_name
#assert_std3 sfCanonΓL1_has_indtype_type
#assert_std3 sfCanonΓL1_has_indtype_ctors
#assert_std3 sfCanonΓL1_has_ctor_decl_name
#assert_std3 sfCanonΓL1_has_ctor_decl_type
#assert_std3 sfV2GuardEnv
#assert_std3 sfV2GuardEnv_has_all

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpBase
