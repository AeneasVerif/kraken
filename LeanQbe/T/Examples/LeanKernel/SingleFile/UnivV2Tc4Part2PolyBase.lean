/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Inclusive-MPZ Polymorphic `instantiate_lparams` Base
(`SingleFile/UnivV2Tc4Part2PolyBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new `structure`/`inductive`/`class`**):

Provides inclusive-MPZ (`LkAlgHeapInvLe` + `LkHeapPin`) primitives for exact semantic
`lk_level_lookup_param`, `lk_level_mk_succ`, `lk_list_cons`, `lk_expr_mk_sort`,
`lk_expr_mk_const`, `lk_expr_has_level_param`, and `LkExprNatsBound` preservation across
`LkLevel.substParams` / `LkExpr.instantiateLParamsPure`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Level Core.Expr Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsExpr
open Core.ProofsCoreAlgName (lkNameEqSpec)
open Core.ProofsCoreAlgCommon
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_level_data lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (liveCtor_field_cell64)
open UnivTcCicEnvWpCtors
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_unpack_mh)
open UnivTcCicEnvWpFreshRc (lkTwoZoneExt_liveName_to_hashAt lkTwoZoneExt_liveLevelList_to_memAt
  lkExprConstData_eq_data)
open UnivAddDeclCoreWpQuotBuild (lkLevelSuccData_eq lkExprSortData_eq)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root heapReach_of_heapLeOn LiveFootprint
  liveFootprint_reach)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH LiveLevelsIn liveLevelsIn_mono_on)
open UnivAlgExprWpBase (LkPinBase LkHeapPin lkHeapPin_insert_fresh rcAddList)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeCoreOps (lkAlgLe_insert_fresh_steal)
open UnivMpzBoundLePin (lkAlgLe_dec_pin)
open UnivMpzBoundLeNats (LkNameNatsBound LkLevelNatsBound LkExprNatsBound lkTwoZoneExt_name_eq_le
  lkLevelNatsBound_mkMax lkLevelNatsBound_mkIMax)
open UnivPolyInstStrictBase (lkLookupParam_mem_p)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2PolyBase leaked arch imports: {arch.toList}"

private theorem pb_sameRegionsGeom_refl (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem pb_liveLevelIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero => rw [hu]; exact Or.inr (Or.inl (by decide))
  | succ _ =>
    rcases hu with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | max _ _ =>
    rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | imax _ _ =>
    rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | param _ =>
    rcases hu with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | mvar _ =>
    rcases hu with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem pb_liveNameIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem pb_liveLevelsIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (h : LiveLevelsIn H p us) : LkLiveObjAtH H p := by
  cases us with
  | nil => rw [h]; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem pb_ctor_obj_wf {tag nObj nSc cap : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (htag : tag ≤ lkMaxCtorTag) (hno : objs.length = nObj) (hnol : nObj ≤ lkMaxCtorNumObjs)
    (hsc : sc.length = nSc) (hraw : 8 + nObj * 8 + nSc ≤ lkCtorAlignedSize nObj nSc)
    (hcsLt : lkCtorAlignedSize nObj nSc < 65536) (hcap : lkCtorAlignedSize nObj nSc ≤ cap)
    (hcapLe : cap ≤ 2 ^ 64) :
    let eo : LkHeapObj := { hdr := lkMkCtorHdr tag nObj nSc, cap := cap, pay := .ctor objs sc }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧ eo.hdr.rc = 1#32 ∧ eo.hdr.rc ≠ 0#32 ∧
      eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = nObj := by
  have htagLt : tag < 256 := by unfold lkMaxCtorTag at htag; omega
  have hnoLt : nObj < 256 := by unfold lkMaxCtorNumObjs at hnol; omega
  have hTagEq : (lkMkCtorHdr tag nObj nSc).tag.toNat = tag := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htagLt]
  have hOthEq : (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnoLt]
  have hCsEq : (lkMkCtorHdr tag nObj nSc).csSz.toNat = lkCtorAlignedSize nObj nSc := by
    simp [lkMkCtorHdr, hcsLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcsLt]
  dsimp only
  refine ⟨⟨by rw [hTagEq]; exact htag, by rw [hOthEq, hno], by omega, by omega, hcapLe⟩,
    fun os1 sc1 hp => by cases hp; rw [hCsEq, hno, hsc]; exact ⟨hraw, hcap⟩,
    rfl, show (1#32 : BitVec 32) ≠ 0#32 by decide, hTagEq, hOthEq⟩

private theorem pb_pay_ctor1_u64 (p a v : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a] (scalarToBytes i64 v)) =
      ((cell64 (p + 8#64) a ⋆ emp) ⋆ cell64 (p + 16#64) v ⋆ region (p + 24#64) (cap - 24)) := by
  simp only [LkObjPayload.atPtr, array64_cons, array64_nil, List.length_cons, List.length_nil,
    scalarToBytes_length, show i64.bytes = 8 from rfl]
  rfl

private theorem pb_pay_ctor2_0 (p a b : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] []) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆ emp)) ⋆ emp ⋆
        region (p + 24#64) (cap - 24)) := by
  simp only [LkObjPayload.atPtr, array64_cons, array64_nil, List.length_cons, List.length_nil,
    bytes_nil]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]

private theorem pb_pay_ctor2_u64 (p a b v : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] (scalarToBytes i64 v)) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆ emp)) ⋆
        cell64 (p + 24#64) v ⋆ region (p + 32#64) (cap - 32)) := by
  simp only [LkObjPayload.atPtr, array64_cons, array64_nil, List.length_cons, List.length_nil,
    scalarToBytes_length, show i64.bytes = 8 from rfl]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]; rfl

private theorem pb_ctor_tag_len_of_liveExpr {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {e : LkExpr} (h : LiveExprIn (H.insert p eo) p e) :
    eo.hdr.tag.toNat = (lkExprTag e).toNat ∧
    ∃ objs sc, eo.pay = .ctor objs sc ∧ 0 < sc.length := by
  have getC : ∀ {t os sc}, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t os sc →
      eo.hdr.tag.toNat = t ∧ eo.pay = .ctor os sc := fun ⟨_, _, h3⟩ => by
    rcases h3 with ⟨o, ho, ht, _, hp⟩ | ⟨_, hp0, _⟩
    · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho; exact ⟨ht, hp⟩
    · cases hp0
  cases e with
  | bvar _ => rcases h with ⟨_, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _, hp,
    by rw [scalarToBytes_length]; decide⟩
  | fvar _ => rcases h with ⟨_, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _, hp,
    by rw [scalarToBytes_length]; decide⟩
  | mvar _ => rcases h with ⟨_, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _, hp,
    by rw [scalarToBytes_length]; decide⟩
  | sort _ => rcases h with ⟨_, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _, hp,
    by rw [scalarToBytes_length]; decide⟩
  | const _ _ => rcases h with ⟨_, _, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _, hp,
    by rw [scalarToBytes_length]; decide⟩
  | app _ _ => rcases h with ⟨_, _, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _, hp,
    by rw [scalarToBytes_length]; decide⟩
  | lam _ _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _, hp,
    by simp⟩
  | forallE _ _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _,
    hp, by simp⟩
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _,
    _, hp, by simp⟩
  | lit _ => rcases h with ⟨_, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _, hp,
    by rw [scalarToBytes_length]; decide⟩
  | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _, hp,
    by rw [scalarToBytes_length]; decide⟩
  | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; obtain ⟨ht, hp⟩ := getC hc; exact ⟨ht, _, _, hp,
    by rw [scalarToBytes_length]; decide⟩

public section

/-! ## 1. `LkLevelNatsBound` & `LkExprNatsBound` Under Universe Instantiation -/

theorem lkLevelNatsBound_substParams {lps : List LkName} {lvs : List LkLevel}
    (hlv : ∀ v ∈ lvs, LkLevelNatsBound v) :
    ∀ {u : LkLevel}, LkLevelNatsBound u → LkLevelNatsBound (u.substParams lps lvs) := by
  intro u; induction u with
  | zero => intro _; unfold LkLevel.substParams; split <;> trivial
  | succ a ih =>
    intro h; unfold LkLevel.substParams; split
    · exact h
    · exact ih h
  | max a b iha ihb =>
    intro ⟨ha, hb⟩; unfold LkLevel.substParams; split
    · exact ⟨ha, hb⟩
    · exact lkLevelNatsBound_mkMax (iha ha) (ihb hb)
  | imax a b iha ihb =>
    intro ⟨ha, hb⟩; unfold LkLevel.substParams; split
    · exact ⟨ha, hb⟩
    · exact lkLevelNatsBound_mkIMax (iha ha) (ihb hb)
  | param nm =>
    intro h; unfold LkLevel.substParams; split
    · exact h
    · dsimp only; cases hlk : lkLookupParam lps lvs nm with
      | none => exact h
      | some v => exact hlv v (lkLookupParam_mem_p hlk)
  | mvar _ => intro h; unfold LkLevel.substParams; split <;> exact h

theorem lkExprNatsBound_instantiateLParamsPure {lps : List LkName} {lvs : List LkLevel}
    (hlv : ∀ v ∈ lvs, LkLevelNatsBound v) :
    ∀ {e : LkExpr}, LkExprNatsBound e → LkExprNatsBound (e.instantiateLParamsPure lps lvs) := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | lit _ =>
    intro h; unfold LkExpr.instantiateLParamsPure; split <;> exact h
  | sort u =>
    intro h; unfold LkExpr.instantiateLParamsPure; split
    · exact h
    · exact lkLevelNatsBound_substParams hlv h
  | const nm us =>
    intro ⟨hnm, hus⟩; unfold LkExpr.instantiateLParamsPure; split
    · exact ⟨hnm, hus⟩
    · exact ⟨hnm, fun w hw => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact lkLevelNatsBound_substParams hlv (hus u hu)⟩
  | app f a ihf iha =>
    intro ⟨hf, ha⟩; unfold LkExpr.instantiateLParamsPure; split
    · exact ⟨hf, ha⟩
    · exact ⟨ihf hf, iha ha⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro ⟨hnm, ht, hb⟩; unfold LkExpr.instantiateLParamsPure; split
    · exact ⟨hnm, ht, hb⟩
    · exact ⟨hnm, iht ht, ihb hb⟩
  | letE _ t v b _ iht ihv ihb =>
    intro ⟨hnm, ht, hv, hb⟩; unfold LkExpr.instantiateLParamsPure; split
    · exact ⟨hnm, ht, hv, hb⟩
    · exact ⟨hnm, iht ht, ihv hv, ihb hb⟩
  | mdata _ ch ih =>
    intro h; unfold LkExpr.instantiateLParamsPure; split
    · exact h
    · exact ih h
  | proj _ _ ch ih =>
    intro ⟨h1, h2, h3⟩; unfold LkExpr.instantiateLParamsPure; split
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, ih h3⟩

/-! ## 2. Inclusive-MPZ `lk_level_lookup_param` Exact-Result Spec & WP -/

/-- Inclusive-MPZ exact-result WP spec for `lk_level_lookup_param(pool, ps, vs, target)`! -/
@[expose] def lkLevelLookupParamPinLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_pool, ps, vs, target, ()) m Q _ =>
    ∃ (rt : BitVec 64) (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (F : Mem 64 → Prop) (lps : List LkName) (lvs : List LkLevel) (tn : LkName),
      LkAlgHeapInvLe M H R ∧
      LiveLpsIn H ps lps ∧ LiveLevelsIn H vs lvs ∧ LiveNameIn H target tn ∧
      (∀ nm ∈ lps, LkNameNatsBound nm) ∧ LkNameNatsBound tn ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      match lkLookupParam lps lvs tn with
      | none => Q (0#64, ()) m
      | some v => ∀ vp, vp ≠ 0#64 → LiveLevelIn H vp v → Q (vp, ()) m

theorem lkLevelLookupParamPinLeSpec_xfree : lkLevelLookupParamPinLeSpec.XFree := by xfree

theorem lk_level_lookup_param_pin_le_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkLevelLookupParamPinLeSpec xs m Q X →
      Func.wp Γ lk_level_lookup_param.body xs m Q X := by
  dsimp [lk_level_lookup_param]
  rintro ⟨pool, ps0, vs0, target, ⟨⟩⟩ m Q X
    ⟨rt, M, H, R, ext, F, lps0, lvs0, tn, hSt, hps0, hvs0, htn, hlpsNb0, htnNb, hm, hQ0⟩
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  unfold Func.wp lk_level_lookup_param_body
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkName × List LkLevel)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s =>
      LiveLpsIn H s.1 s.2.2.1 ∧ LiveLevelsIn H s.2.1 s.2.2.2 ∧
      (∀ nm ∈ s.2.2.1, LkNameNatsBound nm) ∧
      lkLookupParam s.2.2.1 s.2.2.2 tn = lkLookupParam lps0 lvs0 tn)
    (fun _ => Eq m) emp
    (fun _L hL => hL (ps0, vs0, lps0, lvs0) m ⟨hps0, hvs0, hlpsNb0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨ps, vs, lps, lvs⟩ m1 ⟨hps, hvs, hlpsNb, hlk⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hps hvs hlpsNb hlk ⊢
  cases lps with
  | nil =>
    dsimp only [LiveLpsIn, LkListRealizes] at hps; subst hps
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    simp only [lkLookupParam] at hlk; rw [← hlk] at hQ0; dsimp only at hQ0; clear ih
    sym => fsteps
  | cons p lps' =>
    rcases hps with ⟨pp, ps', hcP, hp, hps'⟩
    have handP : (ps &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq ps).mp hcP.2.1
    cases lvs with
    | nil =>
      dsimp only [LiveLevelsIn, LkListRealizes] at hvs; subst hvs
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      simp only [lkLookupParam] at hlk; rw [← hlk] at hQ0; dsimp only at hQ0; clear ih
      sym => fsteps
    | cons v lvs' =>
      rcases hvs with ⟨vp, vs', hcV, hv, hvs'⟩
      have handV : (vs &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq vs).mp hcV.2.1
      obtain ⟨FP0, hFP0⟩ := liveCtor_field_cell64 hinv hcP (i := 0) (by simp)
      obtain ⟨FP1, hFP1⟩ := liveCtor_field_cell64 hinv hcP (i := 1) (by simp)
      obtain ⟨FV0, hFV0⟩ := liveCtor_field_cell64 hinv hcV (i := 0) (by simp)
      obtain ⟨FV1, hFV1⟩ := liveCtor_field_cell64 hinv hcV (i := 1) (by simp)
      have hvpNe0 : vp ≠ 0#64 := by
        cases v with
        | zero => rw [hv]; decide
        | succ _ => rcases hv with ⟨_, hc, _⟩; exact hc.1
        | max _ _ => rcases hv with ⟨_, _, hc, _⟩; exact hc.1
        | imax _ _ => rcases hv with ⟨_, _, hc, _⟩; exact hc.1
        | param _ => rcases hv with ⟨_, hc, _⟩; exact hc.1
        | mvar _ => rcases hv with ⟨_, hc, _⟩; exact hc.1
      have hpNb : LkNameNatsBound p := hlpsNb p List.mem_cons_self
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨pp, FP0, by rw [show ps + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) =
          ps + BitVec.ofNat 64 (8 + 0 * 8) by rw [BitVec.add_assoc]; rfl]; exact hFP0, ?_⟩
        apply wp_call_of_spec; apply hNEq; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_name_eq_le hSt.1 hSt.2.2.2.2.1 hm hp htn hpNb htnNb ?_
        cases hpeq : (p == tn) with
        | true =>
          simp only [↓reduceIte]
          have hlk' : lkLookupParam lps0 lvs0 tn = some v := by
            rw [← hlk]; simp [lkLookupParam, hpeq]
          rw [hlk'] at hQ0; dsimp only at hQ0
          clear ih; sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨vp, FV0, by rw [show vs + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) =
              vs + BitVec.ofNat 64 (8 + 0 * 8) by rw [BitVec.add_assoc]; rfl]; exact hFV0, ?_⟩
            exact FC.Head.head_wp_ret rfl (hQ0 vp hvpNe0 hv)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hlk' : lkLookupParam lps' lvs' tn = lkLookupParam lps0 lvs0 tn := by
            rw [← hlk]; simp [lkLookupParam, hpeq]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨ps', FP1, by rw [show ps + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
              ps + BitVec.ofNat 64 (8 + 1 * 8) by rw [BitVec.add_assoc]; rfl]; exact hFP1, ?_⟩
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨vs', FV1, by rw [show vs + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
              vs + BitVec.ofNat 64 (8 + 1 * 8) by rw [BitVec.add_assoc]; rfl]; exact hFV1, ?_⟩
            exact ih (ps', vs', lps', lvs') m (by simp)
              ⟨hps', hvs', fun nm hnm => hlpsNb nm (List.mem_cons_of_mem _ hnm), hlk'⟩
              (by rw [sep_emp])

/-! ## 3. Inclusive-MPZ `LkHeapPin` Constructor Wrappers -/

theorem lkAlgLe_level_mk_succ_pin_db {M : Nat} {rt u : BitVec 64} {lu : LkLevel}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H)
    (hRge : ∀ q, R_pin0 q ≤ R q) (hSt : LkAlgHeapInvLe M H (rcAdd1 R u))
    (hu : LiveLevelIn H u lu) (hdb : lu.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ lu) ∧
        (LkLevel.succ lu).DepthBounded) → Q (r, ()) m') :
    lkLevelMkSuccExtSpec (rt, u, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have huAt := lkLiveHeapInv_extract_level_data hinv hu
  refine ⟨lu.data, huAt, ?_⟩
  by_cases hov : lkLevelMaxDepth < lkLvlDataDepth lu.data + 1
  · rw [ite_eq_left hov]
    exact lkAlgLe_dec_pin hFr hPinBase hPin hRge hSt hm fun _ H' m' hPin' hle _ hSt' hm' =>
      hQ 0#64 H' m' hPin' hle (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rw [ite_eq_right hov]
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
    · have hm1TZ := hKeep regs m1 (pb_sameRegionsGeom_refl regs) hm1
      exact lkAlgLe_dec_pin hFr hPinBase hPin hRge hSt hm1TZ fun _ H' m' hPin' hle _ hSt' hm' =>
        hQ 0#64 H' m' hPin' hle (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
    · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
      have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 1 8, cap := cap,
          pay := .ctor [u] (scalarToBytes i64 (LkLevel.succ lu).data) }
      obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
        pb_ctor_obj_wf (tag := 1) (nObj := 1) (nSc := 8) (cap := cap) (objs := [u])
          (sc := scalarToBytes i64 (LkLevel.succ lu).data)
          (by decide) rfl (by decide) (scalarToBytes_length i64 _)
          (by decide) (by decide) h24 hcapLt
      have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
        dsimp only [eo]; rw [pb_pay_ctor1_u64, ← lkLevelSuccData_eq lu]; fperm hm1
      obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
        hnone heoWf rfl hm1Pay
      have hListEq : rcAdd1 R u = rcAddList R [u] := by funext q; simp only [rcAddList, rcAdd1]
      have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
      have hsucc : LiveLevelIn (H.insert p eo) p (.succ lu) :=
        ⟨u, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveLevelIn_mono hle0 hu⟩
      have hdbS : (LkLevel.succ lu).DepthBounded := by
        have hdp := (lkLevel_data_invariant lu hdb).2.2
        dsimp only [LkLevel.DepthBounded, LkLevel.structDepth] at hdb ⊢; omega
      obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
        (fun _ _ _ _ _ hc => by cases hc) heoCs
        (fun c hc => by simp only [LkObjPayload.children, List.mem_singleton] at hc
                        subst hc; exact pb_liveLevelIn_liveObjAt hu)
        (fun e he => by
          obtain ⟨ht, _, _, _, _⟩ := pb_ctor_tag_len_of_liveExpr he
          cases e with
          | fvar _ => exact ⟨Nat.zero_le _, trivial⟩
          | _ => simp [heoTag, lkExprTag] at ht)
      exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
        (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hsucc, hdbS⟩

theorem lkAlgLe_list_cons_lvls_pin {M : Nat} {rt hd tl : BitVec 64} {u : LkLevel}
    {us : List LkLevel} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H)
    (hRge : ∀ q, R_pin0 q ≤ R q) (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R hd) tl))
    (hhd : LiveLevelIn H hd u) (htl : LiveLevelsIn H tl us)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelsIn H' r (u :: us)) → Q (r, ()) m') :
    lkListConsExtSpec (rt, hd, tl, ()) m Q X := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (pb_sameRegionsGeom_refl regs) hm1
    have hSwap : rcAdd1 (rcAdd1 R hd) tl = rcAdd1 (rcAdd1 R tl) hd := by
      funext q; simp only [rcAdd1]; omega
    have hRge1 : ∀ q, R_pin0 q ≤ rcAdd1 R tl q := fun q =>
      Nat.le_trans (hRge q) (by unfold rcAdd1; omega)
    refine lkAlgLe_dec_pin hFr hPinBase hPin hRge1 (hSwap ▸ hSt) hm1TZ
      fun _ H1 m2 hPin1 hle1 _ hSt1 hm2 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin1 hRge hSt1 hm2
      fun _ H2 m3 hPin2 hle2 _ hSt2 hm3 => ?_
    have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have hle2' : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR hle1' (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 hPin2 (hle1'.trans hle2') (by rw [ite_eq_left rfl]; exact hSt2) hm3
      fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj := { hdr := lkMkCtorHdr 1 2 0, cap := cap, pay := .ctor [hd, tl] [] }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      pb_ctor_obj_wf (tag := 1) (nObj := 2) (nSc := 0) (cap := cap) (objs := [hd, tl]) (sc := [])
        (by decide) rfl (by decide) rfl (by decide) (by decide) h24 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pb_pay_ctor2_0]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 R hd) tl = rcAddList R [hd, tl] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hcons : LiveLevelsIn (H.insert p eo) p (u :: us) :=
      ⟨hd, tl, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLevelIn_mono hle0 hhd,
        liveLevelsIn_mono_on hle0.to_on (fun _ _ _ _ => trivial) trivial htl⟩
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by
        simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact pb_liveLevelIn_liveObjAt hhd
        · exact pb_liveLevelsIn_liveObjAt htl)
      (fun e he => by
        obtain ⟨_, _, sc, hpay, hsc⟩ := pb_ctor_tag_len_of_liveExpr he
        cases hpay; simp at hsc)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hcons⟩

theorem lkAlgLe_expr_mk_sort_pin {M : Nat} {rt u : BitVec 64} {lu : LkLevel}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H)
    (hRge : ∀ q, R_pin0 q ≤ R q) (hSt : LkAlgHeapInvLe M H (rcAdd1 R u))
    (hu : LiveLevelIn H u lu) (hdb : lu.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort lu)) → Q (r, ()) m') :
    lkExprMkSortExtSpec (rt, u, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have huAt := lkLiveHeapInv_extract_level_data hinv hu
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨lu.data, regs, live, rm, R0, huAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (pb_sameRegionsGeom_refl regs) hm1
    exact lkAlgLe_dec_pin hFr hPinBase hPin hRge hSt hm1TZ fun _ H' m' hPin' hle _ hSt' hm' =>
      hQ 0#64 H' m' hPin' hle (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 3 1 8, cap := cap,
        pay := .ctor [u] (scalarToBytes i64 (LkExpr.sort lu).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      pb_ctor_obj_wf (tag := 3) (nObj := 1) (nSc := 8) (cap := cap) (objs := [u])
        (sc := scalarToBytes i64 (LkExpr.sort lu).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide) h24 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pb_pay_ctor1_u64, ← lkExprSortData_eq lu]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 R u = rcAddList R [u] := by funext q; simp only [rcAddList, rcAdd1]
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hsort : LiveExprIn (H.insert p eo) p (.sort lu) :=
      ⟨u, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLevelIn_mono hle0 hu, hdb⟩
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by simp only [LkObjPayload.children, List.mem_singleton] at hc
                      subst hc; exact pb_liveLevelIn_liveObjAt hu)
      (fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p; · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hsort; subst heq
        exact ⟨Nat.zero_le _, trivial⟩)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hsort⟩

theorem lkAlgLe_expr_mk_const_pin {M : Nat} {rt nm us : BitVec 64} {nmN : LkName}
    {usL : List LkLevel} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H)
    (hRge : ∀ q, R_pin0 q ≤ R q) (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R nm) us))
    (hnm : LiveNameIn H nm nmN) (hus : LiveLevelsIn H us usL) (hdb : ∀ u ∈ usL, u.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.const nmN usL)) → Q (r, ()) m') :
    lkExprMkConstExtSpec (rt, nm, us, ()) m Q X := by
  have hNAt := lkTwoZoneExt_liveName_to_hashAt hm hnm
  have hUAt := lkTwoZoneExt_liveLevelList_to_memAt hm hSt.2.2.2.2.2.1 hus
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨nmN.hash, usL.map LkLevel.data, regs, live, rm, R0, hNAt, hUAt, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (pb_sameRegionsGeom_refl regs) hm1
    have hSwap : rcAdd1 (rcAdd1 R nm) us = rcAdd1 (rcAdd1 R us) nm := by
      funext q; simp only [rcAdd1]; omega
    have hRge1 : ∀ q, R_pin0 q ≤ rcAdd1 R us q := fun q =>
      Nat.le_trans (hRge q) (by unfold rcAdd1; omega)
    refine lkAlgLe_dec_pin hFr hPinBase hPin hRge1 (hSwap ▸ hSt) hm1TZ
      fun _ H1 m2 hPin1 hle1 _ hSt1 hm2 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin1 hRge hSt1 hm2
      fun _ H2 m3 hPin2 hle2 _ hSt2 hm3 => ?_
    have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have hle2' : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR hle1' (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 hPin2 (hle1'.trans hle2') (by rw [ite_eq_left rfl]; exact hSt2) hm3
      fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 4 2 8, cap := cap,
        pay := .ctor [nm, us] (scalarToBytes i64 (LkExpr.const nmN usL).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      pb_ctor_obj_wf (tag := 4) (nObj := 2) (nSc := 8) (cap := cap) (objs := [nm, us])
        (sc := scalarToBytes i64 (LkExpr.const nmN usL).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide) h32 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pb_pay_ctor2_u64, ← lkExprConstData_eq_data nmN usL]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 R nm) us = rcAddList R [nm, us] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hconst : LiveExprIn (H.insert p eo) p (.const nmN usL) :=
      ⟨nm, us, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNameIn_mono hle0 hnm,
        liveLevelsIn_mono_on hle0.to_on (fun _ _ _ _ => trivial) trivial hus, hdb⟩
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by
        simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact pb_liveNameIn_liveObjAt hnm
        · exact pb_liveLevelsIn_liveObjAt hus)
      (fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p; · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hconst; subst heq
        exact ⟨Nat.zero_le _, trivial⟩)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hconst⟩

theorem lkAlgLe_expr_has_level_param {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hSt : LkAlgHeapInvLe M H R) (he : LiveExprIn H p e) (hbvr : e.BVarRangeBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if e.structHasLevelParam then 1#32 else 0#32, ()) m) :
    lkExprHasLevelParamSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmD⟩ := lkLiveHeapInv_extract_expr_data hinv he
  dsimp only [lkExprHasLevelParamSpec, lkExprDataSpec]
  refine ⟨hdr, e.data, R0, hmD, ?_⟩
  rw [(lkExpr_data_invariant e hbvr).2.2.2.2.1]; exact hQ

end

#assert_std3 lkLevelNatsBound_substParams
#assert_std3 lkExprNatsBound_instantiateLParamsPure
#assert_std3 lkLevelLookupParamPinLeSpec
#assert_std3 lkLevelLookupParamPinLeSpec_xfree
#assert_std3 lk_level_lookup_param_pin_le_wp
#assert_std3 lkAlgLe_level_mk_succ_pin_db
#assert_std3 lkAlgLe_list_cons_lvls_pin
#assert_std3 lkAlgLe_expr_mk_sort_pin
#assert_std3 lkAlgLe_expr_mk_const_pin
#assert_std3 lkAlgLe_expr_has_level_param

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyBase
