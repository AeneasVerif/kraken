/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Read-Only Total-Safety WPs for `lk_env_update_clean_single` Callees
(`SingleFile/UnivLeafUpdQuotSafeUpdRo`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`) read-only callees of `lk_env_update_clean_single`:
1. All `16` read-only `lkStd3CleanAxiom_fns` (`lk_sc_str_eq_packed` .. `lk_sc_cinfo_is_safe_decl`)
   over `LkDecodeObjsRo st.1 mObj`, leaving memory `m` 100% unchanged!
2. Read-only `lk_sc_name_in_list`, `lk_sc_name_ok` (`blk = 0#64`), and `lk_sc_name_list_ok`
   (`blk = 0#64`), plus `sfCanonΓL1` lifts (`sfCanonΓL1_has_cinfo_lparams_ro`,
   `sfCanonΓL1_has_cinfo_type_ro`, `sfCanonΓL1_has_sc_cinfo_is_safe_decl_ro`,
   `sfCanonΓL1_has_sc_name_in_list_ro`, `sfCanonΓL1_has_sc_name_ok_null_ro`,
   `sfCanonΓL1_has_sc_name_list_ok_null_ro`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdRo

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgCommon
open Env.Environment Env.Decl Env.Spec Env.ProofsUpstreamBase Env.ProofsDecl Env.ProofsEnv
open Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.EngineWpState
open Kernel FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv
open UnivModeVTotalSafeRo
open UnivAddDeclLeafTotalSafeBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafUpdQuotSafeUpdRo leaked arch imports: {arch.toList}"

/-! ## 1. Read-Only `LkDecodeObjsRo` Helpers & Sublist Combinators -/

public section

theorem ro_mObj_lift {mObj m : Mem 64} {P R : Mem 64 → Prop}
    (hp : P mObj) (hm : (Eq mObj ⋆ R) m) : (P ⋆ R) m :=
  sep_mono (fun _ heq => heq ▸ hp) hm

theorem ro_obj_sep {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {o : LkHeapObj}
    {R : Mem 64 → Prop} (hRo : LkDecodeObjsRo H mObj) (ho : H p = some o)
    (hm : (Eq mObj ⋆ R) m) : ∃ F : Mem 64 → Prop, (o.atPtr p ⋆ F) m := by
  obtain ⟨addrs, _, hdom, _, _, hObjs⟩ := hRo
  have hmem : p ∈ addrs := (hdom p).mp ⟨o, ho⟩
  have h1 : (lkHeapObjsMem H addrs ⋆ R) m := ro_mObj_lift hObjs hm
  exact lkHeapObjsMem_focus_lt hmem ho h1

theorem ro_ctor_tag {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (BitVec.ofNat 32 tag, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨_, hns, o, ho, htag, _, _⟩ := liveCtor_extract_lt hc
  obtain ⟨F, hFo⟩ := ro_obj_sep hRo ho hm
  obtain ⟨Fh, hFh⟩ := lkHeapObj_hdr_sep hFo
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨o.hdr, Fh, hFh, ?_⟩
  have hteq : o.hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  rwa [hteq]

theorem ro_ctor_get {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (Eq mObj ⋆ R) m) (i : Nat) (hi : i < objs.length) (_hlt : i < 2 ^ 32)
    (hQ : Q (objs[i]'hi, ()) m) :
    lkCtorGetSpec (p, BitVec.ofNat 32 i, ()) m Q X := by
  obtain ⟨_, _, o, ho, _, _, hpay⟩ := liveCtor_extract_lt hc
  obtain ⟨F, hFo⟩ := ro_obj_sep hRo ho hm
  obtain ⟨Fc, hFc⟩ := lkHeapObj_ctor_field_sep hpay hFo i hi
  dsimp only [lkCtorGetSpec]
  have haddr : p + 8#64 + (BitVec.setWidth 64 (BitVec.ofNat 32 i) <<< 3) =
      p + 8#64 + BitVec.ofNat 64 (i * 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨objs[i]'hi, Fc, by rwa [haddr], hQ⟩

theorem ro_ctor_get0 {H : LkHeapMap} {mObj m : Mem 64} {p v : BitVec 64} {tag : Nat}
    {rest : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hC : LkTwoZoneCtor H LkPersistMap.empty p tag (v :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v, ()) m) : lkCtorGetSpec (p, 0#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 0 (Nat.zero_lt_succ _) (by decide) hQ

theorem ro_ctor_get1 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 : BitVec 64} {tag : Nat}
    {rest : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v1, ()) m) : lkCtorGetSpec (p, 1#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (by decide) hQ

theorem ro_ctor_get2 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 v2 : BitVec 64} {tag : Nat}
    {rest : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v2, ()) m) : lkCtorGetSpec (p, 2#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 2 (by simp) (by decide) hQ

theorem ro_ctor_get3 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 v2 v3 : BitVec 64} {tag : Nat}
    {rest : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: v3 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v3, ()) m) : lkCtorGetSpec (p, 3#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 3 (by simp) (by decide) hQ

theorem ro_ctor_get_u8 {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (Eq mObj ⋆ R) m) (k : Nat) (hk : k < sc.length) (hfit : sc.length ≤ 2 ^ 64)
    (hoff : objs.length * 8 + k < 2 ^ 32)
    (hQ : Q ((BitVec.ofNat 8 (sc[k]'hk).toNat).setWidth 32, ()) m) :
    lkCtorGetU8Spec (p, BitVec.ofNat 32 (objs.length * 8 + k), ()) m Q X := by
  obtain ⟨_, _, o, ho, _, _, hpay⟩ := liveCtor_extract_lt hc
  obtain ⟨F, hFo⟩ := ro_obj_sep hRo ho hm
  obtain ⟨Fb, hFb⟩ := lkHeapObj_ctor_u8_sep hpay hfit hFo k hk
  dsimp only [lkCtorGetU8Spec]
  have haddr : p + 8#64 + (BitVec.ofNat 32 (objs.length * 8 + k)).setWidth 64 =
      p + BitVec.ofNat 64 (8 + objs.length * 8 + k) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨BitVec.ofNat 8 (sc[k]'hk).toNat, Fb, by rwa [haddr], hQ⟩

theorem ro_liveExpr_ne0_even {H : LkHeapMap} {e : BitVec 64} {eV : LkExpr}
    (h : LiveExprIn H e eV) : e ≠ 0#64 ∧ (e &&& 1#64) = 0#64 := by
  have hc : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      e ≠ 0#64 ∧ (e &&& 1#64) = 0#64 := fun hc => by
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hc
    exact ⟨hne, by unfold isTaggedScalar at hns; simpa using hns⟩
  cases eV with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases h with ⟨_, h1, _⟩; exact hc h1
  | const _ _ | app _ _ | mdata _ _ => rcases h with ⟨_, _, h1, _⟩; exact hc h1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, h1, _⟩; exact hc h1
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, h1, _⟩; exact hc h1

theorem ro_liveName_ne0 {H : LkHeapMap} {nm : BitVec 64} {nmV : LkName}
    (h : LiveNameIn H nm nmV) : nm ≠ 0#64 := by
  cases nmV with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact (liveCtor_extract_lt hc).1

theorem ro_liveExpr_tag_spec {H : LkHeapMap} {mObj m : Mem 64} {e : BitVec 64} {eV : LkExpr}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (he : LiveExprIn H e eV) (hm : (Eq mObj ⋆ R) m)
    (hQ : Q (lkExprTag eV, ()) m) : lkObjTagSpec (e, ()) m Q X := by
  cases eV with
  | bvar _ => rcases he with ⟨_, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | fvar _ => rcases he with ⟨_, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | mvar _ => rcases he with ⟨_, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | sort _ => rcases he with ⟨_, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | lit _ => rcases he with ⟨_, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ
  | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ro_ctor_tag hRo hc hm hQ

theorem ro_liveLevel_tag_spec {H : LkHeapMap} {mObj m : Mem 64} {lv : BitVec 64} {u : LkLevel}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hl : LiveLevelIn H lv u) (hne : lv ≠ 1#64)
    (hm : (Eq mObj ⋆ R) m)
    (hQ : ∀ t : BitVec 32,
      ((t = 1#32 ∧ ∃ a ua, LkTwoZoneCtor H LkPersistMap.empty lv 1 [a]
          (scalarToBytes i64 (LkLevel.succ ua).data) ∧ LiveLevelIn H a ua) ∨
       (t = 2#32 ∧ ∃ a b ua ub, LkTwoZoneCtor H LkPersistMap.empty lv 2 [a, b]
          (scalarToBytes i64 (LkLevel.max ua ub).data) ∧ LiveLevelIn H a ua ∧ LiveLevelIn H b ub) ∨
       (t = 3#32 ∧ ∃ a b ua ub, LkTwoZoneCtor H LkPersistMap.empty lv 3 [a, b]
          (scalarToBytes i64 (LkLevel.imax ua ub).data) ∧ LiveLevelIn H a ua ∧ LiveLevelIn H b ub) ∨
       (t = 4#32 ∧ ∃ a nm, LkTwoZoneCtor H LkPersistMap.empty lv 4 [a]
          (scalarToBytes i64 (LkLevel.param nm).data) ∧ LiveNameIn H a nm) ∨
       (t = 5#32 ∧ ∃ a nm, LkTwoZoneCtor H LkPersistMap.empty lv 5 [a]
          (scalarToBytes i64 (LkLevel.mvar nm).data) ∧ LiveNameIn H a nm)) →
      Q (t, ()) m) : lkObjTagSpec (lv, ()) m Q X := by
  cases u with
  | zero => exact absurd hl hne
  | succ ua =>
    rcases hl with ⟨a, hc, ha⟩
    exact ro_ctor_tag hRo hc hm (hQ 1#32 (Or.inl ⟨rfl, a, ua, hc, ha⟩))
  | max ua ub =>
    rcases hl with ⟨a, b, hc, ha, hb⟩
    exact ro_ctor_tag hRo hc hm (hQ 2#32 (Or.inr (Or.inl ⟨rfl, a, b, ua, ub, hc, ha, hb⟩)))
  | imax ua ub =>
    rcases hl with ⟨a, b, hc, ha, hb⟩
    exact ro_ctor_tag hRo hc hm
      (hQ 3#32 (Or.inr (Or.inr (Or.inl ⟨rfl, a, b, ua, ub, hc, ha, hb⟩))))
  | param nm =>
    rcases hl with ⟨a, hc, ha⟩
    exact ro_ctor_tag hRo hc hm
      (hQ 4#32 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, a, nm, hc, ha⟩)))))
  | mvar nm =>
    rcases hl with ⟨a, hc, ha⟩
    exact ro_ctor_tag hRo hc hm
      (hQ 5#32 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, a, nm, hc, ha⟩)))))

theorem ro_liveList_step {α : Type} {Rel : α → BitVec 64 → Prop} {H : LkHeapMap}
    {mObj m : Mem 64} {xs : List α} {p : BitVec 64} {R : Mem 64 → Prop}
    (_hRo : LkDecodeObjsRo H mObj) (hl : LkListRealizes H LkPersistMap.empty Rel xs p)
    (_hm : (Eq mObj ⋆ R) m) :
    (xs = [] ∧ p = 1#64) ∨
    (∃ (hd tl : BitVec 64) (a : α) (as : List α),
      xs = a :: as ∧ p ≠ 0#64 ∧ p ≠ 1#64 ∧ (p &&& 1#64) = 0#64 ∧
      LkTwoZoneCtor H LkPersistMap.empty p 1 [hd, tl] [] ∧
      Rel a hd ∧ LkListRealizes H LkPersistMap.empty Rel as tl) := by
  cases xs with
  | nil => exact Or.inl ⟨rfl, hl⟩
  | cons a as =>
    rcases hl with ⟨hd, tl, hc, ha, has⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hc
    have hev : (p &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    have hne1 : p ≠ 1#64 := fun h1 => by rw [h1] at hev; revert hev; decide
    exact Or.inr ⟨hd, tl, a, as, rfl, hne, hne1, hev, hc, ha, has⟩

theorem ro_name_eq_step {H : LkHeapMap} {mObj m : Mem 64} {pool a b : BitVec 64}
    {na nb : LkName} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (ha : LiveNameIn H a na) (hb : LiveNameIn H b nb)
    (hm : (Eq mObj ⋆ R) m) (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m) :
    lkNameEqRoSpec (pool, a, b, ()) m Q X :=
  ⟨mObj, _, _, R, lkDecodeObjsRo_roName hRo ha, lkDecodeObjsRo_roName hRo hb, hm, hQ⟩

theorem ro_env_is_entry_clean_step {st : DecodeSt} {envRaw pool nm : BitVec 64}
    {d : LkDecodeEnvData} {nmV : LkName} {mObj m : Mem 64} {R1 R2 : Mem 64 → Prop}
    {Q : Post [i32]} {X : XPost}
    (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envRaw d)
    (hRo : LkDecodeObjsRo st.1 mObj) (hNm : LiveNameIn st.1 nm nmV)
    (hmRo : (Eq mObj ⋆ R1) m) (hmEnv : (d.mem st envRaw ⋆ R2) m)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    lkEnvIsEntryCleanRoSpec (pool, envRaw, nm, ()) m Q X := by
  dsimp only [lkEnvIsEntryCleanRoSpec, lkCps, lkEnvCleanValidSpec, lkEnvFindEntryStateRoSpec]
  obtain ⟨mE, mR2, hu, hd, hEm, hR2⟩ := sep_iff.mp hmEnv
  unfold LkDecodeEnvData.mem at hEm
  rw [ite_eq_right hEnv.1]
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mR2) m := by
      have t := sep_iff.mpr ⟨mE, mR2, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
    by_cases hcv : (if (d.qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) = 0#32
    · rw [ite_eq_left hcv]; exact hQ 0#32
    · rw [ite_eq_right hcv, ite_eq_right (not_or.mpr ⟨hEnv.1, ro_liveName_ne0 hNm⟩)]
      refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
      rw [ite_eq_right (by decide)]
      refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
      rw [ite_eq_left (Or.inl rfl)]; exact hQ _
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    cases htok' : d.tokEs with
    | none => rw [htok'] at htok; cases htok
    | some allocSz =>
    rw [htok'] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2))
        m := by
      have t := sep_iff.mpr ⟨mE, mR2, hu, hd, hMemE, rfl⟩; framecalc using t
    refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
    by_cases hcv : (if (d.qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) = 0#32
    · rw [ite_eq_left hcv]; exact hQ 0#32
    · rw [ite_eq_right hcv, ite_eq_right (not_or.mpr ⟨hEnv.1, ro_liveName_ne0 hNm⟩)]
      refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
      rw [ite_eq_right (by decide)]
      refine ⟨d.es, d.cap, _,
        by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
      rw [ite_eq_right (not_or.mpr ⟨hcapNe, hes⟩)]
      refine ⟨mObj, d.slots, _, _, R1, hpow, hclt, hsl, by framecalc using hAll, hmRo,
        lkDecodeObjsRo_roName hRo hNm, fun s hs hu => ?_, fun _ => hQ _⟩
      obtain ⟨snm, _, hsnm, _⟩ := hsnd s hs hu
      exact ⟨_, lkDecodeObjsRo_roName hRo hsnm⟩

theorem std3Clean_sub_l1 {fsCore fsDecl fsSc : List Fn}
    (h1 : List.Sublist fsCore lkCoreFullMod.fns)
    (h2 : List.Sublist fsDecl lkDecl_fns)
    (h3 : List.Sublist fsSc lkStd3CleanCache_fns) :
    List.Sublist ((fsCore ++ fsDecl) ++ fsSc) lkSfRtCoreEnv_fns := by
  have h := lkStd3Clean_sub_rtCoreEnv_lt h1 h2 (List.nil_sublist _) h3
  simpa only [List.append_nil] using h

theorem std3Clean_parts_sub {f1 f2 f3 : List Fn}
    (h1 : List.Sublist f1 lkStd3CleanFlags_fns)
    (h2 : List.Sublist f2 lkStd3CleanAxiom_fns)
    (h3 : List.Sublist f3 lkStd3CleanCheck_fns) :
    List.Sublist ((f1 ++ f2) ++ f3) lkStd3CleanCache_fns := by
  dsimp only [lkStd3CleanCache_fns]
  exact (h1.append h2).append h3

/-! ## 2. All 16 Read-Only `lkStd3CleanAxiom_fns` Total-Safety WPs -/

@[expose] def lkScStrEqPackedRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (s, _sz, _w0, _w1, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (bs : List UInt8) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveStrIn H s bs ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_str_eq_packed_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkScStrEqPackedRoSpec xs m Q X →
      Func.wp Γ lk_sc_str_eq_packed.body xs m Q X := by
  dsimp [lk_sc_str_eq_packed]
  rintro ⟨s, sz, w0, w1, ⟨⟩⟩ m Q X ⟨H, mObj, bs, R, hRo, hs, hm, hQ⟩
  unfold Func.wp lk_sc_str_eq_packed_body
  obtain ⟨hne, hns, hlt64, o, szN, arrCap, ulen, ho, htag, hpay, hszEq⟩ := liveString_extract_lt hs
  have hev : (s &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
  obtain ⟨Fo, hFo⟩ := ro_obj_sep hRo ho hm
  by_cases hszBad : sz = 0#64 ∨ (16#64 : BitVec 64).ult sz = true
  · rcases hszBad with rfl | hgt
    · sym => fsteps; ftactic => exact Or.inl rfl
    · have hszNe : sz ≠ 0#64 := fun hz => by subst hz; simp [BitVec.ult] at hgt
      sym => fsteps; ftactic => exact Or.inl rfl
  · have hszNe : sz ≠ 0#64 := fun h => hszBad (Or.inl h)
    have hult16 : (16#64 : BitVec 64).ult sz = false := by
      cases h : (16#64 : BitVec 64).ult sz
      · rfl
      · exact absurd (Or.inr h) hszBad
    have hszLe : sz.toNat ≤ 16 := by simp [BitVec.ult] at hult16; omega
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by rw [hns]; decide)]
      obtain ⟨Fh, hFh⟩ := lkHeapObj_hdr_sep hFo
      refine ⟨o.hdr, Fh, hFh, ?_⟩
      have ht249 : o.hdr.tag.setWidth 32 = 249#32 := by
        dsimp only [lkTagString] at htag
        apply BitVec.eq_of_toNat_eq; wnf; omega
      rw [ht249]
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
        dsimp only [LkHeapObj.atPtr] at hFo; rw [hpay] at hFo
        dsimp only [LkObjPayload.atPtr] at hFo
        refine ⟨BitVec.ofNat 64 szN, _, by framecalc using hFo, ?_⟩
        by_cases heqSz : BitVec.ofNat 64 szN = sz
        · rw [heqSz]
          have hszBs : sz.toNat = bs.length + 1 := by
            have := congrArg BitVec.toNat heqSz; wnf at this; omega
          obtain ⟨Fstr, hBytes⟩ : ∃ Fstr, (bytes (s + 32#64) (bs ++ [0]) ⋆ Fstr) m :=
            ⟨_, by framecalc using hFo⟩
          sym => fsteps_nogrp; ftactic =>
            refine wp_while_record_pure (ts := [i64]) (α := BitVec 64) (fun i => (i, ()))
              (fun i => sz.toNat - i.toNat) (fun i => i.toNat ≤ sz.toNat)
              (fun _ hL => hL 0#64 (Nat.zero_le _)) fun _ i hile ih => ?_
            by_cases hilt : i.toNat < sz.toNat
            · have hultI : i.ult sz = true := by simp [BitVec.ult, hilt]
              have hblen : i.toNat < (bs ++ [0]).length := by simp; omega
              obtain ⟨Fb, hFb⟩ := Core.ProofsNameLevelCtors.bytes_get_cell hblen (by simp; omega)
                hBytes
              have haddr : s + 32#64 + i = s + 32#64 + BitVec.ofNat 64 i.toNat := by
                congr 1; exact BitVec.eq_of_toNat_eq (by wnf; omega)
              by_cases hi8 : i.toNat < 8
              · have hult8 : i.ult 8#64 = true := by simp [BitVec.ult, hi8]
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
                  refine ⟨((bs ++ [0])[i.toNat]'hblen).toBitVec, Fb, by rwa [haddr], ?_⟩
                  sym =>
                    fsteps
                    · ftactic => exact Or.inl rfl
                    · ftactic => wnf; omega
                    · ftactic => wnf; omega
              · have hult8 : i.ult 8#64 = false := by simp [BitVec.ult]; omega
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
                  refine ⟨((bs ++ [0])[i.toNat]'hblen).toBitVec, Fb, by rwa [haddr], ?_⟩
                  sym =>
                    fsteps
                    · ftactic => exact Or.inl rfl
                    · ftactic => wnf; omega
                    · ftactic => wnf; omega
            · have hultI : i.ult sz = false := by simp [BitVec.ult]; omega
              sym => fsteps; ftactic => exact Or.inr rfl
        · sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScNameIsStr1RoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (nm, _sz, _w0, _w1, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (nmV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveNameIn H nm nmV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_name_is_str1_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr : Γ.Has "lk_sc_str_eq_packed" lkScStrEqPackedRoSpec) :
    ∀ xs m Q X, lkScNameIsStr1RoSpec xs m Q X →
      Func.wp Γ lk_sc_name_is_str1.body xs m Q X := by
  dsimp [lk_sc_name_is_str1]
  rintro ⟨nm, sz, w0, w1, ⟨⟩⟩ m Q X ⟨H, mObj, nmV, R, hRo, hnm, hm, hQ⟩
  unfold Func.wp lk_sc_name_is_str1_body
  cases nmV with
  | anonymous =>
    rw [hnm]; sym => fsteps; ftactic => exact Or.inl rfl
  | num pre k =>
    rcases hnm with ⟨_, _, hC, _⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_
      sym => fsteps; ftactic => exact Or.inl rfl
  | str pre s =>
    rcases hnm with ⟨pp, sp, hC, hpre, hs⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hm ?_
        by_cases hpp : pp = 1#64
        · rw [hpp]; sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hC hm ?_
            apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedRoSpec]
            exact ⟨H, mObj, s, R, hRo, hs, hm, hQ⟩
        · sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScNameIsStr2RoSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (nm, _psz, _pw0, _pw1, _ssz, _sw0, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (nmV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveNameIn H nm nmV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_name_is_str2_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr : Γ.Has "lk_sc_str_eq_packed" lkScStrEqPackedRoSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1RoSpec) :
    ∀ xs m Q X, lkScNameIsStr2RoSpec xs m Q X →
      Func.wp Γ lk_sc_name_is_str2.body xs m Q X := by
  dsimp [lk_sc_name_is_str2]
  rintro ⟨nm, psz, pw0, pw1, ssz, sw0, ⟨⟩⟩ m Q X ⟨H, mObj, nmV, R, hRo, hnm, hm, hQ⟩
  unfold Func.wp lk_sc_name_is_str2_body
  cases nmV with
  | anonymous => rw [hnm]; sym => fsteps; ftactic => exact Or.inl rfl
  | num _ _ =>
    rcases hnm with ⟨_, _, hC, _⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_; sym => fsteps; ftactic => exact Or.inl rfl
  | str pre s =>
    rcases hnm with ⟨pp, sp, hC, hpre, hs⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hm ?_
        apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1RoSpec]
        refine ⟨H, mObj, pre, R, hRo, hpre, hm, fun r hr => ?_⟩
        rcases hr with rfl | rfl
        · sym => fsteps; ftactic => exact Or.inl rfl
        · sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hC hm ?_
            apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedRoSpec]
            exact ⟨H, mObj, s, R, hRo, hs, hm, hQ⟩

@[expose] def lkScStdQuotTagRoSpec : Spec [i64] [i32] :=
  fun (nm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (nmV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveNameIn H nm nmV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, Q (r, ()) m

theorem lk_sc_std_quot_tag_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr : Γ.Has "lk_sc_str_eq_packed" lkScStrEqPackedRoSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1RoSpec) :
    ∀ xs m Q X, lkScStdQuotTagRoSpec xs m Q X →
      Func.wp Γ lk_sc_std_quot_tag.body xs m Q X := by
  dsimp [lk_sc_std_quot_tag]
  rintro ⟨nm, ⟨⟩⟩ m Q X ⟨H, mObj, nmV, R, hRo, hnm, hm, hQ⟩
  unfold Func.wp lk_sc_std_quot_tag_body
  cases nmV with
  | anonymous => rw [hnm]; sym => fsteps
  | num _ _ =>
    rcases hnm with ⟨_, _, hC, _⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_; sym => fsteps
  | str pre s =>
    rcases hnm with ⟨pp, sp, hC, hpre, hs⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hm ?_
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get1 hRo hC hm ?_
        by_cases hpp : pp = 1#64
        · rw [hpp]; sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedRoSpec]
            refine ⟨H, mObj, s, R, hRo, hs, hm, fun r hr => ?_⟩
            rcases hr with rfl | rfl <;> (sym => fsteps)
        · sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1RoSpec]
            refine ⟨H, mObj, pre, R, hRo, hpre, hm, fun r hr => ?_⟩
            rcases hr with rfl | rfl
            · sym => fsteps
            · sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedRoSpec]
                refine ⟨H, mObj, s, R, hRo, hs, hm, fun r1 hr1 => ?_⟩
                rcases hr1 with rfl | rfl
                · sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hStr
                    dsimp only [vals, Arg.val, lkScStrEqPackedRoSpec]
                    refine ⟨H, mObj, s, R, hRo, hs, hm, fun r2 hr2 => ?_⟩
                    rcases hr2 with rfl | rfl
                    · sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hStr
                        dsimp only [vals, Arg.val, lkScStrEqPackedRoSpec]
                        refine ⟨H, mObj, s, R, hRo, hs, hm, fun r3 hr3 => ?_⟩
                        rcases hr3 with rfl | rfl <;> (sym => fsteps)
                    · sym => fsteps
                · sym => fsteps

@[expose] def lkScLvlIsOneRoSpec : Spec [i64] [i32] :=
  fun (lv, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (u : LkLevel) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveLevelIn H lv u ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_lvl_is_one_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkScLvlIsOneRoSpec xs m Q X →
      Func.wp Γ lk_sc_lvl_is_one.body xs m Q X := by
  dsimp [lk_sc_lvl_is_one]
  rintro ⟨lv, ⟨⟩⟩ m Q X ⟨H, mObj, u, R, hRo, hl, hm, hQ⟩
  unfold Func.wp lk_sc_lvl_is_one_body
  by_cases h1 : lv = 1#64
  · subst h1; sym => fsteps; ftactic => exact Or.inl rfl
  · cases u with
    | zero => exact absurd hl h1
    | succ ua =>
      rcases hl with ⟨a, hC, _⟩
      obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
      have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_ctor_tag hRo hC hm ?_
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get0 hRo hC hm ?_
          by_cases ha1 : a = 1#64
          · rw [ha1]; sym => fsteps; ftactic => exact Or.inr rfl
          · sym => fsteps; ftactic => exact Or.inl rfl
    | max _ _ | imax _ _ =>
      rcases hl with ⟨_, _, hC, _⟩
      obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
      have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_ctor_tag hRo hC hm ?_; sym => fsteps; ftactic => exact Or.inl rfl
    | param _ | mvar _ =>
      rcases hl with ⟨_, hC, _⟩
      obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
      have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_ctor_tag hRo hC hm ?_; sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScLvlIsParamRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, lv, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (u : LkLevel) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveLevelIn H lv u ∧ LiveNameIn H uNm unV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_lvl_is_param_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNeq : Γ.Has "lk_name_eq" lkNameEqRoSpec) :
    ∀ xs m Q X, lkScLvlIsParamRoSpec xs m Q X →
      Func.wp Γ lk_sc_lvl_is_param.body xs m Q X := by
  dsimp [lk_sc_lvl_is_param]
  rintro ⟨pool, lv, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, u, unV, R, hRo, hl, hun, hm, hQ⟩
  unfold Func.wp lk_sc_lvl_is_param_body
  cases u with
  | zero => rw [hl]; sym => fsteps; ftactic => exact Or.inl rfl
  | param nm =>
    rcases hl with ⟨pn, hC, hpn⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hm ?_
        by_cases heq : pn = uNm
        · rw [heq]; sym => fsteps; ftactic => exact Or.inr rfl
        · sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val]
            refine ro_name_eq_step hRo hpn hun hm fun r hr => ?_
            rcases hr with rfl | rfl <;> (sym => fsteps; ftactic => simp)
  | succ _ | mvar _ =>
    rcases hl with ⟨_, hC, _⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_; sym => fsteps; ftactic => exact Or.inl rfl
  | max _ _ | imax _ _ =>
    rcases hl with ⟨_, _, hC, _⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_; sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScLvlIsMaxOneParamRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, lv, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (u : LkLevel) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveLevelIn H lv u ∧ LiveNameIn H uNm unV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_lvl_is_max_one_param_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOne : Γ.Has "lk_sc_lvl_is_one" lkScLvlIsOneRoSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamRoSpec) :
    ∀ xs m Q X, lkScLvlIsMaxOneParamRoSpec xs m Q X →
      Func.wp Γ lk_sc_lvl_is_max_one_param.body xs m Q X := by
  dsimp [lk_sc_lvl_is_max_one_param]
  rintro ⟨pool, lv, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, u, unV, R, hRo, hl, hun, hm, hQ⟩
  unfold Func.wp lk_sc_lvl_is_max_one_param_body
  cases u with
  | zero => rw [hl]; sym => fsteps; ftactic => exact Or.inl rfl
  | max ua ub =>
    rcases hl with ⟨a, b, hC, ha, hb⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hm ?_
        apply wp_call_of_spec; apply hOne; dsimp only [vals, Arg.val, lkScLvlIsOneRoSpec]
        refine ⟨H, mObj, ua, R, hRo, ha, hm, fun r hr => ?_⟩
        rcases hr with rfl | rfl
        · sym => fsteps; ftactic => exact Or.inl rfl
        · sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hC hm ?_
            apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val, lkScLvlIsParamRoSpec]
            exact ⟨H, mObj, ub, unV, R, hRo, hb, hun, hm, hQ⟩
  | succ _ | param _ | mvar _ =>
    rcases hl with ⟨_, hC, _⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_; sym => fsteps; ftactic => exact Or.inl rfl
  | imax _ _ =>
    rcases hl with ⟨_, _, hC, _⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_; sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScExprIsBvarRoSpec : Spec [i64, i64] [i32] :=
  fun (e, _idx, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (eV : LkExpr) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H e eV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_expr_is_bvar_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkScExprIsBvarRoSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_bvar.body xs m Q X := by
  dsimp [lk_sc_expr_is_bvar]
  rintro ⟨e, idx, ⟨⟩⟩ m Q X ⟨H, mObj, eV, R, hRo, he, hm, hQ⟩
  unfold Func.wp lk_sc_expr_is_bvar_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even he
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo he hm ?_
    cases eV with
    | bvar k =>
      dsimp only [lkExprTag]
      rcases he with ⟨ip, hC, _⟩
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hm ?_
        by_cases hcmp : ip = ((idx <<< 1) ||| 1#64)
        · rw [hcmp]; sym => fsteps; ftactic => exact Or.inr rfl
        · sym => fsteps; ftactic => exact Or.inl rfl
    | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScExprIsSortZeroRoSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (eV : LkExpr) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H e eV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_expr_is_sort_zero_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkScExprIsSortZeroRoSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_sort_zero.body xs m Q X := by
  dsimp [lk_sc_expr_is_sort_zero]
  rintro ⟨e, ⟨⟩⟩ m Q X ⟨H, mObj, eV, R, hRo, he, hm, hQ⟩
  unfold Func.wp lk_sc_expr_is_sort_zero_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even he
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo he hm ?_
    cases eV with
    | sort u =>
      dsimp only [lkExprTag]
      rcases he with ⟨up, hC, _⟩
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hm ?_
        by_cases hu : up = 1#64
        · rw [hu]; sym => fsteps; ftactic => exact Or.inr rfl
        · sym => fsteps; ftactic => exact Or.inl rfl
    | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScExprIsConst1LvlRoSpec : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (_pool, e, _sz, _w0, lvlKind, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (eV : LkExpr) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H e eV ∧
      (lvlKind ≠ 0#32 → ∃ unV : LkName, LiveNameIn H uNm unV) ∧
      (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_expr_is_const1_lvl_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1RoSpec)
    (hOne : Γ.Has "lk_sc_lvl_is_one" lkScLvlIsOneRoSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamRoSpec)
    (hMax : Γ.Has "lk_sc_lvl_is_max_one_param" lkScLvlIsMaxOneParamRoSpec) :
    ∀ xs m Q X, lkScExprIsConst1LvlRoSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_const1_lvl.body xs m Q X := by
  dsimp [lk_sc_expr_is_const1_lvl]
  rintro ⟨pool, e, sz, w0, lk, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, eV, R, hRo, he, hun, hm, hQ⟩
  unfold Func.wp lk_sc_expr_is_const1_lvl_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even he
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo he hm ?_
    cases eV with
    | const nm us =>
      dsimp only [lkExprTag]
      rcases he with ⟨np, usp, hC, hnm, hus, _⟩
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hm ?_
        apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1RoSpec]
        refine ⟨H, mObj, nm, R, hRo, hnm, hm, fun r hr => ?_⟩
        rcases hr with rfl | rfl
        · sym => fsteps; ftactic => exact Or.inl rfl
        · sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hC hm ?_
            rcases ro_liveList_step hRo hus hm with ⟨rfl, rfl⟩ |
              ⟨hd, tl, u, utl, rfl, hneU, _, hevU, hCU, hu, hutl⟩
            · sym => fsteps; ftactic => exact Or.inl rfl
            · sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                refine ro_ctor_tag hRo hCU hm ?_
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ro_ctor_get1 hRo hCU hm ?_
                  by_cases htl : tl = 1#64
                  · rw [htl]; sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ro_ctor_get0 hRo hCU hm ?_
                      by_cases hk0 : lk = 0#32
                      · subst hk0; sym => fsteps; ftactic =>
                          apply wp_call_of_spec; apply hOne
                          dsimp only [vals, Arg.val, lkScLvlIsOneRoSpec]
                          exact ⟨H, mObj, u, R, hRo, hu, hm, hQ⟩
                      · obtain ⟨unV, hunV⟩ := hun hk0
                        by_cases hk1 : lk = 1#32
                        · subst hk1; sym => fsteps; ftactic =>
                            apply wp_call_of_spec; apply hPar
                            dsimp only [vals, Arg.val, lkScLvlIsParamRoSpec]
                            exact ⟨H, mObj, u, unV, R, hRo, hu, hunV, hm, hQ⟩
                        · by_cases hk2 : lk = 2#32
                          · subst hk2; sym => fsteps; ftactic =>
                              apply wp_call_of_spec; apply hMax
                              dsimp only [vals, Arg.val, lkScLvlIsMaxOneParamRoSpec]
                              refine ⟨H, mObj, u, unV, R, hRo, hu, hunV, hm, fun r2 hr2 => ?_⟩
                              rcases hr2 with rfl | rfl
                              · sym => fsteps; ftactic =>
                                  apply wp_call_of_spec; apply hPar
                                  dsimp only [vals, Arg.val, lkScLvlIsParamRoSpec]
                                  exact ⟨H, mObj, u, unV, R, hRo, hu, hunV, hm, hQ⟩
                              · sym => fsteps; ftactic => exact Or.inr rfl
                          · sym => fsteps; ftactic => exact Or.inl rfl
                  · sym => fsteps; ftactic => exact Or.inl rfl
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScExprIsQuotMkAppRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, e, uNm, _abvar, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (eV : LkExpr) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H e eV ∧ LiveNameIn H uNm unV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_expr_is_quot_mk_app_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarRoSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2RoSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamRoSpec) :
    ∀ xs m Q X, lkScExprIsQuotMkAppRoSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_quot_mk_app.body xs m Q X := by
  dsimp [lk_sc_expr_is_quot_mk_app]
  rintro ⟨pool, e, uNm, abv, ⟨⟩⟩ m Q X ⟨H, mObj, eV, unV, R, hRo, he, hun, hm, hQ⟩
  unfold Func.wp lk_sc_expr_is_quot_mk_app_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even he
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo he hm ?_
    cases eV with
    | app f1V a1V =>
      dsimp only [lkExprTag]
      rcases he with ⟨f1, a1, hC1, hf1, ha1⟩
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get1 hRo hC1 hm ?_
        apply wp_call_of_spec; apply hBvar; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
        refine ⟨H, mObj, a1V, R, hRo, ha1, hm, fun r1 hr1 => ?_⟩
        rcases hr1 with rfl | rfl
        · sym => fsteps; ftactic => exact Or.inl rfl
        · sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get0 hRo hC1 hm ?_
            obtain ⟨hne1, hev1⟩ := ro_liveExpr_ne0_even hf1
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              refine ro_liveExpr_tag_spec hRo hf1 hm ?_
              cases f1V with
              | app f2V a2V =>
                dsimp only [lkExprTag]
                rcases hf1 with ⟨f2, a2, hC2, hf2, ha2⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ro_ctor_get1 hRo hC2 hm ?_
                  apply wp_call_of_spec; apply hBvar
                  dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
                  refine ⟨H, mObj, a2V, R, hRo, ha2, hm, fun r2 hr2 => ?_⟩
                  rcases hr2 with rfl | rfl
                  · sym => fsteps; ftactic => exact Or.inl rfl
                  · sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ro_ctor_get0 hRo hC2 hm ?_
                      obtain ⟨hne2, hev2⟩ := ro_liveExpr_ne0_even hf2
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                        refine ro_liveExpr_tag_spec hRo hf2 hm ?_
                        cases f2V with
                        | app hdV a3V =>
                          dsimp only [lkExprTag]
                          rcases hf2 with ⟨hd, a3, hC3, hhd, ha3⟩
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                            refine ro_ctor_get1 hRo hC3 hm ?_
                            apply wp_call_of_spec; apply hBvar
                            dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
                            refine ⟨H, mObj, a3V, R, hRo, ha3, hm, fun r3 hr3 => ?_⟩
                            rcases hr3 with rfl | rfl
                            · sym => fsteps; ftactic => exact Or.inl rfl
                            · sym => fsteps; ftactic =>
                                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                refine ro_ctor_get0 hRo hC3 hm ?_
                                obtain ⟨hne3, hev3⟩ := ro_liveExpr_ne0_even hhd
                                sym => fsteps; ftactic =>
                                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                                  refine ro_liveExpr_tag_spec hRo hhd hm ?_
                                  cases hdV with
                                  | const cnm us =>
                                    dsimp only [lkExprTag]
                                    rcases hhd with ⟨np, usp, hCC, hnm, hus, _⟩
                                    sym => fsteps; ftactic =>
                                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                      refine ro_ctor_get0 hRo hCC hm ?_
                                      apply wp_call_of_spec; apply hS2
                                      dsimp only [vals, Arg.val, lkScNameIsStr2RoSpec]
                                      refine ⟨H, mObj, cnm, R, hRo, hnm, hm, fun r4 hr4 => ?_⟩
                                      rcases hr4 with rfl | rfl
                                      · sym => fsteps; ftactic => exact Or.inl rfl
                                      · sym => fsteps; ftactic =>
                                          apply wp_call_of_spec; apply hGet
                                          dsimp only [vals, Arg.val]
                                          refine ro_ctor_get1 hRo hCC hm ?_
                                          rcases ro_liveList_step hRo hus hm with ⟨rfl, rfl⟩ |
                                            ⟨lh, lt, u0, _, rfl, hneL, _, hevL, hCL, hu0, _⟩
                                          · sym => fsteps; ftactic => exact Or.inl rfl
                                          · sym => fsteps; ftactic =>
                                              apply wp_call_of_spec; apply hTag
                                              dsimp only [vals, Arg.val]
                                              refine ro_ctor_tag hRo hCL hm ?_
                                              sym => fsteps; ftactic =>
                                                apply wp_call_of_spec; apply hGet
                                                dsimp only [vals, Arg.val]
                                                refine ro_ctor_get1 hRo hCL hm ?_
                                                by_cases hlt : lt = 1#64
                                                · rw [hlt]; sym => fsteps; ftactic =>
                                                    apply wp_call_of_spec; apply hGet
                                                    dsimp only [vals, Arg.val]
                                                    refine ro_ctor_get0 hRo hCL hm ?_
                                                    apply wp_call_of_spec; apply hPar
                                                    dsimp only [vals, Arg.val, lkScLvlIsParamRoSpec]
                                                    exact ⟨H, mObj, u0, unV, R, hRo, hu0, hun, hm,
                                                      hQ⟩
                                                · sym => fsteps; ftactic => exact Or.inl rfl
                                  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _
                                  | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _
                                  | proj _ _ _ =>
                                    dsimp only [lkExprTag]
                                    sym => fsteps; ftactic => exact Or.inl rfl
                        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _
                        | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
                          dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
              | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _
              | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
                dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _
    | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScCheckPropextTypeRoSpec : Spec [i64, i64] [i32] :=
  fun (_pool, ty, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (tyV : LkExpr) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H ty tyV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_check_propext_type_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" lkScExprIsSortZeroRoSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarRoSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1RoSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" lkScExprIsConst1LvlRoSpec) :
    ∀ xs m Q X, lkScCheckPropextTypeRoSpec xs m Q X →
      Func.wp Γ lk_sc_check_propext_type.body xs m Q X := by
  dsimp [lk_sc_check_propext_type]
  rintro ⟨pool, ty, ⟨⟩⟩ m Q X ⟨H, mObj, tyV, R, hRo, hty, hm, hQ⟩
  unfold Func.wp lk_sc_check_propext_type_body
  obtain ⟨h0, he0⟩ := ro_liveExpr_ne0_even hty
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hty hm ?_
    cases tyV with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ d0V b1V _ =>
    dsimp only [lkExprTag]; rcases hty with ⟨_, d0, b1, hC0, _, hd0, hb1⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC0 hm ?_
    apply wp_call_of_spec; apply hS0; dsimp only [vals, Arg.val, lkScExprIsSortZeroRoSpec]
    refine ⟨H, mObj, d0V, R, hRo, hd0, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hC0 hm ?_
    obtain ⟨h1, he1⟩ := ro_liveExpr_ne0_even hb1
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hb1 hm ?_
    cases b1V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ d1V b2V _ =>
    dsimp only [lkExprTag]; rcases hb1 with ⟨_, d1, b2, hC1c, _, hd1, hb2⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC1c hm ?_
    apply wp_call_of_spec; apply hS0; dsimp only [vals, Arg.val, lkScExprIsSortZeroRoSpec]
    refine ⟨H, mObj, d1V, R, hRo, hd1, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hC1c hm ?_
    obtain ⟨h2, he2⟩ := ro_liveExpr_ne0_even hb2
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hb2 hm ?_
    cases b2V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ diffV retV _ =>
    dsimp only [lkExprTag]; rcases hb2 with ⟨_, diff, ret, hC2, _, hdiff, hret⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC2 hm ?_
    obtain ⟨h3, he3⟩ := ro_liveExpr_ne0_even hdiff
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hdiff hm ?_
    cases diffV with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | app iff1V a0V =>
    dsimp only [lkExprTag]; rcases hdiff with ⟨iff1, a0, hC3, hiff1, ha0⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC3 hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, a0V, R, hRo, ha0, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC3 hm ?_
    obtain ⟨h4, he4⟩ := ro_liveExpr_ne0_even hiff1
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hiff1 hm ?_
    cases iff1V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | app iffcV a1V =>
    dsimp only [lkExprTag]; rcases hiff1 with ⟨iffc, a1, hC4, hiffc, ha1⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC4 hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, a1V, R, hRo, ha1, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC4 hm ?_
    obtain ⟨h5, he5⟩ := ro_liveExpr_ne0_even hiffc
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hiffc hm ?_
    cases iffcV with
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | const cnmV _ =>
    dsimp only [lkExprTag]; rcases hiffc with ⟨cnm, clv, hC5, hcnm, _⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC5 hm ?_
    by_cases hclv : clv = 1#64
    · rw [hclv]; sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hC5 hm ?_
      apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1RoSpec]
      refine ⟨H, mObj, cnmV, R, hRo, hcnm, hm, fun r hr => ?_⟩
      rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get2 hRo hC2 hm ?_
      obtain ⟨h6, he6⟩ := ro_liveExpr_ne0_even hret
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_liveExpr_tag_spec hRo hret hm ?_
      cases retV with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
      | app eq2V r1V =>
      dsimp only [lkExprTag]; rcases hret with ⟨eq2, r1, hC6, heq2, hr1⟩
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hC6 hm ?_
      apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
      refine ⟨H, mObj, r1V, R, hRo, hr1, hm, fun r hr => ?_⟩
      rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hC6 hm ?_
      obtain ⟨h7, he7⟩ := ro_liveExpr_ne0_even heq2
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_liveExpr_tag_spec hRo heq2 hm ?_
      cases eq2V with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
      | app eq1V r2V =>
      dsimp only [lkExprTag]; rcases heq2 with ⟨eq1, r2, hC7, heq1, hr2⟩
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hC7 hm ?_
      apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
      refine ⟨H, mObj, r2V, R, hRo, hr2, hm, fun r hr => ?_⟩
      rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hC7 hm ?_
      obtain ⟨h8, he8⟩ := ro_liveExpr_ne0_even heq1
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_liveExpr_tag_spec hRo heq1 hm ?_
      cases eq1V with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
      | app eqcV r3V =>
      dsimp only [lkExprTag]; rcases heq1 with ⟨eqc, r3, hC8, heqc, hr3⟩
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hC8 hm ?_
      apply wp_call_of_spec; apply hS0; dsimp only [vals, Arg.val, lkScExprIsSortZeroRoSpec]
      refine ⟨H, mObj, r3V, R, hRo, hr3, hm, fun r hr => ?_⟩
      rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hC8 hm ?_
      apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, lkScExprIsConst1LvlRoSpec]
      exact ⟨H, mObj, eqcV, R, hRo, heqc, fun hne => absurd rfl hne, hm, hQ⟩
    · sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScCheckChoiceTypeRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, ty, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (tyV : LkExpr) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H ty tyV ∧ LiveNameIn H uNm unV ∧
      (Eq mObj ⋆ R) m ∧ ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_check_choice_type_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamRoSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarRoSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" lkScExprIsConst1LvlRoSpec) :
    ∀ xs m Q X, lkScCheckChoiceTypeRoSpec xs m Q X →
      Func.wp Γ lk_sc_check_choice_type.body xs m Q X := by
  dsimp [lk_sc_check_choice_type]
  rintro ⟨pool, ty, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, tyV, unV, R, hRo, hty, hun, hm, hQ⟩
  unfold Func.wp lk_sc_check_choice_type_body
  obtain ⟨h0, he0⟩ := ro_liveExpr_ne0_even hty
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hty hm ?_
    cases tyV with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ suV b1V _ =>
    dsimp only [lkExprTag]; rcases hty with ⟨_, su, b1, hC0, _, hsu, hb1⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC0 hm ?_
    obtain ⟨h1, he1⟩ := ro_liveExpr_ne0_even hsu
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hsu hm ?_
    cases suV with
    | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | sort lvV =>
    dsimp only [lkExprTag]; rcases hsu with ⟨lv, hCS, hlv⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCS hm ?_
    apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val, lkScLvlIsParamRoSpec]
    refine ⟨H, mObj, lvV, unV, R, hRo, hlv.1, hun, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hC0 hm ?_
    obtain ⟨h2, he2⟩ := ro_liveExpr_ne0_even hb1
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hb1 hm ?_
    cases b1V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ dneV b2V _ =>
    dsimp only [lkExprTag]; rcases hb1 with ⟨_, dne, b2, hC1c, _, hdne, hb2⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hC1c hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, b2V, R, hRo, hb2, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC1c hm ?_
    obtain ⟨h3, he3⟩ := ro_liveExpr_ne0_even hdne
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hdne hm ?_
    cases dneV with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | app necV a0V =>
    dsimp only [lkExprTag]; rcases hdne with ⟨nec, a0, hC2, hnec, ha0⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC2 hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, a0V, R, hRo, ha0, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC2 hm ?_
    apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, lkScExprIsConst1LvlRoSpec]
    exact ⟨H, mObj, necV, R, hRo, hnec, fun _ => ⟨unV, hun⟩, hm, hQ⟩

@[expose] def lkScCheckQuotSoundTypeRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, ty, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (tyV : LkExpr) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H ty tyV ∧ LiveNameIn H uNm unV ∧
      (Eq mObj ⋆ R) m ∧ ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_check_quot_sound_type_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamRoSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarRoSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" lkScExprIsSortZeroRoSpec)
    (hQm : Γ.Has "lk_sc_expr_is_quot_mk_app" lkScExprIsQuotMkAppRoSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" lkScExprIsConst1LvlRoSpec) :
    ∀ xs m Q X, lkScCheckQuotSoundTypeRoSpec xs m Q X →
      Func.wp Γ lk_sc_check_quot_sound_type.body xs m Q X := by
  dsimp [lk_sc_check_quot_sound_type]
  rintro ⟨pool, ty, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, tyV, unV, R, hRo, hty, hun, hm, hQ⟩
  unfold Func.wp lk_sc_check_quot_sound_type_body
  obtain ⟨h0, he0⟩ := ro_liveExpr_ne0_even hty
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hty hm ?_
    cases tyV with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ suV b1V _ =>
    dsimp only [lkExprTag]; rcases hty with ⟨_, su, b1, hC0, _, hsu, hb1⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC0 hm ?_
    obtain ⟨h1, he1⟩ := ro_liveExpr_ne0_even hsu
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hsu hm ?_
    cases suV with
    | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | sort lvV =>
    dsimp only [lkExprTag]; rcases hsu with ⟨lv, hCS, hlv⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCS hm ?_
    apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val, lkScLvlIsParamRoSpec]
    refine ⟨H, mObj, lvV, unV, R, hRo, hlv.1, hun, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hC0 hm ?_
    obtain ⟨h2, he2⟩ := ro_liveExpr_ne0_even hb1
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hb1 hm ?_
    cases b1V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ r1V b2V _ =>
    dsimp only [lkExprTag]; rcases hb1 with ⟨_, r1, b2, hC1c, _, hr1, hb2⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC1c hm ?_
    obtain ⟨h3, he3⟩ := ro_liveExpr_ne0_even hr1
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hr1 hm ?_
    cases r1V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ r1dV r2V _ =>
    dsimp only [lkExprTag]; rcases hr1 with ⟨_, r1d, r2, hCr1, _, hr1d, hr2⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCr1 hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, r1dV, R, hRo, hr1d, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCr1 hm ?_
    obtain ⟨h4, he4⟩ := ro_liveExpr_ne0_even hr2
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hr2 hm ?_
    cases r2V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ r2dV r2bV _ =>
    dsimp only [lkExprTag]; rcases hr2 with ⟨_, r2d, r2b, hCr2, _, hr2d, hr2b⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCr2 hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, r2dV, R, hRo, hr2d, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCr2 hm ?_
    apply wp_call_of_spec; apply hS0; dsimp only [vals, Arg.val, lkScExprIsSortZeroRoSpec]
    refine ⟨H, mObj, r2bV, R, hRo, hr2b, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hC1c hm ?_
    obtain ⟨h5, he5⟩ := ro_liveExpr_ne0_even hb2
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hb2 hm ?_
    cases b2V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ b2dV b3V _ =>
    dsimp only [lkExprTag]; rcases hb2 with ⟨_, b2d, b3, hCb2, _, hb2d, hb3⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCb2 hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, b2dV, R, hRo, hb2d, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCb2 hm ?_
    obtain ⟨h6, he6⟩ := ro_liveExpr_ne0_even hb3
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hb3 hm ?_
    cases b3V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ b3dV b4V _ =>
    dsimp only [lkExprTag]; rcases hb3 with ⟨_, b3d, b4, hCb3, _, hb3d, hb4⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCb3 hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, b3dV, R, hRo, hb3d, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCb3 hm ?_
    obtain ⟨h7, he7⟩ := ro_liveExpr_ne0_even hb4
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hb4 hm ?_
    cases b4V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | forallE _ htyV retV _ =>
    dsimp only [lkExprTag]; rcases hb4 with ⟨_, htye, ret, hCb4, _, hhtye, hret⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCb4 hm ?_
    obtain ⟨h8, he8⟩ := ro_liveExpr_ne0_even hhtye
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hhtye hm ?_
    cases htyV with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | app h1V haV =>
    dsimp only [lkExprTag]; rcases hhtye with ⟨h1e, hae, hCh, hh1e, hhae⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCh hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, haV, R, hRo, hhae, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCh hm ?_
    obtain ⟨h9, he9⟩ := ro_liveExpr_ne0_even hh1e
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hh1e hm ?_
    cases h1V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | app h1fV h1aV =>
    dsimp only [lkExprTag]; rcases hh1e with ⟨h1f, h1a, hCh1, hh1f, hh1a⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCh1 hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, h1aV, R, hRo, hh1a, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCh1 hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, h1fV, R, hRo, hh1f, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCb4 hm ?_
    obtain ⟨h10, he10⟩ := ro_liveExpr_ne0_even hret
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hret hm ?_
    cases retV with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | app eq2V rm1V =>
    dsimp only [lkExprTag]; rcases hret with ⟨eq2, rm1, hCret, heq2, hrm1⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCret hm ?_
    apply wp_call_of_spec; apply hQm; dsimp only [vals, Arg.val, lkScExprIsQuotMkAppRoSpec]
    refine ⟨H, mObj, rm1V, unV, R, hRo, hrm1, hun, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCret hm ?_
    obtain ⟨h11, he11⟩ := ro_liveExpr_ne0_even heq2
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo heq2 hm ?_
    cases eq2V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | app eq1V rm2V =>
    dsimp only [lkExprTag]; rcases heq2 with ⟨eq1, rm2, hCeq2, heq1, hrm2⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCeq2 hm ?_
    apply wp_call_of_spec; apply hQm; dsimp only [vals, Arg.val, lkScExprIsQuotMkAppRoSpec]
    refine ⟨H, mObj, rm2V, unV, R, hRo, hrm2, hun, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCeq2 hm ?_
    obtain ⟨h12, he12⟩ := ro_liveExpr_ne0_even heq1
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo heq1 hm ?_
    cases eq1V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | app eqcV qtV =>
    dsimp only [lkExprTag]; rcases heq1 with ⟨eqc, qt, hCeq1, heqc, hqt⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCeq1 hm ?_
    obtain ⟨h13, he13⟩ := ro_liveExpr_ne0_even hqt
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hqt hm ?_
    cases qtV with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | app qt1V qtaV =>
    dsimp only [lkExprTag]; rcases hqt with ⟨qt1, qta, hCqt, hqt1, hqta⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCqt hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, qtaV, R, hRo, hqta, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCqt hm ?_
    obtain ⟨h14, he14⟩ := ro_liveExpr_ne0_even hqt1
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hqt1 hm ?_
    cases qt1V with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; sym => fsteps; ftactic => exact Or.inl rfl
    | app qtcV qt1aV =>
    dsimp only [lkExprTag]; rcases hqt1 with ⟨qtc, qt1a, hCqt1, hqtc, hqt1a⟩
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCqt1 hm ?_
    apply wp_call_of_spec; apply hBv; dsimp only [vals, Arg.val, lkScExprIsBvarRoSpec]
    refine ⟨H, mObj, qt1aV, R, hRo, hqt1a, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCqt1 hm ?_
    apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, lkScExprIsConst1LvlRoSpec]
    refine ⟨H, mObj, qtcV, R, hRo, hqtc, fun _ => ⟨unV, hun⟩, hm, fun r hr => ?_⟩
    rcases hr with rfl | rfl; · sym => fsteps; ftactic => exact Or.inl rfl
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCeq1 hm ?_
    apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, lkScExprIsConst1LvlRoSpec]
    exact ⟨H, mObj, eqcV, R, hRo, heqc, fun _ => ⟨unV, hun⟩, hm, hQ⟩

theorem ro_liveCInfo_ne0_even {H : LkHeapMap} {ci : BitVec 64} {ciV : LkConstInfo}
    (h : LiveCInfoIn H ci ciV) : ci ≠ 0#64 ∧ (ci &&& 1#64) = 0#64 := by
  have hc : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty ci tag objs sc →
      ci ≠ 0#64 ∧ (ci &&& 1#64) = 0#64 := fun hc => by
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hc
    exact ⟨hne, by unfold isTaggedScalar at hns; simpa using hns⟩
  cases ciV <;> (rcases h with ⟨_, h1, _⟩; exact hc h1)

@[expose] def lkScCheckCanonStd3AxiomRoSpec : Spec [i64, i64] [i32] :=
  fun (_pool, ci, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (ciV : LkConstInfo) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveCInfoIn H ci ciV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_check_canon_std3_axiom_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1RoSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2RoSpec)
    (hPe : Γ.Has "lk_sc_check_propext_type" lkScCheckPropextTypeRoSpec)
    (hQs : Γ.Has "lk_sc_check_quot_sound_type" lkScCheckQuotSoundTypeRoSpec)
    (hCh : Γ.Has "lk_sc_check_choice_type" lkScCheckChoiceTypeRoSpec) :
    ∀ xs m Q X, lkScCheckCanonStd3AxiomRoSpec xs m Q X →
      Func.wp Γ lk_sc_check_canon_std3_axiom.body xs m Q X := by
  dsimp [lk_sc_check_canon_std3_axiom]
  rintro ⟨pool, ci, ⟨⟩⟩ m Q X ⟨H, mObj, ciV, R, hRo, hci, hm, hQ⟩
  unfold Func.wp lk_sc_check_canon_std3_axiom_body
  obtain ⟨hci0, hciE⟩ := ro_liveCInfo_ne0_even hci
  cases ciV with
  | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
    rcases hci with ⟨_, hC, _⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hC hm ?_; sym => fsteps; ftactic => exact Or.inl rfl
  | axInfo av =>
    rcases av with ⟨⟨nmV, lpsV, tyV⟩, isu⟩
    rcases hci with ⟨vp, hCi, cvp, hAv, nm, lps, ty, hCv, hnm, hlps, hty⟩
    obtain ⟨hv0, hvns, _⟩ := liveCtor_extract_lt hAv
    have hvE : (vp &&& 1#64) = 0#64 := by unfold isTaggedScalar at hvns; simpa using hvns
    obtain ⟨hcv0, hcvns, _⟩ := liveCtor_extract_lt hCv
    have hcvE : (cvp &&& 1#64) = 0#64 := by unfold isTaggedScalar at hcvns; simpa using hcvns
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hCi hm ?_; sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCi hm ?_; sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hU8; dsimp only [vals, Arg.val]
      refine ro_ctor_get_u8 hRo hAv hm 0 (by simp) (by simp) (by simp) ?_
      cases isu
      · have hb0 : (BitVec.ofNat 8
            (([if false = true then (1 : UInt8) else 0][0]'(by simp)).toNat)).setWidth 32 = 0#32 :=
          by decide
        rw [hb0]
        sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hAv hm ?_; sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hCv hm ?_
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get1 hRo hCv hm ?_
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get2 hRo hCv hm ?_
        apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1RoSpec]
        refine ⟨H, mObj, nmV, R, hRo, hnm, hm, fun r1 hr1 => ?_⟩
        rcases hr1 with rfl | rfl
        · rcases ro_liveList_step hRo hlps hm with ⟨rfl, rfl⟩ |
            ⟨uhd, utl, unV, _, rfl, hneL, _, hevL, hCL, hun, _⟩
          · sym => fsteps; ftactic => exact Or.inl rfl
          · sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine ro_ctor_tag hRo hCL hm ?_; sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hCL hm ?_
            by_cases hutl : utl = 1#64
            · rw [hutl]; sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get0 hRo hCL hm ?_
              cases unV with
              | anonymous =>
                rw [hun]; sym => fsteps; ftactic => exact Or.inl rfl
              | str _ _ | num _ _ =>
                have ⟨hu0, huE⟩ : uhd ≠ 0#64 ∧ (uhd &&& 1#64) = 0#64 := by
                  rcases hun with ⟨_, _, hCU, _⟩
                  obtain ⟨a, b, _⟩ := liveCtor_extract_lt hCU
                  exact ⟨a, by unfold isTaggedScalar at b; simpa using b⟩
                sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hS2; dsimp only [vals, Arg.val, lkScNameIsStr2RoSpec]
                refine ⟨H, mObj, nmV, R, hRo, hnm, hm, fun r2 hr2 => ?_⟩
                rcases hr2 with rfl | rfl
                · sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hS2; dsimp only [vals, Arg.val, lkScNameIsStr2RoSpec]
                  refine ⟨H, mObj, nmV, R, hRo, hnm, hm, fun r3 hr3 => ?_⟩
                  rcases hr3 with rfl | rfl
                  · sym => fsteps; ftactic => exact Or.inl rfl
                  · sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hCh
                    dsimp only [vals, Arg.val, lkScCheckChoiceTypeRoSpec]
                    exact ⟨H, mObj, tyV, _, R, hRo, hty, hun, hm, hQ⟩
                · sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hQs
                  dsimp only [vals, Arg.val, lkScCheckQuotSoundTypeRoSpec]
                  exact ⟨H, mObj, tyV, _, R, hRo, hty, hun, hm, hQ⟩
            · sym => fsteps; ftactic => exact Or.inl rfl
        · by_cases hl1 : lps = 1#64
          · rw [hl1]; sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hPe; dsimp only [vals, Arg.val, lkScCheckPropextTypeRoSpec]
            exact ⟨H, mObj, tyV, R, hRo, hty, hm, hQ⟩
          · sym => fsteps; ftactic => exact Or.inl rfl
      · have hb1 : (BitVec.ofNat 8
            (([if true = true then (1 : UInt8) else 0][0]'(by simp)).toNat)).setWidth 32 = 1#32 :=
          by decide
        rw [hb1]; sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkCInfoTag : LkConstInfo → BitVec 32
  | .axInfo _ => 0#32
  | .defnInfo _ => 1#32
  | .thmInfo _ => 2#32
  | .opaqueInfo _ => 3#32
  | .quotInfo _ => 4#32
  | .inductInfo _ => 5#32
  | .ctorInfo _ => 6#32
  | .recInfo _ => 7#32

@[expose] def lkScCinfoIsSafeDeclRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, nm, ci, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (nmV : LkName) (ciV : LkConstInfo) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveNameIn H nm nmV ∧ LiveCInfoIn H ci ciV ∧
      (Eq mObj ⋆ R) m ∧ ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_cinfo_is_safe_decl_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hNeq : Γ.Has "lk_name_eq" lkNameEqRoSpec)
    (hQtag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagRoSpec)
    (hAx : Γ.Has "lk_sc_check_canon_std3_axiom" lkScCheckCanonStd3AxiomRoSpec) :
    ∀ xs m Q X, lkScCinfoIsSafeDeclRoSpec xs m Q X →
      Func.wp Γ lk_sc_cinfo_is_safe_decl.body xs m Q X := by
  dsimp [lk_sc_cinfo_is_safe_decl]
  rintro ⟨pool, nm, ci, ⟨⟩⟩ m Q X ⟨H, mObj, nmV, ciV, R, hRo, hnm, hci, hm, hQ⟩
  unfold Func.wp lk_sc_cinfo_is_safe_decl_body
  obtain ⟨hci0, hciE⟩ := ro_liveCInfo_ne0_even hci
  have hnm0 := ro_liveName_ne0 hnm
  have hCtorNeE : ∀ {p : BitVec 64} {tag objs sc},
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc → p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 :=
    fun hc => by
      obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hc
      exact ⟨hne, by unfold isTaggedScalar at hns; simpa using hns⟩
  -- Unify header / cval / cnm extraction across all 8 `LkConstInfo` constructors
  have hExt : ∃ (vp cvp cnm : BitVec 64) (cnmV : LkName),
      (∀ {Q1 : Post [i32]} {X1}, Q1 (lkCInfoTag ciV, ()) m → lkObjTagSpec (ci, ()) m Q1 X1) ∧
      (∀ {Q1 : Post [i64]} {X1}, Q1 (vp, ()) m → lkCtorGetSpec (ci, 0#32, ()) m Q1 X1) ∧
      vp ≠ 0#64 ∧ (vp &&& 1#64) = 0#64 ∧
      (∀ {Q1 : Post [i64]} {X1}, Q1 (cvp, ()) m → lkCtorGetSpec (vp, 0#32, ()) m Q1 X1) ∧
      cvp ≠ 0#64 ∧ (cvp &&& 1#64) = 0#64 ∧
      (∀ {Q1 : Post [i64]} {X1}, Q1 (cnm, ()) m → lkCtorGetSpec (cvp, 0#32, ()) m Q1 X1) ∧
      LiveNameIn H cnm cnmV ∧
      (∀ {v}, ciV = .defnInfo v → ∀ {Q1 : Post [i32]} {X1},
        Q1 ((BitVec.ofNat 8 v.safety.toU8.toNat).setWidth 32, ()) m →
        lkCtorGetU8Spec (vp, 32#32, ()) m Q1 X1) ∧
      (∀ {v}, ciV = .quotInfo v → ∀ {Q1 : Post [i32]} {X1},
        Q1 ((BitVec.ofNat 8 v.kind.toU8.toNat).setWidth 32, ()) m →
        lkCtorGetU8Spec (vp, 8#32, ()) m Q1 X1) ∧
      (∀ {v}, ciV = .inductInfo v → ∀ {Q1 : Post [i32]} {X1},
        Q1 ((BitVec.ofNat 8 (if v.isUnsafe then 1 else 0)).setWidth 32, ()) m →
        lkCtorGetU8Spec (vp, 49#32, ()) m Q1 X1) ∧
      (∀ {v}, ciV = .ctorInfo v → ∀ {Q1 : Post [i32]} {X1},
        Q1 ((BitVec.ofNat 8 (if v.isUnsafe then 1 else 0)).setWidth 32, ()) m →
        lkCtorGetU8Spec (vp, 40#32, ()) m Q1 X1) ∧
      (∀ {v}, ciV = .recInfo v → ∀ {Q1 : Post [i32]} {X1},
        Q1 ((BitVec.ofNat 8 (if v.isUnsafe then 1 else 0)).setWidth 32, ()) m →
        lkCtorGetU8Spec (vp, 57#32, ()) m Q1 X1) := by
    cases ciV with
    | axInfo v =>
      rcases v with ⟨⟨cnmV, _, _⟩, _⟩
      rcases hci with ⟨vp, hCi, cvp, hV, cnm, _, _, hCv, hcnm, _, _⟩
      obtain ⟨hv0, hvE⟩ := hCtorNeE hV; obtain ⟨hcv0, hcvE⟩ := hCtorNeE hCv
      exact ⟨vp, cvp, cnm, cnmV, fun h => ro_ctor_tag hRo hCi hm h,
        fun h => ro_ctor_get0 hRo hCi hm h, hv0, hvE, fun h => ro_ctor_get0 hRo hV hm h,
        hcv0, hcvE, fun h => ro_ctor_get0 hRo hCv hm h, hcnm,
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)),
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h))⟩
    | defnInfo v =>
      rcases v with ⟨⟨cnmV, _, _⟩, _, _, safety, _⟩
      rcases hci with ⟨vp, hCi, cvp, _, _, _, hV, ⟨cnm, _, _, hCv, hcnm, _, _⟩, _, _, _⟩
      obtain ⟨hv0, hvE⟩ := hCtorNeE hV; obtain ⟨hcv0, hcvE⟩ := hCtorNeE hCv
      exact ⟨vp, cvp, cnm, cnmV, fun h => ro_ctor_tag hRo hCi hm h,
        fun h => ro_ctor_get0 hRo hCi hm h, hv0, hvE, fun h => ro_ctor_get0 hRo hV hm h,
        hcv0, hcvE, fun h => ro_ctor_get0 hRo hCv hm h, hcnm,
        (by rintro _ ⟨⟩ _ _ h
            exact ro_ctor_get_u8 hRo hV hm 0 (by simp) (by simp) (by simp)
              (by simpa [List.getElem_cons_zero] using h)),
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)),
        (fun {_} h => (nomatch h))⟩
    | thmInfo v =>
      rcases v with ⟨⟨cnmV, _, _⟩, _, _⟩
      rcases hci with ⟨vp, hCi, cvp, _, _, hV, ⟨cnm, _, _, hCv, hcnm, _, _⟩, _, _⟩
      obtain ⟨hv0, hvE⟩ := hCtorNeE hV; obtain ⟨hcv0, hcvE⟩ := hCtorNeE hCv
      exact ⟨vp, cvp, cnm, cnmV, fun h => ro_ctor_tag hRo hCi hm h,
        fun h => ro_ctor_get0 hRo hCi hm h, hv0, hvE, fun h => ro_ctor_get0 hRo hV hm h,
        hcv0, hcvE, fun h => ro_ctor_get0 hRo hCv hm h, hcnm,
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)),
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h))⟩
    | opaqueInfo v =>
      rcases v with ⟨⟨cnmV, _, _⟩, _, _, _⟩
      rcases hci with ⟨vp, hCi, cvp, _, _, hV, ⟨cnm, _, _, hCv, hcnm, _, _⟩, _, _⟩
      obtain ⟨hv0, hvE⟩ := hCtorNeE hV; obtain ⟨hcv0, hcvE⟩ := hCtorNeE hCv
      exact ⟨vp, cvp, cnm, cnmV, fun h => ro_ctor_tag hRo hCi hm h,
        fun h => ro_ctor_get0 hRo hCi hm h, hv0, hvE, fun h => ro_ctor_get0 hRo hV hm h,
        hcv0, hcvE, fun h => ro_ctor_get0 hRo hCv hm h, hcnm,
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)),
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h))⟩
    | quotInfo v =>
      rcases v with ⟨⟨cnmV, _, _⟩, qk⟩
      rcases hci with ⟨vp, hCi, cvp, hV, cnm, _, _, hCv, hcnm, _, _⟩
      obtain ⟨hv0, hvE⟩ := hCtorNeE hV; obtain ⟨hcv0, hcvE⟩ := hCtorNeE hCv
      exact ⟨vp, cvp, cnm, cnmV, fun h => ro_ctor_tag hRo hCi hm h,
        fun h => ro_ctor_get0 hRo hCi hm h, hv0, hvE, fun h => ro_ctor_get0 hRo hV hm h,
        hcv0, hcvE, fun h => ro_ctor_get0 hRo hCv hm h, hcnm,
        (fun {_} h => (nomatch h)),
        (by rintro _ ⟨⟩ _ _ h
            exact ro_ctor_get_u8 hRo hV hm 0 (by simp) (by simp) (by simp)
              (by simpa [List.getElem_cons_zero] using h)),
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h))⟩
    | inductInfo v =>
      rcases v with ⟨⟨cnmV, _, _⟩, _, _, _, _, _, _, iu, _, _, _, _, _, _⟩
      rcases hci with ⟨vp, hCi, _, cvp, _, _, _, _, _, hV, ⟨cnm, _, _, hCv, hcnm, _, _⟩, _⟩
      obtain ⟨hv0, hvE⟩ := hCtorNeE hV; obtain ⟨hcv0, hcvE⟩ := hCtorNeE hCv
      exact ⟨vp, cvp, cnm, cnmV, fun h => ro_ctor_tag hRo hCi hm h,
        fun h => ro_ctor_get0 hRo hCi hm h, hv0, hvE, fun h => ro_ctor_get0 hRo hV hm h,
        hcv0, hcvE, fun h => ro_ctor_get0 hRo hCv hm h, hcnm,
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)),
        (by rintro _ ⟨⟩ _ _ h
            exact ro_ctor_get_u8 hRo hV hm 1 (by simp) (by simp) (by simp)
              (by cases iu <;> simpa [List.getElem_cons_succ, List.getElem_cons_zero] using h)),
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h))⟩
    | ctorInfo v =>
      rcases v with ⟨⟨cnmV, _, _⟩, _, _, _, _, iu⟩
      rcases hci with ⟨vp, hCi, cvp, _, _, _, _, hV, ⟨cnm, _, _, hCv, hcnm, _, _⟩, _⟩
      obtain ⟨hv0, hvE⟩ := hCtorNeE hV; obtain ⟨hcv0, hcvE⟩ := hCtorNeE hCv
      exact ⟨vp, cvp, cnm, cnmV, fun h => ro_ctor_tag hRo hCi hm h,
        fun h => ro_ctor_get0 hRo hCi hm h, hv0, hvE, fun h => ro_ctor_get0 hRo hV hm h,
        hcv0, hcvE, fun h => ro_ctor_get0 hRo hCv hm h, hcnm,
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)),
        (by rintro _ ⟨⟩ _ _ h
            exact ro_ctor_get_u8 hRo hV hm 0 (by simp) (by simp) (by simp)
              (by cases iu <;> simpa [List.getElem_cons_zero] using h)),
        (fun {_} h => (nomatch h))⟩
    | recInfo v =>
      rcases v with ⟨⟨cnmV, _, _⟩, _, _, _, _, _, _, _, iu⟩
      rcases hci with ⟨vp, hCi, cvp, _, _, _, _, _, _, hV, ⟨cnm, _, _, hCv, hcnm, _, _⟩, _⟩
      obtain ⟨hv0, hvE⟩ := hCtorNeE hV; obtain ⟨hcv0, hcvE⟩ := hCtorNeE hCv
      exact ⟨vp, cvp, cnm, cnmV, fun h => ro_ctor_tag hRo hCi hm h,
        fun h => ro_ctor_get0 hRo hCi hm h, hv0, hvE, fun h => ro_ctor_get0 hRo hV hm h,
        hcv0, hcvE, fun h => ro_ctor_get0 hRo hCv hm h, hcnm,
        (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)), (fun {_} h => (nomatch h)),
        (fun {_} h => (nomatch h)),
        (by rintro _ ⟨⟩ _ _ h
            exact ro_ctor_get_u8 hRo hV hm 1 (by simp) (by simp) (by simp)
              (by cases iu <;> simpa [List.getElem_cons_succ, List.getElem_cons_zero] using h))⟩
  obtain ⟨vp, cvp, cnm, cnmV, hTci, hGci, hv0, hvE, hGv, hcv0, hcvE, hGcv, hcnm,
    hUdef, hUquot, hUind, hUctor, hUrec⟩ := hExt
  have hTagLe : (lkCInfoTag ciV).ult 8#32 = true := by
    cases ciV <;> dsimp only [lkCInfoTag] <;> decide
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine hTci ?_; sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine hGci ?_; sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine hGv ?_; sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine hGcv ?_
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      have hAfter : _J () m := by
        apply hJ; sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hQtag; dsimp only [vals, Arg.val, lkScStdQuotTagRoSpec]
          refine ⟨H, mObj, nmV, R, hRo, hnm, hm, fun qt => ?_⟩
          cases hciEq : ciV with
          | quotInfo qv =>
            dsimp only [lkCInfoTag]; sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hU8; dsimp only [vals, Arg.val]
            refine hUquot hciEq ?_
            by_cases hqt : qt = 0#32
            · rw [hqt]; sym => fsteps; ftactic => exact Or.inl rfl
            · by_cases hqe : qt = (BitVec.ofNat 8 qv.kind.toU8.toNat).setWidth 32 + 1#32
              · rw [hqe]; sym => fsteps; ftactic => exact Or.inr rfl
              · sym => fsteps; ftactic => exact Or.inl rfl
          | axInfo av =>
            dsimp only [lkCInfoTag]
            by_cases hqt : qt = 0#32
            · rw [hqt]; sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hAx
              dsimp only [vals, Arg.val, lkScCheckCanonStd3AxiomRoSpec]
              exact ⟨H, mObj, .axInfo av, R, hRo, hciEq ▸ hci, hm, hQ⟩
            · sym => fsteps; ftactic => exact Or.inl rfl
          | defnInfo dv =>
            dsimp only [lkCInfoTag]
            by_cases hqt : qt = 0#32
            · rw [hqt]; sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hU8; dsimp only [vals, Arg.val]
              refine hUdef hciEq ?_
              cases dv.safety <;>
                (dsimp only [LkDefSafety.toU8]
                 sym => fsteps; ftactic => first | exact Or.inl rfl | exact Or.inr rfl)
            · sym => fsteps; ftactic => exact Or.inl rfl
          | thmInfo _ =>
            dsimp only [lkCInfoTag]
            by_cases hqt : qt = 0#32
            · rw [hqt]; sym => fsteps; ftactic => exact Or.inr rfl
            · sym => fsteps; ftactic => exact Or.inl rfl
          | opaqueInfo _ =>
            dsimp only [lkCInfoTag]
            by_cases hqt : qt = 0#32
            · rw [hqt]; sym => fsteps; ftactic => exact Or.inl rfl
            · sym => fsteps; ftactic => exact Or.inl rfl
          | inductInfo iv =>
            dsimp only [lkCInfoTag]
            by_cases hqt : qt = 0#32
            · rw [hqt]; sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hU8; dsimp only [vals, Arg.val]
              refine hUind hciEq ?_
              cases iv.isUnsafe <;>
                (sym => fsteps; ftactic => first | exact Or.inl rfl | exact Or.inr rfl)
            · sym => fsteps; ftactic => exact Or.inl rfl
          | ctorInfo cv =>
            dsimp only [lkCInfoTag]
            by_cases hqt : qt = 0#32
            · rw [hqt]; sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hU8; dsimp only [vals, Arg.val]
              refine hUctor hciEq ?_
              cases cv.isUnsafe <;>
                (sym => fsteps; ftactic => first | exact Or.inl rfl | exact Or.inr rfl)
            · sym => fsteps; ftactic => exact Or.inl rfl
          | recInfo rv =>
            dsimp only [lkCInfoTag]
            by_cases hqt : qt = 0#32
            · rw [hqt]; sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hU8; dsimp only [vals, Arg.val]
              refine hUrec hciEq ?_
              cases rv.isUnsafe <;>
                (sym => fsteps; ftactic => first | exact Or.inl rfl | exact Or.inr rfl)
            · sym => fsteps; ftactic => exact Or.inl rfl
      clear hJ
      by_cases hceq : cnm = nm
      · rw [hceq]; sym => fsteps_nogrp
      · sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val]
          refine ro_name_eq_step hRo hcnm hnm hm fun r hr => ?_
          rcases hr with rfl | rfl
          · sym => fsteps; ftactic => exact Or.inl rfl
          · sym => fsteps_nogrp

/-! ## 3. Read-Only Name/List Helpers (`lk_sc_name_in_list`, `lk_sc_name_ok`,
`lk_sc_name_list_ok`) & `sfCanonΓL1` Lifts -/

@[expose] def lkScNameInListRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, lps, nm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (lpsV : List LkName) (nmV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧
      LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) lpsV lps ∧
      LiveNameIn H nm nmV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_name_in_list_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNeq : Γ.Has "lk_name_eq" lkNameEqRoSpec) :
    ∀ xs m Q X, lkScNameInListRoSpec xs m Q X →
      Func.wp Γ lk_sc_name_in_list.body xs m Q X := by
  dsimp [lk_sc_name_in_list]
  rintro ⟨pool, lps, nm, ⟨⟩⟩ m Q X ⟨H, mObj, lpsV, nmV, R, hRo, hlps, hnm, hm, hQ⟩
  unfold Func.wp lk_sc_name_in_list_body
  refine wp_while_record (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
    (fun s => (s.1, s.2, ())) (fun s => 256 - s.2.toNat)
    (fun s => s.2.toNat ≤ 256 ∧
      ∃ rem : List LkName,
        LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) rem s.1)
    (fun _ => Eq m) emp
    (fun _L hL => hL (lps, 0#32) m ⟨Nat.zero_le _, lpsV, hlps⟩ (by rw [sep_emp]))
    fun _L ⟨cur, steps⟩ m1 ⟨hsle, rem, hrem⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hsle ⊢
  by_cases hlt : steps.toNat < 256
  · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
    have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rcases ro_liveList_step hRo hrem hm with ⟨rfl, rfl⟩ |
      ⟨hd, tl, a, as, rfl, hne0, hne1, hev, hC, ha, has⟩
    · sym => fsteps; ftactic => exact Or.inl rfl
    · sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_ctor_tag hRo hC hm ?_; sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hm ?_
        have hStep : _L (tl, steps + 1#32, ()) m :=
          ih (tl, steps + 1#32) m (by dsimp only; rw [hs1]; omega)
            ⟨by dsimp only; rw [hs1]; omega, as, has⟩ (by rw [sep_emp])
        by_cases heq : hd = nm
        · rw [heq]; clear ih hStep; sym => fsteps; ftactic => exact Or.inr rfl
        · clear ih; sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val]
            refine ro_name_eq_step hRo ha hnm hm fun r hr => ?_
            rcases hr with rfl | rfl
            · sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get1 hRo hC hm ?_; sym => fsteps
            · clear hStep; sym => fsteps; ftactic => exact Or.inr rfl
  · have hult : steps.ult 256#32 = false := by simp [BitVec.ult, hlt]
    clear ih; sym => fsteps; ftactic => exact Or.inl rfl

@[expose] def lkScNameOkNullRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, blk, nm, ()) m Q _ =>
    blk = 0#64 ∧
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (nmV : LkName) (mObj : Mem 64)
      (R1 R2 : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧ LiveNameIn st.1 nm nmV ∧
      (Eq mObj ⋆ R1) m ∧ (d.mem st envRaw ⋆ R2) m ∧ ∀ r : BitVec 32, Q (r, ()) m

theorem lk_sc_name_ok_null_ro_wp (Γ : Env)
    (hCl : Γ.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanRoSpec) :
    ∀ xs m Q X, lkScNameOkNullRoSpec xs m Q X →
      Func.wp Γ lk_sc_name_ok.body xs m Q X := by
  dsimp [lk_sc_name_ok]
  rintro ⟨pool, envRaw, blk, nm, ⟨⟩⟩ m Q X ⟨rfl, st, d, nmV, mObj, R1, R2, hEnv, hRo, hnm,
    hmRo, hmEnv, hQ⟩
  unfold Func.wp lk_sc_name_ok_body
  have hnm0 := ro_liveName_ne0 hnm
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hCl; dsimp only [vals, Arg.val]
    exact ro_env_is_entry_clean_step hEnv hRo hnm hmRo hmEnv hQ

@[expose] def lkScNameListOkNullRoSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, blk, selfNm, nms, ()) m Q _ =>
    blk = 0#64 ∧
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (nmsV : List LkName) (mObj : Mem 64)
      (R1 R2 : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧
      (selfNm = 0#64 ∨ ∃ sV : LkName, LiveNameIn st.1 selfNm sV) ∧
      LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty) nmsV nms ∧
      (Eq mObj ⋆ R1) m ∧ (d.mem st envRaw ⋆ R2) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_name_list_ok_null_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNeq : Γ.Has "lk_name_eq" lkNameEqRoSpec)
    (hOk : Γ.Has "lk_sc_name_ok" lkScNameOkNullRoSpec) :
    ∀ xs m Q X, lkScNameListOkNullRoSpec xs m Q X →
      Func.wp Γ lk_sc_name_list_ok.body xs m Q X := by
  dsimp [lk_sc_name_list_ok]
  rintro ⟨pool, envRaw, blk, selfNm, nms, ⟨⟩⟩ m Q X
    ⟨rfl, st, d, nmsV, mObj, R1, R2, hEnv, hRo, hSelf, hnms, hmRo, hmEnv, hQ⟩
  unfold Func.wp lk_sc_name_list_ok_body
  refine wp_while_record (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
    (fun s => (s.1, s.2, ())) (fun s => 256 - s.2.toNat)
    (fun s => s.2.toNat ≤ 256 ∧
      ∃ rem : List LkName,
        LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty) rem s.1)
    (fun _ => Eq m) emp
    (fun _L hL => hL (nms, 0#32) m ⟨Nat.zero_le _, nmsV, hnms⟩ (by rw [sep_emp]))
    fun _L ⟨cur, steps⟩ m1 ⟨hsle, rem, hrem⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hsle ⊢
  by_cases hlt : steps.toNat < 256
  · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
    have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rcases ro_liveList_step hRo hrem hmRo with ⟨rfl, rfl⟩ |
      ⟨hd, tl, a, as, rfl, hne0, hne1, hev, hC, ha, has⟩
    · sym => fsteps; ftactic => exact Or.inr rfl
    · sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_ctor_tag hRo hC hmRo ?_; sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hmRo ?_
        have hStep : _L (tl, steps + 1#32, ()) m :=
          ih (tl, steps + 1#32) m (by dsimp only; rw [hs1]; omega)
            ⟨by dsimp only; rw [hs1]; omega, as, has⟩ (by rw [sep_emp])
        clear ih
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jok, ⟨⟩⟩ ⟨hJok, _⟩; dsimp only [Blocks.get] at hJok
          have hPostOk : ∀ okv : BitVec 32, _Jok (okv, ()) m := fun okv => by
            apply hJok
            by_cases hok0 : okv = 0#32
            · rw [hok0]; sym => fsteps; ftactic => exact Or.inl rfl
            · sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get1 hRo hC hmRo ?_; sym => fsteps
          clear hJok
          have hOk1 := hPostOk 1#32
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jelse, ⟨⟩⟩ ⟨hJelse, _⟩; dsimp only [Blocks.get] at hJelse
            have hElse : _Jelse () m := by
              apply hJelse; apply wp_call_of_spec; apply hOk
              dsimp only [vals, Arg.val, lkScNameOkNullRoSpec]
              exact ⟨rfl, st, d, a, mObj, R1, R2, hEnv, hRo, ha, hmRo, hmEnv, fun r => hPostOk r⟩
            clear hJelse
            rcases hSelf with rfl | ⟨sV, hsV⟩
            · sym => fsteps_nogrp
            · have hsNe0 := ro_liveName_ne0 hsV
              by_cases heq : hd = selfNm
              · rw [heq]; sym => fsteps_nogrp; ftactic => exact hPostOk _
              · sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val]
                  refine ro_name_eq_step hRo ha hsV hmRo fun r hr => ?_
                  rcases hr with rfl | rfl
                  · sym => fsteps_nogrp
                  · sym => fsteps_nogrp; ftactic => exact hPostOk _
  · have hult : steps.ult 256#32 = false := by simp [BitVec.ult, hlt]
    clear ih
    by_cases hc1 : cur = 1#64
    · rw [hc1]; sym => fsteps; ftactic => exact Or.inr rfl
    · sym => fsteps; ftactic => exact Or.inl rfl

theorem sfCanonΓL1_has_cinfo_lparams_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) := by
  have hD : List.Sublist ([lk_cval_lparams, lk_cinfo_to_cval] ++ [lk_cinfo_lparams]) lkDecl_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      (["lk_cval_lparams", "lk_cinfo_to_cval", "lk_cinfo_lparams"] : List Sym).contains f.name) rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_cval_lparams, lk_cinfo_to_cval])
    (f := lk_cinfo_lparams)
    (by simpa only [List.nil_append, List.append_nil] using
      std3Clean_sub_l1 (List.nil_sublist _) hD (List.nil_sublist _))
    (by t_kernel_rfl) lk_cinfo_lparams_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_cinfo_lparams_wp _ (sfCanonΓL1_has_cinfo_to_cval ro hnd)
        (sfCanonΓL1_has_cval_lparams ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_type_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2) := by
  have hD : List.Sublist ([lk_cval_type, lk_cinfo_to_cval] ++ [lk_cinfo_type]) lkDecl_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      (["lk_cval_type", "lk_cinfo_to_cval", "lk_cinfo_type"] : List Sym).contains f.name) rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_cval_type, lk_cinfo_to_cval])
    (f := lk_cinfo_type)
    (by simpa only [List.nil_append, List.append_nil] using
      std3Clean_sub_l1 (List.nil_sublist _) hD (List.nil_sublist _))
    (by t_kernel_rfl) lk_cinfo_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_cinfo_type_wp _ (sfCanonΓL1_has_cinfo_to_cval ro hnd)
        (sfCanonΓL1_has_cval_type ro hnd) xs m Q _ hs)

private abbrev axCoreCallees : List Fn :=
  [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_string_size, lk_string_byte_at, lk_name_eq]

private theorem axCore_sub_lt : List.Sublist axCoreCallees lkCoreFullMod.fns := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_string_size,
      lk_string_byte_at] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      (["lk_obj_tag", "lk_ctor_get", "lk_ctor_get_uint8",
        "lk_string_size", "lk_string_byte_at"] : List Sym).contains f.name) rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_eq") rfl
  have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

private theorem sfScAx_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (k : Nat) {f : Fn} {S : Spec f.as f.rs}
    (htake : lkStd3CleanAxiom_fns.take (k + 1) = lkStd3CleanAxiom_fns.take k ++ [f])
    (hlive : (((axCoreCallees ++ lkStd3CleanAxiom_fns.take k) ++ [f]).map Fn.name).all
      FullWpEmbed.sfIsLiveName = true)
    (hwf : f.Wf)
    (hcalls : Module.checkFnsCallsOk []
      ((axCoreCallees ++ lkStd3CleanAxiom_fns.take k).map Fn.sig) [] [f] = true)
    (hnoind : fnNoCallInd f = true) (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub : List.Sublist ((axCoreCallees ++ lkStd3CleanAxiom_fns.take k) ++ [f])
      lkSfRtCoreEnv_fns := by
    have hSc : List.Sublist (lkStd3CleanAxiom_fns.take (k + 1)) lkStd3CleanCache_fns := by
      have h := std3Clean_parts_sub (List.nil_sublist _) (List.take_sublist (k + 1) _)
        (List.nil_sublist _)
      simpa only [List.nil_append, List.append_nil] using h
    have hAll := std3Clean_sub_l1 axCore_sub_lt (List.nil_sublist _) hSc
    rw [htake] at hAll; simpa only [List.append_nil, List.append_assoc] using hAll
  exact sfL1_has_of_sub_d2 ro hnd (callees := axCoreCallees ++ lkStd3CleanAxiom_fns.take k)
    (f := f) hSub hlive hwf hcalls hnoind hxf hwp

theorem sfCanonΓL1_has_sc_cinfo_is_safe_decl_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_cinfo_is_safe_decl" lkScCinfoIsSafeDeclRoSpec := by
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  have hU8 := FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd
  have hSz := FullWpL1Env.sfCanonΓL1_has_string_size ro hnd
  have hBy := FullWpL1Env.sfCanonΓL1_has_string_byte_at ro hnd
  have hNeq := sfCanonΓL1_has_name_eq_ro_gen ro hnd
  have h0 := sfScAx_has ro hnd 0 (f := lk_sc_str_eq_packed) rfl (by t_kernel_rfl)
    lk_sc_str_eq_packed_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_str_eq_packed_ro_wp _ hTag hSz hBy xs m Q _ hs)
  have h1 := sfScAx_has ro hnd 1 (f := lk_sc_name_is_str1) rfl (by t_kernel_rfl)
    lk_sc_name_is_str1_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_name_is_str1_ro_wp _ hTag hGet h0 xs m Q _ hs)
  have h2 := sfScAx_has ro hnd 2 (f := lk_sc_name_is_str2) rfl (by t_kernel_rfl)
    lk_sc_name_is_str2_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_name_is_str2_ro_wp _ hTag hGet h0 h1 xs m Q _ hs)
  have h3 := sfScAx_has ro hnd 3 (f := lk_sc_std_quot_tag) rfl (by t_kernel_rfl)
    lk_sc_std_quot_tag_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_std_quot_tag_ro_wp _ hTag hGet h0 h1 xs m Q _ hs)
  have h4 := sfScAx_has ro hnd 4 (f := lk_sc_lvl_is_one) rfl (by t_kernel_rfl)
    lk_sc_lvl_is_one_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_lvl_is_one_ro_wp _ hTag hGet xs m Q _ hs)
  have h5 := sfScAx_has ro hnd 5 (f := lk_sc_lvl_is_param) rfl (by t_kernel_rfl)
    lk_sc_lvl_is_param_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_lvl_is_param_ro_wp _ hTag hGet hNeq xs m Q _ hs)
  have h6 := sfScAx_has ro hnd 6 (f := lk_sc_lvl_is_max_one_param) rfl (by t_kernel_rfl)
    lk_sc_lvl_is_max_one_param_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_lvl_is_max_one_param_ro_wp _ hTag hGet h4 h5 xs m Q _ hs)
  have h7 := sfScAx_has ro hnd 7 (f := lk_sc_expr_is_bvar) rfl (by t_kernel_rfl)
    lk_sc_expr_is_bvar_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_expr_is_bvar_ro_wp _ hTag hGet xs m Q _ hs)
  have h8 := sfScAx_has ro hnd 8 (f := lk_sc_expr_is_sort_zero) rfl (by t_kernel_rfl)
    lk_sc_expr_is_sort_zero_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_expr_is_sort_zero_ro_wp _ hTag hGet xs m Q _ hs)
  have h9 := sfScAx_has ro hnd 9 (f := lk_sc_expr_is_const1_lvl) rfl (by t_kernel_rfl)
    lk_sc_expr_is_const1_lvl_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_expr_is_const1_lvl_ro_wp _ hTag hGet h1 h4 h5 h6 xs m Q _ hs)
  have h10 := sfScAx_has ro hnd 10 (f := lk_sc_expr_is_quot_mk_app) rfl (by t_kernel_rfl)
    lk_sc_expr_is_quot_mk_app_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_expr_is_quot_mk_app_ro_wp _ hTag hGet h7 h2 h5 xs m Q _ hs)
  have h11 := sfScAx_has ro hnd 11 (f := lk_sc_check_propext_type) rfl (by t_kernel_rfl)
    lk_sc_check_propext_type_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_check_propext_type_ro_wp _ hTag hGet h8 h7 h1 h9 xs m Q _ hs)
  have h12 := sfScAx_has ro hnd 12 (f := lk_sc_check_choice_type) rfl (by t_kernel_rfl)
    lk_sc_check_choice_type_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_check_choice_type_ro_wp _ hTag hGet h5 h7 h9 xs m Q _ hs)
  have h13 := sfScAx_has ro hnd 13 (f := lk_sc_check_quot_sound_type) rfl (by t_kernel_rfl)
    lk_sc_check_quot_sound_type_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_check_quot_sound_type_ro_wp _ hTag hGet h5 h7 h8 h10 h9 xs m Q _ hs)
  have h14 := sfScAx_has ro hnd 14 (f := lk_sc_check_canon_std3_axiom) rfl (by t_kernel_rfl)
    lk_sc_check_canon_std3_axiom_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_sc_check_canon_std3_axiom_ro_wp _ hTag hGet hU8 h1 h2 h11 h13 h12 xs m Q _ hs)
  exact sfScAx_has ro hnd 15 (f := lk_sc_cinfo_is_safe_decl) rfl (by t_kernel_rfl)
    lk_sc_cinfo_is_safe_decl_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_cinfo_is_safe_decl_ro_wp _ hTag hGet hU8 hNeq h3 h14 xs m Q _ hs)

theorem sfCanonΓL1_has_sc_name_in_list_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_in_list" lkScNameInListRoSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hCk : List.Sublist [lk_sc_name_in_list] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_sc_name_in_list") rfl
  have hSc : List.Sublist [lk_sc_name_in_list] lkStd3CleanCache_fns := by
    have h := std3Clean_parts_sub (List.nil_sublist _) (List.nil_sublist _) hCk
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get, lk_name_eq])
    (f := lk_sc_name_in_list)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      std3Clean_sub_l1 hCore (List.nil_sublist _) hSc)
    (by t_kernel_rfl) lk_sc_name_in_list_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_sc_name_in_list_ro_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
        (sfCanonΓL1_has_name_eq_ro_gen ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_sc_name_ok_null_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_ok" lkScNameOkNullRoSpec := by
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hN
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hF : List.Sublist [lk_env_is_entry_clean] lkStd3CleanFlags_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_is_entry_clean") rfl
  have hCk : List.Sublist [lk_sc_name_ok] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_sc_name_ok") rfl
  have hSc : List.Sublist [lk_env_is_entry_clean, lk_sc_name_ok] lkStd3CleanCache_fns := by
    have h := std3Clean_parts_sub hF (List.nil_sublist _) hCk
    simpa only [List.append_nil, List.nil_append, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_eq, lk_env_is_entry_clean])
    (f := lk_sc_name_ok)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      std3Clean_sub_l1 hCore (List.nil_sublist _) hSc)
    (by t_kernel_rfl) lk_sc_name_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_sc_name_ok_null_ro_wp _ (sfCanonΓL1_has_env_is_entry_clean_ro ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_sc_name_list_ok_null_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_list_ok" lkScNameListOkNullRoSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hCk : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_sc_name_ok" || f.name == "lk_sc_name_list_ok") rfl
  have hSc : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok] lkStd3CleanCache_fns := by
    have h := std3Clean_parts_sub (List.nil_sublist _) (List.nil_sublist _) hCk
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_name_eq, lk_sc_name_ok])
    (f := lk_sc_name_list_ok)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      std3Clean_sub_l1 hCore (List.nil_sublist _) hSc)
    (by t_kernel_rfl) lk_sc_name_list_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_sc_name_list_ok_null_ro_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_name_eq_ro_gen ro hnd)
        (sfCanonΓL1_has_sc_name_ok_null_ro ro hnd) xs m Q _ hs)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 ro_mObj_lift
#assert_std3 ro_obj_sep
#assert_std3 ro_ctor_tag
#assert_std3 ro_ctor_get
#assert_std3 ro_ctor_get0
#assert_std3 ro_ctor_get1
#assert_std3 ro_ctor_get2
#assert_std3 ro_ctor_get3
#assert_std3 ro_ctor_get_u8
#assert_std3 ro_liveExpr_ne0_even
#assert_std3 ro_liveName_ne0
#assert_std3 ro_liveExpr_tag_spec
#assert_std3 ro_liveLevel_tag_spec
#assert_std3 ro_liveList_step
#assert_std3 ro_name_eq_step
#assert_std3 ro_env_is_entry_clean_step
#assert_std3 std3Clean_sub_l1
#assert_std3 std3Clean_parts_sub
#assert_std3 ro_liveCInfo_ne0_even
#assert_std3 lkScStrEqPackedRoSpec
#assert_std3 lk_sc_str_eq_packed_ro_wp
#assert_std3 lkScNameIsStr1RoSpec
#assert_std3 lk_sc_name_is_str1_ro_wp
#assert_std3 lkScNameIsStr2RoSpec
#assert_std3 lk_sc_name_is_str2_ro_wp
#assert_std3 lkScStdQuotTagRoSpec
#assert_std3 lk_sc_std_quot_tag_ro_wp
#assert_std3 lkScLvlIsOneRoSpec
#assert_std3 lk_sc_lvl_is_one_ro_wp
#assert_std3 lkScLvlIsParamRoSpec
#assert_std3 lk_sc_lvl_is_param_ro_wp
#assert_std3 lkScLvlIsMaxOneParamRoSpec
#assert_std3 lk_sc_lvl_is_max_one_param_ro_wp
#assert_std3 lkScExprIsBvarRoSpec
#assert_std3 lk_sc_expr_is_bvar_ro_wp
#assert_std3 lkScExprIsSortZeroRoSpec
#assert_std3 lk_sc_expr_is_sort_zero_ro_wp
#assert_std3 lkScExprIsConst1LvlRoSpec
#assert_std3 lk_sc_expr_is_const1_lvl_ro_wp
#assert_std3 lkScExprIsQuotMkAppRoSpec
#assert_std3 lk_sc_expr_is_quot_mk_app_ro_wp
#assert_std3 lkScCheckPropextTypeRoSpec
#assert_std3 lk_sc_check_propext_type_ro_wp
#assert_std3 lkScCheckChoiceTypeRoSpec
#assert_std3 lk_sc_check_choice_type_ro_wp
#assert_std3 lkScCheckQuotSoundTypeRoSpec
#assert_std3 lk_sc_check_quot_sound_type_ro_wp
#assert_std3 lkScCheckCanonStd3AxiomRoSpec
#assert_std3 lk_sc_check_canon_std3_axiom_ro_wp
#assert_std3 lkCInfoTag
#assert_std3 lkScCinfoIsSafeDeclRoSpec
#assert_std3 lk_sc_cinfo_is_safe_decl_ro_wp
#assert_std3 lkScNameInListRoSpec
#assert_std3 lk_sc_name_in_list_ro_wp
#assert_std3 lkScNameOkNullRoSpec
#assert_std3 lk_sc_name_ok_null_ro_wp
#assert_std3 lkScNameListOkNullRoSpec
#assert_std3 lk_sc_name_list_ok_null_ro_wp
#assert_std3 sfCanonΓL1_has_cinfo_lparams_ro
#assert_std3 sfCanonΓL1_has_cinfo_type_ro
#assert_std3 sfCanonΓL1_has_sc_cinfo_is_safe_decl_ro
#assert_std3 sfCanonΓL1_has_sc_name_in_list_ro
#assert_std3 sfCanonΓL1_has_sc_name_ok_null_ro
#assert_std3 sfCanonΓL1_has_sc_name_list_ok_null_ro

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdRo
