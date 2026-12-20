/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBuild
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total-Safety Exact-RC Real-C0 Upgrades — Part 2 (Level Instantiate & Ctor Lifts)

Pure memory-safety exact-RC real-C0 WP upgrades over `LkTwoZoneExtInv` + `LkAlgRcState` for:
1. Exact-RC constructor lifts (`lkAlgRc_level_mk_succ`, `lkAlgRc_list_cons_lvls`,
   `lkAlgRc_expr_mk_sort`, `lkAlgRc_expr_mk_const`),
2. `lk_level_lookup_param` (`lkLevelLookupParamMsSpec`, `lk_level_lookup_param_ms_wp`),
3. `lk_level_instantiate` (`lkLevelInstantiateMsSpec`, `lk_level_instantiate_ms_wp`),
4. `lk_level_list_instantiate` (`lkLevelListInstantiateMsSpec`, `lk_level_list_instantiate_ms_wp`).

Architecture-free (`0` ISA imports), `0` mocks, `0` `sorry`, `100%` `#assert_std3`.
-/

set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  (bytes64_append region_sep_unpack bytes_to_region_sep bytes8_to_cell64 bytes_u64_realloc_eq
   bytes_u64_push_split bytes_u64_push_merge bytes_u64_pop_split)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf lkTwoZoneExt_to_liveHeapInv
   lkTwoZoneExt_unpack_mh)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
  (lkTwoZoneExt_liveName_to_hashAt lkTwoZoneExt_liveLevelList_to_memAt lkExprConstData_eq_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBuild
  (lkLevelSuccData_eq lkExprSortData_eq)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp rc_le_add1 heapReach_mono_root heapReach_of_heapLeOn LiveFootprint
   liveFootprint_reach)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (liveNameIn_upNameAt LkLiveObjAtH LiveLevelsIn liveLevelsIn_mono_on)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
  (liveLevelIn_msStep liveLpsIn_msStep liveLevelsIn_msStep)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermAlgExt2 leaked arch imports: {arch.toList}"

/-! ## 1. Exact-RC Constructor Lifts (`LkTwoZoneExtInv` + `LkAlgRcState`) -/

local fc_simp_set! wpU2 := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk,
  wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_and_eq, wp_let_or_eq,
  wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_zext_eq, wp_let_trunc_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq,
  evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne, evalBool_ult_eq, evalBool_ule_eq,
  evalBool_ugt_eq, evalBool_uge_eq, lift1, lift2, liftCmp, shl_three, cast_eq,
  Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
  Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]

private theorem jnz_t2 {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f2 {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p2 {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np2 {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩

private theorem wp_fwd_join2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private theorem sameRegionsGeom_refl2 (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  SameRegionsGeom.refl regs

private theorem ctor_obj_wf2 {tag nObj nSc cap : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (ht : tag ≤ lkMaxCtorTag) (ho : objs.length = nObj)
    (hno : nObj ≤ lkMaxCtorNumObjs) (hs : sc.length = nSc) (hns : nSc < 256)
    (hAl : lkCtorAlignedSize nObj nSc = 8 + nObj * 8 + nSc)
    (hsz : 8 + nObj * 8 + nSc ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (LkObjPayload.ctor objs sc).Wf (lkMkCtorHdr tag nObj nSc) cap ∧
    LkObjCsSzWf { hdr := lkMkCtorHdr tag nObj nSc, cap := cap, pay := .ctor objs sc } ∧
    (lkMkCtorHdr tag nObj nSc).rc = 1#32 ∧ (lkMkCtorHdr tag nObj nSc).rc ≠ 0#32 ∧
    (lkMkCtorHdr tag nObj nSc).tag.toNat = tag ∧
    (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
  have ht256 : tag < 256 := Nat.lt_of_le_of_lt ht (by decide)
  have ho256 : nObj < 256 := Nat.lt_of_le_of_lt hno (by decide)
  have htagEq : (lkMkCtorHdr tag nObj nSc).tag.toNat = tag := by
    simp [lkMkCtorHdr, Nat.mod_eq_of_lt ht256]
  have hothEq : (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
    simp [lkMkCtorHdr, Nat.mod_eq_of_lt ho256]
  have hcsEq : (lkMkCtorHdr tag nObj nSc).csSz.toNat = 8 + nObj * 8 + nSc := by
    have hlt : 8 + nObj * 8 + nSc < 2 ^ 16 := by unfold lkMaxCtorNumObjs at hno; omega
    dsimp only [lkMkCtorHdr]; rw [hAl, ite_eq_left (by omega)]
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  refine ⟨⟨by rw [htagEq]; exact ht, by rw [hothEq, ho], by rw [ho]; exact hno,
      by rw [ho, hs]; exact hsz, hcap⟩,
    fun _ _ h => by
      cases h; rw [hcsEq, ho, hs]; exact ⟨Nat.le_refl _, hsz⟩,
    rfl, by simp [lkMkCtorHdr], htagEq, hothEq⟩

private theorem bytes_sc64_2 (p v : BitVec 64) : bytes p (scalarToBytes i64 v) = cell64 p v := rfl

private theorem pay_ctor1_u64_2 (p c0 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0] (scalarToBytes i64 d)).atPtr p cap =
      (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  funext m; apply propext
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, scalarToBytes_length,
    array64_cons, array64_nil, sep_emp, bytes_sc64_2]
  have h1 : p + BitVec.ofNat 64 (8 + 1 * 8) = p + 16#64 := rfl
  have h2 : p + BitVec.ofNat 64 (8 + 1 * 8 + 8) = p + 24#64 := rfl
  rw [h1, h2]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem pay_ctor2_0_2 (p c0 c1 : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1] []).atPtr p cap =
      (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ region (p + 24#64) (cap - 24)) := by
  funext m; apply propext
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil,
    array64_cons, array64_nil, sep_emp, bytes_nil]
  have h1 : p + 8#64 + (8 : BitVec 64) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8 + 0) = p + 24#64 := rfl
  rw [h1, h2]

private theorem pay_ctor2_u64_2 (p c0 c1 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1] (scalarToBytes i64 d)).atPtr p cap =
      (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) d ⋆
        region (p + 32#64) (cap - 32)) := by
  funext m; apply propext
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, scalarToBytes_length,
    array64_cons, array64_nil, sep_emp, bytes_sc64_2]
  have h1 : p + 8#64 + (8 : BitVec 64) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = p + 24#64 := rfl
  have h3 : p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8 + i64.bytes) = p + 32#64 := rfl
  rw [h1, h2, h3]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem liveLevelIn_liveObjAt2 {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero => rw [hu]; exact Or.inr (Or.inl (by decide))
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | max _ _ | imax _ _ =>
    rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveNameIn_liveObjAt2 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveLevelsIn_liveObjAt2 {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (h : LiveLevelsIn H p us) : LkLiveObjAtH H p := by
  cases us with
  | nil => rw [h]; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem ctor_tag_len_of_liveExpr {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {e : LkExpr} (he : LiveExprIn (H.insert p eo) p e) :
    eo.hdr.tag.toNat = (lkExprTag e).toNat ∧
    (match e with
     | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => eo.hdr.other.toNat = 1
     | .const _ _ | .app _ _ | .mdata _ _ => eo.hdr.other.toNat = 2
     | .lam _ _ _ _ | .forallE _ _ _ _ | .proj _ _ _ => eo.hdr.other.toNat = 3
     | .letE _ _ _ _ _ => eo.hdr.other.toNat = 4) ∧
    (∃ os sc, eo.pay = .ctor os sc ∧
      (match e with
       | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .app _ _ | .lit _ | .mdata _ _
       | .proj _ _ _ => sc.length = 8
       | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _ => sc.length = 9)) := by
  have ex : ∀ {t os sc}, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t os sc →
      eo.hdr.tag.toNat = t ∧ eo.hdr.other.toNat = os.length ∧ eo.pay = .ctor os sc := fun hc => by
    rcases hc with ⟨_, _, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
    · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
      exact ⟨ht, hoth, hpay⟩
    · cases hp
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨ht, ho, hp⟩ := ex hc
    exact ⟨ht, ho, _, _, hp, by simp [scalarToBytes_length]; rfl⟩
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; obtain ⟨ht, ho, hp⟩ := ex hc
    exact ⟨ht, ho, _, _, hp, by simp [scalarToBytes_length]; rfl⟩
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨ht, ho, hp⟩ := ex hc
    exact ⟨ht, ho, _, _, hp, by simp [scalarToBytes_length]; rfl⟩
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨ht, ho, hp⟩ := ex hc
    exact ⟨ht, ho, _, _, hp, by simp [scalarToBytes_length]; rfl⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; obtain ⟨ht, ho, hp⟩ := ex hc
    exact ⟨ht, ho, _, _, hp, by simp [scalarToBytes_length]; rfl⟩

public section

/-- Exact-RC `lk_level_mk_succ` (`lkLevelMkSuccExtSpec`) on `LkTwoZoneExtInv` + `LkAlgRcState`:
steals `rcAdd1 R u` → `R` (`0#64` on depth overflow/OOM) or `rcAdd1 R r` (success with
`LiveLevelIn H' r (.succ lu) ∧ (LkLevel.succ lu).DepthBounded`). -/
theorem lkAlgRc_level_mk_succ {M : Nat} {rt u : BitVec 64} {lu : LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 R u))
    (hu : LiveLevelIn H u lu) (hdb : lu.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ lu) ∧
        (LkLevel.succ lu).DepthBounded) → Q (r, ()) m') :
    lkLevelMkSuccExtSpec (rt, u, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have huAt := lkLiveHeapInv_extract_level_data hinv hu
  refine ⟨lu.data, huAt, ?_⟩
  by_cases hov : lkLevelMaxDepth < lkLvlDataDepth lu.data + 1
  · rw [ite_eq_left hov]
    exact lkAlgRc_dec hFr hSt hm fun _ H' m' hle hSt' hm' =>
      hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rw [ite_eq_right hov]
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
    · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl2 regs) hm1
      exact lkAlgRc_dec hFr hSt hm1TZ fun _ H' m' hle hSt' hm' =>
        hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
    · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
      have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 1 8, cap := cap,
          pay := .ctor [u] (scalarToBytes i64 (LkLevel.succ lu).data) }
      obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
        ctor_obj_wf2 (tag := 1) (nObj := 1) (nSc := 8) (cap := cap) (objs := [u])
          (sc := scalarToBytes i64 (LkLevel.succ lu).data)
          (by decide) rfl (by decide) (scalarToBytes_length i64 _)
          (by decide) (by decide) h24 hcapLt
      have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
        dsimp only [eo]; rw [pay_ctor1_u64_2, ← lkLevelSuccData_eq lu]; fperm hm1
      obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
        hnone heoWf rfl hm1Pay
      have hListEq : rcAdd1 R u = rcAddList R [u] := by
        funext q; simp only [rcAddList, rcAdd1]
      have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
      have hsucc : LiveLevelIn (H.insert p eo) p (.succ lu) :=
        ⟨u, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveLevelIn_mono hle0 hu⟩
      have hdbS : (LkLevel.succ lu).DepthBounded := by
        have hdp := (lkLevel_data_invariant lu hdb).2.2
        dsimp only [LkLevel.DepthBounded, LkLevel.structDepth] at hdb ⊢; omega
      obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
        (fun _ _ _ _ _ hc => by cases hc) heoCs
        (fun c hc => by simp only [LkObjPayload.children, List.mem_singleton] at hc
                        subst hc; exact liveLevelIn_liveObjAt2 hu)
        (fun e he => by
          obtain ⟨ht, _, _, _, _, _⟩ := ctor_tag_len_of_liveExpr he
          cases e with
          | fvar _ =>
            rcases he with ⟨np, hcF, _⟩
            rcases hcF with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
              exact ⟨Nat.zero_le _, trivial⟩
            · cases hp
          | _ => simp [heoTag, lkExprTag] at ht)
      exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hSt') hmExt
        fun _ => ⟨hle, hsucc, hdbS⟩

/-- Exact-RC `lk_list_cons` (`lkListConsExtSpec`) for `LiveLevelsIn` on `LkTwoZoneExtInv` +
`LkAlgRcState`: steals `rcAdd1 (rcAdd1 R hd) tl` → `R` (`0#64`) or `rcAdd1 R r` (`u :: us`). -/
theorem lkAlgRc_list_cons_lvls {M : Nat} {rt hd tl : BitVec 64} {u : LkLevel} {us : List LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R hd) tl))
    (hhd : LiveLevelIn H hd u) (htl : LiveLevelsIn H tl us)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelsIn H' r (u :: us)) → Q (r, ()) m') :
    lkListConsExtSpec (rt, hd, tl, ()) m Q X := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl2 regs) hm1
    have hSwap : rcAdd1 (rcAdd1 R hd) tl = rcAdd1 (rcAdd1 R tl) hd := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec hFr (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec hFr hSt1 hm2 fun _ H2 m3 hle2 hSt2 hm3 => ?_
    have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have hle2' : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR hle1' (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 (hle1'.trans hle2') (by rw [ite_eq_left rfl]; exact hSt2) hm3
      fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj := { hdr := lkMkCtorHdr 1 2 0, cap := cap, pay := .ctor [hd, tl] [] }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf2 (tag := 1) (nObj := 2) (nSc := 0) (cap := cap) (objs := [hd, tl]) (sc := [])
        (by decide) rfl (by decide) rfl (by decide) (by decide) h24 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor2_0_2]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 R hd) tl = rcAddList R [hd, tl] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hcons : LiveLevelsIn (H.insert p eo) p (u :: us) :=
      ⟨hd, tl, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLevelIn_mono hle0 hhd,
        liveLevelsIn_mono_on hle0.to_on (fun _ _ _ _ => trivial) trivial htl⟩
    obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by
        simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact liveLevelIn_liveObjAt2 hhd
        · exact liveLevelsIn_liveObjAt2 htl)
      (fun e he => by
        obtain ⟨_, _, _, sc, hpay, hsc⟩ := ctor_tag_len_of_liveExpr he
        cases hpay; cases e <;> simp at hsc)
    exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hSt') hmExt
      fun _ => ⟨hle, hcons⟩

/-- Exact-RC `lk_expr_mk_sort` (`lkExprMkSortExtSpec`) on `LkTwoZoneExtInv` + `LkAlgRcState`:
steals `rcAdd1 R u` → `R` (`0#64`) or `rcAdd1 R r` (`LiveExprIn H' r (.sort lu)`). -/
theorem lkAlgRc_expr_mk_sort {M : Nat} {rt u : BitVec 64} {lu : LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 R u))
    (hu : LiveLevelIn H u lu) (hdb : lu.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort lu)) → Q (r, ()) m') :
    lkExprMkSortExtSpec (rt, u, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have huAt := lkLiveHeapInv_extract_level_data hinv hu
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨lu.data, regs, live, rm, R0, huAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl2 regs) hm1
    exact lkAlgRc_dec hFr hSt hm1TZ fun _ H' m' hle hSt' hm' =>
      hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 3 1 8, cap := cap,
        pay := .ctor [u] (scalarToBytes i64 (LkExpr.sort lu).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf2 (tag := 3) (nObj := 1) (nSc := 8) (cap := cap) (objs := [u])
        (sc := scalarToBytes i64 (LkExpr.sort lu).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide) h24 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor1_u64_2, ← lkExprSortData_eq lu]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 R u = rcAddList R [u] := by
      funext q; simp only [rcAddList, rcAdd1]
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hsort : LiveExprIn (H.insert p eo) p (.sort lu) :=
      ⟨u, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLevelIn_mono hle0 hu, hdb⟩
    obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by simp only [LkObjPayload.children, List.mem_singleton] at hc
                      subst hc; exact liveLevelIn_liveObjAt2 hu)
      (fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p; · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hsort; subst heq
        exact ⟨Nat.zero_le _, trivial⟩)
    exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hSt') hmExt
      fun _ => ⟨hle, hsort⟩

/-- Exact-RC `lk_expr_mk_const` (`lkExprMkConstExtSpec`) on `LkTwoZoneExtInv` + `LkAlgRcState`:
steals `rcAdd1 (rcAdd1 R nm) us` → `R` (`0#64`) or `rcAdd1 R r`
(`LiveExprIn H' r (.const nmN usL)`). -/
theorem lkAlgRc_expr_mk_const {M : Nat} {rt nm us : BitVec 64} {nmN : LkName} {usL : List LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R nm) us))
    (hnm : LiveNameIn H nm nmN) (hus : LiveLevelsIn H us usL) (hdb : ∀ u ∈ usL, u.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.const nmN usL)) → Q (r, ()) m') :
    lkExprMkConstExtSpec (rt, nm, us, ()) m Q X := by
  have hNAt := lkTwoZoneExt_liveName_to_hashAt hm hnm
  have hUAt := lkTwoZoneExt_liveLevelList_to_memAt hm hSt.2.2.2.2.2.1 hus
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨nmN.hash, usL.map LkLevel.data, regs, live, rm, R0, hNAt, hUAt, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl2 regs) hm1
    have hSwap : rcAdd1 (rcAdd1 R nm) us = rcAdd1 (rcAdd1 R us) nm := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec hFr (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec hFr hSt1 hm2 fun _ H2 m3 hle2 hSt2 hm3 => ?_
    have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have hle2' : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR hle1' (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 (hle1'.trans hle2') (by rw [ite_eq_left rfl]; exact hSt2) hm3
      fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 4 2 8, cap := cap,
        pay := .ctor [nm, us] (scalarToBytes i64 (LkExpr.const nmN usL).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf2 (tag := 4) (nObj := 2) (nSc := 8) (cap := cap) (objs := [nm, us])
        (sc := scalarToBytes i64 (LkExpr.const nmN usL).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide) h32 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor2_u64_2, ← lkExprConstData_eq_data nmN usL]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 R nm) us = rcAddList R [nm, us] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hconst : LiveExprIn (H.insert p eo) p (.const nmN usL) :=
      ⟨nm, us, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNameIn_mono hle0 hnm,
        liveLevelsIn_mono_on hle0.to_on (fun _ _ _ _ => trivial) trivial hus, hdb⟩
    obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by
        simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact liveNameIn_liveObjAt2 hnm
        · exact liveLevelsIn_liveObjAt2 hus)
      (fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p; · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hconst; subst heq
        exact ⟨Nat.zero_le _, trivial⟩)
    exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hSt') hmExt
      fun _ => ⟨hle, hconst⟩

/-! ## 2. Read-Only `lk_level_lookup_param` on `LkTwoZoneExtInv` + `LkAlgRcState` -/

/-- Exact read-only memory-safety spec of `lk_level_lookup_param` over `LkTwoZoneExtInv` +
`LkAlgRcState`: returns `0#64` or a live `u ∈ lvs` reachable from `vsp`! -/
@[expose] def lkLevelLookupParamMsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_pool, psp, vsp, target, ()) m Q _ =>
    ∃ (M : Nat) (rt : BitVec 64) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (F : Mem 64 → Prop) (lps : List LkName) (lvs : List LkLevel) (tn : LkName),
      LkAlgRcState M H R ∧ LiveLpsIn H psp lps ∧ LiveLevelsIn H vsp lvs ∧
      LiveNameIn H target tn ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r, (r = 0#64 ∨ ∃ u ∈ lvs, LiveLevelIn H r u ∧
        (∀ P, HeapReach H P vsp → HeapReach H P r)) → Q (r, ()) m

theorem lkLevelLookupParamMsSpec_mono : SpecMono lkLevelLookupParamMsSpec := by
  rintro ⟨pool, psp, vsp, target, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, rt, H, R, ext, F, lps, lvs, tn, hSt, hps, hvs, ht, hm, hQ⟩ himp
  exact ⟨M, rt, H, R, ext, F, lps, lvs, tn, hSt, hps, hvs, ht, hm,
    fun r hr => himp _ _ (hQ r hr)⟩

theorem lkLevelLookupParamMsSpec_xfree : lkLevelLookupParamMsSpec.XFree := by xfree

theorem lk_level_lookup_param_ms_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) :
    ∀ xs m Q X, lkLevelLookupParamMsSpec xs m Q X →
      Func.wp Γ lk_level_lookup_param.body xs m Q X := by
  dsimp [lk_level_lookup_param]
  rintro ⟨pool, ps0, vs0, target, ⟨⟩⟩ m Q X
    ⟨M, rt, H, R, ext, F, lps0, lvs0, tn, hSt, hps0, hvs0, ht, hm, hQ0⟩
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hmpz0 : UnivTcDefEqDeltaWpBase.LkHeapMpzWf H := fun p o a s d ls c hp hpay =>
    Nat.lt_trans (hSt.2.2.2.2.1 p o a s d ls c hp hpay) (by decide)
  have htAt := liveNameIn_upNameAt hinv hmpz0 ht
  unfold Func.wp lk_level_lookup_param_body
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkName × List LkLevel)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s => LiveLpsIn H s.1 s.2.2.1 ∧ LiveLevelsIn H s.2.1 s.2.2.2 ∧
      (∀ u ∈ s.2.2.2, u ∈ lvs0) ∧ (∀ P, HeapReach H P vs0 → HeapReach H P s.2.1))
    (fun _ => Eq m) emp
    (fun _L hL => hL (ps0, vs0, lps0, lvs0) m ⟨hps0, hvs0, fun _ h => h, fun _ h => h⟩
      (by rw [sep_emp]))
    fun _L ⟨ps, vs, pns, lvs⟩ m1 ⟨hps, hvs, hsub, hRv⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hps hvs hsub hRv ⊢
  cases pns with
  | nil =>
    have h1 : ps = 1#64 := hps; subst h1; clear ih; fsimp [wpU2]
    exact jnz_np2 (by decide) (hQ0 0#64 (Or.inl rfl))
  | cons p pns' =>
    rcases hps with ⟨hpp, tpp, hcP, hpR, hptR⟩
    have handP : (ps &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq ps).mp hcP.2.1
    cases lvs with
    | nil =>
      have h1 : vs = 1#64 := hvs; subst h1; clear ih; fsimp [wpU2]
      exact jnz_p2 handP (jnz_np2 (by decide) (hQ0 0#64 (Or.inl rfl)))
    | cons v lvs' =>
      rcases hvs with ⟨hpv, tpv, hcV, hvR, hvtR⟩
      have handV : (vs &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq vs).mp hcV.2.1
      have hReachChild : ∀ c ∈ [hpv, tpv], ∀ P, HeapReach H P vs0 → HeapReach H P c :=
        fun c hc P hP =>
        TwoZoneReach.step (hRv P hP) (Or.inl ⟨1, [hpv, tpv], [], hcV, hc⟩)
      fsimp [wpU2]
      refine jnz_p2 handP (jnz_p2 handV ?_)
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok hSt hcP (idx := 0#32) (by simp) hm ?_
      dsimp only [List.getElem_cons_zero]
      apply wp_call_of_spec; apply hNEq
      dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
      refine ⟨p, tn, liveNameIn_upNameAt hinv hmpz0 hpR, htAt, ?_⟩
      by_cases hEq : p = tn
      · rw [ite_eq_left hEq]; fsimp [wpU2]
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok hSt hcV (idx := 0#32) (by simp) hm ?_
        dsimp only [List.getElem_cons_zero]
        exact hQ0 hpv (Or.inr ⟨v, hsub v List.mem_cons_self, hvR,
          hReachChild hpv List.mem_cons_self⟩)
      · rw [ite_eq_right hEq]; fsimp [wpU2]
        refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok hSt hcP (idx := 1#32) (by simp) hm ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok hSt hcV (idx := 1#32) (by simp) hm ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact ih (tpp, tpv, pns', lvs') m (by simp)
          ⟨hptR, hvtR, fun u hu => hsub u (List.mem_cons_of_mem v hu),
            hReachChild tpv (List.mem_cons_of_mem hpv List.mem_cons_self)⟩
          (by rw [sep_emp])

end

/-! ## 3. Exact-RC `lk_level_instantiate` on `LkTwoZoneExtInv` + `LkAlgRcState` -/

private def msLvlTag : LkLevel → BitVec 32
  | .zero => 0#32 | .succ _ => 1#32 | .max _ _ => 2#32
  | .imax _ _ => 3#32 | .param _ => 4#32 | .mvar _ => 5#32

private theorem msLvl_depthBounded_succ {a : LkLevel} (h : (LkLevel.succ a).DepthBounded) :
    a.DepthBounded := by dsimp [LkLevel.DepthBounded, LkLevel.structDepth] at h ⊢; omega

private theorem msLvl_depthBounded_max {a b : LkLevel} (h : (LkLevel.max a b).DepthBounded) :
    a.DepthBounded ∧ b.DepthBounded := by
  dsimp [LkLevel.DepthBounded, LkLevel.structDepth] at h ⊢
  simp only [Nat.max_def] at h; split at h <;> omega

private theorem msLvl_depthBounded_imax {a b : LkLevel} (h : (LkLevel.imax a b).DepthBounded) :
    a.DepthBounded ∧ b.DepthBounded := by
  dsimp [LkLevel.DepthBounded, LkLevel.structDepth] at h ⊢
  simp only [Nat.max_def] at h; split at h <;> omega

private theorem msLvl_step_trans {M : Nat} {H0 H1 H2 : LkHeapMap} {R0 R1 : BitVec 64 → Nat}
    (hSt0 : LkAlgRcState M H0 R0) (hRle : ∀ p, R0 p ≤ R1 p)
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H2 := by
  have hfp : LiveFootprint H0 (HeapReach H0 (rcSupp R0)) :=
    liveFootprint_reach hSt0.2.1 hSt0.2.2.2.2.2.2.2
  have h12' : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H1 H2 :=
    h12.anti fun q hq =>
      heapReach_mono_root (fun x hx => by unfold rcSupp at *; have := hRle x; omega) q
        (heapReach_of_heapLeOn hfp h01 (fun _ h => TwoZoneReach.root h) q hq)
  exact h01.trans h12'

private theorem msLvl_step_mono_heap {H0 H1 H2 : LkHeapMap} {R0 : BitVec 64 → Nat}
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1) (h12 : H1 ⊆_heap H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H2 :=
  h01.trans h12.to_on

private theorem msLvl_liveLevel_step {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {p : BitVec 64} {u : LkLevel}
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
    (hR : HeapReach H0 (rcSupp R0) p) (hu : LiveLevelIn H0 p u) : LiveLevelIn H p u :=
  liveLevelIn_mono_on h01 (heapClosed_reach H0 _) hR hu

private theorem msLvl_reach_step {M : Nat} {H0 H1 : LkHeapMap} {R0 R1 : BitVec 64 → Nat}
    {p : BitVec 64} (hSt0 : LkAlgRcState M H0 R0) (hRle : ∀ q, R0 q ≤ R1 q)
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hp : HeapReach H0 (rcSupp R0) p) : HeapReach H1 (rcSupp R1) p :=
  heapReach_mono_root (fun x hx => by unfold rcSupp at *; have := hRle x; omega) p
    (heapReach_of_heapLeOn (liveFootprint_reach hSt0.2.1 hSt0.2.2.2.2.2.2.2) h01
      (fun _ h => TwoZoneReach.root h) p hp)

private theorem msLvl_reach_child_back {M : Nat} {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {p c : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hSt0 : LkAlgRcState M H0 R0) (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
    (hpR : HeapReach H0 (rcSupp R0) p)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hmem : c ∈ objs) :
    HeapReach H0 (rcSupp R0) c := by
  have hlive0 := (liveFootprint_reach hSt0.2.1 hSt0.2.2.2.2.2.2.2).1 p hpR
  rcases hlive0 with h0 | hsc | ⟨o0, ho0⟩
  · exact absurd h0 hc.1
  · rw [hc.2.1] at hsc; cases hsc
  · rcases hc with ⟨hp0, hns, ⟨o1, ho1, ht1, hot1, hp1⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨o0', ho0', hpe', ht', hot', _⟩ := h01 p o0 hpR ho0
      have := Option.some.inj (ho0'.symm.trans ho1); subst this
      exact TwoZoneReach.step hpR (Or.inl ⟨tag, objs, sc,
        ⟨hp0, hns, Or.inl ⟨o0, ho0, by rw [← ht']; exact ht1,
          by rw [← hot']; exact hot1, hpe'.symm.trans hp1⟩⟩, hmem⟩)
    · cases hp

private theorem msLvl_extFramed_insert_bytes {ext0 : AllocMap} {p : BitVec 64} {cap : Nat}
    {bs : List UInt8} {F : Mem 64 → Prop} (hFr : LkExtFramed ext0 F) (hpos : 0 < bs.length) :
    LkExtFramed (ext0.insert p cap) (bytes p bs ⋆ F) :=
  lkExtFramed_insert (fun _ hm => region_mem_base (by omega) (bytes_to_region hm)) hFr

private theorem tz_level_tag_ok {M : Nat} {rt p : BitVec 64} {u : LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgRcState M H R) (hu : LiveLevelIn H p u)
    (hne : u ≠ .zero) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (msLvlTag u, ()) m) : lkObjTagSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hC : ∃ objs sc, LkTwoZoneCtor H LkPersistMap.empty p (msLvlTag u).toNat objs sc := by
    cases u with
    | zero => exact absurd rfl hne
    | succ _ | param _ | mvar _ => rcases hu with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
    | max _ _ | imax _ _ => rcases hu with ⟨_, _, hc, _, _⟩; exact ⟨_, _, hc⟩
  obtain ⟨_, _, _, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩ := hC
  · obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr hinv ho
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨o.hdr, R0, hR0, ?_⟩
    rw [show o.hdr.tag.setWidth 32 = msLvlTag u by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans o.hdr.tag.isLt (by decide)), ht]]
    exact hQ
  · cases hp

private theorem tz_level_has_param_ok {M : Nat} {rt p : BitVec 64} {u : LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgRcState M H R) (hu : LiveLevelIn H p u)
    (hdb : u.DepthBounded) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if u.structHasParam then 1#32 else 0#32, ()) m) :
    lkLevelHasParamSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hAt := lkLiveHeapInv_extract_level_data hinv hu
  dsimp only [lkLevelHasParamSpec, lkLevelDataSpec, lkLevelDataAt] at hAt ⊢
  by_cases hsc : isTaggedScalar p = true
  · rw [ite_eq_left hsc] at hAt ⊢; rw [← hAt, (lkLevel_data_invariant u hdb).2.1]; exact hQ
  · rw [ite_eq_right hsc] at hAt ⊢
    obtain ⟨hdr, R0, hR0⟩ := hAt
    refine ⟨hdr, u.data, R0, hR0, ?_⟩
    rw [(lkLevel_data_invariant u hdb).2.1]; exact hQ

private structure MsLvlFrame where
  orig  : LkLevel
  origp : BitVec 64
  st    : Nat
  lhs   : BitVec 64
  lhsL  : LkLevel

private def MsLvlFrame.words (fr : MsLvlFrame) : List (BitVec 64) :=
  [fr.origp, BitVec.ofNat 64 fr.st, fr.lhs]

private def MsLvlFrame.owned (fr : MsLvlFrame) : List (BitVec 64) :=
  if fr.st = 2 then [fr.lhs] else []

private def msLvlFramesWords (frs : List MsLvlFrame) : List (BitVec 64) :=
  frs.flatMap MsLvlFrame.words

private def msLvlFramesOwned (frs : List MsLvlFrame) : List (BitVec 64) :=
  frs.flatMap MsLvlFrame.owned

private theorem msLvlFramesWords_len (frs : List MsLvlFrame) :
    (msLvlFramesWords frs).length = 3 * frs.length := by
  induction frs with
  | nil => rfl
  | cons f fs ih =>
    change (f.words ++ msLvlFramesWords fs).length = 3 * (fs.length + 1)
    rw [List.length_append, ih]; simp [MsLvlFrame.words]; omega

private theorem msLvlFramesWords_rev_cons (fr : MsLvlFrame) (rest : List MsLvlFrame) :
    msLvlFramesWords (fr :: rest).reverse = msLvlFramesWords rest.reverse ++ fr.words := by
  simp [msLvlFramesWords, List.flatMap_append]

private theorem bytes64_msLvl_pop (fr : MsLvlFrame) (rest : List MsLvlFrame) (tl : List UInt8) :
    bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ tl =
      bytes64 (msLvlFramesWords rest.reverse) ++ (bytes64 fr.words ++ tl) := by
  rw [msLvlFramesWords_rev_cons, bytes64_append, List.append_assoc]

private def msLvlDfsWork : LkLevel → Nat
  | .zero | .param _ | .mvar _ => 2
  | .succ a => 3 + msLvlDfsWork a
  | .max a b | .imax a b => 5 + msLvlDfsWork a + msLvlDfsWork b

private def msLvlFrameWork (u : LkLevel) (st : Nat) : Nat :=
  match u with
  | .succ _ => 2
  | .max _ b | .imax _ b => if st = 1 then 4 + msLvlDfsWork b else 2
  | _ => 0

private def msLvlStackWork : List MsLvlFrame → Nat
  | [] => 0
  | fr :: rest => msLvlFrameWork fr.orig fr.st + msLvlStackWork rest

private def msLvlCurRc (R0 : BitVec 64 → Nat) (frs : List MsLvlFrame)
    (oom hasRes : BitVec 32) (res : BitVec 64) : BitVec 64 → Nat :=
  if oom = 0#32 ∧ hasRes = 1#32 then rcAdd1 (rcAddList R0 (msLvlFramesOwned frs)) res
  else rcAddList R0 (msLvlFramesOwned frs)

private theorem msLvlCurRc_ge (R0 : BitVec 64 → Nat) (frs : List MsLvlFrame)
    (oom hasRes : BitVec 32) (res : BitVec 64) (p : BitVec 64) :
    R0 p ≤ msLvlCurRc R0 frs oom hasRes res p := by
  unfold msLvlCurRc; split
  · exact Nat.le_trans (rcAddList_ge_base R0 _ p) (rc_le_add1 _ _ p)
  · exact rcAddList_ge_base R0 _ p

private def MsLvlFrame.Wf (H0 H : LkHeapMap) (R0 : BitVec 64 → Nat) (fr : MsLvlFrame) : Prop :=
  LiveLevelIn H fr.origp fr.orig ∧ fr.orig.DepthBounded ∧ HeapReach H0 (rcSupp R0) fr.origp ∧
  match fr.orig with
  | .succ _ => fr.st = 0
  | .max _ _ | .imax _ _ =>
    fr.st = 1 ∨ (fr.st = 2 ∧ LiveLevelIn H fr.lhs fr.lhsL ∧ fr.lhsL.DepthBounded)
  | _ => False

private def MsLvlFrame.expectChild (fr : MsLvlFrame) : LkLevel :=
  match fr.orig with
  | .succ a => a
  | .max a b | .imax a b => if fr.st = 1 then a else b
  | u => u

private def MsLvlFramesOk (H0 H : LkHeapMap) (R0 : BitVec 64 → Nat) :
    List MsLvlFrame → LkLevel → Prop
  | [], _ => True
  | fr :: rest, topL =>
    fr.Wf H0 H R0 ∧ fr.expectChild = topL ∧ MsLvlFramesOk H0 H R0 rest fr.orig

private theorem msLvlFramesOk_step {M : Nat} {H0 H1 H2 : LkHeapMap}
    {R0 : BitVec 64 → Nat} {frs : List MsLvlFrame} {topL : LkLevel}
    {Rcur : BitVec 64 → Nat}
    (hSt0 : LkAlgRcState M H0 R0) (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hRle : ∀ p, rcAddList R0 (msLvlFramesOwned frs) p ≤ Rcur p)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp Rcur)) H1 H2)
    (hOk : MsLvlFramesOk H0 H1 R0 frs topL) : MsLvlFramesOk H0 H2 R0 frs topL := by
  induction frs generalizing topL with
  | nil => trivial
  | cons fr rest ih =>
    rcases hOk with ⟨⟨horig, hdb, hRorig, hst⟩, hexp, hrest⟩
    have hR0le : ∀ p, R0 p ≤ Rcur p := fun p =>
      Nat.le_trans (rcAddList_ge_base R0 _ p) (hRle p)
    have hRorig1 : HeapReach H1 (rcSupp Rcur) fr.origp :=
      msLvl_reach_step hSt0 hR0le h01 hRorig
    have horig2 : LiveLevelIn H2 fr.origp fr.orig :=
      liveLevelIn_mono_on h12 (heapClosed_reach H1 _) hRorig1 horig
    have hrestLe : ∀ p, rcAddList R0 (msLvlFramesOwned rest) p ≤ Rcur p := fun p => by
      have h1 : rcAddList R0 (msLvlFramesOwned rest) p ≤
          rcAddList R0 (msLvlFramesOwned (fr :: rest)) p := by
        simp only [msLvlFramesOwned, List.flatMap_cons, rcAddList_eval, List.count_append]; omega
      exact Nat.le_trans h1 (hRle p)
    refine ⟨⟨horig2, hdb, hRorig, ?_⟩, hexp, ih hrestLe hrest⟩
    cases ho : fr.orig with
    | succ _ => rw [ho] at hst; exact hst
    | max _ _ | imax _ _ =>
      rw [ho] at hst; rcases hst with h1 | ⟨h2, hlhs, hlhsDb⟩
      · exact Or.inl h1
      · right; refine ⟨h2, ?_, hlhsDb⟩
        have hRlhs : HeapReach H1 (rcSupp Rcur) fr.lhs := TwoZoneReach.root (by
          have hle := hRle fr.lhs
          simp only [msLvlFramesOwned, List.flatMap_cons, MsLvlFrame.owned, h2, ↓reduceIte,
            rcAddList_eval, List.count_append, List.count_singleton, beq_self_eq_true] at hle
          unfold rcSupp; omega)
        exact liveLevelIn_mono_on h12 (heapClosed_reach H1 _) hRlhs hlhs
    | _ => rw [ho] at hst; exact False.elim hst

private structure MsLvlLoopSt where
  cap    : BitVec 64
  stk    : BitVec 64
  top    : BitVec 64
  cur    : BitVec 64
  hasRes : BitVec 32
  res    : BitVec 64
  oom    : BitVec 32
  H      : LkHeapMap
  stkCap : Nat
  frames : List MsLvlFrame
  tail   : List UInt8
  topL   : LkLevel
  resL   : LkLevel

private abbrev MsLvlLoopTs : List Ty := [i64, i64, i64, i64, i32, i64, i32]

private def MsLvlLoopSt.proj (s : MsLvlLoopSt) : Tup Val MsLvlLoopTs :=
  (s.cap, s.stk, s.top, s.cur, s.hasRes, s.res, s.oom, ())

private def MsLvlLoopSt.meas (s : MsLvlLoopSt) : Nat :=
  if s.oom ≠ 0#32 then 0
  else 1 + msLvlStackWork s.frames + (if s.hasRes = 0#32 then msLvlDfsWork s.topL else 1)

private def MsLvlLoopInv (M : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap)
    (s : MsLvlLoopSt) : Prop :=
  LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 s.H ∧
  LkAlgRcState M s.H (msLvlCurRc R0 s.frames s.oom s.hasRes s.res) ∧
  s.stk ≠ 0#64 ∧ ext0 s.stk = none ∧ s.frames.length = s.top.toNat ∧
  s.top.toNat ≤ s.cap.toNat ∧ 0 < s.cap.toNat ∧ s.cap.toNat ≤ 0x01000000 ∧
  24 * s.cap.toNat ≤ s.stkCap ∧ s.stkCap < 2 ^ 64 ∧ s.stk.toNat + s.stkCap < 2 ^ 64 ∧
  24 * s.frames.length + s.tail.length = s.stkCap ∧
  (∀ f ∈ s.frames, f.st ≤ 2) ∧
  (s.oom = 0#32 ∨ s.oom = 1#32) ∧
  (s.oom = 0#32 →
    (s.hasRes = 0#32 ∨ s.hasRes = 1#32) ∧
    MsLvlFramesOk H0 s.H R0 s.frames s.topL ∧
    (s.hasRes = 0#32 →
      LiveLevelIn s.H s.cur s.topL ∧ s.topL.DepthBounded ∧ HeapReach H0 (rcSupp R0) s.cur) ∧
    (s.hasRes = 1#32 → LiveLevelIn s.H s.res s.resL ∧ s.resL.DepthBounded))

private def MsLvlLoopMem (rt : BitVec 64) (ext0 : AllocMap) (F : Mem 64 → Prop)
    (s : MsLvlLoopSt) : Mem 64 → Prop :=
  LkTwoZoneExtInv rt s.H LkPersistMap.empty (ext0.insert s.stk s.stkCap) ⋆
    bytes s.stk (bytes64 (msLvlFramesWords s.frames.reverse) ++ s.tail) ⋆ F

private theorem bv64_w3_off0 (stk top : BitVec 64) :
    stk + (top * (3 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (8 * (3 * top.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod,
    show (3 : BitVec 64).toNat = 3 from rfl, show (8 : BitVec 64).toNat = 8 from rfl]
  congr 1; omega

private theorem bv64_w3_off (stk top : BitVec 64) (j : Nat) :
    stk + (top * (3 : BitVec 64) + BitVec.ofNat 64 j) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (8 * (3 * top.toNat + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod,
    show (3 : BitVec 64).toNat = 3 from rfl, show (8 : BitVec 64).toNat = 8 from rfl]
  congr 1; omega

private theorem bv64_stk3_realloc2 {cap : BitVec 64} (hpos : 0 < cap.toNat)
    (hle : cap.toNat ≤ 0x01000000) :
    (cap <<< (1 : Nat)).toNat = 2 * cap.toNat ∧
    (cap <<< (1 : Nat)).ule cap = false ∧
    ((cap <<< (1 : Nat)) * (24 : BitVec 64)).toNat = 24 * (2 * cap.toNat) ∧
    (cap <<< (1 : Nat)) * (24 : BitVec 64) ≠ 0#64 := by
  have hsh : (cap <<< (1 : Nat)).toNat = 2 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hnsz : ((cap <<< (1 : Nat)) * (24 : BitVec 64)).toNat = 24 * (2 * cap.toNat) := by
    rw [BitVec.toNat_mul, hsh, show (24 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hsh, by unfold BitVec.ule; rw [hsh]; simp; omega, hnsz, fun h => by
    have := congrArg BitVec.toNat h; rw [hnsz] at this; simp at this; omega⟩

private theorem msLvl_stk3_load {stk : BitVec 64} {fr : MsLvlFrame} {rest : List MsLvlFrame}
    {tl : List UInt8} {G : Mem 64 → Prop} {m : Mem 64} (j : Nat) (v : BitVec 64) (hj : j < 3)
    (hv : fr.words[j]'(by simp [MsLvlFrame.words]; omega) = v)
    (hfit : 24 * (rest.length + 1) + tl.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ tl) ⋆ G) m)
    {p : BitVec 64} (hp : p = stk + BitVec.ofNat 64 (8 * (3 * rest.length + j)))
    {Q : BitVec 64 → Prop} (hk : Q v) :
    ∃ x, loadVal m i64 p = some x ∧ Q x := by
  have hws := msLvlFramesWords_len rest.reverse; rw [List.length_reverse] at hws
  have hlenAll : (msLvlFramesWords (fr :: rest).reverse).length = 3 * rest.length + 3 := by
    rw [msLvlFramesWords_len, List.length_reverse, List.length_cons]; omega
  have hidx : 3 * rest.length + j < (msLvlFramesWords (fr :: rest).reverse).length := by omega
  have hget : (msLvlFramesWords (fr :: rest).reverse)[3 * rest.length + j]'hidx = v := by
    simp only [msLvlFramesWords_rev_cons]
    rw [List.getElem_append_right (by omega)]
    have : 3 * rest.length + j - (msLvlFramesWords rest.reverse).length = j := by omega
    simpa [this] using hv
  have hsp := bytes64_split_word (k := 3 * rest.length + j) hidx (by omega) hm
  rw [hget] at hsp
  exact ⟨v, hp ▸ loadVal_cell64 (by fperm hsp : (cell64 _ v ⋆ _) m), hk⟩

private theorem msLvl_stk3_store_top {stk : BitVec 64} {fr fr' : MsLvlFrame}
    {rest : List MsLvlFrame} {tl : List UInt8} {G : Mem 64 → Prop} {m : Mem 64}
    (j : Nat) (v : BitVec 64) (hj : j < 3)
    (hset : fr.words.set j v = fr'.words)
    (hfit : 24 * (rest.length + 1) + tl.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ tl) ⋆ G) m)
    {p : BitVec 64} (hp : p = stk + BitVec.ofNat 64 (8 * (3 * rest.length + j))) :
    storeOk m i64 p ∧
    (bytes stk (bytes64 (msLvlFramesWords (fr' :: rest).reverse) ++ tl) ⋆ G)
      (storeMem m i64 p v) := by
  have hws := msLvlFramesWords_len rest.reverse; rw [List.length_reverse] at hws
  have hlenAll : (msLvlFramesWords (fr :: rest).reverse).length = 3 * rest.length + 3 := by
    rw [msLvlFramesWords_len, List.length_reverse, List.length_cons]; omega
  have hidx : 3 * rest.length + j < (msLvlFramesWords (fr :: rest).reverse).length := by omega
  have hsp := bytes64_split_word (k := 3 * rest.length + j) hidx (by omega) hm
  rw [hp]
  obtain ⟨hok, hm1⟩ := store_cell64 v (by fperm hsp : (cell64 _ _ ⋆ _) m)
  refine ⟨hok, ?_⟩
  have hmg := bytes64_merge_word (base := stk) (ws := msLvlFramesWords (fr :: rest).reverse)
    (tail := tl) (k := 3 * rest.length + j) (v := v) hidx (by omega) (by fperm hm1)
  have hsetAll : (msLvlFramesWords (fr :: rest).reverse).set (3 * rest.length + j) v =
      msLvlFramesWords (fr' :: rest).reverse := by
    rw [msLvlFramesWords_rev_cons, msLvlFramesWords_rev_cons, List.set_append]
    rw [ite_eq_right (by omega),
      show 3 * rest.length + j - (msLvlFramesWords rest.reverse).length = j by omega, hset]
  rwa [hsetAll] at hmg

private theorem msLvl_push1 {stk p v : BitVec 64} {ws : List (BitVec 64)} {tl : List UInt8}
    {G : Mem 64 → Prop} {m : Mem 64} (htl : 8 ≤ tl.length)
    (hfit : 8 * ws.length + tl.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 ws ++ tl) ⋆ G) m)
    (hp : p = stk + BitVec.ofNat 64 (8 * ws.length)) :
    storeOk m i64 p ∧
    (bytes stk (bytes64 (ws ++ [v]) ++ tl.drop 8) ⋆ G) (storeMem m i64 p v) := by
  obtain ⟨_, hsp⟩ := bytes_u64_push_split (stk := stk) (xs := ws) (tail := tl) (F := G)
    htl (Nat.le_of_lt hfit) hm
  rw [hp]; obtain ⟨hok, hm1⟩ := store_cell64 v (by fperm hsp : (cell64 _ _ ⋆ _) m)
  refine ⟨hok, bytes_u64_push_merge (by rw [List.length_drop]; omega) (by fperm hm1)⟩

private theorem msLvl_pop_arith {fr : MsLvlFrame} {rest : List MsLvlFrame} {top : BitVec 64}
    {tl : List UInt8} {stkCap : Nat}
    (hfl : rest.length + 1 = top.toNat) (htot : 24 * (rest.length + 1) + tl.length = stkCap) :
    (top - 1#64).toNat = rest.length ∧
    24 * rest.length + (bytes64 fr.words ++ tl).length = stkCap := by
  refine ⟨by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
          by rw [List.length_append, bytes64_length]; simp [MsLvlFrame.words]; omega⟩

private theorem rcAddList_cons_owned_ne2 (R0 : BitVec 64 → Nat) (fr : MsLvlFrame)
    (rest : List MsLvlFrame) (h : fr.st ≠ 2) :
    rcAddList R0 (msLvlFramesOwned (fr :: rest)) = rcAddList R0 (msLvlFramesOwned rest) := by
  simp [msLvlFramesOwned, MsLvlFrame.owned, h]

private theorem rcAddList_cons_owned_eq2 (R0 : BitVec 64 → Nat) (fr : MsLvlFrame)
    (rest : List MsLvlFrame) (h : fr.st = 2) :
    rcAddList R0 (msLvlFramesOwned (fr :: rest)) =
      rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs := by
  funext q; simp only [msLvlFramesOwned, List.flatMap_cons, MsLvlFrame.owned, h, ↓reduceIte,
    rcAddList_eval, rcAdd1, List.count_append]
  by_cases hq : q = fr.lhs
  · subst hq; simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte]; omega
  · have hc0 : List.count q [fr.lhs] = 0 := List.count_eq_zero.mpr (by simp [hq])
    rw [hc0, ite_eq_right hq]; omega

private theorem msLvl_after_loop_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    {M : Nat} {rt : BitVec 64} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext0 : AllocMap} {F : Mem 64 → Prop} {st : MsLvlLoopSt} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgRcState M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hinv : MsLvlLoopInv M H0 R0 ext0 st)
    (hdone : st.oom = 0#32 → st.frames = [] ∧ st.hasRes = 1#32)
    (hm : MsLvlLoopMem rt ext0 F st m)
    (hQ0 : ∀ r H' m', LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      LkAlgRcState M H' (if r = 0#64 then R0 else rcAdd1 R0 r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → ∃ u', LiveLevelIn H' r u' ∧ u'.DepthBounded) → Q (r, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun _Js => .cons (fun p =>
        .call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var st.stk, ()) fun _ =>
          .ret (.var p.2.1, ())) .nil) fun Jd =>
        .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var st.oom, .imm 0, ())) fun c =>
          .jnz (.var c.1)
            (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
              .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var p.1, .imm 0, ())) fun c1 =>
                .jnz (.var c1.1)
                  (.let_ (Op.mk (.sub i64) (.var p.1, .imm 1, ())) fun tp1 =>
                   .let_ (Op.mk (.mul i64) (.var tp1.1, .imm 3, ())) fun b =>
                   .group (sig := [[]]) (fun _J1 => .cons (fun _ =>
                     .jump Js.1 (.var tp1.1, ())) .nil) fun J1 =>
                     .let_ (Op.mk (.add i64) (.var b.1, .imm 1, ())) fun b1 =>
                     .let_ (Op.mk (.mul i64) (.var b1.1, .imm 8, ())) fun o1 =>
                     .let_ (Op.mk (.add i64) (.var st.stk, .var o1.1, ())) fun a1 =>
                     .load i64 (.var a1.1) fun stv =>
                     .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var stv, .imm 2, ())) fun c2 =>
                       .jnz (.var c2.1)
                         (.let_ (Op.mk (.add i64) (.var b.1, .imm 2, ())) fun b2 =>
                          .let_ (Op.mk (.mul i64) (.var b2.1, .imm 8, ())) fun o2 =>
                          .let_ (Op.mk (.add i64) (.var st.stk, .var o2.1, ())) fun a2 =>
                          .load i64 (.var a2.1) fun lhs =>
                          .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var lhs, ())
                            fun _ => .jump J1.1 ())
                         (.jump J1.1 ()))
                  (.jump Jd.1 (.var p.1, .imm 0, ()))) .nil) fun Js =>
              .jump Js.1 (.var st.top, ()))
            (.jump Jd.1 (.var st.top, .var st.res, ()))) m := by
  rcases hinv with ⟨h01, hStC, hstk0, hstkNone, hflen, _, hcapPos, _, hstkCapLe, hstkCapLt,
    hstkFit, htotLen, hfrStLe, hoomOr, hok⟩
  refine wp_join_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × LkHeapMap × List MsLvlFrame × List UInt8)
    (fun a => (a.1, a.2.1, ()))
    (fun ⟨_, res', H', frs', tl'⟩ m1 =>
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' ∧
      LkAlgRcState M H' (if res' = 0#64 then R0 else rcAdd1 R0 res') ∧
      24 * frs'.length + tl'.length = st.stkCap ∧
      (res' ≠ 0#64 → ∃ u', LiveLevelIn H' res' u' ∧ u'.DepthBounded) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆
        bytes st.stk (bytes64 (msLvlFramesWords frs'.reverse) ++ tl') ⋆ F) m1) ?_ ?_
  · rintro _Jd ⟨_, res', H', frs', tl'⟩ m1 ⟨h01', hSt', hlen', hres', hm1⟩
    dsimp only [Blocks.get]
    have hbsLen : (bytes64 (msLvlFramesWords frs'.reverse) ++ tl').length = st.stkCap := by
      rw [List.length_append, bytes64_length, msLvlFramesWords_len, List.length_reverse]; omega
    have hreg : (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆
        region st.stk st.stkCap ⋆ F) m1 := by
      have h1 := bytes_to_region_sep (A := LkTwoZoneExtInv rt H' LkPersistMap.empty
        (ext0.insert st.stk st.stkCap)) (B := F) hbsLen (by fperm hm1)
      fperm h1
    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_free_buf hstk0 (by omega) (AllocMap.insert_self ext0 st.stk st.stkCap)
      (by rwa [allocMap_er_ins_d hstkNone]) hreg fun m2 hm2 => ?_
    rw [allocMap_er_ins_d hstkNone] at hm2
    exact hQ0 res' H' m2 h01' hSt' hm2 hres'
  · intro Jd hJd
    rcases hoomOr with hoom0 | hoom1
    · rw [hoom0]; fsimp [wpU2]
      obtain ⟨hfrNil, hhr1⟩ := hdone hoom0
      obtain ⟨_, _, _, hhr1Ok⟩ := hok hoom0
      obtain ⟨hresR, hresDb⟩ := hhr1Ok hhr1
      have hres0 : st.res ≠ 0#64 := by
        cases hrl : st.resL with
        | zero => rw [hrl] at hresR; rw [hresR]; decide
        | succ _ | param _ | mvar _ => rcases hrl ▸ hresR with ⟨_, hc, _⟩; exact hc.1
        | max _ _ | imax _ _ => rcases hrl ▸ hresR with ⟨_, _, hc, _, _⟩; exact hc.1
      have hStFin : LkAlgRcState M st.H (if st.res = 0#64 then R0 else rcAdd1 R0 st.res) := by
        rw [ite_eq_right hres0]
        simpa [msLvlCurRc, hoom0, hhr1, hfrNil, msLvlFramesOwned, rcAddList] using hStC
      exact ⟨fun h => absurd rfl h, fun _ =>
        hJd (st.top, st.res, st.H, st.frames, st.tail) m
          ⟨h01, hStFin, htotLen, fun _ => ⟨st.resL, hresR, hresDb⟩, hm⟩⟩
    · rw [hoom1]; fsimp [wpU2]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hStOom : LkAlgRcState M st.H (rcAddList R0 (msLvlFramesOwned st.frames)) := by
        simpa [msLvlCurRc, hoom1] using hStC
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × LkHeapMap × List MsLvlFrame × List UInt8)
        (fun a => (a.1, ())) (fun a => a.2.2.1.length)
        (fun ⟨tp, Hw, frs, tl⟩ =>
          LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw ∧
          LkAlgRcState M Hw (rcAddList R0 (msLvlFramesOwned frs)) ∧
          frs.length = tp.toNat ∧ tp.toNat ≤ 0x01000000 ∧
          24 * frs.length + tl.length = st.stkCap ∧ (∀ f ∈ frs, f.st ≤ 2))
        (fun ⟨_, Hw, frs, tl⟩ =>
          LkTwoZoneExtInv rt Hw LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆
            bytes st.stk (bytes64 (msLvlFramesWords frs.reverse) ++ tl) ⋆ F) emp
        (fun _L hL => hL (st.top, st.H, st.frames, st.tail) m
          ⟨h01, hStOom, hflen, by omega, htotLen, hfrStLe⟩ (by rw [sep_emp]; exact hm))
        fun _L ⟨tp, Hw, frs, tl⟩ m1 ⟨h01w, hStw, hfl, htpLe, htlLen, hstLeW⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; dsimp only [Blocks.get] at hm1 ⊢
      cases frs with
      | nil =>
        have htp0 : tp = 0#64 := BitVec.eq_of_toNat_eq (by
          simp only [List.length_nil] at hfl; change tp.toNat = 0; omega)
        subst htp0; fsimp [wpU2]
        exact jnz_f2 (by decide) (hJd (0#64, 0#64, Hw, [], tl) m1
          ⟨h01w, by simpa [msLvlFramesOwned, rcAddList] using hStw, htlLen,
            fun h => absurd rfl h, hm1⟩)
      | cons fr rest =>
        simp only [List.length_cons] at hfl htlLen
        obtain ⟨htpSub, htlPop⟩ := msLvl_pop_arith (fr := fr) hfl htlLen
        have hgt : (0#64 : BitVec 64).ult tp = true := by unfold BitVec.ult; simp; omega
        have hfitL : 24 * (rest.length + 1) + tl.length < 2 ^ 64 := by omega
        have haddr1 := bv64_w3_off st.stk (tp - 1#64) 1; rw [htpSub] at haddr1
        have haddr2 := bv64_w3_off st.stk (tp - 1#64) 2; rw [htpSub] at haddr2
        have hfrSt2 : fr.st ≤ 2 := hstLeW fr List.mem_cons_self
        have hrestSt2 : ∀ f ∈ rest, f.st ≤ 2 := fun f hf => hstLeW f (List.mem_cons_of_mem fr hf)
        fsimp [wpU2]; refine jnz_t2 hgt ?_
        refine wp_join_state0 (α := LkHeapMap)
          (fun Hw' m' =>
            LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw' ∧
            LkAlgRcState M Hw' (rcAddList R0 (msLvlFramesOwned rest)) ∧
            (LkTwoZoneExtInv rt Hw' LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆
              bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ tl) ⋆ F) m')
          (fun _ Hw' m' ⟨h01', hSt', hm'⟩ => by
            rw [bytes64_msLvl_pop] at hm'
            exact ih (tp - 1#64, Hw', rest, bytes64 fr.words ++ tl) m' (by simp)
              ⟨h01', hSt', htpSub.symm, by omega, htlPop, hrestSt2⟩ (by rw [sep_emp]; exact hm'))
          fun J1 hJ1 => ?_
        have hm1B : (bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ tl) ⋆
            (LkTwoZoneExtInv rt Hw LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆ F)) m1 := by
          fperm hm1
        fsimp [wpU2]
        refine msLvl_stk3_load 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL hm1B haddr1 ?_
        by_cases hst2 : fr.st = 2
        · have hbv2 : BitVec.ofNat 64 fr.st = 2#64 := by rw [hst2]
          refine jnz_p2 hbv2 ?_
          refine msLvl_stk3_load 2 fr.lhs (by decide) rfl hfitL hm1B haddr2 ?_
          have hFrB : LkExtFramed (ext0.insert st.stk st.stkCap)
              (bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ tl) ⋆ F) :=
            msLvl_extFramed_insert_bytes hFr0 (by
              rw [List.length_append, bytes64_length, msLvlFramesWords_len, List.length_reverse]
              omega)
          have hStDec : LkAlgRcState M Hw (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs) :=
            rcAddList_cons_owned_eq2 R0 fr rest hst2 ▸ hStw
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkAlgRc_dec hFrB hStDec (by fperm hm1) fun _ Hw' m2 hle' hSt' hm2 =>
            hJ1 Hw' m2 ⟨msLvl_step_trans hSt0 (rcAddList_ge_base R0 _) h01w hle', hSt',
              by fperm hm2⟩
        · have hbvNe : BitVec.ofNat 64 fr.st ≠ 2#64 := fun heq => by
            have h0 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0
            exact hst2 h0
          exact jnz_np2 hbvNe (hJ1 Hw m1 ⟨h01w,
            rcAddList_cons_owned_ne2 R0 fr rest hst2 ▸ hStw, hm1⟩)

public section

/-- Pure memory-safety exact-RC spec of `lk_level_instantiate` over `LkTwoZoneExtInv` +
`LkAlgRcState`: preserves `LkHeapLeOn (HeapReach H (rcSupp R)) H H'` and exact `LkRcInv`
unconditionally (including OOM and depth overflow!), returning `0#64` or a fresh `DepthBounded`
live `LkLevel` owned in `rcAdd1 R r`! -/
@[expose] def lkLevelInstantiateMsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u0p, psp, vsp, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (u0 : LkLevel) (lps : List LkName) (lvs : List LkLevel),
      LkExtFramed ext F ∧ LkAlgRcState M H R ∧
      LiveLevelIn H u0p u0 ∧ u0.DepthBounded ∧ HeapReach H (rcSupp R) u0p ∧
      LiveLpsIn H psp lps ∧ HeapReach H (rcSupp R) psp ∧
      LiveLevelsIn H vsp lvs ∧ (∀ v ∈ lvs, v.DepthBounded) ∧ HeapReach H (rcSupp R) vsp ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → ∃ u', LiveLevelIn H' r u' ∧ u'.DepthBounded) → Q (r, ()) m'

theorem lkLevelInstantiateMsSpec_mono : SpecMono lkLevelInstantiateMsSpec := by
  rintro ⟨rt, pool, u0p, psp, vsp, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, F, u0, lps, lvs, hFr, hSt, hu0, hdb0, hRu0, hps, hRps, hvs, hvDb, hRvs,
      hm, hQ⟩ himp
  exact ⟨M, H, R, ext, F, u0, lps, lvs, hFr, hSt, hu0, hdb0, hRu0, hps, hRps, hvs, hvDb, hRvs,
    hm, fun r H' m' hle hSt' hm' hr => himp _ _ (hQ r H' m' hle hSt' hm' hr)⟩

theorem lkLevelInstantiateMsSpec_xfree : lkLevelInstantiateMsSpec.XFree := by xfree

private def msLvlLoopRoot (rt pool u0p psp vsp sraw : BitVec 64) : E64d :=
  lk_level_instantiate_body Val Cont (rt, pool, u0p, psp, vsp, ())
  |> kGrpED (ts := []) (fun _ _ => True)
  |> kCallD (bs := [i32]) (1#32, ()) |> kFD
  |> kLetD (ts := [i64]) (0#64, ()) |> kFD
  |> kLetD (ts := [i64]) (0#64, ()) |> kFD
  |> kLetD (ts := [i64]) (384#64, ())
  |> kCallD (bs := [i64]) (sraw, ()) |> kFD

private def msLvlDescentExpr (rt pool psp vsp : BitVec 64) (B L Jc : Cont MsLvlLoopTs)
    (Jd : Cont MsLvlLoopTs) (st : Tup Val MsLvlLoopTs) : E64d :=
  msLvlLoopRoot rt pool 0#64 psp vsp 0#64 |> kGrpED B |> kGrpB0D L st
  |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED Jc
  |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED Jd

private def msLvlAscentExpr (rt pool psp vsp : BitVec 64) (B L Jc : Cont MsLvlLoopTs)
    (st : Tup Val MsLvlLoopTs) : E64d :=
  msLvlLoopRoot rt pool 0#64 psp vsp 0#64 |> kGrpED B |> kGrpB0D L st
  |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED Jc
  |> kLetD (ts := [Ty.bool]) (false, ()) |> kJnzED

private theorem msLvl_descent_wp {Γ : Env}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hHasP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamMsSpec)
    {M : Nat} {rt pool psp vsp : BitVec 64} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext0 : AllocMap} {F : Mem 64 → Prop} {p0 : LkName} {pRest : List LkName}
    {v0 : LkLevel} {vRest : List LkLevel} {B L Jc Jd : Cont MsLvlLoopTs}
    {st : MsLvlLoopSt} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr0 : LkExtFramed ext0 F) (hSt0 : LkAlgRcState M H0 R0)
    (hps0 : LiveLpsIn H0 psp (p0 :: pRest)) (hRps0 : HeapReach H0 (rcSupp R0) psp)
    (hvs0 : LiveLevelsIn H0 vsp (v0 :: vRest))
    (hvDb : ∀ v ∈ v0 :: vRest, v.DepthBounded) (hRvs0 : HeapReach H0 (rcSupp R0) vsp)
    (hinv : MsLvlLoopInv M H0 R0 ext0 st) (hm2 : MsLvlLoopMem rt ext0 F st m2)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hL : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
      MsLvlLoopMem rt ext0 F st' m' → L st'.proj m')
    (hJc' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
      MsLvlLoopMem rt ext0 F st' m' → Jc st'.proj m')
    (hJd : ∀ x m', Jc x m' → Jd x m') :
    wp Γ Q X (msLvlDescentExpr rt pool psp vsp B L Jc Jd st.proj) m2 := by
  dsimp only [msLvlDescentExpr, msLvlLoopRoot, kFD, kLetD, kCallD, kJnzTD, kJnzED,
    kGrpB0D, kGrpED, lk_level_instantiate_body, Blocks.get, MsLvlLoopSt.proj]
  rcases hinv with ⟨h01, hStC, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
    hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, hhr0Ok, _⟩ := hok hoom0
  have hFrCur : LkExtFramed (ext0.insert st.stk st.stkCap)
      (bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F) :=
    msLvl_extFramed_insert_bytes hFr0 (by
      rw [List.length_append, bytes64_length, msLvlFramesWords_len, List.length_reverse]
      omega)
  have hJd' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
      MsLvlLoopMem rt ext0 F st' m' → Jd st'.proj m' := fun st' m' hmt hi' hm' =>
    hJd _ m' (hJc' st' m' hmt hi' hm')
  obtain ⟨hcurR, hcurDb, hRcur⟩ := hhr0Ok hhr0
  have hStDes : LkAlgRcState M st.H (rcAddList R0 (msLvlFramesOwned st.frames)) := by
    simpa [msLvlCurRc, hoom0, hhr0] using hStC
  have hm2_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
      (ext0.insert st.stk st.stkCap) ⋆
      (bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆
        F)) m2 :=
    by unfold MsLvlLoopMem at hm2; fperm hm2
  have mkSetRes : ∀ {r' : BitVec 64} {rL' : LkLevel} {H1 : LkHeapMap} {m' : Mem 64},
      st.H ⊆_heap H1 →
      LkAlgRcState M H1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned st.frames)) r') →
      LiveLevelIn H1 r' rL' → rL'.DepthBounded →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆
        (bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F))
        m' →
      Jd (st.cap, st.stk, st.top, st.cur, 1#32, r', 0#32, ()) m' :=
    fun {r' rL' H1 m'} hle1 hSt1 hr1 hrDb1 hm' => by
    let st' : MsLvlLoopSt := { st with hasRes := 1#32, res := r', H := H1, resL := rL' }
    have hmeas : st'.meas < st.meas := by
      simp only [st', MsLvlLoopSt.meas, hoom0, hhr0, ↓reduceIte,
        show ¬(1#32 : BitVec 32) = 0#32 by decide]
      cases st.topL <;> simp [msLvlDfsWork] <;> omega
    have hinv' : MsLvlLoopInv M H0 R0 ext0 st' :=
      ⟨msLvl_step_mono_heap h01 hle1,
       by simpa [st', msLvlCurRc, hoom0] using hSt1,
       hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit,
       htotLen, hfrStLe, Or.inl hoom0,
       fun _ => ⟨Or.inr rfl,
         msLvlFramesOk_step hSt0 h01 (fun _ => Nat.le_refl _) hle1.to_on hfrsOk,
         (fun h => by cases h), fun _ => ⟨hr1, hrDb1⟩⟩⟩
    have hproj : st'.proj = (st.cap, st.stk, st.top, st.cur, 1#32, r', 0#32, ()) := by
      simp [st', MsLvlLoopSt.proj, hoom0]
    rw [← hproj]; exact hJd' st' m' hmeas hinv' (by unfold MsLvlLoopMem; fperm hm')
  apply wp_call_of_spec; apply hHasP; dsimp only [vals, Arg.val]
  refine tz_level_has_param_ok hStDes hcurR hcurDb hm2_w ?_
  cases hhpC : st.topL.structHasParam with
  | false =>
    fsimp [wpU2]; refine jnz_p2 rfl ?_
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    exact lkAlgRc_inc hStDes (liveLevelIn_liveObjAt2 hcurR) hm2_w
      fun m3 hle1 hSt1 hm3 => by
        fsimp [wpU2]; rw [hoom0]
        exact mkSetRes hle1 hSt1 (liveLevelIn_mono hle1 hcurR) hcurDb hm3
  | true =>
    fsimp [wpU2]; refine jnz_np2 (by decide) ?_
    have hneZero : st.topL ≠ .zero := fun h => by
      rw [h] at hhpC; cases hhpC
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine tz_level_tag_ok hStDes hcurR hneZero hm2_w (wp_fwd_join2 fun Jd2 hJd2 => ?_)
    have hJd2' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
        MsLvlLoopMem rt ext0 F st' m' → Jd2 st'.proj m' := fun st' m' hmt hi' hm' =>
      hJd2 _ m' (hJd' st' m' hmt hi' hm')
    fsimp [wpU2]
    cases htopEq : st.topL with
    | zero | mvar _ => rw [htopEq] at hhpC; cases hhpC
    | param nm =>
      rw [htopEq] at hcurR
      dsimp only [msLvlTag]; refine jnz_p2 rfl ?_
      rcases hcurR with ⟨nmp, hcP, hnmR⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok hStDes hcP (idx := 0#32) (by simp) hm2_w ?_
      dsimp only [List.getElem_cons_zero]
      have hpsC : LiveLpsIn st.H psp (p0 :: pRest) :=
        liveLpsIn_mono_on h01 (heapClosed_reach H0 _) hRps0 hps0
      have hvsC : LiveLevelsIn st.H vsp (v0 :: vRest) :=
        liveLevelsIn_mono_on h01 (heapClosed_reach H0 _) hRvs0 hvs0
      apply wp_call_of_spec; apply hLkP
      dsimp only [vals, Arg.val, lkLevelLookupParamMsSpec]
      refine ⟨M, rt, st.H, rcAddList R0 (msLvlFramesOwned st.frames),
        ext0.insert st.stk st.stkCap,
        bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F,
        p0 :: pRest, v0 :: vRest, nm, hStDes, hpsC, hvsC, hnmR, hm2_w,
        fun fnd hfnd => ?_⟩
      refine wp_fwd_join2 fun Jp hJp => ?_
      fsimp [wpU2]
      rcases hfnd with rfl | ⟨uF, huFmem, huFR, _⟩
      · refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        exact lkAlgRc_inc hStDes
          (liveLevelIn_liveObjAt2 (u := .param nm) ⟨nmp, hcP, hnmR⟩) hm2_w
          fun m3 hle1 hSt1 hm3 => by
            fsimp [wpU2]; exact hJp _ m3 (by
              fsimp [wpU2]; exact hJd2 _ m3 (by
                fsimp [wpU2]; rw [hoom0]
                exact mkSetRes hle1 hSt1
                  (liveLevelIn_mono hle1 (htopEq ▸ (⟨nmp, hcP, hnmR⟩ :
                    LiveLevelIn st.H st.cur (.param nm)))) hcurDb hm3))
      · have hfndNe0 : fnd ≠ 0#64 := by
          cases uF with
          | zero => rw [huFR]; decide
          | succ _ | param _ | mvar _ => rcases huFR with ⟨_, hc, _⟩; exact hc.1
          | max _ _ | imax _ _ => rcases huFR with ⟨_, _, hc, _, _⟩; exact hc.1
        refine ⟨fun _ => ?_, fun h => absurd h hfndNe0⟩
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        exact lkAlgRc_inc hStDes (liveLevelIn_liveObjAt2 huFR) hm2_w
          fun m3 hle1 hSt1 hm3 => by
            fsimp [wpU2]; exact hJp _ m3 (by
              fsimp [wpU2]; exact hJd2 _ m3 (by
                fsimp [wpU2]; rw [hoom0]
                exact mkSetRes hle1 hSt1 (liveLevelIn_mono hle1 huFR)
                  (hvDb uF huFmem) hm3))
    | succ _ | max _ _ | imax _ _ =>
      dsimp only [msLvlTag]; refine jnz_np2 (by decide) ?_
      refine wp_join_state (ts := [i64, i64, i32])
        (α := BitVec 64 × BitVec 64 × Nat × List UInt8)
        (fun a => (a.1, a.2.1, 0#32, ()))
        (fun ⟨cap', stk', stkCap', tl'⟩ m3 =>
          stk' ≠ 0#64 ∧ ext0 stk' = none ∧ st.top.toNat < cap'.toNat ∧
          0 < cap'.toNat ∧ cap'.toNat ≤ 0x01000000 ∧ 24 * cap'.toNat ≤ stkCap' ∧
          stkCap' < 2 ^ 64 ∧ stk'.toNat + stkCap' < 2 ^ 64 ∧
          24 * st.frames.length + tl'.length = stkCap' ∧
          (LkTwoZoneExtInv rt st.H LkPersistMap.empty (ext0.insert stk' stkCap') ⋆
            bytes stk' (bytes64 (msLvlFramesWords st.frames.reverse) ++ tl') ⋆ F) m3)
        ?_ ?_
      · rintro _Jr ⟨cap', stk', stkCap', tl'⟩ m3
          ⟨hstk0', hstkNone', htopLt', hcapPos', hcapLe', hstkCapLe', hstkCapLt',
           hstkFit', htotLen', hm3⟩
        dsimp only [Blocks.get]; fsimp [wpU2]
        have hwsLen : (msLvlFramesWords st.frames.reverse).length =
            3 * st.frames.length := by
          rw [msLvlFramesWords_len, List.length_reverse]
        obtain ⟨o0, m3a⟩ := msLvl_push1 (p := stk' + (st.top * (3 : BitVec 64)) *
            (8 : BitVec 64)) (ws := msLvlFramesWords st.frames.reverse) (tl := tl')
          (v := st.cur) (by omega) (by rw [hwsLen]; omega)
          (by fperm hm3 : (bytes stk' _ ⋆ _) m3)
          (by rw [hwsLen, hflen]; exact bv64_w3_off0 stk' st.top)
        refine ⟨o0, ?_⟩
        let stVal : Nat := match st.topL with | .succ _ => 0 | _ => 1
        let frNew : MsLvlFrame := ⟨st.topL, st.cur, stVal, 0#64, .zero⟩
        refine wp_fwd_join2 fun Js4 hJs4 => ?_
        have hpush2 : Js4 (BitVec.ofNat 64 stVal, ())
            (storeMem m3 i64 (stk' + (st.top * (3 : BitVec 64)) * (8 : BitVec 64))
              st.cur) := by
          refine hJs4 _ _ ?_; fsimp [wpU2]
          obtain ⟨o1, m3b⟩ := msLvl_push1
            (p := stk' + (st.top * (3 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64))
            (ws := msLvlFramesWords st.frames.reverse ++ [st.cur]) (tl := tl'.drop 8)
            (v := BitVec.ofNat 64 stVal) (by simp [List.length_drop]; omega)
            (by simp [List.length_drop, hwsLen]; omega) m3a
            (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
                exact bv64_w3_off stk' st.top 1)
          obtain ⟨o2, m3c⟩ := msLvl_push1
            (p := stk' + (st.top * (3 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64))
            (ws := (msLvlFramesWords st.frames.reverse ++ [st.cur]) ++
              [BitVec.ofNat 64 stVal]) (tl := (tl'.drop 8).drop 8) (v := 0#64)
            (by simp [List.length_drop]; omega)
            (by simp [List.length_drop, hwsLen]; omega) m3b
            (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
                exact bv64_w3_off stk' st.top 2)
          rw [show ((msLvlFramesWords st.frames.reverse ++ [st.cur]) ++
                [BitVec.ofNat 64 stVal]) ++ [0#64] =
                msLvlFramesWords (frNew :: st.frames).reverse from by
              rw [msLvlFramesWords_rev_cons]; simp [frNew, MsLvlFrame.words,
                List.append_assoc],
            List.drop_drop, List.drop_drop] at m3c
          refine ⟨o1, o2, ?_⟩
          have htop1 : (st.top + 1#64).toNat = st.top.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hfrNe2 : frNew.st ≠ 2 := by
            dsimp only [frNew, stVal]; cases st.topL <;> simp
          have hStPush : LkAlgRcState M st.H (msLvlCurRc R0 (frNew :: st.frames)
              0#32 0#32 st.res) := by
            simpa [msLvlCurRc, rcAddList_cons_owned_ne2 R0 frNew st.frames hfrNe2]
              using hStDes
          let m3c_val : Mem 64 :=
            storeMem
              (storeMem
                (storeMem m3 i64 (stk' + (st.top * (3 : BitVec 64)) * (8 : BitVec 64))
                  st.cur)
                i64
                (stk' + (st.top * (3 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64))
                (BitVec.ofNat 64 stVal))
              i64
              (stk' + (st.top * (3 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64))
              0#64
          have hfin : ∀ (ch : LkLevel) (chp : BitVec 64) {tag : Nat}
              {objs : List (BitVec 64)} {sc : List UInt8},
              LkTwoZoneCtor st.H LkPersistMap.empty st.cur tag objs sc → chp ∈ objs →
              LiveLevelIn st.H chp ch → ch.DepthBounded →
              frNew.Wf H0 st.H R0 → frNew.expectChild = ch →
              msLvlFrameWork st.topL stVal + msLvlDfsWork ch < msLvlDfsWork st.topL →
              Jd2 (cap', stk', st.top + 1#64, chp, st.hasRes, st.res, 0#32, ())
                m3c_val := by
            intro ch chp tag objs sc hcCur hmemObj hchR hchDb hfrWf hexp hwk
            have hRch : HeapReach H0 (rcSupp R0) chp :=
              msLvl_reach_child_back hSt0 h01 hRcur hcCur hmemObj
            let stN : MsLvlLoopSt := ⟨cap', stk', st.top + 1#64, chp, 0#32, st.res,
              0#32, st.H, stkCap', frNew :: st.frames, tl'.drop 24, ch, st.resL⟩
            rw [hhr0]; refine hJd2' stN _ ?_ ?_
              (by unfold MsLvlLoopMem; dsimp only [stN]; fperm m3c)
            · simp only [stN, MsLvlLoopSt.meas, msLvlStackWork, frNew, hoom0, hhr0,
                ne_eq, not_true_eq_false, ↓reduceIte]; omega
            · exact ⟨h01, hStPush, hstk0', hstkNone', by simp [stN, htop1, hflen],
                by dsimp only [stN]; rw [htop1]; omega, hcapPos', hcapLe', hstkCapLe',
                hstkCapLt', hstkFit',
                by simp only [stN, List.length_cons, List.length_drop]; omega,
                fun f hf => by
                  rcases List.mem_cons.mp hf with rfl | h
                  · dsimp only [frNew, stVal]; cases st.topL <;> simp
                  · exact hfrStLe f h,
                Or.inl rfl,
                fun _ => ⟨Or.inl rfl, ⟨hfrWf, hexp, hfrsOk⟩,
                  fun _ => ⟨hchR, hchDb, hRch⟩, (fun h => by cases h)⟩⟩
          have hm3c_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
              (ext0.insert stk' stkCap') ⋆
              (bytes stk' (bytes64 (msLvlFramesWords (frNew :: st.frames).reverse) ++
                tl'.drop 24) ⋆ F)) m3c_val := by fperm m3c
          have hcurR' := htopEq ▸ hcurR
          have hcurDb' := htopEq ▸ hcurDb
          first
          | (rcases hcurR' with ⟨ap, hcA, haR⟩
             apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
             refine tz_ctor_get_ok hStDes hcA (idx := 0#32) (by simp) hm3c_w ?_
             dsimp only [List.getElem_cons_zero]
             exact hfin _ ap hcA List.mem_cons_self haR
               (msLvl_depthBounded_succ hcurDb')
               ⟨hcurR, hcurDb, hRcur, by dsimp [frNew, stVal]; rw [htopEq]⟩
               (by simp [frNew, MsLvlFrame.expectChild, htopEq])
               (by dsimp [stVal]; rw [htopEq]; simp [msLvlFrameWork, msLvlDfsWork]))
          | (rcases hcurR' with ⟨ap, bp, hcB, haR, hbR⟩
             apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
             refine tz_ctor_get_ok hStDes hcB (idx := 0#32) (by simp) hm3c_w ?_
             dsimp only [List.getElem_cons_zero]
             have hdbA := by
               first | exact (msLvl_depthBounded_max hcurDb').1
                     | exact (msLvl_depthBounded_imax hcurDb').1
             exact hfin _ ap hcB List.mem_cons_self haR hdbA
               ⟨hcurR, hcurDb, hRcur,
                 by dsimp [frNew, stVal]; rw [htopEq]; exact Or.inl rfl⟩
               (by simp [frNew, MsLvlFrame.expectChild, stVal, htopEq])
               (by dsimp [stVal]; rw [htopEq]
                   simp [msLvlFrameWork, msLvlDfsWork]; omega))
        first
        | (have hsv : stVal = 0 := by dsimp [stVal]; rw [htopEq]
           dsimp only [msLvlTag]; fsimp [wpU2]
           exact jnz_p2 rfl (by simpa [hsv] using hpush2))
        | (have hsv : stVal = 1 := by dsimp [stVal]; rw [htopEq]
           dsimp only [msLvlTag]; fsimp [wpU2]
           exact jnz_np2 (by decide) (by simpa [hsv] using hpush2))
      · intro Jr hJr; fsimp [wpU2]; by_cases hfull : st.top = st.cap
        · refine jnz_p2 hfull ?_
          obtain ⟨hncap, huleF, hnsz, hnszNe⟩ := bv64_stk3_realloc2 hcapPos hcapLe
          have hoomStep : ∀ m3, MsLvlLoopMem rt ext0 F st m3 →
              L { st with oom := 1#32 }.proj m3 := fun m3 hm3 =>
            hL { st with oom := 1#32 } m3
              (by dsimp only [MsLvlLoopSt.meas]; rw [hoom0, hhr0]; simp; omega)
              ⟨h01, by simpa [msLvlCurRc] using hStDes, hstk0, hstkNone, hflen, htopLe,
                hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe,
                Or.inr rfl, fun h => by cases h⟩ hm3
          refine jnz_f2 huleF ?_
          by_cases hbig : 0x01000000 < (st.cap <<< (1 : Nat)).toNat
          · have hbt : (0x01000000#64 : BitVec 64).ult (st.cap <<< (1 : Nat)) =
                true := by
              unfold BitVec.ult; exact decide_eq_true hbig
            exact jnz_t2 hbt (hoomStep m2 hm2)
          · have hbf : (0x01000000#64 : BitVec 64).ult (st.cap <<< (1 : Nat)) =
                false := by
              unfold BitVec.ult; exact decide_eq_false hbig
            refine jnz_f2 hbf ?_
            have hbsLen :
                (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail).length =
                st.stkCap := by
              rw [List.length_append, bytes64_length, msLvlFramesWords_len,
                List.length_reverse]; omega
            apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
            refine lkTwoZoneExt_realloc_buf hstk0 hnszNe (by omega) hbsLen hstkNone
              hm2 fun np m3 hresR => ?_
            rcases hresR with ⟨rfl, hm3⟩ |
                ⟨newCap, bs', hnp0, hnewLe, _, _, hnpFit, hnpNone, hbs'Len, hpre', hm3⟩
            · fsimp [wpU2]; exact jnz_p2 rfl (hoomStep m3 hm3)
            · fsimp [wpU2]; refine jnz_np2 hnp0 ?_
              have hwsLen : (msLvlFramesWords st.frames.reverse).length =
                  3 * st.frames.length := by
                rw [msLvlFramesWords_len, List.length_reverse]
              rw [bytes_u64_realloc_eq hpre' (by rw [hwsLen]; omega) (by
                rw [hwsLen]
                change _ ≤ ((st.cap <<< (1 : Nat)) * (24 : BitVec 64)).toNat
                rw [hnsz]; omega)] at hm3
              have hnewLe' : 24 * (2 * st.cap.toNat) ≤ newCap := by
                change ((st.cap <<< (1 : Nat)) * (24 : BitVec 64)).toNat ≤ newCap
                  at hnewLe
                rwa [hnsz] at hnewLe
              rw [hoom0]
              exact hJr (st.cap <<< (1 : Nat), np, newCap,
                  bs'.drop (8 * (msLvlFramesWords st.frames.reverse).length)) m3
                ⟨hnp0, hnpNone, by rw [hncap]; omega, by rw [hncap]; omega, by omega,
                  by rw [hncap]; exact hnewLe', by omega, hnpFit,
                  by rw [List.length_drop, hbs'Len, hwsLen]; omega, hm3⟩
        · refine jnz_np2 hfull ?_; rw [hoom0]
          exact hJr (st.cap, st.stk, st.stkCap, st.tail) m2
            ⟨hstk0, hstkNone,
              by have : st.top.toNat ≠ st.cap.toNat :=
                   fun h => hfull (BitVec.eq_of_toNat_eq h)
                 omega,
              hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hm2⟩

private theorem msLvl_ascent_wp {Γ : Env}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec)
    (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxRcSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxRcSpec)
    {M : Nat} {rt pool psp vsp : BitVec 64} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext0 : AllocMap} {F : Mem 64 → Prop} {B L Jc : Cont MsLvlLoopTs}
    {st : MsLvlLoopSt} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr0 : LkExtFramed ext0 F) (hSt0 : LkAlgRcState M H0 R0)
    (hinv : MsLvlLoopInv M H0 R0 ext0 st) (hm2 : MsLvlLoopMem rt ext0 F st m2)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hB : ∀ bst m', MsLvlLoopInv M H0 R0 ext0 bst ∧
      (bst.oom = 0#32 → bst.frames = [] ∧ bst.hasRes = 1#32) ∧
      MsLvlLoopMem rt ext0 F bst m' → B bst.proj m')
    (hJc' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
      MsLvlLoopMem rt ext0 F st' m' → Jc st'.proj m') :
    wp Γ Q X (msLvlAscentExpr rt pool psp vsp B L Jc st.proj) m2 := by
  dsimp only [msLvlAscentExpr, msLvlLoopRoot, kFD, kLetD, kCallD, kJnzTD, kJnzED,
    kGrpB0D, kGrpED, lk_level_instantiate_body, Blocks.get, MsLvlLoopSt.proj]
  apply FC.Head.head_wp_cmp_eq rfl rfl; fsimp [wpU2]
  have hinvF := hinv
  rcases hinv with ⟨h01, hStC, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
    hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, _, hhr1Ok⟩ := hok hoom0
  have hFrCur : LkExtFramed (ext0.insert st.stk st.stkCap)
      (bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F) :=
    msLvl_extFramed_insert_bytes hFr0 (by
      rw [List.length_append, bytes64_length, msLvlFramesWords_len, List.length_reverse]
      omega)
  obtain ⟨hresR, hresDb⟩ := hhr1Ok hhr1
  have hStAsc : LkAlgRcState M st.H
      (rcAdd1 (rcAddList R0 (msLvlFramesOwned st.frames)) st.res) := by
    simpa [msLvlCurRc, hoom0, hhr1] using hStC
  cases hfrEq : st.frames with
  | nil =>
    have htop0 : st.top = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hfrEq, List.length_nil] at hflen; change st.top.toNat = 0; omega)
    exact jnz_p2 htop0 (hB st m2 ⟨hinvF, fun _ => ⟨hfrEq, hhr1⟩, hm2⟩)
  | cons fr rest =>
    unfold MsLvlLoopMem at hm2
    rw [hfrEq] at hfrsOk hflen htotLen hfrStLe hm2 hStAsc hFrCur
    rcases hfrsOk with ⟨⟨horigR, horigDb, hRorig, hstWf⟩, hexp, hrestOk⟩
    simp only [List.length_cons] at hflen htotLen
    have htopNe0 : st.top ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; simp at this; omega
    obtain ⟨htpSub, htlPop⟩ := msLvl_pop_arith (fr := fr) hflen htotLen
    have hfitL : 24 * (rest.length + 1) + st.tail.length < 2 ^ 64 := by omega
    have haddr0 := bv64_w3_off0 st.stk (st.top - 1#64); rw [htpSub] at haddr0
    have haddr1 := bv64_w3_off st.stk (st.top - 1#64) 1; rw [htpSub] at haddr1
    have haddr2 := bv64_w3_off st.stk (st.top - 1#64) 2; rw [htpSub] at haddr2
    have hm2B :
        (bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ st.tail) ⋆
        (LkTwoZoneExtInv rt st.H LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆ F))
        m2 := by fperm hm2
    have hm2_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
        (ext0.insert st.stk st.stkCap) ⋆
        (bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F))
        m2 := by fperm hm2
    have hrestStLe : ∀ f ∈ rest, f.st ≤ 2 := fun f hf =>
      hfrStLe f (List.mem_cons_of_mem fr hf)
    refine jnz_np2 htopNe0 ?_
    refine msLvl_stk3_load 0 fr.origp (by decide) rfl hfitL hm2B haddr0 ?_
    refine msLvl_stk3_load 1 (BitVec.ofNat 64 fr.st)
      (by decide) rfl hfitL hm2B haddr1 ?_
    refine wp_fwd_join2 fun Ja hJa => ?_
    have hJa' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
        MsLvlLoopMem rt ext0 F st' m' → st'.cap = st.cap → st'.stk = st.stk →
        Ja (st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) m' :=
      fun st' m' hmt hi' hm' hc hs => hJa _ m' (by
        fsimp [wpU2]
        have hp : (st.cap, st.stk, st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) =
            st'.proj := by simp [MsLvlLoopSt.proj, hc, hs]
        rw [hp]; exact hJc' st' m' hmt hi' hm')
    have hstCases : fr.st = 0 ∨ fr.st = 1 ∨ fr.st = 2 := by
      cases ho : fr.orig with
      | succ _ => rw [ho] at hstWf; exact Or.inl hstWf
      | max _ _ | imax _ _ =>
        rw [ho] at hstWf
        rcases hstWf with h1 | ⟨h2, _⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      | _ => rw [ho] at hstWf; exact False.elim hstWf
    rcases hstCases with hst0 | hst1 | hst2
    · -- `st == 0`: SUCC ascent
      rw [hst0]; fsimp [wpU2]; refine jnz_p2 rfl (wp_fwd_join2 fun Js0 hJs0 => ?_)
      have hsucc : ∃ a, fr.orig = .succ a := by
        cases ho : fr.orig with
        | succ a => exact ⟨a, rfl⟩
        | max _ _ | imax _ _ =>
          rw [ho] at hstWf; rcases hstWf with h1 | ⟨h2, _⟩ <;> omega
        | _ => rw [ho] at hstWf; exact False.elim hstWf
      obtain ⟨a, hfrOrig⟩ := hsucc
      rcases hfrOrig ▸ horigR with ⟨ap, hcA, _⟩
      have hStPop : LkAlgRcState M st.H
          (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) st.res) := by
        rwa [rcAddList_cons_owned_ne2 R0 fr rest (by omega)] at hStAsc
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok hStAsc hcA (idx := 0#32) (by simp) hm2_w ?_
      dsimp only [List.getElem_cons_zero]; fsimp [wpU2]
      by_cases hreq : st.res = ap
      · refine jnz_p2 hreq ?_
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkAlgRc_dec hFrCur hStPop hm2_w fun _ H1 m3 hle1 hSt1 hm3 => ?_
        have h01_1 := msLvl_step_trans hSt0 (rcAddList_ge_base R0 _) h01 hle1
        have horig1 := liveLevelIn_mono_on hle1 (heapClosed_reach st.H _)
          (msLvl_reach_step hSt0 (rcAddList_ge_base R0 _) h01 hRorig) horigR
        have hrest1 := msLvlFramesOk_step hSt0 h01 (fun _ => Nat.le_refl _) hle1 hrestOk
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkAlgRc_inc hSt1 (liveLevelIn_liveObjAt2 horig1) hm3
          fun m4 hle2 hSt2 hm4 => hJs0 _ m4 ?_
        let st' : MsLvlLoopSt :=
          { st with
            top := st.top - 1#64, hasRes := 1#32, res := fr.origp,
            H := H1.incAtN fr.origp 1, frames := rest,
            tail := bytes64 fr.words ++ st.tail, topL := fr.orig, resL := fr.orig }
        have hm4p : MsLvlLoopMem rt ext0 F st' m4 := by
          unfold MsLvlLoopMem; dsimp only [st']; rw [← bytes64_msLvl_pop]; fperm hm4
        rw [hhr1]
        exact hJa' st' m4
          (by simp only [st', MsLvlLoopSt.meas, hfrEq, msLvlStackWork, hoom0, hhr1,
                hst0, msLvlFrameWork]; rw [hfrOrig]; simp)
          ⟨msLvl_step_mono_heap h01_1 hle2,
           by simpa [st', msLvlCurRc, hoom0] using hSt2,
           hstk0, hstkNone, htpSub.symm, by dsimp only [st']; rw [htpSub]; omega,
           hcapPos, hcapLe, hstkCapLe,
           hstkCapLt, hstkFit, htlPop, hrestStLe, Or.inl hoom0,
           fun _ => ⟨Or.inr rfl,
             msLvlFramesOk_step hSt0 h01_1 (fun _ => Nat.le_refl _) hle2.to_on hrest1,
             (fun h => by cases h), fun _ => ⟨liveLevelIn_mono hle2 horig1, horigDb⟩⟩⟩
          hm4p rfl rfl
      · refine jnz_np2 hreq ?_
        apply wp_call_of_spec; apply hMkSucc; dsimp only [vals, Arg.val]
        refine lkAlgRc_level_mk_succ hFrCur hStPop hresR hresDb hm2_w
          fun r H1 m3 hle1 hSt1 hm3 hr => wp_fwd_join2 fun Js0b hJs0b => ?_
        have h01_1 := msLvl_step_trans hSt0 (rcAddList_ge_base R0 _) h01 hle1
        have hrest1 := msLvlFramesOk_step hSt0 h01 (fun _ => Nat.le_refl _) hle1 hrestOk
        have hm3p :
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆
            bytes st.stk (bytes64 (msLvlFramesWords rest.reverse) ++
              (bytes64 fr.words ++ st.tail)) ⋆ F) m3 := by
          rw [← bytes64_msLvl_pop]; fperm hm3
        fsimp [wpU2]; by_cases hr0 : r = 0#64
        · refine jnz_p2 hr0 (hJs0b _ m3 (hJs0 _ m3 ?_))
          rw [hr0, ite_eq_left rfl] at hSt1; rw [hr0, hhr1]
          exact hJa' { st with
              top := st.top - 1#64, hasRes := 1#32, res := 0#64,
              oom := 1#32, H := H1, frames := rest,
              tail := bytes64 fr.words ++ st.tail } m3
            (by simp [MsLvlLoopSt.meas, hoom0]; omega)
            ⟨h01_1, by simpa [msLvlCurRc] using hSt1, hstk0, hstkNone, htpSub.symm,
              by dsimp only; rw [htpSub]; omega, hcapPos, hcapLe, hstkCapLe, hstkCapLt,
              hstkFit, htlPop, hrestStLe, Or.inr rfl, fun h => by cases h⟩ hm3p rfl rfl
        · refine jnz_np2 hr0 (hJs0b _ m3 (hJs0 _ m3 ?_))
          obtain ⟨_, hrR, hrDb⟩ := hr hr0
          rw [ite_eq_right hr0] at hSt1; rw [hhr1]
          exact hJa' { st with
              top := st.top - 1#64, hasRes := 1#32, res := r,
              H := H1, frames := rest, tail := bytes64 fr.words ++ st.tail,
              topL := fr.orig, resL := .succ st.resL } m3
            (by simp only [MsLvlLoopSt.meas, hfrEq, msLvlStackWork, hoom0, hhr1, hst0,
                  msLvlFrameWork]; rw [hfrOrig]; simp)
            ⟨h01_1, by simpa [msLvlCurRc, hoom0] using hSt1, hstk0, hstkNone,
              htpSub.symm, by dsimp only; rw [htpSub]; omega,
              hcapPos, hcapLe, hstkCapLe,
              hstkCapLt, hstkFit, htlPop, hrestStLe, Or.inl hoom0,
              fun _ => ⟨Or.inr rfl, hrest1, (fun h => by cases h),
                fun _ => ⟨hrR, hrDb⟩⟩⟩
            hm3p rfl rfl
    · -- `st == 1`: MAX/IMAX transition from LHS to RHS
      rw [hst1]; fsimp [wpU2]
      refine jnz_np2 (by decide) (wp_fwd_join2 fun Ja2 hJa2 => ?_)
      fsimp [wpU2]; refine jnz_p2 rfl ?_
      let fr1 : MsLvlFrame := { fr with st := 2 }
      let fr2 : MsLvlFrame := { fr1 with lhs := st.res, lhsL := st.resL }
      obtain ⟨o1, m2a⟩ := msLvl_stk3_store_top (fr := fr) (fr' := fr1) 1 2#64
        (by decide) (by simp [fr1, MsLvlFrame.words]) hfitL hm2B haddr1
      obtain ⟨o2, m2b⟩ := msLvl_stk3_store_top (fr := fr1) (fr' := fr2) 2 st.res
        (by decide) (by simp [fr1, fr2, MsLvlFrame.words]) hfitL m2a haddr2
      refine ⟨o1, o2, ?_⟩
      have hSt2 : LkAlgRcState M st.H (msLvlCurRc R0 (fr2 :: rest) 0#32 0#32 0#64) := by
        have hEq1 := rcAddList_cons_owned_ne2 R0 fr rest (by omega)
        have hEq2 := rcAddList_cons_owned_eq2 R0 fr2 rest rfl
        simpa [msLvlCurRc, hEq1, hEq2, fr2] using hStAsc
      let m2b_val : Mem 64 :=
        storeMem
          (storeMem m2 i64 (st.stk + ((st.top - 1#64) * 3 + 1#64) * 8) 2#64)
          i64 (st.stk + ((st.top - 1#64) * 3 + 2#64) * 8) st.res
      have hm2b_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
          (ext0.insert st.stk st.stkCap) ⋆
          (bytes st.stk (bytes64 (msLvlFramesWords (fr2 :: rest).reverse) ++ st.tail) ⋆
            F)) m2b_val := by fperm m2b
      have hgo : ∀ (b : LkLevel) (bp : BitVec 64) {tag : Nat} {objs : List (BitVec 64)}
          {sc : List UInt8},
          LkTwoZoneCtor st.H LkPersistMap.empty fr.origp tag objs sc → bp ∈ objs →
          LiveLevelIn st.H bp b → b.DepthBounded →
          fr2.Wf H0 st.H R0 → fr2.expectChild = b →
          msLvlFrameWork fr.orig 2 + msLvlDfsWork b < msLvlFrameWork fr.orig 1 →
          Ja2 (st.top, bp, 0#32, 0#64, st.oom, ()) m2b_val := by
        intro b bp tag objs sc hcO hmemO hbR hbDb hwf2 hexp2 hwk
        have hRb : HeapReach H0 (rcSupp R0) bp :=
          msLvl_reach_child_back hSt0 h01 hRorig hcO hmemO
        exact hJa2 _ _ (hJa' { st with
            cur := bp, hasRes := 0#32, res := 0#64,
            frames := fr2 :: rest, topL := b } _
          (by simp only [MsLvlLoopSt.meas, hfrEq, msLvlStackWork, hoom0, hhr1, hst1,
                fr2, fr1, ne_eq, not_true_eq_false, ↓reduceIte]; omega)
          ⟨h01, by rwa [hoom0], hstk0, hstkNone, by simpa using hflen, htopLe, hcapPos,
            hcapLe, hstkCapLe, hstkCapLt, hstkFit, by simpa using htotLen,
            fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h
              · exact Nat.le_refl 2
              · exact hrestStLe f h,
            Or.inl hoom0,
            fun _ => ⟨Or.inl rfl, ⟨hwf2, hexp2, hrestOk⟩,
              fun _ => ⟨hbR, hbDb, hRb⟩, (fun h => by cases h)⟩⟩
          (by unfold MsLvlLoopMem; dsimp only; fperm m2b) rfl rfl)
      cases ho : fr.orig with
      | max a b =>
        rw [ho] at horigR horigDb
        rcases horigR with ⟨ap, bp, hcB, haR, hbR⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok hStAsc hcB (idx := 1#32) (by simp) hm2b_w ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact hgo b bp hcB (List.mem_cons_of_mem ap List.mem_cons_self) hbR
          (msLvl_depthBounded_max horigDb).2
          ⟨by dsimp [fr2, fr1]; rw [ho]; exact ⟨ap, bp, hcB, haR, hbR⟩,
           by dsimp [fr2, fr1]; rw [ho]; exact horigDb, hRorig,
           by dsimp [fr2, fr1]; rw [ho]; exact Or.inr ⟨rfl, hresR, hresDb⟩⟩
          (by simp [fr2, fr1, MsLvlFrame.expectChild, ho])
          (by rw [ho]; simp [msLvlFrameWork])
      | imax a b =>
        rw [ho] at horigR horigDb
        rcases horigR with ⟨ap, bp, hcB, haR, hbR⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok hStAsc hcB (idx := 1#32) (by simp) hm2b_w ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact hgo b bp hcB (List.mem_cons_of_mem ap List.mem_cons_self) hbR
          (msLvl_depthBounded_imax horigDb).2
          ⟨by dsimp [fr2, fr1]; rw [ho]; exact ⟨ap, bp, hcB, haR, hbR⟩,
           by dsimp [fr2, fr1]; rw [ho]; exact horigDb, hRorig,
           by dsimp [fr2, fr1]; rw [ho]; exact Or.inr ⟨rfl, hresR, hresDb⟩⟩
          (by simp [fr2, fr1, MsLvlFrame.expectChild, ho])
          (by rw [ho]; simp [msLvlFrameWork])
      | succ _ => rw [ho] at hstWf; omega
      | _ => rw [ho] at hstWf; exact False.elim hstWf
    · -- `st == 2`: MAX/IMAX combine LHS & RHS
      rw [hst2]; fsimp [wpU2]
      refine jnz_np2 (by decide) (wp_fwd_join2 fun Ja2 hJa2 => ?_)
      fsimp [wpU2]; refine jnz_np2 (by decide) ?_
      refine msLvl_stk3_load 2 fr.lhs (by decide) rfl hfitL hm2B haddr2 ?_
      have hbin : ∃ (isMax : Bool) (u1 u2 : LkLevel),
          fr.orig = (if isMax then .max u1 u2 else .imax u1 u2) ∧
          LiveLevelIn st.H fr.lhs fr.lhsL ∧ fr.lhsL.DepthBounded := by
        cases ho : fr.orig with
        | max a b =>
          rw [ho] at hstWf; rcases hstWf with h1 | ⟨_, hl, hdb⟩
          · omega
          · exact ⟨true, a, b, rfl, hl, hdb⟩
        | imax a b =>
          rw [ho] at hstWf; rcases hstWf with h1 | ⟨_, hl, hdb⟩
          · omega
          · exact ⟨false, a, b, rfl, hl, hdb⟩
        | succ _ => rw [ho] at hstWf; omega
        | _ => rw [ho] at hstWf; exact False.elim hstWf
      rcases hbin with ⟨isMax, u1, u2, hfrOrig, hlhsR, hlhsDb⟩
      have hStBin : LkAlgRcState M st.H
          (rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs) st.res) := by
        rwa [rcAddList_cons_owned_eq2 R0 fr rest hst2] at hStAsc
      refine wp_join_state1 (t := i32) (α := BitVec 32) id
        (fun unc m' => m' = m2 ∧ (unc = 0#32 ∨ unc = 1#32))
        (fun _Junc unc m' ⟨hmEq, hunc⟩ => ?_) (fun Junc hJunc => ?_)
      · subst hmEq
        refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap × LkLevel) Prod.fst
          (fun ⟨out', H1, outL⟩ m3 =>
            st.H ⊆_heap H1 ∧
            LkAlgRcState M H1 (if out' = 0#64 then
                rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs) st.res
              else rcAdd1 (rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest))
                fr.lhs) st.res) out') ∧
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆
              (bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++
                st.tail) ⋆ F)) m3 ∧
            (out' ≠ 0#64 → LiveLevelIn H1 out' outL ∧ outL.DepthBounded)) ?_ ?_
        · rintro _Jout ⟨out', H1, outL⟩ m3 ⟨hle1, hSt1, hm3, houtR⟩
          have h01_1 := msLvl_step_mono_heap h01 hle1
          have hrest1 := msLvlFramesOk_step hSt0 h01 (fun _ => Nat.le_refl _)
            hle1.to_on hrestOk
          by_cases ho0 : out' = 0#64
          · rw [ite_eq_left ho0] at hSt1
            have hSw : rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs)
                st.res = rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) st.res)
                fr.lhs := by funext q; simp only [rcAdd1]; omega
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkAlgRc_dec hFrCur (hSw ▸ hSt1) hm3 fun _ H2 m4 hle2 hSt2 hm4 => ?_
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkAlgRc_dec hFrCur hSt2 hm4 fun _ H3 m5 hle3 hSt3 hm5 =>
              wp_fwd_join2 fun J5 hJ5 => ?_
            have h01_2 := msLvl_step_trans hSt0
              (fun q => Nat.le_trans (rcAddList_ge_base R0 _ q) (rc_le_add1 _ _ q))
              h01_1 hle2
            have h01_3 := msLvl_step_trans hSt0 (rcAddList_ge_base R0 _) h01_2 hle3
            have hm5p : (LkTwoZoneExtInv rt H3 LkPersistMap.empty
                (ext0.insert st.stk st.stkCap) ⋆
                bytes st.stk (bytes64 (msLvlFramesWords rest.reverse) ++
                  (bytes64 fr.words ++ st.tail)) ⋆ F) m5 := by
              rw [← bytes64_msLvl_pop]; fperm hm5
            fsimp [wpU2]
            refine jnz_p2 ho0 (hJ5 _ m5 (hJa2 _ m5 (hJa' { st with
                top := st.top - 1#64, oom := 1#32, H := H3, frames := rest,
                tail := bytes64 fr.words ++ st.tail } m5
              (by simp [MsLvlLoopSt.meas, hoom0]; omega)
              ⟨h01_3, by simpa [msLvlCurRc] using hSt3, hstk0, hstkNone, htpSub.symm,
                by dsimp only; rw [htpSub]; omega, hcapPos, hcapLe, hstkCapLe,
                hstkCapLt, hstkFit, htlPop, hrestStLe, Or.inr rfl,
                fun h => by cases h⟩ hm5p rfl rfl)))
          · rw [ite_eq_right ho0] at hSt1
            obtain ⟨hout1, houtDb⟩ := houtR ho0
            have hSw1 : rcAdd1 (rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest))
                fr.lhs) st.res) out' =
                rcAdd1 (rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) out')
                  st.res) fr.lhs := by funext q; simp only [rcAdd1]; omega
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkAlgRc_dec hFrCur (hSw1 ▸ hSt1) hm3 fun _ H2 m4 hle2 hSt2 hm4 => ?_
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkAlgRc_dec hFrCur hSt2 hm4 fun _ H3 m5 hle3 hSt3 hm5 =>
              wp_fwd_join2 fun J5 hJ5 => ?_
            have hR1 : ∀ q, rcAddList R0 (msLvlFramesOwned rest) q ≤
                rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) out') st.res q :=
              fun q => Nat.le_trans (rc_le_add1 _ _ q) (rc_le_add1 _ _ q)
            have h01_2 := msLvl_step_trans hSt0
              (fun q => Nat.le_trans (rcAddList_ge_base R0 _ q) (hR1 q)) h01_1 hle2
            have h01_3 := msLvl_step_trans hSt0
              (fun q => Nat.le_trans (rcAddList_ge_base R0 _ q) (rc_le_add1 _ _ q))
              h01_2 hle3
            have hrest2 := msLvlFramesOk_step hSt0 h01_1 hR1 hle2 hrest1
            have hrest3 := msLvlFramesOk_step hSt0 h01_2 (rc_le_add1 _ _) hle3 hrest2
            have hout2 := liveLevelIn_mono_on hle2 (heapClosed_reach H1 _)
              (TwoZoneReach.root (by unfold rcSupp rcAdd1; rw [ite_eq_left rfl]; omega))
              hout1
            have hout3 := liveLevelIn_mono_on hle3 (heapClosed_reach H2 _)
              (TwoZoneReach.root (by unfold rcSupp rcAdd1; rw [ite_eq_left rfl]; omega))
              hout2
            have hm5p : (LkTwoZoneExtInv rt H3 LkPersistMap.empty
                (ext0.insert st.stk st.stkCap) ⋆
                bytes st.stk (bytes64 (msLvlFramesWords rest.reverse) ++
                  (bytes64 fr.words ++ st.tail)) ⋆ F) m5 := by
              rw [← bytes64_msLvl_pop]; fperm hm5
            fsimp [wpU2]
            refine jnz_np2 ho0 (hJ5 _ m5 (hJa2 _ m5 (by
              rw [hhr1]
              exact hJa' { st with
                  top := st.top - 1#64, hasRes := 1#32, res := out',
                  H := H3, frames := rest, tail := bytes64 fr.words ++ st.tail,
                  topL := fr.orig, resL := outL } m5
                (by simp only [MsLvlLoopSt.meas, hfrEq, msLvlStackWork, hoom0, hhr1,
                      hst2, msLvlFrameWork]; cases isMax <;> simp [hfrOrig])
                ⟨h01_3, by simpa [msLvlCurRc, hoom0] using hSt3, hstk0, hstkNone,
                  htpSub.symm, by dsimp only; rw [htpSub]; omega, hcapPos, hcapLe,
                  hstkCapLe, hstkCapLt, hstkFit, htlPop, hrestStLe, Or.inl hoom0,
                  fun _ => ⟨Or.inr rfl, hrest3, (fun h => by cases h),
                    fun _ => ⟨hout3, houtDb⟩⟩⟩ hm5p rfl rfl)))
        · intro Jout hJout; fsimp [wpU2]
          rcases hunc with rfl | rfl
          · refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            have hneZ : fr.orig ≠ .zero := by cases isMax <;> simp [hfrOrig]
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine tz_level_tag_ok hStBin horigR hneZ hm2_w ?_
            refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap × LkLevel)
              Prod.fst
              (fun ⟨out', H1, outL⟩ m3 =>
                st.H ⊆_heap H1 ∧
                LkAlgRcState M H1 (if out' = 0#64 then
                    rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs) st.res
                  else rcAdd1 (rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest))
                    fr.lhs) st.res) out') ∧
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty
                  (ext0.insert st.stk st.stkCap) ⋆
                  (bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++
                    st.tail) ⋆ F)) m3 ∧
                (out' ≠ 0#64 → LiveLevelIn H1 out' outL ∧ outL.DepthBounded))
              (fun _ p m3 hp => hJout p m3 hp) fun Jmk hJmk => ?_
            cases isMax
            · rw [hfrOrig]; dsimp only [msLvlTag]; fsimp [wpU2]
              refine jnz_np2 (by decide) ?_
              apply wp_call_of_spec; apply hMkIMax
              dsimp only [vals, Arg.val, lkLevelMkIMaxRcSpec]
              exact ⟨M, st.H, rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest))
                  fr.lhs) st.res, ext0.insert st.stk st.stkCap, _, fr.lhsL, st.resL,
                hFrCur, hStBin, hlhsR, hresR, hlhsDb, hresDb, hm2_w,
                fun r H1 m3 hle1 hSt1 hm3 hr =>
                  hJmk (r, H1, LkLevel.mkIMax fr.lhsL st.resL) m3 ⟨hle1, hSt1, hm3, hr⟩⟩
            · rw [hfrOrig]; dsimp only [msLvlTag]; fsimp [wpU2]
              refine jnz_p2 rfl ?_
              apply wp_call_of_spec; apply hMkMax
              dsimp only [vals, Arg.val, lkLevelMkMaxRcSpec]
              exact ⟨M, st.H, rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest))
                  fr.lhs) st.res, ext0.insert st.stk st.stkCap, _, fr.lhsL, st.resL,
                hFrCur, hStBin, hlhsR, hresR, hlhsDb, hresDb, hm2_w,
                fun r H1 m3 hle1 hSt1 hm3 hr =>
                  hJmk (r, H1, LkLevel.mkMax fr.lhsL st.resL) m3 ⟨hle1, hSt1, hm3, hr⟩⟩
          · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            have horigNe0 : fr.origp ≠ 0#64 := by
              cases isMax <;> (
                rw [hfrOrig] at horigR; rcases horigR with ⟨_, _, hc, _, _⟩; exact hc.1)
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            exact lkAlgRc_inc hStBin (liveLevelIn_liveObjAt2 horigR) hm2_w
              fun m3 hle1 hSt1 hm3 =>
                hJout (fr.origp, st.H.incAtN fr.origp 1, fr.orig) m3
                  ⟨hle1, by rw [ite_eq_right horigNe0]; exact hSt1, hm3,
                    fun _ => ⟨liveLevelIn_mono hle1 horigR, horigDb⟩⟩
      · have hcBin : ∃ u1p u2p, LkTwoZoneCtor st.H LkPersistMap.empty fr.origp
            (if isMax then 2 else 3) [u1p, u2p] (scalarToBytes i64 fr.orig.data) := by
          cases isMax <;> (rw [hfrOrig] at horigR ⊢; rcases horigR with ⟨a, b, hc, _, _⟩
                           exact ⟨a, b, hc⟩)
        obtain ⟨u1p, u2p, hcB⟩ := hcBin
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok hStBin hcB (idx := 0#32) (by simp) hm2_w ?_
        dsimp only [List.getElem_cons_zero]; fsimp [wpU2]
        by_cases hlEq : fr.lhs = u1p
        · refine jnz_p2 hlEq ?_
          refine wp_join_state1 (t := i32) (α := BitVec 32) id
            (fun unc m' => m' = m2 ∧ (unc = 0#32 ∨ unc = 1#32))
            (fun _ unc m' h => hJunc unc m' h) fun Junc2 hJunc2 => ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine tz_ctor_get_ok hStBin hcB (idx := 1#32) (by simp) hm2_w ?_
          dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; fsimp [wpU2]
          by_cases hrEq : st.res = u2p
          · exact jnz_p2 hrEq (hJunc2 1#32 m2 ⟨rfl, Or.inr rfl⟩)
          · exact jnz_np2 hrEq (hJunc2 0#32 m2 ⟨rfl, Or.inl rfl⟩)
        · exact jnz_np2 hlEq (hJunc 0#32 m2 ⟨rfl, Or.inl rfl⟩)

theorem lk_level_instantiate_ms_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hHasP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamMsSpec)
    (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec)
    (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxRcSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxRcSpec) :
    ∀ xs m Q X, lkLevelInstantiateMsSpec xs m Q X →
      Func.wp Γ lk_level_instantiate.body xs m Q X := by
  dsimp [lk_level_instantiate]
  rintro ⟨rt, pool, u0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0, ext0, F, u0, lps, lvs, hFr0, hSt0, hu0, hdb0, hRu0, hps0, hRps0,
      hvs0, hvDb, hRvs0, hm0, hQ0⟩
  unfold Func.wp lk_level_instantiate_body
  have hu0Ne0 : u0p ≠ 0#64 := by
    cases u0 with
    | zero => rw [hu0]; decide
    | succ _ | param _ | mvar _ => rcases hu0 with ⟨_, hc, _⟩; exact hc.1
    | max _ _ | imax _ _ => rcases hu0 with ⟨_, _, hc, _, _⟩; exact hc.1
  refine wp_join_state0 (α := Unit) (fun _ m' => m' = m0)
    (fun _ _ _ hm' => by
      subst hm'; dsimp only [Blocks.get]
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkAlgRc_inc hSt0 (liveLevelIn_liveObjAt2 hu0) hm0 fun m1 hle1 hSt1 hm1 => ?_
      exact hQ0 u0p (H0.incAtN u0p 1) m1 hle1.to_on (by rw [ite_eq_right hu0Ne0]; exact hSt1) hm1
        fun _ => ⟨u0, liveLevelIn_mono hle1 hu0, hdb0⟩)
    fun Jsc hJsc => ?_
  apply wp_call_of_spec; apply hHasP; dsimp only [vals, Arg.val]
  refine tz_level_has_param_ok hSt0 hu0 hdb0 hm0 ?_
  cases hhp0 : u0.structHasParam with
  | false => fsimp [wpU2]; exact jnz_p2 rfl (hJsc () m0 rfl)
  | true =>
    fsimp [wpU2]; refine jnz_np2 (by decide) ?_
    cases lps with
    | nil =>
      have h1 : psp = 1#64 := hps0; subst h1
      exact ⟨fun _ => hJsc () m0 rfl, fun h => absurd h (by decide)⟩
    | cons p0 pRest =>
      have handP : (psp &&& 1#64) = 0#64 := by
        rcases hps0 with ⟨_, _, hc, _, _⟩; exact (isTaggedScalar_false_iff_and1_eq psp).mp hc.2.1
      refine ⟨fun h => absurd handP h, fun _ => ?_⟩
      cases lvs with
      | nil =>
        have h1 : vsp = 1#64 := hvs0; subst h1
        exact ⟨fun _ => hJsc () m0 rfl, fun h => absurd h (by decide)⟩
      | cons v0 vRest =>
        have handV : (vsp &&& 1#64) = 0#64 := by
          rcases hvs0 with ⟨_, _, hc, _, _⟩; exact (isTaggedScalar_false_iff_and1_eq vsp).mp hc.2.1
        refine ⟨fun h => absurd handV h, fun _ => ?_⟩
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_malloc_buf hm0 fun sraw m1 hresM => ?_
        rcases hresM with ⟨rfl, hm1⟩ |
            ⟨stkCap0, hsraw0, _, hszLe, _, _, _, hsrawFit, hsrawNone, _, hm1⟩
        · fsimp [wpU2]
          exact jnz_p2 rfl (hQ0 0#64 H0 m1 (LkHeapLeOn.refl _ H0)
            (by rw [ite_eq_left rfl]; exact hSt0) hm1 fun h => absurd rfl h)
        · have hcapGe : 384 ≤ stkCap0 := by simpa using hszLe
          obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
            (region sraw stkCap0 ⋆ _) m1)
          fsimp [wpU2]; refine jnz_np2 hsraw0 ?_
          refine wp_join_state (ts := MsLvlLoopTs) (α := MsLvlLoopSt) MsLvlLoopSt.proj
            (fun st m' => MsLvlLoopInv M H0 R0 ext0 st ∧
              (st.oom = 0#32 → st.frames = [] ∧ st.hasRes = 1#32) ∧
              MsLvlLoopMem rt ext0 F st m')
            (fun _ st m' ⟨hinvB, hdoneB, hmB⟩ =>
              msLvl_after_loop_wp hFree hDec hSt0 hFr0 hinvB hdoneB hmB hQ0)
            fun B hB => ?_
          refine wp_while_record (ts := MsLvlLoopTs) (α := MsLvlLoopSt) MsLvlLoopSt.proj
            MsLvlLoopSt.meas (MsLvlLoopInv M H0 R0 ext0) (MsLvlLoopMem rt ext0 F) emp
            (fun _L hL => hL ⟨16#64, sraw, 0#64, u0p, 0#32, 0#64, 0#32, H0, stkCap0, [], bs1,
                u0, .zero⟩ m1
              ⟨LkHeapLeOn.refl _ H0, by simpa [msLvlCurRc, msLvlFramesOwned, rcAddList] using hSt0,
               hsraw0, hsrawNone, rfl, by dsimp; decide, by dsimp; decide, by dsimp; decide,
               hcapGe, by dsimp; omega, hsrawFit,
               by simp [hbs1Len], (fun _ h => by cases h), Or.inl rfl,
               fun _ => ⟨Or.inl rfl, trivial, fun _ => ⟨hu0, hdb0, hRu0⟩, (fun h => by cases h)⟩⟩
              (by rw [sep_emp]; unfold MsLvlLoopMem; dsimp only [List.reverse_nil, msLvlFramesWords,
                    List.flatMap_nil, bytes64, List.nil_append]; fperm hm1r))
            fun L st m2 hinv hm2 ih => ?_
          rw [sep_emp] at hm2; dsimp only [Blocks.get, MsLvlLoopSt.proj]
          have hinvF := hinv
          rcases hinv with ⟨h01, hStC, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
            hstkCapLt, hstkFit, htotLen, hfrStLe, hoomOr, hok⟩
          have hL : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
              MsLvlLoopMem rt ext0 F st' m' → L st'.proj m' := fun st' m' hmt hi' hm' =>
            ih st' m' hmt hi' (by rw [sep_emp]; exact hm')
          have hFrCur : LkExtFramed (ext0.insert st.stk st.stkCap)
              (bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F) :=
            msLvl_extFramed_insert_bytes hFr0 (by
              rw [List.length_append, bytes64_length, msLvlFramesWords_len, List.length_reverse]
              omega)
          fsimp [wpU2]
          rcases hoomOr with hoom0 | hoom1
          · refine jnz_p2 hoom0 (wp_fwd_join2 fun Jc hJc => ?_)
            have hJc' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
                MsLvlLoopMem rt ext0 F st' m' → Jc st'.proj m' := fun st' m' hmt hi' hm' =>
              hJc _ m' (hL st' m' hmt hi' hm')
            obtain ⟨hhrOr, hfrsOk, hhr0Ok, hhr1Ok⟩ := hok hoom0
            apply FC.Head.head_wp_cmp_eq rfl rfl
            rcases hhrOr with hhr0 | hhr1
            · -- DESCENT (`hasRes = 0#32`)
              refine jnz_t2 (beq_iff_eq.mpr hhr0) (wp_fwd_join2 fun Jd hJd => ?_)
              exact msLvl_descent_wp (pool := pool) (B := B) (Q := Q) (X := X)
                hRealloc hTag hGet hInc hHasP hLkP hFr0 hSt0
                hps0 hRps0 hvs0 hvDb hRvs0 hinvF hm2 hoom0 hhr0 hL hJc' hJd
            · -- ASCENT (`hasRes = 1#32`)
              refine jnz_f2 (by rw [hhr1]; decide) ?_
              exact msLvl_ascent_wp (pool := pool) (psp := psp) (vsp := vsp) (L := L)
                (Q := Q) (X := X) hTag hGet hInc hDec hMkSucc hMkMax hMkIMax hFr0 hSt0
                hinvF hm2 hoom0 hhr1 hB hJc'
          · exact jnz_np2 (by rw [hoom1]; decide)
              (hB st m2 ⟨hinvF, (fun h => by rw [hoom1] at h; cases h), hm2⟩)

#assert_std3 lkAlgRc_level_mk_succ
#assert_std3 lkAlgRc_list_cons_lvls
#assert_std3 lkAlgRc_expr_mk_sort
#assert_std3 lkAlgRc_expr_mk_const
#assert_std3 lkLevelLookupParamMsSpec
#assert_std3 lkLevelLookupParamMsSpec_mono
#assert_std3 lkLevelLookupParamMsSpec_xfree
#assert_std3 lk_level_lookup_param_ms_wp
#assert_std3 lkLevelInstantiateMsSpec
#assert_std3 lkLevelInstantiateMsSpec_mono
#assert_std3 lkLevelInstantiateMsSpec_xfree
#assert_std3 lk_level_instantiate_ms_wp

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
