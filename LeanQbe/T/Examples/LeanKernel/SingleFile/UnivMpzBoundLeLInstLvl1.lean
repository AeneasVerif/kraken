/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeAbstract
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
# Wave-E6 Inclusive-MPZ Level Instantiate Part 1 (`SingleFile/UnivMpzBoundLeLInstLvl1`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ constructor
lifts, `lk_level_lookup_param_le_wp`, and `lk_level_instantiate` loop infrastructure (`LkLvlOk`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1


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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore hiding LkRcDfsLoopMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
  (liveLevelIn_msStep liveLpsIn_msStep liveLevelsIn_msStep)
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLInstLvl1 leaked arch imports: {arch.toList}"

/-- Bundled level well-formedness (`DepthBounded ∧ LkLevelNatsBound`). -/
public abbrev LkLvlOk (u : LkLevel) : Prop :=
  u.DepthBounded ∧ LkLevelNatsBound u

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

public section

`LiveLevelIn H' r (.succ lu) ∧ (LkLevel.succ lu).DepthBounded`). -/
theorem lkAlgLe_level_mk_succ {M : Nat} {rt u : BitVec 64} {lu : LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 R u))
    (hu : LiveLevelIn H u lu) (hdb : lu.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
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
    exact lkAlgLe_dec hFr hSt hm fun _ H' m' hle _ hSt' hm' =>
      hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rw [ite_eq_right hov]
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
    · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl2 regs) hm1
      exact lkAlgLe_dec hFr hSt hm1TZ fun _ H' m' hle _ hSt' hm' =>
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
      obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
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
`LkAlgHeapInvLe`: steals `rcAdd1 (rcAdd1 R hd) tl` → `R` (`0#64`) or `rcAdd1 R r` (`u :: us`). -/
theorem lkAlgLe_list_cons_lvls {M : Nat} {rt hd tl : BitVec 64} {u : LkLevel} {us : List LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R hd) tl))
    (hhd : LiveLevelIn H hd u) (htl : LiveLevelsIn H tl us)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelsIn H' r (u :: us)) → Q (r, ()) m') :
    lkListConsExtSpec (rt, hd, tl, ()) m Q X := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl2 regs) hm1
    have hSwap : rcAdd1 (rcAdd1 R hd) tl = rcAdd1 (rcAdd1 R tl) hd := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgLe_dec hFr (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hle1 _ hSt1 hm2 => ?_
    refine lkAlgLe_dec hFr hSt1 hm2 fun _ H2 m3 hle2 _ hSt2 hm3 => ?_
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
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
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

/-- Exact-RC `lk_expr_mk_sort` (`lkExprMkSortExtSpec`) on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`:
steals `rcAdd1 R u` → `R` (`0#64`) or `rcAdd1 R r` (`LiveExprIn H' r (.sort lu)`). -/
theorem lkAlgLe_expr_mk_sort {M : Nat} {rt u : BitVec 64} {lu : LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 R u))
    (hu : LiveLevelIn H u lu) (hdb : lu.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort lu)) → Q (r, ()) m') :
    lkExprMkSortExtSpec (rt, u, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have huAt := lkLiveHeapInv_extract_level_data hinv hu
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨lu.data, regs, live, rm, R0, huAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl2 regs) hm1
    exact lkAlgLe_dec hFr hSt hm1TZ fun _ H' m' hle _ hSt' hm' =>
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
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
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

/-- Exact-RC `lk_expr_mk_const` (`lkExprMkConstExtSpec`) on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`:
steals `rcAdd1 (rcAdd1 R nm) us` → `R` (`0#64`) or `rcAdd1 R r`
(`LiveExprIn H' r (.const nmN usL)`). -/
theorem lkAlgLe_expr_mk_const {M : Nat} {rt nm us : BitVec 64} {nmN : LkName} {usL : List LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R nm) us))
    (hnm : LiveNameIn H nm nmN) (hus : LiveLevelsIn H us usL) (hdb : ∀ u ∈ usL, u.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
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
    refine lkAlgLe_dec hFr (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hle1 _ hSt1 hm2 => ?_
    refine lkAlgLe_dec hFr hSt1 hm2 fun _ H2 m3 hle2 _ hSt2 hm3 => ?_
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
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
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

/-! ## 2. Read-Only `lk_level_lookup_param` on `LkTwoZoneExtInv` + `LkAlgHeapInvLe` -/

/-- Exact read-only memory-safety spec of `lk_level_lookup_param` over `LkTwoZoneExtInv` +
`LkAlgHeapInvLe`: returns `0#64` or a live `u ∈ lvs` reachable from `vsp`! -/
@[expose] def lkLevelLookupParamLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_pool, psp, vsp, target, ()) m Q _ =>
    ∃ (M : Nat) (rt : BitVec 64) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (F : Mem 64 → Prop) (lps : List LkName) (lvs : List LkLevel) (tn : LkName),
      LkAlgHeapInvLe M H R ∧ LiveLpsIn H psp lps ∧ LiveLevelsIn H vsp lvs ∧
      LiveNameIn H target tn ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r, (r = 0#64 ∨ ∃ u ∈ lvs, LiveLevelIn H r u ∧
        (∀ P, HeapReach H P vsp → HeapReach H P r)) → Q (r, ()) m

theorem lkLevelLookupParamLeSpec_mono : SpecMono lkLevelLookupParamLeSpec := by
  rintro ⟨pool, psp, vsp, target, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, rt, H, R, ext, F, lps, lvs, tn, hSt, hps, hvs, ht, hm, hQ⟩ himp
  exact ⟨M, rt, H, R, ext, F, lps, lvs, tn, hSt, hps, hvs, ht, hm,
    fun r hr => himp _ _ (hQ r hr)⟩

theorem lkLevelLookupParamLeSpec_xfree : lkLevelLookupParamLeSpec.XFree := by xfree

theorem lk_level_lookup_param_le_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) :
    ∀ xs m Q X, lkLevelLookupParamLeSpec xs m Q X →
      Func.wp Γ lk_level_lookup_param.body xs m Q X := by
  dsimp [lk_level_lookup_param]
  rintro ⟨pool, ps0, vs0, target, ⟨⟩⟩ m Q X
    ⟨M, rt, H, R, ext, F, lps0, lvs0, tn, hSt, hps0, hvs0, ht, hm, hQ0⟩
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hmpz0 : UnivTcDefEqDeltaWpBase.LkHeapMpzWf H := fun p o a s d ls c hp hpay =>
    Nat.lt_of_le_of_lt (hSt.2.2.2.2.1 p o a s d ls c hp hpay) (by decide)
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
      refine tz_ctor_get_ok_le hSt hcP (idx := 0#32) (by simp) hm ?_
      dsimp only [List.getElem_cons_zero]
      apply wp_call_of_spec; apply hNEq
      dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
      refine ⟨p, tn, liveNameIn_upNameAt hinv hmpz0 hpR, htAt, ?_⟩
      by_cases hEq : p = tn
      · rw [ite_eq_left hEq]; fsimp [wpU2]
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok_le hSt hcV (idx := 0#32) (by simp) hm ?_
        dsimp only [List.getElem_cons_zero]
        exact hQ0 hpv (Or.inr ⟨v, hsub v List.mem_cons_self, hvR,
          hReachChild hpv List.mem_cons_self⟩)
      · rw [ite_eq_right hEq]; fsimp [wpU2]
        refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok_le hSt hcP (idx := 1#32) (by simp) hm ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok_le hSt hcV (idx := 1#32) (by simp) hm ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact ih (tpp, tpv, pns', lvs') m (by simp)
          ⟨hptR, hvtR, fun u hu => hsub u (List.mem_cons_of_mem v hu),
            hReachChild tpv (List.mem_cons_of_mem hpv List.mem_cons_self)⟩
          (by rw [sep_emp])

end


/-! ## 3. Exact-RC `lk_level_instantiate` on `LkTwoZoneExtInv` + `LkAlgHeapInvLe` -/

@[expose] public def msLvlTag : LkLevel → BitVec 32
  | .zero => 0#32 | .succ _ => 1#32 | .max _ _ => 2#32
  | .imax _ _ => 3#32 | .param _ => 4#32 | .mvar _ => 5#32

public theorem msLvl_depthBounded_succ {a : LkLevel} (h : LkLvlOk (LkLevel.succ a)) :
    LkLvlOk a :=
  ⟨by dsimp [LkLvlOk, LkLevel.DepthBounded, LkLevel.structDepth] at h ⊢; omega, h.2⟩

public theorem msLvl_depthBounded_max {a b : LkLevel} (h : LkLvlOk (LkLevel.max a b)) :
    LkLvlOk a ∧ LkLvlOk b :=
  ⟨⟨by dsimp [LkLvlOk, LkLevel.DepthBounded, LkLevel.structDepth] at h ⊢
       have h1 := h.1; simp only [Nat.max_def] at h1; split at h1 <;> omega, h.2.1⟩,
   ⟨by dsimp [LkLvlOk, LkLevel.DepthBounded, LkLevel.structDepth] at h ⊢
       have h1 := h.1; simp only [Nat.max_def] at h1; split at h1 <;> omega, h.2.2⟩⟩

public theorem msLvl_depthBounded_imax {a b : LkLevel} (h : LkLvlOk (LkLevel.imax a b)) :
    LkLvlOk a ∧ LkLvlOk b :=
  ⟨⟨by dsimp [LkLvlOk, LkLevel.DepthBounded, LkLevel.structDepth] at h ⊢
       have h1 := h.1; simp only [Nat.max_def] at h1; split at h1 <;> omega, h.2.1⟩,
   ⟨by dsimp [LkLvlOk, LkLevel.DepthBounded, LkLevel.structDepth] at h ⊢
       have h1 := h.1; simp only [Nat.max_def] at h1; split at h1 <;> omega, h.2.2⟩⟩

public theorem msLvl_step_trans {M : Nat} {H0 H1 H2 : LkHeapMap} {R0 R1 : BitVec 64 → Nat}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hRle : ∀ p, R0 p ≤ R1 p)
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

public theorem msLvl_step_mono_heap {H0 H1 H2 : LkHeapMap} {R0 : BitVec 64 → Nat}
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1) (h12 : H1 ⊆_heap H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H2 :=
  h01.trans h12.to_on

public theorem msLvl_liveLevel_step {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {p : BitVec 64} {u : LkLevel}
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
    (hR : HeapReach H0 (rcSupp R0) p) (hu : LiveLevelIn H0 p u) : LiveLevelIn H p u :=
  liveLevelIn_mono_on h01 (heapClosed_reach H0 _) hR hu

public theorem msLvl_reach_step {M : Nat} {H0 H1 : LkHeapMap} {R0 R1 : BitVec 64 → Nat}
    {p : BitVec 64} (hSt0 : LkAlgHeapInvLe M H0 R0) (hRle : ∀ q, R0 q ≤ R1 q)
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hp : HeapReach H0 (rcSupp R0) p) : HeapReach H1 (rcSupp R1) p :=
  heapReach_mono_root (fun x hx => by unfold rcSupp at *; have := hRle x; omega) p
    (heapReach_of_heapLeOn (liveFootprint_reach hSt0.2.1 hSt0.2.2.2.2.2.2.2) h01
      (fun _ h => TwoZoneReach.root h) p hp)

public theorem msLvl_reach_child_back {M : Nat} {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {p c : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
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

public theorem msLvl_extFramed_insert_bytes {ext0 : AllocMap} {p : BitVec 64} {cap : Nat}
    {bs : List UInt8} {F : Mem 64 → Prop} (hFr : LkExtFramed ext0 F) (hpos : 0 < bs.length) :
    LkExtFramed (ext0.insert p cap) (bytes p bs ⋆ F) :=
  lkExtFramed_insert (fun _ hm => region_mem_base (by omega) (bytes_to_region hm)) hFr

public theorem tz_level_tag_ok {M : Nat} {rt p : BitVec 64} {u : LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgHeapInvLe M H R) (hu : LiveLevelIn H p u)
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

public theorem tz_level_has_param_ok {M : Nat} {rt p : BitVec 64} {u : LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgHeapInvLe M H R) (hu : LiveLevelIn H p u)
    (hdb : LkLvlOk u) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if u.structHasParam then 1#32 else 0#32, ()) m) :
    lkLevelHasParamSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hAt := lkLiveHeapInv_extract_level_data hinv hu
  dsimp only [lkLevelHasParamSpec, lkLevelDataSpec, lkLevelDataAt] at hAt ⊢
  by_cases hsc : isTaggedScalar p = true
  · rw [ite_eq_left hsc] at hAt ⊢; rw [← hAt, (lkLevel_data_invariant u hdb.1).2.1]; exact hQ
  · rw [ite_eq_right hsc] at hAt ⊢
    obtain ⟨hdr, R0, hR0⟩ := hAt
    refine ⟨hdr, u.data, R0, hR0, ?_⟩
    rw [(lkLevel_data_invariant u hdb.1).2.1]; exact hQ

public structure MsLvlFrame where
  orig  : LkLevel
  origp : BitVec 64
  st    : Nat
  lhs   : BitVec 64
  lhsL  : LkLevel

@[expose] public def MsLvlFrame.words (fr : MsLvlFrame) : List (BitVec 64) :=
  [fr.origp, BitVec.ofNat 64 fr.st, fr.lhs]

@[expose] public def MsLvlFrame.owned (fr : MsLvlFrame) : List (BitVec 64) :=
  if fr.st = 2 then [fr.lhs] else []

@[expose] public def msLvlFramesWords (frs : List MsLvlFrame) : List (BitVec 64) :=
  frs.flatMap MsLvlFrame.words

@[expose] public def msLvlFramesOwned (frs : List MsLvlFrame) : List (BitVec 64) :=
  frs.flatMap MsLvlFrame.owned

public theorem msLvlFramesWords_len (frs : List MsLvlFrame) :
    (msLvlFramesWords frs).length = 3 * frs.length := by
  induction frs with
  | nil => rfl
  | cons f fs ih =>
    change (f.words ++ msLvlFramesWords fs).length = 3 * (fs.length + 1)
    rw [List.length_append, ih]; simp [MsLvlFrame.words]; omega

public theorem msLvlFramesWords_rev_cons (fr : MsLvlFrame) (rest : List MsLvlFrame) :
    msLvlFramesWords (fr :: rest).reverse = msLvlFramesWords rest.reverse ++ fr.words := by
  simp [msLvlFramesWords, List.flatMap_append]

public theorem bytes64_msLvl_pop (fr : MsLvlFrame) (rest : List MsLvlFrame) (tl : List UInt8) :
    bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ tl =
      bytes64 (msLvlFramesWords rest.reverse) ++ (bytes64 fr.words ++ tl) := by
  rw [msLvlFramesWords_rev_cons, bytes64_append, List.append_assoc]

@[expose] public def msLvlDfsWork : LkLevel → Nat
  | .zero | .param _ | .mvar _ => 2
  | .succ a => 3 + msLvlDfsWork a
  | .max a b | .imax a b => 5 + msLvlDfsWork a + msLvlDfsWork b

@[expose] public def msLvlFrameWork (u : LkLevel) (st : Nat) : Nat :=
  match u with
  | .succ _ => 2
  | .max _ b | .imax _ b => if st = 1 then 4 + msLvlDfsWork b else 2
  | _ => 0

@[expose] public def msLvlStackWork : List MsLvlFrame → Nat
  | [] => 0
  | fr :: rest => msLvlFrameWork fr.orig fr.st + msLvlStackWork rest

@[expose] public def msLvlCurRc (R0 : BitVec 64 → Nat) (frs : List MsLvlFrame)
    (oom hasRes : BitVec 32) (res : BitVec 64) : BitVec 64 → Nat :=
  if oom = 0#32 ∧ hasRes = 1#32 then rcAdd1 (rcAddList R0 (msLvlFramesOwned frs)) res
  else rcAddList R0 (msLvlFramesOwned frs)

public theorem msLvlCurRc_ge (R0 : BitVec 64 → Nat) (frs : List MsLvlFrame)
    (oom hasRes : BitVec 32) (res : BitVec 64) (p : BitVec 64) :
    R0 p ≤ msLvlCurRc R0 frs oom hasRes res p := by
  unfold msLvlCurRc; split
  · exact Nat.le_trans (rcAddList_ge_base R0 _ p) (rc_le_add1 _ _ p)
  · exact rcAddList_ge_base R0 _ p

@[expose] public def MsLvlFrame.Wf (H0 H : LkHeapMap) (R0 : BitVec 64 → Nat)
    (fr : MsLvlFrame) : Prop :=
  LiveLevelIn H fr.origp fr.orig ∧ LkLvlOk fr.orig ∧ HeapReach H0 (rcSupp R0) fr.origp ∧
  match fr.orig with
  | .succ _ => fr.st = 0
  | .max _ _ | .imax _ _ =>
    fr.st = 1 ∨ (fr.st = 2 ∧ LiveLevelIn H fr.lhs fr.lhsL ∧ LkLvlOk fr.lhsL)
  | _ => False

@[expose] public def MsLvlFrame.expectChild (fr : MsLvlFrame) : LkLevel :=
  match fr.orig with
  | .succ a => a
  | .max a b | .imax a b => if fr.st = 1 then a else b
  | u => u

@[expose] public def MsLvlFramesOk (H0 H : LkHeapMap) (R0 : BitVec 64 → Nat) :
    List MsLvlFrame → LkLevel → Prop
  | [], _ => True
  | fr :: rest, topL =>
    fr.Wf H0 H R0 ∧ fr.expectChild = topL ∧ MsLvlFramesOk H0 H R0 rest fr.orig

public theorem msLvlFramesOk_step {M : Nat} {H0 H1 H2 : LkHeapMap}
    {R0 : BitVec 64 → Nat} {frs : List MsLvlFrame} {topL : LkLevel}
    {Rcur : BitVec 64 → Nat}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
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

public structure MsLvlLoopSt where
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

public abbrev MsLvlLoopTs : List Ty := [i64, i64, i64, i64, i32, i64, i32]

@[expose] public def MsLvlLoopSt.proj (s : MsLvlLoopSt) : Tup Val MsLvlLoopTs :=
  (s.cap, s.stk, s.top, s.cur, s.hasRes, s.res, s.oom, ())

@[expose] public def MsLvlLoopSt.meas (s : MsLvlLoopSt) : Nat :=
  if s.oom ≠ 0#32 then 0
  else 1 + msLvlStackWork s.frames + (if s.hasRes = 0#32 then msLvlDfsWork s.topL else 1)

@[expose] public def MsLvlLoopInv (M : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
    (ext0 : AllocMap)
    (s : MsLvlLoopSt) : Prop :=
  LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 s.H ∧
  LkAlgHeapInvLe M s.H (msLvlCurRc R0 s.frames s.oom s.hasRes s.res) ∧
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
      LiveLevelIn s.H s.cur s.topL ∧ LkLvlOk s.topL ∧ HeapReach H0 (rcSupp R0) s.cur) ∧
    (s.hasRes = 1#32 → LiveLevelIn s.H s.res s.resL ∧ LkLvlOk s.resL))

@[expose] public def MsLvlLoopMem (rt : BitVec 64) (ext0 : AllocMap) (F : Mem 64 → Prop)
    (s : MsLvlLoopSt) : Mem 64 → Prop :=
  LkTwoZoneExtInv rt s.H LkPersistMap.empty (ext0.insert s.stk s.stkCap) ⋆
    bytes s.stk (bytes64 (msLvlFramesWords s.frames.reverse) ++ s.tail) ⋆ F

public theorem bv64_w3_off0 (stk top : BitVec 64) :
    stk + (top * (3 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (8 * (3 * top.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod,
    show (3 : BitVec 64).toNat = 3 from rfl, show (8 : BitVec 64).toNat = 8 from rfl]
  congr 1; omega

public theorem bv64_w3_off (stk top : BitVec 64) (j : Nat) :
    stk + (top * (3 : BitVec 64) + BitVec.ofNat 64 j) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (8 * (3 * top.toNat + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod,
    show (3 : BitVec 64).toNat = 3 from rfl, show (8 : BitVec 64).toNat = 8 from rfl]
  congr 1; omega

public theorem bv64_stk3_realloc2 {cap : BitVec 64} (hpos : 0 < cap.toNat)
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

public theorem msLvl_stk3_load {stk : BitVec 64} {fr : MsLvlFrame} {rest : List MsLvlFrame}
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

public theorem msLvl_stk3_store_top {stk : BitVec 64} {fr fr' : MsLvlFrame}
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

public theorem msLvl_push1 {stk p v : BitVec 64} {ws : List (BitVec 64)} {tl : List UInt8}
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

public theorem msLvl_pop_arith {fr : MsLvlFrame} {rest : List MsLvlFrame} {top : BitVec 64}
    {tl : List UInt8} {stkCap : Nat}
    (hfl : rest.length + 1 = top.toNat) (htot : 24 * (rest.length + 1) + tl.length = stkCap) :
    (top - 1#64).toNat = rest.length ∧
    24 * rest.length + (bytes64 fr.words ++ tl).length = stkCap := by
  refine ⟨by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
          by rw [List.length_append, bytes64_length]; simp [MsLvlFrame.words]; omega⟩

public theorem rcAddList_cons_owned_ne2 (R0 : BitVec 64 → Nat) (fr : MsLvlFrame)
    (rest : List MsLvlFrame) (h : fr.st ≠ 2) :
    rcAddList R0 (msLvlFramesOwned (fr :: rest)) = rcAddList R0 (msLvlFramesOwned rest) := by
  simp [msLvlFramesOwned, MsLvlFrame.owned, h]

public theorem rcAddList_cons_owned_eq2 (R0 : BitVec 64 → Nat) (fr : MsLvlFrame)
    (rest : List MsLvlFrame) (h : fr.st = 2) :
    rcAddList R0 (msLvlFramesOwned (fr :: rest)) =
      rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs := by
  funext q; simp only [msLvlFramesOwned, List.flatMap_cons, MsLvlFrame.owned, h, ↓reduceIte,
    rcAddList_eval, rcAdd1, List.count_append]
  by_cases hq : q = fr.lhs
  · subst hq; simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte]; omega
  · have hc0 : List.count q [fr.lhs] = 0 := List.count_eq_zero.mpr (by simp [hq])
    rw [hc0, ite_eq_right hq]; omega

public theorem msLvl_after_loop_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    {M : Nat} {rt : BitVec 64} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext0 : AllocMap} {F : Mem 64 → Prop} {st : MsLvlLoopSt} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hinv : MsLvlLoopInv M H0 R0 ext0 st)
    (hdone : st.oom = 0#32 → st.frames = [] ∧ st.hasRes = 1#32)
    (hm : MsLvlLoopMem rt ext0 F st m)
    (hQ0 : ∀ r H' m', LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R0 else rcAdd1 R0 r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → ∃ u', LiveLevelIn H' r u' ∧ LkLvlOk u') → Q (r, ()) m') :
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
      LkAlgHeapInvLe M H' (if res' = 0#64 then R0 else rcAdd1 R0 res') ∧
      24 * frs'.length + tl'.length = st.stkCap ∧
      (res' ≠ 0#64 → ∃ u', LiveLevelIn H' res' u' ∧ LkLvlOk u') ∧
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
      have hStFin : LkAlgHeapInvLe M st.H (if st.res = 0#64 then R0 else rcAdd1 R0 st.res) := by
        rw [ite_eq_right hres0]
        simpa [msLvlCurRc, hoom0, hhr1, hfrNil, msLvlFramesOwned, rcAddList] using hStC
      exact ⟨fun h => absurd rfl h, fun _ =>
        hJd (st.top, st.res, st.H, st.frames, st.tail) m
          ⟨h01, hStFin, htotLen, fun _ => ⟨st.resL, hresR, hresDb⟩, hm⟩⟩
    · rw [hoom1]; fsimp [wpU2]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hStOom : LkAlgHeapInvLe M st.H (rcAddList R0 (msLvlFramesOwned st.frames)) := by
        simpa [msLvlCurRc, hoom1] using hStC
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × LkHeapMap × List MsLvlFrame × List UInt8)
        (fun a => (a.1, ())) (fun a => a.2.2.1.length)
        (fun ⟨tp, Hw, frs, tl⟩ =>
          LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw ∧
          LkAlgHeapInvLe M Hw (rcAddList R0 (msLvlFramesOwned frs)) ∧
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
            LkAlgHeapInvLe M Hw' (rcAddList R0 (msLvlFramesOwned rest)) ∧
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
          have hStDec : LkAlgHeapInvLe M Hw
              (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs) :=
            rcAddList_cons_owned_eq2 R0 fr rest hst2 ▸ hStw
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkAlgLe_dec hFrB hStDec (by fperm hm1) fun _ Hw' m2 hle' _ hSt' hm2 =>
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
`LkAlgHeapInvLe`: preserves `LkHeapLeOn (HeapReach H (rcSupp R)) H H'` and exact `LkRcInv`
unconditionally (including OOM and depth overflow!), returning `0#64` or a fresh `DepthBounded`
live `LkLevel` owned in `rcAdd1 R r`! -/
@[expose] def lkLevelInstantiateLeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u0p, psp, vsp, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (u0 : LkLevel) (lps : List LkName) (lvs : List LkLevel),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧
      LiveLevelIn H u0p u0 ∧ LkLvlOk u0 ∧ HeapReach H (rcSupp R) u0p ∧
      LiveLpsIn H psp lps ∧ HeapReach H (rcSupp R) psp ∧
      LiveLevelsIn H vsp lvs ∧ (∀ v ∈ lvs, LkLvlOk v) ∧ HeapReach H (rcSupp R) vsp ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → ∃ u', LiveLevelIn H' r u' ∧ LkLvlOk u') → Q (r, ()) m'

theorem lkLevelInstantiateLeSpec_mono : SpecMono lkLevelInstantiateLeSpec := by
  rintro ⟨rt, pool, u0p, psp, vsp, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, F, u0, lps, lvs, hFr, hSt, hu0, hdb0, hRu0, hps, hRps, hvs, hvDb, hRvs,
      hm, hQ⟩ himp
  exact ⟨M, H, R, ext, F, u0, lps, lvs, hFr, hSt, hu0, hdb0, hRu0, hps, hRps, hvs, hvDb, hRvs,
    hm, fun r H' m' hle hSt' hm' hr => himp _ _ (hQ r H' m' hle hSt' hm' hr)⟩

theorem lkLevelInstantiateLeSpec_xfree : lkLevelInstantiateLeSpec.XFree := by xfree

@[expose] public def msLvlLoopRoot (rt pool u0p psp vsp sraw : BitVec 64) : E64d :=
  lk_level_instantiate_body Val Cont (rt, pool, u0p, psp, vsp, ())
  |> kGrpED (ts := []) (fun _ _ => True)
  |> kCallD (bs := [i32]) (1#32, ()) |> kFD
  |> kLetD (ts := [i64]) (0#64, ()) |> kFD
  |> kLetD (ts := [i64]) (0#64, ()) |> kFD
  |> kLetD (ts := [i64]) (384#64, ())
  |> kCallD (bs := [i64]) (sraw, ()) |> kFD

@[expose] public def msLvlDescentExpr (rt pool psp vsp : BitVec 64) (B L Jc : Cont MsLvlLoopTs)
    (Jd : Cont MsLvlLoopTs) (st : Tup Val MsLvlLoopTs) : E64d :=
  msLvlLoopRoot rt pool 0#64 psp vsp 0#64 |> kGrpED B |> kGrpB0D L st
  |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED Jc
  |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED Jd

@[expose] public def msLvlAscentExpr (rt pool psp vsp : BitVec 64) (B L Jc : Cont MsLvlLoopTs)
    (st : Tup Val MsLvlLoopTs) : E64d :=
  msLvlLoopRoot rt pool 0#64 psp vsp 0#64 |> kGrpED B |> kGrpB0D L st
  |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED Jc
  |> kLetD (ts := [Ty.bool]) (false, ()) |> kJnzED


end

#assert_std3 LkLvlOk
#assert_std3 lkAlgLe_level_mk_succ
#assert_std3 lkAlgLe_list_cons_lvls
#assert_std3 lkAlgLe_expr_mk_sort
#assert_std3 lkAlgLe_expr_mk_const
#assert_std3 lkLevelLookupParamLeSpec
#assert_std3 lkLevelLookupParamLeSpec_mono
#assert_std3 lkLevelLookupParamLeSpec_xfree
#assert_std3 lk_level_lookup_param_le_wp
#assert_std3 msLvlTag
#assert_std3 msLvl_depthBounded_succ
#assert_std3 msLvl_depthBounded_max
#assert_std3 msLvl_depthBounded_imax
#assert_std3 msLvl_step_trans
#assert_std3 msLvl_step_mono_heap
#assert_std3 msLvl_liveLevel_step
#assert_std3 msLvl_reach_step
#assert_std3 msLvl_reach_child_back
#assert_std3 msLvl_extFramed_insert_bytes
#assert_std3 tz_level_tag_ok
#assert_std3 tz_level_has_param_ok
#assert_std3 msLvlFramesWords
#assert_std3 msLvlFramesOwned
#assert_std3 msLvlFramesWords_len
#assert_std3 msLvlFramesWords_rev_cons
#assert_std3 bytes64_msLvl_pop
#assert_std3 msLvlDfsWork
#assert_std3 msLvlFrameWork
#assert_std3 msLvlStackWork
#assert_std3 msLvlCurRc
#assert_std3 msLvlCurRc_ge
#assert_std3 MsLvlFramesOk
#assert_std3 msLvlFramesOk_step
#assert_std3 MsLvlLoopTs
#assert_std3 MsLvlLoopInv
#assert_std3 MsLvlLoopMem
#assert_std3 bv64_w3_off0
#assert_std3 bv64_w3_off
#assert_std3 bv64_stk3_realloc2
#assert_std3 msLvl_stk3_load
#assert_std3 msLvl_stk3_store_top
#assert_std3 msLvl_push1
#assert_std3 msLvl_pop_arith
#assert_std3 rcAddList_cons_owned_ne2
#assert_std3 rcAddList_cons_owned_eq2
#assert_std3 msLvl_after_loop_wp
#assert_std3 lkLevelInstantiateLeSpec
#assert_std3 lkLevelInstantiateLeSpec_mono
#assert_std3 lkLevelInstantiateLeSpec_xfree
#assert_std3 MsLvlFrame
#assert_std3 MsLvlFrame.words
#assert_std3 MsLvlFrame.owned
#assert_std3 MsLvlFrame.Wf
#assert_std3 MsLvlFrame.expectChild
#assert_std3 MsLvlLoopSt
#assert_std3 MsLvlLoopSt.proj
#assert_std3 MsLvlLoopSt.meas
#assert_std3 msLvlLoopRoot
#assert_std3 msLvlDescentExpr
#assert_std3 msLvlAscentExpr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
