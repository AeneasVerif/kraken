/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 8: `ObjVec` Grow/Push, Array-Inst, & App-Spine Builders
(`SingleFile/UnivV2Tc4Part2Vec2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`ObjVec` Growth & Push on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`):**
   - `v2Sem_u64VecAlloc_objVec_ok`: grows `ObjVecTok` (fresh malloc or realloc preserving `ptrs`).
   - `v2Sem_inv_objVec_push64`: writes `x` at `data + sz * 8`, advancing `sz → sz + 1#64` and
     `ptrs → ptrs ++ [x]`.
2. **Array-Instantiate & App-Spine Builders on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`):**
   - `v2Sem_inst_buf_ok`, `v2Sem_instRev_buf_ok`, `v2Sem_instRev_objVec_ok`: exact
     `eE.instantiatePure 0 sliceEs rev`.
   - `v2Sem_mkAppSlice_buf_ok`, `v2Sem_mkAppSlice_objVec_ok`: exact `lkMkAppSpine fnE sliceEs`.
   - `v2Sem_applyRevArgs_ok`: exact `lkMkAppSpine fnE (revEs.take cnt.toNat).reverse`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (lkMkAppSpine)
open TypeChecker.EngineProofs TypeChecker.EngineWpState
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open UnivHeapDen hiding LkHeapDen
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf)
open UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp rcAdd1_self_pos heapReach_mono_root bufA bufF
  u64VecMem)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_whnfRecCompiledSpecs)
open UnivTcTotalTermBase (MsStep msStep_refl ObjVecTok)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn allocFramedIn_insert allocFramedIn_erase
  allocFramedIn_dom_eq allocFramedIn_to_extFramed)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv_algExpr)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivAlgExprWpInstCore (LkExprListLiveBvr lkExprMaxSubMDataDepth lkListMaxMDataDepth)
open UnivMpzBoundLeBase
open UnivMpzBoundLeCache (lkAlgLe_tc_mk_app_slice)
open UnivMpzBoundLeInstCore (LkInstArrLeSpec)
open UnivMpzBoundLeNats (liveExprIn_to_natsBound liveExprIn_natsBound_mpzOnReach
  lkHeapMpzBoundWfOnReach_rcAdd1 lkExprNatsBound_mkAppSpine)
open UnivMpzBoundLePart3b (lkExprNatsBound_instantiatePure_live)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_full
  sfMpzBoundLe_lift_extra sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache (liveExprIn_of_strictSub)
open UnivV2Tc4DischargeInv
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower3
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Vec2 leaked arch imports: {arch.toList}"

local macro "mem_extra_idx_v2" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 0. Private Buffer, Slice, & MData Helpers -/

private theorem bv64_shl3_v2 {n : BitVec 64} (hle : n.toNat ≤ 0x01000000) :
    (n <<< (3 : Nat)).toNat = 8 * n.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem u64VecMem_to_bytes_v2 {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
    {m : Mem 64} (hle : 8 * xs.length ≤ capB) (hcap : capB < 2 ^ 64)
    (hm : u64VecMem p capB xs m) :
    ∃ bs : List UInt8, bs.length = capB ∧
      bs.take (8 * xs.length) = bytesOf (t := i64) xs ∧ bytes p bs m := by
  unfold u64VecMem at hm
  rw [array64_eq_bytes p xs (by omega)] at hm
  obtain ⟨m1, m2, hu, hd, hm1, tail, htl, hm2Eq⟩ := sep_iff.mp hm
  have hlenB : (bytesOf (t := i64) xs).length = 8 * xs.length := by rw [bytesOf_length]; rfl
  refine ⟨bytesOf (t := i64) xs ++ tail, by rw [List.length_append, hlenB, htl]; omega, ?_,
    bytes_append_imp_len p _ tail (8 * xs.length) hlenB (by omega) m
      (sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2Eq.symm⟩)⟩
  rw [List.take_append_of_le_length (by omega), ← hlenB, List.take_length]

private theorem bytes_to_u64VecMem_v2 {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
    {bs : List UInt8} {m : Mem 64} (hle : 8 * xs.length ≤ capB) (hcap : capB < 2 ^ 64)
    (hlen : bs.length = capB) (htake : bs.take (8 * xs.length) = bytesOf (t := i64) xs)
    (hm : bytes p bs m) : u64VecMem p capB xs m := by
  have hsplit : bs = bs.take (8 * xs.length) ++ bs.drop (8 * xs.length) :=
    (List.take_append_drop _ _).symm
  rw [htake] at hsplit
  have hlenB : (bytesOf (t := i64) xs).length = 8 * xs.length := by rw [bytesOf_length]; rfl
  rw [hsplit, bytes_append_split p (bytesOf (t := i64) xs) (bs.drop (8 * xs.length))
    (8 * xs.length) hlenB (by rw [← hsplit, hlen]; omega)] at hm
  unfold u64VecMem; rw [array64_eq_bytes p xs (by omega)]
  exact sep_mono_r (fun _ hdrop => by
    have h0 := bytes_to_region hdrop
    rw [List.length_drop, hlen] at h0; exact h0) hm

private theorem u64VecMem_to_region_v2 {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
    {m : Mem 64} (hle : 8 * xs.length ≤ capB) (hcap : capB < 2 ^ 64)
    (hm : u64VecMem p capB xs m) : region p capB m := by
  obtain ⟨bs, hbsLen, _, hbs⟩ := u64VecMem_to_bytes_v2 hle hcap hm
  exact ⟨bs, hbsLen, hbs.symm⟩

private theorem inter_empty_to_disj_v2 {a b : Mem 64} (h : a.inter b = ∅) :
    ∀ q, ¬(q ∈ a ∧ q ∈ b) := by
  simpa only [Std.ExtHashMap.eq_empty_iff_forall_not_mem, Std.ExtHashMap.inter_eq,
    Std.ExtHashMap.mem_inter_iff] using h

private theorem objVecTok_to_buf_v2 {A_base F_base data sz cap capB ptrs A F}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F) :
    A = bufA A_base data capB ∧ F = bufF data capB ptrs F_base ∧
    (data = 0#64 → ptrs = []) ∧ ptrs.length ≤ 0x01000000 := by
  by_cases hd0 : data = 0#64
  · obtain ⟨_, _, _, hptrs, hA, hF⟩ := htok.2.2.2.1 hd0
    exact ⟨by rw [bufA, ite_eq_left hd0]; exact hA, by rw [bufF, ite_eq_left hd0]; exact hF,
      fun _ => hptrs, by rw [hptrs]; decide⟩
  · obtain ⟨_, _, _, _, _, hA, hF⟩ := htok.2.2.2.2 hd0
    exact ⟨by rw [bufA, ite_eq_right hd0]; exact hA, by rw [bufF, ite_eq_right hd0]; exact hF,
      fun h => absurd h hd0, by have := htok.1; have := htok.2.1; have := htok.2.2.1; omega⟩

private theorem array64_det_v2 : ∀ {p : BitVec 64} {xs : List (BitVec 64)} {m1 m2 : Mem 64},
    array64 p xs m1 → array64 p xs m2 → m1 = m2
  | _, [], _, _, h1, h2 => by
    rw [array64_nil] at h1 h2; exact (emp_iff.mp h1).trans (emp_iff.mp h2).symm
  | p, x :: xs, _, _, h1, h2 => by
    rw [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    rw [ha1.symm.trans ha2, array64_det_v2 hb1 hb2]

private theorem array64_split_at_v2 : ∀ (p : BitVec 64) (xs ys : List (BitVec 64)) (m : Mem 64),
    array64 p (xs ++ ys) m ↔
      (array64 p xs ⋆ array64 (p + BitVec.ofNat 64 (8 * xs.length)) ys) m
  | p, [], ys, m => by
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, array64_nil,
      emp_sep]
  | p, x :: xs, ys, m => by
    simp only [List.cons_append, array64_cons, List.length_cons]
    have haddr : p + 8#64 + BitVec.ofNat 64 (8 * xs.length) =
        p + BitVec.ofNat 64 (8 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    constructor
    · intro h
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h
      have hmb' := (array64_split_at_v2 (p + 8#64) xs ys mb).mp hmb
      rw [haddr] at hmb'
      have h0 : (cell64 p x ⋆ (array64 (p + 8#64) xs ⋆
          array64 (p + BitVec.ofNat 64 (8 * (xs.length + 1))) ys)) m :=
        sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb'⟩
      fperm h0
    · intro h
      have h0 : (cell64 p x ⋆ (array64 (p + 8#64) xs ⋆
          array64 (p + BitVec.ofNat 64 (8 * (xs.length + 1))) ys)) m := by fperm h
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h0
      rw [← haddr] at hmb
      exact sep_iff.mpr ⟨ma, mb, hu, hd, hma, (array64_split_at_v2 (p + 8#64) xs ys mb).mpr hmb⟩

private theorem array64_extract_slice_v2 {data start cnt : BitVec 64} {ptrs : List (BitVec 64)}
    {m : Mem 64} (_hplen : ptrs.length ≤ 0x01000000)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length) (hm : array64 data ptrs m) :
    let slice := (ptrs.drop start.toNat).take cnt.toNat
    ∃ mSlice mOut, m = mSlice ∪ mOut ∧ mSlice ∩ mOut = ∅ ∧
      array64 (data + start * 8#64) slice mSlice := by
  intro slice
  have hdecomp : ptrs = ptrs.take start.toNat ++
      (slice ++ ptrs.drop (start.toNat + cnt.toNat)) := by
    rw [← List.append_assoc]
    have h1 : ptrs.take start.toNat ++ slice = ptrs.take (start.toNat + cnt.toNat) := by
      dsimp only [slice]; rw [List.take_add]
    rw [h1, List.take_append_drop]
  have hm1 : array64 data (ptrs.take start.toNat ++
      (slice ++ ptrs.drop (start.toNat + cnt.toNat))) m := hdecomp ▸ hm
  have hm2 := (array64_split_at_v2 data _ _ m).mp hm1
  have hlenPref : (ptrs.take start.toNat).length = start.toNat :=
    List.length_take_of_le (by omega)
  have hmul : BitVec.ofNat 64 (8 * (ptrs.take start.toNat).length) = start * 8#64 := by
    rw [hlenPref]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [hmul] at hm2
  obtain ⟨mP, mRest, hu1, hd1, _, hmRest⟩ := sep_iff.mp hm2
  have hmRest2 := (array64_split_at_v2 (data + start * 8#64) slice _ mRest).mp hmRest
  obtain ⟨mS, mSuf, hu2, hd2, hmS, _⟩ := sep_iff.mp hmRest2
  have h3 : (array64 (data + start * 8#64) slice ⋆ (Eq mP ⋆ Eq mSuf)) m := by
    have h0 : (Eq mP ⋆ (array64 (data + start * 8#64) slice ⋆ Eq mSuf)) m :=
      sep_iff.mpr ⟨mP, mRest, hu1, hd1, rfl, sep_iff.mpr ⟨mS, mSuf, hu2, hd2, hmS, rfl⟩⟩
    fperm h0
  obtain ⟨ma, mb, hu, hd, hma, _⟩ := sep_iff.mp h3
  exact ⟨ma, mb, hu.symm, hd, hma⟩

private theorem liveExprList_mask_iff_v2 {H : LkHeapMap} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr (lkHeapMaskTwoZone H) es ps ↔ LkExprListLiveBvr H es ps
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr liveExprIn_mask_iff liveExprList_mask_iff_v2
  | [], _ :: _ | _ :: _, [] => Iff.rfl

private theorem liveExprList_mono_v2 {H1 H2 : LkHeapMap} (hle : H1 ⊆_heap H2) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H1 es ps → LkExprListLiveBvr H2 es ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨liveExprIn_mono hle h1, liveExprList_mono_v2 hle h2⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem liveExprList_len_v2 {H : LkHeapMap} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → es.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, htl⟩ => congrArg Nat.succ (liveExprList_len_v2 htl)
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem liveExprList_drop_take_v2 {H : LkHeapMap} (s c : Nat) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps →
      LkExprListLiveBvr H ((es.drop s).take c) ((ps.drop s).take c) := by
  have hdrop : ∀ (k : Nat) {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → LkExprListLiveBvr H (es.drop k) (ps.drop k) := by
    intro k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro es ps h; cases es with
      | nil => cases ps with | nil => trivial | cons _ _ => cases h
      | cons _ _ => cases ps with | nil => cases h | cons _ _ => exact ih h.2
  have htake : ∀ (k : Nat) {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → LkExprListLiveBvr H (es.take k) (ps.take k) := by
    intro k; induction k with
    | zero => intro _ _ _; trivial
    | succ k ih =>
      intro es ps h; cases es with
      | nil => cases ps with | nil => trivial | cons _ _ => cases h
      | cons _ _ => cases ps with | nil => cases h | cons _ _ => exact ⟨h.1, ih h.2⟩
  intro es ps h; exact htake c (hdrop s h)

private theorem liveExprIn_maxSubMData_le_M_v2 {M : Nat} {H : LkHeapMap}
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → lkExprMaxSubMDataDepth e ≤ M
  | _, .app _ _, ⟨_, _, _, hf, ha⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_M_v2 hmd hf, liveExprIn_maxSubMData_le_M_v2 hmd ha⟩
  | _, .lam _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_M_v2 hmd ht, liveExprIn_maxSubMData_le_M_v2 hmd hb⟩
  | _, .forallE _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_M_v2 hmd ht, liveExprIn_maxSubMData_le_M_v2 hmd hb⟩
  | _, .letE _ _ _ _ _, ⟨_, _, _, _, _, _, ht, hv, hb⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_M_v2 hmd ht,
      Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_M_v2 hmd hv,
        liveExprIn_maxSubMData_le_M_v2 hmd hb⟩⟩
  | p, .mdata md e', h => by
    have h1 := hmd p (.mdata md e') h
    rcases h with ⟨_, _, _, _, he'⟩
    exact Nat.max_le.mpr ⟨h1, liveExprIn_maxSubMData_le_M_v2 hmd he'⟩
  | _, .proj _ _ e', ⟨_, _, _, _, _, _, he'⟩ => liveExprIn_maxSubMData_le_M_v2 (e := e') hmd he'
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => Nat.zero_le _

private theorem liveExprList_maxMData_le_M_v2 {M : Nat} {H : LkHeapMap}
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → lkListMaxMDataDepth es ≤ M
  | [], [], _ => Nat.zero_le _
  | _ :: _, _ :: _, ⟨he, htl⟩ =>
    Nat.max_le.mpr ⟨hmd _ _ he, liveExprList_maxMData_le_M_v2 hmd htl⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem v2_rcAdd1_ite_eq (R_loc R_env R : BitVec 64 → Nat) (r : BitVec 64) :
    (fun q => R_loc q + rcFull R_env (if r = 0#64 then R else rcAdd1 R r) q) =
      (if r = 0#64 then (fun q => R_loc q + rcFull R_env R q)
       else rcAdd1 (fun q => R_loc q + rcFull R_env R q) r) := by
  by_cases h : r = 0#64
  · simp [h]
  · simp only [h, ↓reduceIte]; funext q; unfold rcFull rcAdd1; dsimp only; split <;> omega

private theorem v2_instArr_buf_common (rev : Bool) {ro cfg rawBase extInv bud env lps v pfx0 ng0
    fvSt dyn H R A F Δ k e eE data capB ptrs argEs start cnt m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA A data capB) (bufF data capB ptrs F) Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000) (hM0 : cfg.M = 0)
    (he : LiveExprIn H e eE) (hargs : LkExprListLiveBvr H argEs ptrs)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r)
          (bufA A data capB) (bufF data capB ptrs F) Δ k m') →
      (r ≠ 0#64 →
        LiveExprIn H' r (eE.instantiatePure 0 ((argEs.drop start.toNat).take cnt.toNat) rev)) →
      Q (r, ()) m') :
    LkInstArrLeSpec (fun e ss => e.instantiatePure 0 ss rev) cfg.rt e cnt (data + start * 8#64) m
      Q := by
  by_cases hcnt0 : cnt = 0#64
  · refine v2Sem_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
      fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
    let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
    have heSub := liveExprIn_mask_iff.mp (hH ▸ he)
    have heNb := liveExprIn_to_natsBound hSub.2.1 heSub
    have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) heSub
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    have hMle : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth [] ≤ cfg.M := by
      simp only [lkListMaxMDataDepth]
      have h1 := liveExprIn_maxSubMData_le_M_v2 (fun _ _ h => (hSt.2.2.1 _ _ h).1) heR; omega
    have hFr' : LkExtFramed ext (array64 (data + start * 8#64) [] ⋆ F_rest) := by
      rw [array64_nil]; exact fun p c hpc m0 hm0 => hFr p c hpc m0 (by fperm hm0)
    refine ⟨cfg.M, cfg.M, H_real, R_tot0, ext, eE, [], [], F_rest, Nat.le_refl _, hMle, hFr', hSt,
      heR, trivial, by subst hcnt0; rfl, by decide, by rw [array64_nil]; fperm hmTZ,
      fun r H' m' hle hSt' hm' hres => ?_⟩
    rw [array64_nil] at hm'
    have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
      lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0 (fun _ h => h)
        hle.to_on hSt'.2.2.2.2.1
    have hB' : LkHeapMpzBoundWfOnReach H'
        (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
            (hSt'.2.2.1 _ _ (hres hr0)).2
            (lkExprNatsBound_instantiatePure_live heNb (fun _ h => by cases h) (hres hr0)))
    obtain ⟨H'_sub, hst, hSub', hRep'⟩ := hRep r H' m' hle.to_on hSt' hB' (by fperm hm')
    exact hQ r (lkHeapMaskTwoZone H'_sub) m' hst hRep' fun hr0 => by
      subst hcnt0; simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero]
      exact liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
        (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0))
  · have hcntPos : 0 < cnt.toNat := by
      rcases Nat.eq_zero_or_pos cnt.toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq h0) hcnt0
      · exact hp
    have hdNe : data ≠ 0#64 := fun h => by have hp := hd0 h; subst hp; simp at hbound; omega
    let slice := (ptrs.drop start.toNat).take cnt.toNat
    let es := (argEs.drop start.toNat).take cnt.toNat
    have hsliceLen : slice.length = cnt.toNat := by
      dsimp only [slice]; rw [List.length_take, List.length_drop]; omega
    rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem,
      hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
    let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    let R_tot0 := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q
    have hSt : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
      v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
    have heSub := liveExprIn_mask_iff.mp (hH ▸ he)
    have hargsSub := liveExprList_mask_iff_v2.mp (hH ▸ hargs)
    have hesLive : LkExprListLiveBvr H_sub es slice :=
      liveExprList_drop_take_v2 start.toNat cnt.toNat hargsSub
    have hesLen : es.length = slice.length := liveExprList_len_v2 hesLive
    have heNb := liveExprIn_to_natsBound hSub.2.1 heSub
    have hesNb : ∀ s0 ∈ es, UnivMpzBoundLeNats.LkExprNatsBound s0 := by
      have aux : ∀ (ls : List LkExpr) (ps : List (BitVec 64)),
          LkExprListLiveBvr H_sub ls ps → ∀ s0 ∈ ls, UnivMpzBoundLeNats.LkExprNatsBound s0 := by
        intro ls; induction ls with
        | nil => intro _ _ _ h; cases h
        | cons a tl ih =>
          intro ps hl s0 hs0
          cases ps with
          | nil => exact False.elim hl
          | cons p ps' =>
            rcases List.mem_cons.mp hs0 with rfl | htl
            · exact liveExprIn_to_natsBound hSub.2.1 hl.1
            · exact ih ps' hl.2 s0 htl
      exact aux es slice hesLive
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) heSub
    have hesLiveR := liveExprList_mono_v2 (lkHeapStrictSub_le hSub) hesLive
    have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
    rw [bufF, ite_eq_right hdNe] at hmF
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    unfold u64VecMem at hmV
    obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
    obtain ⟨mSlice, mOut, huArr, hdArr, hmSlice⟩ := array64_extract_slice_v2 hplen hbound hmArr
    have hmF_decomp : (array64 (data + start * 8#64) slice ⋆ Eq (mOut ∪ mTail ∪ mB0)) mF := by
      have h1 : (array64 (data + start * 8#64) slice ⋆ Eq mOut) mArr :=
        sep_iff.mpr ⟨mSlice, mOut, huArr.symm, hdArr, hmSlice, rfl⟩
      have h2 : ((array64 (data + start * 8#64) slice ⋆ Eq mOut) ⋆ Eq mTail) mV :=
        sep_iff.mpr ⟨mArr, mTail, huV, hdV, h1, rfl⟩
      have h3 : (((array64 (data + start * 8#64) slice ⋆ Eq mOut) ⋆ Eq mTail) ⋆ Eq mB0) mF :=
        sep_iff.mpr ⟨mV, mB0, huF, hdF, h2, rfl⟩
      have h4 : (array64 (data + start * 8#64) slice ⋆ ((Eq mOut ⋆ Eq mTail) ⋆ Eq mB0)) mF := by
        fperm h3
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h4
      obtain ⟨m12, _, hu12, _, hm12, rfl⟩ := sep_iff.mp hmb
      obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm12
      subst hu1; subst hu12
      exact sep_iff.mpr ⟨ma, mOut ∪ mTail ∪ mB0, hu, hd, hma, rfl⟩
    let Rest0 : Mem 64 → Prop :=
      msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
    let Core := Rest0 ⋆ Eq (mOut ∪ mTail ∪ mB0)
    have hmU : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base
        (bufA A data capB)) ⋆ array64 (data + start * 8#64) slice ⋆ Core) m := by
      have h0 : (Eq mF ⋆ (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
          (allocMapUnion A_base (bufA A data capB)) ⋆ Rest0)) m := by
        dsimp only [Rest0, A_base]; fperm hmem
      have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF_decomp) h0
      dsimp only [Core, Rest0] at h1 ⊢; fperm h1
    have hBackRest : ∀ m0, (array64 (data + start * 8#64) slice ⋆ Core) m0 →
        (Rest0 ⋆ Eq mF) m0 := by
      intro m0 hm0
      have h1 : ((array64 (data + start * 8#64) slice ⋆ Eq (mOut ∪ mTail ∪ mB0)) ⋆ Rest0) m0 := by
        dsimp only [Core, Rest0] at hm0 ⊢; fperm hm0
      have h2 := sep_mono (P' := Eq mF) (fun m' hm' => by
        obtain ⟨ma, mb, hu, _, hma, hmb⟩ := sep_iff.mp hm'
        have hmaEq : ma = mSlice := array64_det_v2 hma hmSlice
        subst hmb; rw [hmaEq] at hu
        obtain ⟨ma0, mb0, hu0, _, hma0, hmb0⟩ := sep_iff.mp hmF_decomp
        have hma0Eq : ma0 = mSlice := array64_det_v2 hma0 hmSlice
        subst hmb0; rw [hma0Eq] at hu0
        exact hu0.symm.trans hu) h1
      dsimp only [Rest0] at h2 ⊢; fperm h2
    have hFr' : LkExtFramed (allocMapUnion A_base (bufA A data capB))
        (array64 (data + start * 8#64) slice ⋆ Core) :=
      fun q c hqc m0 hm0 => hExtFr q c hqc m0 (by
        have h0 := hBackRest m0 hm0; dsimp only [Rest0] at h0; fperm h0)
    have hMle : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth es ≤ cfg.M := by
      have h1 := liveExprIn_maxSubMData_le_M_v2 (fun _ _ h => (hSt.2.2.1 _ _ h).1) heR
      have h2 := liveExprList_maxMData_le_M_v2 (fun _ _ h => (hSt.2.2.1 _ _ h).1) hesLiveR
      omega
    refine ⟨cfg.M, cfg.M, H_real, R_tot0, allocMapUnion A_base (bufA A data capB), eE, es,
      slice, Core, Nat.le_refl _, hMle, hFr', hSt, heR, hesLiveR, hesLen.trans hsliceLen, by omega,
      hmU, fun r H' m' hle hSt' hm' hres => ?_⟩
    have hm'Back : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
        (allocMapUnion A_base (bufA A data capB)) ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' := by
      have h0 := sep_mono_r hBackRest (by fperm hm')
      dsimp only [Rest0] at h0; fperm h0
    let R_tot' := if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r
    have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
      lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hnd hLive hB0 (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
    have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') := by
      dsimp only [R_tot']; by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
            (hSt'.2.2.1 _ _ (hres hr0)).2
            (lkExprNatsBound_instantiatePure_live heNb hesNb (hres hr0)))
    let H'_sub := lkHeapReachPart H' (rcSupp R_tot')
    have hSub' := lkHeapReachPart_strictSub hB'
    have hEqR := v2_rcAdd1_ite_eq (fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q) cfg.R_env R r
    have hst : MsStep cfg.R_env R H (lkHeapMaskTwoZone H'_sub) := by
      rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSub hle.to_on (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot']; split
        · dsimp only [R_tot0]; omega
        · unfold rcAdd1; dsimp only [R_tot0]; omega))
    have hmF' : bufF data capB ptrs F mF := by
      rw [bufF, ite_eq_right hdNe]
      exact sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩,
        hmB0⟩
    exact hQ r (lkHeapMaskTwoZone H'_sub) m' hst (fun hD' =>
      v2Sem_repack_sameMeta extMono hmF' hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC hdisjEC
        hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5
        hsem6 hsem7 hsem8 hsem9 hle.to_on (by rw [hEqR]; exact hSt') (by rw [hEqR]; exact hSub')
        hm'Back hD')
      fun hr0 => liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
        (TwoZoneReach.root (by
          dsimp only [R_tot']; rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r))
        (hres hr0))

public section

/-! ## 1. `ObjVec` Growth & Push on `v2TcSemInvB` -/

theorem v2Sem_u64VecAlloc_objVec_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A_base F_base A F Δ k data sz cap capB ptrs ncap m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hszLt : sz.toNat < ncap.toNat) (hncLe : ncap.toNat ≤ 0x01000000)
    (hQ : ∀ raw m',
      ((raw = 0#64 ∧ (m'.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m')) ∨
       (∃ capB' A' F', raw ≠ 0#64 ∧
         ObjVecTok A_base F_base raw sz ncap capB' ptrs A' F' ∧
         (m'.inter ro.mem = ∅ →
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
             H R A' F' Δ k m'))) → Q (raw, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]
      (cfg.rt, data, ncap, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecAlloc
  dsimp only [lkTcU64VecAllocSpec, lkCps]
  have hovfF : (0x01000000#64 : BitVec 64).ult ncap = false := by
    apply Bool.eq_false_iff.mpr; intro h
    have hlt := BitVec.ult_iff_toNat_lt.mp h
    have hM : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
    omega
  rw [ite_eq_right (by rw [hovfF]; decide)]
  have hshl : (ncap <<< (3 : Nat)).toNat = 8 * ncap.toNat := bv64_shl3_v2 hncLe
  have hncNe : ncap ≠ 0#64 := fun h => by subst h; simp at hszLt
  have hnszNe : (ncap <<< (3 : Nat)) ≠ 0#64 := fun h => by
    have h0 := congrArg BitVec.toNat h; rw [hshl] at h0; change 8 * ncap.toNat = 0 at h0; omega
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0]
    obtain ⟨_, _, _, hptrs0, hAeq, hFeq⟩ := htok.2.2.2.1 hd0
    rw [hAeq, hFeq] at hm hQ; subst hptrs0
    rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem,
      hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
    let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    refine lkTwoZoneExt_malloc_buf hmem fun p m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ | ⟨capB', hp0, _, hszLe, _, h16, _, hfitC, hExtNone, _, hm'⟩
    · exact hQ 0#64 m' (Or.inl ⟨rfl, fun hD' =>
        ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
         hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
         hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
         hch, hlp, hng, hngIdx, hm', hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8,
         hsem9⟩⟩)
    · have hBNone : A_b p = none := (allocMapUnion_none_iff.mp hExtNone).1
      have hANone : A_base p = none := (allocMapUnion_none_iff.mp hExtNone).2
      have hDisj' : ∀ q, A_b q = none ∨ (A_base.insert p capB') q = none := fun q => by
        by_cases hqp : q = p
        · subst hqp; exact Or.inl hBNone
        · rw [AllocMap.insert_ne _ hqp]; exact hdisjBA q
      have hUnionEq : allocMapUnion A_b (A_base.insert p capB') =
          (allocMapUnion A_b A_base).insert p capB' := by
        funext q; unfold allocMapUnion; by_cases hqp : q = p
        · subst hqp; rw [hBNone, AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]
      obtain ⟨mV, mR0, hu0, hd0', hmV, hmR0⟩ := sep_iff.mp
        (by fperm hm' : ((region p capB' ⋆ Eq mF) ⋆ _) m')
      obtain ⟨mB, mF0, hu1, hd1', hmB, hmF0⟩ := sep_iff.mp hmV
      have hmF0Eq : mF0 = mF := hmF0.symm; subst hmF0Eq
      have hVecEq : u64VecMem p capB' [] mB := by
        unfold u64VecMem; simp only [array64_nil, emp_sep, List.length_nil, Nat.mul_zero,
          BitVec.add_zero, Nat.sub_zero]; exact hmB
      have hAF' : AllocFramedIn (A_base.insert p capB') (mB ∪ mF0) :=
        allocFramedIn_insert (by omega) (by omega) hmB (inter_empty_to_disj_v2 hd1') hAF
      have hTok' : ObjVecTok A_base F_base p sz ncap capB' []
          (A_base.insert p capB') (u64VecMem p capB' [] ⋆ F_base) :=
        ⟨htok.1, by omega, hncLe, fun h => absurd h hp0,
          fun _ => ⟨hncNe, hANone, by rw [hshl] at hszLe; omega, by omega, h16, rfl, rfl⟩⟩
      have huVeq : mB ∪ mF0 = mV := hu1
      have hmFin : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
          (allocMapUnion A_b (A_base.insert p capB')) ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆
           Eq (mB ∪ mF0))) m' := by
        rw [hUnionEq]
        have h1 : (Eq (mB ∪ mF0) ⋆ _) m' :=
          sep_iff.mpr ⟨mB ∪ mF0, mR0, by rw [huVeq]; exact hu0,
            by rw [huVeq]; exact hd0', rfl, hmR0⟩
        fperm h1
      exact hQ p m' (Or.inr ⟨capB', A_base.insert p capB', u64VecMem p capB' [] ⋆ F_base, hp0,
        hTok', fun hD' =>
          ⟨H_sub, mB ∪ mF0, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
           nodes, hH, hD', sep_iff.mpr ⟨mB, mF0, rfl, hd1', hVecEq, hmF⟩, hAF',
           allocFramedIn_to_extFramed hAF', hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
           hDisj', hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
           hd3, hlen, hch, hlp, hng, hngIdx, hmFin,
           hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩⟩)
  · rw [ite_eq_right hd0]
    obtain ⟨_, hBaseNone, _, _, hcap16, hAeq, hFeq⟩ := htok.2.2.2.2 hd0
    rw [hAeq, hFeq] at hm hQ
    rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hH, _, hmF, hAF, _, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem,
      hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
    let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    have hBNone : A_b data = none := by
      rcases hdisjBA data with h1 | h2
      · exact h1
      · rw [AllocMap.insert_self] at h2; cases h2
    have hDisjBase : ∀ q, A_b q = none ∨ A_base q = none := fun q => by
      by_cases hqd : q = data
      · subst hqd; exact Or.inl hBNone
      · rcases hdisjBA q with h1 | h2
        · exact Or.inl h1
        · rw [AllocMap.insert_ne _ hqd] at h2; exact Or.inr h2
    have hUnionEq : allocMapUnion A_b (A_base.insert data capB) =
        (allocMapUnion A_b A_base).insert data capB := by
      funext q; unfold allocMapUnion; by_cases hqd : q = data
      · subst hqd; rw [hBNone, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqd, AllocMap.insert_ne _ hqd]
    have hExtNone : allocMapUnion A_b A_base data = none := by
      unfold allocMapUnion; rw [hBNone, hBaseNone]
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    have h8len : 8 * ptrs.length ≤ capB := by have := htok.1; have := htok.2.1; omega
    have hcapLt : capB < 2 ^ 64 := by
      have ⟨_, hlt, _, _⟩ := hAF data capB (AllocMap.insert_self A_base data capB); exact hlt
    obtain ⟨bs, hbsLen, hbsTake, hmBs⟩ := u64VecMem_to_bytes_v2 h8len hcapLt hmV
    have hAFbase : AllocFramedIn A_base mB0 :=
      allocFramedIn_erase hBaseNone (u64VecMem_to_region_v2 h8len hcapLt hmV)
        (by have heq : mV ∪ mB0 = mF := huF; rw [heq]; exact hAF)
    have hmRe : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        ((allocMapUnion A_b A_base).insert data capB) ⋆ bytes data bs ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mB0)) m := by
      rw [← hUnionEq]
      obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp (by fperm hmem : (Eq mF ⋆ _) m)
      have hm1Eq : m1 = mF := hm1.symm; subst hm1Eq
      have h0 : ((bytes data bs ⋆ Eq mB0) ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1', sep_iff.mpr ⟨mV, mB0, huF, hdF, hmBs, rfl⟩, hm2⟩
      fperm h0
    refine lkTwoZoneExt_realloc_buf hd0 hnszNe (by omega) hbsLen hExtNone hmRe fun np m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ |
        ⟨capB', bs', hnp0, hszLe, h16, _, hfitC, hExtNone', hbs'Len, hbs'Eq, hm'⟩
    · obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp
        (by fperm hm' : ((bytes data bs ⋆ Eq mB0) ⋆ _) m')
      obtain ⟨mV', mB0', hu2, hd2', hmBs', hmB0'⟩ := sep_iff.mp hm1
      have hmB0Eq : mB0' = mB0 := hmB0'.symm; subst hmB0Eq
      have hmV' : u64VecMem data capB ptrs mV' :=
        bytes_to_u64VecMem_v2 h8len hcapLt hbsLen hbsTake hmBs'
      have hdomV : ∀ q, q ∈ mV ↔ q ∈ mV' := fun q => by
        have e1 : mV = bs.At data := hmBs.symm
        have e2 : mV' = bs.At data := hmBs'.symm
        rw [e1, e2]
      have hAF' : AllocFramedIn (A_base.insert data capB) (mV' ∪ mB0') :=
        allocFramedIn_dom_eq (fun q => by
          have heq : mV ∪ mB0' = mF := huF; rw [← heq]
          rw [Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff, hdomV q]) hAF
      have hu2eq : mV' ∪ mB0' = m1 := hu2
      have hmFin : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
          (allocMapUnion A_b (A_base.insert data capB)) ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆
           Eq (mV' ∪ mB0'))) m' := by
        rw [hUnionEq]
        have h0 : (Eq (mV' ∪ mB0') ⋆ _) m' :=
          sep_iff.mpr ⟨mV' ∪ mB0', m2, by rw [hu2eq]; exact hu1,
            by rw [hu2eq]; exact hd1', rfl, hm2⟩
        fperm h0
      exact hQ 0#64 m' (Or.inl ⟨rfl, fun hD' =>
        ⟨H_sub, mV' ∪ mB0', mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
         nodes, hH, hD', sep_iff.mpr ⟨mV', mB0', rfl, hd2', hmV', hmB0⟩, hAF',
         allocFramedIn_to_extFramed hAF', hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
         hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
         hd3, hlen, hch, hlp, hng, hngIdx, hmFin,
         hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩⟩)
    · have hBNone' : A_b np = none := (allocMapUnion_none_iff.mp hExtNone').1
      have hBaseNone' : A_base np = none := (allocMapUnion_none_iff.mp hExtNone').2
      have hDisj' : ∀ q, A_b q = none ∨ (A_base.insert np capB') q = none := fun q => by
        by_cases hqp : q = np
        · subst hqp; exact Or.inl hBNone'
        · rw [AllocMap.insert_ne _ hqp]; exact hDisjBase q
      have hUnionEq' : allocMapUnion A_b (A_base.insert np capB') =
          (allocMapUnion A_b A_base).insert np capB' := by
        funext q; unfold allocMapUnion; by_cases hqp : q = np
        · subst hqp; rw [hBNone', AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]
      have hleMin : 8 * ptrs.length ≤ min capB (ncap <<< (3 : Nat)).toNat := by
        rw [hshl]; have := htok.1; omega
      have hbs'Take : bs'.take (8 * ptrs.length) = bytesOf (t := i64) ptrs := by
        have h1 := congrArg (List.take (8 * ptrs.length)) hbs'Eq
        rw [List.take_take, List.take_take, Nat.min_eq_left hleMin] at h1
        exact h1.trans hbsTake
      obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp
        (by fperm hm' : ((bytes np bs' ⋆ Eq mB0) ⋆ _) m')
      obtain ⟨mV', mB0', hu2, hd2', hmBs', hmB0'⟩ := sep_iff.mp hm1
      have hmB0Eq : mB0' = mB0 := hmB0'.symm; subst hmB0Eq
      have h8len' : 8 * ptrs.length ≤ capB' := by have := htok.1; rw [hshl] at hszLe; omega
      have hcapLt' : capB' < 2 ^ 64 := by omega
      have hmV' : u64VecMem np capB' ptrs mV' :=
        bytes_to_u64VecMem_v2 h8len' hcapLt' hbs'Len hbs'Take hmBs'
      have hAF' : AllocFramedIn (A_base.insert np capB') (mV' ∪ mB0') :=
        allocFramedIn_insert (by omega) hcapLt' ⟨bs', hbs'Len, hmBs'.symm⟩
          (inter_empty_to_disj_v2 hd2') hAFbase
      have hTok' : ObjVecTok A_base F_base np sz ncap capB' ptrs
          (A_base.insert np capB') (u64VecMem np capB' ptrs ⋆ F_base) :=
        ⟨htok.1, by omega, hncLe, fun h => absurd h hnp0,
          fun _ => ⟨hncNe, hBaseNone', by rw [hshl] at hszLe; omega, by omega, h16, rfl, rfl⟩⟩
      have hu2eq : mV' ∪ mB0' = m1 := hu2
      have hmFin : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
          (allocMapUnion A_b (A_base.insert np capB')) ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆
           Eq (mV' ∪ mB0'))) m' := by
        rw [hUnionEq']
        have h0 : (Eq (mV' ∪ mB0') ⋆ _) m' :=
          sep_iff.mpr ⟨mV' ∪ mB0', m2, by rw [hu2eq]; exact hu1,
            by rw [hu2eq]; exact hd1', rfl, hm2⟩
        fperm h0
      exact hQ np m' (Or.inr ⟨capB', A_base.insert np capB', u64VecMem np capB' ptrs ⋆ F_base, hnp0,
        hTok', fun hD' =>
          ⟨H_sub, mV' ∪ mB0', mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
           nodes, hH, hD', sep_iff.mpr ⟨mV', mB0', rfl, hd2', hmV', hmB0⟩, hAF',
           allocFramedIn_to_extFramed hAF', hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
           hDisj', hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
           hd3, hlen, hch, hlp, hng, hngIdx, hmFin,
           hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩⟩)

/-- Push 1 `u64` element into an `ObjVecTok` at index `sz < cap`, returning the new `ObjVecTok`
for `(sz + 1#64, ptrs ++ [x])`! -/
theorem v2Sem_inv_objVec_push64 {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A_base F_base A F Δ k data sz cap capB ptrs m}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hlt : sz.toNat < cap.toNat)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ (old : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (data + sz * 8#64) old ⋆ R0) m ∧
      ∀ (x : BitVec 64) (m' : Mem 64), (cell64 (data + sz * 8#64) x ⋆ R0) m' →
        m'.inter ro.mem = ∅ →
        ObjVecTok A_base F_base data (sz + 1#64) cap capB (ptrs ++ [x]) A
          (u64VecMem data capB (ptrs ++ [x]) ⋆ F_base) ∧
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H R A (u64VecMem data capB (ptrs ++ [x]) ⋆ F_base) Δ k m' := by
  have hdNe : data ≠ 0#64 := fun h0 => by
    obtain ⟨hsz0, hcap0, _⟩ := htok.2.2.2.1 h0; rw [hsz0, hcap0] at hlt; simp at hlt
  obtain ⟨hcapNe, hBaseNone, hcapGe, hcapLe, hcap16, hAeq, hFeq⟩ := htok.2.2.2.2 hdNe
  rw [hFeq] at hm
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, _, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  have hszLen := htok.1; have hcapMax := htok.2.2.1
  have hsz1 : (sz + 1#64).toNat = sz.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have haddr : data + BitVec.ofNat 64 (8 * ptrs.length) = data + sz * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, hszLen]; omega
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  have hremGe8 : 8 ≤ capB - 8 * ptrs.length := by omega
  have hsp := region_split_at (p := data + BitVec.ofNat 64 (8 * ptrs.length))
    (a := 8) (b := capB - 8 * ptrs.length) hremGe8 (by omega)
  rw [hsp] at hmTail
  obtain ⟨mSlot, mTail2, huT, hdT, hmSlot, hmTail2⟩ := sep_iff.mp hmTail
  obtain ⟨xs1, hxs1Len, hxs1Arr⟩ := region_to_array64 1 (by decide) hmSlot
  have hxs1Cons : ∃ old, xs1 = [old] := by
    cases xs1 with
    | nil => simp at hxs1Len
    | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hxs1Len
  obtain ⟨old, rfl⟩ := hxs1Cons
  rw [array64_cons, array64_nil, sep_emp] at hxs1Arr
  have hSlotDom : ∀ (x : BitVec 64) (ms' : Mem 64), cell64 (data + sz * 8#64) x ms' →
      ∀ q, q ∈ mSlot ↔ q ∈ ms' := fun x ms' hms' q => by
    have e1 : mSlot = (scalarToBytes i64 old).At (data + BitVec.ofNat 64 (8 * ptrs.length)) :=
      hxs1Arr.symm
    have e2 : ms' = (scalarToBytes i64 x).At (data + BitVec.ofNat 64 (8 * ptrs.length)) :=
      (haddr ▸ hms').symm
    rw [e1, e2, mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
  let Core : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
  have hmDecomp : (cell64 (data + sz * 8#64) old ⋆
      (Eq mArr ⋆ Eq mTail2 ⋆ Eq mB0 ⋆ Core)) m := by
    have hF4 : (Eq mSlot ⋆ (Eq mArr ⋆ Eq mTail2 ⋆ Eq mB0)) mF := by
      have h1 : ((Eq mArr ⋆ (Eq mSlot ⋆ Eq mTail2)) ⋆ Eq mB0) mF :=
        sep_iff.mpr ⟨mV, mB0, huF, hdF,
          sep_iff.mpr ⟨mArr, mTail, huV, hdV, rfl, sep_iff.mpr ⟨mSlot, mTail2, huT, hdT, rfl, rfl⟩⟩,
          rfl⟩
      fperm h1
    have h0 : (Eq mF ⋆ Core) m := by dsimp only [Core]; fperm hmem
    have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hF4) h0
    have h2 : (Eq mSlot ⋆ (Eq mArr ⋆ Eq mTail2 ⋆ Eq mB0 ⋆ Core)) m := by fperm h1
    exact sep_mono (fun _ hx => hx ▸ (haddr ▸ hxs1Arr)) h2
  refine ⟨old, Eq mArr ⋆ Eq mTail2 ⋆ Eq mB0 ⋆ Core, hmDecomp, fun x m' hm' hD' => ?_⟩
  have h1 : (((Eq mArr ⋆ cell64 (data + sz * 8#64) x) ⋆ (Eq mTail2 ⋆ Eq mB0)) ⋆ Core) m' := by
    fperm hm'
  obtain ⟨mF', mCore', hu', hd', hmF', hmCore'⟩ := sep_iff.mp h1
  obtain ⟨mArrSlot, mT2B0, huF1, hdF1, hmArrSlot, hmT2B0⟩ := sep_iff.mp hmF'
  obtain ⟨mArr', mSlot', huAS, hdAS, hmArr', hmSlot'⟩ := sep_iff.mp hmArrSlot
  cases hmArr'
  obtain ⟨mT2', mB0', huTB, hdTB, hmT2', hmB0'⟩ := sep_iff.mp hmT2B0
  cases hmT2'; cases hmB0'
  have hdomF : ∀ q, q ∈ mF ↔ q ∈ mF' := fun q => by
    have eF : mF = (mArr.union (mSlot.union mTail2)).union mB0 := by rw [← huF, ← huV, ← huT]
    have eF' : mF' = (mArr.union mSlot').union (mTail2.union mB0) := by rw [← huF1, ← huAS, ← huTB]
    rw [eF, eF']
    have hU : ∀ {a b : Mem 64} {r}, r ∈ a.union b ↔ r ∈ a ∨ r ∈ b := Std.ExtHashMap.mem_union_iff
    simp only [hU, hSlotDom x mSlot' hmSlot' q]
    exact ⟨fun h => by rcases h with (h | h | h) | h <;> simp [h],
           fun h => by rcases h with (h | h) | (h | h) <;> simp [h]⟩
  have hAF' : AllocFramedIn A mF' := allocFramedIn_dom_eq hdomF hAF
  have hArrNew : array64 data (ptrs ++ [x]) mArrSlot := by
    rw [array64_split_at_v2, array64_cons, array64_nil, sep_emp, haddr]
    exact sep_iff.mpr ⟨mArr, mSlot', huAS, hdAS, hmArr, hmSlot'⟩
  have hAddrNext : data + BitVec.ofNat 64 (8 * (ptrs ++ [x]).length) =
      data + BitVec.ofNat 64 (8 * ptrs.length) + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [List.length_append, List.length_singleton, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hRemEq : capB - 8 * (ptrs ++ [x]).length = capB - 8 * ptrs.length - 8 := by
    simp only [List.length_append, List.length_singleton]; omega
  have hmFNew : (u64VecMem data capB (ptrs ++ [x]) ⋆ F_base) mF' := by
    have h2 : ((array64 data (ptrs ++ [x]) ⋆
        region (data + BitVec.ofNat 64 (8 * (ptrs ++ [x]).length))
          (capB - 8 * (ptrs ++ [x]).length)) ⋆ F_base) mF' := by
      rw [hAddrNext, hRemEq]
      have h3 : (array64 data (ptrs ++ [x]) ⋆ (Eq mTail2 ⋆ Eq mB0)) mF' :=
        sep_iff.mpr ⟨mArrSlot, mT2B0, huF1, hdF1, hArrNew,
          sep_iff.mpr ⟨mTail2, mB0, huTB, hdTB, rfl, rfl⟩⟩
      have h4 : ((array64 data (ptrs ++ [x]) ⋆ Eq mTail2) ⋆ Eq mB0) mF' := by fperm h3
      exact sep_mono (fun _ => sep_mono_r (fun _ h => h ▸ hmTail2))
        (sep_mono_r (fun _ h => h ▸ hmB0) h4)
    exact h2
  have hTokNew : ObjVecTok A_base F_base data (sz + 1#64) cap capB (ptrs ++ [x]) A
      (u64VecMem data capB (ptrs ++ [x]) ⋆ F_base) :=
    ⟨by simp [hsz1, hszLen], by omega, hcapMax, fun h => absurd h hdNe,
     fun _ => ⟨hcapNe, hBaseNone, hcapGe, hcapLe, hcap16, hAeq, rfl⟩⟩
  have hmFin : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF')) m' := by
    have h0 : (Eq mF' ⋆ Core) m' := sep_iff.mpr ⟨mF', mCore', hu', hd', rfl, hmCore'⟩
    dsimp only [Core] at h0; fperm h0
  exact ⟨hTokNew,
    ⟨H_sub, mF', mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
     hH, hD', hmFNew, hAF', allocFramedIn_to_extFramed hAF', hmExt, hmEnv, hRaw, hSub,
     hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
     hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmFin,
     hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩⟩

/-! ## 2. Array-Instantiate & App-Spine Builders on `v2TcSemInvB` -/

theorem v2Sem_inst_buf_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE data capB ptrs argEs start cnt m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA A data capB) (bufF data capB ptrs F) Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000) (hM0 : cfg.M = 0)
    (he : LiveExprIn H e eE) (hargs : LkExprListLiveBvr H argEs ptrs)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r)
          (bufA A data capB) (bufF data capB ptrs F) Δ k m') →
      (r ≠ 0#64 →
        LiveExprIn H' r (eE.instantiatePure 0 ((argEs.drop start.toNat).take cnt.toNat) false)) →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, cnt, data + start * 8#64, ()) m Q (fun _ _ _ _ => False) := by
  have hEx21 : ⟨"lk_expr_instantiate", [i64, i64, i64, i64], [i64],
      UnivMpzBoundLeInstCore.lkExprInstantiateLeSpec, false⟩ ∈ sfMpzBoundLeExtraSpecs := by
    unfold sfMpzBoundLeExtraSpecs; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem)
  exact sfMpzBoundLe_lift_extra (S := UnivMpzBoundLeInstCore.lkExprInstantiateLeSpec) hEx21 _ _ _ _
    (v2_instArr_buf_common false hm (fun hle h => extMono hle h) (fun h => extFramed h)
      hd0 hplen hM0 he hargs hbound hQ)

theorem v2Sem_instRev_buf_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE data capB ptrs argEs start cnt m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA A data capB) (bufF data capB ptrs F) Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000) (hM0 : cfg.M = 0)
    (he : LiveExprIn H e eE) (hargs : LkExprListLiveBvr H argEs ptrs)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r)
          (bufA A data capB) (bufF data capB ptrs F) Δ k m') →
      (r ≠ 0#64 →
        LiveExprIn H' r (eE.instantiatePure 0 ((argEs.drop start.toNat).take cnt.toNat) true)) →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, cnt, data + start * 8#64, ()) m Q (fun _ _ _ _ => False) := by
  have hEx22 : ⟨"lk_expr_instantiate_rev", [i64, i64, i64, i64], [i64],
      UnivMpzBoundLeInstCore.lkExprInstantiateRevLeSpec, false⟩ ∈ sfMpzBoundLeExtraSpecs := by
    unfold sfMpzBoundLeExtraSpecs; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem)
  exact sfMpzBoundLe_lift_extra (S := UnivMpzBoundLeInstCore.lkExprInstantiateRevLeSpec) hEx22 _ _ _
    _
    (v2_instArr_buf_common true hm (fun hle h => extMono hle h) (fun h => extFramed h)
      hd0 hplen hM0 he hargs hbound hQ)

theorem v2Sem_instRev_objVec_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A_base F_base A F Δ k e eE data sz cap capB ptrs argEs m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hM0 : cfg.M = 0) (he : LiveExprIn H e eE) (hargs : LkExprListLiveBvr H argEs ptrs)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 argEs true)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, sz, data, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hA, hF, hd0, hplen⟩ := objVecTok_to_buf_v2 htok
  subst hA; subst hF
  have haddr : data + 0#64 * 8#64 = data := by simp
  have hlenEq := liveExprList_len_v2 hargs
  rw [← haddr]
  refine v2Sem_instRev_buf_ok hm (fun hle h => extMono hle h) (fun h => extFramed h)
    hd0 hplen hM0 he hargs (by have := htok.1; simp [this]) fun r H' m' hst hm' hr =>
      hQ r H' m' hst hm' fun hr0 => by
        have h1 := hr hr0
        have htk : (argEs.drop 0).take sz.toNat = argEs := by
          rw [List.drop_zero, List.take_of_length_le (by have := htok.1; omega)]
        simpa only [BitVec.toNat_ofNat, Nat.zero_mod, htk] using h1

theorem v2Sem_mkAppSlice_buf_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k fn fnE data capB ptrs argEs start cnt m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R fn) (bufA A data capB) (bufF data capB ptrs F) Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE) (hargs : LkExprListLiveBvr H argEs ptrs)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r)
          (bufA A data capB) (bufF data capB ptrs F) Δ k m') →
      (r ≠ 0#64 →
        LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take cnt.toNat))) →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, start, cnt, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkAppSlice
  by_cases hcnt0 : cnt = 0#64
  · subst hcnt0
    dsimp only [UnivAlgExprWpCtors.lkTcMkAppSliceExtSpec, UnivAlgExprWpCtors.lkTcMkAppSliceExtLoop]
    refine ⟨by omega, hQ fn H m (msStep_refl cfg.R_env R H) (fun _ => by
      rw [ite_eq_right (UnivTcTotalTermBase.liveExprIn_ne_zero hfn)]; exact hm) fun _ => by
      simp [lkMkAppSpine, hfn]⟩
  · have hcntPos : 0 < cnt.toNat := by
      rcases Nat.eq_zero_or_pos cnt.toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq h0) hcnt0
      · exact hp
    have hdNe : data ≠ 0#64 := fun h => by have hp := hd0 h; subst hp; simp at hbound; omega
    rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem,
      hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
    let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    let R_tot0 := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q
    have hSt : LkAlgHeapInvLe cfg.M H_real
        (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env (rcAdd1 R fn) p) :=
      v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
    have hfnSub := liveExprIn_mask_iff.mp (hH ▸ hfn)
    have hargsSub := liveExprList_mask_iff_v2.mp (hH ▸ hargs)
    have hargLen : argEs.length = ptrs.length := liveExprList_len_v2 hargsSub
    have hfnNb := liveExprIn_to_natsBound hSub.2.1 hfnSub
    have hargsNb : ∀ a0 ∈ argEs, UnivMpzBoundLeNats.LkExprNatsBound a0 := by
      have aux : ∀ (ls : List LkExpr) (ps : List (BitVec 64)),
          LkExprListLiveBvr H_sub ls ps → ∀ s0 ∈ ls, UnivMpzBoundLeNats.LkExprNatsBound s0 := by
        intro ls; induction ls with
        | nil => intro _ _ _ h; cases h
        | cons a tl ih =>
          intro ps hl s0 hs0
          cases ps with
          | nil => exact False.elim hl
          | cons p ps' =>
            rcases List.mem_cons.mp hs0 with rfl | htl
            · exact liveExprIn_to_natsBound hSub.2.1 hl.1
            · exact ih ps' hl.2 s0 htl
      exact aux argEs ptrs hargsSub
    have hfnR := liveExprIn_mono (lkHeapStrictSub_le hSub) hfnSub
    have hargLiveR := liveExprList_mono_v2 (lkHeapStrictSub_le hSub) hargsSub
    have hSubOut : LkHeapStrictSub H_sub H_real (rcSupp R_tot0) :=
      ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr hp => hSub.2.2.2 p o
        (heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
          unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr) hp⟩
    have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
    have hLiveSub : ∀ p, rcSupp R_tot0 p → LkLiveObjAtH H_real p := fun p hp =>
      hLive p (by
        unfold rcSupp at hp ⊢; dsimp only [R_tot0] at hp
        unfold rcFull at hp ⊢; simp only [rcAdd1]; omega)
    rw [bufF, ite_eq_right hdNe] at hmF
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    unfold u64VecMem at hmV
    obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
    have hmF_eq : (array64 data ptrs ⋆ Eq (mTail ∪ mB0)) mF := by
      have h1 : ((array64 data ptrs ⋆ Eq mTail) ⋆ Eq mB0) mF :=
        sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, rfl⟩, rfl⟩
      have h2 : (array64 data ptrs ⋆ (Eq mTail ⋆ Eq mB0)) mF := by fperm h1
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h2
      obtain ⟨_, _, hut, _, rfl, rfl⟩ := sep_iff.mp hmb
      subst hut; exact sep_iff.mpr ⟨ma, mTail ∪ mB0, hu, hd, hma, rfl⟩
    let Rest0 : Mem 64 → Prop :=
      msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
    let Core := Rest0 ⋆ Eq (mTail ∪ mB0)
    have hmU : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base
        (bufA A data capB)) ⋆ array64 data ptrs ⋆ Core) m := by
      have h0 : (Eq mF ⋆ (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
          (allocMapUnion A_base (bufA A data capB)) ⋆ Rest0)) m := by
        dsimp only [Rest0, A_base]; fperm hmem
      have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF_eq) h0
      dsimp only [Core, Rest0] at h1 ⊢; fperm h1
    have hBackRest : ∀ m0, (array64 data ptrs ⋆ Core) m0 → (Rest0 ⋆ Eq mF) m0 := by
      intro m0 hm0
      have h1 : ((array64 data ptrs ⋆ Eq (mTail ∪ mB0)) ⋆ Rest0) m0 := by
        dsimp only [Core, Rest0] at hm0 ⊢; fperm hm0
      have h2 := sep_mono (P' := Eq mF) (fun m' hm' => by
        obtain ⟨ma, mb, hu, _, hma, hmb⟩ := sep_iff.mp hm'
        have hmaEq : ma = mArr := array64_det_v2 hma hmArr
        subst hmb; rw [hmaEq] at hu
        obtain ⟨ma0, mb0, hu0, _, hma0, hmb0⟩ := sep_iff.mp hmF_eq
        have hma0Eq : ma0 = mArr := array64_det_v2 hma0 hmArr
        subst hmb0; rw [hma0Eq] at hu0
        exact hu0.symm.trans hu) h1
      dsimp only [Rest0] at h2 ⊢; fperm h2
    have hFr' : LkExtFramed (allocMapUnion A_base (bufA A data capB))
        (array64 data ptrs ⋆ Core) :=
      fun q c hqc m0 hm0 => hExtFr q c hqc m0 (by
        have h0 := hBackRest m0 hm0; dsimp only [Rest0] at h0; fperm h0)
    have hEq : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env (rcAdd1 R fn) p) = rcAdd1 R_tot0 fn := by
      funext p; simp only [R_tot0, rcAdd1, rcFull]; omega
    have hargsI : ∀ (i : Nat) (hi : i < ptrs.length),
        LiveExprIn H_real ptrs[i] (argEs[i]'(hargLen.symm ▸ hi)) := by
      suffices ∀ (ps : List (BitVec 64)) (es : List LkExpr),
          LkExprListLiveBvr H_real es ps → (hl : es.length = ps.length) →
          ∀ (i : Nat) (hi : i < ps.length), LiveExprIn H_real ps[i] (es[i]'(hl.symm ▸ hi)) from
        this ptrs argEs hargLiveR hargLen
      intro ps; induction ps with
      | nil => intro _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
      | cons p ps ih =>
        intro es hlive hl i hi
        cases es with
        | nil => simp at hl
        | cons e es =>
          cases i with
          | zero => exact hlive.1
          | succ j => exact ih es hlive.2 (Nat.succ.inj hl) j (Nat.lt_of_succ_lt_succ hi)
    have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
      lkHeapStrictSub_to_mpzOnReach hSubOut hmpzLe
    refine lkAlgLe_tc_mk_app_slice (X := fun _ _ _ _ => False) hFr' (hEq ▸ hSt) hfnR
      hargLen.symm hargsI hbound (by omega) hmU fun r H' m' hle hSt' hm' hres => ?_
    have hm'Back : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
        (allocMapUnion A_base (bufA A data capB)) ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' := by
      have h0 := sep_mono_r hBackRest (by fperm hm')
      dsimp only [Rest0] at h0; fperm h0
    let R_tot' := if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r
    have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
      lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hnd hLiveSub hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
    have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') := by
      dsimp only [R_tot']; by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
            (hSt'.2.2.1 _ _ (hres hr0).2).2
            (lkExprNatsBound_mkAppSpine hfnNb fun a ha =>
              hargsNb a (List.mem_of_mem_drop (List.mem_of_mem_take ha))))
    let H'_sub := lkHeapReachPart H' (rcSupp R_tot')
    have hSub' := lkHeapReachPart_strictSub hB'
    have hEqR := v2_rcAdd1_ite_eq (fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q) cfg.R_env R r
    have hst : MsStep cfg.R_env R H (lkHeapMaskTwoZone H'_sub) := by
      rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSubOut hle (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot']; split
        · dsimp only [R_tot0]; omega
        · unfold rcAdd1; dsimp only [R_tot0]; omega))
    have hmF' : bufF data capB ptrs F mF := by
      rw [bufF, ite_eq_right hdNe]
      exact sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩,
        hmB0⟩
    exact hQ r (lkHeapMaskTwoZone H'_sub) m' hst (fun hD' =>
      v2Sem_repack_sameMeta extMono hmF' hAF hFr hmExt hmEnv hRaw hSubOut hdisjRE hdisjRC hdisjEC
        hdisjBA hnd hLiveSub hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5
        hsem6 hsem7 hsem8 hsem9 hle (by rw [hEqR]; exact hSt') (by rw [hEqR]; exact hSub')
        hm'Back hD')
      fun hr0 => liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
        (TwoZoneReach.root (by
          dsimp only [R_tot']; rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r))
        (hres hr0).2)

theorem v2Sem_mkAppSlice_objVec_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A_base F_base A F Δ k fn fnE data sz cap capB ptrs argEs m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R fn) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hfn : LiveExprIn H fn fnE) (hargs : LkExprListLiveBvr H argEs ptrs)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE argEs)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, 0#64, sz, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hA, hF, hd0, hplen⟩ := objVecTok_to_buf_v2 htok
  subst hA; subst hF
  have hlenEq := liveExprList_len_v2 hargs
  refine v2Sem_mkAppSlice_buf_ok hm (fun hle h => extMono hle h) (fun h => extFramed h)
    hd0 hplen hfn hargs (by have := htok.1; simp [this]) fun r H' m' hst hm' hr =>
      hQ r H' m' hst hm' fun hr0 => by
        have h1 := hr hr0
        have htk : (argEs.drop 0).take sz.toNat = argEs := by
          rw [List.drop_zero, List.take_of_length_le (by have := htok.1; omega)]
        simpa only [BitVec.toNat_ofNat, Nat.zero_mod, htk] using h1

end

#assert_std3 v2Sem_u64VecAlloc_objVec_ok
#assert_std3 v2Sem_inv_objVec_push64
#assert_std3 v2Sem_inst_buf_ok
#assert_std3 v2Sem_instRev_buf_ok
#assert_std3 v2Sem_instRev_objVec_ok
#assert_std3 v2Sem_mkAppSlice_buf_ok
#assert_std3 v2Sem_mkAppSlice_objVec_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec2
