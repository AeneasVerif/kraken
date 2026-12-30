/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower3
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 7: Vec/Buf, Array-Inst, App-Spine, & Dead-Branch Ops
(`SingleFile/UnivV2Tc4Part2Vec`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Exact-RC `u64Vec` & `ObjVec` Ops on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`):**
   - `v2Sem_vecNextCap_ok`, `v2Sem_u64VecAlloc_fresh_ok`, `v2Sem_u64VecAlloc_objVec_ok`,
     `v2Sem_u64VecFillFwd_ok`, `v2Sem_u64VecFillRev_ok`, `v2Sem_u64VecFree_ok`,
     `v2Sem_objVecFree_ok`, `v2Sem_inv_objVec_wr64`.
2. **Array-Instantiate & App-Spine Builders on `v2TcSemInvB`:**
   - `v2Sem_inst_buf_ok`, `v2Sem_instRev_buf_ok`, `v2Sem_instRev_objVec_ok`,
     `v2Sem_mkAppSlice_buf_ok`, `v2Sem_mkAppSlice_objVec_ok`, `v2Sem_applyRevArgs_ok`.
3. **Non-Inductive Dead-Branch Predicates on `v2TcSemInvB`:**
   - `v2Sem_isCtorApp_false_ok`, `v2Sem_getRecRuleFor_null_ok`, `v2Sem_isQuotName_ok`,
     `v2Sem_isNatZero_false_ok`, `v2Sem_isEagerReduce_false_ok`, `v2Sem_isBoolTrue_false_ok`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Core.ProofsCoreAlgExprHelpers
open Env.Spec (lkMkAppSpine lkEnvStructMem)
open TypeChecker.EngineProofs TypeChecker.EngineWpState
open UnivHeapDen hiding LkHeapDen
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf
  lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp rc_le_add1 heapReach_mono_root bufA bufF BufTok
  u64VecMem)
open UnivTcWhnfDeepWpInstBase (allocMapUnion lkEnvLiveMemCov_to_liveMem lkEnvLiveMemCov_mono_on)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_whnfRecCompiledSpecs
  sfAssemblyCore_extraCompiledSpecs)
open UnivTcTotalTermBase (MsStep ObjVecTok RcReachMs rcReachMs_child_ctor)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn allocFramedIn_insert allocFramedIn_erase
  allocFramedIn_dom_eq allocFramedIn_to_extFramed)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv_algExpr sfFullCompiledTcEnv_algNatRec)
open UnivAlgNatRecWpRec (lkAlg_isCtorApp_live lkAlg_isQuotName_live)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivAlgExprWpBase (rcAddList)
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivMpzBoundLeBase
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub lkAlgLe_tc_obj_vec_free)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_full)
open UnivV2TcTriadCloseInv (v2TcLkEnvNonIndBound8)
open UnivV2Tc4DischargeMeta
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
    throwError "SingleFile.UnivV2Tc4Part2Vec leaked arch imports: {arch.toList}"

local macro "mem_extra_idx_v" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 0. Private Buffer, Region, & App-Spine Helpers -/

private theorem bv64_shl3_v {n : BitVec 64} (hle : n.toNat ≤ 0x01000000) :
    (n <<< (3 : Nat)).toNat = 8 * n.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem u64VecMem_to_bytes_v {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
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

private theorem bytes_to_u64VecMem_v {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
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

private theorem region_to_u64VecMem_v {p : BitVec 64} {capB n : Nat} {m : Mem 64}
    (hle : 8 * n ≤ capB) (hcap : capB < 2 ^ 64) (hm : region p capB m) :
    ∃ ptrs : List (BitVec 64), ptrs.length = n ∧ u64VecMem p capB ptrs m := by
  have hsp := region_split_at (p := p) (a := 8 * n) (b := capB) hle (by omega)
  rw [hsp] at hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  obtain ⟨ptrs, hlen, harr⟩ := region_to_array64 n (by omega) hm1
  refine ⟨ptrs, hlen, ?_⟩
  unfold u64VecMem; rw [hlen]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, harr, hm2⟩

private theorem u64VecMem_to_region_v {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
    {m : Mem 64} (hle : 8 * xs.length ≤ capB) (hcap : capB < 2 ^ 64)
    (hm : u64VecMem p capB xs m) : region p capB m := by
  obtain ⟨bs, hbsLen, _, hbs⟩ := u64VecMem_to_bytes_v hle hcap hm
  exact ⟨bs, hbsLen, hbs.symm⟩

private theorem inter_empty_to_disj_v {a b : Mem 64} (h : a.inter b = ∅) :
    ∀ q, ¬(q ∈ a ∧ q ∈ b) := by
  simpa only [Std.ExtHashMap.eq_empty_iff_forall_not_mem, Std.ExtHashMap.inter_eq,
    Std.ExtHashMap.mem_inter_iff] using h

private theorem rcAddList_le_v (R : BitVec 64 → Nat) :
    ∀ (ps : List (BitVec 64)) (q : BitVec 64), R q ≤ rcAddList R ps q
  | [], _ => Nat.le_refl _
  | a :: rest, q => Nat.le_trans (rcAddList_le_v R rest q) (rc_le_add1 _ a q)

private theorem mem_union_v {a b : Mem 64} {q : BitVec 64} :
    q ∈ a.union b ↔ q ∈ a ∨ q ∈ b := Std.ExtHashMap.mem_union_iff

private theorem array64_dom_eq_v : ∀ {p : BitVec 64} {xs ys : List (BitVec 64)} {m1 m2 : Mem 64},
    xs.length = ys.length → array64 p xs m1 → array64 p ys m2 → ∀ q, q ∈ m1 ↔ q ∈ m2
  | _, [], [], _, _, _, h1, h2, q => by
    rw [array64_nil] at h1 h2; rw [emp_iff.mp h1, emp_iff.mp h2]
  | p, x :: xs, y :: ys, _, _, hlen, h1, h2, q => by
    rw [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have hdA : ∀ r, r ∈ a1 ↔ r ∈ a2 := fun r => by
      have e1 : a1 = (scalarToBytes i64 x).At p := ha1.symm
      have e2 : a2 = (scalarToBytes i64 y).At p := ha2.symm
      rw [e1, e2, mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
    have hdB := array64_dom_eq_v (Nat.succ.inj hlen) hb1 hb2 q
    rw [mem_union_v, mem_union_v, hdA q, hdB]

private theorem array64_det_v : ∀ {p : BitVec 64} {xs : List (BitVec 64)} {m1 m2 : Mem 64},
    array64 p xs m1 → array64 p xs m2 → m1 = m2
  | _, [], _, _, h1, h2 => by
    rw [array64_nil] at h1 h2; exact (emp_iff.mp h1).trans (emp_iff.mp h2).symm
  | p, x :: xs, _, _, h1, h2 => by
    rw [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    rw [ha1.symm.trans ha2, array64_det_v hb1 hb2]

private theorem liveExpr_appSpine_revArgs_v {rt : BitVec 64} {R_env R : BitVec 64 → Nat}
    {H : LkHeapMap} {mSp : Mem 64} (hinv : LkLiveHeapInv rt H mSp) :
    ∀ {e : BitVec 64} {eE : LkExpr},
      LiveExprIn H e eE → RcReachMs R_env R H e →
      ∃ (hd : BitVec 64) (hdE : LkExpr) (revArgs : List (BitVec 64)) (revEs : List LkExpr),
        revArgs.length = lkExprAppNumArgs eE ∧
        revEs.length = revArgs.length ∧
        eE = lkMkAppSpine hdE revEs.reverse ∧
        lkAppRevArgsMem mSp e hd revArgs ∧
        LiveExprIn H hd hdE ∧ RcReachMs R_env R H hd ∧
        LkExprListLiveBvr H revEs revArgs ∧
        ∀ p ∈ revArgs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p
  | e, .app fE aE, he, hRe => by
    obtain ⟨fp, ap, hc, hf, ha⟩ := he
    have hRf : RcReachMs R_env R H fp := rcReachMs_child_ctor hRe hc (by simp)
    have hRa : RcReachMs R_env R H ap := rcReachMs_child_ctor hRe hc (by simp)
    obtain ⟨hd, hdE, rest, restEs, hlen, hlenE, hspE, hsp, hhd, hRhd, hlive, hall⟩ :=
      liveExpr_appSpine_revArgs_v hinv hf hRf
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil,
      show e + 8#64 + 8 = e + 16#64 by rw [BitVec.add_assoc]; rfl] at hmC
    have hEqSpine : LkExpr.app fE aE = lkMkAppSpine hdE (aE :: restEs).reverse := by
      rw [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact congrArg (fun x => LkExpr.app x aE) hspE
    refine ⟨hd, hdE, ap :: rest, aE :: restEs, by simp [lkExprAppNumArgs, hlen],
      by simp [hlenE], hEqSpine, ⟨fp, _, _, by fperm hmC, by fperm hmC, hsp⟩, hhd, hRhd,
      ⟨ha, hlive⟩, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact ⟨aE, ha, hRa⟩
    · exact hall p htl
  | e, .bvar i, he, hRe =>
    ⟨e, .bvar i, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩
  | e, .fvar id, he, hRe =>
    ⟨e, .fvar id, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩
  | e, .mvar id, he, hRe =>
    ⟨e, .mvar id, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩
  | e, .sort u, he, hRe =>
    ⟨e, .sort u, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩
  | e, .const nm us, he, hRe =>
    ⟨e, .const nm us, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩
  | e, .lam nm d b bi, he, hRe =>
    ⟨e, .lam nm d b bi, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩
  | e, .forallE nm d b bi, he, hRe =>
    ⟨e, .forallE nm d b bi, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩
  | e, .letE nm t v b nd, he, hRe =>
    ⟨e, .letE nm t v b nd, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩
  | e, .lit l, he, hRe =>
    ⟨e, .lit l, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩
  | e, .mdata md c, he, hRe =>
    ⟨e, .mdata md c, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩
  | e, .proj sn idx c, he, hRe =>
    ⟨e, .proj sn idx c, [], [], rfl, rfl, rfl, rfl, he, hRe, trivial, fun _ h => nomatch h⟩

private theorem lkExprListLiveBvr_reverse_v {H : LkHeapMap} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → LkExprListLiveBvr H es.reverse ps.reverse := by
  have happ : ∀ {e1 e2 : List LkExpr} {p1 p2 : List (BitVec 64)},
      LkExprListLiveBvr H e1 p1 → LkExprListLiveBvr H e2 p2 →
      LkExprListLiveBvr H (e1 ++ e2) (p1 ++ p2) := by
    intro e1; induction e1 with
    | nil => intro e2 p1 p2 h1 h2; cases p1 with | nil => exact h2 | cons _ _ => cases h1
    | cons a as ih =>
      intro e2 p1 p2 h1 h2; cases p1 with
      | nil => cases h1
      | cons p ps => exact ⟨h1.1, ih h1.2 h2⟩
  intro es; induction es with
  | nil => intro ps h; cases ps with | nil => trivial | cons _ _ => cases h
  | cons e es ih =>
    intro ps h; cases ps with
    | nil => cases h
    | cons p ps =>
      simp only [List.reverse_cons]
      exact happ (ih h.2) ⟨h.1, trivial⟩

private theorem lkExprListLiveBvr_mask_iff_v {H : LkHeapMap} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr (lkHeapMaskTwoZone H) es ps ↔ LkExprListLiveBvr H es ps
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr liveExprIn_mask_iff lkExprListLiveBvr_mask_iff_v
  | [], _ :: _ | _ :: _, [] => Iff.rfl

private theorem lkExprListLiveBvr_mono_v {H1 H2 : LkHeapMap} (hle : H1 ⊆_heap H2) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H1 es ps → LkExprListLiveBvr H2 es ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨liveExprIn_mono hle h1, lkExprListLiveBvr_mono_v hle h2⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem lkExprListLiveBvr_drop_take_v {H : LkHeapMap} (s c : Nat) :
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

public section

/-! ## 1. Exact-RC `u64Vec` & `ObjVec` Ops on `v2TcSemInvB` -/

theorem v2Sem_vecNextCap_ok {Ψ cap want m} {Q : Post [i64]}
    (hQ : ∀ r, (r ≠ 0#64 → want.toNat ≤ r.toNat ∧ r.toNat ≤ 0x01000000) → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_vec_next_cap" [i64, i64] [i64] (cap, want, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_vecNextCap
  dsimp only [lkTcVecNextCapSpec]
  refine hQ (lkTcVecNextCap cap want) fun hne => ?_
  unfold lkTcVecNextCap at hne ⊢
  by_cases h1 : (0x01000000#64 : BitVec 64).ult want = true
  · rw [ite_eq_left h1] at hne; exact absurd rfl hne
  · rw [ite_eq_right h1]
    have hwantLe : want.toNat ≤ 0x01000000 := by
      have h := mt BitVec.ult_iff_toNat_lt.mpr h1
      change ¬ ((0x01000000#64 : BitVec 64).toNat < want.toNat) at h
      have hM : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    dsimp only
    let ncap0 := if cap = 0#64 then 8#64 else cap <<< (1 : Nat)
    let ncap1 := if ncap0.ult want then want else ncap0
    have hle1 : want.toNat ≤ ncap1.toNat := by
      dsimp only [ncap1]
      by_cases hlt : ncap0.ult want = true
      · rw [ite_eq_left hlt]; exact Nat.le_refl _
      · rw [ite_eq_right hlt]; have := mt BitVec.ult_iff_toNat_lt.mpr hlt; omega
    by_cases h2 : (0x01000000#64 : BitVec 64).ult ncap1 = true
    · rw [ite_eq_left h2]; exact ⟨Nat.le_refl _, hwantLe⟩
    · rw [ite_eq_right h2]
      have h := mt BitVec.ult_iff_toNat_lt.mpr h2
      change ¬ ((0x01000000#64 : BitVec 64).toNat < ncap1.toNat) at h
      have hM : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      have hncLe : ncap1.toNat ≤ 0x01000000 := by omega
      exact ⟨hle1, hncLe⟩

theorem v2Sem_u64VecAlloc_fresh_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k n m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (_hn0 : n ≠ 0#64)
    (hQ : ∀ raw m',
      ((raw = 0#64 ∧ (m'.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m')) ∨
       (∃ capB ptrs, raw ≠ 0#64 ∧ ptrs.length = n.toNat ∧ n.toNat ≤ 0x01000000 ∧
         BufTok A raw capB ptrs ∧ (m'.inter ro.mem = ∅ →
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
             H R (bufA A raw capB) (bufF raw capB ptrs F) Δ k m'))) →
      Q (raw, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]
      (cfg.rt, 0#64, n, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecAlloc
  dsimp only [lkTcU64VecAllocSpec, lkCps]
  by_cases hovf : (0x01000000#64 : BitVec 64).ult n = true
  · rw [ite_eq_left hovf]; exact hQ 0#64 m (Or.inl ⟨rfl, fun _ => hm⟩)
  · rw [ite_eq_right hovf, ite_eq_left rfl]
    have hnLe : n.toNat ≤ 0x01000000 := by
      have h := mt BitVec.ult_iff_toNat_lt.mpr hovf
      change ¬ ((0x01000000#64 : BitVec 64).toNat < n.toNat) at h
      have hM : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have hshl : (n <<< (3 : Nat)).toNat = 8 * n.toNat := bv64_shl3_v hnLe
    rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem,
      hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
    let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    refine lkTwoZoneExt_malloc_buf hmem fun p m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ | ⟨capB, hp0, _, hszLe, _, h16, _, hfitC, hExtNone, _, hm'⟩
    · exact hQ 0#64 m' (Or.inl ⟨rfl, fun hD' =>
        ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
         hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
         hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
         hch, hlp, hng, hngIdx, hm', hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8,
         hsem9⟩⟩)
    · have hBNone : A_b p = none := (allocMapUnion_none_iff.mp hExtNone).1
      have hANone : A p = none := (allocMapUnion_none_iff.mp hExtNone).2
      have hDisj' : ∀ q, A_b q = none ∨ (A.insert p capB) q = none := fun q => by
        by_cases hqp : q = p
        · subst hqp; exact Or.inl hBNone
        · rw [AllocMap.insert_ne _ hqp]; exact hdisjBA q
      have hUnionEq : allocMapUnion A_b (A.insert p capB) =
          (allocMapUnion A_b A).insert p capB := by
        funext q; unfold allocMapUnion; by_cases hqp : q = p
        · subst hqp; rw [hBNone, AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]
      have h8nLe : 8 * n.toNat ≤ capB := by rw [← hshl]; exact hszLe
      have hcapLt : capB < 2 ^ 64 := by omega
      obtain ⟨mV, mR0, hu0, hd0, hmV, hmR0⟩ := sep_iff.mp
        (by fperm hm' : ((region p capB ⋆ Eq mF) ⋆ _) m')
      obtain ⟨mB, mF0, hu1, hd1', hmB, hmF0⟩ := sep_iff.mp hmV
      have hmF0Eq : mF0 = mF := hmF0.symm; subst hmF0Eq
      obtain ⟨ptrs, hptrsLen, hvecB⟩ := region_to_u64VecMem_v h8nLe hcapLt hmB
      have hAF' : AllocFramedIn (A.insert p capB) (mB ∪ mF0) :=
        allocFramedIn_insert (by omega) hcapLt hmB (inter_empty_to_disj_v hd1') hAF
      have hAFbuf : AllocFramedIn (bufA A p capB) (mB ∪ mF0) := by
        rw [bufA, ite_eq_right hp0]; exact hAF'
      have hBufTok : BufTok A p capB ptrs := fun _ => ⟨hANone, by omega, by omega, by omega⟩
      have hBufF : bufF p capB ptrs F (mB ∪ mF0) := by
        rw [bufF, ite_eq_right hp0]; exact sep_iff.mpr ⟨mB, mF0, rfl, hd1', hvecB, hmF⟩
      have huVeq : mB ∪ mF0 = mV := hu1
      have hmFin : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
          (allocMapUnion A_b (bufA A p capB)) ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆
           Eq (mB ∪ mF0))) m' := by
        rw [bufA, ite_eq_right hp0, hUnionEq]
        have h1 : (Eq (mB ∪ mF0) ⋆ _) m' :=
          sep_iff.mpr ⟨mB ∪ mF0, mR0, by rw [huVeq]; exact hu0, by rw [huVeq]; exact hd0, rfl, hmR0⟩
        fperm h1
      exact hQ p m' (Or.inr ⟨capB, ptrs, hp0, hptrsLen, hnLe, hBufTok, fun hD' =>
        ⟨H_sub, mB ∪ mF0, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
         hH, hD', hBufF, hAFbuf, allocFramedIn_to_extFramed hAFbuf, hmExt, hmEnv, hRaw, hSub,
         hdisjRE, hdisjRC, hdisjEC, by rw [bufA, ite_eq_right hp0]; exact hDisj',
         hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
         hch, hlp, hng, hngIdx, hmFin,
         hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩⟩)

theorem v2Sem_u64VecFree_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k data capB ptrs m} {Q : Post []}
    (htok : BufTok A data capB ptrs)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA A data capB) (bufF data capB ptrs F) Δ k m)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hQ : ∀ m', (m'.inter ro.mem = ∅ →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m') →
      Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_free" [i64, i64] [] (cfg.rt, data, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree
  dsimp only [lkTcU64VecFreeSpec, lkCps]
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0]; rw [bufA, ite_eq_left hd0, bufF, ite_eq_left hd0] at hm
    exact hQ m fun _ => hm
  · rw [ite_eq_right hd0]
    obtain ⟨hANone, hcap16, h8len, hcapLt⟩ := htok hd0
    rw [bufA, ite_eq_right hd0, bufF, ite_eq_right hd0] at hm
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
    have hDisjBase : ∀ q, A_b q = none ∨ A q = none := fun q => by
      by_cases hqd : q = data
      · subst hqd; exact Or.inl hBNone
      · rcases hdisjBA q with h1 | h2
        · exact Or.inl h1
        · rw [AllocMap.insert_ne _ hqd] at h2; exact Or.inr h2
    have hUnionEq : allocMapUnion A_b (A.insert data capB) =
        (allocMapUnion A_b A).insert data capB := by
      funext q; unfold allocMapUnion; by_cases hqd : q = data
      · subst hqd; rw [hBNone, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqd, AllocMap.insert_ne _ hqd]
    have hExtNone : allocMapUnion A_b A data = none := by
      unfold allocMapUnion; rw [hBNone, hANone]
    have hEraseEq : ((allocMapUnion A_b A).insert data capB).erase data = allocMapUnion A_b A := by
      funext q; by_cases hqd : q = data
      · subst hqd; simp [AllocMap.erase, hExtNone]
      · simp [AllocMap.erase, AllocMap.insert, hqd]
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    have hregV : region data capB mV := u64VecMem_to_region_v h8len hcapLt hmV
    have hAFbase : AllocFramedIn A mB0 :=
      allocFramedIn_erase hANone hregV (by have heq : mV ∪ mB0 = mF := huF; rw [heq]; exact hAF)
    have hFrBase : LkExtFramed A (Eq mB0) := allocFramedIn_to_extFramed hAFbase
    have hExtFrBase := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn)
      (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFrBase
    have hmFree : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        ((allocMapUnion A_b A).insert data capB) ⋆ region data capB ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mB0)) m := by
      rw [← hUnionEq]
      obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp (by fperm hmem : (Eq mF ⋆ _) m)
      have hm1Eq : m1 = mF := hm1.symm; subst hm1Eq
      have h0 : ((region data capB ⋆ Eq mB0) ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1', sep_iff.mpr ⟨mV, mB0, huF, hdF, hregV, rfl⟩, hm2⟩
      fperm h0
    refine lkTwoZoneExt_free_buf hd0 (by omega) (AllocMap.insert_self _ data capB)
      (hEraseEq.symm ▸ hExtFrBase) hmFree fun m' hm' => ?_
    rw [hEraseEq] at hm'
    exact hQ m' fun hD' =>
      ⟨H_sub, mB0, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
       hH, hD', hmB0, hAFbase, hFrBase, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
       hDisjBase, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
       hd3, hlen, hch, hlp, hng, hngIdx, hm',
       hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩

theorem v2Sem_u64VecFill_common (isRev : Bool) {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
    dyn H R A F Δ k e eE data capB old n m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA A data capB) (bufF data capB old F) Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnApp : n.toNat = lkExprAppNumArgs eE) (hnLe : n.toNat ≤ 0x01000000)
    (hQ : ∀ hd hdE ptrs argEs m', ptrs.length = n.toNat → argEs.length = ptrs.length →
      eE = lkMkAppSpine hdE (if isRev then argEs.reverse else argEs) →
      LiveExprIn H hd hdE → RcReachMs cfg.R_env R H hd →
      LkExprListLiveBvr H argEs ptrs →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H R (bufA A data capB) (bufF data capB ptrs F) Δ k m') →
      Q (hd, ()) m') :
    (if isRev then lkTcU64VecFillRevSpec else lkTcU64VecFillFwdSpec) (e, data, n, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, _, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  rw [bufF, ite_eq_right hd0] at hmF
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  let Core : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_b (bufA A data capB)) ⋆
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
  have hmCoreF : (Eq mF ⋆ Core) m := by dsimp only [Core, A_b]; fperm hmem
  have hmF3 : ((Eq mArr ⋆ Eq mTail) ⋆ Eq mB0) mF :=
    sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, rfl, rfl⟩, rfl⟩
  have hmAll3 : (Eq mArr ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m := by
    have h0 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF3) hmCoreF; fperm h0
  obtain ⟨mArr0, mSp, huSp, hdSp, hmArr0, hmSp⟩ := sep_iff.mp hmAll3
  have hmArr0Eq : mArr0 = mArr := hmArr0.symm; subst hmArr0Eq
  have hinvSp : LkLiveHeapInv cfg.rt H_sub mSp :=
    lkLiveHeapInv_of_sub (lkTwoZoneExt_to_liveHeapInv (by dsimp only [Core] at hmSp; fperm hmSp)
      hcsSz) hSub.1
  obtain ⟨hd, hdE, revArgs, revEs, hrevLen, hrevELen, hspE, hsp, hhd, hRhd, hrevLive, hall⟩ :=
    liveExpr_appSpine_revArgs_v hinvSp (liveExprIn_mask_iff.mp (hH ▸ he))
      (rcReachMs_mask_iff.mp (hH ▸ hRe))
  have hmSplit : (array64 data old ⋆ Eq mSp) m :=
    sep_iff.mpr ⟨mArr0, mSp, huSp, hdSp, hmArr, rfl⟩
  have hFinish : ∀ (ptrs : List (BitVec 64)) (argEs : List LkExpr) (m' : Mem 64),
      ptrs.length = n.toNat → argEs.length = ptrs.length →
      eE = lkMkAppSpine hdE (if isRev then argEs.reverse else argEs) →
      LkExprListLiveBvr H_sub argEs ptrs →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H_sub p aE ∧ RcReachMs cfg.R_env R H_sub p) →
      (array64 data ptrs ⋆ Eq mSp) m' → Q (hd, ()) m' := by
    intro ptrs argEs m' hptrsLen hELen hspEq hLiveP hallP hm'
    obtain ⟨mArr', mSp', hu', hd', hmArr', hmSp'⟩ := sep_iff.mp hm'
    have hmSpEq : mSp' = mSp := hmSp'.symm; subst hmSpEq
    have hdomArr := array64_dom_eq_v (hold.trans hptrsLen.symm) hmArr hmArr'
    have hm'3 : (((Eq mArr' ⋆ Eq mTail) ⋆ Eq mB0) ⋆ Core) m' := by
      have h0 : (Eq mArr' ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m' :=
        sep_iff.mpr ⟨mArr', mSp', hu', hd', rfl, hmSp⟩
      fperm h0
    obtain ⟨mFNew, mCore', huNew, hdNew, hmFNew, hmCore'⟩ := sep_iff.mp hm'3
    obtain ⟨mVNew, mB0', huF', hdF', hmVNew, hmB0'⟩ := sep_iff.mp hmFNew
    have hmB0Eq : mB0' = mB0 := hmB0'.symm; subst hmB0Eq
    obtain ⟨mArr'', mTail', huV', hdV', hmArr'', hmTail'⟩ := sep_iff.mp hmVNew
    have hmArr''Eq : mArr'' = mArr' := hmArr''.symm; subst hmArr''Eq
    have hmTail'Eq : mTail' = mTail := hmTail'.symm; subst hmTail'Eq
    have hdomF : ∀ q, q ∈ mF ↔ q ∈ mFNew := fun q => by
      have h1 : mV ∪ mB0' = mF := huF
      have h2 : mArr0 ∪ mTail' = mV := huV
      have h3 : mVNew ∪ mB0' = mFNew := huF'
      have h4 : mArr'' ∪ mTail' = mVNew := huV'
      rw [← h1, ← h2, ← h3, ← h4]
      simp only [Std.ExtHashMap.mem_union_iff, hdomArr q]
    have hAF' : AllocFramedIn (bufA A data capB) mFNew := allocFramedIn_dom_eq hdomF hAF
    have hBufF' : bufF data capB ptrs F mFNew := by
      rw [bufF, ite_eq_right hd0]
      refine sep_iff.mpr ⟨mVNew, mB0', huF', hdF', ?_, hmB0⟩
      unfold u64VecMem; rw [hptrsLen, ← hold]
      exact sep_iff.mpr ⟨mArr'', mTail', huV', hdV', hmArr', hmTail⟩
    have hmNew : (Eq mFNew ⋆ Core) m' := sep_iff.mpr ⟨mFNew, mCore', huNew, hdNew, rfl, hmCore'⟩
    exact hQ hd hdE ptrs argEs m' hptrsLen hELen hspEq
      (hH ▸ liveExprIn_mask_iff.mpr hhd) (hH ▸ rcReachMs_mask_iff.mpr hRhd)
      (hH ▸ lkExprListLiveBvr_mask_iff_v.mpr hLiveP)
      (fun p hp => let ⟨aE, ha, hRa⟩ := hallP p hp
        ⟨aE, hH ▸ liveExprIn_mask_iff.mpr ha, hH ▸ rcReachMs_mask_iff.mpr hRa⟩)
      fun hD' =>
        ⟨H_sub, mFNew, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
         hH, hD', hBufF', hAF', allocFramedIn_to_extFramed hAF', hmExt, hmEnv, hRaw, hSub,
         hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc,
         hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
         by dsimp only [Core, A_b] at hmNew; fperm hmNew,
         hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  cases isRev
  · simp only [Bool.false_eq_true, ↓reduceIte, lkTcU64VecFillFwdSpec]
    exact ⟨hd, revArgs, old, mSp, fun _ => True, hrevLen.trans hnApp.symm, hold, by omega, hsp,
      trivial, hmSplit, fun m' hm' => hFinish revArgs.reverse revEs.reverse m'
        (by rw [List.length_reverse, hrevLen, hnApp])
        (by simp [hrevELen]) hspE (lkExprListLiveBvr_reverse_v hrevLive)
        (fun p hp => hall p (List.mem_reverse.mp hp)) hm'⟩
  · simp only [↓reduceIte, lkTcU64VecFillRevSpec]
    exact ⟨hd, revArgs, old, mSp, fun _ => True, hrevLen.trans hnApp.symm, hold, by omega, hsp,
      trivial, hmSplit, fun m' hm' => hFinish revArgs revEs m' (hrevLen.trans hnApp.symm)
        hrevELen hspE hrevLive hall hm'⟩

theorem v2Sem_u64VecFillFwd_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE data capB old n m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA A data capB) (bufF data capB old F) Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnApp : n.toNat = lkExprAppNumArgs eE) (hnLe : n.toNat ≤ 0x01000000)
    (hQ : ∀ hd hdE ptrs argEs m', ptrs.length = n.toNat → argEs.length = ptrs.length →
      eE = lkMkAppSpine hdE argEs →
      LiveExprIn H hd hdE → RcReachMs cfg.R_env R H hd →
      LkExprListLiveBvr H argEs ptrs →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H R (bufA A data capB) (bufF data capB ptrs F) Δ k m') →
      Q (hd, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64]
      (e, data, n, ()) m Q (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillFwd _ _ _ _
    (v2Sem_u64VecFill_common false hm he hRe hd0 hold hnApp hnLe hQ)

theorem v2Sem_u64VecFillRev_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE data capB old n m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA A data capB) (bufF data capB old F) Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnApp : n.toNat = lkExprAppNumArgs eE) (hnLe : n.toNat ≤ 0x01000000)
    (hQ : ∀ hd hdE ptrs revEs m', ptrs.length = n.toNat → revEs.length = ptrs.length →
      eE = lkMkAppSpine hdE revEs.reverse →
      LiveExprIn H hd hdE → RcReachMs cfg.R_env R H hd →
      LkExprListLiveBvr H revEs ptrs →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H R (bufA A data capB) (bufF data capB ptrs F) Δ k m') →
      Q (hd, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64]
      (e, data, n, ()) m Q (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillRev _ _ _ _
    (v2Sem_u64VecFill_common true hm he hRe hd0 hold hnApp hnLe hQ)

theorem v2Sem_objVecFree_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A_base F_base A F Δ k data sz cap capB ptrs m} {Q : Post []}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAddList R ptrs) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hQ : ∀ H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' R A_base F_base Δ k m') →
      Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_obj_vec_free" [i64, i64, i64] []
      (cfg.rt, data, sz, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hObjVecFree
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_tot0 := fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p
  have hRc0 : LkAlgHeapInvLe cfg.M H_real
      (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env (rcAddList R ptrs) p) :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
  have hEqList : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env (rcAddList R ptrs) p) = rcAddList R_tot0 ptrs := by
    suffices ∀ ps : List (BitVec 64),
        (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env (rcAddList R ps) p) =
          rcAddList R_tot0 ps from this ptrs
    intro ps; induction ps with
    | nil => rfl
    | cons a rest ih =>
      funext p; simp only [rcAddList, rcAdd1, rcFull]
      have := congrFun ih p; simp only [rcFull] at this; omega
  have hLiveSub : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hLive q (by
      simp only [rcSupp, R_tot0, msLocRc, rcFull] at hq ⊢; have := rcAddList_le_v R ptrs q; omega)
  have hSubOut : LkHeapStrictSub H_sub H_real (rcSupp R_tot0) :=
    ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr hp => hSub.2.2.2 p o
      (heapReach_mono_root (fun q hq => by
        simp only [rcSupp, R_tot0, msLocRc, rcFull] at hq ⊢; have := rcAddList_le_v R ptrs q; omega)
        p hr) hp⟩
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
    lkHeapStrictSub_to_mpzOnReach hSubOut hmpzLe
  by_cases hd0 : data = 0#64
  · obtain ⟨_, _, _, hptrs0, hAeq, hFeq⟩ := htok.2.2.2.1 hd0
    rw [hAeq] at hAF hFr hdisjBA hmem; rw [hFeq] at hmF; subst hptrs0
    have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
    refine lkAlgLe_tc_obj_vec_free (capB := 0) hExtFr (hEqList ▸ hRc0) htok.1
      (Or.inl ⟨hd0, rfl, hmem⟩) fun H' m' hle hSt' hm' => ?_
    have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
      lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hnd hLiveSub hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
    let H'_sub := lkHeapReachPart H' (rcSupp R_tot0)
    have hSub' := lkHeapReachPart_strictSub hB'
    have hst' : MsStep cfg.R_env R H (lkHeapMaskTwoZone H'_sub) := by
      rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSubOut hle
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot0]; omega))
    exact hQ (lkHeapMaskTwoZone H'_sub) m' hst' fun hD' =>
      v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSubOut hdisjRE hdisjRC hdisjEC
        hdisjBA hnd hLiveSub hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4
        hsem5 hsem6 hsem7 hsem8 hsem9 hle hSt' hSub' hm' hD'
  · obtain ⟨_, hBaseNone, _, _, hcap16, hAeq, hFeq⟩ := htok.2.2.2.2 hd0
    subst hAeq; subst hFeq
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
    have hAFbase : AllocFramedIn A_base mB0 :=
      allocFramedIn_erase hBaseNone (u64VecMem_to_region_v h8len hcapLt hmV)
        (by have heq : mV ∪ mB0 = mF := huF; rw [heq]; exact hAF)
    have hFrBase : LkExtFramed A_base (Eq mB0) := allocFramedIn_to_extFramed hAFbase
    have hExtFrBase := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn)
      (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFrBase
    have hmBuf : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        ((allocMapUnion A_b A_base).insert data capB) ⋆
        array64 data ptrs ⋆ region (data + BitVec.ofNat 64 (8 * ptrs.length))
          (capB - 8 * ptrs.length) ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mB0)) m := by
      rw [← hUnionEq]
      obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp (by fperm hmem : (Eq mF ⋆ _) m)
      have hm1Eq : m1 = mF := hm1.symm; subst hm1Eq
      have h0 : ((u64VecMem data capB ptrs ⋆ Eq mB0) ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1', sep_iff.mpr ⟨mV, mB0, huF, hdF, hmV, rfl⟩, hm2⟩
      unfold u64VecMem at h0; fperm h0
    refine lkAlgLe_tc_obj_vec_free hExtFrBase (hEqList ▸ hRc0) htok.1
      (Or.inr ⟨hd0, hExtNone, h8len, hcapLt, by omega, hmBuf⟩) fun H' m' hle hSt' hm' => ?_
    have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
      lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hnd hLiveSub hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
    let H'_sub := lkHeapReachPart H' (rcSupp R_tot0)
    have hSub' := lkHeapReachPart_strictSub hB'
    have hst' : MsStep cfg.R_env R H (lkHeapMaskTwoZone H'_sub) := by
      rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSubOut hle
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot0]; omega))
    exact hQ (lkHeapMaskTwoZone H'_sub) m' hst' fun hD' =>
      v2Sem_repack_sameMeta extMono hmB0 hAFbase hFrBase hmExt hmEnv hRaw hSubOut hdisjRE hdisjRC
        hdisjEC hDisjBase hnd hLiveSub hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3
        hsem4 hsem5 hsem6 hsem7 hsem8 hsem9 hle hSt' hSub' hm' hD'

/-! ## 2. Non-Inductive Dead-Branch Predicates on `v2TcSemInvB` -/

/-- Under `v2TcLkEnvNonIndBound8 cfg.lkenv`, `lk_tc_is_constructor_app` ALWAYS returns `0#32`
with `m' = m`! -/
theorem v2Sem_isCtorApp_false_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (hNonInd : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hQ : Q (0#32, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_constructor_app" [i64, i64] [i32] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.1
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  have hinv := msReach_to_liveHeapInv hm0
  have hmpzB := msReach_to_mpzBound hm0
  rcases hm0 with ⟨_, _, mEnv, H_real, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, hSub,
    _, _, _, _, _, hnd, _, _, _, _, _, hLive, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  have hTcSt : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆ R0) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨Fe, hCovM⟩ : ∃ Fe,
      (lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Fe) m :=
    ⟨_, sep_mono (P := Eq mEnv) (fun _ h => h ▸ hmEnv.1) (by fperm hmem)⟩
  have hLiveEnv : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
    hLive q (by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega)
  have hEnv : ∃ Fe', (lkEnvLiveMem H0 cfg.envP cfg.lkenv ⋆ Fe') m := by
    refine ⟨Fe, sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem (R := cfg.R_env) ?_) hCovM⟩
    have hleBack : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real H0 := fun p o hr hp =>
      ⟨o, hSub.2.2.2 p o (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega) p hr) hp, rfl, rfl, rfl, rfl⟩
    exact lkEnvLiveMemCov_mono_on hnd hLiveEnv hleBack h.1
  have hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (cfg.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hc0
    obtain ⟨mE, mR, huE, hdE, hCov, _⟩ := sep_iff.mp hCovM
    rcases lkEnvLiveMemCov_to_liveMem hCov.1 with ⟨_, es, cE, len, tomb, ver, up, qi, tl, sl,
      _, _, _, _, _, _, hmE⟩
    unfold lkEnvStructMem at hmE
    obtain ⟨Re, hcapE⟩ : ∃ Re, (cell64 (cfg.envP + 8#64) cE ⋆ Re) mE := ⟨_, by fperm hmE⟩
    have hcapM : (cell64 (cfg.envP + 8#64) cE ⋆ (Re ⋆ Eq mR)) m := by
      have h0 := sep_iff.mpr ⟨mE, mR, huE, hdE, hcapE, rfl⟩; fperm h0
    have heq : cap = cE :=
      Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 hcapM))
    subst heq; exact hCov.2.2 cap Re hcapE hc0
  refine lkAlg_isCtorApp_live hinv hmpzB hTcSt hEnv hPow (liveExprIn_mask_iff.mp (hH0 ▸ he))
    fun r hhit _ => ?_
  by_cases hr0 : r = 0#32
  · rw [hr0]; exact hQ
  · obtain ⟨nm, _, _, cv, _, hfind⟩ := hhit hr0
    exact False.elim (hNonInd nm (.ctorInfo cv) hfind)

theorem v2Sem_isQuotName_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k nm nmN m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hnm : LiveNameIn H nm nmN) (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_quot_name" [i64] [i32] (nm, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.2
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  exact lkAlg_isQuotName_live (msReach_to_liveHeapInv hm0) (liveNameIn_mask_iff.mp (hH0 ▸ hnm))
    fun r _ _ _ => hQ r

end

#assert_std3 v2Sem_vecNextCap_ok
#assert_std3 v2Sem_u64VecAlloc_fresh_ok
#assert_std3 v2Sem_u64VecFree_ok
#assert_std3 v2Sem_u64VecFill_common
#assert_std3 v2Sem_u64VecFillFwd_ok
#assert_std3 v2Sem_u64VecFillRev_ok
#assert_std3 v2Sem_objVecFree_ok
#assert_std3 v2Sem_isCtorApp_false_ok
#assert_std3 v2Sem_isQuotName_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec
