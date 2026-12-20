/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Lctx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Total Memory-Safety Part 2/4 (`TcMsVecLctxOps`) (`SingleFile/UnivTcMemSafeLowerPart2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) complete discharge of ALL
`15/15` fields of Part 2/4 (`TcMsVecLctxOps`) over `SfTcMemSafeInvAtMem cfg Ψ` directly inside
closed zero-mock `sfTcTotalTermCompiledEnv Ψ`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Lctx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Bind
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcMemSafeLowerPart2 leaked arch imports: {arch.toList}"

/-! ## 1. Pure `u64Vec` Buffer & Region Helpers -/

private theorem bv64_shl3_toNat_p2 {n : BitVec 64} (hle : n.toNat ≤ 0x01000000) :
    (n <<< (3 : Nat)).toNat = 8 * n.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem u64VecMem_to_bytes_p2 {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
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

private theorem bytes_to_u64VecMem_p2 {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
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

private theorem region_to_u64VecMem_p2 {p : BitVec 64} {capB n : Nat} {m : Mem 64}
    (hle : 8 * n ≤ capB) (hcap : capB < 2 ^ 64) (hm : region p capB m) :
    ∃ ptrs : List (BitVec 64), ptrs.length = n ∧ u64VecMem p capB ptrs m := by
  have hsp := region_split_at (p := p) (a := 8 * n) (b := capB) hle (by omega)
  rw [hsp] at hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  obtain ⟨ptrs, hlen, harr⟩ := region_to_array64 n (by omega) hm1
  refine ⟨ptrs, hlen, ?_⟩
  unfold u64VecMem; rw [hlen]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, harr, hm2⟩

private theorem u64VecMem_to_region_p2 {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
    {m : Mem 64} (hle : 8 * xs.length ≤ capB) (hcap : capB < 2 ^ 64)
    (hm : u64VecMem p capB xs m) : region p capB m := by
  obtain ⟨bs, hbsLen, _, hbs⟩ := u64VecMem_to_bytes_p2 hle hcap hm
  exact ⟨bs, hbsLen, hbs.symm⟩

private theorem inter_empty_to_disj_p2 {a b : Mem 64} (h : a.inter b = ∅) :
    ∀ q, ¬(q ∈ a ∧ q ∈ b) := by
  simpa only [Std.ExtHashMap.eq_empty_iff_forall_not_mem, Std.ExtHashMap.inter_eq,
    Std.ExtHashMap.mem_inter_iff] using h

private theorem mem_union_p2 {a b : Mem 64} {q : BitVec 64} :
    q ∈ a.union b ↔ q ∈ a ∨ q ∈ b := Std.ExtHashMap.mem_union_iff

private theorem array64_dom_eq_p2 {p : BitVec 64} :
    ∀ {xs ys : List (BitVec 64)} {m1 m2 : Mem 64},
      xs.length = ys.length → array64 p xs m1 → array64 p ys m2 → ∀ q, q ∈ m1 ↔ q ∈ m2
  | [], [], _, _, _, h1, h2, q => by
    simp only [array64_nil] at h1 h2
    rw [emp_iff.mp h1, emp_iff.mp h2]
  | _ :: xs, _ :: ys, _, _, hlen, h1, h2, q => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have hdomA : ∀ z, z ∈ a1 ↔ z ∈ a2 := fun z => by
      have e1 : a1 = (scalarToBytes i64 _).At p := ha1.symm
      have e2 : a2 = (scalarToBytes i64 _).At p := ha2.symm
      rw [e1, e2, mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
    have hdomB := array64_dom_eq_p2 (by simp at hlen; omega) hb1 hb2
    rw [mem_union_p2, mem_union_p2, hdomA q, hdomB q]
  | [], _ :: _, _, _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by cases hlen

/-! ## 2. Vec & LocalCtx Field Discharges (`10` Remaining Fields) -/

private theorem ms_vecNextCap_ok {Ψ cap want m} {Q : Post [i64]}
    (hQ : ∀ ncap, (ncap ≠ 0#64 → want.toNat ≤ ncap.toNat ∧ ncap.toNat ≤ 0x01000000) →
      Q (ncap, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_vec_next_cap" [i64, i64] [i64]
      (cap, want, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_vecNextCap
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

private theorem msMem_u64VecAlloc_fresh_spec {cfg Ψ H R A F d k n m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (_hn0 : n ≠ 0#64)
    (hQ : ∀ raw m',
      ((raw = 0#64 ∧ SfTcMemSafeInvAtMem cfg Ψ H R A F d k m') ∨
       (∃ capB ptrs, raw ≠ 0#64 ∧ ptrs.length = n.toNat ∧ n.toNat ≤ 0x01000000 ∧
         BufTok A raw capB ptrs ∧
         SfTcMemSafeInvAtMem cfg Ψ H R (bufA A raw capB) (bufF raw capB ptrs F) d k m')) →
      Q (raw, ()) m') :
    lkTcU64VecAllocSpec (cfg.rt, 0#64, n, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkTcU64VecAllocSpec, lkCps]
  by_cases hovf : (0x01000000#64 : BitVec 64).ult n = true
  · rw [ite_eq_left hovf]; exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
  · rw [ite_eq_right hovf, ite_eq_left rfl]
    have hnLe : n.toNat ≤ 0x01000000 := by
      have h := mt BitVec.ult_iff_toNat_lt.mpr hovf
      change ¬ ((0x01000000#64 : BitVec 64).toNat < n.toNat) at h
      have hM : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have hshl : (n <<< (3 : Nat)).toNat = 8 * n.toNat := bv64_shl3_toNat_p2 hnLe
    rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
      hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
    have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
        msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
    refine lkTwoZoneExt_malloc_buf hmU fun p m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ | ⟨capB, hp0, _, hszLe, _, h16, _, hfitC, hExtNone, _, hm'⟩
    · exact hQ 0#64 m' (Or.inl ⟨rfl, ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
        nodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
        hd3, hlen, hch, hlp, hng, hngIdx, by unfold msRestMem at hm'; fperm hm'⟩⟩)
    · have hCsNone : cs.bufLive p = none := by
        cases h : cs.bufLive p with
        | none => rfl
        | some c => unfold allocMapUnion at hExtNone; rw [h] at hExtNone; cases hExtNone
      have hANone : A p = none := by
        unfold allocMapUnion at hExtNone; rw [hCsNone] at hExtNone; exact hExtNone
      have hDisj' : ∀ q, cs.bufLive q = none ∨ (A.insert p capB) q = none := fun q => by
        by_cases hqp : q = p
        · subst hqp; exact Or.inl hCsNone
        · rw [AllocMap.insert_ne _ hqp]; exact hdisj q
      have hUnionEq : allocMapUnion cs.bufLive (A.insert p capB) =
          (allocMapUnion cs.bufLive A).insert p capB := by
        funext q; unfold allocMapUnion; by_cases hqp : q = p
        · subst hqp; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]
      have h8nLe : 8 * n.toNat ≤ capB := by rw [← hshl]; exact hszLe
      have hcapLt : capB < 2 ^ 64 := by omega
      -- Split `(region p capB ⋆ Eq mF)` out of `hm'`!
      obtain ⟨mV, mR0, hu0, hd0, hmV, hmR0⟩ := sep_iff.mp
        (by unfold msRestMem at hm'; fperm hm' :
          ((region p capB ⋆ Eq mF) ⋆ _) m')
      obtain ⟨mB, mF0, hu1, hd1', hmB, hmF0⟩ := sep_iff.mp hmV
      have hmF0Eq : mF0 = mF := hmF0.symm; subst hmF0Eq
      obtain ⟨ptrs, hptrsLen, hvecB⟩ := region_to_u64VecMem_p2 h8nLe hcapLt hmB
      have hAF' : AllocFramedIn (A.insert p capB) (mB ∪ mF0) :=
        allocFramedIn_insert (by omega) hcapLt hmB (inter_empty_to_disj_p2 hd1') hAF
      have hAFbuf : AllocFramedIn (bufA A p capB) (mB ∪ mF0) := by
        rw [bufA, ite_eq_right hp0]; exact hAF'
      have hBufTok : BufTok A p capB ptrs := fun _ => ⟨hANone, by omega, by omega, by omega⟩
      have hBufF : bufF p capB ptrs F (mB ∪ mF0) := by
        rw [bufF, ite_eq_right hp0]; exact sep_iff.mpr ⟨mB, mF0, rfl, hd1', hvecB, hmF⟩
      have huVeq : mB ∪ mF0 = mV := hu1
      have hmFin : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive (bufA A p capB)) ⋆
          msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq (mB ∪ mF0))) m' := by
        rw [bufA, ite_eq_right hp0, hUnionEq]
        have h1 : (Eq (mB ∪ mF0) ⋆ _) m' :=
          sep_iff.mpr ⟨mB ∪ mF0, mR0, by rw [huVeq]; exact hu0, by rw [huVeq]; exact hd0, rfl, hmR0⟩
        unfold msRestMem; fperm h1
      exact hQ p m' (Or.inr ⟨capB, ptrs, hp0, hptrsLen, hnLe, hBufTok,
        ⟨mB ∪ mF0, hBufF, hAFbuf, allocFramedIn_to_extFramed hAFbuf, dyn, cs, R_pin, ngPfx, ngIdx,
          pfxNm, nodes, by rw [bufA, ite_eq_right hp0]; exact hDisj', hwf, hnd, hmd, hmpz, hmpzB,
          hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
          by unfold msRestMem at hmFin; fperm hmFin⟩⟩)

private theorem ms_u64VecAlloc_objVec_ok {cfg Ψ H R A_base F_base A F d k data sz cap capB ptrs
    ncap m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hszLt : sz.toNat < ncap.toNat) (hncLe : ncap.toNat ≤ 0x01000000)
    (hQ : ∀ raw m',
      ((raw = 0#64 ∧ SfTcMemSafeInvAtMem cfg Ψ H R A F d k m') ∨
       (∃ capB' A' F', raw ≠ 0#64 ∧
         ObjVecTok A_base F_base raw sz ncap capB' ptrs A' F' ∧
         SfTcMemSafeInvAtMem cfg Ψ H R A' F' d k m')) → Q (raw, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]
      (cfg.rt, data, ncap, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecAlloc
  dsimp only [lkTcU64VecAllocSpec, lkCps]
  have hovfF : (0x01000000#64 : BitVec 64).ult ncap = false := by
    apply Bool.eq_false_iff.mpr; intro h
    have hlt := BitVec.ult_iff_toNat_lt.mp h
    have hM : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
    omega
  rw [ite_eq_right (by rw [hovfF]; decide)]
  have hshl : (ncap <<< (3 : Nat)).toNat = 8 * ncap.toNat := bv64_shl3_toNat_p2 hncLe
  have hncNe : ncap ≠ 0#64 := fun h => by subst h; simp at hszLt
  have hnszNe : (ncap <<< (3 : Nat)) ≠ 0#64 := fun h => by
    have h0 := congrArg BitVec.toNat h; rw [hshl] at h0; change 8 * ncap.toNat = 0 at h0; omega
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0]
    obtain ⟨hsz0, _, _, hptrs0, hAeq, hFeq⟩ := htok.2.2.2.1 hd0
    rw [hAeq, hFeq] at hm hQ; subst hptrs0
    rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
      hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
    have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
        msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
    refine lkTwoZoneExt_malloc_buf hmU fun p m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ | ⟨capB', hp0, _, hszLe, _, h16, _, hfitC, hExtNone, _, hm'⟩
    · exact hQ 0#64 m' (Or.inl ⟨rfl, ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
        nodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
        hd3, hlen, hch, hlp, hng, hngIdx, by unfold msRestMem at hm'; fperm hm'⟩⟩)
    · have hCsNone : cs.bufLive p = none := by
        cases h : cs.bufLive p with
        | none => rfl
        | some c => unfold allocMapUnion at hExtNone; rw [h] at hExtNone; cases hExtNone
      have hANone : A_base p = none := by
        unfold allocMapUnion at hExtNone; rw [hCsNone] at hExtNone; exact hExtNone
      have hDisj' : ∀ q, cs.bufLive q = none ∨ (A_base.insert p capB') q = none := fun q => by
        by_cases hqp : q = p
        · subst hqp; exact Or.inl hCsNone
        · rw [AllocMap.insert_ne _ hqp]; exact hdisj q
      have hUnionEq : allocMapUnion cs.bufLive (A_base.insert p capB') =
          (allocMapUnion cs.bufLive A_base).insert p capB' := by
        funext q; unfold allocMapUnion; by_cases hqp : q = p
        · subst hqp; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]
      obtain ⟨mV, mR0, hu0, hd0', hmV, hmR0⟩ := sep_iff.mp
        (by unfold msRestMem at hm'; fperm hm' : ((region p capB' ⋆ Eq mF) ⋆ _) m')
      obtain ⟨mB, mF0, hu1, hd1', hmB, hmF0⟩ := sep_iff.mp hmV
      have hmF0Eq : mF0 = mF := hmF0.symm; subst hmF0Eq
      have hVecEq : u64VecMem p capB' [] mB := by
        unfold u64VecMem; simp only [array64_nil, emp_sep, List.length_nil, Nat.mul_zero,
          BitVec.add_zero, Nat.sub_zero]; exact hmB
      have hAF' : AllocFramedIn (A_base.insert p capB') (mB ∪ mF0) :=
        allocFramedIn_insert (by omega) (by omega) hmB (inter_empty_to_disj_p2 hd1') hAF
      have hTok' : ObjVecTok A_base F_base p sz ncap capB' []
          (A_base.insert p capB') (u64VecMem p capB' [] ⋆ F_base) :=
        ⟨htok.1, by omega, hncLe, fun h => absurd h hp0,
          fun _ => ⟨hncNe, hANone, by rw [hshl] at hszLe; omega, by omega, h16, rfl, rfl⟩⟩
      have huVeq : mB ∪ mF0 = mV := hu1
      have hmFin : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive (A_base.insert p capB')) ⋆
          msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq (mB ∪ mF0))) m' := by
        rw [hUnionEq]
        have h1 : (Eq (mB ∪ mF0) ⋆ _) m' :=
          sep_iff.mpr ⟨mB ∪ mF0, mR0, by rw [huVeq]; exact hu0,
            by rw [huVeq]; exact hd0', rfl, hmR0⟩
        unfold msRestMem; fperm h1
      exact hQ p m' (Or.inr ⟨capB', A_base.insert p capB', u64VecMem p capB' [] ⋆ F_base, hp0,
        hTok', ⟨mB ∪ mF0, sep_iff.mpr ⟨mB, mF0, rfl, hd1', hVecEq, hmF⟩, hAF',
          allocFramedIn_to_extFramed hAF', dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hDisj',
          hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
          hch, hlp, hng, hngIdx, by unfold msRestMem at hmFin; fperm hmFin⟩⟩)
  · rw [ite_eq_right hd0]
    obtain ⟨hcapNe, hBaseNone, hcapGe, hcapLe, hcap16, hAeq, hFeq⟩ := htok.2.2.2.2 hd0
    rw [hAeq, hFeq] at hm hQ
    rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
      hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
    have hCsNone : cs.bufLive data = none := by
      rcases hdisj data with h1 | h2
      · exact h1
      · rw [AllocMap.insert_self] at h2; cases h2
    have hDisjBase : ∀ q, cs.bufLive q = none ∨ A_base q = none := fun q => by
      by_cases hqd : q = data
      · subst hqd; exact Or.inl hCsNone
      · rcases hdisj q with h1 | h2
        · exact Or.inl h1
        · rw [AllocMap.insert_ne _ hqd] at h2; exact Or.inr h2
    have hUnionEq : allocMapUnion cs.bufLive (A_base.insert data capB) =
        (allocMapUnion cs.bufLive A_base).insert data capB := by
      funext q; unfold allocMapUnion; by_cases hqd : q = data
      · subst hqd; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqd, AllocMap.insert_ne _ hqd]
    have hExtNone : allocMapUnion cs.bufLive A_base data = none := by
      unfold allocMapUnion; rw [hCsNone, hBaseNone]
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    have h8len : 8 * ptrs.length ≤ capB := by have := htok.1; have := htok.2.1; omega
    have hcapLt : capB < 2 ^ 64 := by
      have ⟨_, hlt, _, _⟩ := hAF data capB (AllocMap.insert_self A_base data capB); exact hlt
    obtain ⟨bs, hbsLen, hbsTake, hmBs⟩ := u64VecMem_to_bytes_p2 h8len hcapLt hmV
    have hAFbase : AllocFramedIn A_base mB0 :=
      allocFramedIn_erase hBaseNone (u64VecMem_to_region_p2 h8len hcapLt hmV)
        (by have heq : mV ∪ mB0 = mF := huF; rw [heq]; exact hAF)
    have hmRe : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        ((allocMapUnion cs.bufLive A_base).insert data capB) ⋆
        bytes data bs ⋆ msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mB0)) m := by
      rw [← hUnionEq]
      obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp (by fperm hmem : (Eq mF ⋆ _) m)
      have hm1Eq : m1 = mF := hm1.symm; subst hm1Eq
      have h0 : ((bytes data bs ⋆ Eq mB0) ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1', sep_iff.mpr ⟨mV, mB0, huF, hdF, hmBs, rfl⟩, hm2⟩
      unfold msRestMem; fperm h0
    refine lkTwoZoneExt_realloc_buf hd0 hnszNe (by omega) hbsLen hExtNone hmRe fun np m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ |
        ⟨capB', bs', hnp0, hszLe, h16, _, hfitC, hExtNone', hbs'Len, hbs'Eq, hm'⟩
    · obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp
        (by unfold msRestMem at hm'; fperm hm' : ((bytes data bs ⋆ Eq mB0) ⋆ _) m')
      obtain ⟨mV', mB0', hu2, hd2', hmBs', hmB0'⟩ := sep_iff.mp hm1
      have hmB0Eq : mB0' = mB0 := hmB0'.symm; subst hmB0Eq
      have hmV' : u64VecMem data capB ptrs mV' :=
        bytes_to_u64VecMem_p2 h8len hcapLt hbsLen hbsTake hmBs'
      have hdomV : ∀ q, q ∈ mV ↔ q ∈ mV' := fun q => by
        have e1 : mV = bs.At data := hmBs.symm
        have e2 : mV' = bs.At data := hmBs'.symm
        rw [e1, e2]
      have hAF' : AllocFramedIn (A_base.insert data capB) (mV' ∪ mB0') :=
        allocFramedIn_dom_eq (fun q => by
          have heq : mV ∪ mB0' = mF := huF; rw [← heq]
          rw [Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff, hdomV q]) hAF
      have hu2eq : mV' ∪ mB0' = m1 := hu2
      have hmFin : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive (A_base.insert data capB)) ⋆
          msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq (mV' ∪ mB0'))) m' := by
        rw [hUnionEq]
        have h0 : (Eq (mV' ∪ mB0') ⋆ _) m' :=
          sep_iff.mpr ⟨mV' ∪ mB0', m2, by rw [hu2eq]; exact hu1,
            by rw [hu2eq]; exact hd1', rfl, hm2⟩
        unfold msRestMem; fperm h0
      exact hQ 0#64 m' (Or.inl ⟨rfl, ⟨mV' ∪ mB0', sep_iff.mpr ⟨mV', mB0', rfl, hd2', hmV', hmB0⟩,
        hAF', allocFramedIn_to_extFramed hAF', dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj,
        hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
        hlp, hng, hngIdx, by unfold msRestMem at hmFin; fperm hmFin⟩⟩)
    · have hCsNone' : cs.bufLive np = none := by
        cases h : cs.bufLive np with
        | none => rfl
        | some c => unfold allocMapUnion at hExtNone'; rw [h] at hExtNone'; cases hExtNone'
      have hBaseNone' : A_base np = none := by
        unfold allocMapUnion at hExtNone'; rw [hCsNone'] at hExtNone'; exact hExtNone'
      have hDisj' : ∀ q, cs.bufLive q = none ∨ (A_base.insert np capB') q = none := fun q => by
        by_cases hqp : q = np
        · subst hqp; exact Or.inl hCsNone'
        · rw [AllocMap.insert_ne _ hqp]; exact hDisjBase q
      have hUnionEq' : allocMapUnion cs.bufLive (A_base.insert np capB') =
          (allocMapUnion cs.bufLive A_base).insert np capB' := by
        funext q; unfold allocMapUnion; by_cases hqp : q = np
        · subst hqp; rw [hCsNone', AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]
      have hleMin : 8 * ptrs.length ≤ min capB (ncap <<< (3 : Nat)).toNat := by
        rw [hshl]; have := htok.1; omega
      have hbs'Take : bs'.take (8 * ptrs.length) = bytesOf (t := i64) ptrs := by
        have h1 := congrArg (List.take (8 * ptrs.length)) hbs'Eq
        rw [List.take_take, List.take_take, Nat.min_eq_left hleMin] at h1
        exact h1.trans hbsTake
      obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp
        (by unfold msRestMem at hm'; fperm hm' : ((bytes np bs' ⋆ Eq mB0) ⋆ _) m')
      obtain ⟨mV', mB0', hu2, hd2', hmBs', hmB0'⟩ := sep_iff.mp hm1
      have hmB0Eq : mB0' = mB0 := hmB0'.symm; subst hmB0Eq
      have h8len' : 8 * ptrs.length ≤ capB' := by have := htok.1; rw [hshl] at hszLe; omega
      have hcapLt' : capB' < 2 ^ 64 := by omega
      have hmV' : u64VecMem np capB' ptrs mV' :=
        bytes_to_u64VecMem_p2 h8len' hcapLt' hbs'Len hbs'Take hmBs'
      have hAF' : AllocFramedIn (A_base.insert np capB') (mV' ∪ mB0') :=
        allocFramedIn_insert (by omega) hcapLt' ⟨bs', hbs'Len, hmBs'.symm⟩
          (inter_empty_to_disj_p2 hd2') hAFbase
      have hTok' : ObjVecTok A_base F_base np sz ncap capB' ptrs
          (A_base.insert np capB') (u64VecMem np capB' ptrs ⋆ F_base) :=
        ⟨htok.1, by omega, hncLe, fun h => absurd h hnp0,
          fun _ => ⟨hncNe, hBaseNone', by rw [hshl] at hszLe; omega, by omega, h16, rfl, rfl⟩⟩
      have hu2eq : mV' ∪ mB0' = m1 := hu2
      have hmFin : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive (A_base.insert np capB')) ⋆
          msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq (mV' ∪ mB0'))) m' := by
        rw [hUnionEq']
        have h0 : (Eq (mV' ∪ mB0') ⋆ _) m' :=
          sep_iff.mpr ⟨mV' ∪ mB0', m2, by rw [hu2eq]; exact hu1,
            by rw [hu2eq]; exact hd1', rfl, hm2⟩
        unfold msRestMem; fperm h0
      exact hQ np m' (Or.inr ⟨capB', A_base.insert np capB', u64VecMem np capB' ptrs ⋆ F_base, hnp0,
        hTok', ⟨mV' ∪ mB0', sep_iff.mpr ⟨mV', mB0', rfl, hd2', hmV', hmB0⟩, hAF',
          allocFramedIn_to_extFramed hAF', dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hDisj',
          hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
          hch, hlp, hng, hngIdx, by unfold msRestMem at hmFin; fperm hmFin⟩⟩)

private theorem liveExpr_appSpine_revArgs {rt : BitVec 64} {R_env R : BitVec 64 → Nat}
    {H : LkHeapMap} {mSp : Mem 64} (hinv : LkLiveHeapInv rt H mSp) :
    ∀ {e : BitVec 64} {eE : LkExpr},
      LiveExprIn H e eE → RcReachMs R_env R H e →
      ∃ (hd : BitVec 64) (hdE : LkExpr) (revArgs : List (BitVec 64)),
        revArgs.length = lkExprAppNumArgs eE ∧
        lkAppRevArgsMem mSp e hd revArgs ∧
        LiveExprIn H hd hdE ∧ RcReachMs R_env R H hd ∧
        ∀ p ∈ revArgs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p
  | e, .app fE aE, he, hRe => by
    obtain ⟨fp, ap, hc, hf, ha⟩ := he
    have hRf : RcReachMs R_env R H fp := rcReachMs_child_ctor hRe hc (by simp)
    have hRa : RcReachMs R_env R H ap := rcReachMs_child_ctor hRe hc (by simp)
    obtain ⟨hd, hdE, rest, hlen, hsp, hhd, hRhd, hall⟩ :=
      liveExpr_appSpine_revArgs hinv hf hRf
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil,
      show e + 8#64 + 8 = e + 16#64 by rw [BitVec.add_assoc]; rfl] at hmC
    refine ⟨hd, hdE, ap :: rest, by simp [lkExprAppNumArgs, hlen],
      ⟨fp, _, _, by fperm hmC, by fperm hmC, hsp⟩, hhd, hRhd, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact ⟨aE, ha, hRa⟩
    · exact hall p htl
  | e, .bvar i, he, hRe => ⟨e, .bvar i, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .fvar id, he, hRe => ⟨e, .fvar id, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .mvar id, he, hRe => ⟨e, .mvar id, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .sort u, he, hRe => ⟨e, .sort u, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .const nm us, he, hRe => ⟨e, .const nm us, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .lam nm d b bi, he, hRe => ⟨e, .lam nm d b bi, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .forallE nm d b bi, he, hRe =>
    ⟨e, .forallE nm d b bi, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .letE nm t v b nd, he, hRe =>
    ⟨e, .letE nm t v b nd, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .lit l, he, hRe => ⟨e, .lit l, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .mdata md c, he, hRe => ⟨e, .mdata md c, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .proj sn idx c, he, hRe => ⟨e, .proj sn idx c, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩

private theorem ms_u64VecFill_common (isRev : Bool) {cfg Ψ H R A F d k e eE data capB old n m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB old F) d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnApp : n.toNat = lkExprAppNumArgs eE) (hnLe : n.toNat ≤ 0x01000000)
    (hQ : ∀ hd hdE ptrs m', ptrs.length = n.toNat →
      LiveExprIn H hd hdE → RcReachMs cfg.R_env R H hd →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) →
      SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB ptrs F) d k m' →
      Q (hd, ()) m') :
    (if isRev then lkTcU64VecFillRevSpec else lkTcU64VecFillFwdSpec) (e, data, n, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  rw [bufF, ite_eq_right hd0] at hmF
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  let Core : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive (bufA A data capB)) ⋆
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
    cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ SfMemSafeHooksMem cfg Ψ
  have hmCoreF : (Eq mF ⋆ Core) m := by dsimp only [Core]; fperm hmem
  have hmF3 : ((Eq mArr ⋆ Eq mTail) ⋆ Eq mB0) mF :=
    sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, rfl, rfl⟩, rfl⟩
  have hmAll3 : (Eq mArr ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m := by
    have h0 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF3) hmCoreF; fperm h0
  obtain ⟨mArr0, mSp, huSp, hdSp, hmArr0, hmSp⟩ := sep_iff.mp hmAll3
  have hmArr0Eq : mArr0 = mArr := hmArr0.symm; subst hmArr0Eq
  have hinvSp : LkLiveHeapInv cfg.rt H mSp :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [Core] at hmSp; fperm hmSp) hcsSz
  obtain ⟨hd, hdE, revArgs, hrevLen, hsp, hhd, hRhd, hall⟩ :=
    liveExpr_appSpine_revArgs hinvSp he hRe
  have hmSplit : (array64 data old ⋆ Eq mSp) m :=
    sep_iff.mpr ⟨mArr0, mSp, huSp, hdSp, hmArr, rfl⟩
  have hFinish : ∀ (ptrs : List (BitVec 64)) (m' : Mem 64),
      ptrs.length = n.toNat →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) →
      (array64 data ptrs ⋆ Eq mSp) m' → Q (hd, ()) m' := by
    intro ptrs m' hptrsLen hallP hm'
    obtain ⟨mArr', mSp', hu', hd', hmArr', hmSp'⟩ := sep_iff.mp hm'
    have hmSpEq : mSp' = mSp := hmSp'.symm; subst hmSpEq
    have hdomArr := array64_dom_eq_p2 (hold.trans hptrsLen.symm) hmArr hmArr'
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
    exact hQ hd hdE ptrs m' hptrsLen hhd hRhd hallP
      ⟨mFNew, hBufF', hAF', allocFramedIn_to_extFramed hAF', dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
        nodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
        hd3, hlen, hch, hlp, hng, hngIdx, by dsimp only [Core] at hmNew; fperm hmNew⟩
  cases isRev
  · simp only [Bool.false_eq_true, ↓reduceIte, lkTcU64VecFillFwdSpec]
    exact ⟨hd, revArgs, old, mSp, fun _ => True, hrevLen.trans hnApp.symm, hold, by omega, hsp,
      trivial, hmSplit, fun m' hm' => hFinish revArgs.reverse m'
        (by rw [List.length_reverse, hrevLen, hnApp])
        (fun p hp => hall p (List.mem_reverse.mp hp)) hm'⟩
  · simp only [↓reduceIte, lkTcU64VecFillRevSpec]
    exact ⟨hd, revArgs, old, mSp, fun _ => True, hrevLen.trans hnApp.symm, hold, by omega, hsp,
      trivial, hmSplit, fun m' hm' => hFinish revArgs m' (hrevLen.trans hnApp.symm) hall hm'⟩

private theorem msMem_u64VecFree_spec {cfg Ψ H R A F d k data capB ptrs m} {Q : Post []}
    (htok : BufTok A data capB ptrs)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hQ : ∀ m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q () m') :
    lkTcU64VecFreeSpec (cfg.rt, data, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkTcU64VecFreeSpec, lkCps]
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0]
    rw [bufA, ite_eq_left hd0, bufF, ite_eq_left hd0] at hm
    exact hQ m hm
  · rw [ite_eq_right hd0]
    obtain ⟨hANone, hcap16, h8len, hcapLt⟩ := htok hd0
    rw [bufA, ite_eq_right hd0, bufF, ite_eq_right hd0] at hm
    rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
      hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
    have hCsNone : cs.bufLive data = none := by
      rcases hdisj data with h1 | h2
      · exact h1
      · rw [AllocMap.insert_self] at h2; cases h2
    have hDisjBase : ∀ q, cs.bufLive q = none ∨ A q = none := fun q => by
      by_cases hqd : q = data
      · subst hqd; exact Or.inl hCsNone
      · rcases hdisj q with h1 | h2
        · exact Or.inl h1
        · rw [AllocMap.insert_ne _ hqd] at h2; exact Or.inr h2
    have hUnionEq : allocMapUnion cs.bufLive (A.insert data capB) =
        (allocMapUnion cs.bufLive A).insert data capB := by
      funext q; unfold allocMapUnion; by_cases hqd : q = data
      · subst hqd; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqd, AllocMap.insert_ne _ hqd]
    have hExtNone : allocMapUnion cs.bufLive A data = none := by
      unfold allocMapUnion; rw [hCsNone, hANone]
    have hEraseEq : ((allocMapUnion cs.bufLive A).insert data capB).erase data =
        allocMapUnion cs.bufLive A := by
      funext q; by_cases hqd : q = data
      · subst hqd; simp [AllocMap.erase, hExtNone]
      · simp [AllocMap.erase, AllocMap.insert, hqd]
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    have hregV : region data capB mV := u64VecMem_to_region_p2 h8len hcapLt hmV
    have hAFbase : AllocFramedIn A mB0 :=
      allocFramedIn_erase hANone hregV (by have heq : mV ∪ mB0 = mF := huF; rw [heq]; exact hAF)
    have hFrBase : LkExtFramed A (Eq mB0) := allocFramedIn_to_extFramed hAFbase
    have hExtFrBase := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hFrBase hcsWf
    have hmFree : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        ((allocMapUnion cs.bufLive A).insert data capB) ⋆
        region data capB ⋆ msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mB0)) m := by
      rw [← hUnionEq]
      obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp (by fperm hmem : (Eq mF ⋆ _) m)
      have hm1Eq : m1 = mF := hm1.symm; subst hm1Eq
      have h0 : ((region data capB ⋆ Eq mB0) ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1', sep_iff.mpr ⟨mV, mB0, huF, hdF, hregV, rfl⟩, hm2⟩
      unfold msRestMem; fperm h0
    refine lkTwoZoneExt_free_buf hd0 (by omega) (AllocMap.insert_self _ data capB)
      (hEraseEq.symm ▸ hExtFrBase) hmFree fun m' hm' => ?_
    rw [hEraseEq] at hm'
    exact hQ m' ⟨mB0, hmB0, hAFbase, hFrBase, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hDisjBase,
      hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
      hlp, hng, hngIdx, by unfold msRestMem at hm'; fperm hm'⟩

private theorem ms_objVecFree_ok {cfg Ψ H R A_base F_base A F d k data sz cap capB ptrs m}
    {Q : Post []}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAddList R ptrs) A F d k m)
    (hQ : ∀ H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' R A_base F_base d k m' → Q () m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_obj_vec_free" [i64, i64, i64] []
      (cfg.rt, data, sz, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hObjVecFree
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  have hSt0 := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hEqListAll : ∀ (ps : List (BitVec 64)),
      (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env (rcAddList R ps) p) =
      rcAddList (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) ps := fun ps => by
    induction ps with
    | nil => rfl
    | cons a rest ih =>
      funext p; simp only [rcAddList, rcAdd1, rcFull]
      have := congrFun ih p; simp only [rcFull] at this; omega
  have hEqList := hEqListAll ptrs
  have hLiveSub : ∀ q, rcSupp (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) q →
      LkLiveObjAtH H q := fun q hq =>
    hLive q (by simp only [rcSupp, msLocRc, rcFull] at hq ⊢; have := rcAddList_le R ptrs q; omega)
  by_cases hd0 : data = 0#64
  · obtain ⟨_, _, _, hptrs0, hAeq, hFeq⟩ := htok.2.2.2.1 hd0
    rw [hAeq] at hAF hFr hdisj hmem; rw [hFeq] at hmF; subst hptrs0
    have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hFr hcsWf
    have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
        msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
    refine lkAlgRc_tc_obj_vec_free (capB := 0) hExtFr (hEqList ▸ hSt0) htok.1
      (Or.inl ⟨hd0, rfl, hmU⟩) fun H' m' hle hSt' hm' =>
      hQ H' m' (ms_msStep_of_totLeOn hle)
        ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLiveSub hcsWf hfl herr0 hlen hch hlp hng
          hngIdx hle hSt' hm'⟩
  · obtain ⟨_, hBaseNone, hcapGe, _, hcap16, hAeq, hFeq⟩ := htok.2.2.2.2 hd0
    subst hAeq; subst hFeq
    have hCsNone : cs.bufLive data = none := by
      rcases hdisj data with h1 | h2
      · exact h1
      · rw [AllocMap.insert_self] at h2; cases h2
    have hDisjBase : ∀ q, cs.bufLive q = none ∨ A_base q = none := fun q => by
      by_cases hqd : q = data
      · subst hqd; exact Or.inl hCsNone
      · rcases hdisj q with h1 | h2
        · exact Or.inl h1
        · rw [AllocMap.insert_ne _ hqd] at h2; exact Or.inr h2
    have hUnionEq : allocMapUnion cs.bufLive (A_base.insert data capB) =
        (allocMapUnion cs.bufLive A_base).insert data capB := by
      funext q; unfold allocMapUnion; by_cases hqd : q = data
      · subst hqd; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqd, AllocMap.insert_ne _ hqd]
    have hExtNone : allocMapUnion cs.bufLive A_base data = none := by
      unfold allocMapUnion; rw [hCsNone, hBaseNone]
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    have h8len : 8 * ptrs.length ≤ capB := by have := htok.1; have := htok.2.1; omega
    have hcapLt : capB < 2 ^ 64 := by
      have ⟨_, hlt, _, _⟩ := hAF data capB (AllocMap.insert_self A_base data capB); exact hlt
    have hAFbase : AllocFramedIn A_base mB0 :=
      allocFramedIn_erase hBaseNone (u64VecMem_to_region_p2 h8len hcapLt hmV)
        (by have heq : mV ∪ mB0 = mF := huF; rw [heq]; exact hAF)
    have hFrBase : LkExtFramed A_base (Eq mB0) := allocFramedIn_to_extFramed hAFbase
    have hExtFrBase := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hFrBase hcsWf
    have hmBuf : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        ((allocMapUnion cs.bufLive A_base).insert data capB) ⋆
        array64 data ptrs ⋆ region (data + BitVec.ofNat 64 (8 * ptrs.length))
          (capB - 8 * ptrs.length) ⋆
        msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mB0)) m := by
      rw [← hUnionEq]
      obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp (by fperm hmem : (Eq mF ⋆ _) m)
      have hm1Eq : m1 = mF := hm1.symm; subst hm1Eq
      have h0 : ((u64VecMem data capB ptrs ⋆ Eq mB0) ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1', sep_iff.mpr ⟨mV, mB0, huF, hdF, hmV, rfl⟩, hm2⟩
      unfold u64VecMem at h0; unfold msRestMem; fperm h0
    refine lkAlgRc_tc_obj_vec_free hExtFrBase (hEqList ▸ hSt0) htok.1
      (Or.inr ⟨hd0, hExtNone, h8len, hcapLt, by omega, hmBuf⟩) fun H' m' hle hSt' hm' =>
      hQ H' m' (ms_msStep_of_totLeOn hle)
        ⟨mB0, hmB0, hAFbase, ms_repack_algRc hFrBase hDisjBase hnd hLiveSub hcsWf hfl herr0 hlen
          hch hlp hng hngIdx hle hSt' hm'⟩

private theorem ms_lctxIsLetFvar_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_lctx_is_let_fvar" [i64, i64] [i32]
      (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hIsLet
  dsimp only [lkLctxIsLetFvarSpec, lkCps]
  have hinv := msMem_to_liveHeapInv hm
  refine msMem_lctxFindDeclFvar_spec hm he fun dp hdp => ?_
  by_cases hdp0 : dp = 0#64
  · rw [ite_eq_left hdp0]; exact hQ 0#32 m hm
  · rw [ite_eq_right hdp0]
    obtain ⟨fid, hent⟩ := hdp hdp0
    dsimp only [lkObjTagSpec]
    rcases hent with ⟨_, _, _, _, _, _, _, _, hc, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hc, _⟩
    · obtain ⟨hdr, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
      rw [ite_eq_right (by rw [hc.2.1]; decide)]
      exact ⟨hdr, _, by fperm hmC, hQ _ m hm⟩
    · obtain ⟨hdr, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
      rw [ite_eq_right (by rw [hc.2.1]; decide)]
      exact ⟨hdr, _, by fperm hmC, hQ _ m hm⟩

private theorem ms_lctxWhnfFvar_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', LkHeapExt H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_lctx_whnf_fvar" [i64, i64] [i64]
      (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hWhnfFvar
  dsimp only [lkLctxWhnfFvarSpec, lkLctxGetLetValueSpec, lkCps]
  have hinv := msMem_to_liveHeapInv hm
  refine msMem_lctxFindDeclFvar_spec hm he fun dp hdp => ?_
  by_cases hdp0 : dp = 0#64
  · rw [ite_eq_left hdp0, ite_eq_left rfl]
    exact hQ 0#64 H m (LkHeapExt.refl H) (by rw [ite_eq_left rfl]; exact hm) (fun h => absurd rfl h)
  · rw [ite_eq_right hdp0]
    obtain ⟨fid, hent⟩ := hdp hdp0
    dsimp only [lkObjTagSpec]
    rcases hent with ⟨_, _, _, _, _, _, _, _, hc, _⟩
      | ⟨_, _, _, _, valp, _, _, _, valE, hc, _, _, _, _, hval⟩
    · obtain ⟨hdr, _, htag0, _, _, hmC⟩ := liveCtor_sep hinv hc
      rw [ite_eq_right (by rw [hc.2.1]; decide)]
      refine ⟨hdr, _, by fperm hmC, ?_⟩
      have hne1 : hdr.tag.setWidth 32 ≠ 1#32 := by
        intro h; have htn := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega), htag0] at htn
        exact absurd htn (by decide)
      rw [ite_eq_left hne1, ite_eq_left rfl]
      exact hQ 0#64 H m (LkHeapExt.refl H)
        (by rw [ite_eq_left rfl]; exact hm) (fun h => absurd rfl h)
    · obtain ⟨hdr, _, htag1, _, _, hmC⟩ := liveCtor_sep hinv hc
      rw [ite_eq_right (by rw [hc.2.1]; decide)]
      refine ⟨hdr, _, by fperm hmC, ?_⟩
      have heq1 : hdr.tag.setWidth 32 = 1#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag1
      rw [ite_eq_right (fun h => h heq1)]
      have ha40 : dp + 8#64 + ((4#32).setWidth 64 <<< 3) = dp + 40#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
        show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 32#64 + 8 = dp + 40#64 by rw [BitVec.add_assoc]; rfl] at hmC
      refine ⟨valp, _, by rw [ha40]; fperm hmC, ?_⟩
      have hv0 : valp ≠ 0#64 := liveExprIn_ne_zero hval
      dsimp only; rw [ite_eq_right hv0]
      obtain ⟨mF, hmF, hAF, hm0⟩ := hm
      refine ms_lk_inc_spec hm0 (liveExprIn_liveObjAtH hval) fun m' hext hm' =>
        hQ valp (H.incAtN valp 1) m' hext
          (by rw [ite_eq_right hv0]; exact ⟨mF, hmF, hAF, hm'⟩)
          (fun _ => ⟨valE, liveExprIn_mono_on hext.1.to_on (fun _ _ _ _ => trivial) trivial hval⟩)

public section

theorem msMem_u64VecAlloc_fresh_spec_pub {cfg Ψ H R A F d k n m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hn0 : n ≠ 0#64)
    (hQ : ∀ raw m',
      ((raw = 0#64 ∧ SfTcMemSafeInvAtMem cfg Ψ H R A F d k m') ∨
       (∃ capB ptrs, raw ≠ 0#64 ∧ ptrs.length = n.toNat ∧ n.toNat ≤ 0x01000000 ∧
         BufTok A raw capB ptrs ∧
         SfTcMemSafeInvAtMem cfg Ψ H R (bufA A raw capB) (bufF raw capB ptrs F) d k m')) →
      Q (raw, ()) m') :
    lkTcU64VecAllocSpec (cfg.rt, 0#64, n, ()) m Q (fun _ _ _ _ => False) :=
  msMem_u64VecAlloc_fresh_spec hm hn0 hQ

theorem msMem_u64VecFillRev_spec {cfg Ψ H R A F d k e eE data capB old n m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB old F) d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnApp : n.toNat = lkExprAppNumArgs eE) (hnLe : n.toNat ≤ 0x01000000)
    (hQ : ∀ hd hdE ptrs m', ptrs.length = n.toNat →
      LiveExprIn H hd hdE → RcReachMs cfg.R_env R H hd →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) →
      SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB ptrs F) d k m' →
      Q (hd, ()) m') :
    lkTcU64VecFillRevSpec (e, data, n, ()) m Q (fun _ _ _ _ => False) :=
  ms_u64VecFill_common true hm he hRe hd0 hold hnApp hnLe hQ

theorem msMem_u64VecFree_spec_pub {cfg Ψ H R A F d k data capB ptrs m} {Q : Post []}
    (htok : BufTok A data capB ptrs)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hQ : ∀ m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q () m') :
    lkTcU64VecFreeSpec (cfg.rt, data, ()) m Q (fun _ _ _ _ => False) :=
  msMem_u64VecFree_spec htok hm hQ

/-- **Complete Part 2/4 (`TcMsVecLctxOps`) Discharge on Closed Zero-Mock
`sfTcTotalTermCompiledEnv Ψ`!** Discharges ALL `15/15` vector and `LocalCtx` ops over
`SfTcMemSafeInvAtMem cfg Ψ` with `0` mocks and `XPost := False`! -/
theorem sfMsVecLctxOps_compiled (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) :
    TcMsVecLctxOps cfg.R_env cfg.rt cfg.st cfg.tc
      (SfTcMemSafeInvAtMem cfg Ψ) (sfTcTotalTermCompiledEnv Ψ) :=
  { vecNextCap_ok := fun _ hQ => ms_vecNextCap_ok hQ
    u64VecAlloc_fresh_ok := fun hm hn hQ =>
      sfMs_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecAlloc _ _ _ _
        (msMem_u64VecAlloc_fresh_spec hm hn hQ)
    u64VecAlloc_objVec_ok := fun htok hm hlt hle hQ => ms_u64VecAlloc_objVec_ok htok hm hlt hle hQ
    u64VecFillFwd_ok := fun hm he hRe hd hold hnApp hnLe hQ =>
      sfMs_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillFwd _ _ _ _
        (ms_u64VecFill_common false hm he hRe hd hold hnApp hnLe hQ)
    u64VecFillRev_ok := fun hm he hRe hd hold hnApp hnLe hQ =>
      sfMs_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillRev _ _ _ _
        (ms_u64VecFill_common true hm he hRe hd hold hnApp hnLe hQ)
    u64VecFree_ok := fun htok hm hQ =>
      sfMs_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
        (msMem_u64VecFree_spec htok hm hQ)
    objVecFree_ok := fun htok hm hQ => ms_objVecFree_ok htok hm hQ
    lctxIsLetFvar_ok := fun hm he hQ => ms_lctxIsLetFvar_ok hm he hQ
    lctxFindDeclFvar_ok := fun hm he hQ =>
      sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hFindFvar _ _ _ _
        (msMem_lctxFindDeclFvar_spec hm he fun dp hdp => hQ dp _ hm hdp)
    lctxWhnfFvar_ok := fun hm he _ hQ => ms_lctxWhnfFvar_ok hm he hQ
    lctxMkCdeclFresh_ok := fun hm hun hRun hty hRty hQ =>
      msMem_lctxMkCdeclFresh_ok hm hun hRun hty hRty hQ
    lctxMkLdeclFresh_ok := fun hm hun hRun hty hRty hval hRval hQ =>
      msMem_lctxMkLdeclFresh_ok hm hun hRun hty hRty hval hRval hQ
    lctxValidateFvars_ok := fun htok hm hptrs hQ => msMem_lctxValidateFvars_ok htok hm hptrs hQ
    lctxMkPi_ok := fun htok hm hptrs hbody hRbody hQ =>
      msMem_lctxMkPi_ok htok hm hptrs hbody hRbody hQ
    lctxMkLambda_ok := fun htok hm hptrs hbody hRbody hQ =>
      msMem_lctxMkLambda_ok htok hm hptrs hbody hRbody hQ }

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msMem_u64VecAlloc_fresh_spec_pub
#assert_std3 msMem_u64VecFillRev_spec
#assert_std3 msMem_u64VecFree_spec_pub
#assert_std3 sfMsVecLctxOps_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2
