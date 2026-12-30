/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0ParallelBnb
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ParBridge`: `L0C1` Sharded Witness → `L0ParallelBnb` (`<= std3`)

Connects the verified Stage-2 `L0C1` sharded certificate witness (`BwenL0CardCheckerBytesWitness`,
zero-hash-assumption verbatim `OP_FRONTIER_DEFER` + `L0C1_FLAG_SHARD_INIT`) directly to Tier-0
`Spec.L0ParallelBnb` (`l0_topm_frontier_union_sound{,_R}`, `l0_topm_resplit_dag_sound`), yielding:
- `l0c1_flags_mask_unsharded`: recovers the legacy reserved-bit mask when `l0c1IsSharded = false`.
- `l0c1_witness_root_frontier_inv`: `SHARD_INIT = false` witness → `L0TopMFrontierInv`.
- `l0c1_witness_leaf_subtree_closed`: `SHARD_INIT = true, SHARD_DEFER = false` witness →
  `L0TopMSubtreeClosed`.
- `l0c1_witness_resplit_step`: `SHARD_INIT = true` (with optional `SHARD_DEFER`) witness →
  internal straggler re-split DAG step.
- `l0c1_frontier_forest_witness_sound{,_R}` & `l0c1_resplit_dag_witness_sound{,_R}`: full
  zero-concurrency-axiom parallel Top-`M` Rashomon global optimality over `ℚ^p` and every
  `[ArchimedeanField R]` (with arbitrary `Option Rat` bounds incl. `[0, +∞)^p`).
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ParBridge

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common

public section

/-! ## 1. Pure Translations Between `L0C1` & `L0ParallelBnb` -/

/-- Exact embedding of a Stage-2 `L0C1Node p` into a Tier-0 `ParFrontierNode p`. -/
@[expose] def l0c1NodeToPar {p : Nat} (nd : L0C1Node p) : ParFrontierNode p where
  assign := fun j =>
    if nd.raw j = 1#8 then .fixed0
    else if nd.raw j = 2#8 then .fixed1
    else .undec
  mustPick :=
    ((List.finRange 64).filter fun g => ((nd.mm >>> g.val) &&& 1#64) == 1#64).map fun g =>
      fun j => nd.raw j == BitVec.ofNat 8 (3 + g.val)
  subLo := fun _ => none
  subHi := fun _ => none

/-- Exact translation of `L0C1` header parameters into `ParL0Spec P`. -/
@[expose] def l0c1ToParSpec (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (K : Nat) (dmin : Rat) (compId : Fin P.p → Nat) : ParL0Spec P where
  lam0 := lam0
  mode := l0c1CardMode flags K
  useCompDist := l0c1HasCompDist flags
  compId := compId
  useMinEff := l0c1HasMinEff flags
  deltaMin := dmin

/-- Semantic problem-definition core flags word (`0xFF07#64`): `EXACT_K (1) | COMP_DISTINCT (2) |
MIN_EFFECT (4) | poolM (bits 8..15)`. Masks out per-shard strategy and sharding bits (`OBBT (8)`,
`SHARD_DEFER (16)`, `SHARD_INIT (32)`, `NODE_PSD / DEPTH_PSD (64)`, `maxDepth (bits 16..31)`). -/
@[expose] def l0c1CoreFlags (flags : BitVec 64) : BitVec 64 :=
  flags &&& 0xFF07#64

theorem l0c1_flags_mask_unsharded {flags : BitVec 64}
    (hMask80 : (flags &&& 0xFFFFFFFF00000080#64) = 0#64)
    (hNoSh : l0c1IsSharded flags = false) :
    (flags &&& 0xFFFFFFFF000000B0#64) = 0#64 := by
  unfold l0c1IsSharded l0c1HasShardDefer l0c1HasShardInit l0c1FlagShardDefer l0c1FlagShardInit
    at hNoSh
  have h16 : (flags &&& 16#64) = 0#64 :=
    Classical.byContradiction fun hne => by simp [hne] at hNoSh
  have h32 : (flags &&& 32#64) = 0#64 :=
    Classical.byContradiction fun hne => by simp [hne] at hNoSh
  have hOr : (0xFFFFFFFF00000080#64 ||| 16#64 ||| 32#64) = 0xFFFFFFFF000000B0#64 := by decide
  rw [← hOr, BitVec.and_or_distrib_left, BitVec.and_or_distrib_left, hMask80, h16, h32]; rfl

theorem l0c1CoreFlags_eq_fields {f1 f2 : BitVec 64} (h : l0c1CoreFlags f1 = l0c1CoreFlags f2) :
    l0c1HasExactK f1 = l0c1HasExactK f2 ∧
    l0c1HasCompDist f1 = l0c1HasCompDist f2 ∧
    l0c1HasMinEff f1 = l0c1HasMinEff f2 ∧
    l0c1PoolM f1 = l0c1PoolM f2 := by
  have hBit : ∀ (m : BitVec 64), (m &&& 0xFF07#64) = m → (f1 &&& m) = (f2 &&& m) := fun m hm => by
    have := congrArg (· &&& m) h
    unfold l0c1CoreFlags at this
    rw [BitVec.and_assoc, BitVec.and_assoc, BitVec.and_comm 0xFF07#64 m, hm] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold l0c1HasExactK l0c1FlagExactK; rw [hBit 1#64 (by decide)]
  · unfold l0c1HasCompDist l0c1FlagCompDist; rw [hBit 2#64 (by decide)]
  · unfold l0c1HasMinEff l0c1FlagMinEff; rw [hBit 4#64 (by decide)]
  · unfold l0c1PoolM
    have hM : (f1 &&& 0xFF00#64) = (f2 &&& 0xFF00#64) := hBit 0xFF00#64 (by decide)
    have hSh : ∀ f : BitVec 64, ((f >>> 8) &&& 255#64) = ((f &&& 0xFF00#64) >>> 8) := by
      intro f; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hEq : (0xFF00#64 : BitVec 64) = 255#64 <<< 8 := rfl
      rw [hEq]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      by_cases h64 : 8 + i < 64
      · have hge8 : ¬(8 + i < 8) := by omega
        simp [h64, hge8]
      · have hFalse : (255#64 : BitVec 64).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat]
          have h255 : 255 < 2 ^ 8 := by decide
          have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h255 hpow)]
        simp [hFalse]
    rw [hSh f1, hSh f2, hM]

theorem l0c1NodeToPar_sat_iff {p : Nat} (nd : L0C1Node p) (β : RVec p) :
    (l0c1NodeToPar nd).Sat β ↔ L0C1NodeConsistent nd β := by
  unfold ParFrontierNode.Sat Consistent L0C1NodeConsistent l0c1NodeToPar
  constructor
  · rintro ⟨hC, hMP, _⟩
    refine ⟨fun j hj => (hC j).1 (by simp [hj]), fun j hj => (hC j).2 (by simp [hj]),
      fun g hg => ?_⟩
    have hmem : (fun j => nd.raw j == BitVec.ofNat 8 (3 + g.val)) ∈
        ((List.finRange 64).filter fun g => ((nd.mm >>> g.val) &&& 1#64) == 1#64).map fun g =>
          fun j => nd.raw j == BitVec.ofNat 8 (3 + g.val) :=
      List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨List.mem_finRange g, by simp [hg]⟩, rfl⟩
    obtain ⟨j, hjEq, hjNe⟩ := hMP _ hmem
    exact ⟨j, beq_iff_eq.mp hjEq, hjNe⟩
  · rintro ⟨h0, h1, hMP⟩
    refine ⟨fun j => ⟨fun h => ?_, fun h => ?_⟩, fun grp hgrp => ?_,
      fun _ => ⟨trivial, trivial⟩⟩
    · by_cases hj1 : nd.raw j = 1#8
      · exact h0 j hj1
      · by_cases hj2 : nd.raw j = 2#8 <;> simp [hj1, hj2] at h
    · by_cases hj1 : nd.raw j = 1#8
      · simp [hj1] at h
      · by_cases hj2 : nd.raw j = 2#8
        · exact h1 j hj2
        · simp [hj1, hj2] at h
    · obtain ⟨g, hgF, rfl⟩ := List.mem_map.mp hgrp
      have hg1 : ((nd.mm >>> g.val) &&& 1#64) = 1#64 :=
        beq_iff_eq.mp (List.mem_filter.mp hgF).2
      obtain ⟨j, hjEq, hjNe⟩ := hMP g hg1
      exact ⟨j, beq_iff_eq.mpr hjEq, hjNe⟩

theorem l0c1ToParSpec_feas_iff (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (K : Nat) (dmin : Rat) (compId : Fin P.p → Nat) (β : RVec P.p) :
    ParL0Feas P (l0c1ToParSpec P lam0 flags K dmin compId) β ↔
      L0C1Feas P flags K dmin compId β :=
  Iff.rfl

theorem l0c1ToParSpec_obj_eq (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p) :
    parL0Obj P lam0 β = unifiedL0Obj P lam0 β :=
  rfl

theorem l0c1ToParSpec_validProb {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps : Nat} {compId : Fin P.p → Nat}
    (hVal : L0C1ValidProb P lam0 flags nComps compId) :
    ParL0ValidProb P lam0 :=
  ⟨hVal.1, hVal.2.1, hVal.2.2.2.1⟩

theorem l0c1ToParSpec_poolValid_iff (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (K : Nat) (dmin : Rat) (compId : Fin P.p → Nat) (M : Nat) (pool : TopMPool P.p) :
    ParTopMPoolValid P (l0c1ToParSpec P lam0 flags K dmin compId) M pool ↔
      L0C1PoolValid P lam0 flags K dmin compId M pool :=
  Iff.rfl

theorem l0c1ToParSpec_covered_iff (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (K : Nat) (dmin : Rat) (compId : Fin P.p → Nat) (M : Nat) (pool : TopMPool P.p)
    (tol : Rat) (β : RVec P.p) :
    ParTopMCovered P (l0c1ToParSpec P lam0 flags K dmin compId) M pool tol β ↔
      ((∃ a, a < pool.len ∧ suppEq β (pool.beta a) ∧
          pool.pHi a - unifiedL0Obj P lam0 β ≤ tol) ∨
       (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol)) :=
  Iff.rfl

/-! ## 2. Per-Shard Witness Extraction (`T_root`, Leaf Shard `T_s`, Re-Split Shard) -/

private theorem bytes64_inj_pb {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

/-- Root-skeleton extraction: any `BwenL0CardCheckerBytesWitness` with `SHARD_INIT = false`
certifies `L0TopMFrontierInv` over its verbatim deferred frontier `l0c1DeferredNodes`. -/
theorem l0c1_witness_root_frontier_inv {pb cb wb : List UInt8}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpB : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P)
    (hcB : bytes64 cws = cb)
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoInit : l0c1HasShardInit (cws.getD 3 0#64) = false)
    (hW : BwenL0CardCheckerBytesWitness pb cb wb) :
    ∃ (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      bytes64 ows = wb.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (wb.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (wb.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let tolBit := cws.getD 2 0#64
      let flagsBit := cws.getD 3 0#64
      let kBit := cws.getD 4 0#64
      let dminBit := cws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      let frontier := if l0c1HasShardDefer flagsBit then
        (l0c1DeferredNodes P.n P.p cws).map l0c1NodeToPar else []
      ParL0ValidProb P lam0 ∧
      (cfg.useMinEff = true → 0 ≤ cfg.deltaMin) ∧
      L0TopMFrontierInv P cfg poolM pool (f64ValRat tolBit) frontier := by
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, _,
    poolLen, poolM', _, hpB', hcB', hows', _, _, _, hTolW, hFlagsW, hKW, hDmW, _, _,
    _, _, _, hM', _, _, _, _, hDmOk, howL, how0, _, _, _, how4, _, how6, how7, hpl1, hplM,
    hForP⟩ := hW
  have hpEq : pws' = pws := bytes64_inj_pb (hpB'.trans hpB.symm)
  have hcEq : cws' = cws := bytes64_inj_pb (hcB'.trans hcB.symm)
  subst hpEq; subst hcEq
  have hMEq : poolM' = poolM := by rw [hM', ← hFlagsW, ← hpoolM]
  subst hMEq
  subst hTolW; subst hFlagsW; subst hKW; subst hDmW
  obtain ⟨hpHiB, hpBetaB, hpHiL, hpBetaL, _, _, hPFin, hValid, _, hInv⟩ := hForP P hdecP
  refine ⟨ows, pHiWs, pBetaWs, poolLen, hows', hpHiB, hpBetaB, howL, how0, how4, how6, how7,
    hpHiL, hpBetaL, hpl1, hplM, hPFin, l0c1ToParSpec_validProb hValid, (fun hmf => by
      dsimp only [l0c1ToParSpec] at hmf; simp only [hmf, ↓reduceIte] at hDmOk
      exact Rat.le_of_lt hDmOk.2), hInv.1, fun β hβ => ?_⟩
  rcases hInv.2.2.2 β hβ with hA | hStack | hTile | hDom | hExt
  · exact Or.inl (Or.inl hA)
  · rcases hStack with ⟨_, hmem, _⟩; cases hmem
  · rcases hTile with ⟨_, hmem, _⟩; cases hmem
  · exact Or.inl (Or.inr hDom)
  · rcases hExt with ⟨hInitT, _⟩ | ⟨hDef, nd, hMem, hCons⟩
    · rw [hNoInit] at hInitT; cases hInitT
    · right
      simp only [hDef, ↓reduceIte]
      obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hMem
      refine ⟨⟨idx, by simp only [hDef, ↓reduceIte, List.length_map]; exact hlt⟩, ?_⟩
      simp only [List.getElem_map]
      exact (l0c1NodeToPar_sat_iff _ β).mpr hCons

/-- Leaf/internal shard extraction: any `BwenL0CardCheckerBytesWitness` with `SHARD_INIT = true`
certifies that every feasible `β` in `initNode` is either covered by `pool` within `tol` OR (when
`SHARD_DEFER = true`) falls into one of `l0c1DeferredNodes`. -/
theorem l0c1_witness_shard_step {pb cb wb : List UInt8}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpB : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P)
    (hcB : bytes64 cws = cb)
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hInit : l0c1HasShardInit (cws.getD 3 0#64) = true)
    (hW : BwenL0CardCheckerBytesWitness pb cb wb) :
    ∃ (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      bytes64 ows = wb.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (wb.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (wb.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let tolBit := cws.getD 2 0#64
      let flagsBit := cws.getD 3 0#64
      let kBit := cws.getD 4 0#64
      let dminBit := cws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      ∀ β : RVec P.p, ParL0Feas P cfg β →
        (l0c1NodeToPar (l0c1InitNode P.p flagsBit cws)).Sat β →
        ParTopMCovered P cfg poolM pool (f64ValRat tolBit) β ∨
        (l0c1HasShardDefer flagsBit = true ∧
          ∃ nd ∈ l0c1DeferredNodes P.n P.p cws, (l0c1NodeToPar nd).Sat β) := by
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, _,
    poolLen, poolM', _, hpB', hcB', hows', _, _, _, hTolW, hFlagsW, hKW, hDmW, _, _,
    _, _, _, hM', _, _, _, _, _, howL, how0, _, _, _, _, _, how6, how7, hpl1, hplM,
    hForP⟩ := hW
  have hpEq : pws' = pws := bytes64_inj_pb (hpB'.trans hpB.symm)
  have hcEq : cws' = cws := bytes64_inj_pb (hcB'.trans hcB.symm)
  subst hpEq; subst hcEq
  have hMEq : poolM' = poolM := by rw [hM', ← hFlagsW, ← hpoolM]
  subst hMEq
  subst hTolW; subst hFlagsW; subst hKW; subst hDmW
  obtain ⟨hpHiB, hpBetaB, hpHiL, hpBetaL, _, _, _, _, _, hInv⟩ := hForP P hdecP
  refine ⟨ows, pHiWs, pBetaWs, poolLen, hows', hpHiB, hpBetaB, howL, how0, how6, how7,
    hpHiL, hpBetaL, hpl1, hplM, fun β hβ hSat => ?_⟩
  rcases hInv.2.2.2 β hβ with hA | hStack | hTile | hDom | hExt
  · exact Or.inl (Or.inl hA)
  · rcases hStack with ⟨_, hmem, _⟩; cases hmem
  · rcases hTile with ⟨_, hmem, _⟩; cases hmem
  · exact Or.inl (Or.inr hDom)
  · rcases hExt with ⟨_, hNotInit⟩ | ⟨hDef, nd, hMem, hCons⟩
    · exact absurd ((l0c1NodeToPar_sat_iff _ β).mp hSat) hNotInit
    · exact Or.inr ⟨hDef, nd, hMem, (l0c1NodeToPar_sat_iff _ β).mpr hCons⟩

/-- Leaf-shard specialization (`SHARD_INIT = true`, `SHARD_DEFER = false`): certifies
`L0TopMSubtreeClosed` for `l0c1InitNode`. -/
theorem l0c1_witness_leaf_subtree_closed {pb cb wb : List UInt8}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpB : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P)
    (hcB : bytes64 cws = cb)
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hInit : l0c1HasShardInit (cws.getD 3 0#64) = true)
    (hNoDef : l0c1HasShardDefer (cws.getD 3 0#64) = false)
    (hW : BwenL0CardCheckerBytesWitness pb cb wb) :
    ∃ (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      bytes64 ows = wb.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (wb.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (wb.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let tolBit := cws.getD 2 0#64
      let flagsBit := cws.getD 3 0#64
      let kBit := cws.getD 4 0#64
      let dminBit := cws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      L0TopMSubtreeClosed P cfg poolM pool (f64ValRat tolBit)
        (l0c1NodeToPar (l0c1InitNode P.p flagsBit cws)) := by
  obtain ⟨ows, pHiWs, pBetaWs, poolLen, hows, hpHi, hpBeta, howL, how0, how6, how7, hpHiL,
    hpBetaL, hpl1, hplM, hStep⟩ :=
    l0c1_witness_shard_step hpB hdecP hcB hpoolM hInit hW
  refine ⟨ows, pHiWs, pBetaWs, poolLen, hows, hpHi, hpBeta, howL, how0, how6, how7, hpHiL,
    hpBetaL, hpl1, hplM, fun β hβ hSat => ?_⟩
  rcases hStep β hβ hSat with hCov | ⟨hDef, _⟩
  · exact hCov
  · rw [hNoDef] at hDef; cases hDef

/-! ## 3. Shared Header Compatibility & Forest / Re-Split DAG Composition -/

/-- Exact compatibility of a shard's `L0C1` header + output `P_final` slice against the root
skeleton `rootCws` / `rootWb`. -/
@[expose] def L0C1ShardMatchesRoot (p poolM : Nat)
    (rootCws shardCws : List (BitVec 64)) (rootWb shardWb : List UInt8) : Prop :=
  shardCws.getD 2 0#64 = rootCws.getD 2 0#64 ∧
  l0c1CoreFlags (shardCws.getD 3 0#64) = l0c1CoreFlags (rootCws.getD 3 0#64) ∧
  shardCws.getD 4 0#64 = rootCws.getD 4 0#64 ∧
  shardCws.getD 5 0#64 = rootCws.getD 5 0#64 ∧
  (∀ j : Fin p, shardCws.getD (l0c1HdrWords + j.val) 0#64 =
    rootCws.getD (l0c1HdrWords + j.val) 0#64) ∧
  (l0c1HasCompDist (rootCws.getD 3 0#64) = true →
    ∀ j : Fin p, shardCws.getD (l0c1HdrWords + p + j.val) 0#64 =
      rootCws.getD (l0c1HdrWords + p + j.val) 0#64) ∧
  (shardWb.drop bwenOutHdrBytes).take (8 * poolM) =
    (rootWb.drop bwenOutHdrBytes).take (8 * poolM) ∧
  (shardWb.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * p)) =
    (rootWb.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * p)) ∧
  (shardWb.drop 48).take 8 = (rootWb.drop 48).take 8

private theorem and_or_right_pb (a b c : BitVec 64) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  rw [BitVec.and_comm, BitVec.and_or_distrib_left, BitVec.and_comm c a, BitVec.and_comm c b]

private theorem bv16_getLsbD_ge (d : BitVec 16) {i : Nat} (hge : 16 ≤ i) :
    d.getLsbD i = false := by
  have heq : BitVec.ofNat 16 d.toNat = d := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← heq, BitVec.getLsbD_ofNat]
  have hlt : d.toNat < 2 ^ i :=
    Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by decide) hge)
  simp [Nat.testBit_lt_two_pow hlt]

private theorem zext16_shl16_and_eq_zero (d : BitVec 16) {m : BitVec 64}
    (hm : ((m >>> 16) &&& 0xFFFF#64) = 0#64) :
    (BitVec.setWidth 64 d <<< 16) &&& m = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero]
  by_cases h16 : i < 16
  · simp [h16]
  · by_cases h32 : i < 32
    · have hbit := congrArg (fun v : BitVec 64 => v.getLsbD (i - 16)) hm
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at hbit
      have hmask : (0xFFFF#64 : BitVec 64).getLsbD (i - 16) = true :=
        (by decide : ∀ k : Fin 16, (0xFFFF#64 : BitVec 64).getLsbD k.val = true) ⟨i - 16, by omega⟩
      have hsum : 16 + (i - 16) = i := by omega
      rw [hsum, hmask, Bool.and_true] at hbit
      simp [hbit]
    · have hge : 16 ≤ i - 16 := by omega
      simp [h16, bv16_getLsbD_ge d hge]

private theorem l0c1MaxDepth_low16_or (x : BitVec 64) (d : BitVec 16)
    (hx : x &&& 0xFFFF#64 = x) :
    l0c1MaxDepth (x ||| (BitVec.setWidth 64 d <<< 16)) = d.toNat := by
  unfold l0c1MaxDepth
  have heq : (((x ||| (BitVec.setWidth 64 d <<< 16)) >>> 16) &&& 65535#64) =
      BitVec.setWidth 64 d := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h16 : i < 16
    · have hlt : 16 + i < 64 := by omega
      have hge : ¬(16 + i < 16) := by omega
      have hsub : 16 + i - 16 = i := by omega
      have hx0 : x.getLsbD (16 + i) = false := by
        have h := congrArg (fun v : BitVec 64 => v.getLsbD (16 + i)) hx
        simp only [BitVec.getLsbD_and] at h
        have hm : (0xFFFF#64 : BitVec 64).getLsbD (16 + i) = false := by
          rw [BitVec.getLsbD_ofNat]
          have h2 : 0xFFFF < 2 ^ (16 + i) :=
            Nat.lt_of_lt_of_le (by decide : 0xFFFF < 2 ^ 16)
              (Nat.pow_le_pow_right (by decide) (by omega))
          simp [Nat.testBit_lt_two_pow h2]
        rw [hm, Bool.and_false] at h; exact h.symm
      have hmask : (65535#64 : BitVec 64).getLsbD i = true :=
        (by decide : ∀ k : Fin 16, (65535#64 : BitVec 64).getLsbD k.val = true) ⟨i, h16⟩
      rw [hx0]
      simp [hlt, hge, hsub, h16, hmask]
    · have hmask : (65535#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        have h2 : 65535 < 2 ^ i :=
          Nat.lt_of_lt_of_le (by decide : 65535 < 2 ^ 16)
            (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow h2]
      have hge : 16 ≤ i := by omega
      simp [hmask, bv16_getLsbD_ge d hge]
  rw [heq, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans d.isLt (by decide))

private theorem l0c1CoreFlags_and_mask_zero (coreFlags : BitVec 64) {m : BitVec 64}
    (hm : (0xFF07#64 &&& m) = 0#64) :
    l0c1CoreFlags coreFlags &&& m = 0#64 := by
  unfold l0c1CoreFlags; rw [BitVec.and_assoc, hm, BitVec.and_zero]

/-- **Mixed-Strategy Parallel Shard Compatibility (`<= std3`):**
A root flags word without `NODE_PSD` (`DEPTH_PSD`, bit 6) and a worker flags word with `NODE_PSD`
enabled — with arbitrary differing bit-3 (`l0c1FlagObbt`) and `maxDepth` (bits 16..31) settings —
have identical `l0c1CoreFlags` (`0xFF07#64`), are reserved-bit-clean, and directly satisfy the
flags clause of `L0C1ShardMatchesRoot`. -/
theorem l0c1CoreFlags_mixed_depth_psd_compat
    (coreFlags : BitVec 64) (rootBit3 workerBit3 : Bool)
    (rootMaxD workerMaxD : BitVec 16) :
    let rootFlags : BitVec 64 :=
      l0c1CoreFlags coreFlags |||
      (if rootBit3 then l0c1FlagObbt else 0#64) |||
      l0c1FlagShardDefer |||
      (BitVec.setWidth 64 rootMaxD <<< 16)
    let workerFlags : BitVec 64 :=
      l0c1CoreFlags coreFlags |||
      (if workerBit3 then l0c1FlagObbt else 0#64) |||
      l0c1FlagShardInit |||
      l0c1FlagNodePsd |||
      (BitVec.setWidth 64 workerMaxD <<< 16)
    l0c1HasNodePsd rootFlags = false ∧
    l0c1HasNodePsd workerFlags = true ∧
    l0c1HasShardInit rootFlags = false ∧
    l0c1HasShardDefer rootFlags = true ∧
    l0c1HasShardInit workerFlags = true ∧
    l0c1HasShardDefer workerFlags = false ∧
    l0c1HasObbt rootFlags = rootBit3 ∧
    l0c1HasObbt workerFlags = workerBit3 ∧
    l0c1MaxDepth rootFlags = rootMaxD.toNat ∧
    l0c1MaxDepth workerFlags = workerMaxD.toNat ∧
    (rootFlags &&& 0xFFFFFFFF00000080#64) = 0#64 ∧
    (workerFlags &&& 0xFFFFFFFF00000080#64) = 0#64 ∧
    l0c1CoreFlags workerFlags = l0c1CoreFlags rootFlags ∧
    (∀ (p poolM : Nat) (rootCws shardCws : List (BitVec 64)) (rootWb shardWb : List UInt8),
      rootCws.getD 3 0#64 = rootFlags → shardCws.getD 3 0#64 = workerFlags →
      shardCws.getD 2 0#64 = rootCws.getD 2 0#64 →
      shardCws.getD 4 0#64 = rootCws.getD 4 0#64 →
      shardCws.getD 5 0#64 = rootCws.getD 5 0#64 →
      (∀ j : Fin p, shardCws.getD (l0c1HdrWords + j.val) 0#64 =
        rootCws.getD (l0c1HdrWords + j.val) 0#64) →
      (l0c1HasCompDist rootFlags = true →
        ∀ j : Fin p, shardCws.getD (l0c1HdrWords + p + j.val) 0#64 =
          rootCws.getD (l0c1HdrWords + p + j.val) 0#64) →
      (shardWb.drop bwenOutHdrBytes).take (8 * poolM) =
        (rootWb.drop bwenOutHdrBytes).take (8 * poolM) →
      (shardWb.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * p)) =
        (rootWb.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * p)) →
      (shardWb.drop 48).take 8 = (rootWb.drop 48).take 8 →
      L0C1ShardMatchesRoot p poolM rootCws shardCws rootWb shardWb) := by
  intro rootFlags workerFlags
  have hCoreIdem : l0c1CoreFlags coreFlags &&& 0xFF07#64 = l0c1CoreFlags coreFlags := by
    unfold l0c1CoreFlags; rw [BitVec.and_assoc]; rfl
  have hCoreLo16 : l0c1CoreFlags coreFlags &&& 0xFFFF#64 = l0c1CoreFlags coreFlags := by
    unfold l0c1CoreFlags; rw [BitVec.and_assoc]; rfl
  have hB3And : ∀ (b : Bool) (m : BitVec 64),
      (8#64 &&& m) = 0#64 → (if b then l0c1FlagObbt else 0#64) &&& m = 0#64 := fun b m hm => by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and]
    · simp only [↓reduceIte, l0c1FlagObbt, hm]
  have hRootCore : l0c1CoreFlags rootFlags = l0c1CoreFlags coreFlags := by
    change rootFlags &&& 0xFF07#64 = l0c1CoreFlags coreFlags
    dsimp only [rootFlags]
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb, hCoreIdem,
      hB3And rootBit3 0xFF07#64 (by decide),
      zext16_shl16_and_eq_zero rootMaxD (by decide)]
    have h16 : l0c1FlagShardDefer &&& 0xFF07#64 = 0#64 := by decide
    rw [h16, BitVec.or_zero, BitVec.or_zero, BitVec.or_zero]
  have hWorkCore : l0c1CoreFlags workerFlags = l0c1CoreFlags coreFlags := by
    change workerFlags &&& 0xFF07#64 = l0c1CoreFlags coreFlags
    dsimp only [workerFlags]
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb, and_or_right_pb, hCoreIdem,
      hB3And workerBit3 0xFF07#64 (by decide),
      zext16_shl16_and_eq_zero workerMaxD (by decide)]
    have h32 : l0c1FlagShardInit &&& 0xFF07#64 = 0#64 := by decide
    have h64 : l0c1FlagNodePsd &&& 0xFF07#64 = 0#64 := by decide
    rw [h32, h64, BitVec.or_zero, BitVec.or_zero, BitVec.or_zero, BitVec.or_zero]
  have hCoreEq : l0c1CoreFlags workerFlags = l0c1CoreFlags rootFlags :=
    hWorkCore.trans hRootCore.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCoreEq, ?_⟩
  · dsimp only [rootFlags]; unfold l0c1HasNodePsd
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb,
      l0c1CoreFlags_and_mask_zero coreFlags (by decide),
      hB3And rootBit3 l0c1FlagNodePsd (by decide),
      zext16_shl16_and_eq_zero rootMaxD (by decide)]
    decide
  · dsimp only [workerFlags]; unfold l0c1HasNodePsd
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb, and_or_right_pb,
      l0c1CoreFlags_and_mask_zero coreFlags (by decide),
      hB3And workerBit3 l0c1FlagNodePsd (by decide),
      zext16_shl16_and_eq_zero workerMaxD (by decide)]
    decide
  · dsimp only [rootFlags]; unfold l0c1HasShardInit
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb,
      l0c1CoreFlags_and_mask_zero coreFlags (by decide),
      hB3And rootBit3 l0c1FlagShardInit (by decide),
      zext16_shl16_and_eq_zero rootMaxD (by decide)]
    decide
  · dsimp only [rootFlags]; unfold l0c1HasShardDefer
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb,
      l0c1CoreFlags_and_mask_zero coreFlags (by decide),
      hB3And rootBit3 l0c1FlagShardDefer (by decide),
      zext16_shl16_and_eq_zero rootMaxD (by decide)]
    decide
  · dsimp only [workerFlags]; unfold l0c1HasShardInit
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb, and_or_right_pb,
      l0c1CoreFlags_and_mask_zero coreFlags (by decide),
      hB3And workerBit3 l0c1FlagShardInit (by decide),
      zext16_shl16_and_eq_zero workerMaxD (by decide)]
    decide
  · dsimp only [workerFlags]; unfold l0c1HasShardDefer
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb, and_or_right_pb,
      l0c1CoreFlags_and_mask_zero coreFlags (by decide),
      hB3And workerBit3 l0c1FlagShardDefer (by decide),
      zext16_shl16_and_eq_zero workerMaxD (by decide)]
    decide
  · dsimp only [rootFlags]; unfold l0c1HasObbt
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb,
      l0c1CoreFlags_and_mask_zero coreFlags (by decide),
      zext16_shl16_and_eq_zero rootMaxD (by decide)]
    cases rootBit3 <;> decide
  · dsimp only [workerFlags]; unfold l0c1HasObbt
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb, and_or_right_pb,
      l0c1CoreFlags_and_mask_zero coreFlags (by decide),
      zext16_shl16_and_eq_zero workerMaxD (by decide)]
    cases workerBit3 <;> decide
  · dsimp only [rootFlags]
    refine l0c1MaxDepth_low16_or _ rootMaxD ?_
    rw [and_or_right_pb, and_or_right_pb, hCoreLo16]
    have h16 : l0c1FlagShardDefer &&& 0xFFFF#64 = l0c1FlagShardDefer := by decide
    have h8 : (if rootBit3 then l0c1FlagObbt else 0#64) &&& 0xFFFF#64 =
        (if rootBit3 then l0c1FlagObbt else 0#64) := by cases rootBit3 <;> decide
    rw [h8, h16]
  · dsimp only [workerFlags]
    refine l0c1MaxDepth_low16_or _ workerMaxD ?_
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb, hCoreLo16]
    have h32 : l0c1FlagShardInit &&& 0xFFFF#64 = l0c1FlagShardInit := by decide
    have h64 : l0c1FlagNodePsd &&& 0xFFFF#64 = l0c1FlagNodePsd := by decide
    have h8 : (if workerBit3 then l0c1FlagObbt else 0#64) &&& 0xFFFF#64 =
        (if workerBit3 then l0c1FlagObbt else 0#64) := by cases workerBit3 <;> decide
    rw [h8, h32, h64]
  · dsimp only [rootFlags]
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb,
      l0c1CoreFlags_and_mask_zero coreFlags (by decide),
      hB3And rootBit3 0xFFFFFFFF00000080#64 (by decide),
      zext16_shl16_and_eq_zero rootMaxD (by decide)]
    decide
  · dsimp only [workerFlags]
    rw [and_or_right_pb, and_or_right_pb, and_or_right_pb, and_or_right_pb,
      l0c1CoreFlags_and_mask_zero coreFlags (by decide),
      hB3And workerBit3 0xFFFFFFFF00000080#64 (by decide),
      zext16_shl16_and_eq_zero workerMaxD (by decide)]
    decide
  · intro p poolM rootCws shardCws rootWb shardWb hr3 hs3 h2 h4 h5 hlam hcd hpHi hpBeta hlen
    exact ⟨h2, by rw [hs3, hr3]; exact hCoreEq, h4, h5, hlam,
      fun h => hcd (by rwa [← hr3]), hpHi, hpBeta, hlen⟩

private theorem bytes64_append_pb (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys :=
  List.flatMap_append

private theorem l0c1_poolLen_eq_of_hdr6_bytes {ows1 ows2 : List (BitVec 64)}
    {wb1 wb2 : List UInt8} {len1 len2 poolM : Nat}
    (h1B : bytes64 ows1 = wb1.take bwenOutHdrBytes)
    (h2B : bytes64 ows2 = wb2.take bwenOutHdrBytes)
    (h1L : ows1.length = 8) (h2L : ows2.length = 8)
    (h16 : ows1.getD 6 0#64 = BitVec.ofNat 64 len1)
    (h26 : ows2.getD 6 0#64 = BitVec.ofNat 64 len2)
    (h1M : len1 ≤ poolM) (h2M : len2 ≤ poolM) (hMM : poolM ≤ l0c1MaxM)
    (hSlice : (wb1.drop 48).take 8 = (wb2.drop 48).take 8) :
    len1 = len2 := by
  have hDropTake : ∀ (ows : List (BitVec 64)) (wb : List UInt8),
      ows.length = 8 → bytes64 ows = wb.take bwenOutHdrBytes →
      bytes64 [ows.getD 6 0#64] = (wb.drop 48).take 8 := by
    intro ows wb hL hB
    have hsp := List.take_append_drop 6 ows
    have h6 : (ows.drop 6).take 1 = [ows.getD 6 0#64] := by
      cases h : ows.drop 6 with
      | nil => have := congrArg List.length h; simp [hL] at this
      | cons x xs =>
        have hx : ows.getD 6 0#64 = x := by
          rw [List.getD_eq_getElem?_getD]
          have hd := List.getElem?_drop (xs := ows) (i := 6) (j := 0)
          rw [Nat.add_zero, h] at hd; rw [← hd]; rfl
        rw [List.take_succ_cons, List.take_zero, hx]
    have hlen6 : (bytes64 (ows.take 6)).length = 48 := by
      rw [bytes64_length_eq, List.length_take, hL]; rfl
    have hlen1 : (bytes64 ((ows.drop 6).take 1)).length = 8 := by
      rw [h6, bytes64_length_eq]; rfl
    have hcat : bytes64 ows = bytes64 (ows.take 6) ++
        bytes64 ((ows.drop 6).take 1) ++ bytes64 ((ows.drop 6).drop 1) := by
      rw [← bytes64_append_pb, ← bytes64_append_pb, List.append_assoc, List.take_append_drop, hsp]
    have hdt : (wb.drop 48).take 8 = ((wb.take bwenOutHdrBytes).drop 48).take 8 := by
      rw [List.drop_take, List.take_take]; unfold bwenOutHdrBytes; simp
    rw [hdt, ← hB, hcat, List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), h6]
  have hB1 := hDropTake ows1 wb1 h1L h1B
  have hB2 := hDropTake ows2 wb2 h2L h2B
  have hEqL := bytes64_inj_pb (hB1.trans (hSlice.trans hB2.symm))
  have hEqW : ows1.getD 6 0#64 = ows2.getD 6 0#64 := by simpa using hEqL
  rw [h16, h26] at hEqW
  have hNat := congrArg BitVec.toNat hEqW
  unfold l0c1MaxM at hMM
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show len1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show len2 < 2 ^ 64 by omega)] at hNat
  exact hNat

private theorem l0c1_parSpec_eq_of_match {P : UnifiedProb} {poolM : Nat}
    {rootCws shardCws : List (BitVec 64)} {rootWb shardWb : List UInt8}
    (hMatch : L0C1ShardMatchesRoot P.p poolM rootCws shardCws rootWb shardWb) :
    let rf := rootCws.getD 3 0#64
    let sf := shardCws.getD 3 0#64
    l0c1ToParSpec P (fun j => f64ValRat (shardCws.getD (l0c1HdrWords + j.val) 0#64)) sf
      (shardCws.getD 4 0#64).toNat (f64ValRat (shardCws.getD 5 0#64))
      (fun j => if l0c1HasCompDist sf then
        (shardCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0) =
    l0c1ToParSpec P (fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64)) rf
      (rootCws.getD 4 0#64).toNat (f64ValRat (rootCws.getD 5 0#64))
      (fun j => if l0c1HasCompDist rf then
        (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0) := by
  obtain ⟨_, hCore, hK, hDm, hLam, hComp, _, _, _⟩ := hMatch
  obtain ⟨hEx, hCd, hMe, _⟩ := l0c1CoreFlags_eq_fields hCore
  unfold l0c1ToParSpec l0c1CardMode
  congr 1
  · funext j; rw [hLam j]
  · rw [hEx, hK]
  · rw [hCd]; funext j
    by_cases hc : l0c1HasCompDist (rootCws.getD 3 0#64) = true
    · simp only [hc, ↓reduceIte, hComp hc j]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
  · rw [hDm]

/-- **2-Level Frontier-Forest Composition Theorem (`<= std3`, `ℚ^p` AND `[ArchimedeanField R]`):**
Given a verified Stage-2 root skeleton witness `T_root` (`SHARD_INIT = false`, `SHARD_DEFER = true`)
and one verified Stage-2 leaf shard witness `T_s` (`SHARD_INIT = true`, `SHARD_DEFER = false`) for
every deferred frontier node `nd ∈ l0c1DeferredNodes P.n P.p rootCws`, sharing identical problem
bytes `pb`, header config, and `P_final` output bytes, `P_final` is globally Top-`M` Rashomon
optimal over `ℚ^p` AND over EVERY `[ArchimedeanField R]` (`ℝ^p`) with ZERO concurrency axioms! -/
theorem l0c1_frontier_forest_witness_sound {pb rootCb rootWb : List UInt8}
    {pws rootCws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpB : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P)
    (hRootB : bytes64 rootCws = rootCb)
    (hpoolM : poolM = l0c1PoolM (rootCws.getD 3 0#64))
    (hRootNoInit : l0c1HasShardInit (rootCws.getD 3 0#64) = false)
    (hRootDef : l0c1HasShardDefer (rootCws.getD 3 0#64) = true)
    (hRootW : BwenL0CardCheckerBytesWitness pb rootCb rootWb)
    (shardCws : Fin (l0c1DeferredNodes P.n P.p rootCws).length → List (BitVec 64))
    (shardCb shardWb : Fin (l0c1DeferredNodes P.n P.p rootCws).length → List UInt8)
    (hShB : ∀ s, bytes64 (shardCws s) = shardCb s)
    (hShInit : ∀ s, l0c1HasShardInit ((shardCws s).getD 3 0#64) = true)
    (hShNoDef : ∀ s, l0c1HasShardDefer ((shardCws s).getD 3 0#64) = false)
    (hShNode : ∀ s, l0c1InitNode P.p ((shardCws s).getD 3 0#64) (shardCws s) =
      (l0c1DeferredNodes P.n P.p rootCws)[s.val])
    (hShMatch : ∀ s, L0C1ShardMatchesRoot P.p poolM rootCws (shardCws s) rootWb (shardWb s))
    (hShW : ∀ s, BwenL0CardCheckerBytesWitness pb (shardCb s) (shardWb s)) :
    ∃ (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      bytes64 ows = rootWb.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (rootWb.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (rootWb.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let tolBit := rootCws.getD 2 0#64
      let flagsBit := rootCws.getD 3 0#64
      let kBit := rootCws.getD 4 0#64
      let dminBit := rootCws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      ParTopMRashomonOpt P cfg poolM pool (f64ValRat tolBit) ∧
      (∀ {R : Type u} [ArchimedeanField R],
        ParTopMRashomonOptR (R := R) P cfg poolM pool (f64ValRat tolBit)) := by
  have hMM : poolM ≤ l0c1MaxM := by
    rcases hRootW with ⟨_, cws', _, _, _, _, flags', _, _, _, _, _, poolM', _, _, hcB', _, _, _,
      _, _, hFlW, _, _, _, _, _, _, _, hM', _, hMM', _⟩
    have hcEq := bytes64_inj_pb (hcB'.trans hRootB.symm)
    subst hcEq; rw [hpoolM, hFlW, ← hM']; exact hMM'
  obtain ⟨ows, pHiWs, pBetaWs, poolLen, hows, hpHi, hpBeta, howL, how0, how4, how6, how7, hpHiL,
    hpBetaL, hpl1, hplM, hPFin, hValP, hδNN, hFront⟩ :=
    l0c1_witness_root_frontier_inv hpB hdecP hRootB hpoolM hRootNoInit hRootW
  simp only [hRootDef, ↓reduceIte] at hFront
  have hWorkers : ∀ (s : Nat) (hs : s < ((l0c1DeferredNodes P.n P.p rootCws).map
      l0c1NodeToPar).length),
      L0TopMSubtreeClosed P
        (l0c1ToParSpec P (fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64))
          (rootCws.getD 3 0#64) (rootCws.getD 4 0#64).toNat (f64ValRat (rootCws.getD 5 0#64))
          (fun j => if l0c1HasCompDist (rootCws.getD 3 0#64) then
            (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0))
        poolM (decodePool P.p pHiWs pBetaWs poolLen) (f64ValRat (rootCws.getD 2 0#64))
        (((l0c1DeferredNodes P.n P.p rootCws).map l0c1NodeToPar)[s]'hs) := by
    intro s hs
    have hs' : s < (l0c1DeferredNodes P.n P.p rootCws).length := by simpa [List.length_map] using hs
    let si : Fin (l0c1DeferredNodes P.n P.p rootCws).length := ⟨s, hs'⟩
    have hMSh : poolM = l0c1PoolM ((shardCws si).getD 3 0#64) :=
      hpoolM.trans (l0c1CoreFlags_eq_fields (hShMatch si).2.1).2.2.2.symm
    obtain ⟨owsS, pHiS, pBetaS, lenS, howsS, hpHiS, hpBetaS, howSL, _, howS6, _, _, _, _,
      hplSM, hClosedS⟩ :=
      l0c1_witness_leaf_subtree_closed hpB hdecP (hShB si) hMSh (hShInit si) (hShNoDef si) (hShW si)
    have hpHiEq : pHiS = pHiWs :=
      bytes64_inj_pb (hpHiS.trans ((hShMatch si).2.2.2.2.2.2.1.trans hpHi.symm))
    have hpBetaEq : pBetaS = pBetaWs :=
      bytes64_inj_pb (hpBetaS.trans ((hShMatch si).2.2.2.2.2.2.2.1.trans hpBeta.symm))
    have hLenEq : lenS = poolLen :=
      l0c1_poolLen_eq_of_hdr6_bytes howsS hows howSL howL howS6 how6 hplSM hplM hMM
        (hShMatch si).2.2.2.2.2.2.2.2
    have hCfgEq := l0c1_parSpec_eq_of_match (P := P) (hShMatch si)
    dsimp only at hClosedS hCfgEq
    rw [hpHiEq, hpBetaEq, hLenEq, (hShMatch si).1, hCfgEq, hShNode si] at hClosedS
    simpa [List.getElem_map, si] using hClosedS
  have hOptQ := l0_topm_frontier_union_sound hFront hWorkers
  exact ⟨ows, pHiWs, pBetaWs, poolLen, hows, hpHi, hpBeta, howL, how0, how4, how6, how7, hpHiL,
    hpBetaL, hpl1, hplM, hPFin, hOptQ,
    fun {_R} _ => l0_topm_frontier_union_sound_R hValP hδNN hFront hWorkers⟩

/-- **Arbitrary-Depth Straggler Re-Split DAG Composition Theorem (`<= std3`, `ℚ^p` & `ℝ^p`):**
Handles recursive straggler re-splitting (`T_s` with BOTH `SHARD_INIT` and `SHARD_DEFER`) indexed
by a strict topological rank `rank : Fin N → Nat` via `l0_topm_resplit_dag_sound`! -/
theorem l0c1_resplit_dag_witness_sound {N : Nat} {pb rootCb rootWb : List UInt8}
    {pws rootCws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpB : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P)
    (hRootB : bytes64 rootCws = rootCb)
    (hpoolM : poolM = l0c1PoolM (rootCws.getD 3 0#64))
    (hRootNoInit : l0c1HasShardInit (rootCws.getD 3 0#64) = false)
    (hRootDef : l0c1HasShardDefer (rootCws.getD 3 0#64) = true)
    (hRootW : BwenL0CardCheckerBytesWitness pb rootCb rootWb)
    (shardCws : Fin N → List (BitVec 64)) (shardCb shardWb : Fin N → List UInt8)
    (rank : Fin N → Nat)
    (hShB : ∀ i, bytes64 (shardCws i) = shardCb i)
    (hShInit : ∀ i, l0c1HasShardInit ((shardCws i).getD 3 0#64) = true)
    (hShMatch : ∀ i, L0C1ShardMatchesRoot P.p poolM rootCws (shardCws i) rootWb (shardWb i))
    (hShW : ∀ i, BwenL0CardCheckerBytesWitness pb (shardCb i) (shardWb i))
    (hRootCov : ∀ nd ∈ l0c1DeferredNodes P.n P.p rootCws,
      ∃ i : Fin N, l0c1InitNode P.p ((shardCws i).getD 3 0#64) (shardCws i) = nd)
    (hDagEdges : ∀ i : Fin N, l0c1HasShardDefer ((shardCws i).getD 3 0#64) = true →
      ∀ nd ∈ l0c1DeferredNodes P.n P.p (shardCws i),
        ∃ j : Fin N, rank j < rank i ∧
          l0c1InitNode P.p ((shardCws j).getD 3 0#64) (shardCws j) = nd) :
    ∃ (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      bytes64 ows = rootWb.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (rootWb.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (rootWb.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let tolBit := rootCws.getD 2 0#64
      let flagsBit := rootCws.getD 3 0#64
      let kBit := rootCws.getD 4 0#64
      let dminBit := rootCws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      ParTopMRashomonOpt P cfg poolM pool (f64ValRat tolBit) ∧
      (∀ {R : Type u} [ArchimedeanField R],
        ParTopMRashomonOptR (R := R) P cfg poolM pool (f64ValRat tolBit)) := by
  have hMM : poolM ≤ l0c1MaxM := by
    rcases hRootW with ⟨_, cws', _, _, _, _, flags', _, _, _, _, _, poolM', _, _, hcB', _, _, _,
      _, _, hFlW, _, _, _, _, _, _, _, hM', _, hMM', _⟩
    have hcEq := bytes64_inj_pb (hcB'.trans hRootB.symm)
    subst hcEq; rw [hpoolM, hFlW, ← hM']; exact hMM'
  obtain ⟨ows, pHiWs, pBetaWs, poolLen, hows, hpHi, hpBeta, howL, how0, how4, how6, how7, hpHiL,
    hpBetaL, hpl1, hplM, hPFin, hValP, hδNN, hFront⟩ :=
    l0c1_witness_root_frontier_inv hpB hdecP hRootB hpoolM hRootNoInit hRootW
  simp only [hRootDef, ↓reduceIte] at hFront
  let dagNode : Fin N → ParFrontierNode P.p := fun i =>
    l0c1NodeToPar (l0c1InitNode P.p ((shardCws i).getD 3 0#64) (shardCws i))
  let cfg := l0c1ToParSpec P (fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64))
    (rootCws.getD 3 0#64) (rootCws.getD 4 0#64).toNat (f64ValRat (rootCws.getD 5 0#64))
    (fun j => if l0c1HasCompDist (rootCws.getD 3 0#64) then
      (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0)
  let pool := decodePool P.p pHiWs pBetaWs poolLen
  have hDagStep : ∀ i : Fin N, ∀ β : RVec P.p, ParL0Feas P cfg β → (dagNode i).Sat β →
      ParTopMCovered P cfg poolM pool (f64ValRat (rootCws.getD 2 0#64)) β ∨
      ∃ j : Fin N, rank j < rank i ∧ (dagNode j).Sat β := by
    intro i β hβ hSat
    have hMSh : poolM = l0c1PoolM ((shardCws i).getD 3 0#64) :=
      hpoolM.trans (l0c1CoreFlags_eq_fields (hShMatch i).2.1).2.2.2.symm
    obtain ⟨owsS, pHiS, pBetaS, lenS, howsS, hpHiS, hpBetaS, howSL, _, howS6, _, _, _, _,
      hplSM, hStep⟩ :=
      l0c1_witness_shard_step hpB hdecP (hShB i) hMSh (hShInit i) (hShW i)
    have hpHiEq : pHiS = pHiWs :=
      bytes64_inj_pb (hpHiS.trans ((hShMatch i).2.2.2.2.2.2.1.trans hpHi.symm))
    have hpBetaEq : pBetaS = pBetaWs :=
      bytes64_inj_pb (hpBetaS.trans ((hShMatch i).2.2.2.2.2.2.2.1.trans hpBeta.symm))
    have hLenEq : lenS = poolLen :=
      l0c1_poolLen_eq_of_hdr6_bytes howsS hows howSL howL howS6 how6 hplSM hplM hMM
        (hShMatch i).2.2.2.2.2.2.2.2
    have hCfgEq := l0c1_parSpec_eq_of_match (P := P) (hShMatch i)
    dsimp only at hStep hCfgEq
    rw [hpHiEq, hpBetaEq, hLenEq, (hShMatch i).1, hCfgEq] at hStep
    rcases hStep β hβ hSat with hCov | ⟨hDefI, nd, hMem, hNdSat⟩
    · exact Or.inl hCov
    · obtain ⟨j, hRankLt, hInitJ⟩ := hDagEdges i hDefI nd hMem
      exact Or.inr ⟨j, hRankLt, by dsimp only [dagNode]; rw [hInitJ]; exact hNdSat⟩
  have hFrontAll : L0TopMFrontierInv P cfg poolM pool (f64ValRat (rootCws.getD 2 0#64))
      ((List.finRange N).map dagNode) := by
    refine ⟨hFront.1, fun β hβ => ?_⟩
    rcases hFront.2 β hβ with hCov | ⟨⟨s, hs⟩, hSat⟩
    · exact Or.inl hCov
    · have hs' : s < (l0c1DeferredNodes P.n P.p rootCws).length := by
        simpa [List.length_map] using hs
      obtain ⟨i, hInitI⟩ := hRootCov ((l0c1DeferredNodes P.n P.p rootCws)[s]'hs')
        (List.getElem_mem hs')
      refine Or.inr ⟨⟨i.val, by simp⟩, ?_⟩
      have hfi : ((List.finRange N).map dagNode)[i.val]'(by simp) = dagNode i := by simp
      rw [hfi]; dsimp only [dagNode]; rw [hInitI]; simpa [List.getElem_map] using hSat
  have hOptQ := l0_topm_resplit_dag_sound dagNode rank hDagStep hFrontAll
  exact ⟨ows, pHiWs, pBetaWs, poolLen, hows, hpHi, hpBeta, howL, how0, how4, how6, how7, hpHiL,
    hpBetaL, hpl1, hplM, hPFin, hOptQ,
    fun {_R} _ => l0_topm_frontier_union_sound_R hValP hδNN hFrontAll
      (fun s hs => by
        have hs' : s < N := by simpa [List.length_map] using hs
        have hEq : ((List.finRange N).map dagNode)[s]'hs = dagNode ⟨s, hs'⟩ := by simp
        rw [hEq]
        intro β hβ hSat
        -- Close `dagNode ⟨s, hs'⟩` directly from `hOptQ`!
        by_cases hIn : ∃ a < pool.len, suppEq β (pool.beta a)
        · obtain ⟨a, ha, hsq⟩ := hIn
          exact Or.inl ⟨a, ha, hsq, (hOptQ.2.2.1 a ha β hβ hsq).1⟩
        · have hNot : ∀ a < pool.len, ¬ suppEq β (pool.beta a) := fun a ha hsq =>
            hIn ⟨a, ha, hsq⟩
          have h2 := hOptQ.2.1 β hβ hNot
          exact Or.inr ⟨h2.1, h2.2.1, h2.2.2.1⟩)⟩

end

#assert_std3 l0c1_flags_mask_unsharded
#assert_std3 l0c1CoreFlags_eq_fields
#assert_std3 l0c1CoreFlags_mixed_depth_psd_compat
#assert_std3 l0c1NodeToPar_sat_iff
#assert_std3 l0c1ToParSpec_feas_iff
#assert_std3 l0c1ToParSpec_obj_eq
#assert_std3 l0c1ToParSpec_validProb
#assert_std3 l0c1ToParSpec_poolValid_iff
#assert_std3 l0c1ToParSpec_covered_iff
#assert_std3 l0c1_witness_root_frontier_inv
#assert_std3 l0c1_witness_shard_step
#assert_std3 l0c1_witness_leaf_subtree_closed
#assert_std3 l0c1_frontier_forest_witness_sound
#assert_std3 l0c1_resplit_dag_witness_sound

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ParBridge
