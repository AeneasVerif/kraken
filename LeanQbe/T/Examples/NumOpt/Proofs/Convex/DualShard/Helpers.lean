/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.Helpers`: Framing, Validation & `WireShard` Composition (`<= std3`)

Shared zero-duplication pure & separation-logic helpers for all `Proofs/Convex/DualShard/*` leaves:
1. **1-Pass `ValidatedProb` Reconstruction**: `validatedProb_of_meta_and_cols` assembles a full
   `UnifiedProb` + `ValidatedProb ps pb P` from `ValidatedMeta ps pb` plus per-column
   `ValidatedColMeta` and `ValidatedColX` (certified for free by `iv_dot4_and_norm_f64`), plus
   `validatedProb_of_same_layout` for address-independent cross-shard composition.
2. **Cauchy-Schwarz Dot Enclosure Bridge**: `ds_cs_dot_enclose` connecting `DualCtxSound` +
   `iv_dot4_and_norm_f64` / `iv_dot_and_norm_f64` + `bwen_ds_enclose_col` to `dot a θ ∈ [v_lo,v_hi]`
   and `normSq a ≤ cn^2` via `Float64ModelBridge3.iv_dot_norm_fma_enclosure`.
3. **`BwenDsOutMem` & Fixed 400-Byte Work-Buffer Framing**: `bwenDsOutMem_split_tmp`,
   `bwenDsOutOfList_toWords`, `work_ds_fixed_split`, `work_ds_fixed_join`, and 4-column `X` slicing.
4. **Master Multi-Core `WireShard` Composition Theorem (`compose_workers_and_reduce`)**: composes
   `T` independent `BwenDsWorkerWitness`es and one `BwenDsReduceWitness` into `decodeProbWords` +
   `BwenProbOptCertified` (both column-shard `ng = 0` and group-shard modes) via
   `WireShard.unified_weak_duality_of_shards_tol`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

public section

/-! ## 1. 1-Pass `ValidatedProb` Reconstruction & Layout Transfer -/

theorem psEffNg_eq_of_val {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) : psEffNg ps = P.effNg := by
  unfold psEffNg UnifiedProb.effNg
  rw [hVal.2.2.1]

theorem psGrpStart_eq_of_val {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (g : Fin P.effNg) :
    psGrpStart ps pb g.val = P.g0 g := by
  unfold psGrpStart UnifiedProb.g0
  have hng := hVal.2.2.1
  by_cases h0 : P.ng = 0
  · have hps0 : (ps.nGroups.toNat == 0) = true := by simp [hng, h0]
    simp only [hps0, ↓reduceIte]
    have hg0 : g.val = 0 := by
      have := g.isLt; unfold UnifiedProb.effNg at this; simp [h0] at this; omega
    have hfin : g.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [hg0])
    rw [hfin, P.hgPtr0]
  · have hpsF : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (by omega)
    simp only [hpsF, Bool.false_eq_true, ↓reduceIte]
    exact (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)).1 g.castSucc

theorem psGrpEnd_eq_of_val {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (g : Fin P.effNg) :
    psGrpEnd ps pb g.val = P.g1 g := by
  unfold psGrpEnd UnifiedProb.g1
  have hng := hVal.2.2.1
  have hp := hVal.2.1
  by_cases h0 : P.ng = 0
  · have hps0 : (ps.nGroups.toNat == 0) = true := by simp [hng, h0]
    simp only [hps0, ↓reduceIte, hp]
    have hg0 : g.val = 0 := by
      have := g.isLt; unfold UnifiedProb.effNg at this; simp [h0] at this; omega
    have hfin : g.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg; simp [h0, hg0]
    rw [hfin, P.hgPtrLast]
  · have hpsF : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (by omega)
    simp only [hpsF, Bool.false_eq_true, ↓reduceIte]
    exact (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)).1 g.succ

theorem psGrp_bounds_of_meta {ps : BwenProbStruct} {pb : ProbBufs}
    (hMeta : ValidatedMeta ps pb) {g : Nat} (hg : g < psEffNg ps) :
    psGrpStart ps pb g < psGrpEnd ps pb g ∧ psGrpEnd ps pb g ≤ ps.p.toNat := by
  rcases hMeta with ⟨_, _, hp1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hG⟩
  unfold psGrpStart psGrpEnd
  unfold psEffNg at hg
  by_cases h0 : ps.nGroups.toNat = 0
  · simp [h0]; omega
  · have hF : (ps.nGroups.toNat == 0) = false := beq_false_of_ne h0
    simp only [hF, Bool.false_eq_true, ↓reduceIte] at hg ⊢
    obtain ⟨_, _, _, _, _, _, _, _, hall⟩ := hG (by omega)
    have h := hall ⟨g, hg⟩
    exact ⟨h.1, h.2.1⟩

/-- **1-Pass `ValidatedProb` Assembly (`<= std3`):**
Combines `O(n + ng)` `ValidatedMeta` with per-column `ValidatedColMeta` and `ValidatedColX`
(certified across `[0, p)` by 1-pass `iv_dot4_and_norm_f64` shards) into a complete
`UnifiedProb` and `ValidatedProb ps pb P`! -/
theorem validatedProb_of_meta_and_cols {ps : BwenProbStruct} {pb : ProbBufs}
    (hMeta : ValidatedMeta ps pb)
    (hCols : ∀ j : Nat, j < ps.p.toNat → ValidatedColMeta pb j ∧ ValidatedColX pb ps.n.toNat j) :
    ∃ P : UnifiedProb, ValidatedProb ps pb P := by
  rcases hMeta with ⟨hn1, hnM, hp1, hpM, hngP, hxNe, hyNe, hlpNe, hlnNe, hrhoNe, hloNe, hhiNe,
    hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hyFin, hG⟩
  let n := ps.n.toNat
  let p := ps.p.toNat
  let ng := ps.nGroups.toNat
  let loFn : Fin p → Option Rat := fun j =>
    Classical.choose (hCols j.val j.isLt).1.2.2.2.2.2.2
  let hiFn : Fin p → Option Rat := fun j =>
    Classical.choose (Classical.choose_spec (hCols j.val j.isLt).1.2.2.2.2.2.2)
  have hloHi : ∀ j : Fin p,
      decodeLoBound (pb.loWs.getD j.val 0#64) = some (loFn j) ∧
      decodeHiBound (pb.hiWs.getD j.val 0#64) = some (hiFn j) ∧
      optBoundLe (loFn j) (hiFn j) = true := fun j =>
    Classical.choose_spec (Classical.choose_spec (hCols j.val j.isLt).1.2.2.2.2.2.2)
  let eff := if ng == 0 then 1 else ng
  let gPtrFn : Fin (eff + 1) → Nat := fun k =>
    if ng == 0 then (if k.val == 0 then 0 else p)
    else (pb.gPtrWs.getD k.val 0#32).toNat
  let gKindFn : Fin eff → BlockKind := fun g =>
    if ng == 0 then .bwen
    else (decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat).getD .bwen
  let gWFn : Fin eff → Rat := fun g =>
    if ng == 0 then 0
    else f64ValRat (pb.gWws.getD g.val 0#64)
  have hgPtr0 : gPtrFn ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
    dsimp only [gPtrFn]
    by_cases h0 : ng = 0
    · simp [h0]
    · have hF : (ng == 0) = false := beq_false_of_ne h0
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact (hG (by omega)).2.2.2.2.2.2.1
  have hgPtrLast : gPtrFn ⟨eff, Nat.lt_succ_self _⟩ = p := by
    dsimp only [gPtrFn, eff]
    by_cases h0 : ng = 0
    · simp [h0]
    · have hF : (ng == 0) = false := beq_false_of_ne h0
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact (hG (by omega)).2.2.2.2.2.2.2.1
  have hgPtrMono : ∀ g : Fin eff, gPtrFn g.castSucc < gPtrFn g.succ := fun g => by
    dsimp only [gPtrFn]
    by_cases h0 : ng = 0
    · have hT : (ng == 0) = true := by simp [h0]
      have hg0 : g.val = 0 := by
        have := g.isLt; dsimp only [eff] at this; simp [h0] at this; omega
      simp [hT, hg0]; exact hp1
    · have hF : (ng == 0) = false := beq_false_of_ne h0
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      have hglt : g.val < ng := by
        have := g.isLt; dsimp only [eff] at this; simp [hF] at this; exact this
      exact ((hG (by omega)).2.2.2.2.2.2.2.2 ⟨g.val, hglt⟩).1
  have hgWeight : ∀ g : Fin eff, 0 ≤ gWFn g := fun g => by
    dsimp only [gWFn]
    by_cases h0 : ng = 0
    · simp [h0]
    · have hF : (ng == 0) = false := beq_false_of_ne h0
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      have hglt : g.val < ng := by
        have := g.isLt; dsimp only [eff] at this; simp [hF] at this; exact this
      exact ((hG (by omega)).2.2.2.2.2.2.2.2 ⟨g.val, hglt⟩).2.2.2.2
  let P : UnifiedProb := {
    n := n, p := p, ng := ng
    hn := ⟨hn1, hnM⟩, hp := ⟨hp1, hpM⟩, hng := hngP
    X := fun i j => f64ValRat (pb.xWs.getD (j.val * n + i.val) 0#64)
    y := fun i => f64ValRat (pb.yWs.getD i.val 0#64)
    lamPos := fun j => f64ValRat (pb.lpWs.getD j.val 0#64)
    lamNeg := fun j => f64ValRat (pb.lnWs.getD j.val 0#64)
    rho := fun j => f64ValRat (pb.rhoWs.getD j.val 0#64)
    lo := loFn, hi := hiFn
    hlamPos := fun j => (hCols j.val j.isLt).1.2.1
    hlamNeg := fun j => (hCols j.val j.isLt).1.2.2.2.1
    hrho := fun j => (hCols j.val j.isLt).1.2.2.2.2.2.1
    hbox := fun j => (hloHi j).2.2
    gPtr := gPtrFn, gKind := gKindFn, gWeight := gWFn
    hgPtr0 := hgPtr0, hgPtrLast := hgPtrLast, hgPtrMono := hgPtrMono, hgWeight := hgWeight
  }
  refine ⟨P, rfl, rfl, rfl, hxNe, hyNe, hlpNe, hlnNe, hrhoNe, hloNe, hhiNe,
    fun hpos => ⟨(hG hpos).1, (hG hpos).2.1, (hG hpos).2.2.1⟩,
    hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL,
    fun hpos => ⟨(hG hpos).2.2.2.1, (hG hpos).2.2.2.2.1, (hG hpos).2.2.2.2.2.1⟩,
    fun i j => ⟨(hCols j.val j.isLt).2 i, rfl⟩,
    fun i => ⟨hyFin i, rfl⟩,
    fun j =>
      ⟨(hCols j.val j.isLt).1.1, rfl, (hCols j.val j.isLt).1.2.2.1, rfl,
       (hCols j.val j.isLt).1.2.2.2.2.1, rfl, (hloHi j).1, (hloHi j).2.1⟩,
    fun hpos => ?_, fun h0 => ?_⟩
  · change ng > 0 at hpos
    have hF : (ng == 0) = false := beq_false_of_ne (by omega)
    refine ⟨fun k => by change _ = gPtrFn k; simp [gPtrFn, hF], fun g => ?_⟩
    have hglt : g.val < ng := by
      have hlt := g.isLt
      have heffEq : P.effNg = ng := by change (if ng == 0 then 1 else ng) = ng; simp [hF]
      omega
    have hall := (hG hpos).2.2.2.2.2.2.2.2 ⟨g.val, hglt⟩
    have hsome := hall.2.2.1
    cases hdk : decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat with
    | none => rw [hdk] at hsome; cases hsome
    | some bk =>
      refine ⟨?_, hall.2.2.2.1, by change _ = gWFn g; simp [gWFn, hF]⟩
      change some bk = some (gKindFn g)
      dsimp only [gKindFn]; simp only [hF, Bool.false_eq_true, ↓reduceIte, hdk]; rfl
  · change ng = 0 at h0
    refine ⟨hgPtr0, hgPtrLast, fun g => ?_⟩
    have hT : (ng == 0) = true := by simp [h0]
    exact ⟨by change gKindFn g = .bwen; simp [gKindFn, hT],
           by change gWFn g = 0; simp [gWFn, hT]⟩

/-- Two `ParsedProbLayout`s for the same `BWN1` word list `pws` share identical dimensions and
backing word buffers regardless of virtual base address `ptr1` vs `ptr2`. -/
theorem parsedProbLayout_same_words {ptr1 ptr2 : BitVec 64} {pws : List (BitVec 64)}
    {ps1 ps2 : BwenProbStruct} {pb1 pb2 : ProbBufs}
    (h1 : ParsedProbLayout ptr1 pws ps1 pb1) (h2 : ParsedProbLayout ptr2 pws ps2 pb2) :
    ps1.n = ps2.n ∧ ps1.p = ps2.p ∧ ps1.nGroups = ps2.nGroups ∧
    pb1.xWs = pb2.xWs ∧ pb1.yWs = pb2.yWs ∧ pb1.lpWs = pb2.lpWs ∧
    pb1.lnWs = pb2.lnWs ∧ pb1.rhoWs = pb2.rhoWs ∧ pb1.loWs = pb2.loWs ∧
    pb1.hiWs = pb2.hiWs ∧
    (ps1.nGroups.toNat > 0 →
      pb1.gPtrWs = pb2.gPtrWs ∧ pb1.gKindWs = pb2.gKindWs ∧ pb1.gWws = pb2.gWws) := by
  rcases h1 with ⟨_, _, _, _, hn1, hp1, hng1, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hx1, hy1, hlp1, hln1, hrho1, hlo1, hhi1, hg1, _⟩
  rcases h2 with ⟨_, _, _, _, hn2, hp2, hng2, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hx2, hy2, hlp2, hln2, hrho2, hlo2, hhi2, hg2, _⟩
  have hnE : ps1.n = ps2.n := hn1.trans hn2.symm
  have hpE : ps1.p = ps2.p := hp1.trans hp2.symm
  have hngE : ps1.nGroups = ps2.nGroups := hng1.trans hng2.symm
  refine ⟨hnE, hpE, hngE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hpos => ?_⟩
  · rw [hx1, hx2, hnE, hpE]
  · rw [hy1, hy2, hnE, hpE]
  · rw [hlp1, hlp2, hnE, hpE]
  · rw [hln1, hln2, hnE, hpE]
  · rw [hrho1, hrho2, hnE, hpE]
  · rw [hlo1, hlo2, hnE, hpE]
  · rw [hhi1, hhi2, hnE, hpE]
  · have hpos2 : ps2.nGroups.toNat > 0 := hngE ▸ hpos
    obtain ⟨_, _, _, gp1, gk1, gw1⟩ := hg1 hpos
    obtain ⟨_, _, _, gp2, gk2, gw2⟩ := hg2 hpos2
    rw [gp1, gp2, gk1, gk2, gw1, gw2, hnE, hpE, hngE]
    exact ⟨rfl, rfl, rfl⟩

/-- Transfer `ValidatedProb` between two `ParsedProbLayout`s of the same `BWN1` word list `pws`
at possibly different virtual addresses (`ptr1` vs `ptr2`). -/
theorem validatedProb_of_same_layout {ptr1 ptr2 : BitVec 64} {pws : List (BitVec 64)}
    {ps1 ps2 : BwenProbStruct} {pb1 pb2 : ProbBufs} {P : UnifiedProb}
    (h1 : ParsedProbLayout ptr1 pws ps1 pb1) (hMeta1 : ValidatedMeta ps1 pb1)
    (h2 : ParsedProbLayout ptr2 pws ps2 pb2) (hVal2 : ValidatedProb ps2 pb2 P) :
    ValidatedProb ps1 pb1 P := by
  obtain ⟨hnE, hpE, hngE, hxE, hyE, hlpE, hlnE, hrhoE, hloE, hhiE, hgE⟩ :=
    parsedProbLayout_same_words h1 h2
  rcases hMeta1 with ⟨_, _, _, _, _, hxNe, hyNe, hlpNe, hlnNe, hrhoNe, hloNe, hhiNe,
    _, _, _, _, _, _, _, _, hG1⟩
  rcases hVal2 with ⟨hPn, hPp, hPng, _, _, _, _, _, _, _, _,
    hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hgL, hX, hY, hC, hGpos, hGzero⟩
  refine ⟨hnE ▸ hPn, hpE ▸ hPp, hngE ▸ hPng,
    hxNe, hyNe, hlpNe, hlnNe, hrhoNe, hloNe, hhiNe,
    fun hpos => by
      have hpos1 : ps1.nGroups.toNat > 0 := by rw [hnE] at *; rw [hngE, hPng]; exact hpos
      exact ⟨(hG1 hpos1).1, (hG1 hpos1).2.1, (hG1 hpos1).2.2.1⟩,
    hxE ▸ hxL, hyE ▸ hyL, hlpE ▸ hlpL, hlnE ▸ hlnL, hrhoE ▸ hrhoL, hloE ▸ hloL, hhiE ▸ hhiL,
    fun hpos => by
      have hpos1 : ps1.nGroups.toNat > 0 := by rw [hngE, hPng]; exact hpos
      obtain ⟨gpE, gkE, gwE⟩ := hgE hpos1
      rw [gpE, gkE, gwE]; exact hgL hpos,
    fun i j => hxE ▸ hX i j, fun i => hyE ▸ hY i,
    fun j => by rw [hlpE, hlnE, hrhoE, hloE, hhiE]; exact hC j,
    fun hpos => by
      have hpos1 : ps1.nGroups.toNat > 0 := by rw [hngE, hPng]; exact hpos
      obtain ⟨gpE, gkE, gwE⟩ := hgE hpos1
      rw [gpE, gkE, gwE]; exact hGpos hpos,
    hGzero⟩

/-- Transfer `ValidatedColX` between two `ParsedProbLayout`s of the same `BWN1` word list `pws`. -/
theorem validatedColX_of_same_layout {ptr1 ptr2 : BitVec 64} {pws : List (BitVec 64)}
    {ps1 ps2 : BwenProbStruct} {pb1 pb2 : ProbBufs} {j : Nat}
    (h1 : ParsedProbLayout ptr1 pws ps1 pb1) (h2 : ParsedProbLayout ptr2 pws ps2 pb2)
    (hx : ValidatedColX pb1 ps1.n.toNat j) : ValidatedColX pb2 ps2.n.toNat j := by
  obtain ⟨hnE, _, _, hxE, _⟩ := parsedProbLayout_same_words h1 h2
  intro i
  have h1' := hx ⟨i.val, by rw [hnE]; exact i.isLt⟩
  simpa only [hxE, hnE] using h1'

theorem validatedColMeta_of_same_layout {ptr1 ptr2 : BitVec 64} {pws : List (BitVec 64)}
    {ps1 ps2 : BwenProbStruct} {pb1 pb2 : ProbBufs} {j : Nat}
    (h1 : ParsedProbLayout ptr1 pws ps1 pb1) (h2 : ParsedProbLayout ptr2 pws ps2 pb2)
    (hc : ValidatedColMeta pb1 j) : ValidatedColMeta pb2 j := by
  obtain ⟨_, _, _, _, _, hlpE, hlnE, hrhoE, hloE, hhiE, _⟩ := parsedProbLayout_same_words h1 h2
  unfold ValidatedColMeta at hc ⊢
  rw [← hlpE, ← hlnE, ← hrhoE, ← hloE, ← hhiE]; exact hc

/-! ## 2. Cauchy-Schwarz Dot & Norm Enclosure Bridge -/

/-- Combines `DualCtxSound` + `iv_dot4_and_norm_f64`/`iv_dot_and_norm_f64` error bounds +
`bwen_ds_enclose_col` output to certify `dot a θ ∈ [vLo, vHi]` via
`CheckerHelpers.norm_dot_enclosure_of_ctx`! -/
theorem ds_cs_dot_enclose {n : Nat} {thetaWs : List (BitVec 64)} {out : BwenDsOutStruct}
    {a : RVec n} {s a2 cn vLo vHi errHi : BitVec 64}
    (hCtx : DualCtxSound n thetaWs out)
    (hcnF : f64IsFinite cn = true) (hcnNN : 0 ≤ f64ValRat cn)
    (hS : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - dot a (fun i => f64ValRat (thetaWs.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) *
          finSum (fun i => (a i * f64ValRat (thetaWs.getD i.val 0#64)).abs) + c_eta * eta64)
    (hX : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a2 - normSq a).abs ≤ (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64)
    (hcaSq : f64ValRat out.inv_1mc_hi * (f64ValRat a2 + f64ValRat out.eta_n) ≤
      ratSq (f64ValRat cn))
    (herrLe : f64ValRat out.ct_hi * f64ValRat cn + f64ValRat out.eta_n ≤ f64ValRat errHi)
    (hvLoLe : f64ValRat vLo ≤ f64ValRat s - f64ValRat errHi)
    (hvHiGe : f64ValRat s + f64ValRat errHi ≤ f64ValRat vHi) :
    let θ : RVec n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    f64ValRat vLo ≤ dot a θ ∧ dot a θ ≤ f64ValRat vHi := by
  rcases hCtx with ⟨_, _, _, hInvNN, _, hCtNN, _, _,
    tau_hi, nu_hi, denom_lo, coeff_hi, one_m_c_lo,
    _, htauNN, htauSq, hnuLe, hdenLe, hdenPos, hcoeffLe, hetaNLe,
    h1mcLe, h1mcPos, hinvLe, hctLe⟩
  let ctx : NormDotCtx n (fun i => f64ValRat (thetaWs.getD i.val 0#64))
      out.inv_1mc_hi out.ct_hi out.eta_n :=
    ⟨nu_hi, denom_lo, coeff_hi, one_m_c_lo, tau_hi,
     hnuLe, hdenLe, hdenPos, hcoeffLe, hetaNLe, h1mcLe, h1mcPos, hinvLe, hInvNN,
     htauNN, htauSq, hctLe, hCtNN⟩
  exact norm_dot_enclosure_of_ctx ctx hS hX ⟨cn, hcnF, hcnNN, hcaSq, herrLe⟩ hvLoLe hvHiGe

/-! ## 3. `BwenDsOutMem` & Fixed 400-Byte Work-Buffer Framing Helpers -/

theorem bwenDsOutMem_split_tmp (p : BitVec 64) (s : BwenDsOutStruct) :
    BwenDsOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64)
           [s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi, s.partial_reg_hi,
            s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi, s.pCacheCn,
            s.pScreenOut, s.screenBase, s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenDsOutMem BwenDsOutStruct.toWords
  rw [array64_split_at p _ 4 (by simp), array64_split_add p _ 4 2 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆ (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) _)) = _
  rw [show p + 32#64 + 8#64 = p + 40#64 by bv_omega, sep_emp]
  ac_rfl

def bwenProbOfListDs (ws : List (BitVec 64)) : BwenProbStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64,
   ws.getD 8 0#64, ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64, ws.getD 12 0#64⟩

theorem bwenProbOfListDs_toWords {ws : List (BitVec 64)} (h : ws.length = 13) :
    (bwenProbOfListDs ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenProbOfListDs, BwenProbStruct.toWords]

def bwenDsOutOfList (ws : List (BitVec 64)) : BwenDsOutStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64,
   ws.getD 8 0#64, ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64,
   ws.getD 12 0#64, ws.getD 13 0#64, ws.getD 14 0#64, ws.getD 15 0#64,
   ws.getD 16 0#64, ws.getD 17 0#64, ws.getD 18 0#64, ws.getD 19 0#64,
   ws.getD 20 0#64⟩

theorem bwenDsOutOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 21) :
    (bwenDsOutOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13, _ | ⟨w14,
    _ | ⟨w15, _ | ⟨w16, _ | ⟨w17, _ | ⟨w18, _ | ⟨w19, _ | ⟨w20, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenDsOutOfList, BwenDsOutStruct.toWords]

/-- Carves the fixed 400-byte `DualShard` work prefix (`hdr[8], prob[13], out[21], s4[4], a2_4[4]`)
plus remaining tail words from an 8-aligned `array64 workPtr ws` (`ws.length ≥ 50`). -/
theorem work_ds_fixed_split (workPtr : BitVec 64) (ws : List (BitVec 64)) (h50 : 50 ≤ ws.length) :
    array64 workPtr ws =
      (array64 workPtr (ws.take 8) ⋆
       BwenProbMem (workPtr + 64#64) (bwenProbOfListDs ((ws.drop 8).take 13)) ⋆
       BwenDsOutMem (workPtr + 168#64) (bwenDsOutOfList ((ws.drop 21).take 21)) ⋆
       array64 (workPtr + 336#64) ((ws.drop 42).take 4) ⋆
       array64 (workPtr + 368#64) ((ws.drop 46).take 4) ⋆
       array64 (workPtr + 400#64) (ws.drop 50)) := by
  unfold BwenProbMem BwenDsOutMem
  rw [bwenProbOfListDs_toWords (by simp; omega), bwenDsOutOfList_toWords (by simp; omega)]
  have h1 := array64_split_at workPtr ws 8 (by omega)
  have h2 := array64_split_at (workPtr + 64#64) (ws.drop 8) 13 (by simp; omega)
  have h3 := array64_split_at (workPtr + 168#64) (ws.drop 21) 21 (by simp; omega)
  have h4 := array64_split_at (workPtr + 336#64) (ws.drop 42) 4 (by simp; omega)
  have h5 := array64_split_at (workPtr + 368#64) (ws.drop 46) 4 (by simp; omega)
  rw [show workPtr + 64#64 + BitVec.ofNat 64 (8 * 13) = workPtr + 168#64 by bv_omega,
      List.drop_drop] at h2
  rw [show workPtr + 168#64 + BitVec.ofNat 64 (8 * 21) = workPtr + 336#64 by bv_omega,
      List.drop_drop] at h3
  rw [show workPtr + 336#64 + BitVec.ofNat 64 (8 * 4) = workPtr + 368#64 by bv_omega,
      List.drop_drop] at h4
  rw [show workPtr + 368#64 + BitVec.ofNat 64 (8 * 4) = workPtr + 400#64 by bv_omega,
      List.drop_drop] at h5
  rw [h1, show workPtr + BitVec.ofNat 64 (8 * 8) = workPtr + 64#64 by bv_omega, h2, h3, h4, h5]
  ac_rfl

theorem work_ds_fixed_join (workPtr : BitVec 64)
    (hdrWs s4Ws a2Ws tailWs : List (BitVec 64))
    (ps : BwenProbStruct) (out : BwenDsOutStruct)
    (hh : hdrWs.length = 8) (hs4 : s4Ws.length = 4) (ha2 : a2Ws.length = 4) :
    (array64 workPtr hdrWs ⋆
     BwenProbMem (workPtr + 64#64) ps ⋆
     BwenDsOutMem (workPtr + 168#64) out ⋆
     array64 (workPtr + 336#64) s4Ws ⋆
     array64 (workPtr + 368#64) a2Ws ⋆
     array64 (workPtr + 400#64) tailWs) =
    array64 workPtr (hdrWs ++ ps.toWords ++ out.toWords ++ s4Ws ++ a2Ws ++ tailWs) := by
  unfold BwenProbMem BwenDsOutMem
  simp only [List.append_assoc]
  rw [array64_append workPtr hdrWs _, hh,
      show workPtr + BitVec.ofNat 64 (8 * 8) = workPtr + 64#64 by bv_omega,
      array64_append (workPtr + 64#64) ps.toWords _, bwenProbStruct_toWords_length,
      show workPtr + 64#64 + BitVec.ofNat 64 (8 * 13) = workPtr + 168#64 by bv_omega,
      array64_append (workPtr + 168#64) out.toWords _, bwenDsOutStruct_toWords_length,
      show workPtr + 168#64 + BitVec.ofNat 64 (8 * 21) = workPtr + 336#64 by bv_omega,
      array64_append (workPtr + 336#64) s4Ws _, hs4,
      show workPtr + 336#64 + BitVec.ofNat 64 (8 * 4) = workPtr + 368#64 by bv_omega,
      array64_append (workPtr + 368#64) a2Ws _, ha2,
      show workPtr + 368#64 + BitVec.ofNat 64 (8 * 4) = workPtr + 400#64 by bv_omega]
  ac_rfl

/-- Split a 4-column contiguous `X` block `[j*n .. (j+4)*n)` out of `ProbMem`. -/
theorem probMem_col4_slice {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {j : BitVec 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m) (hMeta : ValidatedMeta ps pb)
    (hj4 : j.toNat + 4 ≤ ps.p.toNat) :
    ∃ Rx, (array64 (ps.pX + j * ps.n * 8#64)
      ((pb.xWs.drop (j.toNat * ps.n.toNat)).take (4 * ps.n.toNat)) ⋆ Rx) m := by
  rcases hMeta with ⟨_, hnM, _, hpM, _, _, _, _, _, _, _, _, hxL, _⟩
  unfold bwenMaxDim at hnM hpM
  have hfit : j.toNat * ps.n.toNat + 4 * ps.n.toNat ≤ pb.xWs.length := by
    have h1 : (j.toNat + 4) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
      Nat.mul_le_mul_right ps.n.toNat hj4
    rw [Nat.add_mul, Nat.mul_comm ps.p.toNat] at h1; omega
  have haddr : ps.pX + BitVec.ofNat 64 (8 * (j.toNat * ps.n.toNat)) =
      ps.pX + j * ps.n * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hnp : j.toNat * ps.n.toNat ≤ 1048576 * 1048576 :=
      Nat.mul_le_mul (by omega) hnM
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  unfold ProbMem at hm
  rw [array64_split_at ps.pX pb.xWs (j.toNat * ps.n.toNat) (by omega),
      haddr,
      array64_split_at _ (pb.xWs.drop (j.toNat * ps.n.toNat)) (4 * ps.n.toNat)
        (by rw [List.length_drop]; omega)] at hm
  exact ⟨BwenProbMem probPtr ps ⋆ array64 ps.pX (pb.xWs.take (j.toNat * ps.n.toNat)) ⋆
    array64 (ps.pX + j * ps.n * 8#64 + BitVec.ofNat 64 (8 * (4 * ps.n.toNat)))
      ((pb.xWs.drop (j.toNat * ps.n.toNat)).drop (4 * ps.n.toNat)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, sep_cast hm (by ac_rfl)⟩

/-- Split a 1-column slice `[j*n .. (j+1)*n)` out of `ProbMem` from `ValidatedMeta` alone. -/
theorem probMem_col1_slice_meta {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {j : BitVec 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m) (hMeta : ValidatedMeta ps pb)
    (hj : j.toNat < ps.p.toNat) :
    ∃ Rx, (array64 (ps.pX + j * ps.n * 8#64)
      ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat) ⋆ Rx) m := by
  rcases hMeta with ⟨_, hnM, _, hpM, _, _, _, _, _, _, _, _, hxL, _⟩
  unfold bwenMaxDim at hnM hpM
  have hfit : j.toNat * ps.n.toNat + ps.n.toNat ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
      Nat.mul_le_mul_right ps.n.toNat (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at h1; omega
  have haddr : ps.pX + BitVec.ofNat 64 (8 * (j.toNat * ps.n.toNat)) =
      ps.pX + j * ps.n * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hnp : j.toNat * ps.n.toNat ≤ 1048576 * 1048576 :=
      Nat.mul_le_mul (by omega) hnM
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  unfold ProbMem at hm
  rw [array64_split_at ps.pX pb.xWs (j.toNat * ps.n.toNat) (by omega),
      haddr,
      array64_split_at _ (pb.xWs.drop (j.toNat * ps.n.toNat)) ps.n.toNat
        (by rw [List.length_drop]; omega)] at hm
  exact ⟨BwenProbMem probPtr ps ⋆ array64 ps.pX (pb.xWs.take (j.toNat * ps.n.toNat)) ⋆
    array64 (ps.pX + j * ps.n * 8#64 + BitVec.ofNat 64 (8 * ps.n.toNat))
      ((pb.xWs.drop (j.toNat * ps.n.toNat)).drop ps.n.toNat) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, sep_cast hm (by ac_rfl)⟩

/-! ## 4. Master Multi-Core `WireShard` Composition (`compose_workers_and_reduce`, `<= std3`) -/

private theorem bytes64_inj' {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

private theorem bytes64_append' (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 (t ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 ys
    rw [ih, List.append_assoc]

private theorem finSum_cast_eq' {a b : Nat} (h : a = b) (f : Fin b → Rat) :
    finSum (fun i : Fin a => f ⟨i.val, h ▸ i.isLt⟩) = finSum f := by
  subst h; rfl

private theorem bwenProb_col_partition_blockConj {P : UnifiedProb} {T : Nat}
    (sp : ShardPartition P.p T) {θ : RVec P.n} {shardC : Fin T → Rat}
    (hng0 : P.ng = 0) (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (hShards : ∀ t : Fin T,
      ∃ c : Fin P.p → Rat,
        (∀ j : Fin P.p, sp.start t ≤ j.val → j.val < sp.stop t →
          ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
            P.xtVec θ j * z ≤ P.penCoord j z + c j) ∧
        rangeSum (sp.start t) (sp.stop t) c ≤ shardC t) :
    ShardConjBound P θ 0 1 (finSum shardC) := by
  let cT : Fin T → Fin P.p → Rat := fun t => Classical.choose (hShards t)
  have hcSpec : ∀ t : Fin T,
      (∀ j : Fin P.p, sp.start t ≤ j.val → j.val < sp.stop t →
        ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
          P.xtVec θ j * z ≤ P.penCoord j z + cT t j) ∧
      rangeSum (sp.start t) (sp.stop t) (cT t) ≤ shardC t :=
    fun t => Classical.choose_spec (hShards t)
  let cAll : Fin P.p → Rat := fun j => cT (sp.locate j) j
  have hcAll : ∀ j : Fin P.p, ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      P.xtVec θ j * z ≤ P.penCoord j z + cAll j := fun j z hlo hhi => by
    have ⟨h1, h2⟩ := sp.locate_mem j
    exact (hcSpec (sp.locate j)).1 j h1 h2 z hlo hhi
  have hSum : finSum cAll ≤ finSum shardC := by
    rw [← sp.sum_eq cAll]
    refine finSum_le fun t => ?_
    have heq : rangeSum (sp.start t) (sp.stop t) cAll =
        rangeSum (sp.start t) (sp.stop t) (cT t) :=
      rangeSum_congr fun j h1 h2 => by dsimp only [cAll]; rw [← sp.locate_unique j t h1 h2]
    rw [heq]; exact (hcSpec t).2
  have heff : P.effNg = 1 := by unfold UnifiedProb.effNg; simp [hng0]
  refine ⟨fun _ => finSum shardC, fun g _ _ => ?_, ?_⟩
  · have hg0 : P.g0 g = 0 := by
      have hv : g.val = 0 := by omega
      have hfin : g.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [hv])
      unfold UnifiedProb.g0; rw [hfin]; exact P.hgPtr0
    have hg1 : P.g1 g = P.p := by
      have hv : g.val = 0 := by omega
      have hfin : g.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := Fin.ext (by simp [hv, heff])
      unfold UnifiedProb.g1; rw [hfin]; exact P.hgPtrLast
    have hbb := P.blockConj_bwen g (P.xtVec θ) cAll (hbwen g) (fun j _ _ => hcAll j)
    intro β sg hβ hsg0 hsgSq
    have h1 := hbb β sg hβ hsg0 hsgSq
    have hfull : rangeSum (P.g0 g) (P.g1 g) cAll = finSum cAll := by
      rw [hg0, hg1, rangeSum_full]
    rw [hfull] at h1
    grind
  · unfold rangeSum
    have h1 : finSum (fun g : Fin P.effNg =>
        if 0 ≤ g.val ∧ g.val < 1 then finSum shardC else 0) =
        finSum (fun g : Fin P.effNg => if g = ⟨0, by omega⟩ then finSum shardC else 0) :=
      finSum_congr fun g => by
        have hv : g.val = 0 := by omega
        have heq : g = ⟨0, by omega⟩ := Fin.ext hv
        simp [heq]
    rw [h1, finSum_ite_eq]; exact Rat.le_refl

private theorem bytes64_drop_take (ws : List (BitVec 64)) (off len : Nat)
    (hfit : off + len ≤ ws.length) :
    ((bytes64 ws).drop (8 * off)).take (8 * len) = bytes64 ((ws.drop off).take len) := by
  have hlenD : (bytes64 (ws.take off)).length = 8 * off := by
    rw [bytes64_length, List.length_take_of_le (by omega)]
  have h1 : ws = ws.take off ++ (ws.drop off).take len ++ ws.drop (off + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hb : bytes64 ws =
      bytes64 (ws.take off) ++ bytes64 ((ws.drop off).take len) ++
        bytes64 (ws.drop (off + len)) := by
    conv => lhs; rw [h1]
    rw [bytes64_append', bytes64_append']
  rw [hb, List.append_assoc, List.drop_left' hlenD,
      List.take_left' (by
        rw [bytes64_length, List.length_take_of_le (by rw [List.length_drop]; omega)])]

private theorem bytes64_drop (ws : List (BitVec 64)) (off : Nat) (hfit : off ≤ ws.length) :
    (bytes64 ws).drop (8 * off) = bytes64 (ws.drop off) := by
  have hlenD : (bytes64 (ws.take off)).length = 8 * off := by
    rw [bytes64_length, List.length_take_of_le hfit]
  have h1 : ws = ws.take off ++ ws.drop off := (List.take_append_drop off ws).symm
  conv => lhs; rw [h1, bytes64_append']
  exact List.drop_left' hlenD

private theorem bwenProb_congr_optCertified {P P' : UnifiedProb}
    {hn : P'.n = P.n} {hp : P'.p = P.p} {hng : P'.ng = P.ng}
    (hX : ∀ i j, P'.X i j = P.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (hy : ∀ i, P'.y i = P.y ⟨i.val, by omega⟩)
    (hC : ∀ j, P'.lamPos j = P.lamPos ⟨j.val, by omega⟩ ∧
               P'.lamNeg j = P.lamNeg ⟨j.val, by omega⟩ ∧
               P'.rho j = P.rho ⟨j.val, by omega⟩ ∧
               P'.lo j = P.lo ⟨j.val, by omega⟩ ∧
               P'.hi j = P.hi ⟨j.val, by omega⟩)
    (hgp : ∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩)
    (hgk : ∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
                P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩)
    {betaWs thetaWs : List (BitVec 64)} {P_hi D_lo gap_hi : Rat}
    {sβ : Fin P.effNg → Rat}
    (hcert : BwenProbOptCertified P
      (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ
      (fun i => f64ValRat (thetaWs.getD i.val 0#64)) P_hi D_lo gap_hi) :
    ∃ sβ' : Fin P'.effNg → Rat,
      BwenProbOptCertified P'
        (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ'
        (fun i => f64ValRat (thetaWs.getD i.val 0#64)) P_hi D_lo gap_hi := by
  have heff : P'.effNg = P.effNg := by unfold UnifiedProb.effNg; rw [hng]
  let castG : Fin P'.effNg → Fin P.effNg := fun g => ⟨g.val, heff ▸ g.isLt⟩
  let castG' : Fin P.effNg → Fin P'.effNg := fun g => ⟨g.val, heff.symm ▸ g.isLt⟩
  let castP : Fin P.p → Fin P'.p := fun j => ⟨j.val, hp.symm ▸ j.isLt⟩
  have hg0Eq : ∀ g : Fin P'.effNg, P'.g0 g = P.g0 (castG g) := fun g => hgp g.castSucc
  have hg1Eq : ∀ g : Fin P'.effNg, P'.g1 g = P.g1 (castG g) := fun g => hgp g.succ
  have hbox_iff : ∀ γ : RVec P'.p,
      P'.BoxFeas γ ↔ P.BoxFeas (fun j => γ (castP j)) := fun γ => by
    constructor <;> intro hb j
    · have h1 := hb (castP j)
      have hc := hC (castP j)
      simpa [hc.2.2.2.1, hc.2.2.2.2] using h1
    · have h1 := hb ⟨j.val, hp ▸ j.isLt⟩
      have hc := hC j
      simpa [hc.2.2.2.1, hc.2.2.2.2] using h1
  have hnb_iff : ∀ (γ : RVec P'.p) (s : Fin P'.effNg → Rat),
      P'.NormBounds γ s ↔
        P.NormBounds (fun j => γ (castP j)) (fun g => s (castG' g)) := fun γ s => by
    constructor <;> intro hnb g
    · have h1 := hnb (castG' g)
      refine ⟨h1.1, ?_⟩
      have hrs : rangeSum (P'.g0 (castG' g)) (P'.g1 (castG' g)) (fun j => ratSq (γ j)) =
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (γ (castP j))) := by
        rw [hg0Eq (castG' g), hg1Eq (castG' g)]
        unfold rangeSum
        exact finSum_cast_eq' hp (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          ratSq (γ (castP j)) else 0)
      rw [← hrs]; exact h1.2
    · have h1 := hnb (castG g)
      refine ⟨h1.1, ?_⟩
      have hrs : rangeSum (P'.g0 g) (P'.g1 g) (fun j => ratSq (γ j)) =
          rangeSum (P.g0 (castG g)) (P.g1 (castG g))
            (fun j => ratSq (γ (castP j))) := by
        rw [hg0Eq g, hg1Eq g]
        unfold rangeSum
        exact finSum_cast_eq' hp (fun j : Fin P.p =>
          if P.g0 (castG g) ≤ j.val ∧ j.val < P.g1 (castG g) then
            ratSq (γ (castP j)) else 0)
      rw [hrs]; exact h1.2
  have hresEq : ∀ (γ : RVec P'.p) (i : Fin P'.n),
      P'.res γ i = P.res (fun j => γ (castP j)) ⟨i.val, hn ▸ i.isLt⟩ := fun γ i => by
    unfold UnifiedProb.res vecSub UnifiedProb.matVec
    rw [hy i]
    congr 1
    have h1 : finSum (fun j : Fin P'.p => P'.X i j * γ j) =
        finSum (fun j : Fin P'.p =>
          P.X ⟨i.val, hn ▸ i.isLt⟩ ⟨j.val, hp ▸ j.isLt⟩ * γ j) :=
      finSum_congr fun j => by rw [hX i j]
    rw [h1]
    exact finSum_cast_eq' hp (fun j => P.X ⟨i.val, hn ▸ i.isLt⟩ j * γ (castP j))
  have hobjEq : ∀ (γ : RVec P'.p) (s : Fin P'.effNg → Rat),
      P'.unifiedObj γ s =
        P.unifiedObj (fun j => γ (castP j)) (fun g => s (castG' g)) := fun γ s => by
    unfold UnifiedProb.unifiedObj
    congr 1
    · congr 1
      unfold normSq
      have h1 : finSum (fun i : Fin P'.n => ratSq (P'.res γ i)) =
          finSum (fun i : Fin P'.n =>
            ratSq (P.res (fun j => γ (castP j)) ⟨i.val, hn ▸ i.isLt⟩)) :=
        finSum_congr fun i => by rw [hresEq γ i]
      rw [h1]
      exact finSum_cast_eq' hn (fun i => ratSq (P.res (fun j => γ (castP j)) i))
    · have hbEq : ∀ g : Fin P'.effNg,
          P'.blockPen g γ (s g) =
            P.blockPen (castG g) (fun j => γ (castP j)) (s g) := fun g => by
        unfold UnifiedProb.blockPen
        have hbase : rangeSum (P'.g0 g) (P'.g1 g) (fun j => P'.penCoord j (γ j)) =
            rangeSum (P.g0 (castG g)) (P.g1 (castG g))
              (fun j => P.penCoord j (γ (castP j))) := by
          rw [hg0Eq g, hg1Eq g]; unfold rangeSum
          have hpc : ∀ j : Fin P'.p, P'.penCoord j (γ j) =
              P.penCoord ⟨j.val, hp ▸ j.isLt⟩ (γ j) := fun j => by
            unfold UnifiedProb.penCoord
            have hc := hC j; rw [hc.1, hc.2.1, hc.2.2.1]
          have hcongr : finSum (fun j : Fin P'.p =>
              if P.g0 (castG g) ≤ j.val ∧ j.val < P.g1 (castG g) then P'.penCoord j (γ j) else 0) =
              finSum (fun j : Fin P'.p =>
                if P.g0 (castG g) ≤ j.val ∧ j.val < P.g1 (castG g) then
                  P.penCoord ⟨j.val, hp ▸ j.isLt⟩ (γ j) else 0) :=
            finSum_congr fun j => by rw [hpc j]
          rw [hcongr]
          exact finSum_cast_eq' hp (fun j : Fin P.p =>
            if P.g0 (castG g) ≤ j.val ∧ j.val < P.g1 (castG g) then
              P.penCoord j (γ (castP j)) else 0)
        have hl1 : rangeSum (P'.g0 g) (P'.g1 g) (fun j => (γ j).abs) =
            rangeSum (P.g0 (castG g)) (P.g1 (castG g)) (fun j => (γ (castP j)).abs) := by
          rw [hg0Eq g, hg1Eq g]; unfold rangeSum
          exact finSum_cast_eq' hp (fun j : Fin P.p =>
            if P.g0 (castG g) ≤ j.val ∧ j.val < P.g1 (castG g) then (γ (castP j)).abs else 0)
        have hkg := hgk g
        dsimp only
        rw [hbase, hkg.1, hkg.2]
        cases P.gKind (castG g)
        · rfl
        · dsimp only; rw [hl1]
        · rfl
      rw [finSum_congr hbEq]
      exact finSum_cast_eq' heff (fun g : Fin P.effNg =>
        P.blockPen g (fun j => γ (castP j)) (s (castG' g)))
  have hnsSub : ∀ γ : RVec P'.p,
      normSq (vecSub (P'.res γ) (fun i => f64ValRat (thetaWs.getD i.val 0#64))) =
        normSq (vecSub (P.res (fun j => γ (castP j)))
          (fun i => f64ValRat (thetaWs.getD i.val 0#64))) := fun γ => by
    unfold normSq vecSub
    have h1 :
        finSum (fun i : Fin P'.n => ratSq (P'.res γ i - f64ValRat (thetaWs.getD i.val 0#64))) =
        finSum (fun i : Fin P'.n =>
          ratSq (P.res (fun j => γ (castP j)) ⟨i.val, hn ▸ i.isLt⟩ -
            f64ValRat (thetaWs.getD i.val 0#64))) :=
      finSum_congr fun i => by rw [hresEq γ i]
    rw [h1]
    exact finSum_cast_eq' hn (fun i =>
      ratSq (P.res (fun j => γ (castP j)) i - f64ValRat (thetaWs.getD i.val 0#64)))
  rcases hcert with ⟨hβ, hsβ, hPhi, hGap, hAll, hStar⟩
  refine ⟨fun g => sβ (castG g), (hbox_iff _).mpr hβ, (hnb_iff _ _).mpr hsβ,
    by rw [hobjEq]; exact hPhi, hGap, fun β' s' hβ' hs' => ?_, fun βstar sStar hst hsst hmin => ?_⟩
  · have h1 := hAll (fun j => β' (castP j)) (fun g => s' (castG' g))
      ((hbox_iff β').mp hβ') ((hnb_iff β' s').mp hs')
    rw [hobjEq, hobjEq, hnsSub]; exact h1
  · rw [hobjEq, hobjEq] at hmin
    rw [hnsSub]
    exact hStar (fun j => βstar (castP j)) (fun g => sStar (castG' g))
      ((hbox_iff βstar).mp hst) ((hnb_iff βstar sStar).mp hsst) hmin

/-- **Master Multi-Core `WireShard` Soundness Composition (`compose_workers_and_reduce`,
`<= std3`):**
Composes one `BwenDsReduceWitness` with `T` independent `BwenDsWorkerWitness`es (whose 64-byte
headers appear verbatim in `red_buf` and whose `(beta, theta)` slices match `red_buf`) to prove:
1. `decodeProbWords pws = some P` (1-pass distributed validation across all `T` shards — ZERO
   separate `bwen_validate_prob` scan of `X`!);
2. Full `BwenProbOptCertified P β sβ θ P_hi D_lo gap_hi` AND `gap_hi ≤ tol` via
   `WireShard.unified_weak_duality_of_shards_tol`! -/
theorem compose_workers_and_reduce {pb rbRed wbRed' : List UInt8} {T : Nat}
    {rbW wbW' : Fin T → List UInt8}
    (hRed : BwenDsReduceWitness pb rbRed wbRed')
    (hT : ∃ rwsRed : List (BitVec 64), bytes64 rwsRed = rbRed ∧ (rwsRed.getD 1 0#64).toNat = T)
    (hWorkers : ∀ t : Fin T, BwenDsWorkerWitness pb (rbW t) (wbW' t))
    (hHdrMatch : ∀ t : Fin T,
      (wbW' t).take bwenDsShardHdrBytes =
        (rbRed.drop (bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes)).take bwenDsShardHdrBytes)
    (hVecMatch : ∀ t : Fin T,
      (rbW t).drop bwenDsReqHdrBytes =
        rbRed.drop (bwenDsRedHdrBytes + T * bwenDsShardHdrBytes)) :
    ∃ (pws rwsRed ows : List (BitVec 64)) (P : UnifiedProb) (hdr : OutHdr),
      bytes64 pws = pb ∧
      decodeProbWords pws = some P ∧
      bytes64 rwsRed = rbRed ∧
      bytes64 ows = wbRed'.take bwenOutHdrBytes ∧
      decodeOutHdr ows = some hdr ∧
      hdr.status = 1#64 ∧ hdr.errCode = bwenErrOk ∧
      let betaOff := 3 + 8 * T
      let betaWs := (rwsRed.drop betaOff).take P.p
      let thetaWs := (rwsRed.drop (betaOff + P.p)).take P.n
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      ∃ sβ : Fin P.effNg → Rat,
        BwenProbOptCertified P β sβ θ
          (f64ValRat hdr.P_hi) (f64ValRat hdr.D_lo) (f64ValRat hdr.gap_hi) ∧
        f64ValRat hdr.gap_hi ≤ f64ValRat (rwsRed.getD 0 0#64) ∧
        UnifiedCertWitness P betaWs (rwsRed.getD 0 0#64) hdr.D_lo hdr.P_hi hdr.gap_hi := by
  rcases hRed with ⟨pws, rwsRed, ows, ptrR, psR, pbR, hdr,
    hpB, hrB, hoB, hdecO, hLayR, hMetaR, hSt1, hErrOk, hHn, hHp,
    htolF, htolNN, hModeOr, hT1, hTLe, hrLen,
    hDloF, hPhiF, hGapF, hGapNN, hGapTol, hGapSub, hThFinR, hColsMetaR,
    sp, omegaHi, regHi, fitHi, dualFitLo,
    hOmF, hRegF, hFitF, hDualFitF, hShHdrs, hSumC, hSumR, hDloLe, hPhiGe, hValFit⟩
  obtain ⟨rwsRed', hrB', hTEq'⟩ := hT
  have hrEq : rwsRed' = rwsRed := bytes64_inj' (hrB'.trans hrB.symm)
  have hTEq : (rwsRed.getD 1 0#64).toNat = T := hrEq ▸ hTEq'
  subst hTEq
  let modeFlag := rwsRed.getD 2 0#64
  let targetN := if modeFlag = 1#64 then psR.p.toNat else psEffNg psR
  let betaOff := 3 + 8 * (rwsRed.getD 1 0#64).toNat
  let betaWs := (rwsRed.drop betaOff).take psR.p.toNat
  let thetaWs := (rwsRed.drop (betaOff + psR.p.toNat)).take psR.n.toNat
  -- Extract aligned worker facts for each shard `t : Fin T`
  have hWAlign : ∀ t : Fin (rwsRed.getD 1 0#64).toNat,
      ∃ (ptrW : BitVec 64) (psW : BwenProbStruct) (pbW : ProbBufs) (sh : ShardHdr),
        ParsedProbLayout ptrW pws psW pbW ∧
        ValidatedMeta psW pbW ∧
        sh.sStart.toNat = sp.start t ∧ sh.sEnd.toNat = sp.stop t ∧
        sh.modeFlag = modeFlag ∧
        sh.conjHi = rwsRed.getD (3 + 8 * t.val + 4) 0#64 ∧
        sh.regHi = rwsRed.getD (3 + 8 * t.val + 5) 0#64 ∧
        ((modeFlag = 1#64 ∧ psR.nGroups = 0#64 ∧
          (∀ j : Nat, sp.start t ≤ j → j < sp.stop t →
            ValidatedColMeta pbR j ∧ ValidatedColX pbR psR.n.toNat j) ∧
          (∀ P : UnifiedProb, ValidatedProb psR pbR P →
            BwenSliceCertified P betaWs thetaWs (sp.start t) (sp.stop t) sh.conjHi sh.regHi)) ∨
         (modeFlag = 0#64 ∧
          (∀ g : Nat, sp.start t ≤ g → g < sp.stop t →
            ∀ j : Nat, psGrpStart psR pbR g ≤ j → j < psGrpEnd psR pbR g →
              ValidatedColMeta pbR j ∧ ValidatedColX pbR psR.n.toNat j) ∧
          (∀ P : UnifiedProb, ValidatedProb psR pbR P →
            GroupSliceCertified P betaWs thetaWs
              (sp.start t) (sp.stop t) sh.conjHi sh.regHi))) := by
    intro t
    obtain ⟨pwsW, rwsW, owsW, ptrW, psW, pbW, hdrW,
      hpW, hrW, hoW, hdecW, hLayW, hMetaW, hrLenW,
      hStW, hErrW, hs0W, hs1W, hflW, hsLtW, hcjWF, hrgWF, hthFinW, hCasesW⟩ := hWorkers t
    have hpEq : pwsW = pws := bytes64_inj' (hpW.trans hpB.symm)
    subst hpEq
    obtain ⟨hnE, hpE, hngE, hxE, hyE, hlpE, hlnE, hrhoE, hloE, hhiE, hgE⟩ :=
      parsedProbLayout_same_words hLayW hLayR
    -- Match worker output header `owsW` with `rwsRed[3 + 8*t .. +8)`
    have hShSlice : bytes64 owsW = bytes64 ((rwsRed.drop (3 + 8 * t.val)).take 8) := by
      rw [hoW, hHdrMatch t, ← hrB]
      have hfit : 3 + 8 * t.val + 8 ≤ rwsRed.length := by
        have ht := t.isLt; omega
      have hoff : bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes = 8 * (3 + 8 * t.val) := by
        unfold bwenDsRedHdrBytes bwenDsShardHdrBytes; omega
      rw [hoff, show bwenDsShardHdrBytes = 8 * 8 from rfl]
      exact bytes64_drop_take rwsRed (3 + 8 * t.val) 8 hfit
    have howsEq : owsW = (rwsRed.drop (3 + 8 * t.val)).take 8 := bytes64_inj' hShSlice
    obtain ⟨shR, hdecR, hstR, hflR, hs0R, hs1R, _, _⟩ := hShHdrs t
    rw [howsEq, hdecR, Option.some.injEq] at hdecW
    subst hdecW
    have hcjEq : shR.conjHi = rwsRed.getD (3 + 8 * t.val + 4) 0#64 := by
      unfold decodeShardHdr at hdecR
      have hlen8 : ¬(((rwsRed.drop (3 + 8 * t.val)).take 8).length < 8) := by
        have ht := t.isLt; rw [List.length_take, List.length_drop]; omega
      simp only [hlen8, ↓reduceIte, Option.some.injEq] at hdecR
      rw [← hdecR]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
        show (4 : Nat) < 8 by decide, ↓reduceIte, List.getElem?_drop]
    have hrgEq : shR.regHi = rwsRed.getD (3 + 8 * t.val + 5) 0#64 := by
      unfold decodeShardHdr at hdecR
      have hlen8 : ¬(((rwsRed.drop (3 + 8 * t.val)).take 8).length < 8) := by
        have ht := t.isLt; rw [List.length_take, List.length_drop]; omega
      simp only [hlen8, ↓reduceIte, Option.some.injEq] at hdecR
      rw [← hdecR]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
        show (5 : Nat) < 8 by decide, ↓reduceIte, List.getElem?_drop]
    -- Match `(beta, theta)` slices between worker `rwsW` and reducer `rwsRed`
    have hVecEq : rwsW.drop 4 = rwsRed.drop betaOff := by
      apply bytes64_inj'
      rw [← bytes64_drop rwsW 4 (by omega), ← bytes64_drop rwsRed betaOff (by omega), hrW, hrB]
      have h1 : 8 * 4 = bwenDsReqHdrBytes := rfl
      have h2 : 8 * betaOff =
          bwenDsRedHdrBytes + (rwsRed.getD 1 0#64).toNat * bwenDsShardHdrBytes := by
        dsimp only [betaOff]; unfold bwenDsRedHdrBytes bwenDsShardHdrBytes; omega
      rw [h1, h2]; exact hVecMatch t
    have hbetaWEq : (rwsW.drop 4).take psW.p.toNat = betaWs := by
      dsimp only [betaWs]; rw [hVecEq, hpE]
    have hthetaWEq : (rwsW.drop (4 + psW.p.toNat)).take psW.n.toNat = thetaWs := by
      dsimp only [thetaWs]
      rw [← List.drop_drop, hVecEq, List.drop_drop, hpE, hnE]
    refine ⟨ptrW, psW, pbW, shR, hLayW, hMetaW, hs0R, hs1R, hflR, hcjEq, hrgEq, ?_⟩
    rcases hCasesW with ⟨hfl1, hngW0, _, hColW, hSlW⟩ | ⟨hfl0, _, hGrpW, hGSlW⟩
    · left
      refine ⟨hflR.symm.trans hfl1, hngE ▸ hngW0, fun j h1 h2 => ?_, fun P hValR => ?_⟩
      · have hw := hColW j (hs0R ▸ h1) (hs1R ▸ h2)
        exact ⟨validatedColMeta_of_same_layout hLayW hLayR hw.1,
               validatedColX_of_same_layout hLayW hLayR hw.2.1⟩
      · have hValW := validatedProb_of_same_layout hLayW hMetaW hLayR hValR
        have hS := hSlW P hValW
        rwa [hbetaWEq, hthetaWEq, hs0R, hs1R] at hS
    · right
      refine ⟨hflR.symm.trans hfl0, fun g h1 h2 j hj1 hj2 => ?_, fun P hValR => ?_⟩
      · have hgsEq : psGrpStart psW pbW g = psGrpStart psR pbR g := by
          unfold psGrpStart; rw [hngE]
          by_cases h0 : psR.nGroups.toNat = 0
          · simp [h0]
          · have hF : (psR.nGroups.toNat == 0) = false := beq_false_of_ne h0
            simp only [hF, Bool.false_eq_true, ↓reduceIte]
            rw [(hgE (by rw [hngE]; omega)).1]
        have hgeEq : psGrpEnd psW pbW g = psGrpEnd psR pbR g := by
          unfold psGrpEnd; rw [hngE, hpE]
          by_cases h0 : psR.nGroups.toNat = 0
          · simp [h0]
          · have hF : (psR.nGroups.toNat == 0) = false := beq_false_of_ne h0
            simp only [hF, Bool.false_eq_true, ↓reduceIte]
            rw [(hgE (by rw [hngE]; omega)).1]
        have hw := hGrpW g (hs0R ▸ h1) (hs1R ▸ h2) j (hgsEq ▸ hj1) (hgeEq ▸ hj2)
        exact ⟨validatedColMeta_of_same_layout hLayW hLayR hw.1,
               validatedColX_of_same_layout hLayW hLayR hw.2.1⟩
      · have hValW := validatedProb_of_same_layout hLayW hMetaW hLayR hValR
        have hS := hGSlW P hValW
        rwa [hbetaWEq, hthetaWEq, hs0R, hs1R] at hS
  -- Step 1: Assemble global `ValidatedColX` across ALL `j < psR.p.toNat` from the `T` shards!
  have hAllCols : ∀ j : Nat, j < psR.p.toNat →
      ValidatedColMeta pbR j ∧ ValidatedColX pbR psR.n.toNat j := by
    intro j hj
    rcases hModeOr with hM0 | ⟨hM1, hng0⟩
    · -- Group mode: locate group `g` containing `j`, then locate shard `t` containing `g`
      have htN : targetN = psEffNg psR := by
        dsimp only [targetN, modeFlag]; rw [ite_eq_right (by rw [hM0]; decide)]
      have hexG : ∃ g : Nat,
          g < psEffNg psR ∧ psGrpStart psR pbR g ≤ j ∧ j < psGrpEnd psR pbR g := by
        by_cases h0 : psR.nGroups.toNat = 0
        · refine ⟨0, by unfold psEffNg; simp [h0], ?_, ?_⟩
          · unfold psGrpStart; simp [h0]
          · unfold psGrpEnd; simp [h0]; exact hj
        · have hG := hMetaR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega)
          let spG : ShardPartition psR.p.toNat psR.nGroups.toNat := {
            sPtr := fun k => (pbR.gPtrWs.getD k.val 0#32).toNat
            hsPtr0 := hG.2.2.2.2.2.2.1
            hsPtrLast := hG.2.2.2.2.2.2.2.1
            hsPtrMono := fun g => (hG.2.2.2.2.2.2.2.2 g).1
          }
          let g0 := spG.locate ⟨j, hj⟩
          have hmem := spG.locate_mem ⟨j, hj⟩
          have hF : (psR.nGroups.toNat == 0) = false := beq_false_of_ne h0
          refine ⟨g0.val, by unfold psEffNg; simp [hF], ?_, ?_⟩
          · unfold psGrpStart; simp only [hF, Bool.false_eq_true, ↓reduceIte]; exact hmem.1
          · unfold psGrpEnd; simp only [hF, Bool.false_eq_true, ↓reduceIte]; exact hmem.2
      obtain ⟨g, hgLt, hj1, hj2⟩ := hexG
      have hgSp : g < (if rwsRed.getD 2 0#64 = 1#64 then psR.p.toNat else psEffNg psR) := by
        rw [ite_eq_right (by rw [hM0]; decide)]; exact hgLt
      let t := sp.locate ⟨g, hgSp⟩
      have hmt := sp.locate_mem ⟨g, hgSp⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC⟩ := hWAlign t
      rcases hC with ⟨hbad, _⟩ | ⟨_, hGrp, _⟩
      · change rwsRed.getD 2 0#64 = 1#64 at hbad; rw [hM0] at hbad; cases hbad
      · exact hGrp g hmt.1 hmt.2 j hj1 hj2
    · -- Column mode: locate shard `t` containing `j` directly
      have hjSp : j < (if rwsRed.getD 2 0#64 = 1#64 then psR.p.toNat else psEffNg psR) := by
        rw [ite_eq_left hM1]; exact hj
      let t := sp.locate ⟨j, hjSp⟩
      have hmt := sp.locate_mem ⟨j, hjSp⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC⟩ := hWAlign t
      rcases hC with ⟨_, _, hCol, _⟩ | ⟨hbad, _⟩
      · exact hCol j hmt.1 hmt.2
      · change rwsRed.getD 2 0#64 = 0#64 at hbad; rw [hM1] at hbad; cases hbad
  -- Step 2: Reconstruct `P0` via `validatedProb_of_meta_and_cols` and lift to `decodeProbWords pws`
  obtain ⟨P0, hVal0⟩ := validatedProb_of_meta_and_cols hMetaR hAllCols
  have hPn0 : psR.n.toNat = P0.n := hVal0.1
  have hPp0 : psR.p.toNat = P0.p := hVal0.2.1
  have hEff0 : psEffNg psR = P0.effNg := psEffNg_eq_of_val hVal0
  have hBox0 : P0.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) := by
    intro j
    have hbf := (hColsMetaR j.val (by omega)).2
    have hCj := hVal0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
    obtain ⟨_, loO, hiO, hdl, hdh, hloS, hhiS⟩ := hbf
    rw [hCj.2.2.2.2.2.2.1, Option.some.injEq] at hdl
    rw [hCj.2.2.2.2.2.2.2, Option.some.injEq] at hdh
    exact ⟨hdl ▸ hloS, hdh ▸ hhiS⟩
  have hBetaFin0 : ∀ j : Fin P0.p, f64IsFinite (betaWs.getD j.val 0#64) = true :=
    fun j => (hColsMetaR j.val (by omega)).2.1
  have hBetaLen0 : betaWs.length = P0.p := by
    dsimp only [betaWs]; rw [List.length_take, List.length_drop]; omega
  obtain ⟨hDualFit0, hFit0⟩ := hValFit P0 hVal0
  -- Step 3: Compose `WireShard.unified_weak_duality_of_shards_tol` in both col & group modes
  let β0 : RVec P0.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let θ0 : RVec P0.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hCert0 : ∃ sβ : Fin P0.effNg → Rat,
      BwenProbOptCertified P0 β0 sβ θ0
        (f64ValRat hdr.P_hi) (f64ValRat hdr.D_lo) (f64ValRat hdr.gap_hi) ∧
      ∃ C : Fin P0.effNg → Rat,
        f64ValRat hdr.D_lo ≤ dot P0.y θ0 - (1 / 2) * normSq θ0 - finSum C ∧
        (∀ g : Fin P0.effNg, P0.BlockConjBound g (P0.xtVec θ0) (C g)) := by
    rcases hModeOr with hM0 | ⟨hM1, hng0⟩
    · -- Group mode: `targetN = P0.effNg`
      have htN : targetN = P0.effNg := by
        dsimp only [targetN, modeFlag]; rw [ite_eq_right (by rw [hM0]; decide), hEff0]
      let spG : ShardPartition P0.effNg (rwsRed.getD 1 0#64).toNat :=
        { sPtr := sp.sPtr, hsPtr0 := sp.hsPtr0, hsPtrLast := sp.hsPtrLast.trans htN,
          hsPtrMono := sp.hsPtrMono }
      have hGShards : ∀ t : Fin (rwsRed.getD 1 0#64).toNat,
          ShardConjBound P0 θ0 (spG.start t) (spG.stop t)
            (f64ValRat (rwsRed.getD (3 + 8 * t.val + 4) 0#64)) ∧
          ∃ sT : Fin P0.effNg → Rat,
            (∀ g : Fin P0.effNg, spG.start t ≤ g.val → g.val < spG.stop t →
              0 ≤ sT g ∧ rangeSum (P0.g0 g) (P0.g1 g) (fun j => ratSq (β0 j)) ≤ ratSq (sT g)) ∧
            rangeSum (spG.start t) (spG.stop t) (fun g => P0.blockPen g β0 (sT g)) ≤
              f64ValRat (rwsRed.getD (3 + 8 * t.val + 5) 0#64) := by
        intro t
        obtain ⟨_, _, _, sh, _, _, _, _, _, hcjEq, hrgEq, hC⟩ := hWAlign t
        rcases hC with ⟨hbad, _⟩ | ⟨_, _, hGSl⟩
        · change rwsRed.getD 2 0#64 = 1#64 at hbad; rw [hM0] at hbad; cases hbad
        · have hgs := hGSl P0 hVal0
          rw [hcjEq, hrgEq] at hgs
          exact ⟨hgs.2.2.1, hgs.2.2.2⟩
      let sT : Fin (rwsRed.getD 1 0#64).toNat → Fin P0.effNg → Rat :=
        fun t => Classical.choose (hGShards t).2
      have hsSpec : ∀ t, (∀ g : Fin P0.effNg, spG.start t ≤ g.val → g.val < spG.stop t →
          0 ≤ sT t g ∧ rangeSum (P0.g0 g) (P0.g1 g) (fun j => ratSq (β0 j)) ≤ ratSq (sT t g)) ∧
        rangeSum (spG.start t) (spG.stop t) (fun g => P0.blockPen g β0 (sT t g)) ≤
          f64ValRat (rwsRed.getD (3 + 8 * t.val + 5) 0#64) :=
        fun t => Classical.choose_spec (hGShards t).2
      let sβ : Fin P0.effNg → Rat := fun g => sT (spG.locate g) g
      have hsβ : P0.NormBounds β0 sβ := fun g => by
        have ⟨h1, h2⟩ := spG.locate_mem g; exact (hsSpec (spG.locate g)).1 g h1 h2
      have hRegLe : finSum (fun g : Fin P0.effNg => P0.blockPen g β0 (sβ g)) ≤ f64ValRat regHi := by
        rw [← spG.sum_eq (fun g => P0.blockPen g β0 (sβ g))]
        refine Rat.le_trans (finSum_le fun t => ?_) hSumR
        have heq : rangeSum (spG.start t) (spG.stop t) (fun g => P0.blockPen g β0 (sβ g)) =
            rangeSum (spG.start t) (spG.stop t) (fun g => P0.blockPen g β0 (sT t g)) :=
          rangeSum_congr fun g h1 h2 => by dsimp only [sβ]; rw [← spG.locate_unique g t h1 h2]
        rw [heq]; exact (hsSpec t).2
      have hPhiLe : P0.unifiedObj β0 sβ ≤ f64ValRat hdr.P_hi := by
        unfold UnifiedProb.unifiedObj; grind
      have hDloLe' : f64ValRat hdr.D_lo ≤ f64ValRat dualFitLo -
          finSum (fun t : Fin (rwsRed.getD 1 0#64).toNat =>
            f64ValRat (rwsRed.getD (3 + 8 * t.val + 4) 0#64)) := by grind
      have hcert := unified_weak_duality_of_shards P0 spG hBox0 hsβ hPhiLe hDualFit0
        (fun t => (hGShards t).1) hDloLe' hGapSub
      -- Extract global `C` witness for `UnifiedCertWitness`
      let C_sh : Fin (rwsRed.getD 1 0#64).toNat → Fin P0.effNg → Rat :=
        fun t => Classical.choose (hGShards t).1
      have hCSp : ∀ t, (∀ g : Fin P0.effNg, spG.start t ≤ g.val → g.val < spG.stop t →
          P0.BlockConjBound g (P0.xtVec θ0) (C_sh t g)) ∧
        rangeSum (spG.start t) (spG.stop t) (C_sh t) ≤
          f64ValRat (rwsRed.getD (3 + 8 * t.val + 4) 0#64) :=
        fun t => Classical.choose_spec (hGShards t).1
      let C_all : Fin P0.effNg → Rat := fun g => C_sh (spG.locate g) g
      have hCall : ∀ g : Fin P0.effNg, P0.BlockConjBound g (P0.xtVec θ0) (C_all g) := fun g => by
        have ⟨h1, h2⟩ := spG.locate_mem g; exact (hCSp (spG.locate g)).1 g h1 h2
      have hCsum : finSum C_all ≤ f64ValRat omegaHi := by
        rw [← spG.sum_eq C_all]
        refine Rat.le_trans (finSum_le fun t => ?_) hSumC
        have heq : rangeSum (spG.start t) (spG.stop t) C_all =
            rangeSum (spG.start t) (spG.stop t) (C_sh t) :=
          rangeSum_congr fun g h1 h2 => by dsimp only [C_all]; rw [← spG.locate_unique g t h1 h2]
        rw [heq]; exact (hCSp t).2
      exact ⟨sβ, hcert, C_all, by grind, hCall⟩
    · -- Column mode (`P0.ng = 0`, `targetN = P0.p`)
      have htN : targetN = P0.p := by dsimp only [targetN, modeFlag]; rw [ite_eq_left hM1, hPp0]
      have hPng0 : P0.ng = 0 := by have := hVal0.2.2.1; rw [hng0] at this; exact this.symm
      have heff1 : P0.effNg = 1 := by unfold UnifiedProb.effNg; simp [hPng0]
      let spC : ShardPartition P0.p (rwsRed.getD 1 0#64).toNat :=
        { sPtr := sp.sPtr, hsPtr0 := sp.hsPtr0, hsPtrLast := sp.hsPtrLast.trans htN,
          hsPtrMono := sp.hsPtrMono }
      have hCShards : ∀ t : Fin (rwsRed.getD 1 0#64).toNat,
          (∃ c : Fin P0.p → Rat,
            (∀ j : Fin P0.p, spC.start t ≤ j.val → j.val < spC.stop t →
              ∀ z : Rat, loSat (P0.lo j) z → hiSat (P0.hi j) z →
                P0.xtVec θ0 j * z ≤ P0.penCoord j z + c j) ∧
            rangeSum (spC.start t) (spC.stop t) c ≤
              f64ValRat (rwsRed.getD (3 + 8 * t.val + 4) 0#64)) ∧
          rangeSum (spC.start t) (spC.stop t) (fun j => P0.penCoord j (β0 j)) ≤
            f64ValRat (rwsRed.getD (3 + 8 * t.val + 5) 0#64) := by
        intro t
        obtain ⟨_, _, _, sh, _, _, _, _, _, hcjEq, hrgEq, hC⟩ := hWAlign t
        rcases hC with ⟨_, _, _, hSl⟩ | ⟨hbad, _⟩
        · have hs := hSl P0 hVal0
          rw [hcjEq, hrgEq] at hs
          exact ⟨hs.2.2.1, hs.2.2.2⟩
        · change rwsRed.getD 2 0#64 = 0#64 at hbad; rw [hM1] at hbad; cases hbad
      have hbwen0 : ∀ g : Fin P0.effNg, P0.gKind g = .bwen ∨ P0.gWeight g = 0 := fun g =>
        Or.inl ((hVal0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hPng0).2.2 g).1
      have hSh1 := bwenProb_col_partition_blockConj spC hPng0 hbwen0 (fun t => (hCShards t).1)
      let sp1 : ShardPartition P0.effNg 1 := ShardPartition.single P0.effNg (by omega)
      let sβ : Fin P0.effNg → Rat := fun g =>
        rangeSum (P0.g0 g) (P0.g1 g) (fun j => ratSq (β0 j)) + 1
      have hsβ : P0.NormBounds β0 sβ := fun g => by
        dsimp only [sβ]
        have hnn := rangeSum_nonneg (p := P0.p) (g0 := P0.g0 g) (g1 := P0.g1 g)
          (f := fun j => ratSq (β0 j)) (fun j _ _ => ratSq_nonneg (β0 j))
        refine ⟨by grind, ?_⟩
        let a := rangeSum (P0.g0 g) (P0.g1 g) (fun j => ratSq (β0 j))
        have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
        change a ≤ ratSq (a + 1); unfold ratSq; grind
      have hRegLe : finSum (fun g : Fin P0.effNg => P0.blockPen g β0 (sβ g)) ≤ f64ValRat regHi := by
        have hpen0 : finSum (fun g : Fin P0.effNg => P0.blockPen g β0 (sβ g)) =
            finSum (fun j : Fin P0.p => P0.penCoord j (β0 j)) := by
          have h1 : finSum (fun g : Fin P0.effNg => P0.blockPen g β0 (sβ g)) =
              finSum (fun g : Fin P0.effNg =>
                rangeSum (P0.g0 g) (P0.g1 g) (fun j => P0.penCoord j (β0 j))) :=
            finSum_congr fun g => by
              unfold UnifiedProb.blockPen
              rw [((hVal0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hPng0).2.2 g).1]
          rw [h1]
          exact finSum_rangeSum_partition P0.gPtr P0.hgPtr0 P0.hgPtrLast P0.hgPtrMono _
        rw [hpen0, ← spC.sum_eq (fun j => P0.penCoord j (β0 j))]
        exact Rat.le_trans (finSum_le fun t => (hCShards t).2) hSumR
      have hPhiLe : P0.unifiedObj β0 sβ ≤ f64ValRat hdr.P_hi := by
        unfold UnifiedProb.unifiedObj; grind
      let shardC1 : Fin 1 → Rat := fun _ =>
        finSum (fun t : Fin (rwsRed.getD 1 0#64).toNat =>
          f64ValRat (rwsRed.getD (3 + 8 * t.val + 4) 0#64))
      have hfin1 : finSum shardC1 = shardC1 ⟨0, by decide⟩ := by
        have h := finSum_ite_eq (⟨0, by decide⟩ : Fin 1) (shardC1 ⟨0, by decide⟩)
        rw [← h]
        exact finSum_congr fun t => by
          have : t = ⟨0, by decide⟩ := Fin.ext (by omega); simp [this]
      have hDloLe' : f64ValRat hdr.D_lo ≤ f64ValRat dualFitLo - finSum shardC1 := by
        rw [hfin1]; dsimp only [shardC1]; grind
      have hcert := unified_weak_duality_of_shards P0 sp1 hBox0 hsβ hPhiLe hDualFit0
        (fun t => by
          have ht0 : t = ⟨0, by decide⟩ := Fin.ext (by omega)
          subst ht0
          have hst : sp1.start ⟨0, by decide⟩ = 0 := rfl
          have hsp : sp1.stop ⟨0, by decide⟩ = 1 := by
            change (if (1 : Nat) == 0 then 0 else P0.effNg) = 1; simp [heff1]
          rw [hst, hsp]; exact hSh1) hDloLe' hGapSub
      obtain ⟨C1, hC1b, hC1s⟩ := hSh1
      have hC1fin : finSum C1 ≤ f64ValRat omegaHi := by
        have hr1 : rangeSum 0 1 C1 = finSum C1 := by
          unfold rangeSum
          exact finSum_congr fun g => by have := g.isLt; simp [show 0 ≤ g.val ∧ g.val < 1 by omega]
        rw [← hr1]; grind
      exact ⟨sβ, hcert, C1, by grind, fun g => hC1b g (Nat.zero_le _) (by omega)⟩
  -- Step 4: Transport from `P0` to canonical `P'` from `decodeProbWords pws = some P'`
  obtain ⟨P', hn', hp', hng', hdecP', hX', hy', hC', hgp', hgk'⟩ :=
    decodeProbWords_of_parsed_validated hLayR hVal0
  obtain ⟨sβ0, hcert0, C0, hDlo0, hC0⟩ := hCert0
  obtain ⟨sβ', hcert'⟩ := bwenProb_congr_optCertified (hn := hn') (hp := hp') (hng := hng')
    hX' hy' hC' hgp' hgk' hcert0
  have hUc0 : UnifiedCertWitness P0 betaWs (rwsRed.getD 0 0#64) hdr.D_lo hdr.P_hi hdr.gap_hi :=
    ⟨hBetaLen0, htolF, htolNN, hDloF, hPhiF, hGapF, hGapNN, hGapTol, hGapSub, hBetaFin0,
     sβ0, θ0, C0, hcert0.1, hcert0.2.1, hcert0.2.2.1, hDlo0, hC0⟩
  have hUc' : UnifiedCertWitness P' betaWs (rwsRed.getD 0 0#64) hdr.D_lo hdr.P_hi hdr.gap_hi :=
    unifiedCertWitness_congr hn' hp' hng' hX' hy' hC' hgp' hgk' hUc0
  refine ⟨pws, rwsRed, ows, P', hdr, hpB, hdecP', hrB, hoB, hdecO, hSt1, hErrOk,
    sβ', ?_, hGapTol, ?_⟩
  · have hEqP : P'.p = psR.p.toNat := by omega
    have hEqN : P'.n = psR.n.toNat := by omega
    simpa only [betaWs, thetaWs, betaOff, hEqP, hEqN] using hcert'
  · have hEqP : P'.p = psR.p.toNat := by omega
    simpa only [betaWs, betaOff, hEqP] using hUc'

end

#assert_std3 validatedProb_of_meta_and_cols
#assert_std3 ds_cs_dot_enclose
#assert_std3 compose_workers_and_reduce

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
