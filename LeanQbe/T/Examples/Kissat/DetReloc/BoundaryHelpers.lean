/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.ClaimTypes
public import LeanQbe.T.Det.RelocBoundary
public import LeanQbe.T.Examples.Kissat.DetReloc.InitCarve
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Parse
public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Search
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Bytes

/-!
# Kissat Relocation Boundary Helpers (`Kissat.DetReloc.BoundaryHelpers`)

Provides pure `relocateFullHdr` invariance lemmas, `R_DATA` array-bounds predicates and proofs
from `InitStateHdrOk` / `InitWorkspaceHdrOk`, `MemRel kissatRelocCfg` stripping/extraction/transfer
lemmas (`ArrSet`, `SearchPrepMem`, `SearchMem`, `ParseM6Mem`, `KissatDimacs`), placement
constructors from `DetBuffersOk`, and post-memory scalar/model read-back lemmas (`readU64LE`,
`extractSolverModel`, `kissatScalarBytesEq`).

Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search

@[expose] public section

/-! ## 1. `R_DATA` Bounds & `relocateFullHdr` Field Projections -/

/-- Byte range `[p, p + len)` fits strictly inside region `2` (`R_DATA`) of `ρ`. -/
def InRData (ρ : Placement) (p : BitVec 64) (len : Nat) : Prop :=
  (ρ.base 2).toNat ≤ p.toNat ∧ p.toNat + len ≤ (ρ.base 2).toNat + ρ.size 2

/-- Array `a` of `h` fits strictly inside region `2` (`R_DATA`) of `ρ`. -/
def DataArrInRData (ρ : Placement) (h : FullHdr) (a : ArrayFieldTag) : Prop :=
  InRData ρ (ArrayFieldTag.ptr h a) (expectedArrLen h a * a.elemTy.bytes)

/-- All `41` Kissat data arrays of `h` fit strictly inside region `2` (`R_DATA`) of `ρ`. -/
def AllDataArrsInRData (ρ : Placement) (h : FullHdr) : Prop :=
  ∀ a : ArrayFieldTag, DataArrInRData ρ h a

/-- The sweep-schedule buffer `[h.arena - swpSchedBytes h .. h.arena)` fits strictly inside
region `2` (`R_DATA`) of `ρ`. -/
def SwpSchedInRData (ρ : Placement) (h : FullHdr) : Prop :=
  InRData ρ (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) (swpSchedBytes h)

end

public section

theorem swpSchedBytes_relocateFullHdr (h : FullHdr) (δ_in δ_data : BitVec 64) :
    swpSchedBytes (relocateFullHdr h δ_in δ_data) = swpSchedBytes h := rfl

theorem SwpSchedInRData.congr_cfgEq {ρ : Placement} {h h' : FullHdr} (hc : h.CfgEq h')
    (hs : SwpSchedInRData ρ h) : SwpSchedInRData ρ h' := by
  have har : h'.arena = h.arena := congrArg FullHdrCfg.arena hc
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  dsimp only [SwpSchedInRData, swpSchedBytes] at hs ⊢
  rw [har, hmv]
  exact hs

theorem SwpSchedInRData.congr_compat {ρ : Placement} {h h' : FullHdr}
    (hc : CompactCfgCompat h h') (hs : SwpSchedInRData ρ h) : SwpSchedInRData ρ h' := by
  dsimp only [SwpSchedInRData, swpSchedBytes] at hs ⊢
  rw [hc.arena_eq, hc.max_vars_eq]
  exact hs

theorem ArrayFieldTag.ptr_relocateFullHdr (h : FullHdr) (δ_in δ_data : BitVec 64)
    (a : ArrayFieldTag) :
    ArrayFieldTag.ptr (relocateFullHdr h δ_in δ_data) a = ArrayFieldTag.ptr h a + δ_data := by
  cases a <;> rfl

theorem expectedArrLen_relocateFullHdr (h : FullHdr) (δ_in δ_data : BitVec 64)
    (a : ArrayFieldTag) :
    expectedArrLen (relocateFullHdr h δ_in δ_data) a = expectedArrLen h a := by
  cases a <;> rfl

theorem AllDataArrsInRData.congr_cfgEq {ρ : Placement} {h h' : FullHdr} (hc : h.CfgEq h')
    (ha : AllDataArrsInRData ρ h) : AllDataArrsInRData ρ h' := by
  intro a
  dsimp only [DataArrInRData]
  rw [ArrayFieldTag.ptr_congr_hdr hc a, expectedArrLen_congr_hdr hc a]
  exact ha a

theorem AllDataArrsInRData.congr_compat {ρ : Placement} {h h' : FullHdr}
    (hc : CompactCfgCompat h h') (ha : AllDataArrsInRData ρ h) : AllDataArrsInRData ρ h' := by
  intro a
  dsimp only [DataArrInRData]
  rw [hc.ptr_eq a, hc.expectedArrLen_eq a]
  exact ha a

theorem InRData.relocate {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {p : BitVec 64} {len : Nat} (hin : InRData ρ₁ p len) :
    InRData ρ₂ (p + ρ₁.delta ρ₂ 2) len := by
  have hr2 : 2 < kissatRelocCfg.numRegions := by decide
  have hfit₁ := hvp.valid₁.fits 2 hr2
  have hfit₂ := hvp.valid₂.fits 2 hr2
  have hsz := hvp.sameSize 2 hr2
  have hlo : (ρ₁.base 2).toNat ≤ p.toNat := hin.1
  have hhi : p.toNat + len ≤ (ρ₁.base 2).toNat + ρ₁.size 2 := hin.2
  have hplt := p.isLt
  have hb1lt := (ρ₁.base 2).isLt
  obtain ⟨off, hoff_len, hp_eq⟩ :
      ∃ off : Nat, off + len ≤ ρ₁.size 2 ∧ p = ρ₁.base 2 + BitVec.ofNat 64 off :=
    ⟨p.toNat - (ρ₁.base 2).toNat, by omega, by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega⟩
  subst hp_eq
  have hp2 : ρ₁.base 2 + BitVec.ofNat 64 off + ρ₁.delta ρ₂ 2 =
      ρ₂.base 2 + BitVec.ofNat 64 off := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
      Placement.base_add_delta]
  rw [hp2]
  have hto : (ρ₂.base 2 + BitVec.ofNat 64 off).toNat = (ρ₂.base 2).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  dsimp only [InRData]
  rw [hto]
  omega

theorem DataArrInRData.relocate {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {h : FullHdr} {a : ArrayFieldTag} (ha : DataArrInRData ρ₁ h a) :
    DataArrInRData ρ₂ (relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) a := by
  dsimp only [DataArrInRData] at ha ⊢
  rw [ArrayFieldTag.ptr_relocateFullHdr, expectedArrLen_relocateFullHdr]
  exact ha.relocate hvp

theorem AllDataArrsInRData.relocate {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {h : FullHdr} (ha : AllDataArrsInRData ρ₁ h) :
    AllDataArrsInRData ρ₂ (relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) :=
  fun a => (ha a).relocate hvp

theorem SwpSchedInRData.relocate {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {h : FullHdr} (hs : SwpSchedInRData ρ₁ h) :
    SwpSchedInRData ρ₂ (relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) := by
  dsimp only [SwpSchedInRData]
  rw [swpSchedBytes_relocateFullHdr]
  have hshift :
      (relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)).arena -
        BitVec.ofNat 64 (swpSchedBytes h) =
      (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) + ρ₁.delta ρ₂ 2 := by
    change (h.arena + ρ₁.delta ρ₂ 2) - BitVec.ofNat 64 (swpSchedBytes h) = _
    bv_omega
  rw [hshift]
  exact InRData.relocate hvp hs

private theorem bv64_add_ofNat_toNat {b : BitVec 64} {n : Nat}
    (h : b.toNat + n < 2 ^ 64) : (b + BitVec.ofNat 64 n).toNat = b.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem valsBytes_ge (mx : Nat) : 2 * mx ≤ Internal.valsBytes mx := by
  unfold Internal.valsBytes; omega

private theorem markBytes_ge (mx : Nat) : mx ≤ Internal.markBytes mx := by
  unfold Internal.markBytes; omega

private theorem u32FullBytes_ge_4mx (mx : Nat) : 4 * mx ≤ Internal.u32FullBytes mx := by
  unfold Internal.u32FullBytes; omega

private theorem u32FullBytes_ge_4mx1 (mx : Nat) : 4 * (mx + 1) ≤ Internal.u32FullBytes mx := by
  unfold Internal.u32FullBytes; omega

private theorem fullMinDepthOf_eq (h : FullHdr) (hp : BitVec 64) (mx : Nat)
    (hpt : initPtrsUpd h hp mx = h) :
    h.min_depth.toNat = Internal.fullMinDepthOf mx := by
  have hmd : h.min_depth = (initPtrsUpd h hp mx).min_depth := congrArg FullHdr.min_depth hpt.symm
  dsimp only [initPtrsUpd] at hmd
  rw [hmd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold Internal.fullMinDepthOf; split <;> omega

private theorem initFixedPtrs_inRData (h : FullHdr) (hp : BitVec 64) (mx avail : Nat)
    (hfit : hp.toNat + avail < 2 ^ 64) (hmx : mx < 2 * dimacsBound)
    (hfx : Internal.fullFixedBytes mx ≤ avail)
    (hpt : initPtrsUpd h hp mx = h) (hmx_eq : h.max_vars.toNat = mx)
    {ρ : Placement} (hbase : ρ.base 2 = hp + 1152#64) (hend : avail ≤ 1152 + ρ.size 2)
    {a : ArrayFieldTag}
    (hna : a ≠ .arena ∧ a ≠ .watch_stk ∧ a ≠ .delayed ∧ a ≠ .red_refs ∧
      a ≠ .extend_stk ∧ a ≠ .scratch_buf) :
    DataArrInRData ρ h a := by
  have hr2_to : (ρ.base 2).toNat = hp.toNat + 1152 := by
    rw [hbase]; exact bv64_add_ofNat_toNat (by
      have := hfx; have : 1472 ≤ Internal.fullFixedBytes mx := by
        unfold Internal.fullFixedBytes; omega
      omega)
  have hvb := valsBytes_ge mx
  have hmb := markBytes_ge mx
  have hub0 := u32FullBytes_ge_4mx mx
  have hub1 := u32FullBytes_ge_4mx1 mx
  have hmd_eq := fullMinDepthOf_eq h hp mx hpt
  have hmax_lt : Internal.fullFixedBytes mx < 2 ^ 38 := by
    grind [Internal.fullFixedBytes, Internal.valsBytes, Internal.markBytes,
      Internal.u32FullBytes, Internal.fullMinDepthOf, dimacsBound]
  have hptr_eq : ∀ f : FullHdr → BitVec 64, f h = f (initPtrsUpd h hp mx) :=
    fun f => congrArg f hpt.symm
  dsimp only [DataArrInRData, InRData]
  have hp_fit : ∀ n, n ≤ Internal.fullFixedBytes mx → hp.toNat + n < 2 ^ 64 :=
    fun n hn => by omega
  have ha_cases : a = .values ∨ a = .walk_vals ∨ a = .lit_mark ∨ a = .mark ∨
      a = .phases ∨ a = .phases_target ∨ a = .phases_best ∨ a = .walk_best ∨
      a = .flags ∨ a = .level ∨ a = .reason ∨ a = .trail ∨ a = .trail_pos ∨
      a = .tmp_lits ∨ a = .heap ∨ a = .pos ∨ a = .min_clr ∨ a = .shrink_stk ∨
      a = .q_prev ∨ a = .q_next ∨ a = .q_stamp ∨ a = .frame_trail ∨ a = .frame_dec ∨
      a = .watch_vec ∨ a = .repr ∨ a = .wsort ∨ a = .work_stk1 ∨ a = .work_stk2 ∨
      a = .tarjan_mark ∨ a = .tarjan_reach ∨ a = .score ∨ a = .sim_sig ∨
      a = .min_stk ∨ a = .glue_used ∨ a = .last_learned := by
    cases a <;> simp_all
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [ArrayFieldTag.ptr, expectedArrLen, ArrayFieldTag.elemTy, Ty.bytes, Ty.size,
      hmx_eq, hmd_eq]
  all_goals
    first
    | rw [hptr_eq FullHdr.values]
    | rw [hptr_eq FullHdr.walk_vals]
    | rw [hptr_eq FullHdr.lit_mark]
    | rw [hptr_eq FullHdr.mark]
    | rw [hptr_eq FullHdr.phases]
    | rw [hptr_eq FullHdr.phases_target]
    | rw [hptr_eq FullHdr.phases_best]
    | rw [hptr_eq FullHdr.walk_best]
    | rw [hptr_eq FullHdr.flags]
    | rw [hptr_eq FullHdr.level]
    | rw [hptr_eq FullHdr.reason]
    | rw [hptr_eq FullHdr.trail]
    | rw [hptr_eq FullHdr.trail_pos]
    | rw [hptr_eq FullHdr.tmp_lits]
    | rw [hptr_eq FullHdr.heap]
    | rw [hptr_eq FullHdr.pos]
    | rw [hptr_eq FullHdr.min_clr]
    | rw [hptr_eq FullHdr.shrink_stk]
    | rw [hptr_eq FullHdr.q_prev]
    | rw [hptr_eq FullHdr.q_next]
    | rw [hptr_eq FullHdr.q_stamp]
    | rw [hptr_eq FullHdr.frame_trail]
    | rw [hptr_eq FullHdr.frame_dec]
    | rw [hptr_eq FullHdr.watch_vec]
    | rw [hptr_eq FullHdr.repr]
    | rw [hptr_eq FullHdr.wsort]
    | rw [hptr_eq FullHdr.work_stk1]
    | rw [hptr_eq FullHdr.work_stk2]
    | rw [hptr_eq FullHdr.tarjan_mark]
    | rw [hptr_eq FullHdr.tarjan_reach]
    | rw [hptr_eq FullHdr.score]
    | rw [hptr_eq FullHdr.sim_sig]
    | rw [hptr_eq FullHdr.min_stk]
    | rw [hptr_eq FullHdr.glue_used]
    | rw [hptr_eq FullHdr.last_learned]
  all_goals
    dsimp only [initPtrsUpd]
    have hfx_unfold : Internal.fullFixedBytes mx =
        1472 + 3 * Internal.valsBytes mx + 5 * Internal.markBytes mx +
          16 * Internal.u32FullBytes mx + 80 * mx + 8 * Internal.fullMinDepthOf mx := rfl
    grind

private theorem initDynPtrs_inRData (h : FullHdr) (hp : BitVec 64) (avail : Nat)
    (hfit : hp.toNat + avail < 2 ^ 64)
    (hsize : Internal.fullFixedBytes h.max_vars.toNat + 4 * h.arena_cap.toNat + 4 * h.wcap.toNat +
      12 * h.delayed_cap.toNat + 4 * h.red_cap.toNat +
      4 * h.extend_cap.toNat + 4 * h.scratch_cap.toNat ≤ avail)
    (hpt : initPtrsUpd h hp h.max_vars.toNat = h)
    (hws_eq : h.watch_stk = h.arena + BitVec.ofNat 64 (4 * h.arena_cap.toNat))
    (hdel_eq : h.delayed = h.watch_stk + BitVec.ofNat 64 (4 * h.wcap.toNat))
    (hred_eq : h.red_refs = h.delayed + BitVec.ofNat 64 (12 * h.delayed_cap.toNat))
    (hext_eq : h.extend_stk = h.red_refs + BitVec.ofNat 64 (4 * h.red_cap.toNat))
    (hscr_eq : h.scratch_buf = h.extend_stk + BitVec.ofNat 64 (4 * h.extend_cap.toNat))
    {ρ : Placement} (hbase : ρ.base 2 = hp + 1152#64) (hend : avail ≤ 1152 + ρ.size 2)
    {a : ArrayFieldTag}
    (ha : a = .arena ∨ a = .watch_stk ∨ a = .delayed ∨ a = .red_refs ∨
      a = .extend_stk ∨ a = .scratch_buf) :
    DataArrInRData ρ h a := by
  have hfx_unfold : Internal.fullFixedBytes h.max_vars.toNat =
      1472 + 3 * Internal.valsBytes h.max_vars.toNat + 5 * Internal.markBytes h.max_vars.toNat +
        16 * Internal.u32FullBytes h.max_vars.toNat + 80 * h.max_vars.toNat +
        8 * Internal.fullMinDepthOf h.max_vars.toNat := rfl
  have harena_off : h.arena = hp + BitVec.ofNat 64 (Internal.fullFixedBytes h.max_vars.toNat) := by
    have hp_ar := congrArg FullHdr.arena hpt.symm
    rw [hp_ar]
    dsimp only [initPtrsUpd]
    apply BitVec.eq_of_toNat_eq
    grind
  have hfx_ge : 1472 ≤ Internal.fullFixedBytes h.max_vars.toNat := by omega
  have har_to : h.arena.toNat = hp.toNat + Internal.fullFixedBytes h.max_vars.toNat := by
    rw [harena_off]; exact bv64_add_ofNat_toNat (by omega)
  have hws_to : h.watch_stk.toNat = h.arena.toNat + 4 * h.arena_cap.toNat := by
    rw [hws_eq]; exact bv64_add_ofNat_toNat (by omega)
  have hdel_to : h.delayed.toNat = h.watch_stk.toNat + 4 * h.wcap.toNat := by
    rw [hdel_eq]; exact bv64_add_ofNat_toNat (by omega)
  have hred_to : h.red_refs.toNat = h.delayed.toNat + 12 * h.delayed_cap.toNat := by
    rw [hred_eq]; exact bv64_add_ofNat_toNat (by omega)
  have hext_to : h.extend_stk.toNat = h.red_refs.toNat + 4 * h.red_cap.toNat := by
    rw [hext_eq]; exact bv64_add_ofNat_toNat (by omega)
  have hscr_to : h.scratch_buf.toNat = h.extend_stk.toNat + 4 * h.extend_cap.toNat := by
    rw [hscr_eq]; exact bv64_add_ofNat_toNat (by omega)
  have hr2_to : (ρ.base 2).toNat = hp.toNat + 1152 := by
    rw [hbase]; exact bv64_add_ofNat_toNat (by omega)
  dsimp only [DataArrInRData, InRData]
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ArrayFieldTag.ptr, expectedArrLen, ArrayFieldTag.elemTy, Ty.bytes, Ty.size] <;>
    omega

theorem AllDataArrsInRData_of_initStateHdrOk {ρ : Placement} {hd : FullHdr}
    {hdr_addr cnf_ptr fuel : BitVec 64} {avail j : Nat} {cnfBytes rest : List UInt8}
    (hbase : ρ.base 2 = hdr_addr + 1152#64) (hend : avail ≤ 1152 + ρ.size 2)
    (hs : InitStateHdrOk hd hdr_addr avail cnf_ptr cnfBytes j rest fuel) :
    AllDataArrsInRData ρ hd := by
  intro a
  by_cases ha : a = .arena ∨ a = .watch_stk ∨ a = .delayed ∨ a = .red_refs ∨
      a = .extend_stk ∨ a = .scratch_buf
  · exact initDynPtrs_inRData hd hdr_addr avail hs.hp_fit
      hs.hsize hs.ptrs_eq hs.watch_stk_eq hs.delayed_eq hs.red_refs_eq hs.extend_stk_eq
      hs.scratch_buf_eq hbase hend ha
  · have hfx : Internal.fullFixedBytes hd.max_vars.toNat ≤ avail := by have := hs.hsize; omega
    have hna : a ≠ .arena ∧ a ≠ .watch_stk ∧ a ≠ .delayed ∧ a ≠ .red_refs ∧
        a ≠ .extend_stk ∧ a ≠ .scratch_buf :=
      ⟨fun h => ha (.inl h), fun h => ha (.inr (.inl h)), fun h => ha (.inr (.inr (.inl h))),
       fun h => ha (.inr (.inr (.inr (.inl h)))),
       fun h => ha (.inr (.inr (.inr (.inr (.inl h))))),
       fun h => ha (.inr (.inr (.inr (.inr (.inr h)))))⟩
    exact initFixedPtrs_inRData hd hdr_addr hd.max_vars.toNat avail hs.hp_fit hs.max_vars_lt
      hfx hs.ptrs_eq rfl hbase hend hna

theorem AllDataArrsInRData_of_initWorkspaceHdrOk {ρ : Placement} {h : FullHdr}
    {hp cnf_ptr fuel : BitVec 64} {availHdr j : Nat} {cnfBytes rest : List UInt8}
    (hbase : ρ.base 2 = hp + 1152#64) (hend : availHdr ≤ 1152 + ρ.size 2)
    (hs : InitWorkspaceHdrOk h hp availHdr cnf_ptr cnfBytes j rest fuel) :
    AllDataArrsInRData ρ h := by
  intro a
  by_cases ha : a = .arena ∨ a = .watch_stk ∨ a = .delayed ∨ a = .red_refs ∨
      a = .extend_stk ∨ a = .scratch_buf
  · exact initDynPtrs_inRData h hp availHdr hs.hp_fit
      hs.hsize hs.ptrs_eq hs.watch_stk_eq hs.delayed_eq hs.red_refs_eq hs.extend_stk_eq
      hs.scratch_buf_eq hbase hend ha
  · have hfx : Internal.fullFixedBytes h.max_vars.toNat ≤ availHdr := by
      have := hs.hsize; omega
    have hna : a ≠ .arena ∧ a ≠ .watch_stk ∧ a ≠ .delayed ∧ a ≠ .red_refs ∧
        a ≠ .extend_stk ∧ a ≠ .scratch_buf :=
      ⟨fun h => ha (.inl h), fun h => ha (.inr (.inl h)), fun h => ha (.inr (.inr (.inl h))),
       fun h => ha (.inr (.inr (.inr (.inl h)))),
       fun h => ha (.inr (.inr (.inr (.inr (.inl h))))),
       fun h => ha (.inr (.inr (.inr (.inr (.inr h)))))⟩
    exact initFixedPtrs_inRData h hp h.max_vars.toNat availHdr hs.hp_fit hs.max_vars_lt
      hfx hs.ptrs_eq rfl hbase hend hna

private theorem swpSchedInRData_of_initPtrs (h : FullHdr) (hp : BitVec 64) (avail : Nat)
    (hfit : hp.toNat + avail < 2 ^ 64) (hmx : h.max_vars.toNat < 2 * dimacsBound)
    (hfx : Internal.fullFixedBytes h.max_vars.toNat ≤ avail)
    (hpt : initPtrsUpd h hp h.max_vars.toNat = h)
    {ρ : Placement} (hbase : ρ.base 2 = hp + 1152#64) (hend : avail ≤ 1152 + ρ.size 2) :
    SwpSchedInRData ρ h := by
  let mx := h.max_vars.toNat
  have hfx' : Internal.fullFixedBytes mx ≤ avail := hfx
  have hfx_unfold : Internal.fullFixedBytes mx =
      1472 + 3 * Internal.valsBytes mx + 5 * Internal.markBytes mx +
        16 * Internal.u32FullBytes mx + 80 * mx + 8 * Internal.fullMinDepthOf mx := rfl
  have hmax_lt : Internal.fullFixedBytes mx < 2 ^ 38 := by
    grind [Internal.fullFixedBytes, Internal.valsBytes, Internal.markBytes,
      Internal.u32FullBytes, Internal.fullMinDepthOf, dimacsBound]
  have harena_eq : h.arena = hp + BitVec.ofNat 64 (Internal.fullFixedBytes mx) := by
    have h1 := congrArg FullHdr.arena hpt.symm
    rw [h1]; dsimp only [initPtrsUpd]; apply BitVec.eq_of_toNat_eq; grind
  have hswp_eq : swpSchedBytes h = Internal.u32FullBytes mx := rfl
  have hsub_eq : h.arena - BitVec.ofNat 64 (swpSchedBytes h) =
      hp + BitVec.ofNat 64 (Internal.fullFixedBytes mx - Internal.u32FullBytes mx) := by
    rw [harena_eq, hswp_eq]; apply BitVec.eq_of_toNat_eq; grind
  have hsub_to : (h.arena - BitVec.ofNat 64 (swpSchedBytes h)).toNat =
      hp.toNat + (Internal.fullFixedBytes mx - Internal.u32FullBytes mx) := by
    rw [hsub_eq]; exact bv64_add_ofNat_toNat (by omega)
  have hr2_to : (ρ.base 2).toNat = hp.toNat + 1152 := by
    rw [hbase]; exact bv64_add_ofNat_toNat (by omega)
  dsimp only [SwpSchedInRData, InRData]
  rw [hsub_to, hswp_eq]
  omega

theorem SwpSchedInRData_of_initStateHdrOk {ρ : Placement} {hd : FullHdr}
    {hdr_addr cnf_ptr fuel : BitVec 64} {avail j : Nat} {cnfBytes rest : List UInt8}
    (hbase : ρ.base 2 = hdr_addr + 1152#64) (hend : avail ≤ 1152 + ρ.size 2)
    (hs : InitStateHdrOk hd hdr_addr avail cnf_ptr cnfBytes j rest fuel) :
    SwpSchedInRData ρ hd :=
  swpSchedInRData_of_initPtrs hd hdr_addr avail hs.hp_fit hs.max_vars_lt
    (by have := hs.hsize; omega) hs.ptrs_eq hbase hend

theorem SwpSchedInRData_of_initWorkspaceHdrOk {ρ : Placement} {h : FullHdr}
    {hp cnf_ptr fuel : BitVec 64} {availHdr j : Nat} {cnfBytes rest : List UInt8}
    (hbase : ρ.base 2 = hp + 1152#64) (hend : availHdr ≤ 1152 + ρ.size 2)
    (hs : InitWorkspaceHdrOk h hp availHdr cnf_ptr cnfBytes j rest fuel) :
    SwpSchedInRData ρ h :=
  swpSchedInRData_of_initPtrs h hp availHdr hs.hp_fit hs.max_vars_lt
    (by have := hs.hsize; omega) hs.ptrs_eq hbase hend

/-! ## 2. Pure `relocateFullHdr` Invariance Lemmas -/

theorem m6Geom_relocate {ρ₂ : Placement} {hp₂ : BitVec 64} {ext : List (BitVec 64)}
    (hV₂ : ValidPlacement kissatRelocCfg ρ₂) (hhp₂ : hp₂ = ρ₂.base 1 + 2304#64)
    (hm6 : ext.length = 288) : M6Geom hp₂ ext := by
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
  have hsz1 : 3456 ≤ ρ₂.size 1 := hV₂.structSize 1 hr1 fullM6HdrDesc hsd1
  have hto : hp₂.toNat = (ρ₂.base 1).toNat + 2304 := by
    rw [hhp₂]; exact hV₂.add_ofNat_toNat hr1 (by omega)
  exact ⟨by omega, hm6⟩

theorem denseHdrBounds_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    (hb : DenseHdrBounds h) : DenseHdrBounds (relocateFullHdr h δ_in δ_data) :=
  ⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le, hb.arena_len_le,
   hb.wlen_le, hb.trail_end_le, hb.propagated_le⟩

theorem searchHdrBounds_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    (hb : SearchHdrBounds h) : SearchHdrBounds (relocateFullHdr h δ_in δ_data) :=
  ⟨denseHdrBounds_relocate h δ_in δ_data hb.dense, hb.tmp_len_le, hb.min_clr_len_le,
   hb.mv_lt, hb.nc_lt, hb.bva_sum, hb.delayed_cap_lt, hb.red_cap_lt, hb.extend_cap_lt,
   hb.scratch_cap_lt⟩

theorem parseHdrBounds_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    (hb : ParseHdrBounds h) : ParseHdrBounds (relocateFullHdr h δ_in δ_data) :=
  ⟨denseHdrBounds_relocate h δ_in δ_data hb.dense, hb.mv_lt, hb.mv_le_max, hb.nc_lt,
   hb.delayed_cap_lt, hb.extend_cap_lt, hb.extend_len_le, hb.tmp_len_le⟩

theorem extendStackOk_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    {vals : List (BitVec 8)} {fl ext : List (BitVec 32)}
    (hok : ExtendStackOk h vals fl ext) :
    ExtendStackOk (relocateFullHdr h δ_in δ_data) vals fl ext :=
  ⟨hok.vals_len, hok.fl_len, hok.ext_len, hok.el_le, hok.mv_bound, hok.ec_bound⟩

theorem arrLensOk_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) : ArrLensOk (relocateFullHdr h δ_in δ_data) as vs := by
  intro a ha
  rw [expectedArrLen_relocateFullHdr]
  exact hl a ha

theorem parseMarksZero_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    {mrk lm : List (BitVec 8)}
    (hm : ParseMarksZero h mrk lm) : ParseMarksZero (relocateFullHdr h δ_in δ_data) mrk lm := hm

theorem coreWitnessInv_relocate {F0 : CNF Nat} {F_cur : List (List Nat)}
    (h : FullHdr) (δ_in δ_data : BitVec 64) {vs : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur (relocateFullHdr h δ_in δ_data) vs :=
  ⟨hw.ext_sound, hw.inconsistent_sound, hw.arena, hw.watches, hw.cur_level_le,
   hw.trail_lits_lt, hw.trail_vars_nodup, hw.vals_domain, hw.vals_neg_iff, hw.trail_vals_true,
   hw.vals_pos_on_trail, hw.vals_lvl_le, hw.dec_earliest, hw.levels_inhabited,
   hw.vals_level0_sound, hw.trail_pos_inv, hw.vals_level0_rsn_none, hw.frame_trail_lt,
   hw.frame_trail_mono, hw.frame_trail_before_lt, hw.reason_inv, hw.reason_lit_mem, hw.srch_ok⟩

theorem searchSparseInvW_relocate {F0 : CNF Nat} {F_cur : List (List Nat)}
    (h : FullHdr) (δ_in δ_data : BitVec 64) {vs : ArrVals}
    (hw : SearchSparseInvW F0 F_cur h vs) :
    SearchSparseInvW F0 F_cur (relocateFullHdr h δ_in δ_data) vs :=
  ⟨coreWitnessInv_relocate h δ_in δ_data hw.witness, hw.watch_ok, hw.frame_dec_ok,
   hw.marks_clear, hw.arena_nodup, hw.last_learned, hw.extend_len_le, hw.dense_zero,
   hw.swp_sched_len_le⟩

theorem searchSparseInv_relocate {F0 : CNF Nat}
    (h : FullHdr) (δ_in δ_data : BitVec 64) {vs : ArrVals}
    (hs : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 (relocateFullHdr h δ_in δ_data) vs := by
  obtain ⟨F_cur, hw⟩ := hs
  exact ⟨F_cur, searchSparseInvW_relocate h δ_in δ_data hw⟩

theorem parseSparseInvW_relocate {F0 : CNF Nat} {F_cur : List (List Nat)}
    (h : FullHdr) (δ_in δ_data : BitVec 64) {vs : ArrVals}
    (hw : ParseSparseInvW F0 F_cur h vs) :
    ParseSparseInvW F0 F_cur (relocateFullHdr h δ_in δ_data) vs :=
  ⟨coreWitnessInv_relocate h δ_in δ_data hw.witness, hw.watch_ok, hw.cur_level_zero,
   hw.marks_clear, hw.arena_nodup, hw.last_learned, hw.extend_len_le, hw.dense_zero⟩

theorem parseSparseInv_relocate {F0 : CNF Nat}
    (h : FullHdr) (δ_in δ_data : BitVec 64) {vs : ArrVals}
    (hs : ParseSparseInv F0 h vs) :
    ParseSparseInv F0 (relocateFullHdr h δ_in δ_data) vs := by
  obtain ⟨F_cur, hw⟩ := hs
  exact ⟨F_cur, parseSparseInvW_relocate h δ_in δ_data hw⟩

private def relocateFullHdrCfg (c : FullHdrCfg) (δ_data : BitVec 64) : FullHdrCfg :=
  { c with
    values := c.values + δ_data, mark := c.mark + δ_data, level := c.level + δ_data,
    reason := c.reason + δ_data, trail := c.trail + δ_data, watch_vec := c.watch_vec + δ_data,
    arena := c.arena + δ_data, watch_stk := c.watch_stk + δ_data, delayed := c.delayed + δ_data,
    tmp_lits := c.tmp_lits + δ_data, heap := c.heap + δ_data, pos := c.pos + δ_data,
    score := c.score + δ_data, phases := c.phases + δ_data, min_stk := c.min_stk + δ_data,
    min_clr := c.min_clr + δ_data, trail_pos := c.trail_pos + δ_data,
    q_prev := c.q_prev + δ_data, q_next := c.q_next + δ_data, q_stamp := c.q_stamp + δ_data,
    phases_target := c.phases_target + δ_data, phases_best := c.phases_best + δ_data,
    wsort := c.wsort + δ_data, shrink_stk := c.shrink_stk + δ_data,
    red_refs := c.red_refs + δ_data, glue_used := c.glue_used + δ_data,
    flags := c.flags + δ_data, lit_mark := c.lit_mark + δ_data, repr := c.repr + δ_data,
    sim_sig := c.sim_sig + δ_data, frame_trail := c.frame_trail + δ_data,
    frame_dec := c.frame_dec + δ_data, work_stk1 := c.work_stk1 + δ_data,
    work_stk2 := c.work_stk2 + δ_data, tarjan_mark := c.tarjan_mark + δ_data,
    tarjan_reach := c.tarjan_reach + δ_data, walk_vals := c.walk_vals + δ_data,
    walk_best := c.walk_best + δ_data, extend_stk := c.extend_stk + δ_data,
    scratch_buf := c.scratch_buf + δ_data, last_learned := c.last_learned + δ_data }

theorem compactCfgCompat_relocate {h h' : FullHdr} (δ_in δ_data : BitVec 64)
    (hc : CompactCfgCompat h h') :
    CompactCfgCompat (relocateFullHdr h δ_in δ_data) (relocateFullHdr h' δ_in δ_data) := by
  refine ⟨?_, hc.mv_le, hc.bva_upd⟩
  exact congrArg (fun c => relocateFullHdrCfg c δ_data) hc.cfg_eq

/-! ## 3. Generic `MemRel` Stripping, Extraction & Transfer Helpers -/

private theorem bv64_add_ofNat_assoc (b : BitVec 64) (m n : Nat) :
    (b + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = b + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem kissatRelocCfg_numRegions : kissatRelocCfg.numRegions = 3 := rfl

private theorem fullM6HdrDesc_slotKind_ge288 {q : Nat} (hq : fullM6HdrDesc.slotKind q ≠ .scal) :
    288 ≤ q ∧ q < 432 := by
  have hbd := StructDesc.slotKind_ne_scal_bounds hq
  have hlt : q < 432 := by dsimp only [fullM6HdrDesc] at hbd; omega
  by_cases h288 : q < 288
  · exfalso
    unfold fullM6HdrDesc StructDesc.slotKind at hq
    have hq8 : 8 * q + 8 ≤ 3456 := by omega
    simp only [hq8, ↓reduceIte] at hq
    have hfind : ∀ (qs : List Nat) (t : Trie CellKind) (k : Nat),
        k < 288 →
        (qs.foldl (fun acc x => acc.insert (288 + x) (.ptr 2 false)) t).find? k = t.find? k := by
      intro qs
      induction qs with
      | nil => intros; rfl
      | cons x xs ih =>
        intro t k hk
        simp only [List.foldl_cons]
        rw [ih _ k hk, Trie.find?_insert_ne t (.ptr 2 false) (by omega)]
    have hnone : fullM6HdrPtrCells.find? q = none := by
      unfold fullM6HdrPtrCells
      rw [hfind _ _ q h288,
        Trie.find?_insert_ne Trie.empty (i := 290) (j := q) (CellKind.ptrSlack 0 8) (by omega),
        Trie.find?_empty]
    simp [hnone] at hq
  · exact ⟨Nat.le_of_not_lt h288, hlt⟩

private theorem fullM6HdrDesc_slotKind_cases (q : Nat) :
    (fullM6HdrDesc.slotKind q = .scal) ∨
    (q = 290 ∧ fullM6HdrDesc.slotKind q = .ptrSlack 0 8) ∨
    (288 ≤ q ∧ q < 432 ∧ q ≠ 290 ∧ fullM6HdrDesc.slotKind q = .ptr 2 false) := by
  by_cases hsc : fullM6HdrDesc.slotKind q = .scal
  · exact .inl hsc
  · obtain ⟨hlo, hhi⟩ := fullM6HdrDesc_slotKind_ge288 hsc
    unfold fullM6HdrDesc StructDesc.slotKind at hsc ⊢
    have hq8 : 8 * q + 8 ≤ 3456 := by omega
    simp only [hq8, ↓reduceIte] at hsc ⊢
    have hfind : ∀ (qs : List Nat) (t : Trie CellKind) (k : Nat),
        (qs.foldl (fun acc x => acc.insert (288 + x) (.ptr 2 false)) t).find? k =
          if qs.any (fun x => 288 + x == k) then some (.ptr 2 false) else t.find? k := by
      intro qs
      induction qs with
      | nil => intro t k; rfl
      | cons x xs ih =>
        intro t k
        simp only [List.foldl_cons, List.any_cons]
        rw [ih]
        by_cases h1 : xs.any (fun x' => 288 + x' == k) = true
        · simp [h1]
        · simp only [Bool.not_eq_true] at h1
          simp only [h1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hq : 288 + x = k
          · subst hq; simp [Trie.find?_insert_self]
          · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte]
            exact Trie.find?_insert_ne t (.ptr 2 false) (Ne.symm hq)
    have hmem2 : ∀ x ∈ fullHdrDataPtrQs, x ≠ 2 := by decide
    cases hfd : fullM6HdrPtrCells.find? q with
    | none => simp [hfd] at hsc
    | some ck =>
      unfold fullM6HdrPtrCells at hfd
      rw [hfind] at hfd
      split at hfd
      · next hany =>
        cases hfd
        obtain ⟨x, hx_mem, hx_eq⟩ := List.any_eq_true.mp hany
        simp only [beq_iff_eq] at hx_eq
        have hne2 : x ≠ 2 := hmem2 x hx_mem
        exact .inr (.inr ⟨hlo, hhi, by omega, rfl⟩)
      · by_cases hq290 : q = 290
        · subst hq290
          rw [Trie.find?_insert_self] at hfd; cases hfd
          exact .inr (.inl ⟨rfl, rfl⟩)
        · rw [Trie.find?_insert_ne Trie.empty (i := 290) (j := q)
            (CellKind.ptrSlack 0 8) (by omega), Trie.find?_empty] at hfd
          cases hfd

private theorem mem_At_inRegion {cfg : RelocCfg} {ρ : Placement} (_hV : ValidPlacement cfg ρ)
    {r : RegionId} (_hr : r < cfg.numRegions) {off : Nat} {bs : List UInt8}
    (hoff : off + bs.length ≤ ρ.size r) {p : BitVec 64}
    (hp : p ∈ bs.At (ρ.base r + BitVec.ofNat 64 off)) :
    inRegion ρ r p := by
  rw [mem_At_iff] at hp
  rcases hp with ⟨i, hi, rfl⟩
  rw [bv64_add_ofNat_assoc]
  exact ⟨off + i, by omega, rfl⟩

private theorem toBytes8_ofBytes_ofInt' {bs : List UInt8} (hlen : bs.length = 8) :
    Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt = bs := by
  have h1 : Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt =
      Int.toBytes 8 (Int.ofBytes bs) := by
    rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := Int.ofBytes bs)]
    congr 1
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    have hpos : (0 : Int) < 2 ^ 64 := by decide
    have hx : ((BitVec.ofInt 64 (Int.ofBytes bs)).toNat : Int) =
        Int.ofBytes bs % (2 ^ 64 : Int) := by
      rw [BitVec.toNat_ofInt]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
    rw [hx]
    cases (BitVec.ofInt 64 (Int.ofBytes bs)).msb <;> omega
  rw [h1, ← hlen, Int.toBytes_ofBytes_all]

private theorem memRel_erase_block {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < kissatRelocCfg.numRegions) {off : Nat} {bs₁ bs₂ : List UInt8}
    (hlen : bs₁.length = bs₂.length) (hoff : off + bs₁.length ≤ ρ₁.size r)
    (hget2 : ∀ (i : Nat) (hi : i < bs₂.length),
      m₂.get? ((ρ₂.base r + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) = some bs₂[i])
    (hptr_slot : ∀ q : Nat, fullM6HdrDesc.slotKind q ≠ .scal →
      (r = 1 ∧ off ≤ 8 * q ∧ 8 * q < off + bs₁.length) ∨
      (∀ k < 8, r ≠ 1 ∨ 8 * q + k < off ∨ off + bs₁.length ≤ 8 * q + k))
    {Q_rem : Mem 64 → Prop}
    (h1 : (Eq (bs₁.At (ρ₁.base r + BitVec.ofNat 64 off)) ⋆ Q_rem) m₁) :
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (Eq (bs₂.At (ρ₂.base r + BitVec.ofNat 64 off)) ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  rw [sep_iff] at h1
  rcases h1 with ⟨_, rf₁, hu1, hdj1, rfl, hqrem⟩
  let p₁ := ρ₁.base r + BitVec.ofNat 64 off
  let p₂ := ρ₂.base r + BitVec.ofNat 64 off
  have hsz := hvp.sameSize r hr
  have hfit₁ : bs₁.length ≤ 2 ^ 64 := by have := hvp.valid₁.fits r hr; omega
  have hfit₂ : bs₂.length ≤ 2 ^ 64 := hlen ▸ hfit₁
  let rf₂ : Mem 64 := m₂.filter fun k _ => decide (k ∉ bs₂.At p₂)
  have hu2 : (bs₂.At p₂).union rf₂ = m₂ := by
    apply Std.ExtHashMap.ext_getElem?
    intro p; rw [union_eq, getElem?_union]
    by_cases hp : p ∈ bs₂.At p₂
    · rw [mem_At_iff] at hp; rcases hp with ⟨i, hi, rfl⟩
      have hga : (bs₂.At p₂)[p₂ + BitVec.ofNat 64 i]? = some bs₂[i] := by
        rw [← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx bs₂ p₂ i (by omega) hfit₂,
          List.getElem?_eq_getElem hi]
      have hnot : p₂ + BitVec.ofNat 64 i ∉ rf₂ := by
        intro hmem
        simp only [rf₂, Std.ExtHashMap.mem_filter, Std.ExtHashMap.getKey_eq,
          decide_eq_true_eq] at hmem
        exact hmem.2 ((mem_At_iff bs₂ p₂ _).mpr ⟨i, hi, rfl⟩)
      rw [hga, Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or]
      exact (hget2 i hi).symm
    · rw [Std.ExtHashMap.getElem?_eq_none hp, Option.or_none]
      dsimp only [rf₂]; rw [Std.ExtHashMap.getElem?_filter]
      simp only [Std.ExtHashMap.getKey_eq, hp, not_false_eq_true, decide_true]
      cases m₂[p]? <;> rfl
  have hdj2 : (bs₂.At p₂).inter rf₂ = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro p; rw [inter_eq, mem_inter_iff]; rintro ⟨h1p, h2p⟩
    simp only [rf₂, Std.ExtHashMap.mem_filter, Std.ExtHashMap.getKey_eq,
      decide_eq_true_eq] at h2p
    exact h2p.2 h1p
  have hr1_out : ∀ p, p ∉ bs₁.At p₁ → rf₁.get? p = m₁.get? p := by
    intro p hp; rw [← hu1]; change rf₁[p]? = ((bs₁.At p₁).union rf₁)[p]?
    rw [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hp, Option.or_none]
  have hr1_in : ∀ p, p ∈ bs₁.At p₁ → rf₁.get? p = none := by
    intro p hp; apply Std.ExtHashMap.getElem?_eq_none; intro hmr
    have hbot := eq_empty_iff_forall_not_mem.mp hdj1 p
    rw [inter_eq, mem_inter_iff] at hbot; exact hbot ⟨hp, hmr⟩
  have hr2_out : ∀ p, p ∉ bs₂.At p₂ → rf₂.get? p = m₂.get? p := by
    intro p hp; dsimp only [rf₂]; change (m₂.filter _)[p]? = m₂[p]?
    rw [Std.ExtHashMap.getElem?_filter]
    simp only [Std.ExtHashMap.getKey_eq, hp, not_false_eq_true, decide_true]
    cases m₂[p]? <;> rfl
  have hr2_in : ∀ p, p ∈ bs₂.At p₂ → rf₂.get? p = none := by
    intro p hp; apply Std.ExtHashMap.getElem?_eq_none; intro hmem
    simp only [rf₂, Std.ExtHashMap.mem_filter, Std.ExtHashMap.getKey_eq,
      decide_eq_true_eq] at hmem
    exact hmem.2 hp
  have hin_at_iff : ∀ (ρ : Placement) (hV : ValidPlacement kissatRelocCfg ρ)
      (bs : List UInt8) (hsz_r : off + bs.length ≤ ρ.size r)
      {r' : RegionId} (hr' : r' < kissatRelocCfg.numRegions)
      {off' : Nat} (hoff' : off' < ρ.size r'),
      ρ.base r' + BitVec.ofNat 64 off' ∈ bs.At (ρ.base r + BitVec.ofNat 64 off) ↔
        (r' = r ∧ off ≤ off' ∧ off' < off + bs.length) := by
    intro ρ hV bs hsz_r r' hr' off' hoff'
    rw [mem_At_iff]; constructor
    · rintro ⟨i, hi, heq⟩; rw [bv64_add_ofNat_assoc] at heq
      by_cases hreq : r' = r
      · subst hreq; have hinj := hV.add_ofNat_inj hr' (by omega) (by omega) heq
        exact ⟨rfl, by omega, by omega⟩
      · exact False.elim (hV.disjoint r' hr' r hr hreq (ρ.base r' + BitVec.ofNat 64 off')
          ⟨off', hoff', rfl⟩ ⟨off + i, by omega, heq⟩)
    · rintro ⟨rfl, hlo, hhi⟩
      exact ⟨off' - off, by omega, by
        rw [bv64_add_ofNat_assoc, show off + (off' - off) = off' by omega]⟩
  have hmem_rel : MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ :=
    { dom₁ := fun p hp => by
        by_cases h : p ∈ bs₁.At p₁
        · rw [hr1_in p h] at hp; cases hp
        · rw [hr1_out p h] at hp; exact hm.dom₁ p hp
      dom₂ := fun p hp => by
        by_cases h : p ∈ bs₂.At p₂
        · rw [hr2_in p h] at hp; cases hp
        · rw [hr2_out p h] at hp; exact hm.dom₂ p hp
      mappedEq := fun r' hr' off' hoff' => by
        have hsz' := hvp.sameSize r' hr'
        by_cases hband : r' = r ∧ off ≤ off' ∧ off' < off + bs₁.length
        · have h1i := (hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hoff').mpr hband
          have h2i := (hin_at_iff ρ₂ hvp.valid₂ bs₂ (by rw [← hlen, ← hsz]; exact hoff) hr'
            (hsz' ▸ hoff')).mpr (by rw [← hlen]; exact hband)
          rw [hr1_in _ h1i, hr2_in _ h2i]
        · have h1n : ρ₁.base r' + BitVec.ofNat 64 off' ∉ bs₁.At p₁ :=
            fun h => hband ((hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hoff').mp h)
          have h2n : ρ₂.base r' + BitVec.ofNat 64 off' ∉ bs₂.At p₂ := fun h => by
            have := (hin_at_iff ρ₂ hvp.valid₂ bs₂ (by rw [← hlen, ← hsz]; exact hoff) hr'
              (hsz' ▸ hoff')).mp h
            rw [← hlen] at this; exact hband this
          rw [hr1_out _ h1n, hr2_out _ h2n]; exact hm.mappedEq r' hr' off' hoff'
      scalarBytes := fun r' hr' off' hoff' hsc => by
        have hsz' := hvp.sameSize r' hr'
        by_cases hband : r' = r ∧ off ≤ off' ∧ off' < off + bs₁.length
        · have h1i := (hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hoff').mpr hband
          have h2i := (hin_at_iff ρ₂ hvp.valid₂ bs₂ (by rw [← hlen, ← hsz]; exact hoff) hr'
            (hsz' ▸ hoff')).mpr (by rw [← hlen]; exact hband)
          rw [hr1_in _ h1i, hr2_in _ h2i]
        · have h1n : ρ₁.base r' + BitVec.ofNat 64 off' ∉ bs₁.At p₁ :=
            fun h => hband ((hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hoff').mp h)
          have h2n : ρ₂.base r' + BitVec.ofNat 64 off' ∉ bs₂.At p₂ := fun h => by
            have := (hin_at_iff ρ₂ hvp.valid₂ bs₂ (by rw [← hlen, ← hsz]; exact hoff) hr'
              (hsz' ▸ hoff')).mp h
            rw [← hlen] at this; exact hband this
          rw [hr1_out _ h1n, hr2_out _ h2n]; exact hm.scalarBytes r' hr' off' hoff' hsc
      ptrSlots := fun r' hr' sd hsd q hq v₁ v₂ hl1 hl2 => by
        have hr1_eq : r' = 1 := by
          dsimp only [kissatRelocCfg_numRegions] at hr'
          match r' with
          | 0 => cases hsd
          | 1 => rfl
          | 2 => cases hsd
          | n + 3 => omega
        subst hr1_eq
        have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
        rw [hsd1, Option.some.injEq] at hsd; subst hsd
        obtain ⟨hlo, hhi⟩ := fullM6HdrDesc_slotKind_ge288 hq
        have hsz1_1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc hsd1
        have hsz2_1 := hvp.valid₂.structSize 1 (by decide) fullM6HdrDesc hsd1
        dsimp only [fullM6HdrDesc] at hsz1_1 hsz2_1
        have hsz2r : off + bs₂.length ≤ ρ₂.size r := by rw [← hlen, ← hsz]; exact hoff
        rcases hptr_slot q hq with ⟨rfl, hqlo, hqhi⟩ | hnot
        · have hin1 : ρ₁.base 1 + BitVec.ofNat 64 (8 * q) ∈ bs₁.At p₁ :=
            (hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff (by decide) (by omega)).mpr ⟨rfl, hqlo, hqhi⟩
          obtain ⟨bsl, hlb⟩ := loadVal_some_loadBytes hl1
          have hget := (loadBytes_eq_some_iff.mp hlb).2 0 (by decide)
          simp only [BitVec.add_zero] at hget
          change rf₁.get? (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) = _ at hget
          rw [hr1_in _ hin1,
            List.getElem?_eq_getElem (by rw [(loadBytes_eq_some_iff.mp hlb).1]; decide)] at hget
          exact (Option.some_ne_none _ hget.symm).elim
        · have hk8 : ∀ k < i64.bytes, k < 8 := fun k hk => hk
          have hl1' : loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) = some v₁ := by
            refine (loadVal_congr fun k hk => ?_).symm.trans hl1
            refine hr1_out _ fun hmem => ?_
            rw [bv64_add_ofNat_assoc] at hmem
            have hmem' := (hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff (by decide)
              (by have := hk8 k hk; omega)).mp hmem
            rcases hnot k (hk8 k hk) with hne | hlt | hge
            · exact absurd hmem'.1.symm hne
            · omega
            · omega
          have hl2' : loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) = some v₂ := by
            refine (loadVal_congr fun k hk => ?_).symm.trans hl2
            refine hr2_out _ fun hmem => ?_
            rw [bv64_add_ofNat_assoc] at hmem
            have hmem' := (hin_at_iff ρ₂ hvp.valid₂ bs₂ hsz2r (by decide)
              (by have := hk8 k hk; omega)).mp hmem
            rw [← hlen] at hmem'
            rcases hnot k (hk8 k hk) with hne | hlt | hge
            · exact absurd hmem'.1.symm hne
            · omega
            · omega
          exact hm.ptrSlots 1 (by decide) fullM6HdrDesc hsd1 q hq v₁ v₂ hl1' hl2'
      fieldRanges₁ := fun r' hr' sd hsd fr hfr => by
        dsimp only [kissatRelocCfg_numRegions] at hr'
        match r' with
        | 0 => cases hsd
        | 1 =>
          have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [hsd1, Option.some.injEq] at hsd; subst hsd; cases hfr
        | 2 => cases hsd
        | n + 3 => omega
      fieldRanges₂ := fun r' hr' sd hsd fr hfr => by
        dsimp only [kissatRelocCfg_numRegions] at hr'
        match r' with
        | 0 => cases hsd
        | 1 =>
          have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [hsd1, Option.some.injEq] at hsd; subst hsd; cases hfr
        | 2 => cases hsd
        | n + 3 => omega }
  exact ⟨rf₁, rf₂, hqrem, sep_iff.mpr ⟨bs₂.At p₂, rf₂, hu2, hdj2, rfl, rfl⟩, hmem_rel⟩

theorem memRel_bytesAt_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < kissatRelocCfg.numRegions) {off : Nat} {bs : List UInt8}
    (hoff : off + bs.length ≤ ρ₁.size r)
    (hscal : ∀ i < bs.length, kissatRelocCfg.isScalarByte r (off + i) = true)
    (hptr_disj : r = 1 → ∀ q, fullM6HdrDesc.slotKind q ≠ .scal →
      ∀ k < 8, 8 * q + k < off ∨ off + bs.length ≤ 8 * q + k)
    {Q_rem : Mem 64 → Prop}
    (h1 : (Eq (bs.At (ρ₁.base r + BitVec.ofNat 64 off)) ⋆ Q_rem) m₁) :
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (Eq (bs.At (ρ₂.base r + BitVec.ofNat 64 off)) ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  rw [sep_iff] at h1
  rcases h1 with ⟨_, rf₁, hu1, hdj1, hm1_at, hqrem⟩
  have hfit₁ : bs.length ≤ 2 ^ 64 := by have := hvp.valid₁.fits r hr; omega
  have hget2 : ∀ (i : Nat) (hi : i < bs.length),
      m₂.get? ((ρ₂.base r + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) = some bs[i] := by
    intro i hi
    have hnot_rf1 : (ρ₁.base r + BitVec.ofNat 64 off) + BitVec.ofNat 64 i ∉ rf₁ := by
      intro hmr
      have hbot := eq_empty_iff_forall_not_mem.mp hdj1
        ((ρ₁.base r + BitVec.ofNat 64 off) + BitVec.ofNat 64 i)
      rw [inter_eq, mem_inter_iff] at hbot
      exact hbot ⟨hm1_at ▸ (mem_At_iff bs _ _).mpr ⟨i, hi, rfl⟩, hmr⟩
    have h1_i : m₁.get? ((ρ₁.base r + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) = some bs[i] := by
      let p₁ := ρ₁.base r + BitVec.ofNat 64 off
      rw [← hu1, ← hm1_at]
      change ((bs.At p₁).union rf₁)[p₁ + BitVec.ofNat 64 i]? = _
      rw [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hnot_rf1, Option.none_or,
        ← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx bs p₁ i (by omega) hfit₁,
        List.getElem?_eq_getElem hi]
    rw [bv64_add_ofNat_assoc, ← hm.scalarBytes r hr (off + i) (by omega) (hscal i hi),
      ← bv64_add_ofNat_assoc, h1_i]
  have hptr : ∀ q : Nat, fullM6HdrDesc.slotKind q ≠ .scal →
      (r = 1 ∧ off ≤ 8 * q ∧ 8 * q < off + bs.length) ∨
      (∀ k < 8, r ≠ 1 ∨ 8 * q + k < off ∨ off + bs.length ≤ 8 * q + k) := by
    intro q hq; right; intro k hk
    by_cases hr1 : r = 1
    · right; exact hptr_disj hr1 q hq k hk
    · exact .inl hr1
  exact memRel_erase_block hvp hm hr rfl hoff hget2 hptr
    (sep_iff.mpr ⟨_, rf₁, hu1, hdj1, hm1_at, hqrem⟩)

theorem memRel_bytes_in_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {p₁ : BitVec 64} {bs : List UInt8}
    (hlo : (ρ₁.base 0).toNat ≤ p₁.toNat)
    (hhi : p₁.toNat + bs.length ≤ (ρ₁.base 0).toNat + ρ₁.size 0)
    {Q_rem : Mem 64 → Prop} (h1 : (bytes p₁ bs ⋆ Q_rem) m₁) :
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (bytes (p₁ + ρ₁.delta ρ₂ 0) bs ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hr0 : 0 < kissatRelocCfg.numRegions := by decide
  have hfit0 := hvp.valid₁.fits 0 hr0
  have hp1lt := p₁.isLt; have hb0lt := (ρ₁.base 0).isLt
  obtain ⟨off, hoff, hp1_eq⟩ :
      ∃ off : Nat, off + bs.length ≤ ρ₁.size 0 ∧ p₁ = ρ₁.base 0 + BitVec.ofNat 64 off :=
    ⟨p₁.toNat - (ρ₁.base 0).toNat, by omega, by
      apply BitVec.eq_of_toNat_eq; rw [bv64_add_ofNat_toNat (by omega)]; omega⟩
  subst hp1_eq
  have hshift : (ρ₁.base 0 + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ 0 =
      ρ₂.base 0 + BitVec.ofNat 64 off := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
      Placement.base_add_delta]
  rw [hshift]
  have hsc : ∀ i < bs.length, kissatRelocCfg.isScalarByte 0 (off + i) = true :=
    fun _ _ => rfl
  exact memRel_bytesAt_strip hvp hm hr0 hoff hsc (fun h => by cases h) h1

theorem memRel_m6ext_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {ext : List (BitVec 64)} (hext : ext.length = 288)
    {Q_rem : Mem 64 → Prop}
    (h1 : (array64 (ρ₁.base 1) ext ⋆ Q_rem) m₁) :
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (array64 (ρ₂.base 1) ext ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsz1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc rfl
  dsimp only [fullM6HdrDesc] at hsz1
  have hfit_b : (bytesOf (t := i64) ext).length ≤ 2304 := by
    rw [bytesOf_length, hext]; decide
  have hbytes_eq : ∀ p : BitVec 64,
      array64 p ext = Eq ((bytesOf (t := i64) ext).At p) := by
    intro p; funext m; apply propext
    rw [array64_eq_array]; constructor
    · intro hm'; exact (@array_eq_bytesOf i64 p ext (by rw [hext]; decide) m hm').symm ▸ rfl
    · rintro rfl; exact @array_bytes i64 p ext (by rw [hext]; decide)
  rw [hbytes_eq (ρ₁.base 1)] at h1; rw [hbytes_eq (ρ₂.base 1)]
  have hsc : ∀ i < (bytesOf (t := i64) ext).length,
      kissatRelocCfg.isScalarByte 1 (0 + i) = true := by
    intro i hi
    have hi2304 : i < 2304 := by omega
    unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot
    have hsd : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
    rw [hsd]; dsimp only
    have hlt : 0 + i < fullM6HdrDesc.size := by dsimp [fullM6HdrDesc]; omega
    simp only [hlt, ↓reduceIte]
    rcases fullM6HdrDesc_slotKind_cases ((0 + i) / 8) with h | ⟨hq, _⟩ | ⟨hlo, _⟩
    · rw [h]; rfl
    · omega
    · omega
  have hdisj : (1 : Nat) = 1 → ∀ q, fullM6HdrDesc.slotKind q ≠ .scal →
      ∀ k < 8, 8 * q + k < 0 ∨ 0 + (bytesOf (t := i64) ext).length ≤ 8 * q + k := by
    intro _ q hq k _; have hlo := (fullM6HdrDesc_slotKind_ge288 hq).1; exact .inr (by omega)
  have hb0₁ : ρ₁.base 1 = ρ₁.base 1 + BitVec.ofNat 64 0 := by simp
  have hb0₂ : ρ₂.base 1 = ρ₂.base 1 + BitVec.ofNat 64 0 := by simp
  rw [hb0₁] at h1; rw [hb0₂]
  exact memRel_bytesAt_strip hvp hm hr1 (by omega) hsc hdisj h1

theorem memRel_fullHdr_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ : FullHdr} {Q_rem : Mem 64 → Prop}
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ Q_rem) m₁) :
    let hd₂ := relocateFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ValRel kissatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 hd₁.d.cur
      (hd₁.d.cur + ρ₁.delta ρ₂ 0) ∧
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (Eq (hd₂.At (ρ₂.base 1 + 2304#64)) ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  intro hd₂
  obtain ⟨hcur, r₂, h2⟩ := memRel_fullHdr_extract hvp hm h1
  refine ⟨hcur, ?_⟩
  rw [sep_iff] at h2; rcases h2 with ⟨_, r2_m, hu2, hdj2, hm2_at, rfl⟩
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsz1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc rfl
  have hlen_eq : hd₁.toBytes.length = hd₂.toBytes.length := by
    rw [FullHdr.toBytes_length, FullHdr.toBytes_length]
  have hfit2 : hd₂.toBytes.length ≤ 2 ^ 64 := by rw [FullHdr.toBytes_length]; decide
  have hget2 : ∀ (i : Nat) (hi : i < hd₂.toBytes.length),
      m₂.get? ((ρ₂.base 1 + BitVec.ofNat 64 2304) + BitVec.ofNat 64 i) = some hd₂.toBytes[i] := by
    intro i hi
    have hnot : (ρ₂.base 1 + 2304#64) + BitVec.ofNat 64 i ∉ r₂ := by
      intro hmr
      have hbot := eq_empty_iff_forall_not_mem.mp hdj2 ((ρ₂.base 1 + 2304#64) + BitVec.ofNat 64 i)
      rw [inter_eq, mem_inter_iff] at hbot
      exact hbot ⟨hm2_at ▸ (mem_At_iff hd₂.toBytes _ _).mpr ⟨i, hi, rfl⟩, hmr⟩
    let hp₂ := ρ₂.base 1 + 2304#64
    rw [show BitVec.ofNat 64 2304 = 2304#64 from rfl, ← hu2, ← hm2_at]
    change ((hd₂.toBytes.At hp₂).union r₂)[hp₂ + BitVec.ofNat 64 i]? = _
    rw [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or,
      ← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx hd₂.toBytes hp₂ i (by omega) hfit2,
      List.getElem?_eq_getElem hi]
  have hptr : ∀ q : Nat, fullM6HdrDesc.slotKind q ≠ .scal →
      (1 = 1 ∧ 2304 ≤ 8 * q ∧ 8 * q < 2304 + hd₁.toBytes.length) ∨
      (∀ k < 8, 1 ≠ 1 ∨ 8 * q + k < 2304 ∨ 2304 + hd₁.toBytes.length ≤ 8 * q + k) := by
    intro q hq; obtain ⟨hlo, hhi⟩ := fullM6HdrDesc_slotKind_ge288 hq
    left; refine ⟨rfl, by omega, by rw [FullHdr.toBytes_length]; omega⟩
  exact memRel_erase_block hvp hm hr1 hlen_eq (by rw [FullHdr.toBytes_length]; exact hsz1)
    hget2 hptr h1

theorem memRel_dimacs_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {d₁ : KissatDimacs} {Q_rem : Mem 64 → Prop}
    (h1 : (Eq (d₁.At (ρ₁.base 1 + 2304#64)) ⋆ Q_rem) m₁) :
    let d₂ := { d₁ with cur := d₁.cur + ρ₁.delta ρ₂ 0 }
    ValRel kissatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 d₁.cur d₂.cur ∧
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (Eq (d₂.At (ρ₂.base 1 + 2304#64)) ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  intro d₂
  have h1' := h1
  rw [sep_iff] at h1
  rcases h1 with ⟨_, rf₁, hu1, hdj1, hm1_d, _⟩
  let hp₁ := ρ₁.base 1 + 2304#64
  let hp₂ := ρ₂.base 1 + 2304#64
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc hsd1
  have hfit_d : d₁.toBytes.length ≤ 2 ^ 64 := by rw [KissatDimacs.toBytes_length]; decide
  have hget1 : ∀ (i : Nat) (hi : i < 32), m₁.get? (hp₁ + BitVec.ofNat 64 i) =
      some (d₁.toBytes[i]'(KissatDimacs.toBytes_length d₁ ▸ hi)) := by
    intro i hi
    have hi_d : i < d₁.toBytes.length := KissatDimacs.toBytes_length d₁ ▸ hi
    have hnot : hp₁ + BitVec.ofNat 64 i ∉ rf₁ := by
      intro hmr
      have hbot := eq_empty_iff_forall_not_mem.mp hdj1 (hp₁ + BitVec.ofNat 64 i)
      rw [inter_eq, mem_inter_iff] at hbot
      exact hbot ⟨hm1_d ▸ (mem_At_iff d₁.toBytes hp₁ _).mpr ⟨i, hi_d, rfl⟩, hmr⟩
    rw [← hu1, ← hm1_d]
    change ((d₁.toBytes.At hp₁).union rf₁)[hp₁ + BitVec.ofNat 64 i]? = _
    rw [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or,
      ← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx d₁.toBytes hp₁ i (by omega) hfit_d,
      List.getElem?_eq_getElem hi_d]
  have hload1_cur : loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * 290)) = some d₁.cur := by
    have hbs : m₁.loadBytes (ρ₁.base 1 + BitVec.ofNat 64 (8 * 290)) 8 =
        some (Int.toBytes 8 d₁.cur.toInt) := by
      rw [loadBytes_eq_some_iff]
      refine ⟨Int.toBytes_length _ _, fun k hk => ?_⟩
      have ha : ρ₁.base 1 + BitVec.ofNat 64 (8 * 290) + BitVec.ofNat 64 k =
          hp₁ + BitVec.ofNat 64 (16 + k) := by
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; congr 2; omega
      rw [ha, hget1 (16 + k) (by omega)]
      simp only [KissatDimacs.toBytes]
      have h8 := Int.toBytes_length 8 d₁.mv.toInt
      have h8b := Int.toBytes_length 8 d₁.nc.toInt
      have h8c := Int.toBytes_length 8 d₁.cur.toInt
      rw [List.getElem_append_right (by simp only [List.length_append, h8, h8b]; omega),
        List.getElem_append_left (by simp only [List.length_append, h8, h8b, h8c]; omega)]
      simp only [List.length_append, h8, h8b, show 16 + k - (8 + 8) = k by omega]
      rw [List.getElem?_eq_getElem (by omega)]
    have hlv := loadVal_i64_of_loadBytes hbs
    rwa [BitVec.ofInt_ofBytes_toBytes 64 8 rfl _] at hlv
  have h290_some : (m₂.loadBytes (ρ₂.base 1 + BitVec.ofNat 64 (8 * 290)) 8).isSome := by
    rw [loadBytes_isSome_iff]; intro k hk
    have ha : ρ₂.base 1 + BitVec.ofNat 64 (8 * 290) + BitVec.ofNat 64 k =
        ρ₂.base 1 + BitVec.ofNat 64 (2320 + k) := by
      rw [bv64_add_ofNat_assoc]
    rw [ha]; refine (hm.mappedEq 1 hr1 (2320 + k) (by omega)).mp ?_
    have ha1 : ρ₁.base 1 + BitVec.ofNat 64 (2320 + k) = hp₁ + BitVec.ofNat 64 (16 + k) := by
      rw [bv64_add_ofNat_assoc]; congr 2; omega
    rw [ha1, hget1 (16 + k) (by omega)]; rfl
  rcases Option.isSome_iff_exists.mp h290_some with ⟨bs2, hbs2⟩
  let v2 := BitVec.ofInt 64 (Int.ofBytes bs2)
  have hload2_cur : loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * 290)) = some v2 :=
    loadVal_i64_of_loadBytes hbs2
  have hsk290 : fullM6HdrDesc.slotKind 290 = .ptrSlack 0 8 := rfl
  have hqne290 : fullM6HdrDesc.slotKind 290 ≠ .scal := by rw [hsk290]; intro h; cases h
  have hvrel := hm.ptrSlots 1 hr1 fullM6HdrDesc hsd1 290 hqne290 d₁.cur v2 hload1_cur hload2_cur
  rw [hsk290] at hvrel
  have hv2_eq : v2 = d₂.cur := by
    rcases hvrel with ⟨_, _, off, _, _, h1e, h2e⟩
    dsimp only [d₂]; rw [h1e, h2e]; simp only [Placement.delta]; bv_omega
  have hcur : ValRel kissatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 d₁.cur d₂.cur := by
    rwa [← hv2_eq]
  refine ⟨hcur, ?_⟩
  have hget2 : ∀ (i : Nat) (hi : i < d₂.toBytes.length),
      m₂.get? (hp₂ + BitVec.ofNat 64 i) = some d₂.toBytes[i] := by
    intro i hi
    have hi32 : i < 32 := KissatDimacs.toBytes_length d₂ ▸ hi
    have hbs2_eq : bs2 = Int.toBytes 8 d₂.cur.toInt := by
      rw [← hv2_eq]
      exact (toBytes8_ofBytes_ofInt' (loadBytes_eq_some_iff.mp hbs2).1).symm
    by_cases h16 : 16 ≤ i ∧ i < 24
    · have ha : hp₂ + BitVec.ofNat 64 i =
          ρ₂.base 1 + BitVec.ofNat 64 (8 * 290) + BitVec.ofNat 64 (i - 16) := by
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; congr 2; omega
      rw [ha, (loadBytes_eq_some_iff.mp hbs2).2 (i - 16) (by omega), hbs2_eq]
      simp only [KissatDimacs.toBytes, d₂]
      have h8 := Int.toBytes_length 8 d₁.mv.toInt
      have h8b := Int.toBytes_length 8 d₁.nc.toInt
      have h8c := Int.toBytes_length 8 (d₁.cur + ρ₁.delta ρ₂ 0).toInt
      rw [List.getElem_append_right (by simp only [List.length_append, h8, h8b]; omega),
        List.getElem_append_left (by simp only [List.length_append, h8, h8b, h8c]; omega)]
      simp only [List.length_append, h8, h8b, show i - (8 + 8) = i - 16 by omega]
      rw [List.getElem?_eq_getElem (by omega)]
    · have ha1 : hp₁ + BitVec.ofNat 64 i = ρ₁.base 1 + BitVec.ofNat 64 (2304 + i) :=
        bv64_add_ofNat_assoc _ 2304 i
      have ha2 : hp₂ + BitVec.ofNat 64 i = ρ₂.base 1 + BitVec.ofNat 64 (2304 + i) :=
        bv64_add_ofNat_assoc _ 2304 i
      have hq : (2304 + i) / 8 = 288 + i / 8 := by omega
      have hsc_i : kissatRelocCfg.isScalarByte 1 (2304 + i) = true := by
        unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot
        rw [hsd1]; dsimp only
        have hlt : 2304 + i < fullM6HdrDesc.size := by dsimp [fullM6HdrDesc]; omega
        simp only [hlt, ↓reduceIte, hq]
        rcases fullM6HdrDesc_slotKind_cases (288 + i / 8) with h | ⟨h290, _⟩ | ⟨_, _, _, hptr⟩
        · rw [h]; rfl
        · exfalso; omega
        · exfalso
          have hq_eq : 288 + i / 8 = 288 ∨ 288 + i / 8 = 289 ∨ 288 + i / 8 = 291 := by omega
          have hscal : fullM6HdrDesc.slotKind (288 + i / 8) = .scal := by
            rcases hq_eq with h | h | h <;> rw [h] <;> decide
          rw [hscal] at hptr; cases hptr
      rw [ha2, ← hm.scalarBytes 1 hr1 (2304 + i) (by omega) hsc_i, ← ha1, hget1 i hi32]
      apply congrArg some
      simp only [KissatDimacs.toBytes, d₂]
      have hmv := Int.toBytes_length 8 d₁.mv.toInt
      have hnc := Int.toBytes_length 8 d₁.nc.toInt
      have hcr1 := Int.toBytes_length 8 d₁.cur.toInt
      have hcr2 := Int.toBytes_length 8 (d₁.cur + ρ₁.delta ρ₂ 0).toInt
      have hlen16 : (Int.toBytes 8 d₁.mv.toInt ++ Int.toBytes 8 d₁.nc.toInt).length = 16 := by
        rw [List.length_append, hmv, hnc]
      rcases (show i < 16 ∨ 24 ≤ i by omega) with hlt16 | hge24
      · conv => lhs; rw [List.getElem_append_left (by rw [hlen16]; omega)]
        conv => rhs; rw [List.getElem_append_left (by rw [hlen16]; omega)]
      · conv =>
          lhs
          rw [List.getElem_append_right (by rw [hlen16]; omega)]
          simp only [hlen16]
          rw [List.getElem_append_right (by rw [hcr1]; omega)]
          simp only [hcr1]
        conv =>
          rhs
          rw [List.getElem_append_right (by rw [hlen16]; omega)]
          simp only [hlen16]
          rw [List.getElem_append_right (by rw [hcr2]; omega)]
          simp only [hcr2]
  have hlen_eq : d₁.toBytes.length = d₂.toBytes.length := by
    rw [KissatDimacs.toBytes_length, KissatDimacs.toBytes_length]
  have hptr : ∀ q : Nat, fullM6HdrDesc.slotKind q ≠ .scal →
      (1 = 1 ∧ 2304 ≤ 8 * q ∧ 8 * q < 2304 + d₁.toBytes.length) ∨
      (∀ k < 8, 1 ≠ 1 ∨ 8 * q + k < 2304 ∨ 2304 + d₁.toBytes.length ≤ 8 * q + k) := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := fullM6HdrDesc_slotKind_ge288 hq
    rw [KissatDimacs.toBytes_length]
    by_cases hq292 : q < 292
    · left; exact ⟨rfl, by omega, by omega⟩
    · right; intro k hk; right; right; omega
  exact memRel_erase_block hvp hm hr1 hlen_eq (by rw [KissatDimacs.toBytes_length]; omega)
    hget2 hptr h1'

theorem memRel_array_inRData_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {p₁ : BitVec 64} {xs : List (Val t)}
    (hin : InRData ρ₁ p₁ (t.bytes * xs.length))
    {Q_rem : Mem 64 → Prop} (h1 : (array (t := t) p₁ xs ⋆ Q_rem) m₁) :
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (array (t := t) (p₁ + ρ₁.delta ρ₂ 2) xs ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hr2 : 2 < kissatRelocCfg.numRegions := by decide
  have hfit2 := hvp.valid₁.fits 2 hr2
  have hlen_fit : t.bytes * xs.length ≤ 2 ^ 64 := by
    have := hin.1; have := hin.2; omega
  have hp1lt := p₁.isLt; have hb2lt := (ρ₁.base 2).isLt
  have hlo := hin.1; have hhi := hin.2
  obtain ⟨off, hoff, hp1_eq⟩ :
      ∃ off : Nat, off + t.bytes * xs.length ≤ ρ₁.size 2 ∧ p₁ = ρ₁.base 2 + BitVec.ofNat 64 off :=
    ⟨p₁.toNat - (ρ₁.base 2).toNat, by omega, by
      apply BitVec.eq_of_toNat_eq; rw [bv64_add_ofNat_toNat (by omega)]; omega⟩
  subst hp1_eq
  have hshift : (ρ₁.base 2 + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ 2 =
      ρ₂.base 2 + BitVec.ofNat 64 off := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
      Placement.base_add_delta]
  rw [hshift]
  have harr_eq : ∀ p : BitVec 64, array (t := t) p xs = Eq ((bytesOf (t := t) xs).At p) := by
    intro p; funext m; apply propext; constructor
    · intro h'; exact (array_eq_bytesOf p xs hlen_fit h').symm ▸ rfl
    · rintro rfl; exact array_bytes p xs hlen_fit
  rw [harr_eq (ρ₁.base 2 + BitVec.ofNat 64 off)] at h1
  rw [harr_eq (ρ₂.base 2 + BitVec.ofNat 64 off)]
  have hsc : ∀ i < (bytesOf (t := t) xs).length,
      kissatRelocCfg.isScalarByte 2 (off + i) = true :=
    fun _ _ => rfl
  have hoff' : off + (bytesOf (t := t) xs).length ≤ ρ₁.size 2 := by
    rw [bytesOf_length]; exact hoff
  exact memRel_bytesAt_strip hvp hm hr2 hoff' hsc (fun h => by cases h) h1

theorem memRel_arrSet_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {h₁ : FullHdr} {vs : ArrVals} :
    ∀ (as : List ArrayFieldTag) {m₁ m₂ : Mem 64} {Q_rem : Mem 64 → Prop},
      MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂ →
      ArrLensOk h₁ as vs →
      (∀ a ∈ as, DataArrInRData ρ₁ h₁ a) →
      (ArrSet h₁ as vs ⋆ Q_rem) m₁ →
      ∃ (rf₁ rf₂ : Mem 64),
        Q_rem rf₁ ∧
        (ArrSet (relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) as vs ⋆ Eq rf₂) m₂ ∧
        MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂
  | [], m₁, m₂, Q_rem, hm, _, _, h1 => by
      rw [ArrSet.nil, emp_sep] at h1
      refine ⟨m₁, m₂, h1, ?_, hm⟩
      rw [ArrSet.nil, emp_sep]
  | a :: as, m₁, m₂, Q_rem, hm, hl, hrdata, h1 => by
      rw [ArrSet.cons, sep_assoc, arrAtom_eq_array] at h1
      have ha_data := hrdata a (List.mem_cons_self)
      dsimp only [DataArrInRData] at ha_data
      have ha_len : (vs a).length = expectedArrLen h₁ a := hl a (List.mem_cons_self)
      rw [← ha_len, Nat.mul_comm] at ha_data
      obtain ⟨rf1_a, rf2_a, hrem_a, hm2_a, hm_rel_a⟩ :=
        memRel_array_inRData_strip hvp hm ha_data h1
      obtain ⟨rf1_b, rf2_b, hrem_b, hm2_b, hm_rel_b⟩ :=
        memRel_arrSet_strip hvp as hm_rel_a
          (fun b hb => hl b (List.mem_cons_of_mem a hb))
          (fun b hb => hrdata b (List.mem_cons_of_mem a hb)) hrem_a
      refine ⟨rf1_b, rf2_b, hrem_b, ?_, hm_rel_b⟩
      rw [ArrSet.cons, arrAtom_eq_array, ArrayFieldTag.ptr_relocateFullHdr, sep_assoc]
      rw [sep_iff] at hm2_a; rcases hm2_a with ⟨ma1, _, hua, hdja, hma1, rfl⟩
      exact sep_iff.mpr ⟨ma1, rf2_a, hua, hdja, hma1, hm2_b⟩

private theorem sep_eq_subst {P Q : Mem 64 → Prop} {r m : Mem 64}
    (h1 : (P ⋆ Eq r) m) (h2 : Q r) : (P ⋆ Q) m :=
  sep_mono_r (fun _ hx => Eq.subst hx h2) h1

theorem memRel_m6Mem_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {h₁ : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {as : List ArrayFieldTag}
    (hext : ext.length = 288)
    (hl : ArrLensOk h₁ as vs) (hrdata : ∀ a ∈ as, DataArrInRData ρ₁ h₁ a)
    {Q_rem : Mem 64 → Prop}
    (h1 : ((Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆
      array64 ((ρ₁.base 1 + 2304#64) - 2304#64) ext ⋆ ArrSet h₁ as vs) ⋆ Q_rem) m₁) :
    let h₂ := relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      ((Eq (h₂.At (ρ₂.base 1 + 2304#64)) ⋆
        array64 ((ρ₂.base 1 + 2304#64) - 2304#64) ext ⋆ ArrSet h₂ as vs) ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  intro h₂
  have hb_sub : ∀ b : BitVec 64, (b + 2304#64) - 2304#64 = b := fun b => by bv_omega
  rw [hb_sub (ρ₁.base 1)] at h1; rw [hb_sub (ρ₂.base 1)]
  have h1' : (Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆
      ((array64 (ρ₁.base 1) ext ⋆ ArrSet h₁ as vs) ⋆ Q_rem)) m₁ := sep_cast h1 (by ac_rfl)
  obtain ⟨_, rf1a, rf2a, hrem_a, hm2a, hmra⟩ := memRel_fullHdr_strip hvp hm h1'
  rw [sep_assoc] at hrem_a
  obtain ⟨rf1b, rf2b, hrem_b, hm2b, hmrb⟩ := memRel_m6ext_strip hvp hmra hext hrem_a
  obtain ⟨rf1c, rf2c, hrem_c, hm2c, hmrc⟩ := memRel_arrSet_strip hvp as hmrb hl hrdata hrem_b
  refine ⟨rf1c, rf2c, hrem_c, ?_, hmrc⟩
  have h2cb : (array64 (ρ₂.base 1) ext ⋆ (ArrSet h₂ as vs ⋆ Eq rf2c)) rf2a :=
    sep_eq_subst hm2b hm2c
  exact sep_cast (sep_eq_subst hm2a h2cb) (by ac_rfl)

theorem memRel_swpSched_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {h₁ : FullHdr} (hswp : SwpSchedInRData ρ₁ h₁)
    {Q_rem : Mem 64 → Prop} (h1 : (swpSchedRegion h₁ ⋆ Q_rem) m₁) :
    let h₂ := relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (swpSchedRegion h₂ ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  intro h₂
  unfold swpSchedRegion at h1 ⊢
  obtain ⟨bs, hbs_len, h1b⟩ := region_sep_elim h1
  have hr2 : 2 < kissatRelocCfg.numRegions := by decide
  have hfit2 := hvp.valid₁.fits 2 hr2
  let p₁ := h₁.arena - BitVec.ofNat 64 (swpSchedBytes h₁)
  have hlo : (ρ₁.base 2).toNat ≤ p₁.toNat := hswp.1
  have hhi : p₁.toNat + bs.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2 := hbs_len ▸ hswp.2
  have hp1lt := p₁.isLt; have hb2lt := (ρ₁.base 2).isLt
  obtain ⟨off, hoff, hp1_eq⟩ :
      ∃ off : Nat, off + bs.length ≤ ρ₁.size 2 ∧ p₁ = ρ₁.base 2 + BitVec.ofNat 64 off :=
    ⟨p₁.toNat - (ρ₁.base 2).toNat, by omega, by
      apply BitVec.eq_of_toNat_eq; rw [bv64_add_ofNat_toNat (by omega)]; omega⟩
  have h1b' : (Eq (bs.At (ρ₁.base 2 + BitVec.ofNat 64 off)) ⋆ Q_rem) m₁ := hp1_eq ▸ h1b
  obtain ⟨rf1, rf2, hrem, hm2, hmrel⟩ :=
    memRel_bytesAt_strip hvp hm hr2 hoff (fun _ _ => rfl) (fun h => by cases h) h1b'
  have hshift :
      ρ₂.base 2 + BitVec.ofNat 64 off = h₂.arena - BitVec.ofNat 64 (swpSchedBytes h₂) := by
    have h1s : ρ₂.base 2 + BitVec.ofNat 64 off = p₁ + ρ₁.delta ρ₂ 2 := by
      rw [hp1_eq, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
        Placement.base_add_delta]
    rw [h1s, swpSchedBytes_relocateFullHdr]
    change (h₁.arena - BitVec.ofNat 64 (swpSchedBytes h₁)) + ρ₁.delta ρ₂ 2 =
      (h₁.arena + ρ₁.delta ρ₂ 2) - BitVec.ofNat 64 (swpSchedBytes h₁)
    bv_omega
  rw [hshift] at hm2
  refine ⟨rf1, rf2, hrem, ?_, hmrel⟩
  have hbs2 : bs.length = swpSchedBytes h₂ := hbs_len.trans (swpSchedBytes_relocateFullHdr ..).symm
  exact sep_mono (fun _ hb => by
    have hr := bytes_to_region hb
    rwa [hbs2] at hr) hm2

theorem memRel_m6SwpMem_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {h₁ : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {as : List ArrayFieldTag}
    (hext : ext.length = 288)
    (hl : ArrLensOk h₁ as vs) (hrdata : ∀ a ∈ as, DataArrInRData ρ₁ h₁ a)
    (hswp : SwpSchedInRData ρ₁ h₁)
    {Q_rem : Mem 64 → Prop}
    (h1 : ((Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆
      array64 ((ρ₁.base 1 + 2304#64) - 2304#64) ext ⋆ ArrSet h₁ as vs ⋆
      swpSchedRegion h₁) ⋆ Q_rem) m₁) :
    let h₂ := relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      ((Eq (h₂.At (ρ₂.base 1 + 2304#64)) ⋆
        array64 ((ρ₂.base 1 + 2304#64) - 2304#64) ext ⋆ ArrSet h₂ as vs ⋆
        swpSchedRegion h₂) ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  intro h₂
  have h1' : ((Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆
      array64 ((ρ₁.base 1 + 2304#64) - 2304#64) ext ⋆ ArrSet h₁ as vs) ⋆
      (swpSchedRegion h₁ ⋆ Q_rem)) m₁ := sep_cast h1 (by ac_rfl)
  obtain ⟨rf1a, rf2a, hrem_a, hm2a, hmra⟩ := memRel_m6Mem_strip hvp hm hext hl hrdata h1'
  obtain ⟨rf1b, rf2b, hrem_b, hm2b, hmrb⟩ := memRel_swpSched_strip hvp hmra hswp hrem_a
  refine ⟨rf1b, rf2b, hrem_b, ?_, hmrb⟩
  exact sep_cast (sep_eq_subst hm2a hm2b) (by ac_rfl)

theorem memRel_wmMem_false_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {sw : BitVec 64} {ext : List (BitVec 64)} (hext : ext.length = 288)
    {Q_rem : Mem 64 → Prop}
    (h1 : (Spec.Config.wmMem false (ρ₁.base 1 + 2304#64) sw ext ⋆ Q_rem) m₁) :
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (Spec.Config.wmMem false (ρ₂.base 1 + 2304#64) sw ext ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hwm_rw : ∀ b : BitVec 64,
      Spec.Config.wmMem false (b + 2304#64) sw ext =
        (array64 b ext ⋆ Eq ((bytesOf (t := i64) [sw]).At (b + BitVec.ofNat 64 2864))) := by
    intro b
    have hsub : (b + 2304#64) - BitVec.ofNat 64 Spec.Config.m6ExtBytes = b := by
      dsimp [Spec.Config.m6ExtBytes]; bv_omega
    have hadd : (b + 2304#64) + Spec.Config.m6SwitchedOff = b + BitVec.ofNat 64 2864 := by
      dsimp [Spec.Config.m6SwitchedOff]; bv_omega
    have hfit1 : i64.bytes * [sw].length ≤ 2 ^ 64 := by
      simp [Ty.bytes, Ty.size]
    have hcell : cell64 (b + BitVec.ofNat 64 2864) sw =
        Eq ((bytesOf (t := i64) [sw]).At (b + BitVec.ofNat 64 2864)) := by
      have ha1 : array64 (b + BitVec.ofNat 64 2864) [sw] =
          cell64 (b + BitVec.ofNat 64 2864) sw := by
        funext m
        simp [array64_eq_array, array, cell64, cell, sep_emp, Ty.bytes, Ty.size,
          toBits, eq_comm]
      rw [← ha1]
      funext m; apply propext
      rw [array64_eq_array]; constructor
      · intro hm'; exact (@array_eq_bytesOf i64 _ [sw] hfit1 m hm').symm ▸ rfl
      · rintro rfl; exact @array_bytes i64 _ [sw] hfit1
    simp only [Spec.Config.wmMem, Bool.false_eq_true, ↓reduceIte, hsub, hadd, hcell]
  rw [hwm_rw (ρ₁.base 1), sep_assoc] at h1
  rw [hwm_rw (ρ₂.base 1)]
  obtain ⟨rf1a, rf2a, hrem_a, hm2a, hmra⟩ := memRel_m6ext_strip hvp hm hext h1
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsz1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc rfl
  dsimp only [fullM6HdrDesc] at hsz1
  have hlen8 : (bytesOf (t := i64) [sw]).length = 8 := by
    rw [bytesOf_length]; simp [Ty.bytes, Ty.size]
  have hsc : ∀ i < (bytesOf (t := i64) [sw]).length,
      kissatRelocCfg.isScalarByte 1 (2864 + i) = true := by
    intro i hi
    unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot
    have hsd : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
    rw [hsd]; dsimp only
    have hlt : 2864 + i < fullM6HdrDesc.size := by dsimp [fullM6HdrDesc]; omega
    have hq : (2864 + i) / 8 = 358 := by omega
    simp only [hlt, ↓reduceIte, hq]
    rfl
  have hdisj : (1 : Nat) = 1 → ∀ q, fullM6HdrDesc.slotKind q ≠ .scal →
      ∀ k < 8, 8 * q + k < 2864 ∨ 2864 + (bytesOf (t := i64) [sw]).length ≤ 8 * q + k := by
    intro _ q hq k hk
    have hne : q ≠ 358 := fun h => by subst h; exact hq rfl
    omega
  obtain ⟨rf1b, rf2b, hrem_b, hm2b, hmrb⟩ :=
    memRel_bytesAt_strip hvp hmra hr1 (by omega) hsc hdisj hrem_a
  refine ⟨rf1b, rf2b, hrem_b, ?_, hmrb⟩
  exact sep_cast (sep_eq_subst hm2a hm2b) (by ac_rfl)

theorem fullHdr_At_to_d_values (h : FullHdr) (hp : BitVec 64) {m : Mem 64}
    (hm : Eq (h.At hp) m) :
    (Eq (h.d.At hp) ⋆ region (hp + 32#64) 32 ⋆ cell64 (hp + 64#64) h.values ⋆
      region (hp + 72#64) 1080) m := by
  have hwt : ∀ xs ys : List (BitVec 64),
      wordsToBytes (xs ++ ys) = wordsToBytes xs ++ wordsToBytes ys := by
    intro xs ys; simp [wordsToBytes, List.flatMap_append]
  let ws0 := [h.d.mv, h.d.nc, h.d.cur, h.d.val]
  let ws1 := [h.arena_cap, h.wcap, h.arena_len, h.wlen]
  let ws2 := [h.values]
  let ws3 := (fullHdrWords h).drop 9
  have hws_eq : fullHdrWords h = ws0 ++ (ws1 ++ (ws2 ++ ws3)) := by
    change fullHdrWords h = ws0 ++ ws1 ++ ws2 ++ ws3
    simp only [fullHdrWords, fullHdrWords0, fullHdrWords1, fullHdrWords2, fullHdrWords3,
      ws0, ws1, ws2, ws3]
    rfl
  have hto : h.toBytes =
      h.d.toBytes ++ (wordsToBytes ws1 ++ (wordsToBytes ws2 ++ wordsToBytes ws3)) := by
    rw [fullHdrToBytes_eq_wordsToBytes, hws_eq, hwt, hwt, hwt]
    have hd : h.d.toBytes = wordsToBytes ws0 := by
      simp only [KissatDimacs.toBytes, wordsToBytes, ws0, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      simp [List.append_assoc]
    rw [hd]
  have hlen1 : (wordsToBytes ws1).length = 32 := by simp [wordsToBytes, ws1, Int.toBytes_length]
  have hlen2 : (wordsToBytes ws2).length = 8 := by simp [wordsToBytes, ws2, Int.toBytes_length]
  have hlen3 : (wordsToBytes ws3).length = 1080 := by
    have := FullHdr.toBytes_length h
    rw [hto, List.length_append, List.length_append, List.length_append,
      KissatDimacs.toBytes_length, hlen1, hlen2] at this
    omega
  have hm0 : Eq (h.At hp) m := hm
  change Eq (h.toBytes.At hp) m at hm0
  rw [hto] at hm0
  have hs0 := Mem.At_append_sep h.d.toBytes
    (wordsToBytes ws1 ++ (wordsToBytes ws2 ++ wordsToBytes ws3)) hp (by
      rw [KissatDimacs.toBytes_length, List.length_append, List.length_append, hlen1, hlen2,
        hlen3]; decide)
  rw [KissatDimacs.toBytes_length] at hs0
  have hm1 := (congrFun hs0 m).mp hm0
  have hs1 := Mem.At_append_sep (wordsToBytes ws1) (wordsToBytes ws2 ++ wordsToBytes ws3)
    (hp + 32#64) (by rw [hlen1, List.length_append, hlen2, hlen3]; decide)
  rw [hlen1, bv64_add_ofNat_assoc] at hs1
  have hs2 := Mem.At_append_sep (wordsToBytes ws2) (wordsToBytes ws3) (hp + 64#64)
    (by rw [hlen2, hlen3]; decide)
  rw [hlen2, bv64_add_ofNat_assoc] at hs2
  have hcell : Eq ((wordsToBytes ws2).At (hp + 64#64)) = cell64 (hp + 64#64) h.values := by
    have hb2 : wordsToBytes ws2 = Int.toBytes 8 h.values.toInt := by
      simp [wordsToBytes, ws2]
    funext m'; apply propext
    change (wordsToBytes ws2).At (hp + 64#64) = m' ↔
      (Int.toBytes 8 h.values.toInt).At (hp + 64#64) = m'
    rw [hb2]
  have hm2 : (Eq (h.d.toBytes.At hp) ⋆ (region (hp + 32#64) 32 ⋆
      (cell64 (hp + 64#64) h.values ⋆ region (hp + 72#64) 1080))) m := by
    refine sep_mono_r (fun m' hm' => ?_) hm1
    have h1m := (congrFun hs1 m').mp hm'
    rw [show (32 + 32 : Nat) = 64 by rfl] at h1m
    refine sep_mono (fun _ hb => by simpa [hlen1] using bytes_to_region hb)
      (sep_mono_r (fun m'' hm'' => ?_) h1m)
    have h2m := (congrFun hs2 m'').mp hm''
    rw [show (64 + 8 : Nat) = 72 by rfl, hcell] at h2m
    exact sep_mono_r (fun _ hb => by simpa [hlen3] using bytes_to_region hb) h2m
  exact sep_cast hm2 (by ac_rfl)

end

end LeanQbe.T.Examples.Kissat.DetReloc
