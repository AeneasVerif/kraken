/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.SolverSpec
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
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic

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

open Std.Internal.Sat Std.ExtHashMap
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

public theorem swpSchedBytes_relocateFullHdr (h : FullHdr) (δ_in δ_data : BitVec 64) :
    swpSchedBytes (relocateFullHdr h δ_in δ_data) = swpSchedBytes h := rfl

public theorem SwpSchedInRData.congr_cfgEq {ρ : Placement} {h h' : FullHdr} (hc : h.CfgEq h')
    (hs : SwpSchedInRData ρ h) : SwpSchedInRData ρ h' := by
  have har : h'.arena = h.arena := congrArg FullHdrCfg.arena hc
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  dsimp only [SwpSchedInRData, swpSchedBytes] at hs ⊢
  rw [har, hmv]
  exact hs

public theorem SwpSchedInRData.congr_compat {ρ : Placement} {h h' : FullHdr}
    (hc : CompactCfgCompat h h') (hs : SwpSchedInRData ρ h) : SwpSchedInRData ρ h' := by
  dsimp only [SwpSchedInRData, swpSchedBytes] at hs ⊢
  rw [hc.arena_eq, hc.max_vars_eq]
  exact hs

public theorem ArrayFieldTag.ptr_relocateFullHdr (h : FullHdr) (δ_in δ_data : BitVec 64)
    (a : ArrayFieldTag) :
    ArrayFieldTag.ptr (relocateFullHdr h δ_in δ_data) a = ArrayFieldTag.ptr h a + δ_data := by
  cases a <;> rfl

public theorem expectedArrLen_relocateFullHdr (h : FullHdr) (δ_in δ_data : BitVec 64)
    (a : ArrayFieldTag) :
    expectedArrLen (relocateFullHdr h δ_in δ_data) a = expectedArrLen h a := by
  cases a <;> rfl

public theorem AllDataArrsInRData.congr_cfgEq {ρ : Placement} {h h' : FullHdr} (hc : h.CfgEq h')
    (ha : AllDataArrsInRData ρ h) : AllDataArrsInRData ρ h' := by
  intro a
  dsimp only [DataArrInRData]
  rw [ArrayFieldTag.ptr_congr_hdr hc a, expectedArrLen_congr_hdr hc a]
  exact ha a

public theorem AllDataArrsInRData.congr_compat {ρ : Placement} {h h' : FullHdr}
    (hc : CompactCfgCompat h h') (ha : AllDataArrsInRData ρ h) : AllDataArrsInRData ρ h' := by
  intro a
  dsimp only [DataArrInRData]
  rw [hc.ptr_eq a, hc.expectedArrLen_eq a]
  exact ha a

private theorem bv64_base_add_off_shift (ρ₁ ρ₂ : Placement) (r : RegionId) (off : Nat) :
    (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r = ρ₂.base r + BitVec.ofNat 64 off := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
    Placement.base_add_delta]

private theorem bv64_of_inRange {b p : BitVec 64} {sz len : Nat}
    (hlo : b.toNat ≤ p.toNat) (hhi : p.toNat + len ≤ b.toNat + sz) :
    ∃ off : Nat, off + len ≤ sz ∧ p = b + BitVec.ofNat 64 off := by
  refine ⟨p.toNat - b.toNat, ?_, ?_⟩
  · have hadd : b.toNat + (p.toNat - b.toNat + len) ≤ b.toNat + sz := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le hlo]; exact hhi
    exact Nat.le_of_add_le_add_left hadd
  · apply BitVec.eq_of_toNat_eq
    have hlt : b.toNat + (p.toNat - b.toNat) < 2 ^ 64 := by
      rw [Nat.add_sub_of_le hlo]; exact p.isLt
    rw [Proofs.Common.bv64_add_off_toNat _ hlt, Nat.add_sub_of_le hlo]

public theorem InRData.relocate {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {p : BitVec 64} {len : Nat} (hin : InRData ρ₁ p len) :
    InRData ρ₂ (p + ρ₁.delta ρ₂ 2) len := by
  have hr2 : 2 < kissatRelocCfg.numRegions := by decide
  have hfit₂ : (ρ₂.base 2).toNat + ρ₂.size 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hvp.valid₂.fits 2 hr2)
  have hsz := hvp.sameSize 2 hr2
  obtain ⟨off, hoff_len, rfl⟩ := bv64_of_inRange hin.1 hin.2
  rw [bv64_base_add_off_shift]
  have hoff_le : off + len ≤ ρ₂.size 2 := hsz ▸ hoff_len
  have hlt2 : (ρ₂.base 2).toNat + off < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right off len) hoff_le) _) hfit₂
  have hto := Proofs.Common.bv64_add_off_toNat off hlt2
  refine ⟨hto ▸ Nat.le_add_right _ _, ?_⟩
  rw [hto, Nat.add_assoc]
  exact Nat.add_le_add_left hoff_le _

public theorem DataArrInRData.relocate {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {h : FullHdr} {a : ArrayFieldTag} (ha : DataArrInRData ρ₁ h a) :
    DataArrInRData ρ₂ (relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) a := by
  dsimp only [DataArrInRData] at ha ⊢
  rw [ArrayFieldTag.ptr_relocateFullHdr, expectedArrLen_relocateFullHdr]
  exact ha.relocate hvp

public theorem AllDataArrsInRData.relocate {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {h : FullHdr} (ha : AllDataArrsInRData ρ₁ h) :
    AllDataArrsInRData ρ₂ (relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) :=
  fun a => (ha a).relocate hvp

public theorem SwpSchedInRData.relocate {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {h : FullHdr} (hs : SwpSchedInRData ρ₁ h) :
    SwpSchedInRData ρ₂ (relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) := by
  dsimp only [SwpSchedInRData]
  rw [swpSchedBytes_relocateFullHdr]
  change InRData ρ₂ ((h.arena + ρ₁.delta ρ₂ 2) - BitVec.ofNat 64 (swpSchedBytes h)) _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (ρ₁.delta ρ₂ 2),
    ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  exact InRData.relocate hvp hs

private theorem initStateHdrOk_inRData {ρ : Placement} {hd : FullHdr}
    {hp cnf_ptr fuel : BitVec 64} {avail j : Nat} {cnfBytes rest : List UInt8}
    (hbase : ρ.base 2 = hp + 1152#64) (hend : avail ≤ 1152 + ρ.size 2)
    (hs : InitStateHdrOk hd hp avail cnf_ptr cnfBytes j rest fuel) :
    AllDataArrsInRData ρ hd ∧ SwpSchedInRData ρ hd := by
  let mx := hd.max_vars.toNat
  let vb := Internal.valsBytes mx
  let mb := Internal.markBytes mx
  let ub := Internal.u32FullBytes mx
  let md := Internal.fullMinDepthOf mx
  let d_scr := 4 * hd.scratch_cap.toNat
  let d_ext := 4 * hd.extend_cap.toNat + d_scr
  let d_red := 4 * hd.red_cap.toNat + d_ext
  let d_del := 12 * hd.delayed_cap.toNat + d_red
  let d_ws := 4 * hd.wcap.toNat + d_del
  let dyn := 4 * hd.arena_cap.toNat + d_ws
  let r_swp := ub + dyn
  let r_ll := 64 + r_swp
  let r_gu := 256 + r_ll
  let r_ms := 8 * md + r_gu
  let r_u64 := 8 * (8 * mx) + r_ms
  let r_wv := 16 * mx + r_u64
  let r_u32 := 15 * ub + r_wv
  let r_mb := 5 * mb + r_u32
  let totalRem := 3 * vb + r_mb
  have hsum : 1152 + (3 * vb + (5 * mb + (15 * ub + (16 * mx + (8 * (8 * mx) +
      (8 * md + (256 + (64 + ub)))))))) =
      1472 + 3 * vb + 5 * mb + 16 * ub + 80 * mx + 8 * md := by
    have h80 : 16 * mx + 8 * (8 * mx) = 80 * mx := by rw [← Nat.mul_assoc, ← Nat.add_mul]
    have h16 : 15 * ub + ub = 16 * ub := by
      conv => lhs; rhs; rw [← Nat.one_mul ub]
      rw [← Nat.add_mul]
    rw [← Nat.add_assoc (16 * mx) (8 * (8 * mx)), h80, ← Nat.add_assoc 256 64 ub,
      Nat.add_left_comm (8 * md) (256 + 64) ub, Nat.add_left_comm (80 * mx) (256 + 64),
      Nat.add_left_comm (15 * ub) (256 + 64), Nat.add_left_comm (5 * mb) (256 + 64),
      Nat.add_left_comm (3 * vb) (256 + 64), ← Nat.add_assoc 1152 (256 + 64),
      show 1152 + (256 + 64) = 1472 from rfl, Nat.add_comm (8 * md) ub,
      Nat.add_left_comm (80 * mx) ub (8 * md), ← Nat.add_assoc (15 * ub) ub, h16]
    simp only [Nat.add_assoc]
  have hrem : 1152 + totalRem ≤ avail := by
    have hsize : Internal.fullFixedBytes mx + dyn ≤ avail := by
      have h := hs.hsize
      dsimp only [dyn, d_ws, d_del, d_red, d_ext, d_scr]
      simp only [Nat.add_assoc] at h ⊢; exact h
    have heq : 1152 + totalRem = Internal.fullFixedBytes mx + dyn := by
      dsimp only [totalRem, r_mb, r_u32, r_wv, r_u64, r_ms, r_gu, r_ll, r_swp,
        Internal.fullFixedBytes]
      rw [← hsum]; simp only [Nat.add_assoc]
    exact heq ▸ hsize
  have hfit := hs.hp_fit
  have hpt := hs.ptrs_eq
  have halign : ∀ n : Nat, n ≤ ((n + 7) / 8) * 8 := fun n => by
    have hdm := Nat.div_add_mod (n + 7) 8
    have hml : (n + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (n + 7) (by decide))
    have hle : n + 7 ≤ ((n + 7) / 8) * 8 + 7 := by
      conv => lhs; rw [← hdm]
      rw [Nat.mul_comm ((n + 7) / 8) 8]; exact Nat.add_le_add_left hml _
    exact Nat.le_of_add_le_add_right hle
  have h1152_lt : hp.toNat + 1152 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right 1152 _) hrem) _) hfit
  have hr2 : (ρ.base 2).toNat = hp.toNat + 1152 := by
    rw [hbase]; exact Proofs.Common.bv64_add_off_toNat 1152 h1152_lt
  have hvb : 2 * mx * 1 ≤ Internal.valsBytes mx := Nat.mul_one _ ▸ halign (2 * mx)
  have hmb : mx * 1 ≤ Internal.markBytes mx := Nat.mul_one _ ▸ halign mx
  have hub1 : (mx + 1) * 4 ≤ Internal.u32FullBytes mx :=
    Nat.mul_comm (mx + 1) 4 ▸ halign (4 * (mx + 1))
  have hub0 : mx * 4 ≤ Internal.u32FullBytes mx :=
    Nat.le_trans (Nat.mul_le_mul_right 4 (Nat.le_succ mx)) hub1
  have hmd : hd.min_depth.toNat = Internal.fullMinDepthOf mx := by
    have h1 := congrArg FullHdr.min_depth hpt.symm
    dsimp only [initPtrsUpd] at h1
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    dsimp only [Internal.fullMinDepthOf]
    by_cases hlt : hd.max_vars.toNat + 1 < 1000
    · simp only [hlt, ↓reduceIte]; exact Nat.lt_trans hlt (by decide)
    · simp only [hlt, ↓reduceIte]; decide
  have hmul : ∀ a b c : Nat, (a * b) * c = (a * c) * b := fun a b c => by
    rw [Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_assoc]
  have h16x : 4 * mx * 4 ≤ 16 * mx := hmul 4 mx 4 ▸ Nat.le_refl _
  have h8x : 2 * mx * 4 ≤ 8 * mx := hmul 2 mx 4 ▸ Nat.le_refl _
  have h8x' : mx * 8 ≤ 8 * mx := Nat.mul_comm mx 8 ▸ Nat.le_refl _
  have h4 : ∀ n, n * 4 ≤ 4 * n := fun n => Nat.mul_comm n 4 ▸ Nat.le_refl _
  let Span (p : BitVec 64) (rem : Nat) : Prop :=
    hp.toNat + 1152 ≤ p.toNat ∧ p.toNat + rem ≤ hp.toNat + avail
  have hstep : ∀ {p : BitVec 64} {s r : Nat},
      Span p (s + r) → Span (p + BitVec.ofNat 64 s) r := by
    intro p s r hsp
    have hlt : p.toNat + s < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right s r) _) hsp.2) hfit
    have hto := Proofs.Common.bv64_add_off_toNat s hlt
    refine ⟨hto ▸ Nat.le_trans hsp.1 (Nat.le_add_right _ _), ?_⟩
    rw [hto, Nat.add_assoc]; exact hsp.2
  have hunroll : ∀ {p : BitVec 64} {n s r : Nat},
      Span p ((n + 1) * s + r) → Span p (s + (n * s + r)) := fun {p n s r} hsp => by
    rw [Nat.succ_mul, Nat.add_comm (n * s) s, Nat.add_assoc] at hsp; exact hsp
  have hsf : ∀ {a : ArrayFieldTag} (b : ArrayFieldTag) {s r : Nat},
      Span (ArrayFieldTag.ptr hd a) (s + r) →
      ArrayFieldTag.ptr (initPtrsUpd hd hp mx) b =
        ArrayFieldTag.ptr (initPtrsUpd hd hp mx) a + BitVec.ofNat 64 s →
      Span (ArrayFieldTag.ptr hd b) r :=
    fun {_} b {_ _} hsp heq => (hpt ▸ heq : ArrayFieldTag.ptr hd b = _ + _) ▸ hstep hsp
  have hsfu : ∀ {a : ArrayFieldTag} (b : ArrayFieldTag) {n s r : Nat},
      Span (ArrayFieldTag.ptr hd a) (s + ((n + 1) * s + r)) →
      ArrayFieldTag.ptr (initPtrsUpd hd hp mx) b =
        ArrayFieldTag.ptr (initPtrsUpd hd hp mx) a + BitVec.ofNat 64 s →
      Span (ArrayFieldTag.ptr hd b) (s + (n * s + r)) :=
    fun {_} b {_ _ _} hsp heq => hunroll (hsf b hsp heq)
  have hsf1 : ∀ {a : ArrayFieldTag} (b : ArrayFieldTag) {s r : Nat},
      Span (ArrayFieldTag.ptr hd a) (s + (1 * s + r)) →
      ArrayFieldTag.ptr (initPtrsUpd hd hp mx) b =
        ArrayFieldTag.ptr (initPtrsUpd hd hp mx) a + BitVec.ofNat 64 s →
      Span (ArrayFieldTag.ptr hd b) (s + r) :=
    fun {_} b {s _} hsp heq => Nat.one_mul s ▸ hsf b hsp heq
  have hin : ∀ {p : BitVec 64} {rem len : Nat}, Span p rem → len ≤ rem → InRData ρ p len := by
    intro p rem len hsp hlen
    refine ⟨hr2 ▸ hsp.1, ?_⟩
    rw [hr2, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hlen _)
      (Nat.le_trans hsp.2 (Nat.add_le_add_left hend _))
  have hmk : ∀ {a : ArrayFieldTag} {s r : Nat},
      Span (ArrayFieldTag.ptr hd a) (s + r) →
      expectedArrLen hd a * a.elemTy.bytes ≤ s → DataArrInRData ρ hd a :=
    fun hsp hlen => hin hsp (Nat.le_trans hlen (Nat.le_add_right _ _))
  have h_val : hd.values = hp + 1152#64 :=
    hpt ▸ (rfl : (initPtrsUpd hd hp mx).values = hp + 1152#64)
  have h_ar : hd.arena = hd.last_learned + 64#64 + BitVec.ofNat 64 (Internal.u32FullBytes mx) :=
    hpt ▸ (rfl : (initPtrsUpd hd hp mx).arena =
      (initPtrsUpd hd hp mx).last_learned + 64#64 + BitVec.ofNat 64 (Internal.u32FullBytes mx))
  have s_init : Span (hp + 1152#64) totalRem := by
    have hto := Proofs.Common.bv64_add_off_toNat 1152 h1152_lt
    refine ⟨hto ▸ Nat.le_refl _, ?_⟩
    rw [hto, Nat.add_assoc]; exact Nat.add_le_add_left hrem _
  have s_values : Span (ArrayFieldTag.ptr hd .values) _ := hunroll (h_val ▸ s_init)
  have s_walk_vals := hsfu .walk_vals s_values rfl
  have s_lit_mark := hsf1 .lit_mark s_walk_vals rfl
  have s_mark := hunroll (hsf .mark s_lit_mark rfl)
  have s_phases := hsfu .phases s_mark rfl
  have s_phases_target := hsfu .phases_target s_phases rfl
  have s_phases_best := hsfu .phases_best s_phases_target rfl
  have s_walk_best := hsf1 .walk_best s_phases_best rfl
  have s_flags := hunroll (hsf .flags s_walk_best rfl)
  have s_level := hsfu .level s_flags rfl
  have s_reason := hsfu .reason s_level rfl
  have s_trail := hsfu .trail s_reason rfl
  have s_trail_pos := hsfu .trail_pos s_trail rfl
  have s_tmp_lits := hsfu .tmp_lits s_trail_pos rfl
  have s_heap := hsfu .heap s_tmp_lits rfl
  have s_pos := hsfu .pos s_heap rfl
  have s_min_clr := hsfu .min_clr s_pos rfl
  have s_shrink_stk := hsfu .shrink_stk s_min_clr rfl
  have s_q_prev := hsfu .q_prev s_shrink_stk rfl
  have s_q_next := hsfu .q_next s_q_prev rfl
  have s_q_stamp := hsfu .q_stamp s_q_next rfl
  have s_frame_trail := hsfu .frame_trail s_q_stamp rfl
  have s_frame_dec := hsf1 .frame_dec s_frame_trail rfl
  have s_watch_vec := hsf .watch_vec s_frame_dec rfl
  have s_repr := hunroll (hsf .repr s_watch_vec rfl)
  have s_wsort := hsfu .wsort s_repr rfl
  have s_work_stk1 := hsfu .work_stk1 s_wsort rfl
  have s_work_stk2 := hsfu .work_stk2 s_work_stk1 rfl
  have s_tarjan_mark := hsfu .tarjan_mark s_work_stk2 rfl
  have s_tarjan_reach := hsfu .tarjan_reach s_tarjan_mark rfl
  have s_score := hsfu .score s_tarjan_reach rfl
  have s_sim_sig := hsf1 .sim_sig s_score rfl
  have s_min_stk := hsf .min_stk s_sim_sig rfl
  have s_glue_used := hsf .glue_used s_min_stk rfl
  have s_last_learned := hsf .last_learned s_glue_used rfl
  have s_swp := hstep s_last_learned
  have s_arena : Span (ArrayFieldTag.ptr hd .arena) dyn := by
    change Span hd.arena dyn; rw [h_ar]; exact hstep s_swp
  have s_watch_stk : Span (ArrayFieldTag.ptr hd .watch_stk) _ := hs.watch_stk_eq ▸ hstep s_arena
  have s_delayed : Span (ArrayFieldTag.ptr hd .delayed) _ := hs.delayed_eq ▸ hstep s_watch_stk
  have s_red_refs : Span (ArrayFieldTag.ptr hd .red_refs) _ := hs.red_refs_eq ▸ hstep s_delayed
  have s_extend_stk : Span (ArrayFieldTag.ptr hd .extend_stk) _ :=
    hs.extend_stk_eq ▸ hstep s_red_refs
  have s_scratch_buf : Span (ArrayFieldTag.ptr hd .scratch_buf) _ :=
    hs.scratch_buf_eq ▸ hstep s_extend_stk
  refine ⟨fun a => ?_, ?_⟩
  · cases a with
    | values => exact hmk s_values hvb | walk_vals => exact hmk s_walk_vals hvb
    | lit_mark => exact hmk s_lit_mark hvb | mark => exact hmk s_mark hmb
    | phases => exact hmk s_phases hmb | phases_target => exact hmk s_phases_target hmb
    | phases_best => exact hmk s_phases_best hmb | walk_best => exact hmk s_walk_best hmb
    | flags => exact hmk s_flags hub0 | level => exact hmk s_level hub0
    | reason => exact hmk s_reason hub0 | trail => exact hmk s_trail hub0
    | trail_pos => exact hmk s_trail_pos hub0 | tmp_lits => exact hmk s_tmp_lits hub0
    | heap => exact hmk s_heap hub0 | pos => exact hmk s_pos hub0
    | min_clr => exact hmk s_min_clr hub0 | shrink_stk => exact hmk s_shrink_stk hub0
    | q_prev => exact hmk s_q_prev hub0 | q_next => exact hmk s_q_next hub0
    | q_stamp => exact hmk s_q_stamp hub0 | frame_trail => exact hmk s_frame_trail hub1
    | frame_dec => exact hmk s_frame_dec hub1 | watch_vec => exact hmk s_watch_vec h16x
    | repr => exact hmk s_repr h8x | wsort => exact hmk s_wsort h8x
    | work_stk1 => exact hmk s_work_stk1 h8x | work_stk2 => exact hmk s_work_stk2 h8x
    | tarjan_mark => exact hmk s_tarjan_mark h8x | tarjan_reach => exact hmk s_tarjan_reach h8x
    | score => exact hmk s_score h8x' | sim_sig => exact hmk s_sim_sig h8x'
    | min_stk =>
      exact hmk s_min_stk (show 2 * hd.min_depth.toNat * 4 ≤ _ by
        rw [hmd, hmul 2 _ 4]; exact Nat.le_refl _)
    | glue_used => exact hmk s_glue_used (Nat.le_refl 256)
    | last_learned => exact hmk s_last_learned (Nat.le_refl 64)
    | arena => exact hmk s_arena (h4 _) | watch_stk => exact hmk s_watch_stk (h4 _)
    | delayed => exact hmk s_delayed (hmul 3 _ 4 ▸ Nat.le_refl _)
    | red_refs => exact hmk s_red_refs (h4 _) | extend_stk => exact hmk s_extend_stk (h4 _)
    | scratch_buf => exact hin s_scratch_buf (h4 _)
  · dsimp only [SwpSchedInRData]
    change InRData ρ (hd.arena - BitVec.ofNat 64 (Internal.u32FullBytes mx))
      (Internal.u32FullBytes mx)
    rw [h_ar, BitVec.add_sub_cancel]
    exact hin s_swp (Nat.le_add_right _ _)

public theorem AllDataArrsInRData_of_initStateHdrOk {ρ : Placement} {hd : FullHdr}
    {hdr_addr cnf_ptr fuel : BitVec 64} {avail j : Nat} {cnfBytes rest : List UInt8}
    (hbase : ρ.base 2 = hdr_addr + 1152#64) (hend : avail ≤ 1152 + ρ.size 2)
    (hs : InitStateHdrOk hd hdr_addr avail cnf_ptr cnfBytes j rest fuel) :
    AllDataArrsInRData ρ hd :=
  (initStateHdrOk_inRData hbase hend hs).1

public theorem SwpSchedInRData_of_initStateHdrOk {ρ : Placement} {hd : FullHdr}
    {hdr_addr cnf_ptr fuel : BitVec 64} {avail j : Nat} {cnfBytes rest : List UInt8}
    (hbase : ρ.base 2 = hdr_addr + 1152#64) (hend : avail ≤ 1152 + ρ.size 2)
    (hs : InitStateHdrOk hd hdr_addr avail cnf_ptr cnfBytes j rest fuel) :
    SwpSchedInRData ρ hd :=
  (initStateHdrOk_inRData hbase hend hs).2

/-! ## 2. Pure `relocateFullHdr` Invariance Lemmas -/

public theorem m6Geom_relocate {ρ₂ : Placement} {hp₂ : BitVec 64} {ext : List (BitVec 64)}
    (hV₂ : ValidPlacement kissatRelocCfg ρ₂) (hhp₂ : hp₂ = ρ₂.base 1 + 2304#64)
    (hm6 : ext.length = 288) : M6Geom hp₂ ext := by
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
  have hsz1 : 3456 ≤ ρ₂.size 1 := hV₂.structSize 1 hr1 fullM6HdrDesc hsd1
  have hto : hp₂.toNat = (ρ₂.base 1).toNat + 2304 := by
    rw [hhp₂]
    exact hV₂.add_ofNat_toNat hr1
      (Nat.le_trans (by decide : 2304 ≤ 3456) (Nat.le_trans hsz1 (Nat.le_add_right _ _)))
  exact ⟨hto ▸ Nat.le_add_left 2304 _, hm6⟩

private theorem denseHdrBounds_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    (hb : DenseHdrBounds h) : DenseHdrBounds (relocateFullHdr h δ_in δ_data) :=
  ⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le, hb.arena_len_le,
   hb.wlen_le, hb.trail_end_le, hb.propagated_le⟩

public theorem searchHdrBounds_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    (hb : SearchHdrBounds h) : SearchHdrBounds (relocateFullHdr h δ_in δ_data) :=
  ⟨denseHdrBounds_relocate h δ_in δ_data hb.dense, hb.tmp_len_le, hb.min_clr_len_le,
   hb.mv_lt, hb.nc_lt, hb.bva_sum, hb.delayed_cap_lt, hb.red_cap_lt, hb.extend_cap_lt,
   hb.scratch_cap_lt⟩

public theorem parseHdrBounds_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    (hb : ParseHdrBounds h) : ParseHdrBounds (relocateFullHdr h δ_in δ_data) :=
  ⟨denseHdrBounds_relocate h δ_in δ_data hb.dense, hb.mv_lt, hb.mv_le_max, hb.nc_lt,
   hb.delayed_cap_lt, hb.extend_cap_lt, hb.extend_len_le, hb.tmp_len_le⟩

public theorem extendStackOk_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    {vals : List (BitVec 8)} {fl ext : List (BitVec 32)}
    (hok : ExtendStackOk h vals fl ext) :
    ExtendStackOk (relocateFullHdr h δ_in δ_data) vals fl ext :=
  ⟨hok.vals_len, hok.fl_len, hok.ext_len, hok.el_le, hok.mv_bound, hok.ec_bound⟩

public theorem arrLensOk_relocate (h : FullHdr) (δ_in δ_data : BitVec 64)
    {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) : ArrLensOk (relocateFullHdr h δ_in δ_data) as vs := by
  intro a ha
  rw [expectedArrLen_relocateFullHdr]
  exact hl a ha

private theorem coreWitnessInv_relocate {F0 : CNF Nat} {F_cur : List (List Nat)}
    (h : FullHdr) (δ_in δ_data : BitVec 64) {vs : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur (relocateFullHdr h δ_in δ_data) vs :=
  ⟨hw.ext_sound, hw.inconsistent_sound, hw.arena, hw.watches, hw.cur_level_le,
   hw.trail_lits_lt, hw.trail_vars_nodup, hw.vals_domain, hw.vals_neg_iff, hw.trail_vals_true,
   hw.vals_pos_on_trail, hw.vals_lvl_le, hw.dec_earliest, hw.levels_inhabited,
   hw.vals_level0_sound, hw.trail_pos_inv, hw.vals_level0_rsn_none, hw.frame_trail_lt,
   hw.frame_trail_mono, hw.frame_trail_before_lt, hw.reason_inv, hw.reason_lit_mem, hw.srch_ok⟩

public theorem searchSparseInv_relocate {F0 : CNF Nat}
    (h : FullHdr) (δ_in δ_data : BitVec 64) {vs : ArrVals}
    (hs : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 (relocateFullHdr h δ_in δ_data) vs := by
  obtain ⟨F_cur, hw⟩ := hs
  exact ⟨F_cur, ⟨coreWitnessInv_relocate h δ_in δ_data hw.witness, hw.watch_ok, hw.frame_dec_ok,
    hw.marks_clear, hw.arena_nodup, hw.last_learned, hw.first_red_ok, hw.extend_len_le,
    hw.dense_zero, hw.swp_sched_len_le⟩⟩

public theorem parseSparseInv_relocate {F0 : CNF Nat}
    (h : FullHdr) (δ_in δ_data : BitVec 64) {vs : ArrVals}
    (hs : ParseSparseInv F0 h vs) :
    ParseSparseInv F0 (relocateFullHdr h δ_in δ_data) vs := by
  obtain ⟨F_cur, hw⟩ := hs
  exact ⟨F_cur, ⟨coreWitnessInv_relocate h δ_in δ_data hw.witness, hw.watch_ok,
    hw.cur_level_zero, hw.marks_clear, hw.arena_nodup, hw.last_learned, hw.first_red_ok,
    hw.extend_len_le, hw.dense_zero⟩⟩

/-! ## 3. Generic `MemRel` Stripping, Extraction & Transfer Helpers -/

public theorem kissatRelocCfg_numRegions : kissatRelocCfg.numRegions = 3 := rfl

private theorem fullM6HdrDesc_slotKind_ge288 {q : Nat} (hq : fullM6HdrDesc.slotKind q ≠ .scal) :
    288 ≤ q ∧ q < 432 := by
  have hbd : 8 * q + 8 ≤ 3456 := StructDesc.slotKind_ne_scal_bounds hq
  have hlt : q < 432 :=
    Nat.le_of_mul_le_mul_left (Nat.mul_succ 8 q ▸ hbd : 8 * (q + 1) ≤ 8 * 432) (by decide)
  by_cases h288 : q < 288
  · exfalso
    unfold fullM6HdrDesc StructDesc.slotKind at hq
    simp only [hbd, ↓reduceIte] at hq
    have hfind : ∀ (qs : List Nat) (t : Trie CellKind),
        (qs.foldl (fun acc x => acc.insert (288 + x) (.ptr 2 false)) t).find? q = t.find? q := by
      intro qs
      induction qs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro t; simp only [List.foldl_cons]
        rw [ih, Trie.find?_insert_ne t (.ptr 2 false)
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le h288 (Nat.le_add_right 288 x)))]
    have hnone : fullM6HdrPtrCells.find? q = none := by
      unfold fullM6HdrPtrCells
      rw [hfind,
        Trie.find?_insert_ne Trie.empty (i := 290) (j := q) (CellKind.ptrSlack 0 8)
          (Nat.ne_of_lt (Nat.lt_trans h288 (by decide : 288 < 290))),
        Trie.find?_empty]
    rw [hnone] at hq
    exact hq rfl
  · exact ⟨Nat.le_of_not_lt h288, hlt⟩

private theorem le_pow64_of_fits {ρ : Placement} {r off len : Nat}
    (hfit : (ρ.base r).toNat + ρ.size r + relocSlack < 2 ^ 64) (hoff : off + len ≤ ρ.size r) :
    len ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left len off) (Nat.le_trans hoff (Nat.le_add_left _ _)))
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit))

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
  have hstruct : ∀ {r' : RegionId}, r' < kissatRelocCfg.numRegions →
      ∀ {sd : StructDesc}, kissatRelocCfg.struct? r' = some sd → r' = 1 ∧ sd = fullM6HdrDesc := by
    intro r' hr' sd hsd
    match r' with
    | 0 => cases hsd
    | 1 => exact ⟨rfl, Option.some.inj hsd.symm⟩
    | 2 => cases hsd
    | n + 3 => exact absurd hr' (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  have hslot_lt : ∀ {q k sz : Nat}, q < 432 → k < 8 → 3456 ≤ sz → 8 * q + k < sz := by
    intro q k sz hq hk hsz
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _)
      (Nat.mul_succ 8 q ▸ Nat.mul_le_mul_left 8 hq)) hsz
  rw [sep_iff] at h1
  rcases h1 with ⟨_, rf₁, hu1, hdj1, rfl, hqrem⟩
  let p₁ := ρ₁.base r + BitVec.ofNat 64 off
  let p₂ := ρ₂.base r + BitVec.ofNat 64 off
  have hsz := hvp.sameSize r hr
  have hfit₁ : bs₁.length ≤ 2 ^ 64 := le_pow64_of_fits (hvp.valid₁.fits r hr) hoff
  have hfit₂ : bs₂.length ≤ 2 ^ 64 := hlen ▸ hfit₁
  let rf₂ : Mem 64 := m₂.filter fun k _ => decide (k ∉ bs₂.At p₂)
  have hrf2_mem : ∀ p, p ∈ rf₂ → p ∉ bs₂.At p₂ := fun p hp => by
    simp only [rf₂, Std.ExtHashMap.mem_filter, Std.ExtHashMap.getKey_eq,
      decide_eq_true_eq] at hp
    exact hp.2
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
  have hr2_in : ∀ p, p ∈ bs₂.At p₂ → rf₂.get? p = none := fun p hp =>
    Std.ExtHashMap.getElem?_eq_none fun hmem => hrf2_mem p hmem hp
  have hu2 : (bs₂.At p₂).union rf₂ = m₂ := by
    apply Std.ExtHashMap.ext_getElem?
    intro p; rw [union_eq, getElem?_union]
    by_cases hp : p ∈ bs₂.At p₂
    · rw [mem_At_iff] at hp; rcases hp with ⟨i, hi, rfl⟩
      have hga : (bs₂.At p₂)[p₂ + BitVec.ofNat 64 i]? = some bs₂[i] := by
        rw [← Std.ExtHashMap.get?_eq_getElem?,
          get?_At_idx bs₂ p₂ i (Nat.lt_of_lt_of_le hi hfit₂) hfit₂,
          List.getElem?_eq_getElem hi]
      rw [hga, ← Std.ExtHashMap.get?_eq_getElem?,
        hr2_in _ ((mem_At_iff bs₂ p₂ _).mpr ⟨i, hi, rfl⟩), Option.none_or]
      exact (hget2 i hi).symm
    · rw [Std.ExtHashMap.getElem?_eq_none hp, Option.or_none,
        ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
      exact hr2_out p hp
  have hdj2 : (bs₂.At p₂).inter rf₂ = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro p; rw [inter_eq, mem_inter_iff]; rintro ⟨h1p, h2p⟩; exact hrf2_mem p h2p h1p
  have hin_at_iff : ∀ (ρ : Placement) (hV : ValidPlacement kissatRelocCfg ρ)
      (bs : List UInt8) (hsz_r : off + bs.length ≤ ρ.size r)
      {r' : RegionId} (hr' : r' < kissatRelocCfg.numRegions)
      {off' : Nat} (hoff' : off' < ρ.size r'),
      ρ.base r' + BitVec.ofNat 64 off' ∈ bs.At (ρ.base r + BitVec.ofNat 64 off) ↔
        (r' = r ∧ off ≤ off' ∧ off' < off + bs.length) := by
    intro ρ hV bs hsz_r r' hr' off' hoff'
    rw [mem_At_iff]; constructor
    · rintro ⟨i, hi, heq⟩; rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at heq
      have hlt_r : off + i < ρ.size r := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hsz_r
      by_cases hreq : r' = r
      · subst hreq
        have hinj := hV.add_ofNat_inj hr'
          (Nat.le_trans (Nat.le_of_lt hoff') (Nat.le_add_right _ _))
          (Nat.le_trans (Nat.le_of_lt hlt_r) (Nat.le_add_right _ _)) heq
        exact ⟨rfl, hinj ▸ Nat.le_add_right off i, hinj ▸ Nat.add_lt_add_left hi off⟩
      · exact False.elim (hV.disjoint r' hr' r hr hreq (ρ.base r' + BitVec.ofNat 64 off')
          ⟨off', hoff', rfl⟩ ⟨off + i, hlt_r, heq⟩)
    · rintro ⟨rfl, hlo, hhi⟩
      exact ⟨off' - off, Nat.sub_lt_left_of_lt_add hlo hhi, by
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, Nat.add_sub_of_le hlo]⟩
  have hsz2r : off + bs₂.length ≤ ρ₂.size r := by rw [← hlen, ← hsz]; exact hoff
  have hcell_cases : ∀ (r' : RegionId) (hr' : r' < kissatRelocCfg.numRegions)
      (off' : Nat) (hoff' : off' < ρ₁.size r'),
      (rf₁.get? (ρ₁.base r' + BitVec.ofNat 64 off') = none ∧
        rf₂.get? (ρ₂.base r' + BitVec.ofNat 64 off') = none) ∨
      (rf₁.get? (ρ₁.base r' + BitVec.ofNat 64 off') = m₁.get? (ρ₁.base r' + BitVec.ofNat 64 off') ∧
        rf₂.get? (ρ₂.base r' + BitVec.ofNat 64 off') =
          m₂.get? (ρ₂.base r' + BitVec.ofNat 64 off')) := by
    intro r' hr' off' hoff'
    have hsz' := hvp.sameSize r' hr'
    by_cases hband : r' = r ∧ off ≤ off' ∧ off' < off + bs₁.length
    · left
      have h1i := (hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hoff').mpr hband
      have h2i := (hin_at_iff ρ₂ hvp.valid₂ bs₂ hsz2r hr' (hsz' ▸ hoff')).mpr
        (by rw [← hlen]; exact hband)
      exact ⟨hr1_in _ h1i, hr2_in _ h2i⟩
    · right
      have h1n : ρ₁.base r' + BitVec.ofNat 64 off' ∉ bs₁.At p₁ :=
        fun h => hband ((hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hoff').mp h)
      have h2n : ρ₂.base r' + BitVec.ofNat 64 off' ∉ bs₂.At p₂ := fun h => by
        have := (hin_at_iff ρ₂ hvp.valid₂ bs₂ hsz2r hr' (hsz' ▸ hoff')).mp h
        rw [← hlen] at this; exact hband this
      exact ⟨hr1_out _ h1n, hr2_out _ h2n⟩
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
        rcases hcell_cases r' hr' off' hoff' with ⟨h1n, h2n⟩ | ⟨h1o, h2o⟩
        · rw [h1n, h2n]
        · rw [h1o, h2o]; exact hm.mappedEq r' hr' off' hoff'
      scalarBytes := fun r' hr' off' hoff' hsc => by
        rcases hcell_cases r' hr' off' hoff' with ⟨h1n, h2n⟩ | ⟨h1o, h2o⟩
        · rw [h1n, h2n]
        · rw [h1o, h2o]; exact hm.scalarBytes r' hr' off' hoff' hsc
      ptrSlots := fun r' hr' sd hsd q hq v₁ v₂ hl1 hl2 => by
        obtain ⟨rfl, rfl⟩ := hstruct hr' hsd
        obtain ⟨_, hhi⟩ := fullM6HdrDesc_slotKind_ge288 hq
        have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
        have hsz1_1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc hsd1
        have hsz2_1 : 3456 ≤ ρ₂.size 1 := hvp.valid₂.structSize 1 (by decide) fullM6HdrDesc hsd1
        rcases hptr_slot q hq with ⟨rfl, hqlo, hqhi⟩ | hnot
        · have hin1 : ρ₁.base 1 + BitVec.ofNat 64 (8 * q) ∈ bs₁.At p₁ :=
            (hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff (by decide)
              (Nat.add_zero (8 * q) ▸ hslot_lt hhi (by decide) hsz1_1)).mpr ⟨rfl, hqlo, hqhi⟩
          obtain ⟨bsl, hlb⟩ := loadVal_some_loadBytes hl1
          have hget := (loadBytes_eq_some_iff.mp hlb).2 0 (by decide)
          simp only [BitVec.add_zero] at hget
          change rf₁.get? (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) = _ at hget
          rw [hr1_in _ hin1,
            List.getElem?_eq_getElem (by rw [(loadBytes_eq_some_iff.mp hlb).1]; decide)] at hget
          exact (Option.some_ne_none _ hget.symm).elim
        · have hlift : ∀ (ρ : Placement) (hV : ValidPlacement kissatRelocCfg ρ)
              (bs : List UInt8) (hblen : bs.length = bs₁.length)
              (hszr : off + bs.length ≤ ρ.size r) (hsz1 : 3456 ≤ ρ.size 1)
              (m rf : Mem 64) (hout : ∀ p, p ∉ bs.At (ρ.base r + BitVec.ofNat 64 off) →
                rf.get? p = m.get? p) (v : BitVec 64),
              loadVal rf i64 (ρ.base 1 + BitVec.ofNat 64 (8 * q)) = some v →
              loadVal m i64 (ρ.base 1 + BitVec.ofNat 64 (8 * q)) = some v := by
            intro ρ hV bs hblen hszr hsz1 m rf hout v hlv
            refine (loadVal_congr fun k hk => ?_).symm.trans hlv
            refine hout _ fun hmem => ?_
            rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hmem
            have hmem' := (hin_at_iff ρ hV bs hszr (by decide)
              (hslot_lt hhi hk hsz1)).mp hmem
            rw [hblen] at hmem'
            rcases hnot k hk with hne | hlt | hge
            · exact absurd hmem'.1.symm hne
            · exact Nat.not_lt_of_ge hmem'.2.1 hlt
            · exact Nat.not_lt_of_ge hge hmem'.2.2
          exact hm.ptrSlots 1 (by decide) fullM6HdrDesc hsd1 q hq v₁ v₂
            (hlift ρ₁ hvp.valid₁ bs₁ rfl hoff hsz1_1 m₁ rf₁ hr1_out v₁ hl1)
            (hlift ρ₂ hvp.valid₂ bs₂ hlen.symm hsz2r hsz2_1 m₂ rf₂ hr2_out v₂ hl2)
      fieldRanges₁ := fun r' hr' sd hsd _ hfr => by
        obtain ⟨rfl, rfl⟩ := hstruct hr' hsd; cases hfr
      fieldRanges₂ := fun r' hr' sd hsd _ hfr => by
        obtain ⟨rfl, rfl⟩ := hstruct hr' hsd; cases hfr }
  exact ⟨rf₁, rf₂, hqrem, sep_iff.mpr ⟨bs₂.At p₂, rf₂, hu2, hdj2, rfl, rfl⟩, hmem_rel⟩

public theorem memRel_bytesAt_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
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
  have hfit₁ : bs.length ≤ 2 ^ 64 := le_pow64_of_fits (hvp.valid₁.fits r hr) hoff
  have hget2 : ∀ (i : Nat) (hi : i < bs.length),
      m₂.get? ((ρ₂.base r + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) = some bs[i] := by
    intro i hi
    have h1_i := LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit₁ h1 hi
    rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
      ← hm.scalarBytes r hr (off + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hoff)
        (hscal i hi),
      ← LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, h1_i]
  have hptr : ∀ q : Nat, fullM6HdrDesc.slotKind q ≠ .scal →
      (r = 1 ∧ off ≤ 8 * q ∧ 8 * q < off + bs.length) ∨
      (∀ k < 8, r ≠ 1 ∨ 8 * q + k < off ∨ off + bs.length ≤ 8 * q + k) := by
    intro q hq; right; intro k hk
    by_cases hr1 : r = 1
    · right; exact hptr_disj hr1 q hq k hk
    · exact .inl hr1
  exact memRel_erase_block hvp hm hr rfl hoff hget2 hptr h1

public theorem memRel_bytes_in_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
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
  obtain ⟨off, hoff, rfl⟩ := bv64_of_inRange hlo hhi
  rw [bv64_base_add_off_shift]
  exact memRel_bytesAt_strip hvp hm hr0 hoff (fun _ _ => rfl) (fun h => by cases h) h1

private theorem array_eq_bytesAt {t : Ty} (p : BitVec 64) (xs : List (Val t))
    (hfit : t.bytes * xs.length ≤ 2 ^ 64) :
    array (t := t) p xs = Eq ((bytesOf (t := t) xs).At p) := by
  funext m; apply propext; constructor
  · intro h; exact (array_eq_bytesOf p xs hfit h).symm ▸ rfl
  · rintro rfl; exact array_bytes p xs hfit

private theorem memRel_m6ext_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {ext : List (BitVec 64)} (hext : ext.length = 288)
    {Q_rem : Mem 64 → Prop}
    (h1 : (array64 (ρ₁.base 1) ext ⋆ Q_rem) m₁) :
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (array64 (ρ₂.base 1) ext ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc rfl
  have hlen_b : (bytesOf (t := i64) ext).length = 2304 := by rw [bytesOf_length, hext]; decide
  have hfit_e : i64.bytes * ext.length ≤ 2 ^ 64 := by rw [hext]; decide
  rw [array64_eq_array, array_eq_bytesAt (t := i64) _ ext hfit_e] at h1
  rw [array64_eq_array, array_eq_bytesAt (t := i64) _ ext hfit_e]
  have hsc : ∀ i < (bytesOf (t := i64) ext).length,
      kissatRelocCfg.isScalarByte 1 (0 + i) = true := by
    intro i hi
    have hi2304 : i < 2304 := hlen_b ▸ hi
    unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot
    have hsd : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
    rw [hsd]; dsimp only
    have hlt : i < fullM6HdrDesc.size := Nat.lt_trans hi2304 (by decide : 2304 < 3456)
    simp only [Nat.zero_add, hlt, ↓reduceIte]
    have hdiv : i / 8 < 288 := Nat.div_lt_of_lt_mul hi2304
    by_cases hsk : fullM6HdrDesc.slotKind (i / 8) = .scal
    · rw [hsk]; rfl
    · exact absurd (fullM6HdrDesc_slotKind_ge288 hsk).1 (Nat.not_le_of_lt hdiv)
  have hdisj : (1 : Nat) = 1 → ∀ q, fullM6HdrDesc.slotKind q ≠ .scal →
      ∀ k < 8, 8 * q + k < 0 ∨ 0 + (bytesOf (t := i64) ext).length ≤ 8 * q + k := by
    intro _ q hq k _
    have hlo := (fullM6HdrDesc_slotKind_ge288 hq).1
    exact .inr (Nat.zero_add _ ▸ hlen_b ▸
      Nat.le_trans (Nat.mul_le_mul_left 8 hlo) (Nat.le_add_right _ k))
  rw [← BitVec.add_zero (ρ₁.base 1)] at h1
  rw [← BitVec.add_zero (ρ₂.base 1)]
  have hoff1 : 0 + (bytesOf (t := i64) ext).length ≤ ρ₁.size 1 :=
    Nat.zero_add _ ▸ hlen_b ▸ Nat.le_trans (by decide : 2304 ≤ 3456) hsz1
  exact memRel_bytesAt_strip hvp hm hr1 hoff1 hsc hdisj h1

public theorem memRel_fullHdr_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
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
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsz1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc rfl
  have hlen_eq : hd₁.toBytes.length = hd₂.toBytes.length := by
    rw [FullHdr.toBytes_length, FullHdr.toBytes_length]
  have hfit2 : hd₂.toBytes.length ≤ 2 ^ 64 := by rw [FullHdr.toBytes_length]; decide
  have hget2 : ∀ (i : Nat) (hi : i < hd₂.toBytes.length),
      m₂.get? ((ρ₂.base 1 + BitVec.ofNat 64 2304) + BitVec.ofNat 64 i) = some hd₂.toBytes[i] :=
    fun _ hi => LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit2 h2 hi
  have hptr : ∀ q : Nat, fullM6HdrDesc.slotKind q ≠ .scal →
      (1 = 1 ∧ 2304 ≤ 8 * q ∧ 8 * q < 2304 + hd₁.toBytes.length) ∨
      (∀ k < 8, 1 ≠ 1 ∨ 8 * q + k < 2304 ∨ 2304 + hd₁.toBytes.length ≤ 8 * q + k) := by
    intro q hq; obtain ⟨hlo, hhi⟩ := fullM6HdrDesc_slotKind_ge288 hq
    exact .inl ⟨rfl, Nat.mul_le_mul_left 8 hlo,
      FullHdr.toBytes_length hd₁ ▸ Nat.mul_lt_mul_of_pos_left hhi (by decide)⟩
  exact memRel_erase_block hvp hm hr1 hlen_eq (by rw [FullHdr.toBytes_length]; exact hsz1)
    hget2 hptr h1

public theorem memRel_dimacs_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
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
  have hdim_cur : ∀ (d : KissatDimacs) {k : Nat} (hk : k < 8),
      d.toBytes[16 + k]'(KissatDimacs.toBytes_length d ▸
        Nat.lt_trans (Nat.add_lt_add_left hk 16) (by decide : 24 < 32)) =
      (Int.toBytes 8 d.cur.toInt)[k]'(Int.toBytes_length 8 d.cur.toInt ▸ hk) := by
    intro d k hk
    simp only [KissatDimacs.toBytes]
    have hlen16 : (Int.toBytes 8 d.mv.toInt ++ Int.toBytes 8 d.nc.toInt).length = 16 := by
      rw [List.length_append, Int.toBytes_length, Int.toBytes_length]
    have h8c : (Int.toBytes 8 d.cur.toInt).length = 8 := Int.toBytes_length 8 d.cur.toInt
    rw [List.getElem_append_right (hlen16 ▸ Nat.le_add_right 16 k),
      List.getElem_append_left (by rw [hlen16, h8c, Nat.add_sub_cancel_left]; exact hk)]
    congr 1; rw [hlen16, Nat.add_sub_cancel_left]
  let hp₁ := ρ₁.base 1 + 2304#64
  let hp₂ := ρ₂.base 1 + 2304#64
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc hsd1
  have hfit_d : d₁.toBytes.length ≤ 2 ^ 64 := by rw [KissatDimacs.toBytes_length]; decide
  have hget1 : ∀ (i : Nat) (hi : i < 32), m₁.get? (hp₁ + BitVec.ofNat 64 i) =
      some (d₁.toBytes[i]'(KissatDimacs.toBytes_length d₁ ▸ hi)) :=
    fun _ hi =>
      LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit_d h1 (KissatDimacs.toBytes_length d₁ ▸ hi)
  have hload1_cur : loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * 290)) = some d₁.cur := by
    have hbs : m₁.loadBytes (ρ₁.base 1 + BitVec.ofNat 64 (8 * 290)) 8 =
        some (Int.toBytes 8 d₁.cur.toInt) := by
      rw [loadBytes_eq_some_iff]
      refine ⟨Int.toBytes_length _ _, fun k hk => ?_⟩
      have ha : ρ₁.base 1 + BitVec.ofNat 64 (8 * 290) + BitVec.ofNat 64 k =
          hp₁ + BitVec.ofNat 64 (16 + k) := by
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
          ← Nat.add_assoc]
      have h16k : 16 + k < 32 := Nat.lt_trans (Nat.add_lt_add_left hk 16) (by decide : 24 < 32)
      rw [ha, hget1 (16 + k) h16k, hdim_cur d₁ hk,
        List.getElem?_eq_getElem (Int.toBytes_length 8 d₁.cur.toInt ▸ hk)]
    have hlv := loadVal_i64_of_loadBytes hbs
    rwa [BitVec.ofInt_ofBytes_toBytes 64 8 rfl _] at hlv
  have h290_some : (m₂.loadBytes (ρ₂.base 1 + BitVec.ofNat 64 (8 * 290)) 8).isSome := by
    rw [loadBytes_isSome_iff]; intro k hk
    have ha : ρ₂.base 1 + BitVec.ofNat 64 (8 * 290) + BitVec.ofNat 64 k =
        ρ₂.base 1 + BitVec.ofNat 64 (2320 + k) :=
      LeanQbe.T.DetGrind.bv64_add_ofNat_assoc _ (8 * 290) k
    have hlt2320 : 2320 + k < ρ₁.size 1 :=
      Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.add_lt_add_left hk 2320) (by decide : 2328 < 3456)) hsz1
    rw [ha]; refine (hm.mappedEq 1 hr1 (2320 + k) hlt2320).mp ?_
    have ha1 : ρ₁.base 1 + BitVec.ofNat 64 (2320 + k) = hp₁ + BitVec.ofNat 64 (16 + k) := by
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, ← Nat.add_assoc]
    rw [ha1, hget1 (16 + k) (Nat.lt_trans (Nat.add_lt_add_left hk 16) (by decide : 24 < 32))]; rfl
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
    dsimp only [d₂]; rw [h1e, h2e, Placement.delta, LeanQbe.T.DetGrind.bv64_shift_add]
  have hcur : ValRel kissatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 d₁.cur d₂.cur := by
    rwa [← hv2_eq]
  refine ⟨hcur, ?_⟩
  have hget2 : ∀ (i : Nat) (hi : i < d₂.toBytes.length),
      m₂.get? (hp₂ + BitVec.ofNat 64 i) = some d₂.toBytes[i] := by
    intro i hi
    have hi32 : i < 32 := KissatDimacs.toBytes_length d₂ ▸ hi
    have hbs2_eq : bs2 = Int.toBytes 8 d₂.cur.toInt := by
      rw [← hv2_eq]
      exact (toBytes8_ofBytes_ofInt (loadBytes_eq_some_iff.mp hbs2).1).symm
    by_cases h16 : 16 ≤ i ∧ i < 24
    · have hk : i - 16 < 8 := Nat.sub_lt_left_of_lt_add h16.1 h16.2
      have ha : hp₂ + BitVec.ofNat 64 i =
          ρ₂.base 1 + BitVec.ofNat 64 (8 * 290) + BitVec.ofNat 64 (i - 16) := by
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
          show 8 * 290 = 2304 + 16 from rfl, Nat.add_assoc, Nat.add_sub_of_le h16.1]
      rw [ha, (loadBytes_eq_some_iff.mp hbs2).2 (i - 16) hk, hbs2_eq,
        List.getElem?_eq_getElem (Int.toBytes_length 8 d₂.cur.toInt ▸ hk)]
      apply congrArg some
      have hcur_eq := hdim_cur d₂ hk
      simp only [Nat.add_sub_of_le h16.1] at hcur_eq
      exact hcur_eq.symm
    · have ha1 : hp₁ + BitVec.ofNat 64 i = ρ₁.base 1 + BitVec.ofNat 64 (2304 + i) :=
        LeanQbe.T.DetGrind.bv64_add_ofNat_assoc _ 2304 i
      have ha2 : hp₂ + BitVec.ofNat 64 i = ρ₂.base 1 + BitVec.ofNat 64 (2304 + i) :=
        LeanQbe.T.DetGrind.bv64_add_ofNat_assoc _ 2304 i
      have hq : (2304 + i) / 8 = 288 + i / 8 :=
        show (8 * 288 + i) / 8 = 288 + i / 8 from Nat.mul_add_div (by decide) 288 i
      have hsc_i : kissatRelocCfg.isScalarByte 1 (2304 + i) = true := by
        unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot
        rw [hsd1]; dsimp only
        have hlt : 2304 + i < fullM6HdrDesc.size :=
          Nat.lt_trans (Nat.add_lt_add_left hi32 2304) (by decide : 2336 < 3456)
        simp only [hlt, ↓reduceIte, hq]
        have hdiv4 : i / 8 < 4 := Nat.div_lt_of_lt_mul hi32
        match hd8 : i / 8 with
        | 0 | 1 | 3 => rfl
        | 2 =>
          exfalso
          have hdm : 16 + i % 8 = i := by
            have := Nat.div_add_mod i 8; rw [hd8] at this; exact this
          exact h16 ⟨hdm ▸ Nat.le_add_right 16 _,
            hdm ▸ Nat.add_lt_add_left (Nat.mod_lt i (by decide : 0 < 8)) 16⟩
        | n + 4 =>
          rw [hd8] at hdiv4
          exact absurd hdiv4 (Nat.not_lt_of_ge (Nat.le_add_left 4 n))
      have hlt_sz : 2304 + i < ρ₁.size 1 :=
        Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.add_lt_add_left hi32 2304) (by decide : 2336 < 3456))
          hsz1
      rw [ha2, ← hm.scalarBytes 1 hr1 (2304 + i) hlt_sz hsc_i, ← ha1, hget1 i hi32]
      apply congrArg some
      simp only [KissatDimacs.toBytes, d₂]
      have hlen16 : (Int.toBytes 8 d₁.mv.toInt ++ Int.toBytes 8 d₁.nc.toInt).length = 16 := by
        rw [List.length_append, Int.toBytes_length, Int.toBytes_length]
      have hcr1 : (Int.toBytes 8 d₁.cur.toInt).length = 8 := Int.toBytes_length 8 d₁.cur.toInt
      have hcr2 : (Int.toBytes 8 (d₁.cur + ρ₁.delta ρ₂ 0).toInt).length = 8 :=
        Int.toBytes_length 8 _
      by_cases hlt16 : i < 16
      · conv => lhs; rw [List.getElem_append_left (hlen16 ▸ hlt16)]
        conv => rhs; rw [List.getElem_append_left (hlen16 ▸ hlt16)]
      · have hge16 : 16 ≤ i := Nat.le_of_not_lt hlt16
        have hge8 : 8 ≤ i - 16 :=
          Nat.le_sub_of_add_le' (Nat.le_of_not_lt (fun h => h16 ⟨hge16, h⟩))
        conv =>
          lhs
          rw [List.getElem_append_right (hlen16 ▸ hge16)]
          simp only [hlen16]
          rw [List.getElem_append_right (hcr1 ▸ hge8)]
          simp only [hcr1]
        conv =>
          rhs
          rw [List.getElem_append_right (hlen16 ▸ hge16)]
          simp only [hlen16]
          rw [List.getElem_append_right (hcr2 ▸ hge8)]
          simp only [hcr2]
  have hlen_eq : d₁.toBytes.length = d₂.toBytes.length := by
    rw [KissatDimacs.toBytes_length, KissatDimacs.toBytes_length]
  have hptr : ∀ q : Nat, fullM6HdrDesc.slotKind q ≠ .scal →
      (1 = 1 ∧ 2304 ≤ 8 * q ∧ 8 * q < 2304 + d₁.toBytes.length) ∨
      (∀ k < 8, 1 ≠ 1 ∨ 8 * q + k < 2304 ∨ 2304 + d₁.toBytes.length ≤ 8 * q + k) := by
    intro q hq
    obtain ⟨hlo, _⟩ := fullM6HdrDesc_slotKind_ge288 hq
    rw [KissatDimacs.toBytes_length]
    by_cases hq292 : q < 292
    · exact .inl ⟨rfl, Nat.mul_le_mul_left 8 hlo, Nat.mul_lt_mul_of_pos_left hq292 (by decide)⟩
    · exact .inr fun k _ => .inr (.inr (Nat.le_trans
        (Nat.mul_le_mul_left 8 (Nat.le_of_not_lt hq292)) (Nat.le_add_right _ k)))
  have hoff_d : 2304 + d₁.toBytes.length ≤ ρ₁.size 1 :=
    KissatDimacs.toBytes_length d₁ ▸ Nat.le_trans (by decide : 2336 ≤ 3456) hsz1
  exact memRel_erase_block hvp hm hr1 hlen_eq hoff_d hget2 hptr h1

public theorem memRel_array_inRData_strip {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {p₁ : BitVec 64} {xs : List (Val t)}
    (hin : InRData ρ₁ p₁ (t.bytes * xs.length))
    {Q_rem : Mem 64 → Prop} (h1 : (array (t := t) p₁ xs ⋆ Q_rem) m₁) :
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (array (t := t) (p₁ + ρ₁.delta ρ₂ 2) xs ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hr2 : 2 < kissatRelocCfg.numRegions := by decide
  obtain ⟨off, hoff, rfl⟩ := bv64_of_inRange hin.1 hin.2
  have hlen_fit : t.bytes * xs.length ≤ 2 ^ 64 := le_pow64_of_fits (hvp.valid₁.fits 2 hr2) hoff
  rw [bv64_base_add_off_shift]
  rw [array_eq_bytesAt _ xs hlen_fit] at h1
  rw [array_eq_bytesAt _ xs hlen_fit]
  have hoff' : off + (bytesOf (t := t) xs).length ≤ ρ₁.size 2 := by
    rw [bytesOf_length]; exact hoff
  exact memRel_bytesAt_strip hvp hm hr2 hoff' (fun _ _ => rfl) (fun h => by cases h) h1

public theorem memRel_arrSet_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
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

public theorem memRel_m6Mem_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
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
  rw [BitVec.add_sub_cancel (ρ₁.base 1) 2304#64] at h1
  rw [BitVec.add_sub_cancel (ρ₂.base 1) 2304#64]
  have h1' : (Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆
      ((array64 (ρ₁.base 1) ext ⋆ ArrSet h₁ as vs) ⋆ Q_rem)) m₁ := by fperm h1
  obtain ⟨_, rf1a, rf2a, hrem_a, hm2a, hmra⟩ := memRel_fullHdr_strip hvp hm h1'
  rw [sep_assoc] at hrem_a
  obtain ⟨rf1b, rf2b, hrem_b, hm2b, hmrb⟩ := memRel_m6ext_strip hvp hmra hext hrem_a
  obtain ⟨rf1c, rf2c, hrem_c, hm2c, hmrc⟩ := memRel_arrSet_strip hvp as hmrb hl hrdata hrem_b
  refine ⟨rf1c, rf2c, hrem_c, ?_, hmrc⟩
  have h2cb : (array64 (ρ₂.base 1) ext ⋆ (ArrSet h₂ as vs ⋆ Eq rf2c)) rf2a :=
    sep_eq_subst hm2b hm2c
  fperm (sep_eq_subst hm2a h2cb)

private theorem memRel_swpSched_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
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
  let p₁ := h₁.arena - BitVec.ofNat 64 (swpSchedBytes h₁)
  have hhi : p₁.toNat + bs.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2 := by
    rw [hbs_len]; exact hswp.2
  obtain ⟨off, hoff, hp1_eq⟩ := bv64_of_inRange hswp.1 hhi
  have h1b' : (Eq (bs.At (ρ₁.base 2 + BitVec.ofNat 64 off)) ⋆ Q_rem) m₁ := hp1_eq ▸ h1b
  obtain ⟨rf1, rf2, hrem, hm2, hmrel⟩ :=
    memRel_bytesAt_strip hvp hm hr2 hoff (fun _ _ => rfl) (fun h => by cases h) h1b'
  have hshift :
      ρ₂.base 2 + BitVec.ofNat 64 off = h₂.arena - BitVec.ofNat 64 (swpSchedBytes h₂) := by
    rw [← bv64_base_add_off_shift ρ₁ ρ₂ 2 off, ← hp1_eq, swpSchedBytes_relocateFullHdr]
    change (h₁.arena - BitVec.ofNat 64 (swpSchedBytes h₁)) + ρ₁.delta ρ₂ 2 =
      (h₁.arena + ρ₁.delta ρ₂ 2) - BitVec.ofNat 64 (swpSchedBytes h₁)
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.add_comm _ (ρ₁.delta ρ₂ 2), ← BitVec.add_assoc]
  rw [hshift] at hm2
  refine ⟨rf1, rf2, hrem, ?_, hmrel⟩
  have hbs2 : bs.length = swpSchedBytes h₂ := hbs_len.trans (swpSchedBytes_relocateFullHdr ..).symm
  exact sep_mono (fun _ hb => by
    have hr := bytes_to_region hb
    rwa [hbs2] at hr) hm2

public theorem memRel_m6SwpMem_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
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
      (swpSchedRegion h₁ ⋆ Q_rem)) m₁ := by fperm h1
  obtain ⟨rf1a, rf2a, hrem_a, hm2a, hmra⟩ := memRel_m6Mem_strip hvp hm hext hl hrdata h1'
  obtain ⟨rf1b, rf2b, hrem_b, hm2b, hmrb⟩ := memRel_swpSched_strip hvp hmra hswp hrem_a
  refine ⟨rf1b, rf2b, hrem_b, ?_, hmrb⟩
  fperm (sep_eq_subst hm2a hm2b)

public theorem memRel_wmMem_false_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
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
    have hsub : (b + 2304#64) - BitVec.ofNat 64 Spec.Config.m6ExtBytes = b :=
      BitVec.add_sub_cancel b 2304#64
    have hadd : (b + 2304#64) + Spec.Config.m6SwitchedOff = b + BitVec.ofNat 64 2864 := by
      dsimp only [Spec.Config.m6SwitchedOff]
      rw [BitVec.add_assoc]; rfl
    have hfit1 : i64.bytes * [sw].length ≤ 2 ^ 64 := by dsimp only [List.length]; decide
    have hcell : cell64 (b + BitVec.ofNat 64 2864) sw =
        Eq ((bytesOf (t := i64) [sw]).At (b + BitVec.ofNat 64 2864)) := by
      have ha1 : array64 (b + BitVec.ofNat 64 2864) [sw] =
          cell64 (b + BitVec.ofNat 64 2864) sw := by
        funext m
        simp only [array64_eq_array, array, cell64, cell, sep_emp, Ty.bytes, Ty.size,
          toBits, eq_comm, BitVec.setWidth_eq]
      rw [← ha1, array64_eq_array, array_eq_bytesAt (t := i64) _ [sw] hfit1]
    simp only [Spec.Config.wmMem, Bool.false_eq_true, ↓reduceIte, hsub, hadd, hcell]
  rw [hwm_rw (ρ₁.base 1), sep_assoc] at h1
  rw [hwm_rw (ρ₂.base 1)]
  obtain ⟨rf1a, rf2a, hrem_a, hm2a, hmra⟩ := memRel_m6ext_strip hvp hm hext h1
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc rfl
  have hlen8 : (bytesOf (t := i64) [sw]).length = 8 := by rw [bytesOf_length]; rfl
  have hsc : ∀ i < (bytesOf (t := i64) [sw]).length,
      kissatRelocCfg.isScalarByte 1 (2864 + i) = true := by
    intro i hi
    have hi8 : i < 8 := hlen8 ▸ hi
    unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot
    have hsd : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
    rw [hsd]; dsimp only
    have hlt : 2864 + i < fullM6HdrDesc.size :=
      Nat.lt_trans (Nat.add_lt_add_left hi8 2864) (by decide : 2872 < 3456)
    have hq : (2864 + i) / 8 = 358 := by
      have h1 : (8 * 358 + i) / 8 = 358 + i / 8 := Nat.mul_add_div (by decide) 358 i
      rw [show 2864 = 8 * 358 from rfl, h1, Nat.div_eq_of_lt hi8, Nat.add_zero]
    simp only [hlt, ↓reduceIte, hq]
    rfl
  have hdisj : (1 : Nat) = 1 → ∀ q, fullM6HdrDesc.slotKind q ≠ .scal →
      ∀ k < 8, 8 * q + k < 2864 ∨ 2864 + (bytesOf (t := i64) [sw]).length ≤ 8 * q + k := by
    intro _ q hq k hk
    have hne : q ≠ 358 := fun h => by subst h; exact hq rfl
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact .inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (8 * q))
        (Nat.mul_succ 8 q ▸ Nat.mul_le_mul_left 8 hlt : 8 * q + 8 ≤ 8 * 358))
    · exact .inr (hlen8 ▸ Nat.le_trans
        (Nat.mul_le_mul_left 8 hgt : 8 * 359 ≤ 8 * q) (Nat.le_add_right _ k))
  have hoff_w : 2864 + (bytesOf (t := i64) [sw]).length ≤ ρ₁.size 1 :=
    hlen8 ▸ Nat.le_trans (by decide : 2872 ≤ 3456) hsz1
  obtain ⟨rf1b, rf2b, hrem_b, hm2b, hmrb⟩ :=
    memRel_bytesAt_strip hvp hmra hr1 hoff_w hsc hdisj hrem_a
  refine ⟨rf1b, rf2b, hrem_b, ?_, hmrb⟩
  fperm (sep_eq_subst hm2a hm2b)

public theorem fullHdr_At_to_d_values (h : FullHdr) (hp : BitVec 64) {m : Mem 64}
    (hm : Eq (h.At hp) m) :
    (Eq (h.d.At hp) ⋆ region (hp + 32#64) 32 ⋆ cell64 (hp + 64#64) h.values ⋆
      region (hp + 72#64) 1080) m := by
  let ws0 := [h.d.mv, h.d.nc, h.d.cur, h.d.val]
  let ws1 := [h.arena_cap, h.wcap, h.arena_len, h.wlen]
  let ws2 := [h.values]
  let ws3 := (fullHdrWords h).drop 9
  have hws_eq : fullHdrWords h = ws0 ++ (ws1 ++ (ws2 ++ ws3)) := rfl
  have hwt : ∀ xs ys : List (BitVec 64),
      wordsToBytes (xs ++ ys) = wordsToBytes xs ++ wordsToBytes ys := fun _ _ =>
    List.flatMap_append
  have hto : h.toBytes =
      h.d.toBytes ++ (wordsToBytes ws1 ++ (wordsToBytes ws2 ++ wordsToBytes ws3)) := by
    rw [fullHdrToBytes_eq_wordsToBytes, hws_eq, hwt, hwt, hwt]
    have hd : h.d.toBytes = wordsToBytes ws0 := by
      simp only [KissatDimacs.toBytes, wordsToBytes, ws0, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [hd]
  have hlen1 : (wordsToBytes ws1).length = 32 := by
    simp only [wordsToBytes, ws1, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, Int.toBytes_length]
  have hb2 : wordsToBytes ws2 = Int.toBytes 8 h.values.toInt := by
    simp only [wordsToBytes, ws2, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hlen2 : (wordsToBytes ws2).length = 8 := hb2 ▸ Int.toBytes_length 8 _
  have hlen3 : (wordsToBytes ws3).length = 1080 := by
    have htot := FullHdr.toBytes_length h
    rw [hto, List.length_append, List.length_append, List.length_append,
      KissatDimacs.toBytes_length, hlen1, hlen2, ← Nat.add_assoc, ← Nat.add_assoc] at htot
    exact Nat.add_left_cancel (n := 72) htot
  change Eq (h.toBytes.At hp) m at hm
  rw [hto] at hm
  have hs0 := Mem.At_append_sep h.d.toBytes
    (wordsToBytes ws1 ++ (wordsToBytes ws2 ++ wordsToBytes ws3)) hp (by
      rw [KissatDimacs.toBytes_length, List.length_append, List.length_append, hlen1, hlen2,
        hlen3]; decide)
  rw [KissatDimacs.toBytes_length] at hs0
  have hs1 := Mem.At_append_sep (wordsToBytes ws1) (wordsToBytes ws2 ++ wordsToBytes ws3)
    (hp + 32#64) (by rw [hlen1, List.length_append, hlen2, hlen3]; decide)
  rw [hlen1, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hs1
  have hs2 := Mem.At_append_sep (wordsToBytes ws2) (wordsToBytes ws3) (hp + 64#64)
    (by rw [hlen2, hlen3]; decide)
  rw [hlen2, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hs2
  have hcell : Eq ((wordsToBytes ws2).At (hp + 64#64)) = cell64 (hp + 64#64) h.values := by
    rw [hb2]; rfl
  have hm2 : (Eq (h.d.toBytes.At hp) ⋆ (region (hp + 32#64) 32 ⋆
      (cell64 (hp + 64#64) h.values ⋆ region (hp + 72#64) 1080))) m := by
    refine sep_mono_r (fun m' hm' => ?_) ((congrFun hs0 m).mp hm)
    have h1m := (congrFun hs1 m').mp hm'
    refine sep_mono (fun _ hb => hlen1 ▸ bytes_to_region hb)
      (sep_mono_r (fun m'' hm'' => ?_) h1m)
    have h2m := (congrFun hs2 m'').mp hm''
    rw [hcell] at h2m
    exact sep_mono_r (fun _ hb => hlen3 ▸ bytes_to_region hb) h2m
  fperm hm2

end LeanQbe.T.Examples.Kissat.DetReloc
