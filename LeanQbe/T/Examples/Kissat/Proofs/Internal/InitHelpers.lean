/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.SlabChain
import Kraken.Separation
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Shared Array Peeling & Slab Collapse Helpers (`Proofs.Internal.InitHelpers`)

Provides `KissatDimacs`/`FullHdr` region conversions, list-driven `region` peeling & collapse
combinators, `full_avail_to_pre_arrays`, `initArrsRegionsMem_to_region`, and
`initStateArrsMem_to_region` for `kissat_init_state_impl` and `kissat_init_workspace`
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T.Examples.Kissat.Proofs.Lib

open Std.ExtHashMap LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.SlabChain
  (sepFoldL sepL sepFoldL_eq sepL_cons sepL_append RegCast regCasts_mono)
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal

/-! ## 1. Header Byte-Record Region Conversions -/

public theorem kissatDimacs_to_region (d : KissatDimacs) (p : BitVec 64) {m : Mem 64}
    (hm : Eq (d.At p) m) : region p 32 m := by
  have h1 := bytes_to_region hm; rwa [KissatDimacs.toBytes_length] at h1

public theorem fullHdr_to_region (h : FullHdr) (p : BitVec 64) {m : Mem 64}
    (hm : Eq (h.At p) m) : region p 1152 m := by
  have h1 := bytes_to_region hm; rwa [FullHdr.toBytes_length] at h1

/-! ## 2. List-Driven `region` & Array Peeling / Collapse Combinators -/

private theorem reg_pad_bits (b : Nat) (a : BitVec 64) (k n : Nat) (hk : b * k ≤ n)
    (hle : n ≤ 2 ^ 64) (m : Mem 64) (hm : region a n m) : ∃ xs : List (BitVec (8 * b)),
      xs.length = k ∧
      (array (t := .bits (8 * b)) a xs ⋆ region (a + BitVec.ofNat 64 (b * k)) (n - b * k)) m := by
  rw [← Nat.add_sub_cancel' hk, region_split (by omega)] at hm
  exact by simpa only [sep_ex_l, sep_pure_l] using
    sep_mono (fun _ hr => LeanQbe.T.region_to_array_bits (b := b) a k (by omega) hr) hm

private theorem reg_pad_i8 (a : BitVec 64) (k n : Nat) (hk : k ≤ n) (hle : n ≤ 2 ^ 64)
    (m : Mem 64) (hm : region a n m) : ∃ xs : List (BitVec 8),
      xs.length = k ∧ (array (t := i8) a xs ⋆ region (a + BitVec.ofNat 64 k) (n - k)) m := by
  simpa only [Nat.one_mul] using reg_pad_bits 1 a k n (by omega) hle m hm

private theorem sep_pair_merge {A P As Ps : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ P) ⋆ (As ⋆ Ps)) m) : ((A ⋆ As) ⋆ (P ⋆ Ps)) m := by sep_ac h

private theorem sep_pair_split {A P As Ps : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ As) ⋆ (P ⋆ Ps)) m) : ((A ⋆ P) ⋆ (As ⋆ Ps)) m := by sep_ac h

private noncomputable abbrev rc8 (a : BitVec 64) (n : Nat) (v : BitVec 8) (hf : n ≤ 2 ^ 64) :
    RegCast :=
  ⟨(array (t := i8) a (List.replicate n v), region a n), fun _ h => by
    simpa only [Nat.one_mul] using
      SlabChain.array_to_region (t := i8) (n := 1) rfl List.length_replicate (by omega) h⟩

private noncomputable abbrev rc32 (a : BitVec 64) (xs : List (BitVec 32)) (k n : Nat)
    (hl : xs.length = k) (hn : n = 4 * k) (hf : n ≤ 2 ^ 64) : RegCast :=
  ⟨(array (t := i32) a xs, region a n), fun _ h => by
    subst hn; exact SlabChain.array_to_region (t := i32) (by decide) hl hf h⟩

private noncomputable abbrev rc32r (a : BitVec 64) (k n : Nat) (v : BitVec 32) (hn : n = 4 * k)
    (hf : n ≤ 2 ^ 64) : RegCast := rc32 a (List.replicate k v) k n List.length_replicate hn hf

private noncomputable abbrev rc32z (a : BitVec 64) (k : Nat) (v : BitVec 32)
    (hf : 4 * k ≤ 2 ^ 64) : RegCast :=
  rc32r a k (4 * k) v rfl hf

private noncomputable abbrev rc32l (a : BitVec 64) (xs : List (BitVec 32)) {k : Nat}
    (hl : xs.length = k) (hf : 4 * k ≤ 2 ^ 64) : RegCast := rc32 a xs k (4 * k) hl rfl hf

private noncomputable abbrev rc64r (a : BitVec 64) (k : Nat) (v : BitVec 64)
    (hf : 8 * k ≤ 2 ^ 64) : RegCast :=
  ⟨(array64 a (List.replicate k v), region a (8 * k)), fun _ h => by
    rw [array64_eq_array] at h
    exact SlabChain.array_to_region (t := i64) (by decide) List.length_replicate hf h⟩

private def contigAddrs (a : BitVec 64) : List (BitVec 64 × Nat) → Prop
  | [] => True | b :: rest => b.1 = a ∧ contigAddrs (b.1 + BitVec.ofNat 64 b.2) rest

private abbrev sepRegions (ps : List (BitVec 64 × Nat)) : Mem 64 → Prop :=
  sepL (ps.map fun p => region p.1 p.2)

private def sumBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0 | x :: xs => f x + sumBy f xs

private theorem sepRegions_eq_region (a : BitVec 64) (total : Nat) :
    ∀ ps : List (BitVec 64 × Nat), contigAddrs a ps → sumBy Prod.snd ps = total →
      total ≤ 2 ^ 64 → sepRegions ps = region a total
  | [], _, hsum, _ => by
    dsimp only [sumBy] at hsum; subst hsum
    dsimp only [sepRegions, List.map, sepL]; rw [region_zero]
  | [(b, n)], hc, hsum, _ => by
    rcases hc with ⟨rfl, _⟩; dsimp only [sumBy] at hsum
    dsimp only [sepRegions, List.map, sepL, sepFoldL]; rw [show n = total by omega]
  | (b, n) :: q :: rest, hc, hsum, hfit => by
    rcases hc with ⟨rfl, hc'⟩; change n + sumBy Prod.snd (q :: rest) = total at hsum
    rw [show sepRegions ((b, n) :: q :: rest) = (region b n ⋆ sepRegions (q :: rest)) from
        sepL_cons _ _ _, sepRegions_eq_region (b + BitVec.ofNat 64 n) (total - n) (q :: rest) hc'
        (by omega) (by omega), ← region_split (by omega), show n + (total - n) = total by omega]

private def ArrOut (α : Type) : Nat → Type | 0 => Unit | n + 1 => List α × ArrOut α n

private def padOk {α : Type} : ∀ (ps : List (BitVec 64 × Nat × Nat)), ArrOut α ps.length → Prop
  | [], _ => True | (_, k, _) :: ps, (xs, ys) => xs.length = k ∧ padOk ps ys

private def padArrL {α : Type} (arr : BitVec 64 → List α → Mem 64 → Prop) :
    ∀ (ps : List (BitVec 64 × Nat × Nat)), ArrOut α ps.length → List (Mem 64 → Prop)
  | [], _ => [] | (a, _, _) :: ps, (xs, ys) => arr a xs :: padArrL arr ps ys

private def padPadL (sc : Nat → Nat) : List (BitVec 64 × Nat × Nat) → List (Mem 64 → Prop)
  | [] => []
  | (a, k, tot) :: ps => region (a + BitVec.ofNat 64 (sc k)) (tot - sc k) :: padPadL sc ps

private def padRegL (sc : Nat → Nat) : List (BitVec 64 × Nat × Nat) → List (Mem 64 → Prop)
  | [] => [] | (a, k, _) :: ps => region a (sc k) :: padRegL sc ps

private def padContig (a : BitVec 64) : List (BitVec 64 × Nat × Nat) → Prop
  | [] => True | (b, _, tot) :: ps => b = a ∧ padContig (b + BitVec.ofNat 64 tot) ps

private def padFit (sc : Nat → Nat) : List (BitVec 64 × Nat × Nat) → Prop
  | [] => True | (_, k, tot) :: ps => sc k ≤ tot ∧ padFit sc ps

private def padExact4 : List (BitVec 64 × Nat × Nat) → Prop
  | [] => True | (_, k, tot) :: ps => 4 * k = tot ∧ padExact4 ps

private theorem padExact4_props : ∀ ps, padExact4 ps →
    padFit (4 * ·) ps ∧ sepL (padPadL (4 * ·) ps) = emp
  | [], _ => ⟨trivial, rfl⟩
  | [(_, _, _)], ⟨heq, _⟩ => ⟨⟨Nat.le_of_eq heq, trivial⟩,
    by dsimp only [padPadL, sepL, sepFoldL]; rw [← heq, Nat.sub_self, region_zero]⟩
  | (_, _, _) :: (c, k', tot') :: ps, ⟨heq, hp⟩ =>
    have ih := padExact4_props ((c, k', tot') :: ps) hp
    ⟨⟨Nat.le_of_eq heq, ih.1⟩,
     by dsimp only [padPadL]; rw [sepL_cons, ← heq, Nat.sub_self, region_zero, emp_sep]; exact ih.2⟩

private theorem peelPadList (sc : Nat → Nat) {α : Type} (arr : BitVec 64 → List α → Mem 64 → Prop)
    (peel1 : ∀ a k tot, sc k ≤ tot → tot ≤ 2 ^ 64 → ∀ m, region a tot m → ∃ xs : List α,
      xs.length = k ∧ (arr a xs ⋆ region (a + BitVec.ofNat 64 (sc k)) (tot - sc k)) m)
    (a : BitVec 64) (total : Nat) : ∀ (ps : List (BitVec 64 × Nat × Nat)) {m : Mem 64},
      padContig a ps → sumBy (fun p => p.2.2) ps = total → total ≤ 2 ^ 64 →
      padFit sc ps → region a total m → ∃ out : ArrOut α ps.length,
        padOk ps out ∧ (sepL (padArrL arr ps out) ⋆ sepL (padPadL sc ps)) m
  | [], _, _, hsum, _, _, hm => ⟨(), trivial, by
    dsimp only [sumBy] at hsum; subst hsum
    dsimp only [padArrL, padPadL, sepL]; rw [sep_emp]; rwa [region_zero] at hm⟩
  | [(b, k, tot)], m, hc, hsum, hfit, ⟨hle, _⟩, hm => by
    rcases hc with ⟨rfl, _⟩; dsimp only [sumBy] at hsum
    rw [show total = tot by omega] at hfit hm; obtain ⟨xs, hl, hm'⟩ := peel1 b k tot hle hfit m hm
    exact ⟨(xs, ()), ⟨hl, trivial⟩, hm'⟩
  | (b, k, tot) :: (c, k', tot') :: ps, m, hc, hsum, hfit, ⟨hle, hf'⟩, hm => by
    rcases hc with ⟨rfl, hc'⟩
    change tot + sumBy (fun p => p.2.2) ((c, k', tot') :: ps) = total at hsum
    rw [← show tot + (total - tot) = total by omega, region_split (by omega)] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨xs, hl, h1'⟩ := peel1 b k tot hle (by omega) m1 h1
    obtain ⟨⟨ys, zs⟩, hok, h2'⟩ := peelPadList sc arr peel1 (b + BitVec.ofNat 64 tot)
      (total - tot) ((c, k', tot') :: ps) hc' (by omega) (by omega) hf' h2
    refine ⟨(xs, ys, zs), ⟨hl, hok⟩, ?_⟩; dsimp only [padArrL, padPadL] at h2' ⊢
    rw [sepL_cons, sepL_cons]; exact sep_pair_merge (sep_iff.mpr ⟨m1, m2, hu, hd, h1', h2'⟩)

private theorem collapsePadList (sc : Nat → Nat) (a : BitVec 64) (total : Nat) :
    ∀ (ps : List (BitVec 64 × Nat × Nat)) {m : Mem 64}, padContig a ps →
      sumBy (fun p => p.2.2) ps = total → total ≤ 2 ^ 64 → padFit sc ps →
      (sepL (padRegL sc ps) ⋆ sepL (padPadL sc ps)) m → region a total m
  | [], _, _, hsum, _, _, hm => by
    dsimp only [sumBy] at hsum; subst hsum
    dsimp only [padRegL, padPadL, sepL] at hm; rw [sep_emp] at hm; rwa [region_zero]
  | [(b, k, tot)], _, hc, hsum, hfit, ⟨hle, _⟩, hm => by
    rcases hc with ⟨rfl, _⟩; dsimp only [sumBy] at hsum
    dsimp only [padRegL, padPadL, sepL, sepFoldL] at hm
    rw [region_merge_eq (Nat.add_sub_cancel' hle) (by omega)] at hm; rwa [show total = tot by omega]
  | (b, k, tot) :: (c, k', tot') :: ps, _, hc, hsum, hfit, ⟨hle, hf'⟩, hm => by
    rcases hc with ⟨rfl, hc'⟩
    change tot + sumBy (fun p => p.2.2) ((c, k', tot') :: ps) = total at hsum
    dsimp only [padRegL, padPadL] at hm; rw [sepL_cons, sepL_cons] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (sep_pair_split hm)
    rw [region_merge_eq (Nat.add_sub_cancel' hle) (by omega)] at h1
    rw [← show tot + (total - tot) = total by omega, region_split (by omega)]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, collapsePadList sc (b + BitVec.ofNat 64 tot)
      (total - tot) ((c, k', tot') :: ps) hc' (by omega) (by omega) hf' h2⟩

private theorem peel_i32_exact_list (a : BitVec 64) (total : Nat)
    (ps : List (BitVec 64 × Nat × Nat)) {m : Mem 64} (hc : padContig a ps)
    (hsum : sumBy (fun p => p.2.2) ps = total) (hfit : total ≤ 2 ^ 64) (he : padExact4 ps)
    (hm : region a total m) : ∃ out : ArrOut (BitVec 32) ps.length,
      padOk ps out ∧ sepL (padArrL (array (t := i32)) ps out) m := by
  have hp := padExact4_props ps he; obtain ⟨out, hok, hm'⟩ :=
    peelPadList (4 * ·) (array (t := i32)) (reg_pad_bits 4) a total ps hc hsum hfit hp.1 hm
  rw [hp.2, sep_emp] at hm'; exact ⟨out, hok, hm'⟩

/-! ## 3. Layout Geometry Extraction from `InitStateHdrOk` -/

/-- Pure geometry & pointer equations extracted from `initPtrsUpd` + arena allocations. -/
public structure InitGeom (hd : FullHdr) (hp : BitVec 64) (avail : Nat) : Prop where
  mx_lt : hd.max_vars.toNat < 2 * dimacsBound
  ac_lt : hd.arena_cap.toNat < 2 * dimacsBound
  wc_lt : hd.wcap.toNat < 2 * dimacsBound
  dc_lt : hd.delayed_cap.toNat < dimacsBound
  rc_lt : hd.red_cap.toNat < 2 * dimacsBound
  ec_lt : hd.extend_cap.toNat < dimacsBound
  sc_lt : hd.scratch_cap.toNat < dimacsBound
  avail_ge : 1152 ≤ avail
  hp_fit : hp.toNat + avail < 2 ^ 64
  hsize :
    fullFixedBytes hd.max_vars.toNat + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
      12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat +
      4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat ≤ avail
  ptrs_eq : initPtrsUpd hd hp hd.max_vars.toNat = hd
  watch_stk_eq : hd.watch_stk = hd.arena + BitVec.ofNat 64 (4 * hd.arena_cap.toNat)
  delayed_eq : hd.delayed = hd.watch_stk + BitVec.ofNat 64 (4 * hd.wcap.toNat)
  red_refs_eq : hd.red_refs = hd.delayed + BitVec.ofNat 64 (12 * hd.delayed_cap.toNat)
  extend_stk_eq : hd.extend_stk = hd.red_refs + BitVec.ofNat 64 (4 * hd.red_cap.toNat)
  scratch_buf_eq : hd.scratch_buf = hd.extend_stk + BitVec.ofNat 64 (4 * hd.extend_cap.toNat)

public theorem initGeom_of_hdrOk {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {j : Nat} {rest : List UInt8}
    {fuel : BitVec 64} (h : InitStateHdrOk hd hp avail cnf_ptr cnfBytes j rest fuel) :
    InitGeom hd hp avail :=
  ⟨h.max_vars_lt, h.arena_cap_lt, h.wcap_lt, h.delayed_cap_lt, h.red_cap_lt, h.extend_cap_lt,
    h.scratch_cap_lt, h.avail_ge, h.hp_fit, h.hsize, h.ptrs_eq, h.watch_stk_eq, h.delayed_eq,
    h.red_refs_eq, h.extend_stk_eq, h.scratch_buf_eq⟩

private theorem initGeom_ptrs {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) : let mx := hd.max_vars.toNat
    let vb := BitVec.ofNat 64 (valsBytes mx); let mb := BitVec.ofNat 64 (markBytes mx)
    let ub := BitVec.ofNat 64 (u32FullBytes mx); let u64b := BitVec.ofNat 64 (8 * mx)
    hd.values = hp + 1152#64 ∧ hd.walk_vals = hd.values + vb ∧ hd.lit_mark = hd.walk_vals + vb ∧
    hd.mark = hd.lit_mark + vb ∧ hd.phases = hd.mark + mb ∧ hd.phases_target = hd.phases + mb ∧
    hd.phases_best = hd.phases_target + mb ∧ hd.walk_best = hd.phases_best + mb ∧
    hd.flags = hd.walk_best + mb ∧ hd.level = hd.flags + ub ∧ hd.reason = hd.level + ub ∧
    hd.trail = hd.reason + ub ∧ hd.trail_pos = hd.trail + ub ∧ hd.tmp_lits = hd.trail_pos + ub ∧
    hd.heap = hd.tmp_lits + ub ∧ hd.pos = hd.heap + ub ∧ hd.min_clr = hd.pos + ub ∧
    hd.shrink_stk = hd.min_clr + ub ∧ hd.q_prev = hd.shrink_stk + ub ∧
    hd.q_next = hd.q_prev + ub ∧ hd.q_stamp = hd.q_next + ub ∧
    hd.frame_trail = hd.q_stamp + ub ∧ hd.frame_dec = hd.frame_trail + ub ∧
    hd.watch_vec = hd.frame_dec + ub ∧ hd.repr = hd.watch_vec + BitVec.ofNat 64 (16 * mx) ∧
    hd.wsort = hd.repr + u64b ∧ hd.work_stk1 = hd.wsort + u64b ∧
    hd.work_stk2 = hd.work_stk1 + u64b ∧ hd.tarjan_mark = hd.work_stk2 + u64b ∧
    hd.tarjan_reach = hd.tarjan_mark + u64b ∧ hd.score = hd.tarjan_reach + u64b ∧
    hd.sim_sig = hd.score + u64b ∧ hd.min_stk = hd.sim_sig + u64b ∧
    hd.glue_used = hd.min_stk + BitVec.ofNat 64 (8 * fullMinDepthOf mx) ∧
    hd.last_learned = hd.glue_used + 256#64 ∧ hd.arena = hd.last_learned + 64#64 + ub := by
  rw [← hg.ptrs_eq]; unfold initPtrsUpd; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fixed_arr_bounds {mx : Nat} (hmx : mx < 2 * dimacsBound) :
    2 * mx ≤ valsBytes mx ∧ mx ≤ markBytes mx ∧ 4 * (mx + 1) ≤ u32FullBytes mx ∧
    4 * mx ≤ u32FullBytes mx ∧ 5 * u32FullBytes mx ≤ 2 ^ 64 ∧
    3 * valsBytes mx + 5 * markBytes mx ≤ 2 ^ 64 := by
  unfold dimacsBound at hmx; unfold valsBytes markBytes u32FullBytes
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem mul4_2 (n : Nat) : 4 * (2 * n) = 8 * n := by omega
private theorem mul4_4 (n : Nat) : 4 * (4 * n) = 16 * n := by omega
private theorem mul4_3 (n : Nat) : 4 * (3 * n) = 12 * n := by omega

private theorem avail_sums (mx ac wc dc rc ec sc avail : Nat) (hmx : mx < 2 * dimacsBound)
    (hfit : avail ≤ 2 ^ 64)
    (hsz : fullFixedBytes mx + 4 * ac + 4 * wc + 12 * dc + 4 * rc + 4 * ec + 4 * sc ≤ avail) :
    ((3 * valsBytes mx + 5 * markBytes mx) + (5 * u32FullBytes mx + (5 * u32FullBytes mx +
      (5 * u32FullBytes mx + ((avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx +
      15 * u32FullBytes mx)) + 0)))) = avail - 1152) ∧
    ((3 * valsBytes mx + 5 * markBytes mx) + (5 * u32FullBytes mx + (5 * u32FullBytes mx +
      (5 * u32FullBytes mx + (64 * mx + (8 * mx + (8 * mx + ((8 * fullMinDepthOf mx + 320) +
      (u32FullBytes mx + ((4 * ac + 4 * wc + 12 * dc + 4 * rc + 4 * ec + 4 * sc) + ((avail -
      (fullFixedBytes mx + 4 * ac + 4 * wc + 12 * dc + 4 * rc + 4 * ec + 4 * sc)) + 0))))))))))
      = avail - 1152) ∧
    (16 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx +
      (8 * fullMinDepthOf mx + (256 + (64 + (u32FullBytes mx + (4 * ac + (4 * wc + (12 * dc +
      (4 * rc + (4 * ec + (4 * sc + ((avail - (fullFixedBytes mx + 4 * ac + 4 * wc + 12 * dc +
      4 * rc + 4 * ec + 4 * sc)) + 0))))))))))))))))))) =
      avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx + 15 * u32FullBytes mx)) ∧
    64 * mx ≤ 2 ^ 64 ∧ 8 * fullMinDepthOf mx + 320 ≤ 2 ^ 64 ∧
    4 * ac + 4 * wc + 12 * dc + 4 * rc + 4 * ec + 4 * sc ≤ 2 ^ 64 ∧ 8 * mx ≤ 2 ^ 64 := by
  unfold dimacsBound at hmx; unfold fullFixedBytes at hsz ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem slot_sums_nat (mx md ac wc dc rc ec sc : Nat) :
    (valsBytes mx + (valsBytes mx + (valsBytes mx + (markBytes mx + (markBytes mx +
      (markBytes mx + (markBytes mx + (markBytes mx + 0))))))) =
      3 * valsBytes mx + 5 * markBytes mx) ∧
    (16 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx + 0)))))) = 64 * mx) ∧
    (8 * md + (256 + (64 + 0)) = 8 * md + 320) ∧
    (4 * ac + (4 * wc + (12 * dc + (4 * rc + (4 * ec + (4 * sc + 0))))) =
      4 * ac + 4 * wc + 12 * dc + 4 * rc + 4 * ec + 4 * sc) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem initGeom_blockPtrs {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) : let mx := hd.max_vars.toNat; let vb := valsBytes mx
    let mb := markBytes mx; let ub := u32FullBytes mx
    hd.flags = hd.values + BitVec.ofNat 64 (3 * vb + 5 * mb) ∧
    hd.tmp_lits = hd.flags + BitVec.ofNat 64 (5 * ub) ∧
    hd.q_prev = hd.tmp_lits + BitVec.ofNat 64 (5 * ub) ∧
    hd.watch_vec = hd.q_prev + BitVec.ofNat 64 (5 * ub) ∧
    hd.score = hd.watch_vec + BitVec.ofNat 64 (64 * mx) ∧
    hd.min_stk = hd.sim_sig + BitVec.ofNat 64 (8 * mx) ∧
    hd.last_learned + 64#64 = hd.min_stk + BitVec.ofNat 64 (8 * fullMinDepthOf mx + 320) ∧
    hd.arena = (hd.last_learned + 64#64) + BitVec.ofNat 64 ub ∧
    hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat) = hd.arena + BitVec.ofNat 64
      (4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat + 12 * hd.delayed_cap.toNat +
        4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat) := by
  obtain ⟨_, pwv, plm, pmk, pph, ppt, ppb, pwb, pfl, plv, prs, ptr, ptp, ptm, php, ppo, pmc, psh,
    pqp, pqn, pqs, pft, pfd, pwv2, prp, pws, pws1, pws2, ptm2, ptr2, psc, _, pms, pgu, pll, par⟩ :=
    initGeom_ptrs hg
  refine ⟨by rw [pfl, pwb, ppb, ppt, pph, pmk, plm, pwv]; simp only
    [Lib.KissatBvKit.bv64_add_ofNat_eq]
             congr 2; omega,
    by rw [ptm, ptp, ptr, prs, plv]; simp only [Lib.KissatBvKit.bv64_add_ofNat_eq]; congr 2; omega,
    by rw [pqp, psh, pmc, ppo, php]; simp only [Lib.KissatBvKit.bv64_add_ofNat_eq]; congr 2; omega,
    by rw [pwv2, pfd, pft, pqs, pqn]; simp only [Lib.KissatBvKit.bv64_add_ofNat_eq]; congr 2; omega,
    by rw [psc, ptr2, ptm2, pws2, pws1, pws, prp]
       simp only [Lib.KissatBvKit.bv64_add_ofNat_eq]; congr 2; omega,
    pms, by rw [pll, pgu, show (256#64 : BitVec 64) = BitVec.ofNat 64 256 from rfl,
      show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl]; simp only
        [Lib.KissatBvKit.bv64_add_ofNat_eq], par,
    by rw [hg.scratch_buf_eq, hg.extend_stk_eq, hg.red_refs_eq, hg.delayed_eq, hg.watch_stk_eq]
       simp only [Lib.KissatBvKit.bv64_add_ofNat_eq]⟩

/-! ## 4. Peeling `region (hp + 1152#64) (avail - 1152)` into Pre-Arrays + Pad -/

private noncomputable abbrev bytesSlots (hd : FullHdr) : List (BitVec 64 × Nat × Nat) :=
  let mx := hd.max_vars.toNat; let vb := valsBytes mx; let mb := markBytes mx
  [ (hd.values, 2 * mx, vb), (hd.walk_vals, 2 * mx, vb), (hd.lit_mark, 2 * mx, vb),
    (hd.mark, mx, mb), (hd.phases, mx, mb), (hd.phases_target, mx, mb),
    (hd.phases_best, mx, mb), (hd.walk_best, mx, mb) ]

private theorem peel_u32_5_exact {a1 a2 a3 a4 a5 : BitVec 64} {k1 k2 k3 k4 k5 ub : Nat}
    (ha2 : a2 = a1 + BitVec.ofNat 64 ub) (ha3 : a3 = a2 + BitVec.ofNat 64 ub)
    (ha4 : a4 = a3 + BitVec.ofNat 64 ub) (ha5 : a5 = a4 + BitVec.ofNat 64 ub)
    (hk1 : 4 * k1 ≤ ub) (hk2 : 4 * k2 ≤ ub) (hk3 : 4 * k3 ≤ ub) (hk4 : 4 * k4 ≤ ub)
    (hk5 : 4 * k5 ≤ ub) (hub : 5 * ub ≤ 2 ^ 64) {m : Mem 64} (hm : region a1 (5 * ub) m) :
    ∃ x1 x2 x3 x4 x5 : List (BitVec 32), x1.length = k1 ∧ x2.length = k2 ∧ x3.length = k3 ∧
      x4.length = k4 ∧ x5.length = k5 ∧ ((array (t := i32) a1 x1 ⋆ array (t := i32) a2 x2 ⋆
        array (t := i32) a3 x3 ⋆ array (t := i32) a4 x4 ⋆ array (t := i32) a5 x5) ⋆
       (region (a1 + BitVec.ofNat 64 (4 * k1)) (ub - 4 * k1) ⋆ region (a2 + BitVec.ofNat 64
        (4 * k2)) (ub - 4 * k2) ⋆ region (a3 + BitVec.ofNat 64 (4 * k3)) (ub - 4 * k3) ⋆
        region (a4 + BitVec.ofNat 64 (4 * k4)) (ub - 4 * k4) ⋆
        region (a5 + BitVec.ofNat 64 (4 * k5)) (ub - 4 * k5))) m := by
  let ps := [(a1, k1, ub), (a2, k2, ub), (a3, k3, ub), (a4, k4, ub), (a5, k5, ub)]
  obtain ⟨⟨x1, x2, x3, x4, x5, _⟩, ⟨l1, l2, l3, l4, l5, _⟩, hm'⟩ := peelPadList (4 * ·)
    (array (t := i32)) (reg_pad_bits 4) a1 (5 * ub) ps ⟨rfl, ha2, ha3, ha4, ha5, trivial⟩
    (by dsimp only [ps, sumBy]; omega) hub ⟨hk1, hk2, hk3, hk4, hk5, trivial⟩ hm
  exact ⟨x1, x2, x3, x4, x5, l1, l2, l3, l4, l5, hm'⟩

/-- Uninitialized pre-arrays for `kissat_zero_tables_part1`. -/
public def prePart1Arrs (hd : FullHdr)
    (vals wvals lmrk : List (BitVec 8))
    (wvec repr tmk trc wstk mstk gu ll : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i8) hd.values vals ⋆ array (t := i8) hd.walk_vals wvals ⋆
  array (t := i8) hd.lit_mark lmrk ⋆ array (t := i32) hd.watch_vec wvec ⋆
  array (t := i32) hd.repr repr ⋆ array (t := i32) hd.tarjan_mark tmk ⋆
  array (t := i32) hd.tarjan_reach trc ⋆ array (t := i32) hd.watch_stk wstk ⋆
  array (t := i32) hd.min_stk mstk ⋆ array (t := i32) hd.glue_used gu ⋆
  array (t := i32) hd.last_learned ll

/-- Uninitialized pre-arrays for `kissat_zero_tables_part2`. -/
public def prePart2Arrs (hd : FullHdr)
    (mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32))
    (sc sig : List (BitVec 64)) : Mem 64 → Prop :=
  array (t := i8) hd.mark mrk ⋆ array (t := i8) hd.phases ph ⋆
  array (t := i8) hd.phases_target ptgt ⋆ array (t := i8) hd.phases_best pbst ⋆
  array (t := i8) hd.walk_best wbst ⋆ array (t := i32) hd.flags fl ⋆
  array (t := i32) hd.level lvl ⋆ array (t := i32) hd.reason rsns ⋆
  array (t := i32) hd.heap hpa ⋆ array (t := i32) hd.pos pos ⋆
  array (t := i32) hd.q_prev qp ⋆ array (t := i32) hd.q_next qn ⋆
  array (t := i32) hd.q_stamp qs ⋆ array (t := i32) hd.frame_trail ftrl ⋆
  array (t := i32) hd.frame_dec fdec ⋆ array64 hd.score sc ⋆ array64 hd.sim_sig sig

public theorem prePart1Arrs_eq (hd : FullHdr)
    (vals wvals lmrk : List (BitVec 8))
    (wvec repr tmk trc wstk mstk gu ll : List (BitVec 32)) :
    prePart1Arrs hd vals wvals lmrk wvec repr tmk trc wstk mstk gu ll =
      (array (t := i8) hd.values vals ⋆ array (t := i8) hd.walk_vals wvals ⋆
       array (t := i8) hd.lit_mark lmrk ⋆ array (t := i32) hd.watch_vec wvec ⋆
       array (t := i32) hd.repr repr ⋆ array (t := i32) hd.tarjan_mark tmk ⋆
       array (t := i32) hd.tarjan_reach trc ⋆ array (t := i32) hd.watch_stk wstk ⋆
       array (t := i32) hd.min_stk mstk ⋆ array (t := i32) hd.glue_used gu ⋆
       array (t := i32) hd.last_learned ll) := by
  unfold prePart1Arrs; rfl

public theorem prePart2Arrs_eq (hd : FullHdr)
    (mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32))
    (sc sig : List (BitVec 64)) :
    prePart2Arrs hd mrk ph ptgt pbst wbst fl lvl rsns hpa pos qp qn qs ftrl fdec sc sig =
      (array (t := i8) hd.mark mrk ⋆ array (t := i8) hd.phases ph ⋆
       array (t := i8) hd.phases_target ptgt ⋆ array (t := i8) hd.phases_best pbst ⋆
       array (t := i8) hd.walk_best wbst ⋆ array (t := i32) hd.flags fl ⋆
       array (t := i32) hd.level lvl ⋆ array (t := i32) hd.reason rsns ⋆
       array (t := i32) hd.heap hpa ⋆ array (t := i32) hd.pos pos ⋆
       array (t := i32) hd.q_prev qp ⋆ array (t := i32) hd.q_next qn ⋆
       array (t := i32) hd.q_stamp qs ⋆ array (t := i32) hd.frame_trail ftrl ⋆
       array (t := i32) hd.frame_dec fdec ⋆ array64 hd.score sc ⋆ array64 hd.sim_sig sig) := by
  unfold prePart2Arrs; rfl

private theorem sep_peel_blocks_repack
    {V WV LM MRK PH PT PB WB PADB FL LV RSN TRL TP PA TMP HP PS MC SHR PB2 : Mem 64 → Prop}
    {QP QN QS FT FD PC WVC RPR WS W1 W2 TMK TRC SC SG MSTK GU LL PLL : Mem 64 → Prop}
    {AR WSTK DEL RD EXT SBF SLK : Mem 64 → Prop} {m : Mem 64}
    (h : (((V ⋆ WV ⋆ LM ⋆ MRK ⋆ PH ⋆ PT ⋆ PB ⋆ WB) ⋆ PADB) ⋆
        (((FL ⋆ LV ⋆ RSN ⋆ TRL ⋆ TP) ⋆ PA) ⋆ (((TMP ⋆ HP ⋆ PS ⋆ MC ⋆ SHR) ⋆ PB2) ⋆
         (((QP ⋆ QN ⋆ QS ⋆ FT ⋆ FD) ⋆ PC) ⋆ ((WVC ⋆ RPR ⋆ WS ⋆ W1 ⋆ W2 ⋆ TMK ⋆ TRC) ⋆
          (SC ⋆ (SG ⋆ ((MSTK ⋆ GU ⋆ LL) ⋆
           (PLL ⋆ ((AR ⋆ WSTK ⋆ DEL ⋆ RD ⋆ EXT ⋆ SBF) ⋆ SLK)))))))))) m) :
    ((V ⋆ WV ⋆ LM ⋆ WVC ⋆ RPR ⋆ TMK ⋆ TRC ⋆ WSTK ⋆ MSTK ⋆ GU ⋆ LL) ⋆
     (MRK ⋆ PH ⋆ PT ⋆ PB ⋆ WB ⋆ FL ⋆ LV ⋆ RSN ⋆ HP ⋆ PS ⋆ QP ⋆ QN ⋆ QS ⋆ FT ⋆ FD ⋆ SC ⋆ SG) ⋆
     (TRL ⋆ TP ⋆ TMP ⋆ MC ⋆ SHR ⋆ WS ⋆ W1 ⋆ W2 ⋆ AR ⋆ DEL ⋆ RD ⋆ EXT ⋆ SBF) ⋆
     (PADB ⋆ PA ⋆ PB2 ⋆ PC ⋆ PLL ⋆ SLK)) m := sep_ac h

/-- Peel `region (hp + 1152#64) (avail - 1152)` into pre-arrays for `zero_tables_part1`/`part2`
plus `initDynArrsMem` and `initPad`. -/
public theorem full_avail_to_pre_arrays {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) {m : Mem 64}
    (hm : region (hp + 1152#64) (avail - 1152) m) :
    let mx := hd.max_vars.toNat
    let md := fullMinDepthOf mx
    ∃ (vals wvals lmrk mrk ph ptgt pbst wbst : List (BitVec 8))
      (wvec repr tmk trc mstk gu ll fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32))
      (sc sig : List (BitVec 64))
      (a : InitDynArrs mx hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat
        hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat),
      vals.length = 2 * mx ∧ wvals.length = 2 * mx ∧ lmrk.length = 2 * mx ∧
      wvec.length = 4 * mx ∧ repr.length = 2 * mx ∧ tmk.length = 2 * mx ∧ trc.length = 2 * mx ∧
      mstk.length = 2 * md ∧ gu.length = 64 ∧ ll.length = 16 ∧
      mrk.length = mx ∧ ph.length = mx ∧ ptgt.length = mx ∧ pbst.length = mx ∧ wbst.length = mx ∧
      fl.length = mx ∧ lvl.length = mx ∧ rsns.length = mx ∧ hpa.length = mx ∧ pos.length = mx ∧
      qp.length = mx ∧ qn.length = mx ∧ qs.length = mx ∧ ftrl.length = mx + 1 ∧
      fdec.length = mx + 1 ∧ sc.length = mx ∧ sig.length = mx ∧
      (prePart1Arrs hd vals wvals lmrk wvec repr tmk trc a.wstk mstk gu ll ⋆
       prePart2Arrs hd mrk ph ptgt pbst wbst fl lvl rsns hpa pos qp qn qs ftrl fdec sc sig ⋆
       initDynArrsMem hd a ⋆ initPad hd avail) m := by
  obtain ⟨pv, pwv, plm, pmk, pph, ppt, ppb, pwb, _, plv, prs, ptr, ptp, _, php, ppo, pmc, psh, _,
    pqn, pqs, pft, pfd, _, prp, pws, pws1, pws2, ptm2, ptr2, _, psg, _, pgu, pll, _⟩ :=
    initGeom_ptrs hg
  obtain ⟨fl_eq, tm_eq, qp_eq, wv_eq, sc_eq, ms_eq, ll_eq, ar_eq, en_eq⟩ := initGeom_blockPtrs hg
  have hfit := hg.hp_fit; have hav := hg.avail_ge
  obtain ⟨hv, hmk, hu4, hu, hub5, hbb⟩ := fixed_arr_bounds hg.mx_lt
  let mx := hd.max_vars.toNat; let md := fullMinDepthOf mx; let vb := valsBytes mx
  let mb := markBytes mx; let ub := u32FullBytes mx
  let dyn := 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat + 12 * hd.delayed_cap.toNat +
    4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat
  let slack := avail - (fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
    12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
    4 * hd.scratch_cap.toNat)
  have has := avail_sums mx hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat hd.red_cap.toNat
    hd.extend_cap.toNat hd.scratch_cap.toNat avail hg.mx_lt (by omega) hg.hsize
  have hsn := slot_sums_nat mx md hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat
    hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat
  let ps : List (BitVec 64 × Nat) := [(hd.values, 3 * vb + 5 * mb), (hd.flags, 5 * ub),
    (hd.tmp_lits, 5 * ub), (hd.q_prev, 5 * ub), (hd.watch_vec, 64 * mx), (hd.score, 8 * mx),
    (hd.sim_sig, 8 * mx), (hd.min_stk, 8 * md + 320), (hd.last_learned + 64#64, ub),
    (hd.arena, dyn), (hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat), slack)]
  rw [← pv, ← sepRegions_eq_region hd.values (avail - 1152) ps ⟨rfl, fl_eq, tm_eq, qp_eq, wv_eq,
      sc_eq, psg, ms_eq, ll_eq, ar_eq, en_eq, trivial⟩ has.2.1 (by omega)] at hm
  simp only [ps, sepRegions, List.map_cons, List.map_nil] at hm
  rw [sepL_cons] at hm; obtain ⟨mb_, r2, hu1, hd1, hb, hr2⟩ := sep_iff.mp hm
  rw [sepL_cons] at hr2; obtain ⟨mu1, r3, hu2, hd2, hu1_, hr3⟩ := sep_iff.mp hr2
  rw [sepL_cons] at hr3; obtain ⟨mu2, r4, hu3, hd3, hu2_, hr4⟩ := sep_iff.mp hr3
  rw [sepL_cons] at hr4; obtain ⟨mu3, r5, hu4_, hd4, hu3_, hr5⟩ := sep_iff.mp hr4
  rw [sepL_cons] at hr5; obtain ⟨mt1, r6, hu5, hd5, ht1, hr6⟩ := sep_iff.mp hr5
  rw [sepL_cons] at hr6; obtain ⟨msc, r7, hu6, hd6, hsc_, hr7⟩ := sep_iff.mp hr6
  rw [sepL_cons] at hr7; obtain ⟨msg, r8, hu7, hd7, hsg_, hr8⟩ := sep_iff.mp hr7
  rw [sepL_cons] at hr8; obtain ⟨mt2, r9, hu8, hd8, ht2, hr9⟩ := sep_iff.mp hr8
  rw [sepL_cons] at hr9; obtain ⟨mll, r10, hu9, hd9, hll_, hr10⟩ := sep_iff.mp hr9
  rw [sepL_cons] at hr10; obtain ⟨mt3, msl, hu10, hd10, ht3, hsl⟩ := sep_iff.mp hr10
  dsimp only [sepL, sepFoldL, slack, mx] at hsl
  obtain ⟨⟨vals, wvals, lmrk, mrk, ph, ptgt, pbst, wbst, _⟩, ⟨lv, lwv, llm, lmk, lph, lpt, lpb,
      lwb, _⟩, hm_b⟩ := peelPadList id (array (t := i8)) reg_pad_i8 hd.values (3 * vb + 5 * mb)
    (bytesSlots hd) ⟨rfl, pwv, plm, pmk, pph, ppt, ppb, pwb, trivial⟩ hsn.1
    hbb ⟨hv, hv, hv, hmk, hmk, hmk, hmk, hmk, trivial⟩ hb
  obtain ⟨fl, lvl, rsns, trl, tpos, lfl, llvl, lrs, ltrl, ltp, hm_u1⟩ :=
    peel_u32_5_exact plv prs ptr ptp hu hu hu hu hu hub5 hu1_
  obtain ⟨tmp, hpa, pos, mclr, shrk, ltmp, lhpa, lpos, lmc, lsh, hm_u2⟩ :=
    peel_u32_5_exact php ppo pmc psh hu hu hu hu hu hub5 hu2_
  obtain ⟨qp, qn, qs, ftrl, fdec, lqp, lqn, lqs, lft, lfd, hm_u3⟩ :=
    peel_u32_5_exact pqn pqs pft pfd hu hu hu hu4 hu4 hub5 hu3_
  let ts1 := [(hd.watch_vec, 4 * mx, 16 * mx), (hd.repr, 2 * mx, 8 * mx),
    (hd.wsort, 2 * mx, 8 * mx), (hd.work_stk1, 2 * mx, 8 * mx), (hd.work_stk2, 2 * mx, 8 * mx),
    (hd.tarjan_mark, 2 * mx, 8 * mx), (hd.tarjan_reach, 2 * mx, 8 * mx)]
  obtain ⟨⟨wvec, repr, wsort, ws1, ws2, tmk, trc, _⟩, ⟨lwvec, lrepr, lwsort, lws1, lws2, ltmk,
      ltrc, _⟩, hm_t1⟩ := peel_i32_exact_list hd.watch_vec (64 * mx) ts1 ⟨rfl, prp, pws, pws1,
      pws2, ptm2, ptr2, trivial⟩ hsn.2.1 has.2.2.2.1 ⟨mul4_4 _, mul4_2 _, mul4_2 _, mul4_2 _,
      mul4_2 _, mul4_2 _, mul4_2 _, trivial⟩ ht1
  obtain ⟨sc, lsc, hm_sc⟩ := region_to_array64 mx has.2.2.2.2.2.2 hsc_
  obtain ⟨sig, lsig, hm_sg⟩ := region_to_array64 mx has.2.2.2.2.2.2 hsg_
  let ts2 := [(hd.min_stk, 2 * md, 8 * md), (hd.glue_used, 64, 256), (hd.last_learned, 16, 64)]
  obtain ⟨⟨mstk, gu, ll, _⟩, ⟨lmstk, lgu, lll, _⟩, hm_t2⟩ := peel_i32_exact_list hd.min_stk
    (8 * md + 320) ts2 ⟨rfl, pgu, pll, trivial⟩ hsn.2.2.1 has.2.2.2.2.1
    ⟨mul4_2 _, rfl, rfl, trivial⟩ ht2
  let ts3 := [(hd.arena, hd.arena_cap.toNat, 4 * hd.arena_cap.toNat), (hd.watch_stk, hd.wcap.toNat,
      4 * hd.wcap.toNat), (hd.delayed, 3 * hd.delayed_cap.toNat, 12 * hd.delayed_cap.toNat),
    (hd.red_refs, hd.red_cap.toNat, 4 * hd.red_cap.toNat), (hd.extend_stk, hd.extend_cap.toNat,
      4 * hd.extend_cap.toNat), (hd.scratch_buf, hd.scratch_cap.toNat, 4 * hd.scratch_cap.toNat)]
  obtain ⟨⟨ar, wstk, del, red, ext, sbuf, _⟩, ⟨lar, lwstk, ldel, lred, lext, lsbuf, _⟩, hm_t3⟩ :=
    peel_i32_exact_list hd.arena dyn ts3 ⟨rfl, hg.watch_stk_eq, hg.delayed_eq, hg.red_refs_eq,
      hg.extend_stk_eq, hg.scratch_buf_eq, trivial⟩ hsn.2.2.2
      has.2.2.2.2.2.1 ⟨rfl, rfl, mul4_3 _, rfl, rfl, rfl, trivial⟩ ht3
  dsimp only [padArrL, padPadL, bytesSlots, ts1, ts2, ts3, sepL, sepFoldL]
    at hm_b hm_t1 hm_t2 hm_t3; change (_ ⋆ initPadBytes hd) mb_ at hm_b
  refine ⟨vals, wvals, lmrk, mrk, ph, ptgt, pbst, wbst, wvec, repr, tmk, trc, mstk, gu, ll, fl,
    lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec, sc, sig, ⟨trl, tpos, tmp, mclr, shrk, wsort,
    ws1, ws2, ar, wstk, del, red, ext, sbuf, ⟨ltrl, ltp, ltmp, lmc, lsh, lwsort, lws1, lws2, lar,
    lwstk, ldel, lred, lext, lsbuf⟩⟩, lv, lwv, llm, lwvec, lrepr, ltmk, ltrc, lmstk, lgu, lll,
    lmk, lph, lpt, lpb, lwb, lfl, llvl, lrs, lhpa, lpos, lqp, lqn, lqs, lft, lfd, lsc, lsig, by
    unfold prePart1Arrs prePart2Arrs initDynArrsMem initPad initPadU32A initPadU32B initPadU32C
    exact sep_peel_blocks_repack (sep_iff.mpr ⟨mb_, r2, hu1, hd1, hm_b, sep_iff.mpr ⟨mu1, r3,
      hu2, hd2, hm_u1, sep_iff.mpr ⟨mu2, r4, hu3, hd3, hm_u2, sep_iff.mpr ⟨mu3, r5, hu4_, hd4,
      hm_u3, sep_iff.mpr ⟨mt1, r6, hu5, hd5, hm_t1, sep_iff.mpr ⟨msc, r7, hu6, hd6, hm_sc,
      sep_iff.mpr ⟨msg, r8, hu7, hd7, hm_sg, sep_iff.mpr ⟨mt2, r9, hu8, hd8, hm_t2,
      sep_iff.mpr ⟨mll, r10, hu9, hd9, hll_, sep_iff.mpr ⟨mt3, msl, hu10, hd10, hm_t3,
      hsl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)⟩

/-! ## 5. Collapsing `initArrsRegionsMem` & `initStateArrsMem` Back into `region` -/

private theorem sep_u32_5_repack {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ B1) ⋆ (A2 ⋆ B2) ⋆ (A3 ⋆ B3) ⋆ (A4 ⋆ B4) ⋆ (A5 ⋆ B5)) m) :
    ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) ⋆ (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5)) m := sep_ac h

private theorem initRegs_u32_block {a1 a2 a3 a4 a5 : BitVec 64} {k1 k2 k3 k4 k5 ub : Nat}
    (ha2 : a2 = a1 + BitVec.ofNat 64 ub) (ha3 : a3 = a2 + BitVec.ofNat 64 ub)
    (ha4 : a4 = a3 + BitVec.ofNat 64 ub) (ha5 : a5 = a4 + BitVec.ofNat 64 ub)
    (hk1 : 4 * k1 ≤ ub) (hk2 : 4 * k2 ≤ ub) (hk3 : 4 * k3 ≤ ub)
    (hk4 : 4 * k4 ≤ ub) (hk5 : 4 * k5 ≤ ub) (hub : 5 * ub ≤ 2 ^ 64)
    {m : Mem 64}
    (hm : ((region a1 (4 * k1) ⋆ region (a1 + BitVec.ofNat 64 (4 * k1)) (ub - 4 * k1)) ⋆
      (region a2 (4 * k2) ⋆ region (a2 + BitVec.ofNat 64 (4 * k2)) (ub - 4 * k2)) ⋆
      (region a3 (4 * k3) ⋆ region (a3 + BitVec.ofNat 64 (4 * k3)) (ub - 4 * k3)) ⋆
      (region a4 (4 * k4) ⋆ region (a4 + BitVec.ofNat 64 (4 * k4)) (ub - 4 * k4)) ⋆
      (region a5 (4 * k5) ⋆ region (a5 + BitVec.ofNat 64 (4 * k5)) (ub - 4 * k5))) m) :
    region a1 (5 * ub) m := by
  let ps := [(a1, k1, ub), (a2, k2, ub), (a3, k3, ub), (a4, k4, ub), (a5, k5, ub)]
  exact collapsePadList (4 * ·) a1 (5 * ub) ps ⟨rfl, ha2, ha3, ha4, ha5, trivial⟩
    (by dsimp only [ps, sumBy]; omega) hub ⟨hk1, hk2, hk3, hk4, hk5, trivial⟩ (sep_u32_5_repack hm)

private theorem initRegs_bytes_block {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) {m : Mem 64}
    (hm : (region hd.values (2 * hd.max_vars.toNat) ⋆
        region hd.walk_vals (2 * hd.max_vars.toNat) ⋆
        region hd.lit_mark (2 * hd.max_vars.toNat) ⋆
        region hd.mark hd.max_vars.toNat ⋆
        region hd.phases hd.max_vars.toNat ⋆
        region hd.phases_target hd.max_vars.toNat ⋆
        region hd.phases_best hd.max_vars.toNat ⋆
        region hd.walk_best hd.max_vars.toNat ⋆ initPadBytes hd) m) :
    region hd.values (3 * valsBytes hd.max_vars.toNat + 5 * markBytes hd.max_vars.toNat) m := by
  obtain ⟨_, pwv, plm, pmk, pph, ppt, ppb, pwb, _⟩ := initGeom_ptrs hg
  obtain ⟨hv, hmk, _, _, _, hbb⟩ := fixed_arr_bounds hg.mx_lt
  exact collapsePadList id hd.values _ (bytesSlots hd) ⟨rfl, pwv, plm, pmk, pph, ppt, ppb, pwb,
    trivial⟩ (slot_sums_nat hd.max_vars.toNat 0 0 0 0 0 0 0).1
    hbb ⟨hv, hv, hv, hmk, hmk, hmk, hmk, hmk, trivial⟩ hm

private noncomputable abbrev tailRegList (hd : FullHdr) (avail : Nat) : List (BitVec 64 × Nat) :=
  let mx := hd.max_vars.toNat; let md := fullMinDepthOf mx
  let slack := avail - (fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
    12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
    4 * hd.scratch_cap.toNat)
  [(hd.watch_vec, 16 * mx), (hd.repr, 8 * mx), (hd.wsort, 8 * mx), (hd.work_stk1, 8 * mx),
   (hd.work_stk2, 8 * mx), (hd.tarjan_mark, 8 * mx), (hd.tarjan_reach, 8 * mx), (hd.score, 8 * mx),
   (hd.sim_sig, 8 * mx), (hd.min_stk, 8 * md), (hd.glue_used, 256), (hd.last_learned, 64),
   (hd.last_learned + 64#64, u32FullBytes mx), (hd.arena, 4 * hd.arena_cap.toNat),
   (hd.watch_stk, 4 * hd.wcap.toNat), (hd.delayed, 12 * hd.delayed_cap.toNat),
   (hd.red_refs, 4 * hd.red_cap.toNat), (hd.extend_stk, 4 * hd.extend_cap.toNat),
   (hd.scratch_buf, 4 * hd.scratch_cap.toNat),
   (hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat), slack)]

private theorem initRegs_tail_block {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) {m : Mem 64}
    (hr_regs : (region hd.watch_vec (16 * hd.max_vars.toNat) ⋆
        region hd.repr (8 * hd.max_vars.toNat) ⋆
        region hd.wsort (8 * hd.max_vars.toNat) ⋆ region hd.work_stk1 (8 * hd.max_vars.toNat) ⋆
        region hd.work_stk2 (8 * hd.max_vars.toNat) ⋆
        region hd.tarjan_mark (8 * hd.max_vars.toNat) ⋆
        region hd.tarjan_reach (8 * hd.max_vars.toNat) ⋆
        region hd.score (8 * hd.max_vars.toNat) ⋆ region hd.sim_sig (8 * hd.max_vars.toNat) ⋆
        region hd.min_stk (8 * fullMinDepthOf hd.max_vars.toNat) ⋆
        region hd.glue_used 256 ⋆ region hd.last_learned 64 ⋆
        region (hd.last_learned + 64#64) (u32FullBytes hd.max_vars.toNat) ⋆
        region hd.arena (4 * hd.arena_cap.toNat) ⋆ region hd.watch_stk (4 * hd.wcap.toNat) ⋆
        region hd.delayed (12 * hd.delayed_cap.toNat) ⋆ region hd.red_refs (4 * hd.red_cap.toNat) ⋆
        region hd.extend_stk (4 * hd.extend_cap.toNat) ⋆
        region hd.scratch_buf (4 * hd.scratch_cap.toNat) ⋆
        region (hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat))
          (avail - (fullFixedBytes hd.max_vars.toNat + 4 * hd.arena_cap.toNat +
            4 * hd.wcap.toNat + 12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat +
            4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat))) m) :
    region hd.watch_vec (avail - (1152 + 3 * valsBytes hd.max_vars.toNat +
      5 * markBytes hd.max_vars.toNat + 15 * u32FullBytes hd.max_vars.toNat)) m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, prp, pws, pws1,
    pws2, ptm, ptr, psc, psg, pms, pgu, pll, par⟩ := initGeom_ptrs hg; have hfit := hg.hp_fit
  rw [← sepRegions_eq_region hd.watch_vec _ (tailRegList hd avail) ⟨rfl, prp, pws, pws1, pws2, ptm,
      ptr, psc, psg, pms, pgu, pll, rfl, par, hg.watch_stk_eq, hg.delayed_eq, hg.red_refs_eq,
      hg.extend_stk_eq, hg.scratch_buf_eq, rfl, trivial⟩
    (avail_sums hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat
      hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat avail
      hg.mx_lt (by omega) hg.hsize).2.2.1 (by omega)]
  dsimp only [sepRegions, List.map, sepL, sepFoldL]; exact hr_regs

/-- Spatial footprint of all `41` arrays as raw `region`s paired with `initPad hd avail`. -/
@[expose] public def initArrsRegionsMem (hd : FullHdr) (avail : Nat) : Mem 64 → Prop :=
  let mx := hd.max_vars.toNat
  let md := fullMinDepthOf mx
  let slack := avail - (fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
    12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
    4 * hd.scratch_cap.toNat)
  ((region hd.values (2 * mx) ⋆ region hd.walk_vals (2 * mx) ⋆ region hd.lit_mark (2 * mx) ⋆
    region hd.mark mx ⋆ region hd.phases mx ⋆ region hd.phases_target mx ⋆
    region hd.phases_best mx ⋆ region hd.walk_best mx) ⋆
   (region hd.flags (4 * mx) ⋆ region hd.level (4 * mx) ⋆ region hd.reason (4 * mx) ⋆
    region hd.trail (4 * mx) ⋆ region hd.trail_pos (4 * mx)) ⋆
   (region hd.tmp_lits (4 * mx) ⋆ region hd.heap (4 * mx) ⋆ region hd.pos (4 * mx) ⋆
    region hd.min_clr (4 * mx) ⋆ region hd.shrink_stk (4 * mx)) ⋆
   (region hd.q_prev (4 * mx) ⋆ region hd.q_next (4 * mx) ⋆ region hd.q_stamp (4 * mx) ⋆
    region hd.frame_trail (4 * (mx + 1)) ⋆ region hd.frame_dec (4 * (mx + 1))) ⋆
   (region hd.watch_vec (16 * mx) ⋆ region hd.repr (8 * mx) ⋆
    region hd.wsort (8 * mx) ⋆ region hd.work_stk1 (8 * mx) ⋆ region hd.work_stk2 (8 * mx) ⋆
    region hd.tarjan_mark (8 * mx) ⋆ region hd.tarjan_reach (8 * mx) ⋆
    region hd.score (8 * mx) ⋆ region hd.sim_sig (8 * mx) ⋆
    region hd.min_stk (8 * md) ⋆ region hd.glue_used 256 ⋆ region hd.last_learned 64 ⋆
    region hd.arena (4 * hd.arena_cap.toNat) ⋆ region hd.watch_stk (4 * hd.wcap.toNat) ⋆
    region hd.delayed (12 * hd.delayed_cap.toNat) ⋆ region hd.red_refs (4 * hd.red_cap.toNat) ⋆
    region hd.extend_stk (4 * hd.extend_cap.toNat) ⋆
    region hd.scratch_buf (4 * hd.scratch_cap.toNat))) ⋆
  (initPadBytes hd ⋆ initPadU32A hd ⋆ initPadU32B hd ⋆ initPadU32C hd ⋆
    region (hd.last_learned + 64#64) (u32FullBytes mx) ⋆
    region (hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat)) slack)

private theorem sep_init_regs_repack {B L1 L2 L3 T PB PA PC PD PLL SLK : Mem 64 → Prop}
    {m : Mem 64} (h : ((B ⋆ L1 ⋆ L2 ⋆ L3 ⋆ T) ⋆ (PB ⋆ PA ⋆ PC ⋆ PD ⋆ PLL ⋆ SLK)) m) :
    ((B ⋆ PB) ⋆ (L1 ⋆ PA) ⋆ (L2 ⋆ PC) ⋆ (L3 ⋆ PD) ⋆ (T ⋆ PLL ⋆ SLK)) m := sep_ac h

private theorem sep_u32_5_block_repack {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Mem 64 → Prop}
    {m : Mem 64} (h : ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) ⋆ (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5)) m) :
    ((A1 ⋆ B1) ⋆ (A2 ⋆ B2) ⋆ (A3 ⋆ B3) ⋆ (A4 ⋆ B4) ⋆ (A5 ⋆ B5)) m := sep_ac h

private theorem sep_tail_20_repack {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A12b A13 A14 A15
    A16 A17 A18 A19 : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ A18) ⋆ A12b ⋆ A19) m) : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆
      A11 ⋆ A12 ⋆ A12b ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ A19) m := sep_ac h

/-- Collapse raw `initArrsRegionsMem hd avail` into `region (hp + 1152#64) (avail - 1152)`. -/
public theorem initArrsRegionsMem_to_region {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) {m : Mem 64} (hm : initArrsRegionsMem hd avail m) :
    region (hp + 1152#64) (avail - 1152) m := by
  obtain ⟨pv, _, _, _, _, _, _, _, _, plv, prs, ptr, ptp, _, php, ppo, pmc, psh, _, pqn, pqs,
    pft, pfd, _⟩ := initGeom_ptrs hg
  obtain ⟨fl_eq, tm_eq, qp_eq, wv_eq, _⟩ := initGeom_blockPtrs hg
  have hfit := hg.hp_fit; obtain ⟨_, _, hu4, hu, hub5, _⟩ := fixed_arr_bounds hg.mx_lt
  let mx := hd.max_vars.toNat; let vb := valsBytes mx; let mb := markBytes mx
  let ub := u32FullBytes mx; unfold initArrsRegionsMem at hm
  let ps := [(hd.values, 3 * vb + 5 * mb), (hd.flags, 5 * ub), (hd.tmp_lits, 5 * ub),
    (hd.q_prev, 5 * ub), (hd.watch_vec, avail - (1152 + 3 * vb + 5 * mb + 15 * ub))]
  rw [← pv, ← sepRegions_eq_region hd.values (avail - 1152) ps ⟨rfl, fl_eq, tm_eq, qp_eq, wv_eq,
      trivial⟩ (avail_sums mx hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat
        hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat avail hg.mx_lt
        (by omega) hg.hsize).1 (by omega)]
  dsimp only [ps, sepRegions, List.map, sepL, sepFoldL]
  exact sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (fun _ h => initRegs_bytes_block hg h)
    (fun _ h => initRegs_u32_block plv prs ptr ptp hu hu hu hu hu hub5 (sep_u32_5_block_repack h)))
    (fun _ h => initRegs_u32_block php ppo pmc psh hu hu hu hu hu hub5 (sep_u32_5_block_repack h)))
    (fun _ h => initRegs_u32_block pqn pqs pft pfd hu hu hu hu4 hu4 hub5
      (sep_u32_5_block_repack h)))
    (fun _ h => initRegs_tail_block hg (sep_tail_20_repack h)) m (sep_init_regs_repack hm)

private theorem reg_bounds {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) : let mx := hd.max_vars.toNat
    mx ≤ 2 ^ 64 ∧ 2 * mx ≤ 2 ^ 64 ∧ 4 * mx ≤ 2 ^ 64 ∧ 4 * (mx + 1) ≤ 2 ^ 64 ∧ 8 * mx ≤ 2 ^ 64 ∧
    16 * mx ≤ 2 ^ 64 ∧ 8 * fullMinDepthOf mx ≤ 2 ^ 64 ∧ 4 * hd.arena_cap.toNat ≤ 2 ^ 64 ∧
    4 * hd.wcap.toNat ≤ 2 ^ 64 ∧ 12 * hd.delayed_cap.toNat ≤ 2 ^ 64 ∧
    4 * hd.red_cap.toNat ≤ 2 ^ 64 ∧ 4 * hd.extend_cap.toNat ≤ 2 ^ 64 ∧
    4 * hd.scratch_cap.toNat ≤ 2 ^ 64 := by
  have hmx := hg.mx_lt; have ha := hg.ac_lt; have hw := hg.wc_lt; have hdl := hg.dc_lt
  have hr := hg.rc_lt; have he := hg.ec_lt; have hs := hg.sc_lt
  have hmd := fullMinDepthOf_le hd.max_vars.toNat; unfold dimacsBound at hmx ha hw hdl hr he hs
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

private theorem sep_part123_to_sepL {v wv lm wvc rpr tmk trc wstk mstk gu ll mrk ph pt pb wb
    fl lv rsn hp ps qp qn qs ft fd sc sg trl tp tmp mc shr ws w1 w2 ar del rd ext sbf :
    Mem 64 → Prop} {m : Mem 64} (h : ((v ⋆ wv ⋆ lm ⋆ wvc ⋆ rpr ⋆ tmk ⋆ trc ⋆ wstk ⋆ mstk ⋆ gu ⋆
      ll) ⋆ (mrk ⋆ ph ⋆ pt ⋆ pb ⋆ wb ⋆ fl ⋆ lv ⋆ rsn ⋆ hp ⋆ ps ⋆ qp ⋆ qn ⋆ qs ⋆ ft ⋆ fd ⋆ sc ⋆
      sg) ⋆ (trl ⋆ tp ⋆ tmp ⋆ mc ⋆ shr ⋆ ws ⋆ w1 ⋆ w2 ⋆ ar ⋆ del ⋆ rd ⋆ ext ⋆ sbf)) m) :
    sepL [v, wv, lm, wvc, rpr, tmk, trc, wstk, mstk, gu, ll, mrk, ph, pt, pb, wb, fl, lv, rsn, hp,
      ps, qp, qn, qs, ft, fd, sc, sg, trl, tp, tmp, mc, shr, ws, w1, w2, ar, del, rd, ext, sbf]
      m := by
  let xs1 := [v, wv, lm, wvc, rpr, tmk, trc, wstk, mstk, gu, ll]
  let xs2 := [mrk, ph, pt, pb, wb, fl, lv, rsn, hp, ps, qp, qn, qs, ft, fd, sc, sg]
  let xs3 := [trl, tp, tmp, mc, shr, ws, w1, w2, ar, del, rd, ext, sbf]
  rw [show [v, wv, lm, wvc, rpr, tmk, trc, wstk, mstk, gu, ll, mrk, ph, pt, pb, wb, fl, lv, rsn,
      hp, ps, qp, qn, qs, ft, fd, sc, sg, trl, tp, tmp, mc, shr, ws, w1, w2, ar, del, rd, ext,
      sbf] = (xs1 ++ xs2) ++ xs3 from rfl, sepL_append, sepL_append]
  exact h

private theorem sepL_to_initArrsRegions {v wv lm wvc rpr tmk trc wstk mstk gu ll mrk ph pt pb wb
    fl lv rsn hp ps qp qn qs ft fd sc sg trl tp tmp mc shr ws w1 w2 ar del rd ext sbf pad :
    Mem 64 → Prop} {m : Mem 64} (h : (sepL [v, wv, lm, wvc, rpr, tmk, trc, wstk, mstk, gu, ll,
      mrk, ph, pt, pb, wb, fl, lv, rsn, hp, ps, qp, qn, qs, ft, fd, sc, sg, trl, tp, tmp, mc,
      shr, ws, w1, w2, ar, del, rd, ext, sbf] ⋆ pad) m) : (((v ⋆ wv ⋆ lm ⋆ mrk ⋆ ph ⋆ pt ⋆ pb ⋆
      wb) ⋆ (fl ⋆ lv ⋆ rsn ⋆ trl ⋆ tp) ⋆ (tmp ⋆ hp ⋆ ps ⋆ mc ⋆ shr) ⋆ (qp ⋆ qn ⋆ qs ⋆ ft ⋆ fd) ⋆
      (wvc ⋆ rpr ⋆ ws ⋆ w1 ⋆ w2 ⋆ tmk ⋆ trc ⋆ sc ⋆ sg ⋆ mstk ⋆ gu ⋆ ll ⋆ ar ⋆ wstk ⋆ del ⋆ rd ⋆
      ext ⋆ sbf)) ⋆ pad) m := by
  refine sep_mono (fun m0 hm0 => ?_) h
  let gV := sepL [v, wv, lm]; let gT1 := sepL [wvc, rpr, tmk, trc, wstk, mstk, gu, ll]
  let gMrk := sepL [mrk, ph, pt, pb, wb]; let gFl := sepL [fl, lv, rsn]
  let gHp := sepL [hp, ps]; let gQp := sepL [qp, qn, qs, ft, fd]; let gSc := sepL [sc, sg]
  let gTrl := sepL [trl, tp]; let gTmp := sepL [tmp, mc, shr]
  let gT3 := (sepL [ws, w1, w2] ⋆ sepL [ar]) ⋆ sepL [del, rd, ext, sbf]
  have h1 : ((gV ⋆ gT1) ⋆ ((((gMrk ⋆ gFl) ⋆ gHp) ⋆ (gQp ⋆ gSc)) ⋆
      ((gTrl ⋆ gTmp) ⋆ gT3))) m0 := by
    rw [show [v, wv, lm, wvc, rpr, tmk, trc, wstk, mstk, gu, ll, mrk, ph, pt, pb, wb, fl, lv, rsn,
        hp, ps, qp, qn, qs, ft, fd, sc, sg, trl, tp, tmp, mc, shr, ws, w1, w2, ar, del, rd, ext,
        sbf] = ([v, wv, lm] ++ [wvc, rpr, tmk, trc, wstk, mstk, gu, ll]) ++
        (((([mrk, ph, pt, pb, wb] ++ [fl, lv, rsn]) ++ [hp, ps]) ++
          ([qp, qn, qs, ft, fd] ++ [sc, sg])) ++
         (([trl, tp] ++ [tmp, mc, shr]) ++ (([ws, w1, w2] ++ [ar]) ++ [del, rd, ext, sbf])))
      from rfl] at hm0
    simpa only [sepL_append] using hm0
  have h2 : ((gV ⋆ gT1) ⋆ (gMrk ⋆ (gFl ⋆ gTrl) ⋆ (gHp ⋆ gTmp) ⋆ gQp ⋆ (gSc ⋆ gT3))) m0 :=
    sep_mono_r (fun _ hp => sep_ac hp) h1
  have h3 : ((gV ⋆ gMrk) ⋆ (gFl ⋆ gTrl) ⋆ (gHp ⋆ gTmp) ⋆ gQp ⋆ (gT1 ⋆ (gSc ⋆ gT3))) m0 :=
    sep_ac h2
  refine sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
      (fun _ hg => by rw [← sepL_append] at hg; exact hg)
      (fun _ hg => by rw [← sepL_append] at hg; exact hg))
    (fun _ hg => by dsimp only [gHp, gTmp, sepL, sepFoldL] at hg; exact sep_ac hg))
    (fun _ hg => hg)) (fun mT hg => ?_) m0 h3
  dsimp only [gT1, gT3] at hg
  rw [show [wvc, rpr, tmk, trc, wstk, mstk, gu, ll] =
      (([wvc, rpr] ++ [tmk, trc]) ++ [wstk]) ++ [mstk, gu, ll] from rfl] at hg
  have hg' : (sepL [wvc, rpr] ⋆ sepL [ws, w1, w2] ⋆ sepL [tmk, trc] ⋆ gSc ⋆
      sepL [mstk, gu, ll] ⋆ sepL [ar] ⋆ sepL [wstk] ⋆ sepL [del, rd, ext, sbf]) mT := by
    simp only [sepL_append] at hg; exact sep_ac hg
  simp only [gSc, ← sepL_append] at hg'; exact hg'

/-- Collapse `initStateArrsMem hd avail a` back into `region (hp + 1152#64) (avail - 1152)`. -/
public theorem initStateArrsMem_to_region {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail)
    (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat
      hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    {m : Mem 64} (hm : initStateArrsMem hd avail a m) :
    region (hp + 1152#64) (avail - 1152) m := by
  obtain ⟨hm1, h2m, h4m, h4m1, h8m, h16m, h8d, ba, h4w, bdl, br, be, bs⟩ := reg_bounds hg
  let mx := hd.max_vars.toNat; let md := fullMinDepthOf mx
  rcases a.ok with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, hw, l11, l12, l13, l14⟩
  let r8 (p : BitVec 64) v := rc8 p mx v hm1
  let z32 (p : BitVec 64) v := rc32z p mx v h4m
  let l32 (p : BitVec 64) xs (hk : xs.length = mx) := rc32l p xs hk h4m
  let r2m (p : BitVec 64) v := rc32r p (2 * mx) (8 * mx) v (mul4_2 _).symm h8m
  exact initArrsRegionsMem_to_region hg (by
    unfold initStateArrsMem initZeroedPart1Arrs initZeroedPart2Arrs initDynArrsMem at hm
    unfold initArrsRegionsMem
    exact sepL_to_initArrsRegions (sep_mono (fun _ => regCasts_mono
      [ rc8 hd.values (2 * mx) 0#8 h2m, rc8 hd.walk_vals (2 * mx) 0#8 h2m,
        rc8 hd.lit_mark (2 * mx) 0#8 h2m,
        rc32r hd.watch_vec (4 * mx) (16 * mx) 0#32 (mul4_4 _).symm h16m,
        rc32 hd.repr (List.map (BitVec.ofNat 32) (List.range (2 * mx))) (2 * mx) (8 * mx)
          (by simp only [List.length_map, List.length_range]) (mul4_2 _).symm h8m,
        r2m hd.tarjan_mark 0#32, r2m hd.tarjan_reach 0#32, rc32l hd.watch_stk a.wstk hw h4w,
        rc32r hd.min_stk (2 * md) (8 * md) 0#32 (mul4_2 _).symm h8d,
        rc32r hd.glue_used 64 256 0#32 rfl (by decide),
        rc32r hd.last_learned 16 64 0xFFFFFFFF#32 rfl (by decide), r8 hd.mark 0#8,
        r8 hd.phases 0#8, r8 hd.phases_target 0#8, r8 hd.phases_best 0#8, r8 hd.walk_best 1#8,
        z32 hd.flags 0#32, z32 hd.level 0#32, z32 hd.reason 0xFFFFFFFF#32, z32 hd.heap 0#32,
        z32 hd.pos 0xFFFFFFFF#32, z32 hd.q_prev 0xFFFFFFFF#32, z32 hd.q_next 0xFFFFFFFF#32,
        z32 hd.q_stamp 0#32, rc32z hd.frame_trail (mx + 1) 0#32 h4m1,
        rc32z hd.frame_dec (mx + 1) 0xFFFFFFFF#32 h4m1, rc64r hd.score mx 0#64 h8m,
        rc64r hd.sim_sig mx 0#64 h8m, l32 hd.trail a.trl l1, l32 hd.trail_pos a.tpos l2,
        l32 hd.tmp_lits a.tmp l3, l32 hd.min_clr a.mclr l4, l32 hd.shrink_stk a.shrk l5,
        rc32 hd.wsort a.wsort (2 * mx) (8 * mx) l6 (mul4_2 _).symm h8m,
        rc32 hd.work_stk1 a.ws1 (2 * mx) (8 * mx) l7 (mul4_2 _).symm h8m,
        rc32 hd.work_stk2 a.ws2 (2 * mx) (8 * mx) l8 (mul4_2 _).symm h8m,
        rc32l hd.arena a.arena l9 ba, rc32 hd.delayed a.del _ (12 * hd.delayed_cap.toNat) l11
          (mul4_3 _).symm bdl, rc32l hd.red_refs a.red l12 br, rc32l hd.extend_stk a.ext l13 be,
        rc32l hd.scratch_buf a.sbuf l14 bs ])
      (sep_mono (fun _ h => sep_part123_to_sepL h) hm)))

end LeanQbe.T.Examples.Kissat.Proofs.Internal
