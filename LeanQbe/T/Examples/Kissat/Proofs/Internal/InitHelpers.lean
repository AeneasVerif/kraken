/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.SlabChain
import LeanQbe.T.OpsLemmas
import Kraken.Separation

/-!
# Shared Array Peeling & Slab Collapse Helpers (`Proofs.Internal.InitHelpers`)

Provides `KissatDimacs`/`FullHdr` region conversions, `region` peeling combinators,
`full_avail_to_init_pre`, and `initStateArrsMem_to_region` for `kissat_init_state_impl` and
`kissat_init_workspace` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal

/-! ## 1. Header Byte-Record Region Conversions -/

public theorem kissatDimacs_to_region (d : KissatDimacs) (p : BitVec 64) {m : Mem 64}
    (hm : Eq (d.At p) m) : region p 32 m := by
  have h1 := bytes_to_region hm
  rwa [KissatDimacs.toBytes_length] at h1

public theorem fullHdr_to_region (h : FullHdr) (p : BitVec 64) {m : Mem 64}
    (hm : Eq (h.At p) m) : region p 1152 m := by
  have h1 := bytes_to_region hm
  rwa [FullHdr.toBytes_length] at h1

/-! ## 2. `region` Peeling Combinators -/

private theorem reg_peel {a b : BitVec 64} {n n1 n2 : Nat} {m : Mem 64}
    (hm : region a n m) (hb : a + BitVec.ofNat 64 n1 = b := by rfl) (hn : n = n1 + n2 := by omega)
    (hle : n1 + n2 ≤ 2 ^ 64 := by omega) :
    (region a n1 ⋆ region b n2) m := by
  subst hn hb; rwa [region_split hle] at hm

private theorem region_to_array_bits (nbits : Nat) (hb : nbits = 8 ∨ nbits = 32) :
    ∀ (k : Nat) (a : BitVec 64) {m : Mem 64},
      (Ty.bits nbits).bytes * k ≤ 2 ^ 64 →
      region a ((Ty.bits nbits).bytes * k) m →
      ∃ xs : List (BitVec nbits), xs.length = k ∧ array (t := .bits nbits) a xs m := by
  intro k
  induction k with
  | zero =>
    intro a m _ hm
    simp only [Nat.mul_zero, region_zero] at hm
    refine ⟨[], rfl, ?_⟩
    rw [array_nil, emp_iff]
    exact emp_iff.mp hm
  | succ k ih =>
    intro a m hfit hm
    let tb := (Ty.bits nbits).bytes
    have htb : tb = (Ty.bits nbits).bytes := rfl
    have htb_pos : 0 < tb := by rcases hb with rfl | rfl <;> decide
    have hmul : tb * (k + 1) = tb + tb * k := by rw [Nat.mul_succ, Nat.add_comm]
    have hsp : (region a tb ⋆ region (a + BitVec.ofNat 64 tb) (tb * k)) m := by
      rw [← region_split (hmul ▸ hfit), ← hmul]; exact hm
    obtain ⟨m1, m2, hu, hd, ⟨bs1, hl1, rfl⟩, hm2⟩ := sep_iff.mp hsp
    let v : BitVec nbits := BitVec.ofInt nbits (Int.ofBytes bs1)
    have hs1 : 8 * tb = nbits := by rcases hb with rfl | rfl <;> decide
    have hsw : (v.setWidth (8 * tb)).toInt = (BitVec.ofInt (8 * tb) (Int.ofBytes bs1)).toInt := by
      rcases hb with rfl | rfl <;> simp [v, tb, Ty.bytes, Ty.size]
    have hv : Int.toBytes tb ((v.setWidth (8 * tb)).toInt) = bs1 := by
      rw [hsw, ← Int.toBytes_emod]
      have hmod : (BitVec.ofInt (8 * tb) (Int.ofBytes bs1)).toInt % (2 : Int) ^ (8 * tb) =
          Int.ofBytes bs1 % (2 : Int) ^ (8 * tb) := by
        rw [BitVec.toInt_ofInt]; exact Int.bmod_emod
      change Int.toBytes tb
        ((BitVec.ofInt (8 * tb) (Int.ofBytes bs1)).toInt % (2 : Int) ^ (8 * tb)) = bs1
      rw [hmod]
      change Int.toBytes tb (Int.take (Int.ofBytes bs1) (8 * tb)) = bs1
      rw [Int.toBytes_emod, ← hl1, Int.toBytes_ofBytes_all]
    have hcell : cell (t := .bits nbits) a v (bs1.At a) := by
      change (Int.toBytes tb ((v.setWidth (8 * tb)).toInt)).At a = bs1.At a
      rw [hv]
    have hmul' : (Ty.bits nbits).bytes * k ≤ 2 ^ 64 := by
      rcases hb with rfl | rfl <;> simp only [Ty.bytes, Ty.size] at hfit ⊢ <;> omega
    obtain ⟨xs, hxs, hxs_arr⟩ := ih (a + BitVec.ofNat 64 tb) hmul' hm2
    refine ⟨v :: xs, by simp [hxs], ?_⟩
    rw [array_cons]
    exact sep_iff.mpr ⟨bs1.At a, m2, hu, hd, hcell, hxs_arr⟩

private theorem region_to_array_i8 {a : BitVec 64} (k : Nat) (hk : k ≤ 2 ^ 64) {m : Mem 64}
    (hm : region a k m) :
    ∃ xs : List (BitVec 8), xs.length = k ∧ array (t := i8) a xs m :=
  region_to_array_bits 8 (Or.inl rfl) k a (by simpa [Ty.bytes, Ty.size, i8] using hk)
    (by simpa [Ty.bytes, Ty.size, i8] using hm)

private theorem region_to_array_i32 {a : BitVec 64} (k : Nat) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : region a (4 * k) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m :=
  region_to_array_bits 32 (Or.inr rfl) k a (by simpa [Ty.bytes, Ty.size, i32] using hk)
    (by simpa [Ty.bytes, Ty.size, i32] using hm)

private theorem reg_pad_i8 {a : BitVec 64} (k : Nat) {n : Nat} {m : Mem 64} (hm : region a n m)
    (hk : k ≤ n := by omega) (hle : n ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 8), xs.length = k ∧
      (array (t := i8) a xs ⋆ region (a + BitVec.ofNat 64 k) (n - k)) m := by
  have h1 := sep_mono (fun _ hr => region_to_array_i8 k (by omega) hr)
    (reg_peel (n1 := k) (n2 := n - k) hm)
  simp only [sep_ex_l, sep_pure_l] at h1
  exact h1

private theorem reg_pad_i32 {a : BitVec 64} (k : Nat) {n : Nat} {m : Mem 64} (hm : region a n m)
    (hk : 4 * k ≤ n := by omega) (hle : n ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 32), xs.length = k ∧
      (array (t := i32) a xs ⋆ region (a + BitVec.ofNat 64 (4 * k)) (n - 4 * k)) m := by
  have h1 := sep_mono (fun _ hr => region_to_array_i32 k (by omega) hr)
    (reg_peel (n1 := 4 * k) (n2 := n - 4 * k) hm)
  simp only [sep_ex_l, sep_pure_l] at h1
  exact h1

private theorem peel_step_i8 {A Q : Mem 64 → Prop} {a b : BitVec 64} (k n1 n2 n : Nat)
    {m : Mem 64} (hm : ((A ⋆ Q) ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 n1 = b := by rfl) (hn : n = n1 + n2 := by omega)
    (hk : k ≤ n1 := by omega) (hle : n1 + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 8), xs.length = k ∧
      (((A ⋆ array (t := i8) a xs) ⋆ (Q ⋆ region (a + BitVec.ofNat 64 k) (n1 - k))) ⋆
        region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => reg_pad_i8 k h1 hk (by omega)) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1
  exact ⟨xs, hl, sep_ac hm2⟩

private theorem peel_step_i32 {A Q : Mem 64 → Prop} {a b : BitVec 64} (k n1 n2 n : Nat)
    {m : Mem 64} (hm : ((A ⋆ Q) ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 n1 = b := by rfl) (hn : n = n1 + n2 := by omega)
    (hk : 4 * k ≤ n1 := by omega) (hle : n1 + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 32), xs.length = k ∧
      (((A ⋆ array (t := i32) a xs) ⋆ (Q ⋆ region (a + BitVec.ofNat 64 (4 * k)) (n1 - 4 * k))) ⋆
        region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => reg_pad_i32 k h1 hk (by omega)) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1
  exact ⟨xs, hl, sep_ac hm2⟩

private theorem peel_step_exact_i32 {A : Mem 64 → Prop} {a b : BitVec 64} (k n2 n : Nat)
    {m : Mem 64} (hm : (A ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 (4 * k) = b := by rfl) (hn : n = 4 * k + n2 := by omega)
    (hle : 4 * k + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ ((A ⋆ array (t := i32) a xs) ⋆ region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => region_to_array_i32 k (by omega) h1) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1
  exact ⟨xs, hl, sep_ac hm2⟩

private theorem peel_step_exact_i64 {A : Mem 64 → Prop} {a b : BitVec 64} (k n2 n : Nat)
    {m : Mem 64} (hm : (A ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 (8 * k) = b := by rfl) (hn : n = 8 * k + n2 := by omega)
    (hle : 8 * k + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ ((A ⋆ array64 a xs) ⋆ region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => region_to_array64 k (by omega) h1) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1
  exact ⟨xs, hl, sep_ac hm2⟩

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
    (hg : InitGeom hd hp avail) :
    let mx := hd.max_vars.toNat
    let vb := BitVec.ofNat 64 (valsBytes mx)
    let mb := BitVec.ofNat 64 (markBytes mx)
    let ub := BitVec.ofNat 64 (u32FullBytes mx)
    let u64b := BitVec.ofNat 64 (8 * mx)
    let mdepth := fullMinDepthOf mx
    hd.values = hp + 1152#64 ∧ hd.walk_vals = hd.values + vb ∧ hd.lit_mark = hd.walk_vals + vb ∧
    hd.mark = hd.lit_mark + vb ∧ hd.phases = hd.mark + mb ∧
    hd.phases_target = hd.phases + mb ∧ hd.phases_best = hd.phases_target + mb ∧
    hd.walk_best = hd.phases_best + mb ∧ hd.flags = hd.walk_best + mb ∧
    hd.level = hd.flags + ub ∧ hd.reason = hd.level + ub ∧ hd.trail = hd.reason + ub ∧
    hd.trail_pos = hd.trail + ub ∧ hd.tmp_lits = hd.trail_pos + ub ∧
    hd.heap = hd.tmp_lits + ub ∧ hd.pos = hd.heap + ub ∧ hd.min_clr = hd.pos + ub ∧
    hd.shrink_stk = hd.min_clr + ub ∧ hd.q_prev = hd.shrink_stk + ub ∧
    hd.q_next = hd.q_prev + ub ∧ hd.q_stamp = hd.q_next + ub ∧
    hd.frame_trail = hd.q_stamp + ub ∧ hd.frame_dec = hd.frame_trail + ub ∧
    hd.watch_vec = hd.frame_dec + ub ∧
    hd.repr = hd.watch_vec + BitVec.ofNat 64 (16 * mx) ∧
    hd.wsort = hd.repr + u64b ∧ hd.work_stk1 = hd.wsort + u64b ∧
    hd.work_stk2 = hd.work_stk1 + u64b ∧ hd.tarjan_mark = hd.work_stk2 + u64b ∧
    hd.tarjan_reach = hd.tarjan_mark + u64b ∧ hd.score = hd.tarjan_reach + u64b ∧
    hd.sim_sig = hd.score + u64b ∧ hd.min_stk = hd.sim_sig + u64b ∧
    hd.glue_used = hd.min_stk + BitVec.ofNat 64 (8 * mdepth) ∧
    hd.last_learned = hd.glue_used + 256#64 ∧
    hd.arena = hd.last_learned + 64#64 ∧
    hd.min_depth = BitVec.ofNat 64 mdepth := by
  have hp := hg.ptrs_eq
  rw [← hp]
  unfold initPtrsUpd
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

private theorem valsBytes_ge (mx : Nat) : 2 * mx ≤ valsBytes mx := by
  unfold valsBytes; omega

private theorem markBytes_ge (mx : Nat) : mx ≤ markBytes mx := by
  unfold markBytes; omega

private theorem u32FullBytes_ge4 (mx : Nat) : 4 * (mx + 1) ≤ u32FullBytes mx := by
  unfold u32FullBytes; omega

private theorem u32FullBytes_ge (mx : Nat) : 4 * mx ≤ u32FullBytes mx := by
  unfold u32FullBytes; omega

/-! ## 4. Peeling `region (hp + 1152#64) (avail - 1152)` into Pre-Arrays + Pad -/

private theorem peel_bytes_block {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) {m : Mem 64}
    (hm : region (hp + 1152#64) (avail - 1152) m) :
    let mx := hd.max_vars.toNat
    ∃ vals wvals lmrk mrk ph ptgt pbst wbst : List (BitVec 8),
      vals.length = 2 * mx ∧ wvals.length = 2 * mx ∧ lmrk.length = 2 * mx ∧
      mrk.length = mx ∧ ph.length = mx ∧ ptgt.length = mx ∧ pbst.length = mx ∧ wbst.length = mx ∧
      ((array (t := i8) hd.values vals ⋆ array (t := i8) hd.walk_vals wvals ⋆
        array (t := i8) hd.lit_mark lmrk ⋆ array (t := i8) hd.mark mrk ⋆
        array (t := i8) hd.phases ph ⋆ array (t := i8) hd.phases_target ptgt ⋆
        array (t := i8) hd.phases_best pbst ⋆ array (t := i8) hd.walk_best wbst ⋆
        initPadBytes hd) ⋆
        region hd.flags (avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx))) m := by
  obtain ⟨pv, pwv, plm, pmk, pph, ppt, ppb, pwb, pfl, _⟩ := initGeom_ptrs hg
  have hmx := hg.mx_lt; unfold dimacsBound at hmx
  have hfit := hg.hp_fit; have hsz := hg.hsize; have hfx := fullFixedBytes_lt hg.mx_lt
  have hv := valsBytes_ge hd.max_vars.toNat; have hmk := markBytes_ge hd.max_vars.toNat
  have hfb : fullFixedBytes hd.max_vars.toNat = 1472 + 3 * valsBytes hd.max_vars.toNat +
      5 * markBytes hd.max_vars.toNat + 15 * u32FullBytes hd.max_vars.toNat +
      80 * hd.max_vars.toNat + 8 * fullMinDepthOf hd.max_vars.toNat := rfl
  have hle : fullFixedBytes hd.max_vars.toNat ≤ avail := by omega
  let vb := valsBytes hd.max_vars.toNat; let mb := markBytes hd.max_vars.toNat
  let r0 := avail - 1152
  rw [← pv] at hm
  have h0 : ((emp ⋆ emp) ⋆ region hd.values r0) m := by rw [emp_sep, emp_sep]; exact hm
  obtain ⟨vals, hv1, h1⟩ := peel_step_i8 (b := hd.walk_vals) (2 * hd.max_vars.toNat) vb (r0 - vb)
    r0 h0 pwv.symm (by omega) hv (by omega)
  obtain ⟨wvals, hv2, h2⟩ := peel_step_i8 (b := hd.lit_mark) (2 * hd.max_vars.toNat) vb
    (r0 - 2 * vb) (r0 - vb) h1 plm.symm (by omega) hv (by omega)
  obtain ⟨lmrk, hv3, h3⟩ := peel_step_i8 (b := hd.mark) (2 * hd.max_vars.toNat) vb
    (r0 - 3 * vb) (r0 - 2 * vb) h2 pmk.symm (by omega) hv (by omega)
  obtain ⟨mrk, hm1, h4⟩ := peel_step_i8 (b := hd.phases) hd.max_vars.toNat mb
    (r0 - 3 * vb - mb) (r0 - 3 * vb) h3 pph.symm (by omega) hmk (by omega)
  obtain ⟨ph, hm2, h5⟩ := peel_step_i8 (b := hd.phases_target) hd.max_vars.toNat mb
    (r0 - 3 * vb - 2 * mb) (r0 - 3 * vb - mb) h4 ppt.symm (by omega) hmk (by omega)
  obtain ⟨ptgt, hm3, h6⟩ := peel_step_i8 (b := hd.phases_best) hd.max_vars.toNat mb
    (r0 - 3 * vb - 3 * mb) (r0 - 3 * vb - 2 * mb) h5 ppb.symm (by omega) hmk (by omega)
  obtain ⟨pbst, hm4, h7⟩ := peel_step_i8 (b := hd.walk_best) hd.max_vars.toNat mb
    (r0 - 3 * vb - 4 * mb) (r0 - 3 * vb - 3 * mb) h6 pwb.symm (by omega) hmk (by omega)
  obtain ⟨wbst, hm5, h8⟩ := peel_step_i8 (b := hd.flags) hd.max_vars.toNat mb
    (avail - (1152 + 3 * vb + 5 * mb)) (r0 - 3 * vb - 4 * mb) h7 pfl.symm (by omega) hmk (by omega)
  simp only [emp_sep] at h8
  refine ⟨vals, wvals, lmrk, mrk, ph, ptgt, pbst, wbst,
    hv1, hv2, hv3, hm1, hm2, hm3, hm4, hm5, ?_⟩
  dsimp only [initPadBytes]
  dsimp only [vb, mb] at h8
  exact sep_ac h8

private theorem peel_u32_5_block (max_v : Nat) (k1 k2 k3 k4 k5 : Nat)
    (a1 a2 a3 a4 a5 b : BitVec 64) {rtot rnext : Nat} {m : Mem 64}
    (ha2 : a2 = a1 + BitVec.ofNat 64 (u32FullBytes max_v))
    (ha3 : a3 = a2 + BitVec.ofNat 64 (u32FullBytes max_v))
    (ha4 : a4 = a3 + BitVec.ofNat 64 (u32FullBytes max_v))
    (ha5 : a5 = a4 + BitVec.ofNat 64 (u32FullBytes max_v))
    (hb : b = a5 + BitVec.ofNat 64 (u32FullBytes max_v))
    (hm : region a1 rtot m)
    (hk1 : 4 * k1 ≤ u32FullBytes max_v := by omega)
    (hk2 : 4 * k2 ≤ u32FullBytes max_v := by omega)
    (hk3 : 4 * k3 ≤ u32FullBytes max_v := by omega)
    (hk4 : 4 * k4 ≤ u32FullBytes max_v := by omega)
    (hk5 : 4 * k5 ≤ u32FullBytes max_v := by omega)
    (hrem : 5 * u32FullBytes max_v + rnext = rtot := by omega)
    (hle : rtot ≤ 2 ^ 64 := by omega) :
    ∃ x1 x2 x3 x4 x5 : List (BitVec 32),
      x1.length = k1 ∧ x2.length = k2 ∧ x3.length = k3 ∧ x4.length = k4 ∧ x5.length = k5 ∧
      ((array (t := i32) a1 x1 ⋆ array (t := i32) a2 x2 ⋆ array (t := i32) a3 x3 ⋆
        array (t := i32) a4 x4 ⋆ array (t := i32) a5 x5) ⋆
       (region (a1 + BitVec.ofNat 64 (4 * k1)) (u32FullBytes max_v - 4 * k1) ⋆
        region (a2 + BitVec.ofNat 64 (4 * k2)) (u32FullBytes max_v - 4 * k2) ⋆
        region (a3 + BitVec.ofNat 64 (4 * k3)) (u32FullBytes max_v - 4 * k3) ⋆
        region (a4 + BitVec.ofNat 64 (4 * k4)) (u32FullBytes max_v - 4 * k4) ⋆
        region (a5 + BitVec.ofNat 64 (4 * k5)) (u32FullBytes max_v - 4 * k5)) ⋆
       region b rnext) m := by
  let ub := u32FullBytes max_v
  have h0 : ((emp ⋆ emp) ⋆ region a1 rtot) m := by rw [emp_sep, emp_sep]; exact hm
  obtain ⟨x1, hx1, h1⟩ := peel_step_i32 (b := a2) k1 ub (4 * ub + rnext) rtot h0
    ha2.symm (by omega) hk1 (by omega)
  obtain ⟨x2, hx2, h2⟩ := peel_step_i32 (b := a3) k2 ub (3 * ub + rnext) (4 * ub + rnext) h1
    ha3.symm (by omega) hk2 (by omega)
  obtain ⟨x3, hx3, h3⟩ := peel_step_i32 (b := a4) k3 ub (2 * ub + rnext) (3 * ub + rnext) h2
    ha4.symm (by omega) hk3 (by omega)
  obtain ⟨x4, hx4, h4⟩ := peel_step_i32 (b := a5) k4 ub (ub + rnext) (2 * ub + rnext) h3
    ha5.symm (by omega) hk4 (by omega)
  obtain ⟨x5, hx5, h5⟩ := peel_step_i32 (b := b) k5 ub rnext (ub + rnext) h4
    hb.symm (by omega) hk5 (by omega)
  simp only [emp_sep] at h5
  exact ⟨x1, x2, x3, x4, x5, hx1, hx2, hx3, hx4, hx5, sep_ac h5⟩

private theorem peel_tail_block {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) {m : Mem 64}
    (hm : region hd.watch_vec (avail - (1152 + 3 * valsBytes hd.max_vars.toNat +
      5 * markBytes hd.max_vars.toNat + 15 * u32FullBytes hd.max_vars.toNat)) m) :
    let mx := hd.max_vars.toNat
    let md := fullMinDepthOf mx
    ∃ (wvec repr wsort ws1 ws2 tmk trc : List (BitVec 32))
      (sc sig : List (BitVec 64))
      (mstk gu ll ar wstk del red ext sbuf : List (BitVec 32)),
      (wvec.length = 4 * mx ∧ repr.length = 2 * mx ∧ wsort.length = 2 * mx ∧
        ws1.length = 2 * mx ∧ ws2.length = 2 * mx ∧ tmk.length = 2 * mx ∧
        trc.length = 2 * mx ∧ sc.length = mx ∧ sig.length = mx ∧ mstk.length = 2 * md ∧
        gu.length = 64 ∧ ll.length = 16 ∧ ar.length = hd.arena_cap.toNat ∧
        wstk.length = hd.wcap.toNat ∧ del.length = 3 * hd.delayed_cap.toNat ∧
        red.length = hd.red_cap.toNat ∧ ext.length = hd.extend_cap.toNat ∧
        sbuf.length = hd.scratch_cap.toNat) ∧
      ((array (t := i32) hd.watch_vec wvec ⋆ array (t := i32) hd.repr repr ⋆
        array (t := i32) hd.wsort wsort ⋆ array (t := i32) hd.work_stk1 ws1 ⋆
        array (t := i32) hd.work_stk2 ws2 ⋆ array (t := i32) hd.tarjan_mark tmk ⋆
        array (t := i32) hd.tarjan_reach trc ⋆ array64 hd.score sc ⋆ array64 hd.sim_sig sig ⋆
        array (t := i32) hd.min_stk mstk ⋆ array (t := i32) hd.glue_used gu ⋆
        array (t := i32) hd.last_learned ll ⋆ array (t := i32) hd.arena ar ⋆
        array (t := i32) hd.watch_stk wstk ⋆ array (t := i32) hd.delayed del ⋆
        array (t := i32) hd.red_refs red ⋆ array (t := i32) hd.extend_stk ext ⋆
        array (t := i32) hd.scratch_buf sbuf) ⋆
       region (hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat))
         (avail - (fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
           12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat +
           4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat))) m := by
  have gp := initGeom_ptrs hg
  rcases gp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    prp, pws, pws1, pws2, ptm, ptr, psc, psg, pms, pgu, pll, par, _⟩
  have hwstk := hg.watch_stk_eq; have hdel := hg.delayed_eq
  have hred := hg.red_refs_eq; have hext := hg.extend_stk_eq; have hscr := hg.scratch_buf_eq
  have hmx := hg.mx_lt; have ha := hg.ac_lt; have hw := hg.wc_lt; have hd_b := hg.dc_lt
  have hr := hg.rc_lt; have he := hg.ec_lt; have hs := hg.sc_lt
  unfold dimacsBound at hmx ha hw hd_b hr he hs
  have hfit := hg.hp_fit; have hsz := hg.hsize
  have hmd := fullMinDepthOf_le hd.max_vars.toNat
  have hfx := fullFixedBytes_lt hg.mx_lt
  let mx := hd.max_vars.toNat; let md := fullMinDepthOf mx
  have hfb : fullFixedBytes mx = 1472 + 3 * valsBytes mx + 5 * markBytes mx +
      15 * u32FullBytes mx + 80 * mx + 8 * md := rfl
  change fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
      12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
      4 * hd.scratch_cap.toNat ≤ avail at hsz
  rw [hfb] at hsz
  let slack := avail - (fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
    12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
    4 * hd.scratch_cap.toNat)
  let r0 := avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx + 15 * u32FullBytes mx)
  have h0 : (emp ⋆ region hd.watch_vec r0) m := by rw [emp_sep]; exact hm
  obtain ⟨wvec, l1, h1⟩ := peel_step_exact_i32 (b := hd.repr) (4 * mx)
    (r0 - 16 * mx) r0 h0 (by rw [prp, show 4 * (4 * mx) = 16 * mx by omega])
    (by omega) (by omega)
  obtain ⟨repr, l2, h2⟩ := peel_step_exact_i32 (b := hd.wsort) (2 * mx)
    (r0 - 24 * mx) (r0 - 16 * mx) h1 (by rw [pws, show 4 * (2 * mx) = 8 * mx by omega])
    (by omega) (by omega)
  obtain ⟨wsort, l3, h3⟩ := peel_step_exact_i32 (b := hd.work_stk1) (2 * mx)
    (r0 - 32 * mx) (r0 - 24 * mx) h2 (by rw [pws1, show 4 * (2 * mx) = 8 * mx by omega])
    (by omega) (by omega)
  obtain ⟨ws1, l4, h4⟩ := peel_step_exact_i32 (b := hd.work_stk2) (2 * mx)
    (r0 - 40 * mx) (r0 - 32 * mx) h3 (by rw [pws2, show 4 * (2 * mx) = 8 * mx by omega])
    (by omega) (by omega)
  obtain ⟨ws2, l5, h5⟩ := peel_step_exact_i32 (b := hd.tarjan_mark) (2 * mx)
    (r0 - 48 * mx) (r0 - 40 * mx) h4 (by rw [ptm, show 4 * (2 * mx) = 8 * mx by omega])
    (by omega) (by omega)
  obtain ⟨tmk, l6, h6⟩ := peel_step_exact_i32 (b := hd.tarjan_reach) (2 * mx)
    (r0 - 56 * mx) (r0 - 48 * mx) h5 (by rw [ptr, show 4 * (2 * mx) = 8 * mx by omega])
    (by omega) (by omega)
  obtain ⟨trc, l7, h7⟩ := peel_step_exact_i32 (b := hd.score) (2 * mx)
    (r0 - 64 * mx) (r0 - 56 * mx) h6 (by rw [psc, show 4 * (2 * mx) = 8 * mx by omega])
    (by omega) (by omega)
  obtain ⟨sc, l8, h8⟩ := peel_step_exact_i64 (b := hd.sim_sig) mx
    (r0 - 72 * mx) (r0 - 64 * mx) h7 psg.symm (by omega) (by omega)
  obtain ⟨sig, l9, h9⟩ := peel_step_exact_i64 (b := hd.min_stk) mx
    (r0 - 80 * mx) (r0 - 72 * mx) h8 pms.symm (by omega) (by omega)
  let r10 := r0 - 80 * mx
  obtain ⟨mstk, l10, h10⟩ := peel_step_exact_i32 (b := hd.glue_used) (2 * md)
    (r10 - 8 * md) r10 h9 (by rw [pgu, show 4 * (2 * md) = 8 * md by omega])
    (by omega) (by omega)
  obtain ⟨gu, l11, h11⟩ := peel_step_exact_i32 (b := hd.last_learned) 64
    (r10 - 8 * md - 256) (r10 - 8 * md) h10 pll.symm (by omega) (by omega)
  obtain ⟨ll, l12, h12⟩ := peel_step_exact_i32 (b := hd.arena) 16
    (r10 - 8 * md - 320) (r10 - 8 * md - 256) h11 par.symm (by omega) (by omega)
  let r13 := r10 - 8 * md - 320
  obtain ⟨ar, l13, h13⟩ := peel_step_exact_i32 (b := hd.watch_stk) hd.arena_cap.toNat
    (r13 - 4 * hd.arena_cap.toNat) r13 h12 hwstk.symm (by omega) (by omega)
  obtain ⟨wstk, l14, h14⟩ := peel_step_exact_i32 (b := hd.delayed) hd.wcap.toNat
    (r13 - 4 * hd.arena_cap.toNat - 4 * hd.wcap.toNat) (r13 - 4 * hd.arena_cap.toNat)
    h13 hdel.symm (by omega) (by omega)
  obtain ⟨del, l15, h15⟩ := peel_step_exact_i32 (b := hd.red_refs) (3 * hd.delayed_cap.toNat)
    (4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat + slack)
    (r13 - 4 * hd.arena_cap.toNat - 4 * hd.wcap.toNat) h14
    (by rw [hred, show 4 * (3 * hd.delayed_cap.toNat) = 12 * hd.delayed_cap.toNat by omega])
    (by omega) (by omega)
  obtain ⟨red, l16, h16⟩ := peel_step_exact_i32 (b := hd.extend_stk) hd.red_cap.toNat
    (4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat + slack)
    (4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat + slack)
    h15 hext.symm (by omega) (by omega)
  obtain ⟨ext, l17, h17⟩ := peel_step_exact_i32 (b := hd.scratch_buf) hd.extend_cap.toNat
    (4 * hd.scratch_cap.toNat + slack)
    (4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat + slack)
    h16 hscr.symm (by omega) (by omega)
  obtain ⟨sbuf, l18, h18⟩ := peel_step_exact_i32
    (b := hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat)) hd.scratch_cap.toNat slack
    (4 * hd.scratch_cap.toNat + slack) h17 rfl (by omega) (by omega)
  refine ⟨wvec, repr, wsort, ws1, ws2, tmk, trc, sc, sig, mstk, gu, ll, ar, wstk, del, red,
    ext, sbuf, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18⟩,
    ?_⟩
  simp only [emp_sep] at h18
  exact sep_mono2 (fun _ h => sep_ac h) (fun _ h => h) m h18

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

private theorem peel_u32_5_frame (max_v : Nat) (k1 k2 k3 k4 k5 : Nat)
    (a1 a2 a3 a4 a5 b : BitVec 64) {rtot rnext : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (ha2 : a2 = a1 + BitVec.ofNat 64 (u32FullBytes max_v))
    (ha3 : a3 = a2 + BitVec.ofNat 64 (u32FullBytes max_v))
    (ha4 : a4 = a3 + BitVec.ofNat 64 (u32FullBytes max_v))
    (ha5 : a5 = a4 + BitVec.ofNat 64 (u32FullBytes max_v))
    (hb : b = a5 + BitVec.ofNat 64 (u32FullBytes max_v))
    (hm : (P ⋆ region a1 rtot) m)
    (hk1 : 4 * k1 ≤ u32FullBytes max_v) (hk2 : 4 * k2 ≤ u32FullBytes max_v)
    (hk3 : 4 * k3 ≤ u32FullBytes max_v) (hk4 : 4 * k4 ≤ u32FullBytes max_v)
    (hk5 : 4 * k5 ≤ u32FullBytes max_v)
    (hrem : 5 * u32FullBytes max_v + rnext = rtot) (hle : rtot ≤ 2 ^ 64) :
    ∃ x1 x2 x3 x4 x5 : List (BitVec 32),
      x1.length = k1 ∧ x2.length = k2 ∧ x3.length = k3 ∧ x4.length = k4 ∧ x5.length = k5 ∧
      ((P ⋆ ((array (t := i32) a1 x1 ⋆ array (t := i32) a2 x2 ⋆ array (t := i32) a3 x3 ⋆
        array (t := i32) a4 x4 ⋆ array (t := i32) a5 x5) ⋆
       (region (a1 + BitVec.ofNat 64 (4 * k1)) (u32FullBytes max_v - 4 * k1) ⋆
        region (a2 + BitVec.ofNat 64 (4 * k2)) (u32FullBytes max_v - 4 * k2) ⋆
        region (a3 + BitVec.ofNat 64 (4 * k3)) (u32FullBytes max_v - 4 * k3) ⋆
        region (a4 + BitVec.ofNat 64 (4 * k4)) (u32FullBytes max_v - 4 * k4) ⋆
        region (a5 + BitVec.ofNat 64 (4 * k5)) (u32FullBytes max_v - 4 * k5)))) ⋆
       region b rnext) m := by
  obtain ⟨m1, m2, hu, hd, hP, hr⟩ := sep_iff.mp hm
  obtain ⟨x1, x2, x3, x4, x5, l1, l2, l3, l4, l5, hblk⟩ :=
    peel_u32_5_block max_v k1 k2 k3 k4 k5 a1 a2 a3 a4 a5 b ha2 ha3 ha4 ha5 hb hr
      hk1 hk2 hk3 hk4 hk5 hrem hle
  obtain ⟨m21, m22, hu2, hd2, h12, hreg⟩ := sep_iff.mp hblk
  exact ⟨x1, x2, x3, x4, x5, l1, l2, l3, l4, l5,
    sep_ac (sep_iff.mpr ⟨m1, m2, hu, hd, hP, sep_iff.mpr ⟨m21, m22, hu2, hd2, h12, hreg⟩⟩)⟩

private theorem peel_u32_blocks {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) {m : Mem 64}
    (hm : region hd.flags (avail - (1152 + 3 * valsBytes hd.max_vars.toNat +
      5 * markBytes hd.max_vars.toNat)) m) :
    let mx := hd.max_vars.toNat
    ∃ fl lvl rsns trl tpos tmp hpa pos mclr shrk qp qn qs ftrl fdec : List (BitVec 32),
      fl.length = mx ∧ lvl.length = mx ∧ rsns.length = mx ∧ trl.length = mx ∧ tpos.length = mx ∧
      tmp.length = mx ∧ hpa.length = mx ∧ pos.length = mx ∧ mclr.length = mx ∧ shrk.length = mx ∧
      qp.length = mx ∧ qn.length = mx ∧ qs.length = mx ∧
      ftrl.length = mx + 1 ∧ fdec.length = mx + 1 ∧
      ((((array (t := i32) hd.flags fl ⋆ array (t := i32) hd.level lvl ⋆
          array (t := i32) hd.reason rsns ⋆ array (t := i32) hd.trail trl ⋆
          array (t := i32) hd.trail_pos tpos) ⋆ initPadU32A hd) ⋆
        ((array (t := i32) hd.tmp_lits tmp ⋆ array (t := i32) hd.heap hpa ⋆
          array (t := i32) hd.pos pos ⋆ array (t := i32) hd.min_clr mclr ⋆
          array (t := i32) hd.shrink_stk shrk) ⋆ initPadU32B hd) ⋆
        ((array (t := i32) hd.q_prev qp ⋆ array (t := i32) hd.q_next qn ⋆
          array (t := i32) hd.q_stamp qs ⋆ array (t := i32) hd.frame_trail ftrl ⋆
          array (t := i32) hd.frame_dec fdec) ⋆ initPadU32C hd)) ⋆
        region hd.watch_vec (avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx +
          15 * u32FullBytes mx))) m := by
  have gp := initGeom_ptrs hg
  rcases gp with ⟨_, _, _, _, _, _, _, _, _, plv, prs, ptr, ptp, ptm, php, ppo, pmc, psh, pqp, pqn,
    pqs, pft, pfd, pwv, _⟩
  have hmx := hg.mx_lt; unfold dimacsBound at hmx
  have hfit := hg.hp_fit; have hsz := hg.hsize; have hfx := fullFixedBytes_lt hg.mx_lt
  have hu4 := u32FullBytes_ge4 hd.max_vars.toNat; have hu := u32FullBytes_ge hd.max_vars.toNat
  let mx := hd.max_vars.toNat
  have hfb : fullFixedBytes mx = 1472 + 3 * valsBytes mx + 5 * markBytes mx +
      15 * u32FullBytes mx + 80 * mx + 8 * fullMinDepthOf mx := rfl
  change fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
      12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
      4 * hd.scratch_cap.toNat ≤ avail at hsz
  rw [hfb] at hsz
  have hbounds :
      avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx) ≤ 2 ^ 64 ∧
      5 * u32FullBytes mx +
        (avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx + 5 * u32FullBytes mx)) =
        avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx) ∧
      5 * u32FullBytes mx +
        (avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx + 10 * u32FullBytes mx)) =
        avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx + 5 * u32FullBytes mx) ∧
      5 * u32FullBytes mx +
        (avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx + 15 * u32FullBytes mx)) =
        avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx + 10 * u32FullBytes mx) := by omega
  have h0 : (emp ⋆ region hd.flags (avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx))) m := by
    rw [emp_sep]; exact hm
  obtain ⟨fl, lvl, rsns, trl, tpos, lfl, llvl, lrs, ltrl, ltp, hm_u1⟩ :=
    peel_u32_5_frame mx mx mx mx mx mx hd.flags hd.level hd.reason
      hd.trail hd.trail_pos hd.tmp_lits plv prs ptr ptp ptm h0
      hu hu hu hu hu hbounds.2.1 hbounds.1
  obtain ⟨tmp, hpa, pos, mclr, shrk, ltmp, lhpa, lpos, lmc, lsh, hm_u2⟩ :=
    peel_u32_5_frame mx mx mx mx mx mx hd.tmp_lits hd.heap hd.pos
      hd.min_clr hd.shrink_stk hd.q_prev php ppo pmc psh pqp hm_u1
      hu hu hu hu hu hbounds.2.2.1 (by omega)
  obtain ⟨qp, qn, qs, ftrl, fdec, lqp, lqn, lqs, lft, lfd, hm_u3⟩ :=
    peel_u32_5_frame mx mx mx mx (mx + 1) (mx + 1) hd.q_prev hd.q_next
      hd.q_stamp hd.frame_trail hd.frame_dec hd.watch_vec pqn pqs pft pfd pwv hm_u2
      hu hu hu hu4 hu4 hbounds.2.2.2 (by omega)
  rw [emp_sep] at hm_u3
  refine ⟨fl, lvl, rsns, trl, tpos, tmp, hpa, pos, mclr, shrk, qp, qn, qs, ftrl, fdec,
    lfl, llvl, lrs, ltrl, ltp, ltmp, lhpa, lpos, lmc, lsh, lqp, lqn, lqs, lft, lfd, ?_⟩
  unfold initPadU32A initPadU32B initPadU32C
  exact hm_u3

private theorem sep_peel_repack
    {V WV LM MRK PH PT PB WB PADB : Mem 64 → Prop}
    {FL LV RSN TRL TP PF PL PR PTR PTP : Mem 64 → Prop}
    {TMP HP PS MC SHR PTM PHP PPS PMC PSH : Mem 64 → Prop}
    {QP QN QS FT FD PQP PQN PQS PFT PFD : Mem 64 → Prop}
    {WVC RPR WS W1 W2 TMK TRC SC SG MSTK GU LL AR WSTK DEL RD EXT SBF SLK : Mem 64 → Prop}
    {m : Mem 64}
    (h : ((V ⋆ WV ⋆ LM ⋆ MRK ⋆ PH ⋆ PT ⋆ PB ⋆ WB ⋆ PADB) ⋆
        (((FL ⋆ LV ⋆ RSN ⋆ TRL ⋆ TP) ⋆ (PF ⋆ PL ⋆ PR ⋆ PTR ⋆ PTP)) ⋆
         ((TMP ⋆ HP ⋆ PS ⋆ MC ⋆ SHR) ⋆ (PTM ⋆ PHP ⋆ PPS ⋆ PMC ⋆ PSH)) ⋆
         ((QP ⋆ QN ⋆ QS ⋆ FT ⋆ FD) ⋆ (PQP ⋆ PQN ⋆ PQS ⋆ PFT ⋆ PFD))) ⋆
        ((WVC ⋆ RPR ⋆ WS ⋆ W1 ⋆ W2 ⋆ TMK ⋆ TRC ⋆ SC ⋆ SG ⋆ MSTK ⋆ GU ⋆ LL ⋆ AR ⋆ WSTK ⋆ DEL ⋆
          RD ⋆ EXT ⋆ SBF) ⋆ SLK)) m) :
    ((V ⋆ WV ⋆ LM ⋆ WVC ⋆ RPR ⋆ TMK ⋆ TRC ⋆ WSTK ⋆ MSTK ⋆ GU ⋆ LL) ⋆
     (MRK ⋆ PH ⋆ PT ⋆ PB ⋆ WB ⋆ FL ⋆ LV ⋆ RSN ⋆ HP ⋆ PS ⋆ QP ⋆ QN ⋆ QS ⋆ FT ⋆ FD ⋆ SC ⋆ SG) ⋆
     (TRL ⋆ TP ⋆ TMP ⋆ MC ⋆ SHR ⋆ WS ⋆ W1 ⋆ W2 ⋆ AR ⋆ DEL ⋆ RD ⋆ EXT ⋆ SBF) ⋆
     (PADB ⋆ (PF ⋆ PL ⋆ PR ⋆ PTR ⋆ PTP) ⋆ (PTM ⋆ PHP ⋆ PPS ⋆ PMC ⋆ PSH) ⋆
       (PQP ⋆ PQN ⋆ PQS ⋆ PFT ⋆ PFD) ⋆ SLK)) m :=
  sep_ac h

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
  let mx := hd.max_vars.toNat
  obtain ⟨vals, wvals, lmrk, mrk, ph, ptgt, pbst, wbst,
    lv, lwv, llm, lmk, lph, lpt, lpb, lwb, hm_b⟩ := peel_bytes_block hg hm
  obtain ⟨fl, lvl, rsns, trl, tpos, tmp, hpa, pos, mclr, shrk, qp, qn, qs, ftrl, fdec,
    lfl, llvl, lrs, ltrl, ltp, ltmp, lhpa, lpos, lmc, lsh, lqp, lqn, lqs, lft, lfd, hm_u⟩ :=
    sep_mono_r (fun _ hr => peel_u32_blocks hg hr) hm_b |> fun h => by
      simp only [sep_ex_r, sep_pure_r] at h; exact h
  rw [← sep_assoc] at hm_u
  obtain ⟨wvec, repr, wsort, ws1, ws2, tmk, trc, sc, sig, mstk, gu, ll, ar, wstk, del, red,
    ext, sbuf, ltl, hm_t⟩ :=
    sep_mono_r (fun _ hr => peel_tail_block hg hr) hm_u |> fun h => by
      simp only [sep_ex_r, sep_pure_r] at h; exact h
  rcases ltl with ⟨lwvec, lrepr, lwsort, lws1, lws2, ltmk, ltrc, lsc, lsig, lmstk, lgu, lll,
    lar, lwstk, ldel, lred, lext, lsbuf⟩
  let a : InitDynArrs mx hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat
      hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat :=
    ⟨trl, tpos, tmp, mclr, shrk, wsort, ws1, ws2, ar, wstk, del, red, ext, sbuf,
      ⟨ltrl, ltp, ltmp, lmc, lsh, lwsort, lws1, lws2, lar, lwstk, ldel, lred, lext, lsbuf⟩⟩
  refine ⟨vals, wvals, lmrk, mrk, ph, ptgt, pbst, wbst,
    wvec, repr, tmk, trc, mstk, gu, ll, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec, sc, sig,
    a, lv, lwv, llm, lwvec, lrepr, ltmk, ltrc, lmstk, lgu, lll, lmk, lph, lpt, lpb, lwb,
    lfl, llvl, lrs, lhpa, lpos, lqp, lqn, lqs, lft, lfd, lsc, lsig, ?_⟩
  unfold prePart1Arrs prePart2Arrs initDynArrsMem initPad initPadU32A initPadU32B initPadU32C
  exact sep_peel_repack hm_t

/-! ## 5. Collapsing `initStateArrsMem` Back into `region (hp + 1152#64) (avail - 1152)` -/

private theorem fArr8B {a : BitVec 64} {xs : List (BitVec 8)} {n : Nat}
    (hlen : xs.length = n) (hfit : n ≤ 2 ^ 64) : ∀ m, array (t := i8) a xs m → region a n m :=
  fun _ h => by
    have hb := array_eq_bytesOf (t := i8) a xs (by simp only [Ty.bytes, Ty.size, i8, hlen]; omega) h
    have hr := bytes_to_region hb.symm
    simpa only [bytesOf_length, Ty.bytes, Ty.size, i8, hlen,
      show (8 + 7) / 8 = 1 by decide, Nat.one_mul] using hr

private theorem fArr32B {a : BitVec 64} {xs : List (BitVec 32)} {n nb : Nat}
    (hlen : xs.length = n) (hnb : nb = 4 * n) (hfit : nb ≤ 2 ^ 64) :
    ∀ m, array (t := i32) a xs m → region a nb m :=
  fun _ h => by
    have hb := array_eq_bytesOf (t := i32) a xs
      (by simp only [Ty.bytes, Ty.size, i32, hlen]; omega) h
    simpa only [bytesOf_length, Ty.bytes, Ty.size, i32, hlen, hnb] using bytes_to_region hb.symm

private theorem fArr64B {a : BitVec 64} {xs : List (BitVec 64)} {n nb : Nat}
    (hlen : xs.length = n) (hnb : nb = 8 * n) (hfit : nb ≤ 2 ^ 64) :
    ∀ m, array64 a xs m → region a nb m :=
  fun _ h => by
    rw [array64_eq_array] at h
    have hb := array_eq_bytesOf (t := i64) a xs
      (by simp only [Ty.bytes, Ty.size, i64, hlen]; omega) h
    simpa only [bytesOf_length, Ty.bytes, Ty.size, i64, hlen, hnb] using bytes_to_region hb.symm

private theorem sep_u32_5_repack {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5)) m) :
    ((A1 ⋆ B1) ⋆ (A2 ⋆ B2) ⋆ (A3 ⋆ B3) ⋆ (A4 ⋆ B4) ⋆ (A5 ⋆ B5)) m :=
  sep_ac h

public theorem initRegs_u32_block {a1 a2 a3 a4 a5 : BitVec 64} {k1 k2 k3 k4 k5 ub : Nat}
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
  let segs : List SlabSeg :=
    [ SlabSeg.ofRegion (4 * k1), SlabSeg.ofRegion (ub - 4 * k1),
      SlabSeg.ofRegion (4 * k2), SlabSeg.ofRegion (ub - 4 * k2),
      SlabSeg.ofRegion (4 * k3), SlabSeg.ofRegion (ub - 4 * k3),
      SlabSeg.ofRegion (4 * k4), SlabSeg.ofRegion (ub - 4 * k4),
      SlabSeg.ofRegion (4 * k5), SlabSeg.ofRegion (ub - 4 * k5) ]
  have htot : SlabChain.totalBytes segs = 5 * ub := by
    simp only [segs, SlabChain.totalBytes, SlabSeg.ofRegion]; omega
  refine SlabChain.to_region_eq htot hub ?_
  simp only [segs, SlabChain.eval, SlabSeg.ofRegion, sep_emp]
  rw [show a1 + BitVec.ofNat 64 (4 * k1) + BitVec.ofNat 64 (ub - 4 * k1) = a2 by grind,
    show a2 + BitVec.ofNat 64 (4 * k2) + BitVec.ofNat 64 (ub - 4 * k2) = a3 by grind,
    show a3 + BitVec.ofNat 64 (4 * k3) + BitVec.ofNat 64 (ub - 4 * k3) = a4 by grind,
    show a4 + BitVec.ofNat 64 (4 * k4) + BitVec.ofNat 64 (ub - 4 * k4) = a5 by grind]
  exact sep_ac hm

private theorem initArrs_u32_block {a1 a2 a3 a4 a5 : BitVec 64} {k1 k2 k3 k4 k5 ub : Nat}
    {x1 x2 x3 x4 x5 : List (BitVec 32)}
    (ha2 : a2 = a1 + BitVec.ofNat 64 ub) (ha3 : a3 = a2 + BitVec.ofNat 64 ub)
    (ha4 : a4 = a3 + BitVec.ofNat 64 ub) (ha5 : a5 = a4 + BitVec.ofNat 64 ub)
    (hl1 : x1.length = k1) (hl2 : x2.length = k2) (hl3 : x3.length = k3)
    (hl4 : x4.length = k4) (hl5 : x5.length = k5)
    (hk1 : 4 * k1 ≤ ub) (hk2 : 4 * k2 ≤ ub) (hk3 : 4 * k3 ≤ ub)
    (hk4 : 4 * k4 ≤ ub) (hk5 : 4 * k5 ≤ ub) (hub : 5 * ub ≤ 2 ^ 64)
    {m : Mem 64}
    (hm : (array (t := i32) a1 x1 ⋆ array (t := i32) a2 x2 ⋆ array (t := i32) a3 x3 ⋆
        array (t := i32) a4 x4 ⋆ array (t := i32) a5 x5 ⋆
        (region (a1 + BitVec.ofNat 64 (4 * k1)) (ub - 4 * k1) ⋆
         region (a2 + BitVec.ofNat 64 (4 * k2)) (ub - 4 * k2) ⋆
         region (a3 + BitVec.ofNat 64 (4 * k3)) (ub - 4 * k3) ⋆
         region (a4 + BitVec.ofNat 64 (4 * k4)) (ub - 4 * k4) ⋆
         region (a5 + BitVec.ofNat 64 (4 * k5)) (ub - 4 * k5))) m) :
    region a1 (5 * ub) m := by
  have hm1 := sep_u32_5_repack hm
  have hr : ((region a1 (4 * k1) ⋆ region (a1 + BitVec.ofNat 64 (4 * k1)) (ub - 4 * k1)) ⋆
      (region a2 (4 * k2) ⋆ region (a2 + BitVec.ofNat 64 (4 * k2)) (ub - 4 * k2)) ⋆
      (region a3 (4 * k3) ⋆ region (a3 + BitVec.ofNat 64 (4 * k3)) (ub - 4 * k3)) ⋆
      (region a4 (4 * k4) ⋆ region (a4 + BitVec.ofNat 64 (4 * k4)) (ub - 4 * k4)) ⋆
      (region a5 (4 * k5) ⋆ region (a5 + BitVec.ofNat 64 (4 * k5)) (ub - 4 * k5))) m := by
    refine sep_mono2
      (sep_mono2
        (sep_mono2
          (sep_mono2
            (sep_mono2 (fArr32B hl1 rfl (by omega)) (fun _ h => h))
            (sep_mono2 (fArr32B hl2 rfl (by omega)) (fun _ h => h)))
          (sep_mono2 (fArr32B hl3 rfl (by omega)) (fun _ h => h)))
        (sep_mono2 (fArr32B hl4 rfl (by omega)) (fun _ h => h)))
      (sep_mono2 (fArr32B hl5 rfl (by omega)) (fun _ h => h)) m hm1
  exact initRegs_u32_block ha2 ha3 ha4 ha5 hk1 hk2 hk3 hk4 hk5 hub hr

private theorem sep_arr8_repack {A1 A2 A3 A4 A5 A6 A7 A8 B1 B2 B3 B4 B5 B6 B7 B8 : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8)) m) :
    ((A1 ⋆ B1) ⋆ (A2 ⋆ B2) ⋆ (A3 ⋆ B3) ⋆ (A4 ⋆ B4) ⋆ (A5 ⋆ B5) ⋆ (A6 ⋆ B6) ⋆ (A7 ⋆ B7) ⋆
      (A8 ⋆ B8)) m :=
  sep_ac h

public theorem initRegs_bytes_block {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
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
  have hmx := hg.mx_lt; unfold dimacsBound at hmx
  have hsz := hg.hsize
  have hv := valsBytes_ge hd.max_vars.toNat; have hmk := markBytes_ge hd.max_vars.toNat
  let mx := hd.max_vars.toNat; let vb := valsBytes mx; let mb := markBytes mx
  let md := fullMinDepthOf mx
  have hfb : fullFixedBytes mx = 1472 + 3 * valsBytes mx + 5 * markBytes mx +
      15 * u32FullBytes mx + 80 * mx + 8 * md := rfl
  change fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
      12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
      4 * hd.scratch_cap.toNat ≤ avail at hsz
  rw [hfb] at hsz
  have hvb_le : 3 * valsBytes mx + 5 * markBytes mx ≤ 2 ^ 64 := by
    unfold valsBytes markBytes; omega
  unfold initPadBytes at hm
  let segs : List SlabSeg :=
    [ SlabSeg.ofRegion (2 * mx), SlabSeg.ofRegion (vb - 2 * mx),
      SlabSeg.ofRegion (2 * mx), SlabSeg.ofRegion (vb - 2 * mx),
      SlabSeg.ofRegion (2 * mx), SlabSeg.ofRegion (vb - 2 * mx),
      SlabSeg.ofRegion mx, SlabSeg.ofRegion (mb - mx),
      SlabSeg.ofRegion mx, SlabSeg.ofRegion (mb - mx),
      SlabSeg.ofRegion mx, SlabSeg.ofRegion (mb - mx),
      SlabSeg.ofRegion mx, SlabSeg.ofRegion (mb - mx),
      SlabSeg.ofRegion mx, SlabSeg.ofRegion (mb - mx) ]
  have htot : SlabChain.totalBytes segs = 3 * vb + 5 * mb := by
    dsimp only [segs, SlabChain.totalBytes, SlabSeg.ofRegion]
    have hv_sum : 2 * mx + (vb - 2 * mx) = vb := Nat.add_sub_cancel' hv
    have hm_sum : mx + (mb - mx) = mb := Nat.add_sub_cancel' hmk
    grind
  refine SlabChain.to_region_eq htot hvb_le ?_
  simp only [segs, SlabChain.eval, SlabSeg.ofRegion, sep_emp]
  have add_sub : ∀ {a : BitVec 64} {n m : Nat}, n ≤ m →
      a + BitVec.ofNat 64 n + BitVec.ofNat 64 (m - n) = a + BitVec.ofNat 64 m := fun h => by
    grind
  change (region hd.values (2 * mx) ⋆ region hd.walk_vals (2 * mx) ⋆
    region hd.lit_mark (2 * mx) ⋆ region hd.mark mx ⋆ region hd.phases mx ⋆
    region hd.phases_target mx ⋆ region hd.phases_best mx ⋆ region hd.walk_best mx ⋆
    ((region (hd.values + BitVec.ofNat 64 (2 * mx)) (vb - 2 * mx) ⋆
      region (hd.walk_vals + BitVec.ofNat 64 (2 * mx)) (vb - 2 * mx) ⋆
      region (hd.lit_mark + BitVec.ofNat 64 (2 * mx)) (vb - 2 * mx) ⋆
      region (hd.mark + BitVec.ofNat 64 mx) (mb - mx) ⋆
      region (hd.phases + BitVec.ofNat 64 mx) (mb - mx) ⋆
      region (hd.phases_target + BitVec.ofNat 64 mx) (mb - mx) ⋆
      region (hd.phases_best + BitVec.ofNat 64 mx) (mb - mx) ⋆
      region (hd.walk_best + BitVec.ofNat 64 mx) (mb - mx)))) m at hm
  rw [add_sub hv, ← pwv, add_sub hv, ← plm, add_sub hv, ← pmk,
    add_sub hmk, ← pph, add_sub hmk, ← ppt, add_sub hmk, ← ppb, add_sub hmk, ← pwb]
  exact sep_ac hm

private theorem initArrs_bytes_block {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) {m : Mem 64}
    (hm : (array (t := i8) hd.values (List.replicate (2 * hd.max_vars.toNat) 0#8) ⋆
        array (t := i8) hd.walk_vals (List.replicate (2 * hd.max_vars.toNat) 0#8) ⋆
        array (t := i8) hd.lit_mark (List.replicate (2 * hd.max_vars.toNat) 0#8) ⋆
        array (t := i8) hd.mark (List.replicate hd.max_vars.toNat 0#8) ⋆
        array (t := i8) hd.phases (List.replicate hd.max_vars.toNat 0#8) ⋆
        array (t := i8) hd.phases_target (List.replicate hd.max_vars.toNat 0#8) ⋆
        array (t := i8) hd.phases_best (List.replicate hd.max_vars.toNat 0#8) ⋆
        array (t := i8) hd.walk_best (List.replicate hd.max_vars.toNat 1#8) ⋆
        initPadBytes hd) m) :
    region hd.values (3 * valsBytes hd.max_vars.toNat + 5 * markBytes hd.max_vars.toNat) m := by
  have hmx := hg.mx_lt; unfold dimacsBound at hmx
  have hm2 : 2 * hd.max_vars.toNat ≤ 2 ^ 64 := by omega
  have hm1 : hd.max_vars.toNat ≤ 2 ^ 64 := by omega
  have hrm : (region hd.values (2 * hd.max_vars.toNat) ⋆
      region hd.walk_vals (2 * hd.max_vars.toNat) ⋆
      region hd.lit_mark (2 * hd.max_vars.toNat) ⋆
      region hd.mark hd.max_vars.toNat ⋆ region hd.phases hd.max_vars.toNat ⋆
      region hd.phases_target hd.max_vars.toNat ⋆ region hd.phases_best hd.max_vars.toNat ⋆
      region hd.walk_best hd.max_vars.toNat ⋆ initPadBytes hd) m :=
    sep_mono2
      (sep_mono2
        (sep_mono2
          (sep_mono2
            (sep_mono2
              (sep_mono2
                (sep_mono2
                  (sep_mono2 (fArr8B List.length_replicate hm2)
                    (fArr8B List.length_replicate hm2))
                  (fArr8B List.length_replicate hm2))
                (fArr8B List.length_replicate hm1))
              (fArr8B List.length_replicate hm1))
            (fArr8B List.length_replicate hm1))
          (fArr8B List.length_replicate hm1))
        (fArr8B List.length_replicate hm1))
      (fun _ h => h) m hm
  exact initRegs_bytes_block hg hrm

private theorem initArrs_tail_regs {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail)
    (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat
      hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    {m : Mem 64}
    (hm : (array (t := i32) hd.watch_vec (List.replicate (4 * hd.max_vars.toNat) 0#32) ⋆
        array (t := i32) hd.repr ((List.range (2 * hd.max_vars.toNat)).map (BitVec.ofNat 32)) ⋆
        array (t := i32) hd.wsort a.wsort ⋆ array (t := i32) hd.work_stk1 a.ws1 ⋆
        array (t := i32) hd.work_stk2 a.ws2 ⋆
        array (t := i32) hd.tarjan_mark (List.replicate (2 * hd.max_vars.toNat) 0#32) ⋆
        array (t := i32) hd.tarjan_reach (List.replicate (2 * hd.max_vars.toNat) 0#32) ⋆
        array64 hd.score (List.replicate hd.max_vars.toNat 0#64) ⋆
        array64 hd.sim_sig (List.replicate hd.max_vars.toNat 0#64) ⋆
        array (t := i32) hd.min_stk (List.replicate (2 * fullMinDepthOf hd.max_vars.toNat) 0#32) ⋆
        array (t := i32) hd.glue_used (List.replicate 64 0#32) ⋆
        array (t := i32) hd.last_learned (List.replicate 16 0xFFFFFFFF#32) ⋆
        array (t := i32) hd.arena a.arena ⋆ array (t := i32) hd.watch_stk a.wstk ⋆
        array (t := i32) hd.delayed a.del ⋆ array (t := i32) hd.red_refs a.red ⋆
        array (t := i32) hd.extend_stk a.ext ⋆ array (t := i32) hd.scratch_buf a.sbuf ⋆
        region (hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat))
          (avail - (fullFixedBytes hd.max_vars.toNat + 4 * hd.arena_cap.toNat +
            4 * hd.wcap.toNat + 12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat +
            4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat))) m) :
    let mx := hd.max_vars.toNat
    let md := fullMinDepthOf mx
    let slack := avail - (fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
      12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
      4 * hd.scratch_cap.toNat)
    (region hd.watch_vec (16 * mx) ⋆ region hd.repr (8 * mx) ⋆
      region hd.wsort (8 * mx) ⋆ region hd.work_stk1 (8 * mx) ⋆ region hd.work_stk2 (8 * mx) ⋆
      region hd.tarjan_mark (8 * mx) ⋆ region hd.tarjan_reach (8 * mx) ⋆
      region hd.score (8 * mx) ⋆ region hd.sim_sig (8 * mx) ⋆ region hd.min_stk (8 * md) ⋆
      region hd.glue_used 256 ⋆ region hd.last_learned 64 ⋆
      region hd.arena (4 * hd.arena_cap.toNat) ⋆ region hd.watch_stk (4 * hd.wcap.toNat) ⋆
      region hd.delayed (12 * hd.delayed_cap.toNat) ⋆ region hd.red_refs (4 * hd.red_cap.toNat) ⋆
      region hd.extend_stk (4 * hd.extend_cap.toNat) ⋆
      region hd.scratch_buf (4 * hd.scratch_cap.toNat) ⋆
      region (hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat)) slack) m := by
  have hmx := hg.mx_lt; have ha := hg.ac_lt; have hw := hg.wc_lt; have hd_b := hg.dc_lt
  have hr := hg.rc_lt; have he := hg.ec_lt; have hs := hg.sc_lt
  unfold dimacsBound at hmx ha hw hd_b hr he hs
  have hmd := fullMinDepthOf_le hd.max_vars.toNat
  let mx := hd.max_vars.toNat; let md := fullMinDepthOf mx
  have b16m : 16 * mx ≤ 2 ^ 64 := by dsimp only [mx]; omega
  have b8m : 8 * mx ≤ 2 ^ 64 := by dsimp only [mx]; omega
  have b8d : 8 * md ≤ 2 ^ 64 := by dsimp only [md, mx]; omega
  have ba : 4 * hd.arena_cap.toNat ≤ 2 ^ 64 := by omega
  have bw : 4 * hd.wcap.toNat ≤ 2 ^ 64 := by omega
  have bdl : 12 * hd.delayed_cap.toNat ≤ 2 ^ 64 := by omega
  have br : 4 * hd.red_cap.toNat ≤ 2 ^ 64 := by omega
  have be : 4 * hd.extend_cap.toNat ≤ 2 ^ 64 := by omega
  have bs : 4 * hd.scratch_cap.toNat ≤ 2 ^ 64 := by omega
  have r1 := a.ok
  exact sep_mono2
    (sep_mono2
      (sep_mono2
        (sep_mono2
          (sep_mono2
            (sep_mono2
              (sep_mono2
                (sep_mono2
                  (sep_mono2
                    (sep_mono2
                      (sep_mono2
                        (sep_mono2
                          (sep_mono2
                            (sep_mono2
                              (sep_mono2
                                (sep_mono2
                                  (sep_mono2
                                    (sep_mono2 (fArr32B (n := 4 * mx) (nb := 16 * mx)
                                        List.length_replicate (by omega) b16m)
                                      (fArr32B (n := 2 * mx) (nb := 8 * mx)
                                        (by simp [mx]) (by omega) b8m))
                                    (fArr32B (n := 2 * mx) (nb := 8 * mx) r1.2.2.2.2.2.1
                                      (by omega) b8m))
                                  (fArr32B (n := 2 * mx) (nb := 8 * mx) r1.2.2.2.2.2.2.1
                                    (by omega) b8m))
                                (fArr32B (n := 2 * mx) (nb := 8 * mx) r1.2.2.2.2.2.2.2.1
                                  (by omega) b8m))
                              (fArr32B (n := 2 * mx) (nb := 8 * mx) List.length_replicate
                                (by omega) b8m))
                            (fArr32B (n := 2 * mx) (nb := 8 * mx) List.length_replicate
                              (by omega) b8m))
                          (fArr64B (n := mx) (nb := 8 * mx) List.length_replicate
                            rfl b8m))
                        (fArr64B (n := mx) (nb := 8 * mx) List.length_replicate
                          rfl b8m))
                      (fArr32B (n := 2 * md) (nb := 8 * md) List.length_replicate
                        (by omega) b8d))
                    (fArr32B (n := 64) (nb := 256) List.length_replicate (by decide) (by decide)))
                  (fArr32B (n := 16) (nb := 64) List.length_replicate (by decide) (by decide)))
                (fArr32B r1.2.2.2.2.2.2.2.2.1 rfl ba))
              (fArr32B r1.2.2.2.2.2.2.2.2.2.1 rfl bw))
            (fArr32B (n := 3 * hd.delayed_cap.toNat) (nb := 12 * hd.delayed_cap.toNat)
              r1.2.2.2.2.2.2.2.2.2.2.1 (by omega) bdl))
          (fArr32B r1.2.2.2.2.2.2.2.2.2.2.2.1 rfl br))
        (fArr32B r1.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl be))
      (fArr32B r1.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl bs))
    (fun _ h => h) m hm

private theorem tail_slab_sum_eq (avail mx ac wc dc rc ec sc slack : Nat)
    (hsz : fullFixedBytes mx + 4 * ac + 4 * wc + 12 * dc + 4 * rc + 4 * ec + 4 * sc ≤ avail)
    (hsl : slack = avail - (fullFixedBytes mx + 4 * ac + 4 * wc + 12 * dc + 4 * rc +
      4 * ec + 4 * sc)) :
    16 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx + (8 * mx +
      (8 * mx + (8 * fullMinDepthOf mx + (256 + (64 + (4 * ac + (4 * wc +
      (12 * dc + (4 * rc + (4 * ec + (4 * sc + (slack + 0)))))))))))))))))) =
      avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx + 15 * u32FullBytes mx) := by
  grind [fullFixedBytes]

private theorem sep_tail_repack
    {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ A18 ⋆ A19) m) :
    (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ (A11 ⋆ (A12 ⋆
      (A13 ⋆ (A14 ⋆ (A15 ⋆ (A16 ⋆ (A17 ⋆ (A18 ⋆ A19)))))))))))))))))) m :=
  sep_ac h

public theorem initRegs_tail_block {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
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
  have gp := initGeom_ptrs hg
  rcases gp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    prp, pws, pws1, pws2, ptm, ptr, psc, psg, pms, pgu, pll, par, _⟩
  have hwstk := hg.watch_stk_eq; have hdel := hg.delayed_eq
  have hred := hg.red_refs_eq; have hext := hg.extend_stk_eq; have hscr := hg.scratch_buf_eq
  have hfit := hg.hp_fit
  let mx := hd.max_vars.toNat; let md := fullMinDepthOf mx
  let slack := avail - (fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
    12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
    4 * hd.scratch_cap.toNat)
  let segs : List SlabSeg :=
    [ SlabSeg.ofRegion (16 * mx), SlabSeg.ofRegion (8 * mx), SlabSeg.ofRegion (8 * mx),
      SlabSeg.ofRegion (8 * mx), SlabSeg.ofRegion (8 * mx), SlabSeg.ofRegion (8 * mx),
      SlabSeg.ofRegion (8 * mx), SlabSeg.ofRegion (8 * mx), SlabSeg.ofRegion (8 * mx),
      SlabSeg.ofRegion (8 * md), SlabSeg.ofRegion 256, SlabSeg.ofRegion 64,
      SlabSeg.ofRegion (4 * hd.arena_cap.toNat), SlabSeg.ofRegion (4 * hd.wcap.toNat),
      SlabSeg.ofRegion (12 * hd.delayed_cap.toNat), SlabSeg.ofRegion (4 * hd.red_cap.toNat),
      SlabSeg.ofRegion (4 * hd.extend_cap.toNat), SlabSeg.ofRegion (4 * hd.scratch_cap.toNat),
      SlabSeg.ofRegion slack ]
  have htot : SlabChain.totalBytes segs =
      avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx + 15 * u32FullBytes mx) :=
    tail_slab_sum_eq avail mx hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat
      hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat slack hg.hsize rfl
  have hle : avail - (1152 + 3 * valsBytes mx + 5 * markBytes mx + 15 * u32FullBytes mx) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.sub_le _ _) (by omega)
  refine SlabChain.to_region_eq htot hle ?_
  simp only [segs, SlabChain.eval, SlabSeg.ofRegion, sep_emp]
  rw [← prp, ← pws, ← pws1, ← pws2, ← ptm, ← ptr, ← psc, ← psg, ← pms, ← pgu, ← pll, ← par,
    ← hwstk, ← hdel, ← hred, ← hext, ← hscr]
  exact sep_tail_repack hr_regs

private theorem initArrs_tail_block {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail)
    (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat
      hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    {m : Mem 64}
    (hm : (array (t := i32) hd.watch_vec (List.replicate (4 * hd.max_vars.toNat) 0#32) ⋆
        array (t := i32) hd.repr ((List.range (2 * hd.max_vars.toNat)).map (BitVec.ofNat 32)) ⋆
        array (t := i32) hd.wsort a.wsort ⋆ array (t := i32) hd.work_stk1 a.ws1 ⋆
        array (t := i32) hd.work_stk2 a.ws2 ⋆
        array (t := i32) hd.tarjan_mark (List.replicate (2 * hd.max_vars.toNat) 0#32) ⋆
        array (t := i32) hd.tarjan_reach (List.replicate (2 * hd.max_vars.toNat) 0#32) ⋆
        array64 hd.score (List.replicate hd.max_vars.toNat 0#64) ⋆
        array64 hd.sim_sig (List.replicate hd.max_vars.toNat 0#64) ⋆
        array (t := i32) hd.min_stk (List.replicate (2 * fullMinDepthOf hd.max_vars.toNat) 0#32) ⋆
        array (t := i32) hd.glue_used (List.replicate 64 0#32) ⋆
        array (t := i32) hd.last_learned (List.replicate 16 0xFFFFFFFF#32) ⋆
        array (t := i32) hd.arena a.arena ⋆ array (t := i32) hd.watch_stk a.wstk ⋆
        array (t := i32) hd.delayed a.del ⋆ array (t := i32) hd.red_refs a.red ⋆
        array (t := i32) hd.extend_stk a.ext ⋆ array (t := i32) hd.scratch_buf a.sbuf ⋆
        region (hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat))
          (avail - (fullFixedBytes hd.max_vars.toNat + 4 * hd.arena_cap.toNat +
            4 * hd.wcap.toNat + 12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat +
            4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat))) m) :
    region hd.watch_vec (avail - (1152 + 3 * valsBytes hd.max_vars.toNat +
      5 * markBytes hd.max_vars.toNat + 15 * u32FullBytes hd.max_vars.toNat)) m :=
  initRegs_tail_block hg (initArrs_tail_regs hg a hm)

private theorem sep_init_repack
    {V WV LM WVC RPR TMK TRC WSTK MSTK GU LL : Mem 64 → Prop}
    {MRK PH PT PB WB FL LV RSN HP PS QP QN QS FT FD SC SG : Mem 64 → Prop}
    {TRL TP TMP MC SHR WS W1 W2 AR DEL RD EXT SBF : Mem 64 → Prop}
    {PADB : Mem 64 → Prop}
    {PF PL PR PTR PTP : Mem 64 → Prop}
    {PTM PHP PPS PMC PSH : Mem 64 → Prop}
    {PQP PQN PQS PFT PFD : Mem 64 → Prop}
    {SLK : Mem 64 → Prop} {m : Mem 64}
    (h : ((V ⋆ WV ⋆ LM ⋆ WVC ⋆ RPR ⋆ TMK ⋆ TRC ⋆ WSTK ⋆ MSTK ⋆ GU ⋆ LL) ⋆
        (MRK ⋆ PH ⋆ PT ⋆ PB ⋆ WB ⋆ FL ⋆ LV ⋆ RSN ⋆ HP ⋆ PS ⋆ QP ⋆ QN ⋆ QS ⋆ FT ⋆ FD ⋆ SC ⋆ SG) ⋆
        (TRL ⋆ TP ⋆ TMP ⋆ MC ⋆ SHR ⋆ WS ⋆ W1 ⋆ W2 ⋆ AR ⋆ DEL ⋆ RD ⋆ EXT ⋆ SBF) ⋆
        (PADB ⋆ (PF ⋆ PL ⋆ PR ⋆ PTR ⋆ PTP) ⋆ (PTM ⋆ PHP ⋆ PPS ⋆ PMC ⋆ PSH) ⋆
          (PQP ⋆ PQN ⋆ PQS ⋆ PFT ⋆ PFD) ⋆ SLK)) m) :
    (((V ⋆ WV ⋆ LM ⋆ MRK ⋆ PH ⋆ PT ⋆ PB ⋆ WB ⋆ PADB) ⋆
      (FL ⋆ LV ⋆ RSN ⋆ TRL ⋆ TP ⋆ (PF ⋆ PL ⋆ PR ⋆ PTR ⋆ PTP)) ⋆
      (TMP ⋆ HP ⋆ PS ⋆ MC ⋆ SHR ⋆ (PTM ⋆ PHP ⋆ PPS ⋆ PMC ⋆ PSH)) ⋆
      (QP ⋆ QN ⋆ QS ⋆ FT ⋆ FD ⋆ (PQP ⋆ PQN ⋆ PQS ⋆ PFT ⋆ PFD))) ⋆
     (WVC ⋆ RPR ⋆ WS ⋆ W1 ⋆ W2 ⋆ TMK ⋆ TRC ⋆ SC ⋆ SG ⋆ MSTK ⋆ GU ⋆ LL ⋆ AR ⋆ WSTK ⋆ DEL ⋆
       RD ⋆ EXT ⋆ SBF ⋆ SLK)) m :=
  sep_ac h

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
    region (hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat)) slack)

private theorem sep_init_regs_repack
    {B L1 L2 L3 T PB PA PC PD SLK : Mem 64 → Prop} {m : Mem 64}
    (h : ((B ⋆ L1 ⋆ L2 ⋆ L3 ⋆ T) ⋆ (PB ⋆ PA ⋆ PC ⋆ PD ⋆ SLK)) m) :
    ((B ⋆ PB) ⋆ (L1 ⋆ PA) ⋆ (L2 ⋆ PC) ⋆ (L3 ⋆ PD) ⋆ (T ⋆ SLK)) m :=
  sep_ac h

/-- Collapse raw `initArrsRegionsMem hd avail` into `region (hp + 1152#64) (avail - 1152)`. -/
public theorem initArrsRegionsMem_to_region {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail) {m : Mem 64} (hm : initArrsRegionsMem hd avail m) :
    region (hp + 1152#64) (avail - 1152) m := by
  have gp := initGeom_ptrs hg
  rcases gp with ⟨pv, _, _, _, _, _, _, _, pfl, plv, prs, ptr, ptp, ptm, php, ppo,
    pmc, psh, pqp, pqn, pqs, pft, pfd, pwv2, _⟩
  have hmx := hg.mx_lt; unfold dimacsBound at hmx
  have hfit := hg.hp_fit; have hsz := hg.hsize; have hfx := fullFixedBytes_lt hg.mx_lt
  have hu4 := u32FullBytes_ge4 hd.max_vars.toNat; have hu := u32FullBytes_ge hd.max_vars.toNat
  let mx := hd.max_vars.toNat
  let vb := valsBytes mx; let mb := markBytes mx; let ub := u32FullBytes mx
  have hfb : fullFixedBytes mx = 1472 + 3 * vb + 5 * mb + 15 * ub + 80 * mx +
      8 * fullMinDepthOf mx := rfl
  change fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
      12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
      4 * hd.scratch_cap.toNat ≤ avail at hsz
  rw [hfb] at hsz
  have hub5 : 5 * ub ≤ 2 ^ 64 := by dsimp only [ub, mx]; unfold u32FullBytes; omega
  unfold initArrsRegionsMem at hm
  have hm1 := sep_init_regs_repack hm
  have hm2 : (region hd.values (3 * vb + 5 * mb) ⋆ region hd.flags (5 * ub) ⋆
      region hd.tmp_lits (5 * ub) ⋆ region hd.q_prev (5 * ub) ⋆
      region hd.watch_vec (avail - (1152 + 3 * vb + 5 * mb + 15 * ub))) m :=
    sep_mono2
      (sep_mono2
        (sep_mono2
          (sep_mono2 (fun _ h => initRegs_bytes_block hg h)
            (fun _ h => initRegs_u32_block plv prs ptr ptp hu hu hu hu hu hub5
              (sep_u32_5_repack h)))
          (fun _ h => initRegs_u32_block php ppo pmc psh hu hu hu hu hu hub5
            (sep_u32_5_repack h)))
        (fun _ h => initRegs_u32_block pqn pqs pft pfd hu hu hu hu4 hu4 hub5
          (sep_u32_5_repack h)))
      (fun _ h => initRegs_tail_block hg (sep_ac h)) m hm1
  let segs : List SlabSeg :=
    [ SlabSeg.ofRegion (3 * vb + 5 * mb), SlabSeg.ofRegion (5 * ub),
      SlabSeg.ofRegion (5 * ub), SlabSeg.ofRegion (5 * ub),
      SlabSeg.ofRegion (avail - (1152 + 3 * vb + 5 * mb + 15 * ub)) ]
  have htot : SlabChain.totalBytes segs = avail - 1152 := by
    simp only [segs, SlabChain.totalBytes, SlabSeg.ofRegion]; omega
  rw [← pv]
  refine SlabChain.to_region_eq htot (by omega) ?_
  simp only [segs, SlabChain.eval, SlabSeg.ofRegion, sep_emp]
  rw [show hd.values + BitVec.ofNat 64 (3 * vb + 5 * mb) = hd.flags by grind,
    show hd.flags + BitVec.ofNat 64 (5 * ub) = hd.tmp_lits by grind,
    show hd.tmp_lits + BitVec.ofNat 64 (5 * ub) = hd.q_prev by grind,
    show hd.q_prev + BitVec.ofNat 64 (5 * ub) = hd.watch_vec by grind]
  exact sep_ac hm2

/-- Collapse `initStateArrsMem hd avail a` back into `region (hp + 1152#64) (avail - 1152)`. -/
public theorem initStateArrsMem_to_region {hd : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hg : InitGeom hd hp avail)
    (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat hd.delayed_cap.toNat
      hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    {m : Mem 64} (hm : initStateArrsMem hd avail a m) :
    region (hp + 1152#64) (avail - 1152) m := by
  have gp := initGeom_ptrs hg
  rcases gp with ⟨pv, pwv, plm, pmk, pph, ppt, ppb, pwb, pfl, plv, prs, ptr, ptp, ptm, php, ppo,
    pmc, psh, pqp, pqn, pqs, pft, pfd, pwv2, _⟩
  have hmx := hg.mx_lt; unfold dimacsBound at hmx
  have hfit := hg.hp_fit; have hsz := hg.hsize; have hfx := fullFixedBytes_lt hg.mx_lt
  have hu4 := u32FullBytes_ge4 hd.max_vars.toNat; have hu := u32FullBytes_ge hd.max_vars.toNat
  let mx := hd.max_vars.toNat
  let vb := valsBytes mx; let mb := markBytes mx; let ub := u32FullBytes mx
  have hfb : fullFixedBytes mx = 1472 + 3 * vb + 5 * mb + 15 * ub + 80 * mx +
      8 * fullMinDepthOf mx := rfl
  change fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
      12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
      4 * hd.scratch_cap.toNat ≤ avail at hsz
  rw [hfb] at hsz
  have hub5 : 5 * ub ≤ 2 ^ 64 := by
    dsimp only [ub, mx]; unfold u32FullBytes; omega
  unfold initStateArrsMem initZeroedPart1Arrs initZeroedPart2Arrs initDynArrsMem
    initPad initPadU32A initPadU32B initPadU32C at hm
  have hm1 := sep_init_repack hm
  have r1 := a.ok
  have hm2 : (region hd.values (3 * vb + 5 * mb) ⋆ region hd.flags (5 * ub) ⋆
      region hd.tmp_lits (5 * ub) ⋆ region hd.q_prev (5 * ub) ⋆
      region hd.watch_vec (avail - (1152 + 3 * vb + 5 * mb + 15 * ub))) m :=
    sep_mono2
      (sep_mono2
        (sep_mono2
          (sep_mono2 (fun _ h => initArrs_bytes_block hg h)
            (fun _ h => initArrs_u32_block plv prs ptr ptp List.length_replicate
              List.length_replicate List.length_replicate r1.1 r1.2.1 hu hu hu hu hu hub5 h))
          (fun _ h => initArrs_u32_block php ppo pmc psh r1.2.2.1 List.length_replicate
            List.length_replicate r1.2.2.2.1 r1.2.2.2.2.1 hu hu hu hu hu hub5 h))
        (fun _ h => initArrs_u32_block pqn pqs pft pfd List.length_replicate
          List.length_replicate List.length_replicate List.length_replicate List.length_replicate
          hu hu hu hu4 hu4 hub5 h))
      (fun _ h => initArrs_tail_block hg a h) m hm1
  let segs : List SlabSeg :=
    [ SlabSeg.ofRegion (3 * vb + 5 * mb), SlabSeg.ofRegion (5 * ub),
      SlabSeg.ofRegion (5 * ub), SlabSeg.ofRegion (5 * ub),
      SlabSeg.ofRegion (avail - (1152 + 3 * vb + 5 * mb + 15 * ub)) ]
  have htot : SlabChain.totalBytes segs = avail - 1152 := by
    simp only [segs, SlabChain.totalBytes, SlabSeg.ofRegion]; omega
  rw [← pv]
  refine SlabChain.to_region_eq htot (by omega) ?_
  simp only [segs, SlabChain.eval, SlabSeg.ofRegion, sep_emp]
  rw [show hd.values + BitVec.ofNat 64 (3 * vb + 5 * mb) = hd.flags by grind,
    show hd.flags + BitVec.ofNat 64 (5 * ub) = hd.tmp_lits by grind,
    show hd.tmp_lits + BitVec.ofNat 64 (5 * ub) = hd.q_prev by grind,
    show hd.q_prev + BitVec.ofNat 64 (5 * ub) = hd.watch_vec by grind]
  exact sep_ac hm2

end LeanQbe.T.Examples.Kissat.Proofs.Internal
