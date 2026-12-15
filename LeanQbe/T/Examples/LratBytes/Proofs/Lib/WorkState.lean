/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog
public import LeanQbe.T.Examples.Dimacs.RoundTrip
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Workspace Geometry, `WorkState`, and `wsFixed` Lemmas (`LratBytes.Proofs.Lib.WorkState`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap Std.Internal.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open LeanQbe.T LeanQbe.T.FC.SliceCarve
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Bounds of the DIMACS number parser and literal validity -/

export LeanQbe.T.Examples.Dimacs (parseDigitsAux_lt_bound parseNat_lt_bound)

public theorem bv64_ofNat_slt_zero {v : Nat} (hv : v < 2 ^ 28) :
    (BitVec.ofNat 64 v).slt 0#64 = false := by
  have hv64 : v < 2 ^ 64 := Nat.lt_trans hv (by decide : 2 ^ 28 < 2 ^ 64)
  have h2v64 : 2 * v < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv (by decide)) (by decide : 2 * 2 ^ 28 < 2 ^ 64)
  unfold BitVec.slt BitVec.toInt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64, show (0#64).toNat = 0 from rfl,
    h2v64, ↓reduceIte, decide_eq_false_iff_not]
  exact Int.not_lt.mpr (Int.natCast_nonneg v)

public theorem isValidLit_ofNat {mv v : Nat} (hv1 : 1 ≤ v) (hvm : v ≤ mv) (hmv : mv < dimacsBound) :
    IsValidLit mv (BitVec.ofNat 64 v) := by
  have hv : v < 2 ^ 28 := Nat.lt_of_le_of_lt hvm hmv
  have hv64 : v < 2 ^ 64 := Nat.lt_trans hv (by decide : 2 ^ 28 < 2 ^ 64)
  have hslt : (BitVec.ofNat 64 v).slt 0 = false := bv64_ofNat_slt_zero hv
  have habs : bvAbs (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by unfold bvAbs; rw [hslt]; rfl
  refine ⟨isInt32_of_toNat_lt (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
      exact Nat.lt_trans hv (by decide : 2 ^ 28 < 2 ^ 31)),
    fun h0 => by
      have ht := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64,
        show (0 : BitVec 64).toNat = 0 from rfl] at ht
      wnf_omega,
    by rw [habs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; exact hvm,
    Nat.lt_trans hmv (by decide : dimacsBound < 2 ^ 31)⟩

public theorem isValidLit_decodeZigZag {mv u : Nat} (_hu : u < 2 ^ 28)
    (hv1 : 1 ≤ u / 2) (hvm : u / 2 ≤ mv) (hmv : mv < dimacsBound) :
    IsValidLit mv (decodeZigZag u) := by
  unfold decodeZigZag
  have hv := isValidLit_ofNat hv1 hvm hmv
  split
  · exact isValidLit_neg hv
  · exact hv

/-! ## 2. `WorkCfg` arithmetic lemmas -/

namespace WorkCfg

public theorem fit_active (c : WorkCfg) : c.hdr.toNat + c.activeBytes < 2 ^ 64 := by
  have := c.hfit; unfold activeBytes vBytes tBytes tRaw; wnf_omega

public theorem toNat_vb (c : WorkCfg) : c.vb.toNat = c.hdr.toNat + 80 := by
  have := c.fit_active; unfold activeBytes at this
  exact bv_add_ofNat_toNat (n := 80) (by wnf_omega)

public theorem toNat_tb (c : WorkCfg) : c.tb.toNat = c.vb.toNat + c.vBytes := by
  have h1 := c.fit_active; have h2 := c.toNat_vb; unfold activeBytes at h1
  exact bv_add_ofNat_toNat (n := c.vBytes) (by wnf_omega)

public theorem tb_fit (c : WorkCfg) : c.tb.toNat + 4 * (c.mv + 1) < 2 ^ 64 := by
  have h1 := c.fit_active; have h2 := c.toNat_vb; have h3 := c.toNat_tb
  have htb : c.tRaw ≤ c.tBytes := by unfold tBytes; wnf_omega
  unfold activeBytes at h1; unfold tRaw at htb; wnf_omega

private theorem toNat_cb (c : WorkCfg) : c.cb.toNat = c.tb.toNat + c.tBytes := by
  have h1 := c.fit_active; have h2 := c.toNat_vb; have h3 := c.toNat_tb
  unfold activeBytes at h1; exact bv_add_ofNat_toNat (n := c.tBytes) (by wnf_omega)

private theorem toNat_pbase (c : WorkCfg) : c.pbase.toNat = c.cb.toNat + 8 * c.cap := by
  have h1 := c.fit_active; have h2 := c.toNat_vb; have h3 := c.toNat_tb; have h4 := c.toNat_cb
  unfold activeBytes at h1; exact bv_add_ofNat_toNat (n := 8 * c.cap) (by wnf_omega)

private theorem toNat_plim (c : WorkCfg) : c.plim.toNat = c.pbase.toNat + 4 * c.poolInts := by
  have h1 := c.fit_active; have h2 := c.toNat_vb; have h3 := c.toNat_tb
  have h4 := c.toNat_cb; have h5 := c.toNat_pbase
  unfold activeBytes at h1; exact bv_add_ofNat_toNat (n := 4 * c.poolInts) (by wnf_omega)

public theorem pcur_ne_zero (c : WorkCfg) {off : Nat} (hoff : off ≤ 4 * c.poolInts) :
    c.pbase + BitVec.ofNat 64 off ≠ 0 := by
  have hfa := c.fit_active; have hvb := c.toNat_vb; have htb := c.toNat_tb
  have hcb := c.toNat_cb; have hpb := c.toNat_pbase; unfold activeBytes at hfa
  intro h0
  have ht := congrArg BitVec.toNat h0
  rw [bv_add_ofNat_toNat (by wnf_omega), show (0 : BitVec 64).toNat = 0 from rfl] at ht; wnf_omega

public theorem pcur_eq_plim_iff (c : WorkCfg) {rem : Nat} (hrem : rem ≤ c.poolInts) :
    c.pbase + BitVec.ofNat 64 (4 * (c.poolInts - rem)) = c.plim ↔ rem = 0 := by
  have hfa := c.fit_active; have hvb := c.toNat_vb; have htb := c.toNat_tb
  have hcb := c.toNat_cb; have hpb := c.toNat_pbase; have hpl := c.toNat_plim
  unfold activeBytes at hfa
  constructor
  · intro heq
    have ht := congrArg BitVec.toNat heq
    rw [bv_add_ofNat_toNat (by wnf_omega), hpl] at ht; wnf_omega
  · rintro rfl; rw [Nat.sub_zero]; rfl

end WorkCfg

/-! ## 3. `TableRel`, `WorkState`, and `wsFixed` separation lemmas -/

public theorem TableRel.frame_right {mv cap : Nat} {ptrs : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {PoolUsed : Mem 64 → Prop} (P : Mem 64 → Prop)
    (h : TableRel mv cap ptrs table PoolUsed) :
    TableRel mv cap ptrs table (PoolUsed ⋆ P) := by
  obtain ⟨hplen, htlen, hrel⟩ := h
  refine ⟨hplen, htlen, fun i hi => ?_⟩
  have hi_spec := hrel i hi
  cases hti : table[i]'(htlen ▸ hi) with
  | none => rw [hti] at hi_spec; exact hi_spec
  | some lits =>
    rw [hti] at hi_spec
    obtain ⟨hne, hv, R_i, hpu⟩ := hi_spec
    exact ⟨hne, hv, R_i ⋆ P, by rw [hpu]; sep_perm⟩

public theorem workState_sep {c : WorkCfg} {poolUsedInts poolRemInts : Nat} {cur : BitVec 64}
    {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed F : Mem 64 → Prop} {m : Mem 64} :
    (WorkState c poolUsedInts poolRemInts cur ptrs table PoolUsed ⋆ F) m ↔
      poolUsedInts + poolRemInts = c.poolInts ∧
      TableRel c.mv c.cap ptrs table PoolUsed ∧
      (∀ f, PoolUsed f → region c.pbase (4 * poolUsedInts) f) ∧
      ((word8Array c.hdr (c.hdrWords (c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)) cur) ⋆
        byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
        region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
        region c.tb c.tRaw ⋆
        region c.tlim (c.tBytes - c.tRaw) ⋆
        word8Array c.cb ptrs ⋆
        PoolUsed ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)) (4 * poolRemInts)) ⋆ F) m := by
  unfold WorkState; simp only [sep_pure_l]

public theorem loadl_hdr {c : WorkCfg} {pcur cur : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 10)
    (h : (word8Array c.hdr (c.hdrWords pcur cur) ⋆ R) m)
    {a : BitVec 64} (ha : a = c.hdr + BitVec.ofNat 64 (8 * i)) :
    loadVal m i64 a =
      some ((c.hdrWords pcur cur)[i]'(by simpa [WorkCfg.hdrWords] using hi)) := by
  subst ha; exact load_word8Array _ h

@[scoped grind hom] public theorem hdrWords_length (c : WorkCfg) (pcur cur : BitVec 64) :
    (c.hdrWords pcur cur).length = 10 := rfl

attribute [scoped grind hom] length_assignBytes

@[scoped framecalc →] public theorem fc_word8Array_to_region (a : BitVec 64)
    (xs : List (BitVec 64)) (hfit : 8 * xs.length ≤ 2 ^ 64) (m : Mem 64)
    (h : word8Array a xs m) : region a (8 * xs.length) m := word8Array_to_region hfit h

@[scoped framecalc →] public theorem fc_byte1Array_to_region (a : BitVec 64)
    (xs : List (BitVec 64)) (hfit : xs.length ≤ 2 ^ 64) (m : Mem 64)
    (h : byte1Array a xs m) : region a xs.length m := byte1Array_to_region hfit h

@[scoped framecalc →] public theorem fc_int4Array_to_region (a : BitVec 64)
    (xs : List (BitVec 64)) (hfit : 4 * xs.length ≤ 2 ^ 64) (m : Mem 64)
    (h : int4Array a xs m) : region a (4 * xs.length) m := int4Array_to_region hfit h

private theorem bv_add_sub {p : BitVec 64} {k n : Nat} (hk : k ≤ n) :
    p + BitVec.ofNat 64 k + BitVec.ofNat 64 (n - k) = p + BitVec.ofNat 64 n := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hk]

/-- Collapse the 8 partitioned workspace regions back into `region c.hdr c.activeBytes`. -/
public theorem workCfg_regions_to_activeBytes (c : WorkCfg) {poolUsedInts poolRemInts : Nat}
    (hsum : poolUsedInts + poolRemInts = c.poolInts) {m : Mem 64}
    (hm : (region c.hdr 80 ⋆
      region c.vb (c.mv + 1) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tb c.tRaw ⋆
      region c.tlim (c.tBytes - c.tRaw) ⋆
      region c.cb (8 * c.cap) ⋆
      region c.pbase (4 * poolUsedInts) ⋆
      region (c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)) (4 * poolRemInts)) m) :
    region c.hdr c.activeBytes m := by
  have hfit := c.fit_active; have hmv := c.hmv; unfold dimacsBound at hmv
  let rs : List (BitVec 64 × Nat) := [(c.hdr, 80), (c.vb, c.mv + 1),
    (c.vb + BitVec.ofNat 64 (c.mv + 1), c.vBytes - (c.mv + 1)), (c.tb, c.tRaw),
    (c.tlim, c.tBytes - c.tRaw), (c.cb, 8 * c.cap), (c.pbase, 4 * poolUsedInts),
    (c.pbase + BitVec.ofNat 64 (4 * poolUsedInts), 4 * poolRemInts)]
  have hsum' : (rs.map Prod.snd).sum = c.activeBytes := by
    simp only [rs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    unfold WorkCfg.activeBytes WorkCfg.vBytes WorkCfg.tBytes WorkCfg.tRaw; wnf_omega
  have hcon : Contig c.hdr rs :=
    ⟨rfl, rfl, rfl, (bv_add_sub (by unfold WorkCfg.vBytes; wnf_omega)).symm,
     rfl, (bv_add_sub (by unfold WorkCfg.tBytes WorkCfg.tRaw; wnf_omega)).symm, rfl, rfl, trivial⟩
  rw [← regionSeq_eq_region hcon hsum' (by wnf_omega)]; dsimp only [rs, regionSeq]; fperm hm

private theorem wsFixed_to_region (c : WorkCfg) {pcur0 cur0 : BitVec 64}
    {poolUsed accLen rem : Nat} {ptrs lits : List (BitVec 64)} {PoolUsed : Mem 64 → Prop}
    {m : Mem 64}
    (hplen : ptrs.length = c.cap) (hll : lits.length = accLen)
    (hsum : poolUsed + accLen + rem = c.poolInts)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hm : (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
      int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) lits ⋆
      region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * accLen))
        (4 * rem)) m) :
    region c.hdr c.activeBytes m := by
  have hfit := c.fit_active; have hmv := c.hmv; unfold dimacsBound at hmv
  unfold WorkCfg.activeBytes at hfit
  have hlit_reg : ∀ f, int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) lits f →
      region (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) (4 * accLen) f :=
    fun _ g => hll ▸ int4Array_to_region (by rw [hll]; wnf_omega) g
  have hm0 : (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆
      byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tb c.tRaw ⋆ region c.tlim (c.tBytes - c.tRaw) ⋆ word8Array c.cb ptrs ⋆
      region c.pbase (4 * poolUsed) ⋆
      (region (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) (4 * accLen) ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * accLen))
          (4 * rem))) m := by sep_frame [wsFixed] hm using [hpu, hlit_reg]
  rw [region_merge_eq rfl (by wnf_omega), ← Nat.mul_add] at hm0
  refine workCfg_regions_to_activeBytes c (poolUsedInts := poolUsed) (poolRemInts := accLen + rem)
    (by wnf_omega) ?_
  have hhdr_r : ∀ f, word8Array c.hdr (c.hdrWords pcur0 cur0) f → region c.hdr 80 f :=
    fun _ g => word8Array_to_region (by rw [hdrWords_length]; decide) g
  have hvb_r : ∀ f, byte1Array c.vb (assignBytes c.mv Assignment.empty) f →
      region c.vb (c.mv + 1) f :=
    fun _ g => length_assignBytes c.mv Assignment.empty ▸
      byte1Array_to_region (by rw [length_assignBytes]; wnf_omega) g
  have hcb_r : ∀ f, word8Array c.cb ptrs f → region c.cb (8 * c.cap) f :=
    fun _ g => hplen ▸ word8Array_to_region (by rw [hplen]; wnf_omega) g
  sep_frame hm0 using [hhdr_r, hvb_r, hcb_r]

/-- Any `WorkState` collapses back into `region c.hdr c.activeBytes`. -/
public theorem WorkState.to_region {c : WorkCfg} {poolUsedInts poolRemInts : Nat} {cur : BitVec 64}
    {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64}
    (h : WorkState c poolUsedInts poolRemInts cur ptrs table PoolUsed m) :
    region c.hdr c.activeBytes m := by
  obtain ⟨hsum, ⟨hplen, _⟩, hpu, hm⟩ := h
  refine wsFixed_to_region c (pcur0 := c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)) (cur0 := cur)
    (accLen := 0) (rem := poolRemInts) hplen (lits := []) rfl
    (by rw [Nat.add_zero]; exact hsum) hpu ?_
  dsimp only at hm; unfold wsFixed; rw [int4Array_nil]; fperm! hm

public theorem wsFixed_fail_collapse (c : WorkCfg) {base pcur0 cur0 : BitVec 64} {bs : List UInt8}
    {poolUsed rem : Nat} {ptrs acc : List (BitVec 64)} {PoolUsed R : Mem 64 → Prop} {m : Mem 64}
    (hplen : ptrs.length = c.cap)
    (hsum : poolUsed + acc.length + rem = c.poolInts)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hm : (Eq (bs.At base) ⋆
      (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
        int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) acc.reverse ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * acc.length))
          (4 * rem)) ⋆ R) m) :
    (Eq (bs.At base) ⋆ region c.hdr c.activeBytes ⋆ R) m := by
  have hcol : ∀ f, (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
      int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) acc.reverse ⋆
      region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * acc.length))
        (4 * rem)) f → region c.hdr c.activeBytes f :=
    fun _ hws => wsFixed_to_region c hplen List.length_reverse hsum hpu hws
  sep_frame hm using [hcol]

public theorem wsFixed_push_lit {c : WorkCfg} {base pcur0 cur0 : BitVec 64} {bs : List UInt8}
    {poolUsed rem : Nat} {ptrs acc : List (BitVec 64)} {PoolUsed R : Mem 64 → Prop} {m : Mem 64}
    (lit : BitVec 64) (hrem : 0 < rem) (hfit : 4 * rem ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆
      (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
        int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) acc.reverse ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * acc.length))
          (4 * rem)) ⋆ R) m) :
    let wcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * acc.length)
    storeOk m i32 wcur ∧
    (Eq (bs.At base) ⋆
      (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
        int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) (lit :: acc).reverse ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) +
          BitVec.ofNat 64 (4 * (lit :: acc).length)) (4 * (rem - 1))) ⋆ R)
      (storeMem m i32 wcur (lit.setWidth 32)) := by
  intro wcur
  obtain ⟨ok_sw, hm1⟩ := region_pop_store_int4_64 lit hrem hfit (wcur := wcur) (R := _) (m := m)
    (by fperm hm)
  refine ⟨ok_sw, ?_⟩
  rw [List.reverse_cons, int4Array_append, List.length_reverse]
  simp only [int4Array_cons, int4Array_nil, sep_emp, List.length_cons]
  have hw4 : wcur + 4 = c.pbase + BitVec.ofNat 64 (4 * poolUsed) +
      BitVec.ofNat 64 (4 * (acc.length + 1)) := by
    dsimp only [wcur]; rw [BitVec.add_assoc, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      ← BitVec.ofNat_add]; congr 2
  rw [hw4] at hm1; fperm hm1

public theorem wsFixed_finish_clause {c : WorkCfg} {base pcur0 cur0 : BitVec 64} {bs : List UInt8}
    {poolUsed rem : Nat} {ptrs acc : List (BitVec 64)} {PoolUsed R : Mem 64 → Prop} {m : Mem 64}
    (hrem : 0 < rem) (hsum : poolUsed + (acc.length + 1) + (rem - 1) = c.poolInts)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hm : (Eq (bs.At base) ⋆
      (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
        int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) acc.reverse ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * acc.length))
          (4 * rem)) ⋆ R) m) :
    let pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
    let wcur := pcur + BitVec.ofNat 64 (4 * acc.length)
    let poolUsed' := poolUsed + (acc.length + 1)
    storeOk m i32 wcur ∧
    (∀ f, (PoolUsed ⋆ ZeroTermInts pcur acc.reverse) f → region c.pbase (4 * poolUsed') f) ∧
    (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆
      (wsFixed c ptrs (PoolUsed ⋆ ZeroTermInts pcur acc.reverse) ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed')) (4 * (rem - 1)) ⋆
        Eq (bs.At base) ⋆ R))
      (storeMem m i32 wcur 0#32) := by
  intro pcur wcur poolUsed'
  have hfa := c.fit_active; unfold WorkCfg.activeBytes at hfa
  obtain ⟨ok_z, hm1⟩ := region_pop_store_int4_64 0#64 hrem (by wnf_omega) (wcur := wcur) (R := _)
    (m := m) (by fperm hm)
  refine ⟨ok_z, fun f hf => ?_, ?_⟩
  · rw [show 4 * poolUsed' = 4 * poolUsed + 4 * (acc.reverse.length + 1) by
      dsimp only [poolUsed']; rw [List.length_reverse]; wnf_omega,
      region_split (by rw [List.length_reverse]; wnf_omega)]
    have hz : ∀ g, ZeroTermInts pcur acc.reverse g → region pcur (4 * (acc.reverse.length + 1)) g :=
      fun _ hg => zeroTermInts_to_region (by rw [List.length_reverse]; wnf_omega) hg
    sep_frame hf using [hpu, hz]
  · unfold wsFixed at hm1 ⊢
    rw [zeroTermInts_eq_append, List.length_reverse]
    have hw4 : wcur + 4 = c.pbase + BitVec.ofNat 64 (4 * poolUsed') := by
      dsimp only [wcur, pcur, poolUsed']
      rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; wnf_omega
    rw [hw4, show BitVec.setWidth 32 0#64 = 0#32 from rfl] at hm1; fperm hm1

end LeanQbe.T.Examples.LratBytes
