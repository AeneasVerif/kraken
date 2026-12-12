/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_parse_header
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_extend_cap
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_scratch_cap
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_arenas
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_header
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part1
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part2
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_state_impl
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_init_state_impl` (`Proofs.Internal.kissat_init_state_impl`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

/-! ## 1. Separation & Region Helpers -/

private theorem sep_st_dimacs_to_reg {B1 D1 R1 R2 REG R : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ D1 ⋆ (R1 ⋆ R2 ⋆ R)) m)
    (hconv : ∀ k, (D1 ⋆ R1) k → REG k) : (B1 ⋆ (REG ⋆ R2) ⋆ R) m := by
  have h1 : ((D1 ⋆ R1) ⋆ (B1 ⋆ R2 ⋆ R)) m := sep_ac h
  exact sep_ac (sep_mono hconv h1)

private theorem sep_st_focus_hdr {B1 H R2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ H ⋆ (R2 ⋆ R)) m) : (H ⋆ (B1 ⋆ R2 ⋆ R)) m := sep_ac h

private theorem sep_st_unfocus_hdr {H B1 R2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (B1 ⋆ R2 ⋆ R)) m) : (B1 ⋆ H ⋆ (R2 ⋆ R)) m := sep_ac h

private theorem sep_st_pull_reg {B1 H R2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ H ⋆ (R2 ⋆ R)) m) : (R2 ⋆ (B1 ⋆ H ⋆ R)) m := sep_ac h

private theorem sep_st_for_zt1 {P1 P2 DYN PAD B1 H R : Mem 64 → Prop} {m : Mem 64}
    (h : ((P1 ⋆ P2 ⋆ DYN ⋆ PAD) ⋆ (B1 ⋆ H ⋆ R)) m) :
    ((H ⋆ P1) ⋆ (B1 ⋆ P2 ⋆ DYN ⋆ PAD ⋆ R)) m := sep_ac h

private theorem sep_st_for_zt2 {H P1 B1 P2 DYN PAD R : Mem 64 → Prop} {m : Mem 64}
    (h : ((H ⋆ P1) ⋆ (B1 ⋆ P2 ⋆ DYN ⋆ PAD ⋆ R)) m) :
    ((H ⋆ P2) ⋆ (B1 ⋆ P1 ⋆ DYN ⋆ PAD ⋆ R)) m := sep_ac h

private theorem sep_st_finish {H P2 B1 P1 DYN PAD R : Mem 64 → Prop} {m : Mem 64}
    (h : ((H ⋆ P2) ⋆ (B1 ⋆ P1 ⋆ DYN ⋆ PAD ⋆ R)) m) :
    (B1 ⋆ H ⋆ (P1 ⋆ P2 ⋆ DYN ⋆ PAD) ⋆ R) m := sep_ac h

private theorem sep_st_zt1_call
    {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 Rest : Mem 64 → Prop} {m : Mem 64}
    (h : ((H ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11)) ⋆ Rest) m) :
    (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ Rest) m := sep_ac h

private theorem sep_st_zt1_ret
    {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 Rest : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ Rest) m) :
    ((H ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11)) ⋆ Rest) m := sep_ac h

private theorem sep_st_zt2_call
    {H B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17 Rest : Mem 64 → Prop}
    {m : Mem 64}
    (h : ((H ⋆ (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8 ⋆ B9 ⋆ B10 ⋆ B11 ⋆ B12 ⋆ B13 ⋆
      B14 ⋆ B15 ⋆ B16 ⋆ B17)) ⋆ Rest) m) :
    (H ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8 ⋆ B9 ⋆ B10 ⋆ B11 ⋆ B12 ⋆ B13 ⋆
      B14 ⋆ B15 ⋆ B16 ⋆ B17 ⋆ Rest) m := sep_ac h

private theorem sep_st_zt2_ret
    {H B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17 Rest : Mem 64 → Prop}
    {m : Mem 64}
    (h : (H ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8 ⋆ B9 ⋆ B10 ⋆ B11 ⋆ B12 ⋆ B13 ⋆
      B14 ⋆ B15 ⋆ B16 ⋆ B17 ⋆ Rest) m) :
    ((H ⋆ (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8 ⋆ B9 ⋆ B10 ⋆ B11 ⋆ B12 ⋆ B13 ⋆
      B14 ⋆ B15 ⋆ B16 ⋆ B17)) ⋆ Rest) m := sep_ac h

private theorem dimacs_tail_to_region {cnf_ptr hdr_addr : BitVec 64} {avail : Nat}
    {cnfBytes : List UInt8} {R : Mem 64 → Prop} (h1152 : 1152 ≤ avail) (hfit : avail ≤ 2 ^ 64)
    (d' : KissatDimacs) {m : Mem 64}
    (hm : (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      (region (hdr_addr + 32#64) 1120 ⋆ region (hdr_addr + 1152#64) (avail - 1152) ⋆ R)) m) :
    (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail ⋆ R) m := by
  have h32 : ∀ k, (Eq (d'.At hdr_addr) ⋆ region (hdr_addr + 32#64) 1120) k →
      region hdr_addr 1152 k := by
    intro k hk
    have hk1 := sep_mono (fun _ h => kissatDimacs_to_region d' hdr_addr h) hk
    rwa [← show hdr_addr + BitVec.ofNat 64 32 = hdr_addr + 32#64 from rfl,
      ← region_split (n1 := 32) (n2 := 1120) (by decide)] at hk1
  have hm2 : (bytes cnf_ptr cnfBytes ⋆
      (region hdr_addr 1152 ⋆ region (hdr_addr + 1152#64) (avail - 1152)) ⋆ R) m :=
    sep_st_dimacs_to_reg hm h32
  rw [show hdr_addr + 1152#64 = hdr_addr + BitVec.ofNat 64 1152 from rfl,
    ← region_split (n1 := 1152) (n2 := avail - 1152) (by omega),
    show 1152 + (avail - 1152) = avail by omega] at hm2
  exact hm2

private theorem fullHdr_tail_to_region {cnf_ptr hdr_addr : BitVec 64} {avail : Nat}
    {cnfBytes : List UInt8} {R : Mem 64 → Prop} (h1152 : 1152 ≤ avail) (hfit : avail ≤ 2 ^ 64)
    (hd : FullHdr) {m : Mem 64}
    (hm : (Eq (hd.toBytes.At hdr_addr) ⋆
      (bytes cnf_ptr cnfBytes ⋆ (region (hdr_addr + 1152#64) (avail - 1152) ⋆ R))) m) :
    (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail ⋆ R) m := by
  have h1 : (region hdr_addr 1152 ⋆
      (bytes cnf_ptr cnfBytes ⋆ (region (hdr_addr + 1152#64) (avail - 1152) ⋆ R))) m :=
    sep_mono (fun _ h => fullHdr_to_region hd hdr_addr h) hm
  have h2 : (bytes cnf_ptr cnfBytes ⋆
      (region hdr_addr 1152 ⋆ region (hdr_addr + 1152#64) (avail - 1152)) ⋆ R) m := sep_ac h1
  rw [show hdr_addr + 1152#64 = hdr_addr + BitVec.ofNat 64 1152 from rfl,
    ← region_split (n1 := 1152) (n2 := avail - 1152) (by omega),
    show 1152 + (avail - 1152) = avail by omega] at h2
  exact h2

private theorem init_state_oom_ret_wp {Γ : Env} {cnf_ptr hdr_addr : BitVec 64} {avail : Nat}
    {cnfBytes : List UInt8} {R : Mem 64 → Prop} {Q : Post [Ty.bool]} {X : XPost}
    {hd0 : FullHdr} {m : Mem 64}
    (h1152 : 1152 ≤ avail) (hfit : avail ≤ 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ Eq (hd0.At hdr_addr) ⋆
      (region (hdr_addr + 1152#64) (avail - 1152) ⋆ R)) m)
    (hFail : ∀ m', (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail ⋆ R) m' → Q (false, ()) m') :
    wp Γ Q X
      (.store (t := i64) (Arg.imm 1) (Arg.var (hdr_addr + 760#64))
        (.ret (Arg.imm false, ()))) m := by
  have hm_f := sep_st_focus_hdr hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i hm_oom
      exact fullHdr_tail_to_region h1152 hfit (hd0.set_oom 1#64) hm_oom

private theorem split_hdr_dimacs {hdr_addr : BitVec 64} {avail : Nat}
    (h1152 : 1152 ≤ avail) (hfit : avail ≤ 2 ^ 64) {m : Mem 64} (hm : region hdr_addr avail m) :
    ∃ d : KissatDimacs,
      (Eq (d.At hdr_addr) ⋆ region (hdr_addr + 32#64) 1120 ⋆
        region (hdr_addr + 1152#64) (avail - 1152)) m := by
  rw [show avail = 1152 + (avail - 1152) by omega, region_split (by omega),
    show (1152 : Nat) = 32 + 1120 by decide, region_split (by decide)] at hm
  have hm1 := sep_mono (fun _ h => sep_mono (fun _ h32 => KissatDimacs.of_region h32) h) hm
  simp only [sep_ex_l] at hm1
  obtain ⟨d, hd⟩ := hm1
  refine ⟨d, ?_⟩
  rw [show hdr_addr + BitVec.ofNat 64 32 = hdr_addr + 32#64 from rfl,
    show hdr_addr + BitVec.ofNat 64 (32 + 1120) = hdr_addr + 1152#64 from rfl] at hd
  exact sep_ac hd

/-! ## 2. `KissatDimacs` to `FullHdr` Equivalence -/

private theorem bv64_ofInt_toInt_eq (x : BitVec 64) : BitVec.ofInt 64 x.toInt = x :=
  BitVec.ofInt_toInt

private theorem bv64_of_toBytes_eq {x1 x2 : BitVec 64}
    (h : Int.toBytes 8 x1.toInt = Int.toBytes 8 x2.toInt) : x1 = x2 := by
  have load_at : ∀ v : BitVec 64,
      loadVal ((Int.toBytes 8 v.toInt).At 0#64) (.bits 64) 0#64 = some (BitVec.ofInt 64 v.toInt) :=
    fun v => by
      have h0 := loadVal_toBytes_bits (n := 64) (a := 0#64) (x := v.toInt) (by decide)
        (R := emp) (m := (Int.toBytes 8 v.toInt).At 0#64) (by rw [sep_emp]; rfl)
      exact h0
  have l1 := load_at x1
  have l2 := load_at x2
  rw [h, l2, Option.some.injEq] at l1
  simpa [bv64_ofInt_toInt_eq] using l1.symm

private theorem dimacs_bytes_inj {d1 d2 : KissatDimacs}
    (hbytes : d1.toBytes = d2.toBytes) : d1 = d2 := by
  have h0 : Int.toBytes 8 d1.mv.toInt = Int.toBytes 8 d2.mv.toInt := by
    rw [← KissatDimacs.slice_mv, ← KissatDimacs.slice_mv, hbytes]
  have h8 : Int.toBytes 8 d1.nc.toInt = Int.toBytes 8 d2.nc.toInt := by
    rw [← KissatDimacs.slice_nc, ← KissatDimacs.slice_nc, hbytes]
  have h16 : Int.toBytes 8 d1.cur.toInt = Int.toBytes 8 d2.cur.toInt := by
    rw [← KissatDimacs.slice_cur, ← KissatDimacs.slice_cur, hbytes]
  have h24 : Int.toBytes 8 d1.val.toInt = Int.toBytes 8 d2.val.toInt := by
    rw [← KissatDimacs.slice_val, ← KissatDimacs.slice_val, hbytes]
  have emv := bv64_of_toBytes_eq h0
  have enc := bv64_of_toBytes_eq h8
  have ecur := bv64_of_toBytes_eq h16
  have eval := bv64_of_toBytes_eq h24
  cases d1; cases d2; cases emv; cases enc; cases ecur; cases eval; rfl

private theorem dimacs_region_to_fullHdr {hdr_addr : BitVec 64} {d' : KissatDimacs}
    {m : Mem 64} (hm : (Eq (d'.At hdr_addr) ⋆ region (hdr_addr + 32#64) 1120) m) :
    ∃ hd0 : FullHdr, hd0.d = d' ∧ Eq (hd0.At hdr_addr) m := by
  have hreg : region hdr_addr 1152 m := by
    have h1 := sep_mono (fun _ h => kissatDimacs_to_region d' hdr_addr h) hm
    rwa [← show hdr_addr + BitVec.ofNat 64 32 = hdr_addr + 32#64 from rfl,
      ← region_split (n1 := 32) (n2 := 1120) (by decide)] at h1
  obtain ⟨hd0, hhd⟩ := FullHdr.of_region hreg
  have hm1 : (Eq (d'.toBytes.At hdr_addr) ⋆ region (hdr_addr + 32#64) 1120) m := hm
  have hm2 : (Eq (hd0.d.toBytes.At hdr_addr) ⋆
      bytes (hdr_addr + 32#64) (hd0.toBytes.drop 32)) m := by
    have hlen : hd0.toBytes.length = 1152 := FullHdr.toBytes_length hd0
    have hpre := bytes_prefix hdr_addr hd0.toBytes 32 (by rw [hlen]; decide) (by rw [hlen]; decide)
    rw [FullHdr.slice_d hd0] at hpre
    change (bytes hdr_addr hd0.toBytes) m at hhd
    rwa [hpre] at hhd
  have hl1 := loadBytes_sep_At (by rw [KissatDimacs.toBytes_length]; decide) hm1
  have hl2 := loadBytes_sep_At (by rw [KissatDimacs.toBytes_length]; decide) hm2
  rw [KissatDimacs.toBytes_length] at hl1 hl2
  rw [hl2, Option.some.injEq] at hl1
  exact ⟨hd0, dimacs_bytes_inj hl1, hhd⟩

/-! ## 3. Post-Header Arithmetic & `InitStateHdrOk` Builder -/

private theorem bv64_ofNat_u64 {x : Nat} (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hx

private theorem bv64_ofNat_dim2 {x : Nat} (hx : x < 2 * dimacsBound) :
    (BitVec.ofNat 64 x).toNat = x :=
  bv64_ofNat_u64 (Nat.lt_trans hx (by unfold dimacsBound; decide))

private theorem bv64_ofNat_dim {x : Nat} (hx : x < dimacsBound) :
    (BitVec.ofNat 64 x).toNat = x :=
  bv64_ofNat_u64 (Nat.lt_trans hx (by unfold dimacsBound; decide))

private theorem bv64_sub_ofNat_toNat {a : BitVec 64} {b : Nat} (hb : b ≤ a.toNat) :
    (a - BitVec.ofNat 64 b).toNat = a.toNat - b := by
  have hbv : (BitVec.ofNat 64 b).toNat = b := bv64_ofNat_u64 (Nat.lt_of_le_of_lt hb a.isLt)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hbv]; exact hb)), hbv]

private theorem adyn_bv_toNat {avail dn : BitVec 64} {fx : Nat}
    (hfx_le : fx ≤ avail.toNat) (hdn_le : dn.toNat ≤ avail.toNat - fx) :
    (avail - BitVec.ofNat 64 fx - dn).toNat = avail.toNat - fx - dn.toNat := by
  have h1 : (avail - BitVec.ofNat 64 fx).toNat = avail.toNat - fx := bv64_sub_ofNat_toNat hfx_le
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; exact hdn_le)), h1]

private theorem mul12_bv_toNat {dc : BitVec 64} (hdc : dc.toNat < dimacsBound) :
    (dc * 12#64).toNat = 12 * dc.toNat := by
  rw [BitVec.toNat_mul]
  change (dc.toNat * 12) % 2 ^ 64 = 12 * dc.toNat
  rw [Nat.mul_comm]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hdc (by decide))
    (by unfold dimacsBound; decide))

private theorem shl2_bv_toNat {x : BitVec 64} (hx : x.toNat < dimacsBound) :
    (x <<< 2).toNat = 4 * x.toNat := by
  change (x.toNat <<< 2) % 2 ^ 64 = 4 * x.toNat
  rw [Nat.shiftLeft_eq]
  change (x.toNat * 4) % 2 ^ 64 = 4 * x.toNat
  rw [Nat.mul_comm]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hx (by decide))
    (by unfold dimacsBound; decide))

private theorem dyn_bytes_bv_toNat {dc ec sc : BitVec 64}
    (hdc : dc.toNat < dimacsBound) (hec : ec.toNat < dimacsBound)
    (hsc : sc.toNat < dimacsBound) :
    ((dc * 12#64 + ec <<< 2) + sc <<< 2).toNat =
      12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat := by
  have h12 := mul12_bv_toNat hdc
  have h4e := shl2_bv_toNat hec
  have h4s := shl2_bv_toNat hsc
  have hsum1_lt : 12 * dc.toNat + 4 * ec.toNat < 12 * dimacsBound + 4 * dimacsBound :=
    Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hdc (by decide))
      (Nat.mul_lt_mul_of_pos_left hec (by decide))
  have hsum1 : (dc * 12#64 + ec <<< 2).toNat = 12 * dc.toNat + 4 * ec.toNat := by
    rw [BitVec.toNat_add, h12, h4e]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hsum1_lt (by unfold dimacsBound; decide))
  have hsum2_lt : 12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat <
      12 * dimacsBound + 4 * dimacsBound + 4 * dimacsBound :=
    Nat.add_lt_add hsum1_lt (Nat.mul_lt_mul_of_pos_left hsc (by decide))
  rw [BitVec.toNat_add, hsum1, h4s]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hsum2_lt (by unfold dimacsBound; decide))

private theorem dyn_le_initMaxDynBytes {rem dc12 ec4 sc4 : Nat}
    (hdel : dc12 = if 524288 ≤ rem then 49152 else 96)
    (hec : ec4 ≤ min (rem / 8) 16777216) (hsc : sc4 ≤ min (rem / 4) 33554432) :
    dc12 + ec4 + sc4 ≤ initMaxDynBytes rem := by
  rw [hdel]; unfold initMaxDynBytes
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hec) hsc

private theorem dn_add_nc_lt_u64 {dn nc : Nat}
    (hdn : dn ≤ 20 * dimacsBound) (hnc : nc < dimacsBound) :
    dn + nc * 40 + 136 < 2 ^ 64 := by
  have h1 : nc * 40 < dimacsBound * 40 := Nat.mul_lt_mul_of_pos_right hnc (by decide)
  have h2 : dn + nc * 40 + 136 < 20 * dimacsBound + dimacsBound * 40 + 136 :=
    Nat.add_lt_add_right (Nat.add_lt_add_of_le_of_lt hdn h1) 136
  exact Nat.lt_trans h2 (by unfold dimacsBound; decide)

private theorem dn_bound_20dim {dc ec sc : BitVec 64} {dn : Nat}
    (hdc : dc.toNat < dimacsBound) (hec : ec.toNat < dimacsBound)
    (hsc : sc.toNat < dimacsBound)
    (hdn : dn = 12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat) :
    dn ≤ 20 * dimacsBound := by
  rw [hdn]
  have h1 : 12 * dc.toNat ≤ 12 * dimacsBound := Nat.mul_le_mul_left 12 (Nat.le_of_lt hdc)
  have h2 : 4 * ec.toNat ≤ 4 * dimacsBound := Nat.mul_le_mul_left 4 (Nat.le_of_lt hec)
  have h3 : 4 * sc.toNat ≤ 4 * dimacsBound := Nat.mul_le_mul_left 4 (Nat.le_of_lt hsc)
  have hsum : 12 * dimacsBound + 4 * dimacsBound + 4 * dimacsBound = 20 * dimacsBound := by
    unfold dimacsBound; decide
  rw [← hsum]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

private theorem wcap_pos_of_avail_dyn {adyn : Nat} (had : 40 ≤ adyn) :
    1 ≤ fullInitWp adyn := by
  have hq : 5 ≤ adyn / 8 := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr had
  have hap5 : 5 * fullInitAp adyn ≤ 3 * (adyn / 8) :=
    Nat.le_trans (Nat.mul_le_mul_left 5 (Nat.min_le_left _ _))
      (by rw [Nat.mul_comm 3]; exact Nat.mul_div_le _ 5)
  have hdiv6 : 6 * ((fullInitAp adyn + 5) / 6) ≤ fullInitAp adyn + 5 := Nat.mul_div_le _ 6
  unfold fullInitWp fullInitRp
  refine Nat.le_min.mpr ⟨?_, by decide⟩
  generalize adyn / 8 = q, fullInitAp adyn = ap, (fullInitAp adyn + 5) / 6 = rp at hq hap5 hdiv6 ⊢
  omega

private theorem fullInitRp_le_bnd (adyn : Nat) : fullInitRp adyn ≤ 22369622 := by
  have hap : fullInitAp adyn + 5 ≤ 134217727 + 5 :=
    Nat.add_le_add_right (Nat.min_le_right _ _) 5
  unfold fullInitRp
  exact Nat.div_le_div_right hap

private theorem dyn_sum_le (adyn : Nat) :
    8 * fullInitAp adyn + 8 * fullInitWp adyn + 8 * fullInitRp adyn ≤ adyn := by
  have hap_rp := fullInitAp_add_rp_le adyn
  have hwp_le : fullInitWp adyn ≤ adyn / 8 - fullInitAp adyn - fullInitRp adyn :=
    Nat.min_le_left _ _
  have hsub : adyn / 8 - fullInitAp adyn - fullInitRp adyn =
      adyn / 8 - (fullInitAp adyn + fullInitRp adyn) := Nat.sub_sub _ _ _
  rw [hsub] at hwp_le
  have hsum8 : fullInitAp adyn + fullInitWp adyn + fullInitRp adyn ≤ adyn / 8 := by
    have h1 := Nat.add_le_add_right hwp_le (fullInitAp adyn + fullInitRp adyn)
    rw [Nat.sub_add_cancel hap_rp, Nat.add_comm] at h1
    rwa [Nat.add_right_comm]
  have hmul := Nat.mul_le_mul_left 8 hsum8
  rw [Nat.mul_add, Nat.mul_add] at hmul
  exact Nat.le_trans hmul (Nat.mul_div_le adyn 8)

private theorem init_hsize_le {fx dc ec sc adyn avail : Nat}
    (hdyn : 8 * fullInitAp adyn + 8 * fullInitWp adyn + 8 * fullInitRp adyn ≤ adyn)
    (hsz : fx + 12 * dc + 4 * ec + 4 * sc + adyn ≤ avail) :
    fx + 4 * (2 * fullInitAp adyn) + 4 * (2 * fullInitWp adyn) + 12 * dc +
      4 * (2 * fullInitRp adyn) + 4 * ec + 4 * sc ≤ avail := by
  have h8 : ∀ x : Nat, 4 * (2 * x) = 8 * x := fun x => by rw [← Nat.mul_assoc]
  rw [h8, h8, h8]
  have rearrange : ∀ a b c d e f : Nat,
      a + b + c + d + e + f = a + d + f + (b + c + e) := fun a b c d e f => by
    simp only [Nat.add_left_comm, Nat.add_comm]
  have h1 := rearrange fx (8 * fullInitAp adyn) (8 * fullInitWp adyn) (12 * dc)
    (8 * fullInitRp adyn) (4 * ec + 4 * sc)
  rw [← Nat.add_assoc _ (4 * ec) (4 * sc)] at h1
  rw [h1, ← Nat.add_assoc (fx + 12 * dc)]
  exact Nat.le_trans (Nat.add_le_add_left hdyn _) hsz

private theorem initArenas_initHeader_hdrOk
    {hd0 : FullHdr} {d' : KissatDimacs}
    {hdr_addr cnf_ptr fuel max_v del_cap ext_cap scr_cap : BitVec 64}
    {avail avail_dyn mv nc j : Nat} {cnfBytes rest : List UInt8}
    (hd_eq : hd0.d = d')
    (hmv_lt : mv < dimacsBound) (hnc_lt : nc < dimacsBound)
    (hdmv : d'.mv = BitVec.ofNat 64 mv) (hdnc : d'.nc = BitVec.ofNat 64 nc)
    (hdcur : d'.cur = cnf_ptr + BitVec.ofNat 64 j) (hdval : d'.val = BitVec.ofNat 64 nc)
    (hparse : parseHeader cnfBytes = some (mv, nc, rest))
    (hj : j ≤ cnfBytes.length) (hdrop : cnfBytes.drop j = rest)
    (havail_ge : 1152 ≤ avail) (hhp_fit : hdr_addr.toNat + avail < 2 ^ 64)
    (hmax_ge : mv ≤ max_v.toNat) (hmax_lt : max_v.toNat < 2 * dimacsBound)
    (hdel_lt : del_cap.toNat < dimacsBound) (hext_lt : ext_cap.toNat < dimacsBound)
    (hscr_lt : scr_cap.toNat < dimacsBound)
    (hadyn_ge : 40 ≤ avail_dyn)
    (hsize : fullFixedBytes max_v.toNat + 12 * del_cap.toNat + 4 * ext_cap.toNat +
      4 * scr_cap.toNat + avail_dyn ≤ avail) :
    let hd1 := ((hd0.set_delayed_cap del_cap).set_extend_cap ext_cap).set_scratch_cap scr_cap
    let hd2 := initArenasUpd hd1 hdr_addr max_v.toNat avail_dyn
    let hd3 := initHeaderUpd hd2 (BitVec.ofNat 64 mv) max_v fuel
    InitStateHdrOk hd3 hdr_addr avail cnf_ptr cnfBytes j rest fuel := by
  intro hd1 hd2 hd3
  have hap_bnd : fullInitAp avail_dyn ≤ 134217727 := Nat.min_le_right _ _
  have hrp_bnd : fullInitRp avail_dyn ≤ 22369622 := fullInitRp_le_bnd avail_dyn
  have hwp_bnd : fullInitWp avail_dyn ≤ 134217727 := Nat.min_le_right _ _
  have hwp_pos : 1 ≤ fullInitWp avail_dyn := wcap_pos_of_avail_dyn hadyn_ge
  have hdyn_sum := dyn_sum_le avail_dyn
  have hdb_eq : 2 * 134217727 < 2 * dimacsBound := by unfold dimacsBound; decide
  have hrp_eq : 2 * 22369622 < 2 * dimacsBound := by unfold dimacsBound; decide
  have hd3_d : hd3.d = d' := by
    dsimp only [hd3, hd2, hd1, initHeaderUpd, initArenasUpd, initPtrsUpd]
    simpa [FullHdr.set_delayed_cap, FullHdr.set_extend_cap, FullHdr.set_scratch_cap] using hd_eq
  have hd3_mv : hd3.d.mv = BitVec.ofNat 64 mv := by rw [hd3_d, hdmv]
  have hd3_nc : hd3.d.nc = BitVec.ofNat 64 nc := by rw [hd3_d, hdnc]
  have hd3_cur : hd3.d.cur = cnf_ptr + BitVec.ofNat 64 j := by rw [hd3_d, hdcur]
  have hd3_val : hd3.d.val = BitVec.ofNat 64 nc := by rw [hd3_d, hdval]
  have hmv_to : (BitVec.ofNat 64 mv).toNat = mv := bv64_ofNat_dim hmv_lt
  have hnc_to : (BitVec.ofNat 64 nc).toNat = nc := bv64_ofNat_dim hnc_lt
  have hd3_maxv : hd3.max_vars = max_v := rfl
  have hd3_bva : hd3.bva_cap = max_v - BitVec.ofNat 64 mv := rfl
  have hd3_del : hd3.delayed_cap = del_cap := by
    dsimp only [hd3, hd2, hd1, initHeaderUpd, initArenasUpd, initPtrsUpd,
      FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
  have hd3_ext : hd3.extend_cap = ext_cap := by
    dsimp only [hd3, hd2, hd1, initHeaderUpd, initArenasUpd, initPtrsUpd,
      FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
  have hd3_scr : hd3.scratch_cap = scr_cap := by
    dsimp only [hd3, hd2, hd1, initHeaderUpd, initArenasUpd, initPtrsUpd,
      FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
  have hap2_lt : 2 * fullInitAp avail_dyn < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hap_bnd) hdb_eq
  have hwp2_lt : 2 * fullInitWp avail_dyn < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hwp_bnd) hdb_eq
  have hrp2_lt : 2 * fullInitRp avail_dyn < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hrp_bnd) hrp_eq
  have hac_to : hd3.arena_cap.toNat = 2 * fullInitAp avail_dyn := bv64_ofNat_dim2 hap2_lt
  have hwc_to : hd3.wcap.toNat = 2 * fullInitWp avail_dyn := bv64_ofNat_dim2 hwp2_lt
  have hrc_to : hd3.red_cap.toNat = 2 * fullInitRp avail_dyn := bv64_ofNat_dim2 hrp2_lt
  have hbva_to : hd3.bva_cap.toNat = max_v.toNat - mv :=
    bv64_sub_ofNat_toNat hmax_ge
  have hec_shl : ext_cap <<< (2 : Nat) = BitVec.ofNat 64 (4 * ext_cap.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 4, BitVec.toNat_ofNat]
  have hdel_mul : del_cap * 12#64 = BitVec.ofNat 64 (12 * del_cap.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
    change (del_cap.toNat * 12) % 2 ^ 64 = (12 * del_cap.toNat) % 2 ^ 64
    rw [Nat.mul_comm]
  have hd3_wstk_eq : hd3.watch_stk = hd3.arena + BitVec.ofNat 64 (4 * hd3.arena_cap.toNat) := by
    rw [hac_to, ← Nat.mul_assoc]; rfl
  have hd3_del_eq : hd3.delayed = hd3.watch_stk + BitVec.ofNat 64 (4 * hd3.wcap.toNat) := by
    rw [hwc_to, ← Nat.mul_assoc]; rfl
  have hd3_red_eq : hd3.red_refs = hd3.delayed + BitVec.ofNat 64 (12 * hd3.delayed_cap.toNat) := by
    have h1d : hd1.delayed_cap = del_cap := by
      dsimp only [hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
    have h1pd : (initPtrsUpd hd1 hdr_addr max_v.toNat).delayed_cap = del_cap := by
      dsimp only [initPtrsUpd, hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap,
        FullHdr.set_delayed_cap]
    dsimp only [hd3, hd2, initHeaderUpd, initArenasUpd]
    rw [h1pd, h1d, hdel_mul]
  have hd3_ext_eq : hd3.extend_stk = hd3.red_refs + BitVec.ofNat 64 (4 * hd3.red_cap.toNat) := by
    rw [hrc_to, ← Nat.mul_assoc]; rfl
  have hd3_scr_eq : hd3.scratch_buf =
      hd3.extend_stk + BitVec.ofNat 64 (4 * hd3.extend_cap.toNat) := by
    have he1 : (initPtrsUpd hd1 hdr_addr max_v.toNat).extend_cap = ext_cap := by
      dsimp only [initPtrsUpd, hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap,
        FullHdr.set_delayed_cap]
    have he2 : hd1.extend_cap = ext_cap := by
      dsimp only [hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
    dsimp only [hd3, hd2, initHeaderUpd, initArenasUpd]
    rw [he1, he2, hec_shl]
  have hd3_ptrs_eq : initPtrsUpd hd3 hdr_addr hd3.max_vars.toNat = hd3 := by
    rw [hd3_maxv]
    dsimp only [initPtrsUpd, hd3, hd2, initHeaderUpd, initArenasUpd]
  have hd3_hdr_eq : initHeaderUpd hd3 hd3.d.mv hd3.max_vars fuel = hd3 := by
    rw [hd3_mv, hd3_maxv]
    dsimp only [hd3, initHeaderUpd]
  exact
    { mv_lt := by rw [hd3_mv, hmv_to]; exact hmv_lt
    , max_vars_eq := by
        rw [hd3_maxv, hd3_mv, hmv_to, hbva_to]; exact (Nat.add_sub_of_le hmax_ge).symm
    , max_vars_lt := by rw [hd3_maxv]; exact hmax_lt
    , nc_lt := by rw [hd3_nc, hnc_to]; exact hnc_lt
    , arena_cap_lt := by rw [hac_to]; exact hap2_lt
    , wcap_pos := by rw [hwc_to]; exact Nat.mul_pos (by decide) hwp_pos
    , wcap_lt := by rw [hwc_to]; exact hwp2_lt
    , delayed_cap_lt := by rw [hd3_del]; exact hdel_lt
    , red_cap_lt := by rw [hrc_to]; exact hrp2_lt
    , extend_cap_lt := by rw [hd3_ext]; exact hext_lt
    , scratch_cap_lt := by rw [hd3_scr]; exact hscr_lt
    , avail_ge := havail_ge
    , hp_fit := hhp_fit
    , hsize := by
        rw [hd3_maxv, hac_to, hwc_to, hd3_del, hrc_to, hd3_ext, hd3_scr]
        exact init_hsize_le hdyn_sum hsize
    , ptrs_eq := hd3_ptrs_eq
    , watch_stk_eq := hd3_wstk_eq
    , delayed_eq := hd3_del_eq
    , red_refs_eq := hd3_red_eq
    , extend_stk_eq := hd3_ext_eq
    , scratch_buf_eq := hd3_scr_eq
    , header_eq := hd3_hdr_eq
    , parse_ok := by rw [hd3_mv, hd3_nc, hmv_to, hnc_to]; exact hparse
    , j_le := hj
    , drop_eq := hdrop
    , d_cur_eq := hd3_cur
    , d_val_eq := by rw [hd3_val, hd3_nc] }

private theorem sep_st_split_init {B1 R : Mem 64 → Prop} {hdr_addr : BitVec 64} {avail : Nat}
    (h1152 : 1152 ≤ avail) (hfit : avail ≤ 2 ^ 64) {m : Mem 64}
    (hm : (B1 ⋆ region hdr_addr avail ⋆ R) m) :
    ∃ d : KissatDimacs,
      (B1 ⋆ Eq (d.At hdr_addr) ⋆
        (region (hdr_addr + 32#64) 1120 ⋆ region (hdr_addr + 1152#64) (avail - 1152) ⋆ R)) m := by
  have hm1 : (region hdr_addr avail ⋆ (B1 ⋆ R)) m := sep_ac hm
  have hm2 := sep_mono (fun _ hr => split_hdr_dimacs h1152 hfit hr) hm1
  rw [sep_ex_l] at hm2
  obtain ⟨d, hd⟩ := hm2
  exact ⟨d, sep_ac hd⟩

private theorem load_dimacs_mv {d : KissatDimacs} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (d.At p) ⋆ R) m) : loadVal m i64 p = some d.mv := by
  have hlen : d.toBytes.length = 32 := KissatDimacs.toBytes_length d
  have hpre := bytes_prefix p d.toBytes 8 (by rw [hlen]; decide) (by rw [hlen]; decide)
  rw [show List.take 8 d.toBytes = Int.toBytes 8 d.mv.toInt from KissatDimacs.slice_mv d] at hpre
  change (bytes p d.toBytes ⋆ R) m at hm
  rw [hpre, sep_assoc] at hm
  have hload := loadVal_toBytes_bits (n := 64) (a := p) (x := d.mv.toInt) (by decide) hm
  simpa [bv64_ofInt_toInt_eq] using hload

private theorem load_dimacs_nc {d : KissatDimacs} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (d.At p) ⋆ R) m) : loadVal m i64 (p + 8#64) = some d.nc := by
  have hlen : d.toBytes.length = 32 := KissatDimacs.toBytes_length d
  have hsl := bytes_slice p d.toBytes 8 8 (by rw [hlen]; decide) (by rw [hlen]; decide)
  rw [show List.take 8 (List.drop 8 d.toBytes) = Int.toBytes 8 d.nc.toInt from
    KissatDimacs.slice_nc d] at hsl
  change (bytes p d.toBytes ⋆ R) m at hm
  rw [hsl, sep_assoc] at hm
  have hload := loadVal_toBytes_bits (n := 64) (a := p + 8#64) (x := d.nc.toInt) (by decide) hm
  simpa [bv64_ofInt_toInt_eq] using hload

private theorem sep_st_dimacs_to_full_hdr {B1 R2 R : Mem 64 → Prop} {hdr_addr : BitVec 64}
    {d' : KissatDimacs} {m : Mem 64}
    (hm : (B1 ⋆ Eq (d'.At hdr_addr) ⋆ (region (hdr_addr + 32#64) 1120 ⋆ R2 ⋆ R)) m) :
    ∃ hd0 : FullHdr, hd0.d = d' ∧ (B1 ⋆ Eq (hd0.At hdr_addr) ⋆ (R2 ⋆ R)) m := by
  have hm1 : ((Eq (d'.At hdr_addr) ⋆ region (hdr_addr + 32#64) 1120) ⋆ (B1 ⋆ R2 ⋆ R)) m :=
    sep_ac hm
  have hm2 := sep_mono (fun _ hk => dimacs_region_to_fullHdr hk) hm1
  rw [sep_ex_l] at hm2
  obtain ⟨hd0, hhd⟩ := hm2
  rw [sep_pure_l] at hhd
  exact ⟨hd0, hhd.1, sep_ac hhd.2⟩

private theorem init_state_pack_arrs {hd3 : FullHdr} {hdr_addr : BitVec 64} {avail : Nat}
    {wstk' : List (BitVec 32)}
    {a : InitDynArrs hd3.max_vars.toNat hd3.arena_cap.toNat hd3.wcap.toNat
      hd3.delayed_cap.toNat hd3.red_cap.toNat hd3.extend_cap.toNat hd3.scratch_cap.toNat}
    (hwl : wstk'.length = hd3.wcap.toNat)
    {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((Eq (hd3.At hdr_addr) ⋆ initZeroedPart2Arrs hd3) ⋆
      (bytes cnf_ptr cnfBytes ⋆ initZeroedPart1Arrs hd3 wstk' ⋆
        initDynArrsMem hd3 a ⋆ initPad hd3 avail ⋆ R)) m) :
    ∃ a' : InitDynArrs hd3.max_vars.toNat hd3.arena_cap.toNat hd3.wcap.toNat
        hd3.delayed_cap.toNat hd3.red_cap.toNat hd3.extend_cap.toNat hd3.scratch_cap.toNat,
      (bytes cnf_ptr cnfBytes ⋆ Eq (hd3.At hdr_addr) ⋆
        initStateArrsMem hd3 avail a' ⋆ R) m := by
  let a' : InitDynArrs hd3.max_vars.toNat hd3.arena_cap.toNat hd3.wcap.toNat
      hd3.delayed_cap.toNat hd3.red_cap.toNat hd3.extend_cap.toNat hd3.scratch_cap.toNat :=
    { trl := a.trl, tpos := a.tpos, tmp := a.tmp, mclr := a.mclr, shrk := a.shrk
    , wsort := a.wsort, ws1 := a.ws1, ws2 := a.ws2, arena := a.arena, wstk := wstk'
    , del := a.del, red := a.red, ext := a.ext, sbuf := a.sbuf
    , ok := ⟨a.ok.1, a.ok.2.1, a.ok.2.2.1, a.ok.2.2.2.1, a.ok.2.2.2.2.1, a.ok.2.2.2.2.2.1,
        a.ok.2.2.2.2.2.2.1, a.ok.2.2.2.2.2.2.2.1, a.ok.2.2.2.2.2.2.2.2.1, hwl,
        a.ok.2.2.2.2.2.2.2.2.2.2.1, a.ok.2.2.2.2.2.2.2.2.2.2.2.1,
        a.ok.2.2.2.2.2.2.2.2.2.2.2.2.1, a.ok.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  refine ⟨a', ?_⟩
  have hdyneq : initDynArrsMem hd3 a = initDynArrsMem hd3 a' := rfl
  rw [hdyneq] at hm
  unfold initStateArrsMem
  exact sep_st_finish hm

/-! ## 4. Main WP Proof for `kissat_init_state_impl` -/

private theorem lt_add3_of_sub_lt {a b c d : Nat} (hb : b ≤ a) (h : a - b < c + d) :
    a < b + c + d := by
  have h1 := Nat.add_lt_add_left h b
  rwa [Nat.add_sub_of_le hb, ← Nat.add_assoc] at h1

private theorem add3_le_of_not_sub_lt {a b c d : Nat} (hb : b ≤ a) (h : ¬ a - b < c + d) :
    b + c + d ≤ a := by
  have h1 := Nat.add_le_add_left (Nat.le_of_not_lt h) b
  rwa [Nat.add_sub_of_le hb, ← Nat.add_assoc] at h1

private theorem dn_add40_le_of_not_lt {rem_mod rem dn nc : Nat}
    (hexp : rem_mod = rem) (hdn_u64 : dn + nc * 40 + 136 < 2 ^ 64)
    (hnc_lt : nc < dimacsBound)
    (hc : ¬ (rem_mod < (dn + nc % 2 ^ 64 * (40#64).toNat + (136#64).toNat) % 2 ^ 64)) :
    dn + 40 ≤ rem := by
  have hnc_mod : nc % 2 ^ 64 = nc :=
    Nat.mod_eq_of_lt (Nat.lt_trans hnc_lt (by unfold dimacsBound; decide))
  have h40 : (40#64).toNat = 40 := rfl
  have h136 : (136#64).toNat = 136 := rfl
  rw [hexp, hnc_mod, h40, h136, Nat.mod_eq_of_lt hdn_u64] at hc
  have hle : dn + (nc * 40 + 136) ≤ rem := by
    rw [← Nat.add_assoc]; exact Nat.le_of_not_lt hc
  have h40_le : 40 ≤ nc * 40 + 136 :=
    Nat.le_trans (by decide : 40 ≤ 136) (Nat.le_add_left 136 (nc * 40))
  exact Nat.le_trans (Nat.add_le_add_left h40_le dn) hle

private theorem init_state_zero_tables_wp (Γ : Env)
    (hZt1 : Γ.Has "kissat_zero_tables_part1" kissatZeroTables1Spec)
    (hZt2 : Γ.Has "kissat_zero_tables_part2" kissatZeroTables2Spec)
    {cnf_ptr hdr_addr avail fuel : Val i64}
    {cnfBytes rest : List UInt8} {R : Mem 64 → Prop} {j : Nat}
    {hd3 : FullHdr} {Q : Post [Ty.bool]} {X : XPost} {m3 : Mem 64}
    (hsOk : InitStateHdrOk hd3 hdr_addr avail.toNat cnf_ptr cnfBytes j rest fuel)
    (hm3 : (Eq (hd3.toBytes.At hdr_addr) ⋆
      (bytes cnf_ptr cnfBytes ⋆ region (hdr_addr + 1152#64) (avail.toNat - 1152) ⋆ R)) m3)
    (hOk : ∀ (hd : FullHdr)
        (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
          hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
        (j : Nat) (rest : List UInt8) (m' : Mem 64),
        InitStateHdrOk hd hdr_addr avail.toNat cnf_ptr cnfBytes j rest fuel →
        (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
          initStateArrsMem hd avail.toNat a ⋆ R) m' →
        Q (true, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part1"
        (Arg.var hdr_addr, PUnit.unit)
        fun _ =>
        Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part2"
          (Arg.var hdr_addr, PUnit.unit)
          fun _ =>
          Expr.ret (Arg.imm true, PUnit.unit)) m3 := by
  have hm3_un := sep_st_pull_reg (sep_st_unfocus_hdr hm3)
  obtain ⟨vals, wvals, lmrk, mrk, ph, ptgt, pbst, wbst,
    wvec, repr, tmk, trc, mstk, gu, ll, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec,
    sc_arr, sig_arr, dynArr,
    hv, hwv, hlm, hwvc, hrp, htm, htr, hms, hgu, hll, hmk, hph, hpt, hpb, hwb,
    hfl, hlv, hrs, hhp, hps, hqp, hqn, hqs, hft, hfd, hsc_l, hsg_l, hm_pre⟩ :=
    sep_mono (fun _ hr => full_avail_to_pre_arrays (initGeom_of_hdrOk hsOk) hr)
      hm3_un |> fun h => by
        simp only [sep_ex_l, sep_pure_l] at h
        exact h
  have hm_zt1 := sep_st_for_zt1 hm_pre
  rw [prePart1Arrs_eq] at hm_zt1
  have hmdepth_eq : hd3.min_depth.toNat = fullMinDepthOf hd3.max_vars.toNat := by
    have hpt_eq : hd3.min_depth = BitVec.ofNat 64 (fullMinDepthOf hd3.max_vars.toNat) :=
      congrArg FullHdr.min_depth hsOk.ptrs_eq.symm
    rw [hpt_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (fullMinDepthOf_le _) (by decide))]
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hZt1
  refine ⟨hd3, vals, wvals, lmrk, wvec, repr, tmk, trc, dynArr.wstk, mstk, gu, ll, _,
    hsOk.max_vars_lt, by rw [hmdepth_eq]; exact fullMinDepthOf_le _,
    hsOk.wcap_lt, hv, hwv, hlm, hwvc, hrp, htm, htr, dynArr.ok.2.2.2.2.2.2.2.2.2.1,
    by rw [hmdepth_eq]; exact hms, hgu, hll, sep_st_zt1_call hm_zt1, ?_⟩
  intro m4 _ hm4
  have hm4_z := sep_st_zt1_ret hm4
  rw [hmdepth_eq] at hm4_z
  let wstk1 := if 0 < hd3.wcap.toNat then dynArr.wstk.set 0 0#32 else dynArr.wstk
  change ((Eq (hd3.At hdr_addr) ⋆ initZeroedPart1Arrs hd3 wstk1) ⋆ _) m4 at hm4_z
  have hm4_zt2 := sep_st_for_zt2 hm4_z
  rw [prePart2Arrs_eq] at hm4_zt2
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hZt2
  refine ⟨hd3, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl,
    fdec, sc_arr, sig_arr, _, hsOk.max_vars_lt,
    hmk, hph, hpt, hpb, hwb, hfl, hlv, hrs, hhp, hps, hqp, hqn, hqs, hft, hfd,
    hsc_l, hsg_l, sep_st_zt2_call hm4_zt2, ?_⟩
  intro m5 hm5
  have hm5_z := sep_st_zt2_ret hm5
  change ((Eq (hd3.At hdr_addr) ⋆ initZeroedPart2Arrs hd3) ⋆ _) m5 at hm5_z
  have hwl' : wstk1.length = hd3.wcap.toNat := by
    dsimp only [wstk1]; split <;> simp [dynArr.ok.2.2.2.2.2.2.2.2.2.1]
  obtain ⟨a', hm_final⟩ := init_state_pack_arrs hwl' hm5_z
  exact hOk hd3 a' j rest m5 hsOk hm_final

private theorem init_state_post_arenas (Γ : Env)
    (hArenas : Γ.Has "kissat_init_arenas" kissatInitArenasSpec)
    (hInitHdr : Γ.Has "kissat_init_header" kissatInitHeaderSpec)
    (hZt1 : Γ.Has "kissat_zero_tables_part1" kissatZeroTables1Spec)
    (hZt2 : Γ.Has "kissat_zero_tables_part2" kissatZeroTables2Spec)
    {cnf_ptr hdr_addr avail fuel max_v dc ec sc dn : Val i64}
    {cnfBytes rest : List UInt8} {R : Mem 64 → Prop} {mv nc j : Nat}
    {hd0 : FullHdr} {Q : Post [Ty.bool]} {X : XPost} {m2 : Mem 64}
    (hd_eq : hd0.d =
      { mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc
      , cur := cnf_ptr + BitVec.ofNat 64 j, val := BitVec.ofNat 64 nc })
    (hmv_lt : mv < dimacsBound) (hnc_lt : nc < dimacsBound)
    (hparse : parseHeader cnfBytes = some (mv, nc, rest))
    (hj : j ≤ cnfBytes.length) (hdrop : List.drop j cnfBytes = rest)
    (h1152 : 1152 ≤ avail.toNat) (hfit : hdr_addr.toNat + avail.toNat < 2 ^ 64)
    (hmax_ge : mv ≤ max_v.toNat) (hmax_lt : max_v.toNat < 2 * dimacsBound)
    (hdc_lt : dc.toNat < dimacsBound) (hec_lt : ec.toNat < dimacsBound)
    (hsc_lt : sc.toNat < dimacsBound)
    (hsz_max : fullFixedBytes max_v.toNat + nc * 40 + 136 ≤ avail.toNat)
    (hdn_eq : dn.toNat = 12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat)
    (hdn_le : dn.toNat + 40 ≤ avail.toNat - fullFixedBytes max_v.toNat)
    (hm : (Eq ((((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc).toBytes.At
        hdr_addr) ⋆
      (bytes cnf_ptr cnfBytes ⋆ (region (hdr_addr + 1152#64) (avail.toNat - 1152) ⋆ R))) m2)
    (hOk : ∀ (hd : FullHdr)
        (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
          hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
        (j : Nat) (rest : List UInt8) (m' : Mem 64),
        InitStateHdrOk hd hdr_addr avail.toNat cnf_ptr cnfBytes j rest fuel →
        (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
          initStateArrsMem hd avail.toNat a ⋆ R) m' →
        Q (true, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_arenas"
        (Arg.var hdr_addr, Arg.var hdr_addr, Arg.var max_v,
          Arg.var (avail - BitVec.ofNat 64 (fullFixedBytes max_v.toNat) - dn),
          PUnit.unit)
        fun _ =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_header"
          (Arg.var hdr_addr, Arg.var (BitVec.ofNat 64 mv), Arg.var max_v, Arg.var fuel, PUnit.unit)
          fun _ =>
          Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part1"
            (Arg.var hdr_addr, PUnit.unit)
            fun _ =>
            Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part2"
              (Arg.var hdr_addr, PUnit.unit)
              fun _ =>
              Expr.ret (Arg.imm true, PUnit.unit)) m2 := by
  have hm' : (Eq ((((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc).At hdr_addr) ⋆
      (bytes cnf_ptr cnfBytes ⋆
        region (hdr_addr + 1152#64) (avail.toNat - 1152) ⋆ R)) m2 := sep_ac hm
  have hfx_le : fullFixedBytes max_v.toNat ≤ avail.toNat :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hsz_max)
  have hadyn_to : (avail - BitVec.ofNat 64 (fullFixedBytes max_v.toNat) - dn).toNat =
      avail.toNat - fullFixedBytes max_v.toNat - dn.toNat :=
    adyn_bv_toNat hfx_le (Nat.le_trans (Nat.le_add_right _ _) hdn_le)
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hArenas
  refine ⟨_, _, hmax_lt, hdc_lt, hec_lt, hm', ?_⟩
  intro m1 hm1
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hInitHdr
  refine ⟨_, _, hm1, ?_⟩
  intro m3 hm3
  have hadyn_40 : 40 ≤ (avail - BitVec.ofNat 64 (fullFixedBytes max_v.toNat) - dn).toNat := by
    rw [hadyn_to]; exact Nat.le_sub_of_add_le' hdn_le
  have hsz_ok : fullFixedBytes max_v.toNat + 12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat +
      (avail - BitVec.ofNat 64 (fullFixedBytes max_v.toNat) - dn).toNat ≤ avail.toNat := by
    rw [hadyn_to, Nat.add_assoc (fullFixedBytes max_v.toNat),
      Nat.add_assoc (fullFixedBytes max_v.toNat), ← hdn_eq]
    have hdn_le' : dn.toNat ≤ avail.toNat - fullFixedBytes max_v.toNat :=
      Nat.le_trans (Nat.le_add_right _ _) hdn_le
    rw [Nat.add_assoc, Nat.add_sub_of_le hdn_le', Nat.add_sub_of_le hfx_le]
    exact Nat.le_refl _
  have hsOk := initArenas_initHeader_hdrOk (fuel := fuel) hd_eq hmv_lt hnc_lt
    rfl rfl rfl rfl hparse hj hdrop h1152 hfit
    hmax_ge hmax_lt hdc_lt hec_lt hsc_lt hadyn_40 hsz_ok
  exact init_state_zero_tables_wp Γ hZt1 hZt2 hsOk hm3 hOk

/-- Generic WP soundness proof for `kissat_init_state_impl` parameterized over the post-arenas
call sequence (`kissat_init_arenas` → `kissat_init_header` → `kissat_zero_tables_part1..2`). -/
public theorem kissat_init_state_impl_wp_gen (Γ : Env)
    (hHdr : Γ.Has "kissat_parse_header" kissatParseHeaderSpec)
    (hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec)
    (hMaxV : Γ.Has "kissat_calc_max_vars" kissatCalcMaxVarsSpec)
    (hExt : Γ.Has "kissat_calc_extend_cap" kissatCalcExtendCapSpec)
    (hScr : Γ.Has "kissat_calc_scratch_cap" kissatCalcScratchCapSpec)
    {cnf_ptr cend hdr_addr avail fuel : BitVec 64}
    {cnfBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hcend : cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (_hfit : hdr_addr.toNat + avail.toNat < 2 ^ 64)
    (h1152 : 1152 ≤ avail.toNat)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ R) m)
    (hFail : ∀ m', (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ R) m' →
      (∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
        initAvailInsufficient avail.toNat mv nc) →
      Q (false, ()) m')
    (hPost : ∀ {max_v dc ec sc dn : BitVec 64} {mv nc j : Nat} {rest : List UInt8}
        {hd0 : FullHdr} {m2 : Mem 64},
      hd0.d = ⟨BitVec.ofNat 64 mv, BitVec.ofNat 64 nc,
        cnf_ptr + BitVec.ofNat 64 j, BitVec.ofNat 64 nc⟩ →
      mv < dimacsBound → nc < dimacsBound →
      parseHeader cnfBytes = some (mv, nc, rest) →
      j ≤ cnfBytes.length → cnfBytes.drop j = rest →
      mv ≤ max_v.toNat → max_v.toNat < 2 * dimacsBound →
      dc.toNat < dimacsBound → ec.toNat < dimacsBound → sc.toNat < dimacsBound →
      fullFixedBytes max_v.toNat + nc * 40 + 136 ≤ avail.toNat →
      dn.toNat = 12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat →
      dn.toNat + 40 ≤ avail.toNat - fullFixedBytes max_v.toNat →
      (Eq ((((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc).toBytes.At hdr_addr) ⋆
        (bytes cnf_ptr cnfBytes ⋆ (region (hdr_addr + 1152#64) (avail.toNat - 1152) ⋆ R))) m2 →
      wp Γ Q X
        (Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_arenas"
          (Arg.var hdr_addr, Arg.var hdr_addr, Arg.var max_v,
            Arg.var (avail - BitVec.ofNat 64 (fullFixedBytes max_v.toNat) - dn),
            PUnit.unit)
          fun _ =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_header"
            (Arg.var hdr_addr, Arg.var (BitVec.ofNat 64 mv),
              Arg.var max_v, Arg.var fuel, PUnit.unit)
            fun _ =>
            Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part1"
              (Arg.var hdr_addr, PUnit.unit)
              fun _ =>
              Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part2"
                (Arg.var hdr_addr, PUnit.unit)
                fun _ =>
                Expr.ret (Arg.imm true, PUnit.unit)) m2) :
    Func.wp Γ kissat_init_state_impl_body (cnf_ptr, cend, hdr_addr, avail, fuel, ()) m Q X := by
  unfold Func.wp kissat_init_state_impl_body
  have hav64 : avail.toNat ≤ 2 ^ 64 := Nat.le_of_lt avail.isLt
  obtain ⟨d0, hm0⟩ := sep_st_split_init h1152 hav64 hm
  c0_hstraight
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hHdr
  refine ⟨d0, cnfBytes,
    (region (hdr_addr + 32#64) 1120 ⋆ region (hdr_addr + 1152#64) (avail.toNat - 1152) ⋆ R),
    hcend, hcfit, hm0, ?_⟩
  cases hparse : parseHeader cnfBytes with
  | none =>
    intro d' m' hm'
    c0_hsteps_nogrp
    · cases hc
    · exact hFail m' (dimacs_tail_to_region h1152 hav64 d' hm') (fun mv nc rest hp => by
        rw [hparse] at hp; cases hp)
  | some val =>
    rcases val with ⟨mv, nc, rest⟩
    intro j m' hmv_lt hnc_lt hj hdrop hm'
    c0_hsteps_nogrp
    · clear hc
      have hmv_bv : (BitVec.ofNat 64 mv).toNat = mv := bv64_ofNat_dim hmv_lt
      have hnc_bv : (BitVec.ofNat 64 nc).toNat = nc := bv64_ofNat_dim hnc_lt
      have hm'_f := sep_st_focus_hdr hm'
      have hld_mv : loadVal m' i64 hdr_addr = some (BitVec.ofNat 64 mv) := by
        simpa using load_dimacs_mv hm'_f
      have hld_nc : loadVal m' i64 (hdr_addr + 8#64) = some (BitVec.ofNat 64 nc) := by
        simpa using load_dimacs_nc hm'_f
      refine ⟨BitVec.ofNat 64 mv, hld_mv, ?_⟩
      c0_hstraight
      refine ⟨BitVec.ofNat 64 nc, hld_nc, ?_⟩
      c0_hstraight
      have hmv_lt2 : mv < 2 * dimacsBound :=
        Nat.lt_trans hmv_lt (by unfold dimacsBound; decide)
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hFixed
      refine ⟨by rw [hmv_bv]; exact hmv_lt2, ?_⟩
      have hf0_lt : fullFixedBytes mv < 2 ^ 64 :=
        Nat.lt_trans (fullFixedBytes_lt hmv_lt2) (by decide)
      have hf0_bv : (BitVec.ofNat 64 (fullFixedBytes mv)).toNat = fullFixedBytes mv :=
        bv64_ofNat_u64 hf0_lt
      have hmv_mod : mv % 2 ^ 64 = mv :=
        Nat.mod_eq_of_lt (Nat.lt_trans hmv_lt (by unfold dimacsBound; decide))
      have hnc_mod : nc % 2 ^ 64 = nc :=
        Nat.mod_eq_of_lt (Nat.lt_trans hnc_lt (by unfold dimacsBound; decide))
      have hnc_u64 : nc * 40 + 136 < 2 ^ 64 := by
        have h := dn_add_nc_lt_u64 (dn := 0) (Nat.zero_le _) hnc_lt
        rwa [Nat.zero_add] at h
      c0_hsteps_nogrp
      · exact hFail m' (dimacs_tail_to_region h1152 hav64 _ (sep_st_unfocus_hdr hm'_f))
          (fun mv' nc' rest' hp => by
            rw [hparse] at hp; rcases Option.some.inj hp with ⟨rfl, rfl, rfl⟩
            exact Or.inl (by
              have h := hc
              rw [hmv_mod, Nat.mod_eq_of_lt hf0_lt] at h
              exact Nat.lt_of_lt_of_le h
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      · exact hFail m' (dimacs_tail_to_region h1152 hav64 _ (sep_st_unfocus_hdr hm'_f))
          (fun mv' nc' rest' hp => by
            rw [hparse] at hp; rcases Option.some.inj hp with ⟨rfl, rfl, rfl⟩
            exact Or.inl (by
              have hle : fullFixedBytes mv ≤ avail.toNat := by
                have h0 := ‹¬ avail.toNat < fullFixedBytes (mv % 2 ^ 64) % 2 ^ 64›
                rw [hmv_mod, Nat.mod_eq_of_lt hf0_lt] at h0
                exact Nat.le_of_not_lt h0
              have hexp : (2 ^ 64 - fullFixedBytes mv % 2 ^ 64 + avail.toNat) % 2 ^ 64 =
                  avail.toNat - fullFixedBytes mv := by
                erw [(BitVec.toNat_sub avail (BitVec.ofNat 64 (fullFixedBytes mv))).symm]
                exact bv64_sub_ofNat_toNat hle
              have h := hc
              rw [hmv_mod, hexp, hnc_mod, show (40 : BitVec 64).toNat = 40 from rfl,
                show (136 : BitVec 64).toNat = 136 from rfl, Nat.mod_eq_of_lt hnc_u64] at h
              exact lt_add3_of_sub_lt hle h))
      · have hge_tot : fullFixedBytes mv + nc * 40 + 136 ≤ avail.toNat := by
          have hle : fullFixedBytes mv ≤ avail.toNat := by
            have h0 := ‹¬ avail.toNat < fullFixedBytes (mv % 2 ^ 64) % 2 ^ 64›
            rw [hmv_mod, Nat.mod_eq_of_lt hf0_lt] at h0
            exact Nat.le_of_not_lt h0
          have hexp : (2 ^ 64 - fullFixedBytes mv % 2 ^ 64 + avail.toNat) % 2 ^ 64 =
              avail.toNat - fullFixedBytes mv := by
            erw [(BitVec.toNat_sub avail (BitVec.ofNat 64 (fullFixedBytes mv))).symm]
            exact bv64_sub_ofNat_toNat hle
          have h := hc
          rw [hmv_mod, hexp, hnc_mod, show (40 : BitVec 64).toNat = 40 from rfl,
            show (136 : BitVec 64).toNat = 136 from rfl, Nat.mod_eq_of_lt hnc_u64] at h
          exact add3_le_of_not_sub_lt hle h
        apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
        refine ⟨by rw [hmv_bv]; exact hmv_lt, by rw [hnc_bv]; exact hnc_lt,
          by rw [hmv_bv]; exact hf0_bv, by rw [hmv_bv, hnc_bv, hf0_bv]; exact hge_tot, ?_⟩
        intro max_v hmax_ge' hmax_lt hmax_sz
        rw [hmv_bv] at hmax_ge'
        rw [hnc_bv] at hmax_sz
        apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hFixed
        refine ⟨hmax_lt, ?_⟩
        have hfx_le : fullFixedBytes max_v.toNat ≤ avail.toNat :=
          Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hmax_sz)
        let rem : BitVec 64 := avail - BitVec.ofNat 64 (fullFixedBytes max_v.toNat)
        have hrem_to : rem.toNat = avail.toNat - fullFixedBytes max_v.toNat :=
          bv64_sub_ofNat_toNat hfx_le
        have hrem_exp :
            (2 ^ 64 - fullFixedBytes max_v.toNat % 2 ^ 64 + avail.toNat) % 2 ^ 64 = rem.toNat :=
          (BitVec.toNat_sub avail (BitVec.ofNat 64 (fullFixedBytes max_v.toNat))).symm
        have hnc_rem : nc * 40 + 136 ≤ rem.toNat := by
          rw [hrem_to]; exact Nat.le_sub_of_add_le' hmax_sz
        obtain ⟨hd0, hd_eq, hm_hd⟩ :=
          sep_st_dimacs_to_full_hdr (sep_st_unfocus_hdr hm'_f)
        c0_hsteps_nogrp
        refine wp_join_group (ts := [i64]) (fun (dc, ()) md =>
            md = m' ∧ (dc = 4096#64 ∨ dc = 8#64) ∧
            (dc = 4096#64 → 524288 ≤ rem.toNat) ∧ (dc = 8#64 → rem.toNat < 524288))
          ?_ ?_
        · rintro _ ⟨dc, ⟨⟩⟩ md ⟨hm_dc, hdc_or, hdc1, hdc2⟩
          rw [hm_dc]
          rw [Blocks.get_here]; dsimp only
          have hdc_lt : dc.toNat < dimacsBound := by
            rcases hdc_or with rfl | rfl <;> unfold dimacsBound <;> decide
          have hdb_eq : (dc * 12#64).toNat = 12 * dc.toNat := mul12_bv_toNat hdc_lt
          have hdb_le : 12 * dc.toNat + 40 ≤ rem.toNat := by
            rcases hdc_or with rfl | rfl
            · exact Nat.le_trans (by decide) (hdc1 rfl)
            · exact Nat.le_trans (Nat.le_add_left 136 (nc * 40)) hnc_rem
          c0_hsteps_nogrp
          apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hExt
          refine fun ext_cap hec_bnd _ hec_sz => ?_
          have hec_lt : ext_cap.toNat < dimacsBound :=
            Nat.lt_of_le_of_lt hec_bnd (by unfold dimacsBound; decide)
          c0_hsteps_nogrp
          apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hScr
          refine fun scr_cap hsc_bnd _ hsc_sz => ?_
          have hsc_lt : scr_cap.toNat < dimacsBound :=
            Nat.lt_of_le_of_lt hsc_bnd (by unfold dimacsBound; decide)
          c0_hsteps_nogrp
          refine wp_join_group (ts := [i64, i64, i64])
            (fun (ec, sc, dn, ()) md =>
              md = m' ∧ ec.toNat < dimacsBound ∧ sc.toNat < dimacsBound ∧
              dn.toNat = 12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat ∧
              dn.toNat + 40 ≤ rem.toNat) ?_ ?_
          · rintro _ ⟨ec, sc, dn, ⟨⟩⟩ md ⟨hm_dc, hec', hsc', hdn_eq, hdn_le⟩
            rw [hm_dc]
            rw [Blocks.get_here]; dsimp only
            have hm_focus := sep_st_focus_hdr hm_hd
            clear hm_hd hm'_f hm' hm0 hm
            have hdn_le' : dn.toNat + 40 ≤ avail.toNat - fullFixedBytes max_v.toNat := by
              rwa [← hrem_to]
            have hpost_app := fun (m2 : Mem 64) hm2 =>
              hPost (m2 := m2) hd_eq hmv_lt hnc_lt hparse hj hdrop hmax_ge' hmax_lt
                hdc_lt hec' hsc' hmax_sz hdn_eq hdn_le' hm2
            clear hPost hFail hHdr hFixed hMaxV hExt hScr
            sym =>
              fsteps_nogrp
              ftactic =>
                first | assumption | exact hpost_app _ ‹_›
          · intro J_out hJ_out
            have hdyn_nat : ((dc * 12#64 + ext_cap <<< 2) + scr_cap <<< 2).toNat =
                12 * dc.toNat + 4 * ext_cap.toNat + 4 * scr_cap.toNat :=
              dyn_bytes_bv_toNat hdc_lt hec_lt hsc_lt
            c0_hsteps_nogrp
            · rename_i hlt_rem
              refine wp_join_group (ts := [i64, i64])
                (fun (sc', dn', ()) md =>
                  md = m' ∧ sc'.toNat < dimacsBound ∧
                  dn'.toNat = 12 * dc.toNat + 4 * ext_cap.toNat + 4 * sc'.toNat ∧
                  dn'.toNat ≤ initMaxDynBytes rem.toNat) ?_ ?_
              · rintro _ ⟨sc', dn', ⟨⟩⟩ md ⟨hm_dc2, hsc', hdn', hdn_max⟩
                rw [hm_dc2]
                rw [Blocks.get_here]; dsimp only
                c0_hsteps_nogrp
                refine wp_join_group (ts := [i64, i64, i64])
                  (fun (ec, sc, dn, ()) md =>
                    md = m' ∧ ec.toNat < dimacsBound ∧ sc.toNat < dimacsBound ∧
                    dn.toNat = 12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat ∧
                    dn.toNat + 40 ≤ rem.toNat) ?_ ?_
                · rintro _ ⟨ec2, sc2, dn2, ⟨⟩⟩ md hinv2
                  rcases hinv2 with ⟨hm_dc3, hrest⟩
                  rw [hm_dc3]
                  rw [Blocks.get_here]; dsimp only
                  c0_hsteps_nogrp
                  exact hJ_out (ec2, sc2, dn2, PUnit.unit) m' ⟨rfl, hrest⟩
                · intro J_in hJ_in
                  c0_hsteps_nogrp
                  · rename_i hlt_rem2
                    have hrem_ge := hc
                    exact init_state_oom_ret_wp h1152 hav64 hm_hd fun m_f hm_f =>
                      hFail m_f hm_f fun mv' nc' rest' hp => by
                        rw [hparse] at hp
                        rcases Option.some.inj hp with ⟨rfl, rfl, rfl⟩
                        rw [hrem_exp] at hlt_rem2 hrem_ge
                        have hnc_mod : nc % 2 ^ 64 = nc :=
                          Nat.mod_eq_of_lt (Nat.lt_trans hnc_lt (by unfold dimacsBound; decide))
                        have hdn_lt_u64 : dn'.toNat + nc * 40 + 136 < 2 ^ 64 :=
                          dn_add_nc_lt_u64 (dn_bound_20dim hdc_lt hec_lt hsc' hdn') hnc_lt
                        rw [hnc_mod] at hlt_rem2
                        have hrem_lt_dn : rem.toNat < dn'.toNat + nc * 40 + 136 := by
                          have h40 : BitVec.toNat (40 : BitVec 64) = 40 := rfl
                          have h136 : BitVec.toNat (136 : BitVec 64) = 136 := rfl
                          rw [h40, h136, Nat.mod_eq_of_lt hdn_lt_u64] at hlt_rem2
                          exact hlt_rem2
                        have h8192 : BitVec.toNat (8192 : BitVec 64) = 8192 := rfl
                        rw [h8192] at hrem_ge
                        exact Or.inr ⟨max_v.toNat, hmax_ge', hmax_sz, by
                          dsimp only; rw [← hrem_to]
                          exact ⟨hrem_ge, Nat.lt_of_lt_of_le hrem_lt_dn
                            (Nat.add_le_add_right (Nat.add_le_add_right hdn_max _) _)⟩⟩
                  · exact hJ_in (0#64, 0#64, dc * 12#64, PUnit.unit) m'
                      ⟨rfl, by unfold dimacsBound; decide, by unfold dimacsBound; decide,
                       by simp [hdb_eq], by rwa [hdb_eq]⟩
                  · have hdn_lt_u64 :=
                      dn_add_nc_lt_u64 (dn_bound_20dim hdc_lt hec_lt hsc' hdn') hnc_lt
                    exact hJ_in (ext_cap, sc', dn', PUnit.unit) m'
                      ⟨rfl, hec_lt, hsc', hdn',
                        dn_add40_le_of_not_lt hrem_exp hdn_lt_u64 hnc_lt hc⟩
              · intro J_mid hJ_mid
                have hdel_le : 12 * dc.toNat =
                    if 524288 ≤ rem.toNat then 49152 else 96 := by
                  rcases hdc_or with rfl | rfl
                  · have := hdc1 rfl; simp [this]
                  · have := hdc2 rfl; simp [Nat.not_le.mpr this]
                have hec_min : 4 * ext_cap.toNat ≤ min (rem.toNat / 8) 16777216 :=
                  Nat.le_min.mpr ⟨hec_sz,
                    show 4 * ext_cap.toNat ≤ 4 * 4194304 from Nat.mul_le_mul_left 4 hec_bnd⟩
                have hsc_sz' : 4 * scr_cap.toNat ≤ rem.toNat / 4 := hsc_sz
                c0_hsteps_nogrp
                · have h8m_lt : (8388608#64 : BitVec 64).toNat < dimacsBound := by
                    unfold dimacsBound; decide
                  have hdn8 : ((dc * 12#64 + ext_cap <<< 2) + (8388608#64 <<< 2)).toNat =
                      12 * dc.toNat + 4 * ext_cap.toNat + 4 * 8388608 :=
                    dyn_bytes_bv_toNat hdc_lt hec_lt h8m_lt
                  have hdn8_max :
                      ((dc * 12#64 + ext_cap <<< 2) + (8388608#64 <<< 2)).toNat ≤
                        initMaxDynBytes rem.toNat := by
                    rw [hdn8]
                    exact dyn_le_initMaxDynBytes hdel_le hec_min
                      (Nat.le_min.mpr ⟨Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_lt hc))
                        hsc_sz', by decide⟩)
                  exact hJ_mid (8388608#64,
                    (dc * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2, PUnit.unit)
                    m' ⟨rfl, h8m_lt, hdn8, hdn8_max⟩
                · have hdn_max :
                      ((dc * 12#64 + ext_cap <<< 2) + scr_cap <<< 2).toNat ≤
                        initMaxDynBytes rem.toNat := by
                    rw [hdyn_nat]
                    exact dyn_le_initMaxDynBytes hdel_le hec_min
                      (Nat.le_min.mpr ⟨hsc_sz',
                        show 4 * scr_cap.toNat ≤ 4 * 8388608 from
                          Nat.mul_le_mul_left 4 (Nat.le_of_not_lt hc)⟩)
                  exact hJ_mid (scr_cap, (dc * 12#64 + ext_cap <<< 2) + scr_cap <<< 2, PUnit.unit)
                    m' ⟨rfl, hsc_lt, hdyn_nat, hdn_max⟩
            · have hdn_lt_u64 :=
                dn_add_nc_lt_u64 (dn_bound_20dim hdc_lt hec_lt hsc_lt hdyn_nat) hnc_lt
              have hc' : ¬ (2 ^ 64 - fullFixedBytes max_v.toNat % 2 ^ 64 + avail.toNat) % 2 ^ 64 <
                  (dc.toNat * 12 + (ext_cap <<< 2).toNat + (scr_cap <<< 2).toNat +
                    nc % 2 ^ 64 * (40#64).toNat + (136#64).toNat) % 2 ^ 64 := hc
              rw [Nat.mul_comm dc.toNat 12, shl2_bv_toNat hec_lt,
                shl2_bv_toNat hsc_lt, ← hdyn_nat] at hc'
              exact hJ_out (ext_cap, scr_cap,
                (dc * 12#64 + ext_cap <<< 2) + scr_cap <<< 2, PUnit.unit)
                m' ⟨rfl, hec_lt, hsc_lt, hdyn_nat,
                  dn_add40_le_of_not_lt hrem_exp hdn_lt_u64 hnc_lt hc'⟩
        · intro J_dc hJ_dc
          c0_hsteps_nogrp
          · exact hJ_dc (4096#64, PUnit.unit) m'
              ⟨rfl, Or.inl rfl,
                (fun _ => by
                  have h := hc
                  rw [hrem_exp] at h
                  first | exact h | exact Nat.le_of_not_lt h),
                (fun h => by cases h)⟩
          · exact hJ_dc (8#64, PUnit.unit) m'
              ⟨rfl, Or.inr rfl, (fun h => by cases h),
                (fun _ => by
                  have h := hc
                  rw [hrem_exp] at h
                  first | exact h | exact Nat.lt_of_not_le h)⟩
    · cases hc

/-- WP soundness proof for `kissat_init_state_impl`. -/
public theorem kissat_init_state_impl_wp (Γ : Env)
    (hHdr : Γ.Has "kissat_parse_header" kissatParseHeaderSpec)
    (hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec)
    (hMaxV : Γ.Has "kissat_calc_max_vars" kissatCalcMaxVarsSpec)
    (hExt : Γ.Has "kissat_calc_extend_cap" kissatCalcExtendCapSpec)
    (hScr : Γ.Has "kissat_calc_scratch_cap" kissatCalcScratchCapSpec)
    (hArenas : Γ.Has "kissat_init_arenas" kissatInitArenasSpec)
    (hInitHdr : Γ.Has "kissat_init_header" kissatInitHeaderSpec)
    (hZt1 : Γ.Has "kissat_zero_tables_part1" kissatZeroTables1Spec)
    (hZt2 : Γ.Has "kissat_zero_tables_part2" kissatZeroTables2Spec) :
    ∀ a m Q X, kissatInitStateImplSpec a m Q X →
      Func.wp Γ kissat_init_state_impl_body a m Q X := by
  rintro ⟨cnf_ptr, cend, hdr_addr, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hcfit, hfit, h1152, hm, hFail, hOk⟩
  exact kissat_init_state_impl_wp_gen Γ hHdr hFixed hMaxV hExt hScr hcend hcfit hfit h1152 hm hFail
    fun hd_eq hmv_lt hnc_lt hparse hj hdrop hmax_ge hmax_lt hdc_lt hec_lt hsc_lt hsz_max hdn_eq
        hdn_le hm2 =>
      init_state_post_arenas Γ hArenas hInitHdr hZt1 hZt2 hd_eq hmv_lt hnc_lt hparse hj hdrop h1152
        hfit hmax_ge hmax_lt hdc_lt hec_lt hsc_lt hsz_max hdn_eq hdn_le hm2 hOk

end LeanQbe.T.Examples.Kissat.Proofs.Internal