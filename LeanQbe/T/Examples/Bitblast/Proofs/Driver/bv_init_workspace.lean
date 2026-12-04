/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_init_workspace
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_count_atoms
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_init
public import LeanQbe.T.Examples.Bitblast.Src.Driver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `bv_init_workspace` (`Proofs.Driver.bv_init_workspace`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_init_workspace` against `bvInitWorkspaceSpec`,
including `bvInitFitsCond` sufficiency, `ht_slots` budget loop, region partitioning into
`bvBlastMem`, `atom_base` prefix-sum initialization, and `bv_aig_init` handoff into
`BlastEvalInv ... 0`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Driver
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

attribute [local framecalc] bvHdrMem_eq_bytes

/-! ## 1. Local Memory Access Helpers (`array i32`) -/

private theorem init_bv32_shl2_add_eq (base : BitVec 64) (idx : BitVec 32) :
    base + (idx.setWidth 64 <<< (2 : Nat)) = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hi32 := idx.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx.toNat * 2 ^ 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * idx.toNat < 2 ^ 64)]
  omega

@[local c0_store] private theorem init_store_array32_shl2 {base : BitVec 64} {idx : BitVec 32}
    {sh : Nat} {xs : List (BitVec 32)} (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hsh : sh = 2) (hi : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m) :
    storeOk m i32 (base + (idx.setWidth 64 <<< sh)) ∧
      (array (t := i32) base (xs.set idx.toNat v) ⋆ R)
        (storeMem m i32 (base + (idx.setWidth 64 <<< sh)) v) := by
  subst hsh; rw [init_bv32_shl2_add_eq]
  exact store_array (t := i32) v (by decide) hi hm

/-! ## 2. Pure BitVec / Alignment / `region` Workspace Partition Helpers -/

private theorem spec_align8_ge (n : Nat) : n ≤ Spec.align8 n := by
  unfold Spec.align8; omega

private theorem bv64_align8_u32 (x : Nat) (hx : x < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 x) <<< 2 + 7#64 &&& ~~~7#64).toNat =
      Spec.align8 (4 * x) := by
  let w : BitVec 64 := BitVec.setWidth 64 (BitVec.ofNat 32 x) <<< 2 + 7#64
  have hw_and : w &&& ~~~7#64 = (w >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hm : (~~~7#64 : BitVec 64).getLsbD i = decide (3 ≤ i) := by revert i; decide
    rw [hm]
    by_cases h3 : i < 3
    · simp [h3, show ¬ 3 ≤ i by omega]
    · simp [show 3 ≤ i by omega, hi, h3]
  have hw_nat : w.toNat = 4 * x + 7 := by
    dsimp only [w]
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, show (7#64 : BitVec 64).toNat = 7 from rfl,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x * 2 ^ 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x * 4 + 7 < 2 ^ 64)]
    omega
  rw [hw_and, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 from rfl, hw_nat,
    Nat.mod_eq_of_lt (by omega : (4 * x + 7) / 8 * 8 < 2 ^ 64)]
  unfold Spec.align8; omega

private theorem bv64_align8_raw (x : Nat) (hx : x < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 x) <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
      ~~~(7 : BitVec 64)).toNat = Spec.align8 (4 * x) :=
  bv64_align8_u32 x hx

private theorem align8_lt_of_u32 (x : Nat) (hx : x < 2 ^ 32) :
    Spec.align8 (4 * x) < 2 ^ 35 := by
  unfold Spec.align8; omega

private theorem bv64_pow2_mask_lt {s : Nat} (hs_pow : ∃ p, s = 2 ^ p) (hs_pos : 0 < s)
    (hs_le : s ≤ 2 ^ 30) (x : BitVec 32) :
    (x &&& BitVec.ofNat 32 (s - 1)).toNat < s := by
  obtain ⟨p, rfl⟩ := hs_pow
  have hp_lt : 2 ^ p - 1 < 2 ^ 32 := by omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_lt,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ hs_pos

private theorem bv_init_fixed_raw (nv nn : Nat) (hnv : nv < 2 ^ 32) (hnn : nn < 2 ^ 32) :
    (BitVec.toNat (128 : BitVec 64) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< OfNat.ofNat 2 + 7 &&& ~~~7).toNat +
      (BitVec.setWidth 64 (BitVec.ofNat 32 nn) <<< OfNat.ofNat 2 + 7 &&& ~~~7).toNat) %
      2 ^ 64 = 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) := by
  have ha := align8_lt_of_u32 nv hnv
  have hs := align8_lt_of_u32 nn hnn
  rw [show BitVec.toNat (128 : BitVec 64) = 128 from rfl,
    bv64_align8_raw nv hnv, bv64_align8_raw nn hnn,
    Nat.mod_eq_of_lt (by omega : 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) < 2 ^ 64)]

private theorem bv_init_so_eq (wb : BitVec 64) (nv nn av : Nat)
    (hnv : nv < 2 ^ 32) (hnn : nn < 2 ^ 32)
    (hfit : wb.toNat + av < 2 ^ 64)
    (hrem : 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) + 64 ≤ av) :
    wb + (128 : BitVec 64) +
      ((BitVec.ofNat 32 nv).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64)) =
    wb + BitVec.ofNat 64 (128 + Spec.align8 (4 * nv)) := by
  have ha := align8_lt_of_u32 nv hnv
  have hs := align8_lt_of_u32 nn hnn
  have hwb := wb.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add,
    show (128 : BitVec 64).toNat = 128 from rfl, bv64_align8_raw nv hnv,
    Nat.mod_eq_of_lt (by omega : wb.toNat + 128 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : wb.toNat + 128 + Spec.align8 (4 * nv) < 2 ^ 64),
    BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 128 + Spec.align8 (4 * nv) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : wb.toNat + (128 + Spec.align8 (4 * nv)) < 2 ^ 64)]
  omega

private theorem bv_init_aig_eq (wb : BitVec 64) (nv nn av : Nat)
    (hnv : nv < 2 ^ 32) (hnn : nn < 2 ^ 32)
    (hfit : wb.toNat + av < 2 ^ 64)
    (hrem : 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) + 64 ≤ av) :
    wb + ((128 : BitVec 64) +
      ((BitVec.ofNat 32 nv).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64)) +
      ((BitVec.ofNat 32 nn).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64))) =
    wb + BitVec.ofNat 64 (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) := by
  have ha := align8_lt_of_u32 nv hnv
  have hs := align8_lt_of_u32 nn hnn
  have hwb := wb.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    show (128 : BitVec 64).toNat = 128 from rfl,
    bv64_align8_raw nv hnv, bv64_align8_raw nn hnn,
    Nat.mod_eq_of_lt (by omega : 128 + Spec.align8 (4 * nv) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) < 2 ^ 64),
    Nat.mod_eq_of_lt (by
      omega : wb.toNat + (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) < 2 ^ 64),
    BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) < 2 ^ 64),
    Nat.mod_eq_of_lt (by
      omega : wb.toNat + (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) < 2 ^ 64)]

private theorem bv_init_lits_eq (aigPtr : BitVec 64) (ac s : Nat)
    (hac : ac < 2 ^ 60) (hs : s < 2 ^ 61) :
    aigPtr + (BitVec.ofNat 64 ac <<< OfNat.ofNat 3) + (BitVec.ofNat 64 s <<< OfNat.ofNat 2) =
    aigPtr + BitVec.ofNat 64 (8 * ac) + BitVec.ofNat 64 (4 * s) := by
  have h1 : BitVec.ofNat 64 ac <<< OfNat.ofNat 3 = BitVec.ofNat 64 (8 * ac) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : ac < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ac * 2 ^ 3 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * ac < 2 ^ 64)]
    omega
  have h2 : BitVec.ofNat 64 s <<< OfNat.ofNat 2 = BitVec.ofNat 64 (4 * s) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : s < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s * 2 ^ 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * s < 2 ^ 64)]
    omega
  rw [h1, h2]

private theorem bv_init_acap_raw (avail : BitVec 64) (nv nn : Nat)
    (hnv : nv < 2 ^ 32) (hnn : nn < 2 ^ 32)
    (hrem : 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) + 64 ≤ avail.toNat) :
    (avail - ((128 : BitVec 64) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< OfNat.ofNat 2 +
        (7 : BitVec 64) &&& ~~~(7 : BitVec 64)) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 nn) <<< OfNat.ofNat 2 +
        (7 : BitVec 64) &&& ~~~(7 : BitVec 64)))) >>> OfNat.ofNat 5 =
    BitVec.ofNat 64 ((avail.toNat - (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn))) / 32) := by
  have ha := align8_lt_of_u32 nv hnv
  have hs := align8_lt_of_u32 nn hnn
  have hav := avail.isLt
  have hadd_eq : ((128 : BitVec 64) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< OfNat.ofNat 2 +
        (7 : BitVec 64) &&& ~~~(7 : BitVec 64)) +
      (BitVec.setWidth 64 (BitVec.ofNat 32 nn) <<< OfNat.ofNat 2 +
        (7 : BitVec 64) &&& ~~~(7 : BitVec 64))).toNat =
      128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      show (128 : BitVec 64).toNat = 128 from rfl,
      bv64_align8_raw nv hnv, bv64_align8_raw nn hnn,
      Nat.mod_eq_of_lt (by omega : 128 + Spec.align8 (4 * nv) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) < 2 ^ 64)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hadd_eq]; omega)),
    hadd_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega :
      (avail.toNat - (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn))) / 2 ^ 5 < 2 ^ 64)]

private theorem bv_init_lcap_raw (wb avail : BitVec 64) (nv nn ac s : Nat)
    (hnv : nv < 2 ^ 32) (hnn : nn < 2 ^ 32)
    (hac : ac < 2 ^ 60) (hs : s < 2 ^ 61)
    (hwb : wb.toNat + avail.toNat < 2 ^ 64)
    (hrem : 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) + 64 ≤ avail.toNat)
    (hle : 8 * ac + 4 * s ≤ avail.toNat - (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn))) :
    (wb + avail -
      (wb + ((128 : BitVec 64) +
        ((BitVec.ofNat 32 nv).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
          ~~~(7 : BitVec 64)) +
        ((BitVec.ofNat 32 nn).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
          ~~~(7 : BitVec 64))) +
        (BitVec.ofNat 64 ac <<< OfNat.ofNat 3) +
        (BitVec.ofNat 64 s <<< OfNat.ofNat 2))) >>> OfNat.ofNat 2 =
    BitVec.ofNat 64 ((avail.toNat - (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) -
      (8 * ac + 4 * s)) / 4) := by
  have ha := align8_lt_of_u32 nv hnv
  have hbs := align8_lt_of_u32 nn hnn
  have hwb_lt := wb.isLt
  have hav_lt := avail.isLt
  rw [bv_init_aig_eq wb nv nn avail.toNat hnv hnn hwb hrem,
    bv_init_lits_eq _ ac s hac hs]
  have hwe : (wb + avail).toNat = wb.toNat + avail.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwb]
  have hlp : (wb + BitVec.ofNat 64 (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) +
      BitVec.ofNat 64 (8 * ac) + BitVec.ofNat 64 (4 * s)).toNat =
      wb.toNat + (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) + (8 * ac + 4 * s) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) < 2 ^ 64),
      Nat.mod_eq_of_lt (by
        omega : wb.toNat + (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * ac < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega :
        wb.toNat + (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) + 8 * ac < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * s < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega :
        wb.toNat + (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) + 8 * ac + 4 * s < 2 ^ 64)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hwe, hlp]; omega)),
    hwe, hlp, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by
      omega : (avail.toNat - (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) -
        (8 * ac + 4 * s)) / 2 ^ 2 < 2 ^ 64)]
  congr 1; omega

private theorem bv_init_lcap_c0_nat (wb avail : BitVec 64) (nv nn ac s : Nat)
    (hnv : nv < 2 ^ 32) (hnn : nn < 2 ^ 32) (hac : ac < 2 ^ 60) (hs : s < 2 ^ 61)
    (hwb : wb.toNat + avail.toNat < 2 ^ 64)
    (hrem : 128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn) + 64 ≤ avail.toNat)
    (hle : 8 * ac + 4 * s ≤ avail.toNat - (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn))) :
    (2 ^ 64 - (wb.toNat + (BitVec.toNat (128 : BitVec 64) +
        (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< OfNat.ofNat 2 + 7 &&& ~~~7).toNat +
        (BitVec.setWidth 64 (BitVec.ofNat 32 nn) <<< OfNat.ofNat 2 + 7 &&& ~~~7).toNat) +
        ac % 2 ^ 64 * 2 ^ OfNat.ofNat 3 + s % 2 ^ 64 * 2 ^ OfNat.ofNat 2) % 2 ^ 64 +
      (wb.toNat + avail.toNat)) % 2 ^ 64 / 2 ^ OfNat.ofNat 2 =
    (avail.toNat - (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) - (8 * ac + 4 * s)) / 4 := by
  have ha := align8_lt_of_u32 nv hnv
  have hbs := align8_lt_of_u32 nn hnn
  have hwb_lt := wb.isLt
  have hav_lt := avail.isLt
  rw [show BitVec.toNat (128 : BitVec 64) = 128 from rfl,
    bv64_align8_raw nv hnv, bv64_align8_raw nn hnn,
    Nat.mod_eq_of_lt (by omega : ac < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s < 2 ^ 64),
    show (2 ^ OfNat.ofNat 3 : Nat) = 8 from rfl,
    show (2 ^ OfNat.ofNat 2 : Nat) = 4 from rfl,
    Nat.mod_eq_of_lt (by omega :
      wb.toNat + (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) + ac * 8 + s * 4 < 2 ^ 64)]
  have hdiff : 2 ^ 64 -
      (wb.toNat + (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) + ac * 8 + s * 4) +
      (wb.toNat + avail.toNat) =
      2 ^ 64 + (avail.toNat - (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) -
        (8 * ac + 4 * s)) := by
    omega
  rw [hdiff, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega :
      avail.toNat - (128 + Spec.align8 (4 * nv) + Spec.align8 (4 * nn)) -
        (8 * ac + 4 * s) < 2 ^ 64)]

private def hdrReg (a : BitVec 64) (m : Mem 64) : Prop :=
  ∃ s : BVHdrState, bvHdrMem a s m

private def reg32 (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  ∃ xs : List (BitVec 32), xs.length = n ∧ array (t := i32) a xs m

@[local framecalc ←]
private theorem hdrReg_of_region (a : BitVec 64) (m : Mem 64) (h : region a 128 m) :
    hdrReg a m :=
  region_to_bvHdrMem h

@[local framecalc ←]
private theorem reg32_of_region (a : BitVec 64) (n : Nat) (hfit : FC.Later (4 * n ≤ 2 ^ 64))
    (m : Mem 64) (h : region a (4 * n) m) : reg32 a n m :=
  region_to_array32 n hfit h

@[local framecalc →]
private theorem hdrReg_open (a : BitVec 64) (m : Mem 64) (h : hdrReg a m) :
    ∃ s : BVHdrState, bvHdrMem a s m := h

@[local framecalc →]
private theorem reg32_open (a : BitVec 64) (n : Nat) (m : Mem 64) (h : reg32 a n m) :
    ∃ xs : List (BitVec 32), xs.length = n ∧ array (t := i32) a xs m := h

private theorem region_split_initWorkspace (cfg : BVWorkspaceCfg) (m : Mem 64)
    (hfit : cfg.work_base.toNat + cfg.avail < 2 ^ 64)
    (htot : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
      4 * cfg.ht_slots + cfg.lits_bytes = cfg.avail)
    (ha_al : 4 * cfg.n_vars ≤ cfg.atom_bytes)
    (hs_al : 4 * cfg.n_nodes ≤ cfg.slice_bytes)
    (hl_fit : 4 * cfg.lits_cap ≤ cfg.lits_bytes)
    (haig_ptr :
      cfg.aig_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + cfg.slice_bytes))
    (hht_ptr : cfg.ht_ptr = cfg.aig_ptr + BitVec.ofNat 64 (8 * cfg.aig_cap))
    (hlits_ptr : cfg.lits_ptr = cfg.ht_ptr + BitVec.ofNat 64 (4 * cfg.ht_slots))
    (hm : region cfg.work_base cfg.avail m) :
    ∃ (hdr0 : BVHdrState) (ab0 so0 ht0 lp0 : List (BitVec 32)),
      ab0.length = cfg.n_vars ∧ so0.length = cfg.n_nodes ∧
      ht0.length = cfg.ht_slots ∧ lp0.length = cfg.lits_cap ∧
      (bvHdrMem cfg.work_base hdr0 ⋆
        array (t := i32) (cfg.work_base + 128) ab0 ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
        array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so0 ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
          (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
        region cfg.aig_ptr (8 * cfg.aig_cap) ⋆
        array (t := i32) cfg.ht_ptr ht0 ⋆
        array (t := i32) cfg.lits_ptr lp0 ⋆
        region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
          (cfg.lits_bytes - 4 * cfg.lits_cap)) m := by
  have hregs : (hdrReg cfg.work_base ⋆
      reg32 (cfg.work_base + 128) cfg.n_vars ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
      reg32 (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) cfg.n_nodes ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
        (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
      region cfg.aig_ptr (8 * cfg.aig_cap) ⋆
      reg32 cfg.ht_ptr cfg.ht_slots ⋆
      reg32 cfg.lits_ptr cfg.lits_cap ⋆
      region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
        (cfg.lits_bytes - 4 * cfg.lits_cap)) m := by
    framecalc using hm
  framecalc using hregs

private theorem region_split_initWorkspace_sep (cfg : BVWorkspaceCfg) (S : Mem 64 → Prop)
    (m : Mem 64)
    (hfit : cfg.work_base.toNat + cfg.avail < 2 ^ 64)
    (htot : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
      4 * cfg.ht_slots + cfg.lits_bytes = cfg.avail)
    (ha_al : 4 * cfg.n_vars ≤ cfg.atom_bytes)
    (hs_al : 4 * cfg.n_nodes ≤ cfg.slice_bytes)
    (hl_fit : 4 * cfg.lits_cap ≤ cfg.lits_bytes)
    (haig_ptr :
      cfg.aig_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + cfg.slice_bytes))
    (hht_ptr : cfg.ht_ptr = cfg.aig_ptr + BitVec.ofNat 64 (8 * cfg.aig_cap))
    (hlits_ptr : cfg.lits_ptr = cfg.ht_ptr + BitVec.ofNat 64 (4 * cfg.ht_slots))
    (hm : (region cfg.work_base cfg.avail ⋆ S) m) :
    ∃ (hdr0 : BVHdrState) (ab0 so0 ht0 lp0 : List (BitVec 32)),
      ab0.length = cfg.n_vars ∧ so0.length = cfg.n_nodes ∧
      ht0.length = cfg.ht_slots ∧ lp0.length = cfg.lits_cap ∧
      (bvHdrMem cfg.work_base hdr0 ⋆
        array (t := i32) (cfg.work_base + 128) ab0 ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
        array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so0 ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
          (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
        region cfg.aig_ptr (8 * cfg.aig_cap) ⋆
        array (t := i32) cfg.ht_ptr ht0 ⋆
        array (t := i32) cfg.lits_ptr lp0 ⋆
        region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
          (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ S) m := by
  obtain ⟨m1, m2, hu, hd, hreg, hS⟩ := sep_iff.mp hm
  obtain ⟨hdr0, ab0, so0, ht0, lp0, hab, hso, hht, hlp, hws⟩ :=
    region_split_initWorkspace cfg m1 hfit htot ha_al hs_al hl_fit
      haig_ptr hht_ptr hlits_ptr hreg
  exact ⟨hdr0, ab0, so0, ht0, lp0, hab, hso, hht, hlp, sep_iff.mpr ⟨m1, m2, hu, hd, hws, hS⟩⟩

private theorem drv_init_hdr1_eqs {workBase avail : BitVec 64} {progBytes : List UInt8}
    {cfg : BVWorkspaceCfg} (hwb : cfg.work_base = workBase) (hav : cfg.avail = avail.toNat)
    (hnv : cfg.n_vars = u32At progBytes 2) (hnn : cfg.n_nodes = u32At progBytes 3)
    (hab : cfg.atom_bytes = Spec.align8 (4 * cfg.n_vars))
    (hsb : cfg.slice_bytes = Spec.align8 (4 * cfg.n_nodes))
    (hap : cfg.aig_ptr = workBase + BitVec.ofNat 64 (128 + cfg.atom_bytes + cfg.slice_bytes))
    (hhp : cfg.ht_ptr = cfg.aig_ptr + BitVec.ofNat 64 (8 * cfg.aig_cap))
    (hlp : cfg.lits_ptr = cfg.ht_ptr + BitVec.ofNat 64 (4 * cfg.ht_slots))
    (hnv_lt : cfg.n_vars < 2 ^ 32) (hnn_lt : cfg.n_nodes < 2 ^ 32)
    (hac_lt : cfg.aig_cap < bvDimacsBound) (hs_le : cfg.ht_slots ≤ 2 ^ 30)
    (hlc_32 : cfg.lits_cap < 2 ^ 32) (hwb_fit : workBase.toNat + avail.toNat < 2 ^ 64)
    (hrem_ge : 128 + cfg.atom_bytes + cfg.slice_bytes + 64 ≤ avail.toNat)
    (_haig_ht_le : 8 * cfg.aig_cap + 4 * cfg.ht_slots ≤
      avail.toNat - (128 + cfg.atom_bytes + cfg.slice_bytes)) :
    (BitVec.ofNat 64 cfg.lits_cap).setWidth 32 = BitVec.ofNat 32 cfg.lits_cap ∧
    (workBase + avail = workBase + BitVec.ofNat 64 cfg.avail) ∧
    (workBase + (128 : BitVec 64) +
      ((BitVec.ofNat 32 (u32At progBytes 2)).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64)) = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) ∧
    (workBase + ((128 : BitVec 64) +
      ((BitVec.ofNat 32 (u32At progBytes 2)).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64)) +
      ((BitVec.ofNat 32 (u32At progBytes 3)).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64))) = cfg.aig_ptr) ∧
    (cfg.aig_ptr + (BitVec.ofNat 64 cfg.aig_cap <<< OfNat.ofNat 3) = cfg.ht_ptr) ∧
    (workBase + ((128 : BitVec 64) +
      ((BitVec.ofNat 32 (u32At progBytes 2)).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64)) +
      ((BitVec.ofNat 32 (u32At progBytes 3)).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64))) +
      (BitVec.ofNat 64 cfg.aig_cap <<< OfNat.ofNat 3) +
      (BitVec.ofNat 64 cfg.ht_slots <<< OfNat.ofNat 2) = cfg.lits_ptr) := by
  have hlcap_sw : (BitVec.ofNat 64 cfg.lits_cap).setWidth 32 = BitVec.ofNat 32 cfg.lits_cap := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cfg.lits_cap < 2 ^ 64), Nat.mod_eq_of_lt hlc_32]
  have hwe_eq : workBase + avail = workBase + BitVec.ofNat 64 cfg.avail := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hav ▸ avail.isLt), hav]
  have hso_eq : workBase + (128 : BitVec 64) +
      ((BitVec.ofNat 32 (u32At progBytes 2)).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64)) = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes) := by
    rw [hwb, hab, ← hnv]
    exact bv_init_so_eq workBase cfg.n_vars cfg.n_nodes avail.toNat hnv_lt hnn_lt hwb_fit
      (by rw [← hab, ← hsb]; exact hrem_ge)
  have haig_c0 : workBase + ((128 : BitVec 64) +
      ((BitVec.ofNat 32 (u32At progBytes 2)).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64)) +
      ((BitVec.ofNat 32 (u32At progBytes 3)).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64))) = cfg.aig_ptr := by
    rw [hap, hab, hsb, ← hnv, ← hnn]
    exact bv_init_aig_eq workBase cfg.n_vars cfg.n_nodes avail.toNat hnv_lt hnn_lt hwb_fit
      (by rw [← hab, ← hsb]; exact hrem_ge)
  have hht_c0 : cfg.aig_ptr + (BitVec.ofNat 64 cfg.aig_cap <<< OfNat.ofNat 3) = cfg.ht_ptr := by
    rw [hhp]; congr 1; apply BitVec.eq_of_toNat_eq; unfold bvDimacsBound at hac_lt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : cfg.aig_cap < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cfg.aig_cap * 2 ^ 3 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * cfg.aig_cap < 2 ^ 64)]; omega
  have hlits_c0 : workBase + ((128 : BitVec 64) +
      ((BitVec.ofNat 32 (u32At progBytes 2)).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64)) +
      ((BitVec.ofNat 32 (u32At progBytes 3)).setWidth 64 <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
        ~~~(7 : BitVec 64))) +
      (BitVec.ofNat 64 cfg.aig_cap <<< OfNat.ofNat 3) +
      (BitVec.ofNat 64 cfg.ht_slots <<< OfNat.ofNat 2) = cfg.lits_ptr := by
    rw [haig_c0, hlp, hhp]
    exact bv_init_lits_eq cfg.aig_ptr cfg.aig_cap cfg.ht_slots
      (by unfold bvDimacsBound at hac_lt; omega) (by omega)
  exact ⟨hlcap_sw, hwe_eq, hso_eq, haig_c0, hht_c0, hlits_c0⟩

private theorem drv_init_ab_step {progBytes : List UInt8} {nv k : Nat} {ab : List (BitVec 32)}
    (htot : progBytes.length = 4 * (8 + 2 * nv + u32At progBytes 4 + 5 * u32At progBytes 3))
    (hatoms : countAtoms progBytes nv ≠ 0) (hk_lt : k < nv) (hnv_lt : nv < 2 ^ 32)
    (hcnt_lt : countAtoms progBytes nv < bvDimacsBound) (hab_len : ab.length = nv)
    (hpref : ∀ p < k, (ab.getD p 0#32).toNat = countAtoms progBytes p) :
    4 * (8 + 2 * k + 1 + 1) ≤ progBytes.length ∧
    ((8 : BitVec 64) + ((BitVec.ofNat 32 k).setWidth 64 <<< OfNat.ofNat 1) +
      (1 : BitVec 64)).toNat = 8 + 2 * k + 1 ∧
    BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) ∧
    (BitVec.ofNat 32 (countAtoms progBytes k) + BitVec.ofNat 32 (u32At progBytes (8 + 2 * k + 1)) =
      BitVec.ofNat 32 (countAtoms progBytes (k + 1))) ∧
    (∀ p < k + 1,
      ((ab.set k (BitVec.ofNat 32 (countAtoms progBytes k))).getD p 0#32).toNat =
        countAtoms progBytes p) := by
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hk_lt hnv_lt
  have hk1_32 : k + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt hk_lt hnv_lt
  have hcnt_k1 := countAtoms_mono_ne_zero (k := k + 1) hk_lt hatoms
  have hcnt_k := countAtoms_prev_ne_zero hcnt_k1.1
  have hk_w_fit : 4 * (8 + 2 * k + 1 + 1) ≤ progBytes.length := by omega
  have hk_idx_eq : ((8 : BitVec 64) + ((BitVec.ofNat 32 k).setWidth 64 <<< OfNat.ofNat 1) +
      (1 : BitVec 64)).toNat = 8 + 2 * k + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl,
      show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega : k * 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 + k * 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 + k * 2 + 1 < 2 ^ 64)]; omega
  have hk_eq32 : BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt hk1_32]
  have hvw_lt : u32At progBytes (8 + 2 * k + 1) < 2 ^ 32 := by
    have := u32At_lt progBytes (8 + 2 * k + 1); unfold u32Bound at this; exact this
  have hca_k1 : BitVec.ofNat 32 (countAtoms progBytes k) +
      BitVec.ofNat 32 (u32At progBytes (8 + 2 * k + 1)) =
      BitVec.ofNat 32 (countAtoms progBytes (k + 1)) := by
    apply BitVec.eq_of_toNat_eq; rw [hcnt_k.2.2]; unfold bvDimacsBound at hcnt_lt
    have := hcnt_k1.2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : countAtoms progBytes k < 2 ^ 32), Nat.mod_eq_of_lt hvw_lt,
      Nat.mod_eq_of_lt
        (by omega : countAtoms progBytes k + u32At progBytes (8 + 2 * k + 1) < 2 ^ 32)]
  refine ⟨hk_w_fit, hk_idx_eq, hk_eq32, hca_k1, fun p hp_lt => ?_⟩
  by_cases hpk : p = k
  · subst hpk; rw [list_getD_set_self _ _ _ (by rw [hab_len]; exact hk_lt), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt]
    unfold bvDimacsBound at hcnt_lt; have := hcnt_k1.2; have := hcnt_k.2.2; omega
  · rw [list_getD_set_ne (Ne.symm hpk)]; exact hpref p (by omega)

private theorem drv_init_ht_step {avail : BitVec 64} {nv nn fixed p : Nat}
    (hfb_raw : (BitVec.toNat (128 : BitVec 64) +
        (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< OfNat.ofNat 2 + 7 &&& ~~~7).toNat +
        (BitVec.setWidth 64 (BitVec.ofNat 32 nn) <<< OfNat.ofNat 2 + 7 &&& ~~~7).toNat) % 2 ^ 64 =
      fixed)
    (hfix_lt : fixed < 2 ^ 37) (hrem_ge : fixed + 64 ≤ avail.toNat)
    (hs_le : 2 ^ p ≤ 2 ^ 30) (hs_lt64 : 2 ^ p < 2 ^ 64)
    (hc_bud : (2 ^ p) % 2 ^ 64 * 2 ^ OfNat.ofNat 3 % 2 ^ 64 ≤
      (2 ^ 64 -
        (BitVec.toNat (128 : BitVec 64) +
          (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< OfNat.ofNat 2 + 7 &&& ~~~7).toNat +
          (BitVec.setWidth 64 (BitVec.ofNat 32 nn) <<< OfNat.ofNat 2 + 7 &&& ~~~7).toNat) %
          2 ^ 64 +
        BitVec.toNat avail) % 2 ^ 64 / 2 ^ OfNat.ofNat 1)
    (hc_30 : (BitVec.ofNat 64 (2 ^ p)).toNat < 1073741824) :
    BitVec.ofNat 64 (2 ^ p) <<< (1 : Nat) = BitVec.ofNat 64 (2 * 2 ^ p) ∧
    (∃ q, 2 * 2 ^ p = 2 ^ q) ∧ 0 < 2 * 2 ^ p ∧ 2 * 2 ^ p ≤ 2 ^ 30 ∧
    4 * (2 * 2 ^ p) ≤ (avail.toNat - fixed) / 2 := by
  have hsub_nat : (2 ^ 64 - fixed + avail.toNat) % 2 ^ 64 = avail.toNat - fixed := by omega
  have h8s : 8 * 2 ^ p ≤ (avail.toNat - fixed) / 2 := by
    rw [hfb_raw, hsub_nat, Nat.mod_eq_of_lt hs_lt64,
      show (2 ^ OfNat.ofNat 3 : Nat) = 8 from rfl,
      show (2 ^ OfNat.ofNat 1 : Nat) = 2 from rfl,
      Nat.mod_eq_of_lt (by omega : 2 ^ p * 8 < 2 ^ 64)] at hc_bud
    omega
  have hs_lt30 : 2 ^ p < 2 ^ 30 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt64] at hc_30; exact hc_30
  have h2s_64 : 2 * 2 ^ p < 2 ^ 64 := by omega
  have hs2_eq : BitVec.ofNat 64 (2 ^ p) <<< (1 : Nat) = BitVec.ofNat 64 (2 * 2 ^ p) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hs_lt64, Nat.mod_eq_of_lt h2s_64,
      Nat.mod_eq_of_lt (by omega : 2 ^ p * 2 ^ 1 < 2 ^ 64)]; omega
  have hp_lt : p < 30 := Nat.lt_of_not_le fun hp =>
    Nat.not_lt_of_ge (Nat.pow_le_pow_right (by omega) hp) hs_lt30
  have h2p_le : 2 * 2 ^ p ≤ 2 ^ 30 := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hp_pos : 0 < 2 ^ p := Nat.pow_pos (by omega)
  exact ⟨hs2_eq, ⟨p + 1, by rw [Nat.pow_succ, Nat.mul_comm]⟩, by omega, h2p_le, by omega⟩

private theorem drv_init_aig_pre {progBytes : List UInt8} {nv s ac : Nat} {ht0 : List (BitVec 32)}
    (hs_pos : 0 < s) (hs_le : s ≤ 2 ^ 30) (hs_lt64 : s < 2 ^ 64)
    (hht0_len : ht0.length = s) (hnv_mod : u32At progBytes 2 % 2 ^ 32 = nv)
    (hcnt_pos : 1 ≤ countAtoms progBytes nv) (hcnt_lt : countAtoms progBytes nv < bvDimacsBound)
    (hnum_lt : countAtoms progBytes nv - 1 < ac) (hac_lt : ac < bvDimacsBound) :
    (BitVec.ofNat 64 s - (1 : BitVec 64)).setWidth 32 = BitVec.ofNat 32 (s - 1) ∧
    ht0.length = (BitVec.ofNat 32 (s - 1)).toNat + 1 ∧
    ((BitVec.ofNat 64 (countAtoms progBytes
        (BitVec.ofNat 32 (u32At progBytes 2)).toNat) - 1).setWidth 32).toNat + 1 < 2 ^ 32 := by
  have hcnt_64 : countAtoms progBytes nv < 2 ^ 64 := by unfold bvDimacsBound at hcnt_lt; omega
  have hmask_lt : (BitVec.ofNat 64 s - (1 : BitVec 64)).setWidth 32 = BitVec.ofNat 32 (s - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt hs_lt64]; omega))]
    simp [Nat.mod_eq_of_lt (by omega : s - 1 < 2 ^ 32)]
  have hht_len : ht0.length = (BitVec.ofNat 32 (s - 1)).toNat + 1 := by
    rw [hht0_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s - 1 < 2 ^ 32)]; omega
  have hnv_bv : (BitVec.ofNat 32 (u32At progBytes 2)).toNat = nv := by
    rw [BitVec.toNat_ofNat, hnv_mod]
  refine ⟨hmask_lt, hht_len, ?_⟩
  unfold bvDimacsBound at hcnt_lt hac_lt
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl, hnv_bv,
      Nat.mod_eq_of_lt hcnt_64]; omega)),
    BitVec.toNat_ofNat, hnv_bv, Nat.mod_eq_of_lt hcnt_64, show (1 : BitVec 64).toNat = 1 from rfl]
  simp only [Nat.mod_eq_of_lt (by omega : countAtoms progBytes nv - 1 < 2 ^ 32)]; omega

/-! ## 3. `bv_init_workspace_wp` -/

/-- WP soundness proof for `bv_init_workspace` against `bvInitWorkspaceSpec`. -/
public theorem bv_init_workspace_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hCount : Γ.Has "bv_count_atoms" bvCountAtomsSpec)
    (hAigInit : Γ.Has "bv_aig_init" bvAigInitSpec) :
    bvInitWorkspaceSpec.Le (Func.wp Γ bv_init_workspace_body) := by
  rintro ⟨h, workBase, avail, progPtr, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hh_eq, hp, hprog_fit, hwb_fit, hm, hFits,
      hNotFits⟩
  subst h
  have hm_bytes : (bytes progPtr progBytes ⋆ (region workBase avail.toNat ⋆ R)) m := by framecalc
  have hlen_ge : 32 ≤ progBytes.length := hp.valid.len_ge
  have htot_len := hp.valid.total_len
  c0_hstraight
  c0_hsplit
  · -- avail < 128
    have hnf : ¬ bvInitFitsCond progBytes avail.toNat := by
      intro ⟨hfix, _⟩
      have hc' : avail.toNat < 128 := hc
      omega
    c0_hstraight
    exact (hNotFits hnf).2
  · have hav_ge : 128 ≤ avail.toNat := by
      have hc' : ¬ avail.toNat < 128 := hc
      omega
    clear hc
    c0_hstraight
    c0_call hRead
    refine ⟨progBytes, _, hprog_fit, by simp [BitVec.toNat_ofNat]; omega, hm_bytes, ?_⟩
    c0_hstraight
    c0_call hRead
    refine ⟨progBytes, _, hprog_fit, by simp [BitVec.toNat_ofNat]; omega, hm_bytes, ?_⟩
    c0_hstraight
    c0_call hRead
    refine ⟨progBytes, _, hprog_fit, by simp [BitVec.toNat_ofNat]; omega, hm_bytes, ?_⟩
    c0_hstraight
    c0_call hRead
    refine ⟨progBytes, _, hprog_fit, by simp [BitVec.toNat_ofNat]; omega, hm_bytes, ?_⟩
    c0_hstraight
    let nv := u32At progBytes 2
    let nn := u32At progBytes 3
    let nc := u32At progBytes 4
    let rt := u32At progBytes 5
    have hnv_lt : nv < 2 ^ 32 := u32At_lt progBytes 2
    have hnn_lt : nn < 2 ^ 32 := u32At_lt progBytes 3
    have hnc_lt : nc < 2 ^ 32 := u32At_lt progBytes 4
    have hrt_lt : rt < 2 ^ 32 := u32At_lt progBytes 5
    c0_call hCount
    refine ⟨progBytes, _, hprog_fit, ?_, hm_bytes, ?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv_lt]; omega
    · c0_hstraight
      c0_hsplit
      · -- atom_end == 0 (impossible from hp.valid.atoms_ok)
        have hc_nat := congrArg BitVec.toNat hc
        have hnv_mod : u32At progBytes 2 % 2 ^ 32 = nv := Nat.mod_eq_of_lt hnv_lt
        have hcnt_lt := countAtoms_lt progBytes nv
        have hcnt_64 : countAtoms progBytes nv < 2 ^ 64 := by unfold bvDimacsBound at *; omega
        have hc' : countAtoms progBytes nv = 0 := by
          dsimp only [nv] at hc_nat hnv_mod ⊢
          rw [hnv_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt_64] at hc_nat
          exact hc_nat
        exact absurd hc' hp.valid.atoms_ok
      · clear hc
        have hnv_mod : u32At progBytes 2 % 2 ^ 32 = nv := Nat.mod_eq_of_lt hnv_lt
        have hnn_mod : u32At progBytes 3 % 2 ^ 32 = nn := Nat.mod_eq_of_lt hnn_lt
        have hcnt_pos : 1 ≤ countAtoms progBytes nv :=
          countAtoms_pos_of_ne_zero hp.valid.atoms_ok
        have hcnt_lt : countAtoms progBytes nv < bvDimacsBound := countAtoms_lt progBytes nv
        have hcnt_64 : countAtoms progBytes nv < 2 ^ 64 := by unfold bvDimacsBound at *; omega
        c0_hstraight
        let atomB := Spec.align8 (4 * nv)
        let sliceB := Spec.align8 (4 * nn)
        have ha_lt35 : atomB < 2 ^ 35 := align8_lt_of_u32 nv hnv_lt
        have hs_lt35 : sliceB < 2 ^ 35 := align8_lt_of_u32 nn hnn_lt
        let fixed := 128 + atomB + sliceB
        have hfix_lt : fixed < 2 ^ 37 := by omega
        have hfb_raw : (BitVec.toNat (128 : BitVec 64) +
            (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At progBytes 2)) <<< OfNat.ofNat 2 + 7 &&&
              ~~~7).toNat +
            (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At progBytes 3)) <<< OfNat.ofNat 2 + 7 &&&
              ~~~7).toNat) % 2 ^ 64 = fixed :=
          bv_init_fixed_raw nv nn hnv_lt hnn_lt
        c0_hstraight
        c0_hsplit
        · -- avail <= fixed_bytes
          have hnf : ¬ bvInitFitsCond progBytes avail.toNat := by
            intro ⟨hfix, _⟩
            have hc' : avail.toNat ≤ fixed := by rw [hfb_raw] at hc; exact hc
            dsimp only [fixed, atomB, sliceB, nv, nn] at hc'
            omega
          c0_hstraight
          exact (hNotFits hnf).2
        · have hc_gt : fixed < avail.toNat := by
            rw [hfb_raw] at hc; omega
          clear hc
          c0_hstraight
          c0_hsplit
          · -- avail - fixed_bytes < 64
            have hnf : ¬ bvInitFitsCond progBytes avail.toNat := by
              intro ⟨hfix, _⟩
              have hsub_nat : (2 ^ 64 - fixed + avail.toNat) % 2 ^ 64 = avail.toNat - fixed := by
                dsimp only [fixed, atomB, sliceB, nv, nn] at hfix_lt hc_gt ⊢; omega
              have hc' : avail.toNat - fixed < 64 := by
                rw [hfb_raw, hsub_nat, show BitVec.toNat (64 : BitVec 64) = 64 from rfl] at hc
                exact hc
              dsimp only [fixed, atomB, sliceB, nv, nn] at hc'
              omega
            c0_hstraight
            exact (hNotFits hnf).2
          · have hrem_ge : fixed + 64 ≤ avail.toNat := by
              have hsub_nat : (2 ^ 64 - fixed + avail.toNat) % 2 ^ 64 = avail.toNat - fixed := by
                omega
              rw [hfb_raw, hsub_nat, show BitVec.toNat (64 : BitVec 64) = 64 from rfl] at hc; omega
            clear hc hc_gt
            c0_hstraight
            refine wp_join_state1 (t := i64) (α := Nat) (fun ac => BitVec.ofNat 64 ac)
              (fun ac ml => ac = min ((avail.toNat - fixed) / 32) (bvDimacsBound - 1) ∧
                ml = m) ?_ ?_
            · intro J ac ml ⟨hac_eq, hml⟩
              subst ml
              have hac_lt : ac < bvDimacsBound := by rw [hac_eq]; unfold bvDimacsBound; omega
              have hac_64 : ac < 2 ^ 64 := by unfold bvDimacsBound at hac_lt; omega
              have hac_le_rem : 32 * ac ≤ avail.toNat - fixed := by rw [hac_eq]; omega
              c0_hstraight
              have hcnt_sub1 : (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
                  countAtoms progBytes (u32At progBytes 2 % 2 ^ 32)) % 2 ^ 64 % 2 ^ 32 =
                  countAtoms progBytes nv - 1 := by
                rw [hnv_mod, show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
                unfold bvDimacsBound at hcnt_lt; omega
              c0_hsplit
              · -- num_atoms >= acap64
                have hnf : ¬ bvInitFitsCond progBytes avail.toNat := by
                  intro ⟨_, hnat⟩
                  have hc' : ac ≤ countAtoms progBytes nv - 1 := by
                    rw [hcnt_sub1, Nat.mod_eq_of_lt hac_64] at hc
                    exact hc
                  rw [hac_eq] at hc'
                  dsimp only [fixed, atomB, sliceB, nv, nn] at hc' hnat
                  omega
                c0_hstraight
                exact (hNotFits hnf).2
              · have hnum_lt : countAtoms progBytes nv - 1 < ac := by
                  rw [hcnt_sub1, Nat.mod_eq_of_lt hac_64] at hc
                  omega
                clear hc
                c0_hstraight
                let rem := avail.toNat - fixed
                refine wp_while_state (α := Nat)
                  (fun s => (BitVec.ofNat 64 s, ()))
                  (fun s => 0x40000000 - s)
                  (fun s ml => ml = m ∧ (∃ p, s = 2 ^ p) ∧ 0 < s ∧ s ≤ 2 ^ 30 ∧
                    4 * s ≤ rem / 2)
                  ?_ ?_
                · intro J2 hJ2
                  c0_hstraight
                  exact hJ2 1 m ⟨rfl, ⟨0, rfl⟩, by decide, by decide, by omega⟩
                · intro J2 s ml ⟨hml, hs_pow, hs_pos, hs_le, hs_bud⟩ ih
                  subst ml
                  have hs_lt64 : s < 2 ^ 64 := by omega
                  c0_hsteps_nogrp
                  refine wp_join0 (fun ml' => ml' = m) ?_ ?_
                  · intro J_after ml' hml'
                    subst ml'
                    c0_hstraight
                    have haig_ht_le : 8 * ac + 4 * s ≤ rem := by omega
                    c0_hsplit
                    · -- impossible dead check rem < aig_bytes + ht_bytes
                      have hsub_nat :
                          (2 ^ 64 - fixed + avail.toNat) % 2 ^ 64 = rem := by
                        dsimp only [rem, fixed, atomB, sliceB, nv, nn] at hfix_lt hrem_ge ⊢; omega
                      have hlt_c : rem < 8 * ac + 4 * s := by
                        rw [hfb_raw, hsub_nat, Nat.mod_eq_of_lt hac_64, Nat.mod_eq_of_lt hs_lt64,
                          show (2 ^ OfNat.ofNat 3 : Nat) = 8 from rfl,
                          show (2 ^ OfNat.ofNat 2 : Nat) = 4 from rfl,
                          Nat.mod_eq_of_lt (by omega : ac * 8 + s * 4 < 2 ^ 64)] at hc
                        omega
                      omega
                    · -- success path
                      clear hc
                      c0_hsteps_nogrp
                      let litsB := rem - (8 * ac + 4 * s)
                      refine wp_join_state1 (t := i64) (α := Nat) (fun lc => BitVec.ofNat 64 lc)
                        (fun lc ml' => lc = min (litsB / 4) 0xFFFFFFFE ∧ ml' = m) ?_ ?_
                      · intro J3 lcap ml' ⟨hlc_eq, hml'⟩
                        subst ml'
                        have hlc_32 : lcap < 2 ^ 32 := by rw [hlc_eq]; omega
                        have hlc_fit : 4 * lcap ≤ litsB := by rw [hlc_eq]; omega
                        let cfg : BVWorkspaceCfg :=
                          { work_base := workBase
                            avail := avail.toNat
                            n_vars := nv
                            n_nodes := nn
                            aig_cap := ac
                            ht_slots := s
                            lits_cap := lcap
                            atom_bytes := atomB
                            slice_bytes := sliceB
                            aig_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB)
                            ht_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB) +
                              BitVec.ofNat 64 (8 * ac)
                            lits_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB) +
                              BitVec.ofNat 64 (8 * ac) + BitVec.ofNat 64 (4 * s)
                            lits_bytes := litsB }
                        have hcfg_tot : 128 + cfg.atom_bytes + cfg.slice_bytes +
                            8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes = cfg.avail := by
                          dsimp only [cfg, atomB, sliceB, litsB, rem, fixed]; omega
                        obtain ⟨hdr0, ab0, so0, ht0, lp0, hab0_len, hso0_len, hht0_len,
                            hlp0_len, hm_split⟩ :=
                          region_split_initWorkspace_sep cfg (bytes progPtr progBytes ⋆ R) m
                            hwb_fit hcfg_tot (spec_align8_ge (4 * nv)) (spec_align8_ge (4 * nn))
                            hlc_fit rfl rfl rfl (by framecalc using hm)
                        clear hm hm_bytes
                        have hm := hm_split
                        clear hm_split
                        c0_hstraight
                        dsimp -zeta only at hm ⊢
                        let hdr1 : BVHdrState :=
                          { hdr0 with
                            work_base := workBase, work_end := workBase + avail,
                            prog_ptr := progPtr, atom_base_ptr := workBase + 128,
                            slice_off_ptr := cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes),
                            lits_ptr := cfg.lits_ptr, marks_ptr := (0 : BitVec 64),
                            dimacs_start := (0 : BitVec 64),
                            n_vars := BitVec.ofNat 32 nv, n_nodes := BitVec.ofNat 32 nn,
                            n_cwords := BitVec.ofNat 32 nc, root_node := BitVec.ofNat 32 rt,
                            lits_len := (0 : BitVec 32), lits_cap := BitVec.ofNat 32 lcap,
                            dimacs_len := (0 : BitVec 32) }
                        obtain ⟨hlcap_sw, hwe_eq, hso_eq, haig_c0, hht_c0, hlits_c0⟩ :=
                          drv_init_hdr1_eqs (cfg := cfg) rfl rfl rfl rfl rfl rfl rfl rfl rfl
                            hnv_lt hnn_lt hac_lt hs_le hlc_32 hwb_fit hrem_ge haig_ht_le
                        rw [hso_eq, hlits_c0, hlcap_sw] at hm
                        rw [show workBase + (128 : BitVec 64) = cfg.work_base + 128 from rfl]
                        rw [show BitVec.ofNat 32 (u32At progBytes 2) = BitVec.ofNat 32 nv from rfl,
                          show BitVec.ofNat 32 (u32At progBytes 3) = BitVec.ofNat 32 nn from rfl,
                          show BitVec.ofNat 32 (u32At progBytes 4) = BitVec.ofNat 32 nc from rfl,
                          show BitVec.ofNat 32 (u32At progBytes 5) = BitVec.ofNat 32 rt from rfl]
                          at hm
                        rw [show ({
                            work_base := workBase, work_end := workBase + avail,
                            prog_ptr := progPtr, aig_ptr := hdr0.aig_ptr, ht_ptr := hdr0.ht_ptr,
                            atom_base_ptr := workBase + 128,
                            slice_off_ptr := cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes),
                            lits_ptr := cfg.lits_ptr, marks_ptr := (0 : BitVec 64),
                            dimacs_start := (0 : BitVec 64),
                            n_vars := BitVec.ofNat 32 nv, n_nodes := BitVec.ofNat 32 nn,
                            n_cwords := BitVec.ofNat 32 nc, root_node := BitVec.ofNat 32 rt,
                            num_atoms := hdr0.num_atoms, aig_len := hdr0.aig_len,
                            aig_cap := hdr0.aig_cap, ht_mask := hdr0.ht_mask,
                            lits_len := (0 : BitVec 32), lits_cap := BitVec.ofNat 32 cfg.lits_cap,
                            oom := hdr0.oom, dimacs_len := (0 : BitVec 32) } : BVHdrState) = hdr1
                          from rfl] at hm
                        -- Initialize atom_base loop
                        refine wp_while_state (α := Nat × List (BitVec 32))
                          (fun st =>
                            (BitVec.ofNat 32 (countAtoms progBytes st.1),
                              BitVec.ofNat 32 st.1, ()))
                          (fun st => nv - st.1)
                          (fun st ml => st.1 ≤ nv ∧ st.2.length = nv ∧
                            (∀ k < st.1,
                              (st.2.getD k 0#32).toNat = countAtoms progBytes k) ∧
                            (array (t := i32) (cfg.work_base + 128) st.2 ⋆
                              (bytes progPtr progBytes ⋆
                                bvHdrMem cfg.work_base hdr1 ⋆
                                region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * nv))
                                  (atomB - 4 * nv) ⋆
                                array (t := i32)
                                  (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
                                region (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * nn))
                                  (sliceB - 4 * nn) ⋆
                                region cfg.aig_ptr (8 * ac) ⋆
                                array (t := i32) cfg.ht_ptr ht0 ⋆
                                array (t := i32) cfg.lits_ptr lp0 ⋆
                                region (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
                                  (litsB - 4 * lcap) ⋆ R)) ml)
                          ?_ ?_
                        · intro J4 hJ4
                          c0_hstraight
                          exact hJ4 (0, ab0) m ⟨Nat.zero_le _, hab0_len,
                            fun _ hk => absurd hk (Nat.not_lt_zero _), by framecalc using hm⟩
                        · rintro J4 ⟨k, ab⟩ ml ⟨hk_le, hab_len, hpref, hm_loop⟩ ih_ab
                          have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt hk_le hnv_lt
                          c0_hstraight
                          c0_hsplit
                          · have hk_lt : k < nv := by
                              have hc' : k % 2 ^ 32 < nv % 2 ^ 32 := hc
                              rw [Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt hnv_lt] at hc'
                              exact hc'
                            clear hc
                            obtain ⟨hk_w_fit, hk_idx_eq, hk_eq32, hca_k1, hpref'⟩ :=
                              drv_init_ab_step htot_len.symm hp.valid.atoms_ok hk_lt hnv_lt hcnt_lt
                                hab_len hpref
                            have hk_len : (BitVec.ofNat 32 k).toNat < ab.length := by
                              rw [hab_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32]; exact hk_lt
                            c0_hstraight
                            let ab' := ab.set k (BitVec.ofNat 32 (countAtoms progBytes k))
                            have hab_idx :
                                (BitVec.setWidth 64 (BitVec.ofNat 32 (k, ab).fst)).toNat = k := by
                              rw [show (k, ab).fst = k from rfl, BitVec.toNat_setWidth,
                                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32,
                                Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
                            rw [show (k, ab).fst = k from rfl, hab_idx] at hm
                            c0_call hRead
                            refine ⟨progBytes, _, hprog_fit,
                              by rw [hk_idx_eq]; exact hk_w_fit, by framecalc using hm, ?_⟩
                            c0_hstraight
                            dsimp only
                            rw [hk_eq32, hk_idx_eq, hca_k1]
                            exact ih_ab (k + 1, ab') m (by omega)
                              ⟨hk_lt, by simp [ab', hab_len], hpref', hm⟩
                          · have hk_eq : k = nv := by
                              have hc' : ¬ k % 2 ^ 32 < nv % 2 ^ 32 := hc
                              rw [Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt hnv_lt] at hc'
                              exact Nat.le_antisymm hk_le (Nat.le_of_not_lt hc')
                            clear hc
                            subst hk_eq
                            c0_hstraight
                            obtain ⟨hmask_lt, hht_len, hnum_pre⟩ := drv_init_aig_pre hs_pos hs_le
                              hs_lt64 hht0_len hnv_mod hcnt_pos hcnt_lt hnum_lt hac_lt
                            rw [haig_c0, hht_c0, hmask_lt]
                            c0_call hAigInit
                            refine ⟨hdr1, ht0, _, hht_len, by rw [hht0_len]; exact hs_le,
                              hnum_pre, by framecalc using hm_loop, ?_⟩
                            · intro m' hm'
                              c0_hstraight
                              exact drv_init_post_aigInit hp hprog_fit hwb_fit rfl rfl rfl rfl rfl
                                rfl rfl rfl rfl rfl rfl rfl rfl hcfg_tot (spec_align8_ge (4 * nv))
                                (spec_align8_ge (4 * nn)) hlc_fit hnv_lt hnn_lt hnc_lt hrt_lt hac_lt
                                hs_pos hs_le hlc_32 rfl rfl rfl rfl hcnt_pos hcnt_lt hnum_lt hab_len
                                hso0_len hlp0_len hpref hwe_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl
                                rfl rfl rfl (fun x => by
                                  dsimp only [cfg]
                                  exact Nat.lt_of_lt_of_le (bv64_pow2_mask_lt hs_pow hs_pos hs_le x)
                                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                                      (by omega : s - 1 < 2 ^ 32)]; omega))
                                (by framecalc using hm') hFits (fun h => (hNotFits h).1)
                      · -- acap/lcap join
                        intro J3 hJ3
                        c0_hstraight
                        have hlcap_raw := bv_init_lcap_raw workBase avail nv nn ac s
                          hnv_lt hnn_lt (by unfold bvDimacsBound at hac_lt; omega) (by omega)
                          hwb_fit hrem_ge haig_ht_le
                        dsimp only [nv, nn] at hlcap_raw
                        have hlcap_c0 := bv_init_lcap_c0_nat workBase avail nv nn ac s
                          hnv_lt hnn_lt (by unfold bvDimacsBound at hac_lt; omega) (by omega)
                          hwb_fit hrem_ge haig_ht_le
                        dsimp only [nv, nn] at hlcap_c0
                        c0_hsplit
                        · have hc' : 0xFFFFFFFF ≤ litsB / 4 := by
                            rw [hlcap_c0, show BitVec.toNat (4294967295 : BitVec 64) =
                              0xFFFFFFFF from rfl] at hc
                            exact hc
                          c0_hstraight
                          exact hJ3 0xFFFFFFFE _ ⟨by omega, rfl⟩
                        · have hc' : ¬ 0xFFFFFFFF ≤ litsB / 4 := by
                            rw [hlcap_c0, show BitVec.toNat (4294967295 : BitVec 64) =
                              0xFFFFFFFF from rfl] at hc
                            exact hc
                          c0_hstraight
                          rw [hlcap_raw]
                          exact hJ3 (litsB / 4) _ ⟨by omega, rfl⟩
                  · intro J_exit hJ_exit
                    c0_hstraight
                    c0_hsplit
                    · have hc_bud := hc
                      clear hc
                      c0_hstraight
                      c0_hsplit
                      · -- loop step: 8 * s <= rem / 8 ∧ s < 2^30
                        obtain ⟨p, rfl⟩ := hs_pow
                        obtain ⟨hs2_eq, hq, hpos', h2p_le, hbud'⟩ :=
                          drv_init_ht_step hfb_raw hfix_lt hrem_ge hs_le hs_lt64 hc_bud hc
                        c0_hstraight
                        rw [hs2_eq]
                        exact ih (2 * 2 ^ p) m (by omega) ⟨rfl, hq, hpos', h2p_le, hbud'⟩
                      · exact hJ_exit m rfl
                    · exact hJ_exit m rfl
            · intro J2 hJ2
              c0_hstraight
              c0_hsplit
              · c0_hstraight
                have hge : bvDimacsBound ≤ (avail.toNat - fixed) / 32 := by
                  have hsub_nat : (2 ^ 64 - fixed + avail.toNat) % 2 ^ 64 = avail.toNat - fixed :=
                    by omega
                  rw [hfb_raw, hsub_nat] at hc
                  exact hc
                exact hJ2 (bvDimacsBound - 1) m ⟨by unfold bvDimacsBound at *; omega, rfl⟩
              · c0_hstraight
                have hlt : (avail.toNat - fixed) / 32 < bvDimacsBound := by
                  have hsub_nat : (2 ^ 64 - fixed + avail.toNat) % 2 ^ 64 = avail.toNat - fixed :=
                    by omega
                  rw [hfb_raw, hsub_nat, show (2 ^ OfNat.ofNat 5 : Nat) = 32 from rfl,
                    show BitVec.toNat (268435456 : BitVec 64) = bvDimacsBound from rfl] at hc
                  exact Nat.lt_of_not_le hc
                have hcap_raw : (avail - ((128 : BitVec 64) +
                    (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At progBytes 2)) <<< OfNat.ofNat 2 +
                      (7 : BitVec 64) &&& ~~~(7 : BitVec 64)) +
                    (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At progBytes 3)) <<< OfNat.ofNat 2 +
                      (7 : BitVec 64) &&& ~~~(7 : BitVec 64)))) >>> OfNat.ofNat 5 =
                    BitVec.ofNat 64 ((avail.toNat - fixed) / 32) :=
                  bv_init_acap_raw avail nv nn hnv_lt hnn_lt hrem_ge
                rw [hcap_raw]
                exact hJ2 ((avail.toNat - fixed) / 32) m ⟨by omega, rfl⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
