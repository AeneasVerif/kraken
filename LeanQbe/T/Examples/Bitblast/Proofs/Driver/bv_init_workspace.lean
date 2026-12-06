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
public import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace_bytes
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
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

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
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

private theorem init_store_array32_shl2 {base : BitVec 64} {idx : BitVec 32}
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

private theorem bv_init_post_aigInit_join {cfg : BVWorkspaceCfg} {hdr1 : BVHdrState}
    {workBase avail progPtr : BitVec 64} {progBytes initBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {ab so0 lp0 : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    {ac s lcap atomB sliceB litsB rem fixed : Nat}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hwb_fit : workBase.toNat + avail.toNat < 2 ^ 64)
    (hinit_len : initBytes.length = avail.toNat)
    (hrem_ge : fixed + 64 ≤ avail.toNat)
    (_haig_ht_le : 8 * ac + 4 * s ≤ rem)
    (hrem_eq : rem = avail.toNat - fixed)
    (hfix_eq : fixed = 128 + atomB + sliceB)
    (hcfg_eq : cfg = BVWorkspaceCfg.mk workBase avail.toNat (u32At progBytes 2)
      (u32At progBytes 3) ac s lcap atomB sliceB
      (workBase + BitVec.ofNat 64 (128 + atomB + sliceB))
      (workBase + BitVec.ofNat 64 (128 + atomB + sliceB) + BitVec.ofNat 64 (8 * ac))
      (workBase + BitVec.ofNat 64 (128 + atomB + sliceB) + BitVec.ofNat 64 (8 * ac) +
        BitVec.ofNat 64 (4 * s))
      litsB)
    (hcfg_tot : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
      4 * cfg.ht_slots + cfg.lits_bytes = cfg.avail)
    (hab_def : atomB = align8 (4 * cfg.n_vars)) (hsb_def : sliceB = align8 (4 * cfg.n_nodes))
    (hlb_def : litsB = rem - (8 * ac + 4 * s))
    (hlc_fit : 4 * lcap ≤ litsB) (hlc_eq : lcap = min (litsB / 4) 0xFFFFFFFE)
    (hac_eq : ac = min ((avail.toNat - fixed) / 32) (bvDimacsBound - 1))
    (hs_exit : s = bvInitHtSlotsLoop rem 1)
    (hnv_lt : cfg.n_vars < 2 ^ 32) (hnn_lt : cfg.n_nodes < 2 ^ 32)
    (hnc_lt : u32At progBytes 4 < 2 ^ 32) (hrt_lt : u32At progBytes 5 < 2 ^ 32)
    (hac_lt : ac < bvDimacsBound) (hs_pos : 0 < s) (hs_le : s ≤ 2 ^ 30) (hlc_32 : lcap < 2 ^ 32)
    (hcnt_pos : 1 ≤ countAtoms progBytes cfg.n_vars)
    (hcnt_lt : countAtoms progBytes cfg.n_vars < bvDimacsBound)
    (hcnt_64 : countAtoms progBytes cfg.n_vars < 2 ^ 64)
    (hnum_lt : countAtoms progBytes cfg.n_vars - 1 < ac)
    (hab_len : ab.length = cfg.n_vars) (hso0_len : so0.length = cfg.n_nodes)
    (hlp0_len : lp0.length = lcap)
    (hpref : ∀ k < cfg.n_vars, (ab.getD k 0#32).toNat = countAtoms progBytes k)
    (hwe_eq : workBase + avail = cfg.work_base + BitVec.ofNat 64 cfg.avail)
    (h1_wb : hdr1.work_base = cfg.work_base) (h1_we : hdr1.work_end = workBase + avail)
    (h1_pp : hdr1.prog_ptr = progPtr) (h1_ab : hdr1.atom_base_ptr = cfg.work_base + 128)
    (h1_so : hdr1.slice_off_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes))
    (h1_lp : hdr1.lits_ptr = cfg.lits_ptr) (h1_nv : hdr1.n_vars = BitVec.ofNat 32 cfg.n_vars)
    (h1_nn : hdr1.n_nodes = BitVec.ofNat 32 cfg.n_nodes)
    (h1_nc : hdr1.n_cwords = BitVec.ofNat 32 (u32At progBytes 4))
    (h1_rt : hdr1.root_node = BitVec.ofNat 32 (u32At progBytes 5))
    (h1_lc : hdr1.lits_cap = BitVec.ofNat 32 lcap) (h1_ll : hdr1.lits_len = 0#32)
    (h1_mp : hdr1.marks_ptr = 0#64) (h1_ds : hdr1.dimacs_start = 0#64)
    (h1_dl : hdr1.dimacs_len = 0#32)
    (hso_bs : bytesOf (t := i32) so0 = (initBytes.drop (128 + atomB)).take (4 * cfg.n_nodes))
    (hlp_bs : bytesOf (t := i32) lp0 =
      (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s)).take (4 * lcap))
    (hm' : (bvHdrMem cfg.work_base { hdr1 with
        aig_ptr := cfg.aig_ptr,
        aig_cap := (BitVec.ofNat 64 ac).setWidth 32,
        ht_ptr := cfg.ht_ptr,
        ht_mask := BitVec.ofNat 32 (s - 1),
        num_atoms := (BitVec.ofNat 64 (countAtoms progBytes
          (BitVec.ofNat 32 (u32At progBytes 2)).toNat) - 1).setWidth 32,
        aig_len := (BitVec.ofNat 64 (countAtoms progBytes
          (BitVec.ofNat 32 (u32At progBytes 2)).toNat) - 1).setWidth 32 + 1#32,
        oom := 0#32 } ⋆
      array (t := i32) cfg.ht_ptr
        (List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32) ⋆
      bytes cfg.aig_ptr ((initBytes.drop (128 + atomB + sliceB)).take (8 * ac)) ⋆
      bytes progPtr progBytes ⋆
      array (t := i32) (cfg.work_base + 128) ab ⋆
      bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        ((initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)) ⋆
      array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
      bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * cfg.n_nodes))
        ((initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes)) ⋆
      array (t := i32) cfg.lits_ptr lp0 ⋆
      bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
        (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap)) ⋆ R) m') :
    ∃ (hdr2 : BVHdrState) (aw : List (BitVec 64)),
      hdr2.oom = 0#32 ∧
      BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr2
        ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩
        ab so0 aw (List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32) lp0 0 ∧
      (bytes progPtr progBytes ⋆
        bvBlastMem cfg hdr2 ab so0 aw
          (List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32) lp0 ⋆ R) m' ∧
      bvInitCfgExact progBytes avail.toNat cfg hdr2 ∧
      (bytes progPtr progBytes ⋆ bvHdrMem workBase hdr2 ⋆
        bytes (workBase + 128#64) (bvInitOutDataBytes progBytes avail.toNat initBytes) ⋆ R) m' := by
  cases hcfg_eq
  dsimp only at *
  let cfg : BVWorkspaceCfg := BVWorkspaceCfg.mk workBase avail.toNat (u32At progBytes 2)
    (u32At progBytes 3) ac s lcap atomB sliceB
    (workBase + BitVec.ofNat 64 (128 + atomB + sliceB))
    (workBase + BitVec.ofNat 64 (128 + atomB + sliceB) + BitVec.ofNat 64 (8 * ac))
    (workBase + BitVec.ofNat 64 (128 + atomB + sliceB) + BitVec.ofNat 64 (8 * ac) +
      BitVec.ofNat 64 (4 * s))
    litsB
  let hdrAi : BVHdrState :=
    { hdr1 with
      aig_ptr := cfg.aig_ptr
      aig_cap := (BitVec.ofNat 64 ac).setWidth 32
      ht_ptr := cfg.ht_ptr
      ht_mask := BitVec.ofNat 32 (s - 1)
      num_atoms := (BitVec.ofNat 64 (countAtoms progBytes
        (BitVec.ofNat 32 (u32At progBytes 2)).toNat) - 1).setWidth 32
      aig_len := (BitVec.ofNat 64 (countAtoms progBytes
        (BitVec.ofNat 32 (u32At progBytes 2)).toNat) - 1).setWidth 32 + 1#32
      oom := 0#32 }
  let htRep := List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32
  have hm_aig : (bytes cfg.aig_ptr ((initBytes.drop (128 + atomB + sliceB)).take (8 * ac)) ⋆
      (bvHdrMem cfg.work_base hdrAi ⋆ array (t := i32) cfg.ht_ptr htRep ⋆
       bytes progPtr progBytes ⋆ array (t := i32) (cfg.work_base + 128) ab ⋆
       bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
         ((initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)) ⋆
       array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
       bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * cfg.n_nodes))
         ((initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes)) ⋆
       array (t := i32) cfg.lits_ptr lp0 ⋆
       bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
         (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap)) ⋆ R)) m' := by
    framecalc using hm'
  clear hm'
  have hlen_aw : ((initBytes.drop (128 + atomB + sliceB)).take (8 * ac)).length = 8 * ac :=
    List.length_take_of_le (by simp only [List.length_drop, hinit_len]; omega)
  have hm_aw0 := sep_ex_l.mp (sep_mono (fun _ h =>
    bytes_to_array64 ac hlen_aw (by unfold bvDimacsBound at hac_lt; omega) h) hm_aig)
  clear hm_aig
  obtain ⟨aw, haw_ex⟩ := hm_aw0
  obtain ⟨haw_len, haw_ex⟩ := sep_pure_l.mp haw_ex
  obtain ⟨haw_bs, hm_aw⟩ := sep_pure_l.mp haw_ex
  have hlen_ap :
      ((initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)).length =
        atomB - 4 * cfg.n_vars :=
    List.length_take_of_le (by simp only [List.length_drop, hinit_len]; omega)
  have hlen_sp :
      ((initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes)).length =
        sliceB - 4 * cfg.n_nodes :=
    List.length_take_of_le (by simp only [List.length_drop, hinit_len]; omega)
  have hlen_lp :
      (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap)).length =
        litsB - 4 * lcap := by
    rw [List.length_drop, hinit_len]; omega
  have hm_pad : ((bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        ((initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)) ⋆
      bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * cfg.n_nodes))
        ((initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes)) ⋆
      bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
        (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap))) ⋆
      (bvHdrMem cfg.work_base hdrAi ⋆ array (t := i32) cfg.ht_ptr htRep ⋆
       bytes progPtr progBytes ⋆ array (t := i32) (cfg.work_base + 128) ab ⋆
       array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
       array64 cfg.aig_ptr aw ⋆ array (t := i32) cfg.lits_ptr lp0 ⋆ R)) m' := by
    framecalc using hm_aw
  have hm_pad_r := sep_mono (fun _ h =>
    let ⟨m12, m3, hu1, hd1, h12, h3⟩ := sep_iff.mp h
    let ⟨m1, m2, hu2, hd2, h1, h2⟩ := sep_iff.mp h12
    sep_iff.mpr ⟨m12, m3, hu1, hd1,
      sep_iff.mpr ⟨m1, m2, hu2, hd2, hlen_ap ▸ bytes_to_region h1, hlen_sp ▸ bytes_to_region h2⟩,
      hlen_lp ▸ bytes_to_region h3⟩)
    hm_pad
  have hm_reg : ((bvHdrMem cfg.work_base hdrAi ⋆ array (t := i32) cfg.ht_ptr htRep) ⋆
      (bytes progPtr progBytes ⋆
        array (t := i32) (cfg.work_base + 128) ab ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          (atomB - 4 * cfg.n_vars) ⋆
        array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * cfg.n_nodes))
          (sliceB - 4 * cfg.n_nodes) ⋆
        array64 cfg.aig_ptr aw ⋆ array (t := i32) cfg.lits_ptr lp0 ⋆
        region (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap)) (litsB - 4 * lcap) ⋆ R)) m' := by
    framecalc using hm_pad_r
  clear hm_pad hm_pad_r
  obtain ⟨hoom, hinv_fin, hm_blast⟩ := drv_init_post_aigInit_core
    (cfg := cfg) (hdr1 := hdr1) (ab := ab) (so0 := so0) (lp0 := lp0) (aw := aw) (R := R)
    hp hprog_fit hwb_fit rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcfg_tot
    (by dsimp only [cfg]; rw [hab_def]; exact align8_ge _)
    (by dsimp only [cfg]; rw [hsb_def]; exact align8_ge _)
    hlc_fit hnv_lt hnn_lt hnc_lt hrt_lt hac_lt hs_pos hs_le
    hlc_32 rfl rfl rfl rfl hcnt_pos hcnt_lt hnum_lt hab_len hso0_len haw_len hlp0_len hpref
    hwe_eq h1_wb h1_we h1_pp h1_ab h1_so h1_lp h1_nv h1_nn h1_nc h1_rt h1_lc h1_ll
    (fun x => by simp only [BitVec.toNat_and]; exact Nat.lt_succ_of_le Nat.and_le_right) hm_reg
  let hdr2 : BVHdrState :=
    { hdr1 with
      aig_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB)
      aig_cap := BitVec.ofNat 32 ac
      ht_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB) + BitVec.ofNat 64 (8 * ac)
      ht_mask := BitVec.ofNat 32 (s - 1)
      num_atoms := BitVec.ofNat 32 (countAtoms progBytes (u32At progBytes 2) - 1)
      aig_len := BitVec.ofNat 32 (countAtoms progBytes (u32At progBytes 2) - 1) + 1#32
      oom := 0#32 }
  have hac_sw : (BitVec.ofNat 64 ac).setWidth 32 = BitVec.ofNat 32 ac := by
    apply BitVec.eq_of_toNat_eq; unfold bvDimacsBound at hac_lt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : ac < 2 ^ 64), Nat.mod_eq_of_lt (by omega : ac < 2 ^ 32)]
  have hnum_sw : (BitVec.ofNat 64 (countAtoms progBytes
        (BitVec.ofNat 32 (u32At progBytes 2)).toNat) - 1).setWidth 32 =
      BitVec.ofNat 32 (countAtoms progBytes (u32At progBytes 2) - 1) := by
    rw [show (BitVec.ofNat 32 (u32At progBytes 2)).toNat = u32At progBytes 2 from by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv_lt]]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt hcnt_64]; exact hcnt_pos)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hcnt_64,
      Nat.mod_eq_of_lt (by unfold bvDimacsBound at hcnt_lt; omega :
        countAtoms progBytes (u32At progBytes 2) - 1 < 2 ^ 32)]
  have hhdr_eq : hdrAi = hdr2 := by
    dsimp only [hdrAi, hdr2]; rw [hac_sw, hnum_sw]
  rw [hhdr_eq] at hm_aw
  have hm_out := bytes_join_data_out (cfg := cfg)
    (hdr2 := hdr2) (progPtr := progPtr) (progBytes := progBytes) (initBytes := initBytes)
    (ab := ab) (so0 := so0) (lp0 := lp0) (aw := aw) (R := R) (m := m')
    (s := s) (lcap := lcap) (atomB := atomB) (sliceB := sliceB) (litsB := litsB)
    hwb_fit hinit_len rfl rfl rfl rfl (by dsimp only [cfg]; rw [hac_eq, hfix_eq])
    rfl rfl rfl hab_def hsb_def
    (by dsimp only [cfg]; rw [hlb_def, hrem_eq, hfix_eq]) hlc_eq
    (by dsimp only [cfg]; rw [hs_exit, hrem_eq, hfix_eq])
    rfl rfl rfl hcfg_tot (by dsimp only [cfg]; rw [hab_def]; exact align8_ge _)
    (by dsimp only [cfg]; rw [hsb_def]; exact align8_ge _) hlc_fit
    (bvInitAtomBases_eq hab_len hpref) hso_bs haw_bs hlp_bs
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s - 1 < 2 ^ 32)]; omega)
    (by framecalc using hm_aw)
  dsimp only [cfg] at hm_out
  have hex_cfg : bvInitCfgExact progBytes avail.toNat cfg hdr2 := by
    dsimp only [cfg]
    refine ⟨hab_def, hsb_def, by rw [hac_eq, hfix_eq, hab_def, hsb_def],
      by rw [hs_exit, hrem_eq, hfix_eq, hab_def, hsb_def], ?_, ?_, h1_mp, h1_ds, h1_ll, h1_dl⟩
    · rw [hlc_eq, hlb_def, hrem_eq, hfix_eq, hab_def, hsb_def, hac_eq, hs_exit, hrem_eq, hfix_eq,
        hab_def, hsb_def]
    · rw [hlb_def, hrem_eq, hfix_eq, hab_def, hsb_def, hac_eq, hs_exit, hrem_eq, hfix_eq,
        hab_def, hsb_def]
  exact ⟨hdr2, aw, hoom, hinv_fin, hm_blast, hex_cfg, hm_out⟩

private noncomputable def bvInitAbRest (progPtr : BitVec 64)
    (progBytes initBytes : List UInt8) (cfg : BVWorkspaceCfg) (hdr1 : BVHdrState)
    (so0 ht0 lp0 : List (BitVec 32)) (nv nn atomB sliceB ac s lcap : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes progPtr progBytes ⋆ bvHdrMem cfg.work_base hdr1 ⋆
    bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * nv))
      ((initBytes.drop (128 + 4 * nv)).take (atomB - 4 * nv)) ⋆
    array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
    bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * nn))
      ((initBytes.drop (128 + atomB + 4 * nn)).take (sliceB - 4 * nn)) ⋆
    bytes cfg.aig_ptr ((initBytes.drop (128 + atomB + sliceB)).take (8 * ac)) ⋆
    array (t := i32) cfg.ht_ptr ht0 ⋆ array (t := i32) cfg.lits_ptr lp0 ⋆
    bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
      (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap)) ⋆ R

private theorem bv_init_hdr1_struct_eq (workBase avail progPtr : BitVec 64)
    (cfg : BVWorkspaceCfg) (hdr0 : BVHdrState) (nv nn nc rt : Nat) (hdr1 : BVHdrState)
    (h1 : hdr1 =
      { hdr0 with
        work_base := workBase, work_end := workBase + avail, prog_ptr := progPtr,
        atom_base_ptr := workBase + 128,
        slice_off_ptr := cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes),
        lits_ptr := cfg.lits_ptr, marks_ptr := (0 : BitVec 64), dimacs_start := (0 : BitVec 64),
        n_vars := BitVec.ofNat 32 nv, n_nodes := BitVec.ofNat 32 nn,
        n_cwords := BitVec.ofNat 32 nc, root_node := BitVec.ofNat 32 rt,
        lits_len := (0 : BitVec 32), lits_cap := BitVec.ofNat 32 cfg.lits_cap,
        dimacs_len := (0 : BitVec 32) }) :
    ({ work_base := workBase, work_end := workBase + avail, prog_ptr := progPtr,
       aig_ptr := hdr0.aig_ptr, ht_ptr := hdr0.ht_ptr, atom_base_ptr := workBase + 128,
       slice_off_ptr := cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes),
       lits_ptr := cfg.lits_ptr, marks_ptr := (0 : BitVec 64), dimacs_start := (0 : BitVec 64),
       n_vars := BitVec.ofNat 32 nv, n_nodes := BitVec.ofNat 32 nn,
       n_cwords := BitVec.ofNat 32 nc, root_node := BitVec.ofNat 32 rt,
       num_atoms := hdr0.num_atoms, aig_len := hdr0.aig_len, aig_cap := hdr0.aig_cap,
       ht_mask := hdr0.ht_mask, lits_len := (0 : BitVec 32),
       lits_cap := BitVec.ofNat 32 cfg.lits_cap, oom := hdr0.oom,
       dimacs_len := (0 : BitVec 32) } : BVHdrState) = hdr1 := h1.symm

local macro "bv_init_st " hm:ident slem:term : tactic =>
  `(tactic| (refine FC.Head.head_wp_store rfl rfl ($slem _ $hm) fun _ $hm => ?_; c0_hstraight))

local macro "bv_init_hdr " hm:ident : tactic => `(tactic| (
  bv_init_st $hm store_hdr_work_base
  bv_init_st $hm store_hdr_work_end_ofNat
  bv_init_st $hm store_hdr_prog_ptr_ofNat
  bv_init_st $hm store_hdr_atom_base_ptr_ofNat
  bv_init_st $hm store_hdr_slice_off_ptr_ofNat
  bv_init_st $hm store_hdr_lits_ptr_ofNat
  bv_init_st $hm store_hdr_marks_ptr_ofNat
  bv_init_st $hm store_hdr_dimacs_start_ofNat
  bv_init_st $hm store_hdr_n_vars_ofNat
  bv_init_st $hm store_hdr_n_nodes_ofNat
  bv_init_st $hm store_hdr_n_cwords_ofNat
  bv_init_st $hm store_hdr_root_node_ofNat
  bv_init_st $hm store_hdr_lits_len_ofNat
  bv_init_st $hm store_hdr_lits_cap_ofNat))

/-- Exact-bytes WP soundness proof for `bv_init_workspace`, preserving every untouched byte
slice of `initBytes` and joining the `[workBase + 128, workBase + avail)` output bytes into
`bvInitOutDataBytes progBytes avail.toNat initBytes`. -/
public theorem bv_init_workspace_bytes_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hCount : Γ.Has "bv_count_atoms" bvCountAtomsSpec)
    (hAigInit : Γ.Has "bv_aig_init" bvAigInitSpec)
    (workBase avail progPtr : BitVec 64)
    (progBytes initBytes : List UInt8) (vars : BinTree VarEntry)
    (cwords : BinTree Nat) (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hwb_fit : workBase.toNat + avail.toNat < 2 ^ 64)
    (hinit_len : initBytes.length = avail.toNat)
    (hm : (bytes progPtr progBytes ⋆ bytes workBase initBytes ⋆ R) m)
    (hFits : bvInitFitsCond progBytes avail.toNat →
      ∀ (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
        (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
        (htSlots litsPool : List (BitVec 32)) (m' : Mem 64),
        cfg.work_base = workBase →
        cfg.avail = avail.toNat →
        hdr.oom = 0#32 →
        BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr
          ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩
          atomBases sliceOffs aigWords htSlots litsPool 0 →
        (bytes progPtr progBytes ⋆
          bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m' →
        128 ≤ avail.toNat →
        bvInitCfgExact progBytes avail.toNat cfg hdr →
        (bytes progPtr progBytes ⋆ bvHdrMem workBase hdr ⋆
          bytes (workBase + 128#64) (bvInitOutDataBytes progBytes avail.toNat initBytes) ⋆ R) m' →
        Q (true, ⟨⟩) m')
    (hNotFits : ¬ bvInitFitsCond progBytes avail.toNat → Q (false, ⟨⟩) m) :
    Func.wp Γ bv_init_workspace_body ⟨workBase, workBase, avail, progPtr, ()⟩ m Q X := by
  have hm_bytes : (bytes progPtr progBytes ⋆ (bytes workBase initBytes ⋆ R)) m := by framecalc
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
    exact hNotFits hnf
  · have hav_ge : 128 ≤ avail.toNat := by
      have hc' : ¬ avail.toNat < 128 := hc
      omega
    clear hc
    c0_hstraight; c0_hcall hRead
    refine ⟨progBytes, _, hprog_fit, by simp [BitVec.toNat_ofNat]; omega, hm_bytes, ?_⟩
    c0_hstraight; c0_hcall hRead
    refine ⟨progBytes, _, hprog_fit, by simp [BitVec.toNat_ofNat]; omega, hm_bytes, ?_⟩
    c0_hstraight; c0_hcall hRead
    refine ⟨progBytes, _, hprog_fit, by simp [BitVec.toNat_ofNat]; omega, hm_bytes, ?_⟩
    c0_hstraight; c0_hcall hRead
    refine ⟨progBytes, _, hprog_fit, by simp [BitVec.toNat_ofNat]; omega, hm_bytes, ?_⟩
    c0_hstraight
    rw [show BitVec.toNat (2 : BitVec 64) = 2 from rfl,
      show BitVec.toNat (3 : BitVec 64) = 3 from rfl,
      show BitVec.toNat (4 : BitVec 64) = 4 from rfl,
      show BitVec.toNat (5 : BitVec 64) = 5 from rfl]
    let nv := u32At progBytes 2
    let nn := u32At progBytes 3
    let nc := u32At progBytes 4
    let rt := u32At progBytes 5
    have hnv_lt : nv < 2 ^ 32 := u32At_lt progBytes 2
    have hnn_lt : nn < 2 ^ 32 := u32At_lt progBytes 3
    have hnc_lt : nc < 2 ^ 32 := u32At_lt progBytes 4
    have hrt_lt : rt < 2 ^ 32 := u32At_lt progBytes 5
    c0_hcall hCount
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
          exact hNotFits hnf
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
            exact hNotFits hnf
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
                exact hNotFits hnf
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
                    4 * s ≤ rem / 2 ∧ bvInitHtSlotsLoop rem s = bvInitHtSlotsLoop rem 1)
                  ?_ ?_
                · intro J2 hJ2
                  c0_hstraight
                  exact hJ2 1 m ⟨rfl, ⟨0, rfl⟩, by decide, by decide, by omega, rfl⟩
                · intro J2 s ml ⟨hml, hs_pow, hs_pos, hs_le, hs_bud, hs_loop⟩ ih
                  subst ml
                  have hs_lt64 : s < 2 ^ 64 := by omega
                  c0_hsteps_nogrp
                  refine wp_join0 (fun ml' => ml' = m ∧ ¬ (8 * s ≤ rem / 2 ∧ s < 2 ^ 30)) ?_ ?_
                  · intro J_after ml' ⟨hml', hnot_step⟩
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
                          { work_base := workBase, avail := avail.toNat, n_vars := nv,
                            n_nodes := nn, aig_cap := ac, ht_slots := s, lits_cap := lcap,
                            atom_bytes := atomB, slice_bytes := sliceB,
                            aig_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB),
                            ht_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB) +
                              BitVec.ofNat 64 (8 * ac),
                            lits_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB) +
                              BitVec.ofNat 64 (8 * ac) + BitVec.ofNat 64 (4 * s),
                            lits_bytes := litsB }
                        have hcfg_tot : 128 + cfg.atom_bytes + cfg.slice_bytes +
                            8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes = cfg.avail := by
                          dsimp only [cfg, atomB, sliceB, litsB, rem, fixed]; omega
                        obtain ⟨hdr0, ab0, so0, ht0, lp0, hab0_len, hso0_len, hht0_len,
                            hlp0_len, hso_bs, hlp_bs, hm_split⟩ :=
                          bytes_split_initWorkspace_sep cfg initBytes
                            (bytes progPtr progBytes ⋆ R) m
                            hwb_fit hinit_len hcfg_tot
                            (spec_align8_ge (4 * nv)) (spec_align8_ge (4 * nn))
                            hlc_fit rfl rfl rfl (by framecalc using hm)
                        clear hm hm_bytes
                        have hm := hm_split
                        clear hm_split
                        simp only [sep_assoc] at hm
                        bv_init_hdr hm
                        refine FC.Head.head_wp_store rfl rfl (store_hdr_dimacs_len_ofNat _ hm)
                          fun m hm => ?_; c0_hstraight
                        refine FC.Head.head_wp_load rfl (load_hdr_atom_base_ptr_ofNat hm) ?_
                        c0_hstraight
                        dsimp -zeta only [Arg.val] at hm ⊢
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
                        rw [bv_init_hdr1_struct_eq workBase avail progPtr cfg hdr0 nv nn nc rt hdr1
                          (by dsimp only [hdr1, cfg])] at hm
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
                              bvInitAbRest progPtr progBytes initBytes cfg hdr1 so0 ht0
                                lp0 nv nn atomB sliceB ac s lcap R) ml) ?_ ?_
                        · intro J4 hJ4; c0_hstraight
                          exact hJ4 (0, ab0) m ⟨Nat.zero_le _, hab0_len,
                            fun _ hk => absurd hk (Nat.not_lt_zero _),
                            by unfold bvInitAbRest; framecalc using hm⟩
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
                            have hk_len_sw :
                                (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat < ab.length := by
                              rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
                              rw [hab_len]; exact hk_lt
                            refine FC.Head.head_wp_store rfl rfl
                              (c0_store_array (w := 4) _ hm_loop hk_len_sw rfl (by decide))
                              fun _ hm => ?_
                            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hm
                            dsimp only [Arg.val] at hm
                            c0_hstraight
                            c0_hcall hRead
                            refine ⟨progBytes, _, hprog_fit,
                              by rw [hk_idx_eq]; exact hk_w_fit,
                              by unfold bvInitAbRest at hm; framecalc using hm, ?_⟩
                            c0_hstraight
                            dsimp only
                            rw [hk_eq32, hk_idx_eq, hca_k1]
                            exact ih_ab (k + 1, ab') _ (by omega)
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
                            c0_hcall hAigInit
                            refine ⟨hdr1, ht0, _, hht_len, by rw [hht0_len]; exact hs_le, hnum_pre,
                              by unfold bvInitAbRest at hm_loop; framecalc using hm_loop, ?_⟩
                            · intro m' hm'
                              c0_hstraight
                              have hs_exit : s = bvInitHtSlotsLoop rem 1 := by
                                rw [← hs_loop]
                                unfold bvInitHtSlotsLoop
                                split
                                · rename_i hstep
                                  exact absurd ⟨hstep.1, hstep.2.1⟩ hnot_step
                                · rfl
                              obtain ⟨hdr2, aw, hoom, hinv_fin, hm_blast, hex_cfg, hm_out⟩ :=
                                bv_init_post_aigInit_join (cfg := cfg) (hdr1 := hdr1) (m' := m')
                                  hp hprog_fit hwb_fit hinit_len hrem_ge haig_ht_le rfl rfl
                                  rfl hcfg_tot rfl rfl rfl hlc_fit hlc_eq hac_eq hs_exit hnv_lt
                                  hnn_lt hnc_lt hrt_lt hac_lt hs_pos hs_le hlc_32 hcnt_pos hcnt_lt
                                  hcnt_64 hnum_lt hab_len hso0_len hlp0_len hpref hwe_eq rfl rfl
                                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hso_bs
                                  hlp_bs (by framecalc using hm')
                              exact hFits ⟨hrem_ge, hac_eq ▸ hnum_lt⟩ cfg hdr2 ab so0 aw
                                (List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32) lp0 m'
                                rfl rfl hoom hinv_fin hm_blast hav_ge hex_cfg hm_out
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
                      · -- loop step: 8 * s <= rem / 2 ∧ s < 2^30
                        obtain ⟨p, rfl⟩ := hs_pow
                        obtain ⟨hs2_eq, hq, hpos', h2p_le, hbud'⟩ :=
                          drv_init_ht_step hfb_raw hfix_lt hrem_ge hs_le hs_lt64 hc_bud hc
                        have h8s : 8 * 2 ^ p ≤ rem / 2 := by omega
                        have hlt30 : 2 ^ p < 2 ^ 30 := by
                          rw [Nat.mod_eq_of_lt hs_lt64,
                            show BitVec.toNat (1073741824 : BitVec 64) = 2 ^ 30 from rfl] at hc
                          exact hc
                        have hs_loop' : bvInitHtSlotsLoop rem (2 * 2 ^ p) =
                            bvInitHtSlotsLoop rem 1 := by
                          rw [← hs_loop]
                          conv => rhs; unfold bvInitHtSlotsLoop
                          split
                          · rfl
                          · rename_i hc_if; exact absurd ⟨h8s, hlt30, hs_pos⟩ hc_if
                        c0_hstraight
                        rw [hs2_eq]
                        exact ih (2 * 2 ^ p) m (by omega) ⟨rfl, hq, hpos', h2p_le, hbud', hs_loop'⟩
                      · refine hJ_exit m ⟨rfl, fun ⟨_, hlt30⟩ => hc ?_⟩
                        rw [Nat.mod_eq_of_lt hs_lt64,
                          show BitVec.toNat (1073741824 : BitVec 64) = 2 ^ 30 from rfl]
                        exact hlt30
                    · refine hJ_exit m ⟨rfl, fun ⟨h8s, _⟩ => hc ?_⟩
                      have hsub_nat : (2 ^ 64 - fixed + avail.toNat) % 2 ^ 64 = rem := by
                        dsimp only [rem, fixed, atomB, sliceB, nv, nn] at hfix_lt hrem_ge ⊢; omega
                      rw [hfb_raw, hsub_nat, Nat.mod_eq_of_lt hs_lt64,
                        show (2 ^ OfNat.ofNat 3 : Nat) = 8 from rfl,
                        show (2 ^ OfNat.ofNat 1 : Nat) = 2 from rfl,
                        Nat.mod_eq_of_lt (by omega : s * 8 < 2 ^ 64)]
                      omega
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

/-- Canonical `Func.wp` soundness proof for `bv_init_workspace` against `bvInitWorkspaceSpec`. -/
public theorem bv_init_workspace_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hCount : Γ.Has "bv_count_atoms" bvCountAtomsSpec)
    (hAigInit : Γ.Has "bv_aig_init" bvAigInitSpec) :
    bvInitWorkspaceSpec.Le (Func.wp Γ bv_init_workspace_body) := by
  rintro ⟨workBase, workBase', avail, progPtr, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, h_eq, hp, hprog_fit, hwb_fit, hm, hFits, hNotFits⟩
  subst workBase'
  have hm_reg : (region workBase avail.toNat ⋆ (bytes progPtr progBytes ⋆ R)) m := sep_ac hm
  obtain ⟨initBytes, hinit_len, hm_bytes⟩ := region_sep_elim hm_reg
  have hm_b : (bytes progPtr progBytes ⋆ bytes workBase initBytes ⋆ R) m := sep_ac hm_bytes
  refine bv_init_workspace_bytes_wp Γ hRead hCount hAigInit workBase avail progPtr progBytes
    initBytes vars cwords nodes prog R m Q X hp hprog_fit hwb_fit hinit_len hm_b ?_ ?_
  · intro hfc cfg hdr ab so aw ht lp m' hwb hav hoom hinv hm' _ _ _
    exact hFits hfc cfg hdr ab so aw ht lp m' hwb hav hoom hinv hm'
  · intro hnf
    exact (hNotFits hnf).2

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
