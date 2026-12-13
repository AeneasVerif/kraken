/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

/-!
# Shared FrameCalc Helpers & Foundational Primitive WP Proofs (`Cpc.Proofs.Validate.Base`)

Proves `<= std3` (`set_option framecalc.check true`, `0` `maxHeartbeats` bumps):
1. `BitVec 64` 8-byte alignment, wraparound-guard, and `c0_record_bytes!` focus lemmas over
   `bytes` and `cpcBufs`.
2. WP soundness theorems for 11 foundational leaf/loop functions:
   `cpc_rd_u8`, `cpc_rd_u32`, `cpc_rd_u64`, `cpc_clear_facts`, `cpc_zero_u32`,
   `cpc_check_zero_bytes`, `cpc_sort_pack`, `cpc_node_addr`, `cpc_node_spack`,
   `cpc_local_pool_base`, and `cpc_op_child_at`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. `BitVec` Alignment, Wraparound, and `c0_record_bytes!` Slice Focus Helpers -/

public theorem ult_sub_max_false_toNat {ptr len : BitVec 64}
    (h : ((0xFFFFFFFFFFFFFFFF#64 - ptr).ult len) = false) :
    ptr.toNat + len.toNat < 2 ^ 64 := by
  have hp := ptr.isLt
  have hl := len.isLt
  have hsub : (0xFFFFFFFFFFFFFFFF#64 - ptr).toNat = 2 ^ 64 - 1 - ptr.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]; omega)),
      show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hsub] at h
  omega

public theorem bv64_align8_eq {x : BitVec 64} (hx : x.toNat + 7 < 2 ^ 64) :
    (x + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 x.toNat) := by
  have hadd : (x + 7#64).toNat = x.toNat + 7 := bv64_add_toNat (by
    rw [show (7#64 : BitVec 64).toNat = 7 from rfl]; exact hx)
  have hal_lt : Wire.align8 x.toNat < 2 ^ 64 := by
    unfold Wire.align8; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hadd, bv64_ofNat_toNat_of_lt hal_lt]
  have hy : x.toNat + 7 < 2 ^ 64 := hx
  have hrhs : Wire.align8 x.toNat = ((x.toNat + 7) / 8) * 8 := rfl
  rw [hrhs]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi64 : 64 ≤ i
  · have hyBit : (x.toNat + 7).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hi64)
    have hrBit : (((x.toNat + 7) / 8) * 8).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self (x.toNat + 7) 8)
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hi64))
    rw [hyBit, hrBit, Bool.false_and]
  · by_cases hi3 : i < 3
    · have hmBit : ((0xFFFFFFFFFFFFFFF8#64 : BitVec 64).toNat).testBit i = false := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
      have hrBit : (((x.toNat + 7) / 8) * 8).testBit i = false := by
        have hsh : ((x.toNat + 7) / 8) * 8 = ((x.toNat + 7) / 8) <<< 3 := by
          rw [Nat.shiftLeft_eq]
        rw [hsh, Nat.testBit_shiftLeft]
        simp [Nat.not_le.mpr hi3]
      rw [hmBit, hrBit, Bool.and_false]
    · have hge3 : 3 ≤ i := Nat.le_of_not_lt hi3
      have hlt64 : i < 64 := Nat.lt_of_not_le hi64
      have hmBit : ((0xFFFFFFFFFFFFFFF8#64 : BitVec 64).toNat).testBit i = true := by
        change (0xFFFFFFFFFFFFFFF8#64 : BitVec 64).getLsbD i = true
        have h1 : (0xFFFFFFFFFFFFFFF8#64 : BitVec 64) = ~~~7#64 := rfl
        have h7 : (7#64 : BitVec 64).getLsbD i = false := by
          simp only [BitVec.getLsbD_ofNat, hlt64, decide_true, Bool.true_and]
          apply Nat.testBit_lt_two_pow
          exact Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
            (Nat.pow_le_pow_right (by decide) hge3)
        rw [h1, BitVec.getLsbD_not]
        simp only [hlt64, decide_true, Bool.true_and, h7]
        rfl
      have hsh : ((x.toNat + 7) / 8) * 8 = ((x.toNat + 7) >>> 3) <<< 3 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      rw [hmBit, Bool.and_true, hsh, Nat.testBit_shiftLeft,
        decide_eq_true hge3, Bool.true_and, Nat.testBit_shiftRight,
        Nat.add_sub_cancel' hge3]

public theorem bv32_sw64_shl4_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x) <<< 4#64 = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [BitVec.shiftLeft_eq', show (4#64 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq,
    bv64_ofNat_toNat_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

public theorem bv32_sw64_shl2_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x) <<< 2#64 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [BitVec.shiftLeft_eq', show (2#64 : BitVec 64).toNat = 2 from rfl,
    BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq,
    bv64_ofNat_toNat_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

public theorem bv32_sw64_shl3_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x) <<< 3#64 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [BitVec.shiftLeft_eq', show (3#64 : BitVec 64).toNat = 3 from rfl,
    BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq,
    bv64_ofNat_toNat_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

public theorem bv64_shl2_eq {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    x <<< 2#64 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', show (2#64 : BitVec 64).toNat = 2 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv64_ofNat_toNat_of_lt hx,
    Nat.mod_eq_of_lt (by omega)]
  omega

public theorem bv64_hdr_off3_eq (a b c : BitVec 32) :
    (64 : Val i64) + ((BitVec.setWidth 64 a + BitVec.setWidth 64 b + BitVec.setWidth 64 c) <<<
      (4 : Val i64)) =
    BitVec.ofNat 64 (64 + 16 * (a.toNat + b.toNat + c.toNat)) := by
  change 64#64 + ((BitVec.setWidth 64 a + BitVec.setWidth 64 b + BitVec.setWidth 64 c) <<<
    4#64) = _
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hab : (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
    rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat]
  have habc :
      (BitVec.setWidth 64 a + BitVec.setWidth 64 b + BitVec.setWidth 64 c).toNat =
        a.toNat + b.toNat + c.toNat := by
    rw [bv64_add_toNat (by rw [hab, bv32_setWidth64_toNat]; omega), hab, bv32_setWidth64_toNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', show (4#64 : BitVec 64).toNat = 4 from rfl]
  have hsh :
      ((BitVec.setWidth 64 a + BitVec.setWidth 64 b + BitVec.setWidth 64 c) <<< (4 : Nat)).toNat =
        16 * (a.toNat + b.toNat + c.toNat) := by
    rw [BitVec.toNat_shiftLeft, habc, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
  rw [bv64_add_toNat (by rw [h64, hsh]; omega), h64, hsh, bv64_ofNat_toNat_of_lt (by omega)]

public theorem bytes_focus_probHdr {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hlen : 64 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes base (probHdrAt bs).toBytes ⋆
      (bytes (base + 64#64) (bs.drop 64) ⋆ R)) m := by
  rw [bytes_prefix_rw base bs (probHdrAt bs).toBytes 64 hlen hfit (probHdrAt_toBytes hlen).symm,
    sep_assoc] at hm
  exact hm

public theorem bytes_focus_certHdr {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hlen : 64 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes base (certHdrAt bs).toBytes ⋆
      (bytes (base + 64#64) (bs.drop 64) ⋆ R)) m := by
  rw [bytes_prefix_rw base bs (certHdrAt bs).toBytes 64 hlen hfit (certHdrAt_toBytes hlen).symm,
    sep_assoc] at hm
  exact hm

public theorem bytes_focus_sortRec {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : off + 16 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes (base + BitVec.ofNat 64 off) (sortRecAt bs off).toBytes ⋆
      (bytes base (bs.take off) ⋆
       bytes (base + BitVec.ofNat 64 (off + 16)) (bs.drop (off + 16)) ⋆ R)) m := by
  rw [bytes_slice_rw base bs (sortRecAt bs off).toBytes off 16 hlen hfit
    (sortRecAt_toBytes hlen).symm] at hm
  framecalc using hm

public theorem bytes_focus_symRec {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : off + 16 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes (base + BitVec.ofNat 64 off) (symRecAt bs off).toBytes ⋆
      (bytes base (bs.take off) ⋆
       bytes (base + BitVec.ofNat 64 (off + 16)) (bs.drop (off + 16)) ⋆ R)) m := by
  rw [bytes_slice_rw base bs (symRecAt bs off).toBytes off 16 hlen hfit
    (symRecAt_toBytes hlen).symm] at hm
  framecalc using hm

public theorem bytes_focus_nodeRec {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : off + 16 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes (base + BitVec.ofNat 64 off) (nodeRecAt bs off).toBytes ⋆
      (bytes base (bs.take off) ⋆
       bytes (base + BitVec.ofNat 64 (off + 16)) (bs.drop (off + 16)) ⋆ R)) m := by
  rw [bytes_slice_rw base bs (nodeRecAt bs off).toBytes off 16 hlen hfit
    (nodeRecAt_toBytes hlen).symm] at hm
  framecalc using hm

public theorem bytes_focus_stepHdr {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : off + 16 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes (base + BitVec.ofNat 64 off) (stepHdrAt bs off).toBytes ⋆
      (bytes base (bs.take off) ⋆
       bytes (base + BitVec.ofNat 64 (off + 16)) (bs.drop (off + 16)) ⋆ R)) m := by
  rw [bytes_slice_rw base bs (stepHdrAt bs off).toBytes off 16 hlen hfit
    (stepHdrAt_toBytes hlen).symm] at hm
  framecalc using hm

public theorem cpcBufs_in0 {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    (bytes in0Ptr in0 ⋆ (if isCert then bytes certPtr cert ⋆ R else R)) m := by
  cases isCert <;> simpa [cpcBufs, sep_assoc] using hm

public theorem cpcBufs_cert {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hc : isCert = true) (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := by
  subst hc
  unfold cpcBufs at hm
  simp only [↓reduceIte] at hm
  framecalc using hm

/-! ### Section Bounds Consequences of `RawProbFramed` / `RawCertFramed` / `RawDagFramed` -/

private theorem align8_mod4 (n : Nat) : Wire.align8 n % 4 = 0 := by
  have h8 := Wire.align8_mod n
  omega

private theorem probHeader_layout_props (ph : ProbHeader) :
    let lay := ph.layout
    lay.sortOff = 64 ∧
    lay.symOff = 64 + 16 * ph.nSorts.toNat ∧
    lay.nodeOff = 64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat) ∧
    lay.poolOff = 64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat + ph.nNodes.toNat) ∧
    lay.poolOff % 4 = 0 ∧
    lay.poolOff + 4 * ph.nPool.toNat ≤ lay.litOff ∧
    lay.litOff = Wire.align8 (lay.poolOff + 4 * ph.nPool.toNat) ∧
    lay.assertOff = lay.litOff + 8 * ph.nLit.toNat ∧
    lay.assertOff % 4 = 0 ∧
    lay.assertOff + 4 * ph.nAsserts.toNat ≤ lay.lemmaOff ∧
    lay.lemmaOff = Wire.align8 (lay.assertOff + 4 * ph.nAsserts.toNat) ∧
    lay.lemmaOff % 4 = 0 ∧
    lay.lemmaOff + 4 * ph.nLemmas.toNat ≤ lay.totalBytes ∧
    lay.dtOff = Wire.align8 (lay.lemmaOff + 4 * ph.nLemmas.toNat) := by
  dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  have hs : Wire.align8 (64 + ph.nSorts.toNat * 16) = 64 + 16 * ph.nSorts.toNat := by
    simp only [Wire.align8]; omega
  have hy : Wire.align8 (64 + 16 * ph.nSorts.toNat + ph.nSyms.toNat * 16) =
      64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat) := by
    simp only [Wire.align8]; omega
  have hn : Wire.align8 (64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat) + ph.nNodes.toNat * 16) =
      64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat + ph.nNodes.toNat) := by
    simp only [Wire.align8]; omega
  rw [hs, hy, hn]
  have hl : Wire.align8 (Wire.align8
      (64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat + ph.nNodes.toNat) +
      ph.nPool.toNat * 4) + ph.nLit.toNat * 8) =
      Wire.align8 (64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat + ph.nNodes.toNat) +
        ph.nPool.toNat * 4) + 8 * ph.nLit.toNat := by
    simp only [Wire.align8]; omega
  rw [hl]
  simp only [Nat.mul_comm _ 4]
  let pOff := 64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat + ph.nNodes.toNat)
  have hm_p : pOff % 4 = 0 := by dsimp only [pOff]; omega
  have hm_l : (Wire.align8 (pOff + 4 * ph.nPool.toNat) + 8 * ph.nLit.toNat) % 4 = 0 := by
    have h1 := align8_mod4 (pOff + 4 * ph.nPool.toNat)
    omega
  have hlemLeDt : Wire.align8 (Wire.align8 (pOff + 4 * ph.nPool.toNat) + 8 * ph.nLit.toNat +
      4 * ph.nAsserts.toNat) + 4 * ph.nLemmas.toNat ≤
      Wire.align8 (Wire.align8 (Wire.align8 (pOff + 4 * ph.nPool.toNat) + 8 * ph.nLit.toNat +
        4 * ph.nAsserts.toNat) + 4 * ph.nLemmas.toNat) := Wire.align8_ge _
  have hdtLeTot : Wire.align8 (Wire.align8 (Wire.align8 (pOff + 4 * ph.nPool.toNat) +
      8 * ph.nLit.toNat + 4 * ph.nAsserts.toNat) + 4 * ph.nLemmas.toNat) ≤
      Wire.align8 (Wire.align8 (Wire.align8 (Wire.align8 (pOff + 4 * ph.nPool.toNat) +
        8 * ph.nLit.toNat + 4 * ph.nAsserts.toNat) + 4 * ph.nLemmas.toNat) + 4 * ph.nDt.toNat) :=
    Nat.le_trans (Nat.le_add_right _ _) (Wire.align8_ge _)
  refine ⟨trivial, trivial, trivial, trivial, hm_p, Wire.align8_ge _, trivial, trivial, hm_l,
    Wire.align8_ge _, trivial, align8_mod4 _, Nat.le_trans hlemLeDt hdtLeTot, trivial⟩

public theorem probLayout_bounds {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := (probHdrAt in0).toWire
    let lay := ph.layout
    lay.sortOff = 64 ∧
    lay.symOff = 64 + 16 * ph.nSorts.toNat ∧
    lay.nodeOff = 64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat) ∧
    lay.poolOff = 64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat + ph.nNodes.toNat) ∧
    lay.poolOff % 4 = 0 ∧
    lay.poolOff + 4 * ph.nPool.toNat ≤ lay.litOff ∧
    lay.litOff = Wire.align8 (lay.poolOff + 4 * ph.nPool.toNat) ∧
    lay.assertOff = lay.litOff + 8 * ph.nLit.toNat ∧
    lay.assertOff % 4 = 0 ∧
    lay.assertOff + 4 * ph.nAsserts.toNat ≤ lay.lemmaOff ∧
    lay.lemmaOff = Wire.align8 (lay.assertOff + 4 * ph.nAsserts.toNat) ∧
    lay.lemmaOff % 4 = 0 ∧
    lay.lemmaOff + 4 * ph.nLemmas.toNat ≤ lay.totalBytes ∧
    lay.dtOff = Wire.align8 (lay.lemmaOff + 4 * ph.nLemmas.toNat) ∧
    lay.totalBytes ≤ in0.length := by
  dsimp only
  rcases hpf with ⟨_, _, _, _, _, _, _, htotLen, _, _, _⟩
  rcases probHeader_layout_props (probHdrAt in0).toWire with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, by omega⟩

public theorem probLayout_dt_bounds {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := (probHdrAt in0).toWire
    let lay := ph.layout
    lay.dtOff % 8 = 0 ∧
    lay.dtOff % 4 = 0 ∧
    lay.lemmaOff + 4 * ph.nLemmas.toNat ≤ lay.dtOff ∧
    lay.dtOff + 4 * ph.nDt.toNat ≤ lay.totalBytes ∧
    lay.totalBytes = Wire.align8 (lay.dtOff + 4 * ph.nDt.toNat) ∧
    lay.totalBytes ≤ in0.length := by
  dsimp only
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  have hdt8 : (probHdrAt in0).toWire.layout.dtOff % 8 = 0 := Wire.align8_mod _
  have hdt4 : (probHdrAt in0).toWire.layout.dtOff % 4 = 0 := by omega
  have hlemLeDt : (probHdrAt in0).toWire.layout.lemmaOff +
      4 * (probHdrAt in0).toWire.nLemmas.toNat ≤ (probHdrAt in0).toWire.layout.dtOff := by
    rw [hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Wire.align8_ge _
  have htotEq : (probHdrAt in0).toWire.layout.totalBytes =
      Wire.align8 ((probHdrAt in0).toWire.layout.dtOff + 4 * (probHdrAt in0).toWire.nDt.toNat) := by
    simp only [ProbHeader.layout, Nat.mul_comm _ 4]
  have hdtLeTot : (probHdrAt in0).toWire.layout.dtOff + 4 * (probHdrAt in0).toWire.nDt.toNat ≤
      (probHdrAt in0).toWire.layout.totalBytes := by
    rw [htotEq]; exact Wire.align8_ge _
  exact ⟨hdt8, hdt4, hlemLeDt, hdtLeTot, htotEq, hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem certHeader_layout_props (ch : CertHeader) :
    let lay := ch.layout
    lay.sortXOff = 64 ∧
    lay.symXOff = 64 + 16 * ch.nSortsX.toNat ∧
    lay.nodeXOff = 64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat) ∧
    lay.poolXOff = 64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat + ch.nNodesX.toNat) ∧
    lay.poolXOff % 4 = 0 ∧
    lay.poolXOff + 4 * ch.nPoolX.toNat ≤ lay.litXOff ∧
    lay.litXOff = Wire.align8 (lay.poolXOff + 4 * ch.nPoolX.toNat) ∧
    lay.stepOff = lay.litXOff + 8 * ch.nLitX.toNat ∧
    lay.stepOff % 4 = 0 ∧
    lay.stepOff + 4 * ch.stepWords.toNat ≤ lay.auxOff ∧
    lay.auxOff = Wire.align8 (lay.stepOff + 4 * ch.stepWords.toNat) ∧
    lay.auxOff + ch.auxBytes.toNat ≤ lay.totalBytes ∧
    lay.totalBytes = Wire.align8 (lay.auxOff + ch.auxBytes.toNat) := by
  dsimp only [CertHeader.layout, certHeaderBytes, recordBytes]
  have hs : Wire.align8 (64 + ch.nSortsX.toNat * 16) = 64 + 16 * ch.nSortsX.toNat := by
    simp only [Wire.align8]; omega
  have hy : Wire.align8 (64 + 16 * ch.nSortsX.toNat + ch.nSymsX.toNat * 16) =
      64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat) := by
    simp only [Wire.align8]; omega
  have hn : Wire.align8 (64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat) + ch.nNodesX.toNat * 16) =
      64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat + ch.nNodesX.toNat) := by
    simp only [Wire.align8]; omega
  rw [hs, hy, hn]
  have hl : Wire.align8 (Wire.align8
      (64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat + ch.nNodesX.toNat) +
      ch.nPoolX.toNat * 4) + ch.nLitX.toNat * 8) =
      Wire.align8 (64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat + ch.nNodesX.toNat) +
        ch.nPoolX.toNat * 4) + 8 * ch.nLitX.toNat := by
    simp only [Wire.align8]; omega
  rw [hl]
  simp only [Nat.mul_comm _ 4]
  let pOff := 64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat + ch.nNodesX.toNat)
  have hm_p : pOff % 4 = 0 := by dsimp only [pOff]; omega
  have hm_l : (Wire.align8 (pOff + 4 * ch.nPoolX.toNat) + 8 * ch.nLitX.toNat) % 4 = 0 := by
    have h1 := align8_mod4 (pOff + 4 * ch.nPoolX.toNat)
    omega
  refine ⟨trivial, trivial, trivial, trivial, hm_p, Wire.align8_ge _, trivial, trivial, hm_l,
    Wire.align8_ge _, trivial, Wire.align8_ge _, trivial⟩

public theorem certLayout_bounds {cert : List UInt8} (hcf : RawCertFramed cert) :
    let ch := (certHdrAt cert).toWire
    let lay := ch.layout
    lay.sortXOff = 64 ∧
    lay.symXOff = 64 + 16 * ch.nSortsX.toNat ∧
    lay.nodeXOff = 64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat) ∧
    lay.poolXOff = 64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat + ch.nNodesX.toNat) ∧
    lay.poolXOff % 4 = 0 ∧
    lay.poolXOff + 4 * ch.nPoolX.toNat ≤ lay.litXOff ∧
    lay.litXOff = Wire.align8 (lay.poolXOff + 4 * ch.nPoolX.toNat) ∧
    lay.stepOff = lay.litXOff + 8 * ch.nLitX.toNat ∧
    lay.stepOff % 4 = 0 ∧
    lay.stepOff + 4 * ch.stepWords.toNat ≤ lay.auxOff ∧
    lay.auxOff = Wire.align8 (lay.stepOff + 4 * ch.stepWords.toNat) ∧
    lay.auxOff + ch.auxBytes.toNat ≤ lay.totalBytes ∧
    lay.totalBytes = Wire.align8 (lay.auxOff + ch.auxBytes.toNat) ∧
    lay.totalBytes = cert.length := by
  dsimp only
  rcases hcf with ⟨_, _, _, _, htotLen, _, _, _, _⟩
  rcases certHeader_layout_props (certHdrAt cert).toWire with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, htotLen⟩

public theorem focus_rawNodeRec {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {nid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hnid : nid < rawNodeBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    ∃ R_node : Mem 64 → Prop,
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆
        R_node) m := by
  rcases hdag with ⟨hpf, hin0Fit, hcertBranch⟩
  have hpb := probLayout_bounds hpf
  dsimp only at hpb
  have hin0Le : in0.length ≤ 2 ^ 64 := by omega
  by_cases hlt : nid < (probHdrAt in0).toWire.nNodes.toNat
  · have hoffBound :
        64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          (probHdrAt in0).toWire.nSyms.toNat + nid) + 16 ≤ in0.length := by
      omega
    have hm1 := bytes_focus_nodeRec hoffBound hin0Le (cpcBufs_in0 hm)
    have hA : rawNodeAddr in0Ptr certPtr in0 cert nid =
        in0Ptr + BitVec.ofNat 64 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          (probHdrAt in0).toWire.nSyms.toNat + nid)) := by
      unfold rawNodeAddr; simp [hlt]
    have hR : rawNodeRec in0 cert nid =
        nodeRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          (probHdrAt in0).toWire.nSyms.toNat + nid)) := by
      unfold rawNodeRec; simp [hlt]
    rw [← hA, ← hR] at hm1
    exact ⟨_, hm1⟩
  · have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        unfold rawNodeBound at hnid
        simp only [Bool.false_eq_true, ↓reduceIte] at hnid
        exact absurd hnid hlt
    rw [hisCert] at hcertBranch hnid
    unfold rawNodeBound at hnid
    simp only [↓reduceIte] at hcertBranch hnid
    rcases hcertBranch with ⟨hcf, hcertFit, _, _, _⟩
    have hcb := certLayout_bounds hcf
    dsimp only at hcb
    have hcertLe : cert.length ≤ 2 ^ 64 := by omega
    have hoffBound :
        64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
          (certHdrAt cert).toWire.nSymsX.toNat +
          (nid - (probHdrAt in0).toWire.nNodes.toNat)) + 16 ≤ cert.length := by
      omega
    have hm1 := bytes_focus_nodeRec hoffBound hcertLe (cpcBufs_cert hisCert hm)
    have hA : rawNodeAddr in0Ptr certPtr in0 cert nid =
        certPtr + BitVec.ofNat 64 (64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
          (certHdrAt cert).toWire.nSymsX.toNat +
          (nid - (probHdrAt in0).toWire.nNodes.toNat))) := by
      unfold rawNodeAddr; simp [hlt]
    have hR : rawNodeRec in0 cert nid =
        nodeRecAt cert (64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
          (certHdrAt cert).toWire.nSymsX.toNat +
          (nid - (probHdrAt in0).toWire.nNodes.toNat))) := by
      unfold rawNodeRec; simp [hlt]
    rw [← hA, ← hR] at hm1
    exact ⟨_, hm1⟩

public theorem focus_probHdr_and_rawNodeRec {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {nid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hnid : nid < rawNodeBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    ∃ R_both : Mem 64 → Prop,
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆
        R_both) m := by
  rcases hdag with ⟨hpf, hin0Fit, hcertBranch⟩
  have hpb := probLayout_bounds hpf
  dsimp only at hpb
  have hin0Le : in0.length ≤ 2 ^ 64 := by omega
  by_cases hlt : nid < (probHdrAt in0).toWire.nNodes.toNat
  · let relOff := 16 * ((probHdrAt in0).toWire.nSorts.toNat +
      (probHdrAt in0).toWire.nSyms.toNat + nid)
    have hrelBound : relOff + 16 ≤ (in0.drop 64).length := by
      simp only [List.length_drop, relOff]; omega
    have hm0 := bytes_focus_probHdr hpf.1 hin0Le (cpcBufs_in0 hm)
    have hm1 : (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := by
      framecalc using hm0
    have hdropLe : (in0.drop 64).length ≤ 2 ^ 64 := by simp only [List.length_drop]; omega
    have hm2 := bytes_focus_nodeRec (off := relOff) hrelBound hdropLe hm1
    have hptrEq : in0Ptr + 64#64 + BitVec.ofNat 64 relOff =
        in0Ptr + BitVec.ofNat 64 (64 + relOff) :=
      ptr_add_ofNat_assoc in0Ptr 64 relOff
    rw [nodeRecAt_drop 64 relOff, hptrEq] at hm2
    have hA : rawNodeAddr in0Ptr certPtr in0 cert nid = in0Ptr + BitVec.ofNat 64 (64 + relOff) := by
      unfold rawNodeAddr; simp [hlt, relOff]
    have hR : rawNodeRec in0 cert nid = nodeRecAt in0 (64 + relOff) := by
      unfold rawNodeRec; simp [hlt, relOff]
    rw [← hA, ← hR] at hm2
    have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆
        (bytes (in0Ptr + 64#64) ((in0.drop 64).take relOff) ⋆
         bytes (in0Ptr + 64#64 + BitVec.ofNat 64 (relOff + 16))
           ((in0.drop 64).drop (relOff + 16)) ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := by
      framecalc using hm2
    exact ⟨_, hm3⟩
  · have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        unfold rawNodeBound at hnid
        simp only [Bool.false_eq_true, ↓reduceIte] at hnid
        exact absurd hnid hlt
    rw [hisCert] at hcertBranch hnid
    unfold rawNodeBound at hnid
    simp only [↓reduceIte] at hcertBranch hnid
    rcases hcertBranch with ⟨hcf, hcertFit, _, _, _⟩
    have hcb := certLayout_bounds hcf
    dsimp only at hcb
    have hcertLe : cert.length ≤ 2 ^ 64 := by omega
    let cOff := 64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
      (certHdrAt cert).toWire.nSymsX.toNat +
      (nid - (probHdrAt in0).toWire.nNodes.toNat))
    have hoffBound : cOff + 16 ≤ cert.length := by dsimp only [cOff]; omega
    have hm0 := bytes_focus_probHdr hpf.1 hin0Le (cpcBufs_in0 hm)
    rw [hisCert] at hm0
    simp only [↓reduceIte] at hm0
    have hm1 : (bytes certPtr cert ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := by
      framecalc using hm0
    have hm2 := bytes_focus_nodeRec hoffBound hcertLe hm1
    have hA : rawNodeAddr in0Ptr certPtr in0 cert nid = certPtr + BitVec.ofNat 64 cOff := by
      unfold rawNodeAddr; simp [hlt, cOff]
    have hR : rawNodeRec in0 cert nid = nodeRecAt cert cOff := by
      unfold rawNodeRec; simp [hlt, cOff]
    rw [← hA, ← hR] at hm2
    have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆
        (bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆
         bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := by
      framecalc using hm2
    exact ⟨_, hm3⟩

public theorem focus_probHdr_certHdr_and_certNodeRec {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {nid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hge : (probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    (hnid : nid < rawNodeBound true in0 cert)
    (hm : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m) :
    ∃ R_all : Mem 64 → Prop,
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes certPtr (certHdrAt cert).toBytes ⋆
        bytes (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆
        R_all) m := by
  rcases hdag with ⟨hpf, hin0Fit, hcertBranch⟩
  simp only [↓reduceIte] at hcertBranch
  rcases hcertBranch with ⟨hcf, hcertFit, _, _, _⟩
  unfold rawNodeBound at hnid
  simp only [↓reduceIte] at hnid
  have hcb := certLayout_bounds hcf
  dsimp only at hcb
  let relOff := 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
    (certHdrAt cert).toWire.nSymsX.toNat + (nid - (probHdrAt in0).toWire.nNodes.toNat))
  have hrelBound : relOff + 16 ≤ (cert.drop 64).length := by
    simp only [List.length_drop, relOff]; omega
  have hin0Le : in0.length ≤ 2 ^ 64 := by omega
  have hcertLe : cert.length ≤ 2 ^ 64 := by omega
  have hm0 := bytes_focus_probHdr hpf.1 hin0Le (cpcBufs_in0 hm)
  simp only [↓reduceIte] at hm0
  have hm1 : (bytes certPtr cert ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆
       bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := by
    framecalc using hm0
  have hm2 := bytes_focus_certHdr hcf.1 hcertLe hm1
  have hm3 : (bytes (certPtr + 64#64) (cert.drop 64) ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆
       bytes certPtr (certHdrAt cert).toBytes ⋆
       bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := by
    framecalc using hm2
  have hdropLe : (cert.drop 64).length ≤ 2 ^ 64 := by simp only [List.length_drop]; omega
  have hm4 := bytes_focus_nodeRec (off := relOff) hrelBound hdropLe hm3
  have hptrEq : certPtr + 64#64 + BitVec.ofNat 64 relOff =
      certPtr + BitVec.ofNat 64 (64 + relOff) :=
    ptr_add_ofNat_assoc certPtr 64 relOff
  rw [nodeRecAt_drop 64 relOff, hptrEq] at hm4
  have hnotLt : ¬ nid < (probHdrAt in0).toWire.nNodes.toNat := Nat.not_lt.mpr hge
  have hA : rawNodeAddr in0Ptr certPtr in0 cert nid =
      certPtr + BitVec.ofNat 64 (64 + relOff) := by
    unfold rawNodeAddr; simp [hnotLt, relOff]
  have hR : rawNodeRec in0 cert nid = nodeRecAt cert (64 + relOff) := by
    unfold rawNodeRec; simp [hnotLt, relOff]
  rw [← hA, ← hR] at hm4
  have hm5 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      bytes certPtr (certHdrAt cert).toBytes ⋆
      bytes (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆
      (bytes (certPtr + 64#64) ((cert.drop 64).take relOff) ⋆
       bytes (certPtr + 64#64 + BitVec.ofNat 64 (relOff + 16))
         ((cert.drop 64).drop (relOff + 16)) ⋆
       bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := by
    framecalc using hm4
  exact ⟨_, hm5⟩

/-! ## 2. Foundational WP Soundness Proofs (`<= std3`) -/

public theorem cpc_rd_u8_wp (Γ : Env) :
    ∀ xs m Q X, cpcRdU8Spec xs m Q X → Func.wp Γ cpc_rd_u8_body xs m Q X := by
  rintro ⟨subBase, byteOff, ⟨⟩⟩ m Q X ⟨base, bs, baseByte, R, hsub, hfit, hlt, hm, hQ⟩
  subst hsub
  unfold Func.wp cpc_rd_u8_body
  have haddr : base + BitVec.ofNat 64 baseByte + byteOff =
      base + BitVec.ofNat 64 (baseByte + byteOff.toNat) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmSlice : (bytes (base + BitVec.ofNat 64 (baseByte + byteOff.toNat))
      ((bs.drop (baseByte + byteOff.toNat)).take 1) ⋆
      (bytes base (bs.take (baseByte + byteOff.toNat)) ⋆
       bytes (base + BitVec.ofNat 64 (baseByte + byteOff.toNat + 1))
         (bs.drop (baseByte + byteOff.toNat + 1)) ⋆ R)) m := by
    rw [bytes_slice base bs (baseByte + byteOff.toNat) 1 (by omega) (by omega)] at hm
    framecalc using hm
  clear hm
  sym =>
    fsteps
    tactic =>
      have h1 := ofInt8_ofBytes_take1 bs (baseByte + byteOff.toNat) hlt
      have hgd : (bs[baseByte + byteOff.toNat]'hlt) = bs.getD (baseByte + byteOff.toNat) 0 :=
        (list_getD_eq_getElem bs 0 hlt).symm
      have hsw :
          BitVec.setWidth 32 (BitVec.ofNat 8 (bs.getD (baseByte + byteOff.toNat) 0).toNat) =
            BitVec.ofNat 32 (bs.getD (baseByte + byteOff.toNat) 0).toNat := by
        apply BitVec.eq_of_toNat_eq
        have hb := (bs.getD (baseByte + byteOff.toNat) 0).toNat_lt
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      rw [← hsw, ← hgd, ← h1] at hQ
      exact hQ

public theorem cpc_rd_u32_wp (Γ : Env) :
    ∀ xs m Q X, cpcRdU32Spec xs m Q X → Func.wp Γ cpc_rd_u32_body xs m Q X := by
  rintro ⟨subBase, wordIdx, ⟨⟩⟩ m Q X ⟨base, bs, baseWord, R, hsub, hfit, hlt, hm, hQ⟩
  subst hsub
  unfold Func.wp cpc_rd_u32_body
  have hmul : wordIdx * 4#64 = BitVec.ofNat 64 (4 * wordIdx.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_mul4_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]
  have haddr : base + BitVec.ofNat 64 (4 * baseWord) + wordIdx * 4#64 =
      base + BitVec.ofNat 64 (4 * (baseWord + wordIdx.toNat)) := by
    rw [hmul, ptr_add_ofNat_assoc, ← Nat.mul_add]
  have hmSlice : (bytes (base + BitVec.ofNat 64 (4 * (baseWord + wordIdx.toNat)))
      ((bs.drop (4 * (baseWord + wordIdx.toNat))).take 4) ⋆
      (bytes base (bs.take (4 * (baseWord + wordIdx.toNat))) ⋆
       bytes (base + BitVec.ofNat 64 (4 * (baseWord + wordIdx.toNat) + 4))
         (bs.drop (4 * (baseWord + wordIdx.toNat) + 4)) ⋆ R)) m := by
    rw [bytes_slice base bs (4 * (baseWord + wordIdx.toNat)) 4 hlt (by omega)] at hm
    framecalc using hm
  clear hm
  sym =>
    fsteps
    tactic =>
      rw [← ofInt32_ofBytes_take4 bs (baseWord + wordIdx.toNat) hlt] at hQ
      exact hQ

public theorem cpc_rd_u64_wp (Γ : Env) :
    ∀ xs m Q X, cpcRdU64Spec xs m Q X → Func.wp Γ cpc_rd_u64_body xs m Q X := by
  rintro ⟨subBase, qwordIdx, ⟨⟩⟩ m Q X ⟨base, bs, byteOff, R, hsub, hfit, hlt, hm, hQ⟩
  subst hsub
  unfold Func.wp cpc_rd_u64_body
  have hmul : qwordIdx * 8#64 = BitVec.ofNat 64 (8 * qwordIdx.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_mul8_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]
  have haddr : base + BitVec.ofNat 64 byteOff + qwordIdx * 8#64 =
      base + BitVec.ofNat 64 (byteOff + 8 * qwordIdx.toNat) := by
    rw [hmul, ptr_add_ofNat_assoc]
  have hmSlice : (bytes (base + BitVec.ofNat 64 (byteOff + 8 * qwordIdx.toNat))
      ((bs.drop (byteOff + 8 * qwordIdx.toNat)).take 8) ⋆
      (bytes base (bs.take (byteOff + 8 * qwordIdx.toNat)) ⋆
       bytes (base + BitVec.ofNat 64 (byteOff + 8 * qwordIdx.toNat + 8))
         (bs.drop (byteOff + 8 * qwordIdx.toNat + 8)) ⋆ R)) m := by
    rw [bytes_slice base bs (byteOff + 8 * qwordIdx.toNat) 8 hlt (by omega)] at hm
    framecalc using hm
  clear hm
  unfold u64AtByteOff at hQ
  sym => fsteps

private theorem clearFactsRange_self (xs : List (BitVec 32)) {lo : Nat} :
    clearFactsRange xs lo lo = xs := by
  apply List.ext_getElem (by simp [clearFactsRange])
  intro k hk1 hk2
  simp only [clearFactsRange, List.getElem_ofFn]
  have hnot : ¬ (lo ≤ k ∧ k < lo) := by omega
  simp [hnot]

private theorem clearFactsRange_step (xs : List (BitVec 32)) {lo i : Nat}
    (hloi : lo ≤ i) (hilt : i < xs.length) :
    (clearFactsRange xs lo i).set i 0xFFFFFFFF#32 = clearFactsRange xs lo (i + 1) := by
  apply List.ext_getElem (by simp [clearFactsRange])
  intro k hk1 hk2
  by_cases hki : k = i
  · subst hki
    rw [List.getElem_set_self]
    simp only [clearFactsRange, List.getElem_ofFn]
    have hin : lo ≤ k ∧ k < k + 1 := ⟨hloi, Nat.lt_succ_self k⟩
    simp [hin]
  · rw [List.getElem_set_ne (Ne.symm hki)]
    simp only [clearFactsRange, List.getElem_ofFn]
    have heq : (lo ≤ k ∧ k < i) ↔ (lo ≤ k ∧ k < i + 1) := by omega
    simp [heq]

public theorem cpc_clear_facts_wp (Γ : Env) :
    ∀ xs m Q X, cpcClearFactsSpec xs m Q X → Func.wp Γ cpc_clear_facts_body xs m Q X := by
  rintro ⟨factBase, lo, hi, ⟨⟩⟩ m Q X ⟨xs, R, hfit, hlohi, hhile, hhilt, hm, hQ⟩
  have hhiMax : hi.toNat < 4294967295 := by simpa [noneId] using hhilt
  unfold Func.wp cpc_clear_facts_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (i, ()) ml =>
          lo.toNat ≤ i.toNat ∧ i.toNat ≤ hi.toNat ∧
          (array (t := i32) factBase (clearFactsRange xs lo.toNat i.toNat) ⋆ R) ml)
        (fun (i, ()) _ => hi.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            rw [clearFactsRange_self xs]
            exact ⟨Nat.le_refl _, hlohi, hm⟩
      · rcases hinv with ⟨hloi, hi_le, hml⟩
        have hlen_cf : (clearFactsRange xs lo.toNat i.toNat).length = xs.length := by
          simp [clearFactsRange]
        sym =>
          fsteps
          · tactic =>
              rename_i hilt _ _ _ _
              have hsucc : (i + (1 : Val i32)).toNat = i.toNat + 1 := by
                change (i + 1#32).toNat = i.toNat + 1
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [hsucc]; omega
          · tactic =>
              rename_i hilt pk hpk _ hm'
              have hsucc : (i + (1 : Val i32)).toNat = i.toNat + 1 := by
                change (i + 1#32).toNat = i.toNat + 1
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [hsucc, ← clearFactsRange_step xs hloi (by omega), ← hpk]
              exact ⟨by omega, by omega, hm'⟩
          · tactic =>
              have heq : i.toNat = hi.toNat := by wnf_omega
              exact heq ▸ hml

private theorem zeroU32Prefix_zero (xs : List (BitVec 32)) :
    zeroU32Prefix xs 0 = xs := by
  apply List.ext_getElem (by simp [zeroU32Prefix])
  intro k hk1 hk2
  simp [zeroU32Prefix]

private theorem zeroU32Prefix_step (xs : List (BitVec 32)) {i : Nat} (hilt : i < xs.length) :
    (zeroU32Prefix xs i).set i 0#32 = zeroU32Prefix xs (i + 1) := by
  apply List.ext_getElem (by simp [zeroU32Prefix])
  intro k hk1 hk2
  by_cases hki : k = i
  · subst hki
    rw [List.getElem_set_self]
    simp [zeroU32Prefix]
  · rw [List.getElem_set_ne (Ne.symm hki)]
    simp only [zeroU32Prefix, List.getElem_ofFn]
    have heq : k < i ↔ k < i + 1 := by omega
    simp [heq]

public theorem cpc_zero_u32_wp (Γ : Env) :
    ∀ xs m Q X, cpcZeroU32Spec xs m Q X → Func.wp Γ cpc_zero_u32_body xs m Q X := by
  rintro ⟨arrBase, count, ⟨⟩⟩ m Q X ⟨xs, R, hfit, hcle, hclt, hm, hQ⟩
  have hcntMax : count.toNat < 4294967295 := by simpa [noneId] using hclt
  unfold Func.wp cpc_zero_u32_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (i, ()) ml =>
          i.toNat ≤ count.toNat ∧
          (array (t := i32) arrBase (zeroU32Prefix xs i.toNat) ⋆ R) ml)
        (fun (i, ()) _ => count.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            change 0 ≤ count.toNat ∧ (array (t := i32) arrBase (zeroU32Prefix xs 0) ⋆ R) m
            rw [zeroU32Prefix_zero]
            exact ⟨Nat.zero_le _, hm⟩
      · rcases hinv with ⟨hi_le, hml⟩
        have hlen_zf : (zeroU32Prefix xs i.toNat).length = xs.length := by
          simp [zeroU32Prefix]
        sym =>
          fsteps
          · tactic =>
              rename_i hilt _ _ _ _
              have hsucc : (i + (1 : Val i32)).toNat = i.toNat + 1 := by
                change (i + 1#32).toNat = i.toNat + 1
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [hsucc]; omega
          · tactic =>
              rename_i hilt pk hpk _ hm'
              have hsucc : (i + (1 : Val i32)).toNat = i.toNat + 1 := by
                change (i + 1#32).toNat = i.toNat + 1
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [hsucc, ← zeroU32Prefix_step xs (by omega), ← hpk]
              exact ⟨by omega, hm'⟩
          · tactic =>
              have heq : i.toNat = count.toNat := by wnf_omega
              exact heq ▸ hml

public theorem cpc_check_zero_bytes_wp (Γ : Env)
    (hRd8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) :
    ∀ xs m Q X, cpcCheckZeroBytesSpec xs m Q X →
      Func.wp Γ cpc_check_zero_bytes_body xs m Q X := by
  rintro ⟨base, lo, hi, ⟨⟩⟩ m Q X ⟨bs, R, hfit, hlohi, hhile, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hhiLt : hi.toNat < 2 ^ 64 := hi.isLt
  unfold Func.wp cpc_check_zero_bytes_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (k, ()) =>
          lo.toNat ≤ k.toNat ∧ k.toNat ≤ hi.toNat ∧
          ∀ j, lo.toNat ≤ j → j < k.toNat → bs.getD j 0 = 0)
        (fun (k, ()) => hi.toNat - k.toNat)
        (fun J hJ => ?_) (fun J (k, ()) hinv ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨Nat.le_refl _, hlohi, fun _ h1 h2 => by omega⟩
      · rcases hinv with ⟨hlok, hkhi, hzeros⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i hk_lt_hi
              apply wp_call_of_spec
              dsimp only [vals, Arg.val]
              apply hRd8
              refine ⟨base, bs, 0, R, by simp, hfit, by omega, hm, ?_⟩
              rw [Nat.zero_add]
              by_cases hbnz : BitVec.ofNat 32 (bs.getD k.toNat 0).toNat = 0#32
              · have hbk0 : bs.getD k.toNat 0 = 0 := by
                  have h1 := congrArg BitVec.toNat hbnz
                  have h2 := (bs.getD k.toNat 0).toNat_lt
                  simp only [BitVec.toNat_ofNat] at h1
                  exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
                    change (bs.getD k.toNat 0).toNat = 0; omega))
                have hsucc : (k + (1 : Val i64)).toNat = k.toNat + 1 := by
                  change (k + 1#64).toNat = k.toNat + 1
                  exact Index64.bv64_add1_toNat (by omega)
                rw [hbnz]
                sym =>
                  fsteps
                  · tactic => rw [hsucc]; omega
                  · tactic =>
                      rw [hsucc]
                      refine ⟨by omega, by omega, fun j hlo_j hj_lt => ?_⟩
                      by_cases hjk : j = k.toNat
                      · subst hjk; exact hbk0
                      · exact hzeros j hlo_j (by omega)
              · sym =>
                  fsteps
                  tactic => exact herr0
          · tactic =>
              have heq : k.toNat = hi.toNat := by wnf_omega
              exact hQ 1#64 (Or.inr rfl) (fun _ => heq ▸ hzeros)

public theorem cpc_sort_pack_wp (Γ : Env) :
    ∀ xs m Q X, cpcSortPackSpec xs m Q X → Func.wp Γ cpc_sort_pack_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nSorts, sid, ⟨⟩⟩ m Q X
    ⟨isCert, in0, cert, R, hdag, hns, hsid, hm, hQ⟩
  unfold Func.wp cpc_sort_pack_body
  rcases hdag with ⟨hpf, hin0Fit, hcertBranch⟩
  have hpb := probLayout_bounds hpf
  dsimp only at hpb
  by_cases hlt : sid.toNat < nSorts.toNat
  · have hultT : sid.ult nSorts = true := by simp [BitVec.ult, hlt]
    have hoffBound : 64 + 16 * sid.toNat + 16 ≤ in0.length := by
      rw [hns] at hlt; omega
    have hin0Le : in0.length ≤ 2 ^ 64 := by omega
    have hmFocus := bytes_focus_sortRec hoffBound hin0Le (cpcBufs_in0 hm)
    have haddrEq : in0Ptr + (64 : Val i64) + (BitVec.setWidth 64 sid <<< (4 : Val i64)) =
        in0Ptr + BitVec.ofNat 64 (64 + 16 * sid.toNat) := by
      change in0Ptr + 64#64 + (BitVec.setWidth 64 sid <<< 4#64) = _
      rw [bv32_sw64_shl4_eq]
      exact ptr_add_ofNat_assoc in0Ptr 64 (16 * sid.toNat)
    clear hm
    refine wp_join_same (ts := [i64])
      (fun (addr, ()) => addr = in0Ptr + BitVec.ofNat 64 (64 + 16 * sid.toNat))
      (fun _ (addr, ()) haddr => ?_) (fun _ hJ => ?_)
    · subst haddr
      unfold rawSortPack rawSortRec at hQ
      simp only [hlt, ↓reduceIte] at hQ
      have hsh :
          (BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * sid.toNat)).kind) <<<
            (32 : Val i64) =
            (BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * sid.toNat)).kind) <<< (32 : Nat) := by
        change (_ : BitVec 64) <<< 32#64 = (_ : BitVec 64) <<< (32 : Nat)
        rw [BitVec.shiftLeft_eq']; rfl
      rw [← hsh] at hQ
      sym => fsteps
    · sym =>
        fstep; fstep; fstep; fstep; fstep; fstep; fstep
        tactic => exact hJ _ haddrEq
  · have hge : nSorts.toNat ≤ sid.toNat := Nat.le_of_not_lt hlt
    have hultF : sid.ult nSorts = false := by simp [BitVec.ult, hlt]
    have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        unfold rawSortBound at hsid
        simp only [Bool.false_eq_true, ↓reduceIte] at hsid
        omega
    rw [hisCert] at hcertBranch hsid
    unfold rawSortBound at hsid
    simp only [↓reduceIte] at hcertBranch hsid
    rcases hcertBranch with ⟨hcf, hcertFit, _, _, _⟩
    have hcb := certLayout_bounds hcf
    dsimp only at hcb
    have hsub : (sid - nSorts).toNat = sid.toNat - nSorts.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)
    have hoffBound : 64 + 16 * (sid - nSorts).toNat + 16 ≤ cert.length := by omega
    have hcertLe : cert.length ≤ 2 ^ 64 := by omega
    have hmFocus := bytes_focus_sortRec hoffBound hcertLe (cpcBufs_cert hisCert hm)
    have haddrEq :
        certPtr + (64 : Val i64) + (BitVec.setWidth 64 (sid - nSorts) <<< (4 : Val i64)) =
          certPtr + BitVec.ofNat 64 (64 + 16 * (sid - nSorts).toNat) := by
      change certPtr + 64#64 + (BitVec.setWidth 64 (sid - nSorts) <<< 4#64) = _
      rw [bv32_sw64_shl4_eq]
      exact ptr_add_ofNat_assoc certPtr 64 (16 * (sid - nSorts).toNat)
    clear hm
    refine wp_join_same (ts := [i64])
      (fun (addr, ()) => addr = certPtr + BitVec.ofNat 64 (64 + 16 * (sid - nSorts).toNat))
      (fun _ (addr, ()) haddr => ?_) (fun _ hJ => ?_)
    · subst haddr
      unfold rawSortPack rawSortRec at hQ
      simp only [hlt, ↓reduceIte, ← hsub] at hQ
      have hsh :
          (BitVec.setWidth 64 (sortRecAt cert (64 + 16 * (sid - nSorts).toNat)).kind) <<<
            (32 : Val i64) =
            (BitVec.setWidth 64 (sortRecAt cert (64 + 16 * (sid - nSorts).toNat)).kind) <<<
              (32 : Nat) := by
        change (_ : BitVec 64) <<< 32#64 = (_ : BitVec 64) <<< (32 : Nat)
        rw [BitVec.shiftLeft_eq']; rfl
      rw [← hsh] at hQ
      sym => fsteps
    · sym =>
        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
        tactic => exact hJ _ haddrEq

public theorem cpc_node_addr_wp (Γ : Env) :
    ∀ xs m Q X, cpcNodeAddrSpec xs m Q X → Func.wp Γ cpc_node_addr_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨isCert, in0, cert, R, hdag, hnid, hm, hQ⟩
  unfold Func.wp cpc_node_addr_body
  rcases hdag with ⟨hpf, hin0Fit, hcertBranch⟩
  have hnsEq : (probHdrAt in0).toWire.nSorts.toNat = (probHdrAt in0).n_sorts.toNat := rfl
  have hnyEq : (probHdrAt in0).toWire.nSyms.toNat = (probHdrAt in0).n_syms.toNat := rfl
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = (probHdrAt in0).n_nodes.toNat := rfl
  have hin0Le : in0.length ≤ 2 ^ 64 := by omega
  by_cases hlt : nid.toNat < (probHdrAt in0).toWire.nNodes.toNat
  · have hultT : nid.ult (probHdrAt in0).n_nodes = true := by
      simp [BitVec.ult, ← hnnEq, hlt]
    have hmIn0 := bytes_focus_probHdr hpf.1 hin0Le (cpcBufs_in0 hm)
    clear hm
    unfold rawNodeAddr at hQ
    simp only [hlt, ↓reduceIte, hnsEq, hnyEq] at hQ
    rw [← bv64_hdr_off3_eq, ← BitVec.add_assoc] at hQ
    sym => fsteps
  · have hultF : nid.ult (probHdrAt in0).n_nodes = false := by
      simp [BitVec.ult, ← hnnEq, hlt]
    have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        unfold rawNodeBound at hnid
        simp only [Bool.false_eq_true, ↓reduceIte] at hnid
        exact absurd hnid hlt
    rw [hisCert] at hcertBranch hnid
    unfold rawNodeBound at hnid
    simp only [↓reduceIte] at hcertBranch hnid
    rcases hcertBranch with ⟨hcf, hcertFit, _, _, _⟩
    have hcertLe : cert.length ≤ 2 ^ 64 := by omega
    have hmBoth : (bytes in0Ptr (probHdrAt in0).toBytes ⋆ bytes certPtr (certHdrAt cert).toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
         bytes (certPtr + 64#64) (cert.drop 64) ⋆ R)) m := by
      have hm1 := bytes_focus_probHdr hpf.1 hin0Le (cpcBufs_in0 hm)
      rw [hisCert] at hm1
      simp only [↓reduceIte] at hm1
      have hm2 : (bytes certPtr cert ⋆
          (bytes in0Ptr (probHdrAt in0).toBytes ⋆
           bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := by
        framecalc using hm1
      have hm3 := bytes_focus_certHdr hcf.1 hcertLe hm2
      framecalc using hm3
    clear hm
    have hge : (probHdrAt in0).n_nodes.toNat ≤ nid.toNat := by omega
    have hsub :
        (nid - (probHdrAt in0).n_nodes).toNat =
          nid.toNat - (probHdrAt in0).toWire.nNodes.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)
    have hcns : (certHdrAt cert).toWire.nSortsX.toNat = (certHdrAt cert).n_sorts_x.toNat := rfl
    have hcny : (certHdrAt cert).toWire.nSymsX.toNat = (certHdrAt cert).n_syms_x.toNat := rfl
    unfold rawNodeAddr at hQ
    simp only [hlt, ↓reduceIte, hcns, hcny, ← hsub] at hQ
    rw [← bv64_hdr_off3_eq, ← BitVec.add_assoc] at hQ
    sym => fsteps

public theorem cpc_node_spack_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSort : Γ.Has "cpc_sort_pack" cpcSortPackSpec) :
    ∀ xs m Q X, cpcNodeSpackSpec xs m Q X → Func.wp Γ cpc_node_spack_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨isCert, in0, cert, R, hdag, hnid, hsid, hm, hQ⟩
  unfold Func.wp cpc_node_spack_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hAddr
      refine ⟨isCert, in0, cert, R, hdag, hnid, hm, ?_⟩
      obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hnid hm
      have hhm : CtxBox ((cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) := hm
      clear hm
      sym =>
        fsteps_nogrp
        ftactic =>
          clear hmBoth Rboth
          apply wp_call_of_spec
          dsimp only [vals, Arg.val]
          apply hSort
          refine ⟨isCert, in0, cert, R, hdag, rfl, hsid, hhm.elim, ?_⟩
          sym =>
            fsteps

public theorem cpc_local_pool_base_wp (Γ : Env) :
    ∀ xs m Q X, cpcLocalPoolBaseSpec xs m Q X →
      Func.wp Γ cpc_local_pool_base_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, ⟨⟩⟩ m Q X ⟨isCert, in0, cert, R, hdag, hic, hm, hQ⟩
  unfold Func.wp cpc_local_pool_base_body
  rcases hdag with ⟨hpf, hin0Fit, hcertBranch⟩
  have hpb := probLayout_bounds hpf
  dsimp only at hpb
  by_cases hw0 : isCertW = 0#32
  · subst hw0
    have hin0Le : in0.length ≤ 2 ^ 64 := by omega
    have hmHdr := bytes_focus_probHdr hpf.1 hin0Le (cpcBufs_in0 hm)
    clear hm
    unfold rawLocalPoolBase at hQ
    rw [show (0#32 != 0#32) = false from rfl] at hQ
    simp only [Bool.false_eq_true, ↓reduceIte] at hQ
    rw [hpb.2.2.2.1] at hQ
    have hns : (probHdrAt in0).toWire.nSorts.toNat = (probHdrAt in0).n_sorts.toNat := rfl
    have hny : (probHdrAt in0).toWire.nSyms.toNat = (probHdrAt in0).n_syms.toNat := rfl
    have hnn : (probHdrAt in0).toWire.nNodes.toNat = (probHdrAt in0).n_nodes.toNat := rfl
    rw [hns, hny, hnn, ← bv64_hdr_off3_eq, ← BitVec.add_assoc] at hQ
    sym => fsteps
  · have hisCert := hic hw0
    rw [hisCert] at hcertBranch
    simp only [↓reduceIte] at hcertBranch
    rcases hcertBranch with ⟨hcf, hcertFit, _, _, _⟩
    have hcb := certLayout_bounds hcf
    dsimp only at hcb
    have hcertLe : cert.length ≤ 2 ^ 64 := by omega
    have hmHdr := bytes_focus_certHdr hcf.1 hcertLe (cpcBufs_cert hisCert hm)
    clear hm
    have hw0V : isCertW ≠ (0 : Val i32) := hw0
    have hneB : (isCertW != 0#32) = true := bne_iff_ne.mpr hw0
    unfold rawLocalPoolBase at hQ
    rw [hneB] at hQ
    simp only [↓reduceIte] at hQ
    rw [hcb.2.2.2.1] at hQ
    have hns : (certHdrAt cert).toWire.nSortsX.toNat = (certHdrAt cert).n_sorts_x.toNat := rfl
    have hny : (certHdrAt cert).toWire.nSymsX.toNat = (certHdrAt cert).n_syms_x.toNat := rfl
    have hnn : (certHdrAt cert).toWire.nNodesX.toNat = (certHdrAt cert).n_nodes_x.toNat := rfl
    rw [hns, hny, hnn, ← bv64_hdr_off3_eq, ← BitVec.add_assoc] at hQ
    sym => fsteps

public theorem cpc_op_child_at_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcOpChildAtSpec xs m Q X → Func.wp Γ cpc_op_child_at_body xs m Q X := by
  rintro ⟨poolBase, ar, a0, a1, j, ⟨⟩⟩ m Q X
    ⟨base, bs, poolWordOff, R, hpb, hfit, har1, har3, h3, hm, hQ⟩
  unfold Func.wp cpc_op_child_at_body
  by_cases h1 : ar = 1#32
  · subst h1
    unfold rawOpChildAt at hQ
    simp only [↓reduceIte] at hQ
    sym => fsteps
  · have h1V : ar ≠ (1 : Val i32) := h1
    by_cases h2 : ar = 2#32
    · subst h2
      by_cases hj0 : j = 0#32
      · subst hj0
        unfold rawOpChildAt at hQ
        change Q (a0, ()) m at hQ
        sym => fsteps
      · have hj0V : j ≠ (0 : Val i32) := hj0
        have hjN : j.toNat ≠ 0 := fun h => hj0 (BitVec.eq_of_toNat_eq h)
        unfold rawOpChildAt at hQ
        simp only [show (2#32 : BitVec 32) ≠ 1#32 from by decide, ↓reduceIte, hjN] at hQ
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_same (ts := [i32])
              (fun (res, ()) => res = a1)
              (fun _ (res, ()) hres => ?_) (fun _ hJ => ?_)
            · subst hres; sym => fsteps
            · sym =>
                fstep; fstep; fstep
                tactic => exact hJ _ rfl
    · have h2V : ar ≠ (2 : Val i32) := h2
      have hne1 : ar.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
      have hne2 : ar.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
      have harEq3 : ar = 3#32 := BitVec.eq_of_toNat_eq (by change ar.toNat = 3; omega)
      rcases h3 harEq3 with ⟨hjlt, hbnd⟩
      sym =>
        fsteps_nogrp
        ftactic =>
            apply wp_call_of_spec
            dsimp only [vals, Arg.val]
            apply hRd32
            have hadd_toNat : (BitVec.setWidth 64 a0 + BitVec.setWidth 64 j).toNat =
                a0.toNat + j.toNat := by
              have := a0.isLt; have := j.isLt
              rw [BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
                Nat.mod_eq_of_lt (by omega)]
            refine ⟨base, bs, poolWordOff, R, hpb, hfit, ?_, hm, ?_⟩
            · rw [hadd_toNat]; omega
            · sym =>
                fsteps
                tactic =>
                  rw [hadd_toNat, ← Nat.add_assoc]
                  unfold rawOpChildAt at hQ
                  simp only [h1, h2, ↓reduceIte] at hQ
                  exact hQ

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
