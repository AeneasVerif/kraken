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
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# Shared FrameCalc Helpers & Foundational Primitive WP Proofs (`Cpc.Proofs.Validate.Base`)

Proves `<= std3` (`set_option framecalc.check true`):
1. `BitVec 64` 8-byte alignment, wraparound-guard, and `c0_record_bytes!` focus lemmas over
   `bytes` and `cpcBufs`.
2. WP soundness theorems for 11 foundational leaf/loop functions:
   `cpc_rd_u8`, `cpc_rd_u32`, `cpc_rd_u64`, `cpc_clear_facts`, `cpc_zero_u32`,
   `cpc_check_zero_bytes`, `cpc_sort_pack`, `cpc_node_addr`, `cpc_node_spack`,
   `cpc_local_pool_base`, and `cpc_op_child_at`.
-/

set_option autoImplicit false
set_option framecalc.check true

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

/-! ## 0. Private Arithmetic & Direct-WP Helpers -/

private theorem len_le64 {p n : Nat} (h : p + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p) h)

private theorem sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_succ' b a ▸ Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one

private theorem eq_mul8_of_mod8 {n : Nat} (h : n % 8 = 0) : 8 * (n / 8) = n := by
  have hd := Nat.div_add_mod n 8; rw [h, Nat.add_zero] at hd; exact hd

private theorem mod4_of_mod8 {n : Nat} (h : n % 8 = 0) : n % 4 = 0 := by
  rw [← eq_mul8_of_mod8 h, show 8 * (n / 8) = 4 * (2 * (n / 8)) from Nat.mul_assoc 4 2 _,
    Nat.mul_mod_right]

private theorem align8_of_mod8 {n : Nat} (h : n % 8 = 0) : Wire.align8 n = n := by
  dsimp only [Wire.align8]
  rw [← eq_mul8_of_mod8 h, Nat.add_comm _ 7, Nat.add_mul_div_left 7 _ (by decide),
    show 7 / 8 = 0 from rfl, Nat.zero_add, Nat.mul_comm]

private theorem add_mod8 {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) : (a + b) % 8 = 0 := by
  rw [Nat.add_mod, ha, hb]

private theorem mul16_mod8 (k : Nat) : (16 * k) % 8 = 0 := by
  rw [show 16 * k = 8 * (2 * k) from Nat.mul_assoc 8 2 k, Nat.mul_mod_right]

private theorem mask_f8_bit_lt3 {i : Nat} (hi : i < 3) :
    ((0xFFFFFFFFFFFFFFF8#64 : BitVec 64).toNat).testBit i = false := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ k => exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 3 k))

private theorem bv64_shl_ofNat_eq {x : BitVec 64} {k : Nat} (hk : k < 2 ^ 64)
    (hfit : 2 ^ k * x.toNat < 2 ^ 64) :
    x <<< BitVec.ofNat 64 k = BitVec.ofNat 64 (2 ^ k * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', bv64_ofNat_toNat_of_lt hk, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mul_comm, bv64_ofNat_toNat_of_lt hfit, Nat.mod_eq_of_lt hfit]

private theorem bv32_sw64_shl_eq (x : BitVec 32) (k : Nat) (hk : k < 2 ^ 64)
    (hm : 2 ^ k * 2 ^ 32 ≤ 2 ^ 64) :
    (BitVec.setWidth 64 x) <<< BitVec.ofNat 64 k = BitVec.ofNat 64 (2 ^ k * x.toNat) := by
  have hfit : 2 ^ k * (BitVec.setWidth 64 x).toNat < 2 ^ 64 := by
    rw [bv32_setWidth64_toNat]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left x.isLt (Nat.two_pow_pos k)) hm
  simpa only [bv32_setWidth64_toNat] using bv64_shl_ofNat_eq hk hfit

private theorem wp_loop_same1 {Γ : Env} {rs : List Ty} {t1 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1]] → Blocks Val Cont rs [[t1]]}
    {entry : Tup Cont [[t1]] → Expr Val Cont rs} (μ : Val t1 → Nat) (Inv : Val t1 → Prop)
    (hbody : ∀ (J : Cont [t1]) (x : Val t1),
      (∀ y, μ y < μ x → Inv y → J (y, ()) m) → Inv x →
      wp Γ Q X ((bodies (J, ())).get Member.here (x, ())) m)
    (hentry : ∀ (J : Cont [t1]), (∀ x, Inv x → J (x, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1]]) bodies entry) m :=
  wp_loop_vars1 μ (fun x ml => ml = m ∧ Inv x)
    (fun J x _ ih ⟨hm, hi⟩ => hm ▸ hbody J x (fun y hlt hi' => ih y m hlt ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x hi => hJ x m ⟨rfl, hi⟩)

private theorem wp_join_same1 {Γ : Env} {rs : List Ty} {t1 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1]] → Blocks Val Cont rs [[t1]]}
    {entry : Tup Cont [[t1]] → Expr Val Cont rs} (P : Val t1 → Prop)
    (hbody : ∀ (J : Cont [t1]) (x : Val t1), P x →
      wp Γ Q X ((bodies (J, ())).get Member.here (x, ())) m)
    (hentry : ∀ (J : Cont [t1]), (∀ x, P x → J (x, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1]]) bodies entry) m :=
  wp_join_same (fun xs => P xs.1) (fun J ⟨x, ⟨⟩⟩ hp => hbody J x hp)
    (fun J hJ => hentry J fun x hp => hJ (x, ()) hp)

/-! ## 1. `BitVec` Alignment, Wraparound, and `c0_record_bytes!` Slice Focus Helpers -/

public theorem ult_sub_max_false_toNat {ptr len : BitVec 64}
    (h : ((0xFFFFFFFFFFFFFFFF#64 - ptr).ult len) = false) :
    ptr.toNat + len.toNat < 2 ^ 64 := by
  have hle : ptr.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt ptr.isLt
  have hsub : (0xFFFFFFFFFFFFFFFF#64 - ptr).toNat = 2 ^ 64 - 1 - ptr.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
  have h1 : len.toNat ≤ 2 ^ 64 - 1 - ptr.toNat := hsub ▸ cpc_bv_ult_false h
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.add_le_add_left h1 ptr.toNat) (Nat.le_of_eq (Nat.add_sub_cancel' hle)))
    (by decide)

public theorem bv64_align8_eq {x : BitVec 64} (hx : x.toNat + 7 < 2 ^ 64) :
    (x + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 x.toNat) := by
  have hadd : (x + 7#64).toNat = x.toNat + 7 := bv64_add_toNat hx
  have hal_lt : Wire.align8 x.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self (x.toNat + 7) 8) hx
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hadd, bv64_ofNat_toNat_of_lt hal_lt]
  change (x.toNat + 7) &&& (0xFFFFFFFFFFFFFFF8#64 : BitVec 64).toNat = ((x.toNat + 7) / 8) * 8
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  by_cases hi64 : 64 ≤ i
  · have hpow := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi64)
    rw [Nat.testBit_lt_two_pow hpow,
      Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ 8) hpow), Bool.false_and]
  · by_cases hi3 : i < 3
    · have hsh : ((x.toNat + 7) / 8) * 8 = ((x.toNat + 7) / 8) <<< 3 := (Nat.shiftLeft_eq _ 3).symm
      rw [mask_f8_bit_lt3 hi3, Bool.and_false, hsh, Nat.testBit_shiftLeft,
        decide_eq_false (Nat.not_le.mpr hi3), Bool.false_and]
    · have hge3 : 3 ≤ i := Nat.le_of_not_lt hi3
      have hlt64 : i < 64 := Nat.lt_of_not_le hi64
      have hmBit : ((0xFFFFFFFFFFFFFFF8#64 : BitVec 64).toNat).testBit i = true := by
        change (~~~7#64 : BitVec 64).getLsbD i = true
        rw [BitVec.getLsbD_not, BitVec.getLsbD_ofNat, decide_eq_true hlt64, Bool.true_and,
          Bool.true_and, Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hge3))]
        rfl
      have hsh : ((x.toNat + 7) / 8) * 8 = ((x.toNat + 7) >>> 3) <<< 3 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      rw [hmBit, Bool.and_true, hsh, Nat.testBit_shiftLeft, decide_eq_true hge3, Bool.true_and,
        Nat.testBit_shiftRight, Nat.add_sub_cancel' hge3]

public theorem bv32_sw64_shl4_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x) <<< 4#64 = BitVec.ofNat 64 (16 * x.toNat) :=
  bv32_sw64_shl_eq x 4 (by decide) (by decide)

public theorem bv32_sw64_shl2_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x) <<< 2#64 = BitVec.ofNat 64 (4 * x.toNat) :=
  bv32_sw64_shl_eq x 2 (by decide) (by decide)

public theorem bv32_sw64_shl3_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x) <<< 3#64 = BitVec.ofNat 64 (8 * x.toNat) :=
  bv32_sw64_shl_eq x 3 (by decide) (by decide)

public theorem bv64_shl2_eq {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    x <<< 2#64 = BitVec.ofNat 64 (4 * x.toNat) :=
  bv64_shl_ofNat_eq (k := 2) (by decide) hx

public theorem bv64_hdr_off3_eq (a b c : BitVec 32) :
    (64 : Val i64) + ((BitVec.setWidth 64 a + BitVec.setWidth 64 b + BitVec.setWidth 64 c) <<<
      (4 : Val i64)) =
    BitVec.ofNat 64 (64 + 16 * (a.toNat + b.toNat + c.toNat)) := by
  change 64#64 + ((BitVec.setWidth 64 a + BitVec.setWidth 64 b + BitVec.setWidth 64 c) <<<
    4#64) = _
  have hab := cpc_bv64_sw_add_toNat a b
  have hsumLt : a.toNat + b.toNat + c.toNat < 2 ^ 32 + 2 ^ 32 + 2 ^ 32 :=
    Nat.add_lt_add (Nat.add_lt_add a.isLt b.isLt) c.isLt
  have habc : (BitVec.setWidth 64 a + BitVec.setWidth 64 b + BitVec.setWidth 64 c).toNat =
      a.toNat + b.toNat + c.toNat := by
    rw [bv64_add_toNat (by rw [hab, bv32_setWidth64_toNat]; exact Nat.lt_trans hsumLt (by decide)),
      hab, bv32_setWidth64_toNat]
  have h16Lt : 16 * (a.toNat + b.toNat + c.toNat) < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hsumLt (by decide)) (by decide)
  rw [bv64_shl_ofNat_eq (k := 4) (by decide) (by rw [habc]; exact h16Lt), habc]
  have h := ptr_add_ofNat_assoc 0#64 64 (16 * (a.toNat + b.toNat + c.toNat))
  rwa [BitVec.zero_add, BitVec.zero_add] at h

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
  fperm hm

public theorem bytes_focus_symRec {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : off + 16 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes (base + BitVec.ofNat 64 off) (symRecAt bs off).toBytes ⋆
      (bytes base (bs.take off) ⋆
       bytes (base + BitVec.ofNat 64 (off + 16)) (bs.drop (off + 16)) ⋆ R)) m := by
  rw [bytes_slice_rw base bs (symRecAt bs off).toBytes off 16 hlen hfit
    (symRecAt_toBytes hlen).symm] at hm
  fperm hm

public theorem bytes_focus_nodeRec {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : off + 16 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes (base + BitVec.ofNat 64 off) (nodeRecAt bs off).toBytes ⋆
      (bytes base (bs.take off) ⋆
       bytes (base + BitVec.ofNat 64 (off + 16)) (bs.drop (off + 16)) ⋆ R)) m := by
  rw [bytes_slice_rw base bs (nodeRecAt bs off).toBytes off 16 hlen hfit
    (nodeRecAt_toBytes hlen).symm] at hm
  fperm hm

public theorem bytes_focus_stepHdr {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : off + 16 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes (base + BitVec.ofNat 64 off) (stepHdrAt bs off).toBytes ⋆
      (bytes base (bs.take off) ⋆
       bytes (base + BitVec.ofNat 64 (off + 16)) (bs.drop (off + 16)) ⋆ R)) m := by
  rw [bytes_slice_rw base bs (stepHdrAt bs off).toBytes off 16 hlen hfit
    (stepHdrAt_toBytes hlen).symm] at hm
  fperm hm

public theorem cpcBufs_in0 {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    (bytes in0Ptr in0 ⋆ (if isCert then bytes certPtr cert ⋆ R else R)) m := by
  cases isCert with
  | true => simp only [cpcBufs, ↓reduceIte] at hm ⊢; rw [sep_assoc] at hm; exact hm
  | false => simp only [cpcBufs, Bool.false_eq_true, ↓reduceIte] at hm ⊢; exact hm

public theorem cpcBufs_cert {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hc : isCert = true) (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := by
  subst hc; simp only [cpcBufs, ↓reduceIte] at hm; fperm hm

/-! ### Section Bounds Consequences of `RawProbFramed` / `RawCertFramed` / `RawDagFramed` -/

private theorem align8_mod4 (n : Nat) : Wire.align8 n % 4 = 0 :=
  mod4_of_mod8 (Wire.align8_mod n)

private theorem align8_hdr_recs (a b c : Nat) :
    Wire.align8 (64 + a * 16) = 64 + 16 * a ∧
    Wire.align8 (64 + 16 * a + b * 16) = 64 + 16 * (a + b) ∧
    Wire.align8 (64 + 16 * (a + b) + c * 16) = 64 + 16 * (a + b + c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm a 16]; exact align8_of_mod8 (add_mod8 rfl (mul16_mod8 a))
  · rw [Nat.mul_comm b 16, Nat.add_assoc, ← Nat.mul_add]
    exact align8_of_mod8 (add_mod8 rfl (mul16_mod8 (a + b)))
  · rw [Nat.mul_comm c 16, Nat.add_assoc, ← Nat.mul_add]
    exact align8_of_mod8 (add_mod8 rfl (mul16_mod8 (a + b + c)))

private theorem align8_lit (base n : Nat) :
    Wire.align8 (Wire.align8 base + n * 8) = Wire.align8 base + 8 * n := by
  rw [Nat.mul_comm n 8]
  exact align8_of_mod8 (add_mod8 (Wire.align8_mod base) (Nat.mul_mod_right 8 n))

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
  have hrecs := align8_hdr_recs ph.nSorts.toNat ph.nSyms.toNat ph.nNodes.toNat
  rw [hrecs.1, hrecs.2.1, hrecs.2.2, align8_lit]
  simp only [Nat.mul_comm _ 4]
  let pOff := 64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat + ph.nNodes.toNat)
  have hm_p : pOff % 4 = 0 := mod4_of_mod8 (add_mod8 rfl (mul16_mod8 _))
  have hm_l : (Wire.align8 (pOff + 4 * ph.nPool.toNat) + 8 * ph.nLit.toNat) % 4 = 0 :=
    mod4_of_mod8 (add_mod8 (Wire.align8_mod _) (Nat.mul_mod_right 8 _))
  refine ⟨trivial, trivial, trivial, trivial, hm_p, Wire.align8_ge _, trivial, trivial, hm_l,
    Wire.align8_ge _, trivial, align8_mod4 _,
    Nat.le_trans (Wire.align8_ge _)
      (Nat.le_trans (Nat.le_add_right _ (4 * ph.nDt.toNat)) (Wire.align8_ge _)), trivial⟩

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
    lay.totalBytes ≤ in0.length :=
  let hp := probHeader_layout_props (probHdrAt in0).toWire
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
   hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
   hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2,
   hpf.2.2.2.2.2.2.2.1 ▸ hpf.2.2.2.2.2.2.1 ▸ Nat.le_add_right _ _⟩

public theorem probLayout_dt_bounds {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := (probHdrAt in0).toWire
    let lay := ph.layout
    lay.dtOff % 8 = 0 ∧
    lay.dtOff % 4 = 0 ∧
    lay.lemmaOff + 4 * ph.nLemmas.toNat ≤ lay.dtOff ∧
    lay.dtOff + 4 * ph.nDt.toNat ≤ lay.totalBytes ∧
    lay.totalBytes = Wire.align8 (lay.dtOff + 4 * ph.nDt.toNat) ∧
    lay.totalBytes ≤ in0.length := by
  have hpb := probLayout_bounds hpf
  have hdt8 : (probHdrAt in0).toWire.layout.dtOff % 8 = 0 := Wire.align8_mod _
  have htotEq : (probHdrAt in0).toWire.layout.totalBytes =
      Wire.align8 ((probHdrAt in0).toWire.layout.dtOff + 4 * (probHdrAt in0).toWire.nDt.toNat) := by
    simp only [ProbHeader.layout, Nat.mul_comm _ 4]
  exact ⟨hdt8, mod4_of_mod8 hdt8, hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ Wire.align8_ge _,
    htotEq ▸ Wire.align8_ge _, htotEq, hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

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
  have hrecs := align8_hdr_recs ch.nSortsX.toNat ch.nSymsX.toNat ch.nNodesX.toNat
  rw [hrecs.1, hrecs.2.1, hrecs.2.2, align8_lit]
  simp only [Nat.mul_comm _ 4]
  let pOff := 64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat + ch.nNodesX.toNat)
  have hm_p : pOff % 4 = 0 := mod4_of_mod8 (add_mod8 rfl (mul16_mod8 _))
  have hm_l : (Wire.align8 (pOff + 4 * ch.nPoolX.toNat) + 8 * ch.nLitX.toNat) % 4 = 0 :=
    mod4_of_mod8 (add_mod8 (Wire.align8_mod _) (Nat.mul_mod_right 8 _))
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
    lay.totalBytes = cert.length :=
  let hc := certHeader_layout_props (certHdrAt cert).toWire
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
   hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
   hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2, hcf.2.2.2.2.1⟩

private theorem prob_poolOff_le_len {in0 : List UInt8} (hpf : RawProbFramed in0) :
    64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + (probHdrAt in0).toWire.nSyms.toNat +
      (probHdrAt in0).toWire.nNodes.toNat) ≤ in0.length := by
  have hp := probLayout_bounds hpf
  exact hp.2.2.2.1 ▸ Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hp.2.2.2.2.2.1)
    (Nat.le_trans (hp.2.2.2.2.2.2.2.1 ▸ Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hp.2.2.2.2.2.2.2.2.2.1)
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hp.2.2.2.2.2.2.2.2.2.2.2.2.1)
          hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))

private theorem cert_poolXOff_le_len {cert : List UInt8} (hcf : RawCertFramed cert) :
    64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + (certHdrAt cert).toWire.nSymsX.toNat +
      (certHdrAt cert).toWire.nNodesX.toNat) ≤ cert.length := by
  have hc := certLayout_bounds hcf
  exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hc.2.2.2.1 ▸
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hc.2.2.2.2.2.1)
      (Nat.le_trans (hc.2.2.2.2.2.2.2.1 ▸ Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hc.2.2.2.2.2.2.2.2.2.1)
          (Nat.le_trans (Nat.le_add_right _ _) hc.2.2.2.2.2.2.2.2.2.2.2.1)))

private theorem node_off_le {nS nY nN nid len : Nat}
    (hpLe : 64 + 16 * (nS + nY + nN) ≤ len) (hnid : nid < nN) :
    64 + 16 * (nS + nY + nid) + 16 ≤ len := by
  rw [Nat.add_assoc 64, ← Nat.mul_succ 16]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.add_le_add_left hnid (nS + nY))) 64) hpLe

private theorem sort_off_le {nS nY nN sid len : Nat}
    (hpLe : 64 + 16 * (nS + nY + nN) ≤ len) (hsid : sid < nS) :
    64 + 16 * sid + 16 ≤ len := by
  rw [Nat.add_assoc 64, ← Nat.mul_succ 16]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.le_trans hsid (Nat.le_trans (Nat.le_add_right nS nY) (Nat.le_add_right _ nN)))) 64) hpLe

private theorem rawNode_isCert_true {isCert : Bool} {in0 cert : List UInt8} {nid : Nat}
    (hnid : nid < rawNodeBound isCert in0 cert)
    (hlt : ¬ nid < (probHdrAt in0).toWire.nNodes.toNat) : isCert = true := by
  cases isCert with
  | true => rfl
  | false => simp only [rawNodeBound, Bool.false_eq_true, ↓reduceIte] at hnid; exact absurd hnid hlt

private theorem cert_sub_lt {a b n : Nat} (hge : ¬ n < a) (hlt : n < a + b) : n - a < b :=
  Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (Nat.add_comm a b ▸ hlt)

public theorem focus_rawNodeRec {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {nid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hnid : nid < rawNodeBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    ∃ R_node : Mem 64 → Prop,
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆
        R_node) m := by
  have hpf := hdag.1; have hin0Fit := hdag.2.1; have hcertBranch := hdag.2.2
  by_cases hlt : nid < (probHdrAt in0).toWire.nNodes.toNat
  · have hm1 := bytes_focus_nodeRec (node_off_le (prob_poolOff_le_len hpf) hlt)
      (len_le64 hin0Fit) (cpcBufs_in0 hm)
    have hA : rawNodeAddr in0Ptr certPtr in0 cert nid =
        in0Ptr + BitVec.ofNat 64 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          (probHdrAt in0).toWire.nSyms.toNat + nid)) := by
      dsimp only [rawNodeAddr]; rw [ite_eq_left hlt]
    have hR : rawNodeRec in0 cert nid =
        nodeRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          (probHdrAt in0).toWire.nSyms.toNat + nid)) := by
      dsimp only [rawNodeRec]; rw [ite_eq_left hlt]
    exact ⟨_, hA.symm ▸ hR.symm ▸ hm1⟩
  · have hisCert := rawNode_isCert_true hnid hlt
    rw [hisCert] at hcertBranch hnid
    simp only [rawNodeBound, ↓reduceIte] at hcertBranch hnid
    have hm1 := bytes_focus_nodeRec
      (node_off_le (cert_poolXOff_le_len hcertBranch.1) (cert_sub_lt hlt hnid))
      (len_le64 hcertBranch.2.1) (cpcBufs_cert hisCert hm)
    have hA : rawNodeAddr in0Ptr certPtr in0 cert nid =
        certPtr + BitVec.ofNat 64 (64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
          (certHdrAt cert).toWire.nSymsX.toNat +
          (nid - (probHdrAt in0).toWire.nNodes.toNat))) := by
      dsimp only [rawNodeAddr]; rw [ite_eq_right hlt]
    have hR : rawNodeRec in0 cert nid =
        nodeRecAt cert (64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
          (certHdrAt cert).toWire.nSymsX.toNat +
          (nid - (probHdrAt in0).toWire.nNodes.toNat))) := by
      dsimp only [rawNodeRec]; rw [ite_eq_right hlt]
    exact ⟨_, hA.symm ▸ hR.symm ▸ hm1⟩

public theorem focus_probHdr_and_rawNodeRec {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {nid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hnid : nid < rawNodeBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    ∃ R_both : Mem 64 → Prop,
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆
        R_both) m := by
  have hpf := hdag.1; have hin0Fit := hdag.2.1; have hcertBranch := hdag.2.2
  have hin0Le := len_le64 hin0Fit
  have hm0 := bytes_focus_probHdr hpf.1 hin0Le (cpcBufs_in0 hm)
  by_cases hlt : nid < (probHdrAt in0).toWire.nNodes.toNat
  · let relOff := 16 * ((probHdrAt in0).toWire.nSorts.toNat +
      (probHdrAt in0).toWire.nSyms.toNat + nid)
    have hm1 : (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := fperm% hm0
    have hA : rawNodeAddr in0Ptr certPtr in0 cert nid = in0Ptr + BitVec.ofNat 64 (64 + relOff) := by
      dsimp only [rawNodeAddr]; rw [ite_eq_left hlt]
    have hR : rawNodeRec in0 cert nid = nodeRecAt in0 (64 + relOff) := by
      dsimp only [rawNodeRec]; rw [ite_eq_left hlt]
    have hm2 := bytes_focus_nodeRec (off := relOff)
      (by rw [List.length_drop]
          exact Nat.le_sub_of_add_le'
            (Nat.add_assoc 64 relOff 16 ▸ node_off_le (prob_poolOff_le_len hpf) hlt))
      (List.length_drop ▸ Nat.le_trans (Nat.sub_le _ _) hin0Le) hm1
    rw [nodeRecAt_drop 64 relOff, ptr_add_ofNat_assoc in0Ptr 64 relOff, ← hA, ← hR] at hm2
    exact ⟨_, (by fperm hm2)⟩
  · have hisCert := rawNode_isCert_true hnid hlt
    rw [hisCert] at hcertBranch hnid hm0
    simp only [rawNodeBound, ↓reduceIte] at hcertBranch hnid hm0
    let cOff := 64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
      (certHdrAt cert).toWire.nSymsX.toNat + (nid - (probHdrAt in0).toWire.nNodes.toNat))
    have hm1 : (bytes certPtr cert ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆ bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m :=
      fperm% hm0
    have hm2 := bytes_focus_nodeRec
      (node_off_le (cert_poolXOff_le_len hcertBranch.1) (cert_sub_lt hlt hnid))
      (len_le64 hcertBranch.2.1) hm1
    have hA : rawNodeAddr in0Ptr certPtr in0 cert nid = certPtr + BitVec.ofNat 64 cOff := by
      dsimp only [rawNodeAddr]; rw [ite_eq_right hlt]
    have hR : rawNodeRec in0 cert nid = nodeRecAt cert cOff := by
      dsimp only [rawNodeRec]; rw [ite_eq_right hlt]
    rw [← hA, ← hR] at hm2
    exact ⟨_, (by fperm hm2)⟩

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
  have hpf := hdag.1; have hin0Fit := hdag.2.1; have hcertBranch := hdag.2.2
  simp only [↓reduceIte] at hcertBranch
  simp only [rawNodeBound, ↓reduceIte] at hnid
  have hnotLt : ¬ nid < (probHdrAt in0).toWire.nNodes.toNat := Nat.not_lt.mpr hge
  let relOff := 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
    (certHdrAt cert).toWire.nSymsX.toNat + (nid - (probHdrAt in0).toWire.nNodes.toNat))
  have hcertLe := len_le64 hcertBranch.2.1
  have hm0 := bytes_focus_probHdr hpf.1 (len_le64 hin0Fit) (cpcBufs_in0 hm)
  simp only [↓reduceIte] at hm0
  have hm1 : (bytes certPtr cert ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m :=
    fperm% hm0
  have hm2 := bytes_focus_certHdr hcertBranch.1.1 hcertLe hm1
  have hm3 : (bytes (certPtr + 64#64) (cert.drop 64) ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ bytes certPtr (certHdrAt cert).toBytes ⋆
       bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := fperm% hm2
  have hm4 := bytes_focus_nodeRec (off := relOff)
    (by rw [List.length_drop]
        exact Nat.le_sub_of_add_le'
          (Nat.add_assoc 64 relOff 16 ▸
            node_off_le (cert_poolXOff_le_len hcertBranch.1) (cert_sub_lt hnotLt hnid)))
    (List.length_drop ▸ Nat.le_trans (Nat.sub_le _ _) hcertLe) hm3
  have hA : rawNodeAddr in0Ptr certPtr in0 cert nid = certPtr + BitVec.ofNat 64 (64 + relOff) := by
    dsimp only [rawNodeAddr]; rw [ite_eq_right hnotLt]
  have hR : rawNodeRec in0 cert nid = nodeRecAt cert (64 + relOff) := by
    dsimp only [rawNodeRec]; rw [ite_eq_right hnotLt]
  rw [nodeRecAt_drop 64 relOff, ptr_add_ofNat_assoc certPtr 64 relOff, ← hA, ← hR] at hm4
  exact ⟨_, (by fperm hm4)⟩

/-! ## 2. Foundational WP Soundness Proofs (`<= std3`) -/

private theorem wp_load_slice_bits {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n b : Nat} {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {a : Arg Val i64}
    (off : Nat) {k : Val (.bits n) → Expr Val Cont rs}
    (htb : (Ty.bits n).bytes = b) (hbLe : b ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hlen : off + b ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hk : wp Γ Q X (k (BitVec.ofInt n (Int.ofBytes ((bs.drop off).take b)))) m) :
    wp Γ Q X (.load (.bits n) a k) m := by
  have hm1 := hm
  rw [bytes_slice base bs off b hlen hfit, sep_assoc] at hm1
  have htl : ((bs.drop off).take b).length = b :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hlen)
  refine FC.C0Stepper.wp_load_of Γ Q X (.bits n) a k m _ ?_ hk
  rw [ha]; exact FC.C0Stepper.loadVal_bits_of_bytes hm1 (htl.trans htb.symm) (htb ▸ hbLe)

private theorem wp_load_rec_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {a : Arg Val i64}
    (off : Nat) {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hlen : off + 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (ha : a.val = base + BitVec.ofNat 64 off) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hm1 := hm
  rw [bytes_slice base bs off 4 hlen hfit, hslice, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]; exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (by decide)

private theorem ld_hdr64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base bs ⋆ R) m)
    (hl : bs.length = 64) (hb : off + 4 ≤ 64)
    (hs : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (ha : a.val = base + BitVec.ofNat 64 off) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_rec_u32 off hm hs (hl ▸ hb) (by rw [hl]; decide) ha hk

private theorem ld_rec16 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base bs ⋆ R) m)
    (hl : bs.length = 16) (hb : off + 4 ≤ 16)
    (hs : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (ha : a.val = base + BitVec.ofNat 64 off) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_rec_u32 off hm hs (hl ▸ hb) (by rw [hl]; decide) ha hk

private theorem wp_store_array_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i))
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

private theorem bv32_sw64_mul4_eq (x : BitVec 32) :
    BitVec.setWidth 64 x * (4 : Val i64) = BitVec.ofNat 64 (4 * x.toNat) := by
  change BitVec.setWidth 64 x * 4#64 = _
  apply BitVec.eq_of_toNat_eq
  rw [bv32_setWidth64_mul4_toNat, bv64_ofNat_toNat_of_lt
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) (by decide))]

public theorem cpc_rd_u8_wp (Γ : Env) :
    ∀ xs m Q X, cpcRdU8Spec xs m Q X → Func.wp Γ cpc_rd_u8_body xs m Q X := by
  rintro ⟨subBase, byteOff, ⟨⟩⟩ m Q X ⟨base, bs, baseByte, R, hpre⟩
  have hsub := hpre.1; have hfit := hpre.2.1; have hlt := hpre.2.2.1
  have hm := hpre.2.2.2.1; have hQ := hpre.2.2.2.2
  subst hsub
  have haddr : base + BitVec.ofNat 64 baseByte + byteOff =
      base + BitVec.ofNat 64 (baseByte + byteOff.toNat) := by
    conv => lhs; rw [cpc_bv64_eq_ofNat_toNat byteOff]
    exact ptr_add_ofNat_assoc base baseByte byteOff.toNat
  dsimp only [Func.wp, cpc_rd_u8_body]; fsteps_straight
  refine wp_load_slice_bits (n := 8) (b := 1) (baseByte + byteOff.toNat) rfl (by decide)
    hm haddr hlt (len_le64 hfit) ?_
  fsteps_straight
  rw [ofInt8_ofBytes_take1 bs _ hlt, ← list_getD_eq_getElem bs 0 hlt]
  have hsw : BitVec.setWidth 32 (BitVec.ofNat 8 (bs.getD (baseByte + byteOff.toNat) 0).toNat) =
      BitVec.ofNat 32 (bs.getD (baseByte + byteOff.toNat) 0).toNat := by
    apply BitVec.eq_of_toNat_eq
    have hb := (bs.getD (baseByte + byteOff.toNat) 0).toNat_lt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  exact hsw ▸ hQ

public theorem cpc_rd_u32_wp (Γ : Env) :
    ∀ xs m Q X, cpcRdU32Spec xs m Q X → Func.wp Γ cpc_rd_u32_body xs m Q X := by
  rintro ⟨subBase, wordIdx, ⟨⟩⟩ m Q X ⟨base, bs, baseWord, R, hpre⟩
  have hsub := hpre.1; have hfit := hpre.2.1; have hlt := hpre.2.2.1
  have hm := hpre.2.2.2.1; have hQ := hpre.2.2.2.2
  subst hsub
  have h4lt : 4 * wordIdx.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_left _ baseWord))
        (Nat.le_trans (Nat.le_add_right _ 4) hlt))
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have haddr : base + BitVec.ofNat 64 (4 * baseWord) + wordIdx * (4 : Val i64) =
      base + BitVec.ofNat 64 (4 * (baseWord + wordIdx.toNat)) := by
    rw [cpc_bv64_mul4_eq_ofNat h4lt, ptr_add_ofNat_assoc, ← Nat.mul_add]
  dsimp only [Func.wp, cpc_rd_u32_body]; fsteps_straight
  refine wp_load_slice_bits (n := 32) (b := 4) (4 * (baseWord + wordIdx.toNat)) rfl (by decide)
    hm haddr hlt (len_le64 hfit) ?_
  fsteps_straight; rw [ofInt32_ofBytes_take4 bs _ hlt]; exact hQ

public theorem cpc_rd_u64_wp (Γ : Env) :
    ∀ xs m Q X, cpcRdU64Spec xs m Q X → Func.wp Γ cpc_rd_u64_body xs m Q X := by
  rintro ⟨subBase, qwordIdx, ⟨⟩⟩ m Q X ⟨base, bs, byteOff, R, hpre⟩
  have hsub := hpre.1; have hfit := hpre.2.1; have hlt := hpre.2.2.1
  have hm := hpre.2.2.2.1; have hQ := hpre.2.2.2.2
  subst hsub
  have h8lt : 8 * qwordIdx.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ byteOff) (Nat.le_trans (Nat.le_add_right _ 8) hlt))
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have haddr : base + BitVec.ofNat 64 byteOff + qwordIdx * (8 : Val i64) =
      base + BitVec.ofNat 64 (byteOff + 8 * qwordIdx.toNat) := by
    rw [cpc_bv64_mul8_eq_ofNat h8lt, ptr_add_ofNat_assoc]
  dsimp only [Func.wp, cpc_rd_u64_body]; fsteps_straight
  refine wp_load_slice_bits (n := 64) (b := 8) (byteOff + 8 * qwordIdx.toNat) rfl (by decide)
    hm haddr hlt (len_le64 hfit) ?_
  fsteps_straight; exact hQ

private theorem clearFactsRange_self (xs : List (BitVec 32)) {lo : Nat} :
    clearFactsRange xs lo lo = xs := by
  apply List.ext_getElem (by simp only [clearFactsRange, List.length_ofFn])
  intro k _ _
  simp only [clearFactsRange, List.getElem_ofFn]
  exact ite_eq_right fun ⟨h1, h2⟩ => Nat.lt_irrefl lo (Nat.lt_of_le_of_lt h1 h2)

private theorem clearFactsRange_step (xs : List (BitVec 32)) {lo i : Nat}
    (hloi : lo ≤ i) (hilt : i < xs.length) :
    (clearFactsRange xs lo i).set i 0xFFFFFFFF#32 = clearFactsRange xs lo (i + 1) := by
  apply List.ext_getElem (by simp only [List.length_set, clearFactsRange, List.length_ofFn])
  intro k _ _
  by_cases hki : k = i
  · subst hki; rw [List.getElem_set_self]
    simp only [clearFactsRange, List.getElem_ofFn]
    exact (ite_eq_left ⟨hloi, Nat.lt_succ_self k⟩).symm
  · rw [List.getElem_set_ne (Ne.symm hki)]
    simp only [clearFactsRange, List.getElem_ofFn]
    have heq : (lo ≤ k ∧ k < i) ↔ (lo ≤ k ∧ k < i + 1) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, Nat.lt_succ_of_lt h2⟩,
       fun ⟨h1, h2⟩ => ⟨h1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2) hki⟩⟩
    simp only [heq]

public theorem cpc_clear_facts_wp (Γ : Env) :
    ∀ xs m Q X, cpcClearFactsSpec xs m Q X → Func.wp Γ cpc_clear_facts_body xs m Q X := by
  rintro ⟨factBase, lo, hi, ⟨⟩⟩ m Q X ⟨xs, R, hpre⟩
  have hlohi := hpre.2.1; have hhile := hpre.2.2.1
  have hm := hpre.2.2.2.2.1; have hQ := hpre.2.2.2.2.2
  dsimp only [Func.wp, cpc_clear_facts_body]; fsteps_straight
  refine wp_loop_vars1 (fun i => hi.toNat - i.toNat)
    (fun i ml => lo.toNat ≤ i.toNat ∧ i.toNat ≤ hi.toNat ∧
      (array (t := i32) factBase (clearFactsRange xs lo.toNat i.toNat) ⋆ R) ml)
    (fun _ i ml ih hinv => ?_) (fun _ hJ => ?_)
  · fsteps_straight
    fguard_split hilt hige
    · fsteps_straight
      have hiLen : i.toNat < xs.length := Nat.lt_of_lt_of_le hilt hhile
      have hcfLen : i.toNat < (clearFactsRange xs lo.toNat i.toNat).length := by
        simpa only [clearFactsRange, List.length_ofFn] using hiLen
      refine wp_store_array_u32 factBase i.toNat hcfLen hinv.2.2
        (by dsimp only [Arg.val]; rw [bv32_sw64_mul4_eq]; rfl) fun m' hm' => ?_
      fsteps_straight
      have hsucc := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hilt hi.isLt)
      change (array (t := i32) factBase
        ((clearFactsRange xs lo.toNat i.toNat).set i.toNat 0xFFFFFFFF#32) ⋆ R) m' at hm'
      rw [clearFactsRange_step xs hinv.1 hiLen] at hm'
      exact ih (i + (1 : Val i32)) m' (by rw [hsucc]; exact sub_succ_lt hilt)
        ⟨hsucc ▸ Nat.le_succ_of_le hinv.1, hsucc ▸ hilt, hsucc ▸ hm'⟩
    · fsteps_straight; exact hQ ml ((Nat.le_antisymm hinv.2.1 hige) ▸ hinv.2.2)
  · fsteps_straight; rw [← clearFactsRange_self xs] at hm
    exact hJ lo m ⟨Nat.le_refl _, hlohi, hm⟩

private theorem zeroU32Prefix_zero (xs : List (BitVec 32)) :
    zeroU32Prefix xs 0 = xs := by
  apply List.ext_getElem (by simp only [zeroU32Prefix, List.length_ofFn])
  intro k _ _
  simp only [zeroU32Prefix, List.getElem_ofFn, Nat.not_lt_zero, ↓reduceIte]

private theorem zeroU32Prefix_step (xs : List (BitVec 32)) {i : Nat} (hilt : i < xs.length) :
    (zeroU32Prefix xs i).set i 0#32 = zeroU32Prefix xs (i + 1) := by
  apply List.ext_getElem (by simp only [List.length_set, zeroU32Prefix, List.length_ofFn])
  intro k _ _
  by_cases hki : k = i
  · subst hki; rw [List.getElem_set_self]
    simp only [zeroU32Prefix, List.getElem_ofFn, Nat.lt_succ_self, ↓reduceIte]
  · rw [List.getElem_set_ne (Ne.symm hki)]
    simp only [zeroU32Prefix, List.getElem_ofFn]
    have heq : k < i ↔ k < i + 1 :=
      ⟨Nat.lt_succ_of_lt, fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hki⟩
    simp only [heq]

public theorem cpc_zero_u32_wp (Γ : Env) :
    ∀ xs m Q X, cpcZeroU32Spec xs m Q X → Func.wp Γ cpc_zero_u32_body xs m Q X := by
  rintro ⟨arrBase, count, ⟨⟩⟩ m Q X ⟨xs, R, hpre⟩
  have hcle := hpre.2.1; have hm := hpre.2.2.2.1; have hQ := hpre.2.2.2.2
  dsimp only [Func.wp, cpc_zero_u32_body]; fsteps_straight
  refine wp_loop_vars1 (fun i => count.toNat - i.toNat)
    (fun i ml => i.toNat ≤ count.toNat ∧
      (array (t := i32) arrBase (zeroU32Prefix xs i.toNat) ⋆ R) ml)
    (fun _ i ml ih hinv => ?_) (fun _ hJ => ?_)
  · fsteps_straight
    fguard_split hilt hige
    · fsteps_straight
      have hiLen : i.toNat < xs.length := Nat.lt_of_lt_of_le hilt hcle
      have hzfLen : i.toNat < (zeroU32Prefix xs i.toNat).length := by
        simpa only [zeroU32Prefix, List.length_ofFn] using hiLen
      refine wp_store_array_u32 arrBase i.toNat hzfLen hinv.2
        (by dsimp only [Arg.val]; rw [bv32_sw64_mul4_eq]; rfl) fun m' hm' => ?_
      fsteps_straight
      have hsucc := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hilt count.isLt)
      change (array (t := i32) arrBase
        ((zeroU32Prefix xs i.toNat).set i.toNat 0#32) ⋆ R) m' at hm'
      rw [zeroU32Prefix_step xs hiLen] at hm'
      exact ih (i + (1 : Val i32)) m' (by rw [hsucc]; exact sub_succ_lt hilt)
        ⟨hsucc ▸ hilt, hsucc ▸ hm'⟩
    · fsteps_straight; exact hQ ml ((Nat.le_antisymm hinv.1 hige) ▸ hinv.2)
  · fsteps_straight; rw [← zeroU32Prefix_zero xs] at hm
    exact hJ 0#32 m ⟨Nat.zero_le _, hm⟩

private theorem u8_eq_zero_of_ofNat32 {b : UInt8} (h : BitVec.ofNat 32 b.toNat = 0#32) :
    b = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide))] at h1
  exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h1)

public theorem cpc_check_zero_bytes_wp (Γ : Env)
    (hRd8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) :
    ∀ xs m Q X, cpcCheckZeroBytesSpec xs m Q X →
      Func.wp Γ cpc_check_zero_bytes_body xs m Q X := by
  rintro ⟨base, lo, hi, ⟨⟩⟩ m Q X ⟨bs, R, hpre⟩
  have hfit := hpre.1; have hlohi := hpre.2.1; have hhile := hpre.2.2.1
  have hm := hpre.2.2.2.1; have hQ := hpre.2.2.2.2
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_check_zero_bytes_body]; fsteps_straight
  refine wp_loop_same1 (fun k => hi.toNat - k.toNat)
    (fun k => lo.toNat ≤ k.toNat ∧ k.toNat ≤ hi.toNat ∧
      ∀ j, lo.toNat ≤ j → j < k.toNat → bs.getD j 0 = 0)
    (fun _ k ih hinv => ?_) (fun _ hJ => ?_)
  · fsteps_straight
    fguard_split hk_lt hk_ge
    · fsteps_straight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd8
      refine ⟨base, bs, 0, R, (BitVec.add_zero base).symm, hfit,
        by rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le hk_lt hhile, hm, ?_⟩
      rw [Nat.zero_add]
      fsteps_straight; fguard_ok herr0 => hbnz
      have hbk0 := u8_eq_zero_of_ofNat32 hbnz
      have hsucc := Index64.bv64_add1_toNat (Nat.lt_of_le_of_lt hk_lt hi.isLt)
      fsteps_straight
      refine ih (k + 1#64) (by rw [hsucc]; exact sub_succ_lt hk_lt)
        ⟨hsucc ▸ Nat.le_succ_of_le hinv.1, hsucc ▸ hk_lt, fun j hlo_j hj_lt => ?_⟩
      rw [hsucc] at hj_lt
      by_cases hjk : j = k.toNat
      · subst hjk; exact hbk0
      · exact hinv.2.2 j hlo_j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj_lt) hjk)
    · fsteps_straight
      exact hQ 1#64 (Or.inr rfl) (fun _ => (Nat.le_antisymm hinv.2.1 hk_ge) ▸ hinv.2.2)
  · fsteps_straight
    exact hJ lo ⟨Nat.le_refl _, hlohi,
      fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩

public theorem cpc_sort_pack_wp (Γ : Env) :
    ∀ xs m Q X, cpcSortPackSpec xs m Q X → Func.wp Γ cpc_sort_pack_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nSorts, sid, ⟨⟩⟩ m Q X ⟨isCert, in0, cert, R, hpre⟩
  have hdag := hpre.1; have hns := hpre.2.1; have hsid := hpre.2.2.1
  have hm := hpre.2.2.2.1; have hQ := hpre.2.2.2.2
  have hpf := hdag.1; have hin0Fit := hdag.2.1; have hcertBranch := hdag.2.2
  let addr0 : BitVec 64 :=
    if sid.toNat < nSorts.toNat then in0Ptr + BitVec.ofNat 64 (64 + 16 * sid.toNat)
    else certPtr + BitVec.ofNat 64 (64 + 16 * (sid.toNat - nSorts.toNat))
  have hmSr : ∃ R' : Mem 64 → Prop,
      (bytes addr0 (rawSortRec in0 cert nSorts.toNat sid.toNat).toBytes ⋆ R') m := by
    by_cases hlt : sid.toNat < nSorts.toNat
    · have hsr := bytes_focus_sortRec (sort_off_le (prob_poolOff_le_len hpf) (hns ▸ hlt))
        (len_le64 hin0Fit) (cpcBufs_in0 hm)
      simp only [addr0, rawSortRec, ite_eq_left hlt]; exact ⟨_, hsr⟩
    · have hisCert : isCert = true := by
        cases isCert with
        | true => rfl
        | false =>
          simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte] at hsid
          exact absurd (hns.symm ▸ hsid) hlt
      rw [hisCert] at hcertBranch hsid
      simp only [rawSortBound, ↓reduceIte] at hcertBranch hsid
      have hsr := bytes_focus_sortRec
        (sort_off_le (cert_poolXOff_le_len hcertBranch.1) (cert_sub_lt (hns ▸ hlt) hsid))
        (len_le64 hcertBranch.2.1) (cpcBufs_cert hisCert hm)
      rw [← hns] at hsr
      simp only [addr0, rawSortRec, ite_eq_right hlt]; exact ⟨_, hsr⟩
  obtain ⟨R', hmFocus⟩ := hmSr
  dsimp only [Func.wp, cpc_sort_pack_body]; fsteps_straight
  refine wp_join_same1 (fun addr => addr = addr0) (fun _ addr haddr => ?_) (fun _ hJ => ?_)
  · subst haddr
    let sr := rawSortRec in0 cert nSorts.toNat sid.toNat
    fsteps_straight
    refine ld_rec16 4 hmFocus sr.toBytes_length (by decide) sr.slice_kind rfl ?_
    fsteps_straight
    refine ld_rec16 8 hmFocus sr.toBytes_length (by decide) sr.slice_a rfl ?_
    fsteps_straight; exact hQ
  · fsteps_straight
    fguard_split hlt hge
    · fsteps_straight; refine hJ _ ?_
      dsimp only [addr0]; rw [ite_eq_left hlt]
      change in0Ptr + 64#64 + (BitVec.setWidth 64 sid <<< 4#64) = _
      rw [bv32_sw64_shl4_eq]; exact ptr_add_ofNat_assoc in0Ptr 64 (16 * sid.toNat)
    · fsteps_straight; refine hJ _ ?_
      dsimp only [addr0]; rw [ite_eq_right (Nat.not_lt.mpr hge)]
      have hsub := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)
      change certPtr + 64#64 + (BitVec.setWidth 64 (sid - nSorts) <<< 4#64) = _
      rw [bv32_sw64_shl4_eq, hsub]
      exact ptr_add_ofNat_assoc certPtr 64 (16 * (sid.toNat - nSorts.toNat))

public theorem cpc_node_addr_wp (Γ : Env) :
    ∀ xs m Q X, cpcNodeAddrSpec xs m Q X → Func.wp Γ cpc_node_addr_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨isCert, in0, cert, R, hpre⟩
  have hdag := hpre.1; have hnid := hpre.2.1; have hm := hpre.2.2.1; have hQ := hpre.2.2.2
  have hpf := hdag.1; have hin0Fit := hdag.2.1; have hcertBranch := hdag.2.2
  let ph := probHdrAt in0
  have hmPh := bytes_focus_probHdr hpf.1 (len_le64 hin0Fit) (cpcBufs_in0 hm)
  dsimp only [Func.wp, cpc_node_addr_body]; fsteps_straight
  refine ld_hdr64 16 hmPh ph.toBytes_length (by decide) ph.slice_n_nodes rfl ?_
  fsteps_straight
  fguard_split hlt hge
  · fsteps_straight
    refine ld_hdr64 8 hmPh ph.toBytes_length (by decide) ph.slice_n_sorts rfl ?_
    fsteps_straight
    refine ld_hdr64 12 hmPh ph.toBytes_length (by decide) ph.slice_n_syms rfl ?_
    fsteps_straight
    have hlt' : nid.toNat < (probHdrAt in0).toWire.nNodes.toNat := hlt
    have hns : (probHdrAt in0).toWire.nSorts.toNat = ph.n_sorts.toNat := rfl
    have hny : (probHdrAt in0).toWire.nSyms.toNat = ph.n_syms.toNat := rfl
    dsimp only [rawNodeAddr] at hQ
    rw [ite_eq_left hlt', hns, hny, ← bv64_hdr_off3_eq ph.n_sorts ph.n_syms nid,
      ← BitVec.add_assoc] at hQ
    exact hQ
  · have hnotLt : ¬ nid.toNat < (probHdrAt in0).toWire.nNodes.toNat := Nat.not_lt.mpr hge
    have hisCert := rawNode_isCert_true hnid hnotLt
    rw [hisCert] at hcertBranch hmPh
    simp only [↓reduceIte] at hcertBranch hmPh
    let ch := certHdrAt cert
    have hmCh := bytes_focus_certHdr hcertBranch.1.1 (len_le64 hcertBranch.2.1)
      (by fperm hmPh : (bytes certPtr cert ⋆
        (bytes in0Ptr ph.toBytes ⋆ bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m)
    fsteps_straight
    refine ld_hdr64 8 hmCh ch.toBytes_length (by decide) ch.slice_n_sorts_x rfl ?_
    fsteps_straight
    refine ld_hdr64 12 hmCh ch.toBytes_length (by decide) ch.slice_n_syms_x rfl ?_
    fsteps_straight
    refine ld_hdr64 16 hmPh ph.toBytes_length (by decide) ph.slice_n_nodes rfl ?_
    fsteps_straight
    have hsub : (nid - ph.n_nodes).toNat = nid.toNat - (probHdrAt in0).toWire.nNodes.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)
    have hcns : (certHdrAt cert).toWire.nSortsX.toNat = ch.n_sorts_x.toNat := rfl
    have hcny : (certHdrAt cert).toWire.nSymsX.toNat = ch.n_syms_x.toNat := rfl
    dsimp only [rawNodeAddr] at hQ
    rw [ite_eq_right hnotLt, hcns, hcny, ← hsub,
      ← bv64_hdr_off3_eq ch.n_sorts_x ch.n_syms_x (nid - ph.n_nodes), ← BitVec.add_assoc] at hQ
    exact hQ

public theorem cpc_node_spack_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSort : Γ.Has "cpc_sort_pack" cpcSortPackSpec) :
    ∀ xs m Q X, cpcNodeSpackSpec xs m Q X → Func.wp Γ cpc_node_spack_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨isCert, in0, cert, R, hpre⟩
  have hdag := hpre.1; have hnid := hpre.2.1; have hsid := hpre.2.2.1
  have hm := hpre.2.2.2.1; have hQ := hpre.2.2.2.2
  dsimp only [Func.wp, cpc_node_spack_body]; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCert, in0, cert, R, hdag, hnid, hm, ?_⟩
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hnid hm
  have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid.toNat)
        (rawNodeRec in0 cert nid.toNat).toBytes ⋆ Rboth)) m := fperm% hmBoth
  have hmNr : (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid.toNat)
      (rawNodeRec in0 cert nid.toNat).toBytes ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rboth)) m := fperm% hmBoth
  fsteps_straight
  refine ld_hdr64 8 hmPh (probHdrAt in0).toBytes_length (by decide)
    (probHdrAt in0).slice_n_sorts rfl ?_
  fsteps_straight
  refine ld_rec16 12 hmNr (rawNodeRec in0 cert nid.toNat).toBytes_length (by decide)
    (rawNodeRec in0 cert nid.toNat).slice_sort_id rfl ?_
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSort
  exact ⟨isCert, in0, cert, R, hdag, rfl, hsid, hm, hQ⟩

public theorem cpc_local_pool_base_wp (Γ : Env) :
    ∀ xs m Q X, cpcLocalPoolBaseSpec xs m Q X →
      Func.wp Γ cpc_local_pool_base_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, ⟨⟩⟩ m Q X ⟨isCert, in0, cert, R, hpre⟩
  have hdag := hpre.1; have hic := hpre.2.1; have hm := hpre.2.2.1; have hQ := hpre.2.2.2
  have hpf := hdag.1; have hin0Fit := hdag.2.1; have hcertBranch := hdag.2.2
  dsimp only [Func.wp, cpc_local_pool_base_body]; fsteps_straight
  fguard_split hw0 hwne
  · subst hw0
    let ph := probHdrAt in0
    have hmPh := bytes_focus_probHdr hpf.1 (len_le64 hin0Fit) (cpcBufs_in0 hm)
    fsteps_straight
    refine ld_hdr64 8 hmPh ph.toBytes_length (by decide) ph.slice_n_sorts rfl ?_
    fsteps_straight
    refine ld_hdr64 12 hmPh ph.toBytes_length (by decide) ph.slice_n_syms rfl ?_
    fsteps_straight
    refine ld_hdr64 16 hmPh ph.toBytes_length (by decide) ph.slice_n_nodes rfl ?_
    fsteps_straight
    have hpb := probLayout_bounds hpf
    have hns : (probHdrAt in0).toWire.nSorts.toNat = ph.n_sorts.toNat := rfl
    have hny : (probHdrAt in0).toWire.nSyms.toNat = ph.n_syms.toNat := rfl
    have hnn : (probHdrAt in0).toWire.nNodes.toNat = ph.n_nodes.toNat := rfl
    dsimp only [rawLocalPoolBase] at hQ
    rw [show (0#32 != 0#32) = false from rfl, ite_eq_right (by decide), hpb.2.2.2.1,
      hns, hny, hnn, ← bv64_hdr_off3_eq ph.n_sorts ph.n_syms ph.n_nodes, ← BitVec.add_assoc] at hQ
    exact hQ
  · have hisCert := hic hwne
    rw [hisCert] at hcertBranch; simp only [↓reduceIte] at hcertBranch
    let ch := certHdrAt cert
    have hmCh := bytes_focus_certHdr hcertBranch.1.1 (len_le64 hcertBranch.2.1)
      (cpcBufs_cert hisCert hm)
    fsteps_straight
    refine ld_hdr64 8 hmCh ch.toBytes_length (by decide) ch.slice_n_sorts_x rfl ?_
    fsteps_straight
    refine ld_hdr64 12 hmCh ch.toBytes_length (by decide) ch.slice_n_syms_x rfl ?_
    fsteps_straight
    refine ld_hdr64 16 hmCh ch.toBytes_length (by decide) ch.slice_n_nodes_x rfl ?_
    fsteps_straight
    have hcb := certLayout_bounds hcertBranch.1
    have hns : (certHdrAt cert).toWire.nSortsX.toNat = ch.n_sorts_x.toNat := rfl
    have hny : (certHdrAt cert).toWire.nSymsX.toNat = ch.n_syms_x.toNat := rfl
    have hnn : (certHdrAt cert).toWire.nNodesX.toNat = ch.n_nodes_x.toNat := rfl
    dsimp only [rawLocalPoolBase] at hQ
    rw [bne_iff_ne.mpr hwne, ite_eq_left rfl, hcb.2.2.2.1,
      hns, hny, hnn, ← bv64_hdr_off3_eq ch.n_sorts_x ch.n_syms_x ch.n_nodes_x,
      ← BitVec.add_assoc] at hQ
    exact hQ

private theorem eq3_of_range {n : Nat} (h1 : 1 ≤ n) (h3 : n ≤ 3) (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    n = 3 :=
  Nat.le_antisymm h3 (Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne h1 (Ne.symm hn1)) (Ne.symm hn2))

public theorem cpc_op_child_at_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcOpChildAtSpec xs m Q X → Func.wp Γ cpc_op_child_at_body xs m Q X := by
  rintro ⟨poolBase, ar, a0, a1, j, ⟨⟩⟩ m Q X ⟨base, bs, poolWordOff, R, hpre⟩
  have hpb := hpre.1; have hfit := hpre.2.1; have har1 := hpre.2.2.1; have har3 := hpre.2.2.2.1
  have h3 := hpre.2.2.2.2.1; have hm := hpre.2.2.2.2.2.1; have hQ := hpre.2.2.2.2.2.2
  dsimp only [Func.wp, cpc_op_child_at_body]; fsteps_straight
  fguard_split h1 h1n
  · subst h1; fsteps_straight
    dsimp only [rawOpChildAt] at hQ; rwa [ite_eq_left rfl] at hQ
  · fsteps_straight
    fguard_split h2 h2n
    · subst h2; fsteps_straight
      refine wp_join_same1 (fun res => res = if j = 0#32 then a0 else a1)
        (fun _ res hres => ?_) (fun _ hJ => ?_)
      · subst hres; fsteps_straight
        dsimp only [rawOpChildAt] at hQ
        rw [ite_eq_right (by decide), ite_eq_left rfl] at hQ
        by_cases hj0 : j = 0#32
        · subst hj0; rw [ite_eq_left rfl]
          rwa [ite_eq_left (show (0#32 : BitVec 32).toNat = 0 from rfl)] at hQ
        · have hjN : j.toNat ≠ 0 := fun h => hj0 (BitVec.eq_of_toNat_eq h)
          rw [ite_eq_right hj0]; rwa [ite_eq_right hjN] at hQ
      · fsteps_straight
        fguard_split hj0 hjn
        · fsteps_straight; exact hJ _ (ite_eq_left hj0).symm
        · fsteps_straight; exact hJ _ (ite_eq_right hjn).symm
    · have harEq3 : ar = 3#32 := BitVec.eq_of_toNat_eq
        (eq3_of_range har1 har3 (fun h => h1n (BitVec.eq_of_toNat_eq h))
          (fun h => h2n (BitVec.eq_of_toNat_eq h)))
      have h3' := h3 harEq3
      fsteps_straight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      have hadd := cpc_bv64_sw_add_toNat a0 j
      have hbnd' : 4 * (poolWordOff + (BitVec.setWidth 64 a0 + BitVec.setWidth 64 j).toNat) + 4 ≤
          bs.length := by
        rw [hadd, ← Nat.add_assoc, ← Nat.mul_succ]
        exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left h3'.1 _))
          (Nat.add_assoc poolWordOff a0.toNat a1.toNat ▸ h3'.2)
      refine ⟨base, bs, poolWordOff, R, hpb, hfit, hbnd', hm, ?_⟩
      fsteps_straight; rw [hadd, ← Nat.add_assoc]
      dsimp only [rawOpChildAt] at hQ; rwa [ite_eq_right h1n, ite_eq_right h2n] at hQ

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
