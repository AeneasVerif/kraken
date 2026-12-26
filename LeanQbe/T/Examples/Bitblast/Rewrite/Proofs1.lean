/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Program
public import LeanQbe.T.Examples.Bitblast.Rewrite.Spec
public import LeanQbe.T.Examples.Bitblast.PropSls.Spec
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# `Bitblast.Rewrite.Proofs1`: WP Proofs for Leaf Arithmetic, Bitwise, & KnownBits Helpers

Proves `Func.wp` (`<= std3`) for the `14` leaf helpers of `Rewrite.Program`: `rw_rd32`, `rw_wr32`,
`rw_mask64`, `rw_mod_inv64`, `rw_is_pow2`, `rw_ctz64`, `rw_rotl64`, `rw_rotr64`, `rw_ashr64`,
`rw_rev64`, `rw_clz64`, `rw_cpop64`, `rw_kb_add_k0`, and `rw_kb_add_k1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.PropSls
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

public section

/-! ## 1. Leaf Function Contracts -/

/-- `rw_rd32(ptr, idx)` reads `u32At bs idx.toNat`. -/
@[expose] def rwRd32Spec : Spec [i64, i64] [i32] :=
  fun ⟨ptr, idx, ⟨⟩⟩ mem Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes ptr bs ⋆ R) mem ∧
      4 * idx.toNat + 4 ≤ bs.length ∧
      bs.length < 2 ^ 60 ∧
      Q (BitVec.ofNat 32 (u32At bs idx.toNat), ()) mem

/-- `rw_wr32(ptr, idx, v)` writes little-endian `v` at `4 * idx..4 * idx + 3`. -/
@[expose] def rwWr32Spec : Spec [i64, i64, i32] [] :=
  fun ⟨ptr, idx, v, ⟨⟩⟩ mem Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes ptr bs ⋆ R) mem ∧
      4 * idx.toNat + 4 ≤ bs.length ∧
      bs.length < 2 ^ 60 ∧
      ∀ (bs' : List UInt8) (mem' : Mem 64),
        bs'.length = bs.length →
        u32At bs' idx.toNat = v.toNat →
        (∀ j, j ≠ idx.toNat → u32At bs' j = u32At bs j) →
        (bytes ptr bs' ⋆ R) mem' →
        Q () mem'

@[expose] def rwMask64Spec : Spec [i32] [i64] :=
  fun ⟨w, ⟨⟩⟩ mem Q _ => Q (mask64 w.toNat, ()) mem

@[expose] def rwModInv64Spec : Spec [i64] [i64] :=
  fun ⟨a, ⟨⟩⟩ mem Q _ => Q (modInv64 a, ()) mem

@[expose] def rwIsPow2Spec : Spec [i64] [Ty.bool] :=
  fun ⟨x, ⟨⟩⟩ mem Q _ => Q (isPow2_64 x, ()) mem

@[expose] def rwCtz64Spec : Spec [i64] [i32] :=
  fun ⟨x, ⟨⟩⟩ mem Q _ => Q (BitVec.ofNat 32 (ctz64 x), ()) mem

@[expose] def rwRotl64Spec : Spec [i64, i32, i32] [i64] :=
  fun ⟨x, w, n, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRotl64 x w.toNat n.toNat, ()) mem

@[expose] def rwRotr64Spec : Spec [i64, i32, i32] [i64] :=
  fun ⟨x, w, n, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRotr64 x w.toNat n.toNat, ()) mem

@[expose] def rwAshr64Spec : Spec [i64, i32, i64] [i64] :=
  fun ⟨x, w, s, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evAshr64 x w.toNat s.toNat, ()) mem

@[expose] def rwRev64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRev64 x w.toNat, ()) mem

@[expose] def rwClz64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evClz64 x w.toNat, ()) mem

@[expose] def rwCpop64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evCpop64 x w.toNat, ()) mem

@[expose] def rwKbAddK0Spec : Spec [i32, i64, i64, i64, i64] [i64] :=
  fun ⟨w, k0a, k1a, k0b, k1b, ⟨⟩⟩ mem Q _ =>
    Q (kbAddK0 w.toNat k0a k1a k0b k1b, ()) mem

@[expose] def rwKbAddK1Spec : Spec [i32, i64, i64, i64, i64] [i64] :=
  fun ⟨w, k0a, k1a, k0b, k1b, ⟨⟩⟩ mem Q _ =>
    Q (kbAddK1 w.toNat k0a k1a k0b k1b, ()) mem

end

/-! ## 2. Pure Bridge Helpers -/

private theorem u8_ofNat_setWidth8_u32 (v : BitVec 32) (s : Nat) :
    UInt8.ofNat (BitVec.setWidth 8 ((v >>> s) &&& 255#32)).toNat =
      UInt8.ofNat ((v.toNat >>> s) % 256) := by
  congr 1
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (255#32).toNat = 255 from rfl,
    Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]

private theorem u32OfBytesLE_split32 (v : BitVec 32) :
    u32OfBytesLE
      (UInt8.ofNat (v.toNat % 256))
      (UInt8.ofNat ((v.toNat >>> 8) % 256))
      (UInt8.ofNat ((v.toNat >>> 16) % 256))
      (UInt8.ofNat ((v.toNat >>> 24) % 256)) = v.toNat := by
  unfold u32OfBytesLE
  simp only [UInt8.toNat_ofNat', Nat.mod_mod, Nat.shiftRight_eq_div_pow]
  have h3 : v.toNat / 2 ^ 24 % 256 = v.toNat / 2 ^ 24 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show v.toNat < 2 ^ 24 * 256 from v.isLt))
  have hd2 : v.toNat / 2 ^ 24 = v.toNat / 2 ^ 16 / 256 :=
    (Nat.div_div_eq_div_mul v.toNat (2 ^ 16) 256).symm
  have hd1 : v.toNat / 2 ^ 16 = v.toNat / 2 ^ 8 / 256 :=
    (Nat.div_div_eq_div_mul v.toNat (2 ^ 8) 256).symm
  rw [h3, hd2, Nat.mod_add_div, hd1, Nat.mod_add_div, show 2 ^ 8 = 256 from rfl, Nat.mod_add_div]

private theorem list_take_cons_drop : ∀ (xs : List UInt8) (k : Nat) (b : UInt8),
    k < xs.length → List.take k xs ++ [b] ++ List.drop (k + 1) xs = xs.set k b
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | x :: xs, k + 1, b, hk => by
    simpa [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ] using
      congrArg (x :: ·) (list_take_cons_drop xs k b (Nat.lt_of_succ_lt_succ hk))

private theorem store_bytes_u8 {ptr : BitVec 64} {bs : List UInt8} {k : Nat} (b : BitVec 8)
    {b' : UInt8} (hb : UInt8.ofNat b.toNat = b')
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes ptr bs ⋆ R) m) :
    storeOk m i8 (ptr + BitVec.ofNat 64 k) ∧
      (bytes ptr (bs.set k b') ⋆ R) (storeMem m i8 (ptr + BitVec.ofNat 64 k) b) := by
  subst hb
  have h1 : (bs.drop k).take 1 = [bs[k]] := by rw [List.drop_eq_getElem_cons hk]; rfl
  rw [bytes_slice_rw ptr bs [bs[k]] k 1 hk hfit h1, sep_assoc] at hm
  have hcell : bytes (ptr + BitVec.ofNat 64 k) [bs[k]] =
      Eq ((Int.toBytes (Ty.bits 8).bytes (bs[k].toNat : Int)).At
        (ptr + BitVec.ofNat 64 k)) := by
    change Eq ([bs[k]].At _) = _; rw [show (Ty.bits 8).bytes = 1 from rfl, toBytes_u8]
  rw [hcell] at hm
  obtain ⟨hok, hst⟩ := store_toBytes_bits (n := 8) b rfl (by decide) hm
  refine ⟨hok, ?_⟩
  have hbv : Int.toBytes (Ty.bits 8).bytes (b.toNat : Int) = [UInt8.ofNat b.toNat] := by
    change Int.toBytes 1 (b.toNat : Int) = _
    rw [← toBytes_u8 (UInt8.ofNat b.toNat), UInt8.toNat_ofNat', Nat.mod_eq_of_lt b.isLt]
  rw [hbv] at hst
  have hrep := bytes_slice_replace_rw ptr bs [UInt8.ofNat b.toNat]
    (bs.set k (UInt8.ofNat b.toNat)) k 1 hk rfl hfit (list_take_cons_drop bs k _ hk)
  rw [hrep, sep_assoc]; exact hst

private theorem ctz64Aux_add : ∀ f (y : BitVec 64) k, ctz64Aux f y k = k + ctz64Aux f y 0
  | 0, _, _ => by simp [ctz64Aux]
  | f + 1, y, k => by
    unfold ctz64Aux
    cases h : (y &&& 1#64) != 0#64
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ctz64Aux_add f (y >>> 1) (k + 1), ctz64Aux_add f (y >>> 1) 1, Nat.add_assoc]
    · simp only [↓reduceIte, Nat.add_zero]

private theorem ctz64_loop_inv (x0 : BitVec 64) :
    ∀ (x : BitVec 64) (c : Nat),
      x ≠ 0#64 → c < 64 → x.toNat < 2 ^ (64 - c) →
      c + ctz64Aux (64 - c) x 0 = ctz64 x0 →
      (x &&& 1#64 = 0#64 →
        (x >>> (1 : Nat)) ≠ 0#64 ∧ c + 1 < 64 ∧ (x >>> (1 : Nat)).toNat < 2 ^ (64 - (c + 1)) ∧
        (c + 1) + ctz64Aux (64 - (c + 1)) (x >>> (1 : Nat)) 0 = ctz64 x0) ∧
      (x &&& 1#64 ≠ 0#64 → c = ctz64 x0) := by
  intro x c hx hc hlt heq; constructor
  · intro heven
    have hx_lsb : x.toNat % 2 = 0 := by
      simpa [BitVec.toNat_and, Nat.and_one_is_mod] using congrArg BitVec.toNat heven
    have hx_pos : 0 < x.toNat := Nat.pos_of_ne_zero fun hz => hx (BitVec.eq_of_toNat_eq hz)
    have hshr_toNat : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hshr_ne0 : x >>> (1 : Nat) ≠ 0#64 := fun hz => by
      have h0 : x.toNat / 2 = 0 := hshr_toNat ▸ congrArg BitVec.toNat hz
      have hdm := Nat.div_add_mod x.toNat 2; rw [h0, hx_lsb] at hdm
      exact Nat.ne_of_gt hx_pos hdm.symm
    have hc1 : c + 1 < 64 := by
      by_cases h63 : c = 63
      · subst h63; rw [Nat.le_antisymm (Nat.le_of_lt_succ hlt) hx_pos] at hx_lsb; cases hx_lsb
      · exact Nat.lt_of_le_of_ne hc fun h => h63 (Nat.succ.inj h)
    have hsub : 64 - c = (64 - (c + 1)) + 1 := by
      rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hc)]
    have hshr_lt : (x >>> (1 : Nat)).toNat < 2 ^ (64 - (c + 1)) := by
      rw [hshr_toNat]; rw [hsub, Nat.pow_succ, Nat.mul_comm] at hlt; exact Nat.div_lt_of_lt_mul hlt
    refine ⟨hshr_ne0, hc1, hshr_lt, ?_⟩
    have hstep : ctz64Aux (64 - c) x 0 = 1 + ctz64Aux (64 - (c + 1)) (x >>> (1 : Nat)) 0 := by
      rw [hsub]; conv => lhs; unfold ctz64Aux
      simp only [heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ctz64Aux_add (64 - (c + 1)) (x >>> (1 : Nat)) 1
    rwa [hstep, ← Nat.add_assoc] at heq
  · intro hodd
    have hsub : 64 - c = (63 - c) + 1 := by
      rw [show 64 = 63 + 1 from rfl, Nat.succ_sub (Nat.le_of_lt_succ hc)]
    rw [hsub] at heq; unfold ctz64Aux at heq
    simpa only [bne_iff_ne.mpr hodd, ↓reduceIte, Nat.add_zero] using heq

private theorem four_mul_add_lt {idx d len : Nat} (hbnd : 4 * idx + 4 ≤ len) (hd : d < 4) :
    4 * idx + d < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) hbnd

private theorem add_ne_add_of_ne {n a b : Nat} (h : a ≠ b) : n + a ≠ n + b :=
  fun heq => h (Nat.add_left_cancel heq)

private theorem four_mul_ne_of_ne {idx j k d : Nat} (hj : j ≠ idx) (hk : k < 4) (hd : d < 4) :
    4 * idx + k ≠ 4 * j + d := by
  rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
  · have h4 : 4 * j + 4 ≤ 4 * idx := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hlt
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _)
      (Nat.le_trans h4 (Nat.le_add_right _ _)))
  · have h4 : 4 * idx + 4 ≤ 4 * j := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hgt
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _)
      (Nat.le_trans h4 (Nat.le_add_right _ _)))

private theorem rw_wr32_bs_spec (bs : List UInt8) (idx : Nat) (v : BitVec 32)
    (hbnd : 4 * idx + 4 ≤ bs.length) :
    let b0 := UInt8.ofNat (v.toNat % 256)
    let b1 := UInt8.ofNat ((v.toNat >>> 8) % 256)
    let b2 := UInt8.ofNat ((v.toNat >>> 16) % 256)
    let b3 := UInt8.ofNat ((v.toNat >>> 24) % 256)
    let bs4 := (((bs.set (4 * idx) b0).set (4 * idx + 1) b1).set
      (4 * idx + 2) b2).set (4 * idx + 3) b3
    bs4.length = bs.length ∧ u32At bs4 idx = v.toNat ∧
    (∀ j, j ≠ idx → u32At bs4 j = u32At bs j) := by
  intro b0 b1 b2 b3 bs4; refine ⟨by simp [bs4], ?_, ?_⟩
  · unfold u32At
    have hne0 (k : Nat) (hk : k ≠ 0) : 4 * idx + k ≠ 4 * idx := fun h =>
      hk (Nat.add_left_cancel (h.trans (Nat.add_zero _).symm))
    have hlt : ∀ d < 4, 4 * idx + d < bs.length := fun _ hd => four_mul_add_lt hbnd hd
    simp only [bs4]
    rw [list_getD_set_ne (hne0 3 (by decide)), list_getD_set_ne (hne0 2 (by decide)),
      list_getD_set_ne (hne0 1 (by decide)), list_getD_set_eq (by simpa using hlt 0 (by decide)),
      list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_eq (by simp only [List.length_set]; exact hlt 1 (by decide)),
      list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_eq (by simp only [List.length_set]; exact hlt 2 (by decide)),
      list_getD_set_eq (by simp only [List.length_set]; exact hlt 3 (by decide))]
    exact u32OfBytesLE_split32 v
  · intro j hj; unfold u32At
    have hgd : ∀ d < 4, bs4.getD (4 * j + d) 0 = bs.getD (4 * j + d) 0 := fun d hd => by
      simp only [bs4]
      have h0ne := Nat.add_zero (4 * idx) ▸ four_mul_ne_of_ne hj (k := 0) (by decide) hd
      rw [list_getD_set_ne (four_mul_ne_of_ne hj (by decide) hd),
        list_getD_set_ne (four_mul_ne_of_ne hj (by decide) hd),
        list_getD_set_ne (four_mul_ne_of_ne hj (by decide) hd), list_getD_set_ne h0ne]
    have h0 : bs4.getD (4 * j) 0 = bs.getD (4 * j) 0 := by simpa using hgd 0 (by decide)
    rw [h0, hgd 1 (by decide), hgd 2 (by decide), hgd 3 (by decide)]

private theorem bv32_add1_toNat {x : BitVec 32} (hx : x.toNat < 64) :
    (x + 1).toNat = x.toNat + 1 := by
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hx 1) (by decide))

private theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat < 64) :
    (x + 1).toNat = x.toNat + 1 := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hx 1) (by decide))

private theorem bv32_sub1_toNat {x : BitVec 32} (hx : 0 < x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  change (x - 1#32).toNat = x.toNat - 1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using Nat.succ_le_of_lt hx))]
  rfl

private theorem bv32_setWidth64_mod64 {x : BitVec 32} (hx : x.toNat < 64) :
    (BitVec.setWidth 64 x).toNat % 64 = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide) : x.toNat < 2 ^ 64)]
  exact Nat.mod_eq_of_lt hx

private theorem bv32_sub1_zext_mod64 {x : BitVec 32} (hpos : 0 < x.toNat) (hx : x.toNat ≤ 64) :
    ((x - 1).setWidth 64).toNat % 64 = x.toNat - 1 := by
  have hlt : (x - 1).toNat < 64 := by
    rw [bv32_sub1_toNat hpos]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos (by decide)) hx
  rw [bv32_setWidth64_mod64 hlt, bv32_sub1_toNat hpos]

private theorem bv32_zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv_toNat_eq_zero {n : Nat} {x : BitVec n} (h : x = 0#n) : x.toNat = 0 := by
  rw [h]; rfl

private theorem bv_toNat_ne_zero {n : Nat} {x : BitVec n} (h : x ≠ 0#n) : x.toNat ≠ 0 :=
  fun hz => h (BitVec.eq_of_toNat_eq hz)

private theorem bv64_shl2_add (ptr idx : BitVec 64) (d : Nat) :
    ptr + (idx <<< (2 : Nat)) + BitVec.ofNat 64 d =
      ptr + BitVec.ofNat 64 (4 * idx.toNat + d) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]
  congr 1; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem bv32_umod_eq_zero {n w : BitVec 32} (h : n % w = 0#32) :
    n.toNat % w.toNat = 0 := by
  have := congrArg BitVec.toNat h; rwa [BitVec.toNat_umod] at this

private theorem bv32_rot_shift_bounds {w n : BitVec 32} (hw : w.toNat ≤ 64)
    (hwne : w.toNat ≠ 0) (hne : n % w ≠ 0#32) :
    n.toNat % w.toNat ≠ 0 ∧
    (BitVec.setWidth 64 (n % w)).toNat % 64 = n.toNat % w.toNat ∧
    (BitVec.setWidth 64 (w - n % w)).toNat % 64 = w.toNat - n.toNat % w.toNat := by
  have hmod : (n % w).toNat = n.toNat % w.toNat := BitVec.toNat_umod
  have hrne : n.toNat % w.toNat ≠ 0 := by
    intro hz; apply hne; apply BitVec.eq_of_toNat_eq; rw [hmod]; exact hz
  have hwpos : 0 < w.toNat := Nat.pos_of_ne_zero hwne
  have hlt : n.toNat % w.toNat < w.toNat := Nat.mod_lt _ hwpos
  have hsub : (w - n % w).toNat = w.toNat - n.toNat % w.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hmod]; exact Nat.le_of_lt hlt)), hmod]
  have hlt64 : n.toNat % w.toNat < 64 := Nat.lt_of_lt_of_le hlt hw
  have hsub64 : w.toNat - n.toNat % w.toNat < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hwpos (Nat.pos_of_ne_zero hrne)) hw
  refine ⟨hrne, ?_, ?_⟩ <;> rw [BitVec.toNat_setWidth]
  · rw [hmod, Nat.mod_eq_of_lt (Nat.lt_trans hlt64 (by decide)), Nat.mod_eq_of_lt hlt64]
  · rw [hsub, Nat.mod_eq_of_lt (Nat.lt_trans hsub64 (by decide)), Nat.mod_eq_of_lt hsub64]

private theorem bv64_setWidth_sub_mod64 {w : BitVec 32} {s : BitVec 64}
    (hw : w.toNat ≤ 64) (hspos : 0 < s.toNat) (hs : s.toNat < w.toNat) :
    (BitVec.setWidth 64 w - s).toNat % 64 = w.toNat - s.toNat := by
  have hsw : (BitVec.setWidth 64 w).toNat = w.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hw (by decide))]
  have hle : s ≤ BitVec.setWidth 64 w := BitVec.le_def.mpr (by rw [hsw]; exact Nat.le_of_lt hs)
  rw [BitVec.toNat_sub_of_le hle, hsw]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_trans hspos hs) hspos) hw)

private theorem bv32_sub1_sub_mod64 {w i : BitVec 32} (hw : w.toNat ≤ 64)
    (hi : i.toNat < w.toNat) :
    (BitVec.setWidth 64 (w - 1 - i)).toNat % 64 = w.toNat - 1 - i.toNat := by
  have hwpos : 0 < w.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have h1 : (w - 1#32).toNat = w.toNat - 1 := bv32_sub1_toNat hwpos
  have h2 : (w - 1 - i).toNat = w.toNat - 1 - i.toNat := by
    change ((w - 1#32) - i).toNat = _
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; exact Nat.le_sub_one_of_lt hi)), h1]
  have hlt64 : w.toNat - 1 - i.toNat < 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_lt_of_le (Nat.sub_lt hwpos (by decide)) hw)
  rw [BitVec.toNat_setWidth, h2, Nat.mod_eq_of_lt (Nat.lt_trans hlt64 (by decide)),
    Nat.mod_eq_of_lt hlt64]

/-! ## 3. WP Proofs for All `14` Leaf Functions -/

section LeafMicroKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem wp_jnz_eq_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va = vb → wp Γ Q X e₁ m) (hf : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| wp_jnz_iff (va = vb) beq_iff_eq ht hf

private theorem wp_jnz_ne_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va ≠ vb → wp Γ Q X e₁ m) (hf : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| wp_jnz_iff (va ≠ vb) bne_iff_ne ht fun h => hf (Decidable.not_not.mp h)

private theorem wp_jnz_ult_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hf : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <|
    wp_jnz_decide (va.toNat < vb.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_ugt_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hf : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <|
    wp_jnz_decide (vb.toNat < va.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_uge_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hf : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <|
    wp_jnz_decide (vb.toNat ≤ va.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_jnz_uge_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hf : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <|
    wp_jnz_decide (vb.toNat ≤ va.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_rd_u8 {ptr idx : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (d : Nat) (hbnd : 4 * idx.toNat + 4 ≤ bs.length) (hd : d < 4) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes ptr bs ⋆ R) m) {k : K1 rs i32}
    (hk : wp Γ Q X (k ((BitVec.ofNat 8 (bs[4 * idx.toNat + d]'(four_mul_add_lt hbnd hd)).toNat
      ).setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm (BitVec.ofNat 32 d), ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var (ptr + (idx <<< (2 : Nat))), .var p1.1, ())) fun p2 =>
        .load i8 (.var p2.1) fun ld =>
          .let_ (Op.mk (.zext 8 32) (.var ld, ())) k) m := by
  have hsx : (BitVec.ofNat 32 d).signExtend 64 = BitVec.ofNat 64 d := by
    match d, hd with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  refine head_wp_sext_lit (by decide) hsx <|
    head_wp_add (va := ptr + (idx <<< (2 : Nat))) (vb := BitVec.ofNat 64 d) rfl rfl <|
    head_wp_load rfl ?_ <| head_wp_zext rfl (by decide) hk
  rw [bv64_shl2_add]; exact load_bytes_at (four_mul_add_lt hbnd hd) hfit hm

private theorem wp_wr_u8_val {ptr idx : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {v : BitVec 32} {b' : UInt8} (d : Nat) (hd : d < 4)
    (hbnd : 4 * idx.toNat + 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (ht : UInt8.ofNat (BitVec.setWidth 8 (v &&& 255#32)).toNat = b')
    (hm : (bytes ptr bs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (bytes ptr (bs.set (4 * idx.toNat + d) b') ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var v, .imm 255, ())) fun p1 =>
      .let_ (Op.mk (.trunc 32 8) (.var p1.1, ())) fun p2 =>
        .store (.var p2.1) (.var (ptr + (idx <<< (2 : Nat)) + BitVec.ofNat 64 d)) k) m :=
  head_wp_and (va := v) (vb := 255#32) rfl rfl <|
  head_wp_trunc (va := v &&& 255#32) rfl (by decide) <|
  head_wp_store (val := (v &&& 255#32).setWidth 8) rfl (bv64_shl2_add ptr idx d)
    (store_bytes_u8 _ ht (four_mul_add_lt hbnd hd) hfit hm) hk

private theorem wp_wr_u8_shr {ptr idx : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {v : BitVec 32} {b' : UInt8} (d s : Nat) (hd : d < 4) (hs : s < 32)
    (hbnd : 4 * idx.toNat + 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (ht : UInt8.ofNat (BitVec.setWidth 8 ((v >>> s) &&& 255#32)).toNat = b')
    (hm : (bytes ptr bs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (bytes ptr (bs.set (4 * idx.toNat + d) b') ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm (BitVec.ofNat 32 d), ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var (ptr + (idx <<< (2 : Nat))), .var p1.1, ())) fun p2 =>
        .let_ (Op.mk (.lshr i32) (.var v, .imm (BitVec.ofNat 32 s), ())) fun p3 =>
          .let_ (Op.mk (.and i32) (.var p3.1, .imm 255, ())) fun p4 =>
            .let_ (Op.mk (.trunc 32 8) (.var p4.1, ())) fun p5 =>
              .store (.var p5.1) (.var p2.1) k) m := by
  have hsx : (BitVec.ofNat 32 d).signExtend 64 = BitVec.ofNat 64 d := by
    match d, hd with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  have hsc : (BitVec.ofNat 32 s).toNat % 32 = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hs (by decide)), Nat.mod_eq_of_lt hs]
  exact head_wp_sext_lit (by decide) hsx <|
    head_wp_add (va := ptr + (idx <<< (2 : Nat))) (vb := BitVec.ofNat 64 d) rfl rfl <|
    head_wp_lshr_imm (va := v) (c := s) rfl hsc <|
    wp_wr_u8_val d hd hbnd hfit ht hm hk

private theorem wp_newton_step {a x : BitVec 64} {k : K1 rs i64}
    (hk : wp Γ Q X (k (x * (2#64 - a * x), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var a, .var x, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.imm 2, .var p1.1, ())) fun p2 =>
        .let_ (Op.mk (.mul i64) (.var x, .var p2.1, ())) k) m :=
  head_wp_mul (va := a) (vb := x) rfl rfl <|
  head_wp_sub (va := 2#64) (vb := a * x) rfl rfl <|
  head_wp_mul (va := x) (vb := 2#64 - a * x) rfl rfl hk

private theorem wp_carry_mask {a b m0 : BitVec 64} {k : K1 rs i64}
    (hk : wp Γ Q X (k (((a ^^^ b) ^^^ (a + b)) &&& m0, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.xor i64) (.var a, .var b, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var a, .var b, ())) fun p2 =>
        .let_ (Op.mk (.xor i64) (.var p1.1, .var p2.1, ())) fun p3 =>
          .let_ (Op.mk (.and i64) (.var p3.1, .var m0, ())) k) m :=
  head_wp_xor (va := a) (vb := b) rfl rfl <| head_wp_add (va := a) (vb := b) rfl rfl <|
  head_wp_xor (va := a ^^^ b) (vb := a + b) rfl rfl <|
  head_wp_and (va := (a ^^^ b) ^^^ (a + b)) (vb := m0) rfl rfl hk

private theorem wp_or_and_mask {a b c d m0 : BitVec 64} {k : K1 rs i64}
    (hk : wp Γ Q X (k (((a &&& b) ||| (c &&& d)) &&& m0, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (.var a, .var b, ())) fun p1 =>
      .let_ (Op.mk (.and i64) (.var c, .var d, ())) fun p2 =>
        .let_ (Op.mk (.or i64) (.var p1.1, .var p2.1, ())) fun p3 =>
          .let_ (Op.mk (.and i64) (.var p3.1, .var m0, ())) k) m :=
  head_wp_and (va := a) (vb := b) rfl rfl <| head_wp_and (va := c) (vb := d) rfl rfl <|
  head_wp_or (va := a &&& b) (vb := c &&& d) rfl rfl <|
  head_wp_and (va := (a &&& b) ||| (c &&& d)) (vb := m0) rfl rfl hk

end LeafMicroKit

public theorem rw_rd32_wp (Γ : Env) :
    ∀ xs m Q X, rwRd32Spec xs m Q X → Func.wp Γ rw_rd32_body xs m Q X := by
  rintro ⟨ptr, idx, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbnd, hlen, hQ⟩
  dsimp only [Func.wp, rw_rd32_body]
  have hfit : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hlen (by decide))
  have hk0 : 4 * idx.toNat < bs.length := by
    simpa only [Nat.add_zero] using four_mul_add_lt hbnd (by decide : 0 < 4)
  have hk1 := four_mul_add_lt hbnd (by decide : 1 < 4)
  have hk2 := four_mul_add_lt hbnd (by decide : 2 < 4)
  have hk3 := four_mul_add_lt hbnd (by decide : 3 < 4)
  refine head_wp_sext_lit (v := 2#64) (by decide) (by decide) <|
    head_wp_shl_imm (va := idx) (c := 2) rfl (by decide) <|
    head_wp_add (va := ptr) (vb := idx <<< (2 : Nat)) rfl rfl <|
    wp_rd_u8 0 hbnd (by decide) hfit hm <| wp_rd_u8 1 hbnd (by decide) hfit hm <|
    wp_rd_u8 2 hbnd (by decide) hfit hm <| wp_rd_u8 3 hbnd (by decide) hfit hm <|
    head_wp_shl_imm (c := 8) rfl (by decide) <| head_wp_or rfl rfl <|
    head_wp_shl_imm (c := 16) rfl (by decide) <| head_wp_or rfl rfl <|
    head_wp_shl_imm (c := 24) rfl (by decide) <| head_wp_or rfl rfl <| head_wp_ret rfl ?_
  dsimp only [Arg.val, vals, Nat.add_zero]
  have hpack := u32OfBytesLE_pack (bs[4 * idx.toNat]'hk0) (bs[4 * idx.toNat + 1]'hk1)
    (bs[4 * idx.toNat + 2]'hk2) (bs[4 * idx.toNat + 3]'hk3)
  have hgetD : u32At bs idx.toNat =
      u32OfBytesLE (bs[4 * idx.toNat]'hk0) (bs[4 * idx.toNat + 1]'hk1)
        (bs[4 * idx.toNat + 2]'hk2) (bs[4 * idx.toNat + 3]'hk3) := by
    unfold u32At; simp [List.getD_eq_getElem?_getD, hk0, hk1, hk2, hk3]
  rw [hgetD] at hQ; rwa [hpack]

public theorem rw_wr32_wp (Γ : Env) :
    ∀ xs m Q X, rwWr32Spec xs m Q X → Func.wp Γ rw_wr32_body xs m Q X := by
  rintro ⟨ptr, idx, v, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbnd, hlen, hQ⟩
  dsimp only [Func.wp, rw_wr32_body]
  have hfit : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hlen (by decide))
  have ht0 : UInt8.ofNat (BitVec.setWidth 8 (v &&& 255#32)).toNat =
      UInt8.ofNat (v.toNat % 256) := by
    simpa [BitVec.ushiftRight_zero] using u8_ofNat_setWidth8_u32 v 0
  refine head_wp_sext_lit (v := 2#64) (by decide) (by decide) <|
    head_wp_shl_imm (va := idx) (c := 2) rfl (by decide) <|
    head_wp_add (va := ptr) (vb := idx <<< (2 : Nat)) rfl rfl <|
    head_wp_sext_lit (v := 0#64) (by decide) (by decide) <|
    head_wp_add (va := ptr + (idx <<< (2 : Nat))) (vb := 0#64) rfl rfl <|
    wp_wr_u8_val 0 (by decide) hbnd hfit ht0 hm fun m1 hm1 =>
    wp_wr_u8_shr 1 8 (by decide) (by decide) (by simp [hbnd]) (by simp [hfit])
      (u8_ofNat_setWidth8_u32 v 8) hm1 fun m2 hm2 =>
    wp_wr_u8_shr 2 16 (by decide) (by decide) (by simp [hbnd]) (by simp [hfit])
      (u8_ofNat_setWidth8_u32 v 16) hm2 fun m3 hm3 =>
    wp_wr_u8_shr 3 24 (by decide) (by decide) (by simp [hbnd]) (by simp [hfit])
      (u8_ofNat_setWidth8_u32 v 24) hm3 fun m4 hm4 => head_wp_ret rfl ?_
  obtain ⟨hlen4, hself, hne⟩ := rw_wr32_bs_spec bs idx.toNat v hbnd
  exact hQ _ m4 hlen4 hself hne (by simpa only [Nat.add_zero] using hm4)

public theorem rw_mask64_wp (Γ : Env) :
    ∀ xs m Q X, rwMask64Spec xs m Q X → Func.wp Γ rw_mask64_body xs m Q X := by
  rintro ⟨w, ⟨⟩⟩ mem Q X hQ
  dsimp (config := { zeta := false }) only [rwMask64Spec] at hQ
  dsimp only [Func.wp, rw_mask64_body]
  refine wp_jnz_eq_vi (fun hw0 => head_wp_ret rfl ?_) (fun hwne =>
    wp_jnz_uge_vi (fun hw64 => head_wp_ret rfl ?_) (fun hwlt =>
      head_wp_zext rfl (by decide) <| head_wp_shl rfl rfl <| head_wp_sub rfl rfl <|
        head_wp_ret rfl ?_))
  · simpa [mask64, bv_toNat_eq_zero hw0] using hQ
  · have hge : 64 ≤ w.toNat := hw64
    simpa [mask64, bv_toNat_ne_zero hwne, hge] using hQ
  · have hlt : w.toNat < 64 := hwlt
    simpa [mask64, bv_toNat_ne_zero hwne, Nat.not_le_of_gt hlt, Nat.mod_eq_of_lt hlt] using hQ

public theorem rw_mod_inv64_wp (Γ : Env) :
    ∀ xs m Q X, rwModInv64Spec xs m Q X → Func.wp Γ rw_mod_inv64_body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, rw_mod_inv64_body]
  exact head_wp_mul (va := a) (vb := 1#64) rfl rfl <|
    head_wp_sub (va := 2#64) (vb := a * 1#64) rfl rfl <|
    head_wp_mul (va := 1#64) (vb := 2#64 - a * 1#64) rfl rfl <|
    wp_newton_step <| wp_newton_step <| wp_newton_step <| wp_newton_step <| wp_newton_step <|
    head_wp_ret rfl hQ

public theorem rw_is_pow2_wp (Γ : Env) :
    ∀ xs m Q X, rwIsPow2Spec xs m Q X → Func.wp Γ rw_is_pow2_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  dsimp (config := { zeta := false }) only [rwIsPow2Spec] at hQ
  dsimp only [Func.wp, rw_is_pow2_body]
  refine wp_join_state (ts := [.bool]) (fun b : Bool => (b, ()))
    (fun b mJ => mJ = mem ∧ b = isPow2_64 x)
    (fun _ b mJ ⟨rfl, hb⟩ => by rw [Blocks.get_here]; exact head_wp_ret rfl (hb ▸ hQ))
    (fun _ hJ => wp_jnz_ne_vi (fun hne =>
      head_wp_sub (va := x) (vb := 1#64) rfl rfl <|
      head_wp_and (va := x) (vb := x - 1#64) rfl rfl <|
      wp_jnz_eq_vi (fun hz => head_wp_jump rfl rfl (hJ true mem ⟨rfl, ?_⟩))
        (fun hn => head_wp_jump rfl rfl (hJ false mem ⟨rfl, ?_⟩)))
      (fun hz => head_wp_jump rfl rfl (hJ false mem ⟨rfl, ?_⟩)))
  · dsimp only at hz; have hz' : x &&& (x - 1#64) = 0#64 := hz
    have hne' : x ≠ 0#64 := hne; unfold isPow2_64; simp [hne', hz']
  · dsimp only at hn; have hn' : x &&& (x - 1#64) ≠ 0#64 := hn
    unfold isPow2_64; simp [hn']
  · have hz' : x = 0#64 := hz; unfold isPow2_64; simp [hz']

public theorem rw_ctz64_wp (Γ : Env) :
    ∀ xs m Q X, rwCtz64Spec xs m Q X → Func.wp Γ rw_ctz64_body xs m Q X := by
  rintro ⟨x0, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, rw_ctz64_body]
  refine wp_jnz_eq_vi (fun hz => head_wp_ret rfl ?_) (fun hne0 =>
    wp_while_state_pure (α := BitVec 64 × BitVec 32)
      (fun st => (st.1, st.2, ())) (fun st => 64 - st.2.toNat)
      (fun st => st.1 ≠ 0#64 ∧ st.2.toNat < 64 ∧ st.1.toNat < 2 ^ (64 - st.2.toNat) ∧
        st.2.toNat + ctz64Aux (64 - st.2.toNat) st.1 0 = ctz64 x0)
      (fun _ hJ => head_wp_jump rfl rfl (hJ (x0, 0#32)
        ⟨hne0, show (0#32 : BitVec 32).toNat < 64 by decide, x0.isLt, by
          have hne0' : x0 ≠ 0#64 := hne0; unfold ctz64; simp [hne0']⟩))
      (fun _ st ⟨hxne, hclt, hxlt, hinv⟩ ih => ?_))
  · subst hz; exact hQ
  · rw [Blocks.get_here]
    have hstep := ctz64_loop_inv x0 st.1 st.2.toNat hxne hclt hxlt hinv
    refine head_wp_and (va := st.1) (vb := 1#64) rfl rfl <| wp_jnz_eq_vi (fun heven =>
      head_wp_sext_lit (v := 1#64) (by decide) (by decide) <|
      head_wp_lshr_imm (va := st.1) (c := 1) rfl (by decide) <|
      head_wp_add (va := st.2) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl ?_)
      (fun hodd => head_wp_ret rfl ?_)
    · have hc1 : (st.2 + 1#32).toNat = st.2.toNat + 1 := bv32_add1_toNat hclt
      obtain ⟨h1, h2, h3, h4⟩ := hstep.1 heven
      exact ih (st.1 >>> (1 : Nat), st.2 + 1#32)
        (by dsimp only; rw [hc1]; exact Nat.sub_lt_sub_left hclt (Nat.lt_succ_self _))
        ⟨h1, by rw [hc1]; exact h2, by rw [hc1]; exact h3, by rw [hc1]; exact h4⟩
    · have hceq := hstep.2 hodd
      have hbv : st.2 = BitVec.ofNat 32 (ctz64 x0) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, ← hceq, Nat.mod_eq_of_lt (Nat.lt_trans hclt (by decide))]
      rwa [hbv]

public theorem rw_rotl64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwRotl64Spec xs m Q X → Func.wp Γ rw_rotl64_body xs m Q X := by
  rintro ⟨x, w, n, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  dsimp only [Func.wp, rw_rotl64_body]
  refine wp_jnz_eq_vi (fun hw0 => head_wp_ret rfl ?_) (fun hwne =>
    head_wp_call rfl (hMask (w, ()) mem _ X <|
      head_wp_and (va := x) (vb := mask64 w.toNat) rfl rfl <|
      head_wp_urem (va := n) (vb := w) rfl rfl hwne <|
      wp_jnz_eq_vi (fun hr0 => head_wp_ret rfl ?_) (fun hrne =>
        head_wp_zext (va := n % w) rfl (by decide) <|
        head_wp_shl (va := x &&& mask64 w.toNat) (vb := (n % w).setWidth 64) rfl rfl <|
        head_wp_sub (va := w) (vb := n % w) rfl rfl <|
        head_wp_zext (va := w - n % w) rfl (by decide) <|
        head_wp_lshr (va := x &&& mask64 w.toNat) (vb := (w - n % w).setWidth 64) rfl rfl <|
        head_wp_or rfl rfl <| head_wp_and rfl rfl <| head_wp_ret rfl ?_)))
  · simpa [evRotl64, bv_toNat_eq_zero hw0] using hQ
  · simpa [evRotl64, bv_toNat_ne_zero hwne, bv32_umod_eq_zero hr0] using hQ
  · dsimp only [Arg.val, vals]
    have hwn := bv_toNat_ne_zero hwne
    obtain ⟨hrn, hmod64a, hmod64b⟩ := bv32_rot_shift_bounds hw64 hwn hrne
    rw [hmod64a, hmod64b]; simpa [evRotl64, hwn, hrn] using hQ

public theorem rw_rotr64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwRotr64Spec xs m Q X → Func.wp Γ rw_rotr64_body xs m Q X := by
  rintro ⟨x, w, n, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  dsimp only [Func.wp, rw_rotr64_body]
  refine wp_jnz_eq_vi (fun hw0 => head_wp_ret rfl ?_) (fun hwne =>
    head_wp_call rfl (hMask (w, ()) mem _ X <|
      head_wp_and (va := x) (vb := mask64 w.toNat) rfl rfl <|
      head_wp_urem (va := n) (vb := w) rfl rfl hwne <|
      wp_jnz_eq_vi (fun hr0 => head_wp_ret rfl ?_) (fun hrne =>
        head_wp_zext (va := n % w) rfl (by decide) <|
        head_wp_lshr (va := x &&& mask64 w.toNat) (vb := (n % w).setWidth 64) rfl rfl <|
        head_wp_sub (va := w) (vb := n % w) rfl rfl <|
        head_wp_zext (va := w - n % w) rfl (by decide) <|
        head_wp_shl (va := x &&& mask64 w.toNat) (vb := (w - n % w).setWidth 64) rfl rfl <|
        head_wp_or rfl rfl <| head_wp_and rfl rfl <| head_wp_ret rfl ?_)))
  · simpa [evRotr64, bv_toNat_eq_zero hw0] using hQ
  · simpa [evRotr64, bv_toNat_ne_zero hwne, bv32_umod_eq_zero hr0] using hQ
  · dsimp only [Arg.val, vals]
    have hwn := bv_toNat_ne_zero hwne
    obtain ⟨hrn, hmod64a, hmod64b⟩ := bv32_rot_shift_bounds hw64 hwn hrne
    rw [hmod64a, hmod64b]; simpa [evRotr64, hwn, hrn] using hQ

public theorem rw_ashr64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwAshr64Spec xs m Q X → Func.wp Γ rw_ashr64_body xs m Q X := by
  rintro ⟨x, w, s, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  dsimp only [Func.wp, rw_ashr64_body]
  refine wp_jnz_eq_vi (fun hw0 => head_wp_ret rfl ?_) (fun hwne => ?_)
  · simpa [evAshr64, bv_toNat_eq_zero hw0] using hQ
  · have hwn : w.toNat ≠ 0 := bv_toNat_ne_zero hwne
    have hwm1 := bv32_sub1_zext_mod64 (Nat.pos_of_ne_zero hwn) hw64
    refine head_wp_call rfl (hMask (w, ()) mem _ X <|
      head_wp_and (va := x) (vb := mask64 w.toNat) rfl rfl <|
      head_wp_sub (va := w) (vb := 1) rfl rfl <|
      head_wp_zext (va := w - 1) rfl (by decide) <|
      head_wp_lshr (va := x &&& mask64 w.toNat) (vb := (w - 1).setWidth 64) rfl rfl <|
      head_wp_and (va := (x &&& mask64 w.toNat) >>> (((w - 1).setWidth 64).toNat % 64))
        (vb := 1#64) rfl rfl <|
      head_wp_zext (va := w) rfl (by decide) <| wp_jnz_uge_vv (fun hge => ?_) (fun hlt => ?_))
    · rw [bv32_zext64_toNat] at hge
      refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
        (fun r mJ => mJ = mem ∧ r = evAshr64 x w.toNat s.toNat)
        (fun _ r mJ ⟨rfl, hr⟩ => by rw [Blocks.get_here]; exact head_wp_ret rfl (hr ▸ hQ))
        (fun _ hJ => wp_jnz_ne_vi (fun hsn => head_wp_jump rfl rfl (hJ _ mem ⟨rfl, ?_⟩))
          (fun hsz => head_wp_jump rfl rfl (hJ _ mem ⟨rfl, ?_⟩)))
      · dsimp only [Arg.val] at hsn ⊢; rw [hwm1] at hsn
        have hsn' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 ≠ 0#64 := hsn
        simp [evAshr64, hwn, hge, hsn']
      · dsimp only [Arg.val] at hsz ⊢; rw [hwm1] at hsz; simp [evAshr64, hwn, hge, hsz]
    · rw [bv32_zext64_toNat] at hlt
      have hnotle : ¬ (w.toNat ≤ s.toNat) := Nat.not_le_of_gt hlt
      have hs64 : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hw64)
      refine head_wp_lshr (va := x &&& mask64 w.toNat) (vb := s) rfl rfl <|
        wp_join_state (ts := [i64]) (fun res' : BitVec 64 => (res', ()))
          (fun res' mJ => mJ = mem ∧ res' = evAshr64 x w.toNat s.toNat)
          (fun _ res' mJ ⟨rfl, hres⟩ => by rw [Blocks.get_here]; exact head_wp_ret rfl (hres ▸ hQ))
          (fun _ hJ =>
            wp_jnz_ne_vi (fun hsn =>
              wp_jnz_ugt_vi (fun hspos =>
                head_wp_zext (va := w) rfl (by decide) <|
                head_wp_sub (va := w.setWidth 64) (vb := s) rfl rfl <|
                head_wp_shl (va := mask64 w.toNat) (vb := w.setWidth 64 - s) rfl rfl <|
                head_wp_and rfl rfl <| head_wp_or rfl rfl <|
                head_wp_jump rfl rfl (hJ _ mem ⟨rfl, ?_⟩))
              (fun hsz => head_wp_jump rfl rfl (hJ _ mem ⟨rfl, ?_⟩)))
            (fun hsz => head_wp_jump rfl rfl (hJ _ mem ⟨rfl, ?_⟩)))
      · dsimp only [Arg.val] at hsn ⊢; rw [hwm1] at hsn
        have hsn' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 ≠ 0#64 := hsn
        have hpos : 0 < s.toNat := hspos
        rw [hs64, bv64_setWidth_sub_mod64 hw64 hpos hlt]; simp [evAshr64, hwn, hnotle, hpos, hsn']
      · dsimp only [Arg.val]; have hs0 : s.toNat = 0 := Nat.eq_zero_of_le_zero hsz
        rw [hs64]; simp [evAshr64, hwn, hs0]
      · dsimp only [Arg.val] at hsz ⊢; rw [hwm1] at hsz; rw [hs64]
        simp [evAshr64, hwn, hnotle, hsz]

public theorem rw_rev64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwRev64Spec xs m Q X → Func.wp Γ rw_rev64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  dsimp only [Func.wp, rw_rev64_body]
  let v := x &&& mask64 w.toNat
  refine head_wp_call rfl (hMask (w, ()) mem _ X <|
    head_wp_and (va := x) (vb := mask64 w.toNat) rfl rfl <|
    wp_while_state_pure (α := BitVec 64 × BitVec 32)
      (fun st => (st.1, st.2, ())) (fun st => w.toNat - st.2.toNat)
      (fun st => st.2.toNat ≤ w.toNat ∧
        evRev64Aux v w.toNat (w.toNat - st.2.toNat) st.1 = evRev64 x w.toNat)
      (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, 0#32) ⟨Nat.zero_le _, by simp [evRev64, v]⟩))
      (fun _ st ⟨hle, heq⟩ ih => ?_))
  rw [Blocks.get_here]
  refine wp_jnz_ult_vv (fun hilt => ?_) (fun hige => head_wp_ret rfl ?_)
  · dsimp only at hilt
    have hi64lt : st.2.toNat < 64 := Nat.lt_of_lt_of_le hilt hw64
    have hi1 : (st.2 + 1#32).toNat = st.2.toNat + 1 := bv32_add1_toNat hi64lt
    have hi64 : (st.2.setWidth 64).toNat % 64 = st.2.toNat := bv32_setWidth64_mod64 hi64lt
    have hrem : w.toNat - st.2.toNat = (w.toNat - (st.2.toNat + 1)) + 1 := by
      rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hilt)]
    have hsub1 : w.toNat - ((w.toNat - (st.2.toNat + 1)) + 1) = st.2.toNat := by
      rw [← hrem, Nat.sub_sub_self hle]
    refine wp_join_state (ts := [i64]) (fun r' : BitVec 64 => (r', ()))
      (fun r' mJ => mJ = mem ∧
        evRev64Aux v w.toNat (w.toNat - (st.2.toNat + 1)) r' = evRev64 x w.toNat)
      (fun _ r' mJ ⟨rfl, hreq⟩ => by
        rw [Blocks.get_here]
        refine head_wp_add (va := st.2) (vb := 1#32) rfl rfl <|
          head_wp_jump rfl rfl (ih (r', st.2 + 1#32) ?_ ⟨?_, ?_⟩)
        · dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _)
        · rw [hi1]; exact hilt
        · rw [hi1]; exact hreq)
      (fun _ hJ =>
        head_wp_zext (va := st.2) rfl (by decide) <|
        head_wp_lshr (va := v) (vb := st.2.setWidth 64) rfl rfl <|
        head_wp_and (va := v >>> ((st.2.setWidth 64).toNat % 64)) (vb := 1#64) rfl rfl <|
        wp_jnz_ne_vi (fun hc =>
          head_wp_sub (va := w) (vb := 1) rfl rfl <|
          head_wp_sub (va := w - 1) (vb := st.2) rfl rfl <|
          head_wp_zext (va := w - 1 - st.2) rfl (by decide) <|
          head_wp_shl (va := 1#64) (vb := (w - 1 - st.2).setWidth 64) rfl rfl <|
          head_wp_or (va := st.1) (vb := 1#64 <<< (((w - 1 - st.2).setWidth 64).toNat % 64))
            rfl rfl <|
          head_wp_jump rfl rfl (hJ _ mem ⟨rfl, ?_⟩))
        (fun hc => head_wp_jump rfl rfl (hJ _ mem ⟨rfl, ?_⟩)))
    · dsimp only [Arg.val] at hc ⊢; rw [hi64] at hc
      have hc' : v >>> st.2.toNat &&& 1#64 ≠ 0#64 := hc
      rw [bv32_sub1_sub_mod64 hw64 hilt]
      rw [hrem] at heq; conv at heq => lhs; unfold evRev64Aux
      dsimp only at heq; rw [hsub1] at heq; simpa [v, hc'] using heq
    · dsimp only [Arg.val] at hc ⊢; rw [hi64] at hc
      have hc' : v >>> st.2.toNat &&& 1#64 = 0#64 := hc
      rw [hrem] at heq; conv at heq => lhs; unfold evRev64Aux
      dsimp only at heq; rw [hsub1] at heq; simpa [v, hc'] using heq
  · rw [Nat.le_antisymm hle hige, Nat.sub_self] at heq
    simp only [evRev64Aux] at heq; rwa [heq]

public theorem rw_clz64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwClz64Spec xs m Q X → Func.wp Γ rw_clz64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  dsimp only [Func.wp, rw_clz64_body]
  let v := x &&& mask64 w.toNat
  refine wp_jnz_eq_vi (fun hw0 => head_wp_ret rfl ?_) (fun hwne => ?_)
  · simpa [evClz64, bv_toNat_eq_zero hw0] using hQ
  · have hwn : w.toNat ≠ 0 := bv_toNat_ne_zero hwne
    refine head_wp_call rfl (hMask (w, ()) mem _ X <|
      head_wp_and (va := x) (vb := mask64 w.toNat) rfl rfl <|
      wp_while_state_pure (α := BitVec 64 × BitVec 32)
        (fun st => (st.1, st.2, ())) (fun st => st.2.toNat)
        (fun st => st.2.toNat ≤ w.toNat ∧ st.1.toNat + st.2.toNat = w.toNat ∧
          evClz64Aux v st.2.toNat st.1.toNat = evClz64Aux v w.toNat 0)
        (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, w) ⟨Nat.le_refl _, by simp, rfl⟩))
        (fun _ st ⟨hle, hsum, heq⟩ ih => ?_))
    rw [Blocks.get_here]
    refine wp_jnz_ugt_vi (fun hpos => ?_) (fun hb0 =>
      head_wp_and (va := st.1) (vb := mask64 w.toNat) rfl rfl <| head_wp_ret rfl ?_)
    · dsimp only at hpos
      have hbm1 : (st.2 - 1).toNat = st.2.toNat - 1 := bv32_sub1_toNat hpos
      have hbm64 := bv32_sub1_zext_mod64 hpos (Nat.le_trans hle hw64)
      have hbit : st.2.toNat = (st.2.toNat - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      refine head_wp_sub (va := st.2) (vb := 1) rfl rfl <|
        head_wp_zext (va := st.2 - 1) rfl (by decide) <|
        head_wp_lshr (va := v) (vb := (st.2 - 1).setWidth 64) rfl rfl <|
        head_wp_and (va := v >>> (((st.2 - 1).setWidth 64).toNat % 64)) (vb := 1#64) rfl rfl <|
        wp_jnz_ne_vi (fun hc =>
          head_wp_and (va := st.1) (vb := mask64 w.toNat) rfl rfl <| head_wp_ret rfl ?_)
          (fun hc => head_wp_add (va := st.1) (vb := 1#64) rfl rfl <|
            head_wp_jump rfl rfl (ih (st.1 + 1#64, st.2 - 1)
              (by dsimp only; rw [hbm1]; exact Nat.sub_lt hpos (by decide)) ?_))
      · dsimp only at hc; rw [hbm64] at hc
        have hc' : v >>> (st.2.toNat - 1) &&& 1#64 ≠ 0#64 := hc
        rw [hbit] at heq; conv at heq => lhs; unfold evClz64Aux
        simp only [v, bne_iff_ne, ne_eq, hc', not_false_eq_true, ↓reduceIte] at heq
        have hc_eq : BitVec.ofNat 64 (evClz64Aux v w.toNat 0) = st.1 :=
          heq ▸ BitVec.eq_of_toNat_eq (by simp)
        simpa [evClz64, hwn, v, hc_eq] using hQ
      · dsimp only at hc; rw [hbm64] at hc
        have hc' : v >>> (st.2.toNat - 1) &&& 1#64 = 0#64 := hc
        have hc1 : (st.1 + 1#64).toNat = st.1.toNat + 1 := bv64_add1_toNat
          (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right hpos) hsum) hw64)
        rw [hbit] at heq; conv at heq => lhs; unfold evClz64Aux
        simp only [v, bne_iff_ne, ne_eq, hc', not_true_eq_false, ↓reduceIte] at heq
        refine ⟨by rw [hbm1]; exact Nat.le_trans (Nat.sub_le _ _) hle, ?_,
          by rw [hbm1, hc1]; exact heq⟩
        rw [hc1, hbm1, Nat.add_assoc, Nat.add_comm 1, ← hbit]; exact hsum
    · have hz : st.2.toNat = 0 := Nat.eq_zero_of_le_zero hb0
      simp only [hz, evClz64Aux] at heq
      have hc_eq : BitVec.ofNat 64 (evClz64Aux v w.toNat 0) = st.1 :=
        heq ▸ BitVec.eq_of_toNat_eq (by simp)
      simpa [evClz64, hwn, v, hc_eq] using hQ

public theorem rw_cpop64_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwCpop64Spec xs m Q X → Func.wp Γ rw_cpop64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  dsimp only [Func.wp, rw_cpop64_body]
  let v := x &&& mask64 w.toNat
  refine head_wp_call rfl (hMask (w, ()) mem _ X <|
    head_wp_and (va := x) (vb := mask64 w.toNat) rfl rfl <|
    wp_while_state_pure (α := BitVec 64 × BitVec 32)
      (fun st => (st.1, st.2, ())) (fun st => w.toNat - st.2.toNat)
      (fun st => st.2.toNat ≤ w.toNat ∧ st.1.toNat ≤ st.2.toNat ∧
        st.1.toNat = evCpop64Aux v st.2.toNat 0)
      (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, 0#32) ⟨Nat.zero_le _, Nat.le_refl _, rfl⟩))
      (fun _ st ⟨hle, hcle, hceq⟩ ih => ?_))
  rw [Blocks.get_here]
  refine wp_jnz_ult_vv (fun hilt =>
    head_wp_zext (va := st.2) rfl (by decide) <|
    head_wp_lshr (va := v) (vb := st.2.setWidth 64) rfl rfl <|
    head_wp_and (va := v >>> ((st.2.setWidth 64).toNat % 64)) (vb := 1#64) rfl rfl <|
    head_wp_add (va := st.1) (vb := v >>> ((st.2.setWidth 64).toNat % 64) &&& 1#64) rfl rfl <|
    head_wp_add (va := st.2) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl ?_)
    (fun hige => head_wp_and (va := st.1) (vb := mask64 w.toNat) rfl rfl <| head_wp_ret rfl ?_)
  · have hi64lt : st.2.toNat < 64 := Nat.lt_of_lt_of_le hilt hw64
    have hi1 : (st.2 + 1#32).toNat = st.2.toNat + 1 := bv32_add1_toNat hi64lt
    have hi64 : (st.2.setWidth 64).toNat % 64 = st.2.toNat := bv32_setWidth64_mod64 hi64lt
    have hle1 : (v >>> st.2.toNat &&& 1#64).toNat ≤ 1 := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    have hbit : (v >>> st.2.toNat &&& 1#64).toNat =
        if (v >>> st.2.toNat &&& 1#64) != 0#64 then 1 else 0 := by
      cases hne : ((v >>> st.2.toNat &&& 1#64) != 0#64)
      · simp only [bne_eq_false_iff_eq] at hne; simp [hne]
      · simp only [bne_iff_ne] at hne
        exact Nat.le_antisymm hle1 (Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h))
    have hc_sum_le : st.1.toNat + (v >>> st.2.toNat &&& 1#64).toNat ≤ st.2.toNat + 1 :=
      Nat.add_le_add hcle hle1
    have hc1' : (st.1 + (v >>> ((st.2.setWidth 64).toNat % 64) &&& 1#64)).toNat =
        st.1.toNat + (if (v >>> st.2.toNat &&& 1#64) != 0#64 then 1 else 0) := by
      rw [hi64, BitVec.toNat_add,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc_sum_le (Nat.lt_of_le_of_lt
          (Nat.le_trans hilt hw64) (by decide))), hbit]
    refine ih (st.1 + (v >>> ((st.2.setWidth 64).toNat % 64) &&& 1#64), st.2 + 1#32)
      (by dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
      ⟨by rw [hi1]; exact hilt, ?_, ?_⟩
    · dsimp only; rw [hc1', hi1, ← hbit]; exact hc_sum_le
    · dsimp only; rw [hc1', hi1, evCpop64Aux, Nat.zero_add]
      have hadd := evCpop64Aux_add v st.2.toNat 0
        (if (v >>> st.2.toNat &&& 1#64) != 0#64 then 1 else 0)
      rw [Nat.zero_add] at hadd; rw [hadd, hceq]
  · rw [Nat.le_antisymm hle hige] at hceq
    have hc_eq : BitVec.ofNat 64 (evCpop64Aux v w.toNat 0) = st.1 := by
      rw [← hceq]; exact BitVec.eq_of_toNat_eq (by simp)
    simpa [evCpop64, v, hc_eq] using hQ

public theorem rw_kb_add_k0_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwKbAddK0Spec xs m Q X → Func.wp Γ rw_kb_add_k0_body xs m Q X := by
  rintro ⟨w, k0a, k1a, k0b, k1b, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, rw_kb_add_k0_body]
  refine head_wp_call rfl (hMask (w, ()) mem _ X ?_)
  dsimp only [rwMask64Spec]; dsimp only [rwKbAddK0Spec, kbAddK0] at hQ
  generalize mask64 w.toNat = m0 at hQ ⊢
  exact head_wp_and (va := k1a) (vb := m0) rfl rfl <| head_wp_and (va := k1b) (vb := m0) rfl rfl <|
    head_wp_not_bits (va := k0a) rfl <| head_wp_and (va := ~~~k0a) (vb := m0) rfl rfl <|
    head_wp_not_bits (va := k0b) rfl <| head_wp_and (va := ~~~k0b) (vb := m0) rfl rfl <|
    wp_carry_mask <| wp_carry_mask <| head_wp_not_bits rfl <| head_wp_and (vb := m0) rfl rfl <|
    wp_or_and_mask <| wp_or_and_mask <| wp_or_and_mask <| head_wp_ret rfl hQ

public theorem rw_kb_add_k1_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwKbAddK1Spec xs m Q X → Func.wp Γ rw_kb_add_k1_body xs m Q X := by
  rintro ⟨w, k0a, k1a, k0b, k1b, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, rw_kb_add_k1_body]
  refine head_wp_call rfl (hMask (w, ()) mem _ X ?_)
  dsimp only [rwMask64Spec]; dsimp only [rwKbAddK1Spec, kbAddK1] at hQ
  generalize mask64 w.toNat = m0 at hQ ⊢
  exact head_wp_and (va := k1a) (vb := m0) rfl rfl <| head_wp_and (va := k1b) (vb := m0) rfl rfl <|
    head_wp_not_bits (va := k0a) rfl <| head_wp_and (va := ~~~k0a) (vb := m0) rfl rfl <|
    head_wp_not_bits (va := k0b) rfl <| head_wp_and (va := ~~~k0b) (vb := m0) rfl rfl <|
    wp_carry_mask <| wp_carry_mask <| head_wp_not_bits rfl <| head_wp_and (vb := m0) rfl rfl <|
    wp_or_and_mask <| wp_or_and_mask <| wp_or_and_mask <| head_wp_ret rfl hQ

public section

/-! ## 4. Output DAG State, Invariant, & Heap Layout -/

/-- `RW_ERR` sentinel (`0xFFFFFFFF#32`). -/
@[expose] def rwErr : BitVec 32 := BitVec.ofNat 32 0xFFFFFFFF

/-- Read a 32-bit word as `Nat` from a `List (BitVec 32)`. -/
@[expose] def ndW (nd : List (BitVec 32)) (k : Nat) : Nat :=
  (nd.getD k 0#32).toNat

/-- Immutable configuration for a `bvp1_rewrite_bytes` run. -/
structure RwCfg where
  stPtr    : BitVec 64
  inPtr    : BitVec 64
  inBs     : List UInt8
  outCwPtr : BitVec 64
  outNdPtr : BitVec 64
  ok0Ptr   : BitVec 64
  ok1Ptr   : BitVec 64
  htPtr    : BitVec 64
  mpPtr    : BitVec 64
  cwCap    : Nat
  ndCap    : Nat
  vars     : BinTree VarEntry

/-- Well-formedness of immutable rewriter configuration. -/
structure RwCfgWf (cfg : RwCfg) : Prop where
  inValid  : ValidBVP1 cfg.inBs
  inLenLt  : cfg.inBs.length < 2 ^ 40
  cwCapLt  : cfg.cwCap < 0x0FFFFFFF
  ndCapLt  : cfg.ndCap < 0x0FFFFFFF
  varsGet  : ∀ k < u32At cfg.inBs 2,
    cfg.vars.get? k = some ⟨u32At cfg.inBs (8 + 2 * k), u32At cfg.inBs (8 + 2 * k + 1)⟩

/-- Mutable output DAG state (concrete arrays + ghost `BinTree` tables). -/
structure RwState where
  nc    : Nat
  nn    : Nat
  outCw : List (BitVec 32)
  outNd : List (BitVec 32)
  ok0   : List (BitVec 64)
  ok1   : List (BitVec 64)
  ht    : List (BitVec 32)
  cwMap : BinTree Nat
  ndMap : BinTree ProgNode

/-- Structural validity of candidate node `(op, w, a, b, c)` relative to `(inBs, nc, bound, nd)`. -/
@[expose] def NodeArgsOk (inBs : List UInt8) (nc bound : Nat) (nd : List (BitVec 32))
    (op w a b c : Nat) : Prop :=
  op < 32 ∧
  (op = opVar → a < u32At inBs 2 ∧ u32At inBs (8 + 2 * a + 1) = w) ∧
  (op = opConst → (w + 31) / 32 > 0 → a ≤ nc ∧ (w + 31) / 32 ≤ nc - a) ∧
  (op = opExtract → b < bound ∧ ndW nd (5 * b) < opEq) ∧
  (opAnd ≤ op ∧ op ≤ opUmod →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) = w ∧ ndW nd (5 * b + 1) = w) ∧
  (opNot ≤ op ∧ op ≤ opCpop →
    a < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * a + 1) = w) ∧
  (op = opAppend →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) + ndW nd (5 * b + 1) = w) ∧
  (op = opReplicate →
    a < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * a + 1) * b = w) ∧
  (opShl ≤ op ∧ op ≤ opAshr →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) = w) ∧
  (opEq ≤ op → w = 1) ∧
  (opEq ≤ op ∧ op ≤ opUlt →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) = ndW nd (5 * b + 1)) ∧
  (op = opGetLsbD → a < bound ∧ ndW nd (5 * a) < opEq) ∧
  (op = opBConst → a < 2) ∧
  (op = opBNot → a < bound ∧ opEq ≤ ndW nd (5 * a)) ∧
  (opGateAnd ≤ op ∧ op ≤ opGateOr →
    a < bound ∧ b < bound ∧ opEq ≤ ndW nd (5 * a) ∧ opEq ≤ ndW nd (5 * b)) ∧
  (op = opIte →
    a < bound ∧ b < bound ∧ c < bound ∧
    opEq ≤ ndW nd (5 * a) ∧ opEq ≤ ndW nd (5 * b) ∧ opEq ≤ ndW nd (5 * c))

/-- Full output DAG structural + semantic + KnownBits invariant. -/
structure OutDagInv (cfg : RwCfg) (s : RwState) : Prop where
  ncLe      : s.nc ≤ cfg.cwCap
  nnLe      : s.nn ≤ cfg.ndCap
  outCwLen  : s.outCw.length = cfg.cwCap
  outNdLen  : s.outNd.length = 5 * cfg.ndCap
  ok0Len    : s.ok0.length = cfg.ndCap
  ok1Len    : s.ok1.length = cfg.ndCap
  htLen     : s.ht.length = 4096
  cwGet     : ∀ j < s.nc, s.cwMap.get? j = some (s.outCw.getD j 0#32).toNat
  nodeWf    : ∀ i < s.nn,
    NodeArgsOk cfg.inBs s.nc i s.outNd
      (ndW s.outNd (5 * i)) (ndW s.outNd (5 * i + 1)) (ndW s.outNd (5 * i + 2))
      (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4))
  nodeDec   : ∀ i < s.nn,
    ∃ nd : ProgNode,
      s.ndMap.get? i = some nd ∧
      decodeNode cfg.vars s.cwMap s.ndMap
        (ndW s.outNd (5 * i)) (ndW s.outNd (5 * i + 1)) (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4)) = some nd ∧
      (ndW s.outNd (5 * i) < opEq →
        ∃ e, nd = .bv (ndW s.outNd (5 * i + 1)) e ∧
          ∀ env, KnownBitsSound (ndW s.outNd (5 * i + 1))
            (s.ok0.getD i 0#64) (s.ok1.getD i 0#64) (e.eval env)) ∧
      (opEq ≤ ndW s.outNd (5 * i) → ∃ e, nd = .bool e)

/-- Monotonic DAG extension (`s'` preserves all previously emitted cwords and nodes). -/
structure OutDagExt (s s' : RwState) : Prop where
  ncLe   : s.nc ≤ s'.nc
  nnLe   : s.nn ≤ s'.nn
  cwEq   : ∀ j < s.nc,
    s'.outCw.getD j 0#32 = s.outCw.getD j 0#32 ∧ s'.cwMap.get? j = s.cwMap.get? j
  ndEq   : ∀ i < s.nn,
    (∀ d < 5, s'.outNd.getD (5 * i + d) 0#32 = s.outNd.getD (5 * i + d) 0#32) ∧
    s'.ndMap.get? i = s.ndMap.get? i

theorem OutDagExt.refl (s : RwState) : OutDagExt s s :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩

theorem OutDagExt.trans {s1 s2 s3 : RwState}
    (h12 : OutDagExt s1 s2) (h23 : OutDagExt s2 s3) : OutDagExt s1 s3 :=
  ⟨Nat.le_trans h12.ncLe h23.ncLe, Nat.le_trans h12.nnLe h23.nnLe,
    fun j hj =>
      let ⟨a1, a2⟩ := h12.cwEq j hj
      let ⟨b1, b2⟩ := h23.cwEq j (Nat.lt_of_lt_of_le hj h12.ncLe)
      ⟨b1.trans a1, b2.trans a2⟩,
    fun i hi =>
      let ⟨a1, a2⟩ := h12.ndEq i hi
      let ⟨b1, b2⟩ := h23.ndEq i (Nat.lt_of_lt_of_le hi h12.nnLe)
      ⟨fun d hd => (b1 d hd).trans (a1 d hd), b2.trans a2⟩⟩

/-- The `16` 64-bit state header words stored at `cfg.stPtr`. -/
@[expose] def rwStWords (cfg : RwCfg) (s : RwState) : List (BitVec 64) :=
  [ cfg.inPtr
  , BitVec.ofNat 64 (u32At cfg.inBs 2)
  , BitVec.ofNat 64 (u32At cfg.inBs 3)
  , BitVec.ofNat 64 (u32At cfg.inBs 4)
  , BitVec.ofNat 64 (u32At cfg.inBs 5)
  , cfg.outCwPtr
  , cfg.outNdPtr
  , cfg.ok0Ptr
  , cfg.ok1Ptr
  , cfg.htPtr
  , cfg.mpPtr
  , BitVec.ofNat 64 s.nc
  , BitVec.ofNat 64 cfg.cwCap
  , BitVec.ofNat 64 s.nn
  , BitVec.ofNat 64 cfg.ndCap
  , BitVec.ofNat 64 4095 ]

/-- Separation-logic footprint of the mutable output DAG workspace (excludes `inBs` and `mp`). -/
@[expose] def RwMem (cfg : RwCfg) (s : RwState) : Mem 64 → Prop :=
  array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆
  array (t := i32) cfg.outCwPtr s.outCw ⋆
  array (t := i32) cfg.outNdPtr s.outNd ⋆
  array (t := i64) cfg.ok0Ptr s.ok0 ⋆
  array (t := i64) cfg.ok1Ptr s.ok1 ⋆
  array (t := i32) cfg.htPtr s.ht

/-! ## 5. Definitional `decodeNode` Family Equations, `NodeArgsOk`, & Sort Accessors -/

@[expose] def opToBvBin (op : Nat) : BVBinOp :=
  if op = 3 then .and else if op = 4 then .or else if op = 5 then .xor
  else if op = 6 then .add else if op = 7 then .mul else if op = 8 then .udiv else .umod

@[expose] def opToBvUn (op b : Nat) : BVUnOp :=
  if op = 10 then .not else if op = 11 then .rotateLeft b else if op = 12 then .rotateRight b
  else if op = 13 then .arithShiftRightConst b else if op = 14 then .reverse
  else if op = 15 then .clz else .cpop

@[expose] def opToShift (op : Nat) {lw bw : Nat} (a : BVExpr lw) (b : BVExpr bw) : BVExpr lw :=
  if op = 19 then .shiftLeft a b else if op = 20 then .shiftRight a b else .arithShiftRight a b

@[expose] def opToPred (op : Nat) : BVBinPred := if op = 22 then .eq else .ult

@[expose] def opToGate (op : Nat) : Gate :=
  if op = 27 then .and else if op = 28 then .xor else if op = 29 then .beq else .or

theorem mkBvBin_eq_some {nm : BinTree ProgNode} {w a b : Nat} {bop : BVBinOp} {nd : ProgNode} :
    mkBvBin nm w a b bop = some nd ↔
      ∃ ea eb : BVExpr w, nm.get? a = some (.bv w ea) ∧ nm.get? b = some (.bv w eb) ∧
        nd = .bv w (.bin ea bop eb) := by
  unfold mkBvBin; constructor
  · intro h
    cases hga : nm.get? a with
    | none => rw [hga] at h; cases h
    | some na => cases na with
      | bool _ => rw [hga] at h; cases h
      | bv wa ea => cases hgb : nm.get? b with
        | none => rw [hga, hgb] at h; cases h
        | some nb => cases nb with
          | bool _ => rw [hga, hgb] at h; cases h
          | bv wb eb =>
            rw [hga, hgb] at h; dsimp only at h
            by_cases hwa : wa = w
            · cases hwa; simp only [↓reduceDIte] at h
              by_cases hwb : wb = w
              · cases hwb; simp only [↓reduceDIte] at h; cases h; exact ⟨ea, eb, rfl, rfl, rfl⟩
              · rw [dite_eq_right hwb] at h; cases h
            · rw [dite_eq_right hwa] at h; cases h
  · rintro ⟨ea, eb, hga, hgb, rfl⟩
    rw [hga, hgb]; dsimp only; rw [dite_eq_left rfl, dite_eq_left rfl]

theorem mkBvUn_eq_some {nm : BinTree ProgNode} {w a : Nat} {uop : BVUnOp} {nd : ProgNode} :
    mkBvUn nm w a uop = some nd ↔
      ∃ ea : BVExpr w, nm.get? a = some (.bv w ea) ∧ nd = .bv w (.un uop ea) := by
  unfold mkBvUn; constructor
  · intro h
    cases hga : nm.get? a with
    | none => rw [hga] at h; cases h
    | some na => cases na with
      | bool _ => rw [hga] at h; cases h
      | bv wa ea =>
        rw [hga] at h; dsimp only at h
        by_cases hwa : wa = w
        · cases hwa; simp only [↓reduceDIte] at h; cases h; exact ⟨ea, rfl, rfl⟩
        · rw [dite_eq_right hwa] at h; cases h
  · rintro ⟨ea, hga, rfl⟩; rw [hga]; dsimp only; exact dite_eq_left rfl

theorem mkPredBin_eq_some {nm : BinTree ProgNode} {w a b : Nat} {pred : BVBinPred}
    {nd : ProgNode} :
    mkPredBin nm w a b pred = some nd ↔
      w = 1 ∧ ∃ (ew : Nat) (ea eb : BVExpr ew),
        nm.get? a = some (.bv ew ea) ∧ nm.get? b = some (.bv ew eb) ∧
        nd = .bool (.literal (.bin ea pred eb)) := by
  unfold mkPredBin; constructor
  · intro h
    cases hw : Nat.beq w 1 with
    | false => rw [hw] at h; cases h
    | true =>
      rw [hw] at h; dsimp only at h; have hw1 : w = 1 := Nat.eq_of_beq_eq_true hw
      match hga : nm.get? a, hgb : nm.get? b with
      | some (.bv wa ea), some (.bv wb eb) =>
        rw [hga, hgb] at h; dsimp only at h
        by_cases hrw : wb = wa
        · cases hrw; simp only [↓reduceDIte] at h; cases h; exact ⟨hw1, _, ea, eb, rfl, rfl, rfl⟩
        · rw [dite_eq_right hrw] at h; cases h
      | none, _ | some (.bool _), _ => rw [hga] at h; cases h
      | some (.bv _ _), none | some (.bv _ _), some (.bool _) => rw [hga, hgb] at h; cases h
  · rintro ⟨rfl, _, ea, eb, hga, hgb, rfl⟩; rw [hga, hgb]; dsimp only; exact dite_eq_left rfl

theorem mkGateNode_eq_some {nm : BinTree ProgNode} {w a b : Nat} {g : Gate} {nd : ProgNode} :
    mkGateNode nm w a b g = some nd ↔
      w = 1 ∧ ∃ ea eb : BVLogicalExpr,
        nm.get? a = some (.bool ea) ∧ nm.get? b = some (.bool eb) ∧
        nd = .bool (.gate g ea eb) := by
  unfold mkGateNode; constructor
  · intro h
    cases hw : Nat.beq w 1 with
    | false => rw [hw] at h; cases h
    | true =>
      rw [hw] at h; dsimp only at h; have hw1 : w = 1 := Nat.eq_of_beq_eq_true hw
      match hga : nm.get? a, hgb : nm.get? b with
      | some (.bool ea), some (.bool eb) =>
        rw [hga, hgb] at h; cases h; exact ⟨hw1, ea, eb, rfl, rfl, rfl⟩
      | none, _ | some (.bv _ _), _ => rw [hga] at h; cases h
      | some (.bool _), none | some (.bool _), some (.bv _ _) => rw [hga, hgb] at h; cases h
  · rintro ⟨rfl, ea, eb, hga, hgb, rfl⟩; rw [hga, hgb]

theorem decodeNode_var (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 0 w a b c =
      (match v.get? a with
      | some ve =>
        match Nat.beq ve.width w with
        | true => some (.bv w (.var ve.bvIdx))
        | false => none
      | none => none) := rfl

theorem decodeNode_const (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 1 w a b c =
      (match readConstNatAux cw a ((w + 31) / 32) 0 with
      | some val => some (.bv w (.const (BitVec.ofNat w val)))
      | none => none) := rfl

theorem decodeNode_extract (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 2 w a b c =
      (match nm.get? b with | some (.bv _ e) => some (.bv w (.extract a w e)) | _ => none) := rfl

private theorem nat_range_step {op a b : Nat} (hlo : a ≤ op) (hhi : op ≤ b) :
    op = a ∨ (a + 1 ≤ op ∧ op ≤ b) :=
  match Nat.eq_or_lt_of_le hlo with
  | .inl h => .inl h.symm
  | .inr h => .inr ⟨h, hhi⟩

theorem decodeNode_bvBin (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    {op w a b c : Nat} (hlo : opAnd ≤ op) (hhi : op ≤ opUmod) :
    decodeNode v cw nm op w a b c = mkBvBin nm w a b (opToBvBin op) := by
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  cases Nat.le_antisymm hhi hlo; rfl

theorem decodeNode_bvUn (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    {op w a b c : Nat} (hlo : opNot ≤ op) (hhi : op ≤ opCpop) :
    decodeNode v cw nm op w a b c = mkBvUn nm w a (opToBvUn op b) := by
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  cases Nat.le_antisymm hhi hlo; rfl

theorem decodeNode_append (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 17 w a b c =
      (match nm.get? a, nm.get? b with
      | some (.bv _ lhs), some (.bv _ rhs) =>
        if h : w = _ + _ then some (.bv w (.append lhs rhs h)) else none
      | _, _ => none) := rfl

theorem decodeNode_replicate (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 18 w a b c =
      (match nm.get? a with
      | some (.bv ew e) => if h : w = ew * b then some (.bv w (.replicate b e h)) else none
      | _ => none) := rfl

theorem decodeNode_shift (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    {op w a b c : Nat} (hlo : opShl ≤ op) (hhi : op ≤ opAshr) :
    decodeNode v cw nm op w a b c =
      (match nm.get? a, nm.get? b with
      | some (.bv lw lhs), some (.bv _ rhs) =>
        if h : lw = w then some (.bv w (opToShift op (h ▸ lhs) rhs)) else none
      | _, _ => none) := by
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  cases Nat.le_antisymm hhi hlo; rfl

theorem decodeNode_predBin (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    {op w a b c : Nat} (hlo : opEq ≤ op) (hhi : op ≤ opUlt) :
    decodeNode v cw nm op w a b c = mkPredBin nm w a b (opToPred op) := by
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  cases Nat.le_antisymm hhi hlo; rfl

theorem decodeNode_getLsbD (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 24 w a b c =
      (match Nat.beq w 1 with
      | true => match nm.get? a with
        | some (.bv _ e) => some (.bool (.literal (.getLsbD e b)))
        | _ => none
      | false => none) := rfl

theorem decodeNode_bconst (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 25 w a b c =
      (match Nat.beq w 1 && Nat.blt a 2 with
      | true => some (.bool (.const (Nat.beq a 1)))
      | false => none) := rfl

theorem decodeNode_bnot (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 26 w a b c =
      (match Nat.beq w 1 with
      | true => match nm.get? a with | some (.bool x) => some (.bool (.not x)) | _ => none
      | false => none) := rfl

theorem decodeNode_gate (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    {op w a b c : Nat} (hlo : opGateAnd ≤ op) (hhi : op ≤ opGateOr) :
    decodeNode v cw nm op w a b c = mkGateNode nm w a b (opToGate op) := by
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  rcases nat_range_step hlo hhi with rfl | ⟨hlo, hhi⟩; · rfl
  cases Nat.le_antisymm hhi hlo; rfl

theorem decodeNode_ite (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 31 w a b c =
      (match Nat.beq w 1 with
      | true => match nm.get? a, nm.get? b, nm.get? c with
        | some (.bool d), some (.bool l), some (.bool r) => some (.bool (.ite d l r))
        | _, _, _ => none
      | false => none) := rfl

private theorem nodeArgsOk_of_bounds {inBs : List UInt8} {nc bnd op w a b c : Nat}
    {nd : List (BitVec 32)} {lo hi : Nat} (hlo : lo ≤ op) (hhi : op ≤ hi) (hhi32 : hi < 32)
    (h0 : lo ≤ 0 → a < u32At inBs 2 ∧ u32At inBs (8 + 2 * a + 1) = w)
    (h1 : lo ≤ 1 ∧ 1 ≤ hi → (w + 31) / 32 > 0 → a ≤ nc ∧ (w + 31) / 32 ≤ nc - a)
    (h2 : lo ≤ 2 ∧ 2 ≤ hi → b < bnd ∧ ndW nd (5 * b) < opEq)
    (h3 : lo ≤ 9 ∧ 3 ≤ hi →
      a < bnd ∧ b < bnd ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
      ndW nd (5 * a + 1) = w ∧ ndW nd (5 * b + 1) = w)
    (h4 : lo ≤ 16 ∧ 10 ≤ hi → a < bnd ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * a + 1) = w)
    (h5 : lo ≤ 17 ∧ 17 ≤ hi →
      a < bnd ∧ b < bnd ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
      ndW nd (5 * a + 1) + ndW nd (5 * b + 1) = w)
    (h6 : lo ≤ 18 ∧ 18 ≤ hi → a < bnd ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * a + 1) * b = w)
    (h7 : lo ≤ 21 ∧ 19 ≤ hi →
      a < bnd ∧ b < bnd ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
      ndW nd (5 * a + 1) = w)
    (h8 : 22 ≤ hi → w = 1)
    (h9 : lo ≤ 23 ∧ 22 ≤ hi →
      a < bnd ∧ b < bnd ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
      ndW nd (5 * a + 1) = ndW nd (5 * b + 1))
    (h10 : lo ≤ 24 ∧ 24 ≤ hi → a < bnd ∧ ndW nd (5 * a) < opEq)
    (h11 : lo ≤ 25 ∧ 25 ≤ hi → a < 2)
    (h12 : lo ≤ 26 ∧ 26 ≤ hi → a < bnd ∧ opEq ≤ ndW nd (5 * a))
    (h13 : lo ≤ 30 ∧ 27 ≤ hi →
      a < bnd ∧ b < bnd ∧ opEq ≤ ndW nd (5 * a) ∧ opEq ≤ ndW nd (5 * b))
    (h14 : 31 ≤ hi →
      a < bnd ∧ b < bnd ∧ c < bnd ∧
      opEq ≤ ndW nd (5 * a) ∧ opEq ≤ ndW nd (5 * b) ∧ opEq ≤ ndW nd (5 * c)) :
    NodeArgsOk inBs nc bnd nd op w a b c := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨Nat.lt_of_le_of_lt hhi hhi32, fun h => h0 (h ▸ hlo), fun h => h1 ⟨h ▸ hlo, h ▸ hhi⟩,
    fun h => h2 ⟨h ▸ hlo, h ▸ hhi⟩, fun ⟨ha, hb⟩ => h3 ⟨Nat.le_trans hlo hb, Nat.le_trans ha hhi⟩,
    fun ⟨ha, hb⟩ => h4 ⟨Nat.le_trans hlo hb, Nat.le_trans ha hhi⟩, fun h => h5 ⟨h ▸ hlo, h ▸ hhi⟩,
    fun h => h6 ⟨h ▸ hlo, h ▸ hhi⟩, fun ⟨ha, hb⟩ => h7 ⟨Nat.le_trans hlo hb, Nat.le_trans ha hhi⟩,
    fun h => h8 (Nat.le_trans h hhi), fun ⟨ha, hb⟩ => h9 ⟨Nat.le_trans hlo hb, Nat.le_trans ha hhi⟩,
    fun h => h10 ⟨h ▸ hlo, h ▸ hhi⟩, fun h => h11 ⟨h ▸ hlo, h ▸ hhi⟩,
    fun h => h12 ⟨h ▸ hlo, h ▸ hhi⟩, fun ⟨ha, hb⟩ => h13 ⟨Nat.le_trans hlo hb, Nat.le_trans ha hhi⟩,
    fun h => h14 (h ▸ hhi)⟩

theorem nodeArgsOk_var {inBs : List UInt8} {nc bnd w a : Nat} {nd : List (BitVec 32)}
    (ha : a < u32At inBs 2) (hw : u32At inBs (8 + 2 * a + 1) = w) :
    NodeArgsOk inBs nc bnd nd opVar w a 0 0 := by
  apply nodeArgsOk_of_bounds (Nat.le_refl _) (Nat.le_refl _) (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | exact ⟨ha, hw⟩

theorem nodeArgsOk_const {inBs : List UInt8} {nc bnd w a : Nat} {nd : List (BitVec 32)}
    (h : (w + 31) / 32 > 0 → a ≤ nc ∧ (w + 31) / 32 ≤ nc - a) :
    NodeArgsOk inBs nc bnd nd opConst w a 0 0 := by
  apply nodeArgsOk_of_bounds (Nat.le_refl _) (Nat.le_refl _) (by decide) <;>
    exact fun h' => by first | exact absurd h' (by decide) | exact h

theorem nodeArgsOk_extract {inBs : List UInt8} {nc bnd w a b : Nat} {nd : List (BitVec 32)}
    (hb : b < bnd) (ht : ndW nd (5 * b) < opEq) :
    NodeArgsOk inBs nc bnd nd opExtract w a b 0 := by
  apply nodeArgsOk_of_bounds (Nat.le_refl _) (Nat.le_refl _) (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | exact ⟨hb, ht⟩

theorem nodeArgsOk_bvBin {inBs : List UInt8} {nc bnd op w a b : Nat} {nd : List (BitVec 32)}
    (hlo : opAnd ≤ op) (hhi : op ≤ opUmod)
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hwa : ndW nd (5 * a + 1) = w) (hwb : ndW nd (5 * b + 1) = w) :
    NodeArgsOk inBs nc bnd nd op w a b 0 := by
  apply nodeArgsOk_of_bounds hlo hhi (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | exact ⟨ha, hb, hta, htb, hwa, hwb⟩

theorem nodeArgsOk_bvUn {inBs : List UInt8} {nc bnd op w a b : Nat} {nd : List (BitVec 32)}
    (hlo : opNot ≤ op) (hhi : op ≤ opCpop)
    (ha : a < bnd) (hta : ndW nd (5 * a) < opEq) (hwa : ndW nd (5 * a + 1) = w) :
    NodeArgsOk inBs nc bnd nd op w a b 0 := by
  apply nodeArgsOk_of_bounds hlo hhi (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | exact ⟨ha, hta, hwa⟩

theorem nodeArgsOk_append {inBs : List UInt8} {nc bnd w a b : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hsum : ndW nd (5 * a + 1) + ndW nd (5 * b + 1) = w) :
    NodeArgsOk inBs nc bnd nd opAppend w a b 0 := by
  apply nodeArgsOk_of_bounds (Nat.le_refl _) (Nat.le_refl _) (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | exact ⟨ha, hb, hta, htb, hsum⟩

theorem nodeArgsOk_replicate {inBs : List UInt8} {nc bnd w a b : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hta : ndW nd (5 * a) < opEq) (hmul : ndW nd (5 * a + 1) * b = w) :
    NodeArgsOk inBs nc bnd nd opReplicate w a b 0 := by
  apply nodeArgsOk_of_bounds (Nat.le_refl _) (Nat.le_refl _) (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | exact ⟨ha, hta, hmul⟩

theorem nodeArgsOk_shift {inBs : List UInt8} {nc bnd op w a b : Nat} {nd : List (BitVec 32)}
    (hlo : opShl ≤ op) (hhi : op ≤ opAshr)
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hwa : ndW nd (5 * a + 1) = w) :
    NodeArgsOk inBs nc bnd nd op w a b 0 := by
  apply nodeArgsOk_of_bounds hlo hhi (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | exact ⟨ha, hb, hta, htb, hwa⟩

theorem nodeArgsOk_predBin {inBs : List UInt8} {nc bnd op a b : Nat} {nd : List (BitVec 32)}
    (hlo : opEq ≤ op) (hhi : op ≤ opUlt)
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hw : ndW nd (5 * a + 1) = ndW nd (5 * b + 1)) :
    NodeArgsOk inBs nc bnd nd op 1 a b 0 := by
  apply nodeArgsOk_of_bounds hlo hhi (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | rfl | exact ⟨ha, hb, hta, htb, hw⟩

theorem nodeArgsOk_getLsbD {inBs : List UInt8} {nc bnd a b : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hta : ndW nd (5 * a) < opEq) :
    NodeArgsOk inBs nc bnd nd opGetLsbD 1 a b 0 := by
  apply nodeArgsOk_of_bounds (Nat.le_refl _) (Nat.le_refl _) (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | rfl | exact ⟨ha, hta⟩

theorem nodeArgsOk_bconst {inBs : List UInt8} {nc bnd a : Nat} {nd : List (BitVec 32)}
    (ha : a < 2) : NodeArgsOk inBs nc bnd nd opBConst 1 a 0 0 := by
  apply nodeArgsOk_of_bounds (Nat.le_refl _) (Nat.le_refl _) (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | rfl | exact ha

theorem nodeArgsOk_bnot {inBs : List UInt8} {nc bnd a : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hta : opEq ≤ ndW nd (5 * a)) :
    NodeArgsOk inBs nc bnd nd opBNot 1 a 0 0 := by
  apply nodeArgsOk_of_bounds (Nat.le_refl _) (Nat.le_refl _) (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | rfl | exact ⟨ha, hta⟩

theorem nodeArgsOk_gate {inBs : List UInt8} {nc bnd op a b : Nat} {nd : List (BitVec 32)}
    (hlo : opGateAnd ≤ op) (hhi : op ≤ opGateOr)
    (ha : a < bnd) (hb : b < bnd) (hta : opEq ≤ ndW nd (5 * a)) (htb : opEq ≤ ndW nd (5 * b)) :
    NodeArgsOk inBs nc bnd nd op 1 a b 0 := by
  apply nodeArgsOk_of_bounds hlo hhi (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | rfl | exact ⟨ha, hb, hta, htb⟩

theorem nodeArgsOk_ite {inBs : List UInt8} {nc bnd a b c : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hb : b < bnd) (hc : c < bnd)
    (hta : opEq ≤ ndW nd (5 * a)) (htb : opEq ≤ ndW nd (5 * b)) (htc : opEq ≤ ndW nd (5 * c)) :
    NodeArgsOk inBs nc bnd nd opIte 1 a b c := by
  apply nodeArgsOk_of_bounds (Nat.le_refl _) (Nat.le_refl _) (by decide) <;>
    exact fun h => by first | exact absurd h (by decide) | rfl | exact ⟨ha, hb, hc, hta, htb, htc⟩

theorem outDag_bv_info {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w : Nat} {e : BVExpr w} (hi : i < s.nn) (hget : s.ndMap.get? i = some (.bv w e)) :
    ndW s.outNd (5 * i) < opEq ∧ ndW s.outNd (5 * i + 1) = w ∧
    ∀ env, KnownBitsSound w (s.ok0.getD i 0#64) (s.ok1.getD i 0#64) (e.eval env) := by
  obtain ⟨nd, hnd, _, hbv, hbl⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  by_cases hlt : ndW s.outNd (5 * i) < opEq
  · obtain ⟨e', he', hkb⟩ := hbv hlt
    cases he'
    exact ⟨hlt, rfl, hkb⟩
  · obtain ⟨eb, heb⟩ := hbl (Nat.not_lt.mp hlt)
    cases heb

theorem outDag_bool_info {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i : Nat} {e : BVLogicalExpr} (hi : i < s.nn) (hget : s.ndMap.get? i = some (.bool e)) :
    opEq ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i + 1) = 1 := by
  obtain ⟨nd, hnd, _, hbv, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  have hge : opEq ≤ ndW s.outNd (5 * i) := by
    by_cases hlt : ndW s.outNd (5 * i) < opEq
    · obtain ⟨_, he, _⟩ := hbv hlt; cases he
    · exact Nat.not_lt.mp hlt
  exact ⟨hge, (hInv.nodeWf i hi).2.2.2.2.2.2.2.2.2.1 hge⟩

theorem readConstNatAux_congr {cw1 cw2 : BinTree Nat} {a1 a2 : Nat} :
    ∀ nw acc, (∀ k < nw, cw1.get? (a1 + k) = cw2.get? (a2 + k)) →
      readConstNatAux cw1 a1 nw acc = readConstNatAux cw2 a2 nw acc
  | 0, _, _ => rfl
  | nw + 1, acc, h => by
    unfold readConstNatAux
    rw [h nw (Nat.lt_succ_self nw)]
    cases cw2.get? (a2 + nw) with
    | none => rfl
    | some _ => exact readConstNatAux_congr nw _ (fun k hk => h k (Nat.lt_succ_of_lt hk))

theorem bv32_u32At_nat (bs : List UInt8) (idx : Nat) :
    (BitVec.ofNat 32 (u32At bs idx)).toNat = u32At bs idx := by
  have hlt : u32At bs idx < 2 ^ 32 := by simpa [u32Bound] using u32At_lt bs idx
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ## 6. Shared Pure BitVec, Shift, Replicate, & KnownBits Helpers -/

theorem bv_eval_append_getLsbD {lw rw_ w : Nat} (h : w = lw + rw_)
    (el : BVExpr lw) (er : BVExpr rw_) (env : BVExpr.Assignment) (j : Nat) :
    ((BVExpr.append el er h).eval env).getLsbD j =
      if j < rw_ then (er.eval env).getLsbD j else (el.eval env).getLsbD (j - rw_) := by
  subst h; simp [BVExpr.eval, BitVec.getLsbD_append]

theorem kb_low_zeros {w k : Nat} {v : BitVec w}
    (hz : ∀ j < k, v.getLsbD j = false) :
    KnownBitsSound w (mask64 k) 0#64 v := by
  intro hw j hj
  refine ⟨fun h => hz j ?_, fun h => by simp at h⟩
  simp [mask64_getLsbD] at h; exact h.1

theorem kb_high_zeros {w k : Nat} {v : BitVec w}
    (hz : ∀ j, k ≤ j → j < w → v.getLsbD j = false) :
    KnownBitsSound w (~~~(mask64 k) &&& mask64 w) 0#64 v := by
  intro hw j hj
  refine ⟨fun h => hz j ?_ hj, fun h => by simp at h⟩
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  exact Nat.le_of_not_lt fun hjk => h.1.2 ⟨hjk, h.2.2⟩

theorem bv_rotl_mod_zero {w n : Nat} (x : BitVec w) (h : w = 0 ∨ n % w = 0) :
    x.rotateLeft n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases h with rfl | hmod
  · exact absurd hi (Nat.not_lt_zero i)
  · rw [BitVec.getLsbD_rotateLeft]
    simp only [hi, decide_true, Bool.true_and, hmod, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]

theorem bv_rotr_mod_zero {w n : Nat} (x : BitVec w) (h : w = 0 ∨ n % w = 0) :
    x.rotateRight n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases h with rfl | hmod
  · exact absurd hi (Nat.not_lt_zero i)
  · rw [BitVec.getLsbD_rotateRight]
    simp only [hi, hmod, Nat.sub_zero, Nat.zero_add, ↓reduceIte]

theorem bv_zero_shiftLeft {w nw : Nat} (s : BitVec nw) : (0#w) <<< s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp

theorem bv_zero_shiftRight {w nw : Nat} (s : BitVec nw) : (0#w) >>> s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp

theorem bv_zero_sshiftRight' {w nw : Nat} (s : BitVec nw) :
    (0#w).sshiftRight' s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  change ((0#w).sshiftRight s.toNat).getLsbD i = (0#w).getLsbD i
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_zero]
  by_cases h : s.toNat + i < w <;> simp [h]

theorem bv_allOnes_sshiftRight' {w nw : Nat} (s : BitVec nw) :
    (BitVec.allOnes w).sshiftRight' s = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((BitVec.allOnes w).sshiftRight s.toNat).getLsbD i = (BitVec.allOnes w).getLsbD i
  have hmsb : (BitVec.allOnes w).msb = true := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_allOnes]
    exact decide_eq_true (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) (by decide))
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes,
    decide_eq_false (Nat.not_le_of_gt hi), Bool.not_false, Bool.true_and, decide_eq_true hi]
  by_cases h : s.toNat + i < w <;> simp [h, hmsb]

theorem bv_shiftLeft_zero {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : s.toNat = 0) : x <<< s = x := by
  apply BitVec.eq_of_toNat_eq; simp [hs]

theorem bv_shiftRight_zero {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : s.toNat = 0) : x >>> s = x := by
  apply BitVec.eq_of_toNat_eq; simp [hs]

theorem bv_sshiftRight'_zero {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : s.toNat = 0) : x.sshiftRight' s = x := by
  change x.sshiftRight s.toNat = x; rw [hs]; exact rw_ashrc_zero x

theorem bv_shiftLeft_ge {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : w ≤ s.toNat) : x <<< s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (x <<< s.toNat).getLsbD i = (0#w).getLsbD i
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  simp [Nat.not_le_of_gt (Nat.lt_of_lt_of_le hi hs)]

theorem bv_shiftRight_ge {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : w ≤ s.toNat) : x >>> s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  change (x >>> s.toNat).getLsbD i = (0#w).getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  exact BitVec.getLsbD_of_ge x _ (Nat.le_trans hs (Nat.le_add_right _ _))

theorem bv_shiftLeft_const_lt {w nw : Nat} (hw : w ≤ 64) (va : BitVec 64)
    (s : BitVec nw) (s64 : BitVec 64) (hs : s.toNat = s64.toNat) (_hlt : s64.toNat < w) :
    BitVec.ofNat w (va &&& mask64 w).toNat <<< s =
      BitVec.ofNat w (((va &&& mask64 w) <<< s64.toNat) &&& mask64 w).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hw
  change (BitVec.ofNat w (va &&& mask64 w).toNat <<< s.toNat).getLsbD i = _
  simp only [hs, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.testBit_toNat,
    BitVec.getLsbD_and, mask64_getLsbD]
  by_cases hsi : s64.toNat ≤ i
  · have hsub : i - s64.toNat < w := Nat.lt_of_le_of_lt (Nat.sub_le i _) hi
    have hsub64 : i - s64.toNat < 64 := Nat.lt_of_lt_of_le hsub hw
    simp [hi, hi64, Nat.not_lt.mpr hsi, hsub, hsub64]
  · simp [hi, hi64, Nat.lt_of_not_ge hsi]

theorem bv_shiftRight_const_lt {w nw : Nat} (hw : w ≤ 64) (va : BitVec 64)
    (s : BitVec nw) (s64 : BitVec 64) (hs : s.toNat = s64.toNat) (_hlt : s64.toNat < w) :
    BitVec.ofNat w (va &&& mask64 w).toNat >>> s =
      BitVec.ofNat w (((va &&& mask64 w) >>> s64.toNat) &&& mask64 w).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hw
  change (BitVec.ofNat w (va &&& mask64 w).toNat >>> s.toNat).getLsbD i = _
  simp only [hs, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.testBit_toNat,
    BitVec.getLsbD_and, mask64_getLsbD]
  by_cases hsum : s64.toNat + i < w
  · have hsum64 : s64.toNat + i < 64 := Nat.lt_of_lt_of_le hsum hw
    simp [hi, hi64, hsum, hsum64]
  · simp [hi, hi64, hsum]

theorem bv_cast_map_eq {m : BinTree ProgNode} {i w1 w2 : Nat} {e : BVExpr w1}
    (hw : w1 = w2) (hg : m.get? i = some (.bv w1 e)) :
    ∃ e' : BVExpr w2, m.get? i = some (.bv w2 e') ∧
      ∀ env, e'.eval env = BitVec.cast hw (e.eval env) := by
  subst hw; exact ⟨e, hg, fun _ => rfl⟩

theorem ofNat64_of_ev_eq {w : Nat} (hw : w ≤ 64) (x : BitVec w) :
    BitVec.ofNat w (BitVec.ofNat 64 x.toNat).toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (bv_toNat_lt_64 hw x), Nat.mod_eq_of_lt x.isLt]

theorem ofNat64_val_and_mask64 {w : Nat} (hw : w ≤ 64) (va : BitVec 64) :
    BitVec.ofNat 64 (BitVec.ofNat w (va &&& mask64 w).toNat).toNat = va &&& mask64 w := by
  have _ := hw
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_ofNat,
    BitVec.testBit_toNat, BitVec.getLsbD_and, mask64_getLsbD]
  by_cases hiw : i < w <;> simp [hi, hiw]

theorem bv_replicate_one {w : Nat} (e : BVExpr w) (h : w = w * 1) :
    ∀ env, (BVExpr.replicate 1 e h).eval env = e.eval env := by
  intro env; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hcast : ∀ {a b} (heq : a = b) (x : BitVec b), (heq ▸ x).getLsbD i = x.getLsbD i := by
    rintro _ _ rfl _; rfl
  simp only [BVExpr.eval]; rw [hcast h, BitVec.getLsbD_replicate]; simp [hi, Nat.mod_eq_of_lt hi]

/-! ## 7. Pure DCE Reachability, Remap, & Serialization Soundness -/

@[expose] def ReachClosed (s : RwState) (reach : List (BitVec 64)) (lo : Nat) : Prop :=
  ∀ j, lo ≤ j → j < s.nn → reach.getD j 0#64 ≠ 0#64 →
    let op := ndW s.outNd (5 * j)
    let a := ndW s.outNd (5 * j + 2)
    let b := ndW s.outNd (5 * j + 3)
    let c := ndW s.outNd (5 * j + 4)
    (op = opExtract → reach.getD b 0#64 ≠ 0#64) ∧
    (((opAnd ≤ op ∧ op ≤ opUmod) ∨ op = opAppend ∨ (opShl ≤ op ∧ op ≤ opUlt) ∨
        (opGateAnd ≤ op ∧ op ≤ opGateOr)) →
      reach.getD a 0#64 ≠ 0#64 ∧ reach.getD b 0#64 ≠ 0#64) ∧
    (((opNot ≤ op ∧ op ≤ opCpop) ∨ op = opReplicate ∨ op = opGetLsbD ∨ op = opBNot) →
      reach.getD a 0#64 ≠ 0#64) ∧
    (op = opIte →
      reach.getD a 0#64 ≠ 0#64 ∧ reach.getD b 0#64 ≠ 0#64 ∧ reach.getD c 0#64 ≠ 0#64)

structure RemapInv (reach remap : List (BitVec 64)) (k live : Nat) : Prop where
  liveLe : live ≤ k
  ltLive : ∀ j < k, reach.getD j 0#64 ≠ 0#64 → (remap.getD j 0#64).toNat < live
  strictMono : ∀ j1 j2, j1 < j2 → j2 < k →
    reach.getD j1 0#64 ≠ 0#64 → reach.getD j2 0#64 ≠ 0#64 →
    (remap.getD j1 0#64).toNat < (remap.getD j2 0#64).toNat
  surj : ∀ t < live, ∃ j < k, reach.getD j 0#64 ≠ 0#64 ∧ (remap.getD j 0#64).toNat = t

@[expose] def remapArg (remap : List (BitVec 64)) (op a b c : Nat) : Nat × Nat × Nat :=
  if op = opExtract then (a, (remap.getD b 0#64).toNat, c)
  else if (opAnd ≤ op ∧ op ≤ opUmod) ∨ op = opAppend ∨ (opShl ≤ op ∧ op ≤ opUlt) ∨
      (opGateAnd ≤ op ∧ op ≤ opGateOr) then
    ((remap.getD a 0#64).toNat, (remap.getD b 0#64).toNat, c)
  else if (opNot ≤ op ∧ op ≤ opCpop) ∨ op = opReplicate ∨ op = opGetLsbD ∨ op = opBNot then
    ((remap.getD a 0#64).toNat, b, c)
  else if op = opIte then
    ((remap.getD a 0#64).toNat, (remap.getD b 0#64).toNat, (remap.getD c 0#64).toNat)
  else (a, b, c)

theorem remapArg_zero (r : List (BitVec 64)) (op a b c : Nat)
    (h : op = 0 ∨ op = 1 ∨ op = 25) : remapArg r op a b c = (a, b, c) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
    opNot opCpop opReplicate opGetLsbD opBNot opIte
  rcases h with rfl | rfl | rfl <;> simp

theorem remapArg_extract (r : List (BitVec 64)) (a b c : Nat) :
    remapArg r 2 a b c = (a, (r.getD b 0#64).toNat, c) := by
  unfold remapArg opExtract; simp

private theorem op_skip_lt {op lo k : Nat} (h : lo ≤ op) (hk : k < lo) :
    (op == k) = false ∧ ¬ (op ≤ k) :=
  ⟨beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk h)),
   Nat.not_le_of_gt (Nat.lt_of_lt_of_le hk h)⟩

private theorem nat_eq_of_ge_lt_succ {a b : Nat} (h1 : b ≤ a) (h2 : a < b + 1) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h2) h1

private theorem op_lt32_cases {op : Nat} (hlt : op < 32) :
    op = 0 ∨ op = 1 ∨ op = 2 ∨ (3 ≤ op ∧ op ≤ 9) ∨ (10 ≤ op ∧ op ≤ 16) ∨
    op = 17 ∨ op = 18 ∨ (19 ≤ op ∧ op ≤ 21) ∨ (22 ≤ op ∧ op ≤ 23) ∨
    op = 24 ∨ op = 25 ∨ op = 26 ∨ (27 ≤ op ∧ op ≤ 30) ∨ op = 31 := by
  rcases Nat.lt_or_ge op 1 with h1 | h1; · exact .inl (Nat.lt_one_iff.mp h1)
  right; rcases Nat.lt_or_ge op 2 with h2 | h2; · exact .inl (nat_eq_of_ge_lt_succ h1 h2)
  right; rcases Nat.lt_or_ge op 3 with h3 | h3; · exact .inl (nat_eq_of_ge_lt_succ h2 h3)
  right; rcases Nat.lt_or_ge op 10 with h10 | h10; · exact .inl ⟨h3, Nat.le_of_lt_succ h10⟩
  right; rcases Nat.lt_or_ge op 17 with h17 | h17; · exact .inl ⟨h10, Nat.le_of_lt_succ h17⟩
  right; rcases Nat.lt_or_ge op 18 with h18 | h18; · exact .inl (nat_eq_of_ge_lt_succ h17 h18)
  right; rcases Nat.lt_or_ge op 19 with h19 | h19; · exact .inl (nat_eq_of_ge_lt_succ h18 h19)
  right; rcases Nat.lt_or_ge op 22 with h22 | h22; · exact .inl ⟨h19, Nat.le_of_lt_succ h22⟩
  right; rcases Nat.lt_or_ge op 24 with h24 | h24; · exact .inl ⟨h22, Nat.le_of_lt_succ h24⟩
  right; rcases Nat.lt_or_ge op 25 with h25 | h25; · exact .inl (nat_eq_of_ge_lt_succ h24 h25)
  right; rcases Nat.lt_or_ge op 26 with h26 | h26; · exact .inl (nat_eq_of_ge_lt_succ h25 h26)
  right; rcases Nat.lt_or_ge op 27 with h27 | h27; · exact .inl (nat_eq_of_ge_lt_succ h26 h27)
  right; rcases Nat.lt_or_ge op 31 with h31 | h31; · exact .inl ⟨h27, Nat.le_of_lt_succ h31⟩
  right; exact nat_eq_of_ge_lt_succ h31 hlt

private theorem two_mul_add1_lt {x n : Nat} (h : x < n) : 2 * x + 1 < 2 * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 h)

theorem remapArg_bin (r : List (BitVec 64)) (op a b c : Nat)
    (h : (3 ≤ op ∧ op ≤ 9) ∨ op = 17 ∨ (19 ≤ op ∧ op ≤ 23) ∨ (27 ≤ op ∧ op ≤ 30)) :
    remapArg r op a b c = ((r.getD a 0#64).toNat, (r.getD b 0#64).toNat, c) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
  have hne : op ≠ 2 := by
    rcases h with ⟨h, _⟩ | rfl | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | decide | exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h)
  simp [hne, h]

theorem remapArg_un (r : List (BitVec 64)) (op a b c : Nat)
    (h : (10 ≤ op ∧ op ≤ 16) ∨ op = 18 ∨ op = 24 ∨ op = 26) :
    remapArg r op a b c = ((r.getD a 0#64).toNat, b, c) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
    opNot opCpop opReplicate opGetLsbD opBNot
  have h1 : op ≠ 2 := by
    rcases h with ⟨h, _⟩ | rfl | rfl | rfl <;>
      first | decide | exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h)
  have h2 : ¬ ((3 ≤ op ∧ op ≤ 9) ∨ op = 17 ∨ (19 ≤ op ∧ op ≤ 23) ∨ (27 ≤ op ∧ op ≤ 30)) := by
    rcases h with ⟨ha, hb⟩ | rfl | rfl | rfl
    · rintro (⟨_, h9⟩ | rfl | ⟨h19, _⟩ | ⟨h27, _⟩)
      · exact (op_skip_lt ha (by decide : 9 < 10)).2 h9
      · exact Nat.not_le_of_gt (by decide : 16 < 17) hb
      · exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt hb (by decide : 16 < 19)) h19
      · exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt hb (by decide : 16 < 27)) h27
    all_goals decide
  simp [h1, h2, h]

theorem remapArg_ite (r : List (BitVec 64)) (a b c : Nat) :
    remapArg r 31 a b c =
      ((r.getD a 0#64).toNat, (r.getD b 0#64).toNat, (r.getD c 0#64).toNat) := by
  unfold remapArg opExtract opAnd opUmod opAppend opShl opUlt opGateAnd opGateOr
    opNot opCpop opReplicate opGetLsbD opBNot opIte
  simp

theorem u32At_take {bs : List UInt8} {n k : Nat} (hk : 4 * k + 4 ≤ n) :
    u32At (bs.take n) k = u32At bs k := by
  unfold u32At u32OfBytesLE
  have hget : ∀ d < 4, (bs.take n).getD (4 * k + d) 0 = bs.getD (4 * k + d) 0 := by
    intro d hd
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
      four_mul_add_lt hk hd, ↓reduceIte]
  have h0 := hget 0 (by decide); simp only [Nat.add_zero] at h0
  rw [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]

private theorem countAtoms_congr {bs1 bs2 : List UInt8} :
    ∀ nv, (∀ k < 2 * nv, u32At bs1 (8 + k) = u32At bs2 (8 + k)) →
      countAtoms bs1 nv = countAtoms bs2 nv
  | 0, _ => rfl
  | nv + 1, h => by
    unfold countAtoms
    rw [countAtoms_congr nv
        (fun k hk => h k (Nat.lt_trans hk (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self nv)
          (by decide)))),
      Nat.add_assoc 8 (2 * nv) 1,
      h (2 * nv + 1) (two_mul_add1_lt (Nat.lt_succ_self nv))]

theorem dce_validBVP1 {cfg : RwCfg} {s : RwState} {eRoot : BVLogicalExpr}
    {reach remap : List (BitVec 64)} {outRoot live : Nat} {outBs : List UInt8}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s)
    (hRootLt : outRoot < s.nn) (hRootGet : s.ndMap.get? outRoot = some (.bool eRoot))
    (hRootReach : reach.getD outRoot 0#64 ≠ 0#64)
    (hClosed : ReachClosed s reach 0)
    (hRemap : RemapInv reach remap s.nn live)
    (hLen : outBs.length = 4 * (8 + 2 * u32At cfg.inBs 2 + s.nc + 5 * live))
    (hHdr0 : u32At outBs 0 = bvMagic) (hHdr1 : u32At outBs 1 = bvVersion)
    (hHdr2 : u32At outBs 2 = u32At cfg.inBs 2) (hHdr3 : u32At outBs 3 = live)
    (hHdr4 : u32At outBs 4 = s.nc) (hHdr5 : u32At outBs 5 = (remap.getD outRoot 0#64).toNat)
    (hVars : ∀ k < 2 * u32At cfg.inBs 2, u32At outBs (8 + k) = u32At cfg.inBs (8 + k))
    (hNodes : ∀ i < s.nn, reach.getD i 0#64 ≠ 0#64 →
      let db := nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD i 0#64).toNat
      let op := ndW s.outNd (5 * i)
      let w := ndW s.outNd (5 * i + 1)
      let ra := remapArg remap op (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4))
      u32At outBs db = op ∧ u32At outBs (db + 1) = w ∧
      u32At outBs (db + 2) = ra.1 ∧ u32At outBs (db + 3) = ra.2.1 ∧ u32At outBs (db + 4) = ra.2.2) :
    ValidBVP1 outBs := by
  have hRootRemapLt : (remap.getD outRoot 0#64).toNat < live :=
    hRemap.ltLive outRoot hRootLt hRootReach
  have hLivePos : 0 < live := Nat.lt_of_le_of_lt (Nat.zero_le _) hRootRemapLt
  have hAtoms : countAtoms outBs (u32At outBs 2) ≠ 0 := by
    rw [hHdr2, countAtoms_congr _ hVars]; exact hCfg.inValid.atoms_ok
  have hRootBool :
      opEq ≤ u32At outBs (nodesOff (u32At outBs 2) (u32At outBs 4) + 5 * u32At outBs 5) := by
    rw [hHdr2, hHdr4, hHdr5, (hNodes outRoot hRootLt hRootReach).1]
    exact (outDag_bool_info hInv hRootLt hRootGet).1
  have hLenGe : 32 ≤ outBs.length := by
    rw [hLen]
    exact Nat.mul_le_mul_left 4
      (Nat.le_trans (Nat.le_add_right 8 _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  refine ⟨hLenGe, by rw [hLen]; exact Nat.mul_mod_right _ _, hHdr0, hHdr1,
    by rw [hHdr3]; exact hLivePos, by rw [hHdr3, hHdr5]; exact hRootRemapLt,
    by rw [hHdr2, hHdr3, hHdr4, hLen], hAtoms, ?_, hRootBool⟩
  intro t ht
  rw [hHdr3] at ht
  obtain ⟨i, hi, hri, hti⟩ := hRemap.surj t ht
  have hWf := hInv.nodeWf i hi
  have hCl := hClosed i (Nat.zero_le _) hi hri
  have hNi := hNodes i hi hri
  rw [hti] at hNi
  obtain ⟨hop_e, hw_e, ha_e, hb_e, hc_e⟩ := hNi
  rw [hHdr2, hHdr4]
  unfold validNodeAt; dsimp only
  rw [hop_e, hw_e, ha_e, hb_e, hc_e]
  have hop_lt := hWf.1
  have hChildEq : ∀ c < i, reach.getD c 0#64 ≠ 0#64 →
      (remap.getD c 0#64).toNat < t ∧
      u32At outBs (nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD c 0#64).toNat) =
        ndW s.outNd (5 * c) ∧
      u32At outBs (nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD c 0#64).toNat + 1) =
        ndW s.outNd (5 * c + 1) := by
    intro c hc hrc
    have hlt := hRemap.strictMono c i hc hi hrc hri
    rw [hti] at hlt
    have hNc := hNodes c (Nat.lt_trans hc hi) hrc
    exact ⟨hlt, hNc.1, hNc.2.1⟩
  have hnotge : ¬ (ndW s.outNd (5 * i) ≥ 32) := Nat.not_le_of_gt hop_lt
  simp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate, opAshr, opUlt,
    opGetLsbD, opBConst, opBNot, opGateOr, opEq, hnotge, ↓reduceIte]
  rcases op_lt32_cases hop_lt with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have ⟨h1, h2⟩ := hWf.2.1 h
    have hv := hVars (2 * ndW s.outNd (5 * i + 2) + 1) (two_mul_add1_lt h1)
    rw [h, remapArg_zero _ 0 _ _ _ (.inl rfl)]
    simp only [beq_self_eq_true, ↓reduceIte, Nat.not_le_of_gt h1, beq_iff_eq]
    rw [Nat.add_assoc 8 _ 1, hv, ← Nat.add_assoc 8 _ 1]; exact h2
  · have hc := hWf.2.2.1 h; rw [h, remapArg_zero _ 1 _ _ _ (.inr (.inl rfl))]
    simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    by_cases hpos : (ndW s.outNd (5 * i + 1) + 31) / 32 > 0
    · simp only [hpos, ↓reduceIte, decide_eq_true_eq]; exact hc hpos
    · simp only [hpos, ↓reduceIte]
  · have ⟨hb_lt, htb⟩ := hWf.2.2.2.1 h; obtain ⟨hlt, hopb, _⟩ := hChildEq _ hb_lt (hCl.1 h)
    rw [h, remapArg_extract]
    simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, Nat.not_le_of_gt hlt, hopb,
      show _ < 22 from htb, decide_true]
  · have ⟨ha_lt, hb_lt, hta, htb, hwa, hwb⟩ := hWf.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inl h); have hs := fun k (hk : k < 3) => op_skip_lt h.1 hk
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, hwb'⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inl h)]
    simp only [(hs 0 (by decide)).1, (hs 1 (by decide)).1, (hs 2 (by decide)).1, Bool.false_eq_true,
      h.2, ↓reduceIte, Nat.not_le_of_gt hlta, Nat.not_le_of_gt hltb, decide_false, Bool.or_self,
      hopa, hopb, hwa', hwb', show _ < 22 from hta, show _ < 22 from htb, hwa, hwb, and_self,
      decide_true]
  · have ⟨ha_lt, hta, hwa⟩ := hWf.2.2.2.2.2.1 h
    have hs := fun k (hk : k < 10) => op_skip_lt h.1 hk
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt (hCl.2.2.1 (.inl h))
    rw [remapArg_un _ _ _ _ _ (.inl h)]
    simp only [(hs 0 (by decide)).1, (hs 1 (by decide)).1, (hs 2 (by decide)).1,
      (hs 9 (by decide)).2, h.2, ↓reduceIte, Bool.false_eq_true, Nat.not_le_of_gt hlta, hopa,
      hwa', show _ < 22 from hta, hwa, and_self, decide_true]
  · have ⟨ha_lt, hb_lt, hta, htb, hsum⟩ := hWf.2.2.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inl h))
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, hwb'⟩ := hChildEq _ hb_lt hrb
    rw [h, remapArg_bin _ 17 _ _ _ (.inr (.inl rfl))]
    simp only [beq_iff_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Nat.not_le_of_gt hlta,
      Nat.not_le_of_gt hltb, decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hwa',
      hwb', show _ < 22 from hta, show _ < 22 from htb, hsum, and_self, decide_true]
  · have ⟨ha_lt, hta, hmul⟩ := hWf.2.2.2.2.2.2.2.1 h
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt (hCl.2.2.1 (.inr (.inl h)))
    rw [h, remapArg_un _ 18 _ _ _ (.inr (.inl rfl))]
    simp only [beq_iff_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Nat.not_le_of_gt hlta,
      hopa, hwa', show _ < 22 from hta, hmul, and_self, decide_true]
  · have ⟨ha_lt, hb_lt, hta, htb, hwa⟩ := hWf.2.2.2.2.2.2.2.2.1 h
    have h19 : 19 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 23 :=
      ⟨h.1, Nat.le_trans h.2 (by decide)⟩
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl h19)))
    have hs := fun k (hk : k < 19) => op_skip_lt h.1 hk
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, _⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inl h19)))]
    simp only [(hs 0 (by decide)).1, (hs 1 (by decide)).1, (hs 2 (by decide)).1,
      (hs 17 (by decide)).1, (hs 18 (by decide)).1, (hs 9 (by decide)).2, (hs 16 (by decide)).2,
      h.2, ↓reduceIte, Nat.not_le_of_gt hlta, Nat.not_le_of_gt hltb, decide_false, Bool.or_self,
      Bool.false_eq_true, hopa, hopb, hwa', show _ < 22 from hta, show _ < 22 from htb, hwa,
      and_self, decide_true]
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 h.1
    have ⟨ha_lt, hb_lt, hta, htb, hweq⟩ := hWf.2.2.2.2.2.2.2.2.2.2.1 h
    have h19 : 19 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 23 :=
      ⟨Nat.le_trans (by decide) h.1, h.2⟩
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl h19)))
    have hs := fun k (hk : k < 22) => op_skip_lt h.1 hk
    obtain ⟨hlta, hopa, hwa'⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, hwb'⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inl h19)))]
    simp only [(hs 0 (by decide)).1, (hs 1 (by decide)).1, (hs 2 (by decide)).1,
      (hs 17 (by decide)).1, (hs 18 (by decide)).1, (hs 9 (by decide)).2, (hs 16 (by decide)).2,
      (hs 21 (by decide)).2, hw1, ne_eq, not_true_eq_false, h.2, ↓reduceIte, Nat.not_le_of_gt hlta,
      Nat.not_le_of_gt hltb, decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hwa',
      hwb', show _ < 22 from hta, show _ < 22 from htb, hweq, and_self, decide_true]
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
    have ⟨ha_lt, hta⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.1 h
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt (hCl.2.2.1 (.inr (.inr (.inl h))))
    rw [h, remapArg_un _ 24 _ _ _ (.inr (.inr (.inl rfl)))]
    simp only [beq_iff_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, hw1, ne_eq, not_true_eq_false,
      ↓reduceIte, Nat.not_le_of_gt hlta, hopa, show _ < 22 from hta, decide_true]
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
    have ha2 := hWf.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    rw [h, remapArg_zero _ 25 _ _ _ (.inr (.inr rfl))]
    simp only [beq_iff_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, hw1, ne_eq, not_true_eq_false,
      ↓reduceIte, ha2, decide_true]
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
    have ⟨ha_lt, hta⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt (hCl.2.2.1 (.inr (.inr (.inr h))))
    rw [h, remapArg_un _ 26 _ _ _ (.inr (.inr (.inr rfl)))]
    simp only [beq_iff_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, hw1, ne_eq, not_true_eq_false,
      ↓reduceIte, Nat.not_le_of_gt hlta, hopa, show 22 ≤ _ from hta, decide_true]
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (Nat.le_trans (by decide : opEq ≤ 27) h.1)
    have ⟨ha_lt, hb_lt, hta, htb⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inr h)))
    have hs := fun k (hk : k < 27) => op_skip_lt h.1 hk
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, _⟩ := hChildEq _ hb_lt hrb
    rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inr h)))]
    simp only [(hs 0 (by decide)).1, (hs 1 (by decide)).1, (hs 2 (by decide)).1,
      (hs 17 (by decide)).1, (hs 18 (by decide)).1, (hs 24 (by decide)).1, (hs 25 (by decide)).1,
      (hs 26 (by decide)).1, (hs 9 (by decide)).2, (hs 16 (by decide)).2, (hs 21 (by decide)).2,
      (hs 23 (by decide)).2, hw1, ne_eq, not_true_eq_false, h.2, ↓reduceIte, Nat.not_le_of_gt hlta,
      Nat.not_le_of_gt hltb, decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb,
      show 22 ≤ _ from hta, show 22 ≤ _ from htb, and_self, decide_true]
  · have hw1 := hWf.2.2.2.2.2.2.2.2.2.1 (by rw [h]; decide)
    have ⟨ha_lt, hb_lt, hc_lt, hta, htb, htc⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h
    have ⟨hra, hrb, hrc⟩ := hCl.2.2.2 h
    obtain ⟨hlta, hopa, _⟩ := hChildEq _ ha_lt hra
    obtain ⟨hltb, hopb, _⟩ := hChildEq _ hb_lt hrb
    obtain ⟨hltc, hopc, _⟩ := hChildEq _ hc_lt hrc
    rw [h, remapArg_ite]
    simp only [beq_iff_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, hw1, ne_eq, not_true_eq_false,
      ↓reduceIte, Nat.not_le_of_gt hlta, Nat.not_le_of_gt hltb, Nat.not_le_of_gt hltc,
      decide_false, Bool.or_self, Bool.false_eq_true, hopa, hopb, hopc, show 22 ≤ _ from hta,
      show 22 ≤ _ from htb, show 22 ≤ _ from htc, and_self, decide_true]

/-- Strong induction showing every reachable DAG node decodes identically after DCE remapping. -/
theorem dce_parse_equiv {cfg : RwCfg} {s : RwState}
    {reach remap : List (BitVec 64)} {live : Nat} {outBs : List UInt8}
    {outVars : BinTree VarEntry} {outCw : BinTree Nat} {outNodes : BinTree ProgNode}
    {outProg : BVLogicalExpr}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s)
    (hClosed : ReachClosed s reach 0)
    (hRemap : RemapInv reach remap s.nn live)
    (hParsed : ParsedBVP1 outBs outVars outCw outNodes outProg)
    (hHdr2 : u32At outBs 2 = u32At cfg.inBs 2) (hHdr3 : u32At outBs 3 = live)
    (hHdr4 : u32At outBs 4 = s.nc)
    (hVars : ∀ k < 2 * u32At cfg.inBs 2, u32At outBs (8 + k) = u32At cfg.inBs (8 + k))
    (hCws : ∀ k < s.nc,
      u32At outBs (cwordsOff (u32At cfg.inBs 2) + k) = (s.outCw.getD k 0#32).toNat)
    (hNodes : ∀ i < s.nn, reach.getD i 0#64 ≠ 0#64 →
      let db := nodesOff (u32At cfg.inBs 2) s.nc + 5 * (remap.getD i 0#64).toNat
      let op := ndW s.outNd (5 * i)
      let w := ndW s.outNd (5 * i + 1)
      let ra := remapArg remap op (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4))
      u32At outBs db = op ∧ u32At outBs (db + 1) = w ∧
      u32At outBs (db + 2) = ra.1 ∧ u32At outBs (db + 3) = ra.2.1 ∧ u32At outBs (db + 4) = ra.2.2) :
    ∀ i < s.nn, reach.getD i 0#64 ≠ 0#64 →
      outNodes.get? (remap.getD i 0#64).toNat = s.ndMap.get? i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hri
    have ht_lt : (remap.getD i 0#64).toNat < u32At outBs 3 := by
      rw [hHdr3]; exact hRemap.ltLive i hi hri
    obtain ⟨ndOut, hndOut, hdecOut, _, _⟩ := hParsed.nodes_step _ ht_lt
    obtain ⟨ndS, hndS, hdecS, _, _⟩ := hInv.nodeDec i hi
    have hWf := hInv.nodeWf i hi
    have hCl := hClosed i (Nat.zero_le _) hi hri
    have ⟨hop_e, hw_e, ha_e, hb_e, hc_e⟩ := hNodes i hi hri
    rw [hHdr2, hHdr4, hop_e, hw_e, ha_e, hb_e, hc_e] at hdecOut
    rw [hndOut, hndS, ← hdecOut, ← hdecS]
    have hop_lt := hWf.1
    have hC : ∀ c < i, reach.getD c 0#64 ≠ 0#64 →
        outNodes.get? (remap.getD c 0#64).toNat = s.ndMap.get? c := fun c hc hrc =>
      ih c hc (Nat.lt_trans hc hi) hrc
    rcases op_lt32_cases hop_lt with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have ⟨ha_lt, _⟩ := hWf.2.1 h
      rw [h, remapArg_zero _ 0 _ _ _ (.inl rfl), decodeNode_var, decodeNode_var]
      have hv1 := hParsed.vars_get (ndW s.outNd (5 * i + 2)) (by rw [hHdr2]; exact ha_lt)
      have hv2 := hCfg.varsGet (ndW s.outNd (5 * i + 2)) ha_lt
      rw [Nat.add_assoc 8 _ 1,
        hVars (2 * ndW s.outNd (5 * i + 2)) (Nat.mul_lt_mul_of_pos_left ha_lt (by decide)),
        hVars (2 * ndW s.outNd (5 * i + 2) + 1) (two_mul_add1_lt ha_lt),
        ← Nat.add_assoc 8 _ 1] at hv1
      rw [hv1, hv2]
    · have hcw := hWf.2.2.1 h
      rw [h, remapArg_zero _ 1 _ _ _ (.inr (.inl rfl)), decodeNode_const, decodeNode_const]
      have hcg : readConstNatAux outCw (ndW s.outNd (5 * i + 2))
            ((ndW s.outNd (5 * i + 1) + 31) / 32) 0 =
          readConstNatAux s.cwMap (ndW s.outNd (5 * i + 2))
            ((ndW s.outNd (5 * i + 1) + 31) / 32) 0 := by
        apply readConstNatAux_congr; intro k hk
        have ⟨ha_le, hsub_le⟩ := hcw (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
        have hsum_le : ndW s.outNd (5 * i + 2) + (ndW s.outNd (5 * i + 1) + 31) / 32 ≤ s.nc := by
          rw [← Nat.add_sub_cancel' ha_le]; exact Nat.add_le_add_left hsub_le _
        have hak_lt : ndW s.outNd (5 * i + 2) + k < s.nc :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hsum_le
        rw [hParsed.cwords_get (ndW s.outNd (5 * i + 2) + k) (by rw [hHdr4]; exact hak_lt),
          hHdr2, hCws _ hak_lt, hInv.cwGet _ hak_lt]
      rw [hcg]
    · have ⟨hb_lt, _⟩ := hWf.2.2.2.1 h
      rw [h, remapArg_extract, decodeNode_extract, decodeNode_extract, hC _ hb_lt (hCl.1 h)]
    · have ⟨ha, hb, _⟩ := hWf.2.2.2.2.1 h
      have ⟨ra, rb⟩ := hCl.2.1 (.inl h)
      rw [remapArg_bin _ _ _ _ _ (.inl h), decodeNode_bvBin _ _ _ h.1 h.2,
        decodeNode_bvBin _ _ _ h.1 h.2]
      unfold mkBvBin; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha_lt, _⟩ := hWf.2.2.2.2.2.1 h
      rw [remapArg_un _ _ _ _ _ (.inl h), decodeNode_bvUn _ _ _ h.1 h.2,
        decodeNode_bvUn _ _ _ h.1 h.2]
      unfold mkBvUn; rw [hC _ ha_lt (hCl.2.2.1 (.inl h))]
    · have ⟨ha_lt, hb_lt, _⟩ := hWf.2.2.2.2.2.2.1 h
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inl h))
      rw [h, remapArg_bin _ 17 _ _ _ (.inr (.inl rfl)), decodeNode_append, decodeNode_append,
        hC _ ha_lt hra, hC _ hb_lt hrb]
    · have ⟨ha_lt, _⟩ := hWf.2.2.2.2.2.2.2.1 h
      rw [h, remapArg_un _ 18 _ _ _ (.inr (.inl rfl)), decodeNode_replicate, decodeNode_replicate,
        hC _ ha_lt (hCl.2.2.1 (.inr (.inl h)))]
    · have ⟨ha_lt, hb_lt, _⟩ := hWf.2.2.2.2.2.2.2.2.1 h
      have h19_23 : 19 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 23 :=
        ⟨h.1, Nat.le_trans h.2 (by decide)⟩
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl h19_23)))
      rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inl h19_23))),
        decodeNode_shift _ _ _ h.1 h.2, decodeNode_shift _ _ _ h.1 h.2,
        hC _ ha_lt hra, hC _ hb_lt hrb]
    · have ⟨ha_lt, hb_lt, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.1 h
      have h19_23 : 19 ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i) ≤ 23 :=
        ⟨Nat.le_trans (by decide) h.1, h.2⟩
      have ⟨hra, hrb⟩ := hCl.2.1 (.inr (.inr (.inl h19_23)))
      rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inl h19_23))),
        decodeNode_predBin _ _ _ h.1 h.2, decodeNode_predBin _ _ _ h.1 h.2]
      unfold mkPredBin; rw [hC _ ha_lt hra, hC _ hb_lt hrb]
    · have ⟨ha_lt, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.1 h
      rw [h, remapArg_un _ 24 _ _ _ (.inr (.inr (.inl rfl))), decodeNode_getLsbD,
        decodeNode_getLsbD, hC _ ha_lt (hCl.2.2.1 (.inr (.inr (.inl h))))]
    · rw [h, remapArg_zero _ 25 _ _ _ (.inr (.inr rfl)), decodeNode_bconst, decodeNode_bconst]
    · have ⟨ha_lt, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
      rw [h, remapArg_un _ 26 _ _ _ (.inr (.inr (.inr rfl))), decodeNode_bnot, decodeNode_bnot,
        hC _ ha_lt (hCl.2.2.1 (.inr (.inr (.inr h))))]
    · have ⟨ha, hb, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
      have ⟨ra, rb⟩ := hCl.2.1 (.inr (.inr (.inr h)))
      rw [remapArg_bin _ _ _ _ _ (.inr (.inr (.inr h))),
        decodeNode_gate _ _ _ h.1 h.2, decodeNode_gate _ _ _ h.1 h.2]
      unfold mkGateNode; rw [hC _ ha ra, hC _ hb rb]
    · have ⟨ha_lt, hb_lt, hc_lt, _⟩ := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h
      have ⟨hra, hrb, hrc⟩ := hCl.2.2.2 h
      rw [h, remapArg_ite, decodeNode_ite, decodeNode_ite,
        hC _ ha_lt hra, hC _ hb_lt hrb, hC _ hc_lt hrc]

theorem reachClosed_mono {s : RwState} {reach reach' : List (BitVec 64)} {lo : Nat}
    (hCl : ReachClosed s reach lo)
    (hMono : ∀ k, reach.getD k 0#64 ≠ 0#64 → reach'.getD k 0#64 ≠ 0#64)
    (hAgree : ∀ k, lo ≤ k → k < s.nn → reach'.getD k 0#64 = reach.getD k 0#64) :
    ReachClosed s reach' lo := fun j hlo hj hr' => by
  rw [hAgree j hlo hj] at hr'
  have ⟨h1, h2, h3, h4⟩ := hCl j hlo hj hr'
  exact ⟨fun h => hMono _ (h1 h),
    fun h => ⟨hMono _ (h2 h).1, hMono _ (h2 h).2⟩,
    fun h => hMono _ (h3 h),
    fun h => ⟨hMono _ (h4 h).1, hMono _ (h4 h).2.1, hMono _ (h4 h).2.2⟩⟩

end

end LeanQbe.T.Examples.Bitblast.Rewrite
