/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# Derivation Loop Helpers (`Vibesat.Proofs.XorGaussWasm.DerivLoops`)

Pure BitVec/bytes helpers, `SearchPrepMem` mark/values adapters, congruence lemmas for
`DerivStepSound`/`XorRowPoolInv`, and WP lemmas for the inner mark-toggling and
mark-zero-checking loops of `vg_check_deriv_steps`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 0. Pure `Nat`, `BitVec`, & Separation-Logic Micro-Helpers -/

private theorem lt_pow64_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem le_pow64_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (lt_pow64_of_lt32 h)

private theorem le_of_off_mul4 {off n len : Nat} (h : off + 4 * n ≤ len) : n ≤ len :=
  Nat.le_trans (Nat.le_mul_of_pos_left n (by decide : 0 < 4))
    (Nat.le_trans (Nat.le_add_left (4 * n) off) h)

private theorem add_k_lt_of_add4_le {a b k : Nat} (h : a + 4 ≤ b) (hk : k < 4) : a + k < b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) h

private theorem mul4_step_le {a b j n : Nat} (hj : j < n) (h : a + 4 * n ≤ b) :
    a + 4 * j + 4 ≤ b :=
  Nat.le_trans
    (by rw [Nat.add_assoc, ← Nat.mul_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hj) a)
    h

private theorem mul4_le_of_le {a j n : Nat} (h : j ≤ n) : a + 4 * j ≤ a + 4 * n :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) a

private theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_mul4_ofNat (n : Nat) :
    BitVec.ofNat 64 n * 4#64 = BitVec.ofNat 64 (4 * n) := by
  rw [BitVec.mul_comm, ← BitVec.ofNat_mul]

private theorem bv32_setWidth64_eq_ofNat (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by
    rw [FC.bv32_setWidth64_toNat, bv64_ofNat_toNat (lt_pow64_of_lt32 x.isLt)])

private theorem bv32_ofNat_setWidth64 {t : Nat} (ht : t < 2 ^ 32) :
    (BitVec.ofNat 32 t).setWidth 64 = BitVec.ofNat 64 t :=
  BitVec.eq_of_toNat_eq (by
    rw [FC.bv32_setWidth64_toNat, bv32_ofNat_toNat ht, bv64_ofNat_toNat (lt_pow64_of_lt32 ht)])

private theorem bv32_add1_eq_ofNat (x : BitVec 32) :
    x + 1#32 = BitVec.ofNat 32 (x.toNat + 1) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat]; rfl

private theorem bv32_zext64_add1_trunc32 (x : BitVec 32) :
    (x.setWidth 64 + 1#64).setWidth 32 = BitVec.ofNat 32 (x.toNat + 1) := by
  rw [bv32_setWidth64_eq_ofNat, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,
    bv64_ofNat_toNat (Nat.lt_trans (Nat.add_lt_add_right x.isLt 1) (by decide)),
    BitVec.toNat_ofNat]

private theorem nat_lt_of_bv32_ult_true {t : Nat} {k : BitVec 32} (ht : t < 2 ^ 32)
    (h : (BitVec.ofNat 32 t).ult k = true) : t < k.toNat := by
  rw [BitVec.ult, decide_eq_true_eq, bv32_ofNat_toNat ht] at h; exact h

private theorem nat_le_of_bv32_ult_false {t : Nat} {k : BitVec 32} (ht : t < 2 ^ 32)
    (h : (BitVec.ofNat 32 t).ult k = false) : k.toNat ≤ t := by
  rw [BitVec.ult, decide_eq_false_iff_not, bv32_ofNat_toNat ht] at h
  exact Nat.le_of_not_lt h

private theorem nat_lt_of_bv64_ult_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true) : a < b := by
  rw [BitVec.ult, decide_eq_true_eq, bv64_ofNat_toNat ha, bv64_ofNat_toNat hb] at h; exact h

private theorem nat_le_of_bv64_ult_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false) : b ≤ a := by
  rw [BitVec.ult, decide_eq_false_iff_not, bv64_ofNat_toNat ha, bv64_ofNat_toNat hb] at h
  exact Nat.le_of_not_lt h

private theorem nat_lt_of_bv64_ule_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) = false) : a < b := by
  rw [BitVec.ule, decide_eq_false_iff_not, bv64_ofNat_toNat ha, bv64_ofNat_toNat hb] at h
  exact Nat.lt_of_not_le h

private theorem bv8_eq_zero_of_zext32_bne_false {b : BitVec 8}
    (h : (b.setWidth 32 != ((0#32).setWidth 8).setWidth 32) = false) : b = 0#8 := by
  have heq : b.setWidth 32 = 0#32 := bne_eq_false_iff_eq.mp h
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))] at ht
  exact ht

private theorem sep_pair_merge (A B C D R : Mem 64 → Prop) :
    ((A ⋆ B) ⋆ (C ⋆ D) ⋆ R) = ((A ⋆ C) ⋆ ((B ⋆ D) ⋆ R)) := by
  rw [sep_assoc (A ⋆ B), sep_assoc A B, sep_assoc C D, sep_comm_l B C, ← sep_assoc A C,
    ← sep_assoc B D]

private theorem sep_mid_front (P W R : Mem 64 → Prop) : (P ⋆ W ⋆ R) = (W ⋆ (P ⋆ R)) := by
  rw [sep_assoc P W R, sep_comm_l P W R]

/-! ## 1. Pure BitVec, Bytes, & Decoder Helpers -/

public theorem bv64_align_up_pow2 {n k : Nat} (_hk : 1 ≤ k)
    (_hfit : n + (2 ^ k - 1) < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 (2 ^ k - 1)) &&&
        ~~~BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 ((n + (2 ^ k - 1)) / 2 ^ k * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.ofNat_add, FC.Wnf.toNat_and_not_two_pow_sub_one, bv64_ofNat_toNat _hfit]
  have hle : (n + (2 ^ k - 1)) / 2 ^ k * 2 ^ k ≤ n + (2 ^ k - 1) := Nat.div_mul_le_self _ _
  rw [bv64_ofNat_toNat (Nat.lt_of_le_of_lt hle _hfit)]
  have hdiv := Nat.div_add_mod (n + (2 ^ k - 1)) (2 ^ k)
  rw [Nat.mul_comm] at hdiv
  exact (Nat.eq_sub_of_add_eq hdiv).symm

public theorem bv64_sub_shr2_eq {memBase memBytes : BitVec 64} {off : Nat}
    (hoff : off ≤ memBytes.toNat) :
    ((memBase + memBytes) - (memBase + BitVec.ofNat 64 off)) >>>
        ((2#32).signExtend 64) =
      BitVec.ofNat 64 ((memBytes.toNat - off) / 4) := by
  rw [← BitVec.sub_sub, BitVec.add_comm memBase memBytes, BitVec.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  have hoff64 : off < 2 ^ 64 := Nat.lt_of_le_of_lt hoff memBytes.isLt
  have hsub : (memBytes - BitVec.ofNat 64 off).toNat = memBytes.toNat - off := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bv64_ofNat_toNat hoff64]; exact hoff)),
      bv64_ofNat_toNat hoff64]
  have hdiv_lt : (memBytes.toNat - off) / 4 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)) memBytes.isLt
  rw [BitVec.ushiftRight_eq', show ((2#32).signExtend 64 : BitVec 64).toNat = 2 from rfl,
    BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow, bv64_ofNat_toNat hdiv_lt]

private theorem u32_cell_eq_bytes (a : BitVec 64) (bs : List UInt8) (off : Nat)
    (hoff : off + 4 ≤ bs.length) :
    cell (t := i32) a (rdU32At bs off) = bytes a ((bs.drop off).take 4) := by
  have hlen : ((bs.drop off).take 4).length = 4 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff)
  rw [← int_ofBytes_take4_drop_eq_rdU32At hoff, cell_i32_eq_bytes,
    toBytes_ofInt_ofBytes 32 4 rfl hlen]

private def u32Slice (wmem : List UInt8) (off : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => rdU32At wmem off :: u32Slice wmem (off + 4) n

private theorem u32Slice_length (wmem : List UInt8) (off n : Nat) :
    (u32Slice wmem off n).length = n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (off + 4))

private theorem u32Slice_getElem? (wmem : List UInt8) (off n j : Nat) (hj : j < n) :
    (u32Slice wmem off n)[j]? = some (rdU32At wmem (off + 4 * j)) := by
  induction n generalizing off j with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    cases j with
    | zero => rw [Nat.mul_zero, Nat.add_zero]; rfl
    | succ j =>
      rw [u32Slice, List.getElem?_cons_succ, ih (off + 4) j (Nat.lt_of_succ_lt_succ hj),
        Nat.mul_succ, Nat.add_comm (4 * j) 4, ← Nat.add_assoc]

private theorem bytes_eq_array_i32_slice (a : BitVec 64) (wmem : List UInt8)
    (off cnt : Nat) (hoff : off + 4 * cnt ≤ wmem.length) (hlen : wmem.length ≤ 2 ^ 64) :
    bytes a ((wmem.drop off).take (4 * cnt)) = array (t := i32) a (u32Slice wmem off cnt) := by
  induction cnt generalizing a off with
  | zero =>
    rw [Nat.mul_zero, List.take_zero, u32Slice, array_nil]
    exact (eq_nil_At a).symm
  | succ n ih =>
    have h4 : 4 + 4 * n = 4 * (n + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    have hoff4 : off + 4 ≤ wmem.length :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 4 (4 * n)) off) (h4 ▸ hoff)
    have hoffN : (off + 4) + 4 * n ≤ wmem.length := by rw [Nat.add_assoc, h4]; exact hoff
    have hsp : ((wmem.drop off).take (4 * (n + 1))) =
        ((wmem.drop off).take 4) ++ ((wmem.drop (off + 4)).take (4 * n)) := by
      rw [← h4, List.take_add, List.drop_drop]
    have hl1 : ((wmem.drop off).take 4).length = 4 :=
      List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff4)
    have hl2 : ((wmem.drop (off + 4)).take (4 * n)).length = 4 * n :=
      List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoffN)
    have hfit : ((wmem.drop off).take 4).length + ((wmem.drop (off + 4)).take (4 * n)).length ≤
        2 ^ 64 := by
      rw [hl1, hl2, h4]
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ off) hoff) hlen
    have hcat : bytes a (((wmem.drop off).take 4) ++ ((wmem.drop (off + 4)).take (4 * n))) =
        (bytes a ((wmem.drop off).take 4) ⋆
          bytes (a + BitVec.ofNat 64 4) ((wmem.drop (off + 4)).take (4 * n))) := by
      change Eq ((((wmem.drop off).take 4) ++ ((wmem.drop (off + 4)).take (4 * n))).At a) = _
      rw [eq_append_At a _ _ hfit, hl1]; rfl
    rw [hsp, hcat, ← u32_cell_eq_bytes a wmem off hoff4,
      ih (a + BitVec.ofNat 64 4) (off + 4) hoffN]
    rfl

/-! ## 2. `SearchPrepMem` Array Adapters & Congruence Lemmas -/

public def DerivMarkValsRestMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.filter (· ∉ [.mark, .values])) vs ⋆ swpSchedRegion h

private theorem arrSet_set_mark_ne {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {mrk : List (BitVec 8)} (hnot : .mark ∉ as) :
    ArrSet h as (vs.set .mark mrk) = ArrSet h as vs := by
  induction as with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ .mark := fun he => hnot (he ▸ List.mem_cons_self)
    have hx : arrAtom h x (vs.set .mark mrk) = arrAtom h x vs := by
      cases x <;> first | exact absurd rfl hne | rfl
    simp only [ArrSet, List.map_cons, ArrSet.sepL, hx]
    exact congrArg (arrAtom h x vs ⋆ ·) (ih fun hm => hnot (List.mem_cons_of_mem x hm))

private theorem arrSet_erase {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) :
    ArrSet h as vs = (arrAtom h a vs ⋆ ArrSet h (as.erase a) vs) := by
  induction as with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    by_cases hx : x = a
    · subst hx; simp only [ArrSet, List.map_cons, ArrSet.sepL, List.erase_cons_head]
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hx)
      rw [List.erase_cons, beq_false_of_ne hx]
      change (arrAtom h x vs ⋆ ArrSet h xs vs) =
        (arrAtom h a vs ⋆ (arrAtom h x vs ⋆ ArrSet h (xs.erase a) vs))
      rw [ih ha', sep_comm_l]

private theorem searchPrepMem_set_mark_carve (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) (mrk : List (BitVec 8)) :
    SearchPrepMem hp h ext (vs.set .mark mrk) =
      (array (t := i8) h.mark mrk ⋆
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.erase .mark) vs ⋆ swpSchedRegion h)) := by
  rw [searchPrepMem_carve_mark, arrSet_set_mark_ne (by decide)]; rfl

public theorem searchPrepMem_carve_mark_vals (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) (mrk : List (BitVec 8)) :
    SearchPrepMem hp h ext (vs.set .mark mrk) =
      (array (t := i8) h.mark mrk ⋆ array (t := i8) h.values vs.values ⋆
        DerivMarkValsRestMem hp h ext vs) := by
  rw [searchPrepMem_set_mark_carve, arrSet_erase (a := .values) (by decide),
    show (preprocessArrs.erase .mark).erase .values =
        preprocessArrs.filter (· ∉ [.mark, .values]) by decide]
  unfold DerivMarkValsRestMem
  change (array (t := i8) h.mark mrk ⋆
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      (array (t := i8) h.values vs.values ⋆
        ArrSet h (preprocessArrs.filter (· ∉ [.mark, .values])) vs) ⋆ swpSchedRegion h)) = _
  rw [sep_comm_l (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext), sep_assoc, ← sep_assoc]

private theorem wp_load_mark {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {mrk : List (BitVec 8)} {addr : BitVec 64} {i : Nat} {W R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i8 → Expr Val Cont rs}
    (haddr : addr = h.mark + BitVec.ofNat 64 i) (hi : i < mrk.length)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrk) ⋆ W ⋆ R) m)
    (hk : wp Γ Q X (k (mrk[i]'hi)) m) :
    wp Γ Q X (.load i8 (.var addr) k) m := by
  rw [sep_assoc, searchPrepMem_set_mark_carve, sep_assoc] at hm
  exact wp_load_array (t := i8) (by decide)
    (by change addr = h.mark + BitVec.ofNat 64 (1 * i); rw [Nat.one_mul]; exact haddr) hi hm hk

private theorem wp_store_mark {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {mrk : List (BitVec 8)} {v : BitVec 8} {addr : BitVec 64} {i : Nat}
    {W R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (haddr : addr = h.mark + BitVec.ofNat 64 i) (hi : i < mrk.length)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrk) ⋆ W ⋆ R) m)
    (hk : ∀ m', (SearchPrepMem hp h ext (vs.set .mark (mrk.set i v)) ⋆ W ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) (.var v) (.var addr) k) m := by
  rw [sep_assoc, searchPrepMem_set_mark_carve, sep_assoc] at hm
  refine wp_store_array (t := i8) (by decide)
    (by change addr = h.mark + BitVec.ofNat 64 (1 * i); rw [Nat.one_mul]; exact haddr) hi hm
    fun m' hm' => hk m' ?_
  rw [← sep_assoc, ← searchPrepMem_set_mark_carve, ← sep_assoc] at hm'; exact hm'

private theorem wp_load_wasm_u32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase addr : BitVec 64} {wmem : List UInt8}
    {off : Nat} {k : Val i32 → Expr Val Cont rs} {m : Mem 64}
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ wmem.length) (hfit : wmem.length ≤ 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At wmem off)) m) :
    wp Γ Q X (.load i32 (.var addr) k) m := by
  rw [sep_mid_front, wasmMemBytes, FC.bytes_slice memBase wmem off 4 hoff hfit,
    ← u32_cell_eq_bytes _ wmem off hoff, sep_assoc] at hm
  exact wp_load_cell (t := i32) (a := .var addr) (by decide) (haddr.symm ▸ hm) hk

private theorem wp_store_wasm_u32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase addr : BitVec 64} {wmem : List UInt8}
    {off : Nat} {v : BitVec 32} {k : Expr Val Cont rs} {m : Mem 64}
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ wmem.length) (hfit : wmem.length ≤ 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : ∀ m', (P ⋆ wasmMemBytes memBase (wrU32Bytes wmem off v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) (.var v) (.var addr) k) m := by
  rw [sep_mid_front, wasmMemBytes, FC.bytes_slice memBase wmem off 4 hoff hfit,
    ← u32_cell_eq_bytes _ wmem off hoff, sep_assoc] at hm
  refine wp_store_cell (t := i32) (a := .var addr) (v := .var v) (by decide)
    (haddr.symm ▸ hm) fun m' hm' => hk m' ?_
  dsimp only [Arg.val] at hm'
  rw [haddr, cell_i32_eq_bytes, ← sep_assoc,
    ← FC.bytes_slice_replace memBase wmem (Int.toBytes 4 v.toInt) off 4 hoff
      (Int.toBytes_length 4 v.toInt) hfit,
    take_toBytes4_drop_eq_wrU32Bytes] at hm'
  rw [sep_mid_front]; exact hm'

public theorem vg_clear_marks_deriv_step {Γ : Env}
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tcnt : Nat}
    {mrkCur : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen : wmem.length = wmem0.length)
    (hpres0 : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (hwlt : wmem.length < 2 ^ 32)
    (htq : tqOff + 4 * tcnt ≤ wmem.length)
    (hmrkLen : mrkCur.length = h.max_vars.toNat)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hPost : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
        (.var h.mark, .var (memBase + BitVec.ofNat 64 tqOff),
          .var (BitVec.ofNat 64 tcnt), ())
        fun (_ : Tup Val []) => .ret (.imm 0#32, ())) m := by
  have hcm := hx.bounds.dense.cur_vars_le
  have hmv_lt62 : h.max_vars.toNat < 2 ^ 62 :=
    Nat.lt_trans hx.bounds.dense.max_vars_lt (by decide)
  have hmrk0 := hx.inv.marks_clear.1
  have hmrk_len0 : vs.mark.length = h.max_vars.toNat := hx.lens .mark preprocessArrs_has_mark
  have hw64 : wmem.length ≤ 2 ^ 64 := le_pow64_of_lt32 hwlt
  have hw1 : wasmMemBytes memBase wmem =
      (array (t := i32) (memBase + BitVec.ofNat 64 tqOff) (u32Slice wmem tqOff tcnt) ⋆
        (bytes memBase (wmem.take tqOff) ⋆
          bytes (memBase + BitVec.ofNat 64 (tqOff + 4 * tcnt))
            (wmem.drop (tqOff + 4 * tcnt)))) := by
    unfold wasmMemBytes
    rw [FC.bytes_slice memBase wmem tqOff (4 * tcnt) htq hw64,
      bytes_eq_array_i32_slice _ wmem tqOff tcnt htq hw64]
  have hmFocus : (array (t := i8) h.mark mrkCur ⋆
      array (t := i32) (memBase + BitVec.ofNat 64 tqOff) (u32Slice wmem tqOff tcnt) ⋆
      (((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.erase .mark) vs ⋆ swpSchedRegion h) ⋆
        (bytes memBase (wmem.take tqOff) ⋆
          bytes (memBase + BitVec.ofNat 64 (tqOff + 4 * tcnt))
            (wmem.drop (tqOff + 4 * tcnt)))) ⋆ R)) m := by
    rw [searchPrepMem_set_mark_carve, hw1, sep_pair_merge] at hm; exact hm
  have htcnt_lt32 : tcnt < 2 ^ 32 := Nat.lt_of_le_of_lt (le_of_off_mul4 htq) hwlt
  have htcnt64 : (BitVec.ofNat 64 tcnt).toNat = tcnt :=
    bv64_ofNat_toNat (lt_pow64_of_lt32 htcnt_lt32)
  refine wp_call_of_spec _ _ (hClr (h.mark, memBase + BitVec.ofNat 64 tqOff,
    BitVec.ofNat 64 tcnt, ()) m _ X ?_)
  refine ⟨mrkCur, u32Slice wmem tqOff tcnt, _, ?_, ?_, ?_, ?_, hmFocus, ?_⟩
  · rw [htcnt64, u32Slice_length]; exact Nat.le_refl _
  · rw [u32Slice_length]; exact Nat.lt_trans htcnt_lt32 (by decide)
  · rw [hmrkLen]; exact hmv_lt62
  · intro j hj
    rw [htcnt64] at hj
    rw [u32Slice_getElem? wmem tqOff tcnt j hj, Option.getD_some, hmrkLen]
    exact Nat.lt_of_lt_of_le (htqLt j hj) hcm
  · intro mrk' m' hlen' hclr hpres hm'
    have hmrkEq : mrk' = vs.mark := by
      apply List.ext_getElem (by rw [hlen', hmrkLen, hmrk_len0])
      intro v hv1 hv2
      have hv1' : v < h.max_vars.toNat := hmrkLen ▸ hlen' ▸ hv1
      have hvm : v < mrkCur.length := hmrkLen.symm ▸ hv1'
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hv1, ← List.getElem?_eq_getElem hv2]
      by_cases hcv : v < h.cur_vars.toNat
      · have hc2 : vs.mark[v]? = some 0#8 := by
          have h0 := hmrk0 v (Nat.lt_of_lt_of_le hcv hcm)
          rw [List.getElem?_eq_getElem hv2, Option.getD_some] at h0
          rw [List.getElem?_eq_getElem hv2, h0]
        rw [hc2]
        by_cases hin : ∃ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat = v
        · obtain ⟨j, hj, hjv⟩ := hin
          have hc1 := hclr j (htcnt64.symm ▸ hj)
          rw [u32Slice_getElem? wmem tqOff tcnt j hj, Option.getD_some, hjv] at hc1
          exact hc1
        · have hp1 := hpres v hvm fun j hj => by
            rw [htcnt64] at hj
            rw [u32Slice_getElem? wmem tqOff tcnt j hj, Option.getD_some]
            exact fun heq => hin ⟨j, hj, heq⟩
          have hz1 := hmrkZeroOut v hcv fun j hj heq => hin ⟨j, hj, heq⟩
          rw [List.getElem?_eq_getElem hvm, Option.getD_some] at hz1
          rw [hp1, List.getElem?_eq_getElem hvm, hz1]
      · have hge : h.cur_vars.toNat ≤ v := Nat.le_of_not_lt hcv
        have hp1 := hpres v hvm fun j hj => by
          rw [htcnt64] at hj
          rw [u32Slice_getElem? wmem tqOff tcnt j hj, Option.getD_some]
          exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (htqLt j hj) hge)
        exact hp1.trans (hmrkTail v hge hv1')
    subst hmrkEq
    have hmBack : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m' := by
      rw [searchPrepMem_carve_mark, hw1, sep_pair_merge]; exact hm'
    exact head_wp_ret rfl (hPost wmem m' hwlen hpres0 hmBack)

public theorem derivStepSound_congr {w1 w2 : List UInt8}
    {outEnd mv nb st sc : Nat} {F_cur : List (List Nat)}
    (hs : DerivStepSound w1 outEnd mv nb st sc F_cur)
    (heq : ∀ i < outEnd, w2[i]? = w1[i]?) :
    DerivStepSound w2 outEnd mv nb st sc F_cur := by
  obtain ⟨hrid, hns, hok, hrhs, hbd, hpw, hlt, hsnd⟩ := hs
  obtain ⟨hns_eq, hok_eq, hrhs_eq, hovs_eq⟩ := derivStep_congr heq hbd
  have hsc4 : sc + 4 ≤ outEnd :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 12) sc)
      (Nat.le_trans (Nat.le_add_right _ _) hbd)
  have hrid_eq : rdU32At w2 sc = rdU32At w1 sc := rdU32At_eq_of_lt heq hsc4
  exact ⟨hrid_eq ▸ hrid, hns_eq ▸ hns, hok_eq ▸ hok, hrhs_eq ▸ hrhs,
    by rw [hns_eq, hok_eq]; exact hbd, hovs_eq ▸ hpw, hovs_eq ▸ hlt,
    by rw [hovs_eq, hrhs_eq]; exact hsnd⟩

public theorem xorRowPoolInv_congr {w1 w2 : List UInt8}
    {baseOff roOff soOff outEnd mv nb lim : Nat} {F_cur : List (List Nat)}
    (hInv : XorRowPoolInv w1 baseOff roOff soOff outEnd mv nb lim F_cur)
    (hBase : baseOff + 32 * nb ≤ outEnd) (hout : outEnd ≤ roOff)
    (hro : ∀ i < roOff + nb + lim, w2[i]? = w1[i]?)
    (hso : ∀ st < lim, ∀ k < 4, w2[soOff + 4 * st + k]? = w1[soOff + 4 * st + k]?) :
    XorRowPoolInv w2 baseOff roOff soOff outEnd mv nb lim F_cur := by
  have hltOut : ∀ i < outEnd, w2[i]? = w1[i]? := fun i hi =>
    hro i (Nat.lt_of_lt_of_le hi
      (Nat.le_trans hout (Nat.le_trans (Nat.le_add_right roOff nb) (Nat.le_add_right _ lim))))
  refine ⟨fun b hb hok2 => ?_, fun st hst => ?_⟩
  · have hok1 : (rdU8 w1 (roOff + b)).toNat = 1 := by
      rwa [← rdU8_eq_of_lt hro
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb roOff) (Nat.le_add_right _ lim))]
    obtain ⟨hk1, hk5, hrhs1, hlt, hsnd⟩ := hInv.1 b hb hok1
    have hb32 : baseOff + 32 * b + 32 ≤ outEnd :=
      Nat.le_trans
        (by rw [Nat.add_assoc, ← Nat.mul_succ]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 32 hb) baseOff) hBase
    obtain ⟨_, hk_eq, hrhs_eq, hvs_eq⟩ :=
      baseRec_congr (fun j hj => hltOut _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hb32)) hk5
    exact ⟨hk_eq ▸ hk1, hk_eq ▸ hk5, hrhs_eq ▸ hrhs1, hvs_eq ▸ hlt,
      by rw [hvs_eq, hrhs_eq]; exact hsnd⟩
  · obtain ⟨hok1, hds1⟩ := hInv.2 st hst
    exact ⟨by rw [rdU8_eq_of_lt hro (Nat.add_lt_add_left hst (roOff + nb))]; exact hok1,
      by rw [rdU32At_congr (hso st hst)]; exact derivStepSound_congr hds1 hltOut⟩

private theorem xorMrkSum_fold_shift (mrk : List (BitVec 8)) (α : Nat → Bool)
    (xs : List Nat) (b : Bool) :
    xs.foldl (fun acc v => if mrk[v]?.getD 0#8 = 1#8 then acc != α v else acc) b =
      (b != xs.foldl (fun acc v => if mrk[v]?.getD 0#8 = 1#8 then acc != α v else acc) false) :=
  foldl_xor_shift b xs _ fun acc v => by
    by_cases h : mrk[v]?.getD 0#8 = 1#8
    · rw [ite_eq_left h, ite_eq_left h, Bool.false_bne]
    · rw [ite_eq_right h, ite_eq_right h, Bool.bne_false]

private theorem xorMrkSum_fold_congr {mrk1 mrk2 : List (BitVec 8)} {α : Nat → Bool}
    {xs : List Nat} {b : Bool} (heq : ∀ u ∈ xs, mrk1[u]? = mrk2[u]?) :
    xs.foldl (fun acc u => if mrk1[u]?.getD 0#8 = 1#8 then acc != α u else acc) b =
      xs.foldl (fun acc u => if mrk2[u]?.getD 0#8 = 1#8 then acc != α u else acc) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, heq x List.mem_cons_self]
    exact ih fun u hu => heq u (List.mem_cons_of_mem x hu)

public theorem xorMrkSum_clear1 (mrk : List (BitVec 8)) (α : Nat → Bool) {mv v : Nat}
    (hv : v < mv) (h1 : mrk[v]?.getD 0#8 = 1#8) :
    xorMrkSum (mrk.set v 0#8) α mv = (xorMrkSum mrk α mv != α v) := by
  have hvlen : v < mrk.length := Classical.byContradiction fun hge => by
    rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hge)] at h1
    cases h1
  have aux : ∀ (xs : List Nat) (b : Bool), xs.Nodup → v ∈ xs →
      xs.foldl (fun acc u => if (mrk.set v 0#8)[u]?.getD 0#8 = 1#8 then acc != α u else acc) b =
        (xs.foldl (fun acc u => if mrk[u]?.getD 0#8 = 1#8 then acc != α u else acc) b != α v) := by
    intro xs b hnd hmem
    induction xs generalizing b with
    | nil => exact absurd hmem List.not_mem_nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [List.foldl_cons, List.foldl_cons, List.getElem?_set_self hvlen, Option.getD_some,
          ite_eq_right (by decide : (0#8 : BitVec 8) ≠ 1#8), ite_eq_left h1]
        have hcon : ∀ u ∈ xs, (mrk.set v 0#8)[u]? = mrk[u]? := fun u hu =>
          List.getElem?_set_ne fun he => by subst he; exact hnd.1 hu
        rw [xorMrkSum_fold_congr hcon, xorMrkSum_fold_shift mrk α xs (b != α v),
          xorMrkSum_fold_shift mrk α xs b]
        cases b <;> cases α v <;>
          cases xs.foldl (fun acc u => if mrk[u]?.getD 0#8 = 1#8 then acc != α u else acc) false <;>
          rfl
      · have hne : x ≠ v := fun he => hnd.1 (he ▸ hmem')
        rw [List.foldl_cons, List.foldl_cons, List.getElem?_set_ne hne.symm]
        exact ih _ hnd.2 hmem'
  exact aux (List.range mv) false List.nodup_range (List.mem_range.mpr hv)

/-! ## 3. Inner Mark-Toggling & Mark-Zero-Checking Loops -/

local macro "mkOp" c:term:arg args:term:arg : term =>
  `({ sig := _, code := $c, args := $args })

@[expose] public noncomputable def vgDerivToggleLoopExpr (use64Inc : Bool)
    (memBase touchedAddr mrkPtr touchedCap srcVarsOff : Val i64)
    (srcK : Val i32) (afterLoop : Val i64 → Expr Val Cont [i32])
    (tcntInit : Val i64) : Expr Val Cont [i32] :=
  .group (fun Js_3 =>
    .cons (fun (p_97 : Tup Val [i64, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl) (.var p_97.snd.fst, .var srcK, ())) fun p_98 =>
      .jnz (.var p_98.fst)
        (.let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_100 =>
         .let_ (mkOp (.mul i64) (.var p_100.fst, .imm 4#64, ())) fun p_101 =>
         .let_ (mkOp (.add i64) (.var srcVarsOff, .var p_101.fst, ())) fun p_102 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
             (.var memBase, .var p_102.fst, ()) fun p =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var mrkPtr, .var touchedAddr, .var p_97.fst, ())
               fun (_ : Tup Val []) => .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.cmp .uge i64 .bool rfl)
             (.var p_97.fst, .var touchedCap, ())) fun p_103 =>
         .jnz (.var p_103.fst) (.jump Js.fst ())
           (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_104 =>
            .let_ (mkOp (.add i64) (.var mrkPtr, .var p_104.fst, ())) fun p_105 =>
            .load i8 (.var p_105.fst) fun ld =>
            .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_106 =>
            .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_107 =>
            .let_ (mkOp (.zext 8 32) (.var p_106.fst, ())) fun p_108 =>
            .let_ (mkOp (.cmp .sgt i32 .bool rfl)
                (.var p_107.fst, .var p_108.fst, ())) fun p_109 =>
            .jnz (.var p_109.fst) (.jump Js.fst ())
              (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_110 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_110.fst, ())) fun p_111 =>
               .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_112 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_112.fst, ())) fun p_113 =>
               .load i8 (.var p_113.fst) fun ld2 =>
               .let_ (mkOp (.zext 8 32) (.var ld2, ())) fun p_114 =>
               .let_ (mkOp (.xor i32) (.var p_114.fst, .imm 1#32, ())) fun p_115 =>
               .let_ (mkOp (.trunc 32 8) (.var p_115.fst, ())) fun p_116 =>
               .store (t := i8) (.var p_116.fst) (.var p_111.fst)
                 (.let_ (mkOp (.mul i64) (.var p_97.fst, .imm 4#64, ())) fun p_117 =>
                  .let_ (mkOp (.add i64) (.var touchedAddr, .var p_117.fst, ())) fun p_118 =>
                  .store (t := i32) (.var p.fst) (.var p_118.fst)
                    (.let_ (mkOp (.add i64) (.var p_97.fst, .imm 1#64, ())) fun p_tcnt' =>
                     if use64Inc then
                       .let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_119 =>
                       .let_ (mkOp (.add i64) (.var p_119.fst, .imm 1#64, ())) fun p_120 =>
                       .let_ (mkOp (.trunc 64 32) (.var p_120.fst, ())) fun p_121 =>
                       .jump Js_3.fst (.var p_tcnt'.fst, .var p_121.fst, ())
                     else
                       .let_ (mkOp (.add i32) (.var p_97.snd.fst, .imm 1#32, ())) fun p_121 =>
                       .jump Js_3.fst (.var p_tcnt'.fst, .var p_121.fst, ()))))))
        (afterLoop p_97.fst)) .nil)
    fun Js_3 => .jump Js_3.fst (.var tcntInit, .imm 0#32, ())

private theorem toggle_step_inv
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem0 wmemInit wmemCur : List UInt8} {roOff nb tqOff tqCap srcVarsOff t : Nat}
    {srcK v32 : BitVec 32} {tcntInit : Nat} {mrkInit mrkCur : List (BitVec 8)}
    {oldB newB : BitVec 8}
    (_hx : XgHdrInv F0 F_cur hp h ext vs)
    (htLt : t < srcK.toNat) (htqLtCap : tcntInit + t < tqCap)
    (hwlenC : wmemCur.length = wmem0.length)
    (hpresTq0 : ∀ i < tqOff + 4 * tcntInit, wmemCur[i]? = wmemInit[i]?)
    (hpresC : ∀ i < roOff + nb, wmemCur[i]? = wmem0[i]?)
    (htqLtC : ∀ j < tcntInit + t, (rdU32At wmemCur (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hmrkFold : mrkCur = List.foldl
      (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
      mrkInit (((List.range srcK.toNat).map fun t =>
        (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat).take t))
    (hmrkLenC : mrkCur.length = h.max_vars.toNat)
    (hmrkDomC : ∀ v < h.cur_vars.toNat, mrkCur[v]?.getD 0#8 = 0#8 ∨ mrkCur[v]?.getD 0#8 = 1#8)
    (hmrkZeroC : ∀ v < h.cur_vars.toNat,
      (∀ j < tcntInit + t, (rdU32At wmemCur (tqOff + 4 * j)).toNat ≠ v) →
      mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTailC : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?)
    (hroDisj : roOff + nb ≤ tqOff) (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (hv32_eq : v32 = rdU32At wmemInit (srcVarsOff + 4 * t))
    (hv_lt_cv : v32.toNat < h.cur_vars.toNat) (hv_lt_mv : v32.toNat < h.max_vars.toNat)
    (holdB : oldB = mrkCur[v32.toNat]'(hmrkLenC.symm ▸ hv_lt_mv))
    (hmDomV : oldB = 0#8 ∨ oldB = 1#8) (hnewB_eq : newB = oldB ^^^ 1#8) :
    let tqEntryOff := tqOff + 4 * (tcntInit + t)
    let wmemNext := wrU32Bytes wmemCur tqEntryOff v32
    let mrkNext := mrkCur.set v32.toNat newB
    wmemNext.length = wmem0.length ∧
    (∀ i < tqOff + 4 * tcntInit, wmemNext[i]? = wmemInit[i]?) ∧
    (∀ i < roOff + nb, wmemNext[i]? = wmem0[i]?) ∧
    (∀ j < tcntInit + (t + 1), (rdU32At wmemNext (tqOff + 4 * j)).toNat < h.cur_vars.toNat) ∧
    mrkNext = List.foldl
      (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
      mrkInit (((List.range srcK.toNat).map fun t =>
        (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat).take (t + 1)) ∧
    mrkNext.length = h.max_vars.toNat ∧
    (∀ v < h.cur_vars.toNat, mrkNext[v]?.getD 0#8 = 0#8 ∨ mrkNext[v]?.getD 0#8 = 1#8) ∧
    (∀ v < h.cur_vars.toNat,
      (∀ j < tcntInit + (t + 1), (rdU32At wmemNext (tqOff + 4 * j)).toNat ≠ v) →
      mrkNext[v]?.getD 0#8 = 0#8) ∧
    (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkNext[v]? = vs.mark[v]?) := by
  intro tqEntryOff wmemNext mrkNext
  have hv_lt_mrk : v32.toNat < mrkCur.length := hmrkLenC.symm ▸ hv_lt_mv
  have hoff4 : tqEntryOff + 4 ≤ wmemCur.length := hwlenC.symm ▸ mul4_step_le htqLtCap htqFit
  have hlenN : wmemNext.length = wmem0.length := (wrU32Bytes_length hoff4).trans hwlenC
  have hrdN : rdU32At wmemNext tqEntryOff = v32 := rdU32At_wrU32Bytes_self hoff4
  have hpresN : ∀ i < tqEntryOff, wmemNext[i]? = wmemCur[i]? := fun i hi =>
    wrU32Bytes_getElem?_ne hoff4 (Or.inl hi)
  have hpresTq0' : ∀ i < tqOff + 4 * tcntInit, wmemNext[i]? = wmemInit[i]? := fun i hi =>
    (hpresN i (Nat.lt_of_lt_of_le hi (mul4_le_of_le (Nat.le_add_right tcntInit t)))).trans
      (hpresTq0 i hi)
  have hpresC' : ∀ i < roOff + nb, wmemNext[i]? = wmem0[i]? := fun i hi =>
    (hpresN i (Nat.lt_of_lt_of_le hi (Nat.le_trans hroDisj (Nat.le_add_right tqOff _)))).trans
      (hpresC i hi)
  have htqLt' : ∀ j < tcntInit + (t + 1),
      (rdU32At wmemNext (tqOff + 4 * j)).toNat < h.cur_vars.toNat := by
    intro j hj
    by_cases hjeq : j = tcntInit + t
    · subst hjeq; rw [show tqOff + 4 * (tcntInit + t) = tqEntryOff from rfl, hrdN]; exact hv_lt_cv
    · have hjlt : j < tcntInit + t := by
        rw [← Nat.add_assoc] at hj
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq
      rw [rdU32At_congr fun k hk =>
        hpresN _ (add_k_lt_of_add4_le (mul4_step_le hjlt (Nat.le_refl _)) hk)]
      exact htqLtC j hjlt
  have hmrkFold' : mrkNext = List.foldl
      (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
      mrkInit (((List.range srcK.toNat).map fun t =>
        (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat).take (t + 1)) := by
    have htMap : t < ((List.range srcK.toNat).map fun t =>
        (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat).length := by
      rw [List.length_map, List.length_range]; exact htLt
    rw [List.take_add_one, List.getElem?_eq_getElem htMap,
      Option.toList_some, List.foldl_append, ← hmrkFold, List.foldl_cons, List.foldl_nil,
      List.getElem_map, List.getElem_range, ← hv32_eq, dite_eq_left hv_lt_mrk]
    dsimp only [mrkNext]; rw [hnewB_eq, holdB]
  have hmrkLen' : mrkNext.length = h.max_vars.toNat := List.length_set.trans hmrkLenC
  have hmrkDom' : ∀ v < h.cur_vars.toNat,
      mrkNext[v]?.getD 0#8 = 0#8 ∨ mrkNext[v]?.getD 0#8 = 1#8 := by
    intro v hv
    by_cases hveq : v = v32.toNat
    · subst hveq
      rw [show mrkNext[v32.toNat]? = some newB from List.getElem?_set_self hv_lt_mrk,
        Option.getD_some, hnewB_eq]
      rcases hmDomV with h0 | h1
      · right; rw [h0]; rfl
      · left; rw [h1]; rfl
    · rw [show mrkNext[v]? = mrkCur[v]? from List.getElem?_set_ne (Ne.symm hveq)]
      exact hmrkDomC v hv
  have hmrkZero' : ∀ v < h.cur_vars.toNat,
      (∀ j < tcntInit + (t + 1), (rdU32At wmemNext (tqOff + 4 * j)).toNat ≠ v) →
      mrkNext[v]?.getD 0#8 = 0#8 := by
    intro v hv hnot
    have hne : v ≠ v32.toNat := by
      have h0 := hnot (tcntInit + t) (Nat.add_assoc tcntInit t 1 ▸ Nat.lt_succ_self _)
      rw [show tqOff + 4 * (tcntInit + t) = tqEntryOff from rfl, hrdN] at h0; exact Ne.symm h0
    rw [show mrkNext[v]? = mrkCur[v]? from List.getElem?_set_ne (Ne.symm hne)]
    refine hmrkZeroC v hv fun j hj => ?_
    rw [← rdU32At_congr fun k hk =>
      hpresN _ (add_k_lt_of_add4_le (mul4_step_le hj (Nat.le_refl _)) hk)]
    exact hnot j (Nat.lt_trans hj (Nat.add_assoc tcntInit t 1 ▸ Nat.lt_succ_self _))
  have hmrkTail' : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat →
      mrkNext[v]? = vs.mark[v]? := fun v hv1 hv2 => by
    have hne : v ≠ v32.toNat := Nat.ne_of_gt (Nat.lt_of_lt_of_le hv_lt_cv hv1)
    rw [show mrkNext[v]? = mrkCur[v]? from List.getElem?_set_ne (Ne.symm hne)]
    exact hmrkTailC v hv1 hv2
  exact ⟨hlenN, hpresTq0', hpresC', htqLt', hmrkFold', hmrkLen', hmrkDom', hmrkZero', hmrkTail'⟩

private theorem vg_deriv_toggle_body_wp {Γ : Env}
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    (use64Inc : Bool)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmemCur : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tqCap tcntVal : Nat}
    {mrkCur : List (BitVec 8)} {v32 : BitVec 32} {t32 : BitVec 32}
    {R : Mem 64 → Prop} {m' : Mem 64} {Js_3 : Cont [i64, i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlenC : wmemCur.length = wmem0.length) (hwlt0 : wmem0.length < 2 ^ 32)
    (hpresC : ∀ i < roOff + nb, wmemCur[i]? = wmem0[i]?)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcntLeCap : tcntVal ≤ tqCap)
    (htqLtC : ∀ j < tcntVal, (rdU32At wmemCur (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hv_lt_cv : v32.toNat < h.cur_vars.toNat)
    (hmrkLenC : mrkCur.length = h.max_vars.toNat)
    (hmrkDomC : ∀ v < h.cur_vars.toNat, mrkCur[v]?.getD 0#8 = 0#8 ∨ mrkCur[v]?.getD 0#8 = 1#8)
    (hmrkZeroC : ∀ v < h.cur_vars.toNat,
      (∀ j < tcntVal, (rdU32At wmemCur (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTailC : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmemCur ⋆ R) m')
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hCont : ∀ (newB : BitVec 8) (m2 : Mem 64), tcntVal < tqCap →
      let hv_lt_mrk : v32.toNat < mrkCur.length :=
        hmrkLenC.symm ▸ Nat.lt_of_lt_of_le hv_lt_cv hx.bounds.dense.cur_vars_le
      (mrkCur[v32.toNat]'hv_lt_mrk = 0#8 ∨ mrkCur[v32.toNat]'hv_lt_mrk = 1#8) →
      newB = (mrkCur[v32.toNat]'hv_lt_mrk) ^^^ 1#8 →
      (SearchPrepMem hp h ext (vs.set .mark (mrkCur.set v32.toNat newB)) ⋆
        wasmMemBytes memBase (wrU32Bytes wmemCur (tqOff + 4 * tcntVal) v32) ⋆ R) m2 →
      Js_3 (BitVec.ofNat 64 (tcntVal + 1), BitVec.ofNat 32 (t32.toNat + 1), ()) m2) :
    wp Γ Q X
      (.group (fun _Js =>
        .cons (fun (_ : Tup Val []) =>
          .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
            (.var h.mark, .var (memBase + BitVec.ofNat 64 tqOff),
              .var (BitVec.ofNat 64 tcntVal), ())
            fun (_ : Tup Val []) => .ret (.imm 0#32, ())) .nil) fun Js =>
       .let_ (mkOp (.cmp .uge i64 .bool rfl)
           (.var (BitVec.ofNat 64 tcntVal), .var (BitVec.ofNat 64 tqCap), ())) fun p_103 =>
       .jnz (.var p_103.fst) (.jump Js.fst ())
         (.let_ (mkOp (.zext 32 64) (.var v32, ())) fun p_104 =>
          .let_ (mkOp (.add i64) (.var h.mark, .var p_104.fst, ())) fun p_105 =>
          .load i8 (.var p_105.fst) fun ld =>
          .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_106 =>
          .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_107 =>
          .let_ (mkOp (.zext 8 32) (.var p_106.fst, ())) fun p_108 =>
          .let_ (mkOp (.cmp .sgt i32 .bool rfl)
              (.var p_107.fst, .var p_108.fst, ())) fun p_109 =>
          .jnz (.var p_109.fst) (.jump Js.fst ())
            (.let_ (mkOp (.zext 32 64) (.var v32, ())) fun p_110 =>
             .let_ (mkOp (.add i64) (.var h.mark, .var p_110.fst, ())) fun p_111 =>
             .let_ (mkOp (.zext 32 64) (.var v32, ())) fun p_112 =>
             .let_ (mkOp (.add i64) (.var h.mark, .var p_112.fst, ())) fun p_113 =>
             .load i8 (.var p_113.fst) fun ld2 =>
             .let_ (mkOp (.zext 8 32) (.var ld2, ())) fun p_114 =>
             .let_ (mkOp (.xor i32) (.var p_114.fst, .imm 1#32, ())) fun p_115 =>
             .let_ (mkOp (.trunc 32 8) (.var p_115.fst, ())) fun p_116 =>
             .store (t := i8) (.var p_116.fst) (.var p_111.fst)
               (.let_ (mkOp (.mul i64) (.var (BitVec.ofNat 64 tcntVal), .imm 4#64, ())) fun p_117 =>
                .let_ (mkOp (.add i64) (.var (memBase + BitVec.ofNat 64 tqOff),
                    .var p_117.fst, ())) fun p_118 =>
                .store (t := i32) (.var v32) (.var p_118.fst)
                  (.let_ (mkOp (.add i64)
                      (.var (BitVec.ofNat 64 tcntVal), .imm 1#64, ())) fun p_tcnt' =>
                   if use64Inc then
                     .let_ (mkOp (.zext 32 64) (.var t32, ())) fun p_119 =>
                     .let_ (mkOp (.add i64) (.var p_119.fst, .imm 1#64, ())) fun p_120 =>
                     .let_ (mkOp (.trunc 64 32) (.var p_120.fst, ())) fun p_121 =>
                     .jump Js_3 (.var p_tcnt'.fst, .var p_121.fst, ())
                   else
                     .let_ (mkOp (.add i32) (.var t32, .imm 1#32, ())) fun p_121 =>
                     .jump Js_3 (.var p_tcnt'.fst, .var p_121.fst, ())))))) m' := by
  have hwltC : wmemCur.length < 2 ^ 32 := hwlenC ▸ hwlt0
  have htqCap_lt64 : tqCap < 2 ^ 64 :=
    lt_pow64_of_lt32 (Nat.lt_of_le_of_lt (le_of_off_mul4 htqFit) hwlt0)
  have htcnt_lt64 : tcntVal < 2 ^ 64 := Nat.lt_of_le_of_lt htcntLeCap htqCap_lt64
  have hv_lt_mrk : v32.toNat < mrkCur.length :=
    hmrkLenC.symm ▸ Nat.lt_of_lt_of_le hv_lt_cv hx.bounds.dense.cur_vars_le
  have hmDomV : mrkCur[v32.toNat]'hv_lt_mrk = 0#8 ∨ mrkCur[v32.toNat]'hv_lt_mrk = 1#8 := by
    have hd := hmrkDomC v32.toNat hv_lt_cv
    rwa [List.getElem?_eq_getElem hv_lt_mrk, Option.getD_some] at hd
  have hmrkAddr : h.mark + v32.setWidth 64 = h.mark + BitVec.ofNat 64 v32.toNat := by
    rw [bv32_setWidth64_eq_ofNat]
  refine wp_join_group (fun _ mFail => mFail = m')
    (fun _ _ mFail hmEq => hmEq ▸ vg_clear_marks_deriv_step hClr hx hwlenC hpresC hwltC
      (hwlenC.symm ▸ Nat.le_trans (mul4_le_of_le htcntLeCap) htqFit)
      hmrkLenC hmrkZeroC hmrkTailC htqLtC hm hFail)
    fun Js hJs => ?_
  refine head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun _ => head_wp_jump rfl rfl (hJs () m' rfl)) fun hgeF => ?_
  have htcntLtCap : tcntVal < tqCap := nat_lt_of_bv64_ule_false htcnt_lt64 htqCap_lt64 hgeF
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_mark hmrkAddr hv_lt_mrk hm <|
    head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_jump rfl rfl (hJs () m' rfl)) fun _ =>
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_mark hmrkAddr hv_lt_mrk hm <|
    head_wp_zext rfl (by decide) <| head_wp_xor rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_mark hmrkAddr hv_lt_mrk hm fun m1 hm1 =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_wasm_u32
      (by dsimp only [Arg.val]; rw [bv64_mul4_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add])
      (hwlenC.symm ▸ mul4_step_le htcntLtCap htqFit) (le_pow64_of_lt32 hwltC) hm1 fun m2 hm2 =>
    head_wp_add rfl rfl ?_
  let newB : BitVec 8 := ((mrkCur[v32.toNat]'hv_lt_mrk).setWidth 32 ^^^ 1#32).setWidth 8
  have hnewB_eq : newB = (mrkCur[v32.toNat]'hv_lt_mrk) ^^^ 1#8 := by
    rcases hmDomV with h0 | h0 <;> simp only [newB, h0] <;> rfl
  have htcnt1 : BitVec.ofNat 64 tcntVal + 1#64 = BitVec.ofNat 64 (tcntVal + 1) :=
    (BitVec.ofNat_add tcntVal 1).symm
  cases use64Inc
  · exact head_wp_add rfl rfl <| head_wp_jump rfl
      (by dsimp only [vals, Arg.val]; rw [htcnt1, bv32_add1_eq_ofNat])
      (hCont newB m2 htcntLtCap hmDomV hnewB_eq hm2)
  · exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_trunc rfl (by decide) <| head_wp_jump rfl
      (by dsimp only [vals, Arg.val]; rw [htcnt1, bv32_zext64_add1_trunc32])
      (hCont newB m2 htcntLtCap hmDomV hnewB_eq hm2)

private theorem wp_while_rec {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat)
    (MemPred : α → Mem 64 → Prop) (R : Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ st ml, (MemPred st ⋆ R) ml → J (proj st) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (ml : Mem 64), (MemPred st ⋆ R) ml →
      (∀ st' ml', μ st' < μ st → (MemPred st' ⋆ R) ml' → J (proj st') ml') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) ml) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_group (fun n xs ml => ∃ st : α, proj st = xs ∧ μ st = n ∧ (MemPred st ⋆ R) ml)
    (fun J _ _ ml ih ⟨st, hEq, hμ, hm⟩ => hEq ▸ hbody J st ml hm fun st' ml' hlt hm' =>
      ih (μ st') (proj st') ml' (hμ ▸ hlt) ⟨st', rfl, rfl, hm'⟩)
    (fun J hJ => hentry J fun st ml hm => hJ (μ st) (proj st) ml ⟨st, rfl, rfl, hm⟩)

public theorem vg_deriv_toggle_loop_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    (use64Inc : Bool)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmemInit : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tqCap srcVarsOff : Nat}
    {srcK : BitVec 32} {tcntInit : Nat}
    {mrkInit : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Val i64 → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen0 : wmemInit.length = wmem0.length)
    (hwlt0 : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmemInit[i]? = wmem0[i]?)
    (hroDisj : roOff + nb ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcnt0 : tcntInit ≤ tqCap)
    (hsrcOff : srcVarsOff + 4 * srcK.toNat ≤ wmem0.length)
    (hsrcDisj : srcVarsOff + 4 * srcK.toNat ≤ tqOff)
    (hsrcVarsLt : ∀ t < srcK.toNat,
      (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat < h.cur_vars.toNat)
    (hmrkLen : mrkInit.length = h.max_vars.toNat)
    (hmrkDom : ∀ v < h.cur_vars.toNat,
      mrkInit[v]?.getD 0#8 = 0#8 ∨ mrkInit[v]?.getD 0#8 = 1#8)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat ≠ v) → mrkInit[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkInit[v]? = vs.mark[v]?)
    (htqLt0 : ∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkInit) ⋆ wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (wmemEnd : List UInt8) (mEnd : Mem 64),
      let srcVars := (List.range srcK.toNat).map fun t =>
        (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat
      let mrkEnd := List.foldl
        (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
        mrkInit srcVars
      let tcntEnd := tcntInit + srcK.toNat
      wmemEnd.length = wmem0.length →
      tcntEnd ≤ tqCap →
      (∀ i < tqOff + 4 * tcntInit, wmemEnd[i]? = wmemInit[i]?) →
      (∀ i < roOff + nb, wmemEnd[i]? = wmem0[i]?) →
      (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat < h.cur_vars.toNat) →
      mrkEnd.length = h.max_vars.toNat →
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkEnd[v]? = vs.mark[v]?) →
      (SearchPrepMem hp h ext (vs.set .mark mrkEnd) ⋆ wasmMemBytes memBase wmemEnd ⋆ R) mEnd →
      wp Γ Q X (afterLoop (BitVec.ofNat 64 tcntEnd)) mEnd) :
    wp Γ Q X
      (vgDerivToggleLoopExpr use64Inc memBase (memBase + BitVec.ofNat 64 tqOff)
        h.mark (BitVec.ofNat 64 tqCap) (BitVec.ofNat 64 srcVarsOff)
        srcK afterLoop (BitVec.ofNat 64 tcntInit)) m := by
  have hcm := hx.bounds.dense.cur_vars_le
  let srcVars : List Nat :=
    (List.range srcK.toNat).map fun t => (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat
  let togFn : List (BitVec 8) → Nat → List (BitVec 8) :=
    fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk
  let St : Type := { p : Nat × List UInt8 × List (BitVec 8) //
    p.1 ≤ srcK.toNat ∧
    tcntInit + p.1 ≤ tqCap ∧
    p.2.1.length = wmem0.length ∧
    (∀ i < tqOff + 4 * tcntInit, p.2.1[i]? = wmemInit[i]?) ∧
    (∀ i < roOff + nb, p.2.1[i]? = wmem0[i]?) ∧
    (∀ j < tcntInit + p.1, (rdU32At p.2.1 (tqOff + 4 * j)).toNat < h.cur_vars.toNat) ∧
    p.2.2 = List.foldl togFn mrkInit (srcVars.take p.1) ∧
    p.2.2.length = h.max_vars.toNat ∧
    (∀ v < h.cur_vars.toNat, p.2.2[v]?.getD 0#8 = 0#8 ∨ p.2.2[v]?.getD 0#8 = 1#8) ∧
    (∀ v < h.cur_vars.toNat,
      (∀ j < tcntInit + p.1, (rdU32At p.2.1 (tqOff + 4 * j)).toNat ≠ v) →
        p.2.2[v]?.getD 0#8 = 0#8) ∧
    (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → p.2.2[v]? = vs.mark[v]?) }
  unfold vgDerivToggleLoopExpr
  refine wp_while_rec
    (proj := fun st : St => (BitVec.ofNat 64 (tcntInit + st.1.1), BitVec.ofNat 32 st.1.1, ()))
    (μ := fun st => srcK.toNat - st.1.1)
    (MemPred := fun st => SearchPrepMem hp h ext (vs.set .mark st.1.2.2) ⋆
      wasmMemBytes memBase st.1.2.1)
    (R := R) ?_ ?_
  · intro J hJ
    let st0 : St := ⟨(0, wmemInit, mrkInit), Nat.zero_le _, Nat.add_zero tcntInit ▸ htcnt0,
      hwlen0, fun _ _ => rfl, hpres0, htqLt0, rfl, hmrkLen, hmrkDom, hmrkZeroOut, hmrkTail⟩
    exact head_wp_jump rfl (by rw [Nat.add_zero]; rfl) (hJ st0 m hm)
  · intro J ⟨⟨t, wmemCur, mrkCur⟩, htLe, htqBd, hwlenC, hpresTq0, hpresC, htqLtC,
      hmrkFold, hmrkLenC, hmrkDomC, hmrkZeroC, hmrkTailC⟩ m' hm' ih
    dsimp only [Blocks.get] at htLe htqBd hwlenC hpresTq0 hpresC htqLtC hmrkFold hmrkLenC
    dsimp only at hmrkDomC hmrkZeroC hmrkTailC hm' ⊢
    have ht_lt32 : t < 2 ^ 32 := Nat.lt_of_le_of_lt htLe srcK.isLt
    refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun hult => ?_) (fun hultF => ?_)
    · have ht_lt : t < srcK.toNat := nat_lt_of_bv32_ult_true ht_lt32 hult
      have hsrc4 : srcVarsOff + 4 * t + 4 ≤ wmem0.length := mul4_step_le ht_lt hsrcOff
      have hsrc64 : srcVarsOff + 4 * t < 2 ^ 64 :=
        lt_pow64_of_lt32 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hsrc4) hwlt0)
      have haddr_src : BitVec.ofNat 64 srcVarsOff + (BitVec.ofNat 32 t).setWidth 64 * 4#64 =
          BitVec.ofNat 64 (srcVarsOff + 4 * t) := by
        rw [bv32_ofNat_setWidth64 ht_lt32, bv64_mul4_ofNat, ← BitVec.ofNat_add]
      have haddr_nat : (BitVec.ofNat 64 srcVarsOff + (BitVec.ofNat 32 t).setWidth 64 * 4#64).toNat =
          srcVarsOff + 4 * t := by rw [haddr_src, bv64_ofNat_toNat hsrc64]
      refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        prep_vg_rd32 hRd32 (by dsimp only [Arg.val]; rw [haddr_nat, hwlenC]; exact hsrc4)
          (lt_pow64_of_lt32 (hwlenC.symm ▸ hwlt0)) hm' ?_
      let v32 := rdU32At wmemCur (BitVec.ofNat 64 srcVarsOff +
        (BitVec.ofNat 32 t).setWidth 64 * 4#64).toNat
      have hv32_eq : v32 = rdU32At wmemInit (srcVarsOff + 4 * t) := by
        dsimp only [v32]; rw [haddr_nat]
        have hlt_tq : srcVarsOff + 4 * t + 4 ≤ tqOff + 4 * tcntInit :=
          Nat.le_trans (mul4_step_le ht_lt hsrcDisj) (Nat.le_add_right tqOff _)
        exact rdU32At_congr fun k hk => hpresTq0 _ (add_k_lt_of_add4_le hlt_tq hk)
      have hv_lt_cv : v32.toNat < h.cur_vars.toNat := hv32_eq ▸ hsrcVarsLt t ht_lt
      have hv_lt_mv : v32.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hv_lt_cv hcm
      refine vg_deriv_toggle_body_wp hClr use64Inc hx hwlenC hwlt0 hpresC htqFit htqBd
        (t32 := BitVec.ofNat 32 t) htqLtC hv_lt_cv hmrkLenC hmrkDomC hmrkZeroC hmrkTailC
        hm' hFail ?_
      intro newB m2 htcnt_lt_cap _ hmDomV hnewB_eq hm2'
      obtain ⟨hlenN, hpresTq0', hpresC', htqLt', hmrkFold', hmrkLen', hmrkDom',
        hmrkZero', hmrkTail'⟩ := toggle_step_inv hx ht_lt htcnt_lt_cap
        hwlenC hpresTq0 hpresC htqLtC hmrkFold hmrkLenC hmrkDomC hmrkZeroC hmrkTailC
        hroDisj htqFit hv32_eq hv_lt_cv hv_lt_mv rfl hmDomV hnewB_eq
      let st' : St := ⟨(t + 1, wrU32Bytes wmemCur (tqOff + 4 * (tcntInit + t)) v32,
        mrkCur.set v32.toNat newB), Nat.succ_le_of_lt ht_lt,
        Nat.succ_le_of_lt htcnt_lt_cap, hlenN, hpresTq0', hpresC',
        htqLt', hmrkFold', hmrkLen', hmrkDom', hmrkZero', hmrkTail'⟩
      rw [Nat.add_assoc tcntInit t 1, bv32_ofNat_toNat ht_lt32]
      exact ih st' m2 (Nat.sub_succ_lt_self srcK.toNat t ht_lt) hm2'
    · have ht_eq : t = srcK.toNat := Nat.le_antisymm htLe (nat_le_of_bv32_ult_false ht_lt32 hultF)
      subst ht_eq
      have htake : srcVars.take srcK.toNat = srcVars :=
        List.take_of_length_le (by rw [List.length_map, List.length_range]; exact Nat.le_refl _)
      rw [htake] at hmrkFold
      rw [hmrkFold] at hmrkLenC hmrkZeroC hmrkTailC hm'
      exact hAfter wmemCur m' hwlenC htqBd hpresTq0 hpresC htqLtC hmrkLenC hmrkZeroC hmrkTailC hm'

@[expose] public noncomputable def vgDerivBaseToggleLoopExpr
    (memBase touchedAddr mrkPtr touchedCap rowOff : Val i64)
    (srcK : Val i32) (afterLoop : Val i64 → Expr Val Cont [i32])
    (tcntInit : Val i64) : Expr Val Cont [i32] :=
  .group (fun Js_3 =>
    .cons (fun (p_97 : Tup Val [i64, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl) (.var p_97.snd.fst, .var srcK, ())) fun p_98 =>
      .jnz (.var p_98.fst)
        (.let_ (mkOp (.add i64) (.var rowOff, .imm 12#64, ())) fun p_99 =>
         .let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_100 =>
         .let_ (mkOp (.mul i64) (.var p_100.fst, .imm 4#64, ())) fun p_101 =>
         .let_ (mkOp (.add i64) (.var p_99.fst, .var p_101.fst, ())) fun p_102 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
             (.var memBase, .var p_102.fst, ()) fun p =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var mrkPtr, .var touchedAddr, .var p_97.fst, ())
               fun (_ : Tup Val []) => .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.cmp .uge i64 .bool rfl)
             (.var p_97.fst, .var touchedCap, ())) fun p_103 =>
         .jnz (.var p_103.fst) (.jump Js.fst ())
           (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_104 =>
            .let_ (mkOp (.add i64) (.var mrkPtr, .var p_104.fst, ())) fun p_105 =>
            .load i8 (.var p_105.fst) fun ld =>
            .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_106 =>
            .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_107 =>
            .let_ (mkOp (.zext 8 32) (.var p_106.fst, ())) fun p_108 =>
            .let_ (mkOp (.cmp .sgt i32 .bool rfl)
                (.var p_107.fst, .var p_108.fst, ())) fun p_109 =>
            .jnz (.var p_109.fst) (.jump Js.fst ())
              (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_110 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_110.fst, ())) fun p_111 =>
               .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_112 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_112.fst, ())) fun p_113 =>
               .load i8 (.var p_113.fst) fun ld2 =>
               .let_ (mkOp (.zext 8 32) (.var ld2, ())) fun p_114 =>
               .let_ (mkOp (.xor i32) (.var p_114.fst, .imm 1#32, ())) fun p_115 =>
               .let_ (mkOp (.trunc 32 8) (.var p_115.fst, ())) fun p_116 =>
               .store (t := i8) (.var p_116.fst) (.var p_111.fst)
                 (.let_ (mkOp (.mul i64) (.var p_97.fst, .imm 4#64, ())) fun p_117 =>
                  .let_ (mkOp (.add i64) (.var touchedAddr, .var p_117.fst, ())) fun p_118 =>
                  .store (t := i32) (.var p.fst) (.var p_118.fst)
                    (.let_ (mkOp (.add i64) (.var p_97.fst, .imm 1#64, ())) fun p_tcnt' =>
                     .let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_119 =>
                     .let_ (mkOp (.add i64) (.var p_119.fst, .imm 1#64, ())) fun p_120 =>
                     .let_ (mkOp (.trunc 64 32) (.var p_120.fst, ())) fun p_121 =>
                     .jump Js_3.fst (.var p_tcnt'.fst, .var p_121.fst, ()))))))
        (afterLoop p_97.fst)) .nil)
    fun Js_3 => .jump Js_3.fst (.var tcntInit, .imm 0#32, ())

public theorem vg_deriv_base_toggle_loop_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmemInit : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tqCap rowOff : Nat}
    {srcK : BitVec 32} {tcntInit : Nat}
    {mrkInit : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Val i64 → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen0 : wmemInit.length = wmem0.length)
    (hwlt0 : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmemInit[i]? = wmem0[i]?)
    (hroDisj : roOff + nb ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcnt0 : tcntInit ≤ tqCap)
    (hsrcOff : rowOff + 12 + 4 * srcK.toNat ≤ wmem0.length)
    (hsrcDisj : rowOff + 12 + 4 * srcK.toNat ≤ tqOff)
    (hsrcVarsLt : ∀ t < srcK.toNat,
      (rdU32At wmemInit (rowOff + 12 + 4 * t)).toNat < h.cur_vars.toNat)
    (hmrkLen : mrkInit.length = h.max_vars.toNat)
    (hmrkDom : ∀ v < h.cur_vars.toNat,
      mrkInit[v]?.getD 0#8 = 0#8 ∨ mrkInit[v]?.getD 0#8 = 1#8)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat ≠ v) → mrkInit[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkInit[v]? = vs.mark[v]?)
    (htqLt0 : ∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkInit) ⋆ wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (wmemEnd : List UInt8) (mEnd : Mem 64),
      let srcVars := (List.range srcK.toNat).map fun t =>
        (rdU32At wmemInit (rowOff + 12 + 4 * t)).toNat
      let mrkEnd := List.foldl
        (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
        mrkInit srcVars
      let tcntEnd := tcntInit + srcK.toNat
      wmemEnd.length = wmem0.length →
      tcntEnd ≤ tqCap →
      (∀ i < tqOff + 4 * tcntInit, wmemEnd[i]? = wmemInit[i]?) →
      (∀ i < roOff + nb, wmemEnd[i]? = wmem0[i]?) →
      (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat < h.cur_vars.toNat) →
      mrkEnd.length = h.max_vars.toNat →
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkEnd[v]? = vs.mark[v]?) →
      (SearchPrepMem hp h ext (vs.set .mark mrkEnd) ⋆ wasmMemBytes memBase wmemEnd ⋆ R) mEnd →
      wp Γ Q X (afterLoop (BitVec.ofNat 64 tcntEnd)) mEnd) :
    wp Γ Q X
      (vgDerivBaseToggleLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) h.mark
        (BitVec.ofNat 64 tqCap) (BitVec.ofNat 64 rowOff)
        srcK afterLoop (BitVec.ofNat 64 tcntInit)) m := by
  have h12 : BitVec.ofNat 64 rowOff + 12#64 = BitVec.ofNat 64 (rowOff + 12) :=
    (BitVec.ofNat_add rowOff 12).symm
  have hbase := vg_deriv_toggle_loop_wp hRd32 hClr true (srcVarsOff := rowOff + 12)
    hx hwlen0 hwlt0 hpres0 hroDisj htqFit htcnt0 hsrcOff hsrcDisj hsrcVarsLt
    hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt0 hm hFail hAfter
  unfold vgDerivBaseToggleLoopExpr
  unfold vgDerivToggleLoopExpr at hbase
  simp only [wp] at hbase ⊢
  intro Js hClosed
  refine hbase Js ⟨fun xs m' hwp => hClosed.1 xs m' ?_, trivial⟩
  dsimp only [Blocks.get] at hwp ⊢
  simp only [wp_let_cmp_eq, wp_jnz, wp_let_add_eq,
    Arg.val_var, Arg.val_imm, liftCmp, lift2, CmpOp.evalBits, h12] at hwp ⊢
  exact hwp

@[expose] public noncomputable def vgDerivCheckZeroLoopExpr (tqAddr mrkPtr tcnt : Val i64)
    (afterLoop : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .group (fun Js_3 =>
    .cons (fun (p : Tup Val [i64]) =>
      .let_ (mkOp (.cmp .ult i64 .bool rfl) (.var p.fst, .var tcnt, ())) fun p_81 =>
      .jnz (.var p_81.fst)
        (.let_ (mkOp (.mul i64) (.var p.fst, .imm 4#64, ())) fun p_82 =>
         .let_ (mkOp (.add i64) (.var tqAddr, .var p_82.fst, ())) fun p_83 =>
         .load i32 (.var p_83.fst) fun ld =>
         .let_ (mkOp (.zext 32 64) (.var ld, ())) fun p_84 =>
         .let_ (mkOp (.add i64) (.var mrkPtr, .var p_84.fst, ())) fun p_85 =>
         .load i8 (.var p_85.fst) fun ld =>
         .let_ (mkOp (.trunc 32 8) (.imm 0#32, ())) fun p_86 =>
         .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_87 =>
         .let_ (mkOp (.zext 8 32) (.var p_86.fst, ())) fun p_88 =>
         .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p_87.fst, .var p_88.fst, ())) fun p_89 =>
         .jnz (.var p_89.fst)
           (.call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
             (.var mrkPtr, .var tqAddr, .var tcnt, ()) fun (_ : Tup Val []) =>
             .ret (.imm 0#32, ()))
           (.let_ (mkOp (.add i64) (.var p.fst, .imm 1#64, ())) fun p =>
            .jump Js_3.fst (.var p.fst, ())))
        afterLoop) .nil) fun Js => .jump Js.fst (.imm 0#64, ())

public theorem vg_deriv_check_zero_loop_wp {Γ : Env}
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tcnt : Nat}
    {mrkCur : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen : wmem.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (htqEnd : tqOff + 4 * tcnt ≤ wmem0.length)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hmrkLen : mrkCur.length = h.max_vars.toNat)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (mAfter : Mem 64),
      mrkCur = vs.mark →
      (∀ v < h.cur_vars.toNat, mrkCur[v]?.getD 0#8 = 0#8) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) mAfter →
      wp Γ Q X afterLoop mAfter) :
    wp Γ Q X
      (vgDerivCheckZeroLoopExpr (memBase + BitVec.ofNat 64 tqOff) h.mark
        (BitVec.ofNat 64 tcnt) afterLoop) m := by
  have hcm := hx.bounds.dense.cur_vars_le
  have hmrk_len0 : vs.mark.length = h.max_vars.toNat := hx.lens .mark preprocessArrs_has_mark
  have hmrk0 := hx.inv.marks_clear.1
  have hwltW : wmem.length < 2 ^ 32 := hwlen ▸ hwlt
  have htcnt_lt64 : tcnt < 2 ^ 64 :=
    lt_pow64_of_lt32 (Nat.lt_of_le_of_lt (le_of_off_mul4 htqEnd) hwlt)
  let St : Type := { ti : Nat // ti ≤ tcnt ∧
    ∀ j < ti, mrkCur[(rdU32At wmem (tqOff + 4 * j)).toNat]?.getD 0#8 = 0#8 }
  unfold vgDerivCheckZeroLoopExpr
  refine wp_loop_group (fun n xs ml => ∃ st : St, (BitVec.ofNat 64 st.1, ()) = xs ∧
      tcnt - st.1 = n ∧ m = ml) ?_ ?_
  · rintro J _ _ _ ih ⟨⟨ti, htiLe, htiZero⟩, rfl, rfl, rfl⟩
    dsimp only [Blocks.get]
    have hti_lt64 : ti < 2 ^ 64 := Nat.lt_of_le_of_lt htiLe htcnt_lt64
    refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun hult => ?_) (fun hultF => ?_)
    · have hlt : ti < tcnt := nat_lt_of_bv64_ult_true hti_lt64 htcnt_lt64 hult
      let v32 := rdU32At wmem (tqOff + 4 * ti)
      have hv_lt_mrk : v32.toNat < mrkCur.length :=
        hmrkLen.symm ▸ Nat.lt_of_lt_of_le (htqLt ti hlt) hcm
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_load_wasm_u32
          (by dsimp only [Arg.val]; rw [bv64_mul4_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add])
          (hwlen.symm ▸ mul4_step_le hlt htqEnd) (le_pow64_of_lt32 hwltW) hm <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        wp_load_mark (by dsimp only [Arg.val]; rw [bv32_setWidth64_eq_ofNat]) hv_lt_mrk hm <|
        head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
        head_wp_zext rfl (by decide) <| head_wp_cmp_ne rfl rfl <|
        head_wp_jnz rfl (fun _ => ?_) (fun hneF => ?_)
      · exact vg_clear_marks_deriv_step hClr hx hwlen hpres hwltW (hwlen.symm ▸ htqEnd)
          hmrkLen hmrkZeroOut hmrkTail htqLt hm hFail
      · have hz8 : mrkCur[v32.toNat]'hv_lt_mrk = 0#8 := bv8_eq_zero_of_zext32_bne_false hneF
        have htiZero' : ∀ j < ti + 1,
            mrkCur[(rdU32At wmem (tqOff + 4 * j)).toNat]?.getD 0#8 = 0#8 := by
          intro j hj
          by_cases hjeq : j = ti
          · subst j
            rw [List.getElem?_eq_getElem hv_lt_mrk, Option.getD_some]; exact hz8
          · exact htiZero j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq)
        exact head_wp_add rfl rfl <|
          head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [← BitVec.ofNat_add])
            (ih (tcnt - (ti + 1)) (BitVec.ofNat 64 (ti + 1), ()) m
              (Nat.sub_succ_lt_self tcnt ti hlt)
              ⟨⟨ti + 1, hlt, htiZero'⟩, rfl, rfl, rfl⟩)
    · have hti_eq : ti = tcnt :=
        Nat.le_antisymm htiLe (nat_le_of_bv64_ult_false hti_lt64 htcnt_lt64 hultF)
      subst ti
      have hzero_all : ∀ v < h.cur_vars.toNat, mrkCur[v]?.getD 0#8 = 0#8 := by
        intro v hv
        by_cases hex : ∃ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat = v
        · obtain ⟨j, hj, rfl⟩ := hex; exact htiZero j hj
        · exact hmrkZeroOut v hv fun j hj heq => hex ⟨j, hj, heq⟩
      have hmrk_eq : mrkCur = vs.mark := by
        apply List.ext_getElem (hmrkLen.trans hmrk_len0.symm)
        intro v hv1 hv2
        have hlt_mv : v < h.max_vars.toNat := hmrkLen ▸ hv1
        have hs0 : vs.mark[v]?.getD 0#8 = 0#8 := hmrk0 v hlt_mv
        by_cases hcv : v < h.cur_vars.toNat
        · have hc0 := hzero_all v hcv
          rw [List.getElem?_eq_getElem hv1, Option.getD_some] at hc0
          rw [List.getElem?_eq_getElem hv2, Option.getD_some] at hs0
          exact hc0.trans hs0.symm
        · have htl := hmrkTail v (Nat.le_of_not_lt hcv) hlt_mv
          rw [List.getElem?_eq_getElem hv1, List.getElem?_eq_getElem hv2] at htl
          exact Option.some.inj htl
      have hm_eq : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m := by
        have hset : vs.set .mark vs.mark = vs := by cases vs; rfl
        rw [hmrk_eq, hset] at hm; exact hm
      exact hAfter m hmrk_eq hzero_all hm_eq
  · intro J hJ
    exact head_wp_jump rfl rfl
      (hJ (tcnt - 0) (BitVec.ofNat 64 0, ()) m
        ⟨⟨0, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, rfl, rfl, rfl⟩)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
