/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Program
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Core Separation-Logic WP Proofs for Native `WordNetlist → AigerSeq` Checkers
(`Quartz.Backend.WordAigNative.ProofsCore`)

Byte-level memory & bitvector arithmetic helpers plus separation-logic WP specs and proofs
for the 9 primitive gate and compound arithmetic checkers in `wordAigMod`:
- `waCheckAnd_wp`, `waCheckXor_wp`, `waCheckIte_wp`, `waCheckFa_wp`
- `waCheckAddSub_wp`, `waCheckCmp_wp`, `waCheckEq_wp`, `waCheckShift_wp`, `waCheckMul_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. Unaligned `u32` Load & Bitvector Arithmetic Helpers -/

theorem bv32_ofUInt8_eq (b : UInt8) :
    b.toUInt32.toBitVec = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide))]

theorem rdU32At_toBitVec_eq {bs : List UInt8} {off : Nat} (hoff : off + 4 ≤ bs.length) :
    (rdU32At bs off).toBitVec =
      BitVec.ofNat 32 (bs[off]'(by omega)).toNat |||
      (BitVec.ofNat 32 (bs[off + 1]'(by omega)).toNat <<< 8) |||
      (BitVec.ofNat 32 (bs[off + 2]'(by omega)).toNat <<< 16) |||
      (BitVec.ofNat 32 (bs[off + 3]'(by omega)).toNat <<< 24) := by
  unfold rdU32At
  simp only [hoff, ↓reduceDIte, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, bv32_ofUInt8_eq]
  have hs8 (x : BitVec 32) : x <<< (UInt32.toBitVec 8 % 32) = x <<< 8 := rfl
  have hs16 (x : BitVec 32) : x <<< (UInt32.toBitVec 16 % 32) = x <<< 16 := rfl
  have hs24 (x : BitVec 32) : x <<< (UInt32.toBitVec 24 % 32) = x <<< 24 := rfl
  rw [hs8, hs16, hs24]

theorem loadVal_u32_At {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 off) = some (rdU32At bs off).toBitVec := by
  rw [rdU32At_toBitVec_eq hoff]
  exact loadVal_bytes_u32 hoff hlen hm

theorem loadVal_u32_At_zero {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal m i32 base = some (rdU32At bs 0).toBitVec := by
  simpa using loadVal_u32_At (off := 0) hoff hlen hm

theorem bv64_add_ofNat (a : BitVec 64) {x y : Nat} (hxy : x + y < 2 ^ 64) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right x y) hxy),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left y x) hxy),
    Nat.mod_eq_of_lt hxy]

theorem bv64_ofNat_add {x y : Nat} (hxy : x + y < 2 ^ 64) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right x y) hxy),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left y x) hxy),
    Nat.mod_eq_of_lt hxy]

theorem bv64_add_lit (a : BitVec 64) (x y : Nat) (hxy : x + y < 2 ^ 64) :
    a + BitVec.ofNat 64 x + OfNat.ofNat y = a + BitVec.ofNat 64 (x + y) := bv64_add_ofNat a hxy
theorem bv64_lit_add (a : BitVec 64) (x y : Nat) (hxy : x + y < 2 ^ 64) :
    a + OfNat.ofNat x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := bv64_add_ofNat a hxy
theorem bv64_ofNat_add_lit (x y : Nat) (hxy : x + y < 2 ^ 64) :
    BitVec.ofNat 64 x + OfNat.ofNat y = BitVec.ofNat 64 (x + y) := bv64_ofNat_add hxy
theorem bv64_lit_add_ofNat (x y : Nat) (hxy : x + y < 2 ^ 64) :
    OfNat.ofNat x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := bv64_ofNat_add hxy

theorem bv64_sub_ofNat {x y : Nat} (hyx : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  have hy : y < 2 ^ 64 := Nat.lt_of_le_of_lt hyx hx
  have hsub : x - y < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le x y) hx
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hsub,
    Nat.add_comm (2 ^ 64 - y) x, ← Nat.add_sub_assoc (Nat.le_of_lt hy),
    Nat.add_comm x (2 ^ 64), Nat.add_sub_assoc hyx, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]

theorem bv64_sub_lit (x y : Nat) (hyx : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - OfNat.ofNat y = BitVec.ofNat 64 (x - y) := bv64_sub_ofNat hyx hx

theorem bv64_mul_ofNat {x y : Nat} (hxy : x * y < 2 ^ 64) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hxy]

theorem bv64_mul_lit (x y : Nat) (hxy : x * y < 2 ^ 64) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x * OfNat.ofNat y = BitVec.ofNat 64 (x * y) := bv64_mul_ofNat hxy hx hy

theorem bv64_shl_nat {n s : Nat} (hn : n * 2 ^ s < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< s) = BitVec.ofNat 64 (n * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (Nat.pow_pos (by decide))) hn),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hn]

theorem bv64_shl_bv {n s : Nat} (hs : s < 64) (hn : n * 2 ^ s < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< (BitVec.ofNat 64 s % 64)) = BitVec.ofNat 64 (n * 2 ^ s) := by
  have hmod : (BitVec.ofNat 64 s % 64).toNat = s := by
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hs (by decide)), Nat.mod_eq_of_lt hs]
  change (BitVec.ofNat 64 n <<< (BitVec.ofNat 64 s % 64).toNat) = BitVec.ofNat 64 (n * 2 ^ s)
  rw [hmod]
  exact bv64_shl_nat hn

theorem bv64_shr_nat {n s : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> s) = BitVec.ofNat 64 (n / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem bv64_and_1 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& (1 : BitVec 64)) = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt n Nat.zero_lt_two) (by decide))]

theorem bv64_ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
theorem bv64_ult_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (OfNat.ofNat y) = decide (x < y) := bv64_ult_ofNat hx hy
theorem bv64_ule_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (BitVec.ofNat 64 y) = decide (x ≤ y) := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
theorem bv64_ule_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (OfNat.ofNat y) = decide (x ≤ y) := bv64_ule_ofNat hx hy
theorem bv64_lit_ule {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (OfNat.ofNat x : BitVec 64).ule (BitVec.ofNat 64 y) = decide (x ≤ y) := bv64_ule_ofNat hx hy
theorem bv64_ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y :=
  ⟨fun h => by
    have h2 := congrArg BitVec.toNat h
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2; exact h2,
   fun h => h ▸ rfl⟩
theorem bv64_ofNat_eq_lit_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x = OfNat.ofNat y) ↔ x = y := bv64_ofNat_eq_iff hx hy
theorem bv64_8mul_toNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 (8 * (BitVec.ofNat 64 n).toNat) = BitVec.ofNat 64 (8 * n) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
theorem extuw_toBitVec (w : UInt32) :
    BitVec.setWidth 64 w.toBitVec = BitVec.ofNat 64 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
theorem bv32_ushr1_eq (w : UInt32) : (w.toBitVec >>> 1) = (w >>> 1).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec,
    UInt32.toNat_shiftRight]; rfl
theorem bv32_xor1_eq (w : UInt32) : (w.toBitVec ^^^ 1) = (w ^^^ 1).toBitVec := rfl
theorem bv32_xor0_eq (w : UInt32) : (w.toBitVec ^^^ 0) = w.toBitVec := by simp
theorem bv32_and1_eq (w : UInt32) : (w.toBitVec &&& 1) = (w &&& 1).toBitVec := rfl
theorem bv32_eq_iff (a b : UInt32) : a.toBitVec = b.toBitVec ↔ a = b :=
  ⟨fun h => by cases a; cases b; congr, fun h => h ▸ rfl⟩

theorem stepCall {Γ : Env} {as bs rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} (P : Post bs)
    (hcall : Γ f as bs (vals args) m P X) (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m :=
  ⟨P, X, hcall, hk, fun _ _ _ _ hx => hx⟩

theorem bv64_shl1 {n : Nat} (hn : 2 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< 1) = BitVec.ofNat 64 (2 * n) := by
  simpa [Nat.mul_comm] using bv64_shl_nat (n := n) (s := 1) (Nat.mul_comm n 2 ▸ hn)
theorem bv64_shl2 {n : Nat} (hn : 4 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< 2) = BitVec.ofNat 64 (4 * n) := by
  simpa [Nat.mul_comm] using bv64_shl_nat (n := n) (s := 2) (Nat.mul_comm n 4 ▸ hn)
theorem bv64_shl4 {n : Nat} (hn : 16 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< 4) = BitVec.ofNat 64 (16 * n) := by
  simpa [Nat.mul_comm] using bv64_shl_nat (n := n) (s := 4) (Nat.mul_comm n 16 ▸ hn)
theorem bv64_shl5 {n : Nat} (hn : 32 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< 5) = BitVec.ofNat 64 (32 * n) := by
  simpa [Nat.mul_comm] using bv64_shl_nat (n := n) (s := 5) (Nat.mul_comm n 32 ▸ hn)

theorem forall_lt_succ {P : Nat → Prop} {j : Nat} (hPrev : ∀ k < j, P k) (hCur : P j) :
    ∀ k < j + 1, P k := fun k hk =>
  if h : k < j then hPrev k h
  else (Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt h)) ▸ hCur

theorem wp_load_u32_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a base : BitVec 64} {bs : List UInt8} {off : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} {k : BitVec 32 → Expr Val Cont rs}
    (ha : a = base + BitVec.ofNat 64 off) (hoff : off + 4 ≤ bs.length)
    (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) (hk : wp Γ Q X (k (rdU32At bs off).toBitVec) m) :
    wp Γ Q X (.load i32 (.var a) k) m :=
  ⟨_, ha ▸ loadVal_u32_At hoff hlen hm, hk⟩

theorem wp_load_u32_zero {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 32 → Expr Val Cont rs}
    (hoff : 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) (hk : wp Γ Q X (k (rdU32At bs 0).toBitVec) m) :
    wp Γ Q X (.load i32 (.var base) k) m :=
  ⟨_, loadVal_u32_At_zero hoff hlen hm, hk⟩

theorem wp_jnz_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {c : Bool} {t : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (ht : c = true → wp Γ Q X t m) :
    wp Γ Q X (.jnz (.var c) t (.ret (.imm 0, ()))) m :=
  ⟨ht, fun _ => h0⟩

theorem wp_jnz_eq_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (ht : a = b → wp Γ Q X t m) :
    wp Γ Q X (.jnz (.var (a == b)) t (.ret (.imm 0, ()))) m :=
  ⟨fun h => ht (beq_iff_eq.mp h), fun _ => h0⟩

theorem wp_jnz_ret0_l {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {c : Bool} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (he : c = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz (.var c) (.ret (.imm 0, ())) e) m :=
  ⟨fun _ => h0, he⟩

theorem stepCall_nz {Γ : Env} {as : List Ty} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {P : Prop} {k : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m)
    (hcall : Γ f as [i64] (vals args) m
      (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ P))) X)
    (hk : P → wp Γ Q X k m) :
    wp Γ Q X (.call f (as := as) (bs := [i64]) args fun r =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var r.1, .imm 0, ())) fun b =>
        .jnz (.var b.1) (.ret (.imm 0, ())) k) m := by
  refine stepCall _ hcall fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1, hrc⟩ => ?_
  subst hm1; c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact h0
  · rcases hrc with rfl | ⟨rfl, hp⟩
    · exact absurd rfl hc
    · exact hk hp

theorem stepCall_tail {Γ : Env} {as : List Ty} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {P : Prop}
    (hcall : Γ f as [i64] (vals args) m
      (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ P))) X)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ (rc = 1#64 ∧ P)) → Q (rc, ()) m) :
    wp Γ Q X (.call f (as := as) (bs := [i64]) args fun r => .ret (.var r.1, ())) m :=
  stepCall _ hcall fun ⟨rc, ⟨⟩⟩ _ ⟨hm1, hrc⟩ => hm1 ▸ hk rc hrc

theorem nat_add1_lt_of_mod {j w : Nat} (hj : j + 1 < 2 ^ 64) (hw : w < 2 ^ 64)
    (h : (j + (1 : BitVec 64).toNat) % 2 ^ 64 < w % 2 ^ 64) : j + 1 < w := by
  rw [show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hw] at h
  exact h

theorem nat_add1_eq_of_not_mod {j w : Nat} (hj : j < w) (hw : w < 2 ^ 64)
    (h : ¬ (j + (1 : BitVec 64).toNat) % 2 ^ 64 < w % 2 ^ 64) : j + 1 = w := by
  rw [show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj hw),
    Nat.mod_eq_of_lt hw] at h
  exact Nat.le_antisymm hj (Nat.le_of_not_lt h)

theorem wp_loop_inc1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {B : Cont []} {L : Cont [i64]} {j w : Nat} {P : Nat → Prop}
    (hj : j < w) (hw : w < 2 ^ 64)
    (hL : ∀ rem xs m', rem < w - j →
      (match xs with
       | (jv, ()) => ∃ j', j' < w ∧ rem = w - j' ∧ jv = BitVec.ofNat 64 j' ∧ m = m' ∧ P j') →
      L xs m')
    (hB : ∀ xs m', (match xs with | () => m = m' ∧ P w) → B xs m')
    (hP : P (j + 1)) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 j), .imm 1, ())) fun j1 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var j1.1, .var (BitVec.ofNat 64 w), ())) fun more =>
        .jnz (.var more.1) (.jump L (.var j1.1, ())) (.jump B ())) m := by
  have hj1 : j + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hj hw
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound
    exact hL (w - (j + 1)) _ m (Nat.sub_lt_sub_left hj (Nat.lt_succ_self j))
      ⟨j + 1, nat_add1_lt_of_mod hj1 hw hc, rfl, bv64_ofNat_add_lit j 1 hj1, rfl, hP⟩
  · c0_hfast_nogrp_nobound
    exact hB () m ⟨rfl, nat_add1_eq_of_not_mod hj hw hc ▸ hP⟩

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem lt_d {a b c : Nat} (h : a < b) (hd : decide (b ≤ c) = true) : a < c :=
  Nat.lt_of_lt_of_le h (d_true hd)
private theorem le_d {a b c : Nat} (hd : decide (a ≤ b) = true) (h : b ≤ c) : a ≤ c :=
  Nat.le_trans (d_true hd) h
private theorem mul_lt_d (k : Nat) {a b c : Nat} (h : a ≤ b) (hd : decide (k * b < c) = true) :
    k * a < c := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k h) (d_true hd)
private theorem eq_bv64_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : decide (y < 2 ^ 64) = true)
    (h : BitVec.ofNat 64 x = OfNat.ofNat y) : x = y := (bv64_ofNat_eq_lit_iff hx (d_true hy)).mp h
private theorem ne_bv64_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : decide (y < 2 ^ 64) = true)
    (h : BitVec.ofNat 64 x ≠ OfNat.ofNat y) : x ≠ y :=
  fun e => h ((bv64_ofNat_eq_lit_iff hx (d_true hy)).mpr e)
private theorem pos_bv64_ne0 {x : Nat} (hx : x < 2 ^ 64)
    (h : BitVec.ofNat 64 x ≠ OfNat.ofNat 0) : 0 < x := Nat.pos_of_ne_zero (ne_bv64_lit hx rfl h)
private theorem step_fit {off s j w len : Nat} (hj : j < w) (hfit : off + s * w ≤ len) :
    off + s * j + s ≤ len :=
  Nat.add_assoc off (s * j) s ▸
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_succ s j ▸ Nat.mul_le_mul_left s hj) off) hfit
private theorem step_lt64 {off s j w len : Nat} (hs : 0 < s) (hj : j < w)
    (hfit : off + s * w ≤ len) (hl : len ≤ 2 ^ 64) : off + s * j < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hs) (Nat.le_trans (step_fit hj hfit) hl)
private theorem fit0 {off m len : Nat} (hfit : off + m ≤ len) (hd : decide (4 ≤ m) = true) :
    off + 4 ≤ len := Nat.le_trans (Nat.add_le_add_left (d_true hd) off) hfit
private theorem mul_fit_le {off a b w len : Nat} (h : off + b * w ≤ len)
    (hd : decide (a ≤ b) = true) : off + a * w ≤ len :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right w (d_true hd)) off) h
private theorem mul_lt64_fit {b a c w len : Nat} (hw : 0 < w) (h : b + c * w ≤ len)
    (hl : len ≤ 2 ^ 64) (hd : decide (a < c) = true) : b + a * w < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (d_true hd) hw) b)
    (Nat.le_trans h hl)
private theorem add8_lt64 {x len : Nat} (h : x + 8 ≤ len) (hl : len ≤ 2 ^ 64) : x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) (Nat.le_trans h hl)
private theorem shift_aux_fit {b w j len : Nat} (hj : j < w) (h : b + 12 * w ≤ len) :
    b + 4 * w + 8 * j + 8 ≤ len := by
  have h1 := Nat.add_le_add_left (Nat.mul_succ 8 j ▸ Nat.mul_le_mul_left 8 hj) (4 * w)
  rw [← Nat.add_mul] at h1; rw [Nat.add_assoc, Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left h1 b) h
private theorem mul_add_eq (b a c w : Nat) : b + a * w + c * w = b + (a + c) * w := by
  rw [Nat.add_assoc, ← Nat.add_mul]
private theorem prev_step_fit {off s k w len : Nat} (hk : 0 < k) (hkle : k ≤ w)
    (hfit : off + s * w ≤ len) : off + s * (k - 1) + s ≤ len :=
  step_fit (Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.zero_lt_one) hkle) hfit
private theorem bv64_shl3 {n : Nat} (hn : 8 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< 3) = BitVec.ofNat 64 (8 * n) := by
  simpa [Nat.mul_comm] using bv64_shl_nat (n := n) (s := 3) (Nat.mul_comm n 8 ▸ hn)
private theorem bv64_mul_lit_comm (x k : Nat) (hx : x * k < 2 ^ 64) (hx64 : x < 2 ^ 64)
    (hk64 : decide (k < 2 ^ 64) = true) :
    BitVec.ofNat 64 x * OfNat.ofNat k = BitVec.ofNat 64 (k * x) := by
  rw [bv64_mul_lit x k hx hx64 (d_true hk64), Nat.mul_comm]
private theorem packed2_shr_and {w sb : Nat} (hw : w < 2 ^ 32) (hsb : sb < 2) :
    (BitVec.ofNat 64 (2 * w + sb) >>> 1) = BitVec.ofNat 64 w ∧
    (BitVec.ofNat 64 (2 * w + sb) &&& 1) = BitVec.ofNat 64 sb := by
  have hlt : 2 * w + sb < 2 ^ 64 := Nat.lt_of_lt_of_le
    (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hw Nat.zero_lt_two) hsb) (by decide)
  exact ⟨by rw [bv64_shr_nat hlt, show (2 ^ 1 : Nat) = 2 from rfl, Nat.mul_add_div Nat.zero_lt_two,
      Nat.div_eq_of_lt hsb, Nat.add_zero],
    by rw [bv64_and_1 hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt hsb]⟩
private theorem wp_load_u32_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a wit : BitVec 64} {bs : List UInt8} {base lim : Nat} (off : Nat) {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont rs} (ha : a = wit + BitVec.ofNat 64 base)
    (hfit : base + lim ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hd : decide (off + 4 ≤ lim) = true)
    (hm : (Eq (bs.At wit) ⋆ R) m) (hk : wp Γ Q X (k (rdU32At bs (base + off)).toBitVec) m) :
    wp Γ Q X (.load i32 (.var (a + OfNat.ofNat off)) k) m :=
  wp_load_u32_eq (by
    rw [ha, bv64_add_lit wit base off (Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (d_true hd)) base)
      (Nat.le_trans hfit hlen))])
    (Nat.add_assoc base off 4 ▸ Nat.le_trans (Nat.add_le_add_left (d_true hd) base) hfit) hlen hm hk
private theorem wp_load_u32_shl2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a wit : BitVec 64} {bs : List UInt8} {off j w : Nat} {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont rs} (ha : a = wit + BitVec.ofNat 64 off) (hj : j < w)
    (hfit : off + 4 * w ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At wit) ⋆ R) m) (hk : wp Γ Q X (k (rdU32At bs (off + 4 * j)).toBitVec) m) :
    wp Γ Q X (.load i32 (.var (a + (BitVec.ofNat 64 j <<< 2))) k) m := by
  have h4 := step_lt64 (by decide : 0 < 4) hj hfit hlen
  exact wp_load_u32_eq
    (by rw [ha, bv64_shl2 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h4), bv64_add_ofNat wit h4])
    (step_fit hj hfit) hlen hm hk
private theorem wp_load_u32_shl2_idx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a idxV wit : BitVec 64} {bs : List UInt8} {off j w : Nat} {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont rs} (ha : a = wit + BitVec.ofNat 64 off)
    (hi : idxV = BitVec.ofNat 64 j) (hj : j < w) (hfit : off + 4 * w ≤ bs.length)
    (hlen : bs.length ≤ 2 ^ 64) (hm : (Eq (bs.At wit) ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At bs (off + 4 * j)).toBitVec) m) :
    wp Γ Q X (.load i32 (.var (a + (idxV <<< 2))) k) m :=
  hi ▸ wp_load_u32_shl2 ha hj hfit hlen hm hk

private theorem wp_ret_eq32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {P : Prop}
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ (rc = 1#64 ∧ P)) → Q (rc, ()) m)
    (hP : a.val = b.val → P) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (a, b, ())) fun r =>
      .let_ (Op.mk (.select i64) (.var r.1, .imm 1, .imm 0, ())) fun o =>
        .ret (.var o.1, ())) m := by
  c0_hfast_nogrp_nobound
  by_cases h : a.val = b.val
  · simp only [h, beq_self_eq_true, ↓reduceIte]; exact hQ 1#64 (Or.inr ⟨rfl, hP h⟩)
  · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
    exact hQ 0#64 (Or.inl rfl)

private theorem wp_ret_eq32_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {P : Prop}
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ (rc = 1#64 ∧ P)) → Q (rc, ()) m)
    (hP : a = b → P) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var a, .var b, ())) fun r =>
      .let_ (Op.mk (.select i64) (.var r.1, .imm 1, .imm 0, ())) fun o =>
        .ret (.var o.1, ())) m :=
  wp_ret_eq32 hQ hP

local fc_recipe! split_ret0 := "
  c0_hsplit_nobound
  rotate_left
  · c0_hfast_nogrp_nobound; exact hRet0"

/-! ## 2. Raw Byte-Level `WAG1` / `CEC2` Gate Predicates & Bridge to `Check*Lit` -/

/-- Number of non-gate AIG nodes (`nPi + 1` for `CEC2`, `nI + nL + 1` for `WAG1`). -/
@[expose] def aigHdrAtoms (aigBs : List UInt8) : Nat :=
  if rdU32At aigBs 0 = cec2Magic then (rdU32At aigBs 8).toNat + 1
  else (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat + 1

/-- Number of AIG AND gates (`nGates` at offset `12` for `CEC2`, `16` for `WAG1`). -/
@[expose] def aigHdrGates (aigBs : List UInt8) : Nat :=
  if rdU32At aigBs 0 = cec2Magic then (rdU32At aigBs 12).toNat
  else (rdU32At aigBs 16).toNat

/-- Unified gate-array well-formedness supporting BOTH `WAG1` and `CEC2` buffers. -/
@[expose] def AigGatesWf (aigBs : List UInt8) : Prop :=
  20 ≤ aigBs.length ∧
  aigBs.length ≤ 2 ^ 64 ∧
  aigHdrAtoms aigBs + aigHdrGates aigBs < 0x04000000 ∧
  20 + 8 * aigHdrGates aigBs ≤ aigBs.length

/-- Well-formed `WAG1` header + exact length invariant. -/
@[expose] def AigBufWf (aigBs : List UInt8) : Prop :=
  20 ≤ aigBs.length ∧
  aigBs.length ≤ 2 ^ 64 ∧
  let nI := (rdU32At aigBs 4).toNat
  let nL := (rdU32At aigBs 8).toNat
  let nO := (rdU32At aigBs 12).toNat
  let nG := (rdU32At aigBs 16).toNat
  nI + nL + 1 + nG < 0x04000000 ∧
  nO ≤ 1048576 ∧
  aigBs.length = 20 + 8 * nG + 4 * nL + 4 * nO ∧
  rdU32At aigBs 0 = wag1Magic

theorem wag1Magic_ne_cec2Magic : wag1Magic ≠ cec2Magic := by decide

theorem aigHdrAtoms_wag1 {aigBs : List UInt8} (h : rdU32At aigBs 0 = wag1Magic) :
    aigHdrAtoms aigBs = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat + 1 := by
  unfold aigHdrAtoms; rw [h, ite_eq_right wag1Magic_ne_cec2Magic]

theorem aigHdrGates_wag1 {aigBs : List UInt8} (h : rdU32At aigBs 0 = wag1Magic) :
    aigHdrGates aigBs = (rdU32At aigBs 16).toNat := by
  unfold aigHdrGates; rw [h, ite_eq_right wag1Magic_ne_cec2Magic]

theorem aigHdrAtoms_cec2 {aigBs : List UInt8} (h : rdU32At aigBs 0 = cec2Magic) :
    aigHdrAtoms aigBs = (rdU32At aigBs 8).toNat + 1 := by
  unfold aigHdrAtoms; rw [ite_eq_left h]

theorem aigHdrGates_cec2 {aigBs : List UInt8} (h : rdU32At aigBs 0 = cec2Magic) :
    aigHdrGates aigBs = (rdU32At aigBs 12).toNat := by
  unfold aigHdrGates; rw [ite_eq_left h]

theorem AigBufWf.toAigGatesWf {aigBs : List UInt8} (h : AigBufWf aigBs) : AigGatesWf aigBs := by
  rcases h with ⟨h20, h64, hTot, _, hLen, hMag⟩
  refine ⟨h20, h64, ?_, ?_⟩
  · rw [aigHdrAtoms_wag1 hMag, aigHdrGates_wag1 hMag]; exact hTot
  · rw [aigHdrGates_wag1 hMag, hLen]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Raw byte-level `CheckAndLit` over either `WAG1` or `CEC2` `aigBs`. -/
@[expose] def CheckAndRaw (aigBs : List UInt8) (res a b : UInt32) : Prop :=
  let nAtoms := aigHdrAtoms aigBs
  let total := nAtoms + aigHdrGates aigBs
  (a >>> 1).toNat < total ∧
  (b >>> 1).toNat < total ∧
  if a = 0 ∨ b = 0 then res = 0
  else if a = 1 then res = b
  else if b = 1 then res = a
  else if a = b then res = a
  else if a = (b ^^^ 1) then res = 0
  else
    (res &&& 1) = 0 ∧
    let nd := (res >>> 1).toNat
    nAtoms ≤ nd ∧ nd < total ∧
    let gl := rdU32At aigBs (20 + 8 * (nd - nAtoms))
    let gr := rdU32At aigBs (20 + 8 * (nd - nAtoms) + 4)
    (gl = a ∧ gr = b) ∨ (gl = b ∧ gr = a)

/-- Raw byte-level `CheckOrLit` over `aigBs`. -/
@[expose] def CheckOrRaw (aigBs : List UInt8) (res a b : UInt32) : Prop :=
  CheckAndRaw aigBs (res ^^^ 1) (a ^^^ 1) (b ^^^ 1)

/-- Raw byte-level `CheckXorLit` over `aigBs`. -/
@[expose] def CheckXorRaw (aigBs : List UInt8) (res a b w1 w2 : UInt32) : Prop :=
  CheckAndRaw aigBs w1 a b ∧ CheckAndRaw aigBs w2 (a ^^^ 1) (b ^^^ 1) ∧
  CheckAndRaw aigBs res (w1 ^^^ 1) (w2 ^^^ 1)

/-- Raw byte-level `CheckIteLit` over `aigBs`. -/
@[expose] def CheckIteRaw (aigBs : List UInt8) (res c t f w1 w2 : UInt32) : Prop :=
  (t = f ∧ res = t ∧ (t >>> 1).toNat < aigHdrAtoms aigBs + aigHdrGates aigBs) ∨
  (CheckAndRaw aigBs w1 c t ∧ CheckAndRaw aigBs w2 (c ^^^ 1) f ∧ CheckOrRaw aigBs res w1 w2)

/-- Raw byte-level `CheckFaLit` over `aigBs`. -/
@[expose] def CheckFaRaw (aigBs : List UInt8)
    (sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32) : Prop :=
  CheckXorRaw aigBs axb a b w1 w2 ∧
  CheckXorRaw aigBs sum axb cin w3 w4 ∧
  CheckAndRaw aigBs ab a b ∧
  CheckAndRaw aigBs cAxb axb cin ∧
  CheckOrRaw aigBs cout ab cAxb

theorem checkAndRaw_to_aig {aigBs : List UInt8} {g : Aig}
    (hA : g.A + 1 = aigHdrAtoms aigBs) (hG : g.nodes.size = aigHdrGates aigBs)
    (hNd : ∀ i (hi : i < g.nodes.size),
      g.nodes[i] = (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4)))
    {res a b : UInt32} (h : CheckAndRaw aigBs res a b) : CheckAndLit g res a b := by
  dsimp only [CheckAndRaw] at h
  dsimp only [CheckAndLit]
  refine ⟨by rw [hA, hG]; exact h.1, by rw [hA, hG]; exact h.2.1, ?_⟩
  have hb := h.2.2
  by_cases h0 : a = 0 ∨ b = 0
  · simp only [h0, ↓reduceIte] at hb ⊢; exact hb
  · simp only [h0, ↓reduceIte] at hb ⊢
    by_cases ha1 : a = 1
    · simp only [ha1, ↓reduceIte] at hb ⊢; exact hb
    · simp only [ha1, ↓reduceIte] at hb ⊢
      by_cases hb1 : b = 1
      · simp only [hb1, ↓reduceIte] at hb ⊢; exact hb
      · simp only [hb1, ↓reduceIte] at hb ⊢
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte] at hb ⊢; exact hb
        · simp only [hab, ↓reduceIte] at hb ⊢
          by_cases hinv : a = (b ^^^ 1)
          · simp only [hinv, ↓reduceIte] at hb ⊢; exact hb
          · simp only [hinv, ↓reduceIte] at hb ⊢
            rcases hb with ⟨heven, hge, hlt, hpair⟩
            rw [← hA] at hge; rw [← hA, ← hG] at hlt
            have hidx : (res >>> 1).toNat - (g.A + 1) < g.nodes.size :=
              Nat.sub_lt_left_of_lt_add hge (Nat.add_comm _ _ ▸ hlt)
            refine ⟨heven, hge, hidx, ?_⟩
            rw [hNd _ hidx]; simpa [← hA] using hpair

theorem checkAndRaw_to_lit {aigBs : List UInt8} {g : AigerSeq} (hv : WagAigView aigBs g)
    {res a b : UInt32} (h : CheckAndRaw aigBs res a b) :
    CheckAndLit g.toAig res a b :=
  checkAndRaw_to_aig
    (by dsimp only [AigerSeq.toAig]; rw [aigHdrAtoms_wag1 hv.magic_eq, hv.i_eq, hv.l_eq])
    (by dsimp only [AigerSeq.toAig]; rw [aigHdrGates_wag1 hv.magic_eq, hv.ands_sz, hv.a_eq])
    (fun i hi => by
      dsimp only [AigerSeq.toAig] at hi ⊢
      exact hv.ands_eq i (by rw [← hv.ands_sz]; exact hi)) h

theorem checkOrRaw_to_lit {aigBs : List UInt8} {g : AigerSeq} (hv : WagAigView aigBs g)
    {res a b : UInt32} (h : CheckOrRaw aigBs res a b) :
    CheckOrLit g.toAig res a b :=
  checkAndRaw_to_lit hv h

theorem checkXorRaw_to_lit {aigBs : List UInt8} {g : AigerSeq} (hv : WagAigView aigBs g)
    {res a b w1 w2 : UInt32} (h : CheckXorRaw aigBs res a b w1 w2) :
    CheckXorLit g.toAig res a b w1 w2 :=
  ⟨checkAndRaw_to_lit hv h.1, checkAndRaw_to_lit hv h.2.1, checkAndRaw_to_lit hv h.2.2⟩

theorem checkIteRaw_to_lit {aigBs : List UInt8} {g : AigerSeq} (hv : WagAigView aigBs g)
    {res c t f w1 w2 : UInt32} (h : CheckIteRaw aigBs res c t f w1 w2) :
    CheckIteLit g.toAig res c t f w1 w2 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    rw [aigHdrAtoms_wag1 hv.magic_eq, aigHdrGates_wag1 hv.magic_eq] at h3
    refine ⟨h1, h2, ?_⟩
    dsimp only [AigerSeq.toAig]
    rw [hv.ands_sz, ← hv.i_eq, ← hv.l_eq, ← hv.a_eq]; exact h3
  · right
    exact ⟨checkAndRaw_to_lit hv h1, checkAndRaw_to_lit hv h2, checkOrRaw_to_lit hv h3⟩

theorem checkFaRaw_to_lit {aigBs : List UInt8} {g : AigerSeq} (hv : WagAigView aigBs g)
    {sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32}
    (h : CheckFaRaw aigBs sum cout a b cin w1 w2 axb w3 w4 ab cAxb) :
    CheckFaLit g.toAig sum cout a b cin w1 w2 axb w3 w4 ab cAxb :=
  ⟨checkXorRaw_to_lit hv h.1, checkXorRaw_to_lit hv h.2.1, checkAndRaw_to_lit hv h.2.2.1,
   checkAndRaw_to_lit hv h.2.2.2.1, checkOrRaw_to_lit hv h.2.2.2.2⟩

/-- Lift `CheckAndRaw` on a `CEC2` buffer directly to `CheckAndLit origProb.orig`. -/
theorem checkAndRaw_to_cec_lit {cecBs : List UInt8} {p : CecProb}
    (hParse : parseCecProb cecBs = some p) {res a b : UInt32} (h : CheckAndRaw cecBs res a b) :
    CheckAndLit p.orig res a b := by
  have hL := parseCecProb_layout hParse
  exact checkAndRaw_to_aig
    (by rw [aigHdrAtoms_cec2 hL.magic_eq, hL.nPi_eq])
    (by rw [aigHdrGates_cec2 hL.magic_eq, hL.nGates_eq])
    (fun i hi => hL.gates_eq i hi) h

theorem checkOrRaw_to_cec_lit {cecBs : List UInt8} {p : CecProb}
    (hParse : parseCecProb cecBs = some p) {res a b : UInt32} (h : CheckOrRaw cecBs res a b) :
    CheckOrLit p.orig res a b :=
  checkAndRaw_to_cec_lit hParse h

theorem checkXorRaw_to_cec_lit {cecBs : List UInt8} {p : CecProb}
    (hParse : parseCecProb cecBs = some p) {res a b w1 w2 : UInt32}
    (h : CheckXorRaw cecBs res a b w1 w2) :
    CheckXorLit p.orig res a b w1 w2 :=
  ⟨checkAndRaw_to_cec_lit hParse h.1, checkAndRaw_to_cec_lit hParse h.2.1,
   checkAndRaw_to_cec_lit hParse h.2.2⟩

theorem checkIteRaw_to_cec_lit {cecBs : List UInt8} {p : CecProb}
    (hParse : parseCecProb cecBs = some p) {res c t f w1 w2 : UInt32}
    (h : CheckIteRaw cecBs res c t f w1 w2) :
    CheckIteLit p.orig res c t f w1 w2 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    have hL := parseCecProb_layout hParse
    rw [aigHdrAtoms_cec2 hL.magic_eq, aigHdrGates_cec2 hL.magic_eq] at h3
    refine ⟨h1, h2, ?_⟩
    rw [← hL.nPi_eq, ← hL.nGates_eq]; exact h3
  · right
    exact ⟨checkAndRaw_to_cec_lit hParse h1, checkAndRaw_to_cec_lit hParse h2,
      checkOrRaw_to_cec_lit hParse h3⟩

theorem checkFaRaw_to_cec_lit {cecBs : List UInt8} {p : CecProb}
    (hParse : parseCecProb cecBs = some p)
    {sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32}
    (h : CheckFaRaw cecBs sum cout a b cin w1 w2 axb w3 w4 ab cAxb) :
    CheckFaLit p.orig sum cout a b cin w1 w2 axb w3 w4 ab cAxb :=
  ⟨checkXorRaw_to_cec_lit hParse h.1, checkXorRaw_to_cec_lit hParse h.2.1,
   checkAndRaw_to_cec_lit hParse h.2.2.1, checkAndRaw_to_cec_lit hParse h.2.2.2.1,
   checkOrRaw_to_cec_lit hParse h.2.2.2.2⟩

/-! ## 3. `wa_check_and`, `wa_check_xor`, `wa_check_ite`, `wa_check_fa` -/

@[expose] def waCheckAndSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (aig, res, a, b, ()) m Q _ =>
    ∃ (aigBs : List UInt8) (R : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      (Eq (aigBs.At aig) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckAndRaw aigBs (UInt32.ofBitVec res) (UInt32.ofBitVec a) (UInt32.ofBitVec b))) →
        Q (rc, ()) m)

private theorem aigHdr_select_eq {aigBs : List UInt8} :
    (if ((rdU32At aigBs 0).toBitVec == 843269443) = true then (0 : BitVec 32)
      else (rdU32At aigBs 4).toBitVec).setWidth 64 +
    (rdU32At aigBs 8).toBitVec.setWidth 64 + 1 = BitVec.ofNat 64 (aigHdrAtoms aigBs) ∧
    (if ((rdU32At aigBs 0).toBitVec == 843269443) = true then (rdU32At aigBs 12).toBitVec
      else (rdU32At aigBs 16).toBitVec).setWidth 64 = BitVec.ofNat 64 (aigHdrGates aigBs) := by
  have h4Lt := (rdU32At aigBs 4).toNat_lt
  have h8Lt := (rdU32At aigBs 8).toNat_lt
  by_cases hC : rdU32At aigBs 0 = cec2Magic
  · have hEq : ((rdU32At aigBs 0).toBitVec == 843269443) = true := by rw [hC]; rfl
    simp only [hEq, ↓reduceIte, extuw_toBitVec, aigHdrAtoms_cec2 hC, aigHdrGates_cec2 hC]
    exact ⟨by rw [show (0 : BitVec 32).setWidth 64 = 0#64 from rfl, BitVec.zero_add,
        bv64_ofNat_add_lit _ 1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h8Lt 1) (by decide))],
      trivial⟩
  · have hNe : ((rdU32At aigBs 0).toBitVec == 843269443) = false :=
      beq_eq_false_iff_ne.mpr fun h => hC ((bv32_eq_iff _ cec2Magic).mp h)
    have h48 : (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat < 2 ^ 33 :=
      Nat.add_lt_add h4Lt h8Lt
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, extuw_toBitVec, aigHdrAtoms, aigHdrGates, hC]
    exact ⟨by rw [bv64_ofNat_add (lt_d h48 rfl),
        bv64_ofNat_add_lit _ 1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h48 1) (by decide))],
      trivial⟩

private theorem aigHdr_toNat_eq {aigBs : List UInt8} :
    BitVec.toNat (if (rdU32At aigBs 0).toBitVec = 843269443 then (0 : BitVec 32)
      else (rdU32At aigBs 4).toBitVec) + (rdU32At aigBs 8).toBitVec.toNat +
      (1 : BitVec 64).toNat = aigHdrAtoms aigBs ∧
    BitVec.toNat (if (rdU32At aigBs 0).toBitVec = 843269443 then (rdU32At aigBs 12).toBitVec
      else (rdU32At aigBs 16).toBitVec) = aigHdrGates aigBs := by
  by_cases hC : rdU32At aigBs 0 = cec2Magic
  · have hEq : (rdU32At aigBs 0).toBitVec = 843269443 := by rw [hC]; rfl
    simp only [hEq, ↓reduceIte, aigHdrAtoms_cec2 hC, aigHdrGates_cec2 hC,
      UInt32.toNat_toBitVec, show (0 : BitVec 32).toNat = 0 from rfl,
      show (1 : BitVec 64).toNat = 1 from rfl, Nat.zero_add, and_self]
  · have hNe : (rdU32At aigBs 0).toBitVec ≠ 843269443 := fun h =>
      hC ((bv32_eq_iff _ cec2Magic).mp h)
    simp only [hNe, ↓reduceIte, aigHdrAtoms, aigHdrGates, hC,
      UInt32.toNat_toBitVec, show (1 : BitVec 64).toNat = 1 from rfl, and_self]

theorem waCheckAnd_wp (Γ : Env) :
    ∀ xs m Q X, waCheckAndSpec xs m Q X → Func.wp Γ waCheckAndBody xs m Q X := by
  rintro ⟨aig, res, a, b, ⟨⟩⟩ m Q X ⟨aigBs, R, hWf, hm, hQ⟩
  rcases hWf with ⟨h20, h64, hTot, hLen⟩
  let nAtoms := aigHdrAtoms aigBs; let nG := aigHdrGates aigBs; let total := nAtoms + nG
  let rU := UInt32.ofBitVec res; let aU := UInt32.ofBitVec a; let bU := UInt32.ofBitVec b
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hTot64 : total < 2 ^ 64 := lt_d hTot rfl
  have hNat64 : nAtoms < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hTot64
  have hSel := aigHdr_select_eq (aigBs := aigBs); have hNat := aigHdr_toNat_eq (aigBs := aigBs)
  dsimp only [Func.wp, waCheckAndBody]
  refine wp_load_u32_zero (le_d rfl h20) h64 hm ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (le_d rfl h20) h64 hm ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (le_d rfl h20) h64 hm ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (le_d rfl h20) h64 hm ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 16) rfl (le_d rfl h20) h64 hm ?_
  frecipe split_ret0
  have haBd : (aU >>> 1).toNat < total := by
    rwa [hNat.1, hNat.2, show a = aU.toBitVec from rfl, bv32_ushr1_eq, UInt32.toNat_toBitVec,
      Nat.mod_eq_of_lt (lt_d (aU >>> 1).toNat_lt rfl), Nat.mod_eq_of_lt hTot64] at hc
  frecipe split_ret0
  have hbBd : (bU >>> 1).toNat < total := by
    rwa [hNat.1, hNat.2, show b = bU.toBitVec from rfl, bv32_ushr1_eq, UInt32.toNat_toBitVec,
      Nat.mod_eq_of_lt (lt_d (bU >>> 1).toNat_lt rfl), Nat.mod_eq_of_lt hTot64] at hc
  c0_hsplit_nobound
  · have ha0U : aU = 0 := (bv32_eq_iff aU 0).mp hc
    exact wp_ret_eq32 hQ fun hr => ⟨haBd, hbBd, by simp [ha0U, (bv32_eq_iff rU 0).mp hr, rU, aU]⟩
  have ha0U : aU ≠ 0 := fun h => hc ((bv32_eq_iff aU 0).mpr h)
  c0_hsplit_nobound
  · have hb0U : bU = 0 := (bv32_eq_iff bU 0).mp hc
    exact wp_ret_eq32 hQ fun hr => ⟨haBd, hbBd, by simp [hb0U, (bv32_eq_iff rU 0).mp hr, rU, bU]⟩
  have hb0U : bU ≠ 0 := fun h => hc ((bv32_eq_iff bU 0).mpr h)
  c0_hsplit_nobound
  · have ha1U : aU = 1 := (bv32_eq_iff aU 1).mp hc
    exact wp_ret_eq32 hQ fun hr =>
      ⟨haBd, hbBd, by simp [ha1U, hb0U, (bv32_eq_iff rU bU).mp hr, rU, aU, bU]⟩
  have ha1U : aU ≠ 1 := fun h => hc ((bv32_eq_iff aU 1).mpr h)
  c0_hsplit_nobound
  · have hb1U : bU = 1 := (bv32_eq_iff bU 1).mp hc
    exact wp_ret_eq32 hQ fun hr =>
      ⟨haBd, hbBd, by simp [ha0U, ha1U, hb1U, (bv32_eq_iff rU aU).mp hr, rU, aU, bU]⟩
  have hb1U : bU ≠ 1 := fun h => hc ((bv32_eq_iff bU 1).mpr h)
  c0_hsplit_nobound
  · have habU : aU = bU := (bv32_eq_iff aU bU).mp hc
    refine wp_ret_eq32 hQ fun hr => ⟨haBd, hbBd, ?_⟩
    rw [ite_eq_right (not_or.mpr ⟨ha0U, hb0U⟩), ite_eq_right ha1U, ite_eq_right hb1U,
      ite_eq_left habU]; exact (bv32_eq_iff rU aU).mp hr
  have habU : aU ≠ bU := fun h => hc ((bv32_eq_iff aU bU).mpr h)
  c0_hsplit_nobound
  · have hinvU : aU = bU ^^^ 1 := (bv32_eq_iff aU (bU ^^^ 1)).mp hc
    refine wp_ret_eq32 hQ fun hr => ⟨haBd, hbBd, ?_⟩
    rw [ite_eq_right (not_or.mpr ⟨ha0U, hb0U⟩), ite_eq_right ha1U, ite_eq_right hb1U,
      ite_eq_right habU, ite_eq_left hinvU]; exact (bv32_eq_iff rU 0).mp hr
  have hinvU : aU ≠ bU ^^^ 1 := fun h => hc ((bv32_eq_iff aU (bU ^^^ 1)).mpr h)
  frecipe split_ret0; have hevU : (rU &&& 1) = 0 := (bv32_eq_iff (rU &&& 1) 0).mp hc
  frecipe split_ret0
  have hgeN : nAtoms ≤ (rU >>> 1).toNat := by
    rwa [hNat.1, show res = rU.toBitVec from rfl, bv32_ushr1_eq, UInt32.toNat_toBitVec,
      Nat.mod_eq_of_lt hNat64, Nat.mod_eq_of_lt (lt_d (rU >>> 1).toNat_lt rfl)] at hc
  frecipe split_ret0
  have hltN : (rU >>> 1).toNat < total := by
    rwa [hNat.1, hNat.2, show res = rU.toBitVec from rfl, bv32_ushr1_eq, UInt32.toNat_toBitVec,
      Nat.mod_eq_of_lt (lt_d (rU >>> 1).toNat_lt rfl), Nat.mod_eq_of_lt hTot64] at hc
  let idx := (rU >>> 1).toNat - nAtoms
  have hIdxLt : idx < nG := Nat.sub_lt_left_of_lt_add hgeN hltN
  have hGpFit : 20 + 8 * idx + 8 ≤ aigBs.length := step_fit hIdxLt hLen
  have hGp64 : 20 + 8 * idx < 2 ^ 64 := step_lt64 (by decide : 0 < 8) hIdxLt hLen h64
  have hGp0 : aig + (20 : BitVec 64) +
      (((res >>> 1).setWidth 64 -
        ((if ((rdU32At aigBs 0).toBitVec == 843269443) = true then (0 : BitVec 32)
          else (rdU32At aigBs 4).toBitVec).setWidth 64 +
          (rdU32At aigBs 8).toBitVec.setWidth 64 + (1 : BitVec 64))) <<< 3) =
      aig + BitVec.ofNat 64 (20 + 8 * idx) := by
    rw [show res = rU.toBitVec from rfl, bv32_ushr1_eq, extuw_toBitVec, hSel.1,
      bv64_sub_ofNat (y := aigHdrAtoms aigBs) hgeN (lt_d (rU >>> 1).toNat_lt rfl),
      bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hGp64),
      bv64_lit_add aig 20 (8 * idx) hGp64]
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; exact hGp0) (fit0 hGpFit rfl) h64 hm ?_
  c0_hfast_nogrp_nobound; refine wp_load_u32_off 4 hGp0 hGpFit h64 rfl hm ?_
  let gl := rdU32At aigBs (20 + 8 * idx); let gr := rdU32At aigBs (20 + 8 * idx + 4)
  have hOkPair : ((gl = aU ∧ gr = bU) ∨ (gl = bU ∧ gr = aU)) → CheckAndRaw aigBs rU aU bU := by
    intro hp; refine ⟨haBd, hbBd, ?_⟩
    simp only [ha0U, hb0U, or_self, ↓reduceIte, ha1U, hb1U, habU, hinvU]
    exact ⟨hevU, hgeN, hltN, hp⟩
  have hSwapArm : wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var gl.toBitVec, .var b, ())) fun m2l =>
        .jnz (.var m2l.1)
          (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var gr.toBitVec, .var a, ())) fun m2r =>
            .let_ (Op.mk (.select i64) (.var m2r.1, .imm 1, .imm 0, ())) fun o2 =>
              .ret (.var o2.1, ()))
          (.ret (.imm 0, ()))) m := by
    frecipe split_ret0
    have hglB : gl = bU := (bv32_eq_iff gl bU).mp hc
    exact wp_ret_eq32 hQ fun hr => hOkPair (Or.inr ⟨hglB, (bv32_eq_iff gr aU).mp hr⟩)
  c0_hsplit_nobound
  · have hglA : gl = aU := (bv32_eq_iff gl aU).mp hc
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound
      exact hQ 1#64 (Or.inr ⟨rfl, hOkPair (Or.inl ⟨hglA, (bv32_eq_iff gr bU).mp hc⟩)⟩)
    · exact hSwapArm
  · exact hSwapArm

@[expose] def waCheckXorSpec : Spec [i64, i32, i32, i32, i32, i32] [i64] :=
  fun (aig, res, a, b, w1, w2, ()) m Q _ =>
    ∃ (aigBs : List UInt8) (R : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      (Eq (aigBs.At aig) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckXorRaw aigBs (UInt32.ofBitVec res) (UInt32.ofBitVec a) (UInt32.ofBitVec b)
            (UInt32.ofBitVec w1) (UInt32.ofBitVec w2))) →
        Q (rc, ()) m)

theorem waCheckXor_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckXorSpec xs m Q X → Func.wp Γ waCheckXorBody xs m Q X := by
  rintro ⟨aig, res, a, b, w1, w2, ⟨⟩⟩ m Q X ⟨aigBs, R, hWf, hm, hQ⟩
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, waCheckXorBody]
  refine stepCall_nz hRet0 (hAnd _ m _ X ⟨aigBs, R, hWf, hm, fun rc h => ⟨rfl, h⟩⟩) fun h1 => ?_
  c0_hfast_nogrp_nobound
  refine stepCall_nz hRet0 (hAnd _ m _ X ⟨aigBs, R, hWf, hm, fun rc h => ⟨rfl, h⟩⟩) fun h2 => ?_
  c0_hfast_nogrp_nobound
  exact stepCall_tail (hAnd _ m _ X ⟨aigBs, R, hWf, hm, fun rc h => ⟨rfl, h⟩⟩) fun rc h =>
    hQ rc (h.imp_right fun h3 => ⟨h3.1, h1, h2, h3.2⟩)

@[expose] def waCheckIteSpec : Spec [i64, i32, i32, i32, i32, i64] [i64] :=
  fun (aig, c, t, f, res, aux, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64) (auxOff : Nat) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      auxOff + 8 ≤ witBs.length ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckIteRaw aigBs (UInt32.ofBitVec res) (UInt32.ofBitVec c)
            (UInt32.ofBitVec t) (UInt32.ofBitVec f)
            (rdU32At witBs auxOff) (rdU32At witBs (auxOff + 4)))) →
        Q (rc, ()) m)

theorem waCheckIte_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckIteSpec xs m Q X → Func.wp Γ waCheckIteBody xs m Q X := by
  rintro ⟨aig, c, t, f, res, aux, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, auxOff, R1, R2, hWf, hwLen, hAuxFit, hAuxEq, hm1, hm2, hQ⟩
  let tU := UInt32.ofBitVec t; let fU := UInt32.ofBitVec f; let rU := UInt32.ofBitVec res
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, waCheckIteBody]
  c0_hsplit_nobound
  · have htfU : tU = fU := (bv32_eq_iff tU fU).mp hc
    frecipe split_ret0
    have hrtU : rU = tU := (bv32_eq_iff rU tU).mp hc
    rcases hWf with ⟨h20, h64, hTot, _⟩
    refine wp_load_u32_zero (le_d rfl h20) h64 hm1 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (off := 4) rfl (le_d rfl h20) h64 hm1 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (off := 8) rfl (le_d rfl h20) h64 hm1 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (off := 12) rfl (le_d rfl h20) h64 hm1 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (off := 16) rfl (le_d rfl h20) h64 hm1 ?_; c0_hfast_nogrp_nobound
    have hSel := aigHdr_select_eq (aigBs := aigBs)
    have hvtLt := (tU >>> 1).toNat_lt
    have hTot64 : aigHdrAtoms aigBs + aigHdrGates aigBs < 2 ^ 64 := lt_d hTot rfl
    rw [hSel.1, hSel.2, bv64_ofNat_add hTot64, show t = tU.toBitVec from rfl,
      bv32_ushr1_eq tU, extuw_toBitVec (tU >>> 1), bv64_ult_ofNat (lt_d hvtLt rfl) hTot64]
    by_cases hbd : (tU >>> 1).toNat < aigHdrAtoms aigBs + aigHdrGates aigBs
    · simp only [decide_eq_true hbd, ↓reduceIte]
      exact hQ 1#64 (Or.inr ⟨rfl, Or.inl ⟨htfU, hrtU, hbd⟩⟩)
    · simp only [decide_eq_false hbd, Bool.false_eq_true, ↓reduceIte]; exact hRet0
  · subst hAuxEq
    refine wp_load_u32_eq rfl (fit0 hAuxFit rfl) hwLen hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 4 rfl hAuxFit hwLen rfl hm2 ?_
    refine stepCall_nz hRet0 (hAnd _ m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩) fun h1 => ?_
    c0_hfast_nogrp_nobound
    refine stepCall_nz hRet0 (hAnd _ m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩) fun h2 => ?_
    c0_hfast_nogrp_nobound
    exact stepCall_tail (hAnd _ m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩) fun rc h =>
      hQ rc (h.imp_right fun h3 => ⟨h3.1, Or.inr ⟨h1, h2, h3.2⟩⟩)

@[expose] def waCheckFaSpec : Spec [i64, i32, i32, i32, i32, i64] [i64] :=
  fun (aig, a, b, cin, sum, aux, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64) (auxOff : Nat) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      auxOff + 32 ≤ witBs.length ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckFaRaw aigBs (UInt32.ofBitVec sum) (rdU32At witBs (auxOff + 28))
            (UInt32.ofBitVec a) (UInt32.ofBitVec b) (UInt32.ofBitVec cin)
            (rdU32At witBs auxOff) (rdU32At witBs (auxOff + 4))
            (rdU32At witBs (auxOff + 8)) (rdU32At witBs (auxOff + 12))
            (rdU32At witBs (auxOff + 16)) (rdU32At witBs (auxOff + 20))
            (rdU32At witBs (auxOff + 24)))) →
        Q (rc, ()) m)

theorem waCheckFa_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckFaSpec xs m Q X → Func.wp Γ waCheckFaBody xs m Q X := by
  rintro ⟨aig, a, b, cin, sum, aux, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, auxOff, R1, R2, hWf, hwLen, hAuxFit, hAuxEq, hm1, hm2, hQ⟩
  subst hAuxEq
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, waCheckFaBody]
  refine wp_load_u32_eq rfl (fit0 hAuxFit rfl) hwLen hm2 ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 4 rfl hAuxFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 8 rfl hAuxFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 12 rfl hAuxFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 16 rfl hAuxFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 20 rfl hAuxFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 24 rfl hAuxFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 28 rfl hAuxFit hwLen rfl hm2 ?_
  refine stepCall_nz hRet0 (hXor _ m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩) fun h1 => ?_
  refine stepCall_nz hRet0 (hXor _ m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩) fun h2 => ?_
  refine stepCall_nz hRet0 (hAnd _ m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩) fun h3 => ?_
  refine stepCall_nz hRet0 (hAnd _ m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩) fun h4 => ?_
  c0_hfast_nogrp_nobound
  exact stepCall_tail (hAnd _ m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩) fun rc h =>
    hQ rc (h.imp_right fun h5 => ⟨h5.1, h1, h2, h3, h4, h5.2⟩)

/-! ## 4. Compound Checkers: `addsub`, `cmp`, `eq`, `shift`, `mul` -/

@[expose] def waCheckAddSubSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aPtr, bPtr, outPtr, aux, wAndSub, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64)
      (aOff bOff outOff auxOff w : Nat) (isSub : Bool) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      w < 2 ^ 32 ∧
      aOff + 4 * w ≤ witBs.length ∧
      bOff + 4 * w ≤ witBs.length ∧
      outOff + 4 * w ≤ witBs.length ∧
      auxOff + 32 * w ≤ witBs.length ∧
      aPtr = wit + BitVec.ofNat 64 aOff ∧
      bPtr = wit + BitVec.ofNat 64 bOff ∧
      outPtr = wit + BitVec.ofNat 64 outOff ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      wAndSub = BitVec.ofNat 64 (2 * w + if isSub then 1 else 0) ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          ∀ j < w,
            let cin := if j = 0 then (if isSub then 1 else 0)
                       else rdU32At witBs (auxOff + 32 * (j - 1) + 28)
            let bLit := if isSub then rdU32At witBs (bOff + 4 * j) ^^^ 1
                        else rdU32At witBs (bOff + 4 * j)
            let faOff := auxOff + 32 * j
            CheckFaRaw aigBs (rdU32At witBs (outOff + 4 * j)) (rdU32At witBs (faOff + 28))
              (rdU32At witBs (aOff + 4 * j)) bLit cin
              (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
              (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
              (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
              (rdU32At witBs (faOff + 24)))) →
        Q (rc, ()) m)

private theorem wp_u32_eq_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {witBs : List UInt8} {wit : BitVec 64} {srcOff outOff w : Nat} {R : Mem 64 → Prop}
    (hwLen : witBs.length ≤ 2 ^ 64) (hwPos : 0 < w) (hwLt : w < 2 ^ 32)
    (hSrcF : srcOff + 4 * w ≤ witBs.length) (hOutF : outOff + 4 * w ≤ witBs.length)
    (hm : (Eq (witBs.At wit) ⋆ R) m)
    (h0 : Q (0#64, ()) m)
    (hOk : (∀ k < w, rdU32At witBs (outOff + 4 * k) = rdU32At witBs (srcOff + 4 * k)) →
      Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 1, ())) .nil) fun B =>
      .group (sig := [[i64]]) (fun L => .cons (fun jv =>
        .let_ (Op.mk (.shl i64) (.var jv.1, .imm 2, ())) fun j4 =>
        .let_ (Op.mk (.add i64) (.var (wit + BitVec.ofNat 64 srcOff), .var j4.1, ())) fun pl =>
        .load i32 (.var pl.1) fun ll =>
        .let_ (Op.mk (.add i64) (.var (wit + BitVec.ofNat 64 outOff), .var j4.1, ())) fun po =>
        .load i32 (.var po.1) fun ol =>
        .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ol, .var ll, ())) fun eq =>
        .jnz (.var eq.1)
          (.let_ (Op.mk (.add i64) (.var jv.1, .imm 1, ())) fun j1 =>
           .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var j1.1, .var (BitVec.ofNat 64 w), ()))
             fun more => .jnz (.var more.1) (.jump L.1 (.var j1.1, ())) (.jump B.1 ()))
          (.ret (.imm 0, ()))) .nil)
      fun L => .jump L.1 (.imm 0, ())) m := by
  refine wp_loop_break_group
    (fun _ mEnd => m = mEnd ∧
      ∀ k < w, rdU32At witBs (outOff + 4 * k) = rdU32At witBs (srcOff + 4 * k))
    (fun rem xs mL =>
      ∃ j : Nat, j < w ∧ rem = w - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧
      ∀ k < j, rdU32At witBs (outOff + 4 * k) = rdU32At witBs (srcOff + 4 * k))
    (fun _ _ mEnd h => by rcases h with ⟨rfl, hAll⟩; exact hOk hAll)
    ?_ (fun _ L _ hL => hL w (0, ()) m
      ⟨0, hwPos, (Nat.sub_zero w).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
  rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
  subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
  refine wp_load_u32_shl2 rfl hjLt hSrcF hwLen hm ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_shl2 rfl hjLt hOutF hwLen hm ?_
  c0_hsplit_nobound; rotate_left; · c0_hfast_nogrp_nobound; exact h0
  exact wp_loop_inc1
    (P := fun j => ∀ k < j, rdU32At witBs (outOff + 4 * k) = rdU32At witBs (srcOff + 4 * k))
    hjLt (lt_d hwLt rfl) hL hB (forall_lt_succ hInv ((bv32_eq_iff _ _).mp hc))

theorem waCheckAddSub_wp (Γ : Env)
    (hFa : ∀ xs m Q X, waCheckFaSpec xs m Q X →
      Γ "wa_check_fa" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckAddSubSpec xs m Q X → Func.wp Γ waCheckAddSubBody xs m Q X := by
  rintro ⟨aig, aPtr, bPtr, outPtr, aux, wAndSub, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, aOff, bOff, outOff, auxOff, w, isSub, R1, R2,
      hWf, hwLen, hwLt, haF, hbF, hoF, haxF, haP, hbP, hoP, haxP, hws, hm1, hm2, hQ⟩
  subst haP hbP hoP haxP hws
  let sb : Nat := if isSub then 1 else 0
  have hsb : sb < 2 := by dsimp [sb]; cases isSub <;> decide
  have hw64 : w < 2 ^ 64 := lt_d hwLt rfl
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  obtain ⟨hshr, hand⟩ := packed2_shr_and hwLt hsb
  let subU : UInt32 := if isSub then 1 else 0
  have htr : BitVec.setWidth 32 (BitVec.ofNat 64 sb) = subU.toBitVec := by
    dsimp [sb, subU]; cases isSub <;> rfl
  dsimp only [Func.wp, waCheckAddSubBody]
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound
    rw [hshr] at hc
    have hw0 : w = 0 := eq_bv64_lit hw64 rfl hc
    exact hQ 1#64 (Or.inr ⟨rfl, fun j hj => nomatch (hw0 ▸ hj)⟩)
  · rw [hshr] at hc
    have hwPos : 0 < w := pos_bv64_ne0 hw64 hc
    c0_hfast_nogrp_nobound
    let invProp (j : Nat) : Prop :=
      ∀ k < j,
        let cin := if k = 0 then subU else rdU32At witBs (auxOff + 32 * (k - 1) + 28)
        let bLit := if isSub then rdU32At witBs (bOff + 4 * k) ^^^ 1
                    else rdU32At witBs (bOff + 4 * k)
        let faOff := auxOff + 32 * k
        CheckFaRaw aigBs (rdU32At witBs (outOff + 4 * k)) (rdU32At witBs (faOff + 28))
          (rdU32At witBs (aOff + 4 * k)) bLit cin
          (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
          (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
          (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
          (rdU32At witBs (faOff + 24))
    refine wp_loop_break_group
      (fun _ mEnd => m = mEnd ∧ invProp w)
      (fun rem xs mL =>
        ∃ j : Nat, j < w ∧ rem = w - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧
        xs.2.1 = (if j = 0 then subU else rdU32At witBs (auxOff + 32 * (j - 1) + 28)).toBitVec ∧
        invProp j)
      (fun _ _ mEnd h => by rcases h with ⟨rfl, hAll⟩; exact hQ 1#64 (Or.inr ⟨rfl, hAll⟩))
      ?_ (fun _ L _ hL => hL w (0, _, ()) m
        ⟨0, hwPos, (Nat.sub_zero w).symm, rfl, rfl, by rw [hand, htr]; rfl, fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨jv, cinv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, rfl, hInv⟩
    dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_load_u32_shl2 rfl hjLt haF hwLen hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_shl2 rfl hjLt hbF hwLen hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_shl2 rfl hjLt hoF hwLen hm2 ?_; c0_hfast_nogrp_nobound
    let bLit : UInt32 := if isSub then rdU32At witBs (bOff + 4 * j) ^^^ 1
                         else rdU32At witBs (bOff + 4 * j)
    have hbXor : ((rdU32At witBs (bOff + 4 * j)).toBitVec ^^^
        (BitVec.ofNat 64 (2 * w + sb) &&& 1).setWidth 32) = bLit.toBitVec := by
      rw [hand, htr]; dsimp [subU, bLit]; cases isSub
      · exact bv32_xor0_eq _
      · exact bv32_xor1_eq _
    let faOff := auxOff + 32 * j
    have hFaFit : faOff + 32 ≤ witBs.length := step_fit hjLt haxF
    have hFa64 : faOff < 2 ^ 64 := step_lt64 (by decide : 0 < 32) hjLt haxF hwLen
    have hFaPtr : wit + BitVec.ofNat 64 auxOff + (BitVec.ofNat 64 j <<< 5) =
        wit + BitVec.ofNat 64 faOff := by
      rw [bv64_shl5 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hFa64), bv64_add_ofNat wit hFa64]
    refine stepCall_nz hRet0 (by
        dsimp only [vals, Arg.val]
        exact hFa _ m _ X ⟨aigBs, witBs, wit, faOff, R1, R2, hWf, hwLen, hFaFit,
          hFaPtr, hm1, hm2, fun rc h => ⟨rfl, by simpa only [hbXor] using h⟩⟩) fun hFaJ => ?_
    c0_hfast_nogrp_nobound
    refine wp_load_u32_off 28 hFaPtr hFaFit hwLen rfl hm2 ?_
    have hInv' : invProp (j + 1) := forall_lt_succ hInv (by
      dsimp only [sb] at hbXor; simpa only [hbXor] using hFaJ)
    have hj1 : j + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hjLt hw64
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound
      rw [hshr] at hc
      exact hL (w - (j + 1)) _ m (hrem ▸ Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self j))
        ⟨j + 1, nat_add1_lt_of_mod hj1 hw64 hc, rfl,
          bv64_ofNat_add_lit j 1 hj1, rfl, by simp [faOff], hInv'⟩
    · c0_hfast_nogrp_nobound
      rw [hshr] at hc
      exact hB () m ⟨rfl, nat_add1_eq_of_not_mod hjLt hw64 hc ▸ hInv'⟩

@[expose] def waCheckCmpSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aPtr, bPtr, outPtr, aux, wAndSlt, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64)
      (aOff bOff outOff auxOff w : Nat) (isSlt : Bool) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      w < 2 ^ 32 ∧
      aOff + 4 * w ≤ witBs.length ∧
      bOff + 4 * w ≤ witBs.length ∧
      outOff + 4 ≤ witBs.length ∧
      auxOff + 36 * w ≤ witBs.length ∧
      aPtr = wit + BitVec.ofNat 64 aOff ∧
      bPtr = wit + BitVec.ofNat 64 bOff ∧
      outPtr = wit + BitVec.ofNat 64 outOff ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      wAndSlt = BitVec.ofNat 64 (2 * w + if isSlt then 1 else 0) ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          if w = 0 then rdU32At witBs outOff = 0
          else
            let flip (j : Nat) (l : UInt32) := if isSlt && j == w - 1 then l ^^^ 1 else l
            let cinAt (k : Nat) := if k = 0 then 1 else rdU32At witBs (auxOff + 36 * (k - 1) + 32)
            (∀ j < w,
              let base := auxOff + 36 * j
              CheckFaRaw aigBs (rdU32At witBs (base + 28)) (rdU32At witBs (base + 32))
                (flip j (rdU32At witBs (aOff + 4 * j)))
                (flip j (rdU32At witBs (bOff + 4 * j)) ^^^ 1) (cinAt j)
                (rdU32At witBs base) (rdU32At witBs (base + 4))
                (rdU32At witBs (base + 8)) (rdU32At witBs (base + 12))
                (rdU32At witBs (base + 16)) (rdU32At witBs (base + 20))
                (rdU32At witBs (base + 24))) ∧
            rdU32At witBs outOff = cinAt w ^^^ 1)) →
        Q (rc, ()) m)

theorem waCheckCmp_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckCmpSpec xs m Q X → Func.wp Γ waCheckCmpBody xs m Q X := by
  rintro ⟨aig, aPtr, bPtr, outPtr, aux, wAndSlt, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, aOff, bOff, outOff, auxOff, w, isSlt, R1, R2,
      hWf, hwLen, hwLt, haF, hbF, hoF, haxF, haP, hbP, hoP, haxP, hws, hm1, hm2, hQ⟩
  subst haP hbP hoP haxP hws
  let sb : Nat := if isSlt then 1 else 0
  have hsb : sb < 2 := by dsimp [sb]; cases isSlt <;> decide
  have hw64 : w < 2 ^ 64 := lt_d hwLt rfl
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  obtain ⟨hshr, hand⟩ := packed2_shr_and hwLt hsb
  let outL := rdU32At witBs outOff
  dsimp only [Func.wp, waCheckCmpBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq rfl hoF hwLen hm2 ?_
  c0_hsplit_nobound
  · rw [hshr] at hc
    have hw0 : w = 0 := eq_bv64_lit hw64 rfl hc
    exact wp_ret_eq32 hQ fun hz => by simp [hw0, (bv32_eq_iff outL 0).mp hz, outL]
  · rw [hshr] at hc
    have hwNe : w ≠ 0 := ne_bv64_lit hw64 rfl hc
    have hwPos : 0 < w := Nat.pos_of_ne_zero hwNe
    c0_hfast_nogrp_nobound
    let flip (j : Nat) (l : UInt32) := if isSlt && j == w - 1 then l ^^^ 1 else l
    let cinAt (k : Nat) := if k = 0 then 1 else rdU32At witBs (auxOff + 36 * (k - 1) + 32)
    let invProp (j : Nat) : Prop :=
      ∀ k < j,
        let base := auxOff + 36 * k
        CheckFaRaw aigBs (rdU32At witBs (base + 28)) (rdU32At witBs (base + 32))
          (flip k (rdU32At witBs (aOff + 4 * k)))
          (flip k (rdU32At witBs (bOff + 4 * k)) ^^^ 1) (cinAt k)
          (rdU32At witBs base) (rdU32At witBs (base + 4))
          (rdU32At witBs (base + 8)) (rdU32At witBs (base + 12))
          (rdU32At witBs (base + 16)) (rdU32At witBs (base + 20))
          (rdU32At witBs (base + 24))
    refine wp_loop_break_group
      (fun xs mEnd => m = mEnd ∧ xs.1 = (cinAt w).toBitVec ∧ invProp w)
      (fun rem xs mL =>
        ∃ j : Nat, j < w ∧ rem = w - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧
        xs.2.1 = (cinAt j).toBitVec ∧ invProp j)
      (fun _ xs mEnd h => by
        rcases h with ⟨rfl, hfc, hAll⟩; rcases xs with ⟨fc, ⟨⟩⟩; dsimp only at hfc; subst hfc
        dsimp only [Blocks.get_here]; c0_hstep_nobound
        exact wp_ret_eq32_var hQ fun heq => by
          simp only [hwNe, ↓reduceIte]
          exact ⟨hAll, by simpa only [cinAt, hwNe, ↓reduceIte] using
            (bv32_eq_iff outL (cinAt w ^^^ 1)).mp (by simpa only [bv32_xor1_eq] using heq)⟩)
      ?_ (fun _ L _ hL => hL w (0, 1#32, ()) m
        ⟨0, hwPos, (Nat.sub_zero w).symm, rfl, rfl, by simp [cinAt], fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨jv, cinv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, rfl, hInv⟩
    dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_load_u32_shl2 rfl hjLt haF hwLen hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_shl2 rfl hjLt hbF hwLen hm2 ?_; c0_hfast_nogrp_nobound
    let base := auxOff + 36 * j
    have hBaseFit : base + 36 ≤ witBs.length := step_fit hjLt haxF
    have hBase64 : base < 2 ^ 64 := step_lt64 (by decide : 0 < 36) hjLt haxF hwLen
    have hj64 : j < 2 ^ 64 := Nat.lt_trans hjLt hw64
    have hBasePtr : wit + BitVec.ofNat 64 auxOff + BitVec.ofNat 64 j * 36 =
        wit + BitVec.ofNat 64 base := by
      rw [bv64_mul_lit_comm j 36
          (Nat.mul_comm j 36 ▸ Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hBase64) hj64 rfl,
        bv64_add_ofNat wit hBase64]
    refine wp_load_u32_off 28 hBasePtr hBaseFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 32 hBasePtr hBaseFit hwLen rfl hm2 ?_
    refine wp_load_u32_eq hBasePtr (fit0 hBaseFit rfl) hwLen hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 4 hBasePtr hBaseFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 8 hBasePtr hBaseFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 12 hBasePtr hBaseFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 16 hBasePtr hBaseFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 20 hBasePtr hBaseFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 24 hBasePtr hBaseFit hwLen rfl hm2 ?_
    let flV : BitVec 32 := BitVec.setWidth 32
      ((BitVec.ofNat 64 (2 * w + sb) &&& 1) &&&
        if (BitVec.ofNat 64 j == (BitVec.ofNat 64 (2 * w + sb) >>> 1) - 1) = true
        then (1 : BitVec 64) else (0 : BitVec 64))
    have hFlipEq : flV = (if isSlt && j == w - 1 then (1 : UInt32) else 0).toBitVec := by
      dsimp only [flV]; rw [hand, hshr, bv64_sub_lit w 1 hwPos hw64]
      by_cases h : j = w - 1
      · subst h; dsimp [sb]; cases isSlt <;> simp
      · have hne : (BitVec.ofNat 64 j == BitVec.ofNat 64 (w - 1)) = false :=
          beq_eq_false_iff_ne.mpr fun heq => h
            ((bv64_ofNat_eq_iff hj64 (Nat.lt_of_le_of_lt (Nat.sub_le w 1) hw64)).mp heq)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h, Bool.and_false]
        dsimp [sb]; cases isSlt <;> rfl
    have hFlipX (u : UInt32) : (u.toBitVec ^^^ flV) = (flip j u).toBitVec := by
      rw [hFlipEq]; dsimp [flip]; cases (isSlt && j == w - 1)
      · exact bv32_xor0_eq u
      · exact bv32_xor1_eq u
    refine stepCall_nz hRet0 (by
      dsimp only [vals, Arg.val]; exact hXor _ m _ X ⟨aigBs, R1, hWf, hm1,
        fun rc h => ⟨rfl, by simpa only [hFlipX, bv32_xor1_eq] using h⟩⟩) fun h1 => ?_
    refine stepCall_nz hRet0 (by
      dsimp only [vals, Arg.val]; exact hXor _ m _ X ⟨aigBs, R1, hWf, hm1,
        fun rc h => ⟨rfl, h⟩⟩) fun h2 => ?_
    refine stepCall_nz hRet0 (by
      dsimp only [vals, Arg.val]; exact hAnd _ m _ X ⟨aigBs, R1, hWf, hm1,
        fun rc h => ⟨rfl, by simpa only [hFlipX, bv32_xor1_eq] using h⟩⟩) fun h3 => ?_
    refine stepCall_nz hRet0 (by
      dsimp only [vals, Arg.val]; exact hAnd _ m _ X ⟨aigBs, R1, hWf, hm1,
        fun rc h => ⟨rfl, h⟩⟩) fun h4 => ?_
    c0_hfast_nogrp_nobound
    refine stepCall_nz hRet0 (by
      dsimp only [vals, Arg.val]; exact hAnd _ m _ X ⟨aigBs, R1, hWf, hm1,
        fun rc h => ⟨rfl, h⟩⟩) fun h5 => ?_
    have hInv' : invProp (j + 1) := by
      have hFA : UInt32.ofBitVec ((rdU32At witBs (aOff + 4 * j)).toBitVec ^^^ flV) =
          flip j (rdU32At witBs (aOff + 4 * j)) := UInt32.toBitVec_inj.mp (hFlipX _)
      have hFB : UInt32.ofBitVec (((rdU32At witBs (bOff + 4 * j)).toBitVec ^^^ flV) ^^^ 1) =
          flip j (rdU32At witBs (bOff + 4 * j)) ^^^ 1 :=
        UInt32.toBitVec_inj.mp (by rw [hFlipX, bv32_xor1_eq])
      exact forall_lt_succ hInv ⟨hFA ▸ hFB ▸ h1, h2, hFA ▸ hFB ▸ h3, h4, h5⟩
    have hj1 : j + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hjLt hw64
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound; rw [hshr] at hc
      exact hL (w - (j + 1)) _ m (hrem ▸ Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self j))
        ⟨j + 1, nat_add1_lt_of_mod hj1 hw64 hc, rfl,
          bv64_ofNat_add_lit j 1 hj1, rfl, by simp [cinAt, base], hInv'⟩
    · c0_hfast_nogrp_nobound; rw [hshr] at hc
      have hjeq : j + 1 = w := nat_add1_eq_of_not_mod hjLt hw64 hc
      exact hB (_, ()) m ⟨rfl, by rw [← hjeq]; simp [cinAt, base], hjeq ▸ hInv'⟩

@[expose] def waCheckEqSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aPtr, bPtr, outPtr, aux, wv, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64)
      (aOff bOff outOff auxOff w : Nat) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      w < 2 ^ 32 ∧
      aOff + 4 * w ≤ witBs.length ∧
      bOff + 4 * w ≤ witBs.length ∧
      outOff + 4 ≤ witBs.length ∧
      auxOff + 16 * w ≤ witBs.length ∧
      aPtr = wit + BitVec.ofNat 64 aOff ∧
      bPtr = wit + BitVec.ofNat 64 bOff ∧
      outPtr = wit + BitVec.ofNat 64 outOff ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      wv = BitVec.ofNat 64 w ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          let accAt (k : Nat) := if k = 0 then 1 else rdU32At witBs (auxOff + 16 * (k - 1) + 12)
          (∀ j < w,
            let base := auxOff + 16 * j
            CheckXorRaw aigBs (rdU32At witBs (base + 8))
              (rdU32At witBs (aOff + 4 * j)) (rdU32At witBs (bOff + 4 * j))
              (rdU32At witBs base) (rdU32At witBs (base + 4)) ∧
            CheckAndRaw aigBs (accAt (j + 1)) (accAt j) (rdU32At witBs (base + 8) ^^^ 1)) ∧
          rdU32At witBs outOff = accAt w)) →
        Q (rc, ()) m)

theorem waCheckEq_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckEqSpec xs m Q X → Func.wp Γ waCheckEqBody xs m Q X := by
  rintro ⟨aig, aPtr, bPtr, outPtr, aux, wv, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, aOff, bOff, outOff, auxOff, w, R1, R2,
      hWf, hwLen, hwLt, haF, hbF, hoF, haxF, haP, hbP, hoP, haxP, hwEq, hm1, hm2, hQ⟩
  subst haP hbP hoP haxP hwEq
  have hw64 : w < 2 ^ 64 := lt_d hwLt rfl
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  let outL := rdU32At witBs outOff
  let accAt (k : Nat) := if k = 0 then 1 else rdU32At witBs (auxOff + 16 * (k - 1) + 12)
  dsimp only [Func.wp, waCheckEqBody]
  refine wp_load_u32_eq rfl hoF hwLen hm2 ?_
  c0_hsplit_nobound
  · have hw0 : w = 0 := eq_bv64_lit hw64 rfl hc
    exact wp_ret_eq32 hQ fun h1 =>
      ⟨fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j),
       by simpa [hw0, accAt] using (bv32_eq_iff outL 1).mp h1⟩
  · have hwPos : 0 < w := pos_bv64_ne0 hw64 hc
    let invProp (j : Nat) : Prop :=
      ∀ k < j,
        let base := auxOff + 16 * k
        CheckXorRaw aigBs (rdU32At witBs (base + 8))
          (rdU32At witBs (aOff + 4 * k)) (rdU32At witBs (bOff + 4 * k))
          (rdU32At witBs base) (rdU32At witBs (base + 4)) ∧
        CheckAndRaw aigBs (accAt (k + 1)) (accAt k) (rdU32At witBs (base + 8) ^^^ 1)
    refine wp_loop_break_group
      (fun xs mEnd => m = mEnd ∧ xs.1 = (accAt w).toBitVec ∧ invProp w)
      (fun rem xs mL =>
        ∃ j : Nat, j < w ∧ rem = w - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧
        xs.2.1 = (accAt j).toBitVec ∧ invProp j)
      (fun _ xs mEnd h => by
        rcases h with ⟨rfl, hfa, hAll⟩; rcases xs with ⟨fa, ⟨⟩⟩; dsimp only at hfa; subst hfa
        dsimp only [Blocks.get_here]
        exact wp_ret_eq32 hQ fun heq => ⟨hAll, (bv32_eq_iff outL (accAt w)).mp heq⟩)
      ?_ (fun _ L _ hL => hL w (0, 1#32, ()) m
        ⟨0, hwPos, (Nat.sub_zero w).symm, rfl, rfl, by simp [accAt], fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨jv, accv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, rfl, hInv⟩
    dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_load_u32_shl2 rfl hjLt haF hwLen hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_shl2 rfl hjLt hbF hwLen hm2 ?_; c0_hfast_nogrp_nobound
    let base := auxOff + 16 * j
    have hBaseFit : base + 16 ≤ witBs.length := step_fit hjLt haxF
    have hBase64 : base < 2 ^ 64 := step_lt64 (by decide : 0 < 16) hjLt haxF hwLen
    have hBasePtr : wit + BitVec.ofNat 64 auxOff + (BitVec.ofNat 64 j <<< 4) =
        wit + BitVec.ofNat 64 base := by
      rw [bv64_shl4 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hBase64), bv64_add_ofNat wit hBase64]
    refine wp_load_u32_eq hBasePtr (fit0 hBaseFit rfl) hwLen hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 4 hBasePtr hBaseFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 8 hBasePtr hBaseFit hwLen rfl hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 12 hBasePtr hBaseFit hwLen rfl hm2 ?_
    refine stepCall_nz hRet0 (by
        dsimp only [vals, Arg.val]
        exact hXor _ m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩) fun h1 => ?_
    c0_hfast_nogrp_nobound
    refine stepCall_nz hRet0 (by
        dsimp only [vals, Arg.val]
        exact hAnd _ m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩) fun h2 => ?_
    have hAcc1Eq : rdU32At witBs (base + 12) = accAt (j + 1) := by simp [accAt, base]
    have hInv' : invProp (j + 1) := forall_lt_succ hInv ⟨h1, hAcc1Eq ▸ h2⟩
    have hj1 : j + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hjLt hw64
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound
      exact hL (w - (j + 1)) _ m (hrem ▸ Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self j))
        ⟨j + 1, nat_add1_lt_of_mod hj1 hw64 hc, rfl,
          bv64_ofNat_add_lit j 1 hj1, rfl, by simp [accAt, base], hInv'⟩
    · c0_hfast_nogrp_nobound
      have hjeq : j + 1 = w := nat_add1_eq_of_not_mod hjLt hw64 hc
      exact hB (_, ()) m ⟨rfl, by rw [← hjeq]; simp [accAt, base], hjeq ▸ hInv'⟩

@[expose] def waCheckShiftSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aPtr, sPtr, outPtr, aux, packed, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64)
      (aOff sOff outOff auxOff w nw kind : Nat) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      w < 2 ^ 24 ∧ nw < 2 ^ 24 ∧ kind < 3 ∧
      aOff + 4 * w ≤ witBs.length ∧
      sOff + 4 * nw ≤ witBs.length ∧
      outOff + 4 * w ≤ witBs.length ∧
      auxOff + 12 * w * nw ≤ witBs.length ∧
      aPtr = wit + BitVec.ofNat 64 aOff ∧
      sPtr = wit + BitVec.ofNat 64 sOff ∧
      outPtr = wit + BitVec.ofNat 64 outOff ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      packed = BitVec.ofNat 64 (w + nw * 2 ^ 24 + kind * 2 ^ 48) ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          let stageAt (p j : Nat) :=
            if p = 0 then rdU32At witBs (aOff + 4 * j)
            else rdU32At witBs (auxOff + 12 * w * (p - 1) + 4 * j)
          (∀ p < nw, ∀ j < w,
            let step := if p < 24 then 2 ^ p else w
            let base := auxOff + 12 * w * p
            CheckIteRaw aigBs (stageAt (p + 1) j) (rdU32At witBs (sOff + 4 * p))
              (shiftBitLit kind w step (stageAt p) j) (stageAt p j)
              (rdU32At witBs (base + 4 * w + 8 * j))
              (rdU32At witBs (base + 4 * w + 8 * j + 4))) ∧
          (∀ j < w, rdU32At witBs (outOff + 4 * j) = stageAt nw j))) →
        Q (rc, ()) m)

private theorem bv64_unpack_shift {w nw kind : Nat}
    (hw : w < 2 ^ 24) (hnw : nw < 2 ^ 24) (hk : kind < 3) :
    let pk := BitVec.ofNat 64 (w + nw * 2 ^ 24 + kind * 2 ^ 48)
    (pk &&& 0xFFFFFF) = BitVec.ofNat 64 w ∧
    ((pk >>> 24) &&& 0xFFFFFF) = BitVec.ofNat 64 nw ∧
    (pk >>> 48) = BitVec.ofNat 64 kind := by
  have hwnw : w + nw * 2 ^ 24 < 2 ^ 48 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hw _)
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hnw)) _)
        (by decide))
  have hpk : w + nw * 2 ^ 24 + kind * 2 ^ 48 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hwnw _)
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hk)) _)
        (by decide))
  have hmask (n : Nat) (hn : n < 2 ^ 64) :
      (BitVec.ofNat 64 n &&& (0xFFFFFF : BitVec 64)) = BitVec.ofNat 64 (n % 2 ^ 24) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      show (0xFFFFFF : BitVec 64).toNat = 2 ^ 24 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt n (by decide)) (by decide))]
  have hsplit : w + nw * 2 ^ 24 + kind * 2 ^ 48 = w + (nw + kind * 2 ^ 24) * 2 ^ 24 := by
    rw [Nat.add_assoc, Nat.add_mul, Nat.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmask _ hpk, hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
  · rw [bv64_shr_nat hpk, hmask _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpk), hsplit,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hw, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnw]
  · rw [bv64_shr_nat hpk, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hwnw,
      Nat.zero_add]

theorem waCheckShift_wp (Γ : Env)
    (hIte : ∀ xs m Q X, waCheckIteSpec xs m Q X →
      Γ "wa_check_ite" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckShiftSpec xs m Q X → Func.wp Γ waCheckShiftBody xs m Q X := by
  rintro ⟨aig, aPtr, sPtr, outPtr, aux, packed, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, aOff, sOff, outOff, auxOff, w, nw, kind, R1, R2,
      hWf, hwLen, hwLt, hnwLt, hkLt, haF, hsF, hoF, haxF,
      haP, hsP, hoP, haxP, hpkEq, hm1, hm2, hQ⟩
  subst haP hsP hoP haxP hpkEq
  obtain ⟨hUnW, hUnNw, hUnK⟩ := bv64_unpack_shift hwLt hnwLt hkLt
  have hw32 : w < 2 ^ 32 := lt_d hwLt rfl
  have hw64 : w < 2 ^ 64 := lt_d hwLt rfl
  have hnw64 : nw < 2 ^ 64 := lt_d hnwLt rfl
  have hk64 : kind < 2 ^ 64 := lt_d hkLt rfl
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  let stageAt (p j : Nat) :=
    if p = 0 then rdU32At witBs (aOff + 4 * j)
    else rdU32At witBs (auxOff + 12 * w * (p - 1) + 4 * j)
  dsimp only [Func.wp, waCheckShiftBody]
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound
    rw [hUnW] at hc
    have hw0 : w = 0 := eq_bv64_lit hw64 rfl hc
    exact hQ 1#64 (Or.inr ⟨rfl, fun _ _ j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j),
      fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩)
  · rw [hUnW] at hc
    have hwPos : 0 < w := pos_bv64_ne0 hw64 hc
    c0_hsplit_nobound
    · rw [hUnNw] at hc
      have hnw0 : nw = 0 := eq_bv64_lit hnw64 rfl hc
      rw [hUnW]
      exact wp_u32_eq_loop hwLen hwPos hw32 haF hoF hm2 hRet0 fun hAll =>
        hQ 1#64 (Or.inr ⟨rfl, fun p hp => absurd (hnw0 ▸ hp) (Nat.not_lt_zero p),
          fun j hj => by simpa [hnw0, stageAt] using hAll j hj⟩)
    · rw [hUnNw] at hc
      have hnwPos : 0 < nw := pos_bv64_ne0 hnw64 hc
      c0_hfast_nogrp_nobound
      let stgOff (p : Nat) : Nat := if p = 0 then aOff else auxOff + 12 * w * (p - 1)
      have hStageAtEq (p j : Nat) : stageAt p j = rdU32At witBs (stgOff p + 4 * j) := by
        dsimp [stageAt, stgOff]; cases p <;> rfl
      let stgProp (pLim : Nat) : Prop :=
        ∀ p < pLim, ∀ j < w,
          let step := if p < 24 then 2 ^ p else w
          let base := auxOff + 12 * w * p
          CheckIteRaw aigBs (stageAt (p + 1) j) (rdU32At witBs (sOff + 4 * p))
            (shiftBitLit kind w step (stageAt p) j) (stageAt p j)
            (rdU32At witBs (base + 4 * w + 8 * j))
            (rdU32At witBs (base + 4 * w + 8 * j + 4))
      have hW4 : (BitVec.ofNat 64 w <<< 2) = BitVec.ofNat 64 (4 * w) :=
        bv64_shl2 (mul_lt_d 4 (Nat.le_of_lt hwLt) rfl)
      have hW12Lt : 12 * w < 2 ^ 64 := mul_lt_d 12 (Nat.le_of_lt hwLt) rfl
      have hW12 : BitVec.ofNat 64 w * 12 = BitVec.ofNat 64 (12 * w) :=
        bv64_mul_lit_comm w 12 (Nat.mul_comm w 12 ▸ hW12Lt) hw64 rfl
      have hWm1_4 : ((BitVec.ofNat 64 w - 1) <<< 2) = BitVec.ofNat 64 (4 * (w - 1)) := by
        rw [bv64_sub_lit w 1 hwPos hw64,
          bv64_shl2 (mul_lt_d 4 (Nat.le_trans (Nat.sub_le w 1) (Nat.le_of_lt hwLt)) rfl)]
      refine wp_loop_break_group
        (fun xs mEnd =>
          m = mEnd ∧ xs.1 = wit + BitVec.ofNat 64 (stgOff nw) ∧ stgProp nw)
        (fun rem xs mL =>
          ∃ p : Nat, p < nw ∧ rem = nw - p ∧ xs.1 = BitVec.ofNat 64 p ∧ m = mL ∧
          xs.2.1 = wit + BitVec.ofNat 64 (stgOff p) ∧ stgProp p)
        (fun _ xs mEnd h => by
          rcases h with ⟨rfl, hLastP, hAllStg⟩; rcases xs with ⟨lastP, ⟨⟩⟩
          dsimp only at hLastP; subst hLastP; dsimp only [Blocks.get_here]
          have hLastFit : stgOff nw + 4 * w ≤ witBs.length := by
            dsimp [stgOff]; simp only [Nat.ne_of_gt hnwPos, ↓reduceIte]
            exact mul_fit_le (prev_step_fit hnwPos (Nat.le_refl nw) haxF) rfl
          rw [hUnW]
          exact wp_u32_eq_loop hwLen hwPos hw32 hLastFit hoF hm2 hRet0 fun hCp =>
            hQ 1#64 (Or.inr ⟨rfl, hAllStg, fun j hj => by
              change rdU32At witBs (outOff + 4 * j) = stageAt nw j
              rw [hStageAtEq]; exact hCp j hj⟩))
        ?_ (fun _ L _ hL => hL nw (0, wit + BitVec.ofNat 64 aOff, ()) m
          ⟨0, hnwPos, (Nat.sub_zero nw).symm, rfl, rfl, by simp [stgOff], fun _ hp => nomatch hp⟩)
      rintro Bs Ls rems ⟨pv, curP, ⟨⟩⟩ mL hBs hLs ⟨p, hpLt, hrems, rfl, rfl, rfl, hStgInv⟩
      dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
      have hp64 : p < 2 ^ 64 := Nat.lt_trans hpLt hnw64
      have hCurFit : stgOff p + 4 * w ≤ witBs.length := by
        dsimp [stgOff]; by_cases hp0 : p = 0
        · simp [hp0, haF]
        · simp only [hp0, ↓reduceIte]
          exact mul_fit_le (prev_step_fit (Nat.pos_of_ne_zero hp0) (Nat.le_of_lt hpLt) haxF) rfl
      have hNxtFit : auxOff + 12 * w * p + 12 * w ≤ witBs.length := step_fit hpLt haxF
      refine wp_load_u32_shl2 rfl hpLt hsF hwLen hm2 ?_; c0_hfast_nogrp_nobound
      let step : Nat := if p < 24 then 2 ^ p else w
      have hStepEq : (if (BitVec.ofNat 64 p).ult 24 = true
          then (1 : BitVec 64) <<< ((BitVec.ofNat 64 p).toNat % 64)
          else (BitVec.ofNat 64 (w + nw * 2 ^ 24 + kind * 2 ^ 48) &&& 0xFFFFFF)) =
          BitVec.ofNat 64 step := by
        rw [hUnW, bv64_ult_lit hp64 (by decide)]
        by_cases hp24 : p < 24
        · simp only [step, hp24, ↓reduceIte, decide_true, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hp64, Nat.mod_eq_of_lt (lt_d (c := 64) hp24 rfl)]
          have hpow : 1 * 2 ^ p < 2 ^ 64 := by
            rw [Nat.one_mul]; exact lt_d (Nat.pow_lt_pow_right (by decide) hp24) rfl
          simpa [Nat.one_mul] using bv64_shl_nat (n := 1) (s := p) hpow
        · simp only [step, hp24, ↓reduceIte, decide_false, Bool.false_eq_true]
      have hStepLt24 : step < 2 ^ 24 := by
        dsimp [step]; by_cases hp24 : p < 24
        · simp only [hp24, ↓reduceIte]; exact Nat.pow_lt_pow_right (by decide) hp24
        · simp only [hp24, ↓reduceIte]; exact hwLt
      have hStepNat : BitVec.toNat (if p % 2 ^ 64 < (24 : BitVec 64).toNat
          then (1 : BitVec 64) <<< (p % 2 ^ 64 % 64)
          else (BitVec.ofNat 64 (w + nw * 2 ^ 24 + kind * 2 ^ 48) &&& (0xFFFFFF : BitVec 64))) =
          step := by
        rw [Nat.mod_eq_of_lt hp64, show (24 : BitVec 64).toNat = 24 from rfl, hUnW]
        by_cases hp24 : p < 24
        · simp only [step, hp24, ↓reduceIte, Nat.mod_eq_of_lt (lt_d (c := 64) hp24 rfl)]
          have hpow : 2 ^ p < 2 ^ 64 := lt_d (Nat.pow_lt_pow_right (by decide) hp24) rfl
          rw [show (1 : BitVec 64) <<< p = BitVec.ofNat 64 (2 ^ p) by
              simpa [Nat.one_mul] using bv64_shl_nat (n := 1) (s := p) (Nat.one_mul _ ▸ hpow),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
        · simp only [step, hp24, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64]
      let pk := BitVec.ofNat 64 (w + nw * 2 ^ 24 + kind * 2 ^ 48)
      let base := auxOff + 12 * w * p
      have hBase64 : base < 2 ^ 64 := step_lt64 (Nat.mul_pos (by decide) hwPos) hpLt haxF hwLen
      have hNxtPtr : wit + BitVec.ofNat 64 auxOff +
          BitVec.ofNat 64 p * ((pk &&& (0xFFFFFF : BitVec 64)) * (12 : BitVec 64)) =
          wit + BitVec.ofNat 64 base := by
        have hpOffLt : p * (12 * w) < 2 ^ 64 :=
          Nat.mul_comm (12 * w) p ▸ Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hBase64
        rw [hUnW, hW12, bv64_mul_ofNat hpOffLt hp64 hW12Lt, Nat.mul_comm p (12 * w),
          bv64_add_ofNat wit hBase64]
      have hMuxPtr : wit + BitVec.ofNat 64 auxOff +
          BitVec.ofNat 64 p * ((pk &&& (0xFFFFFF : BitVec 64)) * (12 : BitVec 64)) +
          ((pk &&& (0xFFFFFF : BitVec 64)) <<< 2) = wit + BitVec.ofNat 64 (base + 4 * w) := by
        rw [hNxtPtr, hUnW, hW4, bv64_add_ofNat wit (mul_lt64_fit hwPos hNxtFit hwLen rfl)]
      have hWm1Lt : w - 1 < w := Nat.sub_lt hwPos Nat.zero_lt_one
      refine wp_load_u32_eq (by
          rw [hUnW, hWm1_4, bv64_add_ofNat wit
            (step_lt64 (by decide : 0 < 4) hWm1Lt hCurFit hwLen)])
        (step_fit hWm1Lt hCurFit) hwLen hm2 ?_
      let sp := rdU32At witBs (sOff + 4 * p)
      let bitProp (jLim : Nat) : Prop :=
        ∀ j < jLim, CheckIteRaw aigBs (stageAt (p + 1) j) sp
          (shiftBitLit kind w step (stageAt p) j) (stageAt p j)
          (rdU32At witBs (base + 4 * w + 8 * j)) (rdU32At witBs (base + 4 * w + 8 * j + 4))
      refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ bitProp w)
        (fun rem xs mL =>
          ∃ j : Nat, j < w ∧ rem = w - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ bitProp j)
        (fun _ _ mEnd h => by
          rcases h with ⟨rfl, hBitAll⟩; dsimp only [Blocks.get_here]
          have hStgInv' : stgProp (p + 1) := forall_lt_succ hStgInv hBitAll
          have hNxtEq : wit + BitVec.ofNat 64 base = wit + BitVec.ofNat 64 (stgOff (p + 1)) := by
            simp [stgOff, base]
          have hp1 : p + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hpLt hnw64
          c0_hsplit_nobound
          · c0_hfast_nogrp_nobound; rw [hUnNw] at hc
            exact hLs (nw - (p + 1)) _ m (hrems ▸ Nat.sub_lt_sub_left hpLt (Nat.lt_succ_self p))
              ⟨p + 1, nat_add1_lt_of_mod hp1 hnw64 hc, rfl,
                bv64_ofNat_add_lit p 1 hp1, rfl, hNxtPtr.trans hNxtEq, hStgInv'⟩
          · c0_hfast_nogrp_nobound; rw [hUnNw] at hc
            have hpeq : p + 1 = nw := nat_add1_eq_of_not_mod hpLt hnw64 hc
            exact hBs (_, ()) m ⟨rfl, by rw [hNxtPtr, ← hpeq, hNxtEq], hpeq ▸ hStgInv'⟩)
        ?_ (fun _ L _ hL => hL w (0, ()) m
          ⟨0, hwPos, (Nat.sub_zero w).symm, rfl, rfl, fun _ hj => nomatch hj⟩)
      rintro Bb Lb remb ⟨jv, ⟨⟩⟩ mL hBb hLb ⟨j, hjLt, hremb, rfl, rfl, hBitInv⟩
      subst hremb; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
      have hj64 : j < 2 ^ 64 := Nat.lt_trans hjLt hw64
      refine wp_load_u32_shl2 rfl hjLt hCurFit hwLen hm2 ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_shl2 hNxtPtr hjLt (mul_fit_le hNxtFit rfl) hwLen hm2 ?_
      have hCurJ : rdU32At witBs (stgOff p + 4 * j) = stageAt p j := (hStageAtEq p j).symm
      have hNxtJ : rdU32At witBs (base + 4 * j) = stageAt (p + 1) j := by simp [stageAt, base]
      have hAuxFitJ : base + 4 * w + 8 * j + 8 ≤ witBs.length := shift_aux_fit hjLt hNxtFit
      have hAux64J : base + 4 * w + 8 * j < 2 ^ 64 := add8_lt64 hAuxFitJ hwLen
      have hAuxJ : wit + BitVec.ofNat 64 auxOff +
          BitVec.ofNat 64 p * ((pk &&& (0xFFFFFF : BitVec 64)) * (12 : BitVec 64)) +
          ((pk &&& (0xFFFFFF : BitVec 64)) <<< 2) + (BitVec.ofNat 64 j <<< 3) =
          wit + BitVec.ofNat 64 (base + 4 * w + 8 * j) := by
        rw [hMuxPtr, bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hAux64J),
          bv64_add_ofNat wit hAux64J]
      have hDoIte : ∀ (shArg : Arg Val i32),
          UInt32.ofBitVec shArg.val = shiftBitLit kind w step (stageAt p) j →
          wp Γ Q X (.call "wa_check_ite" (as := [i64, i32, i32, i32, i32, i64]) (bs := [i64])
            (.var aig, .var sp.toBitVec, shArg, .var (rdU32At witBs (stgOff p + 4 * j)).toBitVec,
             .var (rdU32At witBs (base + 4 * j)).toBitVec,
             .var (wit + BitVec.ofNat 64 auxOff +
               BitVec.ofNat 64 p * ((pk &&& (0xFFFFFF : BitVec 64)) * (12 : BitVec 64)) +
               ((pk &&& (0xFFFFFF : BitVec 64)) <<< 2) + (BitVec.ofNat 64 j <<< 3)), ())
            fun ok => .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ok.1, .imm 0, ())) fun z =>
              .jnz (.var z.1) (.ret (.imm 0, ()))
                (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 j), .imm 1, ())) fun j1 =>
                 .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var j1.1, .var (pk &&& 0xFFFFFF), ()))
                   fun more => .jnz (.var more.1) (.jump Lb (.var j1.1, ())) (.jump Bb ()))) m := by
        intro shArg hShEq
        refine stepCall_nz hRet0 (hIte _ m _ X ⟨aigBs, witBs, wit, base + 4 * w + 8 * j, R1, R2,
          hWf, hwLen, hAuxFitJ, hAuxJ, hm1, hm2, fun rc h => ⟨rfl, by
            simpa only [hCurJ, hNxtJ, hShEq] using h⟩⟩) fun hIteJ => ?_
        rw [hUnW]; exact wp_loop_inc1 hjLt hw64 hLb hBb (forall_lt_succ hBitInv hIteJ)
      c0_hsplit_nobound
      · rw [hUnK] at hc; have hkEq0 : kind = 0 := eq_bv64_lit hk64 rfl hc
        clear hc; c0_hsplit_nobound
        · rw [hStepNat, Nat.mod_eq_of_lt hj64] at hc; c0_hfast_nogrp_nobound
          refine wp_load_u32_shl2_idx rfl (by rw [hStepEq, bv64_sub_ofNat hc hj64])
            (Nat.lt_of_le_of_lt (Nat.sub_le j step) hjLt) hCurFit hwLen hm2 ?_
          exact hDoIte _ (by simp [shiftBitLit, hkEq0, hc, hStageAtEq])
        · rw [hStepNat, Nat.mod_eq_of_lt hj64] at hc
          exact hDoIte _ (by simp [shiftBitLit, hkEq0, hc])
      · rw [hUnK] at hc; have hkNe0 : kind ≠ 0 := ne_bv64_lit hk64 rfl hc
        have hk12 : kind = 1 ∨ kind = 2 := by
          rcases kind with _ | _ | _ | k
          · exact absurd rfl hkNe0
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hkLt (Nat.not_lt_of_ge (Nat.le_add_left 3 k))
        have hjs64 : j + step < 2 ^ 64 :=
          lt_d (Nat.add_lt_add (Nat.lt_trans hjLt hwLt) hStepLt24) rfl
        clear hc; c0_hsplit_nobound
        · rw [hStepNat, hUnW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjs64,
            Nat.mod_eq_of_lt hw64] at hc; c0_hfast_nogrp_nobound
          refine wp_load_u32_shl2_idx rfl (by rw [hStepEq, bv64_ofNat_add hjs64])
            hc hCurFit hwLen hm2 ?_
          exact hDoIte _ (by
            unfold shiftBitLit; rcases hk12 with rfl | rfl <;> simp [hc, hStageAtEq])
        · rw [hStepNat, hUnW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjs64,
            Nat.mod_eq_of_lt hw64] at hc; c0_hfast_nogrp_nobound
          exact hDoIte _ (by
            rw [hUnK]; rcases hk12 with rfl | rfl <;> simp [shiftBitLit, hc, hStageAtEq])

@[expose] def waCheckMulSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aPtr, bPtr, outPtr, aux, wv, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64)
      (aOff bOff outOff auxOff w : Nat) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      w ≤ 1048576 ∧
      aOff + 4 * w ≤ witBs.length ∧
      bOff + 4 * w ≤ witBs.length ∧
      outOff + 4 * w ≤ witBs.length ∧
      (0 < w → auxOff + 12 * w + 48 * w * (w - 1) ≤ witBs.length) ∧
      aPtr = wit + BitVec.ofNat 64 aOff ∧
      bPtr = wit + BitVec.ofNat 64 bOff ∧
      outPtr = wit + BitVec.ofNat 64 outOff ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      wv = BitVec.ofNat 64 w ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          (0 < w →
            let accAt (k j : Nat) :=
              if k = 0 then rdU32At witBs (auxOff + 4 * j)
              else rdU32At witBs (auxOff + 12 * w + 48 * w * (k - 1) + 12 * w + 4 * j)
            let termAt (k j : Nat) :=
              rdU32At witBs (auxOff + 12 * w + 48 * w * (k - 1) + 4 * j)
            (∀ j < w, CheckIteRaw aigBs (accAt 0 j) (rdU32At witBs bOff)
              (rdU32At witBs (aOff + 4 * j)) 0
              (rdU32At witBs (auxOff + 4 * w + 8 * j))
              (rdU32At witBs (auxOff + 4 * w + 8 * j + 4))) ∧
            (∀ k, 1 ≤ k → k < w →
              let base := auxOff + 12 * w + 48 * w * (k - 1)
              (∀ j < w, CheckIteRaw aigBs (termAt k j) (rdU32At witBs (bOff + 4 * k))
                (if k ≤ j then rdU32At witBs (aOff + 4 * (j - k)) else 0) 0
                (rdU32At witBs (base + 4 * w + 8 * j))
                (rdU32At witBs (base + 4 * w + 8 * j + 4))) ∧
              (∀ j < w,
                let faOff := base + 16 * w + 32 * j
                let cin := if j = 0 then 0 else rdU32At witBs (base + 16 * w + 32 * (j - 1) + 28)
                CheckFaRaw aigBs (accAt k j) (rdU32At witBs (faOff + 28))
                  (accAt (k - 1) j) (termAt k j) cin
                  (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
                  (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
                  (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
                  (rdU32At witBs (faOff + 24)))) ∧
            (∀ j < w, rdU32At witBs (outOff + 4 * j) = accAt (w - 1) j)))) →
        Q (rc, ()) m)

theorem waCheckMul_wp (Γ : Env)
    (hIte : ∀ xs m Q X, waCheckIteSpec xs m Q X →
      Γ "wa_check_ite" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X)
    (hAdd : ∀ xs m Q X, waCheckAddSubSpec xs m Q X →
      Γ "wa_check_addsub" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckMulSpec xs m Q X → Func.wp Γ waCheckMulBody xs m Q X := by
  rintro ⟨aig, aPtr, bPtr, outPtr, aux, wv, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, aOff, bOff, outOff, auxOff, w, R1, R2,
      hWf, hwLen, hwBd, haF, hbF, hoF, haxF,
      haP, hbP, hoP, haxP, hwEq, hm1, hm2, hQ⟩
  subst haP hbP hoP haxP hwEq
  have hw32 : w < 2 ^ 32 := Nat.lt_of_le_of_lt hwBd (by decide)
  have hw64 : w < 2 ^ 64 := Nat.lt_of_le_of_lt hwBd (by decide)
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, waCheckMulBody]
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound
    have hw0 : w = 0 := eq_bv64_lit hw64 rfl hc
    exact hQ 1#64 (Or.inr ⟨rfl, fun h => nomatch (hw0 ▸ h)⟩)
  · have hwPos : 0 < w := pos_bv64_ne0 hw64 hc
    have haxFit := haxF hwPos
    have hAx12Fit : auxOff + 12 * w ≤ witBs.length := Nat.le_trans (Nat.le_add_right _ _) haxFit
    c0_hfast_nogrp_nobound
    refine wp_load_u32_eq rfl
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right 4 hwPos) bOff) hbF) hwLen hm2 ?_
    c0_hfast_nogrp_nobound
    let b0 := rdU32At witBs bOff
    let accOff (k : Nat) : Nat :=
      if k = 0 then auxOff else auxOff + 12 * w + 48 * w * (k - 1) + 12 * w
    let accAt (k j : Nat) := rdU32At witBs (accOff k + 4 * j)
    let termAt (k j : Nat) := rdU32At witBs (auxOff + 12 * w + 48 * w * (k - 1) + 4 * j)
    have hAccAtDef (k j : Nat) :
        accAt k j = (if k = 0 then rdU32At witBs (auxOff + 4 * j)
          else rdU32At witBs (auxOff + 12 * w + 48 * w * (k - 1) + 12 * w + 4 * j)) := by
      dsimp [accAt, accOff]; cases k <;> rfl
    have hW4 : (BitVec.ofNat 64 w <<< 2) = BitVec.ofNat 64 (4 * w) :=
      bv64_shl2 (mul_lt_d 4 hwBd rfl)
    have hW12 : BitVec.ofNat 64 w * 12 = BitVec.ofNat 64 (12 * w) :=
      bv64_mul_lit_comm w 12 (Nat.mul_comm w 12 ▸ mul_lt_d 12 hwBd rfl) hw64 rfl
    have hW48Lt : 48 * w < 2 ^ 64 := mul_lt_d 48 hwBd rfl
    have hW48 : BitVec.ofNat 64 w * 48 = BitVec.ofNat 64 (48 * w) :=
      bv64_mul_lit_comm w 48 (Nat.mul_comm w 48 ▸ hW48Lt) hw64 rfl
    let st0Prop (jLim : Nat) : Prop :=
      ∀ j < jLim, CheckIteRaw aigBs (accAt 0 j) b0 (rdU32At witBs (aOff + 4 * j)) 0
        (rdU32At witBs (auxOff + 4 * w + 8 * j)) (rdU32At witBs (auxOff + 4 * w + 8 * j + 4))
    refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ st0Prop w)
      (fun rem xs mL =>
        ∃ j : Nat, j < w ∧ rem = w - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ st0Prop j)
      (fun _ _ mEnd h => by
        rcases h with ⟨rfl, hSt0⟩; dsimp only [Blocks.get_here]; c0_hsplit_nobound
        · have hw1 : w = 1 := eq_bv64_lit hw64 rfl hc
          exact wp_u32_eq_loop hwLen hwPos hw32 (mul_fit_le hAx12Fit rfl) hoF hm2 hRet0 fun hCp1 =>
            hQ 1#64 (Or.inr ⟨rfl, fun _ =>
              ⟨fun j hj => by simpa [hAccAtDef] using hSt0 j hj,
               fun k hk1 hk2 => absurd (Nat.lt_of_le_of_lt hk1 (hw1 ▸ hk2)) (Nat.lt_irrefl 1),
               fun j hj => by simpa only [hw1, Nat.sub_self, ↓reduceIte] using hCp1 j hj⟩⟩)
        · have hwNe1 : w ≠ 1 := ne_bv64_lit hw64 rfl hc
          have hw2 : 1 < w := Nat.lt_of_le_of_ne hwPos hwNe1.symm
          c0_hfast_nogrp_nobound
          let stgProp (kLim : Nat) : Prop :=
            ∀ k, 1 ≤ k → k < kLim →
              let base := auxOff + 12 * w + 48 * w * (k - 1)
              (∀ j < w, CheckIteRaw aigBs (termAt k j) (rdU32At witBs (bOff + 4 * k))
                (if k ≤ j then rdU32At witBs (aOff + 4 * (j - k)) else 0) 0
                (rdU32At witBs (base + 4 * w + 8 * j)) (rdU32At witBs (base + 4 * w + 8 * j + 4))) ∧
              (∀ j < w,
                let faOff := base + 16 * w + 32 * j
                let cin := if j = 0 then 0 else rdU32At witBs (base + 16 * w + 32 * (j - 1) + 28)
                CheckFaRaw aigBs (accAt k j) (rdU32At witBs (faOff + 28))
                  (accAt (k - 1) j) (termAt k j) cin
                  (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
                  (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
                  (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
                  (rdU32At witBs (faOff + 24)))
          refine wp_loop_break_group
            (fun xs mEnd => m = mEnd ∧ xs.1 = wit + BitVec.ofNat 64 (accOff (w - 1)) ∧ stgProp w)
            (fun rem xs mL =>
              ∃ k : Nat, 1 ≤ k ∧ k < w ∧ rem = w - k ∧ xs.1 = BitVec.ofNat 64 k ∧ m = mL ∧
              xs.2.1 = wit + BitVec.ofNat 64 (accOff (k - 1)) ∧ stgProp k)
            (fun _ xs mEnd h => by
              rcases h with ⟨rfl, hFinP, hStgAll⟩; rcases xs with ⟨finP, ⟨⟩⟩
              dsimp only at hFinP; subst hFinP; dsimp only [Blocks.get_here]
              have hwm1Pos : 0 < w - 1 := Nat.sub_pos_of_lt hw2
              have hFinFit : accOff (w - 1) + 4 * w ≤ witBs.length := by
                dsimp [accOff]; simp only [Nat.ne_of_gt hwm1Pos, ↓reduceIte]; rw [mul_add_eq]
                exact mul_fit_le (prev_step_fit hwm1Pos (Nat.le_refl _) haxFit) rfl
              exact wp_u32_eq_loop hwLen hwPos hw32 hFinFit hoF hm2 hRet0 fun hCp =>
                hQ 1#64 (Or.inr ⟨rfl, fun _ =>
                  ⟨fun j hj => by simpa [hAccAtDef] using hSt0 j hj,
                   fun k hk1 hk2 => ⟨(hStgAll k hk1 hk2).1,
                     fun j hj => by simpa [hAccAtDef] using (hStgAll k hk1 hk2).2 j hj⟩,
                   fun j hj => by
                     change rdU32At witBs (outOff + 4 * j) =
                       if w - 1 = 0 then rdU32At witBs (auxOff + 4 * j)
                       else rdU32At witBs (auxOff + 12 * w + 48 * w * (w - 1 - 1) + 12 * w + 4 * j)
                     rw [← hAccAtDef]; exact hCp j hj⟩⟩))
            ?_ (fun _ L _ hL => hL (w - 1) (1, wit + BitVec.ofNat 64 auxOff, ()) m
              ⟨1, Nat.le_refl 1, hw2, rfl, rfl, rfl, by simp [accOff],
               fun _ hk1 hk2 => absurd (Nat.lt_of_le_of_lt hk1 hk2) (Nat.lt_irrefl 1)⟩)
          rintro Bk Lk remk ⟨kv, prevP, ⟨⟩⟩ mL hBk hLk
            ⟨k, hk1, hkLt, hremk, rfl, rfl, rfl, hStgInv⟩
          subst hremk; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
          have hk64 : k < 2 ^ 64 := Nat.lt_trans hkLt hw64
          have hBaseFit : auxOff + 12 * w + 48 * w * (k - 1) + 48 * w ≤ witBs.length :=
            prev_step_fit hk1 (Nat.le_sub_one_of_lt hkLt) haxFit
          let base := auxOff + 12 * w + 48 * w * (k - 1)
          have hBase64 : base < 2 ^ 64 :=
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hwPos))
              (Nat.le_trans hBaseFit hwLen)
          let bPtr := wit + BitVec.ofNat 64 auxOff + BitVec.ofNat 64 w * (12 : BitVec 64) +
            (BitVec.ofNat 64 k - (1 : BitVec 64)) * (BitVec.ofNat 64 w * (48 : BitVec 64))
          have hTermPtr : bPtr = wit + BitVec.ofNat 64 base := by
            have h12 : auxOff + 12 * w < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBase64
            have hkm : (k - 1) * (48 * w) < 2 ^ 64 :=
              Nat.mul_comm (48 * w) (k - 1) ▸ Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hBase64
            dsimp only [bPtr]
            rw [hW12, hW48, bv64_add_ofNat wit h12, bv64_sub_lit k 1 hk1 hk64,
              bv64_mul_ofNat hkm (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk64) hW48Lt,
              Nat.mul_comm (k - 1) (48 * w), bv64_add_ofNat wit hBase64]
          have hMuxPtr : bPtr + (BitVec.ofNat 64 w <<< 2) =
              wit + BitVec.ofNat 64 (base + 4 * w) := by
            rw [hTermPtr, hW4, bv64_add_ofNat wit (mul_lt64_fit hwPos hBaseFit hwLen rfl)]
          have hNextPtr : bPtr + BitVec.ofNat 64 w * (12 : BitVec 64) =
              wit + BitVec.ofNat 64 (base + 12 * w) := by
            rw [hTermPtr, hW12, bv64_add_ofNat wit (mul_lt64_fit hwPos hBaseFit hwLen rfl)]
          refine wp_load_u32_shl2 rfl hkLt hbF hwLen hm2 ?_
          let bk := rdU32At witBs (bOff + 4 * k)
          let tmProp (jLim : Nat) : Prop :=
            ∀ j < jLim, CheckIteRaw aigBs (termAt k j) bk
              (if k ≤ j then rdU32At witBs (aOff + 4 * (j - k)) else 0) 0
              (rdU32At witBs (base + 4 * w + 8 * j)) (rdU32At witBs (base + 4 * w + 8 * j + 4))
          refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ tmProp w)
            (fun rem xs mL =>
              ∃ j : Nat, j < w ∧ rem = w - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ tmProp j)
            (fun _ _ mEnd h => by
              rcases h with ⟨rfl, hTmAll⟩; dsimp only [Blocks.get_here]
              have hPrevFit : accOff (k - 1) + 4 * w ≤ witBs.length := by
                dsimp [accOff]; by_cases hk2 : k - 1 = 0
                · simp only [hk2, ↓reduceIte]; exact mul_fit_le hAx12Fit rfl
                · simp only [hk2, ↓reduceIte]; rw [mul_add_eq]
                  exact mul_fit_le (prev_step_fit (Nat.pos_of_ne_zero hk2)
                    (Nat.sub_le_sub_right (Nat.le_of_lt hkLt) 1) haxFit) rfl
              have hAddAux : bPtr + BitVec.ofNat 64 w * (12 : BitVec 64) +
                  (BitVec.ofNat 64 w <<< 2) = wit + BitVec.ofNat 64 (base + 16 * w) := by
                rw [hNextPtr, hW4, bv64_add_ofNat wit
                    (mul_add_eq base 12 4 w ▸ mul_lt64_fit hwPos hBaseFit hwLen rfl), mul_add_eq]
              refine stepCall_nz (P := ∀ j < w,
                let faOff := base + 16 * w + 32 * j
                let cin := if j = 0 then 0 else rdU32At witBs (base + 16 * w + 32 * (j - 1) + 28)
                CheckFaRaw aigBs (accAt k j) (rdU32At witBs (faOff + 28))
                  (accAt (k - 1) j) (termAt k j) cin
                  (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
                  (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
                  (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
                  (rdU32At witBs (faOff + 24))) hRet0 (by
                dsimp only [vals, Arg.val]
                exact hAdd _ m _ X ⟨aigBs, witBs, wit, accOff (k - 1), base,
                  base + 12 * w, base + 16 * w, w, false, R1, R2, hWf, hwLen, hw32, hPrevFit,
                  mul_fit_le hBaseFit rfl, mul_add_eq base 12 4 w ▸ mul_fit_le hBaseFit rfl,
                  mul_add_eq base 16 32 w ▸ hBaseFit, rfl, hTermPtr, hNextPtr, hAddAux,
                  by simpa using bv64_shl1 (mul_lt_d 2 hwBd rfl), hm1, hm2,
                  fun rc h => ⟨rfl, h.imp_right fun h2 => ⟨h2.1, fun j hj => by
                    have hAccKEq : rdU32At witBs (base + 12 * w + 4 * j) = accAt k j := by
                      simp [accAt, accOff, Nat.ne_of_gt hk1, base]
                    simpa [hAccKEq, accAt, termAt, base] using h2.2 j hj⟩⟩⟩) fun hAddK => ?_
              have hStgInv' : stgProp (k + 1) := fun q hq1 hqLt =>
                if hqk : q < k then hStgInv q hq1 hqk
                else (Nat.le_antisymm (Nat.le_of_lt_succ hqLt) (Nat.le_of_not_lt hqk)) ▸
                  ⟨hTmAll, hAddK⟩
              have hNextAccEq : wit + BitVec.ofNat 64 (base + 12 * w) =
                  wit + BitVec.ofNat 64 (accOff k) := by simp [accOff, Nat.ne_of_gt hk1, base]
              have hk1_64 : k + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hkLt hw64
              c0_hsplit_nobound
              · c0_hfast_nogrp_nobound
                exact hLk (w - (k + 1)) _ m (Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self k))
                  ⟨k + 1, Nat.succ_pos k, nat_add1_lt_of_mod hk1_64 hw64 hc, rfl,
                    bv64_ofNat_add_lit k 1 hk1_64, rfl, hNextPtr.trans hNextAccEq, hStgInv'⟩
              · c0_hfast_nogrp_nobound
                have hkeq : k + 1 = w := nat_add1_eq_of_not_mod hkLt hw64 hc
                exact hBk (_, ()) m
                  ⟨rfl, by dsimp only; rw [hNextPtr, hNextAccEq, ← hkeq, Nat.add_sub_cancel],
                   hkeq ▸ hStgInv'⟩)
            ?_ (fun _ L _ hL => hL w (0, ()) m
              ⟨0, hwPos, (Nat.sub_zero w).symm, rfl, rfl, fun _ hj => nomatch hj⟩)
          rintro Btm Ltm remt ⟨jv, ⟨⟩⟩ mL hBtm hLtm ⟨j, hjLt, hremt, rfl, rfl, hTmInv⟩
          subst hremt; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
          have hj64 : j < 2 ^ 64 := Nat.lt_trans hjLt hw64
          refine wp_load_u32_shl2 hTermPtr hjLt (mul_fit_le hBaseFit rfl) hwLen hm2 ?_
          have hAuxFitJ : base + 4 * w + 8 * j + 8 ≤ witBs.length :=
            shift_aux_fit hjLt (mul_fit_le hBaseFit rfl)
          have hAux64J : base + 4 * w + 8 * j < 2 ^ 64 := add8_lt64 hAuxFitJ hwLen
          have hAuxJ : bPtr + (BitVec.ofNat 64 w <<< 2) + (BitVec.ofNat 64 j <<< 3) =
              wit + BitVec.ofNat 64 (base + 4 * w + 8 * j) := by
            rw [hMuxPtr, bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hAux64J),
              bv64_add_ofNat wit hAux64J]
          c0_hsplit_nobound
          · rw [Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hj64] at hc; c0_hfast_nogrp_nobound
            refine wp_load_u32_shl2_idx rfl (bv64_sub_ofNat hc hj64)
              (Nat.lt_of_le_of_lt (Nat.sub_le j k) hjLt) haF hwLen hm2 ?_
            refine stepCall_nz hRet0 (hIte _ m _ X ⟨aigBs, witBs, wit, base + 4 * w + 8 * j,
              R1, R2, hWf, hwLen, hAuxFitJ, hAuxJ, hm1, hm2,
              fun rc h => ⟨rfl, by simpa [termAt, base] using h⟩⟩) fun hIteJ => ?_
            exact wp_loop_inc1 hjLt hw64 hLtm hBtm
              (forall_lt_succ hTmInv (by simpa [hc] using hIteJ))
          · rw [Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hj64] at hc
            refine stepCall_nz hRet0 (hIte _ m _ X ⟨aigBs, witBs, wit, base + 4 * w + 8 * j,
              R1, R2, hWf, hwLen, hAuxFitJ, hAuxJ, hm1, hm2,
              fun rc h => ⟨rfl, by simpa [termAt, base] using h⟩⟩) fun hIteJ => ?_
            exact wp_loop_inc1 hjLt hw64 hLtm hBtm
              (forall_lt_succ hTmInv (by simpa [hc] using hIteJ)))
      ?_ (fun _ L _ hL => hL w (0, ()) m
        ⟨0, hwPos, (Nat.sub_zero w).symm, rfl, rfl, fun _ hj => nomatch hj⟩)
    rintro B0 L0 rem0 ⟨jv, ⟨⟩⟩ mL hB0 hL0 ⟨j, hjLt, hrem0, rfl, rfl, hSt0Inv⟩
    subst hrem0; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_load_u32_shl2 rfl hjLt haF hwLen hm2 ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_shl2 rfl hjLt (mul_fit_le hAx12Fit rfl) hwLen hm2 ?_; c0_hfast_nogrp_nobound
    have hAux0FitJ : auxOff + 4 * w + 8 * j + 8 ≤ witBs.length := shift_aux_fit hjLt hAx12Fit
    have hAux0_64J : auxOff + 4 * w + 8 * j < 2 ^ 64 := add8_lt64 hAux0FitJ hwLen
    have hAux0J : wit + BitVec.ofNat 64 auxOff + (BitVec.ofNat 64 w <<< 2) +
        (BitVec.ofNat 64 j <<< 3) = wit + BitVec.ofNat 64 (auxOff + 4 * w + 8 * j) := by
      rw [hW4, bv64_add_ofNat wit (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hAux0_64J),
        bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hAux0_64J),
        bv64_add_ofNat wit hAux0_64J]
    refine stepCall_nz hRet0 (hIte _ m _ X ⟨aigBs, witBs, wit, auxOff + 4 * w + 8 * j, R1, R2,
      hWf, hwLen, hAux0FitJ, hAux0J, hm1, hm2,
      fun rc h => ⟨rfl, by simpa [accAt, accOff] using h⟩⟩) fun hIteJ => ?_
    exact wp_loop_inc1 hjLt hw64 hL0 hB0 (forall_lt_succ hSt0Inv hIteJ)

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
