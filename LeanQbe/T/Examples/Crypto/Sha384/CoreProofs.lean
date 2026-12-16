/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Crypto.Sha384.Spec
public import LeanQbe.T.Examples.Crypto.Sha384.Program
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Crypto.Sha512.ProofsWp

/-!
# Core WP Proofs, Memory Lemmas, & Wf/DOIT Checks (`Sha384.CoreProofs`)
Proves (`<= std3`, `0` sorry, `0` warnings): pure/BitVec/SepLog helpers, `Sha384CtxMem` chain
lemmas, `Fn.Wf` for every function in `sha384Mod`, `sha384Mod_acyclic`, `sha384Mod_acyclicTrie`,
`sha384Mod_doitSafe`, and `Func.wp` contracts for the 10 base procedures (4 reused `Sha512` core
+ 6 SHA-384 primitives).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha384

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Crypto.Sha512.Spec LeanQbe.T.Examples.Crypto.Sha384.Spec
open Std.ExtHashMap

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem n_mul8_add_le {i n m : Nat} (hi : i < n) (h : 8 * n ≤ m) : 8 * i + 8 ≤ m :=
  Nat.le_trans (Nat.mul_succ 8 i ▸ Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hi)) h
private theorem n_mul8_add_lt {k j m : Nat} (hk : k < m) (hj : j < 8) : 8 * k + j < 8 * m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
    (Nat.mul_succ 8 k ▸ Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hk))
private theorem n_mul8_add_div {k j : Nat} (hj : j < 8) : (8 * k + j) / 8 = k := by
  rw [Nat.mul_add_div (d_true rfl), Nat.div_eq_of_lt hj, Nat.add_zero]
private theorem n_mul8_add_mod {k j : Nat} (hj : j < 8) : (8 * k + j) % 8 = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
private theorem n_add_lt {a b c d : Nat} (h : a + b ≤ c) (hd : decide (d < b) = true) : a + d < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true hd) a) h

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (h : loadVal m t p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs} (h : storeOk m t p)
    (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (t := t) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs} (h : storeOk m t p)
    (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (t := t) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_jnz_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {e1 e2 : Expr Val Cont rs} (ht : c = true → wp Γ Q X e1 m)
    (hf : c = false → wp Γ Q X e2 m) : wp Γ Q X (.jnz (Arg.var c) e1 e2) m := ⟨ht, hf⟩

/-! ## 1. Pure BitVec, Endianness, Memory Helpers, & Streaming SHA-384 Chain -/
public theorem k512Imm_eq {t : Nat} (ht : t < 80) : Sha512.k512Imm t = k512 t :=
  Sha512.k512Imm_eq ht
private theorem getLsbD_bswapBits_go (x : BitVec 64) : ∀ n i, i < 8 * n → n ≤ 8 →
      (bswapBits.go x n).getLsbD i = x.getLsbD (8 * (n - 1 - i / 8) + i % 8)
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, hn => by
    rw [bswapBits.go.eq_2, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · simp [h8, Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8]
    · have hge : 8 ≤ i := Nat.le_of_not_lt h8
      have hi' : i - 8 < 8 * n := by
        rw [Nat.mul_succ, Nat.add_comm] at hi; exact Nat.sub_lt_left_of_lt_add hge hi
      have ih := getLsbD_bswapBits_go x n (i - 8) hi' (Nat.le_of_succ_le hn)
      have hdiv : i / 8 = (i - 8) / 8 + 1 := by
        conv => lhs; rw [← Nat.sub_add_cancel hge]
        exact Nat.add_div_right _ (d_true rfl)
      have hmod : i % 8 = (i - 8) % 8 := by
        conv => lhs; rw [← Nat.sub_add_cancel hge]
        exact Nat.add_mod_right _ 8
      simp only [h8, ↓reduceIte]
      rw [ih, hdiv, hmod, Nat.add_sub_cancel, Nat.sub_add_eq, Nat.sub_right_comm]
public theorem getLsbD_bswapBits64 (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (bswapBits x).getLsbD i = x.getLsbD (8 * (7 - i / 8) + i % 8) := by
  rw [bswapBits]
  simpa [BitVec.getLsbD_setWidth, hi] using getLsbD_bswapBits_go x 8 i hi (Nat.le_refl 8)
public theorem bv64_ule_maxMsg (x : BitVec 64) : ((BitVec.ofNat 64 Sha512.maxMsgBytes).ule x = true
    → ¬ x.toNat < Sha512.maxMsgBytes) ∧ ((BitVec.ofNat 64 Sha512.maxMsgBytes).ule x = false →
    x.toNat < Sha512.maxMsgBytes) := Sha512.bv64_ule_maxMsg x
public theorem bv64_ule_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
public theorem bv64_sub_nat (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt h ha
  have hab : a - b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hab]
  rw [← Nat.sub_add_comm (Nat.le_of_lt hb), Nat.add_sub_assoc h, Nat.add_mod_left,
    Nat.mod_eq_of_lt hab]
public theorem bv64_add_nat (a b : Nat) (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right a b) hab),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left b a) hab), Nat.mod_eq_of_lt hab]
public theorem bv64_lshr7_nat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> (7 : Nat)) = BitVec.ofNat 64 (n / 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self n 128) hn)]
public theorem bv64_and127_nat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& (127 : BitVec 64)) = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (127 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le n 128) hn)]
public theorem bv64_shl7_nat (q : Nat) (hq : 128 * q < 2 ^ 64) :
    (BitVec.ofNat 64 q <<< (7 : Nat)) = BitVec.ofNat 64 (128 * q) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left q (d_true rfl)) hq),
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, show (2 ^ 7 : Nat) = 128 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt hq]
public theorem bswapBits_packLE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    bswapBits (BitVec.ofNat 64 b0.toNat ||| BitVec.ofNat 64 b1.toNat <<< 8 |||
        BitVec.ofNat 64 b2.toNat <<< 16 ||| BitVec.ofNat 64 b3.toNat <<< 24 |||
        BitVec.ofNat 64 b4.toNat <<< 32 ||| BitVec.ofNat 64 b5.toNat <<< 40 |||
        BitVec.ofNat 64 b6.toNat <<< 48 ||| BitVec.ofNat 64 b7.toNat <<< 56) =
      bytesToU64BE b0 b1 b2 b3 b4 b5 b6 b7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [getLsbD_bswapBits64 _ i hi]
  have hr : i % 8 < 8 := Nat.mod_lt i (d_true rfl)
  let j := 8 * (7 - i / 8) + i % 8
  have hj : j < 64 :=
    n_mul8_add_lt (m := 8) (Nat.lt_of_le_of_lt (Nat.sub_le 7 (i / 8)) (d_true rfl)) hr
  simp only [bytesToU64BE, BitVec.getLsbD_or]
  have gL0 := getLsbD_u8_lane64 b0 0 j hj; have gR7 := getLsbD_u8_lane64 b7 0 i hi
  rw [Nat.mul_zero, BitVec.shiftLeft_zero] at gL0 gR7
  have gL := fun (b : UInt8) k => getLsbD_u8_lane64 b k j hj
  have gR := fun (b : UInt8) k => getLsbD_u8_lane64 b k i hi
  rw [gL0, gL b1 1, gL b2 2, gL b3 3, gL b4 4, gL b5 5, gL b6 6, gL b7 7,
      gR b0 7, gR b1 6, gR b2 5, gR b3 4, gR b4 3, gR b5 2, gR b6 1, gR7]
  simp only [show j / 8 = 7 - i / 8 from n_mul8_add_div hr,
    show j % 8 = i % 8 from n_mul8_add_mod hr]
  rcases hq : i / 8 with _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first
    | (simp; done)
    | (have hq8 : i / 8 < 8 := Nat.div_lt_of_lt_mul hi; rw [hq] at hq8
       exact absurd hq8 (Nat.not_lt.mpr (Nat.le_add_left 8 n)))
public theorem storeLE_bswapBits_eq_u64ToBytesBE (v : BitVec 64) :
    [{ toBitVec := BitVec.setWidth 8 (bswapBits v) },
     { toBitVec := BitVec.setWidth 8 (bswapBits v >>> 8) },
     { toBitVec := BitVec.setWidth 8 (bswapBits v >>> 16) },
     { toBitVec := BitVec.setWidth 8 (bswapBits v >>> 24) },
     { toBitVec := BitVec.setWidth 8 (bswapBits v >>> 32) },
     { toBitVec := BitVec.setWidth 8 (bswapBits v >>> 40) },
     { toBitVec := BitVec.setWidth 8 (bswapBits v >>> 48) },
     { toBitVec := BitVec.setWidth 8 (bswapBits v >>> 56) }] = u64ToBytesBE v := by
  have hs : ∀ k < 8, ({ toBitVec := BitVec.setWidth 8 (bswapBits v >>> (8 * k)) } : UInt8) =
      { toBitVec := BitVec.setWidth 8 (v >>> (56 - 8 * k)) } := by
    intro k hk; congr 1; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
    rw [getLsbD_bswapBits64 v (8 * k + j) (n_mul8_add_lt hk hj), n_mul8_add_div hj,
      n_mul8_add_mod hj, Nat.mul_sub_left_distrib]
  dsimp only [u64ToBytesBE]; simp only [List.cons.injEq, and_true]
  exact ⟨by simpa using hs 0 (d_true rfl), by simpa using hs 1 (d_true rfl),
    by simpa using hs 2 (d_true rfl), by simpa using hs 3 (d_true rfl),
    by simpa using hs 4 (d_true rfl), by simpa using hs 5 (d_true rfl),
    by simpa using hs 6 (d_true rfl), by simpa using hs 7 (d_true rfl)⟩
public theorem loadVal_bytes_u8 {base : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : loadVal m i8 (base + BitVec.ofNat 64 i) = some bs[i].toBitVec :=
  Sha512.loadVal_bytes_u8 hi hlen hm
public theorem store_bytes_u8 {base : BitVec 64} {bs : List UInt8} {i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : storeOk m i8 (base + BitVec.ofNat 64 i) ∧
      (bytes base (bs.set i ⟨v⟩) ⋆ R) (storeMem m i8 (base + BitVec.ofNat 64 i) v) :=
  Sha512.store_bytes_u8 v hi hlen hm
public theorem loadVal_bytes_u64_readU64BE {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : ∃ v : BitVec 64,
      loadVal m i64 (base + BitVec.ofNat 64 off) = some v ∧ bswapBits v = readU64BE bs off := by
  refine ⟨_, loadVal_bytes_u64 hoff hlen hm, ?_⟩; rw [bswapBits_packLE]
  have hget : ∀ k (hk : off + k < bs.length), bs.getD (off + k) 0 = bs[off + k]'hk :=
    fun k hk => by simp [List.getD, List.getElem?_eq_getElem hk]
  have h0 : bs.getD off 0 =
      bs[off]'(Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (d_true rfl)) hoff) :=
    by simpa using hget 0 (n_add_lt hoff rfl)
  dsimp only [readU64BE]; rw [h0, hget 1 (n_add_lt hoff rfl), hget 2 (n_add_lt hoff rfl),
    hget 3 (n_add_lt hoff rfl), hget 4 (n_add_lt hoff rfl), hget 5 (n_add_lt hoff rfl),
    hget 6 (n_add_lt hoff rfl), hget 7 (n_add_lt hoff rfl)]
public theorem store_bytes_u64_be {base : BitVec 64} {bs : List UInt8} {off : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : storeOk m i64 (base + BitVec.ofNat 64 off) ∧ (bytes base
      (bs.take off ++ u64ToBytesBE v ++ bs.drop (off + 8)) ⋆ R) (storeMem m i64 (base +
      BitVec.ofNat 64 off) (bswapBits v)) := Sha512.store_bytes_u64_be v hoff hlen hm
public theorem store_bytes_u64_zero {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : storeOk m i64 (base + BitVec.ofNat 64 off) ∧ (bytes base
      (bs.take off ++ List.replicate 8 0 ++ bs.drop (off + 8)) ⋆ R) (storeMem m i64 (base +
      BitVec.ofNat 64 off) 0#64) := Sha512.store_bytes_u64_zero hoff hlen hm
public theorem store_bytes_u64_xorPad {dst src : BitVec 64} {dbs sbs : List UInt8} {off : Nat}
    (pad : UInt8) {R : Mem 64 → Prop} {m : Mem 64} (hd : off + 8 ≤ dbs.length)
    (hs : off + 8 ≤ sbs.length) (hdlen : dbs.length ≤ 2 ^ 64) (hslen : sbs.length ≤ 2 ^ 64)
    (hm : (bytes dst dbs ⋆ bytes src sbs ⋆ R) m) : ∃ v : BitVec 64,
      loadVal m i64 (src + BitVec.ofNat 64 off) = some v ∧ storeOk m i64 (dst + BitVec.ofNat 64 off)
      ∧ (bytes dst (dbs.take off ++ ((sbs.drop off).take 8).map (· ^^^ pad) ++ dbs.drop (off + 8)) ⋆
      bytes src sbs ⋆ R) (storeMem m i64 (dst + BitVec.ofNat 64 off)
      (v ^^^ repByteWord64 pad)) := Sha512.store_bytes_u64_xorPad pad hd hs hdlen hslen hm
public theorem wp_call_has {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {S : Spec as bs}
    (hhas : Γ.Has f S) (P : Post bs) (hs : S (vals args) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') : wp Γ Q X (.call f args k) m :=
  Sha512.wp_call_has hhas P hs hk
public theorem bytes_append_sep (a : BitVec 64) (bs1 bs2 : List UInt8)
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    bytes a (bs1 ++ bs2) = bytes a bs1 ⋆ bytes (a + BitVec.ofNat 64 bs1.length) bs2 :=
  Sha512.bytes_append_sep a bs1 bs2 hlen
public theorem bytes_split_at (a : BitVec 64) (bs : List UInt8) (off : Nat) (hoff : off ≤
    bs.length) (hlen : bs.length ≤ 2 ^ 64) : bytes a bs = bytes a (bs.take off) ⋆ bytes (a +
    BitVec.ofNat 64 off) (bs.drop off) := Sha512.bytes_split_at a bs off hoff hlen
public theorem sep_bytes_to_region {a : BitVec 64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hn : bs.length = n) (hm : (bytes a bs ⋆ R) m) : (region a n ⋆ R) m :=
  Sha512.sep_bytes_to_region hn hm
public theorem sep_region_to_bytes {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes a bs ⋆ R) m :=
  Sha512.sep_region_to_bytes hm
public theorem sep_array64_to_region {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : xs.length = n) (hle : 8 * n ≤ 2 ^ 64)
    (hm : (array64 a xs ⋆ R) m) : (region a (8 * n) ⋆ R) m :=
  Sha512.sep_array64_to_region hn hle hm
public theorem sep_region_to_array64 {a : BitVec 64} {k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : 8 * k ≤ 2 ^ 64) (hm : (region a (8 * k) ⋆ R) m) :
    ∃ xs, xs.length = k ∧ (array64 a xs ⋆ R) m := Sha512.sep_region_to_array64 hk hm
public theorem sep_region_split {a : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n1 + n2 ≤ 2 ^ 64) (hm : (region a (n1 + n2) ⋆ R) m) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ R) m := Sha512.sep_region_split hle hm
public theorem sep_region_merge {a : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n1 + n2 ≤ 2 ^ 64) (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ R) m) :
    (region a (n1 + n2) ⋆ R) m := Sha512.sep_region_merge hle hm
public theorem store_region1_u8 {p : BitVec 64} (b : UInt8) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1 ⋆ R) m) :
    storeOk m i8 p ∧ (bytes p [b] ⋆ R) (storeMem m i8 p b.toBitVec) := by
  obtain ⟨bs1, hbs1, hm1⟩ := sep_region_to_bytes hm
  rcases bs1 with _ | ⟨b0, _ | _⟩ <;> simp at hbs1
  obtain ⟨hok, hm'⟩ := store_bytes_u8 (i := 0) b.toBitVec (by simp) (by simp) hm1
  rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at hok hm'; exact ⟨hok, hm'⟩
@[expose] public def k512Words : List (BitVec 64) := List.ofFn (fun i : Fin 80 => k512 i.1)
public theorem k512Words_length : k512Words.length = 80 := Sha512.k512Words_length
public theorem k512Words_getElem {t : Nat} (ht : t < 80) :
    k512Words[t]'(by rw [k512Words_length]; exact ht) = k512 t := Sha512.k512Words_getElem ht
public theorem array64_eq_bytesOf_At (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytesOf (t := i64) ws) := by
  rw [array64_eq_array]; funext m; apply propext
  exact ⟨fun hm => (array_eq_bytesOf (t := i64) p ws h hm).symm,
    fun hm => hm ▸ array_bytes (t := i64) p ws h⟩
public theorem bytesOf_i64_inj : ∀ {xs ys : List (BitVec 64)}, xs.length = ys.length →
      bytesOf (t := i64) xs = bytesOf (t := i64) ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hEq => by
    change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) xs =
      Int.toBytes 8 y.toInt ++ bytesOf (t := i64) ys at hEq
    have hx8 : (Int.toBytes 8 x.toInt).length = 8 := Int.toBytes_length 8 x.toInt
    have hy8 : (Int.toBytes 8 y.toInt).length = 8 := Int.toBytes_length 8 y.toInt
    have hhd : Int.toBytes 8 x.toInt = Int.toBytes 8 y.toInt := by
      have ht := congrArg (List.take 8) hEq
      rwa [List.take_append_of_le_length (hx8 ▸ Nat.le_refl 8),
        List.take_of_length_le (hx8 ▸ Nat.le_refl 8),
        List.take_append_of_le_length (hy8 ▸ Nat.le_refl 8),
        List.take_of_length_le (hy8 ▸ Nat.le_refl 8)] at ht
    have htl : bytesOf (t := i64) xs = bytesOf (t := i64) ys := by
      have hd := congrArg (List.drop 8) hEq
      rwa [List.drop_append_of_le_length (hx8 ▸ Nat.le_refl 8),
        List.drop_of_length_le (hx8 ▸ Nat.le_refl 8),
        List.drop_append_of_le_length (hy8 ▸ Nat.le_refl 8),
        List.drop_of_length_le (hy8 ▸ Nat.le_refl 8), List.nil_append, List.nil_append] at hd
    rw [← BitVec.ofInt_ofBytes_toBytes 64 8 rfl x, ← BitVec.ofInt_ofBytes_toBytes 64 8 rfl y, hhd,
      bytesOf_i64_inj (by simp at hlen; exact hlen) htl]
public theorem bs_to_array64 {p : BitVec 64} {k : Nat} {bs : List UInt8}
    (hk : 8 * k ≤ 2 ^ 64) (hlen : bs.length = 8 * k) : ∃ ws : List (BitVec 64),
      ws.length = k ∧ bytesOf (t := i64) ws = bs ∧ bytes p bs = array64 p ws := by
  obtain ⟨ws, hwlen, harr⟩ := region_to_array64 k hk ⟨bs, hlen, rfl⟩
  have hbytes : bytesOf (t := i64) ws = bs := by
    rw [array64_eq_bytesOf_At p ws (hwlen ▸ hk)] at harr
    have hw8 : (bytesOf (t := i64) ws).length = 8 * k := by rw [bytesOf_length, hwlen]; rfl
    have hl1 := loadBytes_sep_At (hw8 ▸ hk) (m := bs.At p) (R := emp) (by rw [sep_emp]; exact harr)
    have hl2 := loadBytes_sep_At (hlen ▸ hk) (m := bs.At p) (R := emp) (by rw [sep_emp])
    rw [hw8] at hl1; rw [hlen] at hl2; exact Option.some.inj (hl1.symm.trans hl2)
  exact ⟨ws, hwlen, hbytes, by rw [array64_eq_bytesOf_At p ws (hwlen ▸ hk), hbytes]⟩

/-! ### Streaming SHA-384 Chain & Context Predicate (`Sha384CtxMem`) -/
@[expose] public def sha384Chain (acc : List UInt8) : State512 :=
  sha512CompressBlocks (acc.length / 128) initState384 acc 0
@[expose] public def sha384Tail (acc : List UInt8) : List UInt8 :=
  acc.drop (128 * (acc.length / 128))
public theorem sha384Tail_length (acc : List UInt8) : (sha384Tail acc).length = acc.length % 128 :=
  by dsimp only [sha384Tail]; rw [List.length_drop]
     exact Nat.sub_eq_of_eq_add' (Nat.div_add_mod acc.length 128).symm
public theorem sha384Chain_nil : sha384Chain [] = initState384 := rfl
public theorem sha384Tail_nil : sha384Tail [] = [] := rfl
public theorem sha384Chain_append_aligned (acc bs : List UInt8) (hal : acc.length % 128 = 0) :
    sha384Chain (acc ++ bs) = sha512CompressBlocks (bs.length / 128) (sha384Chain acc) bs 0 ∧
    sha384Tail (acc ++ bs) = bs.drop (128 * (bs.length / 128)) := by
  let p := acc.length / 128; let q := bs.length / 128
  have hp : acc.length = 128 * p := by
    have hd := Nat.div_add_mod acc.length 128; rw [hal, Nat.add_zero] at hd; exact hd.symm
  have hdiv : (acc ++ bs).length / 128 = p + q := by
    rw [List.length_append, hp, Nat.mul_add_div (d_true rfl)]
  exact ⟨by dsimp only [sha384Chain]; rw [hdiv, sha512CompressBlocks_append_exact p q _ acc bs hp],
    by dsimp only [sha384Tail]
       rw [hdiv, Nat.mul_add, ← hp, List.drop_append,
         List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]⟩
public theorem sha384Chain_fill_partial (acc bs : List UInt8)
    (hcan : 128 - acc.length % 128 ≤ bs.length) : let need := 128 - acc.length % 128
    let acc1 := acc ++ bs.take need; let bs1 := bs.drop need; acc1.length % 128 = 0 ∧
    sha384Chain acc1 = sha512Compress (sha384Chain acc)
      (Block512.ofBytesBE (sha384Tail acc ++ bs.take need) 0) ∧ acc1 ++ bs1 = acc ++ bs := by
  intro need acc1 bs1; have htake : (bs.take need).length = need := List.length_take_of_le hcan
  have hmlt : acc.length % 128 ≤ 128 := Nat.le_of_lt (Nat.mod_lt _ (d_true rfl))
  refine ⟨by dsimp only [acc1, need]
             rw [List.length_append, htake, (Nat.div_add_mod acc.length 128).symm, Nat.add_assoc,
               Nat.add_sub_of_le hmlt, ← Nat.mul_succ, Nat.mul_mod_right], ?_, by
    simp [acc1, bs1, List.append_assoc]⟩
  let q := acc.length / 128; let full := acc.take (128 * q); let tail := sha384Tail acc
  have hfull : full.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
  have hacc : full ++ tail = acc := List.take_append_drop (128 * q) acc
  have hblk : (tail ++ bs.take need).length = 128 := by
    rw [List.length_append, sha384Tail_length, htake, Nat.add_sub_of_le hmlt]
  have hacc1_eq : acc1 = full ++ (tail ++ bs.take need) := by
    dsimp only [acc1]; rw [← hacc, List.append_assoc]
  have hdiv1 : acc1.length / 128 = q + 1 := by
    rw [hacc1_eq, List.length_append, hfull, hblk, ← Nat.mul_succ,
      Nat.mul_div_right _ (d_true rfl)]
  have hpref : sha512CompressBlocks q initState384 full 0 = sha384Chain acc := by
    have hsp := sha512CompressBlocks_split q 0 initState384 full tail 0
      (by rw [Nat.zero_add, hfull]; exact Nat.le_refl _)
    dsimp only [sha512CompressBlocks] at hsp; rw [Nat.add_zero, hacc] at hsp; exact hsp.symm
  dsimp only [sha384Chain]
  rw [hdiv1, hacc1_eq, sha512CompressBlocks_append_exact q 1 initState384 full _ hfull, hpref]; rfl
public theorem sha384Chain_append_short (acc bs : List UInt8)
    (hlt : acc.length % 128 + bs.length < 128) :
    sha384Chain (acc ++ bs) = sha384Chain acc ∧ sha384Tail (acc ++ bs) = sha384Tail acc ++ bs := by
  let q := acc.length / 128
  have hdiv : (acc ++ bs).length / 128 = q := by
    rw [List.length_append, (Nat.div_add_mod acc.length 128).symm, Nat.add_assoc,
      Nat.mul_add_div (d_true rfl), Nat.div_eq_of_lt hlt, Nat.add_zero]
  exact ⟨by dsimp only [sha384Chain]; rw [hdiv]
            have hsp := sha512CompressBlocks_split q 0 initState384 acc bs 0
              (Nat.zero_add _ ▸ Nat.mul_div_le _ 128)
            dsimp only [sha512CompressBlocks] at hsp; rw [Nat.add_zero] at hsp; exact hsp,
    by dsimp only [sha384Tail]; rw [hdiv, List.drop_append_of_le_length (Nat.mul_div_le _ 128)]⟩
public theorem sha384_eq_stream_final (acc : List UInt8) :
    let tail := sha384Tail acc; let hi := BitVec.ofNat 64 ((8 * acc.length) / 2 ^ 64)
    let lo := BitVec.ofNat 64 (8 * acc.length); (if tail.length < 112 then sha512Compress
      (sha384Chain acc) ((packPaddedBlock tail 0x80).withBitLen hi lo) else sha512Compress
      (sha512Compress (sha384Chain acc) (packPaddedBlock tail 0x80)) (lenOnlyBlock hi lo)) =
      sha384State acc := by
  have h := sha384Stream_state_eq [] acc rfl
  dsimp only at h
  have h0 : sha512CompressBlocks 0 initState384 [] 0 = initState384 := rfl
  rw [List.length_nil, Nat.zero_div, h0, Nat.zero_add, List.nil_append] at h
  dsimp only [sha384Chain, sha384Tail]
  rw [← h]
  dsimp only [sha512FinalizeTail]
@[expose] public def Sha384CtxMem (acc : List UInt8) (ctx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 128
  array64 ctx (sha384Chain acc).toList ⋆ bytes (ctx + 64) (sha384Tail acc) ⋆
    region (ctx + 64 + BitVec.ofNat 64 r) (128 - r) ⋆ region (ctx + 192) 128
public theorem sha384CtxMem_aligned {acc : List UInt8} {ctx : BitVec 64}
    (hal : acc.length % 128 = 0) : Sha384CtxMem acc ctx =
      (array64 ctx (sha384Chain acc).toList ⋆ region (ctx + 64) 128 ⋆ region (ctx + 192) 128) := by
  have hnil : sha384Tail acc = [] :=
    List.eq_nil_of_length_eq_zero (by rw [sha384Tail_length]; exact hal)
  dsimp only [Sha384CtxMem]; rw [hal, hnil]; unfold bytes
  rw [← eq_nil_At (ctx + 64), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  sep_perm!
public theorem sha384CtxMem_nil (ctx : BitVec 64) : Sha384CtxMem [] ctx =
    (array64 ctx initState384.toList ⋆ region (ctx + 64) 128 ⋆ region (ctx + 192) 128) :=
  sha384CtxMem_aligned rfl
public theorem sha384CtxMem_to_region {acc : List UInt8} {ctx : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Sha384CtxMem acc ctx ⋆ R) m) : (region ctx 320 ⋆ R) m := by
  dsimp only [Sha384CtxMem] at hm; let r := acc.length % 128
  have h1 := sep_array64_to_region (a := ctx) (n := 8) (R := bytes (ctx + 64) (sha384Tail acc) ⋆
    region (ctx + 64 + BitVec.ofNat 64 r) (128 - r) ⋆ region (ctx + 192) 128 ⋆ R)
    (state512_toList_length _) (by decide) (fperm% hm)
  have h2 := sep_bytes_to_region (a := ctx + 64) (n := r) (R := region ctx 64 ⋆ region (ctx + 64 +
    BitVec.ofNat 64 r) (128 - r) ⋆ region (ctx + 192) 128 ⋆ R) (sha384Tail_length acc) (fperm% h1)
  have hr128 : r + (128 - r) = 128 := Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ (d_true rfl)))
  have h3 := sep_region_merge (a := ctx + 64) (n1 := r) (n2 := 128 - r)
    (R := region ctx 64 ⋆ region (ctx + 192) 128 ⋆ R) (hr128.symm ▸ d_true rfl) (fperm% h2)
  rw [hr128] at h3
  have h4 := sep_region_merge (a := ctx) (n1 := 64) (n2 := 128) (R := region (ctx + 192) 128 ⋆ R)
    (by decide) (by rw [show (BitVec.ofNat 64 64) = 64#64 from rfl]; exact fperm% h3)
  rw [show (64 + 128 : Nat) = 192 from rfl] at h4
  exact sep_region_merge (a := ctx) (n1 := 192) (n2 := 128) (R := R) (by decide)
    (by rw [show BitVec.ofNat 64 192 = 192#64 from rfl]; exact fperm% h4)

/-! ## 2. Reused SHA-512 Core Specs & WP Proofs (`sha512_init_k` .. `sha512_finalize_tail`) -/
private theorem store_array64_step (base a : BitVec 64) (xs : List (BitVec 64)) (i : Nat)
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m) :
    storeOk m i64 a ∧ (array64 base (xs.set i v) ⋆ R) (storeMem m i64 a v) := by
  subst ha; exact store_array64 v hi hm
private theorem load_array64_step (base a : BitVec 64) (xs : List (BitVec 64)) (i : Nat)
    {R : Mem 64 → Prop} {m : Mem 64} (ha : a = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m) : loadVal m i64 a = some xs[i] := by
  subst ha; exact loadVal_array64 hi hm
private theorem store8_array64 (st : BitVec 64) (xs : List (BitVec 64))
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hxs : xs.length = 8) (hm : (array64 st xs ⋆ R) m) :
    let m1 := storeMem m i64 st v0; let m2 := storeMem m1 i64 (st + 8) v1
    let m3 := storeMem m2 i64 (st + 16) v2; let m4 := storeMem m3 i64 (st + 24) v3
    let m5 := storeMem m4 i64 (st + 32) v4; let m6 := storeMem m5 i64 (st + 40) v5
    let m7 := storeMem m6 i64 (st + 48) v6
    storeOk m i64 st ∧ storeOk m1 i64 (st + 8) ∧ storeOk m2 i64 (st + 16) ∧
      storeOk m3 i64 (st + 24) ∧ storeOk m4 i64 (st + 32) ∧ storeOk m5 i64 (st + 40) ∧
      storeOk m6 i64 (st + 48) ∧ storeOk m7 i64 (st + 56) ∧
      (array64 st [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ R) (storeMem m7 i64 (st + 56) v7) := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
      ⟨x7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;> first | (simp at hxs; done) | cases rest with
    | cons _ _ => simp at hxs
    | nil =>
      have s0 := store_array64_step st st _ 0 v0 (by simp) (by simp) hm; have s1 :=
        store_array64_step st (st + 8) _ 1 v1 rfl (by simp) s0.2
      have s2 := store_array64_step st (st + 16) _ 2 v2 rfl (by simp) s1.2; have s3 :=
        store_array64_step st (st + 24) _ 3 v3 rfl (by simp) s2.2
      have s4 := store_array64_step st (st + 32) _ 4 v4 rfl (by simp) s3.2; have s5 :=
        store_array64_step st (st + 40) _ 5 v5 rfl (by simp) s4.2
      have s6 := store_array64_step st (st + 48) _ 6 v6 rfl (by simp) s5.2; have s7 :=
        store_array64_step st (st + 56) _ 7 v7 rfl (by simp) s6.2
      exact ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, by simpa using s7.2⟩
@[expose] public def sha512InitKSpec : Spec [i64] [] := fun (kptr, ()) m Q _ =>
  ∃ R, (region kptr 640 ⋆ R) m ∧ ∀ m', (array64 kptr k512Words ⋆ R) m' → Q () m'
public theorem sha512InitK_wp (Γ : Env) :
    ∀ xs m Q X, sha512InitKSpec xs m Q X → Func.wp Γ Sha512.sha512InitKFn.body xs m Q X :=
  Sha512.sha512InitK_wp Γ
@[expose] public def sha512CompressWSpec : Spec [i64, i64, i64, i64] [] :=
  fun (st, blk, kptr, wptr, ()) m Q _ => ∃ s bs R, bs.length = 128 ∧
    (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m ∧
    ∀ wws, wws.length = 16 → ∀ m', (array64 st (sha512Compress s (Block512.ofBytesBE bs)).toList ⋆
      bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) m' → Q () m'
public theorem sha512CompressW_wp (Γ : Env) :
    ∀ xs m Q X, sha512CompressWSpec xs m Q X → Func.wp Γ Sha512.sha512CompressWFn.body xs m Q X :=
  Sha512.sha512CompressW_wp Γ
public theorem wp_compressW_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (h : Γ.Has "sha512_compress_w" sha512CompressWSpec) (st blk kptr wptr : BitVec 64)
    (s : State512) (bs : List UInt8) (R : Mem 64 → Prop) {m : Mem 64} {k : Unit → Expr Val Cont rs}
    (hbs : bs.length = 128) (hm : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆
      region wptr 128 ⋆ R) m) (hk : ∀ m', (array64 st (sha512Compress s (Block512.ofBytesBE
      bs)).toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → wp Γ Q X (k
      ()) m') : wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w" (.var
      st, .var blk, .var kptr, .var wptr, ()) k) m := by
  refine wp_call_has h (fun _ m' => ∃ wws, wws.length = 16 ∧ (array64 st (sha512Compress s
      (Block512.ofBytesBE bs)).toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr wws ⋆
      R) m') ⟨s, bs, R, hbs, hm, fun wws hw _ hm' => ⟨wws, hw, hm'⟩⟩ ?_
  rintro ⟨⟩ m' ⟨wws, hw, hm'⟩
  have hrg := sep_array64_to_region (a := wptr) (n := 16)
    (R := array64 st (sha512Compress s (Block512.ofBytesBE bs)).toList ⋆ bytes blk bs ⋆
      array64 kptr k512Words ⋆ R) hw (by decide) (fperm% hm')
  rw [show (8 * 16 : Nat) = 128 from rfl] at hrg
  exact hk m' (fperm% hrg)
@[expose] public def sha512CompressBlocksSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (st, data, nblocks, kptr, wptr, ()) m Q _ => ∃ s bs R, 128 * nblocks.toNat ≤ bs.length ∧
    bs.length ≤ 2 ^ 64 ∧ (array64 st s.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
      region wptr 128 ⋆ R) m ∧ ∀ m', (array64 st (sha512CompressBlocks nblocks.toNat s bs
        0).toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → Q () m'
public theorem sha512CompressBlocks_wp {Γ : Env}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) : ∀ xs m Q X,
      sha512CompressBlocksSpec xs m Q X → Func.wp Γ Sha512.sha512CompressBlocksFn.body xs m Q X :=
  Sha512.sha512CompressBlocks_wp hCompW
public theorem store_u64_be_112_120 {buf : BitVec 64} {pfx sfx : List UInt8}
    {hi lo : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (hp : pfx.length = 112)
    (hs : sfx.length = 16) (hm : (bytes buf (pfx ++ sfx) ⋆ R) m) :
    let m1 := storeMem m i64 (buf + 112#64) (bswapBits hi)
    storeOk m i64 (buf + 112#64) ∧ storeOk m1 i64 (buf + 120#64) ∧
      (bytes buf (pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo) ⋆ R)
        (storeMem m1 i64 (buf + 120#64) (bswapBits lo)) := by
  have h0len : (pfx ++ sfx).length = 128 := by simp [hp, hs]
  have hs1 := store_bytes_u64_be (base := buf) (bs := pfx ++ sfx) (off := 112) hi (R := R)
    (h0len.symm ▸ d_true rfl) (h0len.symm ▸ d_true rfl) hm
  have h1len : ((pfx ++ sfx).take 112 ++ u64ToBytesBE hi ++ (pfx ++ sfx).drop 120).length = 128 :=
    by simp [List.length_take, List.length_drop, u64ToBytesBE_length, h0len]
  have hs2 := store_bytes_u64_be (base := buf) (bs := (pfx ++ sfx).take 112 ++ u64ToBytesBE hi ++
    (pfx ++ sfx).drop 120) (off := 120) lo (R := R) (h1len.symm ▸ d_true rfl)
    (h1len.symm ▸ d_true rfl) hs1.2
  rw [store112_120_step pfx sfx hp hs hi lo] at hs2; exact ⟨hs1.1, hs2.1, hs2.2⟩
@[expose] public def finalizeWorkBytes : Nat := 256
@[expose] public def sha512FinalizeTailSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (st, tail, tlen, totalBytes, kptr, wk, ()) m Q _ =>
    ∃ s tailBs R, tlen.toNat = tailBs.length ∧ tailBs.length < 128 ∧ (array64 st s.toList ⋆
      bytes tail tailBs ⋆ array64 kptr k512Words ⋆ region wk finalizeWorkBytes ⋆ R) m ∧ ∀ m',
      (array64 st (sha512FinalizeTail s tailBs totalBytes.toNat).toList ⋆ bytes tail tailBs ⋆
        array64 kptr k512Words ⋆ region wk finalizeWorkBytes ⋆ R) m' → Q () m'
public theorem sha512FinalizeTail_wp {Γ : Env}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) :
    ∀ xs m Q X, sha512FinalizeTailSpec xs m Q X →
      Func.wp Γ Sha512.sha512FinalizeTailFn.body xs m Q X :=
  Sha512.sha512FinalizeTail_wp hCompW

/-! ## 3. SHA-384 Primitives & Streaming Specs & WP Proofs -/
@[expose] public def sha384InitIvSpec : Spec [i64] [] := fun (st, ()) m Q _ =>
  ∃ R, (region st 64 ⋆ R) m ∧ ∀ m', (array64 st initState384.toList ⋆ R) m' → Q () m'
public theorem sha384InitIv_wp (Γ : Env) :
    ∀ xs m Q X, sha384InitIvSpec xs m Q X → Func.wp Γ sha384InitIvFn.body xs m Q X := by
  rintro ⟨st, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩; dsimp only [Func.wp, sha384InitIvFn]
  obtain ⟨xs, hxs_len, hm0⟩ := sep_region_to_array64 (k := 8) (by decide) hm
  have s := store8_array64 st xs initState384.h0 initState384.h1 initState384.h2 initState384.h3
    initState384.h4 initState384.h5 initState384.h6 initState384.h7 hxs_len hm0
  refine wp_st_imm s.1 ?_; fsteps_straight; refine wp_st_imm s.2.1 ?_; fsteps_straight
  refine wp_st_imm s.2.2.1 ?_; fsteps_straight; refine wp_st_imm s.2.2.2.1 ?_; fsteps_straight
  refine wp_st_imm s.2.2.2.2.1 ?_; fsteps_straight; refine wp_st_imm s.2.2.2.2.2.1 ?_
  fsteps_straight; refine wp_st_imm s.2.2.2.2.2.2.1 ?_; fsteps_straight
  refine wp_st_imm s.2.2.2.2.2.2.2.1 ?_; fsteps_straight
  exact hQ _ (by simpa [State512.toList] using s.2.2.2.2.2.2.2.2)
@[expose] public def sha384StoreBeSpec : Spec [i64, i64] [] := fun (out, st, ()) m Q _ =>
  ∃ (s : State512) (R : Mem 64 → Prop), (region out 48 ⋆ array64 st s.toList ⋆ R) m ∧
    ∀ m', (bytes out s.toBytesBE48 ⋆ array64 st s.toList ⋆ R) m' → Q () m'
public theorem sha384StoreBe_wp (Γ : Env) :
    ∀ xs m Q X, sha384StoreBeSpec xs m Q X → Func.wp Γ sha384StoreBeFn.body xs m Q X := by
  rintro ⟨out, st, ⟨⟩⟩ m Q X ⟨s, R, hm, hQ⟩
  obtain ⟨outBs, ho_len, hm0'⟩ := sep_region_to_bytes (R := array64 st s.toList ⋆ R) (fperm% hm)
  have hm0 : (bytes out outBs ⋆ array64 st s.toList ⋆ R) m := fperm% hm0'
  have hsl : s.toList.length = 8 := by cases s; rfl
  dsimp only [Func.wp, sha384StoreBeFn]
  refine wp_join0 (fun ml => (bytes out s.toBytesBE48 ⋆ array64 st s.toList ⋆ R) ml)
    (fun _ ml hml => hQ ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => 6 - i) (fun i ml => i ≤ 6 ∧
    (bytes out (((s.toList.take 6).take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)) ⋆ array64
      st s.toList ⋆ R) ml) (fun J hJ => by fsteps_straight; exact hJ 0 m ⟨Nat.zero_le _, by simpa
      using hm0⟩) fun J i ml ⟨hi, hml⟩ ih => ?_
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi (by decide)
  have hult := bv64_ult_iff (c := (6 : BitVec 64)) hlt264
  refine wp_jnz_var (fun hc => ?_) (fun hc => ?_)
  · fsteps_straight; have hlt : i < 6 := (show (6 : BitVec 64).toNat = 6 from rfl) ▸ hult.1 hc
    have hsl6 : (s.toList.take 6).length = 6 := by rw [List.length_take, hsl]; rfl
    have hi8 : i < s.toList.length := hsl.symm ▸ Nat.lt_trans hlt (d_true rfl)
    have hcur_len :
        (((s.toList.take 6).take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)).length = 48 := by
      rw [List.length_append, flatMap_u64ToBytesBE_length, List.length_take_of_le (hsl6.symm ▸ hi),
        List.length_drop, ho_len, Nat.add_sub_of_le (Nat.mul_le_mul_left 8 hi)]
    rw [shl_three, Sha512.Spec.bv64_toNat_ofNat_lt hlt264]
    refine wp_ld (load_array64_step st _ s.toList i rfl hi8
      (R := bytes out _ ⋆ R) (fperm% hml)) ?_
    fsteps_straight
    have hst := store_bytes_u64_be (base := out) (off := 8 * i) (s.toList[i]'hi8) (bs :=
      ((s.toList.take 6).take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)) (R := array64 st
      s.toList ⋆ R) (hcur_len.symm ▸ n_mul8_add_le hlt (Nat.le_refl 48))
      (hcur_len.symm ▸ d_true rfl) (fperm% hml)
    rw [list_storeBe48_step outBs s i hlt] at hst
    refine wp_st hst.1 ?_; fsteps_straight; rw [bv64_add1_eq hlt264]
    exact ih (i + 1) _ (n_sub_lt hlt) ⟨Nat.succ_le_of_lt hlt, fperm% hst.2⟩
  · fsteps_straight
    have heq : i = 6 := Nat.le_antisymm hi ((show (6 : BitVec 64).toNat = 6 from rfl) ▸ hult.2 hc)
    subst heq; rw [List.take_of_length_le (by simp [hsl]),
      List.drop_of_length_le (ho_len ▸ Nat.le_refl 48),
      List.append_nil, ← state512_toBytesBE48_eq_flatMap] at hml; exact hB ml hml
@[expose] public def ctEq48Spec : Spec [i64, i64] [i64] := fun (pa, pb, ()) m Q _ =>
  ∃ (bsA bsB : List UInt8) (R : Mem 64 → Prop), bsA.length = 48 ∧ bsB.length = 48 ∧
    (bytes pa bsA ⋆ bytes pb bsB ⋆ R) m ∧ Q (if bsA = bsB then 1#64 else 0#64, ()) m
public theorem ctEq48_wp (Γ : Env) :
    ∀ xs m Q X, ctEq48Spec xs m Q X → Func.wp Γ ctEq48Fn.body xs m Q X := by
  rintro ⟨pa, pb, ⟨⟩⟩ m Q X ⟨bsA, bsB, R, hlenA, hlenB, hm, hQ⟩
  obtain ⟨wsA, hwALen, hwABytes, hEqA⟩ := bs_to_array64 (p := pa) (k := 6) (by decide) hlenA
  obtain ⟨wsB, hwBLen, hwBBytes, hEqB⟩ := bs_to_array64 (p := pb) (k := 6) (by decide) hlenB
  rw [hEqA, hEqB] at hm
  rcases wsA with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hwALen
  rcases wsB with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hwBLen
  have hmA : (array64 pa [a0, a1, a2, a3, a4, a5] ⋆ (array64 pb [b0, b1, b2, b3, b4, b5] ⋆ R)) m :=
    fperm% hm
  have hmB : (array64 pb [b0, b1, b2, b3, b4, b5] ⋆ (array64 pa [a0, a1, a2, a3, a4, a5] ⋆ R)) m :=
    fperm% hm
  dsimp only [Func.wp, ctEq48Fn]
  refine wp_ld (by simpa using (loadVal_array64 (i := 0) (by simp) hmA)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 1) (by simp) hmA)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 2) (by simp) hmA)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 3) (by simp) hmA)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 4) (by simp) hmA)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 5) (by simp) hmA)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 0) (by simp) hmB)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 1) (by simp) hmB)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 2) (by simp) hmB)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 3) (by simp) hmB)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 4) (by simp) hmB)) ?_; fsteps_straight
  refine wp_ld (by simpa using (loadVal_array64 (i := 5) (by simp) hmB)) ?_; fsteps_straight
  have hiff : (((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3))) |||
      ((a4 ^^^ b4) ||| (a5 ^^^ b5)) = 0 ↔ bsA = bsB := by
    refine ⟨fun hor => ?_, fun hEq => ?_⟩
    · have mk (k : Nat) := fun hk : k < 64 => congrArg (·.getLsbD k) hor
      have hs : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 :=
        ⟨BitVec.eq_of_getLsbD_eq fun i hi => by
          have := mk i hi; simp [hi] at this; exact this.1.1.1,
         BitVec.eq_of_getLsbD_eq fun i hi => by
          have := mk i hi; simp [hi] at this; exact this.1.1.2,
         BitVec.eq_of_getLsbD_eq fun i hi => by
          have := mk i hi; simp [hi] at this; exact this.1.2.1,
         BitVec.eq_of_getLsbD_eq fun i hi => by
          have := mk i hi; simp [hi] at this; exact this.1.2.2,
         BitVec.eq_of_getLsbD_eq fun i hi => by
          have := mk i hi; simp [hi] at this; exact this.2.1,
         BitVec.eq_of_getLsbD_eq fun i hi => by
          have := mk i hi; simp [hi] at this; exact this.2.2⟩
      rw [← hwABytes, ← hwBBytes, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2]
    · have hwsEq : [a0, a1, a2, a3, a4, a5] = [b0, b1, b2, b3, b4, b5] :=
        bytesOf_i64_inj rfl (by rw [hwABytes, hwBBytes, hEq])
      simp only [List.cons.injEq, and_true] at hwsEq
      rcases hwsEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp
  by_cases he : bsA = bsB
  · rw [show ((((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3))) |||
        ((a4 ^^^ b4) ||| (a5 ^^^ b5)) == 0) = true from beq_iff_eq.mpr (hiff.mpr he)]
    simpa [he] using hQ
  · rw [show ((((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3))) |||
        ((a4 ^^^ b4) ||| (a5 ^^^ b5)) == 0) = false from
      beq_eq_false_iff_ne.mpr (fun h => he (hiff.mp h))]
    simpa [he] using hQ
private theorem rep0_set_step (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (List.replicate i (0 : UInt8) ++ bs.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ bs.drop (i + 1) := by
  have hrep : (List.replicate i (0 : UInt8)).length = i := List.length_replicate
  rw [List.set_append_right _ _ (Nat.le_of_eq hrep), hrep, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero, List.replicate_succ', List.append_assoc]; rfl
@[expose] public def sha384MemzeroSpec : Spec [i64, i64] [] := fun (buf, len, ()) m Q _ =>
  ∃ R, (region buf len.toNat ⋆ R) m ∧
    ∀ m', (bytes buf (List.replicate len.toNat 0) ⋆ R) m' → Q () m'
public theorem sha384Memzero_wp (Γ : Env) :
    ∀ xs m Q X, sha384MemzeroSpec xs m Q X → Func.wp Γ sha384MemzeroFn.body xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  have hlenFit : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt
  dsimp only [Func.wp, sha384MemzeroFn]; fsteps_straight
  by_cases h0 : len = 0#64
  · subst h0; refine wp_jnz_var (fun _ => ?_) (fun hne => Bool.noConfusion hne)
    fsteps_straight
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, region_zero, List.replicate_zero] at hm hQ
    unfold bytes at hQ; rw [← eq_nil_At buf] at hQ; exact hQ m hm
  · have hpos : 0 < len.toNat :=
      Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
    obtain ⟨bs0, hbs0Len, hm0⟩ := sep_region_to_bytes (a := buf) (n := len.toNat) (R := R) hm
    refine wp_jnz_var (fun heq => absurd (beq_iff_eq.mp heq) h0) (fun _ => ?_)
    refine wp_loop_break_group (fun () mEnd => (bytes buf (List.replicate len.toNat 0) ⋆ R) mEnd)
      (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧ iv = BitVec.ofNat
        64 i ∧ (bytes buf (List.replicate i 0 ++ bs0.drop i) ⋆ R) mL) (fun _ () mEnd hEnd => by
          dsimp only [Blocks.get_here]; fsteps_straight; exact hQ mEnd hEnd) ?_
      (fun _ L _ hL => by fsteps_straight; exact hL len.toNat (0#64, ()) m ⟨0, hpos,
        (Nat.sub_zero _).symm, rfl, by simpa using hm0⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩
    dsimp only [Blocks.get_here]; fsteps_straight
    have hcurLen : (List.replicate i (0 : UInt8) ++ bs0.drop i).length = len.toNat := by
      rw [List.length_append, List.length_replicate, List.length_drop, hbs0Len,
        Nat.add_sub_of_le (Nat.le_of_lt hilt)]
    obtain ⟨hok, hmNext⟩ := store_bytes_u8 (i := i) 0#8 (hcurLen.symm ▸ hilt)
      (hcurLen.symm ▸ hlenFit) hmL
    rw [show (⟨0#8⟩ : UInt8) = (0 : UInt8) from rfl, rep0_set_step bs0 i (hbs0Len.symm ▸ hilt)]
      at hmNext
    have hlt264 : i < 2 ^ 64 := Nat.lt_trans hilt len.isLt
    have hlt264' : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hilt) len.isLt
    refine wp_st_imm hok ?_; fsteps_straight
    rw [bv64_add1_eq hlt264, show (BitVec.ofNat 64 (i + 1)).ult len = decide (i + 1 < len.toNat) by
      rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt264']]
    refine wp_jnz_var (fun hlt => ?_) (fun hge => ?_)
    · fsteps_straight
      exact hL (len.toNat - (i + 1)) _ _ (hrem.symm ▸ n_sub_lt hilt)
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, hmNext⟩
    · fsteps_straight
      have heq : i + 1 = len.toNat :=
        Nat.le_antisymm (Nat.succ_le_of_lt hilt) (Nat.le_of_not_lt (of_decide_eq_false hge))
      rw [heq, List.drop_of_length_le (hbs0Len ▸ Nat.le_refl _), List.append_nil] at hmNext
      exact hB () _ hmNext
@[expose] public def sha384CopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m Q _ =>
    ∃ (sbs : List UInt8) (R : Mem 64 → Prop), len.toNat ≤ sbs.length ∧ sbs.length ≤ 2 ^ 64 ∧
      (region dst len.toNat ⋆ bytes src sbs ⋆ R) m ∧
      ∀ m', (bytes dst (sbs.take len.toNat) ⋆ bytes src sbs ⋆ R) m' → Q () m'
public theorem sha384CopyBytes_wp (Γ : Env) :
    ∀ xs m Q X, sha384CopyBytesSpec xs m Q X → Func.wp Γ sha384CopyBytesFn.body xs m Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m Q X ⟨sbs, R, hleS, hsFit, hm, hQ⟩
  have hlenFit : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt
  dsimp only [Func.wp, sha384CopyBytesFn]; fsteps_straight
  by_cases h0 : len = 0#64
  · subst h0; refine wp_jnz_var (fun _ => ?_) (fun hne => Bool.noConfusion hne)
    fsteps_straight
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, region_zero, List.take_zero] at hm hQ
    unfold bytes at hQ; rw [← eq_nil_At dst] at hQ; exact hQ m hm
  · have hpos : 0 < len.toNat :=
      Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
    obtain ⟨dbs0, hdbs0Len, hm0⟩ :=
      sep_region_to_bytes (a := dst) (n := len.toNat) (R := bytes src sbs ⋆ R) (fperm% hm)
    refine wp_jnz_var (fun heq => absurd (beq_iff_eq.mp heq) h0) (fun _ => ?_)
    refine wp_loop_break_group (fun () mEnd => (bytes dst (sbs.take len.toNat) ⋆ bytes src sbs ⋆ R)
        mEnd) (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧ iv =
        BitVec.ofNat 64 i ∧ (bytes dst (sbs.take i ++ dbs0.drop i) ⋆ bytes src sbs ⋆ R) mL) (fun _
        () mEnd hEnd => by dsimp only [Blocks.get_here]; fsteps_straight; exact hQ mEnd hEnd) ?_
      (fun _ L _ hL => by
        fsteps_straight
        exact hL len.toNat (0#64, ()) m ⟨0, hpos, (Nat.sub_zero _).symm, rfl, by
          simpa using (fperm% hm0 : (bytes dst dbs0 ⋆ bytes src sbs ⋆ R) m)⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩
    dsimp only [Blocks.get_here]; fsteps_straight
    have his : i < sbs.length := Nat.lt_of_lt_of_le hilt hleS
    have hmSrc : (bytes src sbs ⋆ (bytes dst (sbs.take i ++ dbs0.drop i) ⋆ R)) mL := fperm% hmL
    refine wp_ld (loadVal_bytes_u8 his hsFit hmSrc) ?_; fsteps_straight
    have hcurLen : (sbs.take i ++ dbs0.drop i).length = len.toNat := by
      rw [List.length_append, List.length_take_of_le (Nat.le_of_lt his), List.length_drop,
        hdbs0Len, Nat.add_sub_of_le (Nat.le_of_lt hilt)]
    obtain ⟨hok, hmNext⟩ := store_bytes_u8 (base := dst)
      (bs := sbs.take i ++ dbs0.drop i) (i := i) sbs[i].toBitVec (R := bytes src sbs ⋆ R)
      (hcurLen.symm ▸ hilt) (hcurLen.symm ▸ hlenFit) (fperm% hmL)
    rw [show (⟨sbs[i].toBitVec⟩ : UInt8) = sbs[i] from rfl,
      list_copy_prefix_step dbs0 sbs i his (hdbs0Len.symm ▸ hilt)] at hmNext
    have hlt264 : i < 2 ^ 64 := Nat.lt_trans hilt len.isLt
    have hlt264' : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hilt) len.isLt
    refine wp_st hok ?_; fsteps_straight
    rw [bv64_add1_eq hlt264, show (BitVec.ofNat 64 (i + 1)).ult len = decide (i + 1 < len.toNat) by
      rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt264']]
    refine wp_jnz_var (fun hlt => ?_) (fun hge => ?_)
    · fsteps_straight
      exact hL (len.toNat - (i + 1)) _ _ (hrem.symm ▸ n_sub_lt hilt)
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, fperm% hmNext⟩
    · fsteps_straight
      have heq : i + 1 = len.toNat :=
        Nat.le_antisymm (Nat.succ_le_of_lt hilt) (Nat.le_of_not_lt (of_decide_eq_false hge))
      rw [heq, List.drop_of_length_le (hdbs0Len ▸ Nat.le_refl _), List.append_nil] at hmNext
      exact hB () _ (fperm% hmNext)
@[expose] public def sha384XorPad128Spec : Spec [i64, i64, i64] [] :=
  fun (dst, src, padWord, ()) m Q _ =>
    ∃ (sbs : List UInt8) (pad : UInt8) (R : Mem 64 → Prop),
      padWord = repByteWord64 pad ∧ sbs.length = 128 ∧
      (region dst 128 ⋆ bytes src sbs ⋆ R) m ∧
      ∀ m', (bytes dst (xorPad sbs pad) ⋆ bytes src sbs ⋆ R) m' → Q () m'
public theorem sha384XorPad128_wp (Γ : Env) :
    ∀ xs m Q X, sha384XorPad128Spec xs m Q X → Func.wp Γ sha384XorPad128Fn.body xs m Q X := by
  rintro ⟨dst, src, padWord, ⟨⟩⟩ m Q X ⟨sbs, pad, R, rfl, hs, hm, hQ⟩
  obtain ⟨dbs, hd, hm0⟩ :=
    sep_region_to_bytes (a := dst) (n := 128) (R := bytes src sbs ⋆ R) (fperm% hm)
  dsimp only [Func.wp, sha384XorPad128Fn]
  refine wp_join0 (fun ml => (bytes dst (xorPad sbs pad) ⋆ bytes src sbs ⋆ R) ml)
    (fun _ ml hml => hQ ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => 16 - i) (fun i ml => i ≤ 16 ∧
      (bytes dst ((sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)) ⋆ bytes src sbs ⋆ R) ml)
    (fun J hJ => by
      fsteps_straight
      exact hJ 0 m ⟨Nat.zero_le _, by
        simpa using (fperm% hm0 : (bytes dst dbs ⋆ bytes src sbs ⋆ R) m)⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi (d_true rfl)
  have hult := bv64_ult_iff (c := (16 : BitVec 64)) hlt264
  refine wp_jnz_var (fun hc => ?_) (fun hc => ?_)
  · fsteps_straight; have hlt : i < 16 := (show (16 : BitVec 64).toNat = 16 from rfl) ▸ hult.1 hc
    have h8i : 8 * i ≤ 128 := Nat.mul_le_mul_left 8 hi
    have hcur_len : ((sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)).length = 128 := by
      rw [List.length_append, List.length_map, List.length_take_of_le (hs.symm ▸ h8i),
        List.length_drop, hd, Nat.add_sub_of_le h8i]
    have h8i8 : 8 * i + 8 ≤ 128 := n_mul8_add_le hlt (Nat.le_refl 128)
    rcases store_bytes_u64_xorPad (dst := dst) (src := src)
        (dbs := (sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)) (sbs := sbs)
        (off := 8 * i) pad (R := R) (hcur_len.symm ▸ h8i8) (hs.symm ▸ h8i8)
        (hcur_len.symm ▸ d_true rfl) (hs.symm ▸ d_true rfl) hml with ⟨v, hld, hok, hml'⟩
    rw [list_xorPad_prefix_step dbs sbs pad i hs hlt] at hml'
    rw [shl_three, Sha512.Spec.bv64_toNat_ofNat_lt hlt264]
    refine wp_ld hld ?_; fsteps_straight; refine wp_st hok ?_; fsteps_straight
    rw [bv64_add1_eq hlt264]; exact ih (i + 1) _ (n_sub_lt hlt) ⟨Nat.succ_le_of_lt hlt, hml'⟩
  · fsteps_straight
    have h16 : 16 ≤ i := (show (16 : BitVec 64).toNat = 16 from rfl) ▸ hult.2 hc
    obtain rfl : i = 16 := Nat.le_antisymm hi h16
    rw [show (sbs.take 128).map (· ^^^ pad) ++ dbs.drop 128 = xorPad sbs pad by
      rw [List.take_of_length_le (hs ▸ Nat.le_refl 128),
        List.drop_of_length_le (hd ▸ Nat.le_refl 128), List.append_nil]; rfl] at hml
    exact hB ml hml

/-! ### Streaming SHA-384 Context (`sha384_ctx_update` & `sha384_ctx_final`) -/
public theorem stepMemzero384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hZero : Γ.Has "sha384_memzero" sha384MemzeroSpec) {buf len : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs} (hn : len.toNat = n)
    (hm : (region buf n ⋆ R) m) (hk : ∀ m', (bytes buf (List.replicate n 0) ⋆ R) m' →
      wp Γ Q X (k ()) m') : wp Γ Q X (.call "sha384_memzero" (as := [i64, i64]) (bs := [])
      (.var buf, .var len, ()) k) m :=
  wp_call_has hZero (fun () m' => (bytes buf (List.replicate n 0) ⋆ R) m')
    ⟨R, hn.symm ▸ hm, fun _ h => hn ▸ h⟩ (fun () => hk)
public theorem stepCopy384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCopy : Γ.Has "sha384_copy_bytes" sha384CopyBytesSpec) {dst src len : BitVec 64} {n : Nat}
    {sbs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs} (hn : len.toNat = n)
    (hle : n ≤ sbs.length) (hfit : sbs.length ≤ 2 ^ 64) (hm : (region dst n ⋆ bytes src sbs ⋆ R) m)
    (hk : ∀ m', (bytes dst (sbs.take n) ⋆ bytes src sbs ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha384_copy_bytes" (as := [i64, i64, i64]) (bs := [])
      (.var dst, .var src, .var len, ()) k) m :=
  wp_call_has hCopy (fun () m' => (bytes dst (sbs.take n) ⋆ bytes src sbs ⋆ R) m')
    ⟨sbs, R, hn.symm ▸ hle, hfit, hn.symm ▸ hm, fun _ h => hn ▸ h⟩ (fun () => hk)
public theorem stepCompB384_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCompB : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec)
    {st data nblk kptr wptr : BitVec 64} {q : Nat} {init : State512} {bs : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hq : nblk.toNat = q) (hle : 128 * q ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (array64 st init.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m)
    (hk : ∀ m', (array64 st (sha512CompressBlocks q init bs 0).toList ⋆ bytes data bs ⋆
      array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha512_compress_blocks" (as := [i64, i64, i64, i64, i64]) (bs := [])
      (.var st, .var data, .var nblk, .var kptr, .var wptr, ()) k) m :=
  wp_call_has hCompB (fun () m' => (array64 st (sha512CompressBlocks q init bs 0).toList ⋆
      bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m')
    ⟨init, bs, R, hq.symm ▸ hle, hfit, hm, fun _ h => hq ▸ h⟩ (fun () => hk)

/-! ## 4. Well-Formedness, Acyclicity, & DOIT Safety -/
public theorem sha384Mod_fn_wf : AllFns Fn.Wf sha384Mod.fns :=
  ⟨by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify,
    by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify,
    by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify,
    by t_wf_reify, by t_wf_reify, by t_wf_reify, trivial⟩
public theorem sha384Mod_acyclic : sha384Mod.checkAcyclic = true := by t_kernel_rfl
public theorem sha384Mod_acyclicTrie : sha384Mod.checkAcyclicTrie = true := by t_kernel_rfl
public theorem sha384Mod_doitSafe : sha384Mod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

end LeanQbe.T.Examples.Crypto.Sha384
