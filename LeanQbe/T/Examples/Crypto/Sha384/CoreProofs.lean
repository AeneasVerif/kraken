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
open LeanQbe.T.Examples.FastInterp LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Spec LeanQbe.T.Examples.Crypto.Sha384.Spec
open Std.ExtHashMap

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
private theorem k512Imm_eq_fin : ∀ i : Fin 80, k512Imm i.1 = k512 i.1 := by decide
public theorem k512Imm_eq {t : Nat} (ht : t < 80) : k512Imm t = k512 t := k512Imm_eq_fin ⟨t, ht⟩
private theorem getLsbD_bswapBits_go (x : BitVec 64) : ∀ n i, i < 8 * n → n ≤ 8 →
      (bswapBits.go x n).getLsbD i = x.getLsbD (8 * (n - 1 - i / 8) + i % 8)
  | 0, _, _, _ => by omega
  | n + 1, i, hi, hn => by
    rw [bswapBits.go.eq_2, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · simp [h8, show i / 8 = 0 by omega, show i % 8 = i by omega]
    · have ih := getLsbD_bswapBits_go x n (i - 8) (by omega) (by omega)
      simp only [h8, ↓reduceIte]; rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega,
        show i % 8 = (i - 8) % 8 by omega]; congr 1; omega
public theorem getLsbD_bswapBits64 (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (bswapBits x).getLsbD i = x.getLsbD (8 * (7 - i / 8) + i % 8) := by
  rw [bswapBits]; simpa [BitVec.getLsbD_setWidth, hi] using getLsbD_bswapBits_go x 8 i hi (by omega)
public theorem bv64_ule_maxMsg (x : BitVec 64) : ((BitVec.ofNat 64 maxMsgBytes).ule x = true →
    ¬ x.toNat < maxMsgBytes) ∧ ((BitVec.ofNat 64 maxMsgBytes).ule x = false →
    x.toNat < maxMsgBytes) := by
  have hm : (BitVec.ofNat 64 maxMsgBytes).toNat = maxMsgBytes := by decide
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> dsimp only [BitVec.ule] at h <;> rw [hm] at h <;>
    simp_all <;> omega
public theorem bv64_ule_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
public theorem bv64_sub_nat (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]; omega
public theorem bv64_add_nat (a b : Nat) (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hab]
public theorem bv64_lshr7_nat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> (7 : Nat)) = BitVec.ofNat 64 (n / 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n / 128 < 2 ^ 64)]
public theorem bv64_and127_nat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& (127 : BitVec 64)) = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (127 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n % 128 < 2 ^ 64)]
public theorem bv64_shl7_nat (q : Nat) (hq : 128 * q < 2 ^ 64) :
    (BitVec.ofNat 64 q <<< (7 : Nat)) = BitVec.ofNat 64 (128 * q) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, show (2 ^ 7 : Nat) = 128 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt hq]
public theorem bswapBits_packLE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    bswapBits (BitVec.ofNat 64 b0.toNat ||| BitVec.ofNat 64 b1.toNat <<< 8 |||
        BitVec.ofNat 64 b2.toNat <<< 16 ||| BitVec.ofNat 64 b3.toNat <<< 24 |||
        BitVec.ofNat 64 b4.toNat <<< 32 ||| BitVec.ofNat 64 b5.toNat <<< 40 |||
        BitVec.ofNat 64 b6.toNat <<< 48 ||| BitVec.ofNat 64 b7.toNat <<< 56) =
      bytesToU64BE b0 b1 b2 b3 b4 b5 b6 b7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [getLsbD_bswapBits64 _ i hi]
  let j := 8 * (7 - i / 8) + i % 8; have hj : j < 64 := (by omega)
  simp only [bytesToU64BE, BitVec.getLsbD_or]
  have gL0 := getLsbD_u8_lane64 b0 0 j hj; have gR7 := getLsbD_u8_lane64 b7 0 i hi
  rw [Nat.mul_zero, BitVec.shiftLeft_zero] at gL0 gR7
  have gL := fun (b : UInt8) k => getLsbD_u8_lane64 b k j hj
  have gR := fun (b : UInt8) k => getLsbD_u8_lane64 b k i hi
  rw [gL0, gL b1 1, gL b2 2, gL b3 3, gL b4 4, gL b5 5, gL b6 6, gL b7 7,
      gR b0 7, gR b1 6, gR b2 5, gR b3 4, gR b4 3, gR b5 2, gR b6 1, gR7]
  simp only [show j / 8 = 7 - i / 8 by omega, show j % 8 = i % 8 by omega]
  match hq : i / 8 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp | _ + 8 => omega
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
    rw [getLsbD_bswapBits64 v (8 * k + j) (by omega), show (8 * k + j) / 8 = k by omega,
      show (8 * k + j) % 8 = j by omega]; congr 1; omega
  dsimp only [u64ToBytesBE]; simp only [List.cons.injEq, and_true]
  exact ⟨by simpa using hs 0 (by decide), by simpa using hs 1 (by decide),
    by simpa using hs 2 (by decide), by simpa using hs 3 (by decide),
    by simpa using hs 4 (by decide), by simpa using hs 5 (by decide),
    by simpa using hs 6 (by decide), by simpa using hs 7 (by decide)⟩
private theorem toBytes1_bv8 (x : BitVec 8) : Int.toBytes 1 x.toInt = [⟨x⟩] := by revert x; decide
public theorem loadVal_bytes_u8 {base : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : loadVal m i8 (base + BitVec.ofNat 64 i) = some bs[i].toBitVec :=
  by simpa using loadu8_At hi hlen hm
public theorem store_bytes_u8 {base : BitVec 64} {bs : List UInt8} {i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : storeOk m i8 (base + BitVec.ofNat 64 i) ∧
      (bytes base (bs.set i ⟨v⟩) ⋆ R) (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  have hcat : bs = bs.take i ++ ([bs[i]] ++ bs.drop (i + 1)) := by
    conv => lhs; rw [← List.take_append_drop i bs, List.drop_eq_getElem_cons hi,
      ← List.singleton_append]
  have htake : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hdrop : (bs.drop (i + 1)).length = bs.length - (i + 1) := List.length_drop
  unfold bytes at hm ⊢; have hm1 := hm; conv at hm1 => arg 1; rw [hcat]
  rw [Mem.At_append_sep _ _ base (by simp [htake]; omega), Mem.At_append_sep _ _ _
    (by simp [hdrop]; omega), htake] at hm1
  have hm_focus : (Eq ([bs[i]].At (base + BitVec.ofNat 64 i)) ⋆ (Eq ((bs.take i).At base) ⋆ Eq
    ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + BitVec.ofNat 64 1)) ⋆ R)) m := fperm% hm1
  refine ⟨⟨_, Mem.loadInt_sep [bs[i]] _ 1 _ m hm_focus rfl (by decide)⟩, ?_⟩
  have hst := Mem.storeInt_sep (base + BitVec.ofNat 64 i) 1 [bs[i]] _ m ⟨hm_focus, rfl⟩
    ((toBits i8 v).setWidth 8).toInt
  rw [show (toBits i8 v).setWidth 8 = v from rfl, toBytes1_bv8 v] at hst
  have hset : bs.set i ⟨v⟩ = bs.take i ++ ([⟨v⟩] ++ bs.drop (i + 1)) := by
    apply List.ext_getElem?; intro k; by_cases hlt : k < i
    · simp [List.getElem?_set_ne (by omega : i ≠ k),
        List.getElem?_append_left (by rw [htake]; exact hlt), List.getElem?_take_of_lt hlt]
    · by_cases heq : k = i
      · subst heq; simp [List.getElem?_set_self hi, htake]
      · have hik : i ≤ k := by omega
        rw [List.getElem?_set_ne (by omega : i ≠ k),
          List.getElem?_append_right (by rw [htake]; exact hik), htake,
          show k - i = (k - i - 1) + 1 by omega]
        change bs[k]? = (⟨v⟩ :: bs.drop (i + 1))[(k - i - 1) + 1]?
        rw [List.getElem?_cons_succ, List.getElem?_drop, show i + 1 + (k - i - 1) = k by omega]
  change (Eq ((bs.set i ⟨v⟩).At base) ⋆ R) (storeMem m i8 (base + BitVec.ofNat 64 i) v)
  have h1 := Mem.At_append_sep (bs.take i) ([⟨v⟩] ++ bs.drop (i + 1)) base (by simp [htake]; omega)
  have h2 := Mem.At_append_sep [⟨v⟩] (bs.drop (i + 1)) (base + BitVec.ofNat 64 i)
    (by simp [hdrop]; omega)
  rw [hset, h1, htake, h2,
    show storeMem m i8 (base + BitVec.ofNat 64 i) v =
      m.storeInt (base + BitVec.ofNat 64 i) 1 v.toInt from rfl]
  exact fperm% hst
public theorem loadVal_bytes_u64_readU64BE {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : ∃ v : BitVec 64,
      loadVal m i64 (base + BitVec.ofNat 64 off) = some v ∧ bswapBits v = readU64BE bs off := by
  refine ⟨_, loadVal_bytes_u64 hoff hlen hm, ?_⟩; rw [bswapBits_packLE]
  have hget : ∀ k (hk : off + k < bs.length), bs.getD (off + k) 0 = bs[off + k]'hk :=
    fun k hk => by simp [List.getD, List.getElem?_eq_getElem hk]
  have h0 : bs.getD off 0 = bs[off]'(by omega) := by simpa using hget 0 (by omega)
  dsimp only [readU64BE]; rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
public theorem store_bytes_u64_be {base : BitVec 64} {bs : List UInt8} {off : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : storeOk m i64 (base + BitVec.ofNat 64 off) ∧ (bytes base
      (bs.take off ++ u64ToBytesBE v ++ bs.drop (off + 8)) ⋆ R) (storeMem m i64 (base +
      BitVec.ofNat 64 off) (bswapBits v)) := by
  simpa only [storeLE_bswapBits_eq_u64ToBytesBE v] using store_bytes_u64 (bswapBits v) hoff hlen hm
public theorem store_bytes_u64_zero {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : storeOk m i64 (base + BitVec.ofNat 64 off) ∧ (bytes base
      (bs.take off ++ List.replicate 8 0 ++ bs.drop (off + 8)) ⋆ R) (storeMem m i64 (base +
      BitVec.ofNat 64 off) 0#64) := by
  simpa only [storeLE_zero_eq_rep8] using store_bytes_u64 0#64 hoff hlen hm
public theorem store_bytes_u64_xorPad {dst src : BitVec 64} {dbs sbs : List UInt8} {off : Nat}
    (pad : UInt8) {R : Mem 64 → Prop} {m : Mem 64} (hd : off + 8 ≤ dbs.length)
    (hs : off + 8 ≤ sbs.length) (hdlen : dbs.length ≤ 2 ^ 64) (hslen : sbs.length ≤ 2 ^ 64)
    (hm : (bytes dst dbs ⋆ bytes src sbs ⋆ R) m) : ∃ v : BitVec 64,
      loadVal m i64 (src + BitVec.ofNat 64 off) = some v ∧ storeOk m i64 (dst + BitVec.ofNat 64 off)
      ∧ (bytes dst (dbs.take off ++ ((sbs.drop off).take 8).map (· ^^^ pad) ++ dbs.drop (off + 8)) ⋆
      bytes src sbs ⋆ R) (storeMem m i64 (dst + BitVec.ofNat 64 off)
      (v ^^^ repByteWord64 pad)) := by
  have hms : (bytes src sbs ⋆ (bytes dst dbs ⋆ R)) m := fperm% hm
  let w : BitVec 64 := BitVec.ofNat 64 sbs[off].toNat ||| BitVec.ofNat 64 sbs[off + 1].toNat <<< 8
    ||| BitVec.ofNat 64 sbs[off + 2].toNat <<< 16 ||| BitVec.ofNat 64 sbs[off + 3].toNat <<< 24 |||
    BitVec.ofNat 64 sbs[off + 4].toNat <<< 32 ||| BitVec.ofNat 64 sbs[off + 5].toNat <<< 40 |||
    BitVec.ofNat 64 sbs[off + 6].toNat <<< 48 ||| BitVec.ofNat 64 sbs[off + 7].toNat <<< 56
  have hld : loadVal m i64 (src + BitVec.ofNat 64 off) = some w := loadVal_bytes_u64 hs hslen hms
  have hst := store_bytes_u64 (off := off) (w ^^^ repByteWord64 pad) hd hdlen
    (fperm% hm : (bytes dst dbs ⋆ (bytes src sbs ⋆ R)) m)
  rw [storeLE_xor_repByte] at hst
  have hslice : ((sbs.drop off).take 8).map (· ^^^ pad) = [sbs[off] ^^^ pad, sbs[off + 1] ^^^ pad,
      sbs[off + 2] ^^^ pad, sbs[off + 3] ^^^ pad, sbs[off + 4] ^^^ pad, sbs[off + 5] ^^^ pad,
      sbs[off + 6] ^^^ pad, sbs[off + 7] ^^^ pad] := by
    have hdt : (sbs.drop off).take 8 = [sbs[off], sbs[off + 1], sbs[off + 2], sbs[off + 3],
        sbs[off + 4], sbs[off + 5], sbs[off + 6], sbs[off + 7]] := by
      apply List.ext_getElem (by simp [List.length_take, List.length_drop]; omega)
      intro k hk1 _; have hk8 : k < 8 := by simp [List.length_take] at hk1; omega
      rw [List.getElem_take, List.getElem_drop]
      match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [hdt]; simp
  rw [hslice]; exact ⟨w, hld, hst.1, fperm% hst.2⟩
public theorem wp_call_has {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {S : Spec as bs}
    (hhas : Γ.Has f S) (P : Post bs) (hs : S (vals args) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') : wp Γ Q X (.call f args k) m :=
  ⟨P, fun _ _ _ _ => False, hhas _ _ _ _ hs, hk, fun _ _ _ _ h => False.elim h⟩
public theorem bytes_append_sep (a : BitVec 64) (bs1 bs2 : List UInt8)
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    bytes a (bs1 ++ bs2) = bytes a bs1 ⋆ bytes (a + BitVec.ofNat 64 bs1.length) bs2 :=
  Mem.At_append_sep bs1 bs2 a hlen
public theorem bytes_split_at (a : BitVec 64) (bs : List UInt8) (off : Nat) (hoff : off ≤
    bs.length) (hlen : bs.length ≤ 2 ^ 64) : bytes a bs = bytes a (bs.take off) ⋆ bytes (a +
    BitVec.ofNat 64 off) (bs.drop off) := by
  have h1 : (bs.take off).length = off := by simp [List.length_take]; omega
  have hlen' : (bs.take off).length + (bs.drop off).length ≤ 2 ^ 64 := by
    simp [List.length_take, List.length_drop]; omega
  conv => lhs; rw [← List.take_append_drop off bs]; rw [bytes_append_sep a _ _ hlen', h1]
public theorem sep_bytes_to_region {a : BitVec 64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hn : bs.length = n) (hm : (bytes a bs ⋆ R) m) : (region a n ⋆ R) m :=
  let ⟨m1, m2, hu, hd, hb, hR⟩ := sep_iff.mp hm; sep_iff.mpr ⟨m1, m2, hu, hd, ⟨bs, hn, hb.symm⟩, hR⟩
public theorem sep_region_to_bytes {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes a bs ⋆ R) m :=
  let ⟨m1, m2, hu, hd, ⟨bs, hn, hb⟩, hR⟩ := sep_iff.mp hm
  ⟨bs, hn, sep_iff.mpr ⟨m1, m2, hu, hd, hb.symm, hR⟩⟩
public theorem sep_array64_to_region {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : xs.length = n) (hle : 8 * n ≤ 2 ^ 64)
    (hm : (array64 a xs ⋆ R) m) : (region a (8 * n) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ha, hR⟩ := sep_iff.mp hm
  have hreg := array64_to_region (by rw [hn]; exact hle) ha; rw [hn] at hreg
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hreg, hR⟩
public theorem sep_region_to_array64 {a : BitVec 64} {k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : 8 * k ≤ 2 ^ 64) (hm : (region a (8 * k) ⋆ R) m) :
    ∃ xs, xs.length = k ∧ (array64 a xs ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hreg, hR⟩ := sep_iff.mp hm
  obtain ⟨xs, hlen, harr⟩ := region_to_array64 k hk hreg
  exact ⟨xs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, harr, hR⟩⟩
public theorem sep_region_split {a : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n1 + n2 ≤ 2 ^ 64) (hm : (region a (n1 + n2) ⋆ R) m) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ R) m := by
  rw [region_split hle] at hm; exact fperm% hm
public theorem sep_region_merge {a : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n1 + n2 ≤ 2 ^ 64) (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ R) m) :
    (region a (n1 + n2) ⋆ R) m := by
  have hm' : ((region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) ⋆ R) m := fperm% hm
  rw [← region_split hle] at hm'; exact hm'
public theorem store_region1_u8 {p : BitVec 64} (b : UInt8) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1 ⋆ R) m) :
    storeOk m i8 p ∧ (bytes p [b] ⋆ R) (storeMem m i8 p b.toBitVec) := by
  obtain ⟨bs1, hbs1, hm1⟩ := sep_region_to_bytes hm
  rcases bs1 with _ | ⟨b0, _ | _⟩ <;> simp at hbs1
  obtain ⟨hok, hm'⟩ := store_bytes_u8 (i := 0) b.toBitVec (by simp) (by simp) hm1
  rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at hok hm'; exact ⟨hok, hm'⟩
@[expose] public def k512Words : List (BitVec 64) := List.ofFn (fun i : Fin 80 => k512 i.1)
public theorem k512Words_length : k512Words.length = 80 := by simp [k512Words]
public theorem k512Words_getElem {t : Nat} (ht : t < 80) :
    k512Words[t]'(by simp [k512Words, ht]) = k512 t := by simp only [k512Words, List.getElem_ofFn]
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
      rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
    have htl : bytesOf (t := i64) xs = bytesOf (t := i64) ys := by
      have hd := congrArg (List.drop 8) hEq
      rwa [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append, List.nil_append] at hd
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
  by dsimp only [sha384Tail]; rw [List.length_drop]; omega
public theorem sha384Chain_nil : sha384Chain [] = initState384 := rfl
public theorem sha384Tail_nil : sha384Tail [] = [] := rfl
public theorem sha384Chain_append_aligned (acc bs : List UInt8) (hal : acc.length % 128 = 0) :
    sha384Chain (acc ++ bs) = sha512CompressBlocks (bs.length / 128) (sha384Chain acc) bs 0 ∧
    sha384Tail (acc ++ bs) = bs.drop (128 * (bs.length / 128)) := by
  let p := acc.length / 128; let q := bs.length / 128
  have hp : acc.length = 128 * p := by omega
  have hdiv : (acc ++ bs).length / 128 = p + q := by rw [List.length_append, hp]; omega
  exact ⟨by dsimp only [sha384Chain]; rw [hdiv, sha512CompressBlocks_append_exact p q _ acc bs hp],
    by dsimp only [sha384Tail]; rw [hdiv, show 128 * (p + q) = acc.length + 128 * q by omega,
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      show acc.length + 128 * q - acc.length = 128 * q by omega]⟩
public theorem sha384Chain_fill_partial (acc bs : List UInt8)
    (hcan : 128 - acc.length % 128 ≤ bs.length) : let need := 128 - acc.length % 128
    let acc1 := acc ++ bs.take need; let bs1 := bs.drop need; acc1.length % 128 = 0 ∧
    sha384Chain acc1 = sha512Compress (sha384Chain acc)
      (Block512.ofBytesBE (sha384Tail acc ++ bs.take need) 0) ∧ acc1 ++ bs1 = acc ++ bs := by
  intro need acc1 bs1; have htake : (bs.take need).length = need := List.length_take_of_le hcan
  refine ⟨by dsimp only [acc1]; rw [List.length_append, htake]; omega, ?_, by
    simp [acc1, bs1, List.append_assoc]⟩
  let q := acc.length / 128; let full := acc.take (128 * q); let tail := sha384Tail acc
  have hfull : full.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
  have hacc : full ++ tail = acc := List.take_append_drop (128 * q) acc
  have hblk : (tail ++ bs.take need).length = 128 := by
    rw [List.length_append, sha384Tail_length, htake]; omega
  have hacc1_eq : acc1 = full ++ (tail ++ bs.take need) := by
    dsimp only [acc1]; rw [← hacc, List.append_assoc]
  have hdiv1 : acc1.length / 128 = q + 1 := by
    rw [hacc1_eq, List.length_append, hfull, hblk]; omega
  have hpref : sha512CompressBlocks q initState384 full 0 = sha384Chain acc := by
    have hsp := sha512CompressBlocks_split q 0 initState384 full tail 0 (by omega)
    dsimp only [sha512CompressBlocks] at hsp; rw [Nat.add_zero, hacc] at hsp; exact hsp.symm
  dsimp only [sha384Chain]
  rw [hdiv1, hacc1_eq, sha512CompressBlocks_append_exact q 1 initState384 full _ hfull, hpref]; rfl
public theorem sha384Chain_append_short (acc bs : List UInt8)
    (hlt : acc.length % 128 + bs.length < 128) :
    sha384Chain (acc ++ bs) = sha384Chain acc ∧ sha384Tail (acc ++ bs) = sha384Tail acc ++ bs := by
  let q := acc.length / 128
  have hdiv : (acc ++ bs).length / 128 = q := by rw [List.length_append]; omega
  exact ⟨by dsimp only [sha384Chain]; rw [hdiv]
            have hsp := sha512CompressBlocks_split q 0 initState384 acc bs 0 (by dsimp [q]; omega)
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
  have h3 := sep_region_merge (a := ctx + 64) (n1 := r) (n2 := 128 - r)
    (R := region ctx 64 ⋆ region (ctx + 192) 128 ⋆ R) (by omega) (fperm% h2)
  rw [show r + (128 - r) = 128 by omega] at h3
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
private theorem wp_sha512Round1K {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b c d e f g h kt wt : BitVec 64) (k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Expr Val Cont rs) :
    let st' := sha512Round kt wt ⟨a, b, c, d, e, f, g, h⟩
    wp Γ Q X (k st'.h0 st'.h1 st'.h2 st'.h3 st'.h4 st'.h5 st'.h6 st'.h7) m →
    wp Γ Q X (sha512Round1K a b c d e f g h kt wt k) m := by
  intro st' hk; dsimp only [sha512Round1K]; fsteps_straight; rw [bv64_ch_xor, bv64_maj_xor]
  simpa only [st', sha512Round, bigSigma1, bigSigma0, Nat.mod_eq_of_lt (by decide : 14 < 64),
    Nat.mod_eq_of_lt (by decide : 18 < 64), Nat.mod_eq_of_lt (by decide : 41 < 64),
    Nat.mod_eq_of_lt (by decide : 28 < 64), Nat.mod_eq_of_lt (by decide : 34 < 64),
    Nat.mod_eq_of_lt (by decide : 39 < 64)] using hk
private theorem wp_initKRangeK {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {R : Mem 64 → Prop} (kptr : BitVec 64) (cont : Expr Val Cont rs) :
    ∀ (n t : Nat) (ks : List (BitVec 64)) (m : Mem 64), t + n ≤ 80 → (hlen : ks.length = 80) →
      (array64 kptr ks ⋆ R) m → (∀ (ks' : List (BitVec 64)) (m' : Mem 64), (hlen' : ks'.length =
        80) → (∀ j (hj : j < 80), ks'[j]'(hlen' ▸ hj) = if t ≤ j ∧ j < t + n then k512 j else
        ks[j]'(hlen ▸ hj)) → (array64 kptr ks' ⋆ R) m' → wp Γ Q X cont m') →
      wp Γ Q X (initKRangeK kptr n t cont) m
  | 0, t, ks, m, _, hlen, hm, hk =>
    hk ks m hlen (fun j _ => by simp only [show ¬ (t ≤ j ∧ j < t + 0) by omega, ↓reduceIte]) hm
  | n + 1, t, ks, m, hle, hlen, hm, hk => by
    dsimp only [initKRangeK]; fsteps_straight
    have hst := store_array64_step kptr (kptr + BitVec.ofNat 64 (8 * t)) ks t (k512Imm t) rfl
      (by omega) hm
    refine wp_st_imm hst.1 (wp_initKRangeK kptr cont n (t + 1) (ks.set t (k512Imm t)) _ (by omega)
      (by simp [hlen]) hst.2 fun ks' m'' hlen' hupd hm'' => hk ks' m'' hlen' (fun j hj => by
        rw [hupd j hj]; by_cases h1 : t + 1 ≤ j ∧ j < t + 1 + n
        · simp [h1, show t ≤ j ∧ j < t + (n + 1) by omega]
        · by_cases heq : j = t
          · subst heq; simp only [show ¬ (j + 1 ≤ j ∧ j < j + 1 + n) by omega, ↓reduceIte,
              show j ≤ j ∧ j < j + (n + 1) by omega, List.getElem_set_self]
            exact k512Imm_eq (by omega)
          · simp [h1, show ¬ (t ≤ j ∧ j < t + (n + 1)) by omega,
              List.getElem_set_ne (by omega : t ≠ j)]) hm'')
private theorem wp_zeroU64K {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {R : Mem 64 → Prop}
    (dst count : BitVec 64) (cont : Expr Val Cont rs) (bs : List UInt8) (m : Mem 64) (hbs : 8 *
    count.toNat ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes dst bs ⋆ R) m) (hk : ∀ m',
    (bytes dst (List.replicate (8 * count.toNat) 0 ++ bs.drop (8 * count.toNat)) ⋆ R) m' → wp Γ Q X
    cont m') : wp Γ Q X (zeroU64K dst count cont) m := by
  dsimp only [zeroU64K]; refine wp_join0 (fun ml => (bytes dst (List.replicate (8 * count.toNat) 0
    ++ bs.drop (8 * count.toNat)) ⋆ R) ml) (fun _ ml hml => hk ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => count.toNat - i) (fun i ml => i ≤
    count.toNat ∧ (bytes dst (List.replicate (8 * i) 0 ++ bs.drop (8 * i)) ⋆ R) ml) (fun J hJ => by
      fsteps_straight; exact hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi count.isLt
  have hult := bv64_ult_iff (c := count) hlt264
  refine wp_jnz_var (fun hc => ?_) (fun hc => by
    fsteps_straight; obtain rfl : i = count.toNat := by have := hult.2 hc; omega
    exact hB ml hml)
  fsteps_straight; have hlt : i < count.toNat := hult.1 hc
  have hlen_cur : (List.replicate (8 * i) 0 ++ bs.drop (8 * i)).length = bs.length := by
    simp only [List.length_append, List.length_replicate, List.length_drop]; omega
  have hst := store_bytes_u64_zero (base := dst) (bs := List.replicate (8 * i) 0 ++ bs.drop (8 * i))
    (off := 8 * i) (by rw [hlen_cur]; omega) (by rw [hlen_cur]; exact hlen) hml
  have hstep : (List.replicate (8 * i) 0 ++ bs.drop (8 * i)).take (8 * i) ++ List.replicate 8 0 ++
      (List.replicate (8 * i) 0 ++ bs.drop (8 * i)).drop (8 * i + 8) =
      List.replicate (8 * (i + 1)) 0 ++ bs.drop (8 * (i + 1)) := by
    rw [list_chunk8_replace _ _ _ _ List.length_replicate, ← replicate_add, List.drop_drop]
    congr 2 <;> omega
  rw [hstep] at hst; rw [shl_three, Spec.bv64_toNat_ofNat_lt hlt264]
  refine wp_st_imm hst.1 ?_; fsteps_straight; rw [bv64_add1_eq hlt264]
  exact ih (i + 1) _ (by omega) ⟨by omega, hst.2⟩
private theorem wp_copyBytesK {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {R : Mem 64 → Prop}
    (dst src n : BitVec 64) (cont : Expr Val Cont rs) (dbs sbs : List UInt8) (m : Mem 64) (hd :
    n.toNat ≤ dbs.length) (hs : n.toNat ≤ sbs.length) (hdlen : dbs.length ≤ 2 ^ 64) (hslen :
    sbs.length ≤ 2 ^ 64) (hm : (bytes dst dbs ⋆ bytes src sbs ⋆ R) m) (hk : ∀ m', (bytes dst
    (sbs.take n.toNat ++ dbs.drop n.toNat) ⋆ bytes src sbs ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (copyBytesK dst src n cont) m := by
  dsimp only [copyBytesK]; refine wp_join0 (fun ml => (bytes dst (sbs.take n.toNat ++ dbs.drop
    n.toNat) ⋆ bytes src sbs ⋆ R) ml) (fun _ ml hml => hk ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => n.toNat - i) (fun i ml => i ≤
    n.toNat ∧ (bytes dst (sbs.take i ++ dbs.drop i) ⋆ bytes src sbs ⋆ R) ml) (fun J hJ => by
      fsteps_straight; exact hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi n.isLt
  have hult := bv64_ult_iff (c := n) hlt264
  refine wp_jnz_var (fun hc => ?_) (fun hc => by
    fsteps_straight; obtain rfl : i = n.toNat := by have := hult.2 hc; omega
    exact hB ml hml)
  fsteps_straight; have hlt : i < n.toNat := hult.1 hc
  have hcur_len : (sbs.take i ++ dbs.drop i).length = dbs.length := by
    simp [List.length_take, List.length_drop]; omega
  refine wp_ld (loadVal_bytes_u8 (base := src) (bs := sbs) (R := bytes dst (sbs.take i
    ++ dbs.drop i) ⋆ R) (by omega) hslen (fperm% hml)) ?_
  fsteps_straight
  have hst := store_bytes_u8 (base := dst) (bs := sbs.take i ++ dbs.drop i) (i := i) sbs[i].toBitVec
    (R := bytes src sbs ⋆ R) (by rw [hcur_len]; omega) (by rw [hcur_len]; exact hdlen)
    (fperm% hml)
  rw [show (⟨sbs[i].toBitVec⟩ : UInt8) = sbs[i] from rfl, list_copy_prefix_step dbs sbs i
    (by omega) (by omega)] at hst
  refine wp_st hst.1 ?_; fsteps_straight; rw [bv64_add1_eq hlt264]
  exact ih (i + 1) _ (by omega) ⟨by omega, fperm% hst.2⟩
@[expose] public def sha512InitKSpec : Spec [i64] [] := fun (kptr, ()) m Q _ =>
  ∃ R, (region kptr 640 ⋆ R) m ∧ ∀ m', (array64 kptr k512Words ⋆ R) m' → Q () m'
public theorem sha512InitK_wp (Γ : Env) :
    ∀ xs m Q X, sha512InitKSpec xs m Q X → Func.wp Γ sha512InitKFn.body xs m Q X := by
  rintro ⟨kptr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩; dsimp only [Func.wp, sha512InitKFn, Fn.body]
  obtain ⟨ks, hks_len, hm_arr⟩ := sep_region_to_array64 (R := R) (k := 80) (by decide) hm
  refine wp_initKRangeK (Γ := Γ) (rs := []) (Q := Q) (X := X) (R := R) kptr (.ret (rs := []) ())
    80 0 ks m (by decide) hks_len hm_arr fun ks' m' hlen' hupd hm' => ?_
  rw [wp_ret]; have hks_eq : ks' = k512Words := by
    apply List.ext_getElem (by rw [hlen', k512Words_length]); intro j hj _; rw [hlen'] at hj
    have hj_upd := hupd j hj; simp only [Nat.zero_le, Nat.zero_add, hj, and_self, ↓reduceIte]
      at hj_upd; rw [hj_upd, k512Words_getElem hj]
  exact hQ m' (hks_eq ▸ hm')
@[expose] public def sha512CompressWSpec : Spec [i64, i64, i64, i64] [] :=
  fun (st, blk, kptr, wptr, ()) m Q _ => ∃ s bs R, bs.length = 128 ∧
    (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m ∧
    ∀ wws, wws.length = 16 → ∀ m', (array64 st (sha512Compress s (Block512.ofBytesBE bs)).toList ⋆
      bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) m' → Q () m'
private theorem wp_compressW_loop_tail {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Jloop : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64]}
    {Jdone : Cont [i64, i64, i64, i64, i64, i64, i64, i64]} {s : State512} {b : Block512}
    {i limit : Nat} {c : BitVec 64} (hi : i < limit) (hlim : limit ≤ 80)
    (hc : c = BitVec.ofNat 64 limit) (wt : BitVec 64) {mm : Mem 64}
    (hwt : sha512Round (k512Words[i]'(by rw [k512Words_length]; omega)) wt (rollingState s b i) =
      rollingState s b (i + 1)) (hlt : i + 1 < limit → Jloop (BitVec.ofNat 64 (i + 1),
      (rollingState s b (i + 1)).h0, (rollingState s b (i + 1)).h1, (rollingState s b (i + 1)).h2,
      (rollingState s b (i + 1)).h3, (rollingState s b (i + 1)).h4, (rollingState s b (i + 1)).h5,
      (rollingState s b (i + 1)).h6, (rollingState s b (i + 1)).h7, ()) mm)
    (hge : i + 1 = limit → Jdone ((rollingState s b limit).h0, (rollingState s b limit).h1,
      (rollingState s b limit).h2, (rollingState s b limit).h3, (rollingState s b limit).h4,
      (rollingState s b limit).h5, (rollingState s b limit).h6, (rollingState s b limit).h7, ())
      mm) : wp Γ Q X (sha512Round1K (rollingState s b i).h0 (rollingState s b i).h1
      (rollingState s b i).h2 (rollingState s b i).h3 (rollingState s b i).h4
      (rollingState s b i).h5 (rollingState s b i).h6 (rollingState s b i).h7 (k512Words[i]'(by
      rw [k512Words_length]; omega)) wt fun a' b' c' d' e' f' g' h' => .let_ (op2 (.add i64)
      (.var (BitVec.ofNat 64 i)) (.imm 1)) fun (nx, _) => .let_ (op2 (.cmp .ult i64 .bool rfl)
      (.var nx) (.imm c)) fun (more, _) => .jnz (.var more) (.jump Jloop (.var nx, .var a',
      .var b', .var c', .var d', .var e', .var f', .var g', .var h', ())) (.jump Jdone (.var a',
      .var b', .var c', .var d', .var e', .var f', .var g', .var h', ()))) mm := by
  subst hc; refine wp_sha512Round1K _ _ _ _ _ _ _ _ _ _ _ ?_
  fsteps_straight; rw [hwt, bv64_add1_eq (Nat.lt_trans hi (by omega))]
  have hult := bv64_ult_iff (i := i + 1) (c := BitVec.ofNat 64 limit) (by omega)
  rw [Spec.bv64_toNat_ofNat_lt (by omega : limit < 2 ^ 64)] at hult
  exact wp_jnz_var (fun h => by fsteps_straight; exact hlt (hult.1 h)) (fun h => by
    fsteps_straight; have heq : i + 1 = limit := by have := hult.2 h; omega
    exact heq ▸ hge heq)
public theorem sha512CompressW_wp (Γ : Env) :
    ∀ xs m Q X, sha512CompressWSpec xs m Q X → Func.wp Γ sha512CompressWFn.body xs m Q X := by
  rintro ⟨st, blk, kptr, wptr, ⟨⟩⟩ m Q X ⟨s, bs, R, hbs, hm, hQ⟩
  let b := Block512.ofBytesBE bs; have hsl : s.toList.length = 8 := by cases s; rfl
  obtain ⟨ws0, hws0_len, hm_ws0⟩ := sep_region_to_array64 (a := wptr) (k := 16)
    (R := array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ R) (by decide)
    (by rw [show (8 * 16 : Nat) = 128 from rfl]; exact fperm% hm)
  have hm0 : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr ws0 ⋆
    R) m := fperm% hm_ws0
  have hm0_st : (array64 st s.toList ⋆ (bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr ws0 ⋆
    R)) m := fperm% hm_ws0
  have hl k off (hk : k < 8) hoff :=
    load_array64_step st (st + off) s.toList k hoff (by omega) hm0_st
  dsimp only [Func.wp, sha512CompressWFn]
  refine wp_ld (v := s.h0) (load_array64_step st st s.toList 0 (by simp) (by simp [hsl]) hm0_st) ?_
  fsteps_straight; refine wp_ld (v := s.h1) (hl 1 8 (by decide) rfl) ?_
  fsteps_straight; refine wp_ld (v := s.h2) (hl 2 16 (by decide) rfl) ?_
  fsteps_straight; refine wp_ld (v := s.h3) (hl 3 24 (by decide) rfl) ?_
  fsteps_straight; refine wp_ld (v := s.h4) (hl 4 32 (by decide) rfl) ?_
  fsteps_straight; refine wp_ld (v := s.h5) (hl 5 40 (by decide) rfl) ?_
  fsteps_straight; refine wp_ld (v := s.h6) (hl 6 48 (by decide) rfl) ?_
  fsteps_straight; refine wp_ld (v := s.h7) (hl 7 56 (by decide) rfl) ?_
  refine wp_join_group (fun (a, b0, c, d, e, f, g, h, ()) mm => State512.mk a b0 c d e f g h =
      rollingState s b 16 ∧ ∃ wws, ∃ hwws : wws.length = 16, (∀ k (hk : k < 16), wws[k]'(hwws ▸ hk)
      = b.get k) ∧ (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr wws
      ⋆ R) mm) ?_ ?_
  · rintro M ⟨a, b0, c, d, e, f, g, h, ⟨⟩⟩ mm ⟨hm_st, wws0, hwws0, hget0, hmm⟩
    refine wp_join_group (fun (a, b0, c, d, e, f, g, h, ()) md => State512.mk a b0 c d e f g h =
        rollingState s b 80 ∧ ∃ wws, wws.length = 16 ∧ (array64 st s.toList ⋆ bytes blk bs ⋆
        array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) md) ?_ ?_
    · rintro D ⟨da, db, dc, dd, de, df, dg, dh, ⟨⟩⟩ md ⟨hr_eq, wws, hwws, hmd⟩; fsteps_straight
      have hs := store8_array64 st s.toList (s.h0 + da) (s.h1 + db) (s.h2 + dc) (s.h3 + dd)
        (s.h4 + de) (s.h5 + df) (s.h6 + dg) (s.h7 + dh) hsl (R := bytes blk bs ⋆ array64 kptr
          k512Words ⋆ array64 wptr wws ⋆ R) (fperm% hmd)
      have hcomp : s.add ⟨da, db, dc, dd, de, df, dg, dh⟩ = sha512Compress s b := by
        rw [hr_eq.trans (rollingState_80 s b)]; exact sha512Compress_rolling_eq s b
      rw [show [s.h0 + da, s.h1 + db, s.h2 + dc, s.h3 + dd, s.h4 + de, s.h5 + df, s.h6 + dg,
          s.h7 + dh] = (s.add ⟨da, db, dc, dd, de, df, dg, dh⟩).toList from rfl, hcomp] at hs
      refine wp_st hs.1 ?_; fsteps_straight; refine wp_st hs.2.1 ?_; fsteps_straight
      refine wp_st hs.2.2.1 ?_; fsteps_straight; refine wp_st hs.2.2.2.1 ?_; fsteps_straight
      refine wp_st hs.2.2.2.2.1 ?_; fsteps_straight; refine wp_st hs.2.2.2.2.2.1 ?_; fsteps_straight
      refine wp_st hs.2.2.2.2.2.2.1 ?_; fsteps_straight; refine wp_st hs.2.2.2.2.2.2.2.1 ?_
      fsteps_straight; exact hQ wws hwws _ (fperm% hs.2.2.2.2.2.2.2.2)
    · intro D hD; refine wp_while_state (fun i : Nat => let sr := rollingState s b i
          (BitVec.ofNat 64 i, sr.h0, sr.h1, sr.h2, sr.h3, sr.h4, sr.h5, sr.h6, sr.h7, ()))
        (fun i => 79 - i) (fun i ml => 16 ≤ i ∧ i < 80 ∧ ∃ ws, ∃ hlen : ws.length = 16,
          (∀ k (hk : k < 16), ws[(i + k) % 16]'(hlen.symm ▸ Nat.mod_lt _ (by decide : 0 < 16)) =
            (blockAt b (i - 16)).get k) ∧ (array64 st s.toList ⋆ bytes blk bs ⋆
              array64 kptr k512Words ⋆ array64 wptr ws ⋆ R) ml) ?_ ?_
      · intro J hJ; fsteps_straight; simpa [hm_st.symm] using hJ 16 mm ⟨Nat.le_refl 16, by decide,
          wws0, hwws0, fun k hk => by simp only [show (16 + k) % 16 = k by omega]; exact hget0 k hk,
          hmm⟩
      · intro J i ml ⟨hi16, hi80, ws, hws_len, hws_get, hml⟩ ih; fsteps_straight
        have hlt264 : i < 2 ^ 64 := Nat.lt_trans hi80 (by decide)
        have hml_w : (array64 wptr ws ⋆ (array64 st s.toList ⋆ bytes blk bs ⋆
            array64 kptr k512Words ⋆ R)) ml := fperm% hml
        have ha0 : wptr + BitVec.ofNat 64 (8 * (BitVec.ofNat 64 i &&& (15 : BitVec 64)).toNat) =
            wptr + BitVec.ofNat 64 (8 * (i % 16)) := by rw [bv64_and15_mod i hlt264]
        have hmod16 : ∀ k, k % 16 < 16 := fun k => Nat.mod_lt k (by decide)
        have hwld idx (hidx : idx < 16) {a : BitVec 64}
            (ha : a = wptr + BitVec.ofNat 64 (8 * idx)) :=
          load_array64_step wptr a ws idx ha (by rw [hws_len]; exact hidx) hml_w
        let curBlk := blockAt b (i - 16); let wnew := schedNext curBlk
        let w1 := ws[(i + 1) % 16]'(by rw [hws_len]; exact hmod16 _)
        let w14 := ws[(i + 14) % 16]'(by rw [hws_len]; exact hmod16 _)
        have h0' := hws_get 0 (by decide); rw [Nat.add_zero] at h0'
        have hwnext_val : ((ws[i % 16]'(by rw [hws_len]; exact hmod16 _) +
            (w1.rotateRight 1 ^^^ w1.rotateRight 8 ^^^ (w1 >>> 7))) + ws[(i + 9) % 16]'(by
            rw [hws_len]; exact hmod16 _)) + (w14.rotateRight 19 ^^^ w14.rotateRight 61 ^^^
            (w14 >>> 6)) = wnew := by
          dsimp only [w1, w14]; rw [h0', hws_get 1 (by decide), hws_get 9 (by decide), hws_get 14
            (by decide)]; exact schedNext_eq curBlk
        have hst_w := store_array64_step wptr (wptr + BitVec.ofNat 64 (8 * (i % 16))) ws (i % 16)
          wnew rfl (by rw [hws_len]; exact hmod16 _) hml_w
        have hm_k2 : (array64 kptr k512Words ⋆ (array64 wptr (ws.set (i % 16) wnew) ⋆
            (array64 st s.toList ⋆ bytes blk bs ⋆ R)))
            (storeMem ml i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))) wnew) := fperm% hst_w.2
        rw [shl_three, ha0]; refine wp_ld (hwld (i % 16) (hmod16 _) rfl) ?_
        fsteps_straight; rw [shl_three]
        refine wp_ld (hwld ((i + 1) % 16) (hmod16 _) (bv64_ring_addr wptr (i := i) (k := 1)
          (by omega))) ?_
        fsteps_straight; rw [shl_three]
        refine wp_ld (hwld ((i + 9) % 16) (hmod16 _) (bv64_ring_addr wptr (i := i) (k := 9)
          (by omega))) ?_
        fsteps_straight; rw [shl_three]
        refine wp_ld (hwld ((i + 14) % 16) (hmod16 _) (bv64_ring_addr wptr (i := i) (k := 14)
          (by omega))) ?_
        fsteps_straight; rw [hwnext_val]
        refine wp_st hst_w.1 ?_; fsteps_straight; rw [shl_three, Spec.bv64_toNat_ofNat_lt hlt264]
        refine wp_ld (load_array64_step kptr (kptr + BitVec.ofNat 64 (8 * i)) k512Words i rfl
          (by rw [k512Words_length]; exact hi80) hm_k2) ?_
        have hm_next : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆
            array64 wptr (ws.set (i % 16) wnew) ⋆ R)
            (storeMem ml i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))) wnew) := fperm% hm_k2
        have hws_next : ∀ k (hk : k < 16), (ws.set (i % 16) wnew)[(i + 1 + k) % 16]'(by
            rw [List.length_set, hws_len]; exact hmod16 _) = (blockAt b (i + 1 - 16)).get k := by
          intro k hk; rw [show i + 1 - 16 = (i - 16) + 1 by omega, blockAt_succ]
          by_cases hk15 : k < 15
          · rw [List.getElem_set_ne (by omega), schedStep_get_lt15 curBlk hk15]
            simpa only [show (i + 1 + k) % 16 = (i + (k + 1)) % 16 by omega] using hws_get (k + 1)
              (by omega)
          · rw [show k = 15 by omega]; simp [show (i + 1 + 15) % 16 = i % 16 by omega,
              schedStep_get_15]; rfl
        have hk_w0 : sha512Round (k512Words[i]'(k512Words_length ▸ hi80)) wnew
            (rollingState s b i) = rollingState s b (i + 1) := by
          rw [k512Words_getElem hi80]; dsimp only [rollingState, wnew, curBlk]
          rw [← blockAt_ge16_w0 hi16 b]
        refine wp_compressW_loop_tail hi80 (by decide) rfl wnew hk_w0
          (fun hlt => ih (i + 1) _ (by omega) ⟨by omega, hlt, _, by simp [hws_len], hws_next,
            hm_next⟩)
          (fun _ => hD (_, _, _, _, _, _, _, _, ()) _ ⟨rfl, _, by simp [hws_len], hm_next⟩)
  · intro M hM; refine wp_while_state (fun i : Nat => let sr := rollingState s b i
      (BitVec.ofNat 64 i, sr.h0, sr.h1, sr.h2, sr.h3, sr.h4, sr.h5, sr.h6, sr.h7, ()))
      (fun i => 15 - i) (fun i ml => i < 16 ∧ ∃ ws, ∃ hlen : ws.length = 16, (∀ k, k < i →
        ∀ hk16 : k < 16, ws[k]'(hlen ▸ hk16) = b.get k) ∧ (array64 st s.toList ⋆ bytes blk bs ⋆
        array64 kptr k512Words ⋆ array64 wptr ws ⋆ R) ml) ?_ ?_
    · intro J hJ; fsteps_straight; exact hJ 0 m ⟨by decide, ws0, hws0_len, fun _ _ _ => by omega,
        hm0⟩
    · intro J i ml ⟨hi16, ws, hws_len, hws_get, hml⟩ ih; fsteps_straight
      have hlt264 : i < 2 ^ 64 := Nat.lt_trans hi16 (by decide)
      obtain ⟨rwv, hld_b, hbswap⟩ := loadVal_bytes_u64_readU64BE (base := blk) (bs := bs)
        (off := 8 * i) (R := array64 st s.toList ⋆ array64 kptr k512Words ⋆ array64 wptr ws ⋆ R)
        (by omega) (by omega) (fperm% hml)
      have hbw_eq : bswapBits rwv = b.get i := by
        rw [hbswap, block512_ofBytesBE_get bs 0 i hi16, Nat.zero_add]
      have hst_w := store_array64_step wptr (wptr + BitVec.ofNat 64 (8 * i)) ws i (b.get i)
        (R := array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ R) rfl
        (by rw [hws_len]; exact hi16) (fperm% hml)
      have hm_k2 : (array64 kptr k512Words ⋆ (array64 wptr (ws.set i (b.get i)) ⋆ (array64 st
          s.toList ⋆ bytes blk bs ⋆ R)))
          (storeMem ml i64 (wptr + BitVec.ofNat 64 (8 * i)) (b.get i)) := fperm% hst_w.2
      rw [shl_three, Spec.bv64_toNat_ofNat_lt hlt264]; refine wp_ld hld_b ?_; fsteps_straight
      rw [hbw_eq]; refine wp_st hst_w.1 ?_; fsteps_straight
      refine wp_ld (load_array64_step kptr (kptr + BitVec.ofNat 64 (8 * i)) k512Words i rfl
        (by rw [k512Words_length]; omega) hm_k2) ?_
      have hws_next : ∀ k, k < i + 1 → ∀ hk16 : k < 16,
          (ws.set i (b.get i))[k]'(by rw [List.length_set, hws_len]; exact hk16) = b.get k := by
        intro k hk hk16; by_cases hki : k = i
        · subst hki; simp
        · rw [List.getElem_set_ne (Ne.symm hki)]; exact hws_get k (by omega) hk16
      have hm_next : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr
          (ws.set i (b.get i)) ⋆ R)
          (storeMem ml i64 (wptr + BitVec.ofNat 64 (8 * i)) (b.get i)) := fperm% hm_k2
      refine wp_compressW_loop_tail hi16 (by decide) rfl (b.get i)
        (by rw [k512Words_getElem (by omega)]; dsimp only [rollingState]
            rw [blockAt_lt16_w0 hi16 b])
        (fun hlt => ih (i + 1) _ (by omega) ⟨hlt, _, by simp [hws_len], hws_next, hm_next⟩)
        (fun _ => hM (_, _, _, _, _, _, _, _, ()) _
          ⟨rfl, _, by simp [hws_len], fun k hk => hws_next k (by omega) hk, hm_next⟩)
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
private theorem bytes_chunk128 (a : BitVec 64) (bs : List UInt8) (off : Nat)
    (hoff : off + 128 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) : bytes a bs = bytes a (bs.take off)
    ⋆ bytes (a + BitVec.ofNat 64 off) ((bs.drop off).take 128) ⋆
    bytes (a + BitVec.ofNat 64 (off + 128)) (bs.drop (off + 128)) := by
  have hs1 := bytes_split_at a bs off (by omega) hlen
  have hd : (bs.drop off).length = bs.length - off := List.length_drop
  have hs2 := bytes_split_at (a + BitVec.ofNat 64 off) (bs.drop off) 128 (by rw [hd]; omega)
    (by rw [hd]; omega)
  have haddr : (a + BitVec.ofNat 64 off) + 128#64 = a + BitVec.ofNat 64 (off + 128) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [hs1, hs2, haddr, List.drop_drop]; sep_perm!
@[expose] public def sha512CompressBlocksSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (st, data, nblocks, kptr, wptr, ()) m Q _ => ∃ s bs R, 128 * nblocks.toNat ≤ bs.length ∧
    bs.length ≤ 2 ^ 64 ∧ (array64 st s.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
      region wptr 128 ⋆ R) m ∧ ∀ m', (array64 st (sha512CompressBlocks nblocks.toNat s bs
        0).toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → Q () m'
public theorem sha512CompressBlocks_wp {Γ : Env}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) : ∀ xs m Q X,
      sha512CompressBlocksSpec xs m Q X → Func.wp Γ sha512CompressBlocksFn.body xs m Q X := by
  rintro ⟨st, data, nblocks, kptr, wptr, ⟨⟩⟩ m Q X ⟨s, bs, R, hlen_nb, hlen_bs, hm, hQ⟩
  dsimp only [Func.wp, sha512CompressBlocksFn]
  refine wp_join0 (fun ml => (array64 st (sha512CompressBlocks nblocks.toNat s bs 0).toList ⋆
      bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) ml)
    (fun _ ml hml => by fsteps_straight; exact hQ ml hml) fun B hB => ?_
  refine wp_while_state (fun i : Nat => (BitVec.ofNat 64 i, data + BitVec.ofNat 64 (128 * i), ()))
    (fun i => nblocks.toNat - i) (fun i ml => i ≤ nblocks.toNat ∧ (array64 st (blocksState s bs
      i).toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) ml) (fun J hJ => by
        fsteps_straight; simpa [blocksState] using hJ 0 m ⟨Nat.zero_le _, hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi nblocks.isLt
  have hult := bv64_ult_iff (c := nblocks) hlt264
  refine wp_jnz_var (fun hc => ?_) (fun hc => by
    fsteps_straight; obtain rfl : i = nblocks.toNat := by have := hult.2 hc; omega
    rw [blocksState_n] at hml; exact hB ml hml)
  have hlt : i < nblocks.toNat := hult.1 hc; have hoff : 128 * i + 128 ≤ bs.length := by omega
  have hchunk := bytes_chunk128 data bs (128 * i) hoff hlen_bs
  let Rrest := bytes data (bs.take (128 * i)) ⋆ bytes (data + BitVec.ofNat 64 (128 * i + 128))
    (bs.drop (128 * i + 128)) ⋆ R
  have hml_sub : (array64 st (blocksState s bs i).toList ⋆ bytes (data + BitVec.ofNat 64 (128 * i))
      ((bs.drop (128 * i)).take 128) ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ Rrest) ml := by
    dsimp only [Rrest]; rw [hchunk] at hml; exact fperm% hml
  refine wp_compressW_call hCompW st (data + BitVec.ofNat 64 (128 * i)) kptr wptr (blocksState s bs
    i) ((bs.drop (128 * i)).take 128) Rrest (by rw [List.length_take, List.length_drop]; omega)
    hml_sub fun ml2 hml2 => by
      fsteps_straight; rw [block512_slice_eq bs (128 * i) hoff] at hml2
      have hm_data : (array64 st (blocksState s bs (i + 1)).toList ⋆ bytes data bs ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R) ml2 := by
        rw [hchunk]; dsimp only [Rrest] at hml2; exact fperm% hml2
      have haddr : (data + BitVec.ofNat 64 (128 * i)) + (128 : BitVec 64) = data + BitVec.ofNat 64
          (128 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr, bv64_add1_eq hlt264]; exact ih (i + 1) ml2 (by omega) ⟨by omega, hm_data⟩
public theorem store_u64_be_112_120 {buf : BitVec 64} {pfx sfx : List UInt8}
    {hi lo : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (hp : pfx.length = 112)
    (hs : sfx.length = 16) (hm : (bytes buf (pfx ++ sfx) ⋆ R) m) :
    let m1 := storeMem m i64 (buf + 112#64) (bswapBits hi)
    storeOk m i64 (buf + 112#64) ∧ storeOk m1 i64 (buf + 120#64) ∧
      (bytes buf (pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo) ⋆ R)
        (storeMem m1 i64 (buf + 120#64) (bswapBits lo)) := by
  have h0len : (pfx ++ sfx).length = 128 := by simp [hp, hs]
  have hs1 := store_bytes_u64_be (base := buf) (bs := pfx ++ sfx) (off := 112) hi (R := R)
    (by omega) (by rw [h0len]; decide) hm
  have h1len : ((pfx ++ sfx).take 112 ++ u64ToBytesBE hi ++ (pfx ++ sfx).drop 120).length = 128 :=
    by simp [List.length_take, List.length_drop, u64ToBytesBE_length, h0len]
  have hs2 := store_bytes_u64_be (base := buf) (bs := (pfx ++ sfx).take 112 ++ u64ToBytesBE hi ++
    (pfx ++ sfx).drop 120) (off := 120) lo (R := R) (by omega) (by rw [h1len]; decide) hs1.2
  rw [store112_120_step pfx sfx hp hs hi lo] at hs2; exact ⟨hs1.1, hs2.1, hs2.2⟩
@[expose] public def finalizeWorkBytes : Nat := 256
private theorem wp_fin_compress_merge {Γ : Env} {Q : Post []} {X : XPost}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) {st kptr wk : BitVec 64}
    {s s' : State512} {b : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hb : b.length = 128)
    (hs' : s' = sha512Compress s (Block512.ofBytesBE b)) (hm : (array64 st s.toList ⋆ bytes (wk +
      128) b ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R) m) (hk : ∀ mf, (array64 st s'.toList ⋆
      array64 kptr k512Words ⋆ region wk finalizeWorkBytes ⋆ R) mf → Q () mf) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w" (Arg.var st,
      Arg.var (wk + 128), Arg.var kptr, Arg.var wk, ()) fun _ => .ret ()) m :=
  wp_compressW_call hCompW st (wk + 128) kptr wk s b R hb hm fun mf hmf => by
    fsteps_straight; rw [← hs'] at hmf
    have hr := sep_bytes_to_region (a := wk + 128) (n := 128)
      (R := array64 st s'.toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R) hb (fperm% hmf)
    have hmrg := sep_region_merge (a := wk) (n1 := 128) (n2 := 128) (R := array64 st s'.toList ⋆
      array64 kptr k512Words ⋆ R) (by decide)
      (by rw [show wk + BitVec.ofNat 64 128 = wk + 128 from rfl]; exact fperm% hr)
    rw [show (128 + 128 : Nat) = finalizeWorkBytes from rfl] at hmrg; exact hk mf (fperm% hmrg)
@[expose] public def sha512FinalizeTailSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (st, tail, tlen, totalBytes, kptr, wk, ()) m Q _ =>
    ∃ s tailBs R, tlen.toNat = tailBs.length ∧ tailBs.length < 128 ∧ (array64 st s.toList ⋆
      bytes tail tailBs ⋆ array64 kptr k512Words ⋆ region wk finalizeWorkBytes ⋆ R) m ∧ ∀ m',
      (array64 st (sha512FinalizeTail s tailBs totalBytes.toNat).toList ⋆ bytes tail tailBs ⋆
        array64 kptr k512Words ⋆ region wk finalizeWorkBytes ⋆ R) m' → Q () m'
public theorem sha512FinalizeTail_wp {Γ : Env}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) :
    ∀ xs m Q X, sha512FinalizeTailSpec xs m Q X → Func.wp Γ sha512FinalizeTailFn.body xs m Q X := by
  rintro ⟨st, tail, tlen, totalBytes, kptr, wk, ⟨⟩⟩ m Q X ⟨s, tailBs, R, htlen, hlt128, hm, hQ⟩
  have hm_sp := sep_region_split (a := wk) (n1 := 128) (n2 := 128)
    (R := array64 st s.toList ⋆ bytes tail tailBs ⋆ array64 kptr k512Words ⋆ R) (by decide)
    (by rw [show (128 + 128 : Nat) = finalizeWorkBytes from rfl]; exact fperm% hm)
  obtain ⟨bufBs, hbuf_len, hm_buf⟩ := sep_region_to_bytes (a := wk + 128) (n := 128)
    (R := array64 st s.toList ⋆ bytes tail tailBs ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R)
    (by rw [show wk + 128 = wk + BitVec.ofNat 64 128 from rfl]; exact fperm% hm_sp)
  dsimp only [Func.wp, sha512FinalizeTailFn]; fsteps_straight
  refine wp_zeroU64K (wk + 128) 16#64 _ bufBs m (R := array64 st s.toList ⋆ bytes tail tailBs ⋆
      array64 kptr k512Words ⋆ region wk 128 ⋆ R) (by rw [hbuf_len]; decide)
    (by rw [hbuf_len]; decide) hm_buf fun m1 hm1 => ?_
  have h16z : List.replicate (8 * (16#64 : BitVec 64).toNat) (0 : UInt8) ++
      bufBs.drop (8 * (16#64 : BitVec 64).toNat) = List.replicate 128 0 := by
    rw [show (16#64 : BitVec 64).toNat = 16 from rfl, show 8 * 16 = 128 from rfl,
      List.drop_of_length_le (by omega), List.append_nil]
  rw [h16z] at hm1
  refine wp_copyBytesK (wk + 128) tail tlen _ (List.replicate 128 0) tailBs m1 (R := array64 st
      s.toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R) (by simp [htlen]; omega)
    (by simp [htlen]) (by simp) (by omega) (fperm% hm1) fun m2 hm2 => ?_
  rw [show tailBs.take tlen.toNat ++ (List.replicate 128 (0 : UInt8)).drop tlen.toNat = tailBs ++
    (List.replicate 128 (0 : UInt8)).drop tailBs.length by
      rw [htlen, List.take_of_length_le (Nat.le_refl _)]] at hm2; fsteps_straight
  have hbuf2_len : (tailBs ++ (List.replicate 128 (0 : UInt8)).drop tailBs.length).length = 128 :=
    by simp [List.length_append, List.length_drop]; omega
  have htlen_bv : tlen = BitVec.ofNat 64 tailBs.length := BitVec.eq_of_toNat_eq (by
    rw [htlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hst80 := store_bytes_u8 (base := wk + 128) (bs := tailBs ++ (List.replicate 128
      (0 : UInt8)).drop tailBs.length) (i := tailBs.length) 128 (R := bytes tail tailBs ⋆
      array64 st s.toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R)
      (by rw [hbuf2_len]; exact hlt128) (by rw [hbuf2_len]; decide) (fperm% hm2)
  rw [tail_zero_copy_0x80 tailBs hlt128, ← htlen_bv] at hst80
  let hi := BitVec.ofNat 64 (8 * totalBytes.toNat / 2 ^ 64)
  let lo := BitVec.ofNat 64 (8 * totalBytes.toNat)
  refine wp_st_imm hst80.1 ?_; fsteps_straight; rw [shl_three, bv64_ushiftRight61_eq totalBytes]
  refine wp_jnz_var (fun hc => ?_) (fun hc => ?_)
  · have hlt112 : tailBs.length < 112 := htlen ▸ (bv64_ult_const (by decide)).1 hc
    let rawPfx := tailBs ++ [0x80] ++ List.replicate (111 - tailBs.length) 0
    have hraw_p : rawPfx.length = 112 := by simp [rawPfx]; omega
    have hb0_eq : tailBs ++ [0x80] ++ List.replicate (127 - tailBs.length) 0 =
        rawPfx ++ List.replicate 16 0 := by
      dsimp only [rawPfx]
      rw [show 127 - tailBs.length = (111 - tailBs.length) + 16 by omega, replicate_add]
      simp [List.append_assoc]
    have hst_len := store_u64_be_112_120 (buf := wk + 128) hraw_p (sfx := List.replicate 16 0)
      List.length_replicate (hi := hi) (lo := lo) (hb0_eq ▸ hst80.2)
    have hfinS : sha512FinalizeTail s tailBs totalBytes.toNat =
        sha512Compress s (Block512.ofBytesBE (rawPfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo)) := by
      rw [show sha512FinalizeTail s tailBs totalBytes.toNat =
          sha512Compress s ((packPaddedBlock tailBs 128).withBitLen hi lo) by
        simp [sha512FinalizeTail, hlt112, hi, lo], finalizeTail_bytes_short tailBs hlt112 hi lo]
    exact wp_st hst_len.1 (wp_st hst_len.2.1 (wp_fin_compress_merge hCompW (st := st)
      (kptr := kptr) (wk := wk) (s := s) (s' := sha512FinalizeTail s tailBs totalBytes.toNat)
      (b := rawPfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo) (R := bytes tail tailBs ⋆ R)
      (by simp [hraw_p, u64ToBytesBE_length]) hfinS
      (fperm% hst_len.2.2) (fun mf hmf => hQ mf (fperm% hmf))))
  · have hge112 : 112 ≤ tailBs.length := htlen ▸ (bv64_ult_const (by decide)).2 hc
    let b1 := tailBs ++ [0x80] ++ List.replicate (127 - tailBs.length) 0
    have hb1_len : b1.length = 128 := by simp [b1]; omega
    refine wp_compressW_call hCompW st (wk + 128) kptr wk s b1 (bytes tail tailBs ⋆ R) hb1_len
      (by dsimp only [b1]; exact fperm% hst80.2) fun m3 hm3 => ?_
    rw [finalizeTail_bytes_long tailBs hlt128] at hm3
    refine wp_zeroU64K (wk + 128) 14#64 _ b1 m3 (R := array64 st (sha512Compress s
        (packPaddedBlock tailBs 128)).toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆
        (bytes tail tailBs ⋆ R)) (by rw [hb1_len]; decide) (by rw [hb1_len]; decide)
      (fperm% hm3) fun m4 hm4 => ?_
    rw [show 8 * (14#64 : BitVec 64).toNat = 112 by decide] at hm4
    have hst_len2 := store_u64_be_112_120 (buf := wk + 128) (pfx := List.replicate 112 0)
      (sfx := b1.drop 112) List.length_replicate (by simp [hb1_len]) (hi := hi) (lo := lo) hm4
    let b2 := List.replicate 112 (0 : UInt8) ++ u64ToBytesBE hi ++ u64ToBytesBE lo
    have hfinL : sha512FinalizeTail s tailBs totalBytes.toNat =
        sha512Compress (sha512Compress s (packPaddedBlock tailBs 128)) (Block512.ofBytesBE b2) := by
      rw [show sha512FinalizeTail s tailBs totalBytes.toNat =
          sha512Compress (sha512Compress s (packPaddedBlock tailBs 128)) (lenOnlyBlock hi lo) by
        dsimp only [sha512FinalizeTail, hi, lo]; rw [ite_eq_right (Nat.not_lt.mpr hge112)],
        lenOnlyBlock_ofBytesBE hi lo]
    exact wp_st hst_len2.1 (wp_st hst_len2.2.1 (wp_fin_compress_merge hCompW (st := st)
      (kptr := kptr) (wk := wk) (s := sha512Compress s (packPaddedBlock tailBs 128))
      (s' := sha512FinalizeTail s tailBs totalBytes.toNat) (b := b2) (R := bytes tail tailBs ⋆ R)
      (by simp [b2, u64ToBytesBE_length]) hfinL
      (by dsimp only [b2]; exact fperm% hst_len2.2.2) (fun mf hmf => hQ mf (fperm% hmf))))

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
    have hcur_len :
        (((s.toList.take 6).take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)).length = 48 := by
      rw [List.length_append, flatMap_u64ToBytesBE_length, List.length_take, List.length_take,
        List.length_drop, hsl, ho_len]; omega
    rw [shl_three, Spec.bv64_toNat_ofNat_lt hlt264]
    refine wp_ld (load_array64_step st _ s.toList i rfl (by omega)
      (R := bytes out _ ⋆ R) (fperm% hml)) ?_
    fsteps_straight
    have hst := store_bytes_u64_be (base := out) (off := 8 * i) (s.toList[i]'(by omega)) (bs :=
      ((s.toList.take 6).take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)) (R := array64 st
      s.toList ⋆ R) (by rw [hcur_len]; omega) (by rw [hcur_len]; decide) (fperm% hml)
    rw [list_storeBe48_step outBs s i hlt] at hst
    refine wp_st hst.1 ?_; fsteps_straight; rw [bv64_add1_eq hlt264]
    exact ih (i + 1) _ (by omega) ⟨by omega, fperm% hst.2⟩
  · fsteps_straight; have heq : i = 6 := by
      have := hult.2 hc; rw [show (6 : BitVec 64).toNat = 6 from rfl] at this; omega
    subst heq; rw [List.take_of_length_le (by simp [hsl]), List.drop_of_length_le (by omega),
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
  rw [List.set_append_right _ _ (by omega), hrep, Nat.sub_self, List.drop_eq_getElem_cons hi,
    List.set_cons_zero, List.replicate_succ', List.append_assoc]; rfl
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
  · have hpos : 0 < len.toNat := by
      have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    obtain ⟨bs0, hbs0Len, hm0⟩ := sep_region_to_bytes (a := buf) (n := len.toNat) (R := R) hm
    refine wp_jnz_var (fun heq => absurd (beq_iff_eq.mp heq) h0) (fun _ => ?_)
    refine wp_loop_break_group (fun () mEnd => (bytes buf (List.replicate len.toNat 0) ⋆ R) mEnd)
      (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧ iv = BitVec.ofNat
        64 i ∧ (bytes buf (List.replicate i 0 ++ bs0.drop i) ⋆ R) mL) (fun _ () mEnd hEnd => by
          dsimp only [Blocks.get_here]; fsteps_straight; exact hQ mEnd hEnd) ?_
      (fun _ L _ hL => by fsteps_straight; exact hL len.toNat (0#64, ()) m ⟨0, hpos, by omega, rfl,
        by simpa using hm0⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩
    dsimp only [Blocks.get_here]; fsteps_straight
    have hcurLen : (List.replicate i (0 : UInt8) ++ bs0.drop i).length = len.toNat := by
      simp [hbs0Len]; omega
    obtain ⟨hok, hmNext⟩ := store_bytes_u8 (i := i) 0#8 (by rw [hcurLen]; exact hilt)
      (by rw [hcurLen]; exact hlenFit) hmL
    rw [show (⟨0#8⟩ : UInt8) = (0 : UInt8) from rfl, rep0_set_step bs0 i (by omega)] at hmNext
    have hlt264 : i < 2 ^ 64 := Nat.lt_trans hilt len.isLt
    refine wp_st_imm hok ?_; fsteps_straight
    rw [bv64_add1_eq hlt264, show (BitVec.ofNat 64 (i + 1)).ult len = decide (i + 1 < len.toNat) by
      rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]]
    refine wp_jnz_var (fun hlt => ?_) (fun hge => ?_)
    · fsteps_straight
      exact hL (len.toNat - (i + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, hmNext⟩
    · fsteps_straight; have heq : i + 1 = len.toNat := by have := of_decide_eq_false hge; omega
      rw [heq, List.drop_of_length_le (by omega), List.append_nil] at hmNext; exact hB () _ hmNext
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
  · have hpos : 0 < len.toNat := by
      have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    obtain ⟨dbs0, hdbs0Len, hm0⟩ :=
      sep_region_to_bytes (a := dst) (n := len.toNat) (R := bytes src sbs ⋆ R) (fperm% hm)
    refine wp_jnz_var (fun heq => absurd (beq_iff_eq.mp heq) h0) (fun _ => ?_)
    refine wp_loop_break_group (fun () mEnd => (bytes dst (sbs.take len.toNat) ⋆ bytes src sbs ⋆ R)
        mEnd) (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧ iv =
        BitVec.ofNat 64 i ∧ (bytes dst (sbs.take i ++ dbs0.drop i) ⋆ bytes src sbs ⋆ R) mL) (fun _
        () mEnd hEnd => by dsimp only [Blocks.get_here]; fsteps_straight; exact hQ mEnd hEnd) ?_
      (fun _ L _ hL => by
        fsteps_straight
        exact hL len.toNat (0#64, ()) m ⟨0, hpos, by omega, rfl, by
          simpa using (fperm% hm0 : (bytes dst dbs0 ⋆ bytes src sbs ⋆ R) m)⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩
    dsimp only [Blocks.get_here]; fsteps_straight; have his : i < sbs.length := by omega
    have hmSrc : (bytes src sbs ⋆ (bytes dst (sbs.take i ++ dbs0.drop i) ⋆ R)) mL := fperm% hmL
    refine wp_ld (loadVal_bytes_u8 his hsFit hmSrc) ?_; fsteps_straight
    have hcurLen : (sbs.take i ++ dbs0.drop i).length = len.toNat := by
      rw [List.length_append, List.length_take_of_le (Nat.le_of_lt his), List.length_drop,
        hdbs0Len]; omega
    obtain ⟨hok, hmNext⟩ := store_bytes_u8 (base := dst)
      (bs := sbs.take i ++ dbs0.drop i) (i := i) sbs[i].toBitVec (R := bytes src sbs ⋆ R)
      (by rw [hcurLen]; exact hilt) (by rw [hcurLen]; exact hlenFit) (fperm% hmL)
    rw [show (⟨sbs[i].toBitVec⟩ : UInt8) = sbs[i] from rfl,
      list_copy_prefix_step dbs0 sbs i his (by omega)] at hmNext
    have hlt264 : i < 2 ^ 64 := Nat.lt_trans hilt len.isLt
    refine wp_st hok ?_; fsteps_straight
    rw [bv64_add1_eq hlt264, show (BitVec.ofNat 64 (i + 1)).ult len = decide (i + 1 < len.toNat) by
      rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]]
    refine wp_jnz_var (fun hlt => ?_) (fun hge => ?_)
    · fsteps_straight
      exact hL (len.toNat - (i + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, fperm% hmNext⟩
    · fsteps_straight; have heq : i + 1 = len.toNat := by have := of_decide_eq_false hge; omega
      rw [heq, List.drop_of_length_le (by omega), List.append_nil] at hmNext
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
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi (by decide)
  have hult := bv64_ult_iff (c := (16 : BitVec 64)) hlt264
  refine wp_jnz_var (fun hc => ?_) (fun hc => ?_)
  · fsteps_straight; have hlt : i < 16 := (show (16 : BitVec 64).toNat = 16 from rfl) ▸ hult.1 hc
    have hcur_len : ((sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)).length = 128 := by
      simp [List.length_take, List.length_drop, hs, hd]; omega
    rcases store_bytes_u64_xorPad (dst := dst) (src := src)
        (dbs := (sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)) (sbs := sbs)
        (off := 8 * i) pad (R := R) (by rw [hcur_len]; omega) (by rw [hs]; omega)
        (by rw [hcur_len]; decide) (by rw [hs]; decide) hml with ⟨v, hld, hok, hml'⟩
    rw [list_xorPad_prefix_step dbs sbs pad i hs hlt] at hml'
    rw [shl_three, Spec.bv64_toNat_ofNat_lt hlt264]
    refine wp_ld hld ?_; fsteps_straight; refine wp_st hok ?_; fsteps_straight
    rw [bv64_add1_eq hlt264]; exact ih (i + 1) _ (by omega) ⟨by omega, hml'⟩
  · fsteps_straight; obtain rfl : i = 16 := by
      have := hult.2 hc; rw [show (16 : BitVec 64).toNat = 16 from rfl] at this; omega
    rw [show (sbs.take 128).map (· ^^^ pad) ++ dbs.drop 128 = xorPad sbs pad by
      rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
      rfl] at hml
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
