/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.Spec
public import LeanQbe.T.Examples.Crypto.Sha512.SpecExt
public import LeanQbe.T.Examples.Crypto.Sha512.Program
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# Functional Separation-Logic WP Proofs for SHA-512 & HMAC (`Sha512.ProofsWp`)
Proves (`≤ std3`, `0` sorry, `0` warnings): pure bit/schedule/padding eq and `Func.wp` contracts
for `sha512_init_k` .. `hkdf_extract_sha512`. Re-exported publicly by `Sha512.Proofs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512

open LeanQbe.T
open LeanQbe.T.Examples.Crypto.Sha512.Spec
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
private theorem n_mod16_ne {i k : Nat} (hk : k < 15) : i % 16 ≠ (i + 1 + k) % 16 := by
  intro h; rw [Nat.add_assoc, Nat.add_comm 1 k, Nat.add_mod] at h
  have hr : i % 16 < 16 := Nat.mod_lt i (d_true rfl)
  have hd : k + 1 < 16 := Nat.succ_lt_succ hk
  rw [Nat.mod_eq_of_lt hd] at h
  by_cases h16 : i % 16 + (k + 1) < 16
  · rw [Nat.mod_eq_of_lt h16] at h
    exact Nat.not_lt.mpr (Nat.le_of_eq h.symm) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k))
  · have hge := Nat.le_of_not_lt h16
    have hlt16 : i % 16 + (k + 1) - 16 < 16 :=
      Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add hr hd)
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt16] at h
    have hlt : i % 16 + (k + 1) - 16 < i % 16 :=
      Nat.sub_lt_left_of_lt_add hge (Nat.add_comm 16 _ ▸ Nat.add_lt_add_left hd _)
    exact Nat.ne_of_gt hlt h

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

/-! ## 1. Pure BitVec, Endianness, Rolling Schedule, & Padding Equivalence -/

private theorem k512Imm_eq_fin : ∀ i : Fin 80, k512Imm i.1 = k512 i.1 := by decide

/-- Pattern-matched `k512Imm t` equals `Spec.k512 t` for all `t < 80`. -/
public theorem k512Imm_eq {t : Nat} (ht : t < 80) : k512Imm t = k512 t := k512Imm_eq_fin ⟨t, ht⟩

private theorem getLsbD_bswapBits_go (x : BitVec 64) :
    ∀ n i, i < 8 * n → n ≤ 8 →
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
      simp only [h8, ↓reduceIte]; rw [ih, hdiv, hmod, Nat.add_sub_cancel, Nat.sub_add_eq,
        Nat.sub_right_comm]
theorem getLsbD_bswapBits64 (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (bswapBits x).getLsbD i = x.getLsbD (8 * (7 - i / 8) + i % 8) := by
  rw [bswapBits]
  simpa [BitVec.getLsbD_setWidth, hi] using getLsbD_bswapBits_go x 8 i hi (Nat.le_refl 8)
public theorem bv64_ule_maxMsg (x : BitVec 64) :
    ((BitVec.ofNat 64 maxMsgBytes).ule x = true → ¬ x.toNat < maxMsgBytes) ∧
      ((BitVec.ofNat 64 maxMsgBytes).ule x = false → x.toNat < maxMsgBytes) := by
  have hm : (BitVec.ofNat 64 maxMsgBytes).toNat = maxMsgBytes := by decide
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> dsimp only [BitVec.ule] at h <;> rw [hm] at h
  · exact Nat.not_lt.mpr (of_decide_eq_true h)
  · exact Nat.lt_of_not_le (of_decide_eq_false h)

theorem bswapBits_packLE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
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

theorem storeLE_bswapBits_eq_u64ToBytesBE (v : BitVec 64) :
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
theorem repByteWord64_ipad : repByteWord64 0x36 = ipadWord64 := by decide
theorem repByteWord64_opad : repByteWord64 0x5c = opadWord64 := by decide
private theorem toBytes1_bv8 (x : BitVec 8) : Int.toBytes 1 x.toInt = [⟨x⟩] := by revert x; decide
public theorem loadVal_bytes_u8 {base : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : loadVal m i8 (base + BitVec.ofNat 64 i) = some bs[i].toBitVec :=
  by simpa using loadu8_At hi hlen hm
public theorem store_bytes_u8 {base : BitVec 64} {bs : List UInt8} {i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
      (bytes base (bs.set i ⟨v⟩) ⋆ R) (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  have hcat : bs = bs.take i ++ ([bs[i]] ++ bs.drop (i + 1)) := by
    conv => lhs; rw [← List.take_append_drop i bs, List.drop_eq_getElem_cons hi,
      ← List.singleton_append]
  have htake : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hdrop : (bs.drop (i + 1)).length = bs.length - (i + 1) := List.length_drop
  have hfit1 : (bs.take i).length + (1 + (bs.drop (i + 1)).length) ≤ 2 ^ 64 := by
    rw [htake, hdrop, ← Nat.add_assoc, Nat.add_sub_of_le (Nat.succ_le_of_lt hi)]; exact hlen
  have hfit2 : 1 + (bs.drop (i + 1)).length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_add_left _ _) hfit1
  unfold bytes at hm ⊢; have hm1 := hm; conv at hm1 => arg 1; rw [hcat]
  rw [Mem.At_append_sep _ _ base (by simpa only [List.length_append, List.length_singleton]
      using hfit1),
    Mem.At_append_sep _ _ _ (by simpa only [List.length_singleton] using hfit2), htake] at hm1
  have hm_focus : (Eq ([bs[i]].At (base + BitVec.ofNat 64 i)) ⋆ (Eq ((bs.take i).At base) ⋆
      Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + BitVec.ofNat 64 1)) ⋆ R)) m :=
    fperm% hm1
  refine ⟨⟨_, Mem.loadInt_sep [bs[i]] _ 1 _ m hm_focus rfl (d_true rfl)⟩, ?_⟩
  have hst := Mem.storeInt_sep (base + BitVec.ofNat 64 i) 1 [bs[i]] _ m ⟨hm_focus, rfl⟩
    ((toBits i8 v).setWidth 8).toInt
  rw [show (toBits i8 v).setWidth 8 = v from rfl, toBytes1_bv8 v] at hst
  change (Eq ((bs.set i ⟨v⟩).At base) ⋆ R) (storeMem m i8 (base + BitVec.ofNat 64 i) v)
  have hset : bs.set i ⟨v⟩ = bs.take i ++ ([⟨v⟩] ++ bs.drop (i + 1)) := by
    apply List.ext_getElem?; intro k; by_cases hlt : k < i
    · simp [List.getElem?_set_ne (Nat.ne_of_gt hlt),
        List.getElem?_append_left (htake.symm ▸ hlt), List.getElem?_take_of_lt hlt]
    · by_cases heq : k = i
      · subst heq; simp [List.getElem?_set_self hi, htake]
      · have hgt : i < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have hsub : k - i = (k - i - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt hgt)).symm
        rw [List.getElem?_set_ne (Nat.ne_of_lt hgt),
          List.getElem?_append_right (htake.symm ▸ Nat.le_of_lt hgt), htake, hsub]
        change bs[k]? = (⟨v⟩ :: bs.drop (i + 1))[(k - i - 1) + 1]?
        rw [List.getElem?_cons_succ, List.getElem?_drop,
          show i + 1 + (k - i - 1) = k by
            rw [Nat.add_assoc, Nat.add_comm 1, ← hsub, Nat.add_sub_of_le (Nat.le_of_lt hgt)]]
  rw [hset, Mem.At_append_sep _ _ base (by simpa only [List.length_append, List.length_singleton]
      using hfit1),
    Mem.At_append_sep _ _ _ (by simpa only [List.length_singleton] using hfit2), htake,
    show storeMem m i8 (base + BitVec.ofNat 64 i) v =
      m.storeInt (base + BitVec.ofNat 64 i) 1 v.toInt from rfl]
  exact fperm% hst
theorem loadVal_bytes_u64_readU64BE {base : BitVec 64} {bs : List UInt8} {off : Nat}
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
    (hm : (bytes dst dbs ⋆ bytes src sbs ⋆ R) m) :
    ∃ v : BitVec 64, loadVal m i64 (src + BitVec.ofNat 64 off) = some v ∧ storeOk m i64 (dst +
      BitVec.ofNat 64 off) ∧ (bytes dst (dbs.take off ++ ((sbs.drop off).take 8).map (· ^^^ pad) ++
      dbs.drop (off + 8)) ⋆ bytes src sbs ⋆ R) (storeMem m i64 (dst + BitVec.ofNat 64 off) (v ^^^
      repByteWord64 pad)) := by
  have hms : (bytes src sbs ⋆ (bytes dst dbs ⋆ R)) m := fperm% hm
  have h0 : off < sbs.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (d_true rfl)) hs
  let b := fun k (hk : decide (k < 8) = true) => sbs[off + k]'(n_add_lt hs hk)
  let w : BitVec 64 := BitVec.ofNat 64 (sbs[off]'h0).toNat |||
    BitVec.ofNat 64 (b 1 rfl).toNat <<< 8 ||| BitVec.ofNat 64 (b 2 rfl).toNat <<< 16 |||
    BitVec.ofNat 64 (b 3 rfl).toNat <<< 24 ||| BitVec.ofNat 64 (b 4 rfl).toNat <<< 32 |||
    BitVec.ofNat 64 (b 5 rfl).toNat <<< 40 ||| BitVec.ofNat 64 (b 6 rfl).toNat <<< 48 |||
    BitVec.ofNat 64 (b 7 rfl).toNat <<< 56
  have hld : loadVal m i64 (src + BitVec.ofNat 64 off) = some w := loadVal_bytes_u64 hs hslen hms
  have hst := store_bytes_u64 (off := off) (w ^^^ repByteWord64 pad) hd hdlen
    (fperm% hm : (bytes dst dbs ⋆ (bytes src sbs ⋆ R)) m)
  rw [storeLE_xor_repByte] at hst
  have hslice : ((sbs.drop off).take 8).map (· ^^^ pad) = [sbs[off]'h0 ^^^ pad, b 1 rfl ^^^ pad,
      b 2 rfl ^^^ pad, b 3 rfl ^^^ pad, b 4 rfl ^^^ pad, b 5 rfl ^^^ pad, b 6 rfl ^^^ pad,
      b 7 rfl ^^^ pad] := by
    have hdt : (sbs.drop off).take 8 =
        [sbs[off]'h0, b 1 rfl, b 2 rfl, b 3 rfl, b 4 rfl, b 5 rfl, b 6 rfl, b 7 rfl] := by
      apply List.ext_getElem (by
        rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hs)]; rfl)
      intro k hk1 _; have hk8 : k < 8 := Nat.lt_of_lt_of_le hk1 (List.length_take_le _ _)
      rw [List.getElem_take, List.getElem_drop]
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | n
      all_goals first | rfl | exact absurd hk8 (Nat.not_lt.mpr (Nat.le_add_left 8 n))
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
  have h1 : (bs.take off).length = off := List.length_take_of_le hoff
  have hlen' : (bs.take off).length + (bs.drop off).length ≤ 2 ^ 64 := by
    rw [h1, List.length_drop, Nat.add_sub_of_le hoff]; exact hlen
  conv => lhs; rw [← List.take_append_drop off bs]
  rw [bytes_append_sep a _ _ hlen', h1]
public theorem sep_bytes_to_region {a : BitVec 64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hn : bs.length = n) (hm : (bytes a bs ⋆ R) m) : (region a n ⋆ R) m :=
  let ⟨m1, m2, hu, hd, hb, hR⟩ := sep_iff.mp hm
  sep_iff.mpr ⟨m1, m2, hu, hd, ⟨bs, hn, hb.symm⟩, hR⟩
public theorem sep_region_to_bytes {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes a bs ⋆ R) m :=
  let ⟨m1, m2, hu, hd, ⟨bs, hn, hb⟩, hR⟩ := sep_iff.mp hm
  ⟨bs, hn, sep_iff.mpr ⟨m1, m2, hu, hd, hb.symm, hR⟩⟩
public theorem sep_array64_to_region {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : xs.length = n) (hle : 8 * n ≤ 2 ^ 64) (hm : (array64 a xs
    ⋆ R) m) : (region a (8 * n) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ha, hR⟩ := sep_iff.mp hm
  have hreg := array64_to_region (by rw [hn]; exact hle) ha; rw [hn] at hreg
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hreg, hR⟩
public theorem sep_region_to_array64 {a : BitVec 64} {k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : 8 * k ≤ 2 ^ 64) (hm : (region a (8 * k) ⋆ R) m) : ∃ xs, xs.length = k ∧ (array64 a xs ⋆
    R) m := by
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
@[expose] public def k512Words : List (BitVec 64) := List.ofFn (fun i : Fin 80 => k512 i.1)
public theorem k512Words_length : k512Words.length = 80 := List.length_ofFn
public theorem k512Words_getElem {t : Nat} (ht : t < 80) :
    k512Words[t]'(by rw [k512Words_length]; exact ht) = k512 t := by
  simp only [k512Words, List.getElem_ofFn]
public theorem array64_eq_bytesOf_At (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytesOf (t := i64) ws) := by
  rw [array64_eq_array]; funext m; apply propext
  exact ⟨fun hm => (array_eq_bytesOf (t := i64) p ws h hm).symm,
    fun hm => hm ▸ array_bytes (t := i64) p ws h⟩
public theorem region_split_two {a : BitVec 64} {n₁ n₂ n : Nat} (hsum : n₁ + n₂ = n)
    (hfit : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a n ⋆ R) m) :
    (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ R) m := by
  rw [← hsum, region_split (hsum ▸ hfit)] at hm; exact hm
public theorem region_merge_two {a : BitVec 64} {n₁ n₂ n : Nat} (hsum : n₁ + n₂ = n)
    (hfit : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ R) m) : (region a n ⋆ R) m := by
  rw [← hsum, region_split (hsum ▸ hfit)]; exact hm
theorem wp_sha512Round1K {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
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

theorem wp_initKRangeK {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {R : Mem 64 → Prop}
    (kptr : BitVec 64) (cont : Expr Val Cont rs) :
    ∀ (n t : Nat) (ks : List (BitVec 64)) (m : Mem 64),
      t + n ≤ 80 → (hlen : ks.length = 80) → (array64 kptr ks ⋆ R) m →
      (∀ (ks' : List (BitVec 64)) (m' : Mem 64), (hlen' : ks'.length = 80) →
        (∀ j (hj : j < 80),
          ks'[j]'(hlen' ▸ hj) = if t ≤ j ∧ j < t + n then k512 j else ks[j]'(hlen ▸ hj)) →
        (array64 kptr ks' ⋆ R) m' → wp Γ Q X cont m') →
      wp Γ Q X (initKRangeK kptr n t cont) m
  | 0, t, ks, m, _, hlen, hm, hk =>
    hk ks m hlen (fun j _ => by
      simp only [show ¬ (t ≤ j ∧ j < t + 0) from fun ⟨h1, h2⟩ =>
        Nat.not_lt.mpr h1 (Nat.add_zero t ▸ h2), ↓reduceIte]) hm
  | n + 1, t, ks, m, hle, hlen, hm, hk => by
    dsimp only [initKRangeK]; fsteps_straight
    have ht80 : t < 80 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)) hle
    have ht1n : t + 1 + n = t + (n + 1) := by rw [Nat.add_right_comm, Nat.add_assoc]
    have hle' : t + 1 + n ≤ 80 := ht1n.symm ▸ hle
    refine wp_store_array64 rfl (hlen.symm ▸ ht80) hm fun m' hm' => wp_initKRangeK kptr cont n
      (t + 1) (ks.set t (k512Imm t)) m' hle' (by simp [hlen]) hm' fun ks' m'' hlen' hupd hm'' =>
        hk ks' m'' hlen' (fun j hj => by
          rw [hupd j hj]; by_cases h1 : t + 1 ≤ j ∧ j < t + 1 + n
          · have h2 : t ≤ j ∧ j < t + (n + 1) := ⟨Nat.le_of_succ_le h1.1, ht1n ▸ h1.2⟩
            simp [h1, h2]
          · by_cases heq : j = t
            · subst heq
              simp only [show ¬ (j + 1 ≤ j ∧ j < j + 1 + n) from fun h =>
                  Nat.not_le.mpr (Nat.lt_succ_self j) h.1, ↓reduceIte,
                show j ≤ j ∧ j < j + (n + 1) from ⟨Nat.le_refl j,
                  Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)⟩, List.getElem_set_self]
              exact k512Imm_eq ht80
            · have hno : ¬ (t ≤ j ∧ j < t + (n + 1)) := fun ⟨hlo, hhi⟩ =>
                h1 ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hlo (Ne.symm heq)), ht1n.symm ▸ hhi⟩
              simp [h1, hno, List.getElem_set_ne (Ne.symm heq)]) hm''
theorem wp_zeroU64K {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {R : Mem 64 → Prop}
    (dst count : BitVec 64) (cont : Expr Val Cont rs) (bs : List UInt8) (m : Mem 64)
    (hbs : 8 * count.toNat ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes dst bs ⋆ R) m)
    (hk : ∀ m', (bytes dst (List.replicate (8 * count.toNat) 0 ++ bs.drop (8 * count.toNat)) ⋆ R)
      m' → wp Γ Q X cont m') : wp Γ Q X (zeroU64K dst count cont) m := by
  dsimp only [zeroU64K]
  refine wp_join0 (fun ml => (bytes dst (List.replicate (8 * count.toNat) 0 ++
      bs.drop (8 * count.toNat)) ⋆ R) ml) (fun _ ml hml => hk ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => count.toNat - i)
    (fun i ml => i ≤ count.toNat ∧ (bytes dst (List.replicate (8 * i) 0 ++ bs.drop (8 * i)) ⋆ R)
      ml) (fun J hJ => by fsteps_straight; exact hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi count.isLt
  have hult := bv64_ult_iff (c := count) hlt264
  refine ⟨fun hc => ?_, fun hc => by
    fsteps_straight; obtain rfl : i = count.toNat := Nat.le_antisymm hi (hult.2 hc)
    exact hB ml hml⟩
  fsteps_straight; have hlt : i < count.toNat := hult.1 hc
  have h8i : 8 * i ≤ bs.length := Nat.le_trans (Nat.mul_le_mul_left 8 hi) hbs
  have hlen_cur : (List.replicate (8 * i) 0 ++ bs.drop (8 * i)).length = bs.length := by
    rw [List.length_append, List.length_replicate, List.length_drop, Nat.add_sub_of_le h8i]
  have hst := store_bytes_u64_zero (base := dst) (bs := List.replicate (8 * i) 0 ++ bs.drop (8 * i))
    (off := 8 * i) (hlen_cur.symm ▸ n_mul8_add_le hlt hbs) (hlen_cur.symm ▸ hlen) hml
  have hstep : (List.replicate (8 * i) 0 ++ bs.drop (8 * i)).take (8 * i) ++ List.replicate 8 0 ++
      (List.replicate (8 * i) 0 ++ bs.drop (8 * i)).drop (8 * i + 8) =
      List.replicate (8 * (i + 1)) 0 ++ bs.drop (8 * (i + 1)) := by
    rw [list_chunk8_replace _ _ _ _ List.length_replicate, ← replicate_add, List.drop_drop,
      Nat.mul_succ]
  rw [hstep] at hst; rw [shl_three, bv64_toNat_ofNat_lt hlt264]
  refine ⟨hst.1, ?_⟩; fsteps_straight; rw [bv64_add1_eq hlt264]
  exact ih (i + 1) _ (n_sub_lt hlt) ⟨Nat.succ_le_of_lt hlt, hst.2⟩
theorem wp_copyBytesK {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {R : Mem 64 → Prop}
    (dst src n : BitVec 64) (cont : Expr Val Cont rs) (dbs sbs : List UInt8) (m : Mem 64)
    (hd : n.toNat ≤ dbs.length) (hs : n.toNat ≤ sbs.length)
    (hdlen : dbs.length ≤ 2 ^ 64) (hslen : sbs.length ≤ 2 ^ 64)
    (hm : (bytes dst dbs ⋆ bytes src sbs ⋆ R) m)
    (hk : ∀ m', (bytes dst (sbs.take n.toNat ++ dbs.drop n.toNat) ⋆ bytes src sbs ⋆ R) m' →
      wp Γ Q X cont m') : wp Γ Q X (copyBytesK dst src n cont) m := by
  dsimp only [copyBytesK]
  refine wp_join0 (fun ml => (bytes dst (sbs.take n.toNat ++ dbs.drop n.toNat) ⋆
      bytes src sbs ⋆ R) ml) (fun _ ml hml => hk ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => n.toNat - i)
    (fun i ml => i ≤ n.toNat ∧ (bytes dst (sbs.take i ++ dbs.drop i) ⋆ bytes src sbs ⋆ R) ml)
    (fun J hJ => by fsteps_straight; exact hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi n.isLt
  have hult := bv64_ult_iff (c := n) hlt264
  refine ⟨fun hc => ?_, fun hc => by
    fsteps_straight; obtain rfl : i = n.toNat := Nat.le_antisymm hi (hult.2 hc)
    exact hB ml hml⟩
  fsteps_straight; have hlt : i < n.toNat := hult.1 hc
  have his : i < sbs.length := Nat.lt_of_lt_of_le hlt hs
  have hid : i < dbs.length := Nat.lt_of_lt_of_le hlt hd
  have hcur_len : (sbs.take i ++ dbs.drop i).length = dbs.length := by
    rw [List.length_append, List.length_take_of_le (Nat.le_of_lt his), List.length_drop,
      Nat.add_sub_of_le (Nat.le_of_lt hid)]
  refine ⟨sbs[i].toBitVec, loadVal_bytes_u8 (base := src) (bs := sbs) (R := bytes dst (sbs.take i
    ++ dbs.drop i) ⋆ R) his hslen (fperm% hml), ?_⟩
  fsteps_straight
  have hst := store_bytes_u8 (base := dst) (bs := sbs.take i ++ dbs.drop i) (i := i) sbs[i].toBitVec
    (R := bytes src sbs ⋆ R) (hcur_len.symm ▸ hid) (hcur_len.symm ▸ hdlen) (fperm% hml)
  rw [show (⟨sbs[i].toBitVec⟩ : UInt8) = sbs[i] from rfl,
    list_copy_prefix_step dbs sbs i his hid] at hst
  refine wp_st hst.1 ?_; fsteps_straight; rw [bv64_add1_eq hlt264]
  exact ih (i + 1) _ (n_sub_lt hlt) ⟨Nat.succ_le_of_lt hlt, fperm% hst.2⟩
theorem wp_xorPadBlockK {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {R : Mem 64 → Prop}
    (dst src : BitVec 64) (pad : UInt8) (cont : Expr Val Cont rs)
    (dbs sbs : List UInt8) (m : Mem 64) (hd : dbs.length = 128) (hs : sbs.length = 128)
    (hm : (bytes dst dbs ⋆ bytes src sbs ⋆ R) m)
    (hk : ∀ m', (bytes dst (xorPad sbs pad) ⋆ bytes src sbs ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (xorPadBlockK dst src (repByteWord64 pad) cont) m := by
  dsimp only [xorPadBlockK]
  refine wp_join0 (fun ml => (bytes dst (xorPad sbs pad) ⋆ bytes src sbs ⋆ R) ml)
    (fun _ ml hml => hk ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => 16 - i) (fun i ml => i ≤ 16 ∧
      (bytes dst ((sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)) ⋆ bytes src sbs ⋆ R) ml)
    (fun J hJ => by fsteps_straight; exact hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi (d_true rfl)
  have hult := bv64_ult_iff (c := (16 : BitVec 64)) hlt264
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · fsteps_straight; have hlt : i < 16 := (show (16 : BitVec 64).toNat = 16 from rfl) ▸ hult.1 hc
    have h8i : 8 * i ≤ 128 := Nat.mul_le_mul_left 8 hi
    have hcur_len : ((sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)).length = 128 := by
      rw [List.length_append, List.length_map, List.length_take_of_le (hs.symm ▸ h8i),
        List.length_drop, hd, Nat.add_sub_of_le h8i]
    have h8i8 : 8 * i + 8 ≤ 128 := n_mul8_add_le hlt (Nat.le_refl 128)
    rcases store_bytes_u64_xorPad (dst := dst) (src := src)
        (dbs := (sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)) (sbs := sbs) (off := 8 * i)
        pad (R := R) (hcur_len.symm ▸ h8i8) (hs.symm ▸ h8i8) (hcur_len.symm ▸ d_true rfl)
        (hs.symm ▸ d_true rfl) hml with ⟨v, hld, hok, hml'⟩
    rw [list_xorPad_prefix_step dbs sbs pad i hs hlt] at hml'
    rw [shl_three, bv64_toNat_ofNat_lt hlt264]
    refine ⟨v, hld, ?_⟩; fsteps_straight; refine ⟨hok, ?_⟩; fsteps_straight
    rw [bv64_add1_eq hlt264]; exact ih (i + 1) _ (n_sub_lt hlt) ⟨Nat.succ_le_of_lt hlt, hml'⟩
  · fsteps_straight
    have h16 : 16 ≤ i := (show (16 : BitVec 64).toNat = 16 from rfl) ▸ hult.2 hc
    obtain rfl : i = 16 := Nat.le_antisymm hi h16
    rw [show (sbs.take 128).map (· ^^^ pad) ++ dbs.drop 128 = xorPad sbs pad by
      rw [List.take_of_length_le (hs ▸ Nat.le_refl 128),
        List.drop_of_length_le (hd ▸ Nat.le_refl 128), List.append_nil]; rfl] at hml
    exact hB ml hml

/-! ## 4. Module Specs (`sha512_init_k` .. `sha512_store_be` & Core Functions) -/

private theorem store_array64 (base a : BitVec 64) (xs : List (BitVec 64)) (i : Nat)
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m) :
    storeOk m i64 a ∧ (array64 base (xs.set i v) ⋆ R) (storeMem m i64 a v) := by
  have h := wp_store_array64 (Γ := fun _ _ _ _ _ _ _ => False) (rs := [])
    (Q := fun _ m' => (array64 base (xs.set i v) ⋆ R) m') (X := fun _ _ _ _ => False)
    (v := .imm v) (a := .imm a) (k := .ret ()) ha hi hm (fun _ hm' => by simp [wp_ret]; exact hm')
  simpa [wp_store, wp_ret] using h

private theorem load_array64 (base a : BitVec 64) (xs : List (BitVec 64)) (i : Nat)
    {R : Mem 64 → Prop} {m : Mem 64} (ha : a = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m) : loadVal m i64 a = some xs[i] := by
  have h := wp_load_array64 (Γ := fun _ _ _ _ _ _ _ => False) (rs := [i64])
    (Q := fun r m' => r = (xs[i], ()) ∧ m' = m) (X := fun _ _ _ _ => False) (a := .imm a)
    (k := fun v => .ret (Arg.imm v, ())) ha hi hm (by simp [wp_ret])
  rw [wp_load] at h; obtain ⟨v, hld, hret⟩ := h
  simp only [wp_ret, vals, Arg.val_imm, Prod.mk.injEq, and_true] at hret; exact hret ▸ hld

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
      have s0 := store_array64 st st _ 0 v0 (by simp) (by simp) hm
      have s1 := store_array64 st (st + 8) _ 1 v1 rfl (by simp) s0.2
      have s2 := store_array64 st (st + 16) _ 2 v2 rfl (by simp) s1.2
      have s3 := store_array64 st (st + 24) _ 3 v3 rfl (by simp) s2.2
      have s4 := store_array64 st (st + 32) _ 4 v4 rfl (by simp) s3.2
      have s5 := store_array64 st (st + 40) _ 5 v5 rfl (by simp) s4.2
      have s6 := store_array64 st (st + 48) _ 6 v6 rfl (by simp) s5.2
      have s7 := store_array64 st (st + 56) _ 7 v7 rfl (by simp) s6.2
      exact ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, by simpa using s7.2⟩
@[expose] public def sha512InitKSpec : Spec [i64] [] := fun (kptr, ()) m Q _ =>
  ∃ R, (region kptr 640 ⋆ R) m ∧ ∀ m', (array64 kptr k512Words ⋆ R) m' → Q () m'
public theorem sha512InitK_wp (Γ : Env) : ∀ xs m Q X, sha512InitKSpec xs m Q X → Func.wp Γ
    sha512InitKFn.body xs m Q X := by
  rintro ⟨kptr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩; dsimp only [Func.wp, sha512InitKFn, Fn.body]
  obtain ⟨ks, hks_len, hm_arr⟩ := sep_region_to_array64 (R := R) (k := 80) (by decide) hm
  refine wp_initKRangeK (Γ := Γ) (rs := []) (Q := Q) (X := X) (R := R) kptr (.ret (rs := []) ())
    80 0 ks m (by decide) hks_len hm_arr fun ks' m' hlen' hupd hm' => ?_
  rw [wp_ret]; have hks_eq : ks' = k512Words := by
    apply List.ext_getElem (by rw [hlen', k512Words_length]); intro j hj _; rw [hlen'] at hj
    have hj_upd := hupd j hj; simp only [Nat.zero_le, Nat.zero_add, hj, and_self, ↓reduceIte]
      at hj_upd; rw [hj_upd, k512Words_getElem hj]
  exact hQ m' (hks_eq ▸ hm')
@[expose] public def sha512InitIvSpec : Spec [i64] [] := fun (st, ()) m Q _ =>
  ∃ R, (region st 64 ⋆ R) m ∧ ∀ m', (array64 st initState512.toList ⋆ R) m' → Q () m'
public theorem sha512InitIv_wp (Γ : Env) : ∀ xs m Q X, sha512InitIvSpec xs m Q X → Func.wp Γ
    sha512InitIvFn.body xs m Q X := by
  rintro ⟨st, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩; dsimp only [Func.wp, sha512InitIvFn]
  obtain ⟨xs, hxs_len, hm0⟩ := sep_region_to_array64 (k := 8) (by decide) hm
  have s := store8_array64 st xs initState512.h0 initState512.h1 initState512.h2 initState512.h3
    initState512.h4 initState512.h5 initState512.h6 initState512.h7 hxs_len hm0
  refine ⟨s.1, ?_⟩; fsteps_straight; refine ⟨s.2.1, ?_⟩; fsteps_straight
  refine ⟨s.2.2.1, ?_⟩; fsteps_straight; refine ⟨s.2.2.2.1, ?_⟩; fsteps_straight
  refine ⟨s.2.2.2.2.1, ?_⟩; fsteps_straight; refine ⟨s.2.2.2.2.2.1, ?_⟩; fsteps_straight
  refine ⟨s.2.2.2.2.2.2.1, ?_⟩; fsteps_straight; refine ⟨s.2.2.2.2.2.2.2.1, ?_⟩; fsteps_straight
  exact hQ _ (by simpa [State512.toList] using s.2.2.2.2.2.2.2.2)
@[expose] public def sha512StoreBeSpec : Spec [i64, i64] [] := fun (out, st, ()) m Q _ =>
  ∃ (s : State512) (R : Mem 64 → Prop), (region out 64 ⋆ array64 st s.toList ⋆ R) m ∧ ∀ m', (bytes
    out s.toBytesBE ⋆ array64 st s.toList ⋆ R) m' → Q () m'
public theorem sha512StoreBe_wp (Γ : Env) : ∀ xs m Q X, sha512StoreBeSpec xs m Q X → Func.wp Γ
    sha512StoreBeFn.body xs m Q X := by
  rintro ⟨out, st, ⟨⟩⟩ m Q X ⟨s, R, hm, hQ⟩
  obtain ⟨outBs, ho_len, hm0'⟩ := sep_region_to_bytes (R := array64 st s.toList ⋆ R) (fperm% hm)
  have hm0 : (bytes out outBs ⋆ array64 st s.toList ⋆ R) m := fperm% hm0'
  have hsl : s.toList.length = 8 := by cases s; rfl
  dsimp only [Func.wp, sha512StoreBeFn]
  refine wp_join0 (fun ml => (bytes out s.toBytesBE ⋆ array64 st s.toList ⋆ R) ml)
    (fun _ ml hml => hQ ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => 8 - i)
    (fun i ml => i ≤ 8 ∧ (bytes out ((s.toList.take i).flatMap u64ToBytesBE ++
      outBs.drop (8 * i)) ⋆ array64 st s.toList ⋆ R) ml)
    (fun J hJ => by fsteps_straight; exact hJ 0 m ⟨Nat.zero_le _, by simpa using hm0⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi (by decide)
  have hult := bv64_ult_iff (c := (8 : BitVec 64)) hlt264; refine ⟨fun hc => ?_, fun hc => ?_⟩
  · fsteps_straight; have hlt : i < 8 := (show (8 : BitVec 64).toNat = 8 from rfl) ▸ hult.1 hc
    have hcur_len : ((s.toList.take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)).length = 64 := by
      rw [List.length_append, flatMap_u64ToBytesBE_length, List.length_take_of_le (hsl.symm ▸ hi),
        List.length_drop, ho_len, Nat.add_sub_of_le (Nat.mul_le_mul_left 8 hi)]
    rw [shl_three, bv64_toNat_ofNat_lt hlt264]
    refine ⟨s.toList[i]'(hsl.symm ▸ hlt), load_array64 st _ s.toList i rfl (hsl.symm ▸ hlt)
      (R := bytes out _ ⋆ R) (fperm% hml), ?_⟩
    fsteps_straight
    have hst := store_bytes_u64_be (base := out) (off := 8 * i) (s.toList[i]'(hsl.symm ▸ hlt))
      (bs := (s.toList.take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i))
      (R := array64 st s.toList ⋆ R) (hcur_len.symm ▸ n_mul8_add_le hlt (Nat.le_refl 64))
      (hcur_len.symm ▸ d_true rfl) (fperm% hml)
    rw [show (List.take (8 * i) (List.flatMap u64ToBytesBE (List.take i s.toList) ++ List.drop
        (8 * i) outBs) ++ u64ToBytesBE s.toList[i] ++ List.drop (8 * i + 8) (List.flatMap
        u64ToBytesBE (List.take i s.toList) ++ List.drop (8 * i) outBs)) = List.flatMap
        u64ToBytesBE (List.take (i + 1) s.toList) ++ List.drop (8 * (i + 1)) outBs
      from list_storeBe_step outBs s i hlt] at hst
    refine wp_st hst.1 ?_; fsteps_straight; rw [bv64_add1_eq hlt264]
    exact ih (i + 1) _ (n_sub_lt hlt) ⟨Nat.succ_le_of_lt hlt, fperm% hst.2⟩
  · fsteps_straight
    have heq : i = 8 := Nat.le_antisymm hi ((show (8 : BitVec 64).toNat = 8 from rfl) ▸ hult.2 hc)
    subst heq; rw [List.take_of_length_le (hsl ▸ Nat.le_refl 8),
      List.drop_of_length_le (ho_len ▸ Nat.le_refl 64),
      List.append_nil, ← state512_toBytesBE_eq_flatMap] at hml; exact hB ml hml
private theorem bswapBits_bswapBits (x : BitVec 64) : bswapBits (bswapBits x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hr : i % 8 < 8 := Nat.mod_lt i (d_true rfl)
  have hb : 8 * (7 - i / 8) + i % 8 < 64 :=
    n_mul8_add_lt (m := 8) (Nat.lt_of_le_of_lt (Nat.sub_le 7 (i / 8)) (d_true rfl)) hr
  rw [getLsbD_bswapBits64 _ _ hi, getLsbD_bswapBits64 _ _ hb, n_mul8_add_div hr, n_mul8_add_mod hr,
    Nat.sub_sub_self (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hi)), Nat.div_add_mod]
/-- Specification for `sha512_compress_w(st, blk, kptr, wptr)`. -/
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
    (hwt : sha512Round (k512Words[i]'(k512Words_length.symm ▸ Nat.lt_of_lt_of_le hi hlim)) wt
      (rollingState s b i) = rollingState s b (i + 1)) (hlt : i + 1 < limit → Jloop
      (BitVec.ofNat 64 (i + 1), (rollingState s b (i + 1)).h0, (rollingState s b (i + 1)).h1,
      (rollingState s b (i + 1)).h2, (rollingState s b (i + 1)).h3, (rollingState s b (i + 1)).h4,
      (rollingState s b (i + 1)).h5, (rollingState s b (i + 1)).h6, (rollingState s b (i + 1)).h7,
      ()) mm)
    (hge : i + 1 = limit → Jdone ((rollingState s b limit).h0, (rollingState s b limit).h1,
      (rollingState s b limit).h2, (rollingState s b limit).h3, (rollingState s b limit).h4,
      (rollingState s b limit).h5, (rollingState s b limit).h6, (rollingState s b limit).h7, ())
      mm) :
    wp Γ Q X (sha512Round1K (rollingState s b i).h0 (rollingState s b i).h1
      (rollingState s b i).h2 (rollingState s b i).h3 (rollingState s b i).h4
      (rollingState s b i).h5 (rollingState s b i).h6 (rollingState s b i).h7
      (k512Words[i]'(k512Words_length.symm ▸ Nat.lt_of_lt_of_le hi hlim)) wt
        fun a' b' c' d' e' f' g' h' =>
        .let_ (op2 (.add i64) (.var (BitVec.ofNat 64 i)) (.imm 1)) fun (nx, _) =>
        .let_ (op2 (.cmp .ult i64 .bool rfl) (.var nx) (.imm c)) fun (more, _) =>
        .jnz (.var more) (.jump Jloop (.var nx, .var a', .var b', .var c', .var d',
            .var e', .var f', .var g', .var h', ()))
          (.jump Jdone (.var a', .var b', .var c', .var d',
            .var e', .var f', .var g', .var h', ()))) mm := by
  subst hc; refine wp_sha512Round1K _ _ _ _ _ _ _ _ _ _ _ ?_
  have hlim264 : limit < 2 ^ 64 := Nat.lt_of_le_of_lt hlim (d_true rfl)
  fsteps_straight; rw [hwt, bv64_add1_eq (Nat.lt_trans hi hlim264)]
  have hult := bv64_ult_iff (i := i + 1) (c := BitVec.ofNat 64 limit)
    (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) hlim264)
  rw [bv64_toNat_ofNat_lt hlim264] at hult
  exact ⟨fun h => by fsteps_straight; exact hlt (hult.1 h), fun h => by
    fsteps_straight; have heq : i + 1 = limit := Nat.le_antisymm (Nat.succ_le_of_lt hi) (hult.2 h)
    exact heq ▸ hge heq⟩

public theorem sha512CompressW_wp (Γ : Env) :
    ∀ xs m Q X, sha512CompressWSpec xs m Q X → Func.wp Γ sha512CompressWFn.body xs m Q X := by
  rintro ⟨st, blk, kptr, wptr, ⟨⟩⟩ m Q X ⟨s, bs, R, hbs, hm, hQ⟩
  let b := Block512.ofBytesBE bs; have hsl : s.toList.length = 8 := by cases s; rfl
  obtain ⟨ws0, hws0_len, hm_ws0⟩ := sep_region_to_array64 (d_true rfl) (fperm% hm :
    (region wptr (8 * 16) ⋆ (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ R)) m)
  have hm0 : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr ws0 ⋆
    R) m := fperm% hm_ws0
  have hm0_st : (array64 st s.toList ⋆ (bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr ws0 ⋆
    R)) m := fperm% hm0
  have hl k off (hk : k < 8) hoff :=
    load_array64 st (st + off) s.toList k hoff (hsl.symm ▸ hk) hm0_st
  dsimp only [Func.wp, sha512CompressWFn]
  refine ⟨s.h0, load_array64 st st s.toList 0 (by simp) (by simp [hsl]) hm0_st, ?_⟩
  fsteps_straight; refine ⟨s.h1, hl 1 8 (by decide) rfl, ?_⟩
  fsteps_straight; refine ⟨s.h2, hl 2 16 (by decide) rfl, ?_⟩
  fsteps_straight; refine ⟨s.h3, hl 3 24 (by decide) rfl, ?_⟩
  fsteps_straight; refine ⟨s.h4, hl 4 32 (by decide) rfl, ?_⟩
  fsteps_straight; refine ⟨s.h5, hl 5 40 (by decide) rfl, ?_⟩
  fsteps_straight; refine ⟨s.h6, hl 6 48 (by decide) rfl, ?_⟩
  fsteps_straight; refine ⟨s.h7, hl 7 56 (by decide) rfl, ?_⟩
  refine wp_join_group (fun (a, b0, c, d, e, f, g, h, ()) mm =>
      State512.mk a b0 c d e f g h = rollingState s b 16 ∧ ∃ wws, ∃ hwws : wws.length = 16,
        (∀ k (hk : k < 16), wws[k]'(hwws ▸ hk) = b.get k) ∧ (array64 st s.toList ⋆ bytes blk bs ⋆
          array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) mm) ?_ ?_
  · rintro M ⟨a, b0, c, d, e, f, g, h, ⟨⟩⟩ mm ⟨hm_st, wws0, hwws0, hget0, hmm⟩
    refine wp_join_group (fun (a, b0, c, d, e, f, g, h, ()) md =>
        State512.mk a b0 c d e f g h = rollingState s b 80 ∧ ∃ wws, wws.length = 16 ∧
          (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) md)
        ?_ ?_
    · rintro D ⟨da, db, dc, dd, de, df, dg, dh, ⟨⟩⟩ md ⟨hr_eq, wws, hwws, hmd⟩; fsteps_straight
      have hs := store8_array64 st s.toList (s.h0 + da) (s.h1 + db) (s.h2 + dc) (s.h3 + dd)
        (s.h4 + de) (s.h5 + df) (s.h6 + dg) (s.h7 + dh) hsl (R := bytes blk bs ⋆
          array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) (fperm% hmd)
      have hcomp : s.add ⟨da, db, dc, dd, de, df, dg, dh⟩ = sha512Compress s b := by
        rw [hr_eq.trans (rollingState_80 s b)]; exact sha512Compress_rolling_eq s b
      rw [show [s.h0 + da, s.h1 + db, s.h2 + dc, s.h3 + dd, s.h4 + de, s.h5 + df, s.h6 + dg,
          s.h7 + dh] = (s.add ⟨da, db, dc, dd, de, df, dg, dh⟩).toList from rfl, hcomp] at hs
      refine wp_st hs.1 ?_; fsteps_straight; refine wp_st hs.2.1 ?_; fsteps_straight
      refine wp_st hs.2.2.1 ?_; fsteps_straight; refine wp_st hs.2.2.2.1 ?_; fsteps_straight
      refine wp_st hs.2.2.2.2.1 ?_; fsteps_straight; refine wp_st hs.2.2.2.2.2.1 ?_; fsteps_straight
      refine wp_st hs.2.2.2.2.2.2.1 ?_; fsteps_straight; refine wp_st hs.2.2.2.2.2.2.2.1 ?_
      fsteps_straight; exact hQ wws hwws _ (fperm% hs.2.2.2.2.2.2.2.2)
    · intro D hD
      refine wp_while_state (fun i : Nat => let sr := rollingState s b i
          (BitVec.ofNat 64 i, sr.h0, sr.h1, sr.h2, sr.h3, sr.h4, sr.h5, sr.h6, sr.h7, ()))
        (fun i => 79 - i) (fun i ml => 16 ≤ i ∧ i < 80 ∧ ∃ ws, ∃ hlen : ws.length = 16,
          (∀ k (hk : k < 16), ws[(i + k) % 16]'(hlen.symm ▸ Nat.mod_lt _ (by decide : 0 < 16)) =
            (blockAt b (i - 16)).get k) ∧ (array64 st s.toList ⋆ bytes blk bs ⋆
              array64 kptr k512Words ⋆ array64 wptr ws ⋆ R) ml) ?_ ?_
      · intro J hJ; fsteps_straight; simpa [hm_st.symm] using hJ 16 mm ⟨Nat.le_refl 16, d_true rfl,
          wws0, hwws0, fun k hk => by
            simp only [Nat.add_mod_left, Nat.mod_eq_of_lt hk]; exact hget0 k hk, hmm⟩
      · intro J i ml ⟨hi16, hi80, ws, hws_len, hws_get, hml⟩ ih; fsteps_straight
        have hlt264 : i < 2 ^ 64 := Nat.lt_trans hi80 (by decide)
        have hml_w : (array64 wptr ws ⋆ (array64 st s.toList ⋆ bytes blk bs ⋆
            array64 kptr k512Words ⋆ R)) ml := fperm% hml
        have ha0 : wptr + BitVec.ofNat 64 (8 * (BitVec.ofNat 64 i &&& (15 : BitVec 64)).toNat) =
            wptr + BitVec.ofNat 64 (8 * (i % 16)) := by rw [bv64_and15_mod i hlt264]
        have hmod16 : ∀ k, k % 16 < 16 := fun k => Nat.mod_lt k (by decide)
        have hwld idx (hidx : idx < 16) {a : BitVec 64}
            (ha : a = wptr + BitVec.ofNat 64 (8 * idx)) :=
          load_array64 wptr a ws idx ha (by rw [hws_len]; exact hidx) hml_w
        let curBlk := blockAt b (i - 16); let wnew := schedNext curBlk
        let w1 := ws[(i + 1) % 16]'(by rw [hws_len]; exact hmod16 _)
        let w14 := ws[(i + 14) % 16]'(by rw [hws_len]; exact hmod16 _)
        have h0' := hws_get 0 (by decide); rw [Nat.add_zero] at h0'
        have hwnext_val : ((ws[i % 16]'(by rw [hws_len]; exact hmod16 _) +
            (w1.rotateRight 1 ^^^ w1.rotateRight 8 ^^^ (w1 >>> 7))) +
            ws[(i + 9) % 16]'(by rw [hws_len]; exact hmod16 _)) +
            (w14.rotateRight 19 ^^^ w14.rotateRight 61 ^^^ (w14 >>> 6)) = wnew := by
          dsimp only [w1, w14]
          rw [h0', hws_get 1 (by decide), hws_get 9 (by decide), hws_get 14 (by decide)]
          exact schedNext_eq curBlk
        have hst_w := store_array64 wptr (wptr + BitVec.ofNat 64 (8 * (i % 16))) ws (i % 16) wnew
          rfl (by rw [hws_len]; exact hmod16 _) hml_w
        have hm_k2 : (array64 kptr k512Words ⋆ (array64 wptr (ws.set (i % 16) wnew) ⋆
            (array64 st s.toList ⋆ bytes blk bs ⋆ R)))
            (storeMem ml i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))) wnew) :=
          fperm% hst_w.2
        have hadd264 : ∀ c, decide (80 + c < 2 ^ 64) = true → i + c < 2 ^ 64 := fun c hc =>
          Nat.lt_trans (Nat.add_lt_add_right hi80 c) (d_true hc)
        rw [shl_three, ha0]; refine ⟨_, hwld (i % 16) (hmod16 _) rfl, ?_⟩
        fsteps_straight; rw [shl_three]
        refine ⟨_, hwld ((i + 1) % 16) (hmod16 _) (bv64_ring_addr wptr (i := i) (k := 1)
          (hadd264 1 rfl)), ?_⟩
        fsteps_straight; rw [shl_three]
        refine ⟨_, hwld ((i + 9) % 16) (hmod16 _) (bv64_ring_addr wptr (i := i) (k := 9)
          (hadd264 9 rfl)), ?_⟩
        fsteps_straight; rw [shl_three]
        refine ⟨_, hwld ((i + 14) % 16) (hmod16 _) (bv64_ring_addr wptr (i := i) (k := 14)
          (hadd264 14 rfl)), ?_⟩
        fsteps_straight; rw [hwnext_val]
        refine ⟨hst_w.1, ?_⟩; fsteps_straight; rw [shl_three, bv64_toNat_ofNat_lt hlt264]
        refine ⟨_, load_array64 kptr (kptr + BitVec.ofNat 64 (8 * i)) k512Words i rfl
          (k512Words_length.symm ▸ hi80) hm_k2, ?_⟩
        have hm_next : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆
            array64 wptr (ws.set (i % 16) wnew) ⋆ R)
            (storeMem ml i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))) wnew) :=
          fperm% hm_k2
        have hws_next : ∀ k (hk : k < 16), (ws.set (i % 16) wnew)[(i + 1 + k) % 16]'(by
            rw [List.length_set, hws_len]; exact hmod16 _) = (blockAt b (i + 1 - 16)).get k := by
          intro k hk; rw [Nat.sub_add_comm hi16, blockAt_succ]
          by_cases hk15 : k < 15
          · rw [List.getElem_set_ne (n_mod16_ne hk15), schedStep_get_lt15 curBlk hk15]
            simpa only [Nat.add_assoc, Nat.add_comm 1 k] using
              hws_get (k + 1) (Nat.succ_lt_succ hk15)
          · have hk15e : k = 15 := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hk15)
            subst hk15e
            simp only [show (i + 1 + 15) % 16 = i % 16 by rw [Nat.add_assoc, Nat.add_mod_right],
              List.getElem_set_self, schedStep_get_15]; rfl
        have hk_w0 : sha512Round (k512Words[i]'(k512Words_length ▸ hi80)) wnew
            (rollingState s b i) = rollingState s b (i + 1) := by
          rw [k512Words_getElem hi80]; dsimp only [rollingState, wnew, curBlk]
          rw [← blockAt_ge16_w0 hi16 b]
        refine wp_compressW_loop_tail hi80 (Nat.le_refl 80) rfl wnew hk_w0
          (fun hlt => ih (i + 1) _ (n_sub_lt (Nat.lt_of_succ_lt_succ hlt))
            ⟨Nat.le_trans hi16 (Nat.le_succ i), hlt, _, by simp [hws_len], hws_next, hm_next⟩)
          (fun _ => hD (_, _, _, _, _, _, _, _, ()) _ ⟨rfl, _, by simp [hws_len], hm_next⟩)
  · intro M hM
    refine wp_while_state (fun i : Nat => let sr := rollingState s b i
        (BitVec.ofNat 64 i, sr.h0, sr.h1, sr.h2, sr.h3, sr.h4, sr.h5, sr.h6, sr.h7, ()))
      (fun i => 15 - i) (fun i ml => i < 16 ∧ ∃ ws, ∃ hlen : ws.length = 16,
        (∀ k, k < i → ∀ hk16 : k < 16, ws[k]'(hlen ▸ hk16) = b.get k) ∧ (array64 st s.toList ⋆
          bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr ws ⋆ R) ml) ?_ ?_
    · intro J hJ; fsteps_straight
      exact hJ 0 m ⟨d_true rfl, ws0, hws0_len, fun _ h0 _ => absurd h0 (Nat.not_lt_zero _), hm0⟩
    · intro J i ml ⟨hi16, ws, hws_len, hws_get, hml⟩ ih; fsteps_straight
      have hlt264 : i < 2 ^ 64 := Nat.lt_trans hi16 (d_true rfl)
      obtain ⟨rwv, hld_b, hbswap⟩ := loadVal_bytes_u64_readU64BE (base := blk) (bs := bs)
        (off := 8 * i) (R := array64 st s.toList ⋆ array64 kptr k512Words ⋆ array64 wptr ws ⋆ R)
        (hbs.symm ▸ n_mul8_add_le hi16 (Nat.le_refl 128)) (hbs.symm ▸ d_true rfl) (fperm% hml)
      have hbw_eq : bswapBits rwv = b.get i := by
        rw [hbswap, block512_ofBytesBE_get bs 0 i hi16, Nat.zero_add]
      have hst_w := store_array64 wptr (wptr + BitVec.ofNat 64 (8 * i)) ws i (b.get i)
        (R := array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ R) rfl
        (hws_len.symm ▸ hi16) (fperm% hml)
      have hm_k2 : (array64 kptr k512Words ⋆ (array64 wptr (ws.set i (b.get i)) ⋆
          (array64 st s.toList ⋆ bytes blk bs ⋆ R)))
          (storeMem ml i64 (wptr + BitVec.ofNat 64 (8 * i)) (b.get i)) :=
        fperm% hst_w.2
      have hi80 : i < 80 := Nat.lt_trans hi16 (d_true rfl)
      rw [shl_three, bv64_toNat_ofNat_lt hlt264]; refine ⟨rwv, hld_b, ?_⟩; fsteps_straight
      rw [hbw_eq]; refine ⟨hst_w.1, ?_⟩; fsteps_straight
      refine ⟨_, load_array64 kptr (kptr + BitVec.ofNat 64 (8 * i)) k512Words i rfl
        (k512Words_length.symm ▸ hi80) hm_k2, ?_⟩
      have hws_next : ∀ k, k < i + 1 → ∀ hk16 : k < 16,
          (ws.set i (b.get i))[k]'(by rw [List.length_set, hws_len]; exact hk16) = b.get k := by
        intro k hk hk16; by_cases hki : k = i
        · subst hki; simp
        · rw [List.getElem_set_ne (Ne.symm hki)]
          exact hws_get k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hki) hk16
      have hm_next : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆
          array64 wptr (ws.set i (b.get i)) ⋆ R)
          (storeMem ml i64 (wptr + BitVec.ofNat 64 (8 * i)) (b.get i)) :=
        fperm% hm_k2
      refine wp_compressW_loop_tail hi16 (d_true rfl) rfl (b.get i) (by
          rw [k512Words_getElem hi80]; dsimp only [rollingState]; rw [blockAt_lt16_w0 hi16 b])
        (fun hlt => ih (i + 1) _ (n_sub_lt (Nat.lt_of_succ_lt_succ hlt))
          ⟨hlt, _, by simp [hws_len], hws_next, hm_next⟩)
        (fun heq => hM (_, _, _, _, _, _, _, _, ()) _
          ⟨rfl, _, by simp [hws_len], fun k hk => hws_next k (heq.symm ▸ hk) hk, hm_next⟩)

/-- Specification for `sha512_compress(st, blk, wk)`. -/
@[expose] public def sha512CompressSpec : Spec [i64, i64, i64] [] :=
  fun (st, blk, wk, ()) m Q _ =>
    ∃ s bs R, bs.length = 128 ∧
      (array64 st s.toList ⋆ bytes blk bs ⋆ region wk compressWorkBytes ⋆ R) m ∧
      ∀ m', (array64 st (sha512Compress s (Block512.ofBytesBE bs)).toList ⋆ bytes blk bs ⋆
        region wk compressWorkBytes ⋆ R) m' → Q () m'

private theorem wp_initK_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (h : Γ.Has "sha512_init_k" sha512InitKSpec) (kptr : BitVec 64) (R : Mem 64 → Prop)
    {m : Mem 64} {k : Unit → Expr Val Cont rs} (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m',
      (array64 kptr k512Words ⋆ R) m' → wp Γ Q X (k ()) m') : wp Γ Q X (.call (as := [i64])
      (bs := []) "sha512_init_k" (.var kptr, ()) k) m :=
  wp_call_has h (fun _ m' => (array64 kptr k512Words ⋆ R) m') ⟨R, hm, fun _ h => h⟩ fun _ => hk
private theorem wp_initIv_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (h : Γ.Has "sha512_init_iv" sha512InitIvSpec) (st : BitVec 64) (R : Mem 64 → Prop)
    {m : Mem 64} {k : Unit → Expr Val Cont rs} (hm : (region st 64 ⋆ R) m) (hk : ∀ m', (array64
      st initState512.toList ⋆ R) m' → wp Γ Q X (k ()) m') : wp Γ Q X (.call (as := [i64])
      (bs := []) "sha512_init_iv" (.var st, ()) k) m :=
  wp_call_has h (fun _ m' => (array64 st initState512.toList ⋆ R) m') ⟨R, hm, fun _ h => h⟩
    fun _ => hk
private theorem wp_compressW_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
  have hr := sep_array64_to_region (n := 16) hw (by decide) (fperm% hm' : (array64
    wptr wws ⋆ (array64 st _ ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ R)) m')
  exact hk m' (fperm% hr)

public theorem sha512Compress_wp {Γ : Env}
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) :
    ∀ xs m Q X, sha512CompressSpec xs m Q X → Func.wp Γ sha512CompressFn.body xs m Q X := by
  rintro ⟨st, blk, wk, ⟨⟩⟩ m Q X ⟨s, bs, R, hbs, hm, hQ⟩
  have hcw : compressWorkBytes = 640 + 128 := rfl
  have hm1 := sep_region_split (a := wk) (n1 := 640) (n2 := 128) (by decide)
    (by rw [← hcw]; exact fperm% hm :
      (region wk (640 + 128) ⋆ (array64 st s.toList ⋆ bytes blk bs ⋆ R)) m)
  dsimp only [Func.wp, sha512CompressFn]
  refine wp_initK_call hInitK wk (region (wk + 640) 128 ⋆ array64 st s.toList ⋆ bytes blk bs ⋆ R)
    (fperm% hm1) fun m1 hm1' => ?_
  fsteps_straight
  refine wp_compressW_call hCompW st blk wk (wk + 640) s bs R hbs
    (fperm% hm1') fun m2 hm2 => by
      fsteps_straight
      have hm_r1 := sep_array64_to_region (n := 80) k512Words_length
        (R := array64 st _ ⋆ bytes blk bs ⋆ region (wk + 640) 128 ⋆ R) (by decide)
        (fperm% hm2)
      have hm_m := sep_region_merge (a := wk) (n1 := 640) (n2 := 128)
        (R := array64 st _ ⋆ bytes blk bs ⋆ R) (by decide) (fperm% hm_r1)
      rw [← hcw] at hm_m; exact hQ m2 (fperm% hm_m)
private theorem bytes_chunk128 (a : BitVec 64) (bs : List UInt8) (off : Nat)
    (hoff : off + 128 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    bytes a bs = bytes a (bs.take off) ⋆ bytes (a + BitVec.ofNat 64 off) ((bs.drop off).take 128) ⋆
      bytes (a + BitVec.ofNat 64 (off + 128)) (bs.drop (off + 128)) := by
  have hs1 := bytes_split_at a bs off (Nat.le_trans (Nat.le_add_right off 128) hoff) hlen
  have hd : (bs.drop off).length = bs.length - off := List.length_drop
  have hs2 := bytes_split_at (a + BitVec.ofNat 64 off) (bs.drop off) 128
    (hd.symm ▸ Nat.le_sub_of_add_le' hoff) (hd.symm ▸ Nat.le_trans (Nat.sub_le _ _) hlen)
  have haddr : (a + BitVec.ofNat 64 off) + 128#64 = a + BitVec.ofNat 64 (off + 128) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [hs1, hs2, haddr, List.drop_drop]; sep_perm!
/-- Specification for `sha512_compress_blocks(st, data, nblocks, kptr, wptr)`. -/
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
    (fun i => nblocks.toNat - i) (fun i ml => i ≤ nblocks.toNat ∧
      (array64 st (blocksState s bs i).toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
        region wptr 128 ⋆ R) ml)
    (fun J hJ => by fsteps_straight; simpa [blocksState] using hJ 0 m ⟨Nat.zero_le _, hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  fsteps_straight; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi nblocks.isLt
  have hult := bv64_ult_iff (c := nblocks) hlt264
  refine ⟨fun hc => ?_, fun hc => by
    fsteps_straight; obtain rfl : i = nblocks.toNat := Nat.le_antisymm hi (hult.2 hc)
    rw [blocksState_n] at hml; exact hB ml hml⟩
  have hlt : i < nblocks.toNat := hult.1 hc
  have hoff : 128 * i + 128 ≤ bs.length :=
    Nat.le_trans (Nat.mul_succ 128 i ▸ Nat.mul_le_mul_left 128 (Nat.succ_le_of_lt hlt)) hlen_nb
  have hchunk := bytes_chunk128 data bs (128 * i) hoff hlen_bs
  obtain ⟨Rrest, hRrest⟩ : ∃ Rrest, Rrest = bytes data (bs.take (128 * i)) ⋆
    bytes (data + BitVec.ofNat 64 (128 * i + 128)) (bs.drop (128 * i + 128)) ⋆ R := ⟨_, rfl⟩
  have hml_sub : (array64 st (blocksState s bs i).toList ⋆ bytes (data + BitVec.ofNat 64 (128 * i))
      ((bs.drop (128 * i)).take 128) ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ Rrest) ml := by
    rw [hchunk] at hml; rw [hRrest]; exact fperm% hml
  refine wp_compressW_call hCompW st (data + BitVec.ofNat 64 (128 * i)) kptr wptr
    (blocksState s bs i) ((bs.drop (128 * i)).take 128) Rrest
    (by rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hoff)])
    hml_sub fun ml2 hml2 => by
      fsteps_straight; rw [block512_slice_eq bs (128 * i) hoff, hRrest] at hml2
      have hm_data : (array64 st (blocksState s bs (i + 1)).toList ⋆ bytes data bs ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R) ml2 := by
        rw [hchunk]; exact fperm% hml2
      have haddr : (data + BitVec.ofNat 64 (128 * i)) + (128 : BitVec 64) =
          data + BitVec.ofNat 64 (128 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add,
          Nat.mul_succ]
      rw [haddr, bv64_add1_eq hlt264]
      exact ih (i + 1) ml2 (n_sub_lt hlt) ⟨Nat.succ_le_of_lt hlt, hm_data⟩
private theorem store_u64_be_112_120 {buf : BitVec 64} {pfx sfx : List UInt8}
    {hi lo : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : pfx.length = 112) (hs : sfx.length = 16) (hm : (bytes buf (pfx ++ sfx) ⋆ R) m) :
    let m1 := storeMem m i64 (buf + 112#64) (bswapBits hi)
    storeOk m i64 (buf + 112#64) ∧ storeOk m1 i64 (buf + 120#64) ∧
      (bytes buf (pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo) ⋆ R)
        (storeMem m1 i64 (buf + 120#64) (bswapBits lo)) := by
  have h0len : (pfx ++ sfx).length = 128 := by simp [hp, hs]
  have hs1 := store_bytes_u64_be (base := buf) (bs := pfx ++ sfx) (off := 112) hi (R := R)
    (h0len.symm ▸ d_true rfl) (h0len.symm ▸ d_true rfl) hm
  have h1len : ((pfx ++ sfx).take 112 ++ u64ToBytesBE hi ++ (pfx ++ sfx).drop 120).length = 128 :=
    by simp [List.length_take, List.length_drop, u64ToBytesBE_length, h0len]
  have hs2 := store_bytes_u64_be (base := buf)
    (bs := (pfx ++ sfx).take 112 ++ u64ToBytesBE hi ++ (pfx ++ sfx).drop 120)
    (off := 120) lo (R := R) (h1len.symm ▸ d_true rfl) (h1len.symm ▸ d_true rfl) hs1.2
  rw [store112_120_step pfx sfx hp hs hi lo] at hs2; exact ⟨hs1.1, hs2.1, hs2.2⟩
/-- Workspace size (in bytes) required by `sha512_finalize_tail`. -/
@[expose] public def finalizeWorkBytes : Nat := 256
private theorem wp_fin_compress_merge {Γ : Env} {Q : Post []} {X : XPost}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    {st kptr wk : BitVec 64} {s s' : State512} {b : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : b.length = 128) (hs' : s' = sha512Compress s (Block512.ofBytesBE b))
    (hm : (array64 st s.toList ⋆ bytes (wk + 128) b ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R) m)
    (hk : ∀ mf, (array64 st s'.toList ⋆ array64 kptr k512Words ⋆
      region wk finalizeWorkBytes ⋆ R) mf → Q () mf) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w" (Arg.var st,
      Arg.var (wk + 128), Arg.var kptr, Arg.var wk, ()) fun _ => .ret ()) m :=
  wp_compressW_call hCompW st (wk + 128) kptr wk s b R hb hm fun mf hmf => by
    fsteps_straight; rw [← hs'] at hmf
    have hr := sep_bytes_to_region hb (fperm% hmf : (bytes (wk + 128) b ⋆ (array64 st
      s'.toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R)) mf)
    change (region (wk + 128) 128 ⋆ _) mf at hr
    have hmrg := sep_region_merge (a := wk) (n1 := 128) (n2 := 128) (R := array64 st s'.toList ⋆
      array64 kptr k512Words ⋆ R) (by decide) (fperm% hr)
    rw [show (128 + 128 : Nat) = finalizeWorkBytes from rfl] at hmrg
    exact hk mf (fperm% hmrg)
/-- Specification for `sha512_finalize_tail(st, tail, tlen, totalBytes, kptr, wk)`. -/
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
  have hm_sp := sep_region_split (a := wk) (n1 := 128) (n2 := 128) (by decide)
    (fperm% hm : (region wk (128 + 128) ⋆ (array64 st s.toList ⋆ bytes tail tailBs ⋆
      array64 kptr k512Words ⋆ R)) m)
  obtain ⟨bufBs, hbuf_len, hm_buf⟩ := sep_region_to_bytes (fperm% hm_sp :
    (region (wk + 128) 128 ⋆ (array64 st s.toList ⋆ bytes tail tailBs ⋆
      array64 kptr k512Words ⋆ region wk 128 ⋆ R)) m)
  dsimp only [Func.wp, sha512FinalizeTailFn]; fsteps_straight
  refine wp_zeroU64K (wk + 128) 16#64 _ bufBs m (R := array64 st s.toList ⋆ bytes tail tailBs ⋆
      array64 kptr k512Words ⋆ region wk 128 ⋆ R) (by rw [hbuf_len]; decide)
    (by rw [hbuf_len]; decide) hm_buf fun m1 hm1 => ?_
  rw [show List.replicate (8 * (16#64 : BitVec 64).toNat) (0 : UInt8) ++ bufBs.drop (8 * (16#64 :
      BitVec 64).toNat) = List.replicate 128 0 by
    simp only [show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.reduceMul]
    rw [List.drop_of_length_le (hbuf_len ▸ Nat.le_refl 128), List.append_nil]] at hm1
  refine wp_copyBytesK (wk + 128) tail tlen _ (List.replicate 128 0) tailBs m1 (R := array64 st
      s.toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R)
    (by rw [List.length_replicate, htlen]; exact Nat.le_of_lt hlt128)
    (by rw [htlen]; exact Nat.le_refl _) (by simp)
    (Nat.le_of_lt (Nat.lt_trans hlt128 (d_true rfl))) (fperm% hm1) fun m2 hm2 => ?_
  rw [show tailBs.take tlen.toNat ++ (List.replicate 128 (0 : UInt8)).drop tlen.toNat = tailBs ++
    (List.replicate 128 (0 : UInt8)).drop tailBs.length by rw [htlen, List.take_of_length_le
      (Nat.le_refl _)]] at hm2
  fsteps_straight
  have hbuf2_len :
      (tailBs ++ (List.replicate 128 (0 : UInt8)).drop tailBs.length).length = 128 := by
    rw [List.length_append, List.length_drop, List.length_replicate,
      Nat.add_sub_of_le (Nat.le_of_lt hlt128)]
  have htlen_bv : tlen = BitVec.ofNat 64 tailBs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [htlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt128 (d_true rfl))]
  have hst80 := store_bytes_u8 (base := wk + 128) (bs := tailBs ++ (List.replicate 128
      (0 : UInt8)).drop tailBs.length) (i := tailBs.length) 128 (R := bytes tail tailBs ⋆
      array64 st s.toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R) (by rw [hbuf2_len]; exact
      hlt128) (by rw [hbuf2_len]; decide) (fperm% hm2)
  rw [tail_zero_copy_0x80 tailBs hlt128, ← htlen_bv] at hst80
  let hi := BitVec.ofNat 64 (8 * totalBytes.toNat / 2 ^ 64); let lo := BitVec.ofNat 64 (8 *
    totalBytes.toNat)
  refine wp_st_imm hst80.1 ?_; fsteps_straight; rw [shl_three, bv64_ushiftRight61_eq totalBytes]
  refine wp_jnz_var (fun hc => ?_) (fun hc => ?_)
  · have hlt112 : tailBs.length < 112 := htlen ▸ (bv64_ult_const (d_true rfl)).1 hc
    let rawPfx := tailBs ++ [0x80] ++ List.replicate (111 - tailBs.length) 0
    have hraw_p : rawPfx.length = 112 := by
      simp only [rawPfx, List.length_append, List.length_singleton, List.length_replicate]
      rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ hlt112)]
    have hb0_eq : tailBs ++ [0x80] ++ List.replicate (127 - tailBs.length) 0 =
        rawPfx ++ List.replicate 16 0 := by
      dsimp only [rawPfx]
      rw [Nat.sub_add_comm (n := 111) (m := 16) (Nat.le_of_lt_succ hlt112), replicate_add]
      simp [List.append_assoc]
    have hst_len := store_u64_be_112_120 (buf := wk + 128) hraw_p (sfx := List.replicate 16 0)
      List.length_replicate (hi := hi) (lo := lo) (hb0_eq ▸ hst80.2)
    have hfin : sha512FinalizeTail s tailBs totalBytes.toNat = sha512Compress s ((packPaddedBlock
        tailBs 128).withBitLen hi lo) := by simp [sha512FinalizeTail, hlt112, hi, lo]
    refine wp_st hst_len.1 (wp_st hst_len.2.1 (wp_fin_compress_merge hCompW (st := st)
      (kptr := kptr) (wk := wk) (s := s) (s' := sha512FinalizeTail s tailBs totalBytes.toNat)
      (b := rawPfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo) (R := bytes tail tailBs ⋆ R)
      (by simp [hraw_p, u64ToBytesBE_length])
      (by rw [hfin, finalizeTail_bytes_short tailBs hlt112 hi lo])
      (fperm% hst_len.2.2) (fun mf hmf => hQ mf (fperm% hmf))))
  · have hge112 : 112 ≤ tailBs.length := htlen ▸ (bv64_ult_const (d_true rfl)).2 hc
    let b1 := tailBs ++ [0x80] ++ List.replicate (127 - tailBs.length) 0
    have hb1_len : b1.length = 128 := by
      simp only [b1, List.length_append, List.length_singleton, List.length_replicate]
      rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ hlt128)]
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
    have hfin2 : sha512FinalizeTail s tailBs totalBytes.toNat =
        sha512Compress (sha512Compress s (packPaddedBlock tailBs 128)) (lenOnlyBlock hi lo) := by
      dsimp only [sha512FinalizeTail, hi, lo]; rw [ite_eq_right (Nat.not_lt.mpr hge112)]
    exact wp_st hst_len2.1 (wp_st hst_len2.2.1 (wp_fin_compress_merge hCompW (st := st)
      (kptr := kptr) (wk := wk) (s := sha512Compress s (packPaddedBlock tailBs 128))
      (s' := sha512FinalizeTail s tailBs totalBytes.toNat) (b := b2) (R := bytes tail tailBs ⋆ R)
      (by simp [b2, u64ToBytesBE_length]) (by rw [hfin2, lenOnlyBlock_ofBytesBE hi lo])
      (by dsimp only [b2]; exact fperm% hst_len2.2.2)
      (fun mf hmf => hQ mf (fperm% hmf))))

private theorem wp_sha512_compress_blocks_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBlk : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec)
    {st data dlen kptr wk256 : BitVec 64} {s0 : State512} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = dlen.toNat) (hm : (array64 st s0.toList ⋆
      bytes data bs ⋆ array64 kptr k512Words ⋆ region wk256 256 ⋆ R) m) {k : Unit → Expr Val Cont
      rs} (hk : ∀ m', let q := bs.length / 128; let st1 := sha512CompressBlocks q s0 bs 0
      (array64 st st1.toList ⋆ bytes (data + BitVec.ofNat 64 (128 * q)) (bs.drop (128 * q)) ⋆
        array64 kptr k512Words ⋆ region wk256 finalizeWorkBytes ⋆ (bytes data (bs.take (128 * q))
        ⋆ R)) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := []) "sha512_compress_blocks"
      (.var st, .var data, .var (dlen >>> 7), .var kptr, .var wk256, ()) k) m := by
  obtain ⟨hq, _, _⟩ := bv64_stream_split dlen
  have hsp := sep_region_split (a := wk256) (n1 := 128) (n2 := 128) (by decide)
    (fperm% hm : (region wk256 (128 + 128) ⋆ (array64 st s0.toList ⋆ bytes data bs ⋆ array64 kptr
      k512Words ⋆ R)) m)
  let q := bs.length / 128; let st1 := sha512CompressBlocks q s0 bs 0
  have hbs_lt : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt dlen.isLt
  have hnb : 128 * (dlen >>> 7 : BitVec 64).toNat ≤ bs.length := by
    rw [hq, ← hlen]; exact Nat.mul_div_le _ _
  refine wp_call_has hBlk (fun _ m1 => (array64 st st1.toList ⋆ bytes data bs ⋆
      array64 kptr k512Words ⋆ region wk256 128 ⋆ (region (wk256 + 128) 128 ⋆ R)) m1)
    (by dsimp only [vals, Arg.val]
        exact ⟨s0, bs, region (wk256 + 128) 128 ⋆ R, hnb, hbs_lt,
          fperm% hsp, fun m1 hm1 => by simpa [q, hq, ← hlen, st1] using hm1⟩) ?_
  rintro ⟨⟩ m1 hm1
  have hm1_w := sep_region_merge (a := wk256) (n1 := 128) (n2 := 128)
    (R := array64 st st1.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ R)
    (by decide) (fperm% hm1)
  rw [bytes_split_at data bs (128 * q) (Nat.mul_div_le _ 128) hbs_lt] at hm1_w
  have hm1_fin : (array64 st st1.toList ⋆ bytes (data + BitVec.ofNat 64 (128 * q))
      (bs.drop (128 * q)) ⋆ array64 kptr k512Words ⋆ region wk256 finalizeWorkBytes ⋆
      (bytes data (bs.take (128 * q)) ⋆ R)) m1 := by
    change (region wk256 finalizeWorkBytes ⋆ _) m1 at hm1_w; exact fperm% hm1_w
  exact hk m1 hm1_fin
private theorem wp_sha512_fin_store {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hFin : Γ.Has "sha512_finalize_tail" sha512FinalizeTailSpec) (hStore : Γ.Has "sha512_store_be"
      sha512StoreBeSpec) {out st data tailp rem tot kptr wk256 : BitVec 64} {pfxLen : Nat}
    {s1 : State512} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (htail : tailp = data +
      BitVec.ofNat 64 (128 * (bs.length / 128))) (hrem : rem.toNat = (bs.drop (128 * (bs.length /
      128))).length) (hdrop : (bs.drop (128 * (bs.length / 128))).length < 128) (htot : tot.toNat =
      bs.length + pfxLen) (hle : bs.length ≤ 2 ^ 64) (hm : (array64 st s1.toList ⋆ bytes tailp
      (bs.drop (128 * (bs.length / 128))) ⋆ array64 kptr k512Words ⋆ region wk256
      finalizeWorkBytes ⋆ (bytes data (bs.take (128 * (bs.length / 128))) ⋆ region out 64 ⋆ R))
      m) {k : Unit → Expr Val Cont rs} (hk : ∀ st2 m', st2 = sha512FinalizeTail s1 (bs.drop (128 *
      (bs.length / 128))) (bs.length + pfxLen) → (bytes out st2.toBytesBE ⋆ bytes data bs ⋆
      array64 kptr k512Words ⋆ region wk256 256 ⋆ array64 st st2.toList ⋆ R) m' → wp Γ Q X (k
      ()) m') : wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
      "sha512_finalize_tail" (.var st, .var tailp, .var rem, .var tot, .var kptr, .var wk256, ())
      fun _ => Expr.call (as := [i64, i64]) (bs := []) "sha512_store_be" (.var out, .var st, ())
      k) m := by
  let st2 := sha512FinalizeTail s1 (bs.drop (128 * (bs.length / 128))) (bs.length + pfxLen)
  refine wp_call_has hFin (fun _ m1 => (array64 st st2.toList ⋆ bytes tailp (bs.drop (128 *
      (bs.length / 128))) ⋆ array64 kptr k512Words ⋆ region wk256 finalizeWorkBytes ⋆ (bytes data
      (bs.take (128 * (bs.length / 128))) ⋆ region out 64 ⋆ R)) m1) ⟨s1, bs.drop (128 * (bs.length
      / 128)), bytes data (bs.take (128 * (bs.length / 128))) ⋆ region out 64 ⋆ R, hrem, hdrop, hm,
      fun m1 hm1 => by dsimp only [st2]; rw [← htot]; exact hm1⟩ ?_
  rintro ⟨⟩ m1 hm1
  have hsp_bs := bytes_split_at data bs (128 * (bs.length / 128)) (Nat.mul_div_le _ _) hle
  rw [htail] at hm1
  have hm1_st : (region out 64 ⋆ array64 st st2.toList ⋆ (bytes data bs ⋆ array64 kptr k512Words
      ⋆ region wk256 256 ⋆ R)) m1 := by rw [hsp_bs]; exact fperm% hm1
  exact wp_call_has hStore (fun _ m2 => (bytes out st2.toBytesBE ⋆ array64 st st2.toList ⋆ (bytes
      data bs ⋆ array64 kptr k512Words ⋆ region wk256 256 ⋆ R)) m2) ⟨st2, bytes data bs ⋆ array64
      kptr k512Words ⋆ region wk256 256 ⋆ R, hm1_st, fun _ h => h⟩
    fun _ m2 hm2 => hk st2 m2 rfl (fperm% hm2)

private theorem wp_sha512_stream_k {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBlk : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec)
    (hFin : Γ.Has "sha512_finalize_tail" sha512FinalizeTailSpec)
    (hStore : Γ.Has "sha512_store_be" sha512StoreBeSpec)
    {out st data dlen kptr wk256 tot : BitVec 64} {pfxLen : Nat} {s0 : State512}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = dlen.toNat)
    (htot : tot.toNat = bs.length + pfxLen)
    (hm : (array64 st s0.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
      region wk256 256 ⋆ region out 64 ⋆ R) m)
    {k : Unit → Expr Val Cont rs}
    (hk : ∀ st2 m',
      let q := bs.length / 128; let st1 := sha512CompressBlocks q s0 bs 0
      st2 = sha512FinalizeTail st1 (bs.drop (128 * q)) (bs.length + pfxLen) →
      (bytes out st2.toBytesBE ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
        region wk256 256 ⋆ array64 st st2.toList ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := []) "sha512_compress_blocks"
      (.var st, .var data, .var (dlen >>> 7), .var kptr, .var wk256, ()) fun _ =>
      .let_ (op1 (.not i64) (.imm 127)) fun (mask, _) =>
      .let_ (op2 (.and i64) (.var dlen) (.var mask)) fun (al, _) =>
      .let_ (op2 (.add i64) (.var data) (.var al)) fun (tailp, _) =>
      .let_ (op2 (.and i64) (.var dlen) (.imm 127)) fun (rem, _) =>
      Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "sha512_finalize_tail"
        (.var st, .var tailp, .var rem, .var tot, .var kptr, .var wk256, ()) fun _ =>
      Expr.call (as := [i64, i64]) (bs := []) "sha512_store_be" (.var out, .var st, ()) k) m := by
  refine wp_sha512_compress_blocks_step hBlk (s0 := s0) (R := region out 64 ⋆ R) hlen
    (fperm% hm) fun m1 hm1 => ?_
  fsteps_straight; have ⟨_, hrem_s, halign_s⟩ := bv64_stream_split dlen
  have hrem : (dlen &&& (127 : BitVec 64)).toNat =
      (bs.drop (128 * (bs.length / 128))).length := by
    rw [hrem_s, ← hlen, List.length_drop]
    exact (Nat.sub_eq_of_eq_add' (Nat.div_add_mod bs.length 128).symm).symm
  rw [show data + (dlen &&& ~~~(127 : BitVec 64)) = data + BitVec.ofNat 64 (128 * (bs.length / 128))
    by rw [halign_s, ← hlen]]
  exact wp_sha512_fin_store hFin hStore (out := out) (pfxLen := pfxLen) (s1 := _) (R := R) rfl
    hrem (by rw [← hrem, hrem_s]; exact Nat.mod_lt _ (by decide)) htot
    (by rw [hlen]; exact Nat.le_of_lt dlen.isLt) (fperm% hm1)
    (fun st2 m2 hst2 hm2 => hk st2 m2 hst2 hm2)
/-- Workspace size (in bytes) required by `sha512_hash_k`. -/
@[expose] public def hashKWorkBytes : Nat := 320
/-- Specification for `sha512_hash_k(out, msg, mlen, kptr, wk)`. -/
@[expose] public def sha512HashKSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, kptr, wk, ()) m Q _ =>
    if mlen.toNat < maxMsgBytes then ∃ bs R, bs.length = mlen.toNat ∧
      (region out 64 ⋆ bytes msg bs ⋆ array64 kptr k512Words ⋆ region wk hashKWorkBytes ⋆ R) m ∧
      ∀ m', (bytes out (sha512 bs) ⋆ bytes msg bs ⋆ array64 kptr k512Words ⋆
        region wk hashKWorkBytes ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
public theorem sha512HashK_wp {Γ : Env} (hIv : Γ.Has "sha512_init_iv" sha512InitIvSpec)
    (hBlk : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec)
    (hFin : Γ.Has "sha512_finalize_tail" sha512FinalizeTailSpec)
    (hStore : Γ.Has "sha512_store_be" sha512StoreBeSpec) :
    ∀ xs m Q X, sha512HashKSpec xs m Q X → Func.wp Γ sha512HashKFn.body xs m Q X := by
  rintro ⟨out, msg, mlen, kptr, wk, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, sha512HashKFn]; fsteps_straight
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · fsteps_straight; rwa [sha512HashKSpec, ite_eq_right ((bv64_ule_maxMsg mlen).1 hge)] at hspec
  · have hok := (bv64_ule_maxMsg mlen).2 hlt; rw [sha512HashKSpec, ite_eq_left hok] at hspec
    rcases hspec with ⟨bs, R, hbs, hm, hQ⟩
    have hsp := sep_region_split (a := wk) (n1 := 64) (n2 := 256) (by decide) (fperm% hm :
      (region wk (64 + 256) ⋆ (region out 64 ⋆ bytes msg bs ⋆ array64 kptr
        k512Words ⋆ R)) m)
    refine wp_initIv_call hIv wk (region (wk + 64) 256 ⋆ region out 64 ⋆ bytes msg bs ⋆
        array64 kptr k512Words ⋆ R) (fperm% hsp) fun m1 hm1 => ?_
    fsteps_straight
    refine wp_sha512_stream_k hBlk hFin hStore (out := out) (st := wk) (wk256 := wk + 64)
      (s0 := initState512) (tot := mlen) (pfxLen := 0) (R := R) hbs (by rw [hbs, Nat.add_zero])
      (fperm% hm1) fun st2 m3 hst2 hm3 => ?_
    fsteps_straight; have hst_eq := sha512Stream_eq [] bs (by simp)
    simp only [List.nil_append, List.length_nil, Nat.zero_div, Nat.zero_add] at hst_eq
    have hm3_r := sep_array64_to_region (a := wk) (xs := st2.toList) (n := 8)
      (state512_toList_length st2) (R := bytes out _ ⋆ bytes msg bs ⋆ array64 kptr k512Words ⋆
        region (wk + 64) 256 ⋆ R) (by decide) (fperm% hm3)
    have hm3_m := sep_region_merge (a := wk) (n1 := 64) (n2 := 256) (R := bytes out _ ⋆ bytes msg bs
      ⋆ array64 kptr k512Words ⋆ R) (by decide) (fperm% hm3_r)
    rw [show st2.toBytesBE = sha512 bs by rw [hst2]; exact hst_eq] at hm3_m
    exact hQ m3 (fperm% hm3_m)
/-- Specification for `sha512_memzero(buf, len)`. -/
@[expose] public def sha512MemzeroSpec : Spec [i64, i64] [] := fun (buf, len, ()) m Q _ =>
  ∃ R, (region buf len.toNat ⋆ R) m ∧
    ∀ m', (bytes buf (List.replicate len.toNat 0) ⋆ R) m' → Q () m'

private theorem rep0_set_step (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (List.replicate i (0 : UInt8) ++ bs.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ bs.drop (i + 1) := by
  have hrep : (List.replicate i (0 : UInt8)).length = i := List.length_replicate
  rw [List.set_append_right _ _ (Nat.le_of_eq hrep), hrep, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero, List.replicate_succ', List.append_assoc]; rfl

public theorem sha512Memzero_wp (Γ : Env) :
    ∀ xs m Q X, sha512MemzeroSpec xs m Q X → Func.wp Γ sha512MemzeroFn.body xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  have hlenFit : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt
  dsimp only [Func.wp, sha512MemzeroFn]; fsteps_straight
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

public theorem stepMemzero512_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec) {buf len : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs} (hn : len.toNat = n)
    (hm : (region buf n ⋆ R) m) (hk : ∀ m', (bytes buf (List.replicate n 0) ⋆ R) m' →
      wp Γ Q X (k ()) m') : wp Γ Q X (.call "sha512_memzero" (as := [i64, i64]) (bs := [])
      (.var buf, .var len, ()) k) m :=
  wp_call_has hZero (fun () m' => (bytes buf (List.replicate n 0) ⋆ R) m')
    ⟨R, hn.symm ▸ hm, fun _ h => hn ▸ h⟩ (fun () => hk)

/-- Specification for `sha512_hash(out, msg, mlen, wk)` (with work wipe preserved as `region`). -/
@[expose] public def sha512HashSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, wk, ()) m Q _ =>
    if mlen.toNat < maxMsgBytes then ∃ bs R, bs.length = mlen.toNat ∧
      (region out 64 ⋆ bytes msg bs ⋆ region wk hashWorkBytes ⋆ R) m ∧ ∀ m',
        (bytes out (sha512 bs) ⋆ bytes msg bs ⋆ region wk hashWorkBytes ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

/-- Strengthened wiped specification for `sha512_hash(out, msg, mlen, wk)` (`OPENSSL_cleanse`). -/
@[expose] public def sha512HashWipedSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, wk, ()) m Q _ =>
    if mlen.toNat < maxMsgBytes then ∃ bs R, bs.length = mlen.toNat ∧
      (region out 64 ⋆ bytes msg bs ⋆ region wk hashWorkBytes ⋆ R) m ∧ ∀ m',
        (bytes out (sha512 bs) ⋆ bytes msg bs ⋆ bytes wk (List.replicate hashWorkBytes 0) ⋆ R) m' →
          Q (1#64, ()) m'
    else Q (0#64, ()) m

public theorem sha512HashWiped_wp {Γ : Env} (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hHashK : Γ.Has "sha512_hash_k" sha512HashKSpec)
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec) :
    ∀ xs m Q X, sha512HashWipedSpec xs m Q X → Func.wp Γ sha512HashFn.body xs m Q X := by
  rintro ⟨out, msg, mlen, wk, ⟨⟩⟩ m Q X hspec; dsimp only [Func.wp, sha512HashFn]; fsteps_straight
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · fsteps_straight; rwa [sha512HashWipedSpec, ite_eq_right ((bv64_ule_maxMsg mlen).1 hge)] at hspec
  · have hok := (bv64_ule_maxMsg mlen).2 hlt; rw [sha512HashWipedSpec, ite_eq_left hok] at hspec
    rcases hspec with ⟨bs, R, hbs, hm, hQ⟩
    have hsp := sep_region_split (a := wk) (n1 := 640) (n2 := 320) (by decide) (fperm% hm :
      (region wk (640 + 320) ⋆ (region out 64 ⋆ bytes msg bs ⋆ R)) m)
    refine wp_initK_call hInitK wk (region (wk + 640) 320 ⋆ region out 64 ⋆ bytes msg bs ⋆ R)
        (fperm% hsp) fun m1 hm1 => by
      fsteps_straight
      refine wp_call_has hHashK (fun r m2 => r = (1#64, ()) ∧ (bytes out (sha512 bs) ⋆
          bytes msg bs ⋆ array64 wk k512Words ⋆ region (wk + 640) 320 ⋆ R) m2)
        (by dsimp only [vals, Arg.val]; rw [sha512HashKSpec, ite_eq_left hok]
            exact ⟨bs, R, hbs, fperm% hm1, fun _ h => ⟨rfl, h⟩⟩) ?_
      rintro _ m2 ⟨rfl, hm2⟩
      have hm2_r := sep_array64_to_region (n := 80) k512Words_length (R := bytes out (sha512 bs) ⋆
          bytes msg bs ⋆ region (wk + 640) 320 ⋆ R) (by decide) (fperm% hm2)
      have hm2_m := sep_region_merge (a := wk) (n1 := 640) (n2 := 320) (R := bytes out (sha512 bs)
        ⋆ bytes msg bs ⋆ R) (by decide) (fperm% hm2_r)
      refine stepMemzero512_wp hZero (n := hashWorkBytes) rfl
        (R := bytes out (sha512 bs) ⋆ bytes msg bs ⋆ R) (fperm% hm2_m)
        fun m3 hm3 => ?_
      fsteps_straight; exact hQ m3 (fperm% hm3)

public theorem sha512Hash_wp {Γ : Env} (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hHashK : Γ.Has "sha512_hash_k" sha512HashKSpec)
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec) :
    ∀ xs m Q X, sha512HashSpec xs m Q X → Func.wp Γ sha512HashFn.body xs m Q X := by
  rintro ⟨out, msg, mlen, wk, ⟨⟩⟩ m Q X hspec
  refine sha512HashWiped_wp hInitK hHashK hZero _ m Q X ?_
  dsimp only [sha512HashWipedSpec, sha512HashSpec] at hspec ⊢
  by_cases hok : mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec ⊢; rcases hspec with ⟨bs, R, hbs, hm, hQ⟩
    refine ⟨bs, R, hbs, hm, fun m' hm' => hQ m' ?_⟩
    have hr := sep_bytes_to_region (a := wk) (n := hashWorkBytes)
      (R := bytes out (sha512 bs) ⋆ bytes msg bs ⋆ R) List.length_replicate
      (fperm% hm')
    exact fperm% hr
  · rw [ite_eq_right hok] at hspec ⊢; exact hspec
/-! ### 4c. HMAC-SHA-512 & HKDF-Extract (`hmac_sha512`, `hkdf_extract_sha512`) -/
namespace Detail

public theorem region_hmacWorkBytes (wk : BitVec 64) :
    region wk hmacWorkBytes = region wk 640 ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ region (wk + 1088) 64 := by
  rw [show hmacWorkBytes = 640 + (64 + (256 + (128 + 64))) by decide, region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ← sep_assoc]; rfl

end Detail

open Detail

private theorem wp_hmac_pad_compress {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hIv : Γ.Has "sha512_init_iv" sha512InitIvSpec)
    (hCw : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    {wk : BitVec 64} (pad : UInt8) {k0 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hk0 : k0.length = 128) (hm : (region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
      bytes (wk + 960) k0 ⋆ array64 wk k512Words ⋆ R) m) {k : Unit → Expr Val Cont rs}
    (hk : ∀ s1 m', s1 = sha512Compress initState512 (Block512.ofBytesBE (xorPad k0 pad)) →
      (array64 (wk + 640) s1.toList ⋆ region (wk + 704) 256 ⋆ bytes (wk + 960) k0 ⋆
        array64 wk k512Words ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (xorPadBlockK (wk + 832) (wk + 960) (repByteWord64 pad)
      (Expr.call (as := [i64]) (bs := []) "sha512_init_iv" (.var (wk + 640), ()) fun _ =>
       Expr.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w"
         (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) k)) m := by
  rcases (⟨_, rfl⟩ : ∃ R2, R2 = bytes (wk + 960) k0 ⋆ R) with ⟨R2, hR2⟩
  rcases (⟨_, rfl⟩ : ∃ R1, R1 = region (wk + 640) 64 ⋆ array64 wk k512Words ⋆ R2) with ⟨R1, hR1⟩
  have hhm : (region (wk + 704) (128 + 128) ⋆ R1) m := by
    rw [hR1, hR2, show (256 : Nat) = 128 + 128 by decide] at *; exact fperm% hm
  have hsp := sep_region_split (a := wk + 704) (n1 := 128) (n2 := 128) (R := R1) (by decide) hhm
  rw [bv64_off wk 704 128 832] at hsp
  obtain ⟨pad0, hpad0_len, hpad⟩ := sep_region_to_bytes (a := wk + 832)
    (R := region (wk + 704) 128 ⋆ R1) (fperm% hsp)
  rw [hR1, hR2] at hpad
  refine wp_xorPadBlockK (R := region (wk + 704) 128 ⋆ region (wk + 640) 64 ⋆ array64 wk
      k512Words ⋆ R) (wk + 832) (wk + 960) pad _ pad0 k0 m hpad0_len hk0
    (fperm% hpad) fun m1 hm1 => ?_
  have hm1_call : (region (wk + 640) 64 ⋆ (bytes (wk + 832) (xorPad k0 pad) ⋆
      region (wk + 704) 128 ⋆ array64 wk k512Words ⋆ R2)) m1 := by
    rw [hR2]; exact fperm% hm1
  refine wp_initIv_call hIv (wk + 640) (bytes (wk + 832) (xorPad k0 pad) ⋆
      region (wk + 704) 128 ⋆ array64 wk k512Words ⋆ R2) hm1_call fun m2 hm2 => ?_
  refine wp_compressW_call hCw (wk + 640) (wk + 832) wk (wk + 704) initState512 (xorPad k0 pad) R2
    (by simp [xorPad, hk0]) (fperm% hm2) fun m3 hm3 => ?_
  have hm3_b := sep_bytes_to_region (a := wk + 832) (bs := xorPad k0 pad) (n := 128)
    (R := array64 (wk + 640) _ ⋆ array64 wk k512Words ⋆ region (wk + 704) 128 ⋆ R2)
    (by simp [xorPad, hk0]) (fperm% hm3)
  have hm_m := sep_region_merge (a := wk + 704) (n1 := 128) (n2 := 128)
    (R := array64 (wk + 640) _ ⋆ array64 wk k512Words ⋆ R2) (by decide)
    (by rw [bv64_off wk 704 128 832]; exact fperm% hm3_b)
  rw [hR2] at hm_m; exact hk _ m3 rfl (fperm% hm_m)
private theorem hmac_teardown_wk {wk : BitVec 64} {stOut_xs : List (BitVec 64)}
    {k0 stIn_bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hstOut : stOut_xs.length = 8)
    (hk0 : k0.length = 128) (hin : stIn_bs.length = 64) (hm : (array64 wk k512Words ⋆
      region (wk + 704) 256 ⋆ array64 (wk + 640) stOut_xs ⋆ bytes (wk + 960) k0 ⋆
      bytes (wk + 1088) stIn_bs ⋆ R) m) : (region wk hmacWorkBytes ⋆ R) m := by
  have hr0 := sep_array64_to_region (n := 80) k512Words_length (R := region (wk + 704) 256 ⋆
    array64 (wk + 640) stOut_xs ⋆ bytes (wk + 960) k0 ⋆ bytes (wk + 1088) stIn_bs ⋆ R)
    (by decide) (fperm% hm)
  have hr1 := sep_array64_to_region (n := 8) hstOut (R := region wk 640 ⋆ region (wk + 704) 256 ⋆
    bytes (wk + 960) k0 ⋆ bytes (wk + 1088) stIn_bs ⋆ R) (by decide) (fperm% hr0)
  have hr2 := sep_bytes_to_region (a := wk + 960) (bs := k0) (R := region wk 640 ⋆ region
    (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ bytes (wk + 1088) stIn_bs ⋆ R) hk0
    (fperm% hr1)
  have hr3 := sep_bytes_to_region (a := wk + 1088) (bs := stIn_bs) (R := region wk 640 ⋆ region
    (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ R) hin
    (fperm% hr2)
  rw [region_hmacWorkBytes wk]; exact fperm% hr3
private theorem hmac_norm_key_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hHashK : Γ.Has "sha512_hash_k" sha512HashKSpec)
    {key klen wk : BitVec 64} {longKey : Bool} {kbs : List UInt8} {Rext : Mem 64 → Prop}
    {m2 : Mem 64} (hlong : longKey = (128#64).ult klen)
    (hkok : klen.toNat < maxMsgBytes) (hklen : kbs.length = klen.toNat)
    (hm2 : (bytes (wk + 960) (List.replicate 128 0) ⋆ array64 wk k512Words ⋆
      region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ bytes key kbs ⋆ Rext) m2)
    {J : Cont []} (hJ : ∀ m3, (array64 wk k512Words ⋆ bytes (wk + 960) (hmacNormalizeKey kbs) ⋆
      region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ bytes key kbs ⋆ Rext) m3 → J () m3) :
    wp Γ Q X (Expr.jnz (.var longKey) (.call "sha512_hash_k" (as := [i64, i64, i64, i64, i64])
        (bs := [i64]) (.var (wk + 960), .var key, .var klen, .var wk, .var (wk + 640), ())
        fun _ => Expr.jump J ()) (copyBytesK (wk + 960) key klen (Expr.jump J ()))) m2 := by
  let k0 := hmacNormalizeKey kbs; subst hlong; refine wp_jnz_var (fun hgt => ?_) (fun hle => ?_)
  · have h128 : 128 < kbs.length := by
      dsimp only [BitVec.ult] at hgt; rw [decide_eq_true_eq, ← hklen] at hgt; exact hgt
    have hsp_k := bytes_split_at (wk + 960) (List.replicate 64 0 ++ List.replicate 64 0) 64
      (by simp) (by simp)
    obtain ⟨Rwk, hRwk⟩ : ∃ Rwk, Rwk = array64 wk k512Words ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 := ⟨_, rfl⟩
    have hm2_w : (bytes (wk + 960) (List.replicate 128 0) ⋆ Rwk ⋆ bytes key kbs ⋆ Rext) m2 := by
      rw [hRwk]; exact fperm% hm2
    rw [show (List.replicate 128 (0 : UInt8) : List UInt8) = List.replicate 64 0 ++
        List.replicate 64 0 by decide, hsp_k, List.take_left' (by simp), List.drop_left' (by simp),
      bv64_off wk 960 64 1024] at hm2_w
    obtain ⟨Rz, hRz⟩ : ∃ Rz, Rz = bytes (wk + 1024) (List.replicate 64 0) ⋆ Rext := ⟨_, rfl⟩
    have hm2_h : (region (wk + 960) 64 ⋆ (Rwk ⋆ bytes key kbs ⋆ Rz)) m2 :=
      sep_bytes_to_region (n := 64) List.length_replicate
        (by rw [hRz]; exact fperm% hm2_w)
    have hm2_hw : (region (wk + 640) hashKWorkBytes ⋆ (region (wk + 960) 64 ⋆ bytes key kbs ⋆
        array64 wk k512Words ⋆ Rz)) m2 := by
      rw [hRwk] at hm2_h
      have hm2_reg : ((region (wk + 640) 64 ⋆ region (wk + 704) 256) ⋆ (region (wk + 960) 64 ⋆
          bytes key kbs ⋆ array64 wk k512Words ⋆ Rz)) m2 := fperm% hm2_h
      rw [← bv64_off wk 640 64 704, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
        ← region_split (by decide), show (64 + 256 : Nat) = hashKWorkBytes from rfl] at hm2_reg
      exact hm2_reg
    refine wp_call_has hHashK (fun r m3 => r = (1#64, ()) ∧ (bytes (wk + 960) (sha512 kbs) ⋆ Rwk ⋆
        bytes key kbs ⋆ Rz) m3) (by
      dsimp only [vals, Arg.val]; rw [sha512HashKSpec, ite_eq_left hkok]
      refine ⟨kbs, Rz, hklen, fperm% hm2_hw, fun m3 hm3 => ⟨rfl, ?_⟩⟩
      rw [show hashKWorkBytes = 64 + 256 from rfl, region_split (by decide),
        bv64_off wk 640 64 704] at hm3; rw [hRwk]; exact fperm% hm3) ?_
    rintro _ m3 ⟨rfl, hm3⟩; fsteps_straight; rw [hRz, hRwk] at hm3
    have hj : bytes (wk + 960) k0 = bytes (wk + 960) (sha512 kbs) ⋆
        bytes (wk + 1024) (List.replicate 64 0) := by
      rw [show k0 = sha512 kbs ++ List.replicate 64 0 by
            dsimp only [k0, hmacNormalizeKey]; rw [ite_eq_left h128, sha512_length],
        bytes_append_sep _ _ _ (by simp [sha512_length]),
        show wk + 960 + BitVec.ofNat 64 (sha512 kbs).length = wk + 1024 by
          rw [sha512_length]; exact bv64_off wk 960 64 1024]
    obtain ⟨Rwk2, hRwk2⟩ : ∃ Rwk2, Rwk2 = array64 wk k512Words ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 := ⟨_, rfl⟩
    have hm3' : (bytes (wk + 960) k0 ⋆ Rwk2 ⋆ bytes key kbs ⋆ Rext) m3 := by
      rw [hj, hRwk2]; exact fperm% hm3
    rw [hRwk2] at hm3'; exact hJ m3 (fperm% hm3')
  · have hk128 : kbs.length ≤ 128 := by
      dsimp only [BitVec.ult] at hle; rw [decide_eq_false_iff_not, ← hklen] at hle
      exact Nat.le_of_not_lt hle
    obtain ⟨R1, hR1⟩ : ∃ R1, R1 = array64 wk k512Words ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 ⋆ Rext := ⟨_, rfl⟩
    have hm2' : (bytes (wk + 960) (List.replicate 128 0) ⋆ bytes key kbs ⋆ R1) m2 := by
      rw [hR1]; exact fperm% hm2
    refine wp_copyBytesK (wk + 960) key klen _ (List.replicate 128 0) kbs m2
      (by rw [List.length_replicate, ← hklen]; exact hk128) (by rw [← hklen]; exact Nat.le_refl _)
      (by simp) (by rw [hklen]; exact Nat.le_of_lt klen.isLt) hm2' fun m3 hm3 => by
      fsteps_straight; rw [hR1] at hm3
      rw [show kbs.take klen.toNat ++ (List.replicate 128 0).drop klen.toNat = k0 by
        dsimp only [k0, hmacNormalizeKey]
        rw [ite_eq_right (Nat.not_lt.mpr hk128), ← hklen, List.take_length,
          List.drop_replicate]] at hm3
      exact hJ m3 (fperm% hm3)

/-- Specification for `hmac_sha512(out, key, klen, msg, mlen, wk)` (compat `region`). -/
@[expose] public def hmacSha512Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, wk, ()) m Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ kbs mbs R, kbs.length = klen.toNat ∧ mbs.length = mlen.toNat ∧
        (region out 64 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ region wk hmacWorkBytes ⋆ R) m ∧
        ∀ m', (bytes out (hmacSha512 kbs mbs) ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
          region wk hmacWorkBytes ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

/-- Strengthened wiped specification for `hmac_sha512` (`OPENSSL_cleanse` on 1152B `work`). -/
@[expose] public def hmacSha512WipedSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, wk, ()) m Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ kbs mbs R, kbs.length = klen.toNat ∧ mbs.length = mlen.toNat ∧
        (region out 64 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ region wk hmacWorkBytes ⋆ R) m ∧
        ∀ m', (bytes out (hmacSha512 kbs mbs) ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
          bytes wk (List.replicate hmacWorkBytes 0) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

public theorem hmacSha512Wiped_wp {Γ : Env}
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hIv : Γ.Has "sha512_init_iv" sha512InitIvSpec)
    (hCw : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hBlk : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec)
    (hFin : Γ.Has "sha512_finalize_tail" sha512FinalizeTailSpec)
    (hStore : Γ.Has "sha512_store_be" sha512StoreBeSpec)
    (hHashK : Γ.Has "sha512_hash_k" sha512HashKSpec)
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec) :
    ∀ xs m Q X, hmacSha512WipedSpec xs m Q X → Func.wp Γ hmacSha512Fn.body xs m Q X := by
  rintro ⟨out, key, klen, msg, mlen, wk, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hmacSha512Fn]; fsteps_straight
  refine ⟨fun hkge => ?_, fun hklt => ?_⟩
  · fsteps_straight; have hno : ¬ (klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes) :=
      fun h => (bv64_ule_maxMsg klen).1 hkge h.1
    rwa [hmacSha512WipedSpec, ite_eq_right hno] at hspec
  · fsteps_straight; refine ⟨fun hmge => ?_, fun hmlt => ?_⟩
    · fsteps_straight; have hno : ¬ (klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes) :=
        fun h => (bv64_ule_maxMsg mlen).1 hmge h.2
      rwa [hmacSha512WipedSpec, ite_eq_right hno] at hspec
    · have hkok := (bv64_ule_maxMsg klen).2 hklt; have hmok := (bv64_ule_maxMsg mlen).2 hmlt
      rw [hmacSha512WipedSpec, ite_eq_left ⟨hkok, hmok⟩] at hspec
      rcases hspec with ⟨kbs, mbs, R, hklen, hmlen, hm, hQ⟩
      rw [region_hmacWorkBytes wk] at hm
      obtain ⟨Rext, hRext⟩ : ∃ Rext, Rext = region (wk + 1088) 64 ⋆ region out 64 ⋆
        bytes msg mbs ⋆ R := ⟨_, rfl⟩
      obtain ⟨R0, hR0⟩ : ∃ R0, R0 = region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
        region (wk + 960) 128 ⋆ bytes key kbs ⋆ Rext := ⟨_, rfl⟩
      refine wp_initK_call hInitK wk R0 (by rw [hR0, hRext]; exact fperm% hm)
        fun m1 hm1 => ?_
      fsteps_straight; rw [hR0] at hm1
      obtain ⟨Rz, hRz⟩ : ∃ Rz, Rz = array64 wk k512Words ⋆ region (wk + 640) 64 ⋆
        region (wk + 704) 256 ⋆ bytes key kbs ⋆ Rext := ⟨_, rfl⟩
      obtain ⟨k0Init, hk0Init_len, hsp2_b⟩ := sep_region_to_bytes (a := wk + 960) (R := Rz)
        (by rw [hRz]; exact fperm% hm1)
      refine wp_zeroU64K (wk + 960) 16#64 _ k0Init m1 (by simp [hk0Init_len])
        (by simp [hk0Init_len]) hsp2_b fun m2 hm2 => ?_
      fsteps_straight; let k0 := hmacNormalizeKey kbs
      have hk0_len : k0.length = 128 := hmacNormalizeKey_length kbs
      have hm2_z : (bytes (wk + 960) (List.replicate 128 0) ⋆ array64 wk k512Words ⋆
          region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ bytes key kbs ⋆ Rext) m2 := by
        rw [show 8 * (16#64 : BitVec 64).toNat = 128 from rfl,
          List.drop_eq_nil_of_le (hk0Init_len ▸ Nat.le_refl 128), List.append_nil, hRz] at hm2
        exact fperm% hm2
      refine wp_join0 (fun mj => (array64 wk k512Words ⋆ bytes (wk + 960) k0 ⋆ region (wk + 640)
          64 ⋆ region (wk + 704) 256 ⋆ bytes key kbs ⋆ Rext) mj) (fun _ mj hmj => ?_)
        (fun _ hJ => hmac_norm_key_wp hHashK rfl hkok hklen hm2_z hJ)
      fsteps_straight; rw [hRext] at hmj
      rw [show (ipadWord64 : BitVec 64) = repByteWord64 0x36 by decide]
      refine wp_hmac_pad_compress hIv hCw (pad := 0x36) (R := region (wk + 1088) 64 ⋆ region out 64
        ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R) hk0_len (fperm% hmj)
        fun sI m3 hsI hm3 => ?_
      fsteps_straight; let R_in := bytes (wk + 960) k0 ⋆ region out 64 ⋆ bytes key kbs ⋆ R
      refine wp_sha512_stream_k hBlk hFin hStore (out := wk + 1088) (st := wk + 640)
        (wk256 := wk + 704) (s0 := sI) (tot := mlen + 128#64) (pfxLen := 128) (R := R_in) hmlen
        (by rw [BitVec.toNat_add, ← hmlen, show (128#64 : BitVec 64).toNat = 128 from rfl]
            exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right (hmlen ▸ hmok) 128)
              (d_true rfl)))
        (fperm% [R_in] hm3) fun stIn m5 hstIn hm5 => ?_
      fsteps_straight
      let R_st := region (wk + 704) 256 ⋆ bytes (wk + 1088) stIn.toBytesBE ⋆ bytes msg mbs ⋆
        array64 wk k512Words ⋆ R_in
      have hm5_st := sep_array64_to_region (a := wk + 640) (xs := stIn.toList) (n := 8)
        (state512_toList_length stIn) (R := R_st) (by decide)
        (fperm% [R_st, R_in] hm5)
      rw [show (8 * 8 : Nat) = 64 by decide] at hm5_st
      rw [show (opadWord64 : BitVec 64) = repByteWord64 0x5c by decide]
      refine wp_hmac_pad_compress hIv hCw (pad := 0x5c) (R := bytes (wk + 1088) stIn.toBytesBE ⋆
          region out 64 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R) hk0_len
        (by dsimp only [R_st, R_in] at hm5_st; exact fperm% hm5_st)
        fun sO m6 hsO hm6 => ?_
      fsteps_straight; have hin_len : stIn.toBytesBE.length = 64 := State512.toBytesBE_length stIn
      have hdiv0 : stIn.toBytesBE.length / 128 = 0 := Nat.div_eq_of_lt (by rw [hin_len]; decide)
      have hnt : bytes (wk + 1088)
          (stIn.toBytesBE.take (128 * (stIn.toBytesBE.length / 128))) = emp := by
        rw [hdiv0, Nat.mul_zero, List.take_zero]; unfold bytes; rw [← eq_nil_At]
      have hm6_fin : (array64 (wk + 640) sO.toList ⋆ bytes (wk + 1088) (stIn.toBytesBE.drop
          (128 * (stIn.toBytesBE.length / 128))) ⋆ array64 wk k512Words ⋆ region (wk + 704)
          finalizeWorkBytes ⋆ (bytes (wk + 1088) (stIn.toBytesBE.take
            (128 * (stIn.toBytesBE.length / 128))) ⋆ region out 64 ⋆ (bytes (wk + 960) k0 ⋆
              bytes key kbs ⋆ bytes msg mbs ⋆ R))) m6 := by
        rw [hdiv0, Nat.mul_zero, List.drop_zero] at *; rw [hnt]; exact fperm% hm6
      refine wp_sha512_fin_store hFin hStore (out := out) (pfxLen := 128) (tot := 192#64) (s1 := sO)
        (bs := stIn.toBytesBE) (R := bytes (wk + 960) k0 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R)
        (by rw [hdiv0]; simp) (by rw [hdiv0, Nat.mul_zero, List.drop_zero, hin_len]; rfl)
        (by rw [hdiv0, Nat.mul_zero, List.drop_zero, hin_len]; decide) (by rw [hin_len]; decide)
        (by rw [hin_len]; decide) hm6_fin fun stOut m7 hstOut hm7 => ?_
      have hin_s := sha512Stream_eq (xorPad k0 0x36) mbs (by simp [xorPad, hk0_len])
      have hout_s := sha512Stream_eq (xorPad k0 0x5c) stIn.toBytesBE (by simp [xorPad, hk0_len])
      dsimp only at hin_s hout_s
      rw [show (xorPad k0 0x36).length = 128 by simp [xorPad, hk0_len],
        show (128 : Nat) / 128 = 1 by decide] at hin_s
      rw [show (xorPad k0 0x5c).length = 128 by simp [xorPad, hk0_len],
        show (128 : Nat) / 128 = 1 by decide, hin_len] at hout_s
      have hdigest : stOut.toBytesBE = hmacSha512 kbs mbs := by
        have hc1 : sha512CompressBlocks 1 initState512 (xorPad k0 0x36) 0 = sI := hsI ▸ rfl
        have hc2 : sha512CompressBlocks 1 initState512 (xorPad k0 0x5c) 0 = sO := hsO ▸ rfl
        have hi : stIn.toBytesBE = sha512 (xorPad k0 0x36 ++ mbs) := by
          rw [hstIn, Nat.add_comm mbs.length 128, ← hc1]; exact hin_s
        have ho : stOut.toBytesBE = sha512 (xorPad k0 0x5c ++ stIn.toBytesBE) := by
          rw [hstOut, show (128 * (stIn.toBytesBE.length / 128)) = 0 by rw [hin_len],
            List.drop_zero, hin_len]
          rw [show (64 : Nat) / 128 = 0 by decide, Nat.mul_zero, List.drop_zero] at hout_s
          rw [show (64 : Nat) + 128 = 128 + 64 by decide, ← hc2]; exact hout_s
        rw [ho, hi]; rfl
      rw [hdigest] at hm7
      have hm7_w := hmac_teardown_wk (wk := wk) (state512_toList_length stOut) hk0_len hin_len
        (R := bytes out (hmacSha512 kbs mbs) ⋆ bytes msg mbs ⋆ bytes key kbs ⋆ R)
        (fperm% hm7)
      refine stepMemzero512_wp hZero (n := hmacWorkBytes) rfl
        (R := bytes out (hmacSha512 kbs mbs) ⋆ bytes msg mbs ⋆ bytes key kbs ⋆ R)
        hm7_w fun m8 hm8 => ?_
      fsteps_straight; exact hQ m8 (fperm% hm8)

public theorem hmacSha512_wp {Γ : Env}
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hIv : Γ.Has "sha512_init_iv" sha512InitIvSpec)
    (hCw : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hBlk : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec)
    (hFin : Γ.Has "sha512_finalize_tail" sha512FinalizeTailSpec)
    (hStore : Γ.Has "sha512_store_be" sha512StoreBeSpec)
    (hHashK : Γ.Has "sha512_hash_k" sha512HashKSpec)
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec) :
    ∀ xs m Q X, hmacSha512Spec xs m Q X → Func.wp Γ hmacSha512Fn.body xs m Q X := by
  rintro ⟨out, key, klen, msg, mlen, wk, ⟨⟩⟩ m Q X hspec
  refine hmacSha512Wiped_wp hInitK hIv hCw hBlk hFin hStore hHashK hZero _ m Q X ?_
  dsimp only [hmacSha512WipedSpec, hmacSha512Spec] at hspec ⊢
  by_cases hok : klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec ⊢; rcases hspec with ⟨kbs, mbs, R, hklen, hmlen, hm, hQ⟩
    refine ⟨kbs, mbs, R, hklen, hmlen, hm, fun m' hm' => hQ m' ?_⟩
    have hr := sep_bytes_to_region (a := wk) (n := hmacWorkBytes)
      (R := bytes out (hmacSha512 kbs mbs) ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R)
      List.length_replicate (fperm% hm')
    exact fperm% hr
  · rw [ite_eq_right hok] at hspec ⊢; exact hspec

/-- Specification for `hkdf_extract_sha512(prk, salt, slen, ikm, ilen, wk)`. -/
@[expose] public def hkdfExtractSha512Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, wk, ()) m Q _ =>
    if slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes then ∃ sbs ibs R, sbs.length =
      slen.toNat ∧ ibs.length = ilen.toNat ∧ (region prk 64 ⋆ bytes salt sbs ⋆ bytes ikm ibs ⋆
      region wk hmacWorkBytes ⋆ R) m ∧ ∀ m', (bytes prk (hkdfExtractSha512 sbs ibs) ⋆
      bytes salt sbs ⋆ bytes ikm ibs ⋆ region wk hmacWorkBytes ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
public theorem hkdfExtractSha512_wp {Γ : Env} (hHmac : Γ.Has "hmac_sha512" hmacSha512Spec) :
    ∀ xs m Q X, hkdfExtractSha512Spec xs m Q X → Func.wp Γ hkdfExtractSha512Fn.body xs m Q X := by
  rintro ⟨prk, salt, slen, ikm, ilen, wk, ⟨⟩⟩ m Q X hspec; dsimp only [Func.wp, hkdfExtractSha512Fn]
  refine wp_call_has hHmac (fun r m' => Q r m') ?_ (fun r m' hr => hr)
  dsimp only [vals, Arg.val]
  simpa [hkdfExtractSha512Spec, hmacSha512Spec, hkdfExtractSha512_eq_hmacSha512] using hspec

namespace Detail

public theorem loadVal_region_u8 {a : BitVec 64} {len i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) : ∃ v : BitVec 8, loadVal m i8
    (a + BitVec.ofNat 64 i) = some v :=
  let ⟨_, hbs, h⟩ := sep_region_to_bytes hm; ⟨_, loadVal_bytes_u8 (hbs ▸ hi) (hbs ▸ hle) h⟩
public theorem store_region_u8 {a : BitVec 64} {len i : Nat} (v : BitVec 8) {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i < len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) : storeOk m i8 (a
    + BitVec.ofNat 64 i) ∧ (region a len ⋆ R) (storeMem m i8 (a + BitVec.ofNat 64 i) v) := by
  obtain ⟨bs, hbs, h⟩ := sep_region_to_bytes hm
  have hst := store_bytes_u8 v (hbs ▸ hi) (hbs ▸ hle) h
  exact ⟨hst.1, sep_bytes_to_region (bs := bs.set i _) (by simp [hbs]) hst.2⟩
public theorem loadVal_region_u64 {a : BitVec 64} {len off : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hoff : off + 8 ≤ len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) : ∃ v :
    BitVec 64, loadVal m i64 (a + BitVec.ofNat 64 off) = some v :=
  let ⟨_, hbs, h⟩ := sep_region_to_bytes hm; ⟨_, loadVal_bytes_u64 (hbs ▸ hoff) (hbs ▸ hle) h⟩
public theorem store_region_u64 {a : BitVec 64} {len off : Nat} (v : BitVec 64) {R : Mem 64 →
    Prop} {m : Mem 64} (hoff : off + 8 ≤ len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    storeOk m i64 (a + BitVec.ofNat 64 off) ∧ (region a len ⋆ R) (storeMem m i64 (a + BitVec.ofNat
    64 off) v) := by
  obtain ⟨bs, hbs, h⟩ := sep_region_to_bytes hm
  have hst := store_bytes_u64 v (hbs ▸ hoff) (hbs ▸ hle) h
  exact ⟨hst.1, sep_bytes_to_region (by
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_take_of_le (Nat.le_trans (Nat.le_add_right off 8) (hbs ▸ hoff)),
      List.length_drop, hbs]
    exact Nat.add_sub_of_le hoff) hst.2⟩

end Detail

end LeanQbe.T.Examples.Crypto.Sha512
