/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.Spec
public import LeanQbe.T.Examples.Crypto.Sha512.Program
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas
import Kraken.Mem

/-!
# Verified Constant-Time Proofs for FIPS 180-4 SHA-512 & RFC 2104 HMAC (`Sha512.Proofs`)
Proves (`≤ std3`, `0` sorry, `0` warnings): pure bit/schedule/padding eq, `Func.Wf` &
`ModuleOk sha512Env sha512Mod`, `FastInterp.Spec6At sha512_fi_exec`, and DOIT CT (`ObsSem.ct`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512

open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open Std.ExtHashMap

/-! ## 1. Pure BitVec, Endianness, Rolling Schedule, & Padding Equivalence -/

private theorem k512Imm_eq_fin : ∀ i : Fin 80, k512Imm i.1 = k512 i.1 := by decide

/-- Pattern-matched `k512Imm t` equals `Spec.k512 t` for all `t < 80`. -/
public theorem k512Imm_eq {t : Nat} (ht : t < 80) : k512Imm t = k512 t := k512Imm_eq_fin ⟨t, ht⟩

private theorem getLsbD_bswapBits_go (x : BitVec 64) :
    ∀ n i, i < 8 * n → n ≤ 8 →
      (bswapBits.go x n).getLsbD i = x.getLsbD (8 * (n - 1 - i / 8) + i % 8)
  | 0, _, _, _ => by omega
  | n + 1, i, hi, hn => by
    rw [bswapBits.go.eq_2, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · simp [h8, show i / 8 = 0 by omega, show i % 8 = i by omega]
    · have ih := getLsbD_bswapBits_go x n (i - 8) (by omega) (by omega)
      simp only [h8, ↓reduceIte]; rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega,
        show i % 8 = (i - 8) % 8 by omega]; congr 1; omega
theorem getLsbD_bswapBits64 (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (bswapBits x).getLsbD i = x.getLsbD (8 * (7 - i / 8) + i % 8) := by
  rw [bswapBits]; simpa [BitVec.getLsbD_setWidth, hi] using getLsbD_bswapBits_go x 8 i hi (by omega)
public theorem bv64_ule_maxMsg (x : BitVec 64) :
    ((BitVec.ofNat 64 maxMsgBytes).ule x = true → ¬ x.toNat < maxMsgBytes) ∧
      ((BitVec.ofNat 64 maxMsgBytes).ule x = false → x.toNat < maxMsgBytes) := by
  have hm : (BitVec.ofNat 64 maxMsgBytes).toNat = maxMsgBytes := by decide
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> dsimp only [BitVec.ule] at h <;> rw [hm] at h <;>
    simp_all <;> omega

theorem bswapBits_packLE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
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
    rw [getLsbD_bswapBits64 v (8 * k + j) (by omega), show (8 * k + j) / 8 = k by omega,
      show (8 * k + j) % 8 = j by omega]; congr 1; omega
  dsimp only [u64ToBytesBE]; simp only [List.cons.injEq, and_true]
  exact ⟨by simpa using hs 0 (by decide), by simpa using hs 1 (by decide),
    by simpa using hs 2 (by decide), by simpa using hs 3 (by decide),
    by simpa using hs 4 (by decide), by simpa using hs 5 (by decide),
    by simpa using hs 6 (by decide), by simpa using hs 7 (by decide)⟩
theorem repByteWord64_ipad : repByteWord64 0x36 = ipadWord64 := by decide
theorem repByteWord64_opad : repByteWord64 0x5c = opadWord64 := by decide
private theorem toBytes1_bv8 (x : BitVec 8) : Int.toBytes 1 x.toInt = [⟨x⟩] := by revert x; decide
theorem loadVal_bytes_u8 {base : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : loadVal m i8 (base + BitVec.ofNat 64 i) = some bs[i].toBitVec :=
  by simpa using loadu8_At hi hlen hm
theorem store_bytes_u8 {base : BitVec 64} {bs : List UInt8} {i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
      (bytes base (bs.set i ⟨v⟩) ⋆ R) (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  have hcat : bs = bs.take i ++ ([bs[i]] ++ bs.drop (i + 1)) := by
    conv => lhs; rw [← List.take_append_drop i bs, List.drop_eq_getElem_cons hi,
      ← List.singleton_append]
  have htake : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hdrop : (bs.drop (i + 1)).length = bs.length - (i + 1) := List.length_drop
  unfold bytes at hm ⊢; have hm1 := hm; conv at hm1 => arg 1; rw [hcat]
  rw [Mem.At_append_sep _ _ base (by simp [htake]; omega),
    Mem.At_append_sep _ _ _ (by simp [hdrop]; omega), htake] at hm1
  have hm_focus : (Eq ([bs[i]].At (base + BitVec.ofNat 64 i)) ⋆ (Eq ((bs.take i).At base) ⋆
      Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + BitVec.ofNat 64 1)) ⋆ R)) m :=
    sep_cast hm1 (by ac_rfl)
  refine ⟨⟨_, Mem.loadInt_sep [bs[i]] _ 1 _ m hm_focus rfl (by decide)⟩, ?_⟩
  have hst := Mem.storeInt_sep (base + BitVec.ofNat 64 i) 1 [bs[i]] _ m ⟨hm_focus, rfl⟩
    ((toBits i8 v).setWidth 8).toInt
  rw [show (toBits i8 v).setWidth 8 = v from rfl, toBytes1_bv8 v] at hst
  change (Eq ((bs.set i ⟨v⟩).At base) ⋆ R) (storeMem m i8 (base + BitVec.ofNat 64 i) v)
  have hset : bs.set i ⟨v⟩ = bs.take i ++ ([⟨v⟩] ++ bs.drop (i + 1)) := by
    apply List.ext_getElem?; intro k; by_cases hlt : k < i
    · simp [List.getElem?_set_ne (by omega : i ≠ k),
        List.getElem?_append_left (by rw [htake]; exact hlt), List.getElem?_take_of_lt hlt]
    · by_cases heq : k = i
      · subst heq; simp [List.getElem?_set_self hi, htake]
      · rw [List.getElem?_set_ne (by omega : i ≠ k),
          List.getElem?_append_right (by rw [htake]; omega), htake,
          show k - i = (k - i - 1) + 1 by omega]
        change bs[k]? = (⟨v⟩ :: bs.drop (i + 1))[(k - i - 1) + 1]?
        rw [List.getElem?_cons_succ, List.getElem?_drop, show i + 1 + (k - i - 1) = k by omega]
  rw [hset, Mem.At_append_sep _ _ base (by simp [htake]; omega),
    Mem.At_append_sep _ _ _ (by simp [hdrop]; omega), htake]; exact sep_cast hst (by ac_rfl)
theorem loadVal_bytes_u64_readU64BE {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : ∃ v : BitVec 64,
      loadVal m i64 (base + BitVec.ofNat 64 off) = some v ∧ bswapBits v = readU64BE bs off := by
  refine ⟨_, loadVal_bytes_u64 hoff hlen hm, ?_⟩; rw [bswapBits_packLE]
  have hget : ∀ k (hk : off + k < bs.length), bs.getD (off + k) 0 = bs[off + k]'hk :=
    fun k hk => by simp [List.getD, List.getElem?_eq_getElem hk]
  have h0 : bs.getD off 0 = bs[off]'(by omega) := by simpa using hget 0 (by omega)
  dsimp only [readU64BE]; rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
theorem store_bytes_u64_be {base : BitVec 64} {bs : List UInt8} {off : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : storeOk m i64 (base + BitVec.ofNat 64 off) ∧ (bytes base
      (bs.take off ++ u64ToBytesBE v ++ bs.drop (off + 8)) ⋆ R) (storeMem m i64 (base +
      BitVec.ofNat 64 off) (bswapBits v)) := by
  simpa only [storeLE_bswapBits_eq_u64ToBytesBE v] using store_bytes_u64 (bswapBits v) hoff hlen hm
theorem store_bytes_u64_zero {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) : storeOk m i64 (base + BitVec.ofNat 64 off) ∧ (bytes base
      (bs.take off ++ List.replicate 8 0 ++ bs.drop (off + 8)) ⋆ R) (storeMem m i64 (base +
      BitVec.ofNat 64 off) 0#64) := by
  simpa only [storeLE_zero_eq_rep8] using store_bytes_u64 0#64 hoff hlen hm
theorem store_bytes_u64_xorPad {dst src : BitVec 64} {dbs sbs : List UInt8} {off : Nat}
    (pad : UInt8) {R : Mem 64 → Prop} {m : Mem 64} (hd : off + 8 ≤ dbs.length)
    (hs : off + 8 ≤ sbs.length) (hdlen : dbs.length ≤ 2 ^ 64) (hslen : sbs.length ≤ 2 ^ 64)
    (hm : (bytes dst dbs ⋆ bytes src sbs ⋆ R) m) :
    ∃ v : BitVec 64, loadVal m i64 (src + BitVec.ofNat 64 off) = some v ∧ storeOk m i64 (dst +
      BitVec.ofNat 64 off) ∧ (bytes dst (dbs.take off ++ ((sbs.drop off).take 8).map (· ^^^ pad) ++
      dbs.drop (off + 8)) ⋆ bytes src sbs ⋆ R) (storeMem m i64 (dst + BitVec.ofNat 64 off) (v ^^^
      repByteWord64 pad)) := by
  have hms : (bytes src sbs ⋆ (bytes dst dbs ⋆ R)) m := sep_cast hm (by ac_rfl)
  let w : BitVec 64 := BitVec.ofNat 64 sbs[off].toNat |||
    BitVec.ofNat 64 sbs[off + 1].toNat <<< 8 ||| BitVec.ofNat 64 sbs[off + 2].toNat <<< 16 |||
    BitVec.ofNat 64 sbs[off + 3].toNat <<< 24 ||| BitVec.ofNat 64 sbs[off + 4].toNat <<< 32 |||
    BitVec.ofNat 64 sbs[off + 5].toNat <<< 40 ||| BitVec.ofNat 64 sbs[off + 6].toNat <<< 48 |||
    BitVec.ofNat 64 sbs[off + 7].toNat <<< 56
  have hld : loadVal m i64 (src + BitVec.ofNat 64 off) = some w := loadVal_bytes_u64 hs hslen hms
  have hst := store_bytes_u64 (off := off) (w ^^^ repByteWord64 pad) hd hdlen
    (sep_cast hm (by ac_rfl) : (bytes dst dbs ⋆ (bytes src sbs ⋆ R)) m)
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
  rw [hslice]; exact ⟨w, hld, hst.1, sep_cast hst.2 (by ac_rfl)⟩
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
  rw [region_split hle] at hm; exact sep_cast hm (by ac_rfl)
public theorem sep_region_merge {a : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n1 + n2 ≤ 2 ^ 64) (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ R) m) :
    (region a (n1 + n2) ⋆ R) m := by
  have hm' : ((region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) ⋆ R) m := sep_cast hm (by ac_rfl)
  rw [← region_split hle] at hm'; exact hm'
@[expose] public def k512Words : List (BitVec 64) := List.ofFn (fun i : Fin 80 => k512 i.1)
public theorem k512Words_length : k512Words.length = 80 := by simp [k512Words]
public theorem k512Words_getElem {t : Nat} (ht : t < 80) :
    k512Words[t]'(by simp [k512Words, ht]) = k512 t := by simp only [k512Words, List.getElem_ofFn]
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
  intro st' hk; dsimp only [sha512Round1K]; t_wp_unfold; rw [bv64_ch_xor, bv64_maj_xor]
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
    hk ks m hlen (fun j _ => by simp only [show ¬ (t ≤ j ∧ j < t + 0) by omega, ↓reduceIte]) hm
  | n + 1, t, ks, m, hle, hlen, hm, hk => by
    dsimp only [initKRangeK]; rw [op2_eq_mk, wp_let_add_eq]
    simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, Arg.val_var, Arg.val_imm]
    refine wp_store_array64 rfl (by omega) hm fun m' hm' => wp_initKRangeK kptr cont n (t + 1)
      (ks.set t (k512Imm t)) m' (by omega) (by simp [hlen]) hm' fun ks' m'' hlen' hupd hm'' =>
        hk ks' m'' hlen' (fun j hj => by
          rw [hupd j hj]; by_cases h1 : t + 1 ≤ j ∧ j < t + 1 + n
          · simp [h1, show t ≤ j ∧ j < t + (n + 1) by omega]
          · by_cases heq : j = t
            · subst heq; simp only [show ¬ (j + 1 ≤ j ∧ j < j + 1 + n) by omega, ↓reduceIte,
                show j ≤ j ∧ j < j + (n + 1) by omega, List.getElem_set_self]
              exact k512Imm_eq (by omega)
            · simp [h1, show ¬ (t ≤ j ∧ j < t + (n + 1)) by omega,
                List.getElem_set_ne (by omega : t ≠ j)]) hm''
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
      ml) (fun J hJ => by t_wp_unfold; exact hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  t_wp_unfold; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi count.isLt
  have hult := bv64_ult_iff (c := count) hlt264
  refine ⟨fun hc => ?_, fun hc => by obtain rfl : i = count.toNat := by have := hult.2 hc; omega
                                     exact hB ml hml⟩
  have hlt : i < count.toNat := hult.1 hc
  have hlen_cur : (List.replicate (8 * i) 0 ++ bs.drop (8 * i)).length = bs.length := by
    simp only [List.length_append, List.length_replicate, List.length_drop]; omega
  have hst := store_bytes_u64_zero (base := dst) (bs := List.replicate (8 * i) 0 ++ bs.drop (8 * i))
    (off := 8 * i) (by rw [hlen_cur]; omega) (by rw [hlen_cur]; exact hlen) hml
  have hstep : (List.replicate (8 * i) 0 ++ bs.drop (8 * i)).take (8 * i) ++ List.replicate 8 0 ++
      (List.replicate (8 * i) 0 ++ bs.drop (8 * i)).drop (8 * i + 8) =
      List.replicate (8 * (i + 1)) 0 ++ bs.drop (8 * (i + 1)) := by
    rw [list_chunk8_replace _ _ _ _ List.length_replicate, ← replicate_add, List.drop_drop]
    congr 2 <;> omega
  rw [hstep] at hst; rw [bv64_toNat_ofNat_lt hlt264, bv64_add1_eq hlt264]
  exact ⟨hst.1, ih (i + 1) _ (by omega) ⟨by omega, hst.2⟩⟩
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
    (fun J hJ => by t_wp_unfold; exact hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  t_wp_unfold; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi n.isLt
  have hult := bv64_ult_iff (c := n) hlt264
  refine ⟨fun hc => ?_, fun hc => by obtain rfl : i = n.toNat := by have := hult.2 hc; omega
                                     exact hB ml hml⟩
  have hlt : i < n.toNat := hult.1 hc
  have hcur_len : (sbs.take i ++ dbs.drop i).length = dbs.length := by
    simp [List.length_take, List.length_drop]; omega
  refine ⟨sbs[i].toBitVec, loadVal_bytes_u8 (base := src) (bs := sbs) (R := bytes dst (sbs.take i
    ++ dbs.drop i) ⋆ R) (by omega) hslen (sep_cast hml (by ac_rfl)), ?_⟩
  have hst := store_bytes_u8 (base := dst) (bs := sbs.take i ++ dbs.drop i) (i := i) sbs[i].toBitVec
    (R := bytes src sbs ⋆ R) (by rw [hcur_len]; omega) (by rw [hcur_len]; exact hdlen)
    (sep_cast hml (by ac_rfl))
  rw [show (⟨sbs[i].toBitVec⟩ : UInt8) = sbs[i] from rfl,
    list_copy_prefix_step dbs sbs i (by omega) (by omega)] at hst
  rw [bv64_add1_eq hlt264]; exact ⟨hst.1, ih (i + 1) _ (by omega) ⟨by omega, sep_cast hst.2 (by
    ac_rfl)⟩⟩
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
    (fun J hJ => by t_wp_unfold; exact hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  t_wp_unfold; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi (by decide)
  have hult := bv64_ult_iff (c := (16 : BitVec 64)) hlt264
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hlt : i < 16 := (show (16 : BitVec 64).toNat = 16 from rfl) ▸ hult.1 hc
    have hcur_len : ((sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)).length = 128 := by
      simp [List.length_take, List.length_drop, hs, hd]; omega
    rcases store_bytes_u64_xorPad (dst := dst) (src := src)
        (dbs := (sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)) (sbs := sbs) (off := 8 * i)
        pad (R := R) (by rw [hcur_len]; omega) (by rw [hs]; omega) (by rw [hcur_len]; decide)
        (by rw [hs]; decide) hml with ⟨v, hld, hok, hml'⟩
    rw [list_xorPad_prefix_step dbs sbs pad i hs hlt] at hml'
    rw [bv64_toNat_ofNat_lt hlt264, bv64_add1_eq hlt264]
    exact ⟨v, hld, hok, ih (i + 1) _ (by omega) ⟨by omega, hml'⟩⟩
  · obtain rfl : i = 16 := by
      have := hult.2 hc; rw [show (16 : BitVec 64).toNat = 16 from rfl] at this; omega
    rw [show (sbs.take 128).map (· ^^^ pad) ++ dbs.drop 128 = xorPad sbs pad by
      rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
      rfl] at hml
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
  obtain ⟨xs, hxs_len, hm0⟩ := sep_region_to_array64 (k := 8) (by decide) hm; t_wp_unfold
  have s := store8_array64 st xs initState512.h0 initState512.h1 initState512.h2 initState512.h3
    initState512.h4 initState512.h5 initState512.h6 initState512.h7 hxs_len hm0
  exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.1, hQ _ (by simpa [State512.toList] using s.2.2.2.2.2.2.2.2)⟩
@[expose] public def sha512StoreBeSpec : Spec [i64, i64] [] := fun (out, st, ()) m Q _ =>
  ∃ (s : State512) (R : Mem 64 → Prop), (region out 64 ⋆ array64 st s.toList ⋆ R) m ∧ ∀ m', (bytes
    out s.toBytesBE ⋆ array64 st s.toList ⋆ R) m' → Q () m'
public theorem sha512StoreBe_wp (Γ : Env) : ∀ xs m Q X, sha512StoreBeSpec xs m Q X → Func.wp Γ
    sha512StoreBeFn.body xs m Q X := by
  rintro ⟨out, st, ⟨⟩⟩ m Q X ⟨s, R, hm, hQ⟩
  obtain ⟨outBs, ho_len, hm0'⟩ := sep_region_to_bytes (R := array64 st s.toList ⋆ R) (sep_cast hm
    (by ac_rfl))
  have hm0 : (bytes out outBs ⋆ array64 st s.toList ⋆ R) m := sep_cast hm0' (by ac_rfl)
  have hsl : s.toList.length = 8 := by cases s; rfl
  dsimp only [Func.wp, sha512StoreBeFn]
  refine wp_join0 (fun ml => (bytes out s.toBytesBE ⋆ array64 st s.toList ⋆ R) ml)
    (fun _ ml hml => hQ ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => 8 - i)
    (fun i ml => i ≤ 8 ∧ (bytes out ((s.toList.take i).flatMap u64ToBytesBE ++
      outBs.drop (8 * i)) ⋆ array64 st s.toList ⋆ R) ml)
    (fun J hJ => by t_wp_unfold; exact hJ 0 m ⟨Nat.zero_le _, by simpa using hm0⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  t_wp_unfold; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi (by decide)
  have hult := bv64_ult_iff (c := (8 : BitVec 64)) hlt264; refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hlt : i < 8 := (show (8 : BitVec 64).toNat = 8 from rfl) ▸ hult.1 hc
    have hcur_len : ((s.toList.take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)).length = 64 := by
      rw [List.length_append, flatMap_u64ToBytesBE_length, List.length_take, List.length_drop,
        hsl, ho_len]; omega
    rw [bv64_toNat_ofNat_lt hlt264]
    refine ⟨s.toList[i]'(by omega), load_array64 st _ s.toList i rfl (by omega)
      (R := bytes out _ ⋆ R) (sep_cast hml (by ac_rfl)), ?_⟩
    have hst := store_bytes_u64_be (base := out) (off := 8 * i) (s.toList[i]'(by omega))
      (bs := (s.toList.take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i))
      (R := array64 st s.toList ⋆ R) (by rw [hcur_len]; omega) (by rw [hcur_len]; decide)
      (sep_cast hml (by ac_rfl))
    rw [show (List.take (8 * i) (List.flatMap u64ToBytesBE (List.take i s.toList) ++ List.drop
        (8 * i) outBs) ++ u64ToBytesBE s.toList[i] ++ List.drop (8 * i + 8) (List.flatMap
        u64ToBytesBE (List.take i s.toList) ++ List.drop (8 * i) outBs)) = List.flatMap
        u64ToBytesBE (List.take (i + 1) s.toList) ++ List.drop (8 * (i + 1)) outBs
      from list_storeBe_step outBs s i hlt] at hst
    rw [bv64_add1_eq hlt264]
    exact ⟨hst.1, ih (i + 1) _ (by omega) ⟨by omega, sep_cast hst.2 (by ac_rfl)⟩⟩
  · have heq : i = 8 := by
      have := hult.2 hc; rw [show (8 : BitVec 64).toNat = 8 from rfl] at this; omega
    subst heq; rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
      List.append_nil, ← state512_toBytesBE_eq_flatMap] at hml; exact hB ml hml
private theorem bswapBits_bswapBits (x : BitVec 64) : bswapBits (bswapBits x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have hb : 8 * (7 - i / 8) + i % 8 < 64 := by omega
  rw [getLsbD_bswapBits64 _ _ hi, getLsbD_bswapBits64 _ _ hb, show (8 * (7 - i / 8) + i % 8) / 8 =
    7 - i / 8 by omega, show (8 * (7 - i / 8) + i % 8) % 8 = i % 8 by omega]; congr 1; omega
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
    (hwt : sha512Round (k512Words[i]'(by rw [k512Words_length]; omega)) wt (rollingState s b i) =
      rollingState s b (i + 1)) (hlt : i + 1 < limit → Jloop (BitVec.ofNat 64 (i + 1),
      (rollingState s b (i + 1)).h0, (rollingState s b (i + 1)).h1, (rollingState s b (i + 1)).h2,
      (rollingState s b (i + 1)).h3, (rollingState s b (i + 1)).h4, (rollingState s b (i + 1)).h5,
      (rollingState s b (i + 1)).h6, (rollingState s b (i + 1)).h7, ()) mm)
    (hge : i + 1 = limit → Jdone ((rollingState s b limit).h0, (rollingState s b limit).h1,
      (rollingState s b limit).h2, (rollingState s b limit).h3, (rollingState s b limit).h4,
      (rollingState s b limit).h5, (rollingState s b limit).h6, (rollingState s b limit).h7, ())
      mm) :
    wp Γ Q X (sha512Round1K (rollingState s b i).h0 (rollingState s b i).h1
      (rollingState s b i).h2 (rollingState s b i).h3 (rollingState s b i).h4
      (rollingState s b i).h5 (rollingState s b i).h6 (rollingState s b i).h7
      (k512Words[i]'(by rw [k512Words_length]; omega)) wt fun a' b' c' d' e' f' g' h' =>
        .let_ (op2 (.add i64) (.var (BitVec.ofNat 64 i)) (.imm 1)) fun (nx, _) =>
        .let_ (op2 (.cmp .ult i64 .bool rfl) (.var nx) (.imm c)) fun (more, _) =>
        .jnz (.var more) (.jump Jloop (.var nx, .var a', .var b', .var c', .var d',
            .var e', .var f', .var g', .var h', ()))
          (.jump Jdone (.var a', .var b', .var c', .var d',
            .var e', .var f', .var g', .var h', ()))) mm := by
  subst hc; refine wp_sha512Round1K _ _ _ _ _ _ _ _ _ _ _ ?_
  t_wp_unfold; rw [hwt, bv64_add1_eq (Nat.lt_trans hi (by omega))]
  have hult := bv64_ult_iff (i := i + 1) (c := BitVec.ofNat 64 limit) (by omega)
  rw [bv64_toNat_ofNat_lt (by omega : limit < 2 ^ 64)] at hult
  exact ⟨fun h => hlt (hult.1 h), fun h => by
    have heq : i + 1 = limit := by have := hult.2 h; omega
    exact heq ▸ hge heq⟩

public theorem sha512CompressW_wp (Γ : Env) :
    ∀ xs m Q X, sha512CompressWSpec xs m Q X → Func.wp Γ sha512CompressWFn.body xs m Q X := by
  rintro ⟨st, blk, kptr, wptr, ⟨⟩⟩ m Q X ⟨s, bs, R, hbs, hm, hQ⟩
  let b := Block512.ofBytesBE bs; have hsl : s.toList.length = 8 := by cases s; rfl
  obtain ⟨ws0, hws0_len, hm_ws0⟩ := sep_region_to_array64 (by decide) (sep_cast hm (by ac_rfl) :
    (region wptr (8 * 16) ⋆ (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ R)) m)
  have hm0 : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr ws0 ⋆
    R) m := sep_cast hm_ws0 (by ac_rfl)
  have hm0_st : (array64 st s.toList ⋆ (bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr ws0 ⋆
    R)) m := sep_cast hm0 (by ac_rfl)
  have hl k off (hk : k < 8) hoff := load_array64 st (st + off) s.toList k hoff (by omega) hm0_st
  dsimp only [Func.wp, sha512CompressWFn]; t_wp_unfold
  refine ⟨s.h0, load_array64 st st s.toList 0 (by simp) (by simp [hsl]) hm0_st,
    s.h1, hl 1 8 (by decide) rfl, s.h2, hl 2 16 (by decide) rfl, s.h3, hl 3 24 (by decide) rfl,
    s.h4, hl 4 32 (by decide) rfl, s.h5, hl 5 40 (by decide) rfl, s.h6, hl 6 48 (by decide) rfl,
    s.h7, hl 7 56 (by decide) rfl, ?_⟩
  refine wp_join_group (fun (a, b0, c, d, e, f, g, h, ()) mm =>
      State512.mk a b0 c d e f g h = rollingState s b 16 ∧ ∃ wws, ∃ hwws : wws.length = 16,
        (∀ k (hk : k < 16), wws[k]'(hwws ▸ hk) = b.get k) ∧ (array64 st s.toList ⋆ bytes blk bs ⋆
          array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) mm) ?_ ?_
  · rintro M ⟨a, b0, c, d, e, f, g, h, ⟨⟩⟩ mm ⟨hm_st, wws0, hwws0, hget0, hmm⟩
    refine wp_join_group (fun (a, b0, c, d, e, f, g, h, ()) md =>
        State512.mk a b0 c d e f g h = rollingState s b 80 ∧ ∃ wws, wws.length = 16 ∧
          (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) md)
        ?_ ?_
    · rintro D ⟨da, db, dc, dd, de, df, dg, dh, ⟨⟩⟩ md ⟨hr_eq, wws, hwws, hmd⟩; t_wp_unfold
      have hs := store8_array64 st s.toList (s.h0 + da) (s.h1 + db) (s.h2 + dc) (s.h3 + dd)
        (s.h4 + de) (s.h5 + df) (s.h6 + dg) (s.h7 + dh) hsl (R := bytes blk bs ⋆
          array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) (sep_cast hmd (by ac_rfl))
      have hcomp : s.add ⟨da, db, dc, dd, de, df, dg, dh⟩ = sha512Compress s b := by
        rw [hr_eq.trans (rollingState_80 s b)]; exact sha512Compress_rolling_eq s b
      rw [show [s.h0 + da, s.h1 + db, s.h2 + dc, s.h3 + dd, s.h4 + de, s.h5 + df, s.h6 + dg,
          s.h7 + dh] = (s.add ⟨da, db, dc, dd, de, df, dg, dh⟩).toList from rfl, hcomp] at hs
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, hQ wws hwws _ (sep_cast hs.2.2.2.2.2.2.2.2 (by ac_rfl))⟩
    · intro D hD
      refine wp_while_state (fun i : Nat => let sr := rollingState s b i
          (BitVec.ofNat 64 i, sr.h0, sr.h1, sr.h2, sr.h3, sr.h4, sr.h5, sr.h6, sr.h7, ()))
        (fun i => 79 - i) (fun i ml => 16 ≤ i ∧ i < 80 ∧ ∃ ws, ∃ hlen : ws.length = 16,
          (∀ k (hk : k < 16), ws[(i + k) % 16]'(hlen.symm ▸ Nat.mod_lt _ (by decide : 0 < 16)) =
            (blockAt b (i - 16)).get k) ∧ (array64 st s.toList ⋆ bytes blk bs ⋆
              array64 kptr k512Words ⋆ array64 wptr ws ⋆ R) ml) ?_ ?_
      · intro J hJ; t_wp_unfold; simpa [hm_st.symm] using hJ 16 mm ⟨Nat.le_refl 16, by decide, wws0,
          hwws0, fun k hk => by simp only [show (16 + k) % 16 = k by omega]; exact hget0 k hk, hmm⟩
      · intro J i ml ⟨hi16, hi80, ws, hws_len, hws_get, hml⟩ ih; t_wp_unfold
        have hlt264 : i < 2 ^ 64 := Nat.lt_trans hi80 (by decide)
        have hml_w : (array64 wptr ws ⋆ (array64 st s.toList ⋆ bytes blk bs ⋆
            array64 kptr k512Words ⋆ R)) ml := sep_cast hml (by ac_rfl)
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
            (array64 st s.toList ⋆ bytes blk bs ⋆ R))) (storeMem ml i64 _ wnew) :=
          sep_cast hst_w.2 (by ac_rfl)
        refine ⟨_, hwld (i % 16) (hmod16 _) ha0,
          _, hwld ((i + 1) % 16) (hmod16 _) (bv64_ring_addr wptr (i := i) (k := 1) (by omega)),
          _, hwld ((i + 9) % 16) (hmod16 _) (bv64_ring_addr wptr (i := i) (k := 9) (by omega)),
          _, hwld ((i + 14) % 16) (hmod16 _) (bv64_ring_addr wptr (i := i) (k := 14) (by omega)),
          ?_⟩
        rw [ha0, hwnext_val, bv64_toNat_ofNat_lt hlt264]
        refine ⟨hst_w.1, _, load_array64 kptr (kptr + BitVec.ofNat 64 (8 * i)) k512Words i rfl
          (by rw [k512Words_length]; exact hi80) hm_k2, ?_⟩
        have hm_next : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆
            array64 wptr (ws.set (i % 16) wnew) ⋆ R) (storeMem ml i64 _ wnew) :=
          sep_cast hm_k2 (by ac_rfl)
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
            hm_next⟩) (fun _ => hD (_, _, _, _, _, _, _, _, ()) _ ⟨rfl, _, by simp [hws_len],
            hm_next⟩)
  · intro M hM
    refine wp_while_state (fun i : Nat => let sr := rollingState s b i
        (BitVec.ofNat 64 i, sr.h0, sr.h1, sr.h2, sr.h3, sr.h4, sr.h5, sr.h6, sr.h7, ()))
      (fun i => 15 - i) (fun i ml => i < 16 ∧ ∃ ws, ∃ hlen : ws.length = 16,
        (∀ k, k < i → ∀ hk16 : k < 16, ws[k]'(hlen ▸ hk16) = b.get k) ∧ (array64 st s.toList ⋆
          bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr ws ⋆ R) ml) ?_ ?_
    · intro J hJ; t_wp_unfold; exact hJ 0 m ⟨by decide, ws0, hws0_len, fun _ _ _ => by omega, hm0⟩
    · intro J i ml ⟨hi16, ws, hws_len, hws_get, hml⟩ ih; t_wp_unfold
      have hlt264 : i < 2 ^ 64 := Nat.lt_trans hi16 (by decide)
      obtain ⟨rwv, hld_b, hbswap⟩ := loadVal_bytes_u64_readU64BE (base := blk) (bs := bs)
        (off := 8 * i) (R := array64 st s.toList ⋆ array64 kptr k512Words ⋆ array64 wptr ws ⋆ R)
        (by omega) (by omega) (sep_cast hml (by ac_rfl))
      have hbw_eq : bswapBits rwv = b.get i := by
        rw [hbswap, block512_ofBytesBE_get bs 0 i hi16, Nat.zero_add]
      have hst_w := store_array64 wptr (wptr + BitVec.ofNat 64 (8 * i)) ws i (b.get i)
        (R := array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ R) rfl
        (by rw [hws_len]; exact hi16) (sep_cast hml (by ac_rfl))
      have hm_k2 : (array64 kptr k512Words ⋆ (array64 wptr (ws.set i (b.get i)) ⋆
          (array64 st s.toList ⋆ bytes blk bs ⋆ R))) (storeMem ml i64 _ (b.get i)) :=
        sep_cast hst_w.2 (by ac_rfl)
      rw [bv64_toNat_ofNat_lt hlt264]; refine ⟨rwv, hld_b, ?_⟩; rw [hbw_eq]
      refine ⟨hst_w.1, _, load_array64 kptr (kptr + BitVec.ofNat 64 (8 * i)) k512Words i rfl
        (by rw [k512Words_length]; omega) hm_k2, ?_⟩
      have hws_next : ∀ k, k < i + 1 → ∀ hk16 : k < 16,
          (ws.set i (b.get i))[k]'(by rw [List.length_set, hws_len]; exact hk16) = b.get k := by
        intro k hk hk16; by_cases hki : k = i
        · subst hki; simp
        · rw [List.getElem_set_ne (Ne.symm hki)]; exact hws_get k (by omega) hk16
      have hm_next : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆
          array64 wptr (ws.set i (b.get i)) ⋆ R) (storeMem ml i64 _ (b.get i)) :=
        sep_cast hm_k2 (by ac_rfl)
      refine wp_compressW_loop_tail hi16 (by decide) rfl (b.get i) (by
          rw [k512Words_getElem (by omega)]; dsimp only [rollingState]; rw [blockAt_lt16_w0 hi16 b])
        (fun hlt => ih (i + 1) _ (by omega) ⟨hlt, _, by simp [hws_len], hws_next, hm_next⟩)
        (fun _ => hM (_, _, _, _, _, _, _, _, ()) _
          ⟨rfl, _, by simp [hws_len], fun k hk => hws_next k (by omega) hk, hm_next⟩)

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
  have hr := sep_array64_to_region (n := 16) hw (by decide) (sep_cast hm' (by ac_rfl) : (array64
    wptr wws ⋆ (array64 st _ ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ R)) m')
  exact hk m' (sep_cast hr (by ac_rfl))

public theorem sha512Compress_wp {Γ : Env}
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) :
    ∀ xs m Q X, sha512CompressSpec xs m Q X → Func.wp Γ sha512CompressFn.body xs m Q X := by
  rintro ⟨st, blk, wk, ⟨⟩⟩ m Q X ⟨s, bs, R, hbs, hm, hQ⟩
  have hcw : compressWorkBytes = 640 + 128 := rfl
  have hm1 := sep_region_split (a := wk) (n1 := 640) (n2 := 128) (by decide)
    (by rw [← hcw]; exact sep_cast hm (by ac_rfl) :
      (region wk (640 + 128) ⋆ (array64 st s.toList ⋆ bytes blk bs ⋆ R)) m)
  dsimp only [Func.wp, sha512CompressFn]
  refine wp_initK_call hInitK wk (region (wk + 640) 128 ⋆ array64 st s.toList ⋆ bytes blk bs ⋆ R)
    (sep_cast hm1 (by ac_rfl)) fun m1 hm1' => ?_
  refine wp_compressW_call hCompW st blk wk (wk + 640) s bs R hbs
    (sep_cast hm1' (by ac_rfl)) fun m2 hm2 => by
      t_wp_unfold
      have hm_r1 := sep_array64_to_region (n := 80) k512Words_length
        (R := array64 st _ ⋆ bytes blk bs ⋆ region (wk + 640) 128 ⋆ R) (by decide)
        (sep_cast hm2 (by ac_rfl))
      have hm_m := sep_region_merge (a := wk) (n1 := 640) (n2 := 128)
        (R := array64 st _ ⋆ bytes blk bs ⋆ R) (by decide) (sep_cast hm_r1 (by ac_rfl))
      rw [← hcw] at hm_m; exact hQ m2 (sep_cast hm_m (by ac_rfl))
private theorem bytes_chunk128 (a : BitVec 64) (bs : List UInt8) (off : Nat)
    (hoff : off + 128 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    bytes a bs = bytes a (bs.take off) ⋆ bytes (a + BitVec.ofNat 64 off) ((bs.drop off).take 128) ⋆
      bytes (a + BitVec.ofNat 64 (off + 128)) (bs.drop (off + 128)) := by
  have hs1 := bytes_split_at a bs off (by omega) hlen; have hd : (bs.drop off).length = bs.length -
    off := List.length_drop
  have hs2 := bytes_split_at (a + BitVec.ofNat 64 off) (bs.drop off) 128 (by rw [hd]; omega)
    (by rw [hd]; omega)
  have haddr : (a + BitVec.ofNat 64 off) + 128#64 = a + BitVec.ofNat 64 (off + 128) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [hs1, hs2, haddr, List.drop_drop]; ac_rfl
/-- Specification for `sha512_compress_blocks(st, data, nblocks, kptr, wptr)`. -/
@[expose] public def sha512CompressBlocksSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (st, data, nblocks, kptr, wptr, ()) m Q _ => ∃ s bs R, 128 * nblocks.toNat ≤ bs.length ∧
    bs.length ≤ 2 ^ 64 ∧ (array64 st s.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
      region wptr 128 ⋆ R) m ∧ ∀ m', (array64 st (sha512CompressBlocks nblocks.toNat s bs
        0).toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → Q () m'
private theorem sep_blocks_regroup {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ F ⋆ G)) m) : (A ⋆ (E ⋆ B ⋆ F) ⋆ C ⋆ D ⋆ G) m := by
  have h1 : (A ⋆ B ⋆ (C ⋆ D) ⋆ (E ⋆ (F ⋆ G))) m := by simpa only [sep_assoc] using h
  have h2 : (A ⋆ (E ⋆ B ⋆ F) ⋆ (G ⋆ (C ⋆ D))) m := sep_cast h1 (by ac_rfl)
  rw [sep_comm G (C ⋆ D)] at h2; simpa only [sep_assoc] using h2
public theorem sha512CompressBlocks_wp {Γ : Env}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) : ∀ xs m Q X,
      sha512CompressBlocksSpec xs m Q X → Func.wp Γ sha512CompressBlocksFn.body xs m Q X := by
  rintro ⟨st, data, nblocks, kptr, wptr, ⟨⟩⟩ m Q X ⟨s, bs, R, hlen_nb, hlen_bs, hm, hQ⟩
  dsimp only [Func.wp, sha512CompressBlocksFn]
  refine wp_join0 (fun ml => (array64 st (sha512CompressBlocks nblocks.toNat s bs 0).toList ⋆
      bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) ml)
    (fun _ ml hml => by t_wp_unfold; exact hQ ml hml) fun B hB => ?_
  refine wp_while_state (fun i : Nat => (BitVec.ofNat 64 i, data + BitVec.ofNat 64 (128 * i), ()))
    (fun i => nblocks.toNat - i) (fun i ml => i ≤ nblocks.toNat ∧
      (array64 st (blocksState s bs i).toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
        region wptr 128 ⋆ R) ml)
    (fun J hJ => by t_wp_unfold; simpa [blocksState] using hJ 0 m ⟨Nat.zero_le _, hm⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  t_wp_unfold; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi nblocks.isLt
  have hult := bv64_ult_iff (c := nblocks) hlt264
  refine ⟨fun hc => ?_, fun hc => by
    obtain rfl : i = nblocks.toNat := by have := hult.2 hc; omega
    rw [blocksState_n] at hml; exact hB ml hml⟩
  have hlt : i < nblocks.toNat := hult.1 hc; have hoff : 128 * i + 128 ≤ bs.length := by omega
  have hchunk := bytes_chunk128 data bs (128 * i) hoff hlen_bs
  obtain ⟨Rrest, hRrest⟩ : ∃ Rrest, Rrest = bytes data (bs.take (128 * i)) ⋆
    bytes (data + BitVec.ofNat 64 (128 * i + 128)) (bs.drop (128 * i + 128)) ⋆ R := ⟨_, rfl⟩
  have hml_sub : (array64 st (blocksState s bs i).toList ⋆ bytes (data + BitVec.ofNat 64 (128 * i))
      ((bs.drop (128 * i)).take 128) ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ Rrest) ml := by
    rw [hchunk] at hml; rw [hRrest]; exact sep_cast hml (by ac_rfl)
  refine wp_compressW_call hCompW st (data + BitVec.ofNat 64 (128 * i)) kptr wptr
    (blocksState s bs i) ((bs.drop (128 * i)).take 128) Rrest
    (by rw [List.length_take, List.length_drop]; omega) hml_sub fun ml2 hml2 => by
      t_wp_unfold; rw [block512_slice_eq bs (128 * i) hoff, hRrest] at hml2
      have hm_data : (array64 st (blocksState s bs (i + 1)).toList ⋆ bytes data bs ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R) ml2 := by
        rw [hchunk]; exact sep_blocks_regroup hml2
      have haddr : (data + BitVec.ofNat 64 (128 * i)) + (128 : BitVec 64) =
          data + BitVec.ofNat 64 (128 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr, bv64_add1_eq hlt264]; exact ih (i + 1) ml2 (by omega) ⟨by omega, hm_data⟩
private theorem store_u64_be_112_120 {buf : BitVec 64} {pfx sfx : List UInt8}
    {hi lo : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : pfx.length = 112) (hs : sfx.length = 16) (hm : (bytes buf (pfx ++ sfx) ⋆ R) m) :
    let m1 := storeMem m i64 (buf + 112#64) (bswapBits hi)
    storeOk m i64 (buf + 112#64) ∧ storeOk m1 i64 (buf + 120#64) ∧
      (bytes buf (pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo) ⋆ R)
        (storeMem m1 i64 (buf + 120#64) (bswapBits lo)) := by
  have h0len : (pfx ++ sfx).length = 128 := by simp [hp, hs]
  have hs1 := store_bytes_u64_be (base := buf) (bs := pfx ++ sfx) (off := 112) hi (R := R)
    (by omega) (by rw [h0len]; decide) hm
  have h1len : ((pfx ++ sfx).take 112 ++ u64ToBytesBE hi ++ (pfx ++ sfx).drop 120).length = 128 :=
    by simp [List.length_take, List.length_drop, u64ToBytesBE_length, h0len]
  have hs2 := store_bytes_u64_be (base := buf)
    (bs := (pfx ++ sfx).take 112 ++ u64ToBytesBE hi ++ (pfx ++ sfx).drop 120)
    (off := 120) lo (R := R) (by omega) (by rw [h1len]; decide) hs1.2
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
    t_wp_unfold; rw [← hs'] at hmf
    have hr := sep_bytes_to_region hb (sep_cast hmf (by ac_rfl) : (bytes (wk + 128) b ⋆ (array64 st
      s'.toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R)) mf)
    change (region (wk + 128) 128 ⋆ _) mf at hr
    have hmrg := sep_region_merge (a := wk) (n1 := 128) (n2 := 128) (R := array64 st s'.toList ⋆
      array64 kptr k512Words ⋆ R) (by decide) (sep_cast hr (by ac_rfl))
    rw [show (128 + 128 : Nat) = finalizeWorkBytes from rfl] at hmrg
    exact hk mf (sep_cast hmrg (by ac_rfl))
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
  have hm_sp := sep_region_split (a := wk) (n1 := 128) (n2 := 128) (by decide) (sep_cast hm
    (by ac_rfl) : (region wk (128 + 128) ⋆ (array64 st s.toList ⋆ bytes tail tailBs ⋆
      array64 kptr k512Words ⋆ R)) m)
  obtain ⟨bufBs, hbuf_len, hm_buf⟩ := sep_region_to_bytes (sep_cast hm_sp (by ac_rfl) :
    (region (wk + 128) 128 ⋆ (array64 st s.toList ⋆ bytes tail tailBs ⋆
      array64 kptr k512Words ⋆ region wk 128 ⋆ R)) m)
  dsimp only [Func.wp, sha512FinalizeTailFn]; t_wp_unfold
  refine wp_zeroU64K (wk + 128) 16#64 _ bufBs m (R := array64 st s.toList ⋆ bytes tail tailBs ⋆
      array64 kptr k512Words ⋆ region wk 128 ⋆ R) (by rw [hbuf_len]; decide)
    (by rw [hbuf_len]; decide) hm_buf fun m1 hm1 => ?_
  rw [show List.replicate (8 * (16#64 : BitVec 64).toNat) (0 : UInt8) ++ bufBs.drop (8 * (16#64 :
      BitVec 64).toNat) = List.replicate 128 0 by
    simp only [show (16#64 : BitVec 64).toNat = 16 by decide, Nat.reduceMul]
    rw [List.drop_of_length_le (by omega), List.append_nil]] at hm1
  refine wp_copyBytesK (wk + 128) tail tlen _ (List.replicate 128 0) tailBs m1 (R := array64 st
      s.toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R) (by simp [htlen]; omega)
    (by simp [htlen]) (by simp) (by omega) (sep_cast hm1 (by ac_rfl)) fun m2 hm2 => ?_
  rw [show tailBs.take tlen.toNat ++ (List.replicate 128 (0 : UInt8)).drop tlen.toNat = tailBs ++
    (List.replicate 128 (0 : UInt8)).drop tailBs.length by rw [htlen, List.take_of_length_le
      (Nat.le_refl _)]] at hm2
  t_wp_unfold
  have hbuf2_len :
      (tailBs ++ (List.replicate 128 (0 : UInt8)).drop tailBs.length).length = 128 := by
    simp [List.length_append, List.length_drop]; omega
  have htlen_bv : tlen = BitVec.ofNat 64 tailBs.length := by
    apply BitVec.eq_of_toNat_eq; rw [htlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hst80 := store_bytes_u8 (base := wk + 128) (bs := tailBs ++ (List.replicate 128
      (0 : UInt8)).drop tailBs.length) (i := tailBs.length) 128 (R := bytes tail tailBs ⋆
      array64 st s.toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ R) (by rw [hbuf2_len]; exact
      hlt128) (by rw [hbuf2_len]; decide) (sep_cast hm2 (by ac_rfl))
  rw [tail_zero_copy_0x80 tailBs hlt128, ← htlen_bv] at hst80
  let hi := BitVec.ofNat 64 (8 * totalBytes.toNat / 2 ^ 64); let lo := BitVec.ofNat 64 (8 *
    totalBytes.toNat)
  rw [bv64_ushiftRight61_eq totalBytes]; refine ⟨hst80.1, ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · have hlt112 : tailBs.length < 112 := htlen ▸ (bv64_ult_const (by decide)).1 hc
    let rawPfx := tailBs ++ [0x80] ++ List.replicate (111 - tailBs.length) 0
    have hraw_p : rawPfx.length = 112 := by simp [rawPfx]; omega
    have hb0_eq : tailBs ++ [0x80] ++ List.replicate (127 - tailBs.length) 0 =
        rawPfx ++ List.replicate 16 0 := by
      dsimp only [rawPfx]; rw [show 127 - tailBs.length = (111 - tailBs.length) + 16 by omega,
        replicate_add]; simp [List.append_assoc]
    have hst_len := store_u64_be_112_120 (buf := wk + 128) hraw_p (sfx := List.replicate 16 0)
      List.length_replicate (hi := hi) (lo := lo) (hb0_eq ▸ hst80.2)
    have hfin : sha512FinalizeTail s tailBs totalBytes.toNat = sha512Compress s ((packPaddedBlock
        tailBs 128).withBitLen hi lo) := by simp [sha512FinalizeTail, hlt112, hi, lo]
    refine ⟨hst_len.1, hst_len.2.1, wp_fin_compress_merge hCompW (st := st) (kptr := kptr)
      (wk := wk) (s := s) (s' := sha512FinalizeTail s tailBs totalBytes.toNat) (b := rawPfx ++
      u64ToBytesBE hi ++ u64ToBytesBE lo) (R := bytes tail tailBs ⋆ R) (by simp [hraw_p,
      u64ToBytesBE_length]) (by rw [hfin, finalizeTail_bytes_short tailBs hlt112 hi lo]) (sep_cast
      hst_len.2.2 (by ac_rfl)) (fun mf hmf => hQ mf (sep_cast hmf (by ac_rfl)))⟩
  · have hge112 : 112 ≤ tailBs.length := htlen ▸ (bv64_ult_const (by decide)).2 hc
    let b1 := tailBs ++ [0x80] ++ List.replicate (127 - tailBs.length) 0
    have hb1_len : b1.length = 128 := by simp [b1]; omega
    refine wp_compressW_call hCompW st (wk + 128) kptr wk s b1 (bytes tail tailBs ⋆ R) hb1_len
      (by simpa [b1] using sep_cast hst80.2 (by ac_rfl)) fun m3 hm3 => ?_
    rw [finalizeTail_bytes_long tailBs hlt128] at hm3
    refine wp_zeroU64K (wk + 128) 14#64 _ b1 m3 (R := array64 st (sha512Compress s
        (packPaddedBlock tailBs 128)).toList ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆
        (bytes tail tailBs ⋆ R)) (by rw [hb1_len]; decide) (by rw [hb1_len]; decide) (sep_cast hm3
      (by ac_rfl)) fun m4 hm4 => ?_
    t_wp_unfold; rw [show 8 * (14#64 : BitVec 64).toNat = 112 by decide] at hm4
    have hst_len2 := store_u64_be_112_120 (buf := wk + 128) (pfx := List.replicate 112 0)
      (sfx := b1.drop 112) List.length_replicate (by simp [hb1_len]) (hi := hi) (lo := lo) hm4
    let b2 := List.replicate 112 (0 : UInt8) ++ u64ToBytesBE hi ++ u64ToBytesBE lo
    have hfin2 : sha512FinalizeTail s tailBs totalBytes.toNat =
        sha512Compress (sha512Compress s (packPaddedBlock tailBs 128)) (lenOnlyBlock hi lo) := by
      dsimp only [sha512FinalizeTail, hi, lo]; rw [ite_eq_right (Nat.not_lt.mpr hge112)]
    exact ⟨hst_len2.1, hst_len2.2.1, wp_fin_compress_merge hCompW (st := st) (kptr := kptr)
      (wk := wk) (s := sha512Compress s (packPaddedBlock tailBs 128)) (s' := sha512FinalizeTail s
      tailBs totalBytes.toNat) (b := b2) (R := bytes tail tailBs ⋆ R) (by simp [b2,
      u64ToBytesBE_length]) (by rw [hfin2, lenOnlyBlock_ofBytesBE hi lo]) (by simpa [b2] using
      (sep_cast hst_len2.2.2 (by ac_rfl) : (array64 st (sha512Compress s (packPaddedBlock tailBs
        128)).toList ⋆ bytes (wk + 128) (List.replicate 112 0 ++ u64ToBytesBE hi ++
        u64ToBytesBE lo) ⋆ array64 kptr k512Words ⋆ region wk 128 ⋆ (bytes tail tailBs ⋆ R)) _))
      (fun mf hmf => hQ mf (sep_cast hmf (by ac_rfl)))⟩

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
  have hsp := sep_region_split (a := wk256) (n1 := 128) (n2 := 128) (by decide) (sep_cast hm
    (by ac_rfl) : (region wk256 (128 + 128) ⋆ (array64 st s0.toList ⋆ bytes data bs ⋆ array64 kptr
    k512Words ⋆ R)) m)
  let q := bs.length / 128; let st1 := sha512CompressBlocks q s0 bs 0
  have hbs_lt : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt dlen.isLt
  have hnb : 128 * (dlen >>> 7 : BitVec 64).toNat ≤ bs.length := by
    rw [hq, ← hlen]; exact Nat.mul_div_le _ _
  refine wp_call_has hBlk (fun _ m1 => (array64 st st1.toList ⋆ bytes data bs ⋆
      array64 kptr k512Words ⋆ region wk256 128 ⋆ (region (wk256 + 128) 128 ⋆ R)) m1)
    (by dsimp only [vals, Arg.val]
        exact ⟨s0, bs, region (wk256 + 128) 128 ⋆ R, hnb, hbs_lt,
          sep_cast hsp (by ac_rfl), fun m1 hm1 => by simpa [q, hq, ← hlen, st1] using hm1⟩) ?_
  rintro ⟨⟩ m1 hm1
  have hm1_w := sep_region_merge (a := wk256) (n1 := 128) (n2 := 128)
    (R := array64 st st1.toList ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆ R)
    (by decide) (sep_cast hm1 (by ac_rfl))
  rw [bytes_split_at data bs (128 * q) (by omega) hbs_lt] at hm1_w
  have hm1_fin : (array64 st st1.toList ⋆ bytes (data + BitVec.ofNat 64 (128 * q))
      (bs.drop (128 * q)) ⋆ array64 kptr k512Words ⋆ region wk256 finalizeWorkBytes ⋆
      (bytes data (bs.take (128 * q)) ⋆ R)) m1 := by
    change (region wk256 finalizeWorkBytes ⋆ _) m1 at hm1_w; exact sep_cast hm1_w (by ac_rfl)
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
      ⋆ region wk256 256 ⋆ R)) m1 := by rw [hsp_bs]; exact sep_cast hm1 (by ac_rfl)
  exact wp_call_has hStore (fun _ m2 => (bytes out st2.toBytesBE ⋆ array64 st st2.toList ⋆ (bytes
      data bs ⋆ array64 kptr k512Words ⋆ region wk256 256 ⋆ R)) m2) ⟨st2, bytes data bs ⋆ array64
      kptr k512Words ⋆ region wk256 256 ⋆ R, hm1_st, fun _ h => h⟩
    fun _ m2 hm2 => hk st2 m2 rfl (sep_cast hm2 (by ac_rfl))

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
    (sep_cast hm (by ac_rfl)) fun m1 hm1 => ?_
  t_wp_unfold; have ⟨_, hrem_s, halign_s⟩ := bv64_stream_split dlen
  have hrem : (dlen &&& (127 : BitVec 64)).toNat =
      (bs.drop (128 * (bs.length / 128))).length := by
    rw [hrem_s, ← hlen, List.length_drop]; have := Nat.div_add_mod bs.length 128; omega
  rw [show data + (dlen &&& ~~~(127 : BitVec 64)) = data + BitVec.ofNat 64 (128 * (bs.length / 128))
    by rw [halign_s, ← hlen]]
  exact wp_sha512_fin_store hFin hStore (out := out) (pfxLen := pfxLen) (s1 := _) (R := R) rfl
    hrem (by rw [← hrem, hrem_s]; exact Nat.mod_lt _ (by decide)) htot
    (by rw [hlen]; exact Nat.le_of_lt dlen.isLt) (sep_cast hm1 (by ac_rfl))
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
  dsimp only [Func.wp, sha512HashKFn]; t_wp_unfold
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · rwa [sha512HashKSpec, ite_eq_right ((bv64_ule_maxMsg mlen).1 hge)] at hspec
  · have hok := (bv64_ule_maxMsg mlen).2 hlt; rw [sha512HashKSpec, ite_eq_left hok] at hspec
    rcases hspec with ⟨bs, R, hbs, hm, hQ⟩
    have hsp := sep_region_split (a := wk) (n1 := 64) (n2 := 256) (by decide) (sep_cast hm
      (by ac_rfl) : (region wk (64 + 256) ⋆ (region out 64 ⋆ bytes msg bs ⋆ array64 kptr
        k512Words ⋆ R)) m)
    refine wp_initIv_call hIv wk (region (wk + 64) 256 ⋆ region out 64 ⋆ bytes msg bs ⋆
        array64 kptr k512Words ⋆ R) (sep_cast hsp (by ac_rfl)) fun m1 hm1 => ?_
    t_wp_unfold
    refine wp_sha512_stream_k hBlk hFin hStore (out := out) (st := wk) (wk256 := wk + 64)
      (s0 := initState512) (tot := mlen) (pfxLen := 0) (R := R) hbs (by rw [hbs, Nat.add_zero])
      (sep_cast hm1 (by ac_rfl)) fun st2 m3 hst2 hm3 => ?_
    t_wp_unfold; have hst_eq := sha512Stream_eq [] bs (by simp)
    simp only [List.nil_append, List.length_nil, Nat.zero_div, Nat.zero_add] at hst_eq
    have hm3_r := sep_array64_to_region (a := wk) (xs := st2.toList) (n := 8)
      (state512_toList_length st2) (R := bytes out _ ⋆ bytes msg bs ⋆ array64 kptr k512Words ⋆
        region (wk + 64) 256 ⋆ R) (by decide) (sep_cast hm3 (by ac_rfl))
    have hm3_m := sep_region_merge (a := wk) (n1 := 64) (n2 := 256) (R := bytes out _ ⋆ bytes msg bs
      ⋆ array64 kptr k512Words ⋆ R) (by decide) (sep_cast hm3_r (by ac_rfl))
    rw [show st2.toBytesBE = sha512 bs by rw [hst2]; exact hst_eq] at hm3_m
    exact hQ m3 (sep_cast hm3_m (by ac_rfl))
/-- Specification for `sha512_hash(out, msg, mlen, wk)`. -/
@[expose] public def sha512HashSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, wk, ()) m Q _ =>
    if mlen.toNat < maxMsgBytes then ∃ bs R, bs.length = mlen.toNat ∧
      (region out 64 ⋆ bytes msg bs ⋆ region wk hashWorkBytes ⋆ R) m ∧ ∀ m',
        (bytes out (sha512 bs) ⋆ bytes msg bs ⋆ region wk hashWorkBytes ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
public theorem sha512Hash_wp {Γ : Env} (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hHashK : Γ.Has "sha512_hash_k" sha512HashKSpec) :
    ∀ xs m Q X, sha512HashSpec xs m Q X → Func.wp Γ sha512HashFn.body xs m Q X := by
  rintro ⟨out, msg, mlen, wk, ⟨⟩⟩ m Q X hspec; dsimp only [Func.wp, sha512HashFn]; t_wp_unfold
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · rwa [sha512HashSpec, ite_eq_right ((bv64_ule_maxMsg mlen).1 hge)] at hspec
  · have hok := (bv64_ule_maxMsg mlen).2 hlt; rw [sha512HashSpec, ite_eq_left hok] at hspec
    rcases hspec with ⟨bs, R, hbs, hm, hQ⟩
    have hsp := sep_region_split (a := wk) (n1 := 640) (n2 := 320) (by decide) (sep_cast hm
      (by ac_rfl) : (region wk (640 + 320) ⋆ (region out 64 ⋆ bytes msg bs ⋆ R)) m)
    refine wp_initK_call hInitK wk (region (wk + 640) 320 ⋆ region out 64 ⋆ bytes msg bs ⋆ R)
        (sep_cast hsp (by ac_rfl)) fun m1 hm1 => by
      t_wp_unfold
      refine wp_call_has hHashK (fun r m2 => r = (1#64, ()) ∧ (bytes out (sha512 bs) ⋆
          bytes msg bs ⋆ array64 wk k512Words ⋆ region (wk + 640) 320 ⋆ R) m2)
        (by dsimp only [vals, Arg.val]; rw [sha512HashKSpec, ite_eq_left hok]
            exact ⟨bs, R, hbs, sep_cast hm1 (by ac_rfl), fun _ h => ⟨rfl, h⟩⟩) ?_
      rintro _ m2 ⟨rfl, hm2⟩; t_wp_unfold
      have hm2_r := sep_array64_to_region (n := 80) k512Words_length (R := bytes out (sha512 bs) ⋆
          bytes msg bs ⋆ region (wk + 640) 320 ⋆ R) (by decide) (sep_cast hm2 (by ac_rfl))
      have hm2_m := sep_region_merge (a := wk) (n1 := 640) (n2 := 320) (R := bytes out (sha512 bs)
        ⋆ bytes msg bs ⋆ R) (by decide) (sep_cast hm2_r (by ac_rfl))
      exact hQ m2 (sep_cast hm2_m (by ac_rfl))
/-! ### 4c. HMAC-SHA-512 & HKDF-Extract (`hmac_sha512`, `hkdf_extract_sha512`) -/
private theorem region_hmacWorkBytes (wk : BitVec 64) :
    region wk hmacWorkBytes = region wk 640 ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ region (wk + 1088) 64 := by
  rw [show hmacWorkBytes = 640 + (64 + (256 + (128 + 64))) by decide, region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ← sep_assoc]; rfl
private theorem sep_pad_hm1 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E)) m := sep_cast h (by ac_rfl)
private theorem sep_norm_key_out {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E) ⋆ F) m) : (A ⋆ (C ⋆ D ⋆ E) ⋆ B ⋆ F) m := by
  have h1 : (((A ⋆ B) ⋆ (C ⋆ D)) ⋆ (E ⋆ F)) m := by simpa only [sep_assoc] using h
  exact sep_cast (sep_cast h1 (by ac_rfl) : ((A ⋆ B ⋆ F) ⋆ (C ⋆ D ⋆ E)) m) (by ac_rfl)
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
    rw [hR1, hR2, show (256 : Nat) = 128 + 128 by decide] at *; exact sep_cast hm (by ac_rfl)
  have hsp := sep_region_split (a := wk + 704) (n1 := 128) (n2 := 128) (R := R1) (by decide) hhm
  rw [bv64_off wk 704 128 832] at hsp
  obtain ⟨pad0, hpad0_len, hpad⟩ := sep_region_to_bytes (a := wk + 832)
    (R := region (wk + 704) 128 ⋆ R1) (sep_cast hsp (by ac_rfl))
  rw [hR1, hR2] at hpad
  refine wp_xorPadBlockK (R := region (wk + 704) 128 ⋆ region (wk + 640) 64 ⋆ array64 wk
      k512Words ⋆ R) (wk + 832) (wk + 960) pad _ pad0 k0 m hpad0_len hk0
    (sep_cast hpad (by ac_rfl)) fun m1 hm1 => ?_
  have hm1_call : (region (wk + 640) 64 ⋆ (bytes (wk + 832) (xorPad k0 pad) ⋆
      region (wk + 704) 128 ⋆ array64 wk k512Words ⋆ R2)) m1 := by
    rw [hR2]; exact sep_pad_hm1 (sep_cast hm1 (by ac_rfl))
  refine wp_initIv_call hIv (wk + 640) (bytes (wk + 832) (xorPad k0 pad) ⋆
      region (wk + 704) 128 ⋆ array64 wk k512Words ⋆ R2) hm1_call fun m2 hm2 => ?_
  refine wp_compressW_call hCw (wk + 640) (wk + 832) wk (wk + 704) initState512 (xorPad k0 pad) R2
    (by simp [xorPad, hk0]) (sep_cast hm2 (by ac_rfl)) fun m3 hm3 => ?_
  have hm3_b := sep_bytes_to_region (a := wk + 832) (bs := xorPad k0 pad) (n := 128)
    (R := array64 (wk + 640) _ ⋆ array64 wk k512Words ⋆ region (wk + 704) 128 ⋆ R2)
    (by simp [xorPad, hk0]) (sep_cast hm3 (by ac_rfl))
  have hm_m := sep_region_merge (a := wk + 704) (n1 := 128) (n2 := 128)
    (R := array64 (wk + 640) _ ⋆ array64 wk k512Words ⋆ R2) (by decide)
    (by rw [bv64_off wk 704 128 832]; exact sep_cast hm3_b (by ac_rfl))
  rw [hR2] at hm_m; exact hk _ m3 rfl (sep_cast hm_m (by ac_rfl))
private theorem hmac_teardown_wk {wk : BitVec 64} {stOut_xs : List (BitVec 64)}
    {k0 stIn_bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hstOut : stOut_xs.length = 8)
    (hk0 : k0.length = 128) (hin : stIn_bs.length = 64) (hm : (array64 wk k512Words ⋆
      region (wk + 704) 256 ⋆ array64 (wk + 640) stOut_xs ⋆ bytes (wk + 960) k0 ⋆
      bytes (wk + 1088) stIn_bs ⋆ R) m) : (region wk hmacWorkBytes ⋆ R) m := by
  have hr0 := sep_array64_to_region (n := 80) k512Words_length (R := region (wk + 704) 256 ⋆
    array64 (wk + 640) stOut_xs ⋆ bytes (wk + 960) k0 ⋆ bytes (wk + 1088) stIn_bs ⋆ R)
    (by decide) (sep_cast hm (by ac_rfl))
  have hr1 := sep_array64_to_region (n := 8) hstOut (R := region wk 640 ⋆ region (wk + 704) 256 ⋆
    bytes (wk + 960) k0 ⋆ bytes (wk + 1088) stIn_bs ⋆ R) (by decide) (sep_cast hr0 (by ac_rfl))
  have hr2 := sep_bytes_to_region (a := wk + 960) (bs := k0) (R := region wk 640 ⋆ region
    (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ bytes (wk + 1088) stIn_bs ⋆ R) hk0
    (sep_cast hr1 (by ac_rfl))
  have hr3 := sep_bytes_to_region (a := wk + 1088) (bs := stIn_bs) (R := region wk 640 ⋆ region
    (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ R) hin
    (sep_cast hr2 (by ac_rfl))
  rw [region_hmacWorkBytes wk]; exact sep_cast hr3 (by ac_rfl)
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
  let k0 := hmacNormalizeKey kbs; subst hlong; t_wp_unfold; refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have h128 : 128 < kbs.length := by
      dsimp only [BitVec.ult] at hgt; rw [decide_eq_true_eq, ← hklen] at hgt; exact hgt
    have hsp_k := bytes_split_at (wk + 960) (List.replicate 64 0 ++ List.replicate 64 0) 64
      (by simp) (by simp)
    obtain ⟨Rwk, hRwk⟩ : ∃ Rwk, Rwk = array64 wk k512Words ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 := ⟨_, rfl⟩
    have hm2_w : (bytes (wk + 960) (List.replicate 128 0) ⋆ Rwk ⋆ bytes key kbs ⋆ Rext) m2 := by
      rw [hRwk]; exact sep_cast hm2 (by ac_rfl)
    rw [show (List.replicate 128 (0 : UInt8) : List UInt8) = List.replicate 64 0 ++
        List.replicate 64 0 by decide, hsp_k, List.take_left' (by simp), List.drop_left' (by simp),
      bv64_off wk 960 64 1024] at hm2_w
    obtain ⟨Rz, hRz⟩ : ∃ Rz, Rz = bytes (wk + 1024) (List.replicate 64 0) ⋆ Rext := ⟨_, rfl⟩
    have hm2_h : (region (wk + 960) 64 ⋆ (Rwk ⋆ bytes key kbs ⋆ Rz)) m2 :=
      sep_bytes_to_region (n := 64) List.length_replicate
        (by rw [hRz]; exact sep_cast hm2_w (by ac_rfl))
    have hm2_hw : (region (wk + 640) hashKWorkBytes ⋆ (region (wk + 960) 64 ⋆ bytes key kbs ⋆
        array64 wk k512Words ⋆ Rz)) m2 := by
      rw [hRwk] at hm2_h
      have hm2_reg : ((region (wk + 640) 64 ⋆ region (wk + 704) 256) ⋆ (region (wk + 960) 64 ⋆
          bytes key kbs ⋆ array64 wk k512Words ⋆ Rz)) m2 := sep_cast hm2_h (by ac_rfl)
      rw [← bv64_off wk 640 64 704, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
        ← region_split (by decide), show (64 + 256 : Nat) = hashKWorkBytes from rfl] at hm2_reg
      exact hm2_reg
    refine wp_call_has hHashK (fun r m3 => r = (1#64, ()) ∧ (bytes (wk + 960) (sha512 kbs) ⋆ Rwk ⋆
        bytes key kbs ⋆ Rz) m3) (by
      dsimp only [vals, Arg.val]; rw [sha512HashKSpec, ite_eq_left hkok]
      refine ⟨kbs, Rz, hklen, sep_cast hm2_hw (by ac_rfl), fun m3 hm3 => ⟨rfl, ?_⟩⟩
      rw [show hashKWorkBytes = 64 + 256 from rfl, region_split (by decide),
        bv64_off wk 640 64 704] at hm3; rw [hRwk]; exact sep_norm_key_out hm3) ?_
    rintro _ m3 ⟨rfl, hm3⟩; t_wp_unfold; rw [hRz, hRwk] at hm3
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
      rw [hj, hRwk2]; exact sep_cast hm3 (by ac_rfl)
    rw [hRwk2] at hm3'; exact hJ m3 (sep_cast hm3' (by ac_rfl))
  · have hk128 : kbs.length ≤ 128 := by
      dsimp only [BitVec.ult] at hle; rw [decide_eq_false_iff_not, ← hklen] at hle
      exact Nat.le_of_not_lt hle
    obtain ⟨R1, hR1⟩ : ∃ R1, R1 = array64 wk k512Words ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 ⋆ Rext := ⟨_, rfl⟩
    have hm2' : (bytes (wk + 960) (List.replicate 128 0) ⋆ bytes key kbs ⋆ R1) m2 := by
      rw [hR1]; exact sep_cast hm2 (by ac_rfl)
    refine wp_copyBytesK (wk + 960) key klen _ (List.replicate 128 0) kbs m2
      (by rw [List.length_replicate, ← hklen]; exact hk128) (by rw [← hklen]; exact Nat.le_refl _)
      (by simp) (by rw [hklen]; exact Nat.le_of_lt klen.isLt) hm2' fun m3 hm3 => by
      t_wp_unfold; rw [hR1] at hm3
      rw [show kbs.take klen.toNat ++ (List.replicate 128 0).drop klen.toNat = k0 by
        dsimp only [k0, hmacNormalizeKey]
        rw [ite_eq_right (by omega), ← hklen, List.take_length, List.drop_replicate]] at hm3
      exact hJ m3 (sep_cast hm3 (by ac_rfl))

/-- Specification for `hmac_sha512(out, key, klen, msg, mlen, wk)`. -/
@[expose] public def hmacSha512Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, wk, ()) m Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ kbs mbs R, kbs.length = klen.toNat ∧ mbs.length = mlen.toNat ∧
        (region out 64 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ region wk hmacWorkBytes ⋆ R) m ∧
        ∀ m', (bytes out (hmacSha512 kbs mbs) ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
          region wk hmacWorkBytes ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

public theorem hmacSha512_wp {Γ : Env}
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hIv : Γ.Has "sha512_init_iv" sha512InitIvSpec)
    (hCw : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hBlk : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec)
    (hFin : Γ.Has "sha512_finalize_tail" sha512FinalizeTailSpec)
    (hStore : Γ.Has "sha512_store_be" sha512StoreBeSpec)
    (hHashK : Γ.Has "sha512_hash_k" sha512HashKSpec) :
    ∀ xs m Q X, hmacSha512Spec xs m Q X → Func.wp Γ hmacSha512Fn.body xs m Q X := by
  rintro ⟨out, key, klen, msg, mlen, wk, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hmacSha512Fn]; t_wp_unfold
  refine ⟨fun hkge => ?_, fun hklt => ⟨fun hmge => ?_, fun hmlt => ?_⟩⟩
  · have hno : ¬ (klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes) :=
      fun h => (bv64_ule_maxMsg klen).1 hkge h.1
    rwa [hmacSha512Spec, ite_eq_right hno] at hspec
  · have hno : ¬ (klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes) :=
      fun h => (bv64_ule_maxMsg mlen).1 hmge h.2
    rwa [hmacSha512Spec, ite_eq_right hno] at hspec
  · have hkok := (bv64_ule_maxMsg klen).2 hklt; have hmok := (bv64_ule_maxMsg mlen).2 hmlt
    rw [hmacSha512Spec, ite_eq_left ⟨hkok, hmok⟩] at hspec
    rcases hspec with ⟨kbs, mbs, R, hklen, hmlen, hm, hQ⟩
    rw [region_hmacWorkBytes wk] at hm
    obtain ⟨Rext, hRext⟩ : ∃ Rext, Rext = region (wk + 1088) 64 ⋆ region out 64 ⋆
      bytes msg mbs ⋆ R := ⟨_, rfl⟩
    obtain ⟨R0, hR0⟩ : ∃ R0, R0 = region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
      region (wk + 960) 128 ⋆ bytes key kbs ⋆ Rext := ⟨_, rfl⟩
    refine wp_initK_call hInitK wk R0 (by rw [hR0, hRext]; exact sep_cast hm (by ac_rfl))
      fun m1 hm1 => ?_
    t_wp_unfold; rw [hR0] at hm1
    obtain ⟨Rz, hRz⟩ : ∃ Rz, Rz = array64 wk k512Words ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 ⋆ bytes key kbs ⋆ Rext := ⟨_, rfl⟩
    obtain ⟨k0Init, hk0Init_len, hsp2_b⟩ := sep_region_to_bytes (a := wk + 960) (R := Rz)
      (by rw [hRz]; exact sep_cast hm1 (by ac_rfl))
    refine wp_zeroU64K (wk + 960) 16#64 _ k0Init m1 (by simp [hk0Init_len])
      (by simp [hk0Init_len]) hsp2_b fun m2 hm2 => ?_
    t_wp_unfold; let k0 := hmacNormalizeKey kbs
    have hk0_len : k0.length = 128 := by
      dsimp only [k0, hmacNormalizeKey]; simp only [List.length_append, List.length_replicate]
      by_cases h128 : 128 < kbs.length
      · simp [h128, sha512_length]
      · rw [ite_eq_right h128]; omega
    have hm2_z : (bytes (wk + 960) (List.replicate 128 0) ⋆ array64 wk k512Words ⋆
        region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ bytes key kbs ⋆ Rext) m2 := by
      rw [show 8 * (16#64 : BitVec 64).toNat = 128 by decide,
        List.drop_eq_nil_of_le (by omega : k0Init.length ≤ 128), List.append_nil, hRz] at hm2
      exact sep_cast hm2 (by ac_rfl)
    refine wp_join0 (fun mj => (array64 wk k512Words ⋆ bytes (wk + 960) k0 ⋆ region (wk + 640)
        64 ⋆ region (wk + 704) 256 ⋆ bytes key kbs ⋆ Rext) mj) (fun _ mj hmj => ?_)
      (fun _ hJ => hmac_norm_key_wp hHashK rfl hkok hklen hm2_z hJ)
    rw [hRext] at hmj; rw [show (ipadWord64 : BitVec 64) = repByteWord64 0x36 by decide]
    refine wp_hmac_pad_compress hIv hCw (pad := 0x36) (R := region (wk + 1088) 64 ⋆ region out 64
      ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R) hk0_len (sep_cast hmj (by ac_rfl))
      fun sI m3 hsI hm3 => ?_
    let R_in := bytes (wk + 960) k0 ⋆ region out 64 ⋆ bytes key kbs ⋆ R
    refine wp_sha512_stream_k hBlk hFin hStore (out := wk + 1088) (st := wk + 640)
      (wk256 := wk + 704) (s0 := sI) (tot := mlen + 128#64) (pfxLen := 128) (R := R_in) hmlen
      (by have : mbs.length < 2 ^ 56 := hmlen ▸ hmok
          rw [BitVec.toNat_add, ← hmlen]; simp only [BitVec.toNat_ofNat]; omega)
      (sep_cast hm3 (by dsimp only [R_in]; ac_rfl)) fun stIn m5 hstIn hm5 => ?_
    let R_st := region (wk + 704) 256 ⋆ bytes (wk + 1088) stIn.toBytesBE ⋆ bytes msg mbs ⋆
      array64 wk k512Words ⋆ R_in
    have hm5_st := sep_array64_to_region (a := wk + 640) (xs := stIn.toList) (n := 8)
      (state512_toList_length stIn) (R := R_st) (by decide)
      (sep_cast hm5 (by dsimp only [R_st, R_in]; ac_rfl))
    rw [show (8 * 8 : Nat) = 64 by decide] at hm5_st
    rw [show (opadWord64 : BitVec 64) = repByteWord64 0x5c by decide]
    refine wp_hmac_pad_compress hIv hCw (pad := 0x5c) (R := bytes (wk + 1088) stIn.toBytesBE ⋆
        region out 64 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R) hk0_len
      (by dsimp only [R_st, R_in] at hm5_st; exact sep_cast hm5_st (by ac_rfl))
      fun sO m6 hsO hm6 => ?_
    have hin_len : stIn.toBytesBE.length = 64 := State512.toBytesBE_length stIn
    have hdiv0 : stIn.toBytesBE.length / 128 = 0 := Nat.div_eq_of_lt (by rw [hin_len]; decide)
    have hnt : bytes (wk + 1088)
        (stIn.toBytesBE.take (128 * (stIn.toBytesBE.length / 128))) = emp := by
      rw [hdiv0, Nat.mul_zero, List.take_zero]; unfold bytes; rw [← eq_nil_At]
    have hm6_fin : (array64 (wk + 640) sO.toList ⋆ bytes (wk + 1088) (stIn.toBytesBE.drop
        (128 * (stIn.toBytesBE.length / 128))) ⋆ array64 wk k512Words ⋆ region (wk + 704)
        finalizeWorkBytes ⋆ (bytes (wk + 1088) (stIn.toBytesBE.take
          (128 * (stIn.toBytesBE.length / 128))) ⋆ region out 64 ⋆ (bytes (wk + 960) k0 ⋆
            bytes key kbs ⋆ bytes msg mbs ⋆ R))) m6 := by
      rw [hdiv0, Nat.mul_zero, List.drop_zero] at *; rw [hnt]
      have hm6' := hm6; rw [← sep_emp R] at hm6'; exact sep_cast hm6' (by ac_rfl)
    refine wp_sha512_fin_store hFin hStore (out := out) (pfxLen := 128) (tot := 192#64) (s1 := sO)
      (bs := stIn.toBytesBE) (R := bytes (wk + 960) k0 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ R)
      (by rw [hdiv0]; simp) (by rw [hdiv0, Nat.mul_zero, List.drop_zero, hin_len]; rfl)
      (by rw [hdiv0, Nat.mul_zero, List.drop_zero, hin_len]; decide) (by rw [hin_len]; decide)
      (by rw [hin_len]; decide) hm6_fin fun stOut m7 hstOut hm7 => ?_
    t_wp_unfold; have hin_s := sha512Stream_eq (xorPad k0 0x36) mbs (by simp [xorPad, hk0_len])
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
    exact hQ m7 (sep_cast (hmac_teardown_wk (wk := wk) (state512_toList_length stOut) hk0_len
      hin_len (R := bytes out (hmacSha512 kbs mbs) ⋆ bytes msg mbs ⋆ bytes key kbs ⋆ R)
      (sep_cast hm7 (by ac_rfl))) (by ac_rfl))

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
section ConstantTime
private theorem loadVal_region_u8 {a : BitVec 64} {len i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) : ∃ v : BitVec 8, loadVal m i8
    (a + BitVec.ofNat 64 i) = some v :=
  let ⟨_, hbs, h⟩ := sep_region_to_bytes hm; ⟨_, loadVal_bytes_u8 (hbs ▸ hi) (hbs ▸ hle) h⟩
private theorem store_region_u8 {a : BitVec 64} {len i : Nat} (v : BitVec 8) {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i < len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) : storeOk m i8 (a
    + BitVec.ofNat 64 i) ∧ (region a len ⋆ R) (storeMem m i8 (a + BitVec.ofNat 64 i) v) := by
  obtain ⟨bs, hbs, h⟩ := sep_region_to_bytes hm
  have hst := store_bytes_u8 v (hbs ▸ hi) (hbs ▸ hle) h
  exact ⟨hst.1, sep_bytes_to_region (bs := bs.set i _) (by simp [hbs]) hst.2⟩
private theorem loadVal_region_u64 {a : BitVec 64} {len off : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hoff : off + 8 ≤ len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) : ∃ v :
    BitVec 64, loadVal m i64 (a + BitVec.ofNat 64 off) = some v :=
  let ⟨_, hbs, h⟩ := sep_region_to_bytes hm; ⟨_, loadVal_bytes_u64 (hbs ▸ hoff) (hbs ▸ hle) h⟩
private theorem store_region_u64 {a : BitVec 64} {len off : Nat} (v : BitVec 64) {R : Mem 64 →
    Prop} {m : Mem 64} (hoff : off + 8 ≤ len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    storeOk m i64 (a + BitVec.ofNat 64 off) ∧ (region a len ⋆ R) (storeMem m i64 (a + BitVec.ofNat
    64 off) v) := by
  obtain ⟨bs, hbs, h⟩ := sep_region_to_bytes hm
  have hst := store_bytes_u64 v (hbs ▸ hoff) (hbs ▸ hle) h
  exact ⟨hst.1, sep_bytes_to_region (by simp [hbs]; omega) hst.2⟩
@[expose] public def iterLeak : Nat → Nat → (Nat → LeakTrace) → LeakTrace
  | _, 0, _ => [] | i, n + 1, f => f i ++ iterLeak (i + 1) n f
@[expose] public def forLeak (n : Nat) (f : Nat → LeakTrace) : LeakTrace :=
  iterLeak 0 n (fun i => [.branch true] ++ f i) ++ [.branch false]
private theorem iterLeak_append_one (i n : Nat) (f : Nat → LeakTrace) :
    iterLeak i n f ++ f (i + n) = iterLeak i (n + 1) f := by
  induction n generalizing i with
  | zero => simp [iterLeak]
  | succ k ih =>
    simpa [iterLeak, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 k] using ih (i + 1)
private theorem trace_loop_step (tr : LeakTrace) (i : Nat) (body : Nat → LeakTrace) :
    (tr ++ iterLeak 0 i fun j => [.branch true] ++ body j) ++ [.branch true] ++ body i =
      tr ++ iterLeak 0 (i + 1) fun j => [.branch true] ++ body j := by
  rw [List.append_assoc, List.append_assoc]; congr 1
  simpa only [Nat.zero_add] using iterLeak_append_one 0 i (fun j => [.branch true] ++ body j)
private theorem wpGen_ct_ret {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {vs : Tup (Arg Val) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.ret vs) m tr = Q (vals vs) m tr := rfl
private theorem wpGen_ct_let {Γ : WpEnvG LeakTrace} {rs ts : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {op : Op Val ts} {k : Tup Val ts → Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} : wpGen ObsSem.ct Γ Q X (.let_ op k) m tr = op.wp (fun vs =>
      SemExt.OpCode.isDoitSafe op.code = true ∧ wpGen ObsSem.ct Γ Q X (k vs) m tr) := rfl
private theorem wpGen_ct_load {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {t : Ty} {a : Arg Val i64} {k : Val t → Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} : wpGen ObsSem.ct Γ Q X (.load t a k) m tr = (∃ v, loadVal m t
      a.val = some v ∧ wpGen ObsSem.ct Γ Q X (k v) m (tr ++ [.load t a.val])) := rfl
private theorem wpGen_ct_store {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {t : Ty} {v : Arg Val t} {a : Arg Val i64} {k : Expr Val (ContG
      LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} : wpGen ObsSem.ct Γ Q X (.store v a k) m tr =
      (storeOk m t a.val ∧ wpGen ObsSem.ct Γ Q X k (storeMem m t a.val v.val) (tr ++
        [.store t a.val])) := rfl
private theorem wpGen_ct_jnz {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {c : Arg Val Ty.bool} {t e : Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} : wpGen ObsSem.ct Γ Q X (.jnz c t e) m tr = ((c.val = true →
      wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch c.val])) ∧ (c.val = false → wpGen ObsSem.ct Γ Q X e
      m (tr ++ [.branch c.val]))) := rfl
private theorem wpGen_ct_jump {Γ : WpEnvG LeakTrace} {rs ts : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {J : ContG LeakTrace ts} {args : Tup (Arg Val) ts} {m : Mem 64}
    {tr : LeakTrace} : wpGen ObsSem.ct Γ Q X (.jump J args) m tr = J (vals args) m tr := rfl
local syntax "t_ct_unfold" : tactic
local macro_rules | `(tactic| t_ct_unfold) => `(tactic|
  simp only [wpGen_ct_ret, wpGen_ct_let, wpGen_ct_load, wpGen_ct_store, wpGen_ct_jnz,
    wpGen_ct_jump, Op.wp, op1, op2, op3, vals, Arg.val, Blocks.get_here, Blocks.get_there,
    OpCode.isDoitSafe, Ty.hasFloat, Ty.bswapOk, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_false, OpCode.wp_add, OpCode.wp_sub, OpCode.wp_and, OpCode.wp_or, OpCode.wp_xor,
    OpCode.wp_not, OpCode.wp_shl, OpCode.wp_lshr, OpCode.wp_rotr, OpCode.wp_bswap, OpCode.wp_cmp,
    OpCode.wp_copy, lift1, lift2, liftCmp, cast_eq, eq_self, true_and, and_true])
private theorem wpGen_ct_call_has {Γ : WpEnvG LeakTrace} {rs as bs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} (P : PostG
      LeakTrace bs) (hp : Γ.call f as bs (vals args) m (tr ++ [.call f]) P (fun _ _ _ _ _ =>
      False)) (hk : ∀ r m' tr', P r m' tr' → wpGen ObsSem.ct Γ Q X (k r) m' tr') :
    wpGen ObsSem.ct Γ Q X (.call f args k) m tr :=
  ⟨P, fun _ _ _ _ _ => False, hp, hk, fun _ _ _ _ _ hf => False.elim hf⟩
private theorem wpGen_ct_join_group {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {bodies : Tup
      (ContG LeakTrace) [ts] → Blocks Val (ContG LeakTrace) rs [ts]} {entry : Tup (ContG LeakTrace)
      [ts] → Expr Val (ContG LeakTrace) rs} (P : Tup Val ts → Mem 64 → LeakTrace → Prop) (hb :
      ∀ (J : ContG LeakTrace ts) xs m' tr', P xs m' tr' → wpGen ObsSem.ct Γ Q X ((bodies (J,
        ())).get .here xs) m' tr') (he : ∀ (J : ContG LeakTrace ts), (∀ xs m' tr', P xs m' tr' →
      J xs m' tr') → wpGen ObsSem.ct Γ Q X (entry (J, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group bodies entry) m tr := by
  rintro ⟨J, ⟨⟩⟩ hcl; have hcl' := (closedG_iff ObsSem.ct Γ Q X (bodies (J, ())) (J, ())).mp hcl
  exact he J fun xs m' tr' hp => hcl' ts .here xs m' tr' (hb J xs m' tr' hp)
private theorem wpGen_ct_loop_group {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {bodies : Tup
      (ContG LeakTrace) [ts] → Blocks Val (ContG LeakTrace) rs [ts]} {entry : Tup (ContG LeakTrace)
      [ts] → Expr Val (ContG LeakTrace) rs} (Inv : Nat → Tup Val ts → Mem 64 → LeakTrace → Prop)
    (hb : ∀ (J : ContG LeakTrace ts) n xs m' tr', (∀ n' ys m'' tr'', n' < n → Inv n' ys m'' tr''
        → J ys m'' tr'') → Inv n xs m' tr' → wpGen ObsSem.ct Γ Q X ((bodies (J, ())).get .here xs)
      m' tr') (he : ∀ (J : ContG LeakTrace ts), (∀ n xs m' tr', Inv n xs m' tr' → J xs m' tr') →
      wpGen ObsSem.ct Γ Q X (entry (J, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group bodies entry) m tr := by
  rintro ⟨J, ⟨⟩⟩ hcl; have hcl' := (closedG_iff ObsSem.ct Γ Q X (bodies (J, ())) (J, ())).mp hcl
  exact he J fun n => Nat.strongRecOn n fun k ih xs m' tr' hinv => hcl' ts .here xs m' tr'
    (hb J k xs m' tr' (fun n' ys m'' tr'' hlt h => ih n' hlt ys m'' tr'' h) hinv)
private theorem wpGen_ct_initKRange {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {kptr : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (count start : Nat) (hbound : start + count ≤ 80)
    {m : Mem 64} {tr : LeakTrace} (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆
      R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ iterLeak start count fun i =>
      [.store i64 (kptr + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (initKRangeK kptr count start k) m tr := by
  induction count generalizing start m tr with
  | zero => simpa [initKRangeK, iterLeak] using hk m hm
  | succ c ih =>
    dsimp only [initKRangeK]; t_ct_unfold
    have hst := store_region_u64 (k512Imm start) (a := kptr) (len := 640) (off := 8 * start)
      (by omega) (by decide) hm
    exact ⟨hst.1, ih (start + 1) (by omega) hst.2 fun m' hm' => by
      simpa only [iterLeak, ← List.append_assoc] using hk m' hm'⟩
private theorem wpGen_ct_for1 {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {lim : Arg Val i64} {nLim : BitVec 64} (hlim : lim.val = nLim)
    (step : Val i64 → ContG LeakTrace [i64] → Expr Val (ContG LeakTrace) rs)
    {k : Expr Val (ContG LeakTrace) rs} (Inv : Nat → Mem 64 → Prop) (lstep : Nat → LeakTrace)
    {m : Mem 64} {tr : LeakTrace} (hm : Inv 0 m) (hstep : ∀ J i m' tr', i < nLim.toNat → Inv i m' →
      tr' = tr ++ iterLeak 0 i (fun j => [.branch true] ++ lstep j) ++ [.branch true] →
      (∀ m'' tr'', Inv (i + 1) m'' → tr'' = tr' ++ lstep i → J (BitVec.ofNat 64 (i + 1), ()) m''
        tr'') → wpGen ObsSem.ct Γ Q X (step (BitVec.ofNat 64 i) J) m' tr') (hk : ∀ m',
      Inv nLim.toNat m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ forLeak nLim.toNat lstep)) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
        .group (sig := [[i64]]) (fun Ls => .cons (fun p =>
            .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl, args := (.var p.1, lim,
              ()) } fun c => .jnz (.var c.1) (step p.1 Ls.1) (.jump Js.1 ())) .nil)
          fun Ls => .jump Ls.1 (.imm 0#64, ())) m tr := by
  subst hlim
  refine wpGen_ct_join_group (fun _ m' tr' => Inv lim.val.toNat m' ∧ tr' = tr ++
      forLeak lim.val.toNat lstep) ?_ ?_
  · exact fun _ _ m' tr' ⟨hm', htr'⟩ => htr' ▸ hk m' hm'
  · intro Jdone hJdone
    refine wpGen_ct_loop_group (fun n (idx, _) m' tr' => n ≤ lim.val.toNat ∧
        idx = BitVec.ofNat 64 (lim.val.toNat - n) ∧ Inv (lim.val.toNat - n) m' ∧
        tr' = tr ++ iterLeak 0 (lim.val.toNat - n) fun j => [.branch true] ++ lstep j) ?_ ?_
    · intro J n (idx, _) m' tr' ih ⟨hn, hidx, hm', htr'⟩
      t_ct_unfold; dsimp only [CmpOp.evalBits]; let i := lim.val.toNat - n
      have hult := bv64_ult_iff (i := i) (c := lim.val) (by omega); rw [← hidx] at hult
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · have hi := hult.1 hc; rw [hc, hidx]
        refine hstep J i m' _ hi hm' (htr' ▸ rfl) fun m'' tr'' hm'' htr'' => ?_
        have hsub : lim.val.toNat - (lim.val.toNat - (i + 1)) = i + 1 := by omega
        refine ih (lim.val.toNat - (i + 1)) _ _ _ (by omega)
          ⟨by omega, by rw [hsub], by rw [hsub]; exact hm'', ?_⟩
        rw [hsub, htr'', htr']; exact trace_loop_step tr i lstep
      · have := hult.2 hc; have heq : i = lim.val.toNat := by omega
        rw [hc]; refine hJdone () _ _ ⟨heq ▸ hm', ?_⟩
        simp only [htr', i, heq, forLeak, List.append_assoc]
    · intro J hJ; t_ct_unfold; exact hJ lim.val.toNat (0#64, ()) m tr
        ⟨Nat.le_refl _, by simp, (Nat.sub_self _).symm ▸ hm, by simp [iterLeak]⟩
private theorem wpGen_ct_zeroU64 {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst count : BitVec 64)
    {len : Nat} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hfit : 8 * count.toNat ≤ len) (hle : len ≤ 2 ^ 64)
    (hm : (region dst len ⋆ R) m) (hk : ∀ m', (region dst len ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m'
      (tr ++ forLeak count.toNat fun i => [.store i64 (dst + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (zeroU64K dst count k) m tr := by
  refine wpGen_ct_for1 (lim := .imm count) (nLim := count) rfl (k := k)
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var dst) (.var o)) fun (p, _) => .store (t := i64) (.imm 0#64)
        (.var p) (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region dst len ⋆ R) m') (fun i => [.store i64 (dst + BitVec.ofNat 64 (8 * i))])
    hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold; rw [bv64_shl3_eq]
  have hst := store_region_u64 0#64 (a := dst) (len := len) (off := 8 * i) (by omega) hle hm'
  exact ⟨hst.1, bv64_ofNat_add_one i ▸ hJ _ _ hst.2 rfl⟩
private theorem wpGen_ct_copyBytes {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst src nBytes : BitVec 64)
    {dlen slen : Nat} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hd : nBytes.toNat ≤ dlen) (hs : nBytes.toNat ≤ slen)
    (hdle : dlen ≤ 2 ^ 64) (hsle : slen ≤ 2 ^ 64) (hm : (region dst dlen ⋆ region src slen ⋆ R) m)
    (hk : ∀ m', (region dst dlen ⋆ region src slen ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m'
      (tr ++ forLeak nBytes.toNat fun i =>
        [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst + BitVec.ofNat 64 i)])) :
    wpGen ObsSem.ct Γ Q X (copyBytesK dst src nBytes k) m tr := by
  refine wpGen_ct_for1 (lim := .var nBytes) (nLim := nBytes) rfl (k := k)
    (step := fun idx J => .let_ (op2 (.add i64) (.var src) (.var idx)) fun (sp, _) =>
      .load i8 (.var sp) fun b => .let_ (op2 (.add i64) (.var dst) (.var idx)) fun (dp, _) =>
      .store (.var b) (.var dp) (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) =>
      .jump J (.var nx, ()))) (fun _ m' => (region dst dlen ⋆ region src slen ⋆ R) m')
    (fun i => [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst + BitVec.ofNat 64 i)]) hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold
  have ⟨v, hv⟩ := loadVal_region_u8 (a := src) (len := slen) (i := i) (R := region dst dlen ⋆ R)
    (by omega) hsle (sep_cast hm' (by ac_rfl))
  have hst := store_region_u8 v (a := dst) (len := dlen) (i := i) (R := region src slen ⋆ R)
    (by omega) hdle (sep_cast hm' (by ac_rfl))
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸
    hJ _ _ (sep_cast hst.2 (by ac_rfl)) (by simp [List.append_assoc])⟩
private theorem wpGen_ct_xorPadBlock {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst src padWord : BitVec 64)
    {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (hm : (region dst 128 ⋆ region src 128 ⋆ R) m)
    (hk : ∀ m', (region dst 128 ⋆ region src 128 ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m'
      (tr ++ forLeak 16 fun i =>
        [.load i64 (src + BitVec.ofNat 64 (8 * i)), .store i64 (dst + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (xorPadBlockK dst src padWord k) m tr := by
  refine wpGen_ct_for1 (lim := .imm 16#64) (nLim := 16#64) rfl (k := k)
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var src) (.var o)) fun (sp, _) => .load i64 (.var sp) fun v =>
      .let_ (op2 (.xor i64) (.var v) (.imm padWord)) fun (x, _) =>
      .let_ (op2 (.add i64) (.var dst) (.var o)) fun (dp, _) => .store (.var x) (.var dp)
        (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region dst 128 ⋆ region src 128 ⋆ R) m')
    (fun i => [.load i64 (src + BitVec.ofNat 64 (8 * i)),
      .store i64 (dst + BitVec.ofNat 64 (8 * i))]) hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold; rw [bv64_shl3_eq]
  rw [show (16#64 : BitVec 64).toNat = 16 by decide] at hi
  have ⟨v, hv⟩ := loadVal_region_u64 (a := src) (len := 128) (off := 8 * i)
    (R := region dst 128 ⋆ R) (by omega) (by decide) (sep_cast hm' (by ac_rfl))
  have hst := store_region_u64 (v ^^^ padWord) (a := dst) (len := 128) (off := 8 * i)
    (R := region src 128 ⋆ R) (by omega) (by decide) (sep_cast hm' (by ac_rfl))
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸
    hJ _ _ (sep_cast hst.2 (by ac_rfl)) (by simp [List.append_assoc])⟩
private theorem wpGen_ct_round1K {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} (a b c d e f g h kt wt : BitVec 64) (k : BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG
      LeakTrace) rs) {m : Mem 64} {tr : LeakTrace} (hk : ∀ a' b' c' d' e' f' g' h',
      wpGen ObsSem.ct Γ Q X (k a' b' c' d' e' f' g' h') m tr) :
    wpGen ObsSem.ct Γ Q X (sha512Round1K a b c d e f g h kt wt k) m tr := by
  dsimp only [sha512Round1K]; t_ct_unfold; exact hk _ _ _ _ _ _ _ _
@[expose] public def loads8 (st : BitVec 64) : LeakTrace :=
  ([st, st + 8, st + 16, st + 24, st + 32, st + 40, st + 48, st + 56] : List _).map (.load i64)
@[expose] public def stores8 (st : BitVec 64) : LeakTrace :=
  ([st, st + 8, st + 16, st + 24, st + 32, st + 40, st + 48, st + 56] : List _).map (.store i64)
@[expose] public def sha512InitKLeak (kptr : BitVec 64) : LeakTrace :=
  iterLeak 0 80 fun i => [.store i64 (kptr + BitVec.ofNat 64 (8 * i))]
@[expose] public def sha512InitIvLeak (st : BitVec 64) : LeakTrace := stores8 st
@[expose] public def sha512StoreBeLeak (out st : BitVec 64) : LeakTrace := forLeak 8 fun i =>
  [.load i64 (st + BitVec.ofNat 64 (8 * i)), .store i64 (out + BitVec.ofNat 64 (8 * i))]
@[expose] public def doWhileLeak (start count : Nat) (body : Nat → LeakTrace) : LeakTrace :=
  iterLeak start count fun i => body i ++ [.branch (decide (i + 1 < start + count))]
private theorem bv64_add1_ult {i : Nat} (hi : i + 1 < 2 ^ 64) (c : BitVec 64) :
    CmpOp.ult.evalBits (BitVec.ofNat 64 i + (1 : BitVec 64)) c = decide (i + 1 < c.toNat) := by
  simp only [CmpOp.evalBits, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat,
    show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt hi]
@[expose] public def sha512CompressWLeak (st blk kptr wptr : BitVec 64) : LeakTrace :=
  loads8 st ++ doWhileLeak 0 16 (fun i => [.load i64 (blk + BitVec.ofNat 64 (8 * i)),
    .store i64 (wptr + BitVec.ofNat 64 (8 * i)), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]) ++
  doWhileLeak 16 64 (fun i => [.load i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))),
    .load i64 (wptr + BitVec.ofNat 64 (8 * ((i + 1) % 16))), .load i64 (wptr + BitVec.ofNat 64
      (8 * ((i + 9) % 16))), .load i64 (wptr + BitVec.ofNat 64 (8 * ((i + 14) % 16))),
    .store i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))), .load i64 (kptr + BitVec.ofNat 64
      (8 * i))]) ++ stores8 st
@[expose] public def sha512CompressLeak (st blk wk : BitVec 64) : LeakTrace :=
  [.call "sha512_init_k"] ++ sha512InitKLeak wk ++ [.call "sha512_compress_w"] ++
  sha512CompressWLeak st blk wk (wk + 640)
private theorem store8_ct (a v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (region a 64 ⋆ R) m) :
    let m1 := storeMem m i64 a v0; let m2 := storeMem m1 i64 (a + 8) v1
    let m3 := storeMem m2 i64 (a + 16) v2; let m4 := storeMem m3 i64 (a + 24) v3
    let m5 := storeMem m4 i64 (a + 32) v4; let m6 := storeMem m5 i64 (a + 40) v5
    let m7 := storeMem m6 i64 (a + 48) v6; storeOk m i64 a ∧ storeOk m1 i64 (a + 8) ∧ storeOk m2
    i64 (a + 16) ∧ storeOk m3 i64 (a + 24) ∧ storeOk m4 i64 (a + 32) ∧ storeOk m5 i64 (a + 40) ∧
    storeOk m6 i64 (a + 48) ∧ storeOk m7 i64 (a + 56) ∧ (region a 64 ⋆ R) (storeMem m7 i64 (a +
    56) v7) := by
  have st v o {m' : Mem 64} (ho : o + 8 ≤ 64) (h : (region a 64 ⋆ R) m') :=
    store_region_u64 v (a := a) (len := 64) (off := o) ho (by decide) h
  have s0 := st v0 0 (by decide) hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at s0
  have s1 := st v1 8 (by decide) s0.2; have s2 := st v2 16 (by decide) s1.2
  have s3 := st v3 24 (by decide) s2.2; have s4 := st v4 32 (by decide) s3.2
  have s5 := st v5 40 (by decide) s4.2; have s6 := st v6 48 (by decide) s5.2
  have s7 := st v7 56 (by decide) s6.2
  exact ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, s7.2⟩
public theorem sha512InitK_ct (Γ : WpEnvG LeakTrace) {kptr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace} (hm : (region
      kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆ R) m' → Q () m' (tr ++ sha512InitKLeak
      kptr)) : Func.wpGen ObsSem.ct Γ sha512InitKFn.body (kptr, ()) m tr Q X :=
  wpGen_ct_initKRange 80 0 (by decide) hm hk
public theorem sha512InitIv_ct (Γ : WpEnvG LeakTrace) {st : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace} (hm : (region
      st 64 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ R) m' → Q () m' (tr ++ sha512InitIvLeak st)) :
    Func.wpGen ObsSem.ct Γ sha512InitIvFn.body (st, ()) m tr Q X := by
  dsimp only [Func.wpGen, sha512InitIvFn, sha512InitIvLeak, stores8]; t_ct_unfold
  have s := store8_ct st initState512.h0 initState512.h1 initState512.h2 initState512.h3
    initState512.h4 initState512.h5 initState512.h6 initState512.h7 hm
  exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.1, by simpa [sha512InitIvLeak, stores8, List.append_assoc,
      BitVec.ofNat_eq_ofNat] using hk _ s.2.2.2.2.2.2.2.2⟩
public theorem sha512StoreBe_ct (Γ : WpEnvG LeakTrace) {out st : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (hm : (region out 64 ⋆ region st 64 ⋆ R) m)
    (hk : ∀ m', (region out 64 ⋆ region st 64 ⋆ R) m' → Q () m' (tr ++ sha512StoreBeLeak out st)) :
    Func.wpGen ObsSem.ct Γ sha512StoreBeFn.body (out, st, ()) m tr Q X := by
  refine wpGen_ct_for1 (lim := .imm 8#64) (nLim := 8#64) rfl (k := .ret (rs := []) ())
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var st) (.var o)) fun (sp, _) => .load i64 (.var sp) fun v =>
      .let_ (op1 (.bswap i64) (.var v)) fun (b, _) => .let_ (op2 (.add i64) (.var out) (.var o))
        fun (op, _) => .store (.var b) (.var op) (.let_ (op2 (.add i64) (.var idx) (.imm 1))
          fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region out 64 ⋆ region st 64 ⋆ R) m') (fun i =>
      [.load i64 (st + BitVec.ofNat 64 (8 * i)), .store i64 (out + BitVec.ofNat 64 (8 * i))])
    hm ?_ (fun m' hm' => by simpa [wpGen, sha512StoreBeLeak] using hk m' hm')
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold; rw [bv64_shl3_eq]
  rw [show (8#64 : BitVec 64).toNat = 8 by decide] at hi
  have ⟨v, hv⟩ := loadVal_region_u64 (a := st) (len := 64) (off := 8 * i) (R := region out 64 ⋆ R)
    (by omega) (by decide) (sep_cast hm' (by ac_rfl))
  have hst := store_region_u64 (bswapBits v) (a := out) (len := 64) (off := 8 * i)
    (R := region st 64 ⋆ R) (by omega) (by decide) (sep_cast hm' (by ac_rfl))
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸ hJ _ _ (sep_cast hst.2 (by ac_rfl))
    (by simp [List.append_assoc])⟩
private theorem wpGen_ct_doWhile8_step {Γ : WpEnvG LeakTrace}
    {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    {Jloop : ContG LeakTrace [i64, i64, i64, i64, i64, i64, i64, i64, i64]}
    {Jdone : ContG LeakTrace [i64, i64, i64, i64, i64, i64, i64, i64]}
    {body : Nat → LeakTrace} {Inv : Mem 64 → Prop} {start count n : Nat}
    {idx a b c d e f g h : BitVec 64} {m : Mem 64} {tr0 tr' : LeakTrace}
    (hn1 : 1 ≤ n) (hnc : n ≤ count) (hbnd : start + count < 2 ^ 64)
    (hidx : idx = BitVec.ofNat 64 (start + count - n)) (hm : Inv m)
    (htr : tr' = tr0 ++ iterLeak start (count - n) (fun j => body j ++
        [.branch (decide (j + 1 < start + count))]) ++ body (start + count - n))
    (ih : ∀ n' ys m' tr'', n' < n → 1 ≤ n' ∧ n' ≤ count ∧
      ys.1 = BitVec.ofNat 64 (start + count - n') ∧ Inv m' ∧ tr'' = tr0 ++ iterLeak start
        (count - n') (fun j => body j ++ [.branch (decide (j + 1 < start + count))]) →
      Jloop ys m' tr'')
    (hdone : ∀ ys m' tr'', Inv m' ∧ tr'' = tr0 ++ doWhileLeak start count body → Jdone ys m' tr'') :
    wpGen ObsSem.ct Γ Q X (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) =>
      .let_ (op2 (.cmp .ult i64 .bool rfl) (.var nx) (.imm (BitVec.ofNat 64 (start + count))))
        fun (more, _) => .jnz (.var more) (.jump Jloop (.var nx, .var a, .var b, .var c, .var d,
          .var e, .var f, .var g, .var h, ())) (.jump Jdone (.var a, .var b, .var c, .var d,
          .var e, .var f, .var g, .var h, ()))) m tr' := by
  let i := start + count - n; t_ct_unfold; subst hidx
  rw [bv64_add1_ult (i := i) (by omega) (BitVec.ofNat 64 (start + count)), bv64_toNat_ofNat_lt hbnd]
  have hstep := iterLeak_append_one start (count - n)
    (fun j => body j ++ [.branch (decide (j + 1 < start + count))])
  rw [show start + (count - n) = i by omega] at hstep
  have htr_next : tr' ++ [.branch (decide (i + 1 < start + count))] = tr0 ++
      iterLeak start (count - n + 1) (fun j => body j ++
        [.branch (decide (j + 1 < start + count))]) := by
    rw [htr, List.append_assoc, List.append_assoc tr0, hstep]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hi_lt : i + 1 < start + count := of_decide_eq_true hlt
    have hsub : count - (start + count - (i + 1)) = count - n + 1 := by omega
    rw [bv64_ofNat_add_one]; exact ih (start + count - (i + 1)) _ _ _ (by omega) ⟨by omega,
      by omega, by rw [show start + count - (start + count - (i + 1)) = i + 1 by omega], hm,
      by rw [hsub]; exact htr_next⟩
  · have hcount : count - n + 1 = count := by have := of_decide_eq_false hge; omega
    rw [hcount] at htr_next; exact hdone _ _ _ ⟨hm, by simpa only [doWhileLeak] using htr_next⟩
public theorem sha512CompressW_ct (Γ : WpEnvG LeakTrace) {st blk kptr wk : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace}
    (hm : (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m)
    (hk : ∀ m', (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' →
      Q () m' (tr ++ sha512CompressWLeak st blk kptr wk)) :
    Func.wpGen ObsSem.ct Γ sha512CompressWFn.body (st, blk, kptr, wk, ()) m tr Q X := by
  dsimp only [Func.wpGen, sha512CompressWFn, sha512CompressWLeak]; t_ct_unfold
  have hms : (region st 64 ⋆ (region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hl off (ho : off + 8 ≤ 64) :=
    loadVal_region_u64 (a := st) (len := 64) (off := off) ho (by decide) hms
  have l0 := hl 0 (by decide); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at l0
  have ⟨h0, hl0⟩ := l0; have ⟨h1, hl1⟩ := hl 8 (by decide)
  have ⟨h2, hl2⟩ := hl 16 (by decide); have ⟨h3, hl3⟩ := hl 24 (by decide)
  have ⟨h4, hl4⟩ := hl 32 (by decide); have ⟨h5, hl5⟩ := hl 40 (by decide)
  have ⟨h6, hl6⟩ := hl 48 (by decide); have ⟨h7, hl7⟩ := hl 56 (by decide)
  refine ⟨h0, hl0, h1, hl1, h2, hl2, h3, hl3, h4, hl4, h5, hl5, h6, hl6, h7, hl7, ?_⟩
  let body1 : Nat → LeakTrace := fun i => [.load i64 (blk + BitVec.ofNat 64 (8 * i)),
    .store i64 (wk + BitVec.ofNat 64 (8 * i)), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]
  let body2 : Nat → LeakTrace := fun i => [.load i64 (wk + BitVec.ofNat 64 (8 * (i % 16))),
    .load i64 (wk + BitVec.ofNat 64 (8 * ((i + 1) % 16))), .load i64 (wk + BitVec.ofNat 64
      (8 * ((i + 9) % 16))), .load i64 (wk + BitVec.ofNat 64 (8 * ((i + 14) % 16))),
    .store i64 (wk + BitVec.ofNat 64 (8 * (i % 16))), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]
  let tr0 := tr ++ loads8 st; let tr1 := tr0 ++ doWhileLeak 0 16 body1
  refine wpGen_ct_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64]) (fun _ m' tr' =>
      (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' ∧ tr' = tr1) ?_ ?_
  · rintro _ ⟨a'', b'', c'', d'', e'', f'', g'', h'', ⟨⟩⟩ m' tr' ⟨hm', htr'⟩
    subst htr'; t_ct_unfold
    refine wpGen_ct_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64]) (fun _ m'' tr'' =>
        (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m'' ∧
        tr'' = tr1 ++ doWhileLeak 16 64 body2) ?_ ?_
    · rintro D ⟨a', b', c', d', e', f', g', h', ⟨⟩⟩ m'' tr'' ⟨hm'', htr''⟩; t_ct_unfold
      have s := store8_ct st (h0 + a') (h1 + b') (h2 + c') (h3 + d') (h4 + e') (h5 + f')
        (h6 + g') (h7 + h') (sep_cast hm'' (by ac_rfl) :
          (region st 64 ⋆ (region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R)) m'')
      have htr_fin : tr1 ++ doWhileLeak 16 64 body2 ++ [.store i64 st] ++ [.store i64 (st + 8)] ++
          [.store i64 (st + 16)] ++ [.store i64 (st + 24)] ++ [.store i64 (st + 32)] ++ [.store
          i64 (st + 40)] ++ [.store i64 (st + 48)] ++ [.store i64 (st + 56)] = tr ++
          sha512CompressWLeak st blk kptr wk := by
        dsimp only [tr1, tr0, sha512CompressWLeak, stores8]
        simp only [List.append_assoc, List.map_cons, List.map_nil]; rfl
      exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.1, htr'' ▸ htr_fin ▸ hk _ (sep_cast s.2.2.2.2.2.2.2.2 (by ac_rfl))⟩
    · intro Jdone2 hJdone2
      refine wpGen_ct_loop_group (fun n (idx, _, _, _, _, _, _, _, _, ()) m'' tr'' => 1 ≤ n ∧
          n ≤ 64 ∧ idx = BitVec.ofNat 64 (80 - n) ∧ (region st 64 ⋆ region blk 128 ⋆
            region kptr 640 ⋆ region wk 128 ⋆ R) m'' ∧ tr'' = tr1 ++ iterLeak 16 (64 - n) fun i =>
            body2 i ++ [.branch (decide (i + 1 < 80))]) ?_ ?_
      · intro J2 n (idx, a, b, c, d, e, f, g, h, ()) m'' tr'' ih ⟨hn1, hn64, hidx, hm'', htr''⟩
        t_ct_unfold; let i := 80 - n
        have hm16 k : 8 * ((i + k) % 16) + 8 ≤ 128 := by
          have := Nat.mod_lt (i + k) (by decide : 0 < 16); omega
        let hldW k := loadVal_region_u64 (a := wk) (len := 128) (off := 8 * ((i + k) % 16))
          (R := region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (hm16 k) (by decide)
          (sep_cast hm'' (by ac_rfl))
        have hr0 : (BitVec.ofNat 64 i &&& (15 : BitVec 64)) <<< (BitVec.toNat (3 : BitVec 64) % 64)
            = BitVec.ofNat 64 (8 * (i % 16)) := by simpa using bv64_ring_mod16 i 0
        rw [hidx, hr0]; have ⟨w0, hw0⟩ : ∃ v, loadVal m'' i64 (wk + BitVec.ofNat 64 (8 * (i % 16)))
          = some v := by simpa only [Nat.add_zero] using hldW 0
        rw [show (80 - n : Nat) = i from rfl, bv64_ring_mod16 i 1, show (1 : BitVec 64).toNat = 1
          from rfl]; have ⟨w1, hw1⟩ := hldW 1
        rw [bv64_ring_mod16 i 9, show (9 : BitVec 64).toNat = 9 from rfl]; have ⟨w9, hw9⟩ := hldW 9
        rw [bv64_ring_mod16 i 14, show (14 : BitVec 64).toNat = 14 from rfl]
        have ⟨w14, hw14⟩ := hldW 14
        let wnew := w0 + (w1.rotateRight 1 ^^^ w1.rotateRight 8 ^^^ (w1 >>> 7)) + w9 +
          (w14.rotateRight 19 ^^^ w14.rotateRight 61 ^^^ (w14 >>> 6))
        have hst := store_region_u64 wnew (a := wk) (len := 128) (off := 8 * (i % 16)) (R := region
          st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (hm16 0) (by decide) (sep_cast hm'' (by
          ac_rfl))
        rw [bv64_shl3_eq]; have ⟨kt, hkt⟩ := loadVal_region_u64 (a := kptr) (len := 640) (off := 8
          * i) (R := region st 64 ⋆ region blk 128 ⋆ region wk 128 ⋆ R) (by omega) (by decide)
          (sep_cast hst.2 (by ac_rfl))
        refine ⟨w0, hw0, w1, hw1, w9, hw9, w14, hw14, hst.1, kt, hkt,
          wpGen_ct_round1K _ _ _ _ _ _ _ _ kt wnew _ fun _ _ _ _ _ _ _ _ => ?_⟩
        exact wpGen_ct_doWhile8_step (start := 16) (count := 64) (body := body2) (Inv := region st
          64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) hn1 hn64 (by decide) rfl
          (sep_cast hst.2 (by ac_rfl)) (by rw [htr'']; simp only [body2, List.append_assoc]; rfl)
          ih hJdone2
      · intro J2 hJ2; t_ct_unfold; exact hJ2 64 (16#64, _, _, _, _, _, _, _, _, ()) m' tr1
          ⟨by decide, Nat.le_refl _, rfl, hm', by simp [iterLeak]⟩
  · intro Jdone1 hJdone1
    refine wpGen_ct_loop_group (fun n (idx, _, _, _, _, _, _, _, _, ()) m' tr' => 1 ≤ n ∧ n ≤ 16
        ∧ idx = BitVec.ofNat 64 (16 - n) ∧ (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
          region wk 128 ⋆ R) m' ∧ tr' = tr0 ++ iterLeak 0 (16 - n) fun i => body1 i ++ [.branch
          (decide (i + 1 < 16))]) ?_ ?_
    · intro J1 n (idx, a, b, c, d, e, f, g, h, ()) m' tr' ih ⟨hn1, hn16, hidx, hm', htr'⟩
      t_ct_unfold; let i := 16 - n; rw [hidx, bv64_shl3_eq]
      have ⟨rv, hrv⟩ := loadVal_region_u64 (a := blk) (len := 128) (off := 8 * i) (R := region st
        64 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (by omega) (by decide) (sep_cast hm' (by ac_rfl))
      have hst := store_region_u64 (bswapBits rv) (a := wk) (len := 128) (off := 8 * i) (R :=
        region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (by omega) (by decide) (sep_cast hm'
        (by ac_rfl))
      have ⟨kt, hkt⟩ := loadVal_region_u64 (a := kptr) (len := 640) (off := 8 * i) (R := region st
        64 ⋆ region blk 128 ⋆ region wk 128 ⋆ R) (by omega) (by decide) (sep_cast hst.2 (by ac_rfl))
      refine ⟨rv, hrv, hst.1, kt, hkt,
        wpGen_ct_round1K _ _ _ _ _ _ _ _ kt _ _ fun _ _ _ _ _ _ _ _ => ?_⟩
      exact wpGen_ct_doWhile8_step (start := 0) (count := 16) (body := body1) (Inv := region st 64
        ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) hn1 hn16 (by decide) rfl
        (sep_cast hst.2 (by ac_rfl)) (by rw [htr']; simp only [body1, List.append_assoc]; rfl) ih
        hJdone1
    · intro J1 hJ1; t_ct_unfold; refine hJ1 16 (0#64, _, _, _, _, _, _, _, _, ()) m _ ⟨by decide,
        Nat.le_refl _, by simp, hm, by simp [tr0, loads8, iterLeak, List.append_assoc,
        BitVec.ofNat_eq_ofNat]⟩
private theorem region_slice (a : BitVec 64) {off slice len : Nat} (h1 : off + slice ≤ len)
    (h2 : len ≤ 2 ^ 64) : region a len = (region a off ⋆ region (a + BitVec.ofNat 64 off) slice ⋆
      region (a + BitVec.ofNat 64 (off + slice)) (len - (off + slice))) := by
  have hs1 : region a (off + (len - off)) =
      region a off ⋆ region (a + BitVec.ofNat 64 off) (len - off) := region_split (by omega)
  have hs2 : region (a + BitVec.ofNat 64 off) (slice + (len - (off + slice))) = region (a +
      BitVec.ofNat 64 off) slice ⋆ region (a + BitVec.ofNat 64 (off + slice))
      (len - (off + slice)) := by
    rw [region_split (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show off + (len - off) = len by omega] at hs1
  rw [show slice + (len - (off + slice)) = len - off by omega] at hs2
  rw [hs1, hs2, ← sep_assoc]

@[expose] public def sha512CompressBlocksLeak (st data n kptr wk : BitVec 64) : LeakTrace :=
  forLeak n.toNat fun i => [.call "sha512_compress_w"] ++ sha512CompressWLeak st (data +
    BitVec.ofNat 64 (128 * i)) kptr wk
@[expose] public def sha512FinalizeTailLeak (st tail len kptr wk : BitVec 64) : LeakTrace :=
  let blk := wk + 128
  forLeak 16 (fun i => [.store i64 (blk + BitVec.ofNat 64 (8 * i))]) ++
  forLeak len.toNat (fun i => [.load i8 (tail + BitVec.ofNat 64 i), .store i8 (blk + BitVec.ofNat
    64 i)]) ++ [.store i8 (blk + len)] ++ (if len.toNat < 112 then [.branch true, .store i64 (blk +
      112), .store i64 (blk + 120), .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk
  else [.branch false, .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk ++ forLeak
    14 (fun i => [.store i64 (blk + BitVec.ofNat 64 (8 * i))]) ++ [.store i64 (blk + 112), .store
    i64 (blk + 120), .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk)
@[expose] public def sha512HashKLeak (out msg mlen kptr wk : BitVec 64) : LeakTrace :=
  if mlen.toNat < maxMsgBytes then [.branch false, .call "sha512_init_iv"] ++ sha512InitIvLeak wk
    ++ [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak wk msg (mlen >>> (7 : BitVec
    64)) kptr (wk + 64) ++ [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak wk (msg +
    (mlen &&& ~~~(127 : BitVec 64))) (mlen &&& (127 : BitVec 64)) kptr (wk + 64) ++ [.call
    "sha512_store_be"] ++ sha512StoreBeLeak out wk
  else [.branch true]
@[expose] public def sha512HashLeak (out msg mlen wk : BitVec 64) : LeakTrace :=
  if mlen.toNat < maxMsgBytes then [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
    [.call "sha512_hash_k"] ++ sha512HashKLeak out msg mlen wk (wk + 640) else [.branch true]
@[expose] public def hmacSha512Leak (out key klen msg mlen wk : BitVec 64) : LeakTrace :=
  if klen.toNat < maxMsgBytes then
    if mlen.toNat < maxMsgBytes then
      [.branch false, .branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
      forLeak 16 (fun i => [.store i64 ((wk + 960) + BitVec.ofNat 64 (8 * i))]) ++
      (if 128 < klen.toNat then [.branch true, .call "sha512_hash_k"] ++
          sha512HashKLeak (wk + 960) key klen wk (wk + 640)
      else [.branch false] ++ forLeak klen.toNat fun i =>
          [.load i8 (key + BitVec.ofNat 64 i), .store i8 ((wk + 960) + BitVec.ofNat 64 i)]) ++
      forLeak 16 (fun i => [.load i64 ((wk + 960) + BitVec.ofNat 64 (8 * i)),
         .store i64 ((wk + 832) + BitVec.ofNat 64 (8 * i))]) ++
      [.call "sha512_init_iv"] ++ sha512InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
      sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704) ++
      [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak (wk + 640) msg
        (mlen >>> (7 : BitVec 64)) wk (wk + 704) ++ [.call "sha512_finalize_tail"] ++
      sha512FinalizeTailLeak (wk + 640) (msg + (mlen &&& ~~~(127 : BitVec 64)))
        (mlen &&& (127 : BitVec 64)) wk (wk + 704) ++ [.call "sha512_store_be"] ++
      sha512StoreBeLeak (wk + 1088) (wk + 640) ++ forLeak 16 (fun i =>
        [.load i64 ((wk + 960) + BitVec.ofNat 64 (8 * i)),
         .store i64 ((wk + 832) + BitVec.ofNat 64 (8 * i))]) ++
      [.call "sha512_init_iv"] ++ sha512InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
      sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704) ++ [.call "sha512_finalize_tail"] ++
      sha512FinalizeTailLeak (wk + 640) (wk + 1088) 64 wk (wk + 704) ++
      [.call "sha512_store_be"] ++ sha512StoreBeLeak out (wk + 640)
    else [.branch false, .branch true]
  else [.branch true]
@[expose] public def hkdfExtractSha512Leak (prk salt slen ikm ilen wk : BitVec 64) : LeakTrace :=
  [.call "hmac_sha512"] ++ hmacSha512Leak prk salt slen ikm ilen wk
public abbrev ctSpec (P : Mem 64 → Prop) (l : LeakTrace) :
    PostG LeakTrace [] → Mem 64 → LeakTrace → Prop :=
  fun Q m tr => ∃ R, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q () m' (tr ++ l)
public abbrev ctSpecCond (cond : Prop) [Decidable cond] (P : Mem 64 → Prop) (l : LeakTrace) :
    PostG LeakTrace [i64] → Mem 64 → LeakTrace → Prop := fun Q m tr => if cond then ∃ R, (P ⋆ R) m ∧
  ∀ m', (P ⋆ R) m' → Q (1#64, ()) m' (tr ++ l) else Q (0#64, ()) m (tr ++ l)
@[expose] public def sha512InitKCtSpec : SpecG LeakTrace [i64] [] := fun (kptr, ()) m tr Q _ =>
  ctSpec (region kptr 640) (sha512InitKLeak kptr) Q m tr
@[expose] public def sha512InitIvCtSpec : SpecG LeakTrace [i64] [] := fun (st, ()) m tr Q _ =>
  ctSpec (region st 64) (sha512InitIvLeak st) Q m tr
@[expose] public def sha512StoreBeCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (out, st, ()) m tr Q _ => ctSpec (region out 64 ⋆ region st 64) (sha512StoreBeLeak out st)
    Q m tr
@[expose] public def sha512CompressWCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (st, blk, kptr, wk, ()) m tr Q _ => ctSpec (region st 64 ⋆ region blk 128 ⋆ region kptr 640
    ⋆ region wk 128) (sha512CompressWLeak st blk kptr wk) Q m tr
@[expose] public def sha512CompressCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (st, blk, wk, ()) m tr Q _ => ctSpec (region st 64 ⋆ region blk 128 ⋆ region wk
    compressWorkBytes) (sha512CompressLeak st blk wk) Q m tr
@[expose] public def sha512CompressBlocksCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (st, data, nBlocks, kptr, wk, ()) m tr Q _ => ∃ dataLen R, 128 * nBlocks.toNat ≤ dataLen ∧
    dataLen ≤ 2 ^ 64 ∧ (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆
    R) m ∧ ∀ m', (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' →
    Q () m' (tr ++ sha512CompressBlocksLeak st data nBlocks kptr wk)
@[expose] public def sha512FinalizeTailCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [] :=
  fun (st, tail, len, _tot, kptr, wk, ()) m tr Q _ => ∃ tailLen R, len.toNat ≤ tailLen ∧
    len.toNat < 128 ∧ tailLen ≤ 2 ^ 64 ∧ (region st 64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆
    region wk finalizeWorkBytes ⋆ R) m ∧ ∀ m', (region st 64 ⋆ region tail tailLen ⋆ region kptr
    640 ⋆ region wk finalizeWorkBytes ⋆ R) m' → Q () m' (tr ++ sha512FinalizeTailLeak st tail len
    kptr wk)
@[expose] public def sha512HashKCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, kptr, wk, ()) m tr Q _ => ctSpecCond (mlen.toNat < maxMsgBytes) (region
    out 64 ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆ region wk hashKWorkBytes)
    (sha512HashKLeak out msg mlen kptr wk) Q m tr
@[expose] public def sha512HashCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, wk, ()) m tr Q _ => ctSpecCond (mlen.toNat < maxMsgBytes) (region out 64 ⋆
    region msg mlen.toNat ⋆ region wk hashWorkBytes) (sha512HashLeak out msg mlen wk) Q m tr
@[expose] public def hmacSha512CtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, wk, ()) m tr Q _ => ctSpecCond (klen.toNat < maxMsgBytes ∧
    mlen.toNat < maxMsgBytes) (region out 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
    region wk hmacWorkBytes) (hmacSha512Leak out key klen msg mlen wk) Q m tr
@[expose] public def hkdfExtractSha512CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, wk, ()) m tr Q _ => ctSpecCond (slen.toNat < maxMsgBytes ∧
    ilen.toNat < maxMsgBytes) (region prk 64 ⋆ region salt slen.toNat ⋆ region ikm ilen.toNat ⋆
    region wk hmacWorkBytes) (hkdfExtractSha512Leak prk salt slen ikm ilen wk) Q m tr
@[expose] public def sha512CtEnv : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "sha512_init_k", [Ty.bits 64], [] => sha512InitKCtSpec
    | "sha512_init_iv", [Ty.bits 64], [] => sha512InitIvCtSpec
    | "sha512_store_be", [Ty.bits 64, Ty.bits 64], [] => sha512StoreBeCtSpec
    | "sha512_compress_w", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressWCtSpec
    | "sha512_compress", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512CompressCtSpec
    | "sha512_compress_blocks",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressBlocksCtSpec
    | "sha512_finalize_tail",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512FinalizeTailCtSpec
    | "sha512_hash_k", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => sha512HashKCtSpec
    | "sha512_hash", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        sha512HashCtSpec
    | "hmac_sha512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => hmacSha512CtSpec
    | "hkdf_extract_sha512",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hkdfExtractSha512CtSpec
    | _, _, _ => fun _ _ _ _ _ => False
private theorem ctSpec_call {rs as : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {f : Sym} {args : Tup (Arg Val) as} {k : Expr Val (ContG LeakTrace) rs} {P R : Mem 64 → Prop}
    {l : LeakTrace} {m : Mem 64} {tr : LeakTrace} (hhas : ∀ Q0 X0, ctSpec P l Q0 m (tr ++
      [.call f]) → sha512CtEnv.call f as [] (vals args) m (tr ++ [.call f]) Q0 X0) (hm : (P ⋆ R)
      m) (hk : ∀ m', (P ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m' ((tr ++ [.call f]) ++ l)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := as) (bs := []) f args fun _ => k) m tr :=
  ⟨fun _ m' tr' => (P ⋆ R) m' ∧ tr' = (tr ++ [.call f]) ++ l, fun _ _ _ _ _ => False,
    hhas _ _ ⟨R, hm, fun _ hm' => ⟨hm', rfl⟩⟩, fun _ m' _ ⟨hm', htr'⟩ => htr' ▸ hk m' hm',
    fun _ _ _ _ _ hf => False.elim hf⟩
private theorem ctInitK_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (kptr : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆ R) m' → wpGen
      ObsSem.ct sha512CtEnv Q X k m' (tr ++ [.call "sha512_init_k"] ++ sha512InitKLeak kptr)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64]) (bs := []) "sha512_init_k" (.var kptr, ())
      fun _ => k) m tr :=
  ctSpec_call (P := region kptr 640) (R := R) (fun _ _ h => by
    simpa [sha512CtEnv, sha512InitKCtSpec, vals, Arg.val] using h) hm fun m' hm' => by
    simpa only [List.append_assoc] using hk m' hm'
private theorem ctInitIv_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (st : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region st 64 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ R) m' → wpGen
      ObsSem.ct sha512CtEnv Q X k m' (tr ++ [.call "sha512_init_iv"] ++ sha512InitIvLeak st)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64]) (bs := []) "sha512_init_iv" (.var st, ())
      fun _ => k) m tr :=
  ctSpec_call (P := region st 64) (R := R) (fun _ _ h => by
    simpa [sha512CtEnv, sha512InitIvCtSpec, vals, Arg.val] using h) hm fun m' hm' => by
    simpa only [List.append_assoc] using hk m' hm'
private theorem ctCompressW_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (st blk kptr wk : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} (hm : (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
      region wk 128 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
        region wk 128 ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
      (tr ++ [.call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64, i64, i64]) (bs := [])
      "sha512_compress_w" (.var st, .var blk, .var kptr, .var wk, ()) fun _ => k) m tr :=
  ctSpec_call (P := region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128) (R := R)
    (fun _ _ h => by simpa [sha512CtEnv, sha512CompressWCtSpec, vals, Arg.val] using h) hm
    fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'
private theorem ctStoreBe_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (out st : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region out 64 ⋆ region st 64 ⋆ R) m) (hk : ∀ m', (region out 64 ⋆
      region st 64 ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
      (tr ++ [.call "sha512_store_be"] ++ sha512StoreBeLeak out st)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64]) (bs := []) "sha512_store_be"
      (.var out, .var st, ()) fun _ => k) m tr :=
  ctSpec_call (P := region out 64 ⋆ region st 64) (R := R) (fun _ _ h => by
    simpa [sha512CtEnv, sha512StoreBeCtSpec, vals, Arg.val] using h) hm fun m' hm' => by
    simpa only [List.append_assoc] using hk m' hm'
public theorem sha512Compress_ct :
    ∀ xs m tr Q X, sha512CompressCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512CompressFn.body xs m tr Q X := by
  rintro ⟨st, blk, wk, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩; dsimp only [Func.wpGen, sha512CompressFn]
  have hm1 := sep_region_split (a := wk) (n1 := 640) (n2 := 128) (by decide)
    (sep_cast hm (by ac_rfl) : (region wk (640 + 128) ⋆ (region st 64 ⋆ region blk 128 ⋆ R)) m)
  rw [show BitVec.ofNat 64 640 = (640 : BitVec 64) from rfl] at hm1
  refine ctInitK_call wk (region (wk + 640) 128 ⋆ region st 64 ⋆ region blk 128 ⋆ R)
    (sep_cast hm1 (by ac_rfl)) fun m1 hm1 => by
    t_ct_unfold; refine ctCompressW_call st blk wk (wk + 640) R (sep_cast hm1 (by ac_rfl))
      fun m2 hm2 => by
        t_ct_unfold; have hmg := sep_region_merge (a := wk) (n1 := 640) (n2 := 128) (by decide)
          (sep_cast hm2 (by ac_rfl) : (region wk 640 ⋆ region (wk + 640) 128 ⋆
            (region st 64 ⋆ region blk 128 ⋆ R)) m2)
        simpa [sha512CompressLeak, List.append_assoc] using hQ m2 (sep_cast hmg (by ac_rfl))
public theorem sha512CompressBlocks_ct :
    ∀ xs m tr Q X, sha512CompressBlocksCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512CompressBlocksFn.body xs m tr Q X := by
  rintro ⟨st, data, nBlocks, kptr, wk, ⟨⟩⟩ m tr Q X ⟨dataLen, R, hfit, hdle, hm, hQ⟩
  dsimp only [Func.wpGen, sha512CompressBlocksFn, sha512CompressBlocksLeak]
  let body : Nat → LeakTrace := fun i => [.call "sha512_compress_w"] ++
    sha512CompressWLeak st (data + BitVec.ofNat 64 (128 * i)) kptr wk
  refine wpGen_ct_join_group (ts := []) (fun _ m' tr' => (region st 64 ⋆ region data dataLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R) m' ∧ tr' = tr ++ forLeak nBlocks.toNat body)
    (fun _ _ m' tr' ⟨hm', htr'⟩ => by t_ct_unfold; exact htr' ▸ hQ m' hm')
    fun Jdone hJdone => by
      refine wpGen_ct_loop_group (fun n (idx, ptr, ()) m' tr' => n ≤ nBlocks.toNat ∧
          idx = BitVec.ofNat 64 (nBlocks.toNat - n) ∧ ptr = data + BitVec.ofNat 64
            (128 * (nBlocks.toNat - n)) ∧ (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆
            region wk 128 ⋆ R) m' ∧ tr' = tr ++ iterLeak 0 (nBlocks.toNat - n) fun i =>
            [.branch true] ++ body i) ?_ ?_
      · intro J n (idx, ptr, ()) m' tr' ih ⟨hn, hidx, hptr, hm', htr'⟩
        t_ct_unfold; dsimp only [CmpOp.evalBits]; let i := nBlocks.toNat - n
        have hult := bv64_ult_iff (i := i) (c := nBlocks) (by omega); rw [← hidx] at hult
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · have hi := hult.1 hc; have hsp := hm'
          rw [region_slice data (off := 128 * i) (slice := 128) (len := dataLen) (by omega) hdle]
            at hsp; rw [hc]; rw [← hptr] at hsp
          refine ctCompressW_call st ptr kptr wk (region data (128 * i) ⋆
              region (data + BitVec.ofNat 64 (128 * i + 128)) (dataLen - (128 * i + 128)) ⋆ R)
            (sep_cast hsp (by ac_rfl)) fun m1 hm1 => by
            rw [hptr, show nBlocks.toNat - n = i from rfl] at hm1
            have hum : (region st 64 ⋆ (region data (128 * i) ⋆
                region (data + BitVec.ofNat 64 (128 * i)) 128 ⋆
                region (data + BitVec.ofNat 64 (128 * i + 128)) (dataLen - (128 * i + 128))) ⋆
                region kptr 640 ⋆ region wk 128 ⋆ R) m1 := sep_cast hm1 (by ac_rfl)
            rw [← region_slice data (off := 128 * i) (slice := 128) (len := dataLen)
              (by omega) hdle] at hum; t_ct_unfold
            have hsub : nBlocks.toNat - (nBlocks.toNat - (i + 1)) = i + 1 := by omega
            refine ih (nBlocks.toNat - (i + 1)) _ _ _ (by omega) ⟨by omega,
              by rw [hsub, hidx, bv64_ofNat_add_one],
              by rw [hsub, hptr, BitVec.add_assoc, show (128 : BitVec 64) = BitVec.ofNat 64 128 from
                  rfl, ← BitVec.ofNat_add, show 128 * i + 128 = 128 * (i + 1) by omega],
              hum, by rw [hsub, htr', hptr]; simpa only [body, List.append_assoc] using
                trace_loop_step tr i body⟩
        · have := hult.2 hc; have heq : i = nBlocks.toNat := by omega
          rw [hc]; refine hJdone () _ _ ⟨hm', ?_⟩; simp [htr', i, heq, forLeak, List.append_assoc]
      · intro J hJ; t_ct_unfold; exact hJ nBlocks.toNat (0#64, data, ()) m tr
          ⟨Nat.le_refl _, by simp, by simp [Nat.sub_self], hm, by simp [iterLeak]⟩
private theorem sha512FinalizeTail_ct_emit {st tail kptr wk vhi vlo p112 p120 : Val i64}
    {tailLen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {trPfx : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} (hp112 : p112 = (wk + 128 : BitVec 64) + 112) (hp120 : p120 = (wk +
      128 : BitVec 64) + 120) (hm : (region (wk + 128) 128 ⋆ (region st 64 ⋆ region tail tailLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R)) m) (htr : ∀ m', (region st 64 ⋆ region tail tailLen ⋆
      region kptr 640 ⋆ region wk finalizeWorkBytes ⋆ R) m' → Q () m' (trPfx ++ [.store i64 ((wk +
      128) + 112), .store i64 ((wk + 128) + 120), .call "sha512_compress_w"] ++
      sha512CompressWLeak st (wk + 128) kptr wk)) : wpGen ObsSem.ct sha512CtEnv Q X (.store (t :=
      i64) (.var vhi) (.var p112) (.store (t := i64) (.var vlo) (.var p120) (.call (as := [i64,
      i64, i64, i64]) (bs := []) "sha512_compress_w" (.var st, .var (wk + 128), .var kptr, .var wk,
      ()) fun _ => .ret ()))) m trPfx := by
  subst hp112 hp120; t_ct_unfold
  have h112 := store_region_u64 vhi (a := wk + 128) (len := 128) (off := 112) (R := region tail
    tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) (by decide) (by decide)
    (sep_cast hm (by ac_rfl))
  have h120 := store_region_u64 vlo (a := wk + 128) (len := 128) (off := 120) (R := region tail
    tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) (by decide) (by decide) h112.2
  refine ⟨h112.1, h120.1, ctCompressW_call st (wk + 128) kptr wk (region tail tailLen ⋆ R)
    (sep_cast h120.2 (by ac_rfl)) fun m' hm' => by
      t_ct_unfold; have hmg := sep_region_merge (a := wk) (n1 := 128) (n2 := 128) (by decide)
        (sep_cast hm' (by ac_rfl) : (region wk 128 ⋆ region (wk + 128) 128 ⋆
          (region st 64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆ R)) m')
      simpa [List.append_assoc] using htr m' (sep_cast hmg (by ac_rfl))⟩
public theorem sha512FinalizeTail_ct :
    ∀ xs m tr Q X, sha512FinalizeTailCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512FinalizeTailFn.body xs m tr Q X := by
  rintro ⟨st, tail, len, tot, kptr, wk, ⟨⟩⟩ m tr Q X ⟨tailLen, R, hfit, hlen128, htlen, hm, hQ⟩
  dsimp only [Func.wpGen, sha512FinalizeTailFn, sha512FinalizeTailLeak]; t_ct_unfold; have hm0 := hm
  rw [show finalizeWorkBytes = 128 + 128 from rfl, region_split (by decide),
    show BitVec.ofNat 64 128 = (128 : BitVec 64) from rfl] at hm0
  refine wpGen_ct_zeroU64 (wk + 128) 16#64 (len := 128) (R := region st 64 ⋆ region tail tailLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R) (by decide) (by decide) (sep_cast hm0 (by ac_rfl))
    fun m1 hm1 => wpGen_ct_copyBytes (wk + 128) tail len (dlen := 128) (slen := tailLen)
      (R := region st 64 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (by omega) hfit (by decide) htlen
      (sep_cast hm1 (by ac_rfl)) fun m2 hm2 => by
    t_ct_unfold
    have hst80 := store_region_u8 (128 : BitVec 8) (a := wk + 128) (len := 128) (i := len.toNat)
      (R := region tail tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) hlen128
      (by decide) (sep_cast hm2 (by ac_rfl))
    rw [BitVec.ofNat_toNat] at hst80
    have hult := bv64_ult_const (x := len) (c := 112) (by decide); dsimp only [CmpOp.evalBits]
    refine ⟨hst80.1, fun hlt => ?_, fun hge => ?_⟩
    · have hlt112 := hult.1 hlt; have hlt' : len.ult 112#64 = true := hlt
      exact sha512FinalizeTail_ct_emit (tail := tail) (tailLen := tailLen) (R := R) rfl rfl
        (sep_cast hst80.2 (by ac_rfl)) fun m' hm' => by
          simpa [sha512FinalizeTailLeak, hlt', hlt112, List.append_assoc] using hQ m' hm'
    · have hge112 : ¬ len.toNat < 112 := by have := hult.2 hge; omega
      have hge' : len.ult 112#64 = false := hge
      refine ctCompressW_call st (wk + 128) kptr wk (region tail tailLen ⋆ R) (sep_cast hst80.2
        (by ac_rfl)) fun m3 hm3 => wpGen_ct_zeroU64 (wk + 128) 14#64 (len := 128) (R := region st
        64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (by decide) (by decide)
        (sep_cast hm3 (by ac_rfl)) fun m4 hm4 => sha512FinalizeTail_ct_emit (tail := tail)
          (tailLen := tailLen) (R := R) rfl rfl (sep_cast hm4 (by ac_rfl)) fun m' hm' => by
            simpa [sha512FinalizeTailLeak, hge112, hge', List.append_assoc] using hQ m' hm'
private theorem wpGen_ct_stream_steps {st wk256 out msg mlen kptr : BitVec 64}
    (add128 : Bool) {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64}
    {tr : LeakTrace} (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace)
    (_hmok : mlen.toNat < maxMsgBytes) (hm : (region wk256 256 ⋆ region out 64 ⋆ region st 64 ⋆
      region msg mlen.toNat ⋆ region kptr 640 ⋆ R) m) (hk : ∀ m', (region out 64 ⋆
      region msg mlen.toNat ⋆ region kptr 640 ⋆ region st 64 ⋆ region wk256 256 ⋆ R) m' →
        wpGen ObsSem.ct sha512CtEnv Q X k m' (tr ++ [.call "sha512_compress_blocks"] ++
          sha512CompressBlocksLeak st msg (mlen >>> (7 : BitVec 64)) kptr wk256 ++
          [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st
            (msg + (mlen &&& ~~~(127 : BitVec 64))) (mlen &&& (127 : BitVec 64)) kptr wk256 ++
          [.call "sha512_store_be"] ++ sha512StoreBeLeak out st)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call "sha512_compress_blocks" (as := [i64, i64, i64, i64,
        i64]) (bs := []) (.var st, .var msg, .var (mlen >>> (BitVec.toNat (7 : BitVec 64) % 64)),
        .var kptr, .var wk256, ()) fun _ => .let_ (op2 (.add i64) (.var msg)
        (.var (mlen &&& ~~~(127 : BitVec 64)))) fun (tailp, _) => (
          let callFin := fun tot =>
            Expr.call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
              (.var st, .var tailp, .var (mlen &&& (127 : BitVec 64)), .var tot, .var kptr,
                .var wk256, ()) fun _ => Expr.call "sha512_store_be" (as := [i64, i64]) (bs := [])
                (.var out, .var st, ()) fun _ => k
          cond add128 (Expr.let_ (op2 (.add i64) (.var mlen) (.imm 128)) fun (tot, _) =>
            callFin tot) (callFin mlen))) m tr := by
  have ⟨hq, hrem, hal⟩ := bv64_stream_split mlen
  have hmul : 128 * (mlen >>> (7 : BitVec 64)).toNat ≤ mlen.toNat := by
    rw [show mlen >>> (7 : BitVec 64) = mlen >>> (7 : Nat) from rfl, hq]; exact Nat.mul_div_le _ _
  have hsp_w := hm
  rw [show (256 : Nat) = 128 + 128 from rfl, region_split (by decide),
    show BitVec.ofNat 64 128 = (128 : BitVec 64) from rfl] at hsp_w
  refine wpGen_ct_call_has (fun _ m1 tr1 => (region st 64 ⋆ region msg mlen.toNat ⋆
      region kptr 640 ⋆ region wk256 128 ⋆ (region (wk256 + 128) 128 ⋆ region out 64 ⋆ R)) m1 ∧
      tr1 = tr ++ [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st msg
        (mlen >>> (7 : BitVec 64)) kptr wk256) ?_ ?_
  · t_ct_unfold
    refine ⟨mlen.toNat, region (wk256 + 128) 128 ⋆ region out 64 ⋆ R, hmul, Nat.le_of_lt mlen.isLt,
      sep_cast hsp_w (by ac_rfl), fun m1 hm1 => ⟨hm1, ?_⟩⟩
    rw [show mlen >>> (BitVec.toNat (7 : BitVec 64) % 64) = mlen >>> (7 : BitVec 64) from rfl]
  · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; t_ct_unfold
    have hmg_w : (region out 64 ⋆ region st 64 ⋆ (region wk256 128 ⋆ region
        (wk256 + BitVec.ofNat 64 128) 128) ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆ R) m1 :=
      sep_cast hm1 (by ac_rfl)
    rw [← region_split (by decide), show (128 : Nat) + 128 = 256 from rfl] at hmg_w
    have hfin (tot : BitVec 64) : wpGen ObsSem.ct sha512CtEnv Q X (.call "sha512_finalize_tail"
        (as := [i64, i64, i64, i64, i64, i64]) (bs := []) (.var st, .var (msg + (mlen &&& ~~~(127 :
          BitVec 64))), .var (mlen &&& (127 : BitVec 64)), .var tot, .var kptr, .var wk256, ())
          fun _ => .call "sha512_store_be" (as := [i64, i64]) (bs := []) (.var out, .var st, ())
            fun _ => k) m1 (tr ++ [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st
          msg (mlen >>> (7 : BitVec 64)) kptr wk256) := by
      have hdiv : 128 * (mlen.toNat / 128) + mlen.toNat % 128 = mlen.toNat := Nat.div_add_mod _ _
      have hsp_t := hmg_w
      rw [show mlen.toNat = 128 * (mlen.toNat / 128) + mlen.toNat % 128 from hdiv.symm,
        region_split (by omega)] at hsp_t
      refine wpGen_ct_call_has (fun _ m2 tr2 => (region st 64 ⋆ region (msg + BitVec.ofNat 64
          (128 * (mlen.toNat / 128))) (mlen.toNat % 128) ⋆ region kptr 640 ⋆ region wk256 256 ⋆
          (region msg (128 * (mlen.toNat / 128)) ⋆ region out 64 ⋆ R)) m2 ∧ tr2 = tr ++
          [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st msg (mlen >>>
          (7 : BitVec 64)) kptr wk256 ++ [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st
          (msg + (mlen &&& ~~~(127 : BitVec 64))) (mlen &&& (127 : BitVec 64)) kptr wk256) ?_ ?_
      · simp only [sha512CtEnv, sha512FinalizeTailCtSpec, vals, Arg.val]
        refine ⟨mlen.toNat % 128, region msg (128 * (mlen.toNat / 128)) ⋆ region out 64 ⋆ R,
          by rw [hrem]; exact Nat.le_refl _, by rw [hrem]; exact Nat.mod_lt _ (by decide), by omega,
          ?_, fun m2 hm2 => ⟨hal ▸ hm2, by simp⟩⟩
        rw [hal, show finalizeWorkBytes = 256 from rfl]; exact sep_cast hsp_t (by ac_rfl)
      · rintro ⟨⟩ m2 tr2 ⟨hm2, rfl⟩
        have hmg_m : (region out 64 ⋆ region st 64 ⋆ region wk256 256 ⋆ (region msg (128 *
            (mlen.toNat / 128)) ⋆ region (msg + BitVec.ofNat 64 (128 * (mlen.toNat / 128)))
            (mlen.toNat % 128)) ⋆ region kptr 640 ⋆ R) m2 := sep_cast hm2 (by ac_rfl)
        rw [← region_split (by omega), hdiv] at hmg_m
        exact ctStoreBe_call out st (region msg mlen.toNat ⋆ region kptr 640 ⋆ region wk256 256 ⋆
          R) (sep_cast hmg_m (by ac_rfl)) fun m3 hm3 => by
            simpa only [List.append_assoc] using hk m3 (sep_cast hm3 (by ac_rfl))
    cases add128
    · dsimp only [cond]; exact hfin _
    · dsimp only [cond]; t_ct_unfold; exact hfin _
public theorem sha512HashK_ct :
    ∀ xs m tr Q X, sha512HashKCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512HashKFn.body xs m tr Q X := by
  rintro ⟨out, msg, mlen, kptr, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha512HashKFn, sha512HashKLeak]; dsimp only [sha512HashKCtSpec] at hpre
  t_ct_unfold; have hule := bv64_ule_maxMsg mlen; dsimp only [CmpOp.evalBits]
  refine ⟨fun hge => by simpa [sha512HashKLeak, hule.1 hge, hge] using hpre, fun hlt => ?_⟩
  have hmok := hule.2 hlt; simp only [hmok, ite_true] at hpre; rcases hpre with ⟨R, hm, hQ⟩
  have hm0 := hm; rw [show hashKWorkBytes = 64 + 256 from rfl, region_split (by decide),
    show BitVec.ofNat 64 64 = (64 : BitVec 64) from rfl] at hm0; rw [hlt]
  refine ctInitIv_call wk (region (wk + 64) 256 ⋆ region out 64 ⋆ region msg mlen.toNat ⋆
      region kptr 640 ⋆ R) (sep_cast hm0 (by ac_rfl)) fun m1 hm1 => by
    t_ct_unfold; refine wpGen_ct_stream_steps false Q X hmok (st := wk) (wk256 := wk + 64)
      (out := out) (msg := msg) (kptr := kptr) (R := R) (sep_cast hm1 (by ac_rfl)) fun m2 hm2 => by
        t_ct_unfold; have hmg : (region out 64 ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆
          (region wk 64 ⋆ region (wk + 64) 256) ⋆ R) m2 := sep_cast hm2 (by ac_rfl)
        rw [show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← region_split (by decide)] at hmg
        simpa [sha512HashKLeak, hmok, List.append_assoc] using hQ m2 hmg
public theorem sha512Hash_ct :
    ∀ xs m tr Q X, sha512HashCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512HashFn.body xs m tr Q X := by
  rintro ⟨out, msg, mlen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha512HashFn, sha512HashLeak]; dsimp only [sha512HashCtSpec] at hpre
  t_ct_unfold; have hule := bv64_ule_maxMsg mlen; dsimp only [CmpOp.evalBits]
  refine ⟨fun hge => by simpa [sha512HashLeak, hule.1 hge, hge] using hpre, fun hlt => ?_⟩
  have hmok := hule.2 hlt; simp only [hmok, ite_true] at hpre; rcases hpre with ⟨R, hm, hQ⟩
  have hm0 := hm; rw [show hashWorkBytes = 640 + hashKWorkBytes from rfl, region_split (by decide),
    show BitVec.ofNat 64 640 = (640 : BitVec 64) from rfl] at hm0; rw [hlt]
  refine ctInitK_call wk (region (wk + 640) hashKWorkBytes ⋆ region out 64 ⋆
      region msg mlen.toNat ⋆ R) (sep_cast hm0 (by ac_rfl)) fun m1 hm1 => by
    t_ct_unfold
    refine wpGen_ct_call_has (fun r m2 tr2 => r = (1#64, ()) ∧ (region out 64 ⋆
        region msg mlen.toNat ⋆ region wk 640 ⋆ region (wk + 640) hashKWorkBytes ⋆ R) m2 ∧
        tr2 = tr ++ sha512HashLeak out msg mlen wk) ?_ ?_
    · simp only [sha512CtEnv, sha512HashKCtSpec, ctSpecCond, vals, Arg.val, hmok, ite_true]
      exact ⟨R, sep_cast hm1 (by ac_rfl), fun m2 hm2 => ⟨trivial, hm2, by simp [sha512HashLeak,
        hmok, List.append_assoc]⟩⟩
    · rintro _ m2 tr2 ⟨rfl, hm2, rfl⟩; t_ct_unfold
      have hmg : (region out 64 ⋆ region msg mlen.toNat ⋆ (region wk 640 ⋆ region (wk +
        BitVec.ofNat 64 640) hashKWorkBytes) ⋆ R) m2 := sep_cast hm2 (by ac_rfl)
      rw [← region_split (by decide)] at hmg; exact hQ m2 hmg
private theorem hmacSha512_ct_xor_iv_comp (wk pad : BitVec 64)
    {R0 : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64} {tr0 : LeakTrace}
    (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace) (hm : (region wk 640 ⋆
      region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ R0) m)
    (hk : ∀ m', (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
        region (wk + 960) 128 ⋆ R0) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
        (tr0 ++ forLeak 16 (fun i => [.load i64 ((wk + 960) + BitVec.ofNat 64 (8 * i)),
          .store i64 ((wk + 832) + BitVec.ofNat 64 (8 * i))]) ++ [.call "sha512_init_iv"] ++
          sha512InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
          sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704))) :
    wpGen ObsSem.ct sha512CtEnv Q X (xorPadBlockK (wk + 832) (wk + 960) pad
        (.call "sha512_init_iv" (as := [i64]) (bs := []) (.var (wk + 640), ()) fun _ =>
         .call "sha512_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) fun _ => k))
      m tr0 := by
  have h704 : region (wk + 704) 256 = region (wk + 704) 128 ⋆ region (wk + 832) 128 := by
    rw [show (256 : Nat) = 128 + 128 from rfl, region_split (by decide),
      show (wk + 704) + BitVec.ofNat 64 128 = wk + 832 by rw [BitVec.add_assoc]; rfl]
  rw [h704] at hm; obtain ⟨Rxor, hRxor⟩ : ∃ Rxor, Rxor = region wk 640 ⋆ region (wk + 640) 64 ⋆
    region (wk + 704) 128 ⋆ R0 := ⟨_, rfl⟩
  refine wpGen_ct_xorPadBlock (wk + 832) (wk + 960) pad (R := Rxor)
    (by rw [hRxor]; exact sep_cast hm (by ac_rfl)) fun m1 hm1 => ?_
  rw [hRxor] at hm1
  refine ctInitIv_call (wk + 640) (region wk 640 ⋆ region (wk + 704) 128 ⋆
      region (wk + 832) 128 ⋆ region (wk + 960) 128 ⋆ R0) (sep_cast hm1 (by ac_rfl))
    fun m2 hm2 => ctCompressW_call (wk + 640) (wk + 832) wk (wk + 704) (region (wk + 960) 128 ⋆
      R0) (sep_cast hm2 (by ac_rfl)) fun m3 hm3 => by
    have hm3' : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
        region (wk + 960) 128 ⋆ R0) m3 := by rw [h704]; exact sep_cast hm3 (by ac_rfl)
    simpa only [List.append_assoc] using hk m3 hm3'
private theorem sep_hmac_m11_perm {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ (F ⋆ G))) m) : ((F ⋆ A) ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G)) m := by
  have h1 : (((A ⋆ B ⋆ C) ⋆ D) ⋆ (E ⋆ F ⋆ G)) m := by simpa only [sep_assoc] using h
  have h2 : ((A ⋆ (B ⋆ C ⋆ D)) ⋆ (F ⋆ (E ⋆ G))) m := by
    rw [show E ⋆ F ⋆ G = F ⋆ (E ⋆ G) by ac_rfl] at h1; simpa only [sep_assoc] using h1
  simpa only [sep_assoc] using (sep_cast h2 (by ac_rfl) : ((F ⋆ A) ⋆ ((B ⋆ C ⋆ D) ⋆ (E ⋆ G))) m)
private theorem sep_hmac_m12_perm {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : ((F ⋆ A) ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G)) m) : ((C ⋆ A ⋆ D ⋆ E ⋆ B) ⋆ (F ⋆ G)) m := by
  have h1 : ((F ⋆ A) ⋆ ((B ⋆ C ⋆ D) ⋆ (E ⋆ G))) m := by simpa only [sep_assoc] using h
  have h2 : ((A ⋆ (B ⋆ C ⋆ D) ⋆ E) ⋆ (F ⋆ G)) m := sep_cast h1 (by ac_rfl)
  rw [show A ⋆ (B ⋆ C ⋆ D) ⋆ E = C ⋆ A ⋆ D ⋆ E ⋆ B by ac_rfl] at h2; exact h2
private theorem ctFin64_call {st msg kptr wk : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64} {tr : LeakTrace} (Q : PostG LeakTrace [i64])
    (X : XPostG LeakTrace) (hm : (region st 64 ⋆ region msg 64 ⋆ region kptr 640 ⋆
      region wk 256 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ region msg 64 ⋆ region kptr 640 ⋆
        region wk 256 ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
        (tr ++ [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st msg 64 kptr wk)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
      "sha512_finalize_tail" (.var st, .var msg, .imm 64, .imm 192, .var kptr, .var wk, ())
      fun _ => k) m tr := by
  refine wpGen_ct_call_has (fun _ m1 tr1 => (region st 64 ⋆ region msg 64 ⋆ region kptr 640 ⋆
      region wk 256 ⋆ R) m1 ∧ tr1 = (tr ++ [.call "sha512_finalize_tail"]) ++
      sha512FinalizeTailLeak st msg 64 kptr wk) ?_ ?_
  · simp only [sha512CtEnv, sha512FinalizeTailCtSpec, vals, Arg.val]
    exact ⟨64, R, by decide, by decide, by decide, hm, fun _ hm1 => ⟨hm1, trivial⟩⟩
  · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; simpa only [List.append_assoc] using hk m1 hm1
private theorem hmacSha512_ct_after_key {out key klen msg mlen wk : BitVec 64}
    {R : Mem 64 → Prop} {m3 : Mem 64} {tr trA : LeakTrace} (Q : PostG LeakTrace [i64])
    (X : XPostG LeakTrace) (hkok : klen.toNat < maxMsgBytes) (hmok : mlen.toNat < maxMsgBytes)
    (hQ : ∀ m', (region out 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
        region wk hmacWorkBytes ⋆ R) m' →
      Q (1#64, ()) m' (tr ++ hmacSha512Leak out key klen msg mlen wk))
    (htrA : trA = tr ++ [.branch false, .branch false, .call "sha512_init_k"] ++
      sha512InitKLeak wk ++ forLeak 16 (fun i => [.store i64 ((wk + 960) + BitVec.ofNat 64
        (8 * i))]) ++ (if 128 < klen.toNat then [.branch true, .call "sha512_hash_k"] ++
          sha512HashKLeak (wk + 960) key klen wk (wk + 640) else [.branch false] ++ forLeak
          klen.toNat fun i => [.load i8 (key + BitVec.ofNat 64 i), .store i8 ((wk + 960) +
          BitVec.ofNat 64 i)])) (hm3 : (region wk 640 ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ region (wk + 1088) 64 ⋆
      region out 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ R) m3) :
    wpGen ObsSem.ct sha512CtEnv Q X (xorPadBlockK (wk + 832) (wk + 960) ipadWord64
        (.call "sha512_init_iv" (as := [i64]) (bs := []) (.var (wk + 640), ()) fun _ =>
         .call "sha512_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) fun _ =>
         .let_ (op2 (.lshr i64) (.var mlen) (.imm 7)) fun (nb, _) =>
         .let_ (op2 (.and i64) (.var mlen) (.imm 127)) fun (rem, _) =>
         .let_ (op1 (.not i64) (.imm 127)) fun (mask, _) =>
         .let_ (op2 (.and i64) (.var mlen) (.var mask)) fun (al, _) =>
         .call "sha512_compress_blocks" (as := [i64, i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var msg, .var nb, .var wk, .var (wk + 704), ()) fun _ =>
         .let_ (op2 (.add i64) (.var msg) (.var al)) fun (tailp, _) =>
         .let_ (op2 (.add i64) (.var mlen) (.imm 128)) fun (tot, _) =>
         .call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var tailp, .var rem, .var tot, .var wk, .var (wk + 704), ()) fun _ =>
         .call "sha512_store_be" (as := [i64, i64]) (bs := [])
           (.var (wk + 1088), .var (wk + 640), ()) fun _ =>
         xorPadBlockK (wk + 832) (wk + 960) opadWord64
           (.call "sha512_init_iv" (as := [i64]) (bs := []) (.var (wk + 640), ()) fun _ =>
            .call "sha512_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
              (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) fun _ =>
            .call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
              (.var (wk + 640), .var (wk + 1088), .imm 64, .imm 192, .var wk, .var (wk + 704), ())
              fun _ => .call "sha512_store_be" (as := [i64, i64]) (bs := [])
              (.var out, .var (wk + 640), ()) fun _ => .ret (.imm 1, ())))) m3 trA := by
  obtain ⟨Rrest, hRrest⟩ : ∃ Rrest, Rrest = region key klen.toNat ⋆ region msg mlen.toNat :=
    ⟨_, rfl⟩
  obtain ⟨Rrr, hRrr⟩ : ∃ Rrr, Rrr = Rrest ⋆ R := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = region (wk + 1088) 64 ⋆ region out 64 ⋆ Rrr := ⟨_, rfl⟩
  have hm3' : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
      region (wk + 960) 128 ⋆ R0) m3 := by rw [hR0, hRrr, hRrest]; exact sep_cast hm3 (by ac_rfl)
  refine hmacSha512_ct_xor_iv_comp wk ipadWord64 Q X (R0 := R0) hm3' fun m6 hm6 => by
    t_ct_unfold; obtain ⟨R1, hR1⟩ : ∃ R1, R1 = region (wk + 960) 128 ⋆ region out 64 ⋆
      region key klen.toNat ⋆ R := ⟨_, rfl⟩
    refine wpGen_ct_stream_steps true Q X hmok (st := wk + 640) (wk256 := wk + 704)
      (out := wk + 1088) (msg := msg) (kptr := wk) (R := R1)
      (by rw [hR0, hRrr, hRrest] at hm6; rw [hR1]; exact sep_cast hm6 (by ac_rfl))
      fun m7 hm7 => ?_
    refine hmacSha512_ct_xor_iv_comp wk opadWord64 Q X (R0 := R0)
      (by rw [hR1] at hm7; rw [hR0, hRrr, hRrest]; exact sep_cast hm7 (by ac_rfl))
      fun m10 hm10 => ?_
    obtain ⟨Rext, hRext⟩ : ∃ Rext, Rext = region out 64 ⋆ Rrr := ⟨_, rfl⟩
    obtain ⟨Rfin, hRfin⟩ : ∃ Rfin, Rfin = region (wk + 960) 128 ⋆ Rext := ⟨_, rfl⟩
    have hmg2 : (region (wk + 640) 64 ⋆ region (wk + 1088) 64 ⋆ region wk 640 ⋆
        region (wk + 704) finalizeWorkBytes ⋆ Rfin) m10 := by
      rw [hR0] at hm10; rw [show finalizeWorkBytes = 256 from rfl, hRfin, hRext]
      exact sep_cast hm10 (by ac_rfl)
    refine ctFin64_call (R := Rfin) Q X (by simpa [finalizeWorkBytes] using hmg2) fun m11 hm11 => by
      rw [hRfin, hRext] at hm11; refine ctStoreBe_call out (wk + 640) (region (wk + 1088) 64 ⋆
          region wk 640 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ Rrr)
          (sep_hmac_m11_perm hm11) fun m12 hm12 => by
        t_ct_unfold; have hm12_wk : (region wk hmacWorkBytes ⋆ (region out 64 ⋆ Rrr)) m12 := by
          rw [region_hmacWorkBytes wk]; exact sep_hmac_m12_perm hm12
        rw [hRrr, hRrest] at hm12_wk
        have hfin := hQ m12 (sep_cast hm12_wk (by ac_rfl)); rw [htrA]
        simp only [hmacSha512Leak, hkok, hmok, ite_true, List.append_assoc] at hfin ⊢; exact hfin
public theorem hmacSha512_ct :
    ∀ xs m tr Q X, hmacSha512CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv hmacSha512Fn.body xs m tr Q X := by
  rintro ⟨out, key, klen, msg, mlen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hmacSha512Fn, hmacSha512Leak]; dsimp only [hmacSha512CtSpec] at hpre
  t_ct_unfold; have huk := bv64_ule_maxMsg klen; have hum := bv64_ule_maxMsg mlen
  dsimp only [CmpOp.evalBits]; refine ⟨fun hge_k => ?_, fun hlt_k => ?_⟩
  · simpa [hmacSha512Leak, huk.1 hge_k, hge_k] using hpre
  · have hkok := huk.2 hlt_k; refine ⟨fun hge_m => ?_, fun hlt_m => ?_⟩
    · simpa [hmacSha512Leak, hkok, hum.1 hge_m, hlt_k, hge_m] using hpre
    · have hmok := hum.2 hlt_m; simp only [hkok, hmok, and_true, ite_true] at hpre
      rcases hpre with ⟨R, hm, hQ⟩
      have hwk_al : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk +
          960) 128 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region key klen.toNat ⋆ region msg
          mlen.toNat ⋆ R) m := by rw [region_hmacWorkBytes wk] at hm; exact sep_cast hm (by ac_rfl)
      obtain ⟨Rk, hRk⟩ : ∃ Rk, Rk = region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk +
        960) 128 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region key klen.toNat ⋆ region msg
        mlen.toNat ⋆ R := ⟨_, rfl⟩
      rw [hlt_k, hlt_m]
      refine ctInitK_call wk Rk (by rw [hRk]; exact sep_cast hwk_al (by ac_rfl)) fun m1 hm1 => by
        t_ct_unfold; rw [hRk] at hm1
        obtain ⟨Rz, hRz⟩ : ∃ Rz, Rz = region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704)
          256 ⋆ region key klen.toNat ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region msg
          mlen.toNat ⋆ R := ⟨_, rfl⟩
        refine wpGen_ct_zeroU64 (wk + 960) 16#64 (len := 128) (R := Rz) (by decide) (by decide)
          (by rw [hRz]; exact sep_cast hm1 (by ac_rfl)) fun m2 hm2 => ?_
        t_ct_unfold; rw [hRz] at hm2
        let trA := tr ++ [.branch false, .branch false, .call "sha512_init_k"] ++
          sha512InitKLeak wk ++ forLeak 16 (fun i => [.store i64 ((wk + 960) + BitVec.ofNat 64
            (8 * i))]) ++ (if 128 < klen.toNat then [.branch true, .call "sha512_hash_k"] ++
              sha512HashKLeak (wk + 960) key klen wk (wk + 640) else [.branch false] ++ forLeak
              klen.toNat fun i => [.load i8 (key + BitVec.ofNat 64 i), .store i8 ((wk + 960) +
              BitVec.ofNat 64 i)])
        let Inv0 : Mem 64 → Prop := region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
          region (wk + 960) 128 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region key klen.toNat ⋆
          region msg mlen.toNat ⋆ R
        refine wpGen_ct_join_group (ts := []) (fun _ m' tr' => Inv0 m' ∧ tr' = trA) ?_ ?_
        · exact fun _ _ m3 tr3 ⟨hm3, htr3⟩ => by
            t_ct_unfold; subst htr3; exact hmacSha512_ct_after_key Q X hkok hmok hQ rfl hm3
        · intro J hJ
          have hugt := bv64_ugt_const klen (c := 128) (by decide)
          have h960 : region (wk + 960) 128 = region (wk + 960) 64 ⋆ region (wk + 1024) 64 := by
            rw [show (128 : Nat) = 64 + 64 from rfl, region_split (by decide),
              show (wk + 960) + BitVec.ofNat 64 64 = wk + 1024 by rw [BitVec.add_assoc]; rfl]
          have hk320 : region (wk + 640) hashKWorkBytes = region (wk + 640) 64 ⋆
              region (wk + 704) 256 := by
            rw [show hashKWorkBytes = 64 + 256 from rfl, region_split (by decide),
              show (wk + 640) + BitVec.ofNat 64 64 = wk + 704 by rw [BitVec.add_assoc]; rfl]
          t_ct_unfold; dsimp only [CmpOp.evalBits]; refine ⟨fun hgt => ?_, fun hle => ?_⟩
          · have hkgt := hugt.1 hgt
            obtain ⟨Rtail, hRtail⟩ : ∃ Rtail, Rtail = region (wk + 1088) 64 ⋆ region out 64 ⋆
              region msg mlen.toNat ⋆ R := ⟨_, rfl⟩
            have hm2_960 := hm2; rw [h960] at hm2_960
            have hm2_sp : (region (wk + 960) 64 ⋆ region key klen.toNat ⋆ region wk 640 ⋆
                region (wk + 640) hashKWorkBytes ⋆ (region (wk + 1024) 64 ⋆ Rtail)) m2 := by
              rw [hk320, hRtail]; exact sep_cast hm2_960 (by ac_rfl)
            refine wpGen_ct_call_has (fun _ m3 tr3 => (region (wk + 960) 64 ⋆ region key
                klen.toNat ⋆ region wk 640 ⋆ region (wk + 640) hashKWorkBytes ⋆
                (region (wk + 1024) 64 ⋆ Rtail)) m3 ∧ tr3 = trA) ?_ ?_
            · simp only [sha512CtEnv, sha512HashKCtSpec, ctSpecCond, vals, Arg.val, hkok, ite_true]
              have h16 : (16#64 : BitVec 64).toNat = 16 := by decide
              exact ⟨region (wk + 1024) 64 ⋆ Rtail, hm2_sp, fun m3 hm3 => ⟨hm3, by
                rw [hgt]; dsimp only [trA]; simp [hkgt, h16, List.append_assoc]⟩⟩
            · rintro _ m3 tr3 ⟨hm3, rfl⟩; t_ct_unfold
              have hm3' : (region wk 640 ⋆ region (wk + 640) hashKWorkBytes ⋆
                  (region (wk + 960) 64 ⋆ region (wk + 1024) 64) ⋆ Rtail ⋆
                  region key klen.toNat) m3 := sep_cast hm3 (by ac_rfl)
              rw [hk320, ← h960, hRtail] at hm3'
              exact hJ () m3 _ ⟨by dsimp only [Inv0]; exact sep_cast hm3' (by ac_rfl), rfl⟩
          · have hkle := hugt.2 hle; have hle' : (128#64).ult klen = false := hle
            obtain ⟨Rcpy, hRcpy⟩ : ∃ Rcpy, Rcpy = region wk 640 ⋆ region (wk + 640) 64 ⋆
              region (wk + 704) 256 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region msg
              mlen.toNat ⋆ R := ⟨_, rfl⟩
            refine wpGen_ct_copyBytes (wk + 960) key klen (dlen := 128) (slen := klen.toNat) (R :=
              Rcpy) (Nat.le_of_not_lt hkle) (Nat.le_refl _) (by decide) (Nat.le_of_lt klen.isLt)
              (by rw [hRcpy]; exact sep_cast hm2 (by ac_rfl)) fun m3 hm3 => by
                t_ct_unfold; rw [hRcpy] at hm3
                exact hJ () m3 _ ⟨by dsimp only [Inv0]; exact sep_cast hm3 (by ac_rfl),
                  by simp [trA, hkle, hle', List.append_assoc]⟩
public theorem hkdfExtractSha512_ct : ∀ xs m tr Q X, hkdfExtractSha512CtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha512CtEnv hkdfExtractSha512Fn.body xs m tr Q X := by
  rintro ⟨prk, salt, slen, ikm, ilen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExtractSha512Fn, hkdfExtractSha512Leak]
  dsimp only [hkdfExtractSha512CtSpec] at hpre
  by_cases hok : slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes
  · simp only [hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧ Q (1#64, ()) m1 tr1 ∧
        tr1 = tr ++ hkdfExtractSha512Leak prk salt slen ikm ilen wk) ?_ ?_
    · simp only [sha512CtEnv, hmacSha512CtSpec, vals, Arg.val, hok]; exact ⟨R, hm, fun m1 hm1 =>
        ⟨rfl, List.append_assoc _ _ _ ▸ hQ m1 hm1, by simp [hkdfExtractSha512Leak,
        List.append_assoc]⟩⟩
    · rintro _ m1 tr1 ⟨rfl, hQ, rfl⟩; t_ct_unfold; exact hQ
  · simp only [hok, ite_false] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ Q (0#64, ()) m1 tr1 ∧
        tr1 = tr ++ hkdfExtractSha512Leak prk salt slen ikm ilen wk) ?_ ?_
    · simp only [sha512CtEnv, hmacSha512CtSpec, vals, Arg.val, hok, ite_false]; exact ⟨trivial,
        List.append_assoc _ _ _ ▸ hpre, by simp [hkdfExtractSha512Leak, List.append_assoc]⟩
    · rintro _ m1 tr1 ⟨rfl, hQ, rfl⟩; t_ct_unfold; exact hQ
public abbrev hmacCtPre (out key klen msg mlen wk : BitVec 64) (m : Mem 64) : Prop :=
  if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then ∃ R, (region out 64 ⋆
    region key klen.toNat ⋆ region msg mlen.toNat ⋆ region wk hmacWorkBytes ⋆ R) m else True
public theorem sha512CompressW_isCT : Func.IsCT sha512CtEnv sha512CompressWFn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1, p.2.2.2, ()))
    (fun _ m => m) (fun p m => ∃ R, (region p.1 64 ⋆ region p.2.1 128 ⋆ region p.2.2.1 640 ⋆
      region p.2.2.2 128 ⋆ R) m) (fun p => sha512CompressWLeak p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  fun _ _ _ ⟨_, hm⟩ => sha512CompressW_ct sha512CtEnv hm fun _ _ => rfl
private theorem isCT_of_cond_ct {as : List Ty} {body : Func as [i64]} {P : Type}
    {arg : P → Mem 64 → Tup Val as} {cond : P → Prop} [∀ p, Decidable (cond p)]
    {reg : P → Mem 64 → Prop} {leak : P → LeakTrace} (hct : ∀ p m tr₀ Q, ctSpecCond (cond p)
      (reg p) (leak p) Q m tr₀ → Func.wpGen ObsSem.ct sha512CtEnv body (arg p m) m tr₀ Q
      (fun _ _ _ _ _ => False)) : Func.IsCT sha512CtEnv body arg (fun _ m => m) (fun p m => if
      cond p then ∃ R, (reg p ⋆ R) m else True) leak := by
  intro p m tr₀ hval; apply hct p m tr₀; dsimp only [ctSpecCond]
  split
  · next hok => simp only [hok] at hval; rcases hval with ⟨R, hm⟩; exact ⟨R, hm, fun _ _ => rfl⟩
  · exact rfl
public theorem sha512Hash_isCT : Func.IsCT sha512CtEnv sha512HashFn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1, p.2.2.2, ()))
    (fun _ m => m) (fun p m => if p.2.2.1.toNat < maxMsgBytes then ∃ R, (region p.1 64 ⋆
      region p.2.1 p.2.2.1.toNat ⋆ region p.2.2.2 hashWorkBytes ⋆ R) m else True)
    (fun p => sha512HashLeak p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => sha512Hash_ct _ m tr₀ Q _ h
public theorem hmacSha512_isCT : Func.IsCT sha512CtEnv hmacSha512Fn.body (fun (p : BitVec 64 ×
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1,
      p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m) (fun p m => hmacCtPre p.1 p.2.1
      p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
    (fun p => hmacSha512Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => hmacSha512_ct _ m tr₀ Q _ h
public theorem hkdfExtractSha512_isCT : Func.IsCT sha512CtEnv hkdfExtractSha512Fn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1,
      p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m) (fun p m => hmacCtPre p.1
      p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
    (fun p => hkdfExtractSha512Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => hkdfExtractSha512_ct _ m tr₀ Q _ h
public theorem hmacSha512_noninterference {out key klen msg mlen wk : BitVec 64} {m₁ m₂ : Mem 64}
    (h1 : hmacCtPre out key klen msg mlen wk m₁) (h2 : hmacCtPre out key klen msg mlen wk m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtEnv hmacSha512Fn.body (out, key, klen, msg, mlen, wk, ()) m₁
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      Func.wpGen ObsSem.ct sha512CtEnv hmacSha512Fn.body (out, key, klen, msg, mlen, wk, ()) m₂
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hmacSha512_isCT (pub := (out, key, klen, msg, mlen, wk)) h1 h2
end ConstantTime

end LeanQbe.T.Examples.Crypto.Sha512
