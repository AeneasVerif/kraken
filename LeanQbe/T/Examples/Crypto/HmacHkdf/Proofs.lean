/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Program
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.C0Grind
/-!
# Compositional Separation-Logic `WP.wp` & Mid-Layer CT Proofs (`HmacHkdf.Proofs`)
-/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Crypto.HmacHkdf
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.C0Grind
open scoped LeanQbe.T.C0Grind
/-! ## 1. `bswapBits` (32/64-bit), Byte/Array/Region Marshaling, & SWAR Pad-XOR -/
private theorem bswapBits_go_toNat {w : Nat} (x : BitVec w) (n : Nat) :
    (bswapBits.go x (n + 1)).toNat =
      (bswapBits.go x n).toNat * 256 + (x.toNat / 2 ^ (8 * n)) % 256 := by
  dsimp only [bswapBits.go]; rw [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat]
  have hb : (x.toNat >>> (8 * n)) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
public theorem bswapBits32_eq_bswap32 (w : Word) : bswapBits w = bswap32 w := by
  apply BitVec.eq_of_toNat_eq; dsimp only [bswapBits, bswap32, beBytesToWord]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, bswapBits_go_toNat w 3, bswapBits_go_toNat w 2,
    bswapBits_go_toNat w 1, bswapBits_go_toNat w 0]
  have h0 : (bswapBits.go w 0).toNat = 0 := rfl; rw [h0]; c0_grind
private theorem int_toBytes_nat_eq (k : Nat) {w : Nat} (hk : w = 8 * k) (x : BitVec w) :
    Int.toBytes k x.toInt = Int.toBytes k (x.toNat : Int) := by
  have heq : x.toInt % (2 : Int) ^ (8 * k) = (x.toNat : Int) % (2 : Int) ^ (8 * k) := by
    subst hk; rw [BitVec.toInt_eq_msb_cond]; cases x.msb
    · rfl
    · simp only [↓reduceIte]
      rw [show (2 : Int) ^ (8 * k) = ((2 ^ (8 * k) : Nat) : Int) by simp [Int.natCast_pow],
        Int.sub_emod_right]
  rw [← Int.toBytes_emod k x.toInt, ← Int.toBytes_emod k (x.toNat : Int)]
  change Int.toBytes k (x.toInt % (2 : Int) ^ (8 * k)) =
    Int.toBytes k ((x.toNat : Int) % (2 : Int) ^ (8 * k))
  rw [heq]
private theorem int_toBytes4_eq_wordToLEBytes (w : Word) :
    Int.toBytes 4 w.toInt = wordToLEBytes w := by
  rw [int_toBytes_nat_eq 4 rfl w]; dsimp only [Int.toBytes, Int.take, wordToLEBytes, Nat.toUInt8]
  have h1 : (w.toNat : Int) / 256 = ((w.toNat / 256 : Nat) : Int) := by omega
  have h2 : ((w.toNat / 256 : Nat) : Int) / 256 = ((w.toNat / 65536 : Nat) : Int) := by omega
  have h3 : ((w.toNat / 65536 : Nat) : Int) / 256 = ((w.toNat / 16777216 : Nat) : Int) := by omega
  rw [h1, h2, h3]; simp only [show (2 : Int) ^ 8 = 256 from rfl,
    show ∀ n : Nat, ((n : Int) % 256).toNat = n % 256 from fun _ => by omega]
public theorem int_toBytes8_nat (n : Nat) : Int.toBytes 8 (n : Int) =
      [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 2 ^ 8) % 256), UInt8.ofNat ((n / 2 ^ 16) % 256),
       UInt8.ofNat ((n / 2 ^ 24) % 256), UInt8.ofNat ((n / 2 ^ 32) % 256),
       UInt8.ofNat ((n / 2 ^ 40) % 256), UInt8.ofNat ((n / 2 ^ 48) % 256),
       UInt8.ofNat ((n / 2 ^ 56) % 256)] := by
  dsimp only [Int.toBytes, Int.take, Nat.toUInt8]
  have d1 : (n : Int) / 256 = ((n / 2 ^ 8 : Nat) : Int) := by omega
  have d2 : ((n / 2 ^ 8 : Nat) : Int) / 256 = ((n / 2 ^ 16 : Nat) : Int) := by omega
  have d3 : ((n / 2 ^ 16 : Nat) : Int) / 256 = ((n / 2 ^ 24 : Nat) : Int) := by omega
  have d4 : ((n / 2 ^ 24 : Nat) : Int) / 256 = ((n / 2 ^ 32 : Nat) : Int) := by omega
  have d5 : ((n / 2 ^ 32 : Nat) : Int) / 256 = ((n / 2 ^ 40 : Nat) : Int) := by omega
  have d6 : ((n / 2 ^ 40 : Nat) : Int) / 256 = ((n / 2 ^ 48 : Nat) : Int) := by omega
  have d7 : ((n / 2 ^ 48 : Nat) : Int) / 256 = ((n / 2 ^ 56 : Nat) : Int) := by omega
  rw [d1, d2, d3, d4, d5, d6, d7]; simp only [show (2 : Int) ^ 8 = 256 from rfl,
    show ∀ m : Nat, ((m : Int) % 256).toNat = m % 256 from fun _ => by omega]
private theorem bswapBits_go_getLsbD {w : Nat} (x : BitVec w) : ∀ (n i : Nat), i < 8 * n →
      (bswapBits.go x n).getLsbD i = x.getLsbD (8 * (n - 1 - i / 8) + i % 8)
  | 0, _, hi => absurd hi (by omega)
  | n + 1, i, hi => by
    dsimp only [bswapBits.go]; rw [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · simp only [h8, decide_true, ↓reduceIte, BitVec.getLsbD_extractLsb', Bool.true_and]
      congr 1; omega
    · simp only [h8, ↓reduceIte]; rw [bswapBits_go_getLsbD x n (i - 8) (by omega)]; congr 1; omega
public theorem int_toBytes8_bswapBits (v : BitVec 64) :
    Int.toBytes 8 (bswapBits v).toInt = u64ToBEBytes v.toNat := by
  rw [int_toBytes_nat_eq 8 rfl (bswapBits v), int_toBytes8_nat]; dsimp only [u64ToBEBytes]
  have hbyte : ∀ k < 8, UInt8.ofNat (((bswapBits v).toNat / 2 ^ (8 * k)) % 256) =
      UInt8.ofNat ((v.toNat / 2 ^ (8 * (7 - k))) % 256) := by
    intro k hk; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    change (BitVec.ofNat 8 (((bswapBits v).toNat / 2 ^ (8 * k)) % 256)).getLsbD j =
      (BitVec.ofNat 8 ((v.toNat / 2 ^ (8 * (7 - k))) % 256)).getLsbD j
    simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and]
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      decide_eq_true hj, Bool.true_and, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.testBit_div_two_pow, Nat.add_comm j (8 * k), Nat.add_comm j (8 * (7 - k))]
    change (bswapBits v).getLsbD (8 * k + j) = v.getLsbD (8 * (7 - k) + j); dsimp only [bswapBits]
    rw [BitVec.getLsbD_setWidth, decide_eq_true (by omega), Bool.true_and,
      bswapBits_go_getLsbD v 8 (8 * k + j) (by omega)]; congr 1; omega
  simp only [List.cons.injEq, and_true]
  exact ⟨by simpa using hbyte 0 (by decide), by simpa using hbyte 1 (by decide),
    by simpa using hbyte 2 (by decide), by simpa using hbyte 3 (by decide),
    by simpa using hbyte 4 (by decide), by simpa using hbyte 5 (by decide),
    by simpa using hbyte 6 (by decide), by simpa using hbyte 7 (by decide)⟩
private theorem bytesOf_i32_eq_flatMap_wordToLEBytes (ws : List Word) :
    bytesOf (t := i32) ws = ws.flatMap wordToLEBytes := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest =
      wordToLEBytes w ++ rest.flatMap wordToLEBytes
    rw [int_toBytes4_eq_wordToLEBytes, ih]
public theorem wordToLEBytes_leBytesToWord (b0 b1 b2 b3 : UInt8) :
    wordToLEBytes (leBytesToWord b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  dsimp only [wordToLEBytes, leBytesToWord]; simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; c0_grind)
public theorem flatMap_wordToLEBytes_leBytesToWords :
    ∀ {k : Nat} {bs : List UInt8}, bs.length = 4 * k →
      (leBytesToWords bs).flatMap wordToLEBytes = bs
  | 0, bs, h => by cases bs with | nil => rfl | cons _ _ => simp at h
  | k + 1, bs, h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> simp at h
    · omega
    · omega
    · omega
    · simp only [leBytesToWords, List.flatMap_cons, wordToLEBytes_leBytesToWord]
      rw [flatMap_wordToLEBytes_leBytesToWords (k := k) (by omega)]; rfl
public theorem leBytesToWords_wordToLEBytes (w : Word) :
    leBytesToWords (wordToLEBytes w) = [w] := by
  dsimp only [wordToLEBytes, leBytesToWords, leBytesToWord]
  apply congrArg (· :: []); apply BitVec.eq_of_toNat_eq; c0_grind
public theorem leBytesToWords_flatMap_wordToLEBytes (ws : List Word) :
    leBytesToWords (ws.flatMap wordToLEBytes) = ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [List.flatMap_cons]
    dsimp only [wordToLEBytes, List.cons_append, List.nil_append, leBytesToWords]; rw [ih]
    have h1 := leBytesToWords_wordToLEBytes w
    dsimp only [wordToLEBytes, leBytesToWords] at h1; injection h1 with hw _; rw [hw]
public theorem array32_eq_flatMap_At (p : BitVec 64) (ws : List Word)
    (h : 4 * ws.length ≤ 2 ^ 64) :
    array (t := i32) p ws = Eq ((ws.flatMap wordToLEBytes).At p) := by
  funext m; apply propext; have hb : i32.bytes * ws.length ≤ 2 ^ 64 := h
  exact ⟨fun hm => ((array_eq_bytesOf (t := i32) p ws hb hm).trans
      (congrArg (·.At p) (bytesOf_i32_eq_flatMap_wordToLEBytes ws))).symm,
    fun hm => by
      rw [← hm, ← bytesOf_i32_eq_flatMap_wordToLEBytes ws]; exact array_bytes (t := i32) p ws hb⟩
public theorem eq_At_eq_array32_leBytesToWords (p : BitVec 64) {k : Nat} {bs : List UInt8}
    (hk : 4 * k ≤ 2 ^ 64) (hlen : bs.length = 4 * k) :
    Eq (bs.At p) = array (t := i32) p (leBytesToWords bs) := by
  have hwlen : (leBytesToWords bs).length = k := leBytesToWords_length hlen
  rw [array32_eq_flatMap_At p (leBytesToWords bs) (hwlen ▸ hk),
    flatMap_wordToLEBytes_leBytesToWords hlen]
public theorem array64_eq_bytesOf_At (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws = Eq ((bytesOf (t := i64) ws).At p) := by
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
    have hxy : x = y := by
      rw [← BitVec.ofInt_ofBytes_toBytes 64 8 rfl x,
          ← BitVec.ofInt_ofBytes_toBytes 64 8 rfl y, hhd]
    rw [hxy, bytesOf_i64_inj (by simp at hlen; exact hlen) htl]
public theorem bs_to_array64 {p : BitVec 64} {k : Nat} {bs : List UInt8}
    (hk : 8 * k ≤ 2 ^ 64) (hlen : bs.length = 8 * k) :
    ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs ∧
      Eq (bs.At p) = array64 p ws := by
  obtain ⟨ws, hwlen, harr⟩ := region_to_array64 k hk ⟨bs, hlen, rfl⟩
  have hbytes : bytesOf (t := i64) ws = bs := by
    rw [array64_eq_bytesOf_At p ws (hwlen ▸ hk)] at harr
    have hw8 : (bytesOf (t := i64) ws).length = 8 * k := by rw [bytesOf_length, hwlen]; rfl
    let hm0 : Mem 64 := bs.At p
    have hl1 : hm0.loadBytes p (bytesOf (t := i64) ws).length = some (bytesOf (t := i64) ws) :=
      loadBytes_sep_At (hw8 ▸ hk) (R := emp) (by rw [sep_emp]; exact harr)
    have hl2 : hm0.loadBytes p bs.length = some bs :=
      loadBytes_sep_At (hlen ▸ hk) (R := emp) (by rw [sep_emp])
    rw [hw8] at hl1; rw [hlen] at hl2; exact Option.some.inj (hl1.symm.trans hl2)
  exact ⟨ws, hwlen, hbytes, by rw [array64_eq_bytesOf_At p ws (hwlen ▸ hk), hbytes]⟩
public theorem int_toBytes8_xor_rep (v : BitVec 64) (pad : UInt8) :
    Int.toBytes 8 (v ^^^ repByteWord64 pad).toInt = xorPad (Int.toBytes 8 v.toInt) pad := by
  rw [int_toBytes_nat_eq 8 rfl _, int_toBytes_nat_eq 8 rfl v, int_toBytes8_nat, int_toBytes8_nat]
  dsimp only [xorPad, List.map]; simp only [List.cons.injEq, and_true]
  exact ⟨by simpa using u8_ofNat_div_mod_xor_rep v pad 0 (by decide),
    by simpa using u8_ofNat_div_mod_xor_rep v pad 1 (by decide),
    by simpa using u8_ofNat_div_mod_xor_rep v pad 2 (by decide),
    by simpa using u8_ofNat_div_mod_xor_rep v pad 3 (by decide),
    by simpa using u8_ofNat_div_mod_xor_rep v pad 4 (by decide),
    by simpa using u8_ofNat_div_mod_xor_rep v pad 5 (by decide),
    by simpa using u8_ofNat_div_mod_xor_rep v pad 6 (by decide),
    by simpa using u8_ofNat_div_mod_xor_rep v pad 7 (by decide)⟩
public theorem bytesOf_i64_map_xor_rep (ws : List (BitVec 64)) (pad : UInt8) :
    bytesOf (t := i64) (ws.map (· ^^^ repByteWord64 pad)) =
      xorPad (bytesOf (t := i64) ws) pad := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change Int.toBytes 8 (w ^^^ repByteWord64 pad).toInt ++
        bytesOf (t := i64) (rest.map (· ^^^ repByteWord64 pad)) =
      xorPad (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) pad
    rw [int_toBytes8_xor_rep, ih]; simp [xorPad]
/-! ## 2. Byte/Region Single-Step Access & Streaming SHA-256 Context (`Sha256CtxMem`) -/
public theorem sep_bytes_to_region {a : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : bs.length = n)
    (hm : (Eq (bs.At a) ⋆ R) m) : (region a n ⋆ R) m :=
  sep_mono (fun _ hf => ⟨bs, hn, hf.symm⟩) hm
public theorem sep_array_to_region {t : Ty} {a : BitVec 64} {xs : List (Val t)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : t.bytes * xs.length = n) (hfit : n ≤ 2 ^ 64)
    (hm : (array (t := t) a xs ⋆ R) m) : (region a n ⋆ R) m :=
  sep_mono (fun _ hf => hn ▸ array_to_region (hn ▸ hfit) hf) hm
public theorem store_u8_At {base : BitVec 64} {bs : List UInt8} {i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧ (Eq ((bs.set i (UInt8.ofBitVec v)).At base) ⋆ R)
        (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  have hsplit : bs = bs.take i ++ ([bs[i]] ++ bs.drop (i + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hsplitSet : bs.set i (UInt8.ofBitVec v) =
      bs.take i ++ ([UInt8.ofBitVec v] ++ bs.drop (i + 1)) := by
    conv => lhs; rw [hsplit]
    rw [List.set_append_right _ _ (by simp [List.length_take_of_le (Nat.le_of_lt hi)]),
      List.length_take_of_le (Nat.le_of_lt hi), Nat.sub_self]; rfl
  have hcellEq : ∀ b : UInt8, Eq ([b].At (base + BitVec.ofNat 64 i)) =
      cell (t := i8) (base + BitVec.ofNat 64 i) b.toBitVec := fun b => by
    dsimp only [cell, toBits, Ty.bytes, Ty.size]
    rw [show BitVec.setWidth 8 b.toBitVec = b.toBitVec from rfl,
      int_toBytes_nat_eq 1 rfl b.toBitVec, show b.toBitVec.toNat = b.toNat from rfl, toBytes_u8]
  have hmCell : (cell (t := i8) (base + BitVec.ofNat 64 i) bs[i].toBitVec ⋆
      (Eq ((bs.take i).At base) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1)) ⋆ R)) m := by
    conv at hm => arg 1; arg 1; rw [hsplit]
    rw [eq_append_At base (bs.take i) _ (by simp [List.length_take_of_le (Nat.le_of_lt hi)]; omega),
      List.length_take_of_le (Nat.le_of_lt hi),
      eq_append_At (base + BitVec.ofNat 64 i) [bs[i]] _ (by simp; omega), hcellEq bs[i]] at hm
    exact sep_ac hm
  obtain ⟨hok, hm'⟩ := store_cell (t := i8) v (by decide) hmCell; refine ⟨hok, ?_⟩
  have hvEq : (UInt8.ofBitVec v).toBitVec = v := rfl
  rw [← hvEq, ← hcellEq (UInt8.ofBitVec v)] at hm'
  have htkL : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hmRe : ((Eq ((bs.take i).At base) ⋆
      (Eq ([UInt8.ofBitVec v].At (base + BitVec.ofNat 64 (bs.take i).length)) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 (bs.take i).length +
          BitVec.ofNat 64 [UInt8.ofBitVec v].length)))) ⋆ R)
      (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by rw [htkL]; exact sep_ac hm'
  rwa [← eq_append_At (base + BitVec.ofNat 64 (bs.take i).length) [UInt8.ofBitVec v] _
        (by simp; omega),
      ← eq_append_At base (bs.take i) _ (by simp [htkL]; omega), ← hsplitSet] at hmRe
public theorem store_region_u64_bytes {base : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region base 8 ⋆ R) m) :
    storeOk m i64 base ∧ (Eq ((Int.toBytes 8 v.toInt).At base) ⋆ R) (storeMem m i64 base v) := by
  have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf) hm
  rw [sep_ex_l] at hmC; obtain ⟨v0, hv0⟩ := hmC; exact store_cell (t := i64) v (by decide) hv0
@[expose] public def Sha256CtxMem (acc : List UInt8) (ctx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 64
  array (t := i32) ctx (sha256Chain acc).toWords ⋆ Eq ((sha256Tail acc).At (ctx + 32)) ⋆
    region (ctx + 32 + BitVec.ofNat 64 r) (64 - r) ⋆ region (ctx + 96) 64
public theorem sha256CtxMem_to_region {acc : List UInt8} {ctx : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Sha256CtxMem acc ctx ⋆ R) m) :
    (region ctx 160 ⋆ R) m := by
  dsimp only [Sha256CtxMem] at hm; let r := acc.length % 64
  have h1 := sep_array_to_region (t := i32) (n := 32) (by rw [State.toWords_length]; rfl)
    (by decide) (sep_ac hm : (array (t := i32) ctx (sha256Chain acc).toWords ⋆
      (Eq ((sha256Tail acc).At (ctx + 32)) ⋆
        region (ctx + 32 + BitVec.ofNat 64 r) (64 - r) ⋆ region (ctx + 96) 64 ⋆ R)) m)
  have h2 := sep_bytes_to_region (n := r) (sha256Tail_length acc) (sep_ac h1 :
    (Eq ((sha256Tail acc).At (ctx + 32)) ⋆ (region ctx 32 ⋆
      region (ctx + 32 + BitVec.ofNat 64 r) (64 - r) ⋆ region (ctx + 96) 64 ⋆ R)) m)
  have h3 : ((region (ctx + 32) r ⋆ region ((ctx + 32) + BitVec.ofNat 64 r) (64 - r)) ⋆
      (region ctx 32 ⋆ region (ctx + 96) 64 ⋆ R)) m := sep_ac h2
  rw [region_merge_eq (n := 64) (by omega) (by decide)] at h3
  have h4 : ((region ctx 32 ⋆ region (ctx + BitVec.ofNat 64 32) 64) ⋆
      (region (ctx + 96) 64 ⋆ R)) m := sep_ac h3
  rw [region_merge_eq (n := 96) rfl (by decide)] at h4
  have h5 : ((region ctx 96 ⋆ region (ctx + BitVec.ofNat 64 96) 64) ⋆ R) m := sep_ac h4
  rwa [region_merge_eq (n := 160) rfl (by decide)] at h5
/-! ## 3. Compositional `WP.wp` Proofs: Primitives & SHA-256 Compression -/

private theorem initKRangeK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {kptr : BitVec 64} {k : Expr Val Cont rs} :
    ∀ (n t : Nat) {R : Mem 64 → Prop} {m : Mem 64}, t + n = 64 →
      (region (kptr + BitVec.ofNat 64 (4 * t)) (4 * n) ⋆ R) m →
      (∀ m', (array (t := i32) (kptr + BitVec.ofNat 64 (4 * t)) (KList.drop t) ⋆ R) m' →
        wp Γ Q X k m') →
      wp Γ Q X (initKRangeK kptr n t k) m
  | 0, t, R, m, hsum, hm, hk => by
    have ht64 : t = 64 := by omega
    subst ht64; simp only [Nat.mul_zero, region_zero, initKRangeK] at hm ⊢
    exact hk m (by rw [show KList.drop 64 = [] by simp [KList_length], array_nil]; exact hm)
  | n + 1, t, R, m, hsum, hm, hk => by
    dsimp only [initKRangeK]; t_wp_unfold
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, region_split (by omega), bv_add_ofNat_add,
      show 4 * t + 4 = 4 * (t + 1) by omega] at hm
    have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf)
      (sep_ac hm : (region (kptr + BitVec.ofNat 64 (4 * t)) 4 ⋆
        (region (kptr + BitVec.ofNat 64 (4 * (t + 1))) (4 * n) ⋆ R)) m)
    rw [sep_ex_l] at hmC; obtain ⟨v0, hv0⟩ := hmC
    obtain ⟨hok, hm1⟩ := store_cell (t := i32) (k256Imm t) (by decide) hv0
    refine ⟨hok, initKRangeK_wp n (t + 1)
      (R := cell (t := i32) (kptr + BitVec.ofNat 64 (4 * t)) (k256Imm t) ⋆ R)
      (by omega) (sep_ac hm1) fun m2 hm2 => ?_⟩
    have htLt : t < KList.length := by rw [KList_length]; omega
    have hdrop : KList.drop t = K t :: KList.drop (t + 1) := by
      rw [List.drop_eq_getElem_cons htLt]
      exact congrArg (· :: _) (by simp [K, List.getD, List.getElem?_eq_getElem htLt])
    rw [k256Imm_eq_K t (by omega)] at hm2
    have hmArr : ((cell (t := i32) (kptr + BitVec.ofNat 64 (4 * t)) (K t) ⋆
        array (t := i32) (kptr + BitVec.ofNat 64 (4 * t) + BitVec.ofNat 64 i32.bytes)
          (KList.drop (t + 1))) ⋆ R) m2 := by
      change ((cell (t := i32) (kptr + BitVec.ofNat 64 (4 * t)) (K t) ⋆
        array (t := i32) (kptr + BitVec.ofNat 64 (4 * t) + BitVec.ofNat 64 4)
          (KList.drop (t + 1))) ⋆ R) m2
      rw [bv_add_ofNat_add, show 4 * t + 4 = 4 * (t + 1) by omega]; exact sep_ac hm2
    rw [← array_cons (t := i32), ← hdrop] at hmArr; exact hk m2 hmArr
@[expose] public def sha256InitKSpec : Spec [i64] [] :=
  fun (kptr, ()) m Q _ =>
    ∃ R, (region kptr 256 ⋆ R) m ∧ ∀ m', (array (t := i32) kptr KList ⋆ R) m' → Q () m'
public theorem sha256InitK_wp (Γ : Env) :
    ∀ xs m Q X, sha256InitKSpec xs m Q X → Func.wp Γ sha256InitKBody xs m Q X := by
  rintro ⟨kptr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩; dsimp only [Func.wp, sha256InitKBody]
  refine initKRangeK_wp 64 0 rfl (by simpa using hm) fun m' hm' => ?_
  t_wp_unfold; exact hQ m' (by simpa using hm')
@[expose] public def sha256InitIvSpec : Spec [i64] [] :=
  fun (st, ()) m Q _ =>
    ∃ R, (region st 32 ⋆ R) m ∧ ∀ m', (array (t := i32) st H0.toWords ⋆ R) m' → Q () m'
public theorem sha256InitIv_wp (Γ : Env) :
    ∀ xs m Q X, sha256InitIvSpec xs m Q X → Func.wp Γ sha256InitIvBody xs m Q X := by
  rintro ⟨st, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  have hmA := sep_mono (fun _ hf => region_to_array_bits (b := 4) st 8 (by decide) hf) hm
  rw [sep_ex_l] at hmA; obtain ⟨ws, hmA⟩ := hmA
  change ((fun x => ws.length = 8 ∧ array (t := i32) st ws x) ⋆ R) m at hmA
  rw [sep_pure_l] at hmA; obtain ⟨hwsLen, hm0⟩ := hmA
  rcases ws with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hwsLen
  have hb : i32.bytes ≤ 2 ^ 64 := by decide
  dsimp only [Func.wp, sha256InitIvBody]
  refine wp_store_array (i := 0) hb (BitVec.add_zero st).symm (by simp) hm0 fun m1 hm1 => ?_
  t_wp_unfold; rw [show (4 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 1) from rfl,
      show (8 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 2) from rfl,
      show (12 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 3) from rfl,
      show (16 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 4) from rfl,
      show (20 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 5) from rfl,
      show (24 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 6) from rfl,
      show (28 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 7) from rfl]
  obtain ⟨ok1, hm2⟩ := store_array (t := i32) (i := 1) H0.h1 hb (by simp) hm1; refine ⟨ok1, ?_⟩
  obtain ⟨ok2, hm3⟩ := store_array (t := i32) (i := 2) H0.h2 hb (by simp) hm2; refine ⟨ok2, ?_⟩
  obtain ⟨ok3, hm4⟩ := store_array (t := i32) (i := 3) H0.h3 hb (by simp) hm3; refine ⟨ok3, ?_⟩
  obtain ⟨ok4, hm5⟩ := store_array (t := i32) (i := 4) H0.h4 hb (by simp) hm4; refine ⟨ok4, ?_⟩
  obtain ⟨ok5, hm6⟩ := store_array (t := i32) (i := 5) H0.h5 hb (by simp) hm5; refine ⟨ok5, ?_⟩
  obtain ⟨ok6, hm7⟩ := store_array (t := i32) (i := 6) H0.h6 hb (by simp) hm6; refine ⟨ok6, ?_⟩
  obtain ⟨ok7, hm8⟩ := store_array (t := i32) (i := 7) H0.h7 hb (by simp) hm7; refine ⟨ok7, ?_⟩
  exact hQ _ (by simpa [State.toWords, List.set] using hm8)
private theorem storeBeRangeK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {out st : BitVec 64} {s : State} {k : Expr Val Cont rs} :
    ∀ (n t : Nat) {outW : List Word} {R : Mem 64 → Prop} {m : Mem 64},
      t + n = 8 → outW.length = 8 →
      (∀ i < t, outW.getD i 0#32 = bswap32 (s.toWords.getD i 0#32)) →
      (array (t := i32) out outW ⋆ array (t := i32) st s.toWords ⋆ R) m →
      (∀ m', (array (t := i32) out (s.toWords.map bswap32) ⋆
        array (t := i32) st s.toWords ⋆ R) m' → wp Γ Q X k m') →
      wp Γ Q X (storeBeRangeK out st n t k) m
  | 0, t, outW, R, m, hsum, hout, hinv, hm, hk => by
    have ht8 : t = 8 := by omega
    subst ht8; have heq : outW = s.toWords.map bswap32 := by
      apply List.ext_getElem (by simp [hout, State.toWords_length]); intro i hi1 hi2
      have h1 := hinv i (by omega)
      have hsL : i < s.toWords.length := by rw [State.toWords_length]; omega
      simpa [List.getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hsL] using h1
    rw [heq] at hm; exact hk m hm
  | n + 1, t, outW, R, m, hsum, hout, hinv, hm, hk => by
    dsimp only [storeBeRangeK]; t_wp_unfold; have hb : i32.bytes ≤ 2 ^ 64 := by decide
    have ht8 : t < 8 := by omega
    have hmSt : (array (t := i32) st s.toWords ⋆ (array (t := i32) out outW ⋆ R)) m := sep_ac hm
    have hmOut : (array (t := i32) out outW ⋆ (array (t := i32) st s.toWords ⋆ R)) m := sep_ac hm
    refine ⟨s.toWords[t]'(by rw [State.toWords_length]; exact ht8),
      loadVal_array hb (by rw [State.toWords_length]; exact ht8) hmSt, ?_⟩
    rw [bswapBits32_eq_bswap32]
    let sw := bswap32 (s.toWords[t]'(by rw [State.toWords_length]; exact ht8))
    obtain ⟨hok, hm1⟩ := store_array (t := i32) (i := t) sw hb (by omega) hmOut
    refine ⟨hok, storeBeRangeK_wp (s := s) (outW := outW.set t sw) (R := R) n (t + 1) (by omega)
      (by rw [List.length_set]; exact hout) (fun i hi => ?_) (sep_ac hm1) hk⟩
    by_cases hit : i = t
    · subst hit; have hiO : i < outW.length := by omega
      have hiS : i < s.toWords.length := by rw [State.toWords_length]; omega
      rw [list_getD_set_eq hiO]; simp [sw, List.getD, List.getElem?_eq_getElem hiS]
    · rw [list_getD_set_ne (Ne.symm hit)]; exact hinv i (by omega)
@[expose] public def sha256StoreBeSpec : Spec [i64, i64] [] :=
  fun (out, st, ()) m Q _ =>
    ∃ (s : State) (R : Mem 64 → Prop), (region out 32 ⋆ array (t := i32) st s.toWords ⋆ R) m ∧
      ∀ m', (Eq (s.toBEBytes.At out) ⋆ array (t := i32) st s.toWords ⋆ R) m' → Q () m'
public theorem sha256StoreBe_wp (Γ : Env) :
    ∀ xs m Q X, sha256StoreBeSpec xs m Q X → Func.wp Γ sha256StoreBeBody xs m Q X := by
  rintro ⟨out, st, ⟨⟩⟩ m Q X ⟨s, R, hm, hQ⟩
  have hmR : (region out (4 * 8) ⋆ (array (t := i32) st s.toWords ⋆ R)) m := sep_ac hm
  have hmA := sep_mono (fun _ hf => region_to_array_bits (b := 4) out 8 (by decide) hf) hmR
  rw [sep_ex_l] at hmA; obtain ⟨outW0, hmA⟩ := hmA; let outW : List Word := outW0
  change ((fun x => outW.length = 8 ∧ array (t := i32) out outW x) ⋆
    (array (t := i32) st s.toWords ⋆ R)) m at hmA
  rw [sep_pure_l] at hmA; obtain ⟨houtLen, hm0⟩ := hmA; dsimp only [Func.wp, sha256StoreBeBody]
  refine storeBeRangeK_wp (s := s) (outW := outW) (R := R) 8 0 rfl houtLen
    (fun _ h => absurd h (by omega)) (sep_ac hm0) fun m' hm' => ?_
  t_wp_unfold; rw [array32_eq_flatMap_At out _ (by simp [State.toWords_length]),
    state_map_bswap32_toLEBytes] at hm'
  exact hQ m' hm'
@[expose] public def ctEq32Spec : Spec [i64, i64] [i64] :=
  fun (pa, pb, ()) m Q _ =>
    ∃ (bsA bsB : List UInt8) (R : Mem 64 → Prop), bsA.length = 32 ∧ bsB.length = 32 ∧
      (Eq (bsA.At pa) ⋆ Eq (bsB.At pb) ⋆ R) m ∧ Q (if bsA = bsB then 1#64 else 0#64, ()) m
public theorem ctEq32_wp (Γ : Env) :
    ∀ xs m Q X, ctEq32Spec xs m Q X → Func.wp Γ ctEq32Body xs m Q X := by
  rintro ⟨pa, pb, ⟨⟩⟩ m Q X ⟨bsA, bsB, R, hlenA, hlenB, hm, hQ⟩
  obtain ⟨wsA, hwALen, hwABytes, hEqA⟩ := bs_to_array64 (p := pa) (k := 4) (by decide) hlenA
  obtain ⟨wsB, hwBLen, hwBBytes, hEqB⟩ := bs_to_array64 (p := pb) (k := 4) (by decide) hlenB
  rw [hEqA, hEqB] at hm
  rcases wsA with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hwALen
  rcases wsB with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hwBLen
  have hmA : (array64 pa [a0, a1, a2, a3] ⋆ (array64 pb [b0, b1, b2, b3] ⋆ R)) m := sep_ac hm
  have hmB : (array64 pb [b0, b1, b2, b3] ⋆ (array64 pa [a0, a1, a2, a3] ⋆ R)) m := sep_ac hm
  dsimp only [Func.wp, ctEq32Body]; t_wp_unfold
  refine ⟨a0, by simpa using loadVal_array64 (i := 0) (by simp) hmA,
    a1, by simpa using loadVal_array64 (i := 1) (by simp) hmA,
    a2, by simpa using loadVal_array64 (i := 2) (by simp) hmA,
    a3, by simpa using loadVal_array64 (i := 3) (by simp) hmA,
    b0, by simpa using loadVal_array64 (i := 0) (by simp) hmB,
    b1, by simpa using loadVal_array64 (i := 1) (by simp) hmB,
    b2, by simpa using loadVal_array64 (i := 2) (by simp) hmB,
    b3, by simpa using loadVal_array64 (i := 3) (by simp) hmB, ?_⟩
  have hiff : ((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3)) = 0) ↔ bsA = bsB := by
    refine ⟨fun hor => ?_, fun hEq => ?_⟩
    · have h0 : a0 = b0 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := congrArg (·.getLsbD i) hor; simp [hi] at this; exact this.1.1
      have h1 : a1 = b1 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := congrArg (·.getLsbD i) hor; simp [hi] at this; exact this.1.2
      have h2 : a2 = b2 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := congrArg (·.getLsbD i) hor; simp [hi] at this; exact this.2.1
      have h3 : a3 = b3 := BitVec.eq_of_getLsbD_eq fun i hi => by
        have := congrArg (·.getLsbD i) hor; simp [hi] at this; exact this.2.2
      rw [← hwABytes, ← hwBBytes, h0, h1, h2, h3]
    · have hwsEq : [a0, a1, a2, a3] = [b0, b1, b2, b3] :=
        bytesOf_i64_inj rfl (by rw [hwABytes, hwBBytes, hEq])
      simp only [List.cons.injEq, and_true] at hwsEq; rcases hwsEq with ⟨rfl, rfl, rfl, rfl⟩; simp
  by_cases he : bsA = bsB
  · rw [ite_eq_left (hiff.mpr he)]; simpa [he] using hQ
  · rw [ite_eq_right (fun h => he (hiff.mp h))]; simpa [he] using hQ
@[expose] public def hmacMemzeroSpec : Spec [i64, i64] [] :=
  fun (buf, len, ()) m Q _ =>
    ∃ R, (region buf len.toNat ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate len.toNat 0).At buf) ⋆ R) m' → Q () m'
public theorem hmacMemzero_wp (Γ : Env) :
    ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Func.wp Γ hmacMemzeroBody xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  have hlenFit : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt
  dsimp only [Func.wp, hmacMemzeroBody]; t_wp_unfold
  by_cases h0 : len = 0#64
  · subst h0; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, region_zero, List.replicate_zero,
      ← eq_nil_At buf] at hm hQ
    exact hQ m hm
  · have hpos : 0 < len.toNat := by
      have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    obtain ⟨bs0, hbs0Len, hm0⟩ := region_sep_elim hm
    refine ⟨fun heq => absurd heq h0, fun _ => ?_⟩
    refine wp_loop_break_group
      (fun () mEnd => (Eq ((List.replicate len.toNat 0).At buf) ⋆ R) mEnd)
      (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧
        iv = BitVec.ofNat 64 i ∧ (Eq ((List.replicate i 0 ++ bs0.drop i).At buf) ⋆ R) mL)
      (fun _ () mEnd hEnd => by dsimp only [Blocks.get_here]; t_wp_unfold; exact hQ mEnd hEnd) ?_
      (fun _ L _ hL => by
        t_wp_unfold; exact hL len.toNat (0#64, ()) m ⟨0, hpos, by omega, rfl, by simpa using hm0⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    have hcurLen : (List.replicate i (0 : UInt8) ++ bs0.drop i).length = len.toNat := by
      simp [hbs0Len]; omega
    obtain ⟨hok, hmNext⟩ := store_u8_At (i := i) 0#8 (by rw [hcurLen]; exact hilt)
      (by rw [hcurLen]; exact hlenFit) hmL
    rw [show UInt8.ofBitVec 0#8 = (0 : UInt8) from rfl, rep0_set_step bs0 i (by omega)] at hmNext
    have hi1 : (BitVec.ofNat 64 i + 1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
    rw [hi1, show (BitVec.ofNat 64 (i + 1)).ult len = decide (i + 1 < len.toNat) by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]]
    refine ⟨hok, fun hlt => hL (len.toNat - (i + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, hmNext⟩,
      fun hge => ?_⟩
    have heq : i + 1 = len.toNat := by have := of_decide_eq_false hge; omega
    rw [heq, List.drop_of_length_le (by omega), List.append_nil] at hmNext; exact hB () _ hmNext
@[expose] public def hmacCopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m Q _ =>
    ∃ (sbs : List UInt8) (R : Mem 64 → Prop), len.toNat ≤ sbs.length ∧ sbs.length ≤ 2 ^ 64 ∧
      (region dst len.toNat ⋆ Eq (sbs.At src) ⋆ R) m ∧
      ∀ m', (Eq ((sbs.take len.toNat).At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → Q () m'
public theorem hmacCopyBytes_wp (Γ : Env) :
    ∀ xs m Q X, hmacCopyBytesSpec xs m Q X → Func.wp Γ hmacCopyBytesBody xs m Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m Q X ⟨sbs, R, hleS, hsFit, hm, hQ⟩
  have hlenFit : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt
  dsimp only [Func.wp, hmacCopyBytesBody]; t_wp_unfold
  by_cases h0 : len = 0#64
  · subst h0; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, region_zero, List.take_zero,
      ← eq_nil_At dst] at hm hQ
    exact hQ m hm
  · have hpos : 0 < len.toNat := by
      have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    obtain ⟨dbs0, hdbs0Len, hm0⟩ :=
      region_sep_elim (sep_ac hm : (region dst len.toNat ⋆ (Eq (sbs.At src) ⋆ R)) m)
    refine ⟨fun heq => absurd heq h0, fun _ => ?_⟩
    refine wp_loop_break_group
      (fun () mEnd => (Eq ((sbs.take len.toNat).At dst) ⋆ Eq (sbs.At src) ⋆ R) mEnd)
      (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧
        iv = BitVec.ofNat 64 i ∧ (Eq ((sbs.take i ++ dbs0.drop i).At dst) ⋆ Eq (sbs.At src) ⋆ R) mL)
      (fun _ () mEnd hEnd => by dsimp only [Blocks.get_here]; t_wp_unfold; exact hQ mEnd hEnd) ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL len.toNat (0#64, ()) m ⟨0, hpos, by omega, rfl, by simpa using (sep_ac hm0)⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩
    dsimp only [Blocks.get_here]; t_wp_unfold; have his : i < sbs.length := by omega
    have hmSrc : (Eq (sbs.At src) ⋆ (Eq ((sbs.take i ++ dbs0.drop i).At dst) ⋆ R)) mL := sep_ac hmL
    have hmDst : (Eq ((sbs.take i ++ dbs0.drop i).At dst) ⋆ (Eq (sbs.At src) ⋆ R)) mL := sep_ac hmL
    refine ⟨BitVec.ofNat 8 sbs[i].toNat, loadu8_At his hsFit hmSrc, ?_⟩
    have hcurLen : (sbs.take i ++ dbs0.drop i).length = len.toNat := by
      rw [List.length_append, List.length_take_of_le (Nat.le_of_lt his), List.length_drop,
        hdbs0Len]; omega
    obtain ⟨hok, hmNext0⟩ := store_u8_At (i := i) (BitVec.ofNat 8 sbs[i].toNat)
      (by rw [hcurLen]; exact hilt) (by rw [hcurLen]; exact hlenFit) hmDst
    have hmNext : (Eq (((sbs.take i ++ dbs0.drop i).set i
        (UInt8.ofBitVec (BitVec.ofNat 8 sbs[i].toNat))).At dst) ⋆ Eq (sbs.At src) ⋆ R) _ :=
      sep_ac hmNext0
    have hu8 : UInt8.ofBitVec (BitVec.ofNat 8 sbs[i].toNat) = sbs[i] :=
      UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt sbs[i].toNat_lt))
    rw [hu8, copy_set_step dbs0 sbs i his (by omega)] at hmNext
    have hi1 : (BitVec.ofNat 64 i + 1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
    rw [hi1, show (BitVec.ofNat 64 (i + 1)).ult len = decide (i + 1 < len.toNat) by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]]
    refine ⟨hok, fun hlt => hL (len.toNat - (i + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, hmNext⟩,
      fun hge => ?_⟩
    have heq : i + 1 = len.toNat := by have := of_decide_eq_false hge; omega
    rw [heq, List.drop_of_length_le (by omega), List.append_nil] at hmNext; exact hB () _ hmNext
private theorem xorPadRangeK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src : BitVec 64} {pad : UInt8} {sws : List (BitVec 64)} {k : Expr Val Cont rs}
    (hsws : sws.length = 8) :
    ∀ (n t : Nat) {dws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64},
      t + n = 8 → dws.length = 8 →
      (∀ i < t, dws.getD i 0#64 = sws.getD i 0#64 ^^^ repByteWord64 pad) →
      (array64 dst dws ⋆ array64 src sws ⋆ R) m →
      (∀ m', (array64 dst (sws.map (· ^^^ repByteWord64 pad)) ⋆ array64 src sws ⋆ R) m' →
        wp Γ Q X k m') →
      wp Γ Q X (xorPadRangeK dst src (repByteWord64 pad) n t k) m
  | 0, t, dws, R, m, hsum, hdws, hinv, hm, hk => by
    have ht8 : t = 8 := by omega
    subst ht8; have heq : dws = sws.map (· ^^^ repByteWord64 pad) := by
      apply List.ext_getElem (by simp [hdws, hsws]); intro i hi1 hi2
      have hsL : i < sws.length := by omega
      simpa [List.getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hsL] using
        hinv i (by omega)
    rw [heq] at hm; exact hk m hm
  | n + 1, t, dws, R, m, hsum, hdws, hinv, hm, hk => by
    dsimp only [xorPadRangeK]; t_wp_unfold; have ht8 : t < 8 := by omega
    have hmSrc : (array64 src sws ⋆ (array64 dst dws ⋆ R)) m := sep_ac hm
    have hmDst : (array64 dst dws ⋆ (array64 src sws ⋆ R)) m := sep_ac hm
    refine ⟨sws[t]'(by omega), loadVal_array64 (i := t) (by omega) hmSrc, ?_⟩
    let xv := (sws[t]'(by omega)) ^^^ repByteWord64 pad
    obtain ⟨hok, hm1⟩ := store_array64 (i := t) xv (by omega) hmDst
    refine ⟨hok, xorPadRangeK_wp (pad := pad) (dws := dws.set t xv) (R := R) hsws n (t + 1)
      (by omega) (by rw [List.length_set]; exact hdws) (fun i hi => ?_) (sep_ac hm1) hk⟩
    by_cases hit : i = t
    · subst hit; have hiD : i < dws.length := by omega
      have hiS : i < sws.length := by omega
      rw [list_getD_set_eq hiD]; simp [xv, List.getD, List.getElem?_eq_getElem hiS]
    · rw [list_getD_set_ne (Ne.symm hit)]; exact hinv i (by omega)
@[expose] public def hmacXorPad64Spec : Spec [i64, i64, i64] [] :=
  fun (dst, src, padWord, ()) m Q _ =>
    ∃ (sbs : List UInt8) (pad : UInt8) (R : Mem 64 → Prop),
      padWord = repByteWord64 pad ∧ sbs.length = 64 ∧ (region dst 64 ⋆ Eq (sbs.At src) ⋆ R) m ∧
      ∀ m', (Eq ((xorPad sbs pad).At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → Q () m'
public theorem hmacXorPad64_wp (Γ : Env) :
    ∀ xs m Q X, hmacXorPad64Spec xs m Q X → Func.wp Γ hmacXorPad64Body xs m Q X := by
  rintro ⟨dst, src, padWord, ⟨⟩⟩ m Q X ⟨sbs, pad, R, rfl, hsLen, hm, hQ⟩
  obtain ⟨sws, hswsLen, hswsBytes, hEqS⟩ := bs_to_array64 (p := src) (k := 8) (by decide) hsLen
  rw [hEqS] at hm; have hmD := sep_mono (fun _ hf => region_to_array64 8 (by decide) hf)
    (sep_ac hm : (region dst (8 * 8) ⋆ (array64 src sws ⋆ R)) m)
  rw [sep_ex_l] at hmD; obtain ⟨dws, hmD⟩ := hmD
  rw [sep_pure_l] at hmD; obtain ⟨hdwsLen, hm0⟩ := hmD; dsimp only [Func.wp, hmacXorPad64Body]
  refine xorPadRangeK_wp (pad := pad) (dws := dws) (R := R) hswsLen 8 0 rfl hdwsLen
    (fun _ h => absurd h (by omega)) (sep_ac hm0) fun m' hm' => ?_
  t_wp_unfold; rw [array64_eq_bytesOf_At dst _ (by simp [hswsLen]), bytesOf_i64_map_xor_rep,
    hswsBytes, ← hEqS] at hm'
  exact hQ m' hm'
public theorem sha256Round1K_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (st : State) (kt wt : Word)
    (k : Word → Word → Word → Word → Word → Word → Word → Word → Expr Val Cont rs)
    (hk : let st' := round st kt wt
      wp Γ Q X (k st'.h0 st'.h1 st'.h2 st'.h3 st'.h4 st'.h5 st'.h6 st'.h7) m) :
    wp Γ Q X (sha256Round1K st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7 kt wt k) m := by
  dsimp only [sha256Round1K]; t_wp_unfold; simp only [Ch_eq_opt, Maj_eq_opt]
  have ht1 : st.h7 + kt + wt + (st.h4.rotateRight 6 ^^^ st.h4.rotateRight 11 ^^^
      st.h4.rotateRight 25) + Ch st.h4 st.h5 st.h6 =
      st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kt + wt := by dsimp only [Sigma1]; ac_rfl
  have ha1 : (st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kt + wt) +
      (st.h0.rotateRight 2 ^^^ st.h0.rotateRight 13 ^^^ st.h0.rotateRight 22) +
      Maj st.h0 st.h1 st.h2 = (st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kt + wt) +
      (Sigma0 st.h0 + Maj st.h0 st.h1 st.h2) := by dsimp only [Sigma0]; ac_rfl
  rw [ht1, ha1]; exact hk
private theorem and15_u64 (n : Nat) (_hn : n < 256) :
    (BitVec.ofNat 64 n) &&& (15 : BitVec 64) = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq; c0_grind
private theorem getD_map_bswap32 (raw : List Word) {t : Nat} (ht : t < raw.length) :
    bswap32 (raw.getD t 0#32) = (raw.map bswap32).getD t 0#32 := by c0_grind
@[expose] public def sha256CompressWSpec : Spec [i64, i64, i64, i64] [] :=
  fun (st, blk, kptr, wptr, ()) m Q _ =>
    ∃ (init : State) (blkBs : List UInt8) (R : Mem 64 → Prop), blkBs.length = 64 ∧
      (array (t := i32) st init.toWords ⋆ Eq (blkBs.At blk) ⋆
        array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m ∧
      ∀ m', (array (t := i32) st (compressBytes init blkBs).toWords ⋆
        Eq (blkBs.At blk) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m' → Q () m'
public theorem sha256CompressW_wp (Γ : Env) :
    ∀ xs m Q X, sha256CompressWSpec xs m Q X → Func.wp Γ sha256CompressWBody xs m Q X := by
  rintro ⟨st, blk, kptr, wptr, ⟨⟩⟩ m Q X ⟨init, blkBs, R, hblkLen, hm, hQ⟩
  have hb32 : i32.bytes ≤ 2 ^ 64 := by decide
  have hBlkArr := eq_At_eq_array32_leBytesToWords blk (k := 16) (by decide) hblkLen
  let raw := leBytesToWords blkBs; have hrawLen : raw.length = 16 := leBytesToWords_length hblkLen
  let M := raw.map bswap32; rw [hBlkArr] at hm
  have hmWA := sep_mono (fun _ hf => region_to_array_bits (b := 4) wptr 16 (by decide) hf)
    (sep_ac hm : (region wptr 64 ⋆ (array (t := i32) st init.toWords ⋆
      array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) m)
  rw [sep_ex_l] at hmWA; obtain ⟨work0r, hmWA⟩ := hmWA; let work0 : List Word := work0r
  change ((fun x => work0.length = 16 ∧ array (t := i32) wptr work0 x) ⋆
    (array (t := i32) st init.toWords ⋆ array (t := i32) blk raw ⋆
      array (t := i32) kptr KList ⋆ R)) m at hmWA
  rw [sep_pure_l] at hmWA; obtain ⟨hwork0Len, hm0⟩ := hmWA
  have hmSt0 : (array (t := i32) st init.toWords ⋆ (array (t := i32) wptr work0 ⋆
      array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) m := sep_ac hm0
  have hlSt : ∀ (idx : Nat) (off : BitVec 64) (hi : idx < 8),
      off = BitVec.ofNat 64 (i32.bytes * idx) → loadVal m i32 (st + off) =
        some (init.toWords[idx]'(by rw [State.toWords_length]; exact hi)) :=
    fun idx _ hi hEq => hEq ▸ loadVal_array hb32 (by rw [State.toWords_length]; exact hi) hmSt0
  dsimp only [Func.wp, sha256CompressWBody]; t_wp_unfold
  refine ⟨init.h0, by simpa [State.toWords] using hlSt 0 0 (by decide) rfl,
    init.h1, by simpa [State.toWords] using hlSt 1 4 (by decide) rfl,
    init.h2, by simpa [State.toWords] using hlSt 2 8 (by decide) rfl,
    init.h3, by simpa [State.toWords] using hlSt 3 12 (by decide) rfl,
    init.h4, by simpa [State.toWords] using hlSt 4 16 (by decide) rfl,
    init.h5, by simpa [State.toWords] using hlSt 5 20 (by decide) rfl,
    init.h6, by simpa [State.toWords] using hlSt 6 24 (by decide) rfl,
    init.h7, by simpa [State.toWords] using hlSt 7 28 (by decide) rfl, ?_⟩
  refine wp_loop_break_group (fun (ma, mb, mc, md, me, mf, mg, mh, ()) m1 =>
      State.mk ma mb mc md me mf mg mh = roundsRange M 0 16 init ∧
      ∃ work1 : List Word, work1.length = 16 ∧ (∀ s < 16, work1.getD s 0#32 = msgWord M s) ∧
        (array (t := i32) wptr work1 ⋆ array (t := i32) st init.toWords ⋆
          array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R) m1)
    (fun rem1 (tv, ca, cb, cc, cd, ce, cf, cg, ch, ()) mL =>
      ∃ t : Nat, t < 16 ∧ rem1 = 16 - t ∧ tv = BitVec.ofNat 64 t ∧
        State.mk ca cb cc cd ce cf cg ch = roundsRange M 0 t init ∧
        ∃ workL : List Word, workL.length = 16 ∧ (∀ s < t, workL.getD s 0#32 = msgWord M s) ∧
          (array (t := i32) wptr workL ⋆ array (t := i32) st init.toWords ⋆
            array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R) mL) ?_ ?_ ?_
  · rintro _ ⟨ma, mb, mc, md, me, mf, mg, mh, ⟨⟩⟩ m1 ⟨hst1, work1, hwork1, hinv1, hm1⟩
    dsimp only [Blocks.get_here]
    refine wp_loop_break_group (fun (oa, ob, oc, od, oe, of_, og, oh, ()) m2 =>
        State.mk oa ob oc od oe of_ og oh = roundsRange M 0 64 init ∧
        ∃ work2 : List Word, work2.length = 16 ∧
          (array (t := i32) wptr work2 ⋆ array (t := i32) st init.toWords ⋆
            array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R) m2)
      (fun rem2 (tv, ca, cb, cc, cd, ce, cf, cg, ch, ()) mL =>
        ∃ t : Nat, 16 ≤ t ∧ t < 64 ∧ rem2 = 64 - t ∧ tv = BitVec.ofNat 64 t ∧
          State.mk ca cb cc cd ce cf cg ch = roundsRange M 0 t init ∧
          ∃ workL : List Word, workL.length = 16 ∧
            (∀ s, t - 16 ≤ s → s < t → workL.getD (s % 16) 0#32 = msgWord M s) ∧
            (array (t := i32) wptr workL ⋆ array (t := i32) st init.toWords ⋆
              array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R) mL) ?_ ?_ ?_
    · rintro _ ⟨oa, ob, oc, od, oe, of_, og, oh, ⟨⟩⟩ m2 ⟨hst2, work2, hwork2, hm2⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      have hmSt2 : (array (t := i32) st init.toWords ⋆ (array (t := i32) wptr work2 ⋆
          array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) m2 := sep_ac hm2
      rw [show (4 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 1) from rfl,
          show (8 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 2) from rfl,
          show (12 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 3) from rfl,
          show (16 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 4) from rfl,
          show (20 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 5) from rfl,
          show (24 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 6) from rfl,
          show (28 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * 7) from rfl]
      obtain ⟨ok0, hs1⟩ := store_array (t := i32) (i := 0) (oa + init.h0) hb32
        (by simp [State.toWords]) hmSt2
      rw [show st + BitVec.ofNat 64 (i32.bytes * 0) = st from BitVec.add_zero st] at ok0 hs1
      refine ⟨ok0, ?_⟩
      obtain ⟨ok1, hs2⟩ := store_array (t := i32) (i := 1) (ob + init.h1) hb32
        (by simp [State.toWords]) hs1; refine ⟨ok1, ?_⟩
      obtain ⟨ok2, hs3⟩ := store_array (t := i32) (i := 2) (oc + init.h2) hb32
        (by simp [State.toWords]) hs2; refine ⟨ok2, ?_⟩
      obtain ⟨ok3, hs4⟩ := store_array (t := i32) (i := 3) (od + init.h3) hb32
        (by simp [State.toWords]) hs3; refine ⟨ok3, ?_⟩
      obtain ⟨ok4, hs5⟩ := store_array (t := i32) (i := 4) (oe + init.h4) hb32
        (by simp [State.toWords]) hs4; refine ⟨ok4, ?_⟩
      obtain ⟨ok5, hs6⟩ := store_array (t := i32) (i := 5) (of_ + init.h5) hb32
        (by simp [State.toWords]) hs5; refine ⟨ok5, ?_⟩
      obtain ⟨ok6, hs7⟩ := store_array (t := i32) (i := 6) (og + init.h6) hb32
        (by simp [State.toWords]) hs6; refine ⟨ok6, ?_⟩
      obtain ⟨ok7, hs8⟩ := store_array (t := i32) (i := 7) (oh + init.h7) hb32
        (by simp [State.toWords]) hs7; refine ⟨ok7, ?_⟩
      have hfinEq : [oa + init.h0, ob + init.h1, oc + init.h2, od + init.h3,
          oe + init.h4, of_ + init.h5, og + init.h6, oh + init.h7] =
          (compressBytes init blkBs).toWords := by
        change ((State.mk oa ob oc od oe of_ og oh).add init).toWords = _
        rw [hst2, ← compress_eq_roundsRange init (by simp [M, hrawLen])]
        unfold compressBytes; rw [beBytesToWords_eq_map_bswap32]
      simp only [State.toWords, List.set] at hs8; rw [hfinEq] at hs8
      have hsW := sep_array_to_region (t := i32) (n := 64) (by rw [hwork2]; rfl) (by decide)
        (sep_ac hs8 : (array (t := i32) wptr work2 ⋆
          (array (t := i32) st (compressBytes init blkBs).toWords ⋆
            array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) _)
      rw [← hBlkArr] at hsW; exact hQ _ (sep_ac hsW)
    · rintro B2 L2 rem2 ⟨tv, ca, cb, cc, cd, ce, cf, cg, ch, ⟨⟩⟩ mL hB2 hL2
        ⟨t, ht16, ht64, hrem2, rfl, hstL, workL, hworkL, hinvL, hmL⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      rw [and15_u64 t (by omega), shl2_u64_nat (t % 16) (by omega),
          add_u64_nat t (c := 9) 9 (by omega), and15_u64 (t + 9) (by omega),
          shl2_u64_nat ((t + 9) % 16) (by omega), add_u64_nat t (c := 1) 1 (by omega),
          and15_u64 (t + 1) (by omega), shl2_u64_nat ((t + 1) % 16) (by omega),
          add_u64_nat t (c := 14) 14 (by omega), and15_u64 (t + 14) (by omega),
          shl2_u64_nat ((t + 14) % 16) (by omega), shl2_u64_nat t (by omega)]
      have hmWrk : (array (t := i32) wptr workL ⋆ (array (t := i32) st init.toWords ⋆
          array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) mL := sep_ac hmL
      refine ⟨workL[t % 16]'(by omega), loadVal_array hb32 (by omega) hmWrk,
        workL[(t + 9) % 16]'(by omega), loadVal_array hb32 (by omega) hmWrk,
        workL[(t + 1) % 16]'(by omega), loadVal_array hb32 (by omega) hmWrk,
        workL[(t + 14) % 16]'(by omega), loadVal_array hb32 (by omega) hmWrk, ?_⟩
      have hget : ∀ idx (h : idx < workL.length), workL[idx]'h = workL.getD idx 0#32 :=
        fun idx h => by simp [List.getD, List.getElem?_eq_getElem h]
      rw [hget (t % 16) (by omega), hget ((t + 9) % 16) (by omega),
          hget ((t + 1) % 16) (by omega), hget ((t + 14) % 16) (by omega),
          show (t + 9) % 16 = (t - 7) % 16 by omega, show (t + 1) % 16 = (t - 15) % 16 by omega,
          show (t + 14) % 16 = (t - 2) % 16 by omega, show t % 16 = (t - 16) % 16 by omega,
          hinvL (t - 16) (by omega) (by omega), hinvL (t - 7) (by omega) (by omega),
          hinvL (t - 15) (by omega) (by omega), hinvL (t - 2) (by omega) (by omega),
          show (t - 16) % 16 = t % 16 by omega]
      have hwEq : msgWord M (t - 16) + msgWord M (t - 7) +
          ((msgWord M (t - 15)).rotateRight 7 ^^^ (msgWord M (t - 15)).rotateRight 18 ^^^
            (msgWord M (t - 15) >>> 3)) +
          ((msgWord M (t - 2)).rotateRight 17 ^^^ (msgWord M (t - 2)).rotateRight 19 ^^^
            (msgWord M (t - 2) >>> 10)) = msgWord M t := by
        conv => rhs; rw [msgWord]
        simp only [show ¬ t < 16 by omega, ↓reduceIte, schedStep, sigma0, sigma1]; ac_rfl
      rw [hwEq]
      obtain ⟨hokW, hmL1⟩ := store_array (t := i32) (i := t % 16) (msgWord M t) hb32
        (by omega) hmWrk
      have hmK1 : (array (t := i32) kptr KList ⋆
          (array (t := i32) wptr (workL.set (t % 16) (msgWord M t)) ⋆
            array (t := i32) st init.toWords ⋆ array (t := i32) blk raw ⋆ R)) _ := sep_ac hmL1
      refine ⟨hokW, KList[t]'(by rw [KList_length]; exact ht64),
        loadVal_array hb32 (by rw [KList_length]; exact ht64) hmK1, ?_⟩
      have htL : t < KList.length := by rw [KList_length]; exact ht64
      rw [show KList[t]'htL = K t by simp [K, List.getD, List.getElem?_eq_getElem htL]]
      refine sha256Round1K_wp ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) _ ?_
      dsimp only; t_wp_unfold; rw [add_u64_nat t (c := 1) 1 (by omega),
          bv64_ult_const_decide (t + 1) (k := 64) 64 (by omega) rfl]
      have hstNext : round ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) =
          roundsRange M 0 (t + 1) init := by
        rw [roundsRange_add M 0 t 1 init, Nat.zero_add, ← hstL, roundsRange, roundsRange]
      have hinvNext : ∀ s, t + 1 - 16 ≤ s → s < t + 1 →
          (workL.set (t % 16) (msgWord M t)).getD (s % 16) 0#32 = msgWord M s := fun s _ _ => by
        by_cases hst : s = t
        · subst hst; rw [list_getD_set_eq (by omega)]
        · rw [list_getD_set_ne (by omega)]; exact hinvL s (by omega) (by omega)
      refine ⟨fun hlt => hL2 (64 - (t + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
          ⟨t + 1, by omega, of_decide_eq_true hlt, rfl, rfl, hstNext,
            workL.set (t % 16) (msgWord M t), by simp [hworkL], hinvNext, sep_ac hmL1⟩,
        fun hge => ?_⟩
      have ht1eq : t + 1 = 64 := by have := of_decide_eq_false hge; omega
      rw [ht1eq] at hstNext
      exact hB2 _ _ ⟨hstNext, workL.set (t % 16) (msgWord M t), by simp [hworkL], sep_ac hmL1⟩
    · intro _ L2 _ hL2; t_wp_unfold
      exact hL2 48 _ m1 ⟨16, Nat.le_refl 16, by decide, rfl, rfl, hst1, work1, hwork1,
        fun s _ hs2 => by rw [Nat.mod_eq_of_lt hs2]; exact hinv1 s hs2, hm1⟩
  · rintro B1 L1 rem1 ⟨tv, ca, cb, cc, cd, ce, cf, cg, ch, ⟨⟩⟩ mL hB1 hL1
      ⟨t, ht16, hrem1, rfl, hstL, workL, hworkL, hinvL, hmL⟩
    dsimp only [Blocks.get_here]; t_wp_unfold; rw [shl2_u64_nat t (by omega)]
    have hmBlk : (array (t := i32) blk raw ⋆ (array (t := i32) wptr workL ⋆
        array (t := i32) st init.toWords ⋆ array (t := i32) kptr KList ⋆ R)) mL := sep_ac hmL
    have hmWrk : (array (t := i32) wptr workL ⋆ (array (t := i32) st init.toWords ⋆
        array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) mL := sep_ac hmL
    refine ⟨raw[t]'(by omega), loadVal_array hb32 (by omega) hmBlk, ?_⟩
    have htR : t < raw.length := by omega
    rw [bswapBits32_eq_bswap32,
        show raw[t]'htR = raw.getD t 0#32 by simp [List.getD, List.getElem?_eq_getElem htR],
        getD_map_bswap32 raw htR, show M.getD t 0#32 = msgWord M t by rw [msgWord]; simp [ht16]]
    obtain ⟨hokW, hmL1⟩ := store_array (t := i32) (i := t) (msgWord M t) hb32 (by omega) hmWrk
    have hmK1 : (array (t := i32) kptr KList ⋆ (array (t := i32) wptr (workL.set t (msgWord M t)) ⋆
        array (t := i32) st init.toWords ⋆ array (t := i32) blk raw ⋆ R)) _ := sep_ac hmL1
    have htK : t < KList.length := by rw [KList_length]; omega
    refine ⟨hokW, KList[t]'htK, loadVal_array hb32 htK hmK1, ?_⟩
    rw [show KList[t]'htK = K t by simp [K, List.getD, List.getElem?_eq_getElem htK]]
    refine sha256Round1K_wp ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) _ ?_
    dsimp only; t_wp_unfold; rw [add_u64_nat t (c := 1) 1 (by omega),
        bv64_ult_const_decide (t + 1) (k := 16) 16 (by omega) rfl]
    have hstNext : round ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) =
        roundsRange M 0 (t + 1) init := by
      rw [roundsRange_add M 0 t 1 init, Nat.zero_add, ← hstL, roundsRange, roundsRange]
    have hinvNext : ∀ s < t + 1, (workL.set t (msgWord M t)).getD s 0#32 = msgWord M s :=
      fun s _ => by
        by_cases hst : s = t
        · subst hst; rw [list_getD_set_eq (by omega)]
        · rw [list_getD_set_ne (Ne.symm hst)]; exact hinvL s (by omega)
    refine ⟨fun hlt => hL1 (16 - (t + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
        ⟨t + 1, of_decide_eq_true hlt, rfl, rfl, hstNext, workL.set t (msgWord M t),
          by simp [hworkL], hinvNext, sep_ac hmL1⟩,
      fun hge => ?_⟩
    have ht1eq : t + 1 = 16 := by have := of_decide_eq_false hge; omega
    rw [ht1eq] at hstNext hinvNext
    exact hB1 _ _ ⟨hstNext, workL.set t (msgWord M t), by simp [hworkL], hinvNext, sep_ac hmL1⟩
  · intro _ L1 _ hL1; t_wp_unfold
    exact hL1 16 _ m ⟨0, by decide, rfl, rfl, rfl, work0, hwork0Len,
      fun _ h => absurd h (by omega), sep_ac hm0⟩
@[expose] public def sha256CompressBlocksSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (st, data, nblocks, kptr, wptr, ()) m Q _ =>
    ∃ (init : State) (bs : List UInt8) (R : Mem 64 → Prop),
      64 * nblocks.toNat ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (array (t := i32) st init.toWords ⋆ Eq (bs.At data) ⋆
        array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m ∧
      ∀ m', (array (t := i32) st (compressBlocks nblocks.toNat init bs).toWords ⋆
        Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m' → Q () m'
public theorem sha256CompressBlocks_wp (Γ : Env)
    (hCompW : ∀ xs m Q X, sha256CompressWSpec xs m Q X →
      Γ "sha256_compress_w" [i64, i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, sha256CompressBlocksSpec xs m Q X →
      Func.wp Γ sha256CompressBlocksBody xs m Q X := by
  rintro ⟨st, data, nblocks, kptr, wptr, ⟨⟩⟩ m Q X ⟨init, bs, R, hnbLe, hbsFit, hm, hQ⟩
  dsimp only [Func.wp, sha256CompressBlocksBody]; t_wp_unfold
  by_cases h0 : nblocks = 0#64
  · subst h0; exact ⟨fun _ => hQ m hm, fun hne => absurd rfl hne⟩
  · have hpos : 0 < nblocks.toNat := by
      have : nblocks.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    refine ⟨fun heq => absurd heq h0, fun _ => ?_⟩
    refine wp_loop_break_group
      (fun () mEnd => (array (t := i32) st (compressBlocks nblocks.toNat init bs).toWords ⋆
        Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) mEnd)
      (fun rem (iv, ptr, ()) mL => ∃ i : Nat, i < nblocks.toNat ∧ rem = nblocks.toNat - i ∧
        iv = BitVec.ofNat 64 i ∧ ptr = data + BitVec.ofNat 64 (64 * i) ∧
        (array (t := i32) st (compressBlocks i init bs).toWords ⋆
          Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) mL)
      (fun _ () mEnd hEnd => by dsimp only [Blocks.get_here]; t_wp_unfold; exact hQ mEnd hEnd) ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL nblocks.toNat (0#64, data, ()) m ⟨0, hpos, by omega, rfl, by simp, hm⟩)
    rintro B L rem ⟨iv, ptr, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, rfl, hmL⟩
    dsimp only [Blocks.get_here]
    let pfx := bs.take (64 * i); let curBlk := (bs.drop (64 * i)).take 64
    let sfx := bs.drop (64 * (i + 1))
    have hpfxLen : pfx.length = 64 * i := List.length_take_of_le (by omega)
    have hcurLen : curBlk.length = 64 := by simp [curBlk]; omega
    have hbsSplit : bs = pfx ++ (curBlk ++ sfx) := by
      dsimp only [pfx, curBlk, sfx]
      rw [show 64 * (i + 1) = 64 * i + 64 by omega, ← List.drop_drop, List.take_append_drop,
        List.take_append_drop]
    have hlenSplit : pfx.length + (curBlk.length + sfx.length) = bs.length := by
      simpa [List.length_append] using (congrArg List.length hbsSplit).symm
    have hEqBs : Eq (bs.At data) = (Eq (curBlk.At (data + BitVec.ofNat 64 (64 * i))) ⋆
        (Eq (pfx.At data) ⋆ Eq (sfx.At (data + BitVec.ofNat 64 (64 * i) + 64#64)))) := by
      conv => lhs; rw [hbsSplit]
      rw [eq_append_At data pfx (curBlk ++ sfx) (by rw [List.length_append]; omega), hpfxLen,
        eq_append_At (data + BitVec.ofNat 64 (64 * i)) curBlk sfx (by omega), hcurLen]
      ac_rfl
    let Rcall := Eq (pfx.At data) ⋆ Eq (sfx.At (data + BitVec.ofNat 64 (64 * i) + 64#64)) ⋆ R
    refine ⟨fun () m1 =>
        (array (t := i32) st (compressBytes (compressBlocks i init bs) curBlk).toWords ⋆
          Eq (curBlk.At (data + BitVec.ofNat 64 (64 * i))) ⋆
          array (t := i32) kptr KList ⋆ region wptr 64 ⋆ Rcall) m1,
      X, hCompW _ mL _ X ⟨compressBlocks i init bs, curBlk, Rcall, hcurLen,
        by rw [hEqBs] at hmL; dsimp only [Rcall]; exact sep_ac hmL, fun _ h => h⟩,
      fun () m1 hm1 => ?_, fun _ _ _ _ hx => hx⟩
    t_wp_unfold; have hstStep : compressBytes (compressBlocks i init bs) curBlk =
        compressBlocks (i + 1) init bs := by
      have h1 := compressBlocks_step_left 1 i init bs
      rw [compressBlocks_take_prefix i init bs (by omega)] at h1
      simpa [compressBlocks, curBlk] using h1.symm
    have hmBack : (array (t := i32) st (compressBlocks (i + 1) init bs).toWords ⋆
        Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m1 := by
      rw [hstStep] at hm1; dsimp only [Rcall] at hm1
      have hmRe : (array (t := i32) st (compressBlocks (i + 1) init bs).toWords ⋆
          (Eq (curBlk.At (data + BitVec.ofNat 64 (64 * i))) ⋆
            (Eq (pfx.At data) ⋆ Eq (sfx.At (data + BitVec.ofNat 64 (64 * i) + 64#64)))) ⋆
          array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m1 := sep_ac hm1
      rwa [← hEqBs] at hmRe
    rw [show (data + BitVec.ofNat 64 (64 * i) + 64 : BitVec 64) =
          data + BitVec.ofNat 64 (64 * (i + 1)) by
          rw [show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv_add_ofNat_add,
              show 64 * i + 64 = 64 * (i + 1) by omega],
        add_u64_nat i (c := 1) 1 (by omega),
        bv64_ult_const_decide (i + 1) (k := nblocks.toNat) nblocks (by omega) rfl]
    refine ⟨fun hlt => hL (nblocks.toNat - (i + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, rfl, hmBack⟩,
      fun hge => ?_⟩
    have heq : i + 1 = nblocks.toNat := by have := of_decide_eq_false hge; omega
    rw [heq] at hmBack; exact hB () _ hmBack
/-! ## 4. Compositional `WP.wp` Proofs: Streaming SHA-256, HMAC-SHA256, & HKDF-SHA256 -/

public theorem stepCall {Γ : Env} {as bs rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} (P : Post bs)
    (hcall : Γ f as bs (vals args) m P X) (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m :=
  ⟨P, X, hcall, hk, fun _ _ _ _ hx => hx⟩
public theorem stepMemzero_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X)
    {buf len : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hn : len.toNat = n) (hm : (region buf n ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "hmac_memzero" (as := [i64, i64]) (bs := []) (.var buf, .var len, ()) k) m :=
  stepCall (fun () m' => (Eq ((List.replicate n 0).At buf) ⋆ R) m')
    (hZero _ m _ X ⟨R, hn.symm ▸ hm, fun _ h => hn ▸ h⟩) (fun () => hk)
public theorem stepCopy_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCopy : ∀ xs m Q X, hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    {dst src len : BitVec 64} {n : Nat} {sbs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hn : len.toNat = n) (hle : n ≤ sbs.length) (hfit : sbs.length ≤ 2 ^ 64)
    (hm : (region dst n ⋆ Eq (sbs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq ((sbs.take n).At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "hmac_copy_bytes" (as := [i64, i64, i64]) (bs := [])
      (.var dst, .var src, .var len, ()) k) m :=
  stepCall (fun () m' => (Eq ((sbs.take n).At dst) ⋆ Eq (sbs.At src) ⋆ R) m')
    (hCopy _ m _ X ⟨sbs, R, hn.symm ▸ hle, hfit, hn.symm ▸ hm, fun _ h => hn ▸ h⟩) (fun () => hk)
private theorem stepCompW_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCompW : ∀ xs m Q X, sha256CompressWSpec xs m Q X →
      Γ "sha256_compress_w" [i64, i64, i64, i64] [] xs m Q X)
    {st blk kptr wptr : BitVec 64} {init : State} {blkBs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs} (hblk : blkBs.length = 64)
    (hm : (array (t := i32) st init.toWords ⋆ Eq (blkBs.At blk) ⋆
      array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m)
    (hk : ∀ m', (array (t := i32) st (compressBytes init blkBs).toWords ⋆
      Eq (blkBs.At blk) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha256_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
      (.var st, .var blk, .var kptr, .var wptr, ()) k) m :=
  stepCall (fun () m' => (array (t := i32) st (compressBytes init blkBs).toWords ⋆
      Eq (blkBs.At blk) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m')
    (hCompW _ m _ X ⟨init, blkBs, R, hblk, hm, fun _ h => h⟩) (fun () => hk)
private theorem stepCompB_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCompB : ∀ xs m Q X, sha256CompressBlocksSpec xs m Q X →
      Γ "sha256_compress_blocks" [i64, i64, i64, i64, i64] [] xs m Q X)
    {st data nblk kptr wptr : BitVec 64} {q : Nat} {init : State} {bs : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hq : nblk.toNat = q) (hle : 64 * q ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (array (t := i32) st init.toWords ⋆ Eq (bs.At data) ⋆
      array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m)
    (hk : ∀ m', (array (t := i32) st (compressBlocks q init bs).toWords ⋆
      Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha256_compress_blocks" (as := [i64, i64, i64, i64, i64]) (bs := [])
      (.var st, .var data, .var nblk, .var kptr, .var wptr, ()) k) m :=
  stepCall (fun () m' => (array (t := i32) st (compressBlocks q init bs).toWords ⋆
      Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m')
    (hCompB _ m _ X ⟨init, bs, R, hq.symm ▸ hle, hfit, hm, fun _ h => hq ▸ h⟩) (fun () => hk)
@[expose] public def sha256CtxUpdateSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, total, data, len, kptr, ()) m Q _ =>
    ∃ (acc sbs : List UInt8) (R : Mem 64 → Prop),
      total.toNat = acc.length ∧ len.toNat ≤ sbs.length ∧ sbs.length ≤ 2 ^ 64 ∧
      acc.length + len.toNat < 2 ^ 61 ∧
      (Sha256CtxMem acc ctx ⋆ Eq (sbs.At data) ⋆ array (t := i32) kptr KList ⋆ R) m ∧
      ∀ m', (Sha256CtxMem (acc ++ sbs.take len.toNat) ctx ⋆
        Eq (sbs.At data) ⋆ array (t := i32) kptr KList ⋆ R) m' →
        Q (BitVec.ofNat 64 (acc.length + len.toNat), ()) m'
public theorem sha256CtxUpdate_wp (Γ : Env) (hCopy : ∀ xs m Q X, hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    (hCompW : ∀ xs m Q X, sha256CompressWSpec xs m Q X →
      Γ "sha256_compress_w" [i64, i64, i64, i64] [] xs m Q X)
    (hCompB : ∀ xs m Q X, sha256CompressBlocksSpec xs m Q X →
      Γ "sha256_compress_blocks" [i64, i64, i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, sha256CtxUpdateSpec xs m Q X → Func.wp Γ sha256CtxUpdateBody xs m Q X := by
  rintro ⟨(ctx : BitVec 64), (total : BitVec 64), (data : BitVec 64),
    (len : BitVec 64), (kptr : BitVec 64), ⟨⟩⟩ m Q X
    ⟨acc, sbs, R, htotEq, hlenLe, hsFit, htotBound, hm, hQ⟩
  let bs := sbs.take len.toNat; let sbsRest := sbs.drop len.toNat
  have hbsLen : bs.length = len.toNat := List.length_take_of_le hlenLe
  have htotBv : total = BitVec.ofNat 64 acc.length :=
    BitVec.eq_of_toNat_eq (by rw [htotEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hlenBv : len = BitVec.ofNat 64 bs.length :=
    BitVec.eq_of_toNat_eq (by rw [hbsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hEqSbs : Eq (sbs.At data) =
      (Eq (bs.At data) ⋆ Eq (sbsRest.At (data + BitVec.ofNat 64 bs.length))) := by
    conv => lhs; rw [← List.take_append_drop len.toNat sbs]
    exact eq_append_At data bs sbsRest (by
      rw [← List.length_append]; dsimp only [bs, sbsRest]; rw [List.take_append_drop]; exact hsFit)
  let R0 := Eq (sbsRest.At (data + BitVec.ofNat 64 bs.length)) ⋆ R
  have hm0 : (Sha256CtxMem acc ctx ⋆ Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ R0) m := by
    rw [hEqSbs] at hm; dsimp only [R0]; exact sep_ac hm
  have hQ0 : ∀ m', (Sha256CtxMem (acc ++ bs) ctx ⋆ Eq (bs.At data) ⋆
      array (t := i32) kptr KList ⋆ R0) m' →
      Q (BitVec.ofNat 64 (acc.length + bs.length), ()) m' := fun m' hm' => by
    have hmRe : (Sha256CtxMem (acc ++ bs) ctx ⋆
        (Eq (bs.At data) ⋆ Eq (sbsRest.At (data + BitVec.ofNat 64 bs.length))) ⋆
        array (t := i32) kptr KList ⋆ R) m' := by dsimp only [R0] at hm'; exact sep_ac hm'
    rw [← hEqSbs] at hmRe; rw [hbsLen]; exact hQ m' hmRe
  rw [htotBv, hlenBv]; dsimp only [Func.wp, sha256CtxUpdateBody]; t_wp_unfold
  refine wp_join_group
    (fun (totA, datA, lenA, ()) mA => ∃ (accA bsA : List UInt8) (RA : Mem 64 → Prop),
      accA.length % 64 = 0 ∧ totA = BitVec.ofNat 64 accA.length ∧
      lenA = BitVec.ofNat 64 bsA.length ∧ bsA.length ≤ 2 ^ 64 ∧
      accA.length + bsA.length = acc.length + bs.length ∧ accA ++ bsA = acc ++ bs ∧
      (Sha256CtxMem accA ctx ⋆ Eq (bsA.At datA) ⋆ array (t := i32) kptr KList ⋆ RA) mA ∧
      (∀ m', (Sha256CtxMem (accA ++ bsA) ctx ⋆ Eq (bsA.At datA) ⋆
        array (t := i32) kptr KList ⋆ RA) m' →
        (Sha256CtxMem (acc ++ bs) ctx ⋆ Eq (bs.At data) ⋆
          array (t := i32) kptr KList ⋆ R0) m')) ?_ ?_
  · rintro _ ⟨totA, datA, lenA, ⟨⟩⟩ mA ⟨accA, bsA, RA, halA, rfl, rfl, hbsAFit, hsumA, _, hmA, hcA⟩
    dsimp only [Blocks.get_here]; t_wp_unfold; let q := bsA.length / 64; let rA := bsA.length % 64
    rw [bv64_lshr6_nat bsA.length (by omega), bv64_and63_nat bsA.length (by omega)]
    have htailNil : sha256Tail accA = [] :=
      List.eq_nil_of_length_eq_zero (by rw [sha256Tail_length]; exact halA)
    dsimp only [Sha256CtxMem] at hmA; rw [halA, htailNil, ← eq_nil_At (ctx + 32),
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hmA
    let RB := region (ctx + 32) 64 ⋆ RA; have hqbv : (BitVec.ofNat 64 q).toNat = q :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine stepCompB_wp hCompB hqbv (by omega) hbsAFit
      (R := RB) (by dsimp only [RB]; exact sep_ac hmA) fun m1 hm1 => ?_
    t_wp_unfold; rw [bv64_shl6_nat q (by omega)]
    let fullA := bsA.take (64 * q); let tailA := bsA.drop (64 * q)
    have hfullALen : fullA.length = 64 * q := List.length_take_of_le (Nat.mul_div_le _ 64)
    have htailALen : tailA.length = rA := by dsimp [tailA, rA]; rw [List.length_drop]; omega
    have hEqBsA : Eq (bsA.At datA) =
        (Eq (fullA.At datA) ⋆ Eq (tailA.At (datA + BitVec.ofNat 64 (64 * q)))) := by
      conv => lhs; rw [← List.take_append_drop (64 * q) bsA]
      rw [eq_append_At datA fullA tailA (by
            rw [← List.length_append]; dsimp only [fullA, tailA]
            rw [List.take_append_drop]; exact hbsAFit), hfullALen]
    have hreg64 : region (ctx + 32) 64 =
        (region (ctx + 32) rA ⋆ region (ctx + 32 + BitVec.ofNat 64 rA) (64 - rA)) :=
      (region_merge_eq (a := ctx + 32) (n1 := rA) (n2 := 64 - rA) (n := 64)
        (by omega) (by decide)).symm
    let RC := region (ctx + 32 + BitVec.ofNat 64 rA) (64 - rA) ⋆
      array (t := i32) ctx (compressBlocks q (sha256Chain accA) bsA).toWords ⋆
      Eq (fullA.At datA) ⋆ array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ RA
    have hrbv : (BitVec.ofNat 64 rA).toNat = rA :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine stepCopy_wp hCopy hrbv (by rw [htailALen]; exact Nat.le_refl _) (by omega) (R := RC)
      (by dsimp only [RB] at hm1; rw [hEqBsA, hreg64] at hm1
          dsimp only [RC, q, rA] at hm1 ⊢; exact sep_ac hm1) fun m2 hm2 => ?_
    t_wp_unfold; rw [List.take_of_length_le (by rw [htailALen]; exact Nat.le_refl _)] at hm2
    rw [add_u64_nat accA.length (c := bsA.length) (BitVec.ofNat 64 bsA.length) (by omega)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]), hsumA]
    have ⟨hChainEq, hTailEq⟩ := sha256Chain_append_aligned accA bsA halA
    have hmodEq : (accA ++ bsA).length % 64 = rA := by rw [List.length_append]; dsimp [rA]; omega
    refine hQ0 m2 (hcA m2 ?_)
    dsimp only [Sha256CtxMem]; rw [hmodEq, hChainEq, hTailEq, hEqBsA]
    dsimp only [RC, tailA, q, rA] at hm2 ⊢; exact sep_ac hm2
  · intro JAligned hJ; t_wp_unfold; let r := acc.length % 64
    rw [bv64_and63_nat acc.length (by omega)]
    by_cases hr0 : r = 0
    · refine ⟨fun _ => ?_, fun hne => absurd (by dsimp [r] at hr0; rw [hr0]; rfl) hne⟩
      exact hJ (BitVec.ofNat 64 acc.length, data, BitVec.ofNat 64 bs.length, ()) m
        ⟨acc, bs, R0, hr0, rfl, rfl, by omega, rfl, rfl, hm0, fun _ h => h⟩
    · have hrNe : BitVec.ofNat 64 r ≠ 0 := fun h => hr0 (by
        have := congrArg BitVec.toNat h
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
      refine ⟨fun heq => absurd heq hrNe, fun _ => ?_⟩
      let need := 64 - r
      rw [show (64 : BitVec 64) - BitVec.ofNat 64 r = BitVec.ofNat 64 need from
        bv64_sub_nat 64 r (by omega) (by decide)]
      by_cases hcan : need ≤ bs.length
      · rw [bv64_ule_nat need bs.length (by omega) (by omega), decide_eq_true hcan]
        refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
        have hneedBv : (BitVec.ofNat 64 need).toNat = need :=
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only [Sha256CtxMem] at hm0
        let Rfill := array (t := i32) ctx (sha256Chain acc).toWords ⋆
          Eq ((sha256Tail acc).At (ctx + 32)) ⋆ region (ctx + 96) 64 ⋆
          array (t := i32) kptr KList ⋆ R0
        refine stepCopy_wp hCopy hneedBv hcan (by omega) (R := Rfill)
          (by dsimp only [Rfill, need, r]; exact sep_ac hm0) fun m1 hm1 => ?_
        let fullBlk := sha256Tail acc ++ bs.take need
        have hfullBlkLen : fullBlk.length = 64 := by
          simp [fullBlk, sha256Tail_length, List.length_take_of_le hcan]; omega
        have hEqFull : Eq (fullBlk.At (ctx + 32)) = (Eq ((sha256Tail acc).At (ctx + 32)) ⋆
              Eq ((bs.take need).At (ctx + 32 + BitVec.ofNat 64 r))) := by
          dsimp only [fullBlk]; rw [eq_append_At (ctx + 32) (sha256Tail acc) (bs.take need)
                (by rw [sha256Tail_length, List.length_take_of_le hcan]; omega), sha256Tail_length]
        have hmComp : (array (t := i32) ctx (sha256Chain acc).toWords ⋆ Eq (fullBlk.At (ctx + 32)) ⋆
            array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ (Eq (bs.At data) ⋆ R0)) m1 := by
          dsimp only [Rfill] at hm1; have hm1' : (array (t := i32) ctx (sha256Chain acc).toWords ⋆
              (Eq ((sha256Tail acc).At (ctx + 32)) ⋆
                Eq ((bs.take need).At (ctx + 32 + BitVec.ofNat 64 r))) ⋆
              array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆
              (Eq (bs.At data) ⋆ R0)) m1 := sep_ac hm1
          rwa [← hEqFull] at hm1'
        refine stepCompW_wp hCompW hfullBlkLen hmComp fun m2 hm2 => ?_
        t_wp_unfold; let acc1 := acc ++ bs.take need; let bs1 := bs.drop need
        have ⟨hal1, hChain1, happ1⟩ := sha256Chain_fill_partial acc bs hcan
        have hacc1Len : acc1.length = acc.length + need := by
          simp [acc1, List.length_take_of_le hcan]
        have hbs1Len : bs1.length = bs.length - need := by simp [bs1]
        rw [add_u64_nat acc.length (c := need) (BitVec.ofNat 64 need) (by omega) hneedBv,
            bv64_sub_nat bs.length need hcan (by omega), ← hacc1Len, ← hbs1Len]
        have htail1Nil : sha256Tail acc1 = [] :=
          List.eq_nil_of_length_eq_zero (by rw [sha256Tail_length]; exact hal1)
        have hEqBs1 : Eq (bs.At data) =
            (Eq ((bs.take need).At data) ⋆ Eq (bs1.At (data + BitVec.ofNat 64 need))) := by
          conv => lhs; rw [← List.take_append_drop need bs]
          rw [eq_append_At data (bs.take need) bs1 (by
                rw [← List.length_append]; dsimp only [bs1]; rw [List.take_append_drop]; omega),
              List.length_take_of_le hcan]
        have hmReg := sep_bytes_to_region hfullBlkLen (sep_ac hm2 : (Eq (fullBlk.At (ctx + 32)) ⋆
            (array (t := i32) ctx (compressBytes (sha256Chain acc) fullBlk).toWords ⋆
              array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ Eq (bs.At data) ⋆ R0)) m2)
        have hmCtx1 : (Sha256CtxMem acc1 ctx ⋆ Eq (bs1.At (data + BitVec.ofNat 64 need)) ⋆
            array (t := i32) kptr KList ⋆ (Eq ((bs.take need).At data) ⋆ R0)) m2 := by
          dsimp only [Sha256CtxMem]; rw [hal1, htail1Nil, ← eq_nil_At (ctx + 32),
              show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hChain1.symm, hEqBs1] at hmReg; exact sep_ac hmReg
        exact hJ _ m2 ⟨acc1, bs1, Eq ((bs.take need).At data) ⋆ R0, hal1, rfl, rfl,
          by omega, by omega, happ1.symm, hmCtx1, fun m3 hm3 => by
            rw [← happ1.symm]; have hm3' : (Sha256CtxMem (acc1 ++ bs1) ctx ⋆
                (Eq ((bs.take need).At data) ⋆ Eq (bs1.At (data + BitVec.ofNat 64 need))) ⋆
                array (t := i32) kptr KList ⋆ R0) m3 := sep_ac hm3
            rwa [← hEqBs1] at hm3'⟩
      · rw [bv64_ule_nat need bs.length (by omega) (by omega), decide_eq_false hcan]
        refine ⟨fun hfalse => Bool.noConfusion hfalse, fun _ => ?_⟩
        have hbsBv : (BitVec.ofNat 64 bs.length).toNat = bs.length :=
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only [Sha256CtxMem] at hm0
        have hregSplit : region (ctx + 32 + BitVec.ofNat 64 r) (64 - r) =
            (region (ctx + 32 + BitVec.ofNat 64 r) bs.length ⋆
              region (ctx + 32 + BitVec.ofNat 64 (r + bs.length)) (64 - (r + bs.length))) := by
          have hs := (region_merge_eq (a := ctx + 32 + BitVec.ofNat 64 r)
            (n1 := bs.length) (n2 := 64 - (r + bs.length)) (n := 64 - r)
            (by omega) (by omega)).symm
          rwa [bv_add_ofNat_add] at hs
        let Rshort := region (ctx + 32 + BitVec.ofNat 64 (r + bs.length)) (64 - (r + bs.length)) ⋆
          array (t := i32) ctx (sha256Chain acc).toWords ⋆
          Eq ((sha256Tail acc).At (ctx + 32)) ⋆ region (ctx + 96) 64 ⋆
          array (t := i32) kptr KList ⋆ R0
        refine stepCopy_wp hCopy (n := bs.length) hbsBv (Nat.le_refl _) (by omega) (R := Rshort)
          (by rw [show acc.length % 64 = r from rfl, hregSplit] at hm0
              dsimp only [Rshort, r] at hm0 ⊢; exact sep_ac hm0) fun m1 hm1 => ?_
        t_wp_unfold; rw [List.take_of_length_le (Nat.le_refl _)] at hm1
        rw [add_u64_nat acc.length (c := bs.length) (BitVec.ofNat 64 bs.length) (by omega) hbsBv]
        have ⟨hChainS, hTailS⟩ := sha256Chain_append_short acc bs (by omega)
        have hmodS : (acc ++ bs).length % 64 = r + bs.length := by
          rw [List.length_append]; dsimp [r] at *; omega
        have hEqTailS : Eq ((sha256Tail (acc ++ bs)).At (ctx + 32)) =
            (Eq ((sha256Tail acc).At (ctx + 32)) ⋆ Eq (bs.At (ctx + 32 + BitVec.ofNat 64 r))) := by
          rw [hTailS, eq_append_At (ctx + 32) (sha256Tail acc) bs
                (by rw [sha256Tail_length]; omega), sha256Tail_length]
        refine hQ0 m1 ?_
        dsimp only [Sha256CtxMem]; rw [hmodS, hChainS, hEqTailS]
        dsimp only [Rshort] at hm1; exact sep_ac hm1
public theorem store_region1_u8 {p : BitVec 64} (b : UInt8) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1 ⋆ R) m) :
    storeOk m i8 p ∧ (Eq ([b].At p) ⋆ R) (storeMem m i8 p b.toBitVec) := by
  obtain ⟨bs1, hbs1, hm1⟩ := region_sep_elim hm
  rcases bs1 with _ | ⟨b0, _ | _⟩ <;> simp at hbs1
  obtain ⟨hok, hm'⟩ := store_u8_At (i := 0) b.toBitVec (by simp) (by simp) hm1
  rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at hok hm'; exact ⟨hok, hm'⟩
public theorem sha256CtxMem_nil (ctx : BitVec 64) :
    Sha256CtxMem [] ctx = (array (t := i32) ctx H0.toWords ⋆
      region (ctx + 32) 64 ⋆ region (ctx + 96) 64) := by
  dsimp only [Sha256CtxMem]
  rw [show sha256Chain [] = H0 from rfl, show sha256Tail [] = [] from rfl,
      show ([] : List UInt8).length % 64 = 0 from rfl, ← eq_nil_At (ctx + 32),
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩
private theorem collapse_ctx160 {ctx : BitVec 64} {stW : List Word} {blkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hst : stW.length = 8) (hblk : blkBs.length = 64)
    (hm : (array (t := i32) ctx stW ⋆ Eq (blkBs.At (ctx + 32)) ⋆ region (ctx + 96) 64 ⋆ R) m) :
    (region ctx 160 ⋆ R) m := by
  have h1 := sep_array_to_region (t := i32) (n := 32) (by rw [hst]; rfl) (by decide)
    (sep_ac hm : (array (t := i32) ctx stW ⋆
      (Eq (blkBs.At (ctx + 32)) ⋆ region (ctx + 96) 64 ⋆ R)) m)
  have h2 := sep_bytes_to_region hblk (sep_ac h1 :
    (Eq (blkBs.At (ctx + 32)) ⋆ (region ctx 32 ⋆ region (ctx + 96) 64 ⋆ R)) m)
  have h3 : ((region ctx 32 ⋆ region (ctx + BitVec.ofNat 64 32) 64) ⋆
      (region (ctx + 96) 64 ⋆ R)) m := sep_ac h2
  rw [region_merge_eq (n := 96) rfl (by decide)] at h3
  have h4 : ((region ctx 96 ⋆ region (ctx + BitVec.ofNat 64 96) 64) ⋆ R) m := sep_ac h3
  rwa [region_merge_eq (n := 160) rfl (by decide)] at h4
@[expose] public def sha256CtxFinalSpec : Spec [i64, i64, i64, i64] [] :=
  fun (out, ctx, total, kptr, ()) m Q _ =>
    ∃ (acc : List UInt8) (R : Mem 64 → Prop), total.toNat = acc.length ∧ acc.length < 2 ^ 61 ∧
      (region out 32 ⋆ Sha256CtxMem acc ctx ⋆ array (t := i32) kptr KList ⋆ R) m ∧
      ∀ m', (Eq ((sha256Digest acc).At out) ⋆ region ctx 160 ⋆
        array (t := i32) kptr KList ⋆ R) m' → Q () m'
public theorem sha256CtxFinal_wp (Γ : Env)
    (hStoreBe : ∀ xs m Q X, sha256StoreBeSpec xs m Q X → Γ "sha256_store_be" [i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X)
    (hCompW : ∀ xs m Q X, sha256CompressWSpec xs m Q X →
      Γ "sha256_compress_w" [i64, i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, sha256CtxFinalSpec xs m Q X → Func.wp Γ sha256CtxFinalBody xs m Q X := by
  rintro ⟨(out : BitVec 64), (ctx : BitVec 64), (total : BitVec 64), (kptr : BitVec 64), ⟨⟩⟩
    m Q X ⟨acc, R, htotEq, haccLt, hm, hQ⟩
  rw [show total = BitVec.ofNat 64 acc.length from
    BitVec.eq_of_toNat_eq (by rw [htotEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
  let r := acc.length % 64; let tail := sha256Tail acc
  let lenBytes := u64ToBEBytes (acc.length * 8)
  have htailLen : tail.length = r := sha256Tail_length acc
  have hrLt : r < 64 := Nat.mod_lt _ (by decide)
  dsimp only [Func.wp, sha256CtxFinalBody]; t_wp_unfold; rw [bv64_and63_nat acc.length (by omega),
      show (BitVec.ofNat 64 acc.length).toNat = acc.length by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], Nat.mul_comm 8 acc.length]
  dsimp only [Sha256CtxMem] at hm; have hreg1 : region (ctx + 32 + BitVec.ofNat 64 r) (64 - r) =
      (region (ctx + 32 + BitVec.ofNat 64 r) 1 ⋆
        region (ctx + 32 + BitVec.ofNat 64 r + 1) (63 - r)) :=
    (region_merge_eq (a := ctx + 32 + BitVec.ofNat 64 r) (n1 := 1) (n2 := 63 - r) (n := 64 - r)
      (by omega) (by omega)).symm
  rw [show acc.length % 64 = r from rfl, show sha256Tail acc = tail from rfl, hreg1] at hm
  obtain ⟨hok80, hm1⟩ := store_region1_u8 0x80 (sep_ac hm :
    (region (ctx + 32 + BitVec.ofNat 64 r) 1 ⋆
      (region out 32 ⋆ array (t := i32) ctx (sha256Chain acc).toWords ⋆
        Eq (tail.At (ctx + 32)) ⋆ region (ctx + 32 + BitVec.ofNat 64 r + 1) (63 - r) ⋆
        region (ctx + 96) 64 ⋆ array (t := i32) kptr KList ⋆ R)) m)
  refine ⟨hok80, ?_⟩; rw [bv64_ult_const_decide r (k := 56) 56 (by omega) rfl]
  have hstream := sha256_eq_stream_final acc; dsimp only at hstream
  rw [show (sha256Tail acc).length = r from htailLen,
      show sha256Tail acc = tail from rfl] at hstream
  let bitBe := bswapBits (BitVec.ofNat 64 (acc.length * 8))
  have hbitBytes : Int.toBytes 8 bitBe.toInt = lenBytes := by
    dsimp only [bitBe, lenBytes]
    rw [int_toBytes8_bswapBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hr1L : (tail ++ [0x80]).length = r + 1 := by simp [htailLen]
  by_cases hr56 : r < 56
  · rw [decide_eq_true hr56]; refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
    rw [show (55 : BitVec 64) = BitVec.ofNat 64 55 from rfl,
        show acc.length % 64 = r from rfl, bv64_sub_nat 55 r (by omega) (by decide)]
    have hz1Bv : (BitVec.ofNat 64 (55 - r)).toNat = 55 - r :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hreg55 : region (ctx + 32 + BitVec.ofNat 64 r + 1) (63 - r) =
        (region (ctx + 32 + BitVec.ofNat 64 r + 1) (55 - r) ⋆ region (ctx + 32 + 56) 8) := by
      have hs := (region_merge_eq (a := ctx + 32 + BitVec.ofNat 64 r + 1)
        (n1 := 55 - r) (n2 := 8) (n := 63 - r) (by omega) (by omega)).symm
      have hp56 : ctx + 32 + BitVec.ofNat 64 r + 1 + BitVec.ofNat 64 (55 - r) = ctx + 32 + 56 := by
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_add_ofNat_add (ctx + 32) r 1,
            bv_add_ofNat_add (ctx + 32) (r + 1) (55 - r), show r + 1 + (55 - r) = 56 by omega]; rfl
      rwa [hp56] at hs
    rw [hreg55] at hm1
    let Rz1 := region (ctx + 32 + 56) 8 ⋆ Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆
      Eq (tail.At (ctx + 32)) ⋆ region out 32 ⋆
      array (t := i32) ctx (sha256Chain acc).toWords ⋆ region (ctx + 96) 64 ⋆
      array (t := i32) kptr KList ⋆ R
    refine stepMemzero_wp hZero hz1Bv (R := Rz1) (by dsimp only [Rz1]; exact sep_ac hm1)
      fun m2 hm2 => ?_
    t_wp_unfold; dsimp only [Rz1] at hm2
    obtain ⟨hokLen, hm3⟩ := store_region_u64_bytes bitBe (sep_ac hm2 : (region (ctx + 32 + 56) 8 ⋆
        (Eq ((List.replicate (55 - r) 0).At (ctx + 32 + BitVec.ofNat 64 r + 1)) ⋆
          Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆ Eq (tail.At (ctx + 32)) ⋆
          region out 32 ⋆ array (t := i32) ctx (sha256Chain acc).toWords ⋆
          region (ctx + 96) 64 ⋆ array (t := i32) kptr KList ⋆ R)) m2)
    rw [hbitBytes] at hm3; refine ⟨hokLen, ?_⟩
    let finBlk := tail ++ [0x80] ++ List.replicate (55 - r) 0 ++ lenBytes
    have hfinLen : finBlk.length = 64 := by
      simp [finBlk, htailLen, lenBytes, u64ToBEBytes_length]; omega
    have h56L : (tail ++ [0x80] ++ List.replicate (55 - r) 0).length = 56 := by
      simp [htailLen]; omega
    have hEqFin : Eq (finBlk.At (ctx + 32)) =
        (Eq (tail.At (ctx + 32)) ⋆ Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆
          Eq ((List.replicate (55 - r) 0).At (ctx + 32 + BitVec.ofNat 64 r + 1)) ⋆
          Eq (lenBytes.At (ctx + 32 + 56))) := by
      dsimp only [finBlk]
      rw [eq_append_At (ctx + 32) (tail ++ [0x80] ++ List.replicate (55 - r) 0) lenBytes
            (by rw [h56L, u64ToBEBytes_length]; decide), h56L,
          eq_append_At (ctx + 32) (tail ++ [0x80]) (List.replicate (55 - r) 0)
            (by rw [hr1L]; simp; omega), hr1L,
          show ctx + 32 + BitVec.ofNat 64 (r + 1) = ctx + 32 + BitVec.ofNat 64 r + 1 by
            rw [← bv_add_ofNat_add]; rfl,
          eq_append_At (ctx + 32) tail [0x80] (by simp [htailLen]; omega), htailLen]; rfl
    have hmComp : (array (t := i32) ctx (sha256Chain acc).toWords ⋆ Eq (finBlk.At (ctx + 32)) ⋆
        array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ (region out 32 ⋆ R))
        (storeMem m2 i64 (ctx + 32 + 56) bitBe) := by
      have hm3' : (array (t := i32) ctx (sha256Chain acc).toWords ⋆
          (Eq (tail.At (ctx + 32)) ⋆ Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆
            Eq ((List.replicate (55 - r) 0).At (ctx + 32 + BitVec.ofNat 64 r + 1)) ⋆
            Eq (lenBytes.At (ctx + 32 + 56))) ⋆
          array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ (region out 32 ⋆ R))
          (storeMem m2 i64 (ctx + 32 + 56) bitBe) := sep_ac hm3
      rwa [← hEqFin] at hm3'
    refine stepCompW_wp hCompW hfinLen hmComp fun m4 hm4 => ?_
    rw [show compressBytes (sha256Chain acc) finBlk = sha256 acc by
      rw [hstream, ite_eq_left hr56]] at hm4
    let Rbe := Eq (finBlk.At (ctx + 32)) ⋆ array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ R
    refine stepCall (fun () m5 =>
        (Eq ((sha256 acc).toBEBytes.At out) ⋆ array (t := i32) ctx (sha256 acc).toWords ⋆ Rbe) m5)
      (hStoreBe _ _ _ X ⟨sha256 acc, Rbe, by dsimp [Rbe, vals]; exact sep_ac hm4, fun _ h => h⟩)
      fun () m5 hm5 => ?_
    t_wp_unfold; dsimp only [Rbe] at hm5
    exact hQ m5 (sep_ac (collapse_ctx160 (State.toWords_length _) hfinLen
      (sep_ac hm5 : (array (t := i32) ctx (sha256 acc).toWords ⋆ Eq (finBlk.At (ctx + 32)) ⋆
        region (ctx + 96) 64 ⋆ (Eq ((sha256 acc).toBEBytes.At out) ⋆
          array (t := i32) kptr KList ⋆ R)) m5)))
  · rw [decide_eq_false hr56]; refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    rw [show (63 : BitVec 64) = BitVec.ofNat 64 63 from rfl,
        show acc.length % 64 = r from rfl, bv64_sub_nat 63 r (by omega) (by decide)]
    have hz2Bv : (BitVec.ofNat 64 (63 - r)).toNat = 63 - r :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let Rz2 := Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆ Eq (tail.At (ctx + 32)) ⋆
      region out 32 ⋆ array (t := i32) ctx (sha256Chain acc).toWords ⋆
      region (ctx + 96) 64 ⋆ array (t := i32) kptr KList ⋆ R
    refine stepMemzero_wp hZero hz2Bv (R := Rz2) (by dsimp only [Rz2]; exact sep_ac hm1)
      fun m2 hm2 => ?_
    let blk1 := tail ++ [0x80] ++ List.replicate (63 - r) 0
    have hblk1Len : blk1.length = 64 := by simp [blk1, htailLen]; omega
    have hEqBlk1 : Eq (blk1.At (ctx + 32)) =
        (Eq (tail.At (ctx + 32)) ⋆ Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆
          Eq ((List.replicate (63 - r) 0).At (ctx + 32 + BitVec.ofNat 64 r + 1))) := by
      dsimp only [blk1]; rw [eq_append_At (ctx + 32) (tail ++ [0x80]) (List.replicate (63 - r) 0)
            (by rw [hr1L]; simp; omega), hr1L,
          show ctx + 32 + BitVec.ofNat 64 (r + 1) = ctx + 32 + BitVec.ofNat 64 r + 1 by
            rw [← bv_add_ofNat_add]; rfl,
          eq_append_At (ctx + 32) tail [0x80] (by simp [htailLen]; omega), htailLen]
    have hmComp1 : (array (t := i32) ctx (sha256Chain acc).toWords ⋆ Eq (blk1.At (ctx + 32)) ⋆
        array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ (region out 32 ⋆ R)) m2 := by
      dsimp only [Rz2] at hm2; have hm2' : (array (t := i32) ctx (sha256Chain acc).toWords ⋆
          (Eq (tail.At (ctx + 32)) ⋆ Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆
            Eq ((List.replicate (63 - r) 0).At (ctx + 32 + BitVec.ofNat 64 r + 1))) ⋆
          array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ (region out 32 ⋆ R)) m2 := sep_ac hm2
      rwa [← hEqBlk1] at hm2'
    refine stepCompW_wp hCompW hblk1Len hmComp1 fun m3 hm3 => ?_
    let st1 := compressBytes (sha256Chain acc) blk1
    have hmReg64 := sep_bytes_to_region hblk1Len (sep_ac hm3 :
      (Eq (blk1.At (ctx + 32)) ⋆ (array (t := i32) ctx st1.toWords ⋆
        array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ region out 32 ⋆ R)) m3)
    have hreg56 : region (ctx + 32) 64 = (region (ctx + 32) 56 ⋆ region (ctx + 32 + 56) 8) :=
      (region_merge_eq (a := ctx + 32) (n1 := 56) (n2 := 8) (n := 64) rfl (by decide)).symm
    rw [hreg56] at hmReg64
    let Rz56 := region (ctx + 32 + 56) 8 ⋆ array (t := i32) ctx st1.toWords ⋆
      array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ region out 32 ⋆ R
    refine stepMemzero_wp hZero (n := 56) rfl (R := Rz56)
      (by dsimp only [Rz56]; exact sep_ac hmReg64) fun m4 hm4 => ?_
    t_wp_unfold; dsimp only [Rz56] at hm4
    obtain ⟨hokLen2, hm5⟩ := store_region_u64_bytes bitBe (sep_ac hm4 :
      (region (ctx + 32 + 56) 8 ⋆ (Eq ((List.replicate 56 0).At (ctx + 32)) ⋆
        array (t := i32) ctx st1.toWords ⋆ array (t := i32) kptr KList ⋆
        region (ctx + 96) 64 ⋆ region out 32 ⋆ R)) m4)
    rw [hbitBytes] at hm5; refine ⟨hokLen2, ?_⟩; let blk2 := List.replicate 56 0 ++ lenBytes
    have hblk2Len : blk2.length = 64 := by simp [blk2, lenBytes, u64ToBEBytes_length]
    have hEqBlk2 : Eq (blk2.At (ctx + 32)) =
        (Eq ((List.replicate 56 0).At (ctx + 32)) ⋆ Eq (lenBytes.At (ctx + 32 + 56))) := by
      dsimp only [blk2]; rw [eq_append_At (ctx + 32) (List.replicate 56 0) lenBytes
            (by simp [lenBytes, u64ToBEBytes_length]), List.length_replicate]; rfl
    have hmComp2 : (array (t := i32) ctx st1.toWords ⋆ Eq (blk2.At (ctx + 32)) ⋆
        array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ (region out 32 ⋆ R))
        (storeMem m4 i64 (ctx + 32 + 56) bitBe) := by
      have hm5' : (array (t := i32) ctx st1.toWords ⋆
          (Eq ((List.replicate 56 0).At (ctx + 32)) ⋆ Eq (lenBytes.At (ctx + 32 + 56))) ⋆
          array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ (region out 32 ⋆ R))
          (storeMem m4 i64 (ctx + 32 + 56) bitBe) := sep_ac hm5
      rwa [← hEqBlk2] at hm5'
    refine stepCompW_wp hCompW hblk2Len hmComp2 fun m6 hm6 => ?_
    rw [show compressBytes st1 blk2 = sha256 acc by rw [hstream, ite_eq_right hr56]] at hm6
    let Rbe2 := Eq (blk2.At (ctx + 32)) ⋆ array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ R
    refine stepCall (fun () m7 =>
        (Eq ((sha256 acc).toBEBytes.At out) ⋆ array (t := i32) ctx (sha256 acc).toWords ⋆ Rbe2) m7)
      (hStoreBe _ _ _ X ⟨sha256 acc, Rbe2, by dsimp [Rbe2, vals]; exact sep_ac hm6, fun _ h => h⟩)
      fun () m7 hm7 => ?_
    t_wp_unfold; dsimp only [Rbe2] at hm7
    exact hQ m7 (sep_ac (collapse_ctx160 (State.toWords_length _) hblk2Len
      (sep_ac hm7 : (array (t := i32) ctx (sha256 acc).toWords ⋆ Eq (blk2.At (ctx + 32)) ⋆
        region (ctx + 96) 64 ⋆ (Eq ((sha256 acc).toBEBytes.At out) ⋆
          array (t := i32) kptr KList ⋆ R)) m7)))
public theorem stepInitCtx_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hInitIv : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X)
    {ctx : BitVec 64} (R : Mem 64 → Prop) {k : Tup Val [] → Expr Val Cont rs}
    (hm : (region ctx 160 ⋆ R) m)
    (hk : ∀ m', (Sha256CtxMem [] ctx ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha256_init_iv" (as := [i64]) (bs := []) (.var ctx, ()) k) m := by
  have hsp : region ctx 160 = (region ctx 32 ⋆ region (ctx + 32) 64 ⋆ region (ctx + 96) 64) := by
    rw [show (160 : Nat) = 32 + (64 + 64) from rfl, region_split (by decide),
      region_split (by decide), bv_add_ofNat_add]
    funext m0; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩
  rw [hsp] at hm; let Riv := region (ctx + 32) 64 ⋆ region (ctx + 96) 64 ⋆ R
  refine stepCall (fun () m1 => (array (t := i32) ctx H0.toWords ⋆ Riv) m1)
    (hInitIv _ m _ X ⟨Riv, by dsimp only [Riv]; exact sep_ac hm, fun _ h => h⟩)
    fun () m1 hm1 => hk m1 ?_
  rw [sha256CtxMem_nil]; dsimp only [Riv] at hm1; exact sep_ac hm1
public theorem stepUpdate_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hUpd : ∀ xs m Q X, sha256CtxUpdateSpec xs m Q X →
      Γ "sha256_ctx_update" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    {ctx data kptr : BitVec 64} {totArg lenArg : Arg Val i64}
    (acc sbs : List UInt8) (n : Nat) (R : Mem 64 → Prop) {k : Tup Val [i64] → Expr Val Cont rs}
    (htot : totArg.val.toNat = acc.length) (hlen : lenArg.val.toNat = n)
    (hle : n ≤ sbs.length) (hfit : sbs.length ≤ 2 ^ 64) (hbnd : acc.length + n < 2 ^ 61)
    (hm : (Sha256CtxMem acc ctx ⋆ Eq (sbs.At data) ⋆ array (t := i32) kptr KList ⋆ R) m)
    (hk : ∀ m', (Sha256CtxMem (acc ++ sbs.take n) ctx ⋆ Eq (sbs.At data) ⋆
      array (t := i32) kptr KList ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 (acc.length + n), ())) m') :
    wp Γ Q X (.call "sha256_ctx_update" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (.var ctx, totArg, .var data, lenArg, .var kptr, ()) k) m :=
  stepCall (fun (tot, ()) m' => tot = BitVec.ofNat 64 (acc.length + n) ∧
      (Sha256CtxMem (acc ++ sbs.take n) ctx ⋆ Eq (sbs.At data) ⋆
        array (t := i32) kptr KList ⋆ R) m')
    (hUpd _ m _ X ⟨acc, sbs, R, htot, hlen ▸ hle, hfit, hlen ▸ hbnd, hm,
      fun m' hm' => by rw [hlen] at hm' ⊢; exact ⟨rfl, hm'⟩⟩)
    fun ⟨tot, ⟨⟩⟩ m' ⟨htot', hm'⟩ => htot' ▸ hk m' hm'
public theorem stepFinal_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hFin : ∀ xs m Q X, sha256CtxFinalSpec xs m Q X →
      Γ "sha256_ctx_final" [i64, i64, i64, i64] [] xs m Q X)
    {out ctx kptr : BitVec 64} {totArg : Arg Val i64}
    (acc : List UInt8) (R : Mem 64 → Prop) {k : Tup Val [] → Expr Val Cont rs}
    (htot : totArg.val.toNat = acc.length) (hbnd : acc.length < 2 ^ 61)
    (hm : (region out 32 ⋆ Sha256CtxMem acc ctx ⋆ array (t := i32) kptr KList ⋆ R) m)
    (hk : ∀ m', (Eq ((sha256Digest acc).At out) ⋆ region ctx 160 ⋆
      array (t := i32) kptr KList ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha256_ctx_final" (as := [i64, i64, i64, i64]) (bs := [])
      (.var out, .var ctx, totArg, .var kptr, ()) k) m :=
  stepCall (fun () m' => (Eq ((sha256Digest acc).At out) ⋆ region ctx 160 ⋆
      array (t := i32) kptr KList ⋆ R) m')
    (hFin _ m _ X ⟨acc, R, htot, hbnd, hm, fun _ h => h⟩) (fun () => hk)
@[expose] public def sha256HashKSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (out, msg, mlen, kptr, ctx, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop), mlen.toNat = bs.length ∧ bs.length < 2 ^ 61 ∧
      (region out 32 ⋆ Eq (bs.At msg) ⋆ array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R) m ∧
      ∀ m', (Eq ((sha256Digest bs).At out) ⋆ Eq (bs.At msg) ⋆
        array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R) m' → Q () m'
public theorem sha256HashK_wp (Γ : Env)
    (hInitIv : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X)
    (hUpdate : ∀ xs m Q X, sha256CtxUpdateSpec xs m Q X →
      Γ "sha256_ctx_update" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hFinal : ∀ xs m Q X, sha256CtxFinalSpec xs m Q X →
      Γ "sha256_ctx_final" [i64, i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, sha256HashKSpec xs m Q X → Func.wp Γ sha256HashKBody xs m Q X := by
  rintro ⟨(out : BitVec 64), (msg : BitVec 64), (mlen : BitVec 64),
    (kptr : BitVec 64), (ctx : BitVec 64), ⟨⟩⟩ m Q X ⟨bs, R, hmlen, hbsLt, hm, hQ⟩
  dsimp only [Func.wp, sha256HashKBody]
  refine stepInitCtx_wp hInitIv (Eq (bs.At msg) ⋆ array (t := i32) kptr KList ⋆ region out 32 ⋆ R)
    (sep_ac hm) fun m1 hm1 => ?_
  refine stepUpdate_wp hUpdate [] bs bs.length (region out 32 ⋆ R) rfl
    (by dsimp [Arg.val]; exact hmlen) (Nat.le_refl _) (by omega) (by simpa using hbsLt)
    (sep_ac hm1) fun m2 hm2 => ?_
  rw [List.nil_append, List.take_of_length_le (Nat.le_refl _)] at hm2
  refine stepFinal_wp hFinal bs (Eq (bs.At msg) ⋆ R)
    (by dsimp [Arg.val]; rw [Nat.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    hbsLt (sep_ac hm2) fun m3 hm3 => ?_
  t_wp_unfold; exact hQ m3 (sep_ac hm3)
@[expose] public def sha256HashSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, work, ()) m Q _ =>
    if mlen.toNat < maxMsgBytes then
      ∃ (bs : List UInt8) (R : Mem 64 → Prop), mlen.toNat = bs.length ∧
        (region out 32 ⋆ Eq (bs.At msg) ⋆ region work sha256WorkBytes ⋆ R) m ∧
        ∀ m', (Eq ((sha256Digest bs).At out) ⋆ Eq (bs.At msg) ⋆
          Eq ((List.replicate sha256WorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
public theorem sha256Hash_wp (Γ : Env)
    (hInitK : ∀ xs m Q X, sha256InitKSpec xs m Q X → Γ "sha256_init_k" [i64] [] xs m Q X)
    (hHashK : ∀ xs m Q X, sha256HashKSpec xs m Q X →
      Γ "sha256_hash_k" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, sha256HashSpec xs m Q X → Func.wp Γ sha256HashBody xs m Q X := by
  rintro ⟨(out : BitVec 64), (msg : BitVec 64), (mlen : BitVec 64), (work : BitVec 64), ⟨⟩⟩
    m Q X hspec
  dsimp only [Func.wp, sha256HashBody]; t_wp_unfold; dsimp only [sha256HashSpec] at hspec
  by_cases hok : mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec; rcases hspec with ⟨bs, R, hmlen, hm, hQ⟩
    rw [show (BitVec.ofNat 64 maxMsgBytes).ule mlen = false by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]; omega]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    have hwkSplit : region work sha256WorkBytes = (region work 256 ⋆ region (work + 256) 160) :=
      (region_merge_eq (a := work) (n1 := 256) (n2 := 160) (n := sha256WorkBytes)
        rfl (by decide)).symm
    rw [hwkSplit] at hm; let Rk := region (work + 256) 160 ⋆ region out 32 ⋆ Eq (bs.At msg) ⋆ R
    refine stepCall (fun () m1 => (array (t := i32) work KList ⋆ Rk) m1)
      (hInitK _ m _ X ⟨Rk, by dsimp only [Rk]; exact sep_ac hm, fun _ h => h⟩) fun () m1 hm1 => ?_
    t_wp_unfold
    refine stepCall (fun () m2 => (Eq ((sha256Digest bs).At out) ⋆ Eq (bs.At msg) ⋆
        array (t := i32) work KList ⋆ region (work + 256) 160 ⋆ R) m2)
      (hHashK _ m1 _ X ⟨bs, R, hmlen,
        Nat.lt_trans (hmlen ▸ hok) (by decide : maxMsgBytes < 2 ^ 61),
        by dsimp only [Rk] at hm1; exact sep_ac hm1, fun _ h => h⟩) fun () m2 hm2 => ?_
    have hmRegK := sep_array_to_region (t := i32) (n := 256) (by rw [KList_length]; rfl)
      (by decide) (sep_ac hm2 : (array (t := i32) work KList ⋆
        (region (work + 256) 160 ⋆ Eq ((sha256Digest bs).At out) ⋆ Eq (bs.At msg) ⋆ R)) m2)
    refine stepMemzero_wp hZero (n := sha256WorkBytes) rfl
      (R := Eq ((sha256Digest bs).At out) ⋆ Eq (bs.At msg) ⋆ R)
      (by rw [hwkSplit]; exact sep_ac hmRegK) fun m3 hm3 => ?_
    t_wp_unfold; exact hQ m3 (sep_ac hm3)
  · rw [ite_eq_right hok] at hspec
    rw [show (BitVec.ofNat 64 maxMsgBytes).ule mlen = true by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]; omega]
    exact ⟨fun _ => hspec, fun hf => Bool.noConfusion hf⟩
@[expose] public def hmacNormKeySpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (kblk, key, klen, kptr, ctx, ()) m Q _ =>
    ∃ (kbs : List UInt8) (R : Mem 64 → Prop), klen.toNat = kbs.length ∧ kbs.length < 2 ^ 61 ∧
      (region kblk 64 ⋆ Eq (kbs.At key) ⋆ array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R) m ∧
      ∀ m', (Eq ((hmacNormalizeKey kbs).At kblk) ⋆ Eq (kbs.At key) ⋆
        array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R) m' → Q () m'
public theorem hmacNormKey_wp (Γ : Env)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X)
    (hCopy : ∀ xs m Q X, hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    (hHashK : ∀ xs m Q X, sha256HashKSpec xs m Q X →
      Γ "sha256_hash_k" [i64, i64, i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, hmacNormKeySpec xs m Q X → Func.wp Γ hmacNormKeyBody xs m Q X := by
  rintro ⟨(kblk : BitVec 64), (key : BitVec 64), (klen : BitVec 64),
    (kptr : BitVec 64), (ctx : BitVec 64), ⟨⟩⟩ m Q X ⟨kbs, R, hklen, hkLt, hm, hQ⟩
  dsimp only [Func.wp, hmacNormKeyBody]
  let Rz := Eq (kbs.At key) ⋆ array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R
  refine stepMemzero_wp hZero (n := 64) rfl (R := Rz)
    (by dsimp only [Rz]; exact sep_ac hm) fun m1 hm1 => ?_
  t_wp_unfold
  by_cases hlong : 64 < kbs.length
  · rw [show (64 : BitVec 64).ult klen = true by simp [BitVec.ult, hklen]; omega]
    refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    have hEq64 : Eq ((List.replicate 64 (0 : UInt8)).At kblk) =
        (Eq ((List.replicate 32 (0 : UInt8)).At kblk) ⋆
          Eq ((List.replicate 32 (0 : UInt8)).At (kblk + 32))) := by
      conv => lhs; rw [show List.replicate 64 (0 : UInt8) =
        List.replicate 32 0 ++ List.replicate 32 0 from rfl]
      rw [eq_append_At kblk (List.replicate 32 0) (List.replicate 32 0) (by decide),
          List.length_replicate]; rfl
    rw [hEq64] at hm1
    have hmR32 := sep_bytes_to_region (n := 32) List.length_replicate (sep_ac hm1 :
      (Eq ((List.replicate 32 0).At kblk) ⋆ (Eq ((List.replicate 32 0).At (kblk + 32)) ⋆ Rz)) m1)
    let Rhi := Eq ((List.replicate 32 (0 : UInt8)).At (kblk + 32)) ⋆ R
    refine stepCall (fun () m2 => (Eq ((sha256Digest kbs).At kblk) ⋆ Eq (kbs.At key) ⋆
        array (t := i32) kptr KList ⋆ region ctx 160 ⋆ Rhi) m2)
      (hHashK _ m1 _ X ⟨kbs, Rhi, hklen, hkLt,
        by dsimp only [Rz, Rhi] at hmR32 ⊢; exact sep_ac hmR32, fun _ h => h⟩) fun () m2 hm2 => ?_
    t_wp_unfold; have hEqNorm : Eq ((hmacNormalizeKey kbs).At kblk) =
        (Eq ((sha256Digest kbs).At kblk) ⋆ Eq ((List.replicate 32 0).At (kblk + 32))) := by
      rw [show hmacNormalizeKey kbs = sha256Digest kbs ++ List.replicate 32 0 by
            simp [hmacNormalizeKey, hlong, sha256Digest_length],
          eq_append_At kblk (sha256Digest kbs) (List.replicate 32 0)
            (by simp [sha256Digest_length]), sha256Digest_length]; rfl
    have hm2' : ((Eq ((sha256Digest kbs).At kblk) ⋆ Eq ((List.replicate 32 0).At (kblk + 32))) ⋆
        Eq (kbs.At key) ⋆ array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R) m2 := by
      dsimp only [Rhi] at hm2; exact sep_ac hm2
    rw [← hEqNorm] at hm2'; exact hQ m2 (sep_ac hm2')
  · rw [show (64 : BitVec 64).ult klen = false by simp [BitVec.ult, hklen]; omega]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    have hEqSplit : Eq ((List.replicate 64 (0 : UInt8)).At kblk) =
        (Eq ((List.replicate kbs.length (0 : UInt8)).At kblk) ⋆
          Eq ((List.replicate (64 - kbs.length) (0 : UInt8)).At
            (kblk + BitVec.ofNat 64 kbs.length))) := by
      conv => lhs; rw [show List.replicate 64 (0 : UInt8) =
        List.replicate kbs.length 0 ++ List.replicate (64 - kbs.length) 0 by
        rw [← rep_add_u8]; congr 1; omega]
      rw [eq_append_At kblk _ _ (by simp; omega), List.length_replicate]
    rw [hEqSplit] at hm1
    have hmRk := sep_bytes_to_region (n := kbs.length) List.length_replicate (sep_ac hm1 :
      (Eq ((List.replicate kbs.length 0).At kblk) ⋆
        (Eq ((List.replicate (64 - kbs.length) 0).At (kblk + BitVec.ofNat 64 kbs.length)) ⋆ Rz)) m1)
    let Rpad := Eq ((List.replicate (64 - kbs.length) 0).At
      (kblk + BitVec.ofNat 64 kbs.length)) ⋆ array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R
    refine stepCopy_wp hCopy hklen (Nat.le_refl _) (by omega)
      (R := Rpad) (by dsimp only [Rz, Rpad] at hmRk ⊢; exact sep_ac hmRk) fun m2 hm2 => ?_
    t_wp_unfold; rw [List.take_of_length_le (Nat.le_refl _)] at hm2
    have hEqNorm : Eq ((hmacNormalizeKey kbs).At kblk) = (Eq (kbs.At kblk) ⋆
          Eq ((List.replicate (64 - kbs.length) 0).At (kblk + BitVec.ofNat 64 kbs.length))) := by
      rw [show hmacNormalizeKey kbs = kbs ++ List.replicate (64 - kbs.length) 0 by
            simp [hmacNormalizeKey, hlong], eq_append_At kblk kbs _ (by simp; omega)]
    have hm2' : ((Eq (kbs.At kblk) ⋆
        Eq ((List.replicate (64 - kbs.length) 0).At (kblk + BitVec.ofNat 64 kbs.length))) ⋆
        Eq (kbs.At key) ⋆ array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R) m2 := by
      dsimp only [Rpad] at hm2; exact sep_ac hm2
    rw [← hEqNorm] at hm2'; exact hQ m2 (sep_ac hm2')
@[expose] public def hmacOuterHashSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (out, opad, idig, kptr, ctx, ()) m Q _ =>
    ∃ (opadBs idigBs : List UInt8) (R : Mem 64 → Prop), opadBs.length = 64 ∧ idigBs.length = 32 ∧
      (region out 32 ⋆ Eq (opadBs.At opad) ⋆ Eq (idigBs.At idig) ⋆
        array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R) m ∧
      ∀ m', (Eq ((sha256Digest (opadBs ++ idigBs)).At out) ⋆ Eq (opadBs.At opad) ⋆
        Eq (idigBs.At idig) ⋆ array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R) m' → Q () m'
public theorem hmacOuterHash_wp (Γ : Env)
    (hInitIv : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X)
    (hUpdate : ∀ xs m Q X, sha256CtxUpdateSpec xs m Q X →
      Γ "sha256_ctx_update" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hFinal : ∀ xs m Q X, sha256CtxFinalSpec xs m Q X →
      Γ "sha256_ctx_final" [i64, i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, hmacOuterHashSpec xs m Q X → Func.wp Γ hmacOuterHashBody xs m Q X := by
  rintro ⟨(out : BitVec 64), (opad : BitVec 64), (idig : BitVec 64),
    (kptr : BitVec 64), (ctx : BitVec 64), ⟨⟩⟩ m Q X ⟨opadBs, idigBs, R, hopLen, hidLen, hm, hQ⟩
  dsimp only [Func.wp, hmacOuterHashBody]
  refine stepInitCtx_wp hInitIv
    (Eq (opadBs.At opad) ⋆ Eq (idigBs.At idig) ⋆ array (t := i32) kptr KList ⋆ region out 32 ⋆ R)
    (sep_ac hm) fun m1 hm1 => ?_
  refine stepUpdate_wp hUpdate [] opadBs 64 (Eq (idigBs.At idig) ⋆ region out 32 ⋆ R) rfl rfl
    (by rw [hopLen]; exact Nat.le_refl _) (by rw [hopLen]; decide) (by decide)
    (sep_ac hm1) fun m2 hm2 => ?_
  rw [List.nil_append, List.take_of_length_le (by rw [hopLen]; exact Nat.le_refl _)] at hm2
  refine stepUpdate_wp hUpdate opadBs idigBs 32 (Eq (opadBs.At opad) ⋆ region out 32 ⋆ R)
    (by dsimp [Arg.val]; rw [hopLen]) rfl (by rw [hidLen]; exact Nat.le_refl _)
    (by rw [hidLen]; decide) (by rw [hopLen]; decide) (sep_ac hm2) fun m3 hm3 => ?_
  rw [List.take_of_length_le (by rw [hidLen]; exact Nat.le_refl _)] at hm3
  refine stepFinal_wp hFinal (opadBs ++ idigBs) (Eq (opadBs.At opad) ⋆ Eq (idigBs.At idig) ⋆ R)
    (by dsimp [Arg.val]; rw [List.length_append, hopLen, hidLen]; rfl)
    (by rw [List.length_append, hopLen, hidLen]; decide) (sep_ac hm3) fun m4 hm4 => ?_
  t_wp_unfold; exact hQ m4 (sep_ac hm4)
private theorem split_work576 (work : BitVec 64) :
    region work hmacWorkBytes = (region work 256 ⋆ region (work + 256) 160 ⋆
      region (work + 416) 64 ⋆ region (work + 480) 64 ⋆ region (work + 544) 32) := by
  rw [show hmacWorkBytes = 256 + (160 + (64 + (64 + 32))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add]
  simp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩
private theorem collapse_work576 {w : BitVec 64} {k0 op idg : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hk : k0.length = 64) (ho : op.length = 64) (hi : idg.length = 32)
    (hm : ((array (t := i32) w KList ⋆ region (w + 256) 160 ⋆ Eq (k0.At (w + 416)) ⋆
      Eq (op.At (w + 480)) ⋆ Eq (idg.At (w + 544))) ⋆ R) m) :
    (region w hmacWorkBytes ⋆ R) m := by
  refine sep_mono (fun f hf => ?_) hm; rw [split_work576 w]
  have c1 := sep_array_to_region (t := i32) (n := 256) (by rw [KList_length]; rfl) (by decide)
    (sep_ac hf : (array (t := i32) w KList ⋆ (region (w + 256) 160 ⋆ Eq (k0.At (w + 416)) ⋆
      Eq (op.At (w + 480)) ⋆ Eq (idg.At (w + 544)))) f)
  have c2 := sep_bytes_to_region hk (sep_ac c1 : (Eq (k0.At (w + 416)) ⋆
    (region w 256 ⋆ region (w + 256) 160 ⋆ Eq (op.At (w + 480)) ⋆ Eq (idg.At (w + 544)))) f)
  have c3 := sep_bytes_to_region ho (sep_ac c2 : (Eq (op.At (w + 480)) ⋆
    (region w 256 ⋆ region (w + 256) 160 ⋆ region (w + 416) 64 ⋆ Eq (idg.At (w + 544)))) f)
  have c4 := sep_bytes_to_region hi (sep_ac c3 : (Eq (idg.At (w + 544)) ⋆
    (region w 256 ⋆ region (w + 256) 160 ⋆ region (w + 416) 64 ⋆ region (w + 480) 64)) f)
  exact sep_ac c4
@[expose] public def hmacSha256Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ (kbs mbs : List UInt8) (R : Mem 64 → Prop),
        klen.toNat = kbs.length ∧ mlen.toNat = mbs.length ∧
        (region out 32 ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ region work hmacWorkBytes ⋆ R) m ∧
        ∀ m', (Eq ((hmacSha256 kbs mbs).At out) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
public theorem hmacSha256_wp (Γ : Env)
    (hInitK : ∀ xs m Q X, sha256InitKSpec xs m Q X → Γ "sha256_init_k" [i64] [] xs m Q X)
    (hInitIv : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X)
    (hNormK : ∀ xs m Q X, hmacNormKeySpec xs m Q X →
      Γ "hmac_norm_key" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hXor : ∀ xs m Q X, hmacXorPad64Spec xs m Q X →
      Γ "hmac_xor_pad64" [i64, i64, i64] [] xs m Q X)
    (hUpd : ∀ xs m Q X, sha256CtxUpdateSpec xs m Q X →
      Γ "sha256_ctx_update" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hFin : ∀ xs m Q X, sha256CtxFinalSpec xs m Q X →
      Γ "sha256_ctx_final" [i64, i64, i64, i64] [] xs m Q X)
    (hOuter : ∀ xs m Q X, hmacOuterHashSpec xs m Q X →
      Γ "hmac_outer_hash" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, hmacSha256Spec xs m Q X → Func.wp Γ hmacSha256Body xs m Q X := by
  rintro ⟨(out : BitVec 64), (key : BitVec 64), (klen : BitVec 64), (msg : BitVec 64),
    (mlen : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hmacSha256Body]; t_wp_unfold; dsimp only [hmacSha256Spec] at hspec
  by_cases hkok : klen.toNat < maxMsgBytes
  · rw [show (BitVec.ofNat 64 maxMsgBytes).ule klen = false by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]; omega]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    by_cases hmok : mlen.toNat < maxMsgBytes
    · rw [ite_eq_left ⟨hkok, hmok⟩] at hspec; rcases hspec with ⟨kbs, mbs, R, hklen, hmlen, hm, hQ⟩
      rw [show (BitVec.ofNat 64 maxMsgBytes).ule mlen = false by
        simp [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]; omega]
      refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
      rw [split_work576 work] at hm; let k0 := hmacNormalizeKey kbs; let ipadBs := xorPad k0 0x36
      let opadBs := xorPad k0 0x5c; let idigBs := sha256Digest (ipadBs ++ mbs)
      have hk0Len : k0.length = 64 := hmacNormalizeKey_length kbs
      have hipadLen : ipadBs.length = 64 := by simp [ipadBs, xorPad_length, hk0Len]
      have hopadLen : opadBs.length = 64 := by simp [opadBs, xorPad_length, hk0Len]
      have hidigLen : idigBs.length = 32 := sha256Digest_length _
      have hmBound : mbs.length < 2 ^ 60 := hmlen ▸ hmok
      have hkBound : kbs.length < 2 ^ 60 := hklen ▸ hkok
      let Rk := region (work + 256) 160 ⋆ region (work + 416) 64 ⋆ region (work + 480) 64 ⋆
        region (work + 544) 32 ⋆ region out 32 ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ R
      refine stepCall (fun () m1 => (array (t := i32) work KList ⋆ Rk) m1)
        (hInitK _ m _ X ⟨Rk, by dsimp only [Rk, Arg.val]; exact sep_ac hm, fun _ h => h⟩)
        fun () m1 hm1 => ?_
      t_wp_unfold; dsimp only [Rk] at hm1
      let Rn := region (work + 480) 64 ⋆ region (work + 544) 32 ⋆ region out 32 ⋆
        Eq (mbs.At msg) ⋆ R
      refine stepCall (fun () m2 => (Eq (k0.At (work + 416)) ⋆ Eq (kbs.At key) ⋆
          array (t := i32) work KList ⋆ region (work + 256) 160 ⋆ Rn) m2)
        (hNormK _ m1 _ X ⟨kbs, Rn, hklen, Nat.lt_trans hkBound (by decide : 2 ^ 60 < 2 ^ 61),
          by dsimp only [Rn, Arg.val]; exact sep_ac hm1, fun _ h => h⟩) fun () m2 hm2 => ?_
      dsimp only [Rn] at hm2
      let Rx1 := array (t := i32) work KList ⋆ region (work + 256) 160 ⋆ region (work + 544) 32 ⋆
        region out 32 ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ R
      refine stepCall (fun () m3 =>
          (Eq (ipadBs.At (work + 480)) ⋆ Eq (k0.At (work + 416)) ⋆ Rx1) m3)
        (hXor _ m2 _ X ⟨k0, 0x36, Rx1, ipadWord64_eq_rep, hk0Len,
          by dsimp only [Rx1, Arg.val]; exact sep_ac hm2, fun _ h => h⟩) fun () m3 hm3 => ?_
      dsimp only [Rx1] at hm3
      let Rbase := Eq (k0.At (work + 416)) ⋆ region (work + 544) 32 ⋆ region out 32 ⋆
        Eq (kbs.At key) ⋆ R
      refine stepInitCtx_wp hInitIv
        (Eq (ipadBs.At (work + 480)) ⋆ Eq (mbs.At msg) ⋆ array (t := i32) work KList ⋆ Rbase)
        (by dsimp only [Rbase]; exact sep_ac hm3) fun m4 hm4 => ?_
      refine stepUpdate_wp hUpd [] ipadBs 64 (Eq (mbs.At msg) ⋆ Rbase) rfl rfl
        (by rw [hipadLen]; exact Nat.le_refl _) (by rw [hipadLen]; decide) (by decide)
        (sep_ac hm4) fun m5 hm5 => ?_
      rw [List.nil_append, List.take_of_length_le (by rw [hipadLen]; exact Nat.le_refl _)] at hm5
      refine stepUpdate_wp hUpd ipadBs mbs mbs.length (Eq (ipadBs.At (work + 480)) ⋆ Rbase)
        (by dsimp [Arg.val]; rw [hipadLen]) (by dsimp [Arg.val]; exact hmlen)
        (Nat.le_refl _) (by omega) (by rw [hipadLen]; omega) (sep_ac hm5) fun m6 hm6 => ?_
      rw [List.take_of_length_le (Nat.le_refl _)] at hm6
      let Rf := Eq (ipadBs.At (work + 480)) ⋆ Eq (mbs.At msg) ⋆ Eq (k0.At (work + 416)) ⋆
        region out 32 ⋆ Eq (kbs.At key) ⋆ R
      refine stepFinal_wp hFin (ipadBs ++ mbs) Rf
        (by dsimp [Arg.val]; rw [List.length_append, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by rw [hipadLen]; omega)])
        (by rw [List.length_append, hipadLen]; omega)
        (by dsimp only [Rbase, Rf] at hm6 ⊢; exact sep_ac hm6) fun m7 hm7 => ?_
      dsimp only [Rf] at hm7
      have hm7R := sep_bytes_to_region hipadLen (sep_ac hm7 : (Eq (ipadBs.At (work + 480)) ⋆
        (Eq (idigBs.At (work + 544)) ⋆ region (work + 256) 160 ⋆ array (t := i32) work KList ⋆
          Eq (k0.At (work + 416)) ⋆ region out 32 ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ R)) m7)
      let Rx2 := Eq (idigBs.At (work + 544)) ⋆ region (work + 256) 160 ⋆
        array (t := i32) work KList ⋆ region out 32 ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ R
      refine stepCall (fun () m8 =>
          (Eq (opadBs.At (work + 480)) ⋆ Eq (k0.At (work + 416)) ⋆ Rx2) m8)
        (hXor _ m7 _ X ⟨k0, 0x5c, Rx2, opadWord64_eq_rep, hk0Len,
          by dsimp only [Rx2, Arg.val]; exact sep_ac hm7R, fun _ h => h⟩) fun () m8 hm8 => ?_
      dsimp only [Rx2] at hm8
      let Ro := Eq (k0.At (work + 416)) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ R
      refine stepCall (fun () m9 =>
          (Eq ((hmacSha256 kbs mbs).At out) ⋆ Eq (opadBs.At (work + 480)) ⋆
            Eq (idigBs.At (work + 544)) ⋆ array (t := i32) work KList ⋆
            region (work + 256) 160 ⋆ Ro) m9)
        (hOuter _ m8 _ X ⟨opadBs, idigBs, Ro, hopadLen, hidigLen,
          by dsimp only [Ro, Arg.val]; exact sep_ac hm8, fun _ h => h⟩) fun () m9 hm9 => ?_
      dsimp only [Ro] at hm9
      refine stepMemzero_wp hZero (n := hmacWorkBytes) rfl
        (collapse_work576 (R := Eq ((hmacSha256 kbs mbs).At out) ⋆ Eq (kbs.At key) ⋆
          Eq (mbs.At msg) ⋆ R) hk0Len hopadLen hidigLen (sep_ac hm9)) fun m10 hm10 => ?_
      t_wp_unfold; exact hQ m10 (sep_ac hm10)
    · rw [ite_eq_right (fun h => hmok h.2)] at hspec
      rw [show (BitVec.ofNat 64 maxMsgBytes).ule mlen = true by
        simp [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]; omega]
      exact ⟨fun _ => hspec, fun hf => Bool.noConfusion hf⟩
  · rw [ite_eq_right (fun h => hkok h.1)] at hspec
    rw [show (BitVec.ofNat 64 maxMsgBytes).ule klen = true by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]; omega]
    exact ⟨fun _ => hspec, fun hf => Bool.noConfusion hf⟩
@[expose] public def hmacSha256VerifySpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (tag, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ (tbs kbs mbs : List UInt8) (R : Mem 64 → Prop),
        tbs.length = 32 ∧ klen.toNat = kbs.length ∧ mlen.toNat = mbs.length ∧
        (Eq (tbs.At tag) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆
          region work hmacVerifyWorkBytes ⋆ R) m ∧
        ∀ m', (Eq (tbs.At tag) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆
          Eq ((List.replicate hmacVerifyWorkBytes 0).At work) ⋆ R) m' →
          Q (if hmacSha256Verify tbs kbs mbs then 1#64 else 0#64, ()) m'
    else Q (0#64, ()) m
public theorem hmacSha256Verify_wp (Γ : Env) (hHmac : ∀ xs m Q X, hmacSha256Spec xs m Q X →
      Γ "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hCtEq : ∀ xs m Q X, ctEq32Spec xs m Q X → Γ "ct_eq32" [i64, i64] [i64] xs m Q X)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, hmacSha256VerifySpec xs m Q X → Func.wp Γ hmacSha256VerifyBody xs m Q X := by
  rintro ⟨(tag : BitVec 64), (key : BitVec 64), (klen : BitVec 64), (msg : BitVec 64),
    (mlen : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hmacSha256VerifyBody]; t_wp_unfold
  dsimp only [hmacSha256VerifySpec] at hspec
  by_cases hok : klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨tbs, kbs, mbs, R, htlen, hklen, hmlen, hm, hQ⟩
    rw [show region work hmacVerifyWorkBytes = (region work 32 ⋆ region (work + 32) hmacWorkBytes)
      from (region_merge_eq (a := work) (n1 := 32) (n2 := hmacWorkBytes)
        (n := hmacVerifyWorkBytes) rfl (by decide)).symm] at hm
    refine stepCall (fun (ok, ()) m1 => ok = 1#64 ∧
        (Eq ((hmacSha256 kbs mbs).At work) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At (work + 32)) ⋆ (Eq (tbs.At tag) ⋆ R)) m1)
      (hHmac _ m _ X (by
        dsimp [hmacSha256Spec, vals, Arg.val]; rw [ite_eq_left hok]
        exact ⟨kbs, mbs, Eq (tbs.At tag) ⋆ R, hklen, hmlen, sep_ac hm, fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨ok, ⟨⟩⟩ m1 ⟨hok1, hm1⟩ => ?_
    subst hok1; t_wp_unfold; refine ⟨fun h10 => absurd h10 (by decide), fun _ => ?_⟩
    let Rcmp := Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆
      Eq ((List.replicate hmacWorkBytes 0).At (work + 32)) ⋆ R
    refine stepCall (fun (eqv, ()) m2 =>
        eqv = (if tbs = hmacSha256 kbs mbs then 1#64 else 0#64) ∧ m2 = m1)
      (hCtEq _ m1 _ X ⟨tbs, hmacSha256 kbs mbs, Rcmp, htlen, hmacSha256_length _ _,
        by dsimp only [Rcmp, Arg.val]; exact sep_ac hm1, ⟨rfl, rfl⟩⟩)
      fun ⟨eqv, ⟨⟩⟩ m2 ⟨heqv, hm2Eq⟩ => ?_
    subst m2; have hmZ := sep_bytes_to_region (hmacSha256_length kbs mbs) (sep_ac hm1 :
      (Eq ((hmacSha256 kbs mbs).At work) ⋆ (Eq ((List.replicate hmacWorkBytes 0).At (work + 32)) ⋆
        Eq (tbs.At tag) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ R)) m1)
    refine stepMemzero_wp hZero (n := 32) rfl hmZ fun m3 hm3 => ?_
    t_wp_unfold; have hrep608 : List.replicate hmacVerifyWorkBytes (0 : UInt8) =
        List.replicate 32 0 ++ List.replicate hmacWorkBytes 0 := rep_add_u8 32 hmacWorkBytes 0
    have hEq608 : Eq ((List.replicate hmacVerifyWorkBytes (0 : UInt8)).At work) =
        (Eq ((List.replicate 32 0).At work) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At (work + 32))) := by
      conv => lhs; rw [hrep608]
      rw [eq_append_At work (List.replicate 32 0) (List.replicate hmacWorkBytes 0)
            (by simp only [List.length_replicate, hmacWorkBytes]; decide),
          List.length_replicate]; rfl
    have hm3' : ((Eq ((List.replicate 32 0).At work) ⋆
        Eq ((List.replicate hmacWorkBytes 0).At (work + 32))) ⋆
        Eq (tbs.At tag) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ R) m3 := sep_ac hm3
    rw [← hEq608] at hm3'
    rw [heqv, show (if tbs = hmacSha256 kbs mbs then (1#64 : BitVec 64) else 0#64) =
          if hmacSha256Verify tbs kbs mbs then 1#64 else 0#64 by simp [hmacSha256Verify]]
    exact hQ m3 (sep_ac hm3')
  · rw [ite_eq_right hok] at hspec
    refine stepCall (fun (ok, ()) m1 => ok = 0#64 ∧ m1 = m) (hHmac _ m _ X (by
        dsimp [hmacSha256Spec, vals, Arg.val]; rw [ite_eq_right hok]; exact ⟨rfl, rfl⟩))
      fun ⟨ok, ⟨⟩⟩ m1 ⟨hok0, hm1Eq⟩ => ?_
    subst hok0 hm1Eq; t_wp_unfold; exact ⟨fun _ => hspec, fun hne => absurd rfl hne⟩
@[expose] public def hkdfExtractSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, work, ()) m Q _ =>
    if slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes then
      ∃ (sbs ibs : List UInt8) (R : Mem 64 → Prop),
        slen.toNat = sbs.length ∧ ilen.toNat = ibs.length ∧
        (region prk 32 ⋆ Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ region work hmacWorkBytes ⋆ R) m ∧
        ∀ m', (Eq ((hkdfExtract sbs ibs).At prk) ⋆ Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
public theorem hkdfExtract_wp (Γ : Env) (hHmac : ∀ xs m Q X, hmacSha256Spec xs m Q X →
      Γ "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, hkdfExtractSpec xs m Q X → Func.wp Γ hkdfExtractBody xs m Q X := by
  rintro ⟨(prk : BitVec 64), (salt : BitVec 64), (slen : BitVec 64), (ikm : BitVec 64),
    (ilen : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExtractBody]
  refine stepCall Q (hHmac _ m Q X ?_) (fun ⟨r, ⟨⟩⟩ m' hm' => by t_wp_unfold; exact hm')
  dsimp only [hmacSha256Spec, hkdfExtractSpec, vals, Arg.val] at hspec ⊢
  by_cases hok : slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec ⊢; rcases hspec with ⟨sbs, ibs, R, hslen, hilen, hm, hQ⟩
    exact ⟨sbs, ibs, R, hslen, hilen, hm, fun m' hm' => hQ m' (by rwa [hkdfExtract_eq_hmacSha256])⟩
  · rw [ite_eq_right hok] at hspec ⊢; exact hspec
local syntax "t_ct_unfold" : tactic
local macro_rules | `(tactic| t_ct_unfold) => `(tactic|
  simp only [wpGen_ct_ret, wpGen_ct_let, wpGen_ct_load, wpGen_ct_store, wpGen_ct_jnz,
    wpGen_ct_jump, Op.wp, op1, op2, op3, vals, Arg.val, Blocks.get_here, Blocks.get_there,
    OpCode.isDoitSafe, Ty.hasFloat, Ty.bswapOk, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, OpCode.wp_add, OpCode.wp_sub, OpCode.wp_and, OpCode.wp_or,
    OpCode.wp_xor, OpCode.wp_not, OpCode.wp_shl, OpCode.wp_lshr, OpCode.wp_rotr,
    OpCode.wp_bswap, OpCode.wp_cmp, OpCode.wp_copy, OpCode.wp_select, OpCode.wp_trunc,
    show (8 : Nat) ≤ 64 ↔ True by decide, show (!32 % 8 == 0) = false from rfl,
    show (!64 % 8 == 0) = false from rfl, BitVec.ofNat_eq_ofNat, lift1, lift2, lift3, liftCmp,
    cast_eq, eq_self, true_and, and_true])
public theorem sha256HashK_ct : ∀ xs m tr Q X, sha256HashKCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv sha256HashKBody xs m tr Q X := by
  rintro ⟨out, msg, mlen, kptr, ctx, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha256HashKBody]
  have hspCtx : region ctx 160 = (region ctx 32 ⋆ region (ctx + 32#64) 128) :=
    region_split (a := ctx) (n1 := 32) (n2 := 128) (by decide)
  have hm0 := hm; rw [hspCtx] at hm0
  refine ctCall0 (P := region ctx 32)
    (R := region (ctx + 32#64) 128 ⋆ region out 32 ⋆ region msg mlen.toNat ⋆ region kptr 256 ⋆ R)
    (fun _ _ h => h) (sep_ac hm0) fun m1 hm1 => ?_
  have hm1C : (region ctx 160 ⋆ region msg mlen.toNat ⋆ region kptr 256 ⋆
      (region out 32 ⋆ R)) m1 := by rw [hspCtx]; exact sep_ac hm1
  refine ctCallUpdate (dlen := mlen.toNat) (R := region out 32 ⋆ R)
    (by dsimp only [Arg.val]; exact Nat.le_refl _)
    (Nat.le_of_lt mlen.isLt) (by dsimp only [Arg.val]; exact hm1C) fun m2 hm2 => ?_
  dsimp only [Arg.val] at hm2 ⊢; rw [show ((0 : Val i64) + mlen) = mlen from BitVec.zero_add mlen]
  refine ctCall0 (P := region out 32 ⋆ region ctx 160 ⋆ region kptr 256)
    (R := region msg mlen.toNat ⋆ R) (fun _ _ h => h) (sep_ac hm2) fun m3 hm3 => ?_
  t_ct_unfold
  simpa [sha256HashKLeak, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m3 (sep_ac hm3)
public theorem bv64_ule_maxMsg (x : BitVec 64) :
    (CmpOp.ule.evalBits (BitVec.ofNat 64 maxMsgBytes) x = true ↔ ¬ x.toNat < maxMsgBytes) ∧
    (CmpOp.ule.evalBits (BitVec.ofNat 64 maxMsgBytes) x = false ↔ x.toNat < maxMsgBytes) := by
  have hm : (BitVec.ofNat 64 maxMsgBytes).toNat = maxMsgBytes := by decide
  constructor <;> simp [CmpOp.evalBits, BitVec.ule, hm]
public theorem sha256Hash_ct : ∀ xs m tr Q X, sha256HashCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv sha256HashBody xs m tr Q X := by
  rintro ⟨out, msg, mlen, work, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha256HashBody]; dsimp only [sha256HashCtSpec, ctSpecCond1] at hpre
  t_ct_unfold; have hule := bv64_ule_maxMsg mlen
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · have hnot := hule.1.mp hge; rw [ite_eq_right hnot] at hpre
    simpa [sha256HashLeak, hnot, hge] using hpre
  · have hok := hule.2.mp hlt; rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    rw [hlt]
    have hspW : region work sha256WorkBytes = (region work 256 ⋆ region (work + 256#64) 160) :=
      region_split (a := work) (n1 := 256) (n2 := 160) (by decide)
    have hm0 := hm; rw [hspW] at hm0
    refine ctCall0 (P := region work 256)
      (R := region (work + 256#64) 160 ⋆ region out 32 ⋆ region msg mlen.toNat ⋆ R)
      (fun _ _ h => h)
      (sep_ac hm0) fun m1 hm1 => ?_
    t_ct_unfold
    refine ctCall0 (P := region out 32 ⋆ region msg mlen.toNat ⋆ region work 256 ⋆
        region (work + 256#64) 160) (R := R)
      (fun _ _ h => h)
      (sep_ac hm1) fun m2 hm2 => ?_
    have hm2W : (region work sha256WorkBytes ⋆ (region out 32 ⋆ region msg mlen.toNat ⋆ R)) m2 :=
      by rw [hspW]; exact sep_ac hm2
    refine ctCallMemzero (blen := sha256WorkBytes)
      (R := region out 32 ⋆ region msg mlen.toNat ⋆ R)
      (by decide) (by decide) hm2W fun m3 hm3 => ?_
    t_ct_unfold; dsimp only [Arg.val] at hm3
    simpa [sha256HashLeak, hok, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m3 (sep_ac hm3)
public theorem hmacNormKey_ct : ∀ xs m tr Q X, hmacNormKeyCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hmacNormKeyBody xs m tr Q X := by
  rintro ⟨kblk, key, klen, kptr, ctx, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, hmacNormKeyBody]
  refine ctCallMemzero (blen := 64)
    (R := region key klen.toNat ⋆ region kptr 256 ⋆ region ctx 160 ⋆ R)
    (by decide) (by decide) (by dsimp only [Arg.val]; exact sep_ac hm) fun m1 hm1 => ?_
  t_ct_unfold; dsimp only [Arg.val, CmpOp.evalBits] at hm1 ⊢
  change ((64#64).ult klen = true → _) ∧ ((64#64).ult klen = false → _)
  by_cases hgt : (64#64).ult klen = true
  · rw [hgt]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    have hspK : region kblk 64 = (region kblk 32 ⋆ region (kblk + 32#64) 32) :=
      region_split (a := kblk) (n1 := 32) (n2 := 32) (by decide)
    have hm1K := hm1; rw [hspK] at hm1K
    refine ctCall0 (P := region kblk 32 ⋆ region key klen.toNat ⋆ region kptr 256 ⋆ region ctx 160)
      (R := region (kblk + 32#64) 32 ⋆ R)
      (fun _ _ h => h)
      (sep_ac hm1K) fun m2 hm2 => ?_
    t_ct_unfold
    have hm2M : ((region kblk 32 ⋆ region (kblk + 32#64) 32) ⋆ region key klen.toNat ⋆
        region kptr 256 ⋆ region ctx 160 ⋆ R) m2 := sep_ac hm2
    rw [← hspK] at hm2M
    simpa [hmacNormKeyLeak, hgt, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m2 hm2M
  · have hgtF : (64#64).ult klen = false := Bool.eq_false_iff.mpr hgt
    have hle64 : klen.toNat ≤ 64 := by
      have : ¬ 64 < klen.toNat := by simpa [BitVec.ult] using hgt
      omega
    rw [hgtF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine ctCallCopy (dlen := 64) (slen := klen.toNat)
      (R := region kptr 256 ⋆ region ctx 160 ⋆ R)
      hle64 (Nat.le_refl _) (by decide) (Nat.le_of_lt klen.isLt)
      (by dsimp only [Arg.val]; exact sep_ac hm1) fun m2 hm2 => ?_
    t_ct_unfold; dsimp only [Arg.val] at hm2
    simpa [hmacNormKeyLeak, hgtF, List.append_assoc, BitVec.ofNat_eq_ofNat]
      using hQ m2 (sep_ac hm2)
end LeanQbe.T.Examples.Crypto.HmacHkdf
