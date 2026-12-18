/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Program
public import LeanQbe.T.Examples.Crypto.Sha256.Proofs
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.Crypto.WpKit
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.Crypto.ArithKit
import LeanQbe.T.Logic.BytesWord
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
/-!
# Compositional Separation-Logic `WP.wp` & Mid-Layer CT Proofs (`HmacHkdf.Proofs`)
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true
set_option framecalc.fcall.v2 true
namespace LeanQbe.T.Examples.Crypto.HmacHkdf
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.ArithKit
  (n_sub_lt n_mul8_add_div n_mul8_add_mod n_sub_mul_div)
open scoped LeanQbe.T.FC

/-! ## 0. Pure-Nat Arithmetic Micro-Kit -/

private theorem eq_of_lt_not_succ_lt {a b : Nat} (h1 : a < b) (h2 : ¬ a + 1 < b) : a + 1 = b :=
  Nat.le_antisymm h1 (Nat.not_lt.mp h2)

private theorem lt_of_add_succ_eq {t n m : Nat} (h : t + (n + 1) = m) : t < m :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) (Nat.le_of_eq h)

private theorem add_succ_eq_shift {t n m : Nat} (h : t + (n + 1) = m) : t + 1 + n = m := by
  rw [Nat.add_right_comm, Nat.add_assoc, h]

private theorem mul8_add_lt64 {k j : Nat} (hk : k < 8) (hj : j < 8) : 8 * k + j < 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.lt_succ_iff.mp hk))
    (Nat.lt_succ_iff.mp hj)) (by decide)

private theorem mod16_add_eq_sub {t a b : Nat} (h16 : 16 ≤ t) (hab : a + b = 16) :
    (t + a) % 16 = (t - b) % 16 := by
  have hle : b ≤ t := Nat.le_trans (hab ▸ Nat.le_add_left b a) h16
  rw [← Nat.add_mod_right (t - b) 16, ← hab, Nat.add_comm a b, ← Nat.add_assoc,
    Nat.sub_add_cancel hle]

private theorem mod16_self_sub16 {t : Nat} (h16 : 16 ≤ t) : t % 16 = (t - 16) % 16 := by
  rw [← Nat.add_mod_right (t - 16) 16, Nat.sub_add_cancel h16]

private theorem mod16_ne_of_window {s t : Nat} (h16 : 16 ≤ t)
    (hlo : t + 1 - 16 ≤ s) (hhi : s < t) : s % 16 ≠ t % 16 := by
  intro hmod
  have ht1 : 16 ≤ t + 1 := Nat.le_trans h16 (Nat.le_succ t)
  have ht16 : t + 1 ≤ s + 16 := by
    rw [← Nat.sub_add_cancel ht1]; exact Nat.add_le_add_right hlo 16
  rcases Nat.lt_or_ge (s / 16) (t / 16) with hq | hq
  · have hle : s + 16 ≤ t := by
      have h1 : 16 * (s / 16 + 1) + s % 16 ≤ 16 * (t / 16) + t % 16 := by
        rw [hmod]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 16 hq) _
      rw [Nat.mul_succ, Nat.add_right_comm, Nat.div_add_mod, Nat.div_add_mod] at h1
      exact h1
    exact Nat.not_le.mpr (Nat.lt_of_succ_le ht16) hle
  · have hle : t ≤ s := by
      rw [← Nat.div_add_mod t 16, ← Nat.div_add_mod s 16, hmod]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 16 hq) _
    exact Nat.not_lt.mpr hle hhi

private theorem n_mul64_add64_le {i n m : Nat} (hi : i < n) (h : 64 * n ≤ m) :
    64 * i + 64 ≤ m :=
  Nat.le_trans (Nat.mul_succ 64 i ▸ Nat.mul_le_mul_left 64 (Nat.succ_le_of_lt hi)) h

private theorem n_mul64_le {i n m : Nat} (hi : i < n) (h : 64 * n ≤ m) : 64 * i ≤ m :=
  Nat.le_trans (Nat.mul_le_mul_left 64 (Nat.le_of_lt hi)) h

private theorem n_mod64_add_zero {a b : Nat} (h : a % 64 = 0) : (a + b) % 64 = b % 64 := by
  rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]

private theorem n_mod64_short {a b : Nat} (h : a % 64 + b < 64) :
    (a + b) % 64 = a % 64 + b := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left b _) h),
    Nat.mod_eq_of_lt h]

private theorem n_lt2p64_of_2p61 {a : Nat} (h : a < 2 ^ 61) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem n_le2p64_of_2p61 {a : Nat} (h : a < 2 ^ 61) : a ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans h (by decide))

private theorem bv64_shl3_eq_mul8 {a : Nat} (ha : a < 2 ^ 61) :
    BitVec.ofNat 64 a <<< (3 : Nat) = BitVec.ofNat 64 (a * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (n_lt2p64_of_2p61 ha)]

private theorem bv64_ule_maxMsg_false {x : BitVec 64} (h : x.toNat < maxMsgBytes) :
    (BitVec.ofNat 64 maxMsgBytes).ule x = false := by
  rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]
  exact decide_eq_false (Nat.not_le.mpr h)
/-! ## 1. `bswapBits` (32/64-bit), Byte/Array/Region Marshaling, & SWAR Pad-XOR -/
public theorem bswapBits32_eq_bswap32 (w : Word) : bswapBits w = bswap32 w :=
  Sha256.bswapBits_eq_bswap32 w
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
public theorem int_toBytes8_bswapBits (v : BitVec 64) :
    Int.toBytes 8 (bswapBits v).toInt = u64ToBEBytes v.toNat := by
  rw [BytesWord.int_toBytes8_eq_u64ToBytesLE]; dsimp only [BytesWord.u64ToBytesLE, u64ToBEBytes]
  have hbyte (k : Nat) (hk : k < 8) :
      BytesWord.byteOf (bswapBits v) k = UInt8.ofNat ((v.toNat / 2 ^ (8 * (7 - k))) % 256) := by
    rw [← Nat.shiftRight_eq_div_pow, ← BytesWord.byteOf_eq_ofNat]
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BytesWord.byteOf_toBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hj, decide_true, Bool.true_and, bswapBits]
    have hkj : 8 * k + j < 64 := mul8_add_lt64 hk hj
    rw [decide_eq_true hkj, Bool.true_and, CtKit.bswapBits_go_getLsbD v 8 (8 * k + j) hkj]
    congr 1; rw [n_mul8_add_div hj, n_mul8_add_mod hj]
  simp [hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
    hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
public theorem array32_eq_flatMap_At (p : BitVec 64) (ws : List Word)
    (h : 4 * ws.length ≤ 2 ^ 64) :
    array (t := i32) p ws = Eq ((ws.flatMap wordToLEBytes).At p) :=
  Sha256.array32_eq_flatMap_At p ws h
public theorem array64_eq_bytesOf_At (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws = Eq ((bytesOf (t := i64) ws).At p) := by
  rw [array64_eq_array]; funext m; apply propext
  exact ⟨fun hm => (array_eq_bytesOf (t := i64) p ws h hm).symm,
    fun hm => hm ▸ array_bytes (t := i64) p ws h⟩
private theorem bytesOf_i64_inj : ∀ {xs ys : List (BitVec 64)}, xs.length = ys.length →
      bytesOf (t := i64) xs = bytesOf (t := i64) ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hEq => by
    change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) xs =
      Int.toBytes 8 y.toInt ++ bytesOf (t := i64) ys at hEq
    have hx8 : (Int.toBytes 8 x.toInt).length = 8 := Int.toBytes_length 8 x.toInt
    have hy8 : (Int.toBytes 8 y.toInt).length = 8 := Int.toBytes_length 8 y.toInt
    have hhd : Int.toBytes 8 x.toInt = Int.toBytes 8 y.toInt := by
      have ht := congrArg (List.take 8) hEq
      rwa [List.take_append_of_le_length (Nat.le_of_eq hx8.symm),
        List.take_of_length_le (Nat.le_of_eq hx8),
        List.take_append_of_le_length (Nat.le_of_eq hy8.symm),
        List.take_of_length_le (Nat.le_of_eq hy8)] at ht
    have htl : bytesOf (t := i64) xs = bytesOf (t := i64) ys := by
      have hd := congrArg (List.drop 8) hEq
      rwa [List.drop_append_of_le_length (Nat.le_of_eq hx8.symm),
        List.drop_of_length_le (Nat.le_of_eq hx8),
        List.drop_append_of_le_length (Nat.le_of_eq hy8.symm),
        List.drop_of_length_le (Nat.le_of_eq hy8),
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
private theorem int_toBytes8_xor_rep (v : BitVec 64) (pad : UInt8) :
    Int.toBytes 8 (v ^^^ repByteWord64 pad).toInt = xorPad (Int.toBytes 8 v.toInt) pad := by
  rw [BytesWord.int_toBytes8_eq_u64ToBytesLE, BytesWord.int_toBytes8_eq_u64ToBytesLE]
  have h (k : Nat) (hk : k < 8) := u8_ofNat_div_mod_xor_rep v pad k hk
  simpa [BytesWord.u64ToBytesLE, xorPad, BytesWord.byteOf_eq_ofNat, Nat.shiftRight_eq_div_pow]
    using ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide),
      by simpa using h 2 (by decide), by simpa using h 3 (by decide),
      by simpa using h 4 (by decide), by simpa using h 5 (by decide),
      by simpa using h 6 (by decide), by simpa using h 7 (by decide)⟩
private theorem bytesOf_i64_map_xor_rep (ws : List (BitVec 64)) (pad : UInt8) :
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
  WpKit.sep_bytes_to_region hn hm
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
  have hsub1 : bs.length - (i + 1) + 1 = bs.length - i := by
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)]
  have hlen1 : 1 + (bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    rw [List.length_drop, Nat.add_comm 1, hsub1]
    exact Nat.le_trans (Nat.sub_le bs.length i) hlen
  have hlen2 : i + (bs.length - i) ≤ 2 ^ 64 := by
    rw [Nat.add_sub_of_le (Nat.le_of_lt hi)]; exact hlen
  have hmCell : (cell (t := i8) (base + BitVec.ofNat 64 i) bs[i].toBitVec ⋆
      (Eq ((bs.take i).At base) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1)) ⋆ R)) m := by
    conv at hm => arg 1; arg 1; rw [hsplit]
    rw [eq_append_At base (bs.take i) _
          (by simpa [List.length_take_of_le (Nat.le_of_lt hi),
            List.length_drop, hsub1] using hlen2),
      List.length_take_of_le (Nat.le_of_lt hi),
      eq_append_At (base + BitVec.ofNat 64 i) [bs[i]] _ (by simpa using hlen1),
      hcellEq bs[i]] at hm
    fperm hm
  obtain ⟨hok, hm'⟩ := store_cell (t := i8) v (by decide) hmCell; refine ⟨hok, ?_⟩
  have hvEq : (UInt8.ofBitVec v).toBitVec = v := rfl
  rw [← hvEq, ← hcellEq (UInt8.ofBitVec v)] at hm'
  have htkL : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hmRe : ((Eq ((bs.take i).At base) ⋆
      (Eq ([UInt8.ofBitVec v].At (base + BitVec.ofNat 64 (bs.take i).length)) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 (bs.take i).length +
          BitVec.ofNat 64 [UInt8.ofBitVec v].length)))) ⋆ R)
      (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by rw [htkL]; fperm hm'
  rwa [← eq_append_At (base + BitVec.ofNat 64 (bs.take i).length) [UInt8.ofBitVec v] _
        (by simpa using hlen1),
      ← eq_append_At base (bs.take i) _
        (by simpa [htkL, List.length_drop, hsub1] using hlen2), ← hsplitSet] at hmRe
public theorem store_region_u64_bytes {base : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region base 8 ⋆ R) m) :
    storeOk m i64 base ∧ (Eq ((Int.toBytes 8 v.toInt).At base) ⋆ R) (storeMem m i64 base v) := by
  have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf) hm
  rw [sep_ex_l] at hmC; obtain ⟨v0, hv0⟩ := hmC; exact store_cell (t := i64) v (by decide) hv0
@[expose] public def Sha256CtxMem (acc : List UInt8) (ctx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 64
  array (t := i32) ctx (sha256Chain acc).toWords ⋆ Eq ((sha256Tail acc).At (ctx + 32)) ⋆
    region (ctx + 32 + BitVec.ofNat 64 r) (64 - r) ⋆ region (ctx + 96) 64
/-! ## 3. Compositional `WP.wp` Proofs: Primitives & SHA-256 Compression -/

private theorem initKRangeK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {kptr : BitVec 64} {k : Expr Val Cont rs} :
    ∀ (n t : Nat) {R : Mem 64 → Prop} {m : Mem 64}, t + n = 64 →
      (region (kptr + BitVec.ofNat 64 (4 * t)) (4 * n) ⋆ R) m →
      (∀ m', (array (t := i32) (kptr + BitVec.ofNat 64 (4 * t)) (KList.drop t) ⋆ R) m' →
        wp Γ Q X k m') →
      wp Γ Q X (initKRangeK kptr n t k) m
  | 0, t, R, m, hsum, hm, hk => by
    have ht64 : t = 64 := Nat.add_zero t ▸ hsum
    subst ht64; simp only [Nat.mul_zero, region_zero, initKRangeK] at hm ⊢
    exact hk m (by rw [show KList.drop 64 = [] by simp [KList_length], array_nil]; exact hm)
  | n + 1, t, R, m, hsum, hm, hk => by
    dsimp only [initKRangeK]
    have ht64 : t < 64 := lt_of_add_succ_eq hsum
    have h4n : 4 + 4 * n ≤ 2 ^ 64 := by
      have hn64 : n + 1 ≤ 64 := Nat.le_trans (Nat.le_add_left _ t) (Nat.le_of_eq hsum)
      rw [Nat.add_comm 4, ← Nat.mul_succ]
      exact Nat.le_trans (Nat.mul_le_mul_left 4 hn64) (by decide)
    rw [op2_eq_mk, wp_let_add_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]
    rw [wp_store]; dsimp only [Arg.val, lift2]
    rw [show 4 * (n + 1) = 4 + 4 * n by rw [Nat.mul_succ, Nat.add_comm],
      region_split h4n, bv_add_ofNat_add, (Nat.mul_succ 4 t).symm] at hm
    have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf)
      (by fperm hm : (region (kptr + BitVec.ofNat 64 (4 * t)) 4 ⋆
        (region (kptr + BitVec.ofNat 64 (4 * (t + 1))) (4 * n) ⋆ R)) m)
    rw [sep_ex_l] at hmC; obtain ⟨v0, hv0⟩ := hmC
    obtain ⟨hok, hm1⟩ := store_cell (t := i32) (k256Imm t) (by decide) hv0
    refine ⟨hok, initKRangeK_wp n (t + 1)
      (R := cell (t := i32) (kptr + BitVec.ofNat 64 (4 * t)) (k256Imm t) ⋆ R)
      (add_succ_eq_shift hsum) (by fperm hm1) fun m2 hm2 => ?_⟩
    have htLt : t < KList.length := KList_length.symm ▸ ht64
    have hdrop : KList.drop t = K t :: KList.drop (t + 1) := by
      rw [List.drop_eq_getElem_cons htLt]
      exact congrArg (· :: _) (by simp [K, List.getD, List.getElem?_eq_getElem htLt])
    rw [k256Imm_eq_K t ht64] at hm2
    have hmArr : ((cell (t := i32) (kptr + BitVec.ofNat 64 (4 * t)) (K t) ⋆
        array (t := i32) (kptr + BitVec.ofNat 64 (4 * t) + BitVec.ofNat 64 i32.bytes)
          (KList.drop (t + 1))) ⋆ R) m2 := by
      change ((cell (t := i32) (kptr + BitVec.ofNat 64 (4 * t)) (K t) ⋆
        array (t := i32) (kptr + BitVec.ofNat 64 (4 * t) + BitVec.ofNat 64 4)
          (KList.drop (t + 1))) ⋆ R) m2
      rw [bv_add_ofNat_add, (Nat.mul_succ 4 t).symm]; fperm hm2
    rw [← array_cons (t := i32), ← hdrop] at hmArr; exact hk m2 hmArr
@[expose] public def sha256InitKSpec : Spec [i64] [] :=
  fun (kptr, ()) m Q _ =>
    ∃ R, (region kptr 256 ⋆ R) m ∧ ∀ m', (array (t := i32) kptr KList ⋆ R) m' → Q () m'
public theorem sha256InitK_wp (Γ : Env) :
    ∀ xs m Q X, sha256InitKSpec xs m Q X → Func.wp Γ sha256InitKBody xs m Q X := by
  rintro ⟨kptr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩; dsimp only [Func.wp, sha256InitKBody]
  refine initKRangeK_wp 64 0 rfl (by simpa using hm) fun m' hm' => ?_
  rw [wp_ret]; exact hQ m' (by simpa using hm')
private theorem store_reg4 {p : BitVec 64} (v : Word) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 4 ⋆ R) m) :
    storeOk m i32 p ∧ (R ⋆ cell (t := i32) p v) (storeMem m i32 p v) := by
  have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf) hm
  rw [sep_ex_l] at hmC; obtain ⟨_, hv0⟩ := hmC
  obtain ⟨hok, hm'⟩ := store_cell (t := i32) v (by decide) hv0
  exact ⟨hok, by rw [sep_comm]; exact hm'⟩
private theorem region32_8_eq (st : BitVec 64) :
    region st 32 = (region st 4 ⋆ region (st + 4) 4 ⋆ region (st + 8) 4 ⋆ region (st + 12) 4 ⋆
      region (st + 16) 4 ⋆ region (st + 20) 4 ⋆ region (st + 24) 4 ⋆ region (st + 28) 4) := by
  rw [show (32 : Nat) = 4 + (4 + (4 + (4 + (4 + (4 + (4 + 4)))))) from rfl]
  iterate 7 rw [region_split (by decide)]
  simp only [bv_add_ofNat_add, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm
private theorem array32_8_eq (st : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 : Word) :
    array (t := i32) st [v0, v1, v2, v3, v4, v5, v6, v7] =
      (cell (t := i32) st v0 ⋆ cell (t := i32) (st + 4) v1 ⋆ cell (t := i32) (st + 8) v2 ⋆
        cell (t := i32) (st + 12) v3 ⋆ cell (t := i32) (st + 16) v4 ⋆
        cell (t := i32) (st + 20) v5 ⋆ cell (t := i32) (st + 24) v6 ⋆
        cell (t := i32) (st + 28) v7) := by
  dsimp only [array]
  simp only [sep_emp, show i32.bytes = 4 from rfl, bv_add_ofNat_add, Nat.reduceAdd,
    BitVec.ofNat_eq_ofNat]
  sep_perm
private theorem store8_i32_region {st : BitVec 64} (v0 v1 v2 v3 v4 v5 v6 v7 : Word)
    {R : Mem 64 → Prop} {m : Mem 64} {P : Mem 64 → Prop} (hm : (region st 32 ⋆ R) m)
    (hk : ∀ m', (array (t := i32) st [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ R) m' → P m') :
    storeOk m i32 st ∧
    let m1 := storeMem m i32 st v0; storeOk m1 i32 (st + 4) ∧
    let m2 := storeMem m1 i32 (st + 4) v1; storeOk m2 i32 (st + 8) ∧
    let m3 := storeMem m2 i32 (st + 8) v2; storeOk m3 i32 (st + 12) ∧
    let m4 := storeMem m3 i32 (st + 12) v3; storeOk m4 i32 (st + 16) ∧
    let m5 := storeMem m4 i32 (st + 16) v4; storeOk m5 i32 (st + 20) ∧
    let m6 := storeMem m5 i32 (st + 20) v5; storeOk m6 i32 (st + 24) ∧
    let m7 := storeMem m6 i32 (st + 24) v6; storeOk m7 i32 (st + 28) ∧
    P (storeMem m7 i32 (st + 28) v7) := by
  rw [region32_8_eq] at hm; simp only [sep_assoc] at hm
  obtain ⟨h0, hm⟩ := store_reg4 v0 hm; simp only [sep_assoc] at hm; refine ⟨h0, ?_⟩
  obtain ⟨h1, hm⟩ := store_reg4 v1 hm; simp only [sep_assoc] at hm; refine ⟨h1, ?_⟩
  obtain ⟨h2, hm⟩ := store_reg4 v2 hm; simp only [sep_assoc] at hm; refine ⟨h2, ?_⟩
  obtain ⟨h3, hm⟩ := store_reg4 v3 hm; simp only [sep_assoc] at hm; refine ⟨h3, ?_⟩
  obtain ⟨h4, hm⟩ := store_reg4 v4 hm; simp only [sep_assoc] at hm; refine ⟨h4, ?_⟩
  obtain ⟨h5, hm⟩ := store_reg4 v5 hm; simp only [sep_assoc] at hm; refine ⟨h5, ?_⟩
  obtain ⟨h6, hm⟩ := store_reg4 v6 hm; simp only [sep_assoc] at hm; refine ⟨h6, ?_⟩
  obtain ⟨h7, hm⟩ := store_reg4 v7 hm; exact ⟨h7, hk _ (by rw [array32_8_eq]; fperm hm)⟩
@[expose] public def sha256InitIvSpec : Spec [i64] [] :=
  fun (st, ()) m Q _ =>
    ∃ R, (region st 32 ⋆ R) m ∧ ∀ m', (array (t := i32) st H0.toWords ⋆ R) m' → Q () m'
public theorem sha256InitIv_wp (Γ : Env) :
    ∀ xs m Q X, sha256InitIvSpec xs m Q X → Func.wp Γ sha256InitIvBody xs m Q X := by
  rintro ⟨st, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, sha256InitIvBody]
  simp only [wp_store, wp_let_add_eq, wp_ret, Arg.val, vals]
  exact store8_i32_region H0.h0 H0.h1 H0.h2 H0.h3 H0.h4 H0.h5 H0.h6 H0.h7 hm hQ
private theorem storeBeRangeK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {out st : BitVec 64} {s : State} {k : Expr Val Cont rs} :
    ∀ (n t : Nat) {outW : List Word} {R : Mem 64 → Prop} {m : Mem 64},
      t + n = 8 → outW.length = 8 →
      (∀ i < t, outW.getD i 0#32 = bswap32 (s.toWords.getD i 0#32)) →
      (array (t := i32) out outW ⋆ array (t := i32) st s.toWords ⋆ R) m →
      (∀ m', (array (t := i32) out (s.toWords.map bswap32) ⋆
        array (t := i32) st s.toWords ⋆ R) m' → wp Γ Q X k m') →
      wp Γ Q X (storeBeRangeK out st n t k) m := by
  intro n; induction n with
  | zero =>
    intro t outW R m hsum hout hinv hm hk
    have ht8 : t = 8 := Nat.add_zero t ▸ hsum
    subst ht8; have heq : outW = s.toWords.map bswap32 := by
      apply List.ext_getElem (by simp [hout, State.toWords_length]); intro i hi1 hi2
      have hi8 : i < 8 := hout ▸ hi1
      have h1 := hinv i hi8
      have hsL : i < s.toWords.length := State.toWords_length s ▸ hi8
      simpa [List.getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hsL] using h1
    rw [heq] at hm; exact hk m hm
  | succ n ih =>
    intro t outW R m hsum hout hinv hm hk
    dsimp only [storeBeRangeK]
    have hb : i32.bytes ≤ 2 ^ 64 := by decide
    have ht8 : t < 8 := lt_of_add_succ_eq hsum
    have hmSt : (array (t := i32) st s.toWords ⋆ (array (t := i32) out outW ⋆ R)) m := by fperm hm
    have hmOut : (array (t := i32) out outW ⋆ (array (t := i32) st s.toWords ⋆ R)) m := by fperm hm
    rw [wp_let_add_eq, wp_load]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
    have htS : t < s.toWords.length := State.toWords_length s ▸ ht8
    have htO : t < outW.length := hout.symm ▸ ht8
    refine ⟨s.toWords[t]'htS, loadVal_array hb htS hmSt, ?_⟩
    rw [wp_let_bswap_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd, lift1, Ty.bswapOk]
    rw [bswapBits32_eq_bswap32, wp_let_add_eq, wp_store]
    dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
    let sw := bswap32 (s.toWords[t]'htS)
    obtain ⟨hok, hm1⟩ := store_array (t := i32) (i := t) sw hb htO hmOut
    refine ⟨hok, ?_⟩
    refine ih (t + 1) (outW := outW.set t sw) (R := R) (add_succ_eq_shift hsum)
      (by rw [List.length_set]; exact hout) (fun i hi => ?_) (by fperm hm1) hk
    by_cases hit : i = t
    · subst hit
      rw [list_getD_set_eq htO]; simp [sw, List.getD, List.getElem?_eq_getElem htS]
    · rw [list_getD_set_ne (Ne.symm hit)]
      exact hinv i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hit)
@[expose] public def sha256StoreBeSpec : Spec [i64, i64] [] :=
  fun (out, st, ()) m Q _ =>
    ∃ (s : State) (R : Mem 64 → Prop), (region out 32 ⋆ array (t := i32) st s.toWords ⋆ R) m ∧
      ∀ m', (Eq (s.toBEBytes.At out) ⋆ array (t := i32) st s.toWords ⋆ R) m' → Q () m'
public theorem sha256StoreBe_wp (Γ : Env) :
    ∀ xs m Q X, sha256StoreBeSpec xs m Q X → Func.wp Γ sha256StoreBeBody xs m Q X := by
  rintro ⟨out, st, ⟨⟩⟩ m Q X ⟨s, R, hm, hQ⟩
  have hmR : (region out (4 * 8) ⋆ (array (t := i32) st s.toWords ⋆ R)) m := by fperm hm
  have hmA := sep_mono (fun _ hf => region_to_array_bits (b := 4) out 8 (by decide) hf) hmR
  rw [sep_ex_l] at hmA; obtain ⟨outW0, hmA⟩ := hmA; let outW : List Word := outW0
  change ((fun x => outW.length = 8 ∧ array (t := i32) out outW x) ⋆
    (array (t := i32) st s.toWords ⋆ R)) m at hmA
  rw [sep_pure_l] at hmA; obtain ⟨houtLen, hm0⟩ := hmA; dsimp only [Func.wp, sha256StoreBeBody]
  refine storeBeRangeK_wp (s := s) (outW := outW) (R := R) 8 0 rfl houtLen
    (fun _ h => absurd h (Nat.not_lt_zero _)) (by fperm hm0) fun m' hm' => ?_
  rw [wp_ret]; rw [array32_eq_flatMap_At out _ (by simp [State.toWords_length]),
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
  have hiff : ((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3)) = 0) ↔ bsA = bsB :=
    ⟨fun hor => by
      have hb (k : Nat) (hk : k < 64) := by simpa [hk] using congrArg (·.getLsbD k) hor
      rw [← hwABytes, ← hwBBytes, BitVec.eq_of_getLsbD_eq fun k hk => (hb k hk).1.1,
        BitVec.eq_of_getLsbD_eq fun k hk => (hb k hk).1.2,
        BitVec.eq_of_getLsbD_eq fun k hk => (hb k hk).2.1,
        BitVec.eq_of_getLsbD_eq fun k hk => (hb k hk).2.2],
     fun hEq => by
      have h := bytesOf_i64_inj (xs := [a0, a1, a2, a3]) (ys := [b0, b1, b2, b3]) rfl
        (by rw [hwABytes, hEq, ← hwBBytes])
      obtain ⟨rfl, rfl, rfl, rfl⟩ : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by simpa using h
      simp⟩
  unfold Func.wp ctEq32Body
  sym =>
    fsteps
    tactic =>
      by_cases he : bsA = bsB
      · rw [ite_eq_left (by simpa using hiff.mpr he)]; simpa [he] using hQ
      · rw [ite_eq_right (by simpa using fun h => he (hiff.mp h))]; simpa [he] using hQ
@[expose] public def hmacMemzeroSpec : Spec [i64, i64] [] :=
  fun (buf, len, ()) m Q _ =>
    ∃ R, (region buf len.toNat ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate len.toNat 0).At buf) ⋆ R) m' → Q () m'
public theorem hmacMemzero_wp (Γ : Env) :
    ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Func.wp Γ hmacMemzeroBody xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  have hlenFit : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt
  dsimp only [Func.wp, hmacMemzeroBody]
  sym =>
    fsteps_nogrp
    · tactic =>
        subst hc
        rw [show (0 : BitVec 64).toNat = 0 from rfl, region_zero] at hm
        simpa [← eq_nil_At buf] using hm
    · tactic =>
        have hpos : 0 < len.toNat :=
          Nat.pos_of_ne_zero fun hz => hc (BitVec.eq_of_toNat_eq (by simpa using hz))
        obtain ⟨bs0, hbs0Len, hm0⟩ := region_sep_elim hm
        refine wp_loop_break_group
          (fun () mEnd => (Eq ((List.replicate len.toNat 0).At buf) ⋆ R) mEnd)
          (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧
            iv = BitVec.ofNat 64 i ∧ (Eq ((List.replicate i 0 ++ bs0.drop i).At buf) ⋆ R) mL)
          (fun _ () mEnd hEnd => by dsimp only [Blocks.get_here]; rw [wp_ret]; exact hQ mEnd hEnd)
          ?_
          (fun _ L _ hL => hL len.toNat (0#64, ()) m
            ⟨0, hpos, (Nat.sub_zero _).symm, rfl, by simpa using hm0⟩)
        rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩
        dsimp only [Blocks.get_here]
        have hi1Lt : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hilt len.isLt
        have hcurLen : (List.replicate i (0 : UInt8) ++ bs0.drop i).length = len.toNat := by
          rw [List.length_append, List.length_replicate, List.length_drop, hbs0Len,
            Nat.add_sub_of_le (Nat.le_of_lt hilt)]
        obtain ⟨hok, hmNext⟩ := store_u8_At (i := i) 0#8 (by rw [hcurLen]; exact hilt)
          (by rw [hcurLen]; exact hlenFit) hmL
        rw [show UInt8.ofBitVec 0#8 = (0 : UInt8) from rfl,
          rep0_set_step bs0 i (hbs0Len.symm ▸ hilt)] at hmNext
        rw [wp_let_add_eq, wp_store]; dsimp only [Arg.val, Prod.fst, Prod.snd]
        refine ⟨hok, ?_⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt hi1Lt] at hc
              rw [add_u64_nat i (c := 1) 1 hi1Lt rfl]
              exact hL (len.toNat - (i + 1)) _ _ (hrem ▸ n_sub_lt hilt)
                ⟨i + 1, hc, rfl, rfl, hmNext⟩
          · tactic =>
              rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt hi1Lt] at hc
              rw [eq_of_lt_not_succ_lt hilt hc, List.drop_of_length_le (Nat.le_of_eq hbs0Len),
                List.append_nil] at hmNext
              exact hmNext
@[expose] public def hmacCopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m Q _ =>
    ∃ (sbs : List UInt8) (R : Mem 64 → Prop), len.toNat ≤ sbs.length ∧ sbs.length ≤ 2 ^ 64 ∧
      (region dst len.toNat ⋆ Eq (sbs.At src) ⋆ R) m ∧
      ∀ m', (Eq ((sbs.take len.toNat).At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → Q () m'
public theorem hmacCopyBytes_wp (Γ : Env) :
    ∀ xs m Q X, hmacCopyBytesSpec xs m Q X → Func.wp Γ hmacCopyBytesBody xs m Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m Q X ⟨sbs, R, hleS, hsFit, hm, hQ⟩
  have hlenFit : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt
  dsimp only [Func.wp, hmacCopyBytesBody]
  sym =>
    fsteps_nogrp
    · tactic =>
        subst hc
        rw [show (0 : BitVec 64).toNat = 0 from rfl, region_zero] at hm
        simpa [← eq_nil_At dst] using hm
    · tactic =>
        have hpos : 0 < len.toNat :=
          Nat.pos_of_ne_zero fun hz => hc (BitVec.eq_of_toNat_eq (by simpa using hz))
        obtain ⟨dbs0, hdbs0Len, hm0⟩ :=
          region_sep_elim (by fperm hm : (region dst len.toNat ⋆ (Eq (sbs.At src) ⋆ R)) m)
        refine wp_loop_break_group
          (fun () mEnd => (Eq ((sbs.take len.toNat).At dst) ⋆ Eq (sbs.At src) ⋆ R) mEnd)
          (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧
            iv = BitVec.ofNat 64 i ∧
            (Eq ((sbs.take i ++ dbs0.drop i).At dst) ⋆ Eq (sbs.At src) ⋆ R) mL)
          (fun _ () mEnd hEnd => by dsimp only [Blocks.get_here]; rw [wp_ret]; exact hQ mEnd hEnd)
          ?_
          (fun _ L _ hL =>
            hL len.toNat (0#64, ()) m
              ⟨0, hpos, (Nat.sub_zero _).symm, rfl, by simpa using (by fperm hm0)⟩)
        rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩
        dsimp only [Blocks.get_here]
        have his : i < sbs.length := Nat.lt_of_lt_of_le hilt hleS
        have hi1Lt : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hilt len.isLt
        have hmSrc : (Eq (sbs.At src) ⋆ (Eq ((sbs.take i ++ dbs0.drop i).At dst) ⋆ R)) mL :=
          by fperm hmL
        have hmDst : (Eq ((sbs.take i ++ dbs0.drop i).At dst) ⋆ (Eq (sbs.At src) ⋆ R)) mL :=
          by fperm hmL
        rw [wp_let_add_eq, wp_load]; dsimp only [Arg.val, Prod.fst, Prod.snd]
        refine ⟨BitVec.ofNat 8 sbs[i].toNat, loadu8_At his hsFit hmSrc, ?_⟩
        have hcurLen : (sbs.take i ++ dbs0.drop i).length = len.toNat := by
          rw [List.length_append, List.length_take_of_le (Nat.le_of_lt his), List.length_drop,
            hdbs0Len, Nat.add_sub_of_le (Nat.le_of_lt hilt)]
        obtain ⟨hok, hmNext0⟩ := store_u8_At (i := i) (BitVec.ofNat 8 sbs[i].toNat)
          (by rw [hcurLen]; exact hilt) (by rw [hcurLen]; exact hlenFit) hmDst
        have hmNext : (Eq (((sbs.take i ++ dbs0.drop i).set i
            (UInt8.ofBitVec (BitVec.ofNat 8 sbs[i].toNat))).At dst) ⋆ Eq (sbs.At src) ⋆ R)
            (storeMem mL i8 (dst + BitVec.ofNat 64 i) (BitVec.ofNat 8 sbs[i].toNat)) :=
          by fperm hmNext0
        have hu8 : UInt8.ofBitVec (BitVec.ofNat 8 sbs[i].toNat) = sbs[i] :=
          UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt sbs[i].toNat_lt))
        rw [hu8, copy_set_step dbs0 sbs i his (hdbs0Len.symm ▸ hilt)] at hmNext
        rw [wp_let_add_eq, wp_store]; dsimp only [Arg.val, Prod.fst, Prod.snd]
        refine ⟨hok, ?_⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt hi1Lt] at hc
              rw [add_u64_nat i (c := 1) 1 hi1Lt rfl]
              exact hL (len.toNat - (i + 1)) _ _ (hrem ▸ n_sub_lt hilt)
                ⟨i + 1, hc, rfl, rfl, hmNext⟩
          · tactic =>
              rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt hi1Lt] at hc
              rw [eq_of_lt_not_succ_lt hilt hc, List.drop_of_length_le (Nat.le_of_eq hdbs0Len),
                List.append_nil] at hmNext
              exact hmNext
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
    have ht8 : t = 8 := Nat.add_zero t ▸ hsum
    subst ht8; have heq : dws = sws.map (· ^^^ repByteWord64 pad) := by
      apply List.ext_getElem (by simp [hdws, hsws]); intro i hi1 hi2
      have hi8 : i < 8 := hdws ▸ hi1
      have hsL : i < sws.length := hsws.symm ▸ hi8
      simpa [List.getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hsL] using
        hinv i hi8
    rw [heq] at hm; exact hk m hm
  | n + 1, t, dws, R, m, hsum, hdws, hinv, hm, hk => by
    dsimp only [xorPadRangeK]; have ht8 : t < 8 := lt_of_add_succ_eq hsum
    have htS : t < sws.length := hsws.symm ▸ ht8
    have htD : t < dws.length := hdws.symm ▸ ht8
    have hmSrc : (array64 src sws ⋆ (array64 dst dws ⋆ R)) m := by fperm hm
    have hmDst : (array64 dst dws ⋆ (array64 src sws ⋆ R)) m := by fperm hm
    rw [wp_let_add_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]
    refine wp_load_array64 rfl htS hmSrc ?_
    rw [wp_let_xor_eq, wp_let_add_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd, lift2]
    let xv := (sws[t]'htS) ^^^ repByteWord64 pad
    refine wp_store_array64 (v := .var xv) rfl htD hmDst fun _ hm1 => ?_
    refine xorPadRangeK_wp (pad := pad) (dws := dws.set t xv) (R := R) hsws n (t + 1)
      (add_succ_eq_shift hsum) (by rw [List.length_set]; exact hdws) (fun i hi => ?_)
      (by fperm hm1) hk
    by_cases hit : i = t
    · subst hit
      rw [list_getD_set_eq htD]; simp [xv, List.getD, List.getElem?_eq_getElem htS]
    · rw [list_getD_set_ne (Ne.symm hit)]
      exact hinv i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hit)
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
    (by fperm hm : (region dst (8 * 8) ⋆ (array64 src sws ⋆ R)) m)
  rw [sep_ex_l] at hmD; obtain ⟨dws, hmD⟩ := hmD
  rw [sep_pure_l] at hmD; obtain ⟨hdwsLen, hm0⟩ := hmD; dsimp only [Func.wp, hmacXorPad64Body]
  refine xorPadRangeK_wp (pad := pad) (dws := dws) (R := R) hswsLen 8 0 rfl hdwsLen
    (fun _ h => absurd h (Nat.not_lt_zero _)) (by fperm hm0) fun m' hm' => ?_
  rw [wp_ret]; rw [array64_eq_bytesOf_At dst _ (by simp [hswsLen]), bytesOf_i64_map_xor_rep,
    hswsBytes, ← hEqS] at hm'
  exact hQ m' hm'
private theorem bv32_add_lc (a b c : Word) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]
private theorem sha256Round1K_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (st : State) (kt wt : Word)
    (k : Word → Word → Word → Word → Word → Word → Word → Word → Expr Val Cont rs)
    (hk : let st' := round st kt wt
      wp Γ Q X (k st'.h0 st'.h1 st'.h2 st'.h3 st'.h4 st'.h5 st'.h6 st'.h7) m) :
    wp Γ Q X (sha256Round1K st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7 kt wt k) m := by
  dsimp only [sha256Round1K, Sha256.roundDynK]
  sym =>
    fsteps_nogrp
    tactic =>
      simp only [Ch_eq_opt, Maj_eq_opt]
      have ht1 : st.h7 + kt + wt + (st.h4.rotateRight 6 ^^^ st.h4.rotateRight 11 ^^^
          st.h4.rotateRight 25) + Ch st.h4 st.h5 st.h6 =
          st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kt + wt := by
        change st.h7 + kt + wt + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 = _
        simp only [BitVec.add_assoc, BitVec.add_comm, bv32_add_lc]
      have ha1 : (st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kt + wt) +
          (st.h0.rotateRight 2 ^^^ st.h0.rotateRight 13 ^^^ st.h0.rotateRight 22) +
          Maj st.h0 st.h1 st.h2 = (st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kt + wt) +
          (Sigma0 st.h0 + Maj st.h0 st.h1 st.h2) := BitVec.add_assoc _ (Sigma0 st.h0) _
      rw [ht1, ha1]; exact hk
private theorem and15_u64 (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 64 n) &&& (15 : BitVec 64) = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide : 256 < 2 ^ 64)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt n (by decide : 0 < 16)) (by decide : 16 < 2 ^ 64))]
  change n &&& (2 ^ 4 - 1) = n % 2 ^ 4
  exact Nat.and_two_pow_sub_one_eq_mod n 4
private theorem getD_map_bswap32 (raw : List Word) {t : Nat} (ht : t < raw.length) :
    bswap32 (raw.getD t 0#32) = (raw.map bswap32).getD t 0#32 := by
  have htm : t < (raw.map bswap32).length := by rw [List.length_map]; exact ht
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
    List.getElem?_eq_getElem htm, Option.getD_some, List.getElem_map]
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
  have hBlkArr := Sha256.eq_At_eq_array32_leBytesToWords blk (k := 16) (by decide) hblkLen
  let raw := leBytesToWords blkBs; have hrawLen : raw.length = 16 := leBytesToWords_length hblkLen
  let M := raw.map bswap32; rw [hBlkArr] at hm
  have hmWA := sep_mono (fun _ hf => region_to_array_bits (b := 4) wptr 16 (by decide) hf)
    (by fperm hm : (region wptr 64 ⋆ (array (t := i32) st init.toWords ⋆
      array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) m)
  rw [sep_ex_l] at hmWA; obtain ⟨work0r, hmWA⟩ := hmWA; let work0 : List Word := work0r
  change ((fun x => work0.length = 16 ∧ array (t := i32) wptr work0 x) ⋆
    (array (t := i32) st init.toWords ⋆ array (t := i32) blk raw ⋆
      array (t := i32) kptr KList ⋆ R)) m at hmWA
  rw [sep_pure_l] at hmWA; obtain ⟨hwork0Len, hm0⟩ := hmWA
  have hmSt0 : (array (t := i32) st init.toWords ⋆ (array (t := i32) wptr work0 ⋆
      array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) m := by fperm hm0
  have hlSt : ∀ (idx : Nat) (off : BitVec 64) (hi : idx < 8),
      off = BitVec.ofNat 64 (i32.bytes * idx) → loadVal m i32 (st + off) =
        some (init.toWords[idx]'(by rw [State.toWords_length]; exact hi)) :=
    fun idx _ hi hEq => hEq ▸ loadVal_array hb32 (by rw [State.toWords_length]; exact hi) hmSt0
  dsimp only [Func.wp, sha256CompressWBody]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨init.h0, by simpa [State.toWords] using hlSt 0 0 (by decide) rfl, ?_⟩
  rw [wp_let_add_eq, wp_load]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
  refine ⟨init.h1, by simpa [State.toWords] using hlSt 1 4 (by decide) rfl, ?_⟩
  rw [wp_let_add_eq, wp_load]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
  refine ⟨init.h2, by simpa [State.toWords] using hlSt 2 8 (by decide) rfl, ?_⟩
  rw [wp_let_add_eq, wp_load]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
  refine ⟨init.h3, by simpa [State.toWords] using hlSt 3 12 (by decide) rfl, ?_⟩
  rw [wp_let_add_eq, wp_load]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
  refine ⟨init.h4, by simpa [State.toWords] using hlSt 4 16 (by decide) rfl, ?_⟩
  rw [wp_let_add_eq, wp_load]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
  refine ⟨init.h5, by simpa [State.toWords] using hlSt 5 20 (by decide) rfl, ?_⟩
  rw [wp_let_add_eq, wp_load]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
  refine ⟨init.h6, by simpa [State.toWords] using hlSt 6 24 (by decide) rfl, ?_⟩
  rw [wp_let_add_eq, wp_load]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
  refine ⟨init.h7, by simpa [State.toWords] using hlSt 7 28 (by decide) rfl, ?_⟩
  clear hm hmSt0 hlSt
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
    clear work0r work0 hwork0Len hm0; dsimp only [Blocks.get_here]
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
      clear ma mb mc md me mf mg mh m1 hst1 work1 hwork1 hinv1 hm1
      dsimp only [Blocks.get_here]
      simp only [wp_let_add_eq, wp_store, wp_ret, Arg.val, vals, lift2]
      have hmStR := sep_array_to_region (t := i32) (n := 32)
        (by rw [State.toWords_length]; rfl) (by decide)
        (by fperm hm2 : (array (t := i32) st init.toWords ⋆
          (array (t := i32) wptr work2 ⋆ array (t := i32) blk raw ⋆
            array (t := i32) kptr KList ⋆ R)) m2)
      clear hm2
      refine store8_i32_region (oa + init.h0) (ob + init.h1) (oc + init.h2) (od + init.h3)
        (oe + init.h4) (of_ + init.h5) (og + init.h6) (oh + init.h7) hmStR fun m8 hm8 => ?_
      have hfinEq : [oa + init.h0, ob + init.h1, oc + init.h2, od + init.h3,
          oe + init.h4, of_ + init.h5, og + init.h6, oh + init.h7] =
          (compressBytes init blkBs).toWords := by
        change ((State.mk oa ob oc od oe of_ og oh).add init).toWords = _
        rw [hst2, ← compress_eq_roundsRange init (by simp [M, hrawLen])]
        unfold compressBytes; rw [beBytesToWords_eq_map_bswap32]
      rw [hfinEq] at hm8
      have hsW := sep_array_to_region (t := i32) (n := 64) (by rw [hwork2]; rfl) (by decide)
        (by fperm hm8 : (array (t := i32) wptr work2 ⋆
          (array (t := i32) st (compressBytes init blkBs).toWords ⋆
            array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) m8)
      rw [← hBlkArr] at hsW; exact hQ m8 (by fperm hsW)
    · rintro B2 L2 rem2 ⟨tv, ca, cb, cc, cd, ce, cf, cg, ch, ⟨⟩⟩ mL hB2 hL2
        ⟨t, ht16, ht64, hrem2, rfl, hstL, workL, hworkL, hinvL, hmL⟩
      clear ma mb mc md me mf mg mh m1 hst1 work1 hwork1 hinv1 hm1
      dsimp only [Blocks.get_here]
      simp only [wp_let_and_eq, wp_let_shl_eq, wp_let_add_eq, wp_let_rotr_eq, wp_let_xor_eq,
        wp_let_lshr_eq, wp_load, wp_store, Arg.val, lift2,
        show BitVec.toNat (2 : BitVec 64) % 64 = 2 from rfl]
      have hwLt (k : Nat) : k % 16 < workL.length := hworkL.symm ▸ Nat.mod_lt k (by decide : 0 < 16)
      have hb256 (k : Nat) : k % 16 < 256 := Nat.lt_trans (Nat.mod_lt k (by decide)) (by decide)
      have ht256 : t < 256 := Nat.lt_trans ht64 (by decide)
      rw [and15_u64 t ht256, shl2_u64_nat (t % 16) (hb256 t),
          add_u64_nat t (c := 9) 9 (Nat.lt_trans (Nat.add_lt_add_right ht64 9) (by decide)),
          and15_u64 (t + 9) (Nat.lt_trans (Nat.add_lt_add_right ht64 9) (by decide)),
          shl2_u64_nat ((t + 9) % 16) (hb256 (t + 9)),
          add_u64_nat t (c := 1) 1 (Nat.lt_trans (Nat.add_lt_add_right ht64 1) (by decide)),
          and15_u64 (t + 1) (Nat.lt_trans (Nat.add_lt_add_right ht64 1) (by decide)),
          shl2_u64_nat ((t + 1) % 16) (hb256 (t + 1)),
          add_u64_nat t (c := 14) 14 (Nat.lt_trans (Nat.add_lt_add_right ht64 14) (by decide)),
          and15_u64 (t + 14) (Nat.lt_trans (Nat.add_lt_add_right ht64 14) (by decide)),
          shl2_u64_nat ((t + 14) % 16) (hb256 (t + 14)), shl2_u64_nat t ht256]
      have hmWrk : (array (t := i32) wptr workL ⋆ (array (t := i32) st init.toWords ⋆
          array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) mL := by fperm hmL
      clear hmL
      refine ⟨workL[t % 16]'(hwLt t), loadVal_array hb32 (hwLt t) hmWrk,
        workL[(t + 9) % 16]'(hwLt (t + 9)), loadVal_array hb32 (hwLt (t + 9)) hmWrk,
        workL[(t + 1) % 16]'(hwLt (t + 1)), loadVal_array hb32 (hwLt (t + 1)) hmWrk,
        workL[(t + 14) % 16]'(hwLt (t + 14)), loadVal_array hb32 (hwLt (t + 14)) hmWrk, ?_⟩
      have hget : ∀ idx (h : idx < workL.length), workL[idx]'h = workL.getD idx 0#32 :=
        fun idx h => by simp [List.getD, List.getElem?_eq_getElem h]
      have hsubLe : ∀ k, k ≤ 16 → t - 16 ≤ t - k := fun k hk => Nat.sub_le_sub_left hk t
      have hsubLt : ∀ k, 0 < k → t - k < t :=
        fun k hk0 => Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) ht16) hk0
      rw [hget (t % 16) (hwLt t), hget ((t + 9) % 16) (hwLt (t + 9)),
          hget ((t + 1) % 16) (hwLt (t + 1)), hget ((t + 14) % 16) (hwLt (t + 14)),
          mod16_add_eq_sub ht16 (a := 9) (b := 7) rfl,
          mod16_add_eq_sub ht16 (a := 1) (b := 15) rfl,
          mod16_add_eq_sub ht16 (a := 14) (b := 2) rfl,
          mod16_self_sub16 ht16,
          hinvL (t - 16) (Nat.le_refl _) (hsubLt 16 (by decide)),
          hinvL (t - 7) (hsubLe 7 (by decide)) (hsubLt 7 (by decide)),
          hinvL (t - 15) (hsubLe 15 (by decide)) (hsubLt 15 (by decide)),
          hinvL (t - 2) (hsubLe 2 (by decide)) (hsubLt 2 (by decide)),
          (mod16_self_sub16 ht16).symm]
      have hwEq : msgWord M (t - 16) + msgWord M (t - 7) +
          ((msgWord M (t - 15)).rotateRight 7 ^^^ (msgWord M (t - 15)).rotateRight 18 ^^^
            (msgWord M (t - 15) >>> 3)) +
          ((msgWord M (t - 2)).rotateRight 17 ^^^ (msgWord M (t - 2)).rotateRight 19 ^^^
            (msgWord M (t - 2) >>> 10)) = msgWord M t := by
        conv => rhs; rw [msgWord]
        simp only [Nat.not_lt.mpr ht16, ↓reduceIte, schedStep]
        change msgWord M (t - 16) + msgWord M (t - 7) + sigma0 (msgWord M (t - 15)) +
          sigma1 (msgWord M (t - 2)) = _
        simp only [BitVec.add_assoc, BitVec.add_comm, bv32_add_lc]
      simp only [show BitVec.toNat (7 : BitVec 32) % 32 = 7 from rfl,
        show BitVec.toNat (18 : BitVec 32) % 32 = 18 from rfl,
        show BitVec.toNat (3 : BitVec 32) % 32 = 3 from rfl,
        show BitVec.toNat (17 : BitVec 32) % 32 = 17 from rfl,
        show BitVec.toNat (19 : BitVec 32) % 32 = 19 from rfl,
        show BitVec.toNat (10 : BitVec 32) % 32 = 10 from rfl]
      rw [hwEq]
      obtain ⟨hokW, hmL1⟩ := store_array (t := i32) (i := t % 16) (msgWord M t) hb32
        (hwLt t) hmWrk
      clear hmWrk
      refine ⟨hokW, KList[t]'(by rw [KList_length]; exact ht64),
        loadVal_array hb32 (by rw [KList_length]; exact ht64) (by fperm hmL1 :
          (array (t := i32) kptr KList ⋆ (array (t := i32) wptr (workL.set (t % 16) (msgWord M t)) ⋆
            array (t := i32) st init.toWords ⋆ array (t := i32) blk raw ⋆ R)) _), ?_⟩
      have htL : t < KList.length := by rw [KList_length]; exact ht64
      rw [show KList[t]'htL = K t by simp [K, List.getD, List.getElem?_eq_getElem htL]]
      refine sha256Round1K_wp ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) _ ?_
      dsimp only
      have hstNext : round ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) =
          roundsRange M 0 (t + 1) init := by
        rw [roundsRange_add M 0 t 1 init, Nat.zero_add, ← hstL, roundsRange, roundsRange]
      have hinvNext : ∀ s, t + 1 - 16 ≤ s → s < t + 1 →
          (workL.set (t % 16) (msgWord M t)).getD (s % 16) 0#32 = msgWord M s := fun s hs1 hs2 => by
        by_cases hst : s = t
        · subst hst; rw [list_getD_set_eq (hwLt s)]
        · have hlt : s < t := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hs2) hst
          have hlo : t - 16 ≤ s := Nat.le_trans (Nat.sub_le_sub_right (Nat.le_succ t) 16) hs1
          rw [list_getD_set_ne (Ne.symm (mod16_ne_of_window ht16 hs1 hlt))]
          exact hinvL s hlo hlt
      have ht1Lt : t + 1 < 2 ^ 64 := Nat.lt_trans (Nat.succ_lt_succ ht64) (by decide)
      sym =>
        fsteps_nogrp
        · tactic =>
            rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt ht1Lt,
              show BitVec.toNat (64 : BitVec 64) = 64 from rfl] at hc
            rw [add_u64_nat t (c := 1) 1 ht1Lt rfl]
            exact hL2 (64 - (t + 1)) _ _ (hrem2 ▸ n_sub_lt ht64)
              ⟨t + 1, Nat.le_succ_of_le ht16, hc, rfl, rfl, hstNext,
                workL.set (t % 16) (msgWord M t), by simp [hworkL], hinvNext, by fperm hmL1⟩
        · tactic =>
            rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt ht1Lt,
              show BitVec.toNat (64 : BitVec 64) = 64 from rfl] at hc
            have ht1eq : t + 1 = 64 := eq_of_lt_not_succ_lt ht64 hc
            rw [ht1eq] at hstNext
            exact ⟨hstNext, workL.set (t % 16) (msgWord M t), by simp [hworkL], by fperm hmL1⟩
    · intro _ L2 _ hL2; rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hL2 48 _ m1 ⟨16, Nat.le_refl 16, by decide, rfl, rfl, hst1, work1, hwork1,
        fun s _ hs2 => by rw [Nat.mod_eq_of_lt hs2]; exact hinv1 s hs2, hm1⟩
  · rintro B1 L1 rem1 ⟨tv, ca, cb, cc, cd, ce, cf, cg, ch, ⟨⟩⟩ mL hB1 hL1
      ⟨t, ht16, hrem1, rfl, hstL, workL, hworkL, hinvL, hmL⟩
    clear work0r work0 hwork0Len hm0
    dsimp only [Blocks.get_here]
    simp only [wp_let_shl_eq, wp_let_add_eq, wp_let_bswap_eq, wp_load, wp_store,
      Arg.val, lift1, lift2,
      show BitVec.toNat (2 : BitVec 64) % 64 = 2 from rfl]
    rw [shl2_u64_nat t (Nat.lt_trans ht16 (by decide))]
    have hmBlk : (array (t := i32) blk raw ⋆ (array (t := i32) wptr workL ⋆
        array (t := i32) st init.toWords ⋆ array (t := i32) kptr KList ⋆ R)) mL := by fperm hmL
    have hmWrk : (array (t := i32) wptr workL ⋆ (array (t := i32) st init.toWords ⋆
        array (t := i32) blk raw ⋆ array (t := i32) kptr KList ⋆ R)) mL := by fperm hmL
    have htR : t < raw.length := hrawLen.symm ▸ ht16
    have htW : t < workL.length := hworkL.symm ▸ ht16
    refine ⟨raw[t]'htR, loadVal_array hb32 htR hmBlk, ?_⟩
    rw [bswapBits32_eq_bswap32,
        show raw[t]'htR = raw.getD t 0#32 by simp [List.getD, List.getElem?_eq_getElem htR],
        getD_map_bswap32 raw htR, show M.getD t 0#32 = msgWord M t by rw [msgWord]; simp [ht16]]
    obtain ⟨hokW, hmL1⟩ := store_array (t := i32) (i := t) (msgWord M t) hb32 htW hmWrk
    have htK : t < KList.length := KList_length.symm ▸ Nat.lt_trans ht16 (by decide)
    refine ⟨hokW, KList[t]'htK, loadVal_array hb32 htK (by fperm hmL1 :
      (array (t := i32) kptr KList ⋆ (array (t := i32) wptr (workL.set t (msgWord M t)) ⋆
        array (t := i32) st init.toWords ⋆ array (t := i32) blk raw ⋆ R)) _), ?_⟩
    rw [show KList[t]'htK = K t by simp [K, List.getD, List.getElem?_eq_getElem htK]]
    refine sha256Round1K_wp ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) _ ?_
    dsimp only
    have hstNext : round ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) =
        roundsRange M 0 (t + 1) init := by
      rw [roundsRange_add M 0 t 1 init, Nat.zero_add, ← hstL, roundsRange, roundsRange]
    have hinvNext : ∀ s < t + 1, (workL.set t (msgWord M t)).getD s 0#32 = msgWord M s :=
      fun s hs => by
        by_cases hst : s = t
        · subst hst; rw [list_getD_set_eq htW]
        · rw [list_getD_set_ne (Ne.symm hst)]
          exact hinvL s (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hs) hst)
    have ht1Lt : t + 1 < 2 ^ 64 := Nat.lt_trans (Nat.succ_lt_succ ht16) (by decide)
    sym =>
      fsteps_nogrp
      · tactic =>
          rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt ht1Lt,
            show BitVec.toNat (16 : BitVec 64) = 16 from rfl] at hc
          rw [add_u64_nat t (c := 1) 1 ht1Lt rfl]
          exact hL1 (16 - (t + 1)) _ _ (hrem1 ▸ n_sub_lt ht16)
            ⟨t + 1, hc, rfl, rfl, hstNext, workL.set t (msgWord M t),
              by simp [hworkL], hinvNext, by fperm hmL1⟩
      · tactic =>
          rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt ht1Lt,
            show BitVec.toNat (16 : BitVec 64) = 16 from rfl] at hc
          have ht1eq : t + 1 = 16 := eq_of_lt_not_succ_lt ht16 hc
          rw [ht1eq] at hstNext hinvNext
          exact ⟨hstNext, workL.set t (msgWord M t), by simp [hworkL], hinvNext, by fperm hmL1⟩
  · intro _ L1 _ hL1; rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hL1 16 _ m ⟨0, by decide, rfl, rfl, rfl, work0, hwork0Len,
      fun _ h => absurd h (Nat.not_lt_zero _), by fperm hm0⟩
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
  dsimp only [Func.wp, sha256CompressBlocksBody]
  sym =>
    fsteps_nogrp
    · tactic => subst hc; exact hm
    · tactic =>
        have hpos : 0 < nblocks.toNat :=
          Nat.pos_of_ne_zero fun hz => hc (BitVec.eq_of_toNat_eq (by simpa using hz))
        refine wp_loop_break_group
          (fun () mEnd => (array (t := i32) st (compressBlocks nblocks.toNat init bs).toWords ⋆
            Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) mEnd)
          (fun rem (iv, ptr, ()) mL => ∃ i : Nat, i < nblocks.toNat ∧ rem = nblocks.toNat - i ∧
            iv = BitVec.ofNat 64 i ∧ ptr = data + BitVec.ofNat 64 (64 * i) ∧
            (array (t := i32) st (compressBlocks i init bs).toWords ⋆
              Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) mL)
          (fun _ () mEnd hEnd => by dsimp only [Blocks.get_here]; rw [wp_ret]; exact hQ mEnd hEnd)
          ?_
          (fun _ L _ hL =>
            hL nblocks.toNat (0#64, data, ()) m
              ⟨0, hpos, (Nat.sub_zero _).symm, rfl, by simp, hm⟩)
        rintro B L rem ⟨iv, ptr, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, rfl, hmL⟩
        dsimp only [Blocks.get_here]
        have hi1Lt : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hilt nblocks.isLt
        have h64iLe : 64 * i ≤ bs.length := n_mul64_le hilt hnbLe
        have h64i64Le : 64 * i + 64 ≤ bs.length := n_mul64_add64_le hilt hnbLe
        let pfx := bs.take (64 * i); let curBlk := (bs.drop (64 * i)).take 64
        let sfx := bs.drop (64 * (i + 1))
        have hpfxLen : pfx.length = 64 * i := List.length_take_of_le h64iLe
        have hcurLen : curBlk.length = 64 := by
          rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h64i64Le)]
        have hbsSplit : bs = pfx ++ (curBlk ++ sfx) := by
          dsimp only [pfx, curBlk, sfx]
          rw [Nat.mul_succ, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
        have hlenSplit : pfx.length + (curBlk.length + sfx.length) = bs.length := by
          simpa [List.length_append] using (congrArg List.length hbsSplit).symm
        have hEqBs : Eq (bs.At data) = (Eq (curBlk.At (data + BitVec.ofNat 64 (64 * i))) ⋆
            (Eq (pfx.At data) ⋆ Eq (sfx.At (data + BitVec.ofNat 64 (64 * i) + 64#64)))) := by
          conv => lhs; rw [hbsSplit]
          rw [eq_append_At data pfx (curBlk ++ sfx)
                (by rw [List.length_append, hlenSplit]; exact hbsFit),
            hpfxLen,
            eq_append_At (data + BitVec.ofNat 64 (64 * i)) curBlk sfx
              (Nat.le_trans (hlenSplit ▸ Nat.le_add_left _ pfx.length) hbsFit),
            hcurLen]
          sep_perm
        let Rcall := Eq (pfx.At data) ⋆ Eq (sfx.At (data + BitVec.ofNat 64 (64 * i) + 64#64)) ⋆ R
        refine ⟨fun () m1 =>
            (array (t := i32) st (compressBytes (compressBlocks i init bs) curBlk).toWords ⋆
              Eq (curBlk.At (data + BitVec.ofNat 64 (64 * i))) ⋆
              array (t := i32) kptr KList ⋆ region wptr 64 ⋆ Rcall) m1,
          X, hCompW _ mL _ X ⟨compressBlocks i init bs, curBlk, Rcall, hcurLen,
            by rw [hEqBs] at hmL; dsimp only [Rcall]; fperm hmL, fun _ h => h⟩,
          fun () m1 hm1 => ?_, fun _ _ _ _ hx => hx⟩
        have hstStep : compressBytes (compressBlocks i init bs) curBlk =
            compressBlocks (i + 1) init bs := by
          have h1 := compressBlocks_step_left 1 i init bs
          rw [compressBlocks_take_prefix i init bs h64iLe] at h1
          simpa [compressBlocks, curBlk] using h1.symm
        have hmBack : (array (t := i32) st (compressBlocks (i + 1) init bs).toWords ⋆
            Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m1 := by
          rw [hstStep] at hm1; dsimp only [Rcall] at hm1
          have hmRe : (array (t := i32) st (compressBlocks (i + 1) init bs).toWords ⋆
              (Eq (curBlk.At (data + BitVec.ofNat 64 (64 * i))) ⋆
                (Eq (pfx.At data) ⋆ Eq (sfx.At (data + BitVec.ofNat 64 (64 * i) + 64#64)))) ⋆
              array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m1 := by fperm hm1
          rwa [← hEqBs] at hmRe
        have hptrNext : data + BitVec.ofNat 64 (64 * i) + 64#64 =
            data + BitVec.ofNat 64 (64 * (i + 1)) := by
          rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv_add_ofNat_add,
              (Nat.mul_succ 64 i).symm]
        sym =>
          fsteps_nogrp
          · tactic =>
              rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt hi1Lt] at hc
              rw [add_u64_nat i (c := 1) 1 hi1Lt rfl]
              exact hL (nblocks.toNat - (i + 1)) _ _ (hrem ▸ n_sub_lt hilt)
                ⟨i + 1, hc, rfl, rfl, hptrNext, hmBack⟩
          · tactic =>
              rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt hi1Lt] at hc
              rwa [eq_of_lt_not_succ_lt hilt hc] at hmBack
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
  have hsumBnd : acc.length + bs.length < 2 ^ 61 := hbsLen.symm ▸ htotBound
  have haccLt : acc.length < 2 ^ 64 :=
    n_lt2p64_of_2p61 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsumBnd)
  have hbsLt : bs.length < 2 ^ 64 :=
    n_lt2p64_of_2p61 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsumBnd)
  have htotBv : total = BitVec.ofNat 64 acc.length :=
    BitVec.eq_of_toNat_eq (by rw [htotEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haccLt])
  have hlenBv : len = BitVec.ofNat 64 bs.length :=
    BitVec.eq_of_toNat_eq (by rw [hbsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt len.isLt])
  have hEqSbs : Eq (sbs.At data) =
      (Eq (bs.At data) ⋆ Eq (sbsRest.At (data + BitVec.ofNat 64 bs.length))) := by
    conv => lhs; rw [← List.take_append_drop len.toNat sbs]
    exact eq_append_At data bs sbsRest (by
      rw [← List.length_append]; dsimp only [bs, sbsRest]; rw [List.take_append_drop]; exact hsFit)
  let R0 := Eq (sbsRest.At (data + BitVec.ofNat 64 bs.length)) ⋆ R
  have hm0 : (Sha256CtxMem acc ctx ⋆ Eq (bs.At data) ⋆ array (t := i32) kptr KList ⋆ R0) m := by
    rw [hEqSbs] at hm; dsimp only [R0]; fperm hm
  have hQ0 : ∀ m', (Sha256CtxMem (acc ++ bs) ctx ⋆ Eq (bs.At data) ⋆
      array (t := i32) kptr KList ⋆ R0) m' →
      Q (BitVec.ofNat 64 (acc.length + bs.length), ()) m' := fun m' hm' => by
    have hmRe : (Sha256CtxMem (acc ++ bs) ctx ⋆
        (Eq (bs.At data) ⋆ Eq (sbsRest.At (data + BitVec.ofNat 64 bs.length))) ⋆
        array (t := i32) kptr KList ⋆ R) m' := by dsimp only [R0] at hm'; fperm hm'
    rw [← hEqSbs] at hmRe; rw [hbsLen]; exact hQ m' hmRe
  rw [htotBv, hlenBv]; clear hm hQ hEqSbs htotEq hlenLe htotBv hlenBv
  dsimp only [Func.wp, sha256CtxUpdateBody]
  rw [wp_let_add_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]
  rw [wp_let_add_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]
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
    clear hm0; dsimp only [Blocks.get_here]
    rw [wp_let_lshr_eq, wp_let_and_eq, wp_let_shl_eq]
    dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
    simp only [show BitVec.toNat (6 : BitVec 64) % 64 = 6 from rfl]
    let q := bsA.length / 64; let rA := bsA.length % 64
    have hsumABnd : accA.length + bsA.length < 2 ^ 61 := hsumA ▸ hsumBnd
    have hbsALt : bsA.length < 2 ^ 64 :=
      n_lt2p64_of_2p61 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsumABnd)
    have hqLt : q < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hbsALt
    have hrALt : rA < 64 := Nat.mod_lt _ (by decide)
    rw [bv64_lshr6_nat bsA.length hbsALt, bv64_and63_nat bsA.length hbsALt]
    have htailNil : sha256Tail accA = [] :=
      List.eq_nil_of_length_eq_zero (by rw [sha256Tail_length]; exact halA)
    dsimp only [Sha256CtxMem] at hmA; rw [halA, htailNil, ← eq_nil_At (ctx + 32), sep_emp,
        Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hmA
    let RB := region (ctx + 32) 64 ⋆ RA; have hqbv : (BitVec.ofNat 64 q).toNat = q :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt]
    refine stepCompB_wp hCompB (init := sha256Chain accA) hqbv (Nat.mul_div_le _ 64) hbsAFit
      (R := RB) (by dsimp only [RB]; fperm hmA) fun m1 hm1 => ?_
    rw [wp_let_add_eq]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
    rw [bv64_shl6_nat q (Nat.lt_of_le_of_lt (Nat.mul_div_le _ 64) hbsALt)]
    let fullA := bsA.take (64 * q); let tailA := bsA.drop (64 * q)
    have hfullALen : fullA.length = 64 * q := List.length_take_of_le (Nat.mul_div_le _ 64)
    have htailALen : tailA.length = rA := by
      dsimp only [tailA, q, rA]; rw [List.length_drop, n_sub_mul_div]
    have hEqBsA : Eq (bsA.At datA) =
        (Eq (fullA.At datA) ⋆ Eq (tailA.At (datA + BitVec.ofNat 64 (64 * q)))) := by
      conv => lhs; rw [← List.take_append_drop (64 * q) bsA]
      rw [eq_append_At datA fullA tailA (by
            rw [← List.length_append]; dsimp only [fullA, tailA]
            rw [List.take_append_drop]; exact hbsAFit), hfullALen]
    have hreg64 : region (ctx + 32) 64 =
        (region (ctx + 32) rA ⋆ region (ctx + 32 + BitVec.ofNat 64 rA) (64 - rA)) :=
      (region_merge_eq (a := ctx + 32) (n1 := rA) (n2 := 64 - rA) (n := 64)
        (Nat.add_sub_of_le (Nat.le_of_lt hrALt)) (by decide)).symm
    let RC := region (ctx + 32 + BitVec.ofNat 64 rA) (64 - rA) ⋆
      array (t := i32) ctx (compressBlocks q (sha256Chain accA) bsA).toWords ⋆
      Eq (fullA.At datA) ⋆ array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ RA
    have hrbv : (BitVec.ofNat 64 rA).toNat = rA :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hrALt (by decide))]
    refine stepCopy_wp hCopy hrbv (by rw [htailALen]; exact Nat.le_refl _)
      (htailALen ▸ Nat.le_of_lt (Nat.lt_trans hrALt (by decide))) (R := RC)
      (by dsimp only [RB] at hm1; rw [hEqBsA, hreg64] at hm1
          dsimp only [RC, q, rA] at hm1 ⊢; fperm hm1) fun m2 hm2 => ?_
    rw [wp_let_add_eq, wp_ret]; dsimp only [Arg.val, vals, lift2, Prod.fst, Prod.snd]
    rw [List.take_of_length_le (by rw [htailALen]; exact Nat.le_refl _)] at hm2
    rw [add_u64_nat accA.length (c := bsA.length) (BitVec.ofNat 64 bsA.length)
          (n_lt2p64_of_2p61 hsumABnd) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsALt]), hsumA]
    have ⟨hChainEq, hTailEq⟩ := sha256Chain_append_aligned accA bsA halA
    have hmodEq : (accA ++ bsA).length % 64 = rA := by
      rw [List.length_append]; exact n_mod64_add_zero halA
    refine hQ0 m2 (hcA m2 ?_)
    dsimp only [Sha256CtxMem]; rw [hmodEq, hChainEq, hTailEq, hEqBsA]
    dsimp only [RC, tailA, q, rA] at hm2 ⊢; fperm hm2
  · intro JAligned hJ
    rw [wp_let_and_eq, wp_let_cmp_eq, wp_jnz, wp_jump]
    dsimp only [Arg.val, vals, cast_eq, lift2, liftCmp, Ty.hasFloat, Prod.fst, Prod.snd]
    rw [evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne]
    let r := acc.length % 64
    have hrLt : r < 64 := Nat.mod_lt _ (by decide)
    rw [bv64_and63_nat acc.length haccLt]
    by_cases hr0 : r = 0
    · refine ⟨fun _ => ?_, fun hne => absurd (by dsimp [r] at hr0; rw [hr0]; rfl) hne⟩
      exact hJ (BitVec.ofNat 64 acc.length, data, BitVec.ofNat 64 bs.length, ()) m
        ⟨acc, bs, R0, hr0, rfl, rfl, Nat.le_of_lt hbsLt, rfl, rfl, hm0, fun _ h => h⟩
    · have hrNe : BitVec.ofNat 64 r ≠ 0 := fun h => hr0 (by
        have := congrArg BitVec.toNat h
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hrLt (by decide))] at this)
      refine ⟨fun heq => absurd heq hrNe, fun _ => ?_⟩
      let need := 64 - r
      have hneedLt : need < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.sub_le 64 r) (by decide : 64 < 2 ^ 64)
      rw [wp_let_sub_eq, wp_let_cmp_eq, wp_jnz]
      dsimp only [Arg.val, cast_eq, lift2, liftCmp, Ty.hasFloat, Prod.fst, Prod.snd]
      rw [evalBits_uge_eq]
      rw [show (64 : BitVec 64) - BitVec.ofNat 64 r = BitVec.ofNat 64 need from
        bv64_sub_nat 64 r (Nat.le_of_lt hrLt) (by decide)]
      by_cases hcan : need ≤ bs.length
      · rw [bv64_ule_nat need bs.length hneedLt hbsLt, decide_eq_true hcan]
        refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
        rw [wp_let_add_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]
        have hneedBv : (BitVec.ofNat 64 need).toNat = need :=
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hneedLt]
        dsimp only [Sha256CtxMem] at hm0
        let Rfill := array (t := i32) ctx (sha256Chain acc).toWords ⋆
          Eq ((sha256Tail acc).At (ctx + 32)) ⋆ region (ctx + 96) 64 ⋆
          array (t := i32) kptr KList ⋆ R0
        refine stepCopy_wp hCopy hneedBv hcan (Nat.le_of_lt hbsLt) (R := Rfill)
          (by dsimp only [Rfill, need, r]; fperm hm0) fun m1 hm1 => ?_
        let fullBlk := sha256Tail acc ++ bs.take need
        have hfullBlkLen : fullBlk.length = 64 := by
          rw [List.length_append, sha256Tail_length, List.length_take_of_le hcan]
          exact Nat.add_sub_of_le (Nat.le_of_lt hrLt)
        have hEqFull : Eq (fullBlk.At (ctx + 32)) = (Eq ((sha256Tail acc).At (ctx + 32)) ⋆
              Eq ((bs.take need).At (ctx + 32 + BitVec.ofNat 64 r))) := by
          dsimp only [fullBlk]; rw [eq_append_At (ctx + 32) (sha256Tail acc) (bs.take need)
                (by rw [← List.length_append, hfullBlkLen]; decide), sha256Tail_length]
        have hmComp : (array (t := i32) ctx (sha256Chain acc).toWords ⋆ Eq (fullBlk.At (ctx + 32)) ⋆
            array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ (Eq (bs.At data) ⋆ R0)) m1 := by
          dsimp only [Rfill] at hm1; have hm1' : (array (t := i32) ctx (sha256Chain acc).toWords ⋆
              (Eq ((sha256Tail acc).At (ctx + 32)) ⋆
                Eq ((bs.take need).At (ctx + 32 + BitVec.ofNat 64 r))) ⋆
              array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆
              (Eq (bs.At data) ⋆ R0)) m1 := by fperm hm1
          rwa [← hEqFull] at hm1'
        refine stepCompW_wp hCompW (init := sha256Chain acc) hfullBlkLen hmComp fun m2 hm2 => ?_
        rw [wp_let_add_eq, wp_let_add_eq, wp_let_sub_eq, wp_jump]
        dsimp only [Arg.val, vals, lift2, Prod.fst, Prod.snd]
        let acc1 := acc ++ bs.take need; let bs1 := bs.drop need
        have ⟨hal1, hChain1, happ1⟩ := sha256Chain_fill_partial acc bs hcan
        have hacc1Len : acc1.length = acc.length + need := by
          simp [acc1, List.length_take_of_le hcan]
        have hbs1Len : bs1.length = bs.length - need := by simp [bs1]
        have haccNeedLt : acc.length + need < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_left hcan _) (n_lt2p64_of_2p61 hsumBnd)
        rw [add_u64_nat acc.length (c := need) (BitVec.ofNat 64 need) haccNeedLt hneedBv,
            bv64_sub_nat bs.length need hcan hbsLt, ← hacc1Len, ← hbs1Len]
        have htail1Nil : sha256Tail acc1 = [] :=
          List.eq_nil_of_length_eq_zero (by rw [sha256Tail_length]; exact hal1)
        have hEqBs1 : Eq (bs.At data) =
            (Eq ((bs.take need).At data) ⋆ Eq (bs1.At (data + BitVec.ofNat 64 need))) := by
          conv => lhs; rw [← List.take_append_drop need bs]
          rw [eq_append_At data (bs.take need) bs1 (by
                rw [← List.length_append]; dsimp only [bs1]; rw [List.take_append_drop]
                exact Nat.le_of_lt hbsLt),
              List.length_take_of_le hcan]
        have hmReg := sep_bytes_to_region hfullBlkLen (by fperm hm2 : (Eq (fullBlk.At (ctx + 32)) ⋆
            (array (t := i32) ctx (compressBytes (sha256Chain acc) fullBlk).toWords ⋆
              array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ Eq (bs.At data) ⋆ R0)) m2)
        have hmCtx1 : (Sha256CtxMem acc1 ctx ⋆ Eq (bs1.At (data + BitVec.ofNat 64 need)) ⋆
            array (t := i32) kptr KList ⋆ (Eq ((bs.take need).At data) ⋆ R0)) m2 := by
          dsimp only [Sha256CtxMem]; rw [hal1, htail1Nil, ← eq_nil_At (ctx + 32), sep_emp,
              Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hChain1.symm, hEqBs1] at hmReg; fperm hmReg
        exact hJ _ m2 ⟨acc1, bs1, Eq ((bs.take need).At data) ⋆ R0, hal1, rfl, rfl,
          hbs1Len ▸ Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt hbsLt),
          by rw [hacc1Len, hbs1Len, Nat.add_assoc, Nat.add_sub_of_le hcan],
          happ1.symm, hmCtx1, fun m3 hm3 => by
            rw [← happ1.symm]; have hm3' : (Sha256CtxMem (acc1 ++ bs1) ctx ⋆
                (Eq ((bs.take need).At data) ⋆ Eq (bs1.At (data + BitVec.ofNat 64 need))) ⋆
                array (t := i32) kptr KList ⋆ R0) m3 := by fperm hm3
            rwa [← hEqBs1] at hm3'⟩
      · rw [bv64_ule_nat need bs.length hneedLt hbsLt, decide_eq_false hcan]
        refine ⟨fun hfalse => Bool.noConfusion hfalse, fun _ => ?_⟩
        rw [wp_let_add_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]
        have hbsLtNeed : bs.length < need := Nat.lt_of_not_le hcan
        have hrBsLt64 : r + bs.length < 64 := by
          have := Nat.add_lt_add_left hbsLtNeed r
          rwa [Nat.add_sub_of_le (Nat.le_of_lt hrLt)] at this
        have hbsBv : (BitVec.ofNat 64 bs.length).toNat = bs.length :=
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsLt]
        dsimp only [Sha256CtxMem] at hm0
        have hregSplit : region (ctx + 32 + BitVec.ofNat 64 r) (64 - r) =
            (region (ctx + 32 + BitVec.ofNat 64 r) bs.length ⋆
              region (ctx + 32 + BitVec.ofNat 64 (r + bs.length)) (64 - (r + bs.length))) := by
          have hs := (region_merge_eq (a := ctx + 32 + BitVec.ofNat 64 r)
            (n1 := bs.length) (n2 := 64 - (r + bs.length)) (n := 64 - r)
            (by rw [← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_of_lt hbsLtNeed)])
            (Nat.le_trans (Nat.sub_le 64 r) (by decide))).symm
          rwa [bv_add_ofNat_add] at hs
        let Rshort := region (ctx + 32 + BitVec.ofNat 64 (r + bs.length)) (64 - (r + bs.length)) ⋆
          array (t := i32) ctx (sha256Chain acc).toWords ⋆
          Eq ((sha256Tail acc).At (ctx + 32)) ⋆ region (ctx + 96) 64 ⋆
          array (t := i32) kptr KList ⋆ R0
        refine stepCopy_wp hCopy (n := bs.length) hbsBv (Nat.le_refl _) (Nat.le_of_lt hbsLt)
          (R := Rshort)
          (by rw [show acc.length % 64 = r from rfl, hregSplit] at hm0
              dsimp only [Rshort, r] at hm0 ⊢; fperm hm0) fun m1 hm1 => ?_
        rw [wp_let_add_eq, wp_ret]; dsimp only [Arg.val, vals, lift2, Prod.fst, Prod.snd]
        rw [List.take_of_length_le (Nat.le_refl _)] at hm1
        rw [add_u64_nat acc.length (c := bs.length) (BitVec.ofNat 64 bs.length)
          (n_lt2p64_of_2p61 hsumBnd) hbsBv]
        have ⟨hChainS, hTailS⟩ := sha256Chain_append_short acc bs hrBsLt64
        have hmodS : (acc ++ bs).length % 64 = r + bs.length := by
          rw [List.length_append]; exact n_mod64_short hrBsLt64
        have hEqTailS : Eq ((sha256Tail (acc ++ bs)).At (ctx + 32)) =
            (Eq ((sha256Tail acc).At (ctx + 32)) ⋆ Eq (bs.At (ctx + 32 + BitVec.ofNat 64 r))) := by
          rw [hTailS, eq_append_At (ctx + 32) (sha256Tail acc) bs
                (by rw [sha256Tail_length]; exact Nat.le_of_lt (Nat.lt_trans hrBsLt64 (by decide))),
            sha256Tail_length]
        refine hQ0 m1 ?_
        dsimp only [Sha256CtxMem]; rw [hmodS, hChainS, hEqTailS]
        dsimp only [Rshort] at hm1; fperm hm1
public theorem store_region1_u8 {p : BitVec 64} (b : UInt8) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1 ⋆ R) m) :
    storeOk m i8 p ∧ (Eq ([b].At p) ⋆ R) (storeMem m i8 p b.toBitVec) := by
  obtain ⟨bs1, hbs1, hm1⟩ := region_sep_elim hm
  rcases bs1 with _ | ⟨b0, _ | _⟩ <;> simp at hbs1
  obtain ⟨hok, hm'⟩ := store_u8_At (i := 0) b.toBitVec (by simp) (by simp) hm1
  rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at hok hm'; exact ⟨hok, hm'⟩
private theorem sha256CtxMem_nil (ctx : BitVec 64) :
    Sha256CtxMem [] ctx = (array (t := i32) ctx H0.toWords ⋆
      region (ctx + 32) 64 ⋆ region (ctx + 96) 64) := by
  dsimp only [Sha256CtxMem]
  rw [show sha256Chain [] = H0 from rfl, show sha256Tail [] = [] from rfl,
      show ([] : List UInt8).length % 64 = 0 from rfl, ← eq_nil_At (ctx + 32),
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  sep_perm
private theorem collapse_ctx160 {ctx : BitVec 64} {stW : List Word} {blkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hst : stW.length = 8) (hblk : blkBs.length = 64)
    (hm : (array (t := i32) ctx stW ⋆ Eq (blkBs.At (ctx + 32)) ⋆ region (ctx + 96) 64 ⋆ R) m) :
    (region ctx 160 ⋆ R) m := by
  have h1 := sep_array_to_region (t := i32) (n := 32) (by rw [hst]; rfl) (by decide)
    (by fperm hm : (array (t := i32) ctx stW ⋆
      (Eq (blkBs.At (ctx + 32)) ⋆ region (ctx + 96) 64 ⋆ R)) m)
  have h2 := sep_bytes_to_region hblk (by fperm h1 :
    (Eq (blkBs.At (ctx + 32)) ⋆ (region ctx 32 ⋆ region (ctx + 96) 64 ⋆ R)) m)
  have h3 : ((region ctx 32 ⋆ region (ctx + BitVec.ofNat 64 32) 64) ⋆
      (region (ctx + 96) 64 ⋆ R)) m := by fperm h2
  rw [region_merge_eq (n := 96) rfl (by decide)] at h3
  have h4 : ((region ctx 96 ⋆ region (ctx + BitVec.ofNat 64 96) 64) ⋆ R) m := by fperm h3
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
    BitVec.eq_of_toNat_eq (by rw [htotEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (n_lt2p64_of_2p61 haccLt)])]
  let r := acc.length % 64; let tail := sha256Tail acc
  let lenBytes := u64ToBEBytes (acc.length * 8)
  have htailLen : tail.length = r := sha256Tail_length acc
  have hrLt : r < 64 := Nat.mod_lt _ (by decide)
  have hrLe63 : r ≤ 63 := Nat.lt_succ_iff.mp hrLt
  have h63subLt : 63 - r < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le 63 r) (by decide)
  dsimp only [Func.wp, sha256CtxFinalBody]
  simp only [wp_let_add_eq, wp_let_and_eq, wp_let_shl_eq, wp_let_bswap_eq, wp_let_cmp_eq,
    wp_let_sub_eq, wp_store, wp_jnz, Arg.val, cast_eq, lift1, lift2, liftCmp,
    evalBits_ult_eq]
  rw [bv64_and63_nat acc.length (n_lt2p64_of_2p61 haccLt),
      show BitVec.toNat (3 : BitVec 64) % 64 = 3 from rfl,
      bv64_shl3_eq_mul8 haccLt]
  dsimp only [Sha256CtxMem] at hm; have hreg1 : region (ctx + 32 + BitVec.ofNat 64 r) (64 - r) =
      (region (ctx + 32 + BitVec.ofNat 64 r) 1 ⋆
        region (ctx + 32 + BitVec.ofNat 64 r + 1) (63 - r)) :=
    (region_merge_eq (a := ctx + 32 + BitVec.ofNat 64 r) (n1 := 1) (n2 := 63 - r) (n := 64 - r)
      (by rw [Nat.add_comm 1, ← Nat.sub_add_comm hrLe63])
      (Nat.le_trans (Nat.sub_le 64 r) (by decide))).symm
  rw [show acc.length % 64 = r from rfl, show sha256Tail acc = tail from rfl, hreg1] at hm
  obtain ⟨hok80, hm1⟩ := store_region1_u8 0x80 (by fperm hm :
    (region (ctx + 32 + BitVec.ofNat 64 r) 1 ⋆
      (region out 32 ⋆ array (t := i32) ctx (sha256Chain acc).toWords ⋆
        Eq (tail.At (ctx + 32)) ⋆ region (ctx + 32 + BitVec.ofNat 64 r + 1) (63 - r) ⋆
        region (ctx + 96) 64 ⋆ array (t := i32) kptr KList ⋆ R)) m)
  rw [show (0x80 : UInt8).toBitVec = 128 from rfl] at hm1
  clear hm hreg1 htotEq
  refine ⟨hok80, ?_⟩
  rw [bv64_ult_const_decide r (k := 56) 56 (Nat.lt_trans hrLt (by decide)) rfl]
  have hstream := sha256_eq_stream_final acc; dsimp only at hstream
  rw [show (sha256Tail acc).length = r from htailLen,
      show sha256Tail acc = tail from rfl] at hstream
  let bitBe := bswapBits (BitVec.ofNat 64 (acc.length * 8))
  have hbitBytes : Int.toBytes 8 bitBe.toInt = lenBytes := by
    dsimp only [bitBe, lenBytes]
    rw [int_toBytes8_bswapBits, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right haccLt (by decide : 0 < 8))]
  have hr1L : (tail ++ [0x80]).length = r + 1 := by simp [htailLen]
  have hr1Le : r + 1 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans (Nat.succ_lt_succ hrLt) (by decide))
  by_cases hr56 : r < 56
  · rw [decide_eq_true hr56]; refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
    have hrLe55 : r ≤ 55 := Nat.lt_succ_iff.mp hr56
    rw [show (55 : BitVec 64) = BitVec.ofNat 64 55 from rfl,
        show acc.length % 64 = r from rfl, bv64_sub_nat 55 r hrLe55 (by decide)]
    have hz1Bv : (BitVec.ofNat 64 (55 - r)).toNat = 55 - r := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 55 r) (by decide))]
    have hr1_55 : r + 1 + (55 - r) = 56 := by
      rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc, Nat.add_sub_of_le hrLe55]
    have hreg55 : region (ctx + 32 + BitVec.ofNat 64 r + 1) (63 - r) =
        (region (ctx + 32 + BitVec.ofNat 64 r + 1) (55 - r) ⋆ region (ctx + 32 + 56) 8) := by
      have hs := (region_merge_eq (a := ctx + 32 + BitVec.ofNat 64 r + 1)
        (n1 := 55 - r) (n2 := 8) (n := 63 - r)
        (Nat.sub_add_comm hrLe55).symm (Nat.le_of_lt h63subLt)).symm
      have hp56 : ctx + 32 + BitVec.ofNat 64 r + 1 + BitVec.ofNat 64 (55 - r) = ctx + 32 + 56 := by
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_add_ofNat_add (ctx + 32) r 1,
            bv_add_ofNat_add (ctx + 32) (r + 1) (55 - r), hr1_55]; rfl
      rwa [hp56] at hs
    rw [hreg55] at hm1
    refine stepMemzero_wp hZero hz1Bv
      (R := region (ctx + 32 + 56) 8 ⋆ Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆
        Eq (tail.At (ctx + 32)) ⋆ region out 32 ⋆ array (t := i32) ctx (sha256Chain acc).toWords ⋆
        region (ctx + 96) 64 ⋆ array (t := i32) kptr KList ⋆ R) (by fperm hm1) fun m2 hm2 => ?_
    clear hm1 hreg55; rw [wp_store]; dsimp only [Arg.val]
    obtain ⟨hokLen, hm3⟩ := store_region_u64_bytes bitBe (by fperm hm2 : (region (ctx + 32 + 56) 8 ⋆
        (Eq ((List.replicate (55 - r) 0).At (ctx + 32 + BitVec.ofNat 64 r + 1)) ⋆
          Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆ Eq (tail.At (ctx + 32)) ⋆
          region out 32 ⋆ array (t := i32) ctx (sha256Chain acc).toWords ⋆
          region (ctx + 96) 64 ⋆ array (t := i32) kptr KList ⋆ R)) m2)
    clear hm2; rw [hbitBytes] at hm3; refine ⟨hokLen, ?_⟩
    let finBlk := tail ++ [0x80] ++ List.replicate (55 - r) 0 ++ lenBytes
    have h56L : (tail ++ [0x80] ++ List.replicate (55 - r) 0).length = 56 := by
      rw [List.length_append, hr1L, List.length_replicate]; exact hr1_55
    have hfinLen : finBlk.length = 64 := by
      dsimp only [finBlk]; rw [List.length_append, h56L, u64ToBEBytes_length]
    have hEqFin : Eq (finBlk.At (ctx + 32)) =
        (Eq (tail.At (ctx + 32)) ⋆ Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆
          Eq ((List.replicate (55 - r) 0).At (ctx + 32 + BitVec.ofNat 64 r + 1)) ⋆
          Eq (lenBytes.At (ctx + 32 + 56))) := by
      dsimp only [finBlk]
      rw [eq_append_At (ctx + 32) (tail ++ [0x80] ++ List.replicate (55 - r) 0) lenBytes
            (by rw [h56L, u64ToBEBytes_length]; decide), h56L,
          eq_append_At (ctx + 32) (tail ++ [0x80]) (List.replicate (55 - r) 0)
            (by rw [hr1L, List.length_replicate, hr1_55]; decide), hr1L,
          show ctx + 32 + BitVec.ofNat 64 (r + 1) = ctx + 32 + BitVec.ofNat 64 r + 1 by
            rw [← bv_add_ofNat_add]; rfl,
          eq_append_At (ctx + 32) tail [0x80] (by simpa [htailLen] using hr1Le), htailLen]; rfl
    refine stepCompW_wp hCompW (init := sha256Chain acc) hfinLen (R := region out 32 ⋆ R)
      (by rw [hEqFin]; fperm hm3) fun m4 hm4 => ?_
    clear hm3 hEqFin
    rw [show compressBytes (sha256Chain acc) finBlk = sha256 acc by
      rw [hstream, ite_eq_left hr56]] at hm4
    sym =>
      fcall! hStoreBe
      fsteps
      tactic =>
        rename_i m5
        have hFin := collapse_ctx160 (State.toWords_length _) hfinLen
          (by fperm [bytes] :
            (array (t := i32) ctx (sha256 acc).toWords ⋆ Eq (finBlk.At (ctx + 32)) ⋆
            region (ctx + 96) 64 ⋆ (Eq ((sha256 acc).toBEBytes.At out) ⋆
              array (t := i32) kptr KList ⋆ R)) m5)
        dsimp only [sha256Digest]; fperm [bytes] hFin
  · rw [decide_eq_false hr56]; refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    rw [show (63 : BitVec 64) = BitVec.ofNat 64 63 from rfl,
        show acc.length % 64 = r from rfl, bv64_sub_nat 63 r hrLe63 (by decide)]
    have hz2Bv : (BitVec.ofNat 64 (63 - r)).toNat = 63 - r :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h63subLt]
    have hr1_63 : r + 1 + (63 - r) = 64 := by
      rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc, Nat.add_sub_of_le hrLe63]
    refine stepMemzero_wp hZero hz2Bv
      (R := Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆ Eq (tail.At (ctx + 32)) ⋆
        region out 32 ⋆ array (t := i32) ctx (sha256Chain acc).toWords ⋆
        region (ctx + 96) 64 ⋆ array (t := i32) kptr KList ⋆ R) (by fperm hm1) fun m2 hm2 => ?_
    clear hm1; let blk1 := tail ++ [0x80] ++ List.replicate (63 - r) 0
    have hblk1Len : blk1.length = 64 := by
      dsimp only [blk1]; rw [List.length_append, hr1L, List.length_replicate]; exact hr1_63
    have hEqBlk1 : Eq (blk1.At (ctx + 32)) =
        (Eq (tail.At (ctx + 32)) ⋆ Eq ([0x80].At (ctx + 32 + BitVec.ofNat 64 r)) ⋆
          Eq ((List.replicate (63 - r) 0).At (ctx + 32 + BitVec.ofNat 64 r + 1))) := by
      dsimp only [blk1]; rw [eq_append_At (ctx + 32) (tail ++ [0x80]) (List.replicate (63 - r) 0)
            (by rw [hr1L, List.length_replicate, hr1_63]; decide), hr1L,
          show ctx + 32 + BitVec.ofNat 64 (r + 1) = ctx + 32 + BitVec.ofNat 64 r + 1 by
            rw [← bv_add_ofNat_add]; rfl,
          eq_append_At (ctx + 32) tail [0x80] (by simpa [htailLen] using hr1Le), htailLen]
    refine stepCompW_wp hCompW (init := sha256Chain acc) hblk1Len (R := region out 32 ⋆ R)
      (by rw [hEqBlk1]; fperm hm2) fun m3 hm3 => ?_
    clear hm2 hEqBlk1; let st1 := compressBytes (sha256Chain acc) blk1
    have hmReg64 := sep_bytes_to_region hblk1Len (by fperm hm3 :
      (Eq (blk1.At (ctx + 32)) ⋆ (array (t := i32) ctx st1.toWords ⋆
        array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ region out 32 ⋆ R)) m3)
    clear hm3
    rw [(region_merge_eq (a := ctx + 32) (n1 := 56) (n2 := 8) (n := 64) rfl (by decide)).symm]
      at hmReg64
    refine stepMemzero_wp hZero (n := 56) rfl
      (R := region (ctx + 32 + 56) 8 ⋆ array (t := i32) ctx st1.toWords ⋆
        array (t := i32) kptr KList ⋆ region (ctx + 96) 64 ⋆ region out 32 ⋆ R)
      (by fperm hmReg64) fun m4 hm4 => ?_
    clear hmReg64; rw [wp_store]; dsimp only [Arg.val]
    obtain ⟨hokLen2, hm5⟩ := store_region_u64_bytes bitBe (by fperm hm4 :
      (region (ctx + 32 + 56) 8 ⋆ (Eq ((List.replicate 56 0).At (ctx + 32)) ⋆
        array (t := i32) ctx st1.toWords ⋆ array (t := i32) kptr KList ⋆
        region (ctx + 96) 64 ⋆ region out 32 ⋆ R)) m4)
    clear hm4; rw [hbitBytes] at hm5; refine ⟨hokLen2, ?_⟩
    let blk2 := List.replicate 56 0 ++ lenBytes
    have hblk2Len : blk2.length = 64 := by simp [blk2, lenBytes, u64ToBEBytes_length]
    have hEqBlk2 : Eq (blk2.At (ctx + 32)) =
        (Eq ((List.replicate 56 0).At (ctx + 32)) ⋆ Eq (lenBytes.At (ctx + 32 + 56))) := by
      dsimp only [blk2]; rw [eq_append_At (ctx + 32) (List.replicate 56 0) lenBytes
            (by simp [lenBytes, u64ToBEBytes_length]), List.length_replicate]; rfl
    refine stepCompW_wp hCompW (init := st1) hblk2Len (R := region out 32 ⋆ R)
      (by rw [hEqBlk2]; fperm hm5) fun m6 hm6 => ?_
    clear hm5 hEqBlk2
    rw [show compressBytes st1 blk2 = sha256 acc by rw [hstream, ite_eq_right hr56]] at hm6
    sym =>
      fcall! hStoreBe
      fsteps
      tactic =>
        rename_i m7
        have hFin := collapse_ctx160 (State.toWords_length _) hblk2Len
          (by fperm [bytes] : (array (t := i32) ctx (sha256 acc).toWords ⋆ Eq (blk2.At (ctx + 32)) ⋆
            region (ctx + 96) 64 ⋆ (Eq ((sha256 acc).toBEBytes.At out) ⋆
              array (t := i32) kptr KList ⋆ R)) m7)
        dsimp only [sha256Digest]; fperm [bytes] hFin
private theorem initCtx_of_initIv {Γ : Env}
    (h : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X) :
    ∀ xs m Q X, (fun (ctx, ()) m Q (_ : XPost) => ∃ R, (region ctx 160 ⋆ R) m ∧
      ∀ m', (Sha256CtxMem [] ctx ⋆ R) m' → Q () m') xs m Q X →
      Γ "sha256_init_iv" [i64] [] xs m Q X := by
  rintro ⟨ctx, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  rw [show (160 : Nat) = 32 + (64 + 64) from rfl, region_split (by decide),
    region_split (by decide), bv_add_ofNat_add] at hm
  simp only [Nat.reduceAdd] at hm
  exact h _ m Q X ⟨region (ctx + 32) 64 ⋆ region (ctx + 96) 64 ⋆ R, by fperm hm,
    fun m' hm' => hQ m' (by rw [sha256CtxMem_nil]; fperm hm')⟩
public theorem stepInitCtx_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hInitIv : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X)
    {ctx : BitVec 64} (R : Mem 64 → Prop) {k : Tup Val [] → Expr Val Cont rs}
    (hm : (region ctx 160 ⋆ R) m)
    (hk : ∀ m', (Sha256CtxMem [] ctx ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sha256_init_iv" (as := [i64]) (bs := []) (.var ctx, ()) k) m :=
  stepCall (fun () m' => (Sha256CtxMem [] ctx ⋆ R) m')
    (initCtx_of_initIv hInitIv _ m _ X ⟨R, hm, fun _ h => h⟩) (fun () => hk)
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
private theorem xorPad_of {Γ : Env}
    (h : ∀ xs m Q X, hmacXorPad64Spec xs m Q X → Γ "hmac_xor_pad64" [i64, i64, i64] [] xs m Q X)
    (pad : UInt8) {w : BitVec 64} (hw : w = repByteWord64 pad) :
    ∀ xs m Q X, (fun (dst, src, pw, ()) m Q (_ : XPost) =>
      ∃ (sbs : List UInt8) (R : Mem 64 → Prop), pw = w ∧ sbs.length = 64 ∧
        (region dst 64 ⋆ Eq (sbs.At src) ⋆ R) m ∧
        ∀ m', (Eq ((xorPad sbs pad).At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → Q () m') xs m Q X →
      Γ "hmac_xor_pad64" [i64, i64, i64] [] xs m Q X :=
  fun ⟨_, _, _, ⟨⟩⟩ _ _ _ ⟨s, R, hp, hl, hm, hQ⟩ => h _ _ _ _ ⟨s, pad, R, hp.trans hw, hl, hm, hQ⟩
private theorem xorPadOw_of {Γ : Env}
    (h : ∀ xs m Q X, hmacXorPad64Spec xs m Q X → Γ "hmac_xor_pad64" [i64, i64, i64] [] xs m Q X)
    (pad : UInt8) {w : BitVec 64} (hw : w = repByteWord64 pad) :
    ∀ xs m Q X, (fun (dst, src, pw, ()) m Q (_ : XPost) =>
      ∃ (old sbs : List UInt8) (R : Mem 64 → Prop), pw = w ∧ old.length = 64 ∧ sbs.length = 64 ∧
        (Eq (old.At dst) ⋆ Eq (sbs.At src) ⋆ R) m ∧
        ∀ m', (Eq ((xorPad sbs pad).At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → Q () m') xs m Q X →
      Γ "hmac_xor_pad64" [i64, i64, i64] [] xs m Q X :=
  fun ⟨dst, src, _, ⟨⟩⟩ m _ _ ⟨o, s, R, hp, ho, hs, hm, hQ⟩ =>
    h _ _ _ _ ⟨s, pad, R, hp.trans hw, hs,
      by have hr := sep_bytes_to_region ho (by fperm hm : (Eq (o.At dst) ⋆ (Eq (s.At src) ⋆ R)) m)
         fperm hr,
      hQ⟩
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
  rintro ⟨out, msg, mlen, kptr, ctx, ⟨⟩⟩ m Q X ⟨bs, R, hmlen, hbsLt, hm, hQ⟩
  have hInitCtx := initCtx_of_initIv hInitIv
  have htk : [] ++ bs.take mlen.toNat = bs := by
    rw [hmlen, List.nil_append, List.take_of_length_le (Nat.le_refl _)]
  have htot : (BitVec.ofNat 64 (([] : List UInt8).length + mlen.toNat)).toNat =
      ([] ++ bs.take mlen.toNat).length := by
    rw [htk, List.length, Nat.zero_add, hmlen, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (n_lt2p64_of_2p61 hbsLt)]
  unfold Func.wp sha256HashKBody
  sym =>
    fcall! hInitCtx
    fcall! hUpdate
    fcall! hFinal
    fsteps
    tactic => rw [htk] at *; fperm [bytes]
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
  rintro ⟨out, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  have hwkSplit : region work sha256WorkBytes = (region work 256 ⋆ region (work + 256) 160) :=
    (region_merge_eq (a := work) (n1 := 256) (n2 := 160) (n := sha256WorkBytes)
      rfl (by decide)).symm
  dsimp only [Func.wp, sha256HashBody, sha256HashSpec] at hspec ⊢
  by_cases hok : mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec; rcases hspec with ⟨bs, R, hmlen, hm, hQ⟩
    have hnb : (BitVec.ofNat 64 maxMsgBytes).ule mlen = false := bv64_ule_maxMsg_false hok
    have hbsLt : bs.length < 2 ^ 61 := Nat.lt_trans (hmlen ▸ hok) (by decide)
    rw [hwkSplit] at hm
    sym =>
      fsteps
      fcall! hInitK
      fsteps
      fcall! hHashK
      tactic =>
        rename_i m2
        have hmRegK := sep_array_to_region (t := i32) (n := 256) (by rw [KList_length]; rfl)
          (by decide) (by fperm [bytes] : (array (t := i32) work KList ⋆
            (region (work + 256) 160 ⋆ Eq ((sha256Digest bs).At out) ⋆ Eq (bs.At msg) ⋆ R)) m2)
        refine stepMemzero_wp hZero (n := sha256WorkBytes) rfl
          (R := Eq ((sha256Digest bs).At out) ⋆ Eq (bs.At msg) ⋆ R)
          (by rw [hwkSplit]; fperm hmRegK) fun m3 hm3 => ?_
        rw [wp_ret]; exact hQ m3 (by fperm hm3)
  · rw [ite_eq_right hok] at hspec
    sym => fsteps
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
  rintro ⟨kblk, key, klen, kptr, ctx, ⟨⟩⟩ m Q X ⟨kbs, R, hklen, hkLt, hm, hQ⟩
  dsimp only [Func.wp, hmacNormKeyBody]
  refine stepMemzero_wp hZero (n := 64) rfl
    (R := Eq (kbs.At key) ⋆ array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R)
    (by fperm hm) fun m1 hm1 => ?_
  sym =>
    fsteps
    · tactic =>
        have hlong : 64 < kbs.length := by simpa [hklen] using hc
        have hEq64 : Eq ((List.replicate 64 (0 : UInt8)).At kblk) =
            (Eq ((List.replicate 32 0).At kblk) ⋆ Eq ((List.replicate 32 0).At (kblk + 32))) :=
          eq_append_At kblk (List.replicate 32 0) (List.replicate 32 0) (by decide)
        rw [hEq64] at hm1
        have hmR := sep_bytes_to_region (n := 32) List.length_replicate (by fperm hm1 :
          (Eq ((List.replicate 32 0).At kblk) ⋆ (Eq ((List.replicate 32 0).At (kblk + 32)) ⋆
            Eq (kbs.At key) ⋆ array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R)) m1)
        sym =>
          fcall! hHashK
          fsteps
          tactic =>
            rw [show hmacNormalizeKey kbs = sha256Digest kbs ++ List.replicate 32 0 by
                  simp [hmacNormalizeKey, hlong, sha256Digest_length],
                eq_append_At kblk _ _ (by simp [sha256Digest_length]), sha256Digest_length]
            fperm [bytes]
    · tactic =>
        have hshort : ¬ 64 < kbs.length := by simpa [hklen] using hc
        have hkle64 : kbs.length ≤ 64 := Nat.not_lt.mp hshort
        have hEqSp : Eq ((List.replicate 64 (0 : UInt8)).At kblk) =
            (Eq ((List.replicate kbs.length 0).At kblk) ⋆
              Eq ((List.replicate (64 - kbs.length) 0).At
                (kblk + BitVec.ofNat 64 kbs.length))) := by
          conv => lhs; rw [show List.replicate 64 (0 : UInt8) =
            List.replicate kbs.length 0 ++ List.replicate (64 - kbs.length) 0 by
            rw [← rep_add_u8, Nat.add_sub_of_le hkle64]]
          rw [eq_append_At kblk _ _
            (by rw [List.length_replicate, List.length_replicate, Nat.add_sub_of_le hkle64]
                decide),
            List.length_replicate]
        rw [hEqSp] at hm1
        have hmR := sep_bytes_to_region (n := kbs.length) List.length_replicate (by fperm hm1 :
          (Eq ((List.replicate kbs.length 0).At kblk) ⋆
            (Eq ((List.replicate (64 - kbs.length) 0).At (kblk + BitVec.ofNat 64 kbs.length)) ⋆
              Eq (kbs.At key) ⋆ array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R)) m1)
        refine stepCopy_wp hCopy hklen (Nat.le_refl _) (n_le2p64_of_2p61 hkLt)
          (R := Eq ((List.replicate (64 - kbs.length) 0).At (kblk + BitVec.ofNat 64 kbs.length)) ⋆
            array (t := i32) kptr KList ⋆ region ctx 160 ⋆ R) (by fperm hmR) fun m2 hm2 => ?_
        rw [wp_ret]; rw [List.take_of_length_le (Nat.le_refl _)] at hm2; refine hQ m2 ?_
        rw [show hmacNormalizeKey kbs = kbs ++ List.replicate (64 - kbs.length) 0 by
              simp [hmacNormalizeKey, hshort],
          eq_append_At kblk kbs _ (by rw [List.length_replicate, Nat.add_sub_of_le hkle64]; decide)]
        fperm hm2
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
  rintro ⟨out, opad, idig, kptr, ctx, ⟨⟩⟩ m Q X ⟨opadBs, idigBs, R, hopLen, hidLen, hm, hQ⟩
  have hInitCtx := initCtx_of_initIv hInitIv
  have htk1 : [] ++ opadBs.take (64#64).toNat = opadBs := by
    rw [List.nil_append]; exact List.take_of_length_le (by simp [hopLen])
  have htk2 : ([] ++ opadBs.take (64#64).toNat) ++ idigBs.take (32#64).toNat =
      opadBs ++ idigBs := by rw [htk1, List.take_of_length_le (by simp [hidLen])]
  have htot1 : (BitVec.ofNat 64 (([] : List UInt8).length + (64#64).toNat)).toNat =
      ([] ++ opadBs.take (64#64).toNat).length := by rw [htk1, hopLen]; rfl
  have htot2 : (BitVec.ofNat 64 (([] ++ opadBs.take (64#64).toNat).length +
      (32#64).toNat)).toNat = (([] ++ opadBs.take (64#64).toNat) ++
        idigBs.take (32#64).toNat).length := by
    rw [htk2, htk1, List.length_append, hopLen, hidLen]; rfl
  unfold Func.wp hmacOuterHashBody
  sym =>
    fcall! hInitCtx; fcall! hUpdate; fcall! hUpdate; fcall! hFinal; fsteps
    tactic =>
      have ho64 : opadBs.take 64 = opadBs := List.take_of_length_le (Nat.le_of_eq hopLen)
      have hi32 : idigBs.take 32 = idigBs := List.take_of_length_le (Nat.le_of_eq hidLen)
      try simp only [show (64 : Val i64).toNat = 64 from rfl,
        show (32 : Val i64).toNat = 32 from rfl, show (64#64).toNat = 64 from rfl,
        show (32#64).toNat = 32 from rfl, List.nil_append, ho64, hi32] at *
      fperm [bytes]
private theorem split_work576 (work : BitVec 64) :
    region work hmacWorkBytes = (region work 256 ⋆ region (work + 256) 160 ⋆
      region (work + 416) 64 ⋆ region (work + 480) 64 ⋆ region (work + 544) 32) := by
  rw [show hmacWorkBytes = 256 + (160 + (64 + (64 + 32))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add]
  simp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm
private theorem collapse_work576 {w : BitVec 64} {k0 op idg : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hk : k0.length = 64) (ho : op.length = 64) (hi : idg.length = 32)
    (hm : ((array (t := i32) w KList ⋆ region (w + 256) 160 ⋆ Eq (k0.At (w + 416)) ⋆
      Eq (op.At (w + 480)) ⋆ Eq (idg.At (w + 544))) ⋆ R) m) :
    (region w hmacWorkBytes ⋆ R) m := by
  refine sep_mono (fun f hf => ?_) hm; rw [split_work576 w]
  have c1 := sep_array_to_region (t := i32) (n := 256) (by rw [KList_length]; rfl) (by decide)
    (by fperm hf : (array (t := i32) w KList ⋆ (region (w + 256) 160 ⋆ Eq (k0.At (w + 416)) ⋆
      Eq (op.At (w + 480)) ⋆ Eq (idg.At (w + 544)))) f)
  have c2 := sep_bytes_to_region hk (by fperm c1 : (Eq (k0.At (w + 416)) ⋆
    (region w 256 ⋆ region (w + 256) 160 ⋆ Eq (op.At (w + 480)) ⋆ Eq (idg.At (w + 544)))) f)
  have c3 := sep_bytes_to_region ho (by fperm c2 : (Eq (op.At (w + 480)) ⋆
    (region w 256 ⋆ region (w + 256) 160 ⋆ region (w + 416) 64 ⋆ Eq (idg.At (w + 544)))) f)
  have c4 := sep_bytes_to_region hi (by fperm c3 : (Eq (idg.At (w + 544)) ⋆
    (region w 256 ⋆ region (w + 256) 160 ⋆ region (w + 416) 64 ⋆ region (w + 480) 64)) f)
  fperm c4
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
  rintro ⟨out, key, klen, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hmacSha256Body, hmacSha256Spec] at hspec ⊢
  by_cases hok : klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec; rcases hspec with ⟨kbs, mbs, R, hklen, hmlen, hm, hQ⟩
    rw [split_work576 work] at hm
    have hkNb : (BitVec.ofNat 64 maxMsgBytes).ule klen = false := bv64_ule_maxMsg_false hok.1
    have hmNb : (BitVec.ofNat 64 maxMsgBytes).ule mlen = false := bv64_ule_maxMsg_false hok.2
    have hkLt : kbs.length < 2 ^ 61 := Nat.lt_trans (hklen ▸ hok.1) (by decide)
    have hmLt : mbs.length < 2 ^ 60 := hmlen ▸ hok.2
    have h64mLt : 64 + mbs.length < 2 ^ 61 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmLt 64) (by decide)
    have hk0Len : (hmacNormalizeKey kbs).length = 64 := hmacNormalizeKey_length kbs
    let ipadBs := xorPad (hmacNormalizeKey kbs) 0x36
    have hipadLen : ipadBs.length = 64 := by dsimp [ipadBs]; rw [xorPad_length, hk0Len]
    have hopadLen : (xorPad (hmacNormalizeKey kbs) 0x5c).length = 64 := by
      rw [xorPad_length, hk0Len]
    have htk1 : [] ++ ipadBs.take (64#64).toNat = ipadBs := by
      rw [List.nil_append]; exact List.take_of_length_le (by simp [hipadLen])
    have htk2 : ([] ++ ipadBs.take (64#64).toNat) ++ mbs.take mlen.toNat = ipadBs ++ mbs := by
      rw [htk1, hmlen, List.take_of_length_le (Nat.le_refl _)]
    have htot1 : (BitVec.ofNat 64 (([] : List UInt8).length + (64#64).toNat)).toNat =
        ([] ++ ipadBs.take (64#64).toNat).length := by rw [htk1, hipadLen]; rfl
    have htot2 : (BitVec.ofNat 64 (([] ++ ipadBs.take (64#64).toNat).length +
        mlen.toNat)).toNat = (([] ++ ipadBs.take (64#64).toNat) ++ mbs.take mlen.toNat).length := by
      rw [htk2, htk1, List.length_append, hipadLen, hmlen, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (n_lt2p64_of_2p61 h64mLt)]
    have hfinLt : (([] ++ ipadBs.take (64#64).toNat) ++ mbs.take mlen.toNat).length < 2 ^ 61 := by
      rw [htk2, List.length_append, hipadLen]; exact h64mLt
    have hdigLen : (sha256Digest (([] ++ ipadBs.take (64#64).toNat) ++
        mbs.take mlen.toNat)).length = 32 := sha256Digest_length _
    have hInitCtx := initCtx_of_initIv hInitIv
    have hXorI := xorPad_of hXor 0x36 ipadWord64_eq_rep
    have hXorO := xorPadOw_of hXor 0x5c opadWord64_eq_rep
    clear hok htk1
    sym =>
      fsteps; fcall! hInitK; fsteps; fcall! hNormK; fcall! hXorI; fcall! hInitCtx
      fcall! hUpd; fcall! hUpd; fcall! hFin; fcall! hXorO; fcall! hOuter
      tactic =>
        have hi64 : (xorPad (hmacNormalizeKey kbs) 0x36).take 64 =
            xorPad (hmacNormalizeKey kbs) 0x36 := List.take_of_length_le (Nat.le_of_eq hipadLen)
        have hmTk : mbs.take mbs.length = mbs := List.take_of_length_le (Nat.le_refl _)
        simp only [show (64#64).toNat = 64 from rfl, BitVec.ofNat_eq_ofNat, List.nil_append,
          hi64, hmlen, hmTk] at *
        have finish {m9 : Mem 64} {k0 : Tup Val [] → Expr Val Cont [i64]}
            (hk0 : k0 = fun _ => Expr.ret (Arg.imm (1 : Val i64), ()))
            (hm9 : ((array (t := i32) work KList ⋆ region (work + 256) 160 ⋆
              Eq ((hmacNormalizeKey kbs).At (work + 416)) ⋆
              Eq ((xorPad (hmacNormalizeKey kbs) 0x5c).At (work + 480)) ⋆
              Eq ((sha256Digest (xorPad (hmacNormalizeKey kbs) 0x36 ++ mbs)).At (work + 544))) ⋆
              (Eq ((hmacSha256 kbs mbs).At out) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ R)) m9) :
            wp Γ Q X (.call "hmac_memzero" (as := [i64, i64]) (bs := [])
              (Arg.var work, Arg.imm (576 : Val i64), ()) k0) m9 := by
          subst hk0
          have hmC := collapse_work576 hk0Len hopadLen (sha256Digest_length _) hm9
          exact stepCall (fun () m10 => (Eq ((List.replicate hmacWorkBytes 0).At work) ⋆
              (Eq ((hmacSha256 kbs mbs).At out) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ R)) m10)
            (hZero _ m9 _ X ⟨_, hmC, fun _ h => h⟩)
            fun () m10 hm10 => by rw [wp_ret]; exact hQ m10 (by fperm hm10)
        refine finish rfl ?_
        dsimp only [hmacSha256, ipadBs] at *; fperm [bytes]
  · rw [ite_eq_right hok] at hspec
    sym => fsteps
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
  rintro ⟨tag, key, klen, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hmacSha256VerifyBody, hmacSha256VerifySpec] at hspec ⊢
  rw [wp_let_add_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]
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
        exact ⟨kbs, mbs, Eq (tbs.At tag) ⋆ R, hklen, hmlen, by fperm hm, fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨ok, ⟨⟩⟩ m1 ⟨hok1, hm1⟩ => ?_
    subst hok1
    sym =>
      fsteps_nogrp
      tactic =>
        let Rcmp := Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At (work + 32)) ⋆ R
        refine stepCall (fun (eqv, ()) m2 =>
            eqv = (if tbs = hmacSha256 kbs mbs then 1#64 else 0#64) ∧ m2 = m1)
          (hCtEq _ m1 _ X ⟨tbs, hmacSha256 kbs mbs, Rcmp, htlen, hmacSha256_length _ _,
            by dsimp only [Rcmp]; fperm hm1, ⟨rfl, rfl⟩⟩)
          fun ⟨eqv, ⟨⟩⟩ m2 ⟨heqv, hm2Eq⟩ => ?_
        subst m2; have hmZ := sep_bytes_to_region (hmacSha256_length kbs mbs) (by fperm hm1 :
          (Eq ((hmacSha256 kbs mbs).At work) ⋆
            (Eq ((List.replicate hmacWorkBytes 0).At (work + 32)) ⋆
              Eq (tbs.At tag) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ R)) m1)
        refine stepMemzero_wp hZero (n := 32) rfl hmZ fun m3 hm3 => ?_
        rw [wp_ret]
        have hEq608 : Eq ((List.replicate hmacVerifyWorkBytes (0 : UInt8)).At work) =
            (Eq ((List.replicate 32 0).At work) ⋆
              Eq ((List.replicate hmacWorkBytes 0).At (work + 32))) := by
          conv => lhs; rw [show hmacVerifyWorkBytes = 32 + hmacWorkBytes from rfl,
            rep_add_u8 32 hmacWorkBytes 0]
          rw [eq_append_At work _ _ (by simp only [List.length_replicate, hmacWorkBytes]; decide)]
          rfl
        rw [heqv, show (if tbs = hmacSha256 kbs mbs then (1#64 : BitVec 64) else 0#64) =
              if hmacSha256Verify tbs kbs mbs then 1#64 else 0#64 by simp [hmacSha256Verify]]
        exact hQ m3 (by rw [hEq608]; fperm hm3)
  · rw [ite_eq_right hok] at hspec
    refine stepCall (fun (ok, ()) m1 => ok = 0#64 ∧ m1 = m) (hHmac _ m _ X (by
        dsimp [hmacSha256Spec, vals, Arg.val]; rw [ite_eq_right hok]; exact ⟨rfl, rfl⟩))
      fun ⟨ok, ⟨⟩⟩ m1 ⟨hok0, hm1Eq⟩ => by
        subst hok0 hm1Eq; sym => fsteps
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
  rintro ⟨prk, salt, slen, ikm, ilen, work, ⟨⟩⟩ m Q X hspec; dsimp only [Func.wp, hkdfExtractBody]
  refine stepCall Q (hHmac _ m Q X ?_) (fun ⟨r, ⟨⟩⟩ m' hm' => by rw [wp_ret]; exact hm')
  dsimp only [hmacSha256Spec, hkdfExtractSpec, vals, Arg.val] at hspec ⊢
  by_cases hok : slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec ⊢; rcases hspec with ⟨sbs, ibs, R, hslen, hilen, hm, hQ⟩
    exact ⟨sbs, ibs, R, hslen, hilen, hm, fun m' hm' => hQ m' (by rwa [hkdfExtract_eq_hmacSha256])⟩
  · rw [ite_eq_right hok] at hspec ⊢; exact hspec
public theorem sha256HashK_ct : ∀ xs m tr Q X, sha256HashKCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv sha256HashKBody xs m tr Q X := by
  rintro ⟨out, msg, mlen, kptr, ctx, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha256HashKBody]
  have hspCtx : region ctx 160 = (region ctx 32 ⋆ region (ctx + 32#64) 128) :=
    region_split (a := ctx) (n1 := 32) (n2 := 128) (by decide)
  have hm0 := hm; rw [hspCtx] at hm0
  refine ctCall0 (P := region ctx 32)
    (R := region (ctx + 32#64) 128 ⋆ region out 32 ⋆ region msg mlen.toNat ⋆ region kptr 256 ⋆ R)
    (fun _ _ h => h) (by fperm hm0) fun m1 hm1 => ?_
  have hm1C : (region ctx 160 ⋆ region msg mlen.toNat ⋆ region kptr 256 ⋆
      (region out 32 ⋆ R)) m1 := by rw [hspCtx]; fperm hm1
  refine ctCallUpdate (dlen := mlen.toNat) (R := region out 32 ⋆ R)
    (by dsimp only [Arg.val]; exact Nat.le_refl _)
    (Nat.le_of_lt mlen.isLt) (by dsimp only [Arg.val]; exact hm1C) fun m2 hm2 => ?_
  dsimp only [Arg.val] at hm2 ⊢; rw [show ((0 : Val i64) + mlen) = mlen from BitVec.zero_add mlen]
  refine ctCall0 (P := region out 32 ⋆ region ctx 160 ⋆ region kptr 256)
    (R := region msg mlen.toNat ⋆ R) (fun _ _ h => h) (by fperm hm2) fun m3 hm3 => ?_
  t_ct_unfold
  simpa [sha256HashKLeak, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m3 (by fperm hm3)
public theorem bv64_ule_maxMsg (x : BitVec 64) :
    (CmpOp.ule.evalBits (BitVec.ofNat 64 maxMsgBytes) x = true ↔ ¬ x.toNat < maxMsgBytes) ∧
    (CmpOp.ule.evalBits (BitVec.ofNat 64 maxMsgBytes) x = false ↔ x.toNat < maxMsgBytes) := by
  have hm : (BitVec.ofNat 64 maxMsgBytes).toNat = maxMsgBytes := by decide
  constructor <;> simp [CmpOp.evalBits, BitVec.ule, hm]
public theorem sha256Hash_ct : ∀ xs m tr Q X, sha256HashCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv sha256HashBody xs m tr Q X := by
  rintro ⟨out, msg, mlen, work, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha256HashBody]; dsimp only [sha256HashCtSpec, ctSpecCond1] at hpre
  t_ct_unfold; have hule := bv64_ule_maxMsg mlen; refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · have hnot := hule.1.mp hge; rw [ite_eq_right hnot] at hpre
    simpa [sha256HashLeak, hnot, hge] using hpre
  · have hok := hule.2.mp hlt; rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩; rw [hlt]
    have hspW : region work sha256WorkBytes = (region work 256 ⋆ region (work + 256#64) 160) :=
      region_split (a := work) (n1 := 256) (n2 := 160) (by decide)
    have hm0 := hm; rw [hspW] at hm0
    refine ctCall0 (P := region work 256)
      (R := region (work + 256#64) 160 ⋆ region out 32 ⋆ region msg mlen.toNat ⋆ R)
      (fun _ _ h => h) (by fperm hm0) fun m1 hm1 => ?_
    t_ct_unfold
    refine ctCall0 (P := region out 32 ⋆ region msg mlen.toNat ⋆ region work 256 ⋆
        region (work + 256#64) 160) (R := R) (fun _ _ h => h) (by fperm hm1) fun m2 hm2 => ?_
    have hm2W : (region work sha256WorkBytes ⋆ (region out 32 ⋆ region msg mlen.toNat ⋆ R)) m2 :=
      by rw [hspW]; fperm hm2
    refine ctCallMemzero (blen := sha256WorkBytes) (R := region out 32 ⋆ region msg mlen.toNat ⋆ R)
      (by decide) (by decide) hm2W fun m3 hm3 => ?_
    t_ct_unfold; dsimp only [Arg.val] at hm3
    simpa [sha256HashLeak, hok, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m3 (by fperm hm3)
public theorem hmacNormKey_ct : ∀ xs m tr Q X, hmacNormKeyCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hmacNormKeyBody xs m tr Q X := by
  rintro ⟨kblk, key, klen, kptr, ctx, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, hmacNormKeyBody]
  refine ctCallMemzero (blen := 64)
    (R := region key klen.toNat ⋆ region kptr 256 ⋆ region ctx 160 ⋆ R)
    (by decide) (by decide) (by dsimp only [Arg.val]; fperm hm) fun m1 hm1 => ?_
  t_ct_unfold; dsimp only [Arg.val, CmpOp.evalBits] at hm1 ⊢
  change ((64#64).ult klen = true → _) ∧ ((64#64).ult klen = false → _)
  by_cases hgt : (64#64).ult klen = true
  · rw [hgt]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    have hspK : region kblk 64 = (region kblk 32 ⋆ region (kblk + 32#64) 32) :=
      region_split (a := kblk) (n1 := 32) (n2 := 32) (by decide)
    have hm1K := hm1; rw [hspK] at hm1K
    refine ctCall0 (P := region kblk 32 ⋆ region key klen.toNat ⋆ region kptr 256 ⋆ region ctx 160)
      (R := region (kblk + 32#64) 32 ⋆ R) (fun _ _ h => h) (by fperm hm1K) fun m2 hm2 => ?_
    t_ct_unfold
    have hm2M : ((region kblk 32 ⋆ region (kblk + 32#64) 32) ⋆ region key klen.toNat ⋆
        region kptr 256 ⋆ region ctx 160 ⋆ R) m2 := by fperm hm2
    rw [← hspK] at hm2M
    simpa [hmacNormKeyLeak, hgt, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m2 hm2M
  · have hgtF : (64#64).ult klen = false := Bool.eq_false_iff.mpr hgt
    have hle64 : klen.toNat ≤ 64 := Nat.not_lt.mp (by simpa [BitVec.ult] using hgt)
    rw [hgtF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine ctCallCopy (dlen := 64) (slen := klen.toNat) (R := region kptr 256 ⋆ region ctx 160 ⋆ R)
      hle64 (Nat.le_refl _) (by decide) (Nat.le_of_lt klen.isLt)
      (by dsimp only [Arg.val]; fperm hm1) fun m2 hm2 => ?_
    t_ct_unfold; dsimp only [Arg.val] at hm2
    simpa [hmacNormKeyLeak, hgtF, List.append_assoc, BitVec.ofNat_eq_ofNat]
      using hQ m2 (by fperm hm2)
end LeanQbe.T.Examples.Crypto.HmacHkdf
