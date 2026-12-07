/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Program
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas

/-!
# Functional Correctness & Constant-Time Proofs (`Proofs.lean`)

Proves (`<= std3`, `0` sorry, `0` warnings, `0` ISA imports):
1. **Byte-slice, `array (t := i32)`, & `array64` memory marshaling** bridging `Eq (bs.At base)` to
   `Spec.lean`'s `leBytesToNat`, `natToLEBytes`, `u32FromLE`, `u32ToLE`, `u64FromLE`, `u64ToLE`,
   and `xorBytes`.
2. **2×64+2 limb Poly1305 modular reduction over $\mathbb{Z}/(2^{130}-5)\mathbb{Z}$**
   (`poly1305Step_arith`, `poly1305Finish_arith`, `poly1305Blocks_wp`, `poly1305StepBlock_wp`,
   `poly1305HornerTail_wp`, `poly1305Finish_wp`, `poly1305FeedPadded_wp`, `poly1305AeadMac_wp`,
   `poly1305Mac_wp`).
3. **ChaCha20 block & stream XOR correctness** (`chachaQrMem_wp`, `chacha20Block_wp`,
   `chacha20XorCore_wp`, `chacha20Xor_wp`).
4. **Constant-time tag compare & RFC 8439 §2.8 AEAD `seal` / `open` correctness** (`ctEq16_wp`,
   `memzeroBytes_wp`, `ctMaskBytes_wp`, `aeadSeal_wp`, `aeadOpen_wp`, and closed
   `chaChaPolyMod_ok : ModuleOk chaChaPolyEnv chaChaPolyMod`).
5. **Constant-time DOIT & SmoothCT verification (`Func.IsCT` & `Func.ct_noninterference`)**:
   - `chaChaPoly_all_doitSafe`: static check that all 16 functions use exclusively `isDoitSafe`
     opcodes (`0` variable-latency divisions, `0` floating-point instructions).
   - `ctEq16_isCT`, `poly1305Mac_isCT`, `chacha20Block_isCT`, `chacha20Xor_isCT`, `aeadSeal_isCT`,
     `aeadOpen_isCT` + 2-run `ct_noninterference` + conjoined `Func.wp_and_ct_conj` theorems,
     proving that secret keys, nonces, AAD bytes, plaintexts, ciphertexts, and tags (including
     valid vs tampered tags in `aead_open`!) never influence any memory address, branch, or call!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.ChaChaPoly

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt

/-! ## 1. Byte-Slice, `array32`, and `array64` Marshaling Lemmas -/

private theorem int_ofBytes_eq_leBytesToNat (bs : List UInt8) :
    Int.ofBytes bs = (leBytesToNat bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [Int.ofBytes_cons, leBytesToNat, ih]
    omega

private theorem int_toBytes_nat (len : Nat) :
    ∀ n : Nat, Int.toBytes len (n : Int) = natToLEBytes len n := by
  induction len with
  | zero => intro _; rfl
  | succ k ih =>
    intro n
    simp only [Int.toBytes, natToLEBytes, Int.take]
    have hmod : ((n : Int) % (2 : Int) ^ 8).toNat.toUInt8 = UInt8.ofNat (n % 256) := by
      have hp : (2 : Int) ^ 8 = ((256 : Nat) : Int) := rfl
      rw [hp, ← Int.natCast_emod, Int.toNat_natCast]
    have hdiv : (n : Int) / 256 = ((n / 256 : Nat) : Int) := by
      change (n : Int) / ((256 : Nat) : Int) = ((n / 256 : Nat) : Int)
      exact (Int.natCast_ediv n 256).symm
    rw [hmod, hdiv, ih]

private theorem int_toBytes_bv_eq_nat {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec w) :
    Int.toBytes (w / 8) x.toInt = natToLEBytes (w / 8) x.toNat := by
  rcases hw with rfl | rfl
  · have heq : x.toInt.take (8 * 4) = ((x.toNat : Int).take (8 * 4)) := by
      simp only [Int.take, BitVec.toInt_eq_msb_cond]
      cases x.msb
      · rfl
      · simp only [↓reduceIte]
        rw [show (2 : Int) ^ (8 * 4) = ((2 ^ 32 : Nat) : Int) from rfl, Int.sub_emod_right]
    rw [← Int.toBytes_emod 4 x.toInt, heq, Int.toBytes_emod 4 (x.toNat : Int), int_toBytes_nat]
  · have heq : x.toInt.take (8 * 8) = ((x.toNat : Int).take (8 * 8)) := by
      simp only [Int.take, BitVec.toInt_eq_msb_cond]
      cases x.msb
      · rfl
      · simp only [↓reduceIte]
        rw [show (2 : Int) ^ (8 * 8) = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right]
    rw [← Int.toBytes_emod 8 x.toInt, heq, Int.toBytes_emod 8 (x.toNat : Int), int_toBytes_nat]

private theorem int_toBytes_bv32 (x : BitVec 32) : Int.toBytes 4 x.toInt = u32ToLE x := by
  rw [int_toBytes_bv_eq_nat (Or.inl rfl) x, u32ToLE_eq_natToLEBytes]

private theorem int_toBytes_bv64 (x : BitVec 64) : Int.toBytes 8 x.toInt = u64ToLE x :=
  int_toBytes_bv_eq_nat (Or.inr rfl) x

private theorem bytesOf_i32_eq_flatMap (ws : List (BitVec 32)) :
    bytesOf (t := i32) ws = ws.flatMap u32ToLE := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change Int.toBytes 4 ((toBits i32 w).setWidth 32).toInt ++ bytesOf (t := i32) rest =
      u32ToLE w ++ rest.flatMap u32ToLE
    rw [ih, show (toBits i32 w).setWidth 32 = w from rfl, int_toBytes_bv32]

private theorem bytes64_eq_flatMap (xs : List (BitVec 64)) :
    bytes64 xs = xs.flatMap u64ToLE := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 x.toInt ++ bytes64 rest = u64ToLE x ++ rest.flatMap u64ToLE
    rw [ih, int_toBytes_bv64]

private theorem bytesOf_i64_eq_bytes64 (xs : List (BitVec 64)) :
    bytesOf (t := i64) xs = bytes64 xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 ((toBits i64 x).setWidth 64).toInt ++ bytesOf (t := i64) rest =
      Int.toBytes 8 x.toInt ++ bytes64 rest
    rw [ih]
    rfl

public theorem array32_eq_At (p : BitVec 64) (ws : List (BitVec 32))
    (h : 4 * ws.length ≤ 2 ^ 64) :
    array (t := i32) p ws = Eq ((ws.flatMap u32ToLE).At p) := by
  funext m
  apply propext
  constructor
  · intro hm
    exact ((array_eq_bytesOf (t := i32) p ws h hm).trans
      (congrArg (·.At p) (bytesOf_i32_eq_flatMap ws))).symm
  · intro hm
    rw [← hm, ← bytesOf_i32_eq_flatMap]
    exact array_bytes (t := i32) p ws h

public theorem array64_eq_At (p : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 p xs = Eq ((xs.flatMap u64ToLE).At p) := by
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p xs h hm).trans
      (congrArg (·.At p) ((bytesOf_i64_eq_bytes64 xs).trans (bytes64_eq_flatMap xs)))).symm
  · intro hm
    rw [← hm, ← bytes64_eq_flatMap]
    exact array64_bytes p xs h

/-- Extract fixed `4`-byte `BitVec 32` words from a `4 * k`-byte list. -/
@[expose] public def bytesToWords32 : Nat → List UInt8 → List (BitVec 32)
  | 0, _ => []
  | k + 1, bs => u32FromLE bs :: bytesToWords32 k (bs.drop 4)

/-- Extract fixed `8`-byte `BitVec 64` words from an `8 * k`-byte list. -/
@[expose] public def bytesToWords64 : Nat → List UInt8 → List (BitVec 64)
  | 0, _ => []
  | k + 1, bs => u64FromLE bs :: bytesToWords64 k (bs.drop 8)

public theorem u32ToLE_u32FromLE {bs : List UInt8} (h4 : 4 ≤ bs.length) :
    u32ToLE (u32FromLE bs) = bs.take 4 := by
  rw [u32ToLE_eq_natToLEBytes]
  dsimp only [u32FromLE]
  have hlen4 : (bs.take 4).length = 4 := List.length_take_of_le h4
  have hlt : leBytesToNat (bs.take 4) < 2 ^ 32 := by
    have h := leBytesToNat_lt (bs.take 4)
    rwa [hlen4] at h
  have hrt := natToLEBytes_leBytesToNat (bs.take 4)
  rw [hlen4] at hrt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hrt]

public theorem u64ToLE_u64FromLE {bs : List UInt8} (h8 : 8 ≤ bs.length) :
    u64ToLE (u64FromLE bs) = bs.take 8 := by
  dsimp only [u64ToLE, u64FromLE]
  have hlen8 : (bs.take 8).length = 8 := List.length_take_of_le h8
  have hlt : leBytesToNat (bs.take 8) < 2 ^ 64 := by
    have h := leBytesToNat_lt (bs.take 8)
    rwa [hlen8] at h
  have hrt := natToLEBytes_leBytesToNat (bs.take 8)
  rw [hlen8] at hrt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hrt]

public theorem bytesToWords32_spec :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 4 * k →
      (bytesToWords32 k bs).length = k ∧ (bytesToWords32 k bs).flatMap u32ToLE = bs
  | 0, bs, h => ⟨rfl, (List.eq_nil_of_length_eq_zero (by omega)).symm⟩
  | k + 1, bs, h => by
    have h4 : 4 ≤ bs.length := by omega
    have hdrop : (bs.drop 4).length = 4 * k := by rw [List.length_drop]; omega
    obtain ⟨hl, hf⟩ := bytesToWords32_spec k (bs.drop 4) hdrop
    refine ⟨by simp [bytesToWords32, hl], ?_⟩
    simp only [bytesToWords32, List.flatMap_cons, u32ToLE_u32FromLE h4, hf, List.take_append_drop]

public theorem bytesToWords64_spec :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k →
      (bytesToWords64 k bs).length = k ∧ (bytesToWords64 k bs).flatMap u64ToLE = bs
  | 0, bs, h => ⟨rfl, (List.eq_nil_of_length_eq_zero (by omega)).symm⟩
  | k + 1, bs, h => by
    have h8 : 8 ≤ bs.length := by omega
    have hdrop : (bs.drop 8).length = 8 * k := by rw [List.length_drop]; omega
    obtain ⟨hl, hf⟩ := bytesToWords64_spec k (bs.drop 8) hdrop
    refine ⟨by simp [bytesToWords64, hl], ?_⟩
    simp only [bytesToWords64, List.flatMap_cons, u64ToLE_u64FromLE h8, hf, List.take_append_drop]

public theorem bytesToWords32_getElem :
    ∀ (k : Nat) (bs : List UInt8) (i : Nat) (hi : i < (bytesToWords32 k bs).length),
      (bytesToWords32 k bs)[i] = u32FromLE (bs.drop (4 * i))
  | 0, _, _, hi => nomatch hi
  | _ + 1, _, 0, _ => by simp [bytesToWords32]
  | k + 1, bs, i + 1, hi => by
    simp only [bytesToWords32, List.getElem_cons_succ]
    rw [bytesToWords32_getElem k (bs.drop 4) i (by simpa [bytesToWords32] using hi),
      List.drop_drop, show 4 + 4 * i = 4 * (i + 1) by omega]

public theorem storeu8_At {base : BitVec 64} {bs : List UInt8} {i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
      (Eq ((bs.set i (UInt8.ofNat v.toNat)).At base) ⋆ R)
        (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  have hsplit : bs = bs.take i ++ ([bs[i]] ++ bs.drop (i + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hbOld : Kraken.Bedrock2.Test.byte1 (base + BitVec.ofNat 64 i)
      (BitVec.ofNat 64 bs[i].toNat) = Eq ([bs[i]].At (base + BitVec.ofNat 64 i)) := by
    unfold Kraken.Bedrock2.Test.byte1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans bs[i].toNat_lt (by decide)), toBytes_u8]
  have hbNew : Kraken.Bedrock2.Test.byte1 (base + BitVec.ofNat 64 i) (v.setWidth 64) =
      Eq ([UInt8.ofNat v.toNat].At (base + BitVec.ofNat 64 i)) := by
    unfold Kraken.Bedrock2.Test.byte1
    have hsw : (v.setWidth 64).toNat = (UInt8.ofNat v.toNat).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide)),
        UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.isLt]
    rw [hsw, toBytes_u8]
  have heq : Eq (bs.At base) =
      (Kraken.Bedrock2.Test.byte1 (base + BitVec.ofNat 64 i) (BitVec.ofNat 64 bs[i].toNat) ⋆
        (Eq ((bs.take i).At base) ⋆
          Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1)))) := by
    conv => lhs; rw [hsplit]
    rw [eq_append_At base (bs.take i) ([bs[i]] ++ bs.drop (i + 1))
          (by simp [List.length_take_of_le (Nat.le_of_lt hi)]; omega),
        List.length_take_of_le (Nat.le_of_lt hi),
        eq_append_At (base + BitVec.ofNat 64 i) [bs[i]] (bs.drop (i + 1)) (by simp; omega), hbOld]
    simp only [List.length_singleton]; ac_rfl
  have hmCell :
      (Kraken.Bedrock2.Test.byte1 (base + BitVec.ofNat 64 i) (BitVec.ofNat 64 bs[i].toNat) ⋆
        ((Eq ((bs.take i).At base) ⋆
          Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1))) ⋆ R)) m := by
    rw [heq] at hm; exact sep_ac hm
  obtain ⟨hok, hm'⟩ := store_byte1 v hmCell
  refine ⟨hok, ?_⟩
  have hset : bs.set i (UInt8.ofNat v.toNat) =
      bs.take i ++ ([UInt8.ofNat v.toNat] ++ bs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i (bs.set i (UInt8.ofNat v.toNat))).symm
    rw [List.take_set_of_le (Nat.le_refl i),
      List.drop_eq_getElem_cons (by simp [hi]), List.getElem_set_self,
      List.drop_set_of_lt (Nat.lt_succ_self i)] at h1
    simpa using h1
  have heq' : Eq ((bs.set i (UInt8.ofNat v.toNat)).At base) =
      (Kraken.Bedrock2.Test.byte1 (base + BitVec.ofNat 64 i) (v.setWidth 64) ⋆
        (Eq ((bs.take i).At base) ⋆
          Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1)))) := by
    rw [hset, eq_append_At base (bs.take i) ([UInt8.ofNat v.toNat] ++ bs.drop (i + 1))
          (by simp [List.length_take_of_le (Nat.le_of_lt hi)]; omega),
        List.length_take_of_le (Nat.le_of_lt hi),
        eq_append_At (base + BitVec.ofNat 64 i) [UInt8.ofNat v.toNat] (bs.drop (i + 1))
          (by simp; omega), hbNew]
    simp only [List.length_singleton]; ac_rfl
  rw [heq']
  exact sep_ac hm'

public theorem take_append_drop_set {α : Type} (xs ys : List α) (k : Nat)
    (hk : k < xs.length) (hlen : xs.length = ys.length) :
    (xs.take k ++ ys.drop k).set k xs[k] = xs.take (k + 1) ++ ys.drop (k + 1) := by
  have hky : k < ys.length := hlen ▸ hk
  have htk : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  rw [List.drop_eq_getElem_cons hky, List.set_append_right _ _ (by rw [htk]; exact Nat.le_refl k),
    htk, Nat.sub_self, List.set_cons_zero, List.take_succ_eq_append_getElem hk, List.append_assoc,
    List.singleton_append]

private theorem bv64_ushiftRight8_xor (x y : BitVec 64) :
    (x ^^^ y) >>> 8 = (x >>> 8) ^^^ (y >>> 8) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp

private theorem uint8_ofNat_bv64_xor (x y : BitVec 64) :
    UInt8.ofNat ((x ^^^ y).toNat % 256) =
      UInt8.ofNat (x.toNat % 256) ^^^ UInt8.ofNat (y.toNat % 256) := by
  apply UInt8.eq_of_toBitVec_eq
  change BitVec.ofNat 8 ((x ^^^ y).toNat % 256) =
    BitVec.ofNat 8 (x.toNat % 256) ^^^ BitVec.ofNat 8 (y.toNat % 256)
  have hsw : ∀ z : BitVec 64, BitVec.ofNat 8 (z.toNat % 256) = z.setWidth 8 := by
    intro z; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  rw [hsw, hsw, hsw]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp

private theorem natToLEBytes_bv64_xor :
    ∀ (k : Nat) (x y : BitVec 64),
      natToLEBytes k (x ^^^ y).toNat =
        xorBytes (natToLEBytes k x.toNat) (natToLEBytes k y.toNat)
  | 0, _, _ => rfl
  | k + 1, x, y => by
    have hdiv : ∀ z : BitVec 64, z.toNat / 256 = (z >>> 8).toNat := by
      intro z; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [natToLEBytes, xorBytes, uint8_ofNat_bv64_xor, hdiv, bv64_ushiftRight8_xor,
      natToLEBytes_bv64_xor k (x >>> 8) (y >>> 8)]

private theorem u64ToLE_xor (x y : BitVec 64) :
    u64ToLE (x ^^^ y) = xorBytes (u64ToLE x) (u64ToLE y) :=
  natToLEBytes_bv64_xor 8 x y

private theorem xorBytes_append_eq :
    ∀ (a1 a2 b1 b2 : List UInt8),
      a1.length = b1.length →
      xorBytes (a1 ++ a2) (b1 ++ b2) = xorBytes a1 b1 ++ xorBytes a2 b2
  | [], a2, [], b2, _ => rfl
  | _ :: _, _, [], _, h => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | x :: xs, a2, y :: ys, b2, h => by
    simp only [List.length_cons] at h
    simp only [List.cons_append, xorBytes, xorBytes_append_eq xs a2 ys b2 (by omega)]

public theorem flatMap_u64ToLE_zipWith_xor :
    ∀ (xs ys : List (BitVec 64)),
      xs.length = ys.length →
      (List.zipWith (· ^^^ ·) xs ys).flatMap u64ToLE =
        xorBytes (xs.flatMap u64ToLE) (ys.flatMap u64ToLE)
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons] at h
    simp only [List.zipWith_cons_cons, List.flatMap_cons, u64ToLE_xor,
      flatMap_u64ToLE_zipWith_xor xs ys (by omega)]
    exact (xorBytes_append_eq (u64ToLE x) (xs.flatMap u64ToLE) (u64ToLE y) (ys.flatMap u64ToLE)
      (by simp [u64ToLE, natToLEBytes_length])).symm

/-! ## 3. Generic `wpGen` Loop & Region Helpers for `Func.IsCT` -/

public theorem wpGen_loop_group {W : Type} {S : ObsSem W} {Γ : WpEnvG W}
    {rs ts : List Ty} {Q : PostG W rs} {X : XPostG W} {m : Mem 64} {w : W}
    {bodies : Tup (ContG W) [ts] → Blocks Val (ContG W) rs [ts]}
    {entry : Tup (ContG W) [ts] → Expr Val (ContG W) rs}
    (Inv : Nat → Tup Val ts → Mem 64 → W → Prop)
    (hbody : ∀ (J : ContG W ts) n xs m w,
      (∀ n' ys m' w', n' < n → Inv n' ys m' w' → J ys m' w') →
      Inv n xs m w →
      wpGen S Γ Q X (Blocks.get (bodies (J, ())) .here xs) m w)
    (hentry : ∀ (J : ContG W ts),
      (∀ n xs m w, Inv n xs m w → J xs m w) →
      wpGen S Γ Q X (entry (J, ())) m w) :
    wpGen S Γ Q X (.group (sig := [ts]) bodies entry) m w := by
  simp only [wpGen]
  intro Js hc
  rcases Js with ⟨J, ⟨⟩⟩
  cases hcons : bodies (J, ()) with
  | cons b bs =>
    have hc' : ∀ xs m w, wpGen S Γ Q X (b xs) m w → J xs m w := by
      rw [hcons] at hc
      exact hc.1
    apply hentry J
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro xs m w hinv
      refine hc' xs m w ?_
      have hb := hbody J n xs m w (fun n' ys m' w' h => ih n' h ys m' w') hinv
      simpa [hcons] using hb

public theorem wpGen_join_group {W : Type} {S : ObsSem W} {Γ : WpEnvG W}
    {rs ts : List Ty} {Q : PostG W rs} {X : XPostG W} {m : Mem 64} {w : W}
    {bodies : Tup (ContG W) [ts] → Blocks Val (ContG W) rs [ts]}
    {entry : Tup (ContG W) [ts] → Expr Val (ContG W) rs}
    (P : Tup Val ts → Mem 64 → W → Prop)
    (hbody : ∀ (J : ContG W ts) xs m w, P xs m w →
      wpGen S Γ Q X (Blocks.get (bodies (J, ())) .here xs) m w)
    (hentry : ∀ (J : ContG W ts), (∀ xs m w, P xs m w → J xs m w) →
      wpGen S Γ Q X (entry (J, ())) m w) :
    wpGen S Γ Q X (.group (sig := [ts]) bodies entry) m w :=
  wpGen_loop_group (fun _ => P) (fun J _ xs m w _ h => hbody J xs m w h)
    fun J hJ => hentry J (hJ 0)

public theorem wpGen_loop_break_group {W : Type} {S : ObsSem W} {Γ : WpEnvG W}
    {rs brkTs lpTs : List Ty} {Q : PostG W rs} {X : XPostG W} {m : Mem 64} {w : W}
    {outerBodies : Tup (ContG W) [brkTs] → Blocks Val (ContG W) rs [brkTs]}
    {innerBodies : Tup (ContG W) [brkTs] → Tup (ContG W) [lpTs] → Blocks Val (ContG W) rs [lpTs]}
    {innerEntry : Tup (ContG W) [brkTs] → Tup (ContG W) [lpTs] → Expr Val (ContG W) rs}
    (BrkPost : Tup Val brkTs → Mem 64 → W → Prop)
    (Inv : Nat → Tup Val lpTs → Mem 64 → W → Prop)
    (hafter : ∀ (B : ContG W brkTs) xs m w, BrkPost xs m w →
      wpGen S Γ Q X (Blocks.get (outerBodies (B, ())) .here xs) m w)
    (hbody : ∀ (B : ContG W brkTs) (L : ContG W lpTs) n xs m w,
      (∀ r m' w', BrkPost r m' w' → B r m' w') →
      (∀ n' ys m' w', n' < n → Inv n' ys m' w' → L ys m' w') →
      Inv n xs m w →
      wpGen S Γ Q X (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m w)
    (hentry : ∀ (B : ContG W brkTs) (L : ContG W lpTs),
      (∀ r m' w', BrkPost r m' w' → B r m' w') →
      (∀ n xs m w, Inv n xs m w → L xs m w) →
      wpGen S Γ Q X (innerEntry (B, ()) (L, ())) m w) :
    wpGen S Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m w :=
  wpGen_join_group BrkPost hafter fun B hB =>
    wpGen_loop_group Inv (fun L n xs m w hL hinv => hbody B L n xs m w hB hL hinv)
      fun L hL => hentry B L hB hL

public theorem load_region_bits {base : BitVec 64} {len off : Nat} {t : Ty}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ht : t = i8 ∨ t = i32 ∨ t = i64)
    (hoff : off + t.bytes ≤ len) (hlen : len ≤ 2 ^ 64)
    (hm : (region base len ⋆ R) m) :
    ∃ v : Val t, loadVal m t (base + BitVec.ofNat 64 off) = some v := by
  have hsplit1 : region base len =
      (region base off ⋆ region (base + BitVec.ofNat 64 off) (len - off)) := by
    conv => lhs; rw [show len = off + (len - off) by omega]
    exact region_split (by omega)
  have hsplit2 : region (base + BitVec.ofNat 64 off) (len - off) =
      (region (base + BitVec.ofNat 64 off) t.bytes ⋆
        region (base + BitVec.ofNat 64 off + BitVec.ofNat 64 t.bytes) (len - off - t.bytes)) := by
    conv => lhs; rw [show len - off = t.bytes + (len - off - t.bytes) by omega]
    exact region_split (by omega)
  have hm' : (region (base + BitVec.ofNat 64 off) t.bytes ⋆
      (region base off ⋆
        region (base + BitVec.ofNat 64 off + BitVec.ofNat 64 t.bytes) (len - off - t.bytes) ⋆
        R)) m := by
    rw [hsplit1, hsplit2] at hm; exact sep_ac hm
  obtain ⟨bs, hbs, hmBs⟩ := region_sep_elim hm'
  rcases ht with rfl | rfl | rfl
  · have h1 : 0 < bs.length := by simp [Ty.bytes, Ty.size] at hbs; omega
    exact ⟨_, by simpa using loadu8_At (i := 0) h1 (by omega) hmBs⟩
  · obtain ⟨hl, hf⟩ := bytesToWords32_spec 1 bs (by simpa [Ty.bytes, Ty.size] using hbs)
    rcases hp : bytesToWords32 1 bs with _ | ⟨w, _ | _⟩
    · simp [hp] at hl
    · have hcell : Eq (bs.At (base + BitVec.ofNat 64 off)) =
          array (t := i32) (base + BitVec.ofNat 64 off) [w] := by
        rw [array32_eq_At _ [w] (by simp), ← hf, hp]
      rw [hcell] at hmBs
      exact ⟨w, by simpa using loadVal_array (t := i32) (i := 0) (by decide) (by simp) hmBs⟩
    · simp [hp] at hl
  · obtain ⟨hl, hf⟩ := bytesToWords64_spec 1 bs (by simpa [Ty.bytes, Ty.size] using hbs)
    rcases hp : bytesToWords64 1 bs with _ | ⟨w, _ | _⟩
    · simp [hp] at hl
    · have hcell : Eq (bs.At (base + BitVec.ofNat 64 off)) =
          array64 (base + BitVec.ofNat 64 off) [w] := by
        rw [array64_eq_At _ [w] (by simp), ← hf, hp]
      rw [hcell] at hmBs
      exact ⟨w, by simpa using loadVal_array64 (i := 0) (by simp) hmBs⟩
    · simp [hp] at hl

public theorem store_region_bits {base : BitVec 64} {len off : Nat} {t : Ty} (v : Val t)
    {R : Mem 64 → Prop} {m : Mem 64}
    (ht : t = i8 ∨ t = i32 ∨ t = i64)
    (hoff : off + t.bytes ≤ len) (hlen : len ≤ 2 ^ 64)
    (hm : (region base len ⋆ R) m) :
    storeOk m t (base + BitVec.ofNat 64 off) ∧
      (region base len ⋆ R) (storeMem m t (base + BitVec.ofNat 64 off) v) := by
  have hsplit1 : region base len =
      (region base off ⋆ region (base + BitVec.ofNat 64 off) (len - off)) := by
    conv => lhs; rw [show len = off + (len - off) by omega]
    exact region_split (by omega)
  have hsplit2 : region (base + BitVec.ofNat 64 off) (len - off) =
      (region (base + BitVec.ofNat 64 off) t.bytes ⋆
        region (base + BitVec.ofNat 64 off + BitVec.ofNat 64 t.bytes) (len - off - t.bytes)) := by
    conv => lhs; rw [show len - off = t.bytes + (len - off - t.bytes) by omega]
    exact region_split (by omega)
  let Rest := region base off ⋆
    region (base + BitVec.ofNat 64 off + BitVec.ofNat 64 t.bytes) (len - off - t.bytes)
  have hm' : (region (base + BitVec.ofNat 64 off) t.bytes ⋆ (Rest ⋆ R)) m := by
    dsimp [Rest]; rw [hsplit1, hsplit2] at hm; exact sep_ac hm
  obtain ⟨bs, hbs, hmBs⟩ := region_sep_elim hm'
  have reassemble : ∀ m', (region (base + BitVec.ofNat 64 off) t.bytes ⋆ (Rest ⋆ R)) m' →
      (region base len ⋆ R) m' := by
    intro m' h1
    rw [hsplit1, hsplit2]
    dsimp [Rest] at h1
    exact sep_ac h1
  rcases ht with rfl | rfl | rfl
  · have h1 : 0 < bs.length := by simp [Ty.bytes, Ty.size] at hbs; omega
    obtain ⟨hok, hm1⟩ := storeu8_At (i := 0) v h1 (by omega) hmBs
    simp only [BitVec.add_zero] at hok hm1
    refine ⟨hok, reassemble _ (sep_mono (fun f hf => ?_) hm1)⟩
    exact ⟨bs.set 0 (UInt8.ofNat v.toNat), by simp [hbs], hf.symm⟩
  · obtain ⟨hl, hf⟩ := bytesToWords32_spec 1 bs (by simpa [Ty.bytes, Ty.size] using hbs)
    rcases hp : bytesToWords32 1 bs with _ | ⟨w, _ | _⟩
    · simp [hp] at hl
    · have hcell : Eq (bs.At (base + BitVec.ofNat 64 off)) =
          array (t := i32) (base + BitVec.ofNat 64 off) [w] := by
        rw [array32_eq_At _ [w] (by simp), ← hf, hp]
      rw [hcell] at hmBs
      obtain ⟨hok, hm1⟩ := store_array (t := i32) (i := 0) v (by decide) (by simp) hmBs
      simp only [Nat.mul_zero, BitVec.add_zero] at hok hm1
      refine ⟨hok, reassemble _ (sep_mono (fun f hf => ?_) hm1)⟩
      exact array_to_region (t := i32) (by simp [Ty.bytes, Ty.size]) hf
    · simp [hp] at hl
  · obtain ⟨hl, hf⟩ := bytesToWords64_spec 1 bs (by simpa [Ty.bytes, Ty.size] using hbs)
    rcases hp : bytesToWords64 1 bs with _ | ⟨w, _ | _⟩
    · simp [hp] at hl
    · have hcell : Eq (bs.At (base + BitVec.ofNat 64 off)) =
          array64 (base + BitVec.ofNat 64 off) [w] := by
        rw [array64_eq_At _ [w] (by simp), ← hf, hp]
      rw [hcell] at hmBs
      obtain ⟨hok, hm1⟩ := store_array64 (i := 0) v (by simp) hmBs
      simp only [Nat.mul_zero, BitVec.add_zero] at hok hm1
      refine ⟨hok, reassemble _ (sep_mono (fun f hf => ?_) hm1)⟩
      exact array64_to_region (by simp) hf
    · simp [hp] at hl

/-! ## 4. Module Function Specifications & Contract Environment (`chaChaPolyEnv`) -/

@[expose] public def ctEq16Spec : Spec [i64, i64] [i64] :=
  fun (pa, pb, ()) m Q _ =>
    ∃ (bsA bsB : List UInt8) (R : Mem 64 → Prop),
      bsA.length = 16 ∧ bsB.length = 16 ∧
      (Eq (bsA.At pa) ⋆ Eq (bsB.At pb) ⋆ R) m ∧
      ∀ m', (Eq (bsA.At pa) ⋆ Eq (bsB.At pb) ⋆ R) m' →
        Q (if ctEq16 bsA bsB then 1#64 else 0#64, ()) m'

@[expose] public def memzeroBytesSpec : Spec [i64, i64] [] :=
  fun (buf, len, ()) m Q _ =>
    ∃ (old : List UInt8) (R : Mem 64 → Prop),
      old.length < 2 ^ 64 ∧ len = BitVec.ofNat 64 old.length ∧
      (Eq (old.At buf) ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate old.length 0).At buf) ⋆ R) m' → Q () m'

@[expose] public def ctMaskBytesSpec : Spec [i64, i64, .bool] [] :=
  fun (buf, len, keep, ()) m Q _ =>
    ∃ (cur : List UInt8) (R : Mem 64 → Prop),
      cur.length < 2 ^ 64 ∧ len = BitVec.ofNat 64 cur.length ∧
      (Eq (cur.At buf) ⋆ R) m ∧
      ∀ m', (Eq ((if keep then cur else List.replicate cur.length 0).At buf) ⋆ R) m' → Q () m'

@[expose] public def poly1305AccVal (h0 h1 h2 : BitVec 64) : Nat :=
  (h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat) % p1305

@[expose] public def poly1305BlocksSpec : Spec [i64, i64, i64, i64] [] :=
  fun (st24, ptr, nblocks, key16, ()) m Q _ =>
    ∃ (h0 h1 h2 : BitVec 64) (msg key : List UInt8) (R : Mem 64 → Prop),
      h2.toNat ≤ 4 ∧ 16 ≤ key.length ∧ key.length ≤ 2 ^ 64 ∧
      msg.length = 16 * nblocks.toNat ∧ msg.length ≤ 2 ^ 64 ∧
      (array64 st24 [h0, h1, h2] ⋆ Eq (msg.At ptr) ⋆ Eq (key.At key16) ⋆ R) m ∧
      ∀ (nh0 nh1 nh2 : BitVec 64) m',
        nh2.toNat ≤ 4 →
        poly1305AccVal nh0 nh1 nh2 =
          poly1305Blocks (poly1305Clamp (leBytesToNat (key.take 16)))
            (poly1305AccVal h0 h1 h2) msg →
        (array64 st24 [nh0, nh1, nh2] ⋆ Eq (msg.At ptr) ⋆ Eq (key.At key16) ⋆ R) m' →
        Q () m'

@[expose] public def poly1305StepBlockSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (st24, key16, m0, m1, m2, ()) m Q _ =>
    ∃ (h0 h1 h2 : BitVec 64) (key : List UInt8) (R : Mem 64 → Prop),
      h2.toNat ≤ 4 ∧ m2.toNat ≤ 1 ∧ 16 ≤ key.length ∧ key.length ≤ 2 ^ 64 ∧
      (array64 st24 [h0, h1, h2] ⋆ Eq (key.At key16) ⋆ R) m ∧
      ∀ (nh0 nh1 nh2 : BitVec 64) m',
        nh2.toNat ≤ 4 →
        poly1305AccVal nh0 nh1 nh2 =
          (((poly1305AccVal h0 h1 h2) +
            (m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 * m2.toNat)) *
            poly1305Clamp (leBytesToNat (key.take 16))) % p1305 →
        (array64 st24 [nh0, nh1, nh2] ⋆ Eq (key.At key16) ⋆ R) m' →
        Q () m'

@[expose] public def poly1305HornerTailSpec : Spec [i64, i64, i64, i64] [] :=
  fun (ptr, rem, init0, out16, ()) m Q _ =>
    ∃ (tail : List UInt8) (old0 old1 : BitVec 64) (R : Mem 64 → Prop),
      1 ≤ tail.length ∧ tail.length < 16 ∧
      rem = BitVec.ofNat 64 tail.length ∧ init0.toNat ≤ 1 ∧
      (Eq (tail.At ptr) ⋆ array64 out16 [old0, old1] ⋆ R) m ∧
      ∀ (m0 m1 : BitVec 64) m',
        m0.toNat + 2 ^ 64 * m1.toNat = leBytesToNat tail + init0.toNat * 2 ^ (8 * tail.length) →
        (Eq (tail.At ptr) ⋆ array64 out16 [m0, m1] ⋆ R) m' →
        Q () m'

@[expose] public def poly1305FinishSpec : Spec [i64, i64, i64] [] :=
  fun (tag16, st24, key32, ()) m Q _ =>
    ∃ (h0 h1 h2 : BitVec 64) (oldTag key : List UInt8) (R : Mem 64 → Prop),
      h2.toNat ≤ 4 ∧ oldTag.length = 16 ∧ key.length = 32 ∧
      (Eq (oldTag.At tag16) ⋆ array64 st24 [h0, h1, h2] ⋆ Eq (key.At key32) ⋆ R) m ∧
      ∀ m',
        let tag := natToLEBytes 16
          ((poly1305AccVal h0 h1 h2 + leBytesToNat ((key.drop 16).take 16)) % 2 ^ 128)
        (Eq (tag.At tag16) ⋆ array64 st24 [h0, h1, h2] ⋆ Eq (key.At key32) ⋆ R) m' →
        Q () m'

@[expose] public def poly1305FeedPaddedSpec : Spec [i64, i64, i64] [] :=
  fun (ws72, ptr, len, ()) m Q _ =>
    ∃ (otk : List UInt8) (h0 h1 h2 t0 t1 : BitVec 64) (seg : List UInt8) (R : Mem 64 → Prop),
      otk.length = 32 ∧ h2.toNat ≤ 4 ∧ seg.length < 2 ^ 64 ∧
      len = BitVec.ofNat 64 seg.length ∧
      (Eq (otk.At ws72) ⋆ array64 (ws72 + 32) [h0, h1, h2] ⋆
        array64 (ws72 + 56) [t0, t1] ⋆ Eq (seg.At ptr) ⋆ R) m ∧
      ∀ (nh0 nh1 nh2 nt0 nt1 : BitVec 64) m',
        nh2.toNat ≤ 4 →
        poly1305AccVal nh0 nh1 nh2 =
          poly1305Blocks (poly1305Clamp (leBytesToNat (otk.take 16)))
            (poly1305AccVal h0 h1 h2) (seg ++ pad16 seg) →
        (Eq (otk.At ws72) ⋆ array64 (ws72 + 32) [nh0, nh1, nh2] ⋆
          array64 (ws72 + 56) [nt0, nt1] ⋆ Eq (seg.At ptr) ⋆ R) m' →
        Q () m'

@[expose] public def poly1305AeadMacSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (tag16, ws72, aad, aad_len, ct, ct_len, ()) m Q _ =>
    ∃ (oldTag otk scr40 aadBs ctBs : List UInt8) (R : Mem 64 → Prop),
      oldTag.length = 16 ∧ otk.length = 32 ∧ scr40.length = 40 ∧
      aadBs.length < 2 ^ 64 ∧ ctBs.length < 2 ^ 64 ∧
      aad_len = BitVec.ofNat 64 aadBs.length ∧ ct_len = BitVec.ofNat 64 ctBs.length ∧
      (Eq (oldTag.At tag16) ⋆ Eq (otk.At ws72) ⋆ Eq (scr40.At (ws72 + 32)) ⋆
        Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R) m ∧
      ∀ (scr40' : List UInt8) m',
        scr40'.length = 40 →
        (Eq ((poly1305_mac otk (aeadMacData aadBs ctBs)).At tag16) ⋆
          Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32)) ⋆
          Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R) m' →
        Q () m'

@[expose] public def chachaQrMemSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (buf, oa, ob, oc, od, ()) m Q _ =>
    ∃ (ws : List (BitVec 32)) (ia ib ic id : Nat) (R : Mem 64 → Prop),
      ws.length = 16 ∧
      (∃ (ha : ia < ws.length) (hb : ib < ws.length) (hc : ic < ws.length) (hd : id < ws.length),
        ia ≠ ib ∧ ia ≠ ic ∧ ia ≠ id ∧ ib ≠ ic ∧ ib ≠ id ∧ ic ≠ id ∧
        oa = BitVec.ofNat 64 (4 * ia) ∧ ob = BitVec.ofNat 64 (4 * ib) ∧
        oc = BitVec.ofNat 64 (4 * ic) ∧ od = BitVec.ofNat 64 (4 * id) ∧
        (array (t := i32) buf ws ⋆ R) m ∧
        ∀ m',
          let (a', b', c', d') := chachaQuarterRound ws[ia] ws[ib] ws[ic] ws[id]
          let ws' := (((ws.set ia a').set ib b').set ic c').set id d'
          (array (t := i32) buf ws' ⋆ R) m' → Q () m')

@[expose] public def chacha20BlockSpec : Spec [i64, i64, i32, i64] [] :=
  fun (out64, key32, ctr, nonce12, ()) m Q _ =>
    ∃ (oldOut keyBs nonceBs : List UInt8) (R : Mem 64 → Prop),
      oldOut.length = 64 ∧ keyBs.length = 32 ∧ nonceBs.length = 12 ∧
      (Eq (oldOut.At out64) ⋆ Eq (keyBs.At key32) ⋆ Eq (nonceBs.At nonce12) ⋆ R) m ∧
      ∀ m',
        (Eq ((chacha20BlockBytes keyBs ctr nonceBs).At out64) ⋆
          Eq (keyBs.At key32) ⋆ Eq (nonceBs.At nonce12) ⋆ R) m' →
        Q () m'

@[expose] public def chacha20XorCoreSpec : Spec [i64, i64, i64, i64, i64, i32] [] :=
  fun (out, ks64, inp, len, kn44, ctr0, ()) m Q _ =>
    ∃ (oldOut oldKs inBs keyBs nonceBs : List UInt8) (R : Mem 64 → Prop),
      oldOut.length = inBs.length ∧ oldKs.length = 64 ∧
      keyBs.length = 32 ∧ nonceBs.length = 12 ∧
      inBs.length < 2 ^ 64 ∧ len = BitVec.ofNat 64 inBs.length ∧
      (Eq (oldOut.At out) ⋆ Eq (oldKs.At ks64) ⋆ Eq (inBs.At inp) ⋆
        Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R) m ∧
      ∀ (ks' : List UInt8) m',
        ks'.length = 64 →
        (Eq ((chacha20_xor keyBs ctr0 nonceBs inBs).At out) ⋆
          Eq (ks'.At ks64) ⋆ Eq (inBs.At inp) ⋆
          Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R) m' →
        Q () m'

@[expose] public def poly1305MacEnvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (tag_ws, key32, key_len, msg, msg_len, ()) m Q _ =>
    ∃ (ws0 keyBs msgBs : List UInt8) (R : Mem 64 → Prop),
      ws0.length = 56 ∧ keyBs.length < 2 ^ 64 ∧ msgBs.length < 2 ^ 64 ∧
      key_len = BitVec.ofNat 64 keyBs.length ∧ msg_len = BitVec.ofNat 64 msgBs.length ∧
      (Eq (ws0.At tag_ws) ⋆ Eq (keyBs.At key32) ⋆ Eq (msgBs.At msg) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (tagOut : List UInt8) (wsTail : List UInt8) m',
        tagOut.length = 16 → wsTail.length = 40 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ keyBs.length = 32) →
        (rc = 1#64 → tagOut = poly1305_mac keyBs msgBs ∧ wsTail = List.replicate 40 0) →
        (Eq ((tagOut ++ wsTail).At tag_ws) ⋆ Eq (keyBs.At key32) ⋆ Eq (msgBs.At msg) ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def chacha20XorEnvSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, ks64, knc48, knc_len, inp, len, ()) m Q _ =>
    ∃ (out0 ks0 kncBs inBs : List UInt8) (R : Mem 64 → Prop),
      out0.length = inBs.length ∧ ks0.length = 64 ∧
      kncBs.length < 2 ^ 64 ∧ inBs.length < 2 ^ 64 ∧
      knc_len = BitVec.ofNat 64 kncBs.length ∧ len = BitVec.ofNat 64 inBs.length ∧
      (Eq (out0.At out) ⋆ Eq (ks0.At ks64) ⋆ Eq (kncBs.At knc48) ⋆ Eq (inBs.At inp) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs ksOut : List UInt8) m',
        outBs.length = inBs.length → ksOut.length = 64 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ kncBs.length = 48) →
        (rc = 1#64 →
          outBs = chacha20_xor (kncBs.take 32) (u32FromLE (kncBs.drop 44))
            ((kncBs.drop 32).take 12) inBs ∧
          ksOut = List.replicate 64 0) →
        (Eq (outBs.At out) ⋆ Eq (ksOut.At ks64) ⋆ Eq (kncBs.At knc48) ⋆ Eq (inBs.At inp) ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def aeadSealEnvSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, kn44, aad, aad_len, pt, pt_len, ()) m Q _ =>
    (aeadMaxPtLen < pt_len.toNat ∧ Q (0#64, ()) m) ∨
    ∃ (ws0 knBs aadBs ptBs : List UInt8) (R : Mem 64 → Prop),
      ws0.length = ptBs.length + 88 ∧ knBs.length = 44 ∧
      aadBs.length < 2 ^ 64 ∧ ptBs.length ≤ aeadMaxPtLen ∧ ptBs.length + 88 ≤ 2 ^ 64 ∧
      aad_len = BitVec.ofNat 64 aadBs.length ∧ pt_len = BitVec.ofNat 64 ptBs.length ∧
      (Eq (ws0.At out_ws) ⋆ Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R) m ∧
      ∀ m',
        let outCtTag := aeadSealCombined (knBs.take 32) (knBs.drop 32) aadBs ptBs
        (Eq ((outCtTag ++ List.replicate 72 0).At out_ws) ⋆
          Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R) m' →
        Q (1#64, ()) m'

@[expose] public def aeadOpenEnvSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, kn44, aad, aad_len, ct_tag, ct_tag_len, ()) m Q _ =>
    ((ct_tag_len.toNat < 16 ∨ 16 + aeadMaxPtLen < ct_tag_len.toNat) ∧ Q (0#64, ()) m) ∨
    ∃ (ws0 knBs aadBs ctTagBs : List UInt8) (ctLen : Nat) (R : Mem 64 → Prop),
      ctTagBs.length = ctLen + 16 ∧ ws0.length = ctLen + 88 ∧ knBs.length = 44 ∧
      aadBs.length < 2 ^ 64 ∧ ctLen ≤ aeadMaxPtLen ∧ ctLen + 88 ≤ 2 ^ 64 ∧
      aad_len = BitVec.ofNat 64 aadBs.length ∧ ct_tag_len = BitVec.ofNat 64 ctTagBs.length ∧
      (Eq (ws0.At out_ws) ⋆ Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆
        Eq (ctTagBs.At ct_tag) ⋆ R) m ∧
      ∀ m',
        let (ok, ptOut) := aeadOpenCT (knBs.take 32) (knBs.drop 32) aadBs
          (ctTagBs.take ctLen) (ctTagBs.drop ctLen)
        let rc : BitVec 64 := if ok then 1#64 else 0#64
        (Eq ((ptOut ++ List.replicate 88 0).At out_ws) ⋆
          Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def envEntry (targetAs targetRs : List Ty) (spec : Spec targetAs targetRs)
    (as rs : List Ty) : Spec as rs :=
  if h : as = targetAs ∧ rs = targetRs then
    h.1 ▸ h.2 ▸ spec
  else
    fun _ _ _ _ => False

@[expose] public def chaChaPolyEnv : Env
  | "ct_eq16", as, rs => envEntry [i64, i64] [i64] ctEq16Spec as rs
  | "memzero_bytes", as, rs => envEntry [i64, i64] [] memzeroBytesSpec as rs
  | "ct_mask_bytes", as, rs => envEntry [i64, i64, .bool] [] ctMaskBytesSpec as rs
  | "poly1305_blocks", as, rs => envEntry [i64, i64, i64, i64] [] poly1305BlocksSpec as rs
  | "poly1305_step_block", as, rs =>
      envEntry [i64, i64, i64, i64, i64] [] poly1305StepBlockSpec as rs
  | "poly1305_horner_tail", as, rs =>
      envEntry [i64, i64, i64, i64] [] poly1305HornerTailSpec as rs
  | "poly1305_finish", as, rs => envEntry [i64, i64, i64] [] poly1305FinishSpec as rs
  | "poly1305_feed_padded", as, rs => envEntry [i64, i64, i64] [] poly1305FeedPaddedSpec as rs
  | "poly1305_aead_mac", as, rs =>
      envEntry [i64, i64, i64, i64, i64, i64] [] poly1305AeadMacSpec as rs
  | "chacha_qr_mem", as, rs => envEntry [i64, i64, i64, i64, i64] [] chachaQrMemSpec as rs
  | "chacha20_block", as, rs => envEntry [i64, i64, i32, i64] [] chacha20BlockSpec as rs
  | "chacha20_xor_core", as, rs =>
      envEntry [i64, i64, i64, i64, i64, i32] [] chacha20XorCoreSpec as rs
  | "poly1305_mac", as, rs =>
      envEntry [i64, i64, i64, i64, i64] [i64] poly1305MacEnvSpec as rs
  | "chacha20_xor", as, rs =>
      envEntry [i64, i64, i64, i64, i64, i64] [i64] chacha20XorEnvSpec as rs
  | "aead_chacha20_poly1305_seal", as, rs =>
      envEntry [i64, i64, i64, i64, i64, i64] [i64] aeadSealEnvSpec as rs
  | "aead_chacha20_poly1305_open", as, rs =>
      envEntry [i64, i64, i64, i64, i64, i64] [i64] aeadOpenEnvSpec as rs
  | _, _, _ => fun _ _ _ _ => False

/-! ## 5. Well-Formedness, Functional `wp` Proofs, and `ModuleOk` -/

public theorem ctEq16Body_wf : Func.Wf ctEq16Body := by t_wf_reify
public theorem memzeroBytesBody_wf : Func.Wf memzeroBytesBody := by t_wf_reify
public theorem ctMaskBytesBody_wf : Func.Wf ctMaskBytesBody := by t_wf_reify
public theorem poly1305BlocksBody_wf : Func.Wf poly1305BlocksBody := by t_wf_reify
public theorem poly1305StepBlockBody_wf : Func.Wf poly1305StepBlockBody := by t_wf_reify
public theorem poly1305HornerTailBody_wf : Func.Wf poly1305HornerTailBody := by t_wf_reify
public theorem poly1305FinishBody_wf : Func.Wf poly1305FinishBody := by t_wf_reify
public theorem poly1305FeedPaddedBody_wf : Func.Wf poly1305FeedPaddedBody := by t_wf_reify
public theorem poly1305AeadMacBody_wf : Func.Wf poly1305AeadMacBody := by t_wf_reify
public theorem chachaQrMemBody_wf : Func.Wf chachaQrMemBody := by t_wf_reify
public theorem chacha20BlockBody_wf : Func.Wf chacha20BlockBody := by t_wf_reify
public theorem chacha20XorCoreBody_wf : Func.Wf chacha20XorCoreBody := by t_wf_reify
public theorem poly1305MacBody_wf : Func.Wf poly1305MacBody := by t_wf_reify
public theorem chacha20XorBody_wf : Func.Wf chacha20XorBody := by t_wf_reify
public theorem aeadSealBody_wf : Func.Wf aeadSealBody := by t_wf_reify
public theorem aeadOpenBody_wf : Func.Wf aeadOpenBody := by t_wf_reify

public theorem chaChaPolyMod_checkAcyclic : chaChaPolyMod.checkAcyclic = true := by rfl

local macro "step_limbs" : tactic => `(tactic| (
  repeat (first
    | refine wp_umulw_mk _ _ _ fun _ _ _ => ?_
    | refine wp_addc_mk _ _ _ _ fun _ _ _ => ?_
    | refine wp_subb_mk _ _ _ _ fun _ _ _ => ?_)
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at *))

public theorem list2_eq {α : Type} {xs : List α} (h : xs.length = 2) :
    ∃ x0 x1, xs = [x0, x1] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at h
  exact ⟨x0, x1, rfl⟩

private theorem bv64_or_xor_eq_zero_iff (a0 a1 b0 b1 : BitVec 64) :
    ((a0 ^^^ b0) ||| (a1 ^^^ b1)) = 0#64 ↔ a0 = b0 ∧ a1 = b1 := by
  constructor
  · intro h
    have h0 : a0 ^^^ b0 = 0#64 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      have hb := congrArg (fun v => v[i]) h
      simp at hb; simp [hb.1]
    have h1 : a1 ^^^ b1 = 0#64 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      have hb := congrArg (fun v => v[i]) h
      simp at hb; simp [hb.2]
    exact ⟨by simpa [BitVec.xor_assoc] using congrArg (· ^^^ b0) h0,
      by simpa [BitVec.xor_assoc] using congrArg (· ^^^ b1) h1⟩
  · rintro ⟨rfl, rfl⟩; simp

public theorem ctEq16_wp (Γ : Env) :
    ∀ args m Q X, ctEq16Spec args m Q X → Func.wp Γ ctEq16Body args m Q X := by
  rintro ⟨pa, pb, ⟨⟩⟩ m Q X ⟨bsA, bsB, R, hA, hB, hm, hQ⟩
  obtain ⟨hlA, hfA⟩ := bytesToWords64_spec 2 bsA (by omega)
  obtain ⟨hlB, hfB⟩ := bytesToWords64_spec 2 bsB (by omega)
  obtain ⟨a0, a1, hwA⟩ := list2_eq hlA
  obtain ⟨b0, b1, hwB⟩ := list2_eq hlB
  rw [hwA] at hfA; rw [hwB] at hfB
  have hAtA : Eq (bsA.At pa) = array64 pa [a0, a1] := by
    rw [array64_eq_At pa [a0, a1] (by simp), hfA]
  have hAtB : Eq (bsB.At pb) = array64 pb [b0, b1] := by
    rw [array64_eq_At pb [b0, b1] (by simp), hfB]
  have hmA : (array64 pa [a0, a1] ⋆ (Eq (bsB.At pb) ⋆ R)) m := by rw [← hAtA]; exact sep_ac hm
  have hmB : (array64 pb [b0, b1] ⋆ (Eq (bsA.At pa) ⋆ R)) m := by rw [← hAtB]; exact sep_ac hm
  dsimp only [Func.wp, ctEq16Body]; wp_unfold
  refine ⟨a0, by simpa using loadVal_array64 (i := 0) (by simp) hmA,
    a1, by simpa using loadVal_array64 (i := 1) (by simp) hmA,
    b0, by simpa using loadVal_array64 (i := 0) (by simp) hmB,
    b1, by simpa using loadVal_array64 (i := 1) (by simp) hmB, ?_⟩
  have heq : (a0 ^^^ b0 ||| a1 ^^^ b1) = (0 : BitVec 64) ↔ ctEq16 bsA bsB = true := by
    rw [show (0 : BitVec 64) = 0#64 from rfl, bv64_or_xor_eq_zero_iff, ctEq16_iff_eq hA hB]
    constructor
    · rintro ⟨rfl, rfl⟩; rw [← hfA, ← hfB]
    · intro hab
      have h1 : u64FromLE bsA = u64FromLE bsB := by rw [hab]
      have h2 : u64FromLE (bsA.drop 8) = u64FromLE (bsB.drop 8) := by rw [hab]
      have ha : [a0, a1] = [u64FromLE bsA, u64FromLE (bsA.drop 8)] := by
        simpa [bytesToWords64] using hwA.symm
      have hb : [b0, b1] = [u64FromLE bsB, u64FromLE (bsB.drop 8)] := by
        simpa [bytesToWords64] using hwB.symm
      rw [h1, h2, ← hb] at ha
      simpa using ha
  have hite : (if (a0 ^^^ b0 ||| a1 ^^^ b1) = (0 : BitVec 64) then (1 : BitVec 64) else 0) =
      (if ctEq16 bsA bsB then 1#64 else 0#64) := by
    by_cases h0 : (a0 ^^^ b0 ||| a1 ^^^ b1) = (0 : BitVec 64)
    · simp only [h0, heq.mp h0, ↓reduceIte]; rfl
    · have hf : ctEq16 bsA bsB = false :=
        Bool.eq_false_iff.mpr fun ht => h0 (heq.mpr ht)
      simp only [h0, hf, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hite]
  exact hQ m hm

public theorem memzeroBytes_wp (Γ : Env) :
    ∀ args m Q X, memzeroBytesSpec args m Q X → Func.wp Γ memzeroBytesBody args m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨old, R, hlt, rfl, hm, hQ⟩
  dsimp only [Func.wp, memzeroBytesBody]; wp_unfold
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · have hlen0 : old.length = 0 := by
      have h1 : (BitVec.ofNat 64 old.length).toNat = 0 := by rw [h0]; rfl
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h1
    have hnil : old = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil; exact hQ m hm
  · have hpos : 0 < old.length := by
      rcases Nat.eq_zero_or_pos old.length with h0 | hp
      · exact False.elim (hne (by simp [h0]))
      · exact hp
    let zeros := List.replicate old.length (0 : UInt8)
    refine wp_loop_break_group
      (fun () m' => (Eq (zeros.At buf) ⋆ R) m')
      (fun n (i, ()) m1 => ∃ k : Nat, k < old.length ∧ n = old.length - 1 - k ∧
        i = BitVec.ofNat 64 k ∧ (Eq ((zeros.take k ++ old.drop k).At buf) ⋆ R) m1)
      (fun _ () m' hm' => by wp_unfold; exact hQ m' hm')
      (fun B L n ⟨i, ⟨⟩⟩ m1 hB hL ⟨k, hk, hn, hi, hm1⟩ => ?_)
      (fun B L _ hL => by
        wp_unfold
        exact hL (old.length - 1) (0#64, ()) m ⟨0, hpos, by omega, rfl, by simpa [zeros] using hm⟩)
    subst hi; wp_unfold
    have hcurLen : (zeros.take k ++ old.drop k).length = old.length := by
      simp [zeros]; omega
    obtain ⟨hok, hm2⟩ := storeu8_At (i := k) (0 : BitVec 8) (by omega) (by omega) hm1
    refine ⟨hok, ?_⟩
    have hset : (zeros.take k ++ old.drop k).set k 0 =
        zeros.take (k + 1) ++ old.drop (k + 1) := by
      have hz : zeros[k]'(by simp [zeros, hk]) = 0 := List.getElem_replicate _
      simpa [hz] using take_append_drop_set zeros old k (by simp [zeros, hk]) (by simp [zeros])
    change (Eq (((zeros.take k ++ old.drop k).set k 0).At buf) ⋆ R) _ at hm2
    rw [hset] at hm2
    have hi1 : BitVec.ofNat 64 k + (1 : BitVec 64) = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
    rw [hi1]
    refine ⟨fun hlt1 => ?_, fun hge1 => ?_⟩
    · have hk1 : k + 1 < old.length := by
        simpa [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] using hlt1
      exact hL (old.length - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
        ⟨k + 1, hk1, by omega, rfl, hm2⟩
    · have hk1 : k + 1 = old.length := by
        have hnot0 : ¬ ((BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 old.length) = true) := by
          simp [hge1]
        have hnot : ¬ (k + 1 < old.length) := by
          simpa [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] using hnot0
        omega
      rw [hk1, List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil,
        List.take_of_length_le (by simp [zeros])] at hm2
      exact hB () _ hm2

public theorem ctMaskBytes_wp (Γ : Env) :
    ∀ args m Q X, ctMaskBytesSpec args m Q X → Func.wp Γ ctMaskBytesBody args m Q X := by
  rintro ⟨buf, len, keep, ⟨⟩⟩ m Q X ⟨cur, R, hlt, rfl, hm, hQ⟩
  let target : List UInt8 := if keep then cur else List.replicate cur.length 0
  have htargetLen : target.length = cur.length := by cases keep <;> simp [target]
  dsimp only [Func.wp, ctMaskBytesBody]; wp_unfold
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · have hlen0 : cur.length = 0 := by
      have h1 : (BitVec.ofNat 64 cur.length).toNat = 0 := by rw [h0]; rfl
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h1
    have hnil : cur = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil; cases keep <;> exact hQ m hm
  · have hpos : 0 < cur.length := by
      rcases Nat.eq_zero_or_pos cur.length with h0 | hp
      · exact False.elim (hne (by simp [h0]))
      · exact hp
    refine wp_loop_break_group
      (fun () m' => (Eq (target.At buf) ⋆ R) m')
      (fun n (i, ()) m1 => ∃ k : Nat, k < cur.length ∧ n = cur.length - 1 - k ∧
        i = BitVec.ofNat 64 k ∧ (Eq ((target.take k ++ cur.drop k).At buf) ⋆ R) m1)
      (fun _ () m' hm' => by wp_unfold; exact hQ m' hm')
      (fun B L n ⟨i, ⟨⟩⟩ m1 hB hL ⟨k, hk, hn, hi, hm1⟩ => ?_)
      (fun B L _ hL => by
        wp_unfold
        exact hL (cur.length - 1) (0#64, ()) m ⟨0, hpos, by omega, rfl, by simpa using hm⟩)
    subst hi; wp_unfold
    have htkLen : (target.take k).length = k := List.length_take_of_le (by omega)
    have hcurLen : (target.take k ++ cur.drop k).length = cur.length := by
      rw [List.length_append, htkLen, List.length_drop]; omega
    have hcurAt : (target.take k ++ cur.drop k)[k]'(by omega) = cur[k] := by
      rw [List.getElem_append_right (by omega)]; simp [htkLen]
    refine ⟨BitVec.ofNat 8 ((target.take k ++ cur.drop k)[k]'(by omega)).toNat,
      loadu8_At (i := k) (by omega) (by omega) hm1, ?_⟩
    let maskVal : BitVec 8 := if keep then (255 : BitVec 8) else (0 : BitVec 8)
    obtain ⟨hok, hm2⟩ := storeu8_At (i := k)
      ((BitVec.ofNat 8 ((target.take k ++ cur.drop k)[k]'(by omega)).toNat) &&& maskVal)
      (by omega) (by omega) hm1
    refine ⟨hok, ?_⟩
    have hmasked :
        UInt8.ofNat (((BitVec.ofNat 8 ((target.take k ++ cur.drop k)[k]'(by omega)).toNat) &&&
          maskVal).toNat) = target[k]'(by omega) := by
      rw [hcurAt]
      cases keep
      · have hm0 : maskVal = 0#8 := rfl
        have ht0 : target[k]'(by omega) = 0 := by
          change (List.replicate cur.length (0 : UInt8))[k]'(by simp [hk]) = 0
          exact List.getElem_replicate _
        rw [hm0, BitVec.and_zero, ht0]
        rfl
      · have hm1' : maskVal = 255#8 := rfl
        have ht1 : target[k]'(by omega) = cur[k] := rfl
        have hall : (BitVec.ofNat 8 cur[k].toNat) &&& 255#8 = BitVec.ofNat 8 cur[k].toNat := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and]
          change (BitVec.ofNat 8 cur[k].toNat).toNat &&& (2 ^ 8 - 1) = _
          rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_mod]
        rw [hm1', hall, ht1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cur[k].toNat_lt,
          UInt8.ofNat_toNat]
    rw [hmasked,
      take_append_drop_set target cur k (by omega) htargetLen] at hm2
    have hi1 : BitVec.ofNat 64 k + (1 : BitVec 64) = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
    rw [hi1]
    refine ⟨fun hlt1 => ?_, fun hge1 => ?_⟩
    · have hk1 : k + 1 < cur.length := by
        simpa [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] using hlt1
      exact hL (cur.length - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
        ⟨k + 1, hk1, by omega, rfl, hm2⟩
    · have hk1 : k + 1 = cur.length := by
        have hnot0 : ¬ ((BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 cur.length) = true) := by
          simp [hge1]
        have hnot : ¬ (k + 1 < cur.length) := by
          simpa [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] using hnot0
        omega
      rw [hk1, List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil,
        List.take_of_length_le (by omega)] at hm2
      exact hB () _ hm2

private theorem poly1305ClampK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {key16 : BitVec 64} {key : List UInt8} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (h16 : 16 ≤ key.length) (hlen : key.length ≤ 2 ^ 64)
    (hm : (Eq (key.At key16) ⋆ R) m)
    (hk : ∀ r0 r1 s1 : BitVec 64,
      r0.toNat < 2 ^ 60 → r1.toNat < 2 ^ 60 → r1.toNat % 4 = 0 →
      s1.toNat = r1.toNat + r1.toNat / 4 →
      r0.toNat + 2 ^ 64 * r1.toNat = poly1305Clamp (leBytesToNat (key.take 16)) →
      wp Γ Q X (k r0 r1 s1) m) :
    wp Γ Q X (poly1305ClampK key16 k) m := by
  have hsplit : key = key.take 16 ++ key.drop 16 := (List.take_append_drop 16 key).symm
  have htk16 : (key.take 16).length = 16 := List.length_take_of_le h16
  obtain ⟨hl, hf⟩ := bytesToWords64_spec 2 (key.take 16) (by omega)
  obtain ⟨r0_raw, r1_raw, hw⟩ := list2_eq hl
  rw [hw] at hf
  have hAt : Eq (key.At key16) =
      (array64 key16 [r0_raw, r1_raw] ⋆ Eq ((key.drop 16).At (key16 + 16))) := by
    conv => lhs; rw [hsplit]
    rw [eq_append_At key16 (key.take 16) (key.drop 16) (by rw [htk16, List.length_drop]; omega),
      htk16, array64_eq_At key16 [r0_raw, r1_raw] (by simp), hf]
    rfl
  have hmA : (array64 key16 [r0_raw, r1_raw] ⋆ (Eq ((key.drop 16).At (key16 + 16)) ⋆ R)) m := by
    rw [hAt] at hm; exact sep_ac hm
  unfold poly1305ClampK; wp_unfold
  refine ⟨r0_raw, by simpa using loadVal_array64 (i := 0) (by simp) hmA,
    r1_raw, by simpa using loadVal_array64 (i := 1) (by simp) hmA, ?_⟩
  obtain ⟨hr0, hr1, hmod4, hclamp⟩ := poly1305Clamp_bounds r0_raw r1_raw
  let r0 := r0_raw &&& poly1305ClampMask0
  let r1 := r1_raw &&& poly1305ClampMask1
  have hsh : (r1 >>> 2).toNat = r1.toNat / 4 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hs1 : (r1 + (r1 >>> 2)).toNat = r1.toNat + r1.toNat / 4 := by
    have hlt64 : r1.toNat + r1.toNat / 4 < 2 ^ 64 := by
      have hr1_lt : r1.toNat < 2 ^ 60 := hr1
      have hdiv_lt : r1.toNat / 4 < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr1_lt
      have hsum_lt : r1.toNat + r1.toNat / 4 < 2 ^ 61 := by
        simpa [show 2 ^ 60 + 2 ^ 60 = 2 ^ 61 from rfl] using Nat.add_lt_add hr1_lt hdiv_lt
      exact Nat.lt_of_lt_of_le hsum_lt (Nat.pow_le_pow_right (by decide) (by decide : 61 ≤ 64))
    rw [BitVec.toNat_add, hsh, Nat.mod_eq_of_lt hlt64]
  have hle16 : leBytesToNat (key.take 16) = r0_raw.toNat + 2 ^ 64 * r1_raw.toNat := by
    rw [← hf]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, u64ToLE]
    rw [leBytesToNat_append, natToLEBytes_length, leBytesToNat_natToLEBytes,
      leBytesToNat_natToLEBytes, show 8 * 8 = 64 from rfl,
      Nat.mod_eq_of_lt r0_raw.isLt, Nat.mod_eq_of_lt r1_raw.isLt]
  rw [← hle16] at hclamp
  exact hk r0 r1 (r1 + (r1 >>> 2)) hr0 hr1 hmod4 hs1 hclamp

private theorem poly1305StepK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (r0 r1 s1 h0 h1 h2 m0 m1 m2 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (hr1_4 : r1.toNat % 4 = 0)
    (hs1 : s1.toNat = r1.toNat + r1.toNat / 4)
    (hh2 : h2.toNat ≤ 4) (hm2 : m2.toNat ≤ 1)
    (hk : ∀ nh0 nh1 nh2 : BitVec 64,
      nh2.toNat ≤ 4 →
      poly1305AccVal nh0 nh1 nh2 =
        (((poly1305AccVal h0 h1 h2) + (m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 * m2.toNat)) *
          (r0.toNat + 2 ^ 64 * r1.toNat)) % p1305 →
      wp Γ Q X (k nh0 nh1 nh2) m) :
    wp Γ Q X (poly1305StepK r0 r1 s1 h0 h1 h2 m0 m1 m2 k) m := by
  unfold poly1305StepK
  step_limbs
  rename_i a0 c0 ha0 a1 c1 ha1 a2 c2 ha2 t0_lo t0_hi ht0 t1_lo t1_hi ht1
    d0_lo cd0 hd0_lo d0_hi cd0_hi hd0_hi u0_lo u0_hi hu0 u1_lo u1_hi hu1
  wp_unfold
  step_limbs
  rename_i v_lo cv0 hv_lo v_hi cv1 hv_hi w_lo cw0 hw_lo w_hi cw1 hw_hi
    d1_lo cd1 hd1_lo d1_hi cd1_hi hd1_hi
  wp_unfold
  step_limbs
  rename_i nh0 cf0 hnh0 nh1 cf1 hnh1 nh2 cf2 hnh2
  have ⟨hnh2_le, hmod⟩ := poly1305Step_arith
    (a0 := a0) (a1 := a1) (a2 := a2) (d0_lo := d0_lo) (d0_hi := d0_hi)
    (v_lo := v_lo) (v_hi := v_hi) (w_lo := w_lo) (w_hi := w_hi)
    (d1_lo := d1_lo) (d1_hi := d1_hi) (nh0 := nh0) (nh1 := nh1) (nh2 := nh2)
    hr0 hr1 hr1_4 hs1 hh2 hm2
    ha0 ha1 ha2 ht0 ht1 hd0_lo hd0_hi hu0 hu1 hv_lo hv_hi
    hw_lo (by simpa [show (0#64).toNat = 0 from rfl] using hw_hi)
    hd1_lo (by simpa [show (0#64).toNat = 0 from rfl] using hd1_hi)
    hnh0 (by simpa [show (0#64).toNat = 0 from rfl] using hnh1)
    (by simpa [show (0#64).toNat = 0 from rfl] using hnh2)
  exact hk nh0 nh1 nh2 hnh2_le hmod

public theorem wp_call_direct {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    (hspec : Γ f as bs (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hspec, fun _ _ h => h, fun _ _ _ _ h => h⟩

local macro "step_call" : tactic => `(tactic| (
  apply wp_call_direct
  simp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]))

private theorem load_st24_spec {m : Mem 64} (st24 h0 h1 h2 : BitVec 64)
    {R : Mem 64 → Prop} (hm : (array64 st24 [h0, h1, h2] ⋆ R) m) :
    loadVal m i64 st24 = some h0 ∧
      loadVal m i64 (st24 + 8) = some h1 ∧
      loadVal m i64 (st24 + 16) = some h2 :=
  ⟨by simpa using loadVal_array64 (i := 0) (by simp) hm,
   by simpa using loadVal_array64 (i := 1) (by simp) hm,
   by simpa using loadVal_array64 (i := 2) (by simp) hm⟩

private theorem store_st24_spec (st24 h0 h1 h2 nh0 nh1 nh2 : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 st24 [h0, h1, h2] ⋆ R) m) :
    storeOk m i64 st24 ∧
    storeOk (storeMem m i64 st24 nh0) i64 (st24 + 8) ∧
    storeOk (storeMem (storeMem m i64 st24 nh0) i64 (st24 + 8) nh1) i64 (st24 + 16) ∧
    (array64 st24 [nh0, nh1, nh2] ⋆ R)
      (storeMem (storeMem (storeMem m i64 st24 nh0) i64 (st24 + 8) nh1) i64 (st24 + 16) nh2) := by
  obtain ⟨ok0, hm0⟩ := store_array64 (i := 0) nh0 (by simp) hm
  simp only [Nat.mul_zero, BitVec.add_zero] at ok0 hm0
  obtain ⟨ok1, hm1⟩ := store_array64 (i := 1) nh1 (by simp) hm0
  obtain ⟨ok2, hm2⟩ := store_array64 (i := 2) nh2 (by simp) hm1
  exact ⟨ok0, by simpa using ok1, by simpa using ok2, by simpa using hm2⟩

public theorem poly1305StepBlock_wp (Γ : Env) :
    ∀ args m Q X, poly1305StepBlockSpec args m Q X →
      Func.wp Γ poly1305StepBlockBody args m Q X := by
  rintro ⟨st24, key16, m0, m1, m2, ⟨⟩⟩ m Q X ⟨h0, h1, h2, key, R, hh2, hm2, h16, hklen, hm, hQ⟩
  dsimp only [Func.wp, poly1305StepBlockBody]
  refine poly1305ClampK_spec h16 hklen (R := array64 st24 [h0, h1, h2] ⋆ R) (sep_ac hm)
    fun r0 r1 s1 hr0 hr1 hr1_4 hs1 hclamp => ?_
  wp_unfold
  have ⟨hl0, hl1, hl2⟩ := load_st24_spec st24 h0 h1 h2 (R := Eq (key.At key16) ⋆ R) (sep_ac hm)
  refine ⟨h0, hl0, h1, hl1, h2, hl2, ?_⟩
  refine poly1305StepK_spec r0 r1 s1 h0 h1 h2 m0 m1 m2 hr0 hr1 hr1_4 hs1 hh2 hm2
    fun nh0 nh1 nh2 hnh2 hacc => ?_
  wp_unfold
  have ⟨ok0, ok1, ok2, hm'⟩ :=
    store_st24_spec st24 h0 h1 h2 nh0 nh1 nh2 (R := Eq (key.At key16) ⋆ R) (sep_ac hm)
  exact ⟨ok0, ok1, ok2, hQ nh0 nh1 nh2 _ hnh2 (hclamp ▸ hacc) (sep_ac hm')⟩

public theorem poly1305Blocks_wp (Γ : Env) :
    ∀ args m Q X, poly1305BlocksSpec args m Q X → Func.wp Γ poly1305BlocksBody args m Q X := by
  rintro ⟨st24, ptr, nblocks, key16, ⟨⟩⟩ m Q X
    ⟨h0, h1, h2, msg, key, R, hh2, h16, hklen, hmlen, hmbound, hm, hQ⟩
  let rClamp := poly1305Clamp (leBytesToNat (key.take 16))
  dsimp only [Func.wp, poly1305BlocksBody]; wp_unfold
  refine ⟨fun h0blk => ?_, fun hneblk => ?_⟩
  · have hnb0 : nblocks.toNat = 0 := by rw [h0blk]; rfl
    have hnil : msg = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact hQ h0 h1 h2 m hh2 rfl hm
  · have hnbPos : 0 < nblocks.toNat := by
      rcases Nat.eq_zero_or_pos nblocks.toNat with h0' | hp
      · exact False.elim (hneblk (BitVec.eq_of_toNat_eq h0'))
      · exact hp
    refine poly1305ClampK_spec h16 hklen
      (R := array64 st24 [h0, h1, h2] ⋆ Eq (msg.At ptr) ⋆ R) (sep_ac hm)
      fun r0 r1 s1 hr0 hr1 hr1_4 hs1 hclamp => ?_
    wp_unfold
    have ⟨hl0, hl1, hl2⟩ :=
      load_st24_spec st24 h0 h1 h2 (R := Eq (msg.At ptr) ⋆ Eq (key.At key16) ⋆ R) (sep_ac hm)
    refine ⟨h0, hl0, h1, hl1, h2, hl2, ?_⟩
    refine wp_loop_break_group
      (fun (oh0, oh1, oh2, ()) m' =>
        m' = m ∧ oh2.toNat ≤ 4 ∧
        poly1305AccVal oh0 oh1 oh2 = poly1305Blocks rClamp (poly1305AccVal h0 h1 h2) msg)
      (fun n (cp, rem, ch0, ch1, ch2, ()) m1 =>
        m1 = m ∧ 0 < rem.toNat ∧ rem.toNat ≤ nblocks.toNat ∧ n = rem.toNat - 1 ∧
        cp = ptr + BitVec.ofNat 64 (16 * (nblocks.toNat - rem.toNat)) ∧
        ch2.toNat ≤ 4 ∧
        poly1305Blocks rClamp (poly1305AccVal ch0 ch1 ch2)
          (msg.drop (16 * (nblocks.toNat - rem.toNat))) =
          poly1305Blocks rClamp (poly1305AccVal h0 h1 h2) msg)
      (fun _ ⟨oh0, oh1, oh2, ⟨⟩⟩ m' ⟨hmEq, hoh2, hacc⟩ => ?_)
      (fun B L n ⟨cp, rem, ch0, ch1, ch2, ⟨⟩⟩ m1 hB hL
        ⟨hmEq, hremPos, hremLe, hn, hcp, hch2, hinv⟩ => ?_)
      (fun B L _ hL => by
        wp_unfold
        exact hL (nblocks.toNat - 1) (ptr, nblocks, h0, h1, h2, ()) m
          ⟨rfl, hnbPos, Nat.le_refl _, rfl, by simp, hh2, by simp⟩)
    · subst hmEq; wp_unfold
      have ⟨ok0, ok1, ok2, hm'⟩ := store_st24_spec st24 h0 h1 h2 oh0 oh1 oh2
        (R := Eq (msg.At ptr) ⋆ Eq (key.At key16) ⋆ R) (sep_ac hm)
      exact ⟨ok0, ok1, ok2, hQ oh0 oh1 oh2 _ hoh2 hacc (sep_ac hm')⟩
    · subst m1 hcp
      let off := 16 * (nblocks.toNat - rem.toNat)
      let remBs := msg.drop off
      have hremLen : remBs.length = 16 * rem.toNat := by simp [remBs, off, hmlen]; omega
      have hblk16 : (remBs.take 16).length = 16 := List.length_take_of_le (by omega)
      obtain ⟨hlB, hfB⟩ := bytesToWords64_spec 2 (remBs.take 16) (by omega)
      obtain ⟨m0, m1', hwB⟩ := list2_eq hlB
      rw [hwB] at hfB
      have hsplitMsg : msg = msg.take off ++ (remBs.take 16 ++ remBs.drop 16) := by
        rw [List.take_append_drop, List.take_append_drop]
      have hAtMsg : Eq (msg.At ptr) =
          (array64 (ptr + BitVec.ofNat 64 off) [m0, m1'] ⋆
            (Eq ((msg.take off).At ptr) ⋆
              Eq ((remBs.drop 16).At (ptr + BitVec.ofNat 64 off + 16)))) := by
        conv => lhs; rw [hsplitMsg]
        have htkOff : (msg.take off).length = off := List.length_take_of_le (by omega)
        rw [eq_append_At ptr (msg.take off) (remBs.take 16 ++ remBs.drop 16)
              (by rw [htkOff, List.take_append_drop]; omega),
            htkOff,
            eq_append_At (ptr + BitVec.ofNat 64 off) (remBs.take 16) (remBs.drop 16)
              (by rw [hblk16, List.length_drop]; omega),
            hblk16, array64_eq_At (ptr + BitVec.ofNat 64 off) [m0, m1'] (by simp), hfB]
        ac_rfl
      have hmBlk :
          (array64 (ptr + BitVec.ofNat 64 off) [m0, m1'] ⋆
            ((Eq ((msg.take off).At ptr) ⋆
              Eq ((remBs.drop 16).At (ptr + BitVec.ofNat 64 off + 16))) ⋆
              array64 st24 [h0, h1, h2] ⋆ Eq (key.At key16) ⋆ R)) m := by
        have hm1 : (Eq (msg.At ptr) ⋆ (array64 st24 [h0, h1, h2] ⋆ Eq (key.At key16) ⋆ R)) m :=
          sep_ac hm
        rw [hAtMsg] at hm1; exact sep_ac hm1
      wp_unfold
      refine ⟨m0, by simpa using loadVal_array64 (i := 0) (by simp) hmBlk,
        m1', by simpa using loadVal_array64 (i := 1) (by simp) hmBlk, ?_⟩
      refine poly1305StepK_spec r0 r1 s1 ch0 ch1 ch2 m0 m1' 1#64 hr0 hr1 hr1_4 hs1 hch2
        (by decide) fun nh0 nh1 nh2 hnh2 hstep => ?_
      wp_unfold
      have hblkVal : m0.toNat + 2 ^ 64 * m1'.toNat + 2 ^ 128 * (1#64).toNat =
          poly1305BlockVal (remBs.take 16) := by
        dsimp only [poly1305BlockVal]
        rw [hblk16, ← hfB]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, u64ToLE]
        rw [leBytesToNat_append, natToLEBytes_length, leBytesToNat_natToLEBytes,
          leBytesToNat_natToLEBytes, show 8 * 8 = 64 from rfl,
          Nat.mod_eq_of_lt m0.isLt, Nat.mod_eq_of_lt m1'.isLt]
        rfl
      have hchunk : poly1305Blocks rClamp (poly1305AccVal ch0 ch1 ch2) remBs =
          poly1305Blocks rClamp (poly1305AccVal nh0 nh1 nh2) (remBs.drop 16) := by
        have hneR : remBs ≠ [] := fun hnil => by rw [hnil] at hremLen; simp at hremLen; omega
        rw [poly1305Blocks_chunk rClamp _ remBs hneR, hstep, hblkVal, hclamp]
      have hnrem : (rem - (1 : BitVec 64)).toNat = rem.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def]; change 1 ≤ rem.toNat; exact hremPos)]; rfl
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hnremPos : 0 < (rem - (1 : BitVec 64)).toNat := by
          rcases Nat.eq_zero_or_pos (rem - (1 : BitVec 64)).toNat with h0' | hp
          · exact False.elim (hmore (BitVec.eq_of_toNat_eq h0'))
          · exact hp
        have hoff' : ptr + BitVec.ofNat 64 off + (16 : BitVec 64) =
            ptr + BitVec.ofNat 64 (16 * (nblocks.toNat - (rem - (1 : BitVec 64)).toNat)) := by
          rw [BitVec.add_assoc]
          congr 1
          apply BitVec.eq_of_toNat_eq
          have h1 : off + 16 = 16 * (nblocks.toNat - (rem.toNat - 1)) := by dsimp [off]; omega
          have hlt64 : 16 * (nblocks.toNat - (rem.toNat - 1)) < 2 ^ 64 := by
            have h1le : 1 ≤ rem.toNat - 1 := by omega
            have hsubLt : nblocks.toNat - (rem.toNat - 1) < nblocks.toNat := by omega
            have hmulLt : 16 * (nblocks.toNat - (rem.toNat - 1)) < 16 * nblocks.toNat :=
              Nat.mul_lt_mul_of_pos_left hsubLt (by decide)
            omega
          rw [hnrem, ← h1]
          simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : off + 16 < 2 ^ 64)]
        have hdrop' : remBs.drop 16 =
            msg.drop (16 * (nblocks.toNat - (rem - (1 : BitVec 64)).toNat)) := by
          dsimp only [remBs, off]
          rw [List.drop_drop, hnrem, show 16 * (nblocks.toNat - rem.toNat) + 16 =
            16 * (nblocks.toNat - (rem.toNat - 1)) by omega]
        rw [hchunk, hdrop'] at hinv
        exact hL ((rem - (1 : BitVec 64)).toNat - 1)
          (ptr + BitVec.ofNat 64 off + 16, rem - 1, nh0, nh1, nh2, ()) m (by omega)
          ⟨rfl, hnremPos, by omega, rfl, hoff', hnh2, hinv⟩
      · have hrem1 : rem.toNat = 1 := by
          have h0' : (rem - (1 : BitVec 64)).toNat = 0 := by rw [hdone]; rfl
          omega
        have hdropNil : remBs.drop 16 = [] := List.drop_eq_nil_of_le (by omega)
        rw [hchunk, hdropNil, poly1305Blocks_nil] at hinv
        exact hB (nh0, nh1, nh2, ()) m ⟨rfl, hnh2, hinv⟩

public theorem poly1305HornerTail_wp (Γ : Env) :
    ∀ args m Q X, poly1305HornerTailSpec args m Q X →
      Func.wp Γ poly1305HornerTailBody args m Q X := by
  rintro ⟨ptr, rem, init0, out16, ⟨⟩⟩ m Q X
    ⟨tail, old0, old1, R, h1, h16, rfl, hinit, hm, hQ⟩
  dsimp only [Func.wp, poly1305HornerTailBody]
  refine wp_loop_break_group
    (fun (m0, m1, ()) m' =>
      m' = m ∧
      m0.toNat + 2 ^ 64 * m1.toNat = leBytesToNat tail + init0.toNat * 2 ^ (8 * tail.length))
    (fun n (idx, acc0, acc1, ()) m1 =>
      ∃ k : Nat, 1 ≤ k ∧ k ≤ tail.length ∧ n = k - 1 ∧ m1 = m ∧
        idx = BitVec.ofNat 64 k ∧
        acc0.toNat + 2 ^ 64 * acc1.toNat =
          leBytesToNat (tail.drop k) + init0.toNat * 2 ^ (8 * (tail.length - k)))
    (fun _ ⟨m0, m1, ⟨⟩⟩ m' ⟨hmEq, hval⟩ => ?_)
    (fun B L n ⟨idx, acc0, acc1, ⟨⟩⟩ m1 hB hL ⟨k, hk1, hkLe, hn, hmEq, hidx, hval⟩ => ?_)
    (fun B L _ hL => by
      wp_unfold
      refine hL (tail.length - 1) (BitVec.ofNat 64 tail.length, init0, 0#64, ()) m
        ⟨tail.length, h1, Nat.le_refl _, rfl, rfl, rfl, ?_⟩
      simp [List.drop_eq_nil_of_le (Nat.le_refl tail.length), leBytesToNat])
  · subst m'; wp_unfold
    have hmOut : (array64 out16 [old0, old1] ⋆ (Eq (tail.At ptr) ⋆ R)) m := sep_ac hm
    obtain ⟨ok0, hm0⟩ := store_array64 (i := 0) m0 (by simp) hmOut
    simp only [Nat.mul_zero, BitVec.add_zero] at ok0 hm0
    obtain ⟨ok1, hm1⟩ := store_array64 (i := 1) m1 (by simp) hm0
    have hm1' : (array64 out16 [m0, m1] ⋆ (Eq (tail.At ptr) ⋆ R)) _ := hm1
    exact ⟨ok0, by simpa using ok1, hQ m0 m1 _ hval (sep_ac hm1')⟩
  · subst m1 hidx; wp_unfold
    have hkm1_eq : BitVec.ofNat 64 k - (1 : BitVec 64) = BitVec.ofNat 64 (k - 1) := by
      apply BitVec.eq_of_toNat_eq
      have hle1 : (1 : BitVec 64) ≤ BitVec.ofNat 64 k := by
        rw [BitVec.le_def]
        change 1 ≤ (BitVec.ofNat 64 k).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        exact hk1
      rw [BitVec.toNat_sub_of_le hle1, show (1 : BitVec 64).toNat = 1 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)]
    rw [hkm1_eq]
    have hmTail : (Eq (tail.At ptr) ⋆ (array64 out16 [old0, old1] ⋆ R)) m := sep_ac hm
    refine ⟨BitVec.ofNat 8 (tail[k - 1]'(by omega)).toNat,
      loadu8_At (i := k - 1) (by omega) (by omega) hmTail, ?_⟩
    have hacc1_lt : acc1.toNat < 2 ^ 56 := by
      have hdl : (tail.drop k).length = tail.length - k := List.length_drop
      have hle_lt := leBytesToNat_lt (tail.drop k)
      rw [hdl] at hle_lt
      have hpow_le : 2 ^ (8 * (tail.length - k)) ≤ 2 ^ (8 * 14) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hinit_le : init0.toNat * 2 ^ (8 * (tail.length - k)) ≤ 2 ^ (8 * 14) := by
        calc init0.toNat * 2 ^ (8 * (tail.length - k))
          _ ≤ 1 * 2 ^ (8 * (tail.length - k)) := Nat.mul_le_mul_right _ hinit
          _ ≤ 2 ^ (8 * 14) := by simpa using hpow_le
      have htot_lt : acc0.toNat + 2 ^ 64 * acc1.toNat < 2 ^ 120 := by
        have h113 : 2 ^ 112 + 2 ^ 112 < 2 ^ 120 := by decide
        omega
      have h120 : 2 ^ 120 = 2 ^ 64 * 2 ^ 56 := (Nat.pow_add 2 64 56).symm
      rw [h120] at htot_lt
      have hmul_lt : 2 ^ 64 * acc1.toNat < 2 ^ 64 * 2 ^ 56 := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have hstep := horner_step_arith (acc0 := acc0) (acc1 := acc1)
      (b8 := BitVec.ofNat 8 (tail[k - 1]'(by omega)).toNat) hacc1_lt
    dsimp only at hstep
    have hb_toNat : (BitVec.ofNat 8 (tail[k - 1]'(by omega)).toNat).toNat =
        (tail[k - 1]'(by omega)).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tail[k - 1]'(by omega)).toNat_lt]
    have hnextVal :
        ((acc0 <<< 8) ||| (BitVec.ofNat 8 (tail[k - 1]'(by omega)).toNat).setWidth 64).toNat +
          2 ^ 64 * ((acc1 <<< 8) ||| (acc0 >>> 56)).toNat =
        leBytesToNat (tail.drop (k - 1)) + init0.toNat * 2 ^ (8 * (tail.length - (k - 1))) := by
      rw [hstep, hb_toNat, hval, List.drop_eq_getElem_cons (by omega : k - 1 < tail.length),
        show k - 1 + 1 = k by omega, leBytesToNat]
      have hexp : 2 ^ (8 * (tail.length - (k - 1))) = 256 * 2 ^ (8 * (tail.length - k)) := by
        rw [show 8 * (tail.length - (k - 1)) = 8 + 8 * (tail.length - k) by omega, Nat.pow_add]
      rw [hexp]
      generalize 2 ^ (8 * (tail.length - k)) = P
      grind
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hkm1_pos : 1 ≤ k - 1 := by
        rcases Nat.eq_zero_or_pos (k - 1) with h0' | hp
        · exact False.elim (hmore (by simp [h0']))
        · exact hp
      exact hL (k - 1 - 1) (BitVec.ofNat 64 (k - 1), _, _, ()) m (by omega)
        ⟨k - 1, hkm1_pos, by omega, rfl, rfl, rfl, hnextVal⟩
    · have hk_eq1 : k = 1 := by
        have h0' : (BitVec.ofNat 64 (k - 1)).toNat = 0 := by rw [hdone]; rfl
        have h0'' : k - 1 = 0 := by
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)] using h0'
        omega
      subst hk_eq1
      simpa using hB (_, _, ()) m ⟨rfl, by simpa using hnextVal⟩

public theorem le_pow64_of_le64 {n : Nat} (h : n ≤ 64) : n ≤ 2 ^ 64 :=
  Nat.le_trans h (Nat.le_trans (by decide : 64 ≤ 2 ^ 6)
    (Nat.pow_le_pow_right (by decide) (by decide : 6 ≤ 64)))

public theorem poly1305Finish_wp (Γ : Env) :
    ∀ args m Q X, poly1305FinishSpec args m Q X → Func.wp Γ poly1305FinishBody args m Q X := by
  rintro ⟨tag16, st24, key32, ⟨⟩⟩ m Q X ⟨h0, h1, h2, oldTag, key, R, hh2, htagL, hkeyL, hm, hQ⟩
  obtain ⟨hlT, hfT⟩ := bytesToWords64_spec 2 oldTag (by omega)
  obtain ⟨ot0, ot1, hwT⟩ := list2_eq hlT; rw [hwT] at hfT
  have hAtTag : Eq (oldTag.At tag16) = array64 tag16 [ot0, ot1] := by
    rw [array64_eq_At tag16 [ot0, ot1] (le_pow64_of_le64 (by simp)), hfT]
  have hkSplit : key = key.take 16 ++ key.drop 16 := (List.take_append_drop 16 key).symm
  have hkDropL : (key.drop 16).length = 16 := by simp [hkeyL]
  obtain ⟨hlS, hfS⟩ := bytesToWords64_spec 2 (key.drop 16) (by omega)
  obtain ⟨s0, s1_pad, hwS⟩ := list2_eq hlS; rw [hwS] at hfS
  have hAtKey : Eq (key.At key32) =
      (Eq ((key.take 16).At key32) ⋆ array64 (key32 + 16) [s0, s1_pad]) := by
    conv => lhs; rw [hkSplit]
    have htk16 : (key.take 16).length = 16 := List.length_take_of_le (by omega)
    rw [eq_append_At key32 (key.take 16) (key.drop 16)
          (le_pow64_of_le64 (by rw [htk16, hkDropL]; decide)),
      htk16, array64_eq_At (key32 + 16) [s0, s1_pad] (le_pow64_of_le64 (by simp)), hfS]
    rfl
  dsimp only [Func.wp, poly1305FinishBody]; wp_unfold
  have ⟨hl0, hl1, hl2⟩ :=
    load_st24_spec st24 h0 h1 h2 (R := Eq (oldTag.At tag16) ⋆ Eq (key.At key32) ⋆ R) (sep_ac hm)
  refine ⟨h0, hl0, h1, hl1, h2, hl2, ?_⟩
  step_limbs
  rename_i g0 gc0 hg0 g1 gc1 hg1 g2 gc2 hg2
  wp_unfold
  have hmS :
      (array64 (key32 + 16) [s0, s1_pad] ⋆
        (Eq ((key.take 16).At key32) ⋆ Eq (oldTag.At tag16) ⋆
          array64 st24 [h0, h1, h2] ⋆ R)) m := by
    have hm1 : (Eq (key.At key32) ⋆ (Eq (oldTag.At tag16) ⋆ array64 st24 [h0, h1, h2] ⋆ R)) m :=
      sep_ac hm
    rw [hAtKey] at hm1; exact sep_ac hm1
  refine ⟨s0, by simpa using loadVal_array64 (i := 0) (by simp) hmS,
    s1_pad, by simpa [BitVec.add_assoc] using loadVal_array64 (i := 1) (by simp) hmS, ?_⟩
  step_limbs
  rename_i t0 tc0 ht0 t1 tc1 ht1
  wp_unfold
  have hmTag :
      (array64 tag16 [ot0, ot1] ⋆ (array64 st24 [h0, h1, h2] ⋆ Eq (key.At key32) ⋆ R)) m := by
    rw [← hAtTag]; exact sep_ac hm
  obtain ⟨ok0, hm0⟩ := store_array64 (i := 0) t0 (by simp) hmTag
  simp only [Nat.mul_zero, BitVec.add_zero] at ok0 hm0
  obtain ⟨ok1, hm1⟩ := store_array64 (i := 1) t1 (by simp) hm0
  refine ⟨ok0, by simpa using ok1, ?_⟩
  have hcond : ((4 : Val i64).ule g2 = true) ↔ 4 ≤ g2.toNat := BitVec.ule_iff_toNat_le
  have ht0' : tc0.toNat * 2 ^ 64 + t0.toNat =
      (if 4 ≤ g2.toNat then g0.toNat else h0.toNat) + s0.toNat := by
    by_cases h4 : 4 ≤ g2.toNat
    · simp only [hcond.mpr h4, h4, ↓reduceIte] at ht0 ⊢; exact ht0
    · have hf : (4 : Val i64).ule g2 = false :=
        Bool.eq_false_iff.mpr fun ht => h4 (hcond.mp ht)
      simp only [hf, Bool.false_eq_true, h4, ↓reduceIte] at ht0 ⊢; exact ht0
  have ht1' : tc1.toNat * 2 ^ 64 + t1.toNat =
      (if 4 ≤ g2.toNat then g1.toNat else h1.toNat) + s1_pad.toNat + tc0.toNat := by
    by_cases h4 : 4 ≤ g2.toNat
    · simp only [hcond.mpr h4, h4, ↓reduceIte] at ht1 ⊢; exact ht1
    · have hf : (4 : Val i64).ule g2 = false :=
        Bool.eq_false_iff.mpr fun ht => h4 (hcond.mp ht)
      simp only [hf, Bool.false_eq_true, h4, ↓reduceIte] at ht1 ⊢; exact ht1
  have hfin := poly1305Finish_arith (t0 := t0) (t1 := t1) hh2
    (by simpa [show (5 : BitVec 64).toNat = 5 from rfl] using hg0)
    (by simpa [show (0 : BitVec 64).toNat = 0 from rfl] using hg1)
    (by simpa [show (0 : BitVec 64).toNat = 0 from rfl] using hg2) ht0' ht1'
  have hsVal : leBytesToNat ((key.drop 16).take 16) = s0.toNat + 2 ^ 64 * s1_pad.toNat := by
    rw [List.take_of_length_le (by omega), ← hfS]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, u64ToLE]
    rw [leBytesToNat_append, natToLEBytes_length, leBytesToNat_natToLEBytes,
      leBytesToNat_natToLEBytes, show 8 * 8 = 64 from rfl,
      Nat.mod_eq_of_lt s0.isLt, Nat.mod_eq_of_lt s1_pad.isLt]
  have hAtOut : array64 tag16 [t0, t1] =
      Eq ((natToLEBytes 16
        ((poly1305AccVal h0 h1 h2 + leBytesToNat ((key.drop 16).take 16)) % 2 ^ 128)).At
          tag16) := by
    rw [array64_eq_At tag16 [t0, t1] (le_pow64_of_le64 (by simp))]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hfin, hsVal]; rfl
  change (array64 tag16 [t0, t1] ⋆ (array64 st24 [h0, h1, h2] ⋆ Eq (key.At key32) ⋆ R))
    (storeMem (storeMem m i64 tag16 t0) i64 (tag16 + 8) t1) at hm1
  rw [hAtOut] at hm1
  exact hQ _ (sep_ac hm1)

public theorem feedPadded_shifts {n : Nat} (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n >>> (4 : Nat)).toNat = n / 16) ∧
    ((BitVec.ofNat 64 n &&& (15 : BitVec 64)).toNat = n % 16) ∧
    ((BitVec.ofNat 64 n >>> (4 : Nat) <<< (4 : Nat)) = BitVec.ofNat 64 (16 * (n / 16))) ∧
    ((BitVec.ofNat 64 n &&& (15 : BitVec 64)) = BitVec.ofNat 64 (n % 16)) := by
  have hnblk : (BitVec.ofNat 64 n >>> (4 : Nat)).toNat = n / 16 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.shiftRight_eq_div_pow]
  have hrem : (BitVec.ofNat 64 n &&& (15 : BitVec 64)).toNat = n % 16 := by
    rw [show (15 : BitVec 64) = 15#64 from rfl]
    change (BitVec.ofNat 64 n).toNat &&& (2 ^ 4 - 1) = n % 16
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.and_two_pow_sub_one_eq_mod]
  have hfullLt64 : 16 * (n / 16) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_div_le n 16) hn
  have hmodLt64 : n % 16 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (le_pow64_of_le64 (by decide))
  refine ⟨hnblk, hrem, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hnblk, Nat.shiftLeft_eq,
      show (n / 16) * 2 ^ 4 = 16 * (n / 16) by omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfullLt64]
  · apply BitVec.eq_of_toNat_eq
    rw [hrem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmodLt64]

public theorem bv64_zero_toNat : (0 : BitVec 64).toNat = 0 := by simp
public theorem bv64_one_toNat : (1 : BitVec 64).toNat = 1 := by
  change (BitVec.ofNat 64 1).toNat = 1
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 64) (le_pow64_of_le64 (by decide)))

private theorem poly1305BlockVal_pad16 {tail pad : List UInt8} {k : Nat}
    (hpad : pad = List.replicate k 0) (hlen : (tail ++ pad).length = 16) :
    poly1305BlockVal (tail ++ pad) = leBytesToNat tail + 2 ^ 128 := by
  subst hpad
  have hl : leBytesToNat (tail ++ List.replicate k 0) = leBytesToNat tail := by
    rw [leBytesToNat_append, leBytesToNat_replicate_zero, Nat.mul_zero, Nat.add_zero]
  have hp : 2 ^ (8 * (tail ++ List.replicate k 0).length) = 2 ^ 128 := by
    rw [hlen]
  exact (congrArg (· + 2 ^ (8 * (tail ++ List.replicate k 0).length)) hl).trans
    (congrArg (leBytesToNat tail + ·) hp)

private theorem feedPadded_hbv {seg : List UInt8} {m0 m1' : BitVec 64}
    (htailPadLen : (seg.drop (16 * (seg.length / 16)) ++ pad16 seg).length = 16)
    (hhorner : m0.toNat + 2 ^ 64 * m1'.toNat =
      leBytesToNat (seg.drop (16 * (seg.length / 16))) +
        (0 : BitVec 64).toNat * 2 ^ (8 * (seg.drop (16 * (seg.length / 16))).length)) :
    poly1305BlockVal (seg.drop (16 * (seg.length / 16)) ++ pad16 seg) =
      m0.toNat + 2 ^ 64 * m1'.toNat + 2 ^ 128 * (1 : BitVec 64).toNat := by
  have h0 : leBytesToNat (seg.drop (16 * (seg.length / 16))) +
      (0 : BitVec 64).toNat * 2 ^ (8 * (seg.drop (16 * (seg.length / 16))).length) =
      leBytesToNat (seg.drop (16 * (seg.length / 16))) := by
    rw [bv64_zero_toNat, Nat.zero_mul, Nat.add_zero]
  have hhorner' : leBytesToNat (seg.drop (16 * (seg.length / 16))) =
      m0.toNat + 2 ^ 64 * m1'.toNat := (hhorner.trans h0).symm
  have h1 : (2 : Nat) ^ 128 = 2 ^ 128 * (1 : BitVec 64).toNat := by
    rw [bv64_one_toNat, Nat.mul_one]
  exact (poly1305BlockVal_pad16 rfl htailPadLen).trans
    ((congrArg (· + 2 ^ 128) hhorner').trans (congrArg (m0.toNat + 2 ^ 64 * m1'.toNat + ·) h1))

private theorem feedPadded_tail_eq {rClamp acc0 acc1 acc2 : Nat} {seg : List UInt8}
    {m0 m1' : BitVec 64}
    (hremPos : 1 ≤ (seg.drop (16 * (seg.length / 16))).length)
    (hacc1 : acc1 = poly1305Blocks rClamp acc0 (seg.take (16 * (seg.length / 16))))
    (hhorner : m0.toNat + 2 ^ 64 * m1'.toNat =
      leBytesToNat (seg.drop (16 * (seg.length / 16))) +
        (0 : BitVec 64).toNat * 2 ^ (8 * (seg.drop (16 * (seg.length / 16))).length))
    (hacc2 : acc2 =
      ((acc1 + (m0.toNat + 2 ^ 64 * m1'.toNat + 2 ^ 128 * (1 : BitVec 64).toNat)) * rClamp) %
        p1305) :
    acc2 = poly1305Blocks rClamp acc0 (seg ++ pad16 seg) := by
  let fullLen := 16 * (seg.length / 16)
  let fullBs := seg.take fullLen
  let tailBs := seg.drop fullLen
  have hfullL : fullBs.length = fullLen := List.length_take_of_le (Nat.mul_div_le seg.length 16)
  have htailL : tailBs.length = seg.length % 16 := by
    clear hacc1 hhorner hacc2; dsimp only [tailBs, fullLen]; rw [List.length_drop]; omega
  have hpadSplit : seg ++ pad16 seg = fullBs ++ (tailBs ++ pad16 seg) := by
    rw [← List.append_assoc, List.take_append_drop]
  have hfullMod16 : fullBs.length % 16 = 0 := by
    clear hacc1 hhorner hacc2; rw [hfullL]; omega
  have htailPadLen : (tailBs ++ pad16 seg).length = 16 := by
    clear hacc1 hhorner hacc2
    have hmodPos : 1 ≤ seg.length % 16 := htailL ▸ hremPos
    have hmodLt : seg.length % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [List.length_append, htailL, pad16, List.length_replicate]; omega
  have hneTP : tailBs ++ pad16 seg ≠ [] := fun hn => by rw [hn] at htailPadLen; simp at htailPadLen
  have hbv := feedPadded_hbv htailPadLen hhorner
  have hle16 : (tailBs ++ pad16 seg).length ≤ 16 := Nat.le_of_eq htailPadLen
  rw [hpadSplit, poly1305Blocks_append rClamp fullBs (tailBs ++ pad16 seg) _ hfullMod16,
    ← hacc1, poly1305Blocks_chunk rClamp _ _ hneTP,
    List.take_of_length_le hle16, List.drop_eq_nil_of_le hle16, poly1305Blocks_nil,
    hbv, ← hacc2]

public theorem poly1305FeedPadded_wp :
    ∀ args m Q X, poly1305FeedPaddedSpec args m Q X →
      Func.wp chaChaPolyEnv poly1305FeedPaddedBody args m Q X := by
  rintro ⟨ws72, ptr, len, ⟨⟩⟩ m Q X
    ⟨otk, h0, h1, h2, t0, t1, seg, R, hotkL, hh2, hsegLt, rfl, hm, hQ⟩
  obtain ⟨hnblk, hrem, hoffEq, hremEq0⟩ := feedPadded_shifts hsegLt
  let fullLen := 16 * (seg.length / 16)
  let fullBs := seg.take fullLen
  let tailBs := seg.drop fullLen
  have hfullL : fullBs.length = 16 * (BitVec.ofNat 64 seg.length >>> (4 : Nat)).toNat := by
    rw [hnblk]; exact List.length_take_of_le (Nat.mul_div_le seg.length 16)
  have htailL : tailBs.length = seg.length % 16 := by
    dsimp [tailBs, fullLen]; rw [List.length_drop]; omega
  have hAtSeg : Eq (seg.At ptr) =
      (Eq (fullBs.At ptr) ⋆ Eq (tailBs.At (ptr + BitVec.ofNat 64 fullLen))) := by
    conv => lhs; rw [← List.take_append_drop fullLen seg]
    rw [eq_append_At ptr fullBs tailBs
          (by rw [← List.length_append]; dsimp [fullBs, tailBs]
              rw [List.take_append_drop]; exact Nat.le_of_lt hsegLt),
      show fullBs.length = fullLen by
        dsimp [fullBs]; exact List.length_take_of_le (Nat.mul_div_le seg.length 16)]
  dsimp only [Func.wp, poly1305FeedPaddedBody]; wp_unfold
  step_call
  refine ⟨h0, h1, h2, fullBs, otk,
    array64 (ws72 + 56) [t0, t1] ⋆ Eq (tailBs.At (ptr + BitVec.ofNat 64 fullLen)) ⋆ R,
    hh2, by omega, le_pow64_of_le64 (by omega), hfullL,
    Nat.le_trans (List.length_take_le _ _)
      (Nat.le_trans (Nat.mul_div_le seg.length 16) (Nat.le_of_lt hsegLt)),
    by rw [hAtSeg] at hm; exact sep_ac hm,
    fun h0' h1' h2' m1 hh2' hacc1 hm1 => ?_⟩
  wp_unfold
  refine ⟨fun hhasRem => ?_, fun hnoRem => ?_⟩
  · have hremPos : 1 ≤ tailBs.length := by
      rcases Nat.eq_zero_or_pos tailBs.length with h0' | hp
      · exfalso; apply hhasRem
        apply BitVec.eq_of_toNat_eq
        rw [hrem]; change seg.length % 16 = 0; omega
      · exact hp
    have htailLt16 : tailBs.length < 16 := by rw [htailL]; exact Nat.mod_lt _ (by decide)
    have hremEq : (BitVec.ofNat 64 seg.length &&& (15 : BitVec 64)) =
        BitVec.ofNat 64 tailBs.length := by rw [htailL]; exact hremEq0
    step_call
    refine ⟨tailBs, t0, t1,
      Eq (otk.At ws72) ⋆ array64 (ws72 + 32) [h0', h1', h2'] ⋆ Eq (fullBs.At ptr) ⋆ R,
      hremPos, htailLt16, hremEq, Nat.zero_le 1,
      by rw [hoffEq]
         change (Eq (tailBs.At (ptr + BitVec.ofNat 64 fullLen)) ⋆ array64 (ws72 + 56) [t0, t1] ⋆
           (Eq (otk.At ws72) ⋆ array64 (ws72 + 32) [h0', h1', h2'] ⋆ Eq (fullBs.At ptr) ⋆ R)) m1
         exact sep_ac hm1,
      fun m0 m1' m2 hhorner hm2 => ?_⟩
    wp_unfold
    have hmT :
        (array64 (ws72 + 56) [m0, m1'] ⋆
          (Eq (otk.At ws72) ⋆ array64 (ws72 + 32) [h0', h1', h2'] ⋆
            Eq (fullBs.At ptr) ⋆ Eq (tailBs.At (ptr + BitVec.ofNat 64 fullLen)) ⋆ R)) m2 := by
      rw [hoffEq] at hm2
      change (Eq (tailBs.At (ptr + BitVec.ofNat 64 fullLen)) ⋆ array64 (ws72 + 56) [m0, m1'] ⋆
        (Eq (otk.At ws72) ⋆ array64 (ws72 + 32) [h0', h1', h2'] ⋆ Eq (fullBs.At ptr) ⋆ R)) m2 at hm2
      exact sep_ac hm2
    refine ⟨m0, by simpa using loadVal_array64 (i := 0) (by simp) hmT,
      m1', by simpa [BitVec.add_assoc] using loadVal_array64 (i := 1) (by simp) hmT, ?_⟩
    step_call
    refine ⟨h0', h1', h2', otk,
      array64 (ws72 + 56) [m0, m1'] ⋆ Eq (seg.At ptr) ⋆ R,
      hh2', Nat.le_refl 1, by omega, le_pow64_of_le64 (by omega),
      by rw [hAtSeg]; exact sep_ac hmT,
      fun nh0 nh1 nh2 m3 hnh2 hacc2 hm3 => ?_⟩
    wp_unfold
    exact hQ nh0 nh1 nh2 m0 m1' m3 hnh2
      (feedPadded_tail_eq hremPos hacc1 hhorner hacc2) (sep_ac hm3)
  · have hrem0 : seg.length % 16 = 0 := by rw [← hrem, hnoRem]; rfl
    have hpadNil : pad16 seg = [] := by simp [pad16, hrem0]
    have htailNil : tailBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hfullEq : fullBs = seg := by
      have h1 := List.take_append_drop fullLen seg
      change fullBs ++ tailBs = seg at h1
      simpa [htailNil] using h1
    refine hQ h0' h1' h2' t0 t1 m1 hh2' ?_ ?_
    · rw [hpadNil, List.append_nil, ← hfullEq, hacc1]
    · rw [hAtSeg]; exact sep_ac hm1

public theorem poly1305AeadMac_wp :
    ∀ args m Q X, poly1305AeadMacSpec args m Q X →
      Func.wp chaChaPolyEnv poly1305AeadMacBody args m Q X := by
  rintro ⟨tag16, ws72, aad, aad_len, ct, ct_len, ⟨⟩⟩ m Q X
    ⟨oldTag, otk, scr40, aadBs, ctBs, R,
      htagL, hotkL, hscrL, haadLt, hctLt, rfl, rfl, hm, hQ⟩
  have hscrSplit : Eq (scr40.At (ws72 + 32)) =
      (Eq ((scr40.take 24).At (ws72 + 32)) ⋆ Eq ((scr40.drop 24).At (ws72 + 56))) := by
    conv => lhs; rw [← List.take_append_drop 24 scr40]
    have htk24 : (scr40.take 24).length = 24 := List.length_take_of_le (by omega)
    rw [eq_append_At (ws72 + 32) (scr40.take 24) (scr40.drop 24)
      (le_pow64_of_le64 (by rw [← List.length_append, List.take_append_drop]; omega)), htk24]
    simp [BitVec.add_assoc]
  obtain ⟨hlT, hfT⟩ := bytesToWords64_spec 2 (scr40.drop 24) (by simp [hscrL])
  obtain ⟨t0, t1, hwT⟩ := list2_eq hlT; rw [hwT] at hfT
  have hAtTail : Eq ((scr40.drop 24).At (ws72 + 56)) = array64 (ws72 + 56) [t0, t1] := by
    rw [array64_eq_At (ws72 + 56) [t0, t1] (le_pow64_of_le64 (by simp)), hfT]
  dsimp only [Func.wp, poly1305AeadMacBody]; wp_unfold
  step_call
  refine ⟨scr40.take 24,
    Eq (oldTag.At tag16) ⋆ Eq (otk.At ws72) ⋆ array64 (ws72 + 56) [t0, t1] ⋆
      Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R,
    Nat.lt_of_le_of_lt (Nat.le_trans (List.length_take_le 24 scr40) (by decide : 24 ≤ 40))
      (Nat.lt_of_lt_of_le (by decide : 40 < 2 ^ 6)
        (Nat.pow_le_pow_right (by decide) (by decide : 6 ≤ 64))),
    by rw [List.length_take_of_le (by omega)]; rfl,
    by rw [hscrSplit, hAtTail] at hm; exact sep_ac hm,
    fun m1 hm1 => ?_⟩
  have hzero24 : Eq ((List.replicate (scr40.take 24).length 0).At (ws72 + 32)) =
      array64 (ws72 + 32) [0#64, 0#64, 0#64] := by
    have hl24 : (scr40.take 24).length = 24 := List.length_take_of_le (by omega)
    rw [hl24, array64_eq_At (ws72 + 32) [0#64, 0#64, 0#64] (le_pow64_of_le64 (by simp))]
    rfl
  rw [hzero24] at hm1
  step_call
  refine ⟨otk, 0#64, 0#64, 0#64, t0, t1, aadBs,
    Eq (oldTag.At tag16) ⋆ Eq (ctBs.At ct) ⋆ R,
    hotkL, by decide, haadLt, rfl, sep_ac hm1,
    fun h1_0 h1_1 h1_2 t1_0 t1_1 m2 hh1 hacc1 hm2 => ?_⟩
  step_call
  refine ⟨otk, h1_0, h1_1, h1_2, t1_0, t1_1, ctBs,
    Eq (oldTag.At tag16) ⋆ Eq (aadBs.At aad) ⋆ R,
    hotkL, hh1, hctLt, rfl, sep_ac hm2,
    fun h2_0 h2_1 h2_2 t2_0 t2_1 m3 hh2 hacc2 hm3 => ?_⟩
  step_call
  refine ⟨h2_0, h2_1, h2_2, otk,
    Eq (oldTag.At tag16) ⋆ array64 (ws72 + 56) [t2_0, t2_1] ⋆
      Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R,
    hh2, by decide, by omega, le_pow64_of_le64 (by omega), sep_ac hm3,
    fun h3_0 h3_1 h3_2 m4 hh3 hacc3 hm4 => ?_⟩
  step_call
  refine ⟨h3_0, h3_1, h3_2, oldTag, otk,
    array64 (ws72 + 56) [t2_0, t2_1] ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R,
    hh3, htagL, hotkL, sep_ac hm4,
    fun m5 hm5 => ?_⟩
  wp_unfold
  let scr40' := [h3_0, h3_1, h3_2, t2_0, t2_1].flatMap u64ToLE
  have hscr40'L : scr40'.length = 40 := by
    simp [scr40', u64ToLE, natToLEBytes_length]
  have hAtScr' : Eq (scr40'.At (ws72 + 32)) =
      (array64 (ws72 + 32) [h3_0, h3_1, h3_2] ⋆ array64 (ws72 + 56) [t2_0, t2_1]) := by
    have hsp : scr40' = [h3_0, h3_1, h3_2].flatMap u64ToLE ++ [t2_0, t2_1].flatMap u64ToLE := rfl
    rw [hsp, eq_append_At (ws72 + 32) ([h3_0, h3_1, h3_2].flatMap u64ToLE)
          ([t2_0, t2_1].flatMap u64ToLE)
          (le_pow64_of_le64 (by simp [u64ToLE, natToLEBytes_length])),
      show ([h3_0, h3_1, h3_2].flatMap u64ToLE).length = 24 by simp [u64ToLE, natToLEBytes_length],
      ← array64_eq_At (ws72 + 32) [h3_0, h3_1, h3_2] (le_pow64_of_le64 (by simp)),
      ← array64_eq_At (ws72 + 32 + 24#64) [t2_0, t2_1] (le_pow64_of_le64 (by simp))]
    simp [BitVec.add_assoc]
  have haeadAcc : poly1305AccVal h3_0 h3_1 h3_2 =
      poly1305Blocks (poly1305Clamp (leBytesToNat (otk.take 16))) 0 (aeadMacData aadBs ctBs) := by
    let rClamp := poly1305Clamp (leBytesToNat (otk.take 16))
    let lenBlk := natToLEBytes 8 aadBs.length ++ natToLEBytes 8 ctBs.length
    have h0Acc : poly1305AccVal 0#64 0#64 0#64 = 0 := rfl
    rw [h0Acc] at hacc1
    have hdataEq : aeadMacData aadBs ctBs =
        ((aadBs ++ pad16 aadBs) ++ (ctBs ++ pad16 ctBs)) ++ lenBlk := by
      simp [aeadMacData, lenBlk, List.append_assoc]
    have hmodA : (aadBs ++ pad16 aadBs).length % 16 = 0 := append_pad16_mod16 aadBs
    have hmodAC : ((aadBs ++ pad16 aadBs) ++ (ctBs ++ pad16 ctBs)).length % 16 = 0 := by
      rw [List.length_append]
      have hmodC := append_pad16_mod16 ctBs
      omega
    have hlenBlkL : lenBlk.length = 16 := by simp [lenBlk, natToLEBytes_length]
    have hneLB : lenBlk ≠ [] := fun hn => by rw [hn] at hlenBlkL; simp at hlenBlkL
    have hlbVal : poly1305BlockVal lenBlk =
        (BitVec.ofNat 64 aadBs.length).toNat +
          2 ^ 64 * (BitVec.ofNat 64 ctBs.length).toNat +
          2 ^ 128 * (1 : BitVec 64).toNat := by
      dsimp [poly1305BlockVal, lenBlk]
      rw [hlenBlkL, leBytesToNat_append, natToLEBytes_length,
        leBytesToNat_natToLEBytes, leBytesToNat_natToLEBytes, show 8 * 8 = 64 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt haadLt, Nat.mod_eq_of_lt hctLt]
    rw [hdataEq, poly1305Blocks_append rClamp _ lenBlk 0 hmodAC,
      poly1305Blocks_append rClamp (aadBs ++ pad16 aadBs) (ctBs ++ pad16 ctBs) 0 hmodA,
      ← hacc1, ← hacc2, poly1305Blocks_chunk rClamp _ lenBlk hneLB,
      List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), poly1305Blocks_nil,
      hlbVal, ← hacc3]
  rw [haeadAcc] at hm5
  change (Eq ((poly1305_mac otk (aeadMacData aadBs ctBs)).At tag16) ⋆
    array64 (ws72 + 32) [h3_0, h3_1, h3_2] ⋆ Eq (otk.At ws72) ⋆
    (array64 (ws72 + 56) [t2_0, t2_1] ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R)) m5 at hm5
  have hmFinal :
      (Eq ((poly1305_mac otk (aeadMacData aadBs ctBs)).At tag16) ⋆
        Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32)) ⋆
        Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R) m5 := by
    rw [hAtScr']; exact sep_ac hm5
  exact hQ scr40' m5 hscr40'L hmFinal

/-! ### ChaCha20 Quarter-Round, 20-Round Block, and Stream XOR `wp` Proofs -/

@[expose] public def ChaChaWords.toList (st : ChaChaWords) : List (BitVec 32) :=
  [ st.s0, st.s1, st.s2, st.s3, st.s4, st.s5, st.s6, st.s7
  , st.s8, st.s9, st.s10, st.s11, st.s12, st.s13, st.s14, st.s15 ]

public theorem chachaQrMem_wp (Γ : Env) :
    ∀ args m Q X, chachaQrMemSpec args m Q X → Func.wp Γ chachaQrMemBody args m Q X := by
  rintro ⟨buf, oa, ob, oc, od, ⟨⟩⟩ m Q X
    ⟨ws, ia, ib, ic, id, R, hlen, ha, hb, hc, hd,
      hab, hac, had, hbc, hbd, hcd, rfl, rfl, rfl, rfl, hm, hQ⟩
  dsimp only [Func.wp, chachaQrMemBody]; unfold chachaQrK; wp_unfold
  have hb32 : i32.bytes ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hl_a := loadVal_array (t := i32) (i := ia) hb32 ha hm
  have hl_b := loadVal_array (t := i32) (i := ib) hb32 hb hm
  have hl_c := loadVal_array (t := i32) (i := ic) hb32 hc hm
  have hl_d := loadVal_array (t := i32) (i := id) hb32 hd hm
  change loadVal m i32 (buf + BitVec.ofNat 64 (4 * ia)) = some ws[ia] at hl_a
  change loadVal m i32 (buf + BitVec.ofNat 64 (4 * ib)) = some ws[ib] at hl_b
  change loadVal m i32 (buf + BitVec.ofNat 64 (4 * ic)) = some ws[ic] at hl_c
  change loadVal m i32 (buf + BitVec.ofNat 64 (4 * id)) = some ws[id] at hl_d
  refine ⟨ws[ia], hl_a, ws[ib], hl_b, ws[ic], hl_c, ws[id], hl_d, ?_⟩
  let qr := chachaQuarterRound ws[ia] ws[ib] ws[ic] ws[id]
  obtain ⟨ok_a, hm1⟩ := store_array (t := i32) (i := ia) qr.1 hb32 ha hm
  obtain ⟨ok_b, hm2⟩ := store_array (t := i32) (i := ib) qr.2.1 hb32 (by simp [hb]) hm1
  obtain ⟨ok_c, hm3⟩ := store_array (t := i32) (i := ic) qr.2.2.1 hb32 (by simp [hc]) hm2
  obtain ⟨ok_d, hm4⟩ := store_array (t := i32) (i := id) qr.2.2.2 hb32 (by simp [hd]) hm3
  exact ⟨ok_a, ok_b, ok_c, ok_d, hQ _ hm4⟩

private theorem addWordAtK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {buf64 : BitVec 64} {ws : List (BitVec 32)} (idx : Nat) (valW : BitVec 32)
    {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hidx : idx < ws.length)
    (hm : (array (t := i32) buf64 ws ⋆ R) m)
    (hk : ∀ m', (array (t := i32) buf64 (ws.set idx (ws[idx] + valW)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (addWordAtK buf64 (BitVec.ofNat 64 (4 * idx)) valW k) m := by
  have hb32 : i32.bytes ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  unfold addWordAtK; wp_unfold
  have hl := loadVal_array (t := i32) (i := idx) hb32 hidx hm
  change loadVal m i32 (buf64 + BitVec.ofNat 64 (4 * idx)) = some ws[idx] at hl
  obtain ⟨ok, hm'⟩ := store_array (t := i32) (i := idx) (ws[idx] + valW) hb32 hidx hm
  change storeOk m i32 (buf64 + BitVec.ofNat 64 (4 * idx)) at ok
  exact ⟨ws[idx], hl, ok, hk _ (by simpa [show i32.bytes = 4 from rfl] using hm')⟩

private theorem step_qr_list {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out64 : BitVec 64} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    (ia ib ic id : Nat)
    (ws' : (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) → List (BitVec 32))
    {oa ob oc od : BitVec 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hlen : ws.length = 16)
    (ha : ia < 16) (hb : ib < 16) (hc : ic < 16) (hd : id < 16)
    (hdist : ia ≠ ib ∧ ia ≠ ic ∧ ia ≠ id ∧ ib ≠ ic ∧ ib ≠ id ∧ ic ≠ id)
    (hoa : oa = BitVec.ofNat 64 (4 * ia)) (hob : ob = BitVec.ofNat 64 (4 * ib))
    (hoc : oc = BitVec.ofNat 64 (4 * ic)) (hod : od = BitVec.ofNat 64 (4 * id))
    (hset : ∀ q : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32,
      ((((ws.set ia q.1).set ib q.2.1).set ic q.2.2.1).set id q.2.2.2) = ws' q)
    (hm : (array (t := i32) out64 ws ⋆ R) m)
    (hk : ∀ m',
      let q := chachaQuarterRound
        (ws[ia]'(hlen ▸ ha)) (ws[ib]'(hlen ▸ hb)) (ws[ic]'(hlen ▸ hc)) (ws[id]'(hlen ▸ hd))
      (array (t := i32) out64 (ws' q) ⋆ R) m' → wp chaChaPolyEnv Q X (k ()) m') :
    wp chaChaPolyEnv Q X
      (.call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm oa, .imm ob, .imm oc, .imm od, ()) k) m := by
  step_call
  refine ⟨ws, ia, ib, ic, id, R, hlen,
    hlen ▸ ha, hlen ▸ hb, hlen ▸ hc, hlen ▸ hd,
    hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2,
    hoa, hob, hoc, hod, hm, fun m' hm' => ?_⟩
  exact hk m' ((hset _) ▸ hm')

private theorem chachaDoubleRound_steps {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out64 : BitVec 64} (st : ChaChaWords) {Rest : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hm : (array (t := i32) out64 st.toList ⋆ Rest) m)
    (hk : ∀ m', (array (t := i32) out64 (chachaDoubleRound st).toList ⋆ Rest) m' →
      wp chaChaPolyEnv Q X k m') :
    wp chaChaPolyEnv Q X
      (.call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 0, .imm 16, .imm 32, .imm 48, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 4, .imm 20, .imm 36, .imm 52, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 8, .imm 24, .imm 40, .imm 56, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 12, .imm 28, .imm 44, .imm 60, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 0, .imm 20, .imm 40, .imm 60, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 4, .imm 24, .imm 44, .imm 48, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 8, .imm 28, .imm 32, .imm 52, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 12, .imm 16, .imm 36, .imm 56, ()) fun () => k) m := by
  refine step_qr_list 0 4 8 12
    (fun q0 => [q0.1, st.s1, st.s2, st.s3, q0.2.1, st.s5, st.s6, st.s7,
                q0.2.2.1, st.s9, st.s10, st.s11, q0.2.2.2, st.s13, st.s14, st.s15])
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun _ => rfl) hm fun m1 hm1 => ?_
  let q0 := chachaQuarterRound st.s0 st.s4 st.s8 st.s12
  refine step_qr_list 1 5 9 13
    (fun q1 => [q0.1, q1.1, st.s2, st.s3, q0.2.1, q1.2.1, st.s6, st.s7,
                q0.2.2.1, q1.2.2.1, st.s10, st.s11, q0.2.2.2, q1.2.2.2, st.s14, st.s15])
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun _ => rfl) hm1 fun m2 hm2 => ?_
  let q1 := chachaQuarterRound st.s1 st.s5 st.s9 st.s13
  refine step_qr_list 2 6 10 14
    (fun q2 => [q0.1, q1.1, q2.1, st.s3, q0.2.1, q1.2.1, q2.2.1, st.s7,
                q0.2.2.1, q1.2.2.1, q2.2.2.1, st.s11, q0.2.2.2, q1.2.2.2, q2.2.2.2, st.s15])
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun _ => rfl) hm2 fun m3 hm3 => ?_
  let q2 := chachaQuarterRound st.s2 st.s6 st.s10 st.s14
  refine step_qr_list 3 7 11 15
    (fun q3 => [q0.1, q1.1, q2.1, q3.1, q0.2.1, q1.2.1, q2.2.1, q3.2.1,
                q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, q0.2.2.2, q1.2.2.2, q2.2.2.2, q3.2.2.2])
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun _ => rfl) hm3 fun m4 hm4 => ?_
  let c := chachaColumnRound st
  change (array (t := i32) out64 c.toList ⋆ Rest) m4 at hm4
  refine step_qr_list 0 5 10 15
    (fun d0 => [d0.1, c.s1, c.s2, c.s3, c.s4, d0.2.1, c.s6, c.s7,
                c.s8, c.s9, d0.2.2.1, c.s11, c.s12, c.s13, c.s14, d0.2.2.2])
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun _ => rfl) hm4 fun m5 hm5 => ?_
  let d0 := chachaQuarterRound c.s0 c.s5 c.s10 c.s15
  refine step_qr_list 1 6 11 12
    (fun d1 => [d0.1, d1.1, c.s2, c.s3, c.s4, d0.2.1, d1.2.1, c.s7,
                c.s8, c.s9, d0.2.2.1, d1.2.2.1, d1.2.2.2, c.s13, c.s14, d0.2.2.2])
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun _ => rfl) hm5 fun m6 hm6 => ?_
  let d1 := chachaQuarterRound c.s1 c.s6 c.s11 c.s12
  refine step_qr_list 2 7 8 13
    (fun d2 => [d0.1, d1.1, d2.1, c.s3, c.s4, d0.2.1, d1.2.1, d2.2.1,
                d2.2.2.1, c.s9, d0.2.2.1, d1.2.2.1, d1.2.2.2, d2.2.2.2, c.s14, d0.2.2.2])
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun _ => rfl) hm6 fun m7 hm7 => ?_
  let d2 := chachaQuarterRound c.s2 c.s7 c.s8 c.s13
  refine step_qr_list 3 4 9 14
    (fun d3 => [d0.1, d1.1, d2.1, d3.1, d3.2.1, d0.2.1, d1.2.1, d2.2.1,
                d2.2.2.1, d3.2.2.1, d0.2.2.1, d1.2.2.1, d1.2.2.2, d2.2.2.2, d3.2.2.2, d0.2.2.2])
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun _ => rfl) hm7 fun m8 hm8 => hk m8 hm8

private theorem list16_pre4 {ws : List (BitVec 32)} (h : ws.length = 16)
    (c0 c1 c2 c3 : BitVec 32) :
    let ws4 := (((ws.set 0 c0).set 1 c1).set 2 c2).set 3 c3
    ws4 = [c0, c1, c2, c3] ++ ws4.drop 4 := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, rest⟩⟩⟩⟩ <;> simp at h ⊢

public theorem chacha20Block_wp :
    ∀ args m Q X, chacha20BlockSpec args m Q X →
      Func.wp chaChaPolyEnv chacha20BlockBody args m Q X := by
  rintro ⟨out64, key32, ctr, nonce12, ⟨⟩⟩ m Q X
    ⟨oldOut, keyBs, nonceBs, R, houtL, hkeyL, hnonceL, hm, hQ⟩
  have hb32 : i32.bytes ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hi32 : i32.bytes = 4 := rfl
  obtain ⟨hOutW, hfOutW⟩ := bytesToWords32_spec 16 oldOut (by omega)
  obtain ⟨hKeyW, hfKeyW⟩ := bytesToWords32_spec 8 keyBs (by omega)
  obtain ⟨hNonW, hfNonW⟩ := bytesToWords32_spec 3 nonceBs (by omega)
  let outWs0 := bytesToWords32 16 oldOut
  let keyWs := bytesToWords32 8 keyBs
  let nonWs := bytesToWords32 3 nonceBs
  have hOutWL : outWs0.length = 16 := hOutW
  have hKeyWL : keyWs.length = 8 := hKeyW
  have hNonWL : nonWs.length = 3 := hNonW
  have hAtOut0 : Eq (oldOut.At out64) = array (t := i32) out64 outWs0 := by
    rw [array32_eq_At out64 outWs0 (le_pow64_of_le64 (by simp [outWs0, hOutW])), hfOutW]
  have hAtKey : Eq (keyBs.At key32) = array (t := i32) key32 keyWs := by
    rw [array32_eq_At key32 keyWs (le_pow64_of_le64 (by simp [keyWs, hKeyW])), hfKeyW]
  have hAtNon : Eq (nonceBs.At nonce12) = array (t := i32) nonce12 nonWs := by
    rw [array32_eq_At nonce12 nonWs (le_pow64_of_le64 (by simp [nonWs, hNonW])), hfNonW]
  let Rest := array (t := i32) key32 keyWs ⋆ array (t := i32) nonce12 nonWs ⋆ R
  have hm0 : (array (t := i32) out64 outWs0 ⋆ Rest) m := by
    dsimp [Rest]; rw [hAtOut0, hAtKey, hAtNon] at hm; exact sep_ac hm
  dsimp only [Func.wp, chacha20BlockBody]; wp_unfold
  obtain ⟨ok0, hm1⟩ := store_array (t := i32) (i := 0) 0x61707865#32 hb32
    (by simp [outWs0, hOutW]) hm0
  simp only [hi32, Nat.mul_zero, BitVec.add_zero] at ok0 hm1
  obtain ⟨ok1, hm2⟩ := store_array (t := i32) (i := 1) 0x3320646e#32 hb32
    (by simp [outWs0, hOutW]) hm1
  simp only [hi32] at ok1 hm2
  obtain ⟨ok2, hm3⟩ := store_array (t := i32) (i := 2) 0x79622d32#32 hb32
    (by simp [outWs0, hOutW]) hm2
  simp only [hi32] at ok2 hm3
  obtain ⟨ok3, hm4⟩ := store_array (t := i32) (i := 3) 0x6b206574#32 hb32
    (by simp [outWs0, hOutW]) hm3
  simp only [hi32] at ok3 hm4
  refine ⟨ok0, by simpa using ok1, by simpa using ok2, by simpa using ok3, ?_⟩
  let initSt := chacha20Init keyBs ctr nonceBs
  let wsPre4 := (((outWs0.set 0 0x61707865#32).set 1 0x3320646e#32).set 2 0x79622d32#32).set 3
    0x6b206574#32
  have hPre4L : wsPre4.length = 16 := by simp [wsPre4, outWs0, hOutW]
  refine wp_loop_break_group
    (fun () mA =>
      (array (t := i32) out64 ([0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32] ++
        keyWs ++ wsPre4.drop 12) ⋆ Rest) mA)
    (fun n (ki, ()) mK => ∃ k : Nat, k < 8 ∧ n = 7 - k ∧ ki = BitVec.ofNat 64 (4 * k) ∧
      (array (t := i32) out64 ([0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32] ++
        keyWs.take k ++ wsPre4.drop (4 + k)) ⋆ Rest) mK)
    (fun _ () mA hmA => ?_)
    (fun B L n ⟨ki, ⟨⟩⟩ mK hB hL ⟨k, hk, hn, hki, hmK⟩ => ?_)
    (fun B L _ hL => by
      wp_unfold
      have hsplit4 : wsPre4 =
          [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32] ++ wsPre4.drop 4 :=
        list16_pre4 hOutW _ _ _ _
      have hm4' : (array (t := i32) out64 wsPre4 ⋆ Rest) _ := hm4
      rw [hsplit4] at hm4'
      exact hL 7 (0#64, ()) _ ⟨0, by decide, rfl, rfl, by simpa [List.append_assoc] using hm4'⟩)
  · wp_unfold
    let ws12 := [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32] ++ keyWs ++
      wsPre4.drop 12
    have hws12L : ws12.length = 16 := by simp [ws12, hKeyWL, hPre4L]
    obtain ⟨ok12, hmA1⟩ := store_array (t := i32) (i := 12) ctr hb32
      (show 12 < ws12.length by omega) hmA
    simp only [hi32] at ok12 hmA1
    have hmNon : (array (t := i32) nonce12 nonWs ⋆
        (array (t := i32) out64 (ws12.set 12 ctr) ⋆ array (t := i32) key32 keyWs ⋆ R))
        (storeMem mA i32 (out64 + BitVec.ofNat 64 (4 * 12)) ctr) := by
      dsimp [Rest] at hmA1; exact sep_ac hmA1
    have hlN0 := loadVal_array (t := i32) (i := 0) hb32 (by omega : 0 < nonWs.length) hmNon
    have hlN1 := loadVal_array (t := i32) (i := 1) hb32 (by omega : 1 < nonWs.length) hmNon
    have hlN2 := loadVal_array (t := i32) (i := 2) hb32 (by omega : 2 < nonWs.length) hmNon
    simp only [hi32, Nat.mul_zero, BitVec.add_zero] at hlN0 hlN1 hlN2
    have hmOutA1 : (array (t := i32) out64 (ws12.set 12 ctr) ⋆ Rest)
        (storeMem mA i32 (out64 + BitVec.ofNat 64 (4 * 12)) ctr) := hmA1
    obtain ⟨ok13, hmA2⟩ := store_array (t := i32) (i := 13) (nonWs[0]'(by omega)) hb32
      (by simp [hws12L]) hmOutA1
    simp only [hi32] at ok13 hmA2
    obtain ⟨ok14, hmA3⟩ := store_array (t := i32) (i := 14) (nonWs[1]'(by omega)) hb32
      (by simp [hws12L]) hmA2
    simp only [hi32] at ok14 hmA3
    obtain ⟨ok15, hmA4⟩ := store_array (t := i32) (i := 15) (nonWs[2]'(by omega)) hb32
      (by simp [hws12L]) hmA3
    simp only [hi32] at ok15 hmA4
    refine ⟨by simpa using ok12, nonWs[0]'(by omega), hlN0,
      nonWs[1]'(by omega), by simpa using hlN1,
      nonWs[2]'(by omega), by simpa using hlN2,
      by simpa using ok13, by simpa using ok14, by simpa using ok15, ?_⟩
    have hinitEq :
        ((((ws12.set 12 ctr).set 13 (nonWs[0]'(by omega))).set 14 (nonWs[1]'(by omega))).set 15
          (nonWs[2]'(by omega))) = initSt.toList := by
      have hkElem : ∀ j (hj : j < 8), keyWs[j]'(by omega) = u32FromLE (keyBs.drop (4 * j)) :=
        fun j hj => bytesToWords32_getElem 8 keyBs j (by omega)
      have hnElem : ∀ j (hj : j < 3), nonWs[j]'(by omega) = u32FromLE (nonceBs.drop (4 * j)) :=
        fun j hj => bytesToWords32_getElem 3 nonceBs j (by omega)
      have hd12 : (wsPre4.drop 12).length = 4 := by simp [hPre4L]
      rcases hd : wsPre4.drop 12 with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩
      any_goals (simp [hd] at hd12)
      rcases hkw : keyWs with
        _ | ⟨kw0, _ | ⟨kw1, _ | ⟨kw2, _ | ⟨kw3,
          _ | ⟨kw4, _ | ⟨kw5, _ | ⟨kw6, _ | ⟨kw7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      any_goals (simp [hkw] at hKeyWL)
      have e0 := hkElem 0 (by decide); have e1 := hkElem 1 (by decide)
      have e2 := hkElem 2 (by decide); have e3 := hkElem 3 (by decide)
      have e4 := hkElem 4 (by decide); have e5 := hkElem 5 (by decide)
      have e6 := hkElem 6 (by decide); have e7 := hkElem 7 (by decide)
      have n0 := hnElem 0 (by decide); have n1 := hnElem 1 (by decide)
      have n2 := hnElem 2 (by decide)
      simp only [hkw, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3 e4 e5 e6 e7
      subst e0 e1 e2 e3 e4 e5 e6 e7
      dsimp only [ws12]
      rw [hkw, hd, n0, n1, n2]
      rfl
    rw [hinitEq] at hmA4
    refine wp_loop_break_group
      (fun () mR => (array (t := i32) out64 (chachaRounds 10 initSt).toList ⋆ Rest) mR)
      (fun n (cnt, ()) mL => ∃ st : ChaChaWords,
        1 ≤ cnt.toNat ∧ cnt.toNat ≤ 10 ∧ n = cnt.toNat - 1 ∧
        chachaRounds cnt.toNat st = chachaRounds 10 initSt ∧
        (array (t := i32) out64 st.toList ⋆ Rest) mL)
      (fun _ () mR hmR => ?_)
      (fun B L n ⟨cnt, ⟨⟩⟩ mL hB hL ⟨st, hcnt1, hcnt10, hn, hrounds, hmL⟩ => ?_)
      (fun B L _ hL => by
        wp_unfold
        exact hL 9 (10#32, ()) _ ⟨initSt, by decide, by decide, rfl, rfl, hmA4⟩)
    · wp_unfold
      let rSt := chachaRounds 10 initSt
      refine addWordAtK_spec 0 0x61707865#32 (by simp [ChaChaWords.toList]) hmR fun mF1 hmF1 => ?_
      refine addWordAtK_spec 1 0x3320646e#32 (by simp [ChaChaWords.toList]) hmF1 fun mF2 hmF2 => ?_
      refine addWordAtK_spec 2 0x79622d32#32 (by simp [ChaChaWords.toList]) hmF2 fun mF3 hmF3 => ?_
      refine addWordAtK_spec 3 0x6b206574#32 (by simp [ChaChaWords.toList]) hmF3 fun mF4 hmF4 => ?_
      let rWs4 : List (BitVec 32) :=
        [ rSt.s0 + 0x61707865#32, rSt.s1 + 0x3320646e#32
        , rSt.s2 + 0x79622d32#32, rSt.s3 + 0x6b206574#32 ]
      let rMid : List (BitVec 32) :=
        [ rSt.s4, rSt.s5, rSt.s6, rSt.s7, rSt.s8, rSt.s9, rSt.s10, rSt.s11 ]
      let rTail : List (BitVec 32) := [ rSt.s12, rSt.s13, rSt.s14, rSt.s15 ]
      change (array (t := i32) out64 (rWs4 ++ rMid ++ rTail) ⋆ Rest) mF4 at hmF4
      refine wp_loop_break_group
        (fun () mFA =>
          (array (t := i32) out64 (rWs4 ++ List.zipWith (· + ·) rMid keyWs ++ rTail) ⋆ Rest) mFA)
        (fun n (ai, ()) mFK => ∃ k : Nat, k < 8 ∧ n = 7 - k ∧ ai = BitVec.ofNat 64 (4 * k) ∧
          (array (t := i32) out64
            (rWs4 ++ (List.zipWith (· + ·) rMid keyWs).take k ++ rMid.drop k ++ rTail) ⋆ Rest) mFK)
        (fun _ () mFA hmFA => ?_)
        (fun B L n ⟨ai, ⟨⟩⟩ mFK hB hL ⟨k, hk, hn, hai, hmFK⟩ => ?_)
        (fun B L _ hL => by
          wp_unfold
          exact hL 7 (0#64, ()) mF4
            ⟨0, by decide, rfl, rfl, by simpa [List.append_assoc] using hmF4⟩)
      · wp_unfold
        have hFA_L : (rWs4 ++ List.zipWith (· + ·) rMid keyWs ++ rTail).length = 16 := by
          simp [rWs4, rMid, rTail, hKeyWL]
        refine addWordAtK_spec 12 ctr (by omega) hmFA fun mFB1 hmFB1 => ?_
        wp_unfold
        have hmNonF : (array (t := i32) nonce12 nonWs ⋆
            (array (t := i32) out64
              ((rWs4 ++ List.zipWith (· + ·) rMid keyWs ++ rTail).set 12 (rSt.s12 + ctr)) ⋆
              array (t := i32) key32 keyWs ⋆ R)) mFB1 := by
          dsimp [Rest] at hmFB1
          have h12 :
              (rWs4 ++ List.zipWith (· + ·) rMid keyWs ++ rTail)[12]'(by omega) = rSt.s12 := by
            have hzl : (rWs4 ++ List.zipWith (· + ·) rMid keyWs).length = 12 := by
              simp [rWs4, rMid, hKeyWL]
            simpa only [hzl, Nat.sub_self, rTail, List.getElem_cons_zero] using
              List.getElem_append_right (as := rWs4 ++ List.zipWith (· + ·) rMid keyWs)
                (bs := rTail) (i := 12) (Nat.le_of_eq hzl.symm)
          rw [h12] at hmFB1
          exact sep_ac hmFB1
        have hflN0 := loadVal_array (t := i32) (i := 0) hb32 (by omega : 0 < nonWs.length) hmNonF
        have hflN1 := loadVal_array (t := i32) (i := 1) hb32 (by omega : 1 < nonWs.length) hmNonF
        have hflN2 := loadVal_array (t := i32) (i := 2) hb32 (by omega : 2 < nonWs.length) hmNonF
        simp only [hi32, Nat.mul_zero, BitVec.add_zero] at hflN0 hflN1 hflN2
        refine ⟨nonWs[0]'(by omega), hflN0,
          nonWs[1]'(by omega), by simpa using hflN1,
          nonWs[2]'(by omega), by simpa using hflN2, ?_⟩
        refine addWordAtK_spec 13 (nonWs[0]'(by omega))
          (by rw [List.length_set, hFA_L]; decide) hmFB1 fun mFB2 hmFB2 => ?_
        refine addWordAtK_spec 14 (nonWs[1]'(by omega))
          (by rw [List.length_set, List.length_set, hFA_L]; decide) hmFB2 fun mFB3 hmFB3 => ?_
        refine addWordAtK_spec 15 (nonWs[2]'(by omega))
          (by rw [List.length_set, List.length_set, List.length_set, hFA_L]; decide)
          hmFB3 fun mFB4 hmFB4 => ?_
        wp_unfold
        have hset12_15 :
            ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 s12 s13 s14 s15 v13 v14 v15 : BitVec 32)
              (L : List (BitVec 32))
              (_hL : L = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, s12, s13, s14, s15])
              (p12 : 12 < L.length)
              (p13 : 13 < (L.set 12 (L[12]'p12 + ctr)).length)
              (p14 : 14 < ((L.set 12 (L[12]'p12 + ctr)).set 13
                ((L.set 12 (L[12]'p12 + ctr))[13]'p13 + v13)).length)
              (p15 : 15 < (((L.set 12 (L[12]'p12 + ctr)).set 13
                ((L.set 12 (L[12]'p12 + ctr))[13]'p13 + v13)).set 14
                (((L.set 12 (L[12]'p12 + ctr)).set 13
                  ((L.set 12 (L[12]'p12 + ctr))[13]'p13 + v13))[14]'p14 + v14)).length),
              ((((L.set 12 (L[12]'p12 + ctr)).set 13
                ((L.set 12 (L[12]'p12 + ctr))[13]'p13 + v13)).set 14
                (((L.set 12 (L[12]'p12 + ctr)).set 13
                  ((L.set 12 (L[12]'p12 + ctr))[13]'p13 + v13))[14]'p14 + v14)).set 15
                ((((L.set 12 (L[12]'p12 + ctr)).set 13
                  ((L.set 12 (L[12]'p12 + ctr))[13]'p13 + v13)).set 14
                  (((L.set 12 (L[12]'p12 + ctr)).set 13
                    ((L.set 12 (L[12]'p12 + ctr))[13]'p13 + v13))[14]'p14 + v14))[15]'p15 + v15)) =
              [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
               s12 + ctr, s13 + v13, s14 + v14, s15 + v15] := by
          intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L hL
          subst hL; intros; rfl
        have hmFB4' : (array (t := i32) out64 (chacha20Core initSt).toList ⋆ Rest) mFB4 := by
          have hkElem : ∀ j (hj : j < 8), keyWs[j]'(by omega) = u32FromLE (keyBs.drop (4 * j)) :=
            fun j hj => bytesToWords32_getElem 8 keyBs j (by omega)
          have hnElem : ∀ j (hj : j < 3), nonWs[j]'(by omega) = u32FromLE (nonceBs.drop (4 * j)) :=
            fun j hj => bytesToWords32_getElem 3 nonceBs j (by omega)
          have hLeq : rWs4 ++ List.zipWith (· + ·) rMid keyWs ++ rTail =
              [ rSt.s0 + 0x61707865#32, rSt.s1 + 0x3320646e#32
              , rSt.s2 + 0x79622d32#32, rSt.s3 + 0x6b206574#32
              , rSt.s4 + u32FromLE (keyBs.drop 0),  rSt.s5 + u32FromLE (keyBs.drop 4)
              , rSt.s6 + u32FromLE (keyBs.drop 8),  rSt.s7 + u32FromLE (keyBs.drop 12)
              , rSt.s8 + u32FromLE (keyBs.drop 16), rSt.s9 + u32FromLE (keyBs.drop 20)
              , rSt.s10 + u32FromLE (keyBs.drop 24), rSt.s11 + u32FromLE (keyBs.drop 28)
              , rSt.s12, rSt.s13, rSt.s14, rSt.s15 ] := by
            rcases hkw : keyWs with
              _ | ⟨kw0, _ | ⟨kw1, _ | ⟨kw2, _ | ⟨kw3,
                _ | ⟨kw4, _ | ⟨kw5, _ | ⟨kw6, _ | ⟨kw7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
            any_goals (simp [hkw] at hKeyWL)
            have e0 := hkElem 0 (by decide); have e1 := hkElem 1 (by decide)
            have e2 := hkElem 2 (by decide); have e3 := hkElem 3 (by decide)
            have e4 := hkElem 4 (by decide); have e5 := hkElem 5 (by decide)
            have e6 := hkElem 6 (by decide); have e7 := hkElem 7 (by decide)
            simp only [hkw, List.getElem_cons_zero,
              List.getElem_cons_succ] at e0 e1 e2 e3 e4 e5 e6 e7
            subst e0 e1 e2 e3 e4 e5 e6 e7
            dsimp only [rWs4, rMid, rTail]; rfl
          have n0 := hnElem 0 (by decide); have n1 := hnElem 1 (by decide)
          have n2 := hnElem 2 (by decide)
          rw [hset12_15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLeq, n0, n1, n2] at hmFB4
          exact hmFB4
        have hAtCore : array (t := i32) out64 (chacha20Core initSt).toList =
            Eq ((chacha20BlockBytes keyBs ctr nonceBs).At out64) := by
          rw [array32_eq_At out64 _ (le_pow64_of_le64 (by simp [ChaChaWords.toList]))]
          rfl
        dsimp [Rest] at hmFB4'
        rw [hAtCore, ← hAtKey, ← hAtNon] at hmFB4'
        exact hQ mFB4 (sep_ac hmFB4')
      · subst hai; wp_unfold
        let zWs := List.zipWith (· + ·) rMid keyWs
        let curW := rWs4 ++ zWs.take k ++ rMid.drop k ++ rTail
        have hzipL : zWs.length = 8 := by simp [zWs, rMid, hKeyWL]
        have hrMidL : rMid.length = 8 := rfl
        have hrWs4L : rWs4.length = 4 := rfl
        have hrTailL : rTail.length = 4 := rfl
        have hcurWL : curW.length = 16 := by
          dsimp only [curW]
          rw [List.length_append, List.length_append, List.length_append,
            hrWs4L, List.length_take_of_le (by omega : k ≤ zWs.length),
            List.length_drop, hrMidL, hrTailL]
          omega
        have hmKeyF : (array (t := i32) key32 keyWs ⋆
            (array (t := i32) out64 curW ⋆ array (t := i32) nonce12 nonWs ⋆ R)) mFK := by
          dsimp [Rest, curW, zWs] at hmFK ⊢; exact sep_ac hmFK
        have hlKw := loadVal_array (t := i32) (i := k) hb32 (by omega : k < keyWs.length) hmKeyF
        have haddr : out64 + (16 : BitVec 64) + BitVec.ofNat 64 (4 * k) =
            out64 + BitVec.ofNat 64 (4 * (4 + k)) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have h1 : 16 + 4 * k < 2 ^ 64 :=
            Nat.lt_of_lt_of_le (by omega : 16 + 4 * k < 64) (le_pow64_of_le64 (by decide))
          have h2 : 4 * k < 2 ^ 64 :=
            Nat.lt_of_lt_of_le (by omega : 4 * k < 64) (le_pow64_of_le64 (by decide))
          simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1, show 4 * (4 + k) = 16 + 4 * k by omega]
        have hlCur :=
          loadVal_array (t := i32) (i := 4 + k) hb32 (by omega : 4 + k < curW.length) hmFK
        obtain ⟨okAdd, hmFK1⟩ := store_array (t := i32) (i := 4 + k)
          (curW[4 + k]'(by omega) + keyWs[k]'(by omega)) hb32 (by omega : 4 + k < curW.length) hmFK
        simp only [hi32] at hlKw hlCur okAdd hmFK1
        refine ⟨keyWs[k]'(by omega), hlKw, curW[4 + k]'(by omega),
          by rw [haddr]; exact hlCur, by rw [haddr]; exact okAdd, ?_⟩
        have hcurElem : curW[4 + k]'(by omega) = rMid[k]'(by omega) := by
          have h1 : (rWs4 ++ (zWs.take k ++ (rMid.drop k ++ rTail)))[4 + k]'(by
              rw [List.length_append, List.length_append, List.length_append,
                hrWs4L, List.length_take_of_le (by omega), List.length_drop, hrMidL, hrTailL]
              omega) = rMid[k]'(by omega) := by
            rw [List.getElem_append_right (by omega),
              List.getElem_append_right (by
                rw [List.length_take_of_le (by omega)]; omega),
              List.getElem_append_left (by
                rw [List.length_take_of_le (by omega), List.length_drop]; omega),
              List.getElem_drop]
            congr 1
            rw [List.length_take_of_le (by omega), hrWs4L]
            omega
          simpa only [curW, List.append_assoc] using h1
        have hsetEq : curW.set (4 + k) (curW[4 + k]'(by omega) + keyWs[k]'(by omega)) =
            rWs4 ++ zWs.take (k + 1) ++ rMid.drop (k + 1) ++ rTail := by
          rw [hcurElem]
          dsimp only [curW]
          rw [List.append_assoc, List.append_assoc,
            List.set_append_right _ _ (by omega),
            show 4 + k - rWs4.length = k by omega,
            ← List.append_assoc (zWs.take k),
            List.set_append_left _ _ (by
              rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega)]
          have hmidSet := take_append_drop_set zWs rMid k (by omega) (by omega)
          have hzipElem : zWs[k]'(by omega) = rMid[k]'(by omega) + keyWs[k]'(by omega) := by
            simp [zWs]
          rw [hzipElem] at hmidSet
          rw [hmidSet]
          simp only [List.append_assoc]
        change (array (t := i32) out64 (curW.set (4 + k) _) ⋆ Rest) _ at hmFK1
        rw [hsetEq, ← haddr] at hmFK1
        have hai1 : BitVec.ofNat 64 (4 * k) + (4 : BitVec 64) = BitVec.ofNat 64 (4 * (k + 1)) := by
          apply BitVec.eq_of_toNat_eq
          have h1 : 4 * (k + 1) < 2 ^ 64 :=
            Nat.lt_of_lt_of_le (by omega : 4 * (k + 1) < 64) (le_pow64_of_le64 (by decide))
          have h2 : 4 * k < 2 ^ 64 :=
            Nat.lt_of_lt_of_le (by omega : 4 * k < 64) (le_pow64_of_le64 (by decide))
          simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1,
            show 4 * k + 4 = 4 * (k + 1) by omega]
        rw [hai1]
        refine ⟨fun hmore => ?_, fun hdone => ?_⟩
        · have hk1 : k + 1 < 8 := by
            have h32 : 4 * (k + 1) < 32 := by
              simpa [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 4 * (k + 1) < 64)
                  (le_pow64_of_le64 (by decide)))] using hmore
            omega
          exact hL (7 - (k + 1)) (BitVec.ofNat 64 (4 * (k + 1)), ()) _ (by omega)
            ⟨k + 1, hk1, rfl, rfl, hmFK1⟩
        · have hk1 : k + 1 = 8 := by
            have hnot0 : ¬ ((BitVec.ofNat 64 (4 * (k + 1))).ult (32 : BitVec 64) = true) :=
              Bool.eq_false_iff.mp hdone
            have hnot : ¬ (4 * (k + 1) < 32) := by
              simpa [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 4 * (k + 1) < 64)
                  (le_pow64_of_le64 (by decide)))] using hnot0
            omega
          rw [hk1, List.take_of_length_le (by omega : 8 ≤ zWs.length),
            List.drop_eq_nil_of_le (by omega : 8 ≤ rMid.length), List.append_nil] at hmFK1
          exact hB () _ hmFK1
    · refine chachaDoubleRound_steps st hmL fun m8 hm8 => ?_
      wp_unfold
      have hcntSub : (cnt - (1 : BitVec 32)).toNat = cnt.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hcnt1)]; rfl
      have hroundStep : chachaRounds (cnt.toNat - 1) (chachaDoubleRound st) =
          chachaRounds 10 initSt := by
        have hcs : cnt.toNat = (cnt.toNat - 1) + 1 := by omega
        rw [hcs, chachaRounds] at hrounds; exact hrounds
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hpos : 1 ≤ (cnt - (1 : BitVec 32)).toNat := by
          rcases Nat.eq_zero_or_pos (cnt - (1 : BitVec 32)).toNat with h0' | hp
          · exact False.elim (hmore (BitVec.eq_of_toNat_eq h0'))
          · exact hp
        exact hL ((cnt - (1 : BitVec 32)).toNat - 1) (cnt - 1, ()) m8 (by omega)
          ⟨chachaDoubleRound st, hpos, by omega, rfl, by rwa [hcntSub], hm8⟩
      · have hcntEq1 : cnt.toNat = 1 := by
          have h0' : (cnt - (1 : BitVec 32)).toNat = 0 := by rw [hdone]; rfl
          omega
        rw [hcntEq1] at hroundStep
        have hr : chachaDoubleRound st = chachaRounds 10 initSt := hroundStep
        rw [hr] at hm8
        exact hB () m8 hm8
  · subst hki; wp_unfold
    let cPre := [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32]
    let curW := cPre ++ keyWs.take k ++ wsPre4.drop (4 + k)
    have hcurWL : curW.length = 16 := by
      simp [curW, cPre, hPre4L, List.length_take_of_le (by omega : k ≤ keyWs.length)]; omega
    have hmKey : (array (t := i32) key32 keyWs ⋆
        (array (t := i32) out64 curW ⋆ array (t := i32) nonce12 nonWs ⋆ R)) mK := by
      dsimp [Rest, curW, cPre] at hmK ⊢; exact sep_ac hmK
    have hlKw := loadVal_array (t := i32) (i := k) hb32 (by omega : k < keyWs.length) hmKey
    have haddr : out64 + (16 : BitVec 64) + BitVec.ofNat 64 (4 * k) =
        out64 + BitVec.ofNat 64 (4 * (4 + k)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      have h1 : 16 + 4 * k < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by omega : 16 + 4 * k < 64) (le_pow64_of_le64 (by decide))
      have h2 : 4 * k < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by omega : 4 * k < 64) (le_pow64_of_le64 (by decide))
      simp [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1, show 4 * (4 + k) = 16 + 4 * k by omega]
    obtain ⟨okSt, hmK1⟩ := store_array (t := i32) (i := 4 + k) (keyWs[k]'(by omega)) hb32
      (by omega : 4 + k < curW.length) hmK
    simp only [hi32] at hlKw okSt hmK1
    refine ⟨keyWs[k]'(by omega), hlKw, by rw [haddr]; exact okSt, ?_⟩
    have hsetEq : curW.set (4 + k) (keyWs[k]'(by omega)) =
        cPre ++ keyWs.take (k + 1) ++ wsPre4.drop (4 + (k + 1)) := by
      dsimp [curW]
      rw [List.append_assoc, List.set_append_right _ _ (by simp [cPre]),
        show 4 + k - cPre.length = k by simp [cPre]]
      have hdropSplit : wsPre4.drop (4 + k) = (wsPre4.drop 4).drop k := by
        rw [List.drop_drop, Nat.add_comm]
      have hdropNext : wsPre4.drop (4 + (k + 1)) = (wsPre4.drop 4).drop (k + 1) := by
        rw [List.drop_drop, Nat.add_comm]
      have hmid : (keyWs.take k ++ wsPre4.drop (4 + k)).set k (keyWs[k]'(by omega)) =
          keyWs.take (k + 1) ++ wsPre4.drop (4 + (k + 1)) := by
        rw [hdropSplit, hdropNext]
        have hlen4 : (wsPre4.drop 4).length = 12 := by simp [hPre4L]
        have hkKey : k ≤ keyWs.length := by omega
        rw [List.drop_eq_getElem_cons (by omega : k < (wsPre4.drop 4).length),
          List.set_append_right _ _ (by rw [List.length_take_of_le hkKey]; exact Nat.le_refl k),
          List.length_take_of_le hkKey, Nat.sub_self, List.set_cons_zero,
          List.take_succ_eq_append_getElem (by omega : k < keyWs.length),
          List.append_assoc, List.singleton_append]
      rw [hmid, List.append_assoc]
    change (array (t := i32) out64 (curW.set (4 + k) _) ⋆ Rest) _ at hmK1
    rw [hsetEq, ← haddr] at hmK1
    have hki1 : BitVec.ofNat 64 (4 * k) + (4 : BitVec 64) = BitVec.ofNat 64 (4 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : 4 * (k + 1) < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by omega : 4 * (k + 1) < 64) (le_pow64_of_le64 (by decide))
      have h2 : 4 * k < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by omega : 4 * k < 64) (le_pow64_of_le64 (by decide))
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1,
        show 4 * k + 4 = 4 * (k + 1) by omega]
    rw [hki1]
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < 8 := by
        have h32 : 4 * (k + 1) < 32 := by
          simpa [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 4 * (k + 1) < 64)
              (le_pow64_of_le64 (by decide)))] using hmore
        omega
      exact hL (7 - (k + 1)) (BitVec.ofNat 64 (4 * (k + 1)), ()) _ (by omega)
        ⟨k + 1, hk1, rfl, rfl, hmK1⟩
    · have hk1 : k + 1 = 8 := by
        have hnot0 : ¬ ((BitVec.ofNat 64 (4 * (k + 1))).ult (32 : BitVec 64) = true) :=
          Bool.eq_false_iff.mp hdone
        have hnot : ¬ (4 * (k + 1) < 32) := by
          simpa [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 4 * (k + 1) < 64)
              (le_pow64_of_le64 (by decide)))] using hnot0
        omega
      rw [hk1, List.take_of_length_le (by omega : 8 ≤ keyWs.length)] at hmK1
      exact hB () _ hmK1

public theorem xorBytes_getElem :
    ∀ (xs ys : List UInt8) (k : Nat) (hx : k < xs.length) (hy : k < ys.length),
      (xorBytes xs ys)[k]'(by
        have h : k < min xs.length ys.length := Nat.lt_min.mpr ⟨hx, hy⟩
        induction xs generalizing ys k with
        | nil => simp at hx
        | cons _ xrest ih =>
          cases ys with
          | nil => simp at hy
          | cons _ yrest =>
            cases k with
            | zero => simp [xorBytes]
            | succ k' =>
              simp only [xorBytes, List.length_cons] at hx hy ⊢
              exact Nat.succ_lt_succ (ih yrest k' (by omega) (by omega)
                (Nat.lt_min.mpr ⟨by omega, by omega⟩))) = xs[k] ^^^ ys[k]
  | [], _, _, hx, _ => nomatch hx
  | _, [], _, _, hy => nomatch hy
  | x :: _, y :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, k + 1, hx, hy =>
    xorBytes_getElem xs ys k (by simpa using hx) (by simpa using hy)

public theorem uint8_bv8_xor (a b : UInt8) :
    UInt8.ofNat ((BitVec.ofNat 8 a.toNat ^^^ BitVec.ofNat 8 b.toNat).toNat) = a ^^^ b := by
  apply UInt8.eq_of_toBitVec_eq
  change BitVec.ofNat 8 ((BitVec.ofNat 8 a.toNat ^^^ BitVec.ofNat 8 b.toNat).toNat) =
    a.toBitVec ^^^ b.toBitVec
  have ha : BitVec.ofNat 8 a.toNat = a.toBitVec := BitVec.eq_of_toNat_eq (by simp)
  have hb : BitVec.ofNat 8 b.toNat = b.toBitVec := BitVec.eq_of_toNat_eq (by simp)
  rw [ha, hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end LeanQbe.T.Examples.Crypto.ChaChaPoly
