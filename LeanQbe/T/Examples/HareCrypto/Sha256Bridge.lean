/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.Crypto.Sha256.Program
public import LeanQbe.T.Examples.Crypto.Sha256.Spec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind

/-!
# Verified CT-Free `Sha256` `ModuleOk` Bridge (`Sha256Bridge`)

Arch-free (`0` X64/Arm64 imports, `<= std3`) functional `ModuleOk` certificate over
unmodified `LeanQbe.T.Examples.Crypto.Sha256.Program.sha256Mod`.
-/
set_option autoImplicit false

namespace LeanQbe.T.Examples.HareCrypto.Sha256Bridge
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Examples.Crypto.Sha256
open LeanQbe.T.C0Grind LeanQbe.T.LimbGrind
open scoped LeanQbe.T.C0Grind LeanQbe.T.LimbGrind
private theorem nat_shiftLeft8_lor (x y : Nat) (hy : y < 256) : (x <<< 8 ||| y) = x * 256 + y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show x * 256 + y = 2 ^ 8 * x + y by omega,
    Nat.testBit_two_pow_mul_add]
  · by_cases hi : i < 8
    · have hge : ¬(8 ≤ i) := (by omega)
      simp only [decide_eq_false hge, Bool.false_and, Bool.false_or, hi, ↓reduceIte]
    · have hge : 8 ≤ i := (by omega)
      have hyb : y.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (n := 2) (by decide) hge))
      simp only [decide_eq_true hge, Bool.true_and, hyb, Bool.or_false, hi, ↓reduceIte]
  · exact hy
private theorem ui8_ofNat_toBitVec_toNat (n : Nat) : (UInt8.ofNat n).toBitVec.toNat = n % 256 := rfl
private theorem ui8_ofNat_mod (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := rfl
private theorem bswap_arith (b0 b1 b2 b3 : Nat) : (((0 * 256 + b0) * 256 + b1) * 256 + b2)
    * 256 + b3 = b0 * 16777216 + b1 * 65536 + b2 * 256 + b3 := by omega
private theorem bswapBits_eq_bswap32 (w : Word) : bswapBits w = bswap32 w := by
  apply BitVec.eq_of_toNat_eq; unfold bswapBits bswap32 beBytesToWord
  simp only [Nat.reduceDiv, Nat.mul_zero, bswapBits.go, BitVec.toNat_setWidth, BitVec.toNat_cast,
    BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.reduceMul, Nat.reducePow, ui8_ofNat_mod, Nat.zero_mod, Nat.div_one, Nat.mod_mod]
  have h256 : 0 < 256 := by decide
  rw [nat_shiftLeft8_lor _ _ (Nat.mod_lt _ h256), nat_shiftLeft8_lor _ _ (Nat.mod_lt _ h256),
    nat_shiftLeft8_lor _ _ (Nat.mod_lt _ h256), nat_shiftLeft8_lor _ _ (Nat.mod_lt _ h256),
    bswap_arith]
private theorem ui8_ofNat_eq {n : Nat} {b : UInt8} (h : n % 256 = b.toBitVec.toNat) :
    UInt8.ofNat n = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [ui8_ofNat_toBitVec_toNat]; exact h
private theorem wordToLEBytes_leBytesToWord (b0 b1 b2 b3 : UInt8) :
    wordToLEBytes (leBytesToWord b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have hb : ∀ x : UInt8, x.toBitVec.toNat < 256 := fun x => x.toBitVec.isLt
  have hlt : b0.toBitVec.toNat + b1.toBitVec.toNat * 256 +
      b2.toBitVec.toNat * 65536 + b3.toBitVec.toNat * 16777216 < 2 ^ 32 := by
    have := hb b0; have := hb b1; have := hb b2; have := hb b3; omega
  simp only [wordToLEBytes, leBytesToWord, UInt8.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    List.cons.injEq]
  refine ⟨ui8_ofNat_eq ?_, ui8_ofNat_eq ?_, ui8_ofNat_eq ?_, ui8_ofNat_eq ?_, trivial⟩ <;>
    (have := hb b0; have := hb b1; have := hb b2; have := hb b3; omega)
private theorem flatMap_wordToLEBytes_leBytesToWords :
    ∀ {bs : List UInt8} {k : Nat}, bs.length = 4 * k →
      (leBytesToWords bs).flatMap wordToLEBytes = bs
  | [], 0, _ => rfl
  | b0 :: b1 :: b2 :: b3 :: rest, k + 1, h => by
      simp only [leBytesToWords, List.flatMap_cons, wordToLEBytes_leBytesToWord, List.cons_append,
        List.nil_append]
      exact congrArg (fun tl => b0 :: b1 :: b2 :: b3 :: tl)
        (flatMap_wordToLEBytes_leBytesToWords (k := k)
          (by simp only [List.length_cons] at h; omega))
  | _ :: _, 0, h | [], _ + 1, h | [_], _ + 1, h | [_, _], _ + 1, h | [_, _, _], _ + 1, h => by
      simp only [List.length_cons, List.length_nil] at h; omega
private theorem int_toBytes4_eq_wordToLEBytes (w : Word) :
    Int.toBytes 4 (BitVec.setWidth 32 (toBits i32 w)).toInt = wordToLEBytes w := by
  have hw : w.toNat < 2 ^ 32 := w.isLt
  have hbits : toBits i32 w = w := rfl; rw [hbits, BitVec.setWidth_eq]
  change Int.toBytes 4 w.toInt = wordToLEBytes w
  have hint : w.toInt = if 2 * w.toNat < 2 ^ 32 then ↑w.toNat else (w.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond, show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl]
  rw [hint, Int.toBytes.eq_2, Int.toBytes.eq_2, Int.toBytes.eq_2, Int.toBytes.eq_2,
    Int.toBytes.eq_1]
  simp only [Int.take, wordToLEBytes, List.cons.injEq]; refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      rw [show ∀ n, (Nat.toUInt8 n).toBitVec.toNat = n % 256 from fun _ => rfl,
        ui8_ofNat_toBitVec_toNat]; split <;> omega))
@[expose] public def sha256KBatchWords (b : Nat) : List Word :=
  [0, 1, 2, 3, 4, 5, 6, 7].map fun i => Crypto.Sha256.K (8 * b + i)
@[expose] public def sha256LoadK8Spec : Spec [LeanQbe.T.i64, LeanQbe.T.i32] [] :=
  fun (out, batch, ()) m Q _ =>
    ∃ (out0 : List Word) (R : Mem 64 → Prop), batch.toNat < 8 ∧ out0.length = 8 ∧
      (array (t := LeanQbe.T.i32) out out0 ⋆ R) m ∧
      ∀ m', (array (t := LeanQbe.T.i32) out (sha256KBatchWords batch.toNat) ⋆ R) m' → Q () m'
@[expose] public def sha256CompressSpec :
    Spec [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64] [LeanQbe.T.i64] :=
  fun (out, state, block, work, ()) m Q _ =>
    ∃ (init : State) (out0 blk work0 : List UInt8) (R : Mem 64 → Prop),
      out0.length = 32 ∧ blk.length = 64 ∧ work0.length = 64 ∧
      (Eq (out0.At out) ⋆ Eq (init.toLEBytes.At state) ⋆ Eq (blk.At block)
        ⋆ Eq (work0.At work) ⋆ R) m ∧
      ∀ (work' : List UInt8) (m' : Mem 64), work'.length = 64 →
        (Eq ((compressBytes init blk).toLEBytes.At out) ⋆ Eq (init.toLEBytes.At state)
          ⋆ Eq (blk.At block)
          ⋆ Eq (work'.At work) ⋆ R) m' →
        Q (0#64, ()) m'
@[expose] public def sha256Env : Env
  | "sha256_load_k8", [.bits 64, .bits 32], [] => sha256LoadK8Spec
  | "sha256_compress", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sha256CompressSpec
  | _, _, _ => fun _ _ _ _ => False
private theorem bytesOf_i32_eq :
    ∀ (ws : List Word), bytesOf (t := i32) ws = ws.flatMap wordToLEBytes := by
  intro ws; unfold bytesOf
  simp only [Ty.bytes]; exact congrArg (List.flatMap · ws) (funext int_toBytes4_eq_wordToLEBytes)
private theorem length_flatMap_wordToLEBytes :
    ∀ (ws : List Word), (ws.flatMap wordToLEBytes).length = 4 * ws.length
  | [] => rfl
  | _ :: ws => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, wordToLEBytes,
        List.length_nil, length_flatMap_wordToLEBytes ws]; omega
private theorem array_i32_eq_At (a : BitVec 64) (ws : List Word) (h4 : 4 * ws.length ≤ 2 ^ 64) :
    array (t := i32) a ws = Eq ((ws.flatMap wordToLEBytes).At a) := by
  funext m; have hf : i32.bytes * ws.length ≤ 2 ^ 64 := h4; rw [← bytesOf_i32_eq ws]; exact propext
    ⟨fun h => (array_eq_bytesOf (t := i32) a ws hf h).symm,
     fun h => h ▸ array_bytes (t := i32) a ws hf⟩
private theorem bytes_eq_array_i32 {k : Nat} (a : BitVec 64) (bs : List UInt8)
    (hlen : bs.length = 4 * k) (h4 : 4 * k ≤ 2 ^ 64) :
    Eq (bs.At a) = array (t := i32) a (leBytesToWords bs) := by
  have hl := leBytesToWords_length hlen
  rw [array_i32_eq_At a (leBytesToWords bs) (by omega), flatMap_wordToLEBytes_leBytesToWords hlen]
private def sha256BufMem (out state block work : BitVec 64) (outW stW blkW workW : List Word)
    (R : Mem 64 → Prop) : Mem 64 → Prop := array (t := i32) out outW ⋆ array (t := i32) state stW ⋆
    array (t := i32) block blkW ⋆ array (t := i32) work workW ⋆ R
private theorem st_words_len (s : State) : s.toWords.length = 8 := rfl
private theorem sha256_le64_16 : 4 * 16 ≤ 2 ^ 64 := by decide
private theorem sha256_le64_8 : 4 * 8 ≤ 2 ^ 64 := by decide
private theorem sha256KBatchWords_length (b : Nat) : (sha256KBatchWords b).length = 8 := rfl
private theorem sha256_bytes_to_bufMem {out state block work : BitVec 64} {init : State}
    {out0 blk work0 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hout : out0.length = 32)
    (hblk : blk.length = 64) (hwork : work0.length = 64)
    (hm : (Eq (out0.At out) ⋆ Eq (init.toLEBytes.At state) ⋆ Eq (blk.At block)
      ⋆ Eq (work0.At work) ⋆ R) m) : sha256BufMem out state block work
      (leBytesToWords out0) init.toWords (leBytesToWords blk) (leBytesToWords work0) R m := by
  have h1 := bytes_eq_array_i32 out out0 (k := 8) hout sha256_le64_8
  have h2 := array_i32_eq_At state init.toWords (by rw [st_words_len]; exact sha256_le64_8)
  have h3 := bytes_eq_array_i32 block blk (k := 16) hblk sha256_le64_16
  have h4 := bytes_eq_array_i32 work work0 (k := 16) hwork sha256_le64_16
  unfold State.toLEBytes at hm
  unfold sha256BufMem; rwa [← h1, h2, ← h3, ← h4]
private theorem sha256_bufMem_to_bytes {out state block work : BitVec 64} {init res : State}
    {blk : List UInt8} {workW : List Word} {R : Mem 64 → Prop} {m : Mem 64} (hblk : blk.length = 64)
    (hwork : workW.length = 16)
    (hm : sha256BufMem out state block work res.toWords init.toWords (leBytesToWords blk) workW R
      m) :
    ∃ work' : List UInt8, work'.length = 64 ∧
      (Eq (res.toLEBytes.At out) ⋆ Eq (init.toLEBytes.At state) ⋆ Eq (blk.At block)
        ⋆ Eq (work'.At work) ⋆ R) m := by
  refine ⟨workW.flatMap wordToLEBytes, by rw [length_flatMap_wordToLEBytes, hwork], ?_⟩
  have h1 := array_i32_eq_At out res.toWords (by rw [st_words_len]; exact sha256_le64_8)
  have h2 := array_i32_eq_At state init.toWords (by rw [st_words_len]; exact sha256_le64_8)
  have h3 := (bytes_eq_array_i32 block blk (k := 16) hblk sha256_le64_16).symm
  have h4 := array_i32_eq_At work workW (by rw [hwork]; exact sha256_le64_16)
  unfold sha256BufMem at hm
  unfold State.toLEBytes; rw [h1, h2, h3, h4] at hm; exact hm
private theorem batch_lt8_cases {b : Word} (hb : b.toNat < 8) :
    b = 0#32 ∨ b = 1#32 ∨ b = 2#32 ∨ b = 3#32 ∨ b = 4#32 ∨ b = 5#32 ∨ b = 6#32 ∨ b = 7#32 := by
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3 ∨ b.toNat = 4 ∨ b.toNat
      = 5 ∨ b.toNat = 6 ∨ b.toNat = 7) with h | h | h | h | h | h | h | h <;>
    simp only [← BitVec.toNat_inj, h, BitVec.toNat_ofNat, Nat.zero_mod, true_or, or_true]
private theorem zext32_shl2_nat (j : Nat) (hj : j < 2 ^ 30) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 j) <<< (2 : Nat)) = BitVec.ofNat 64 (4 * j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 32), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : j * 2 ^ 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 64)]; omega
private theorem shl3_add_u32_nat (b j : Nat) (_hb : b < 8) (_hj : j < 8) :
    ((BitVec.ofNat 32 b <<< (3 : Nat)) + BitVec.ofNat 32 j) = BitVec.ofNat 32 (8 * b + j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
private theorem add_u32_c (c t : Nat) (_hc : c < 2 ^ 32) (_ht : t + c < 2 ^ 32) :
    (BitVec.ofNat 32 t + BitVec.ofNat 32 c) = BitVec.ofNat 32 (t + c) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
private theorem add_u32_1 (t : Nat) (ht : t + 1 < 2 ^ 32) : (BitVec.ofNat 32 t + (1 : Word))
    = BitVec.ofNat 32 (t + 1) := add_u32_c 1 t (by decide) ht
private theorem and15_u32 (x : Nat) (hx : x < 2 ^ 32) : (BitVec.ofNat 32 x &&& (15 : Word))
    = BitVec.ofNat 32 (x % 16) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    show (15 : Word).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 4 = 16
      by decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x % 16 < 2 ^ 32)]
private theorem bv32_ult_2 (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a).ult (2 : Word) = decide (a < 2) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; rfl
private theorem bv32_ult_8 (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a).ult (8 : Word) = decide (a < 8) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; rfl
private theorem list_len_succ {α : Type} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    ∃ a tl, xs = a :: tl ∧ tl.length = n := by
  cases xs with
  | nil => cases h
  | cons a tl => exact ⟨a, tl, rfl, Nat.succ.inj h⟩
private theorem list_set_len8 {α : Type} {xs : List α} (h : xs.length = 8) (i : Nat) (v : α) :
    (xs.set i v).length = 8 := by rw [List.length_set, h]
private theorem list_set8_eq {α : Type} (xs : List α) (hx : xs.length = 8)
    (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7) =
      [v0, v1, v2, v3, v4, v5, v6, v7] := by
  obtain ⟨_, xs1, rfl, h1⟩ := list_len_succ hx
  obtain ⟨_, xs2, rfl, h2⟩ := list_len_succ h1
  obtain ⟨_, xs3, rfl, h3⟩ := list_len_succ h2
  obtain ⟨_, xs4, rfl, h4⟩ := list_len_succ h3
  obtain ⟨_, xs5, rfl, h5⟩ := list_len_succ h4
  obtain ⟨_, xs6, rfl, h6⟩ := list_len_succ h5
  obtain ⟨_, xs7, rfl, h7⟩ := list_len_succ h6
  obtain ⟨_, xs8, rfl, h8⟩ := list_len_succ h7
  rw [List.eq_nil_of_length_eq_zero h8]; rfl
private theorem loadWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat) (hi : idx < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) {k : Word → Expr Val Cont rs}
    (hk : wp Γ Q X (k xs[idx]) m) : wp Γ Q X (loadWordK base idx k) m := by
  dsimp only [loadWordK, wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2]
  exact wp_load_array (t := i32) (a := .var (base + BitVec.ofNat 64 (4 * idx)))
    (by decide) (by simp only [Arg.val, Ty.bytes, Ty.size]) hi hm hk
private theorem storeWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat) (v : Word)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) base (xs.set idx v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeWordK base idx v k) m := by
  dsimp only [storeWordK, wp]; exact wp_store_array (t := i32)
    (a := .var (base + BitVec.ofNat 64 (4 * idx))) (by decide)
    (by simp only [Arg.val, Ty.bytes, Ty.size]) hi hm hk
private theorem storeImmWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat) (c : Word)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) base (xs.set idx c) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeImmWordK base idx c k) m := by
  dsimp only [storeImmWordK, wp, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1]
  exact storeWordK_wp idx c hi hm hk
private theorem storeK8BatchK_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64} {out : BitVec 64}
    {outWords : List Word} {R : Mem 64 → Prop} (b : Nat) (hout : outWords.length = 8)
    (hm : (array (t := i32) out outWords ⋆ R) m)
    (hQ : ∀ m', (array (t := i32) out (sha256KBatchWords b) ⋆ R) m' → Q () m') :
    wp Γ Q X (storeK8BatchK out b) m := by
  dsimp only [storeK8BatchK]
  have h1 := list_set_len8 hout 0 (Crypto.Sha256.K (8 * b + 0))
  have h2 := list_set_len8 h1 1 (Crypto.Sha256.K (8 * b + 1))
  have h3 := list_set_len8 h2 2 (Crypto.Sha256.K (8 * b + 2))
  have h4 := list_set_len8 h3 3 (Crypto.Sha256.K (8 * b + 3))
  have h5 := list_set_len8 h4 4 (Crypto.Sha256.K (8 * b + 4))
  have h6 := list_set_len8 h5 5 (Crypto.Sha256.K (8 * b + 5))
  have h7 := list_set_len8 h6 6 (Crypto.Sha256.K (8 * b + 6))
  refine storeImmWordK_wp 0 _ (by omega) hm fun m1 hm1 => ?_
  refine storeImmWordK_wp 1 _ (by omega) hm1 fun m2 hm2 => ?_
  refine storeImmWordK_wp 2 _ (by omega) hm2 fun m3 hm3 => ?_
  refine storeImmWordK_wp 3 _ (by omega) hm3 fun m4 hm4 => ?_
  refine storeImmWordK_wp 4 _ (by omega) hm4 fun m5 hm5 => ?_
  refine storeImmWordK_wp 5 _ (by omega) hm5 fun m6 hm6 => ?_
  refine storeImmWordK_wp 6 _ (by omega) hm6 fun m7 hm7 => ?_
  refine storeImmWordK_wp 7 _ (by omega) hm7 fun m8 hm8 => ?_
  rw [list_set8_eq outWords hout] at hm8; dsimp only [wp, vals]; exact hQ m8 hm8
private theorem sha256LoadK8_correct :
    ∀ args m Q X, sha256LoadK8Spec args m Q X → sha256LoadK8.wp sha256Env args m Q X := by
  rintro ⟨out, batch, ⟨⟩⟩ m Q X ⟨out0, R, hlt8, hout, hm, hQ⟩; dsimp only [Func.wp,
    sha256LoadK8]; have hjnz : ∀ {c n : Word} {t e : Expr Val Cont []},
      (if c.ult n then wp sha256Env Q X t m else wp sha256Env Q X e m) →
      wp sha256Env Q X
        (.let_ (Op.mk (.cmp .ult i32 .bool (by decide)) (.var c, .imm n, ()))
          fun (b, ()) => .jnz (.var b) t e) m := by
    intro c n t e h; dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
    cases hc : c.ult n
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨fun ht => absurd ht Bool.false_ne_true, fun _ => h⟩
    · simp only [hc, ↓reduceIte] at h
      exact ⟨fun _ => h, fun hf => absurd hf Bool.false_ne_true.symm⟩
  rcases batch_lt8_cases hlt8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat (apply hjnz; first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]);
     exact storeK8BatchK_wp _ hout hm hQ)
private theorem roundDynK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (st : State) (kt wt : Word)
    (k : Word → Word → Word → Word → Word → Word → Word → Word → Expr Val Cont rs)
    (hk : let st' := round st kt wt
      wp Γ Q X (k st'.h0 st'.h1 st'.h2 st'.h3 st'.h4 st'.h5 st'.h6 st'.h7) m) :
    wp Γ Q X (roundDynK st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7 kt wt k) m := by
  dsimp only [roundDynK, wp, op2, op1, Op.wp, OpCode.wp, vals, Arg.val, lift2, lift1, Ty.hasFloat,
    Ty.isFloatTree]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hs1 : (BitVec.rotateRight st.h4 ((6 : Word).toNat % 32) ^^^ BitVec.rotateRight st.h4
      ((11 : Word).toNat % 32) ^^^ BitVec.rotateRight st.h4
      ((25 : Word).toNat % 32)) = Sigma1 st.h4 := rfl
  have hs0 : (BitVec.rotateRight st.h0 ((2 : Word).toNat % 32) ^^^ BitVec.rotateRight st.h0
      ((13 : Word).toNat % 32) ^^^ BitVec.rotateRight st.h0
      ((22 : Word).toNat % 32)) = Sigma0 st.h0 := rfl
  rw [hs1, hs0, Ch_eq_opt, Maj_eq_opt]
  have hh0 : (st.h7 + kt + wt + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + Sigma0 st.h0
      + Maj st.h0 st.h1 st.h2) = (round st kt wt).h0 := by
    dsimp only [round]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add]; omega
  have hh4 : st.h3 + (st.h7 + kt + wt + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6) =
      (round st kt wt).h4 := by
    dsimp only [round]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add]; omega
  dsimp only at hk; rw [hh0, hh4]; exact hk
private theorem loadStateK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {state : BitVec 64} {st : State} {R : Mem 64 → Prop}
    (hm : (array (t := i32) state st.toWords ⋆ R) m)
    {k : Word → Word → Word → Word → Word → Word → Word → Word → Expr Val Cont rs}
    (hk : wp Γ Q X (k st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7) m) :
    wp Γ Q X (loadStateK state k) m := by
  dsimp only [loadStateK]; have hst := st_words_len st
  repeat refine loadWordK_wp _ (by omega) hm ?_
  dsimp only [State.toWords, List.getElem_cons_zero, List.getElem_cons_succ]; exact hk
private theorem addStoreWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out state : BitVec 64} {outW stW : List Word} {R : Mem 64 → Prop} (idx : Nat) (hi8 : idx < 8)
    (hout : outW.length = 8) (hst : stW.length = 8) (v : Word)
    (hm : (array (t := i32) out outW ⋆ array (t := i32) state stW ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) out (outW.set idx (v + stW[idx]'(by omega))) ⋆ array
        (t := i32) state stW ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (addStoreWordK out state idx v k) m := by
  dsimp only [addStoreWordK]
  have hmSt : (array (t := i32) state stW ⋆ (array (t := i32) out outW ⋆ R)) m := sep_ac hm
  refine loadWordK_wp idx (by omega) hmSt ?_
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2]
  have hmOut : (array (t := i32) out outW ⋆ (array (t := i32) state stW ⋆ R)) m := sep_ac hm
  refine storeWordK_wp idx (v + stW[idx]'(by omega)) (by omega) hmOut fun m' hm' => ?_
  exact hk m' (sep_ac hm')
private theorem finishStateK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out state : BitVec 64} {outW : List Word} {init res : State} {R : Mem 64 → Prop}
    (hout : outW.length = 8)
    (hm : (array (t := i32) out outW ⋆ array (t := i32) state init.toWords ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) out (res.add init).toWords ⋆ array
        (t := i32) state init.toWords ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (finishStateK out state res.h0 res.h1 res.h2 res.h3 res.h4 res.h5 res.h6 res.h7
      k) m := by
  dsimp only [finishStateK]; have hst := st_words_len init
  have h1 := list_set_len8 hout 0 (res.h0 + init.toWords[0]'(by omega))
  have h2 := list_set_len8 h1 1 (res.h1 + init.toWords[1]'(by omega))
  have h3 := list_set_len8 h2 2 (res.h2 + init.toWords[2]'(by omega))
  have h4 := list_set_len8 h3 3 (res.h3 + init.toWords[3]'(by omega))
  have h5 := list_set_len8 h4 4 (res.h4 + init.toWords[4]'(by omega))
  have h6 := list_set_len8 h5 5 (res.h5 + init.toWords[5]'(by omega))
  have h7 := list_set_len8 h6 6 (res.h6 + init.toWords[6]'(by omega))
  refine addStoreWordK_wp 0 (Nat.zero_lt_succ 7) hout hst res.h0 hm fun m1 hm1 => ?_
  refine addStoreWordK_wp 1 (Nat.le_add_right 2 6) h1 hst res.h1 hm1 fun m2 hm2 => ?_
  refine addStoreWordK_wp 2 (Nat.le_add_right 3 5) h2 hst res.h2 hm2 fun m3 hm3 => ?_
  refine addStoreWordK_wp 3 (Nat.le_add_right 4 4) h3 hst res.h3 hm3 fun m4 hm4 => ?_
  refine addStoreWordK_wp 4 (Nat.le_add_right 5 3) h4 hst res.h4 hm4 fun m5 hm5 => ?_
  refine addStoreWordK_wp 5 (Nat.le_add_right 6 2) h5 hst res.h5 hm5 fun m6 hm6 => ?_
  refine addStoreWordK_wp 6 (Nat.le_add_right 7 1) h6 hst res.h6 hm6 fun m7 hm7 => ?_
  refine addStoreWordK_wp 7 (Nat.lt_succ_self 7) h7 hst res.h7 hm7 fun m8 hm8 => ?_
  rw [list_set8_eq outW hout] at hm8; exact hk m8 hm8
private theorem stepShl3_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x : Word) {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x <<< ((3 : Word).toNat % 32), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i32) (.var x, .imm 3#32, ())) k) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, Ty.hasFloat, Ty.isFloatTree]
  simp only [Bool.false_eq_true, ↓reduceIte]; exact hk
private theorem stepLoadK8_wp {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out state block work : BitVec 64} {outB stW blkW workB : List Word} {R : Mem 64 → Prop}
    (b : Nat) (hb8 : b < 8) (houtB : outB.length = 8)
    (hmB : sha256BufMem out state block work outB stW blkW workB R m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ mK, sha256BufMem out state block work (sha256KBatchWords b) stW blkW workB R mK → wp
      sha256Env Q X (k ()) mK) : wp sha256Env Q X
      (.call "sha256_load_k8" (as := [i64, i32]) (bs := [])
        (.var out, .var (BitVec.ofNat 32 b), ()) k) m := by
  have hbn : (BitVec.ofNat 32 b).toNat = b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun () mK => sha256BufMem out state block work (sha256KBatchWords b) stW blkW workB R mK,
    fun _ _ _ _ => False, ?_, fun () mK hmK => hk mK hmK, fun _ _ _ _ hf => False.elim hf⟩
  dsimp only [sha256Env, sha256LoadK8Spec, vals, Arg.val]
  refine ⟨outB, array (t := i32) state stW ⋆ array (t := i32) block blkW ⋆ array
      (t := i32) work workB ⋆ R,
    by rw [hbn]; exact hb8, houtB, by unfold sha256BufMem at hmB; exact sep_ac hmB,
    fun m' hm' => by rw [hbn] at hm'; unfold sha256BufMem; exact sep_ac hm'⟩
private def WorkPrefixInv (M : List Word) (t : Nat) (workW : List Word) : Prop :=
  workW.length = 16 ∧ ∀ i < t, workW.getD i 0#32 = msgWord M i
private def WorkRingInv (M : List Word) (t : Nat) (workW : List Word) : Prop :=
  workW.length = 16 ∧ ∀ i < 16, workW.getD ((t - 16 + i) % 16) 0#32 = msgWord M (t - 16 + i)
private theorem getD_eq_getElem {α : Type} (xs : List α) (d : α) (i : Nat) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
private theorem msgWord_lt16_eq (raw : List Word) (t : Nat) (ht : t < 16) (hraw : raw.length = 16) :
    bswapBits (raw[t]'(by omega)) = msgWord (raw.map bswap32) t := by
  rw [bswapBits_eq_bswap32, msgWord.eq_1]
  simp only [ht, ↓reduceIte, List.getD,
    List.getElem?_eq_getElem (by rw [List.length_map, hraw]; exact ht :
      t < (raw.map bswap32).length), List.getElem_map]; rfl
private theorem sha256KBatchWords_getElem (b j : Nat) (hj : j < 8) :
    (sha256KBatchWords b)[j]'(by rw [sha256KBatchWords_length]; exact hj) =
      Crypto.Sha256.K (8 * b + j) := by
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | n + 8 => omega
private theorem workPrefixInv_set {M : List Word} {t : Nat} {workW : List Word} (ht : t < 16)
    (inv : WorkPrefixInv M t workW) : WorkPrefixInv M (t + 1) (workW.set t (msgWord M t)) := by
  refine ⟨by rw [List.length_set, inv.1], fun i hi => ?_⟩
  have hlt : i < (workW.set t (msgWord M t)).length := by rw [List.length_set, inv.1]; omega
  rw [getD_eq_getElem _ _ _ hlt]; by_cases hit : i = t
  · subst hit; rw [List.getElem_set_self (by rw [List.length_set, inv.1]; exact ht)]
  · rw [List.getElem_set_ne (Ne.symm hit), ← getD_eq_getElem workW 0#32 i (by rw [inv.1]; omega)]
    exact inv.2 i (by omega)
private theorem workPrefix_to_ring {M : List Word} {workW : List Word}
    (inv : WorkPrefixInv M 16 workW) : WorkRingInv M 16 workW := by
  refine ⟨inv.1, fun i hi => ?_⟩; simp only [Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt hi]
  exact inv.2 i hi
private theorem workRing_get {M : List Word} {t : Nat} {workW : List Word} (ht : 16 ≤ t)
    (inv : WorkRingInv M t workW) (i : Nat) (hi : i < 16) :
    workW[(t + i) % 16]'(by rw [inv.1]; exact Nat.mod_lt _ (by decide)) =
      msgWord M (t - 16 + i) := by
  have heq : (t + i) % 16 = (t - 16 + i) % 16 := by omega
  have hlt : (t - 16 + i) % 16 < workW.length := by rw [inv.1]; exact Nat.mod_lt _ (by decide)
  have h := inv.2 i hi; rw [getD_eq_getElem workW 0#32 ((t - 16 + i) % 16) hlt] at h
  simpa only [heq] using h
private theorem workRingInv_step {M : List Word} {t : Nat} {workW : List Word} (ht : 16 ≤ t)
    (inv : WorkRingInv M t workW) : WorkRingInv M (t + 1) (workW.set (t % 16) (msgWord M t)) := by
  refine ⟨by rw [List.length_set, inv.1], fun i hi => ?_⟩
  have hlt : (t + 1 - 16 + i) % 16 < (workW.set (t % 16) (msgWord M t)).length := by
    rw [List.length_set, inv.1]; exact Nat.mod_lt _ (by decide)
  rw [getD_eq_getElem _ _ _ hlt]; by_cases hi15 : i < 15
  · have hidx : (t + 1 - 16 + i) % 16 = (t - 16 + (i + 1)) % 16 := by omega
    have hne : t % 16 ≠ (t + 1 - 16 + i) % 16 := by omega
    rw [List.getElem_set_ne hne, ← getD_eq_getElem workW 0#32 _
      (by rw [inv.1]; exact Nat.mod_lt _ (by decide))]
    have h := inv.2 (i + 1) (by omega)
    rw [← hidx, show t - 16 + (i + 1) = t + 1 - 16 + i by omega] at h; exact h
  · have hiEq : i = 15 := (by omega); subst hiEq
    have hidx : (t + 1 - 16 + 15) % 16 = t % 16 := (by omega); simp only [hidx]
    rw [List.getElem_set_self (by rw [List.length_set, inv.1]; exact Nat.mod_lt _ (by decide))]
    congr 1; omega
private theorem state_mk_eq {a b c d e f g h : Word} {st : State}
    (heq : State.mk a b c d e f g h = st) : a = st.h0 ∧ b = st.h1 ∧ c = st.h2 ∧ d = st.h3 ∧
    e = st.h4 ∧ f = st.h5 ∧ g = st.h6 ∧ h = st.h7 := by
  subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem roundsRange_step (sched : List Word) (init : State) (t : Nat) :
    round (roundsRange sched 0 t init) (Crypto.Sha256.K t) (msgWord sched t) =
      roundsRange sched 0 (t + 1) init := by
  rw [roundsRange_add, roundsRange.eq_2, Nat.zero_add, roundsRange]
local macro "sha_wp" : tactic => `(tactic| (
  dsimp only [Blocks.get_here, wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, Ty.hasFloat, Ty.isFloatTree]
  simp only [Bool.false_eq_true, ↓reduceIte]))
private theorem sbm_out {out state blk work outW stW blkW wrkW R m}
    (h : sha256BufMem out state blk work outW stW blkW wrkW R m) :
    (array (t := i32) out outW ⋆ (array (t := i32) state stW ⋆ array (t := i32) blk blkW ⋆ array
      (t := i32) work wrkW ⋆ R)) m := by unfold sha256BufMem at h; exact sep_ac h
private theorem sbm_blk {out state blk work outW stW blkW wrkW R m}
    (h : sha256BufMem out state blk work outW stW blkW wrkW R m) :
    (array (t := i32) blk blkW ⋆ (array (t := i32) out outW ⋆ array (t := i32) state stW ⋆ array
      (t := i32) work wrkW ⋆ R)) m := by unfold sha256BufMem at h; exact sep_ac h
private theorem sbm_wrk {out state blk work outW stW blkW wrkW R m}
    (h : sha256BufMem out state blk work outW stW blkW wrkW R m) :
    (array (t := i32) work wrkW ⋆ (array (t := i32) out outW ⋆ array (t := i32) state stW ⋆ array
      (t := i32) blk blkW ⋆ R)) m := by unfold sha256BufMem at h; exact sep_ac h
private theorem sha256_in2_msgWord {sched workJ : List Word} {t : Nat} (ht16 : 16 ≤ t)
    (hworkJ : WorkRingInv sched t workJ) (hm0 : t % 16 < workJ.length)
    (hm9 : (t + 9) % 16 < workJ.length) (hm1 : (t + 1) % 16 < workJ.length)
    (hm14 : (t + 14) % 16 < workJ.length) : workJ[t % 16]'hm0 + workJ[(t + 9) % 16]'hm9 +
      (BitVec.rotateRight (workJ[(t + 1) % 16]'hm1) ((7 : Word).toNat % 32) ^^^ BitVec.rotateRight
        (workJ[(t + 1) % 16]'hm1) ((18 : Word).toNat % 32) ^^^ workJ[(t + 1) % 16]'hm1 >>> 3) +
      (BitVec.rotateRight (workJ[(t + 14) % 16]'hm14) ((17 : Word).toNat % 32) ^^^
        BitVec.rotateRight (workJ[(t + 14) % 16]'hm14) ((19 : Word).toNat % 32) ^^^
        workJ[(t + 14) % 16]'hm14 >>> ((10 : Word).toNat % 32)) =
      msgWord sched t := by
  have hw16 := workRing_get ht16 hworkJ 0 (by decide)
  simp only [Nat.add_zero] at hw16
  have hw7 := workRing_get ht16 hworkJ 9 (by decide)
  rw [show t - 16 + 9 = t - 7 by omega] at hw7
  have hw15 := workRing_get ht16 hworkJ 1 (by decide)
  rw [show t - 16 + 1 = t - 15 by omega] at hw15
  have hw2 := workRing_get ht16 hworkJ 14 (by decide)
  rw [show t - 16 + 14 = t - 2 by omega] at hw2
  rw [hw16, hw7, hw15, hw2, show msgWord sched (t - 16) + msgWord sched (t - 7) +
      (BitVec.rotateRight (msgWord sched (t - 15)) ((7 : Word).toNat % 32) ^^^ BitVec.rotateRight
        (msgWord sched (t - 15)) ((18 : Word).toNat % 32) ^^^ msgWord sched (t - 15)
        >>> 3) +
      (BitVec.rotateRight (msgWord sched (t - 2)) ((17 : Word).toNat % 32) ^^^ BitVec.rotateRight
        (msgWord sched (t - 2)) ((19 : Word).toNat % 32) ^^^ msgWord sched (t - 2)
        >>> ((10 : Word).toNat % 32)) =
      msgWord sched (t - 16) + msgWord sched (t - 7) +
        (sigma0 (msgWord sched (t - 15)) + sigma1 (msgWord sched (t - 2))) by
      rw [BitVec.add_assoc]; rfl, schedStep_eq_pair, msgWord.eq_1 sched t]
  simp only [show ¬(t < 16) by omega, ↓reduceIte]
private abbrev i32x8 : List Ty := [i32, i32, i32, i32, i32, i32, i32, i32]
private abbrev i32x9 : List Ty := i32 :: i32x8
private theorem sha256Compress_correct :
    ∀ args m Q X, sha256CompressSpec args m Q X → sha256Compress.wp sha256Env args m Q X := by
  rintro ⟨out, state, block, work, ⟨⟩⟩ m Q X
    ⟨init, out0, blk, work0, R, hout0, hblk, hwork0, hm, hQ⟩
  have hmBuf := sha256_bytes_to_bufMem hout0 hblk hwork0 hm; let raw := leBytesToWords blk
  have hraw : raw.length = 16 := leBytesToWords_length hblk
  let sched : List Word := beBytesToWords blk
  have hschedEq : sched = raw.map bswap32 := beBytesToWords_eq_map_bswap32 blk
  have hschedLen : sched.length = 16 := by rw [hschedEq, List.length_map, hraw]
  have hb32 : i32.bytes ≤ 2 ^ 64 := (by decide); have hz32 : (32 : Nat) ≤ 64 := (by decide)
  dsimp only [Func.wp, sha256Compress]
  have hmSt : (array (t := i32) state init.toWords ⋆ (array (t := i32) out (leBytesToWords out0) ⋆
      array (t := i32) block raw ⋆ array (t := i32) work (leBytesToWords work0) ⋆ R)) m := by
    unfold sha256BufMem at hmBuf; exact sep_ac hmBuf
  refine loadStateK_wp (st := init) hmSt ?_
  refine wp_loop_break_group (brkTs := i32x8) (lpTs := i32x9)
    (fun (a, b, c, d, e, f, g, h, ()) m1 => State.mk a b c d e f g h = roundsRange sched 0 16 init ∧
      ∃ out1 work1 : List Word, out1.length = 8 ∧ WorkPrefixInv sched 16 work1 ∧ sha256BufMem out
        state block work out1 init.toWords raw work1 R m1)
    (fun rem1 (a, b, c, d, e, f, g, h, batch1, ()) mB => ∃ bn : Nat, bn < 2 ∧ rem1 = 2 - bn ∧ batch1
      = BitVec.ofNat 32 bn ∧ State.mk a b c d e f g h = roundsRange sched 0 (8 * bn) init ∧
      ∃ outB workB : List Word, outB.length = 8 ∧ WorkPrefixInv sched (8 * bn) workB ∧
        sha256BufMem out state block work outB init.toWords raw workB R mB) ?_ ?_ ?_
  · rintro _ ⟨a1, b1, c1, d1, e1, f1, g1, h1, ⟨⟩⟩ m1 ⟨hst1, out1, work1, hout1, hwork1, hm1⟩
    dsimp only [Blocks.get_here]; refine wp_loop_break_group (brkTs := i32x8) (lpTs := i32x9)
      (fun (a, b, c, d, e, f, g, h, ()) m2 => State.mk a b c d e f g h = roundsRange sched 0 64 init
        ∧ ∃ out2 work2 : List Word, out2.length = 8 ∧ work2.length = 16 ∧ sha256BufMem out state
          block work out2 init.toWords raw work2 R m2)
      (fun rem2 (a, b, c, d, e, f, g, h, batch2, ()) mB => ∃ bn : Nat, 2 ≤ bn ∧ bn < 8 ∧ rem2
        = 8 - bn ∧ batch2 = BitVec.ofNat 32 bn ∧ State.mk a b c d e f g h = roundsRange sched 0
          (8 * bn) init ∧ ∃ outB workB : List Word, outB.length = 8 ∧ WorkRingInv sched (8 * bn)
          workB ∧ sha256BufMem out state block work outB init.toWords raw workB R mB) ?_ ?_ ?_
    · rintro _ ⟨a2, b2, c2, d2, e2, f2, g2, h2, ⟨⟩⟩ m2 ⟨hst2, out2, work2, hout2, hwork2, hm2⟩
      dsimp only [Blocks.get_here]; let st2 := roundsRange sched 0 64 init
      rcases state_mk_eq (st := st2) hst2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hmFin : (array (t := i32) out out2 ⋆ array (t := i32) state init.toWords ⋆
          (array (t := i32) block raw ⋆ array (t := i32) work work2 ⋆ R)) m2 := by
        unfold sha256BufMem at hm2; exact sep_ac hm2
      refine finishStateK_wp (init := init) (res := st2) hout2 hmFin fun m3 hm3 => ?_
      dsimp only [wp, vals, Arg.val]
      have hcmp : st2.add init = compressBytes init blk := by
        simpa only [st2, compressBytes] using (compress_eq_roundsRange init hschedLen).symm
      have hmBuf3 : sha256BufMem out state block work (compressBytes init blk).toWords
          init.toWords raw work2 R m3 := by rw [← hcmp]; unfold sha256BufMem; exact sep_ac hm3
      obtain ⟨work', hwlen', hmBytes3⟩ := sha256_bufMem_to_bytes hblk hwork2 hmBuf3
      exact hQ work' m3 hwlen' hmBytes3
    · rintro B2 L2 rem2 ⟨a2, b2, c2, d2, e2, f2, g2, h2, batch2, ⟨⟩⟩ mB hB2 hL2
        ⟨bn, hbn2, hbn8, hrem2, rfl, hstB, outB, workB, houtB, hworkB, hmB⟩
      dsimp only [Blocks.get_here]; refine stepLoadK8_wp bn hbn8 houtB hmB fun mK hmK => ?_
      let outK := sha256KBatchWords bn; refine stepShl3_wp (BitVec.ofNat 32 bn) ?_
      refine wp_loop_break_group (brkTs := i32x8) (lpTs := i32x9)
        (fun (a, b, c, d, e, f, g, h, ()) mIn => State.mk a b c d e f g h = roundsRange sched 0
          (8 * bn + 8) init ∧ ∃ workIn : List Word, WorkRingInv sched (8 * bn + 8) workIn ∧
          sha256BufMem out state block work outK init.toWords raw workIn R mIn)
        (fun remJ (a, b, c, d, e, f, g, h, jv, ()) mJ => ∃ jn : Nat, jn < 8 ∧ remJ = 8 - jn ∧ jv
          = BitVec.ofNat 32 jn ∧ State.mk a b c d e f g h = roundsRange sched 0 (8 * bn + jn) init
          ∧ ∃ workJ : List Word, WorkRingInv sched (8 * bn + jn) workJ ∧
            sha256BufMem out state block work outK init.toWords raw workJ R mJ) ?_ ?_ ?_
      · -- After `@in2`
        rintro _ ⟨na, nb, nc, nd, ne, nf, ng, nh, ⟨⟩⟩ mIn ⟨hstIn, workIn, hworkIn, hmIn⟩
        sha_wp; rw [add_u32_1 bn (by omega), bv32_ult_8 (bn + 1) (by omega)]
        refine ⟨fun hlt => ?_, fun hge => ?_⟩
        · have hb1 : bn + 1 < 8 := of_decide_eq_true hlt
          have hmul : 8 * (bn + 1) = 8 * bn + 8 := by omega
          exact hL2 (8 - (bn + 1)) (na, nb, nc, nd, ne, nf, ng, nh, BitVec.ofNat 32 (bn + 1), ())
            mIn (by omega) ⟨bn + 1, by omega, hb1, rfl, rfl, hmul ▸ hstIn, outK, workIn,
              sha256KBatchWords_length bn, hmul ▸ hworkIn, hmIn⟩
        · have hbn7 : bn = 7 := by have := of_decide_eq_false hge; omega
          exact hB2 (na, nb, nc, nd, ne, nf, ng, nh, ()) mIn
            ⟨by rw [hbn7] at hstIn; exact hstIn, outK, workIn,
              sha256KBatchWords_length bn, hworkIn.1, hmIn⟩
      · -- Body of `@in2` (`jn < 8`)
        rintro BI2 LI2 remJ ⟨ca, cb, cc, cd, ce, cf, cg, ch, jv, ⟨⟩⟩ mJ hBI2 hLI2
          ⟨jn, hjn8, hremJ, rfl, hstJ, workJ, hworkJ, hmJ⟩
        dsimp only [Blocks.get_here]; let t := 8 * bn + jn; have ht16 : 16 ≤ t := (by omega); sha_wp
        simp only [show (2 : BitVec 64).toNat % 64 = 2 from rfl,
          show (3 : BitVec 32).toNat % 32 = 3 from rfl]
        rw [zext32_shl2_nat jn (by omega), shl3_add_u32_nat bn jn hbn8 hjn8,
          and15_u32 (8 * bn + jn) (by omega), zext32_shl2_nat ((8 * bn + jn) % 16) (by omega),
          show (9 : Word) = BitVec.ofNat 32 9 from rfl, add_u32_c 9 _ (by decide) (by omega),
          and15_u32 ((8 * bn + jn) + 9) (by omega),
          zext32_shl2_nat (((8 * bn + jn) + 9) % 16) (by omega), add_u32_1 (8 * bn + jn) (by omega),
          and15_u32 ((8 * bn + jn) + 1) (by omega),
          zext32_shl2_nat (((8 * bn + jn) + 1) % 16) (by omega),
          show (14 : Word) = BitVec.ofNat 32 14 from rfl, add_u32_c 14 _ (by decide) (by omega),
          and15_u32 ((8 * bn + jn) + 14) (by omega),
          zext32_shl2_nat (((8 * bn + jn) + 14) % 16) (by omega)]
        have hkLt : jn < outK.length := by rw [sha256KBatchWords_length]; exact hjn8
        have hwkMod : ∀ x, x % 16 < workJ.length :=
          fun x => by rw [hworkJ.1]; exact Nat.mod_lt x (by decide)
        refine ⟨hz32, outK[jn]'hkLt,
          loadVal_array (t := i32) (i := jn) hb32 hkLt (sbm_out hmJ), hz32,
          workJ[t % 16]'(hwkMod t),
          loadVal_array (t := i32) (i := t % 16) hb32 (hwkMod t) (sbm_wrk hmJ), hz32,
          workJ[(t + 9) % 16]'(hwkMod (t + 9)),
          loadVal_array (t := i32) (i := (t + 9) % 16) hb32 (hwkMod (t + 9)) (sbm_wrk hmJ), hz32,
          workJ[(t + 1) % 16]'(hwkMod (t + 1)),
          loadVal_array (t := i32) (i := (t + 1) % 16) hb32 (hwkMod (t + 1)) (sbm_wrk hmJ), hz32,
          workJ[(t + 14) % 16]'(hwkMod (t + 14)),
          loadVal_array (t := i32) (i := (t + 14) % 16) hb32 (hwkMod (t + 14)) (sbm_wrk hmJ), ?_⟩
        have hkEq : outK[jn]'hkLt = Crypto.Sha256.K t := by
          dsimp only [outK]; exact sha256KBatchWords_getElem bn jn hjn8
        rw [hkEq, sha256_in2_msgWord ht16 hworkJ (hwkMod t) (hwkMod (t + 9)) (hwkMod (t + 1))
          (hwkMod (t + 14))]
        obtain ⟨hokW, hmJ'⟩ := store_array (t := i32) (i := t % 16) (msgWord sched t) hb32
          (hwkMod t) (sbm_wrk hmJ)
        refine ⟨hokW, ?_⟩; let stJ := roundsRange sched 0 t init
        rcases state_mk_eq (st := stJ) hstJ with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine roundDynK_wp stJ (Crypto.Sha256.K t) (msgWord sched t) _ ?_
        sha_wp; rw [add_u32_1 jn (by omega), bv32_ult_8 (jn + 1) (by omega)]
        have hstNext := roundsRange_step sched init t
        have hmBuf' : sha256BufMem out state block work outK init.toWords raw
            (workJ.set (t % 16) (msgWord sched t)) R
            (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * (t % 16))) (msgWord sched t)) := by
          unfold sha256BufMem; exact sep_ac hmJ'
        refine ⟨fun hjlt => ?_, fun hjge => ?_⟩
        · have hj1 : jn + 1 < 8 := of_decide_eq_true hjlt
          have hadd : t + 1 = 8 * bn + (jn + 1) := by dsimp only [t]; omega
          exact hLI2 (8 - (jn + 1)) _
            (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * (t % 16))) (msgWord sched t)) (by omega)
            ⟨jn + 1, hj1, rfl, rfl, hadd ▸ hstNext,
              workJ.set (t % 16) (msgWord sched t), hadd ▸ workRingInv_step ht16 hworkJ, hmBuf'⟩
        · have hjEq : jn + 1 = 8 := by have := of_decide_eq_false hjge; omega
          have ht8 : t + 1 = 8 * bn + 8 := by dsimp only [t]; omega
          exact hBI2 _ (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * (t % 16))) (msgWord sched t))
            ⟨ht8 ▸ hstNext, workJ.set (t % 16) (msgWord sched t),
              ht8 ▸ workRingInv_step ht16 hworkJ, hmBuf'⟩
      · intro _ LI2 _ hLI2; exact hLI2 8 _ mK ⟨0, Nat.zero_lt_succ 7, rfl, rfl,
          by rw [Nat.add_zero]; exact hstB, workB, by rw [Nat.add_zero]; exact hworkB, hmK⟩
    · intro _ L2 _ hL2; exact hL2 6 _ m1 ⟨2, Nat.le_refl 2, by decide, rfl, rfl, hst1,
        out1, work1, hout1, workPrefix_to_ring hwork1, hm1⟩
  · -- Body of `@b1` (`bn < 2`)
    rintro B1 L1 rem1 ⟨a1, b1, c1, d1, e1, f1, g1, h1, batch1, ⟨⟩⟩ mB hB1 hL1
      ⟨bn, hbn2, hrem1, rfl, hstB, outB, workB, houtB, hworkB, hmB⟩
    dsimp only [Blocks.get_here]; refine stepLoadK8_wp bn (by omega) houtB hmB fun mK hmK => ?_
    let outK := sha256KBatchWords bn; refine stepShl3_wp (BitVec.ofNat 32 bn) ?_
    refine wp_loop_break_group (brkTs := i32x8) (lpTs := i32x9)
      (fun (a, b, c, d, e, f, g, h, ()) mIn =>
        State.mk a b c d e f g h = roundsRange sched 0 (8 * bn + 8) init ∧
        ∃ workIn : List Word, WorkPrefixInv sched (8 * bn + 8) workIn ∧ sha256BufMem out state block
          work outK init.toWords raw workIn R mIn)
      (fun remJ (a, b, c, d, e, f, g, h, jv, ()) mJ =>
        ∃ jn : Nat, jn < 8 ∧ remJ = 8 - jn ∧ jv = BitVec.ofNat 32 jn ∧ State.mk a b c d e f g h
          = roundsRange sched 0 (8 * bn + jn) init ∧
          ∃ workJ : List Word, WorkPrefixInv sched (8 * bn + jn) workJ ∧ sha256BufMem out state
            block work outK init.toWords raw workJ R mJ) ?_ ?_ ?_
    · -- After `@in1`
      rintro _ ⟨na, nb, nc, nd, ne, nf, ng, nh, ⟨⟩⟩ mIn ⟨hstIn, workIn, hworkIn, hmIn⟩
      sha_wp; rw [add_u32_1 bn (by omega), bv32_ult_2 (bn + 1) (by omega)]
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have hbn1 : bn + 1 < 2 := of_decide_eq_true hlt
        have hmul : 8 * (bn + 1) = 8 * bn + 8 := by omega
        exact hL1 (2 - (bn + 1)) (na, nb, nc, nd, ne, nf, ng, nh, BitVec.ofNat 32 (bn + 1), ())
          mIn (by omega) ⟨bn + 1, hbn1, rfl, rfl, hmul ▸ hstIn, outK, workIn,
            sha256KBatchWords_length bn, hmul ▸ hworkIn, hmIn⟩
      · have hbn1 : bn = 1 := by have := of_decide_eq_false hge; omega
        exact hB1 (na, nb, nc, nd, ne, nf, ng, nh, ()) mIn
          ⟨by rw [hbn1] at hstIn; exact hstIn, outK, workIn,
            sha256KBatchWords_length bn, by rw [hbn1] at hworkIn; exact hworkIn, hmIn⟩
    · -- Body of `@in1` (`jn < 8`)
      rintro BI1 LI1 remJ ⟨ca, cb, cc, cd, ce, cf, cg, ch, jv, ⟨⟩⟩ mJ hBI1 hLI1
        ⟨jn, hjn8, hremJ, rfl, hstJ, workJ, hworkJ, hmJ⟩
      dsimp only [Blocks.get_here]; let t := 8 * bn + jn; have ht16 : t < 16 := (by omega); sha_wp
      simp only [show (2 : BitVec 64).toNat % 64 = 2 from rfl,
        show (3 : BitVec 32).toNat % 32 = 3 from rfl]
      rw [zext32_shl2_nat jn (by omega), shl3_add_u32_nat bn jn (by omega) hjn8,
        zext32_shl2_nat (8 * bn + jn) (by omega)]
      have hkLt : jn < outK.length := by rw [sha256KBatchWords_length]; exact hjn8
      refine ⟨hz32, outK[jn]'hkLt, loadVal_array (t := i32) (i := jn) hb32 hkLt (sbm_out hmJ), hz32,
        raw[t]'(by rw [hraw]; exact ht16),
        loadVal_array (t := i32) (i := t) hb32 (by rw [hraw]; exact ht16) (sbm_blk hmJ), ?_⟩
      have hkEq : outK[jn]'hkLt = Crypto.Sha256.K t := by
        dsimp only [outK]; exact sha256KBatchWords_getElem bn jn hjn8
      have hwMsg : bswapBits (raw[t]'(by rw [hraw]; exact ht16)) = msgWord sched t := by
        rw [hschedEq]; exact msgWord_lt16_eq raw t ht16 hraw
      rw [hkEq, hwMsg]
      obtain ⟨hokW, hmJ'⟩ := store_array (t := i32) (i := t) (msgWord sched t) hb32
        (by rw [hworkJ.1]; exact ht16) (sbm_wrk hmJ)
      refine ⟨hokW, ?_⟩; let stJ := roundsRange sched 0 t init
      rcases state_mk_eq (st := stJ) hstJ with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine roundDynK_wp stJ (Crypto.Sha256.K t) (msgWord sched t) _ ?_
      sha_wp; rw [add_u32_1 jn (by omega), bv32_ult_8 (jn + 1) (by omega)]
      have hstNext := roundsRange_step sched init t
      have hmBuf' : sha256BufMem out state block work outK init.toWords raw
          (workJ.set t (msgWord sched t)) R
          (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * t)) (msgWord sched t)) := by
        unfold sha256BufMem; exact sep_ac hmJ'
      refine ⟨fun hjlt => ?_, fun hjge => ?_⟩
      · have hj1 : jn + 1 < 8 := of_decide_eq_true hjlt
        have hadd : t + 1 = 8 * bn + (jn + 1) := by dsimp only [t]; omega
        exact hLI1 (8 - (jn + 1)) _
          (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * t)) (msgWord sched t)) (by omega)
          ⟨jn + 1, hj1, rfl, rfl, hadd ▸ hstNext,
            workJ.set t (msgWord sched t), hadd ▸ workPrefixInv_set ht16 hworkJ, hmBuf'⟩
      · have hjEq : jn + 1 = 8 := by have := of_decide_eq_false hjge; omega
        have ht8 : t + 1 = 8 * bn + 8 := by dsimp only [t]; omega
        exact hBI1 _ (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * t)) (msgWord sched t))
          ⟨ht8 ▸ hstNext, workJ.set t (msgWord sched t),
            ht8 ▸ workPrefixInv_set ht16 hworkJ, hmBuf'⟩
    · intro _ LI1 _ hLI1; exact hLI1 8 _ mK ⟨0, Nat.zero_lt_succ 7, rfl, rfl,
        by rw [Nat.add_zero]; exact hstB, workB, by rw [Nat.add_zero]; exact hworkB, hmK⟩
  · intro _ L1 _ hL1; refine hL1 2 _ m ⟨0, Nat.zero_lt_succ 1, rfl, rfl, rfl,
      leBytesToWords out0, leBytesToWords work0, leBytesToWords_length hout0,
      ⟨leBytesToWords_length hwork0, fun i hi => absurd hi (by omega)⟩, hmBuf⟩
/-- CT-free functional `ModuleOk` over unmodified `Crypto.Sha256.Program.sha256Mod`. -/
public theorem sha256Mod_ok : ModuleOk sha256Env sha256Mod := by
  refine Module.moduleOk_of_checkAcyclic (by decide) ?_ ?_
  · intro fn hfn; simp only [sha256Mod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl
    { unfold Fn.Wf sha256LoadK8Fn; t_wf_reify }; unfold Fn.Wf sha256CompressFn; t_wf_reify
  · intro fn hfn xs m Q X hcall
    simp only [sha256Mod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl
    { exact sha256LoadK8_correct xs m Q X hcall }; exact sha256Compress_correct xs m Q X hcall
end LeanQbe.T.Examples.HareCrypto.Sha256Bridge
