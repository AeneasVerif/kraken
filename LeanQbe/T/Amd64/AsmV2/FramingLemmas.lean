module

public import LeanQbe.T.Amd64.AsmV2.Codec
public import LeanQbe.T.Amd64.AsmV2.XedSpec

/-!
# Constructive Byte-Framing & Bitfield Lemmas (`FramingLemmas`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves the 4 shared symbolic framing layers:
1. `List UInt8` ↔ `ByteArray` byte/LE-integer readback (`readByteAt?`, `readUIntLE?`, `takeBits`).
2. `byteBitsMSB` inversion for ModR/M (`2+3+3`), SIB (`2+3+3`), and SRM (`5+3`) bitfields.
3. `evalSpinePrefix_encodeSpine` for legacy prefixes (`0x66`/`0xF3`/`REX`) and `VEX3` (`0xC4`).
4. `evalModrmTail_encodeRm` and `evalXedMem` readback for all `MemAddr`/`Rm` addressing modes.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken.X64

/-! ## 1. `ByteArray.mk xs.toArray` Readback & `List UInt8` Indexing -/

@[scoped grind =]
theorem readByteAt?_mk (xs : List UInt8) (off : Nat) :
    readByteAt? (ByteArray.mk xs.toArray) off = xs[off]? := by
  unfold readByteAt?
  simp only [ByteArray.size, List.size_toArray]
  split
  · next hlt =>
    have heq : (ByteArray.mk xs.toArray).get off (by simp [ByteArray.size, hlt]) = xs[off] := rfl
    rw [heq, List.getElem?_eq_getElem hlt]
  · next hge =>
    exact (List.getElem?_eq_none (Nat.le_of_not_lt hge)).symm

@[scoped grind =]
theorem getElem?_append_right_exact {α : Type} (xs ys : List α) (k : Nat) :
    (xs ++ ys)[xs.length + k]? = ys[k]? := by
  rw [List.getElem?_append_right (Nat.le_add_right xs.length k)]
  simp [Nat.add_sub_cancel_left]

@[scoped grind =]
theorem readByteAt?_append_at (pre body : List UInt8) (k : Nat) :
    readByteAt? (ByteArray.mk (pre ++ body).toArray) (pre.length + k) = body[k]? := by
  rw [readByteAt?_mk, getElem?_append_right_exact]

@[scoped grind =]
theorem readByteAt?_append_0 (pre body : List UInt8) :
    readByteAt? (ByteArray.mk (pre ++ body).toArray) pre.length = body[0]? := by
  simpa using readByteAt?_append_at pre body 0

@[scoped grind =]
theorem readByteAt?_cons_0 (b : UInt8) (tail : List UInt8) :
    readByteAt? (ByteArray.mk (b :: tail).toArray) 0 = some b := by
  rw [readByteAt?_mk]; rfl

@[scoped grind =]
theorem toNat_ofNat_lt_256 {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp only [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

@[scoped grind =]
theorem toNat_ofNat_and_255 (n : Nat) : (UInt8.ofNat (n &&& 0xff)).toNat = n % 256 := by
  have h1 : n &&& 0xff = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8
  rw [h1, toNat_ofNat_lt_256 (Nat.mod_lt n (by omega))]

theorem readUIntLE?_1 (pre : List UInt8) (b : UInt8) (tail : List UInt8) :
    readUIntLE? (ByteArray.mk (pre ++ b :: tail).toArray) pre.length 1 = some b.toNat := by
  unfold readUIntLE?
  rw [readByteAt?_append_0 pre (b :: tail)]
  rfl

private theorem pow2_8_eq : (2 : Nat) ^ 8 = 256 := rfl
private theorem pow2_16_eq : (2 : Nat) ^ 16 = 65536 := rfl
private theorem pow2_24_eq : (2 : Nat) ^ 24 = 16777216 := rfl
private theorem pow2_32_eq : (2 : Nat) ^ 32 = 4294967296 := rfl

theorem readUIntLE?_2 (pre : List UInt8) (v : BitVec 16) (tail : List UInt8) :
    readUIntLE? (ByteArray.mk (pre ++ u16LE v ++ tail).toArray) pre.length 2 = some v.toNat := by
  have h0 : readByteAt? (ByteArray.mk (pre ++ u16LE v ++ tail).toArray) pre.length =
      some (UInt8.ofNat (v.toNat &&& 0xff)) := by
    rw [List.append_assoc, readByteAt?_append_0]; rfl
  have h1 : readByteAt? (ByteArray.mk (pre ++ u16LE v ++ tail).toArray) (pre.length + 1) =
      some (UInt8.ofNat ((v.toNat >>> 8) &&& 0xff)) := by
    rw [List.append_assoc, readByteAt?_append_at]; rfl
  simp only [readUIntLE?, h0, h1, Option.some.injEq]
  have hlt : v.toNat < 65536 := v.isLt
  rw [toNat_ofNat_and_255, toNat_ofNat_and_255, Nat.shiftRight_eq_div_pow, pow2_8_eq]
  omega

theorem readUIntLE?_4 (pre : List UInt8) (v : BitVec 32) (tail : List UInt8) :
    readUIntLE? (ByteArray.mk (pre ++ u32LE v ++ tail).toArray) pre.length 4 = some v.toNat := by
  have hb : ∀ k, k < 4 →
      readByteAt? (ByteArray.mk (pre ++ u32LE v ++ tail).toArray) (pre.length + k) =
        (u32LE v)[k]? := by
    intro k hk
    rw [List.append_assoc, readByteAt?_append_at,
      List.getElem?_append_left (by simp [u32LE]; omega)]
  have h0 : readByteAt? (ByteArray.mk (pre ++ u32LE v ++ tail).toArray) pre.length =
      some (UInt8.ofNat (v.toNat &&& 0xff)) := by simpa [u32LE] using hb 0 (by omega)
  have h1 : readByteAt? (ByteArray.mk (pre ++ u32LE v ++ tail).toArray) (pre.length + 1) =
      some (UInt8.ofNat ((v.toNat >>> 8) &&& 0xff)) := by simpa [u32LE] using hb 1 (by omega)
  have h2 : readByteAt? (ByteArray.mk (pre ++ u32LE v ++ tail).toArray) (pre.length + 2) =
      some (UInt8.ofNat ((v.toNat >>> 16) &&& 0xff)) := by simpa [u32LE] using hb 2 (by omega)
  have h3 : readByteAt? (ByteArray.mk (pre ++ u32LE v ++ tail).toArray) (pre.length + 3) =
      some (UInt8.ofNat ((v.toNat >>> 24) &&& 0xff)) := by simpa [u32LE] using hb 3 (by omega)
  simp only [readUIntLE?, h0, h1, h2, h3, Option.some.injEq]
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  simp only [toNat_ofNat_and_255, Nat.shiftRight_eq_div_pow, pow2_8_eq, pow2_16_eq, pow2_24_eq]
  rw [pow2_32_eq] at hlt
  omega

private theorem readUIntLE?_add (bytes : ByteArray) (off a b : Nat) {va vb : Nat}
    (ha : readUIntLE? bytes off a = some va)
    (hb : readUIntLE? bytes (off + a) b = some vb) :
    readUIntLE? bytes off (a + b) = some (va + vb * 2 ^ (8 * a)) := by
  induction a generalizing off va with
  | zero =>
    simp [readUIntLE?] at ha
    subst ha
    simpa [Nat.zero_add] using hb
  | succ a ih =>
    rw [Nat.succ_add]
    unfold readUIntLE? at ha ⊢
    cases h0 : readByteAt? bytes off with
    | none => rw [h0] at ha; cases ha
    | some hd =>
      rw [h0] at ha
      cases h1 : readUIntLE? bytes (off + 1) a with
      | none => rw [h1] at ha; cases ha
      | some hi =>
        rw [h1] at ha
        simp only [Option.some.injEq] at ha
        have hb' : readUIntLE? bytes ((off + 1) + a) b = some vb := by
          simpa [Nat.add_assoc, Nat.add_comm 1 a] using hb
        have hrec := ih (off + 1) h1 hb'
        rw [hrec]
        simp only [Option.some.injEq]
        have hpow : 2 ^ (8 * (a + 1)) = 2 ^ (8 * a) * 256 := by
          rw [Nat.mul_add, Nat.pow_add]
        rw [← ha, hpow, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem readUIntLE?_8 (pre : List UInt8) (v : BitVec 64) (tail : List UInt8) :
    readUIntLE? (ByteArray.mk (pre ++ u64LE v ++ tail).toArray) pre.length 8 = some v.toNat := by
  let lo : BitVec 32 := BitVec.ofNat 32 (v.toNat &&& 0xffffffff)
  let hi : BitVec 32 := BitVec.ofNat 32 (v.toNat >>> 32)
  have hu64 : u64LE v = u32LE lo ++ u32LE hi := rfl
  rw [hu64]
  have hloBytes : pre ++ (u32LE lo ++ u32LE hi) ++ tail =
      pre ++ u32LE lo ++ (u32LE hi ++ tail) := by simp [List.append_assoc]
  have hhiBytes : pre ++ (u32LE lo ++ u32LE hi) ++ tail =
      (pre ++ u32LE lo) ++ u32LE hi ++ tail := by simp [List.append_assoc]
  have h4lo : readUIntLE? (ByteArray.mk (pre ++ (u32LE lo ++ u32LE hi) ++ tail).toArray)
      pre.length 4 = some lo.toNat := by
    rw [hloBytes]; exact readUIntLE?_4 pre lo (u32LE hi ++ tail)
  have h4hi : readUIntLE? (ByteArray.mk (pre ++ (u32LE lo ++ u32LE hi) ++ tail).toArray)
      (pre.length + 4) 4 = some hi.toNat := by
    rw [hhiBytes]
    have hl : (pre ++ u32LE lo).length = pre.length + 4 := by simp [u32LE]
    have h4 := readUIntLE?_4 (pre ++ u32LE lo) hi tail
    rwa [hl] at h4
  have h8 := readUIntLE?_add (ByteArray.mk (pre ++ (u32LE lo ++ u32LE hi) ++ tail).toArray)
    pre.length 4 4 h4lo h4hi
  change readUIntLE? _ pre.length 8 = some (lo.toNat + hi.toNat * 2 ^ 32) at h8
  rw [h8]
  congr 1
  simp only [lo, hi, BitVec.toNat_ofNat]
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, pow2_32_eq]
  have h64 : (2 : Nat) ^ 64 = 4294967296 * 4294967296 := rfl
  have hlt : v.toNat < 4294967296 * 4294967296 := h64 ▸ v.isLt
  omega

/-! ## 2. `byteBitsMSB` & Bitfield Matching Lemmas -/

@[expose] def bits3 (n : Nat) : List Bool :=
  [(n / 4) % 2 == 1, (n / 2) % 2 == 1, n % 2 == 1]

@[expose] def bits2 (n : Nat) : List Bool :=
  [(n / 2) % 2 == 1, n % 2 == 1]

@[expose] def bits5 (n : Nat) : List Bool :=
  [(n / 16) % 2 == 1, (n / 8) % 2 == 1, (n / 4) % 2 == 1, (n / 2) % 2 == 1, n % 2 == 1]

theorem byteBitsMSB_ofNat_2_3_3 {a b c : Nat} (ha : a < 4) (hb : b < 8) (hc : c < 8) :
    byteBitsMSB (UInt8.ofNat (a * 64 + b * 8 + c)) = bits2 a ++ bits3 b ++ bits3 c := by
  unfold byteBitsMSB bits2 bits3
  have hlt : a * 64 + b * 8 + c < 256 := by omega
  rw [toNat_ofNat_lt_256 hlt]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply congrArg (· == 1); omega)

theorem byteBitsMSB_ofNat_5_3 {hi lo : Nat} (hhi : hi < 32) (hlo : lo < 8) :
    byteBitsMSB (UInt8.ofNat (hi * 8 + lo)) = bits5 hi ++ bits3 lo := by
  unfold byteBitsMSB bits5 bits3
  have hlt : hi * 8 + lo < 256 := by omega
  rw [toNat_ofNat_lt_256 hlt]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply congrArg (· == 1); omega)

private theorem matchBitVals_go_map_bit (acc : Nat) :
    ∀ bs : List Bool,
      matchBitVals.go acc (bs.map fun bit => if bit then XedBitVal.b1 else .b0) bs =
        some (bs.foldl (fun a b => a * 2 + if b then 1 else 0) acc)
  | [] => rfl
  | true :: rest => by
    simp only [List.map_cons, ↓reduceIte, matchBitVals.go, List.foldl_cons]
    exact matchBitVals_go_map_bit (acc * 2 + 1) rest
  | false :: rest => by
    simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, matchBitVals.go, List.foldl_cons]
    exact matchBitVals_go_map_bit (acc * 2) rest

private theorem bits4_fold (m : Nat) (hm : m < 16) (acc : Nat) :
    ([ (m / 8) % 2 == 1, (m / 4) % 2 == 1, (m / 2) % 2 == 1, m % 2 == 1 ].foldl
      (fun a b => a * 2 + if b then 1 else 0) acc) = acc * 16 + m := by
  match m, hm with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp; omega
  | _ + 16, hm => omega

theorem matchBitVals_bytePatBits (b : UInt8) :
    matchBitVals (bytePatBits b) (byteBitsMSB b) = some b.toNat := by
  unfold matchBitVals bytePatBits byteBitsMSB
  rw [matchBitVals_go_map_bit]
  congr 1
  have hlt : b.toNat < 256 := b.toNat_lt
  generalize b.toNat = n at hlt
  have h1 : (n / 128) % 2 = (n / 16) / 8 % 2 := by omega
  have h2 : (n / 64) % 2 = (n / 16) / 4 % 2 := by omega
  have h3 : (n / 32) % 2 = (n / 16) / 2 % 2 := by omega
  have h4 : (n / 16) % 2 = (n / 16) % 2 := rfl
  have h5 : (n / 8) % 2 = (n % 16) / 8 % 2 := by omega
  have h6 : (n / 4) % 2 = (n % 16) / 4 % 2 := by omega
  have h7 : (n / 2) % 2 = (n % 16) / 2 % 2 := by omega
  have h8 : n % 2 = (n % 16) % 2 := by omega
  rw [h1, h2, h3, h5, h6, h7, h8]
  show List.foldl _ _ ([_, _, _, _] ++ [_, _, _, _]) = n
  rw [List.foldl_append]
  rw [bits4_fold (n / 16) (by omega) 0, bits4_fold (n % 16) (by omega) (0 * 16 + n / 16)]
  omega

theorem matchBitVals_wild2 {a : Nat} (ha : a < 4) :
    matchBitVals [.wild, .wild] (bits2 a) = some a := by
  match a, ha with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide

theorem matchBitVals_wild3 {b : Nat} (hb : b < 8) :
    matchBitVals [.wild, .wild, .wild] (bits3 b) = some b := by
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

theorem matchBitVals_bits2 {a : Nat} (ha : a < 4) :
    matchBitVals ((bits2 a).map fun bit => if bit then .b1 else .b0) (bits2 a) = some a := by
  match a, ha with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide

theorem matchBitVals_bits3 {b : Nat} (hb : b < 8) :
    matchBitVals ((bits3 b).map fun bit => if bit then .b1 else .b0) (bits3 b) = some b := by
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

theorem matchBitVals_bits5 {hi : Nat} (hhi : hi < 32) :
    matchBitVals ((bits5 hi).map fun bit => if bit then .b1 else .b0) (bits5 hi) = some hi := by
  rw [matchBitVals, matchBitVals_go_map_bit]
  congr 1
  unfold bits5
  have hd : ∀ m, m < 32 →
      ([ (m / 16) % 2 == 1, (m / 8) % 2 == 1, (m / 4) % 2 == 1, (m / 2) % 2 == 1, m % 2 == 1 ].foldl
        (fun a b => a * 2 + if b then 1 else 0) 0) = m := by
    decide
  exact hd hi hhi

private theorem takeBits_buf_exact (bytes : ByteArray) (off : Nat) :
    ∀ bs : List Bool, takeBits bytes off bs bs.length = some (bs, off, [])
  | [] => rfl
  | b :: rest => by
    simp only [List.length_cons, takeBits]
    rw [takeBits_buf_exact bytes off rest]

theorem takeBits_8 (pre : List UInt8) (b : UInt8) (tail : List UInt8) :
    takeBits (ByteArray.mk (pre ++ b :: tail).toArray) pre.length [] 8 =
      some (byteBitsMSB b, pre.length + 1, []) := by
  have hb := readByteAt?_append_0 pre (b :: tail)
  simp only [List.getElem?_cons_zero] at hb
  unfold takeBits
  rw [hb]
  simp only [byteBitsMSB]
  have h7 := takeBits_buf_exact (ByteArray.mk (pre ++ b :: tail).toArray) (pre.length + 1)
    [ (b.toNat / 64) % 2 == 1, (b.toNat / 32) % 2 == 1, (b.toNat / 16) % 2 == 1
    , (b.toNat / 8) % 2 == 1, (b.toNat / 4) % 2 == 1, (b.toNat / 2) % 2 == 1, b.toNat % 2 == 1 ]
  simp only [List.length_cons, List.length_nil] at h7
  rw [h7]

theorem takeBits_buf_2 (bytes : ByteArray) (off : Nat) (b0 b1 : Bool) (rest : List Bool) :
    takeBits bytes off (b0 :: b1 :: rest) 2 = some ([b0, b1], off, rest) := rfl

theorem takeBits_buf_3 (bytes : ByteArray) (off : Nat) (b0 b1 b2 : Bool) (rest : List Bool) :
    takeBits bytes off (b0 :: b1 :: b2 :: rest) 3 = some ([b0, b1, b2], off, rest) := rfl

theorem takeBits_buf_5 (bytes : ByteArray) (off : Nat) (b0 b1 b2 b3 b4 : Bool)
    (rest : List Bool) :
    takeBits bytes off (b0 :: b1 :: b2 :: b3 :: b4 :: rest) 5 =
      some ([b0, b1, b2, b3, b4], off, rest) := rfl

/-! ## 3. `evalSpinePrefix_encodeSpine` (`<= std3`) -/

@[expose] def isOpcodeHeadByte (b : UInt8) : Bool :=
  (stepLegacyPrefix FieldEnv.empty b).isNone &&
  !(0x40 ≤ b && b ≤ 0x4F) &&
  (b != 0xC4) &&
  (b != 0xC5) &&
  (b != 0x62)

private theorem stepLegacyPrefix_none_iff (env : FieldEnv) (b : UInt8) :
    stepLegacyPrefix env b = none ↔ stepLegacyPrefix FieldEnv.empty b = none := by
  unfold stepLegacyPrefix
  dsimp only
  split <;> first | simp | (split <;> simp)

private theorem scanLegacyPrefixes_stop (pre : List UInt8) (b : UInt8) (tail : List UInt8)
    (env : FieldEnv) (fuel : Nat) (hf : 0 < fuel)
    (hnone : stepLegacyPrefix FieldEnv.empty b = none) :
    scanLegacyPrefixes (ByteArray.mk (pre ++ b :: tail).toArray) pre.length env fuel =
      (env, pre.length) := by
  cases fuel with
  | zero => contradiction
  | succ k =>
    unfold scanLegacyPrefixes
    rw [readByteAt?_append_0 pre (b :: tail)]
    simp only [List.getElem?_cons_zero]
    rw [(stepLegacyPrefix_none_iff env b).mpr hnone]

private theorem isOpcodeHead_parts {b0 : UInt8} (hop : isOpcodeHeadByte b0 = true) :
    stepLegacyPrefix FieldEnv.empty b0 = none ∧
    !(0x40 ≤ b0 && b0 ≤ 0x4F) = true ∧
    (b0 != 0xC4) = true ∧
    (b0 != 0xC5) = true ∧
    (b0 != 0x62) = true := by
  unfold isOpcodeHeadByte at hop
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hop
  exact ⟨hop.1.1.1.1, hop.1.1.1.2, hop.1.1.2, hop.1.2, hop.2⟩

private theorem resetRex_of_zero {env : FieldEnv} (h : env.get "REX" = 0) :
    resetRex env = env := by
  unfold resetRex; simp [h]

private theorem stepLegacyPrefix_66 {env : FieldEnv} (h : env.get "REX" = 0) :
    stepLegacyPrefix env 0x66 = some ((env.set "OSZ" 1).set "PREFIX66" 1) := by
  unfold stepLegacyPrefix; dsimp only; rw [resetRex_of_zero h]; rfl

private theorem stepLegacyPrefix_F3 {env : FieldEnv} (h : env.get "REX" = 0) :
    stepLegacyPrefix env 0xF3 = some (env.set "REP" 3) := by
  unfold stepLegacyPrefix; dsimp only; rw [resetRex_of_zero h]; rfl

private theorem rex_bounds_nat (w r x b : Bool) :
    (0x40 ≤ (mkRexByte w r x b).toNat && (mkRexByte w r x b).toNat ≤ 0x4F) = true := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide

private theorem rex_ne_legacy (w r x b : Bool) :
    let n := (mkRexByte w r x b).toNat
    n ≠ 0x66 ∧ n ≠ 0x67 ∧ n ≠ 0xF0 ∧ n ≠ 0xF2 ∧ n ≠ 0xF3 ∧
    n ≠ 0x2E ∧ n ≠ 0x3E ∧ n ≠ 0x26 ∧ n ≠ 0x36 ∧ n ≠ 0x64 ∧ n ≠ 0x65 := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide

private theorem rex_ne_C4 (w r x b : Bool) :
    (mkRexByte w r x b == 0xC4) = false := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide

private theorem rex_bits (w r x b : Bool) :
    ((mkRexByte w r x b).toNat / 8) % 2 = (if w then 1 else 0) ∧
    ((mkRexByte w r x b).toNat / 4) % 2 = (if r then 1 else 0) ∧
    ((mkRexByte w r x b).toNat / 2) % 2 = (if x then 1 else 0) ∧
    (mkRexByte w r x b).toNat % 2 = (if b then 1 else 0) := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide

private theorem stepLegacyPrefix_rex (env : FieldEnv) (w r x b : Bool) :
    stepLegacyPrefix env (mkRexByte w r x b) =
      some (((((env.set "REX" 1).set "REXW" (if w then 1 else 0)).set
        "REXR" (if r then 1 else 0)).set "REXX" (if x then 1 else 0)).set
        "REXB" (if b then 1 else 0)) := by
  have hne := rex_ne_legacy w r x b
  have hbnd := rex_bounds_nat w r x b
  have hbits := rex_bits w r x b
  unfold stepLegacyPrefix
  dsimp only
  split <;> try (exfalso; simp_all; done)
  simp only [hbnd, ↓reduceIte, hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2]

@[expose] def expectedLegacyEnv (h66 hF3 : Bool) (rex? : Option (Bool × Bool × Bool × Bool))
    (mp : Nat) : FieldEnv :=
  let env0 := ((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1
  let env1 := if h66 then (env0.set "OSZ" 1).set "PREFIX66" 1 else env0
  let envP := if hF3 then env1.set "REP" 3 else env1
  let envR := match rex? with
    | none => envP
    | some (w, r, x, b) =>
      ((((envP.set "REX" 1).set "REXW" (if w then 1 else 0)).set "REXR" (if r then 1 else 0)).set
        "REXX" (if x then 1 else 0)).set "REXB" (if b then 1 else 0)
  setLong64Sizes ((envR.set "VEXVALID" 0).set "MAP" mp)

theorem evalSpinePrefix_legacy (h66 hF3 : Bool) (rex? : Option (Bool × Bool × Bool × Bool))
    (b0 : UInt8) (brest : List UInt8) (hop : isOpcodeHeadByte b0 = true)
    {mp : Nat}
    (hmp : peekLegacyMap (ByteArray.mk (encodeSpine (.legacy h66 hF3 rex?) ++ b0 :: brest).toArray)
      (encodeSpine (.legacy h66 hF3 rex?)).length = some mp) :
    evalSpinePrefix (ByteArray.mk (encodeSpine (.legacy h66 hF3 rex?) ++ b0 :: brest).toArray) =
      some (.legacy, mp, expectedLegacyEnv h66 hF3 rex? mp,
        (encodeSpine (.legacy h66 hF3 rex?)).length) := by
  have ⟨hnone, _, hnec4, hnec5, hne62⟩ := isOpcodeHead_parts hop
  let env0 := ((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1
  have hr0 : env0.get "REX" = 0 := rfl
  have hr66 : ((env0.set "OSZ" 1).set "PREFIX66" 1).get "REX" = 0 := rfl
  have hscan :
      scanLegacyPrefixes (ByteArray.mk (encodeSpine (.legacy h66 hF3 rex?) ++ b0 :: brest).toArray)
        0 env0 14 =
        (let e1 := if h66 then (env0.set "OSZ" 1).set "PREFIX66" 1 else env0
         let e2 := if hF3 then e1.set "REP" 3 else e1
         let e3 := match rex? with
           | none => e2
           | some (w, r, x, b) =>
             ((((e2.set "REX" 1).set "REXW" (if w then 1 else 0)).set
               "REXR" (if r then 1 else 0)).set "REXX" (if x then 1 else 0)).set
               "REXB" (if b then 1 else 0)
         (e3, (encodeSpine (.legacy h66 hF3 rex?)).length)) := by
    cases h66 <;> cases hF3 <;> cases rex?
    · simpa [encodeSpine] using scanLegacyPrefixes_stop [] b0 brest env0 14 (by omega) hnone
    · next rx =>
      rcases rx with ⟨w, r, x, b⟩
      simp only [encodeSpine, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
      unfold scanLegacyPrefixes
      rw [readByteAt?_cons_0]; dsimp only; rw [stepLegacyPrefix_rex]; dsimp only
      simpa using scanLegacyPrefixes_stop [mkRexByte w r x b] b0 brest _ 13 (by omega) hnone
    · simp only [encodeSpine, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
      unfold scanLegacyPrefixes
      rw [readByteAt?_cons_0]; dsimp only; rw [stepLegacyPrefix_F3 hr0]; dsimp only
      simpa using scanLegacyPrefixes_stop [0xF3] b0 brest _ 13 (by omega) hnone
    · next rx =>
      rcases rx with ⟨w, r, x, b⟩
      simp only [encodeSpine, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
      unfold scanLegacyPrefixes
      rw [readByteAt?_cons_0]; dsimp only; rw [stepLegacyPrefix_F3 hr0]; dsimp only
      unfold scanLegacyPrefixes
      have hrb1 : readByteAt?
          (ByteArray.mk (0xF3 :: mkRexByte w r x b :: b0 :: brest).toArray) 1 =
          some (mkRexByte w r x b) := by rw [readByteAt?_mk]; rfl
      rw [hrb1]; dsimp only; rw [stepLegacyPrefix_rex]; dsimp only
      simpa using scanLegacyPrefixes_stop [0xF3, mkRexByte w r x b] b0 brest _ 12 (by omega) hnone
    · simp only [encodeSpine, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.cons_append]
      unfold scanLegacyPrefixes
      rw [readByteAt?_cons_0]; dsimp only; rw [stepLegacyPrefix_66 hr0]; dsimp only
      simpa using scanLegacyPrefixes_stop [0x66] b0 brest _ 13 (by omega) hnone
    · next rx =>
      rcases rx with ⟨w, r, x, b⟩
      simp only [encodeSpine, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append]
      unfold scanLegacyPrefixes
      rw [readByteAt?_cons_0]; dsimp only; rw [stepLegacyPrefix_66 hr0]; dsimp only
      unfold scanLegacyPrefixes
      have hrb1 : readByteAt?
          (ByteArray.mk (0x66 :: mkRexByte w r x b :: b0 :: brest).toArray) 1 =
          some (mkRexByte w r x b) := by rw [readByteAt?_mk]; rfl
      rw [hrb1]; dsimp only; rw [stepLegacyPrefix_rex]; dsimp only
      simpa using scanLegacyPrefixes_stop [0x66, mkRexByte w r x b] b0 brest _ 12 (by omega) hnone
    · simp only [encodeSpine, ↓reduceIte, List.append_nil, List.nil_append, List.cons_append]
      unfold scanLegacyPrefixes
      rw [readByteAt?_cons_0]; dsimp only; rw [stepLegacyPrefix_66 hr0]; dsimp only
      unfold scanLegacyPrefixes
      have hrb1 : readByteAt? (ByteArray.mk (0x66 :: 0xF3 :: b0 :: brest).toArray) 1 =
          some 0xF3 := by rw [readByteAt?_mk]; rfl
      rw [hrb1]; dsimp only; rw [stepLegacyPrefix_F3 hr66]; dsimp only
      simpa using scanLegacyPrefixes_stop [0x66, 0xF3] b0 brest _ 12 (by omega) hnone
    · next rx =>
      rcases rx with ⟨w, r, x, b⟩
      simp only [encodeSpine, ↓reduceIte, List.nil_append, List.cons_append]
      unfold scanLegacyPrefixes
      rw [readByteAt?_cons_0]; dsimp only; rw [stepLegacyPrefix_66 hr0]; dsimp only
      unfold scanLegacyPrefixes
      have hrb1 : readByteAt?
          (ByteArray.mk (0x66 :: 0xF3 :: mkRexByte w r x b :: b0 :: brest).toArray) 1 =
          some 0xF3 := by rw [readByteAt?_mk]; rfl
      rw [hrb1]; dsimp only; rw [stepLegacyPrefix_F3 hr66]; dsimp only
      unfold scanLegacyPrefixes
      have hrb2 : readByteAt?
          (ByteArray.mk (0x66 :: 0xF3 :: mkRexByte w r x b :: b0 :: brest).toArray) 2 =
          some (mkRexByte w r x b) := by rw [readByteAt?_mk]; rfl
      rw [hrb2]; dsimp only; rw [stepLegacyPrefix_rex]; dsimp only
      simpa using
        scanLegacyPrefixes_stop [0x66, 0xF3, mkRexByte w r x b] b0 brest _ 11 (by omega) hnone
  unfold evalSpinePrefix
  dsimp only [env0] at hscan
  dsimp only
  rw [hscan]
  dsimp only
  have hrb := readByteAt?_append_0 (encodeSpine (.legacy h66 hF3 rex?)) (b0 :: brest)
  simp only [List.getElem?_cons_zero] at hrb
  rw [hrb]
  have hneC4 : (b0 == 0xC4) = false := by simpa [bne_iff_ne] using hnec4
  have hneC5 : (b0 == 0xC5) = false := by simpa [bne_iff_ne] using hnec5
  have hne62' : (b0 == 0x62) = false := by simpa [bne_iff_ne] using hne62
  simp only [hneC4, hneC5, hne62', Bool.false_and, Bool.false_eq_true, ↓reduceIte, hmp]
  cases rex? <;> rfl

theorem evalSpinePrefix_vex3 (r x b : Bool) (mmmmm : BitVec 5) (w : Bool)
    (vvvv : BitVec 4) (pp : BitVec 2) (body : List UInt8) :
    let sp := Spine.vex3 r x b mmmmm w vvvv pp
    let env0 := ((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1
    let p1 := UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
      (if b then 0 else 1) * 32 + mmmmm.toNat)
    let p2 := UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 + pp.toNat)
    evalSpinePrefix (ByteArray.mk (encodeSpine sp ++ body).toArray) =
      some (.vex, p1.toNat % 32, decodeVex3 env0 p1 p2, 3) := by
  intro sp env0 p1 p2
  have henc : encodeSpine sp = [0xC4, p1, p2] := rfl
  have hscan : scanLegacyPrefixes (ByteArray.mk (encodeSpine sp ++ body).toArray) 0
      (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14 =
      ((((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1), 0) := by
    rw [henc]
    exact scanLegacyPrefixes_stop [] 0xC4 (p1 :: p2 :: body) _ 14 (by omega) (by decide)
  unfold evalSpinePrefix
  dsimp only
  rw [hscan]
  have hr0 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 0 = some 0xC4 := by
    rw [henc]; exact readByteAt?_cons_0 0xC4 (p1 :: p2 :: body)
  have hr1 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 1 = some p1 := by
    rw [henc]; simpa using readByteAt?_append_0 [0xC4] (p1 :: p2 :: body)
  have hr2 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 2 = some p2 := by
    rw [henc]; simpa using readByteAt?_append_0 [0xC4, p1] (p2 :: body)
  have hlr :
      (env0.get "PREFIX66" != 0 || env0.get "OSZ" != 0 ||
        env0.get "REP" != 0 || env0.get "LOCK" != 0 || env0.get "REX" != 0) = false := by
    decide
  rw [hr0]
  rw [hlr]; dsimp only
  rw [hr1, hr2]
  rfl

theorem evalSpinePrefix_vexAvx (r x b : Bool) (mmmmm : BitVec 5) (w : Bool)
    (vvvv : BitVec 4) (l : Bool) (pp : BitVec 2) (body : List UInt8) :
    let sp := Spine.vexAvx r x b mmmmm w vvvv l pp
    let env0 := ((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1
    let p1 := UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
      (if b then 0 else 1) * 32 + mmmmm.toNat)
    let p2 := UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 +
      (if l then 4 else 0) + pp.toNat)
    evalSpinePrefix (ByteArray.mk (encodeSpine sp ++ body).toArray) =
      some (.vex, mmmmm.toNat, decodeVex3 env0 p1 p2, (encodeSpine sp).length) := by
  intro sp env0 p1 p2
  have hlr :
      (env0.get "PREFIX66" != 0 || env0.get "OSZ" != 0 ||
        env0.get "REP" != 0 || env0.get "LOCK" != 0 || env0.get "REX" != 0) = false := by
    decide
  by_cases h2 : (!x && !b && !w && mmmmm == 1#5) = true
  · have hx : x = false := by cases x <;> simp at h2 ⊢
    have hb : b = false := by cases b <;> simp [hx] at h2 ⊢
    have hw : w = false := by cases w <;> simp [hx, hb] at h2 ⊢
    have hm : mmmmm = 1#5 := by simp [hx, hb, hw] at h2; exact h2
    subst hx; subst hb; subst hw; subst hm
    let b2 := UInt8.ofNat ((if r then 0 else 1) * 128 + (15 - vvvv.toNat) * 8 +
      (if l then 4 else 0) + pp.toNat)
    have henc : encodeSpine sp = [0xC5, b2] := rfl
    have hscan : scanLegacyPrefixes (ByteArray.mk (encodeSpine sp ++ body).toArray) 0 env0 14 =
        (env0, 0) := by
      rw [henc]
      exact scanLegacyPrefixes_stop [] 0xC5 (b2 :: body) _ 14 (by omega) (by decide)
    unfold evalSpinePrefix
    dsimp only
    rw [hscan]
    have hr0 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 0 = some 0xC5 := by
      rw [henc]; exact readByteAt?_cons_0 0xC5 (b2 :: body)
    have hr1 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 1 = some b2 := by
      rw [henc]; simpa using readByteAt?_append_0 [0xC5] (b2 :: body)
    have hdecEq : decodeVex2 env0 b2 = decodeVex3 env0 p1 p2 := by
      unfold decodeVex2; dsimp only
      have hv := vvvv.isLt; have hp := pp.isLt
      have hlt256 : (if r then 0 else 1) * 128 + (15 - vvvv.toNat) * 8 +
          (if l then 4 else 0) + pp.toNat < 256 := by
        cases r <;> cases l <;> simp <;> omega
      have hb2n : b2.toNat = (if r then 0 else 1) * 128 + (15 - vvvv.toNat) * 8 +
          (if l then 4 else 0) + pp.toNat := toNat_ofNat_lt_256 hlt256
      have hhi : b2.toNat / 128 % 2 * 128 + 97 =
          (if r then 0 else 1) * 128 + (if false then 0 else 1) * 64 +
            (if false then 0 else 1) * 32 + (1#5).toNat := by
        rw [hb2n]; cases r <;> cases l <;> simp <;> omega
      have hlo : b2.toNat % 128 =
          (if false then 128 else 0) + (15 - vvvv.toNat) * 8 +
            (if l then 4 else 0) + pp.toNat := by
        rw [hb2n]; cases r <;> cases l <;> simp <;> omega
      rw [hhi, hlo]
    have hc4 : ((0xC5 : UInt8) == 0xC4) = false := rfl
    have hc5 : ((0xC5 : UInt8) == 0xC5) = true := rfl
    rw [hr0]; dsimp only
    rw [hlr, hc4, hc5]
    simp only [Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rw [hr1]; dsimp only
    rw [henc, hdecEq]
    rfl
  · have h2f : (!x && !b && !w && mmmmm == 1#5) = false := Bool.eq_false_iff.mpr h2
    have henc : encodeSpine sp = [0xC4, p1, p2] := by
      dsimp only [sp, encodeSpine]; rw [h2f]; rfl
    have hscan : scanLegacyPrefixes (ByteArray.mk (encodeSpine sp ++ body).toArray) 0 env0 14 =
        (env0, 0) := by
      rw [henc]
      exact scanLegacyPrefixes_stop [] 0xC4 (p1 :: p2 :: body) _ 14 (by omega) (by decide)
    unfold evalSpinePrefix
    dsimp only
    rw [hscan]
    have hr0 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 0 = some 0xC4 := by
      rw [henc]; exact readByteAt?_cons_0 0xC4 (p1 :: p2 :: body)
    have hr1 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 1 = some p1 := by
      rw [henc]; simpa using readByteAt?_append_0 [0xC4] (p1 :: p2 :: body)
    have hr2 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 2 = some p2 := by
      rw [henc]; simpa using readByteAt?_append_0 [0xC4, p1] (p2 :: body)
    have hc4 : ((0xC4 : UInt8) == 0xC4) = true := rfl
    rw [hr0]; dsimp only
    rw [hlr, hc4]
    simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
    rw [hr1, hr2, henc]
    dsimp only
    have hm := mmmmm.isLt
    have hp1lt : (if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
        (if b then 0 else 1) * 32 + mmmmm.toNat < 256 := by
      cases r <;> cases x <;> cases b <;> simp <;> omega
    have hmap : p1.toNat % 32 = mmmmm.toNat := by
      rw [show p1.toNat = _ from toNat_ofNat_lt_256 hp1lt]
      cases r <;> cases x <;> cases b <;> simp <;> omega
    rw [hmap]
    rfl

theorem evalSpinePrefix_evex (r r4 x b : Bool) (map : BitVec 3) (w : Bool)
    (vvvv : BitVec 4) (v4 : Bool) (pp : BitVec 2)
    (z : Bool) (vl : BitVec 2) (bcrc : Bool) (aaa : BitVec 3) (hmap : map.toNat < 4)
    (body : List UInt8) :
    let sp := Spine.evex r r4 x b map w vvvv v4 pp z vl bcrc aaa
    let env0 := ((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1
    let p0 := UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
      (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + map.toNat)
    let p1 := UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 + 4 + pp.toNat)
    let p2 := UInt8.ofNat ((if z then 128 else 0) + vl.toNat * 32 +
      (if bcrc then 16 else 0) + (if v4 then 0 else 1) * 8 + aaa.toNat)
    evalSpinePrefix (ByteArray.mk (encodeSpine sp ++ body).toArray) =
      some (.evex, map.toNat, decodeEvex env0 p0 p1 p2, 4) := by
  intro sp env0 p0 p1 p2
  have henc : encodeSpine sp = [0x62, p0, p1, p2] := rfl
  have hscan : scanLegacyPrefixes (ByteArray.mk (encodeSpine sp ++ body).toArray) 0 env0 14 =
      (env0, 0) := by
    rw [henc]
    exact scanLegacyPrefixes_stop [] 0x62 (p0 :: p1 :: p2 :: body) _ 14 (by omega) (by decide)
  unfold evalSpinePrefix
  dsimp only
  rw [hscan]
  have hr0 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 0 = some 0x62 := by
    rw [henc]; exact readByteAt?_cons_0 0x62 (p0 :: p1 :: p2 :: body)
  have hr1 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 1 = some p0 := by
    rw [henc]; simpa using readByteAt?_append_0 [0x62] (p0 :: p1 :: p2 :: body)
  have hr2 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 2 = some p1 := by
    rw [henc]; simpa using readByteAt?_append_0 [0x62, p0] (p1 :: p2 :: body)
  have hr3 : readByteAt? (ByteArray.mk (encodeSpine sp ++ body).toArray) 3 = some p2 := by
    rw [henc]; simpa using readByteAt?_append_0 [0x62, p0, p1] (p2 :: body)
  have hlr :
      (env0.get "PREFIX66" != 0 || env0.get "OSZ" != 0 ||
        env0.get "REP" != 0 || env0.get "LOCK" != 0 || env0.get "REX" != 0) = false := by
    decide
  have hp0lt : (if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
      (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + map.toNat < 256 := by
    cases r <;> cases x <;> cases b <;> cases r4 <;> simp <;> omega
  have hp0nat : p0.toNat = (if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
      (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + map.toNat :=
    toNat_ofNat_lt_256 hp0lt
  have hzero : (p0.toNat / 4) % 4 = 0 := by
    rw [hp0nat]; cases r <;> cases x <;> cases b <;> cases r4 <;> simp <;> omega
  have hmp : p0.toNat % 8 = map.toNat := by
    rw [hp0nat]; cases r <;> cases x <;> cases b <;> cases r4 <;> simp <;> omega
  rw [hr0]; dsimp only
  rw [hlr]
  simp only [show ((0x62 : UInt8) == 0xC4) = false from rfl,
    show ((0x62 : UInt8) == 0xC5) = false from rfl,
    show ((0x62 : UInt8) == 0x62) = true from rfl,
    Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  rw [hr1, hr2, hr3]; dsimp only
  simp only [hzero, beq_self_eq_true, ↓reduceIte, hmp]

/-! ## 4. `FieldEnv` Readback, `evalModrmTail_encodeRm`, `evalXedMem` & Bounds -/

private theorem lookupAux_setAux_eq (k : String) (v : Nat) :
    ∀ es, FieldEnv.lookupAux k (FieldEnv.setAux k v es) = some v
  | [] => by simp [FieldEnv.setAux, FieldEnv.lookupAux]
  | (k', v') :: rest => by
    unfold FieldEnv.setAux
    by_cases h : k = k'
    · subst h; simp [FieldEnv.lookupAux]
    · have hb : (k == k') = false := beq_false_of_ne h
      simp [hb, FieldEnv.lookupAux, lookupAux_setAux_eq k v rest]

private theorem lookupAux_setAux_ne {k k' : String} (hne : k ≠ k') (v : Nat) :
    ∀ es, FieldEnv.lookupAux k (FieldEnv.setAux k' v es) = FieldEnv.lookupAux k es
  | [] => by simp [FieldEnv.setAux, FieldEnv.lookupAux, beq_false_of_ne hne]
  | (k'', v'') :: rest => by
    unfold FieldEnv.setAux
    by_cases h1 : k' = k''
    · subst h1
      simp [FieldEnv.lookupAux, beq_false_of_ne hne]
    · have hb1 : (k' == k'') = false := beq_false_of_ne h1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      unfold FieldEnv.lookupAux
      by_cases h2 : k = k''
      · subst h2; simp
      · have hb2 : (k == k'') = false := beq_false_of_ne h2
        simp [hb2, lookupAux_setAux_ne hne v rest]

theorem FieldEnv.get_empty (k : String) : FieldEnv.empty.get k = 0 := rfl

theorem FieldEnv.get_set_eq (env : FieldEnv) (k : String) (v : Nat) :
    (env.set k v).get k = v := by
  simp [FieldEnv.get, FieldEnv.set, lookupAux_setAux_eq]

theorem FieldEnv.get_set_ne (env : FieldEnv) {k k' : String} (hne : k ≠ k') (v : Nat) :
    (env.set k' v).get k = env.get k := by
  simp [FieldEnv.get, FieldEnv.set, lookupAux_setAux_ne hne]

theorem FieldEnv.get_set_iff (env : FieldEnv) (k k' : String) (v : Nat) :
    (env.set k' v).get k = if k == k' then v else env.get k := by
  by_cases h : k = k'
  · subst h; simp [FieldEnv.get_set_eq]
  · have hb : (k == k') = false := beq_false_of_ne h
    simp [hb, FieldEnv.get_set_ne _ h]

private theorem bv2_ofNat_toNat (x : BitVec 2) : BitVec.ofNat 2 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem bv3_ofNat_toNat (x : BitVec 3) : BitVec.ofNat 3 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by simp)

@[expose] def validMemAddr : MemAddr → Bool
  | .baseDisp base .none => base != .rbp && base != .r13
  | .baseDisp _ _ => true
  | .sib base idx _ .none => base != .rbp && base != .r13 && idx != .rsp
  | .sib _ idx _ _ => idx != .rsp
  | .idxOnly idx _ _ => idx != .rsp
  | .ripRel _ => true

@[expose] def validRm : Rm → Bool
  | .reg _ => true
  | .mem a => validMemAddr a

@[expose] def rmModVal : Rm → Nat
  | .reg _ => 3
  | .mem (.baseDisp _ d) => (dispMod d).toNat
  | .mem (.sib _ _ _ d) => (dispMod d).toNat
  | .mem (.idxOnly _ _ _) => 0
  | .mem (.ripRel _) => 0

@[expose] def rmRmVal : Rm → Nat
  | .reg r => (regLo3 r).toNat
  | .mem (.baseDisp base _) => if base == .rsp || base == .r12 then 4 else (regLo3 base).toNat
  | .mem (.sib _ _ _ _) => 4
  | .mem (.idxOnly _ _ _) => 4
  | .mem (.ripRel _) => 5

@[expose] def rmModRMByte (reg3 : BitVec 3) (rm : Rm) : UInt8 :=
  mkModRM (BitVec.ofNat 2 (rmModVal rm)) reg3 (BitVec.ofNat 3 (rmRmVal rm))

@[expose] def rmTailBytes : Rm → List UInt8
  | .reg _ => []
  | .mem (.baseDisp base disp) =>
    if base == .rsp || base == .r12 then [mkSIB 0#2 4#3 4#3] ++ dispBytes disp
    else dispBytes disp
  | .mem (.sib base idx sc disp) =>
    [mkSIB (encScale sc) (regLo3 idx) (regLo3 base)] ++ dispBytes disp
  | .mem (.idxOnly idx sc d32) =>
    [mkSIB (encScale sc) (regLo3 idx) 5#3] ++ u32LE d32
  | .mem (.ripRel d32) => u32LE d32

theorem encodeRm_eq (reg3 : BitVec 3) (rm : Rm) :
    encodeRm reg3 rm = rmModRMByte reg3 rm :: rmTailBytes rm := by
  rcases rm with r | a
  · simp [encodeRm, rmModRMByte, rmModVal, rmRmVal, rmTailBytes]
  · rcases a with ⟨base, disp⟩ | ⟨base, idx, sc, disp⟩ | ⟨idx, sc, d32⟩ | ⟨d32⟩
    · simp only [encodeRm, encodeMemAddr, rmModRMByte, rmModVal, rmRmVal, rmTailBytes]
      split
      · simp
      · simp
    · simp [encodeRm, encodeMemAddr, rmModRMByte, rmModVal, rmRmVal, rmTailBytes]
    · rfl
    · rfl

@[expose] def applyDispEnv (env : FieldEnv) : Disp → FieldEnv
  | .none => env
  | .disp8 d => (env.set "DISP" d.toNat).set "DISP_WIDTH" 8
  | .disp32 d => (env.set "DISP" d.toNat).set "DISP_WIDTH" 32

@[expose] def expectedMemEnv (env : FieldEnv) : MemAddr → FieldEnv
  | .baseDisp base disp =>
    let e1 := if base == .rsp || base == .r12 then
      (((env.set "SIB" 1).set "SIBSCALE" 0).set "SIBINDEX" 4).set "SIBBASE" 4
    else env
    applyDispEnv e1 disp
  | .sib base idx sc disp =>
    let e1 := (((env.set "SIB" 1).set "SIBSCALE" (encScale sc).toNat).set
      "SIBINDEX" (regLo3 idx).toNat).set "SIBBASE" (regLo3 base).toNat
    applyDispEnv e1 disp
  | .idxOnly idx sc d32 =>
    let e1 := (((env.set "SIB" 1).set "SIBSCALE" (encScale sc).toNat).set
      "SIBINDEX" (regLo3 idx).toNat).set "SIBBASE" 5
    (e1.set "DISP" d32.toNat).set "DISP_WIDTH" 32
  | .ripRel d32 =>
    (env.set "DISP" d32.toNat).set "DISP_WIDTH" 32

private theorem regLo3_eq_4_iff (r : Reg64) : (regLo3 r).toNat = 4 ↔ (r == .rsp || r == .r12) := by
  cases r <;> decide

private theorem regLo3_eq_5_iff (r : Reg64) : (regLo3 r).toNat = 5 ↔ (r == .rbp || r == .r13) := by
  cases r <;> decide

private theorem regLo3_ne5_of {base : Reg64} (h1 : (base != .rbp) = true)
    (h2 : (base != .r13) = true) :
    (regLo3 base).toNat ≠ 5 := by
  cases base <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide) | decide

private theorem regHi1_add4_of_rsp_r12 {base : Reg64}
    (h : (base == .rsp || base == .r12) = true) :
    (if regHi1 base then 1 else 0) * 8 + 4 = reg64Index base := by
  cases base <;> first | exact absurd h (by decide) | decide

private theorem evalDispTail (pre : List UInt8) (d : Disp) (tail : List UInt8)
    (env1 : FieldEnv) (modVal : Nat) (hm : modVal = (dispMod d).toNat) :
    (if modVal == 1 then
      match readUIntLE? (ByteArray.mk (pre ++ dispBytes d ++ tail).toArray) pre.length 1 with
      | some dv => some ((env1.set "DISP" dv).set "DISP_WIDTH" 8, pre.length + 1)
      | none => none
    else if modVal == 2 || false then
      match readUIntLE? (ByteArray.mk (pre ++ dispBytes d ++ tail).toArray) pre.length 4 with
      | some dv => some ((env1.set "DISP" dv).set "DISP_WIDTH" 32, pre.length + 4)
      | none => none
    else
      some (env1, pre.length)) =
    some (applyDispEnv env1 d, pre.length + (dispBytes d).length) := by
  cases d with
  | none =>
    simp [dispMod] at hm
    simp [hm, dispBytes, applyDispEnv]
  | disp8 d8 =>
    simp [dispMod] at hm
    have h1 := readUIntLE?_1 pre (u8 d8) tail
    have hd8 : (u8 d8).toNat = d8.toNat := by simp [u8]
    simp only [hm, beq_self_eq_true, ↓reduceIte, dispBytes, List.append_assoc,
      List.singleton_append, h1, hd8, applyDispEnv, List.length_singleton]
  | disp32 d32 =>
    simp [dispMod] at hm
    have h4 := readUIntLE?_4 pre d32 tail
    simp only [hm, ↓reduceIte, beq_self_eq_true, Bool.or_false,
      dispBytes, h4, applyDispEnv]
    simp [u32LE]

theorem evalModrmTail_reg (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (hm : env.get "MOD" = 3) :
    evalModrmTail bytes off env = some (env, off) := by
  simp [evalModrmTail, hm]

theorem evalModrmTail_mem (pre : List UInt8) (reg3 : BitVec 3) (a : MemAddr) (tail : List UInt8)
    (env : FieldEnv) (hval : validMemAddr a = true)
    (hm : env.get "MOD" = rmModVal (.mem a))
    (hrm : env.get "RM" = rmRmVal (.mem a)) :
    evalModrmTail (ByteArray.mk (pre ++ encodeRm reg3 (.mem a) ++ tail).toArray)
      (pre.length + 1) env =
      some (expectedMemEnv env a, pre.length + (encodeRm reg3 (.mem a)).length) := by
  rw [encodeRm_eq]
  have hpre : pre ++ (rmModRMByte reg3 (.mem a) :: rmTailBytes (.mem a)) ++ tail =
      (pre ++ [rmModRMByte reg3 (.mem a)]) ++ rmTailBytes (.mem a) ++ tail := by
    simp [List.append_assoc]
  rw [hpre]
  have hlen : (pre ++ [rmModRMByte reg3 (.mem a)]).length = pre.length + 1 := by simp
  rw [← hlen]
  have hadd : (rmModRMByte reg3 (.mem a) :: rmTailBytes (.mem a)).length =
      1 + (rmTailBytes (.mem a)).length := by simp; omega
  rw [hadd, ← Nat.add_assoc, ← hlen]
  rcases a with ⟨base, disp⟩ | ⟨base, idx, sc, disp⟩ | ⟨idx, sc, d32⟩ | ⟨d32⟩
  · by_cases hsp : (base == .rsp || base == .r12) = true
    · have hmod3 : env.get "MOD" ≠ 3 := by
        cases disp <;> simp [rmModVal, dispMod] at hm <;> omega
      have hmod3b : (env.get "MOD" == 3) = false := beq_false_of_ne hmod3
      have hrm4 : env.get "RM" = 4 := by simp [rmRmVal, hsp] at hrm; exact hrm
      have hsib : readByteAt?
          (ByteArray.mk ((pre ++ [rmModRMByte reg3 (.mem (.baseDisp base disp))]) ++
            rmTailBytes (.mem (.baseDisp base disp)) ++ tail).toArray)
          (pre ++ [rmModRMByte reg3 (.mem (.baseDisp base disp))]).length =
          some (mkSIB 0#2 4#3 4#3) := by
        rw [List.append_assoc, readByteAt?_append_0]
        simp [rmTailBytes, hsp]
      have hsibBits : (mkSIB 0#2 4#3 4#3).toNat = 36 := rfl
      have hmod_ne : (env.get "MOD" == 0 && 4 == 5) = false := by simp
      have htail : rmTailBytes (.mem (.baseDisp base disp)) =
          [mkSIB 0#2 4#3 4#3] ++ dispBytes disp := by simp [rmTailBytes, hsp]
      unfold evalModrmTail
      simp only [hmod3b, Bool.false_eq_true, ↓reduceIte, hrm4, hsib, hsibBits, hmod_ne]
      rw [htail]
      have hre : (pre ++ [rmModRMByte reg3 (.mem (.baseDisp base disp))]) ++
          ([mkSIB 0#2 4#3 4#3] ++ dispBytes disp) ++ tail =
          ((pre ++ [rmModRMByte reg3 (.mem (.baseDisp base disp))]) ++ [mkSIB 0#2 4#3 4#3]) ++
          dispBytes disp ++ tail := by simp [List.append_assoc]
      rw [hre]
      have hl2 : ((pre ++ [rmModRMByte reg3 (.mem (.baseDisp base disp))]) ++
          [mkSIB 0#2 4#3 4#3]).length =
          (pre ++ [rmModRMByte reg3 (.mem (.baseDisp base disp))]).length + 1 := by simp
      rw [← hl2]
      have hdisp := evalDispTail
        ((pre ++ [rmModRMByte reg3 (.mem (.baseDisp base disp))]) ++ [mkSIB 0#2 4#3 4#3])
        disp tail
        ((((env.set "SIB" 1).set "SIBSCALE" 0).set "SIBINDEX" 4).set "SIBBASE" 4)
        (env.get "MOD")
        (by simpa [rmModVal] using hm)
      have hlen3 : (pre ++ [rmModRMByte reg3 (.mem (.baseDisp base disp))]).length +
          ([mkSIB 0#2 4#3 4#3] ++ dispBytes disp).length =
          ((pre ++ [rmModRMByte reg3 (.mem (.baseDisp base disp))]) ++
            [mkSIB 0#2 4#3 4#3]).length + (dispBytes disp).length := by
        simp; omega
      rw [← hlen3] at hdisp
      simp only [expectedMemEnv, hsp, ↓reduceIte]
      exact hdisp
    · have hspFalse : (base == .rsp || base == .r12) = false := Bool.eq_false_iff.mpr hsp
      have hmod3 : env.get "MOD" ≠ 3 := by
        cases disp <;> simp [rmModVal, dispMod] at hm <;> omega
      have hmod3b : (env.get "MOD" == 3) = false := beq_false_of_ne hmod3
      have hrmEq : env.get "RM" = (regLo3 base).toNat := by simpa [rmRmVal, hspFalse] using hrm
      have hrm4 : env.get "RM" ≠ 4 := by
        rw [hrmEq]
        intro h4
        exact hsp ((regLo3_eq_4_iff base).mp h4)
      have hrm4b : (env.get "RM" == 4) = false := beq_false_of_ne hrm4
      have hnd32 : (env.get "MOD" == 0 && env.get "RM" == 5) = false := by
        cases disp with
        | none =>
          simp only [validMemAddr, Bool.and_eq_true] at hval
          have h5 : (regLo3 base).toNat ≠ 5 := regLo3_ne5_of hval.1 hval.2
          simp [hrmEq, h5]
        | disp8 _ => simp [rmModVal, dispMod] at hm; simp [hm]
        | disp32 _ => simp [rmModVal, dispMod] at hm; simp [hm]
      unfold evalModrmTail
      simp only [hmod3b, Bool.false_eq_true, ↓reduceIte, hrm4b, hnd32]
      have htail : rmTailBytes (.mem (.baseDisp base disp)) = dispBytes disp := by
        simp [rmTailBytes, hspFalse]
      rw [htail]
      have hdisp := evalDispTail (pre ++ [rmModRMByte reg3 (.mem (.baseDisp base disp))])
        disp tail env (env.get "MOD") (by simpa [rmModVal] using hm)
      simp only [expectedMemEnv, hspFalse, Bool.false_eq_true, ↓reduceIte]
      exact hdisp
  · have hmod3 : env.get "MOD" ≠ 3 := by
      cases disp <;> simp [rmModVal, dispMod] at hm <;> omega
    have hmod3b : (env.get "MOD" == 3) = false := beq_false_of_ne hmod3
    have hrm4 : env.get "RM" = 4 := by simpa [rmRmVal] using hrm
    have hsib : readByteAt?
        (ByteArray.mk ((pre ++ [rmModRMByte reg3 (.mem (.sib base idx sc disp))]) ++
          rmTailBytes (.mem (.sib base idx sc disp)) ++ tail).toArray)
        (pre ++ [rmModRMByte reg3 (.mem (.sib base idx sc disp))]).length =
        some (mkSIB (encScale sc) (regLo3 idx) (regLo3 base)) := by
      rw [List.append_assoc, readByteAt?_append_0]
      simp [rmTailBytes]
    have hsibDiv : (mkSIB (encScale sc) (regLo3 idx) (regLo3 base)).toNat / 64 % 4 =
        (encScale sc).toNat ∧
        (mkSIB (encScale sc) (regLo3 idx) (regLo3 base)).toNat / 8 % 8 = (regLo3 idx).toNat ∧
        (mkSIB (encScale sc) (regLo3 idx) (regLo3 base)).toNat % 8 = (regLo3 base).toNat := by
      have hlt : (encScale sc).toNat * 64 + (regLo3 idx).toNat * 8 + (regLo3 base).toNat < 256 := by
        have h1 := (encScale sc).isLt; have h2 := (regLo3 idx).isLt; have h3 := (regLo3 base).isLt
        omega
      simp only [mkSIB, toNat_ofNat_lt_256 hlt]
      have h1 := (encScale sc).isLt; have h2 := (regLo3 idx).isLt; have h3 := (regLo3 base).isLt
      omega
    have hnd32 : (env.get "MOD" == 0 && (regLo3 base).toNat == 5) = false := by
      cases disp with
      | none =>
        simp only [validMemAddr, Bool.and_eq_true] at hval
        have h5 : (regLo3 base).toNat ≠ 5 := regLo3_ne5_of hval.1.1 hval.1.2
        simp [h5]
      | disp8 _ => simp [rmModVal, dispMod] at hm; simp [hm]
      | disp32 _ => simp [rmModVal, dispMod] at hm; simp [hm]
    unfold evalModrmTail
    simp only [hmod3b, Bool.false_eq_true, ↓reduceIte, hrm4, beq_self_eq_true, hsib,
      hsibDiv.1, hsibDiv.2.1, hsibDiv.2.2, hnd32]
    have htail : rmTailBytes (.mem (.sib base idx sc disp)) =
        [mkSIB (encScale sc) (regLo3 idx) (regLo3 base)] ++ dispBytes disp := rfl
    rw [htail]
    have hre : (pre ++ [rmModRMByte reg3 (.mem (.sib base idx sc disp))]) ++
        ([mkSIB (encScale sc) (regLo3 idx) (regLo3 base)] ++ dispBytes disp) ++ tail =
        ((pre ++ [rmModRMByte reg3 (.mem (.sib base idx sc disp))]) ++
          [mkSIB (encScale sc) (regLo3 idx) (regLo3 base)]) ++ dispBytes disp ++ tail := by
      simp [List.append_assoc]
    rw [hre]
    have hl2 : ((pre ++ [rmModRMByte reg3 (.mem (.sib base idx sc disp))]) ++
        [mkSIB (encScale sc) (regLo3 idx) (regLo3 base)]).length =
        (pre ++ [rmModRMByte reg3 (.mem (.sib base idx sc disp))]).length + 1 := by simp
    rw [← hl2]
    have hdisp := evalDispTail
      ((pre ++ [rmModRMByte reg3 (.mem (.sib base idx sc disp))]) ++
        [mkSIB (encScale sc) (regLo3 idx) (regLo3 base)])
      disp tail
      ((((env.set "SIB" 1).set "SIBSCALE" (encScale sc).toNat).set
        "SIBINDEX" (regLo3 idx).toNat).set "SIBBASE" (regLo3 base).toNat)
      (env.get "MOD")
      (by simpa [rmModVal] using hm)
    have hlen3 : (pre ++ [rmModRMByte reg3 (.mem (.sib base idx sc disp))]).length +
        ([mkSIB (encScale sc) (regLo3 idx) (regLo3 base)] ++ dispBytes disp).length =
        ((pre ++ [rmModRMByte reg3 (.mem (.sib base idx sc disp))]) ++
          [mkSIB (encScale sc) (regLo3 idx) (regLo3 base)]).length +
          (dispBytes disp).length := by
      simp; omega
    rw [← hlen3] at hdisp
    exact hdisp
  · have hm0 : env.get "MOD" = 0 := hm
    have hrm4 : env.get "RM" = 4 := hrm
    have hsib : readByteAt?
        (ByteArray.mk ((pre ++ [rmModRMByte reg3 (.mem (.idxOnly idx sc d32))]) ++
          rmTailBytes (.mem (.idxOnly idx sc d32)) ++ tail).toArray)
        (pre ++ [rmModRMByte reg3 (.mem (.idxOnly idx sc d32))]).length =
        some (mkSIB (encScale sc) (regLo3 idx) 5#3) := by
      rw [List.append_assoc, readByteAt?_append_0]
      simp [rmTailBytes]
    have hsibDiv : (mkSIB (encScale sc) (regLo3 idx) 5#3).toNat / 64 % 4 = (encScale sc).toNat ∧
        (mkSIB (encScale sc) (regLo3 idx) 5#3).toNat / 8 % 8 = (regLo3 idx).toNat ∧
        (mkSIB (encScale sc) (regLo3 idx) 5#3).toNat % 8 = 5 := by
      have hlt : (encScale sc).toNat * 64 + (regLo3 idx).toNat * 8 + 5 < 256 := by
        have h1 := (encScale sc).isLt; have h2 := (regLo3 idx).isLt; omega
      simp only [mkSIB, BitVec.toNat_ofNat, toNat_ofNat_lt_256 hlt]
      have h1 := (encScale sc).isLt; have h2 := (regLo3 idx).isLt; omega
    have htail : rmTailBytes (.mem (.idxOnly idx sc d32)) =
        [mkSIB (encScale sc) (regLo3 idx) 5#3] ++ u32LE d32 := rfl
    unfold evalModrmTail
    simp only [hm0, hrm4, hsib, hsibDiv.1, hsibDiv.2.1, hsibDiv.2.2,
      beq_self_eq_true, Bool.true_and, Bool.or_true, ↓reduceIte]
    have hre : (pre ++ [rmModRMByte reg3 (.mem (.idxOnly idx sc d32))]) ++
        rmTailBytes (.mem (.idxOnly idx sc d32)) ++ tail =
        ((pre ++ [rmModRMByte reg3 (.mem (.idxOnly idx sc d32))]) ++
          [mkSIB (encScale sc) (regLo3 idx) 5#3]) ++ u32LE d32 ++ tail := by
      rw [htail]; simp [List.append_assoc]
    have hl2 : ((pre ++ [rmModRMByte reg3 (.mem (.idxOnly idx sc d32))]) ++
        [mkSIB (encScale sc) (regLo3 idx) 5#3]).length =
        (pre ++ [rmModRMByte reg3 (.mem (.idxOnly idx sc d32))]).length + 1 := by simp
    rw [hre, ← hl2]
    have hu4 := readUIntLE?_4
      ((pre ++ [rmModRMByte reg3 (.mem (.idxOnly idx sc d32))]) ++
        [mkSIB (encScale sc) (regLo3 idx) 5#3])
      d32 tail
    rw [hu4]
    simp only [expectedMemEnv, htail]
    congr 2; simp [u32LE]
  · have hm0 : env.get "MOD" = 0 := hm
    have hrm5 : env.get "RM" = 5 := hrm
    have hu4 := readUIntLE?_4 (pre ++ [rmModRMByte reg3 (.mem (.ripRel d32))]) d32 tail
    have htail : rmTailBytes (.mem (.ripRel d32)) = u32LE d32 := rfl
    unfold evalModrmTail
    simp only [hm0, hrm5, htail]
    have hb0 : ((0 : Nat) == 3) = false := rfl
    have hb1 : ((5 : Nat) == 4) = false := rfl
    have hb2 : ((0 : Nat) == 1) = false := rfl
    have hb3 : ((0 : Nat) == 2) = false := rfl
    have hb4 : ((0 : Nat) == 0 && (5 : Nat) == 5) = true := rfl
    simp only [hb0, hb1, hb2, hb3, hb4, Bool.false_eq_true, ↓reduceIte, Bool.or_true]
    rw [hu4]
    simp [expectedMemEnv, u32LE]

@[expose] def expectedXedMemScaled (dispScale : Nat) : MemAddr → XedMem
  | .baseDisp base disp =>
    { base? := some (gpr64Names.getD (reg64Index base) "RAX")
    , index? := none, scale := 1
    , disp := match disp with | .none => 0 | .disp8 d => d.toNat | .disp32 d => d.toNat
    , dispWidth := match disp with | .none => 0 | .disp8 _ => 8 | .disp32 _ => 32
    , dispScale }
  | .sib base idx sc disp =>
    { base? := some (gpr64Names.getD (reg64Index base) "RAX")
    , index? := some (gpr64Names.getD (reg64Index idx) "RAX")
    , scale := 1 <<< (encScale sc).toNat
    , disp := match disp with | .none => 0 | .disp8 d => d.toNat | .disp32 d => d.toNat
    , dispWidth := match disp with | .none => 0 | .disp8 _ => 8 | .disp32 _ => 32
    , dispScale }
  | .idxOnly idx sc d32 =>
    { base? := none
    , index? := some (gpr64Names.getD (reg64Index idx) "RAX")
    , scale := 1 <<< (encScale sc).toNat
    , disp := d32.toNat, dispWidth := 32, dispScale }
  | .ripRel d32 =>
    { base? := some "RIP", index? := none, scale := 1, disp := d32.toNat, dispWidth := 32
    , dispScale }

@[expose] def expectedXedMem (a : MemAddr) : XedMem := expectedXedMemScaled 1 a

private theorem rexb_regLo3_eq (r : Reg64) :
    (if regHi1 r then 1 else 0) * 8 + (regLo3 r).toNat = reg64Index r := by
  cases r <;> decide

private theorem reg64Index_ne4 {r : Reg64} (hne : (r != .rsp) = true) :
    (reg64Index r == 4) = false := by
  cases r <;> first | exact absurd hne (by decide) | decide

theorem evalXedMem_expectedMemEnv (env : FieldEnv) (a : MemAddr)
    (hval : validMemAddr a = true)
    (hasz0 : env.get "ASZ" = 0)
    (hm : env.get "MOD" = rmModVal (.mem a))
    (hrm : env.get "RM" = rmRmVal (.mem a))
    (hx : env.get "REXX" = if (addrRexXB a).1 then 1 else 0)
    (hb : env.get "REXB" = if (addrRexXB a).2 then 1 else 0)
    (hd0 : env.get "DISP" = 0)
    (hdw0 : env.get "DISP_WIDTH" = 0) :
    evalXedMem (expectedMemEnv env a) =
      expectedXedMemScaled
        (if env.get "VEXVALID" == 2 then (env.get "ELEMENT_SIZE" * env.get "NELEM") / 8 else 1)
        a := by
  rcases a with ⟨base, disp⟩ | ⟨base, idx, sc, disp⟩ | ⟨idx, sc, d32⟩ | ⟨d32⟩
  · have hxb : (addrRexXB (.baseDisp base disp)).1 = false ∧
        (addrRexXB (.baseDisp base disp)).2 = regHi1 base := ⟨rfl, rfl⟩
    rw [hxb.1] at hx; rw [hxb.2] at hb
    by_cases hsp : (base == .rsp || base == .r12) = true
    · have hbase4 : (if regHi1 base then 1 else 0) * 8 + 4 = reg64Index base :=
        regHi1_add4_of_rsp_r12 hsp
      cases disp <;>
        simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled, hsp,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, hrm, rmRmVal, hx, hb, hd0, hdw0, hbase4]
    · have hspF : (base == .rsp || base == .r12) = false := Bool.eq_false_iff.mpr hsp
      have hrm4 : (regLo3 base).toNat ≠ 4 := by
        intro h4; exact hsp ((regLo3_eq_4_iff base).mp h4)
      have hmod5 : disp = .none → (regLo3 base).toNat ≠ 5 := by
        intro hd; subst hd
        simp only [validMemAddr, Bool.and_eq_true] at hval
        exact regLo3_ne5_of hval.1 hval.2
      cases disp
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled, hspF,
          hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hrm4, hb, hd0, hdw0,
          hmod5 rfl, rexb_regLo3_eq base]
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled, hspF,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hrm4, hb,
          rexb_regLo3_eq base]
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled, hspF,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hrm4, hb,
          rexb_regLo3_eq base]
  · have hidxR : (idx != .rsp) = true := by
      cases disp <;> simp only [validMemAddr, Bool.and_eq_true] at hval
      · exact hval.2
      · exact hval
      · exact hval
    have hne4 : (reg64Index idx == 4) = false := reg64Index_ne4 hidxR
    have hmod5 : disp = .none → (regLo3 base).toNat ≠ 5 := by
      intro hd; subst hd
      simp only [validMemAddr, Bool.and_eq_true] at hval
      exact regLo3_ne5_of hval.1.1 hval.1.2
    have h1 := rexb_regLo3_eq base
    have h2 := rexb_regLo3_eq idx
    have hxb1 : (addrRexXB (.sib base idx sc disp)).1 = regHi1 idx := rfl
    have hxb2 : (addrRexXB (.sib base idx sc disp)).2 = regHi1 base := rfl
    rw [hxb1] at hx; rw [hxb2] at hb
    cases hhiI : regHi1 idx <;> cases hhiB : regHi1 base
    · simp only [hhiI, Bool.false_eq_true, ↓reduceIte] at hx h2
      simp only [hhiB, Bool.false_eq_true, ↓reduceIte] at hb h1
      cases disp
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, hd0, hdw0,
          h1, h2, hne4, hmod5 rfl]
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, h1, h2, hne4]
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, h1, h2, hne4]
    · simp only [hhiI, Bool.false_eq_true, ↓reduceIte] at hx h2
      simp only [hhiB, ↓reduceIte] at hb h1
      cases disp
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, hd0, hdw0,
          h1, h2, hne4, hmod5 rfl]
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, h1, h2, hne4]
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, h1, h2, hne4]
    · simp only [hhiI, ↓reduceIte] at hx h2
      simp only [hhiB, Bool.false_eq_true, ↓reduceIte] at hb h1
      cases disp
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, hd0, hdw0,
          h1, h2, hne4, hmod5 rfl]
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, h1, h2, hne4]
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, h1, h2, hne4]
    · simp only [hhiI, ↓reduceIte] at hx h2
      simp only [hhiB, ↓reduceIte] at hb h1
      cases disp
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, hd0, hdw0,
          h1, h2, hne4, hmod5 rfl]
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, h1, h2, hne4]
      · simp +decide [evalXedMem, expectedMemEnv, applyDispEnv, expectedXedMemScaled,
          FieldEnv.get_set_iff, hasz0, hm, rmModVal, dispMod, hrm, rmRmVal, hx, hb, h1, h2, hne4]
  · have hxb1 : (addrRexXB (.idxOnly idx sc d32)).1 = regHi1 idx := rfl
    rw [hxb1] at hx
    have hne4 : (reg64Index idx == 4) = false :=
      reg64Index_ne4 (by simpa [validMemAddr] using hval)
    have h2 := rexb_regLo3_eq idx
    cases hhiI : regHi1 idx
    · simp only [hhiI, Bool.false_eq_true, ↓reduceIte] at hx h2
      simp +decide [evalXedMem, expectedMemEnv, expectedXedMemScaled, FieldEnv.get_set_iff,
        hasz0, hm, rmModVal, hrm, rmRmVal, hx, h2, hne4]
    · simp only [hhiI, ↓reduceIte] at hx h2
      simp +decide [evalXedMem, expectedMemEnv, expectedXedMemScaled, FieldEnv.get_set_iff,
        hasz0, hm, rmModVal, hrm, rmRmVal, hx, h2, hne4]
  · simp +decide [evalXedMem, expectedMemEnv, expectedXedMemScaled, FieldEnv.get_set_iff,
      hasz0, hm, rmModVal, hrm, rmRmVal]

end LeanQbe.T.Amd64.AsmV2
