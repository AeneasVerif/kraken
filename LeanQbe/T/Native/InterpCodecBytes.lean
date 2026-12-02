module

public import LeanQbe.T.Native.Interp
import LeanQbe.T.TyLemmas

/-!
# Low-Level Pure-`Nat` Codec Primitives (`LeanQbe.T.Native.InterpCodecBytes`)

Balanced `O(N log N)` pure-`Nat` byte-chunk tree (`ByteChunk` / `ChunkWriter`), LEB128 `Nat`,
UTF-8 `Sym`, bit-packed `Val t` immediates, `Fmt`, `Ty`, `List Ty`, `Arg K t`, and `Tup (Arg K)`
codecs with compositional `Decodes` sequencing combinators (`<= std3`, `0` meta, `0` `@[extern]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open LeanQbe.T

public theorem codec_ite_true_of {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split <;> first | rfl | contradiction

public theorem codec_ite_false_of {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  split <;> first | contradiction | rfl

public theorem codec_dite_true_of {α : Type} {c : Prop} [Decidable c]
    {f : c → α} {g : ¬c → α} (h : c) : (if h' : c then f h' else g h') = f h := by
  split <;> first | rfl | contradiction

public theorem codec_dite_false_of {α : Type} {c : Prop} [Decidable c]
    {f : c → α} {g : ¬c → α} (h : ¬c) : (if h' : c then f h' else g h') = g h := by
  split <;> first | contradiction | rfl

public theorem u8_toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp

public theorem u8_toNat_ofNat_lt {n : Nat} (hn : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [u8_toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem ba_size_of_eq {ba : ByteArray} {xs : List UInt8}
    (h : ba.data.toList = xs) : ba.size = xs.length := by
  rw [← h]; rfl

/-! ## 1. Pure-`Nat` Balanced Tree Byte Chunks (`O(N log N)` Shifts, Kernel Fast) -/

/-- A little-endian byte chunk storing byte count `len` and packed payload `val < 2 ^ (8 * len)`. -/
public structure ByteChunk where
  len : Nat
  val : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Empty zero-byte chunk. -/
@[expose] public def ByteChunk.empty : ByteChunk :=
  ⟨0, 0⟩

/-- Associative byte-chunk concatenation via `Nat.shiftLeft` (`O(len)` bits). -/
@[expose] public def ByteChunk.append (a b : ByteChunk) : ByteChunk :=
  ⟨a.len + b.len, a.val + (b.val <<< (8 * a.len))⟩

/-- Seal a `ByteChunk` with a top sentinel bit into `NatBytes.encodeBytes` format. -/
@[expose] public def ByteChunk.finish (c : ByteChunk) : Nat :=
  c.val + (1 <<< (8 * c.len))

/-- Specification byte-chunk constructor from a `List UInt8`. -/
@[expose] public def ByteChunk.ofBytes (bs : List UInt8) : ByteChunk :=
  ⟨bs.length, littleEndian bs⟩

public theorem ByteChunk.ofBytes_nil : ByteChunk.ofBytes [] = ByteChunk.empty := rfl

public theorem ByteChunk.empty_append (c : ByteChunk) :
    ByteChunk.append ByteChunk.empty c = c := by
  cases c
  simp [ByteChunk.append, ByteChunk.empty]

public theorem ByteChunk.append_empty (c : ByteChunk) :
    ByteChunk.append c ByteChunk.empty = c := by
  cases c
  simp [ByteChunk.append, ByteChunk.empty]

public theorem ByteChunk.append_assoc (a b c : ByteChunk) :
    ByteChunk.append (ByteChunk.append a b) c = ByteChunk.append a (ByteChunk.append b c) := by
  simp only [ByteChunk.append, ByteChunk.mk.injEq, Nat.add_assoc, true_and]
  simp only [Nat.shiftLeft_eq, Nat.mul_add, Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
  rw [Nat.mul_comm (2 ^ (8 * a.len)) (2 ^ (8 * b.len))]

public theorem ByteChunk.ofBytes_append (xs ys : List UInt8) :
    ByteChunk.append (ByteChunk.ofBytes xs) (ByteChunk.ofBytes ys) =
      ByteChunk.ofBytes (xs ++ ys) := by
  simp only [ByteChunk.append, ByteChunk.ofBytes, List.length_append, littleEndian_append,
    Nat.shiftLeft_eq, Nat.mul_comm]

public theorem ByteChunk.finish_ofBytes (bs : List UInt8) :
    (ByteChunk.ofBytes bs).finish = encodeBytes bs := by
  simp [ByteChunk.finish, ByteChunk.ofBytes, encodeBytes, Nat.shiftLeft_eq]

/-- Binary-carry balanced chunk accumulator (`O(N log N)` total shift work in kernel & runtime). -/
public abbrev ChunkWriter := List (Option ByteChunk)

/-- Empty chunk writer. -/
@[expose] public def ChunkWriter.empty : ChunkWriter := []

/-- Push one `ByteChunk` onto the balanced binary-carry tree on the right. -/
@[expose] public def ChunkWriter.emitChunk (c : ByteChunk) : ChunkWriter → ChunkWriter
  | [] => [some c]
  | none :: rest => some c :: rest
  | some a :: rest => none :: emitChunk (ByteChunk.append a c) rest

/-- Fold the carry stack into a single `ByteChunk`. -/
@[expose] public def ChunkWriter.foldStack (acc : ByteChunk) : ChunkWriter → ByteChunk
  | [] => acc
  | none :: rest => foldStack acc rest
  | some a :: rest => foldStack (ByteChunk.append a acc) rest

/-- Collapse `w` into one combined `ByteChunk`. -/
@[expose] public def ChunkWriter.toChunk (w : ChunkWriter) : ByteChunk :=
  ChunkWriter.foldStack ByteChunk.empty w

/-- Finalize `w` into a length-sentineled `Nat`. -/
@[expose] public def ChunkWriter.finish (w : ChunkWriter) : Nat :=
  w.toChunk.finish

/-- Emit an unsigned byte `b < 256` directly as `Nat`. -/
@[expose] public def ChunkWriter.emitRawByte (b : Nat) (w : ChunkWriter) : ChunkWriter :=
  w.emitChunk ⟨1, b⟩

/-- Emit a `UInt8`. -/
@[expose] public def ChunkWriter.emitU8 (b : UInt8) (w : ChunkWriter) : ChunkWriter :=
  w.emitChunk ⟨1, b.toNat⟩

private theorem foldStack_append_rhs (w : ChunkWriter) (rhs : ByteChunk) :
    ChunkWriter.foldStack rhs w = ByteChunk.append (ChunkWriter.toChunk w) rhs := by
  unfold ChunkWriter.toChunk
  induction w generalizing rhs with
  | nil => simp [ChunkWriter.foldStack, ByteChunk.empty_append]
  | cons hd rest ih =>
    cases hd with
    | none => exact ih rhs
    | some a =>
      simp only [ChunkWriter.foldStack]
      rw [ih (ByteChunk.append a rhs), ih (ByteChunk.append a ByteChunk.empty),
        ByteChunk.append_empty, ByteChunk.append_assoc]

private theorem foldStack_emitChunk (w : ChunkWriter) (c rhs : ByteChunk) :
    ChunkWriter.foldStack rhs (ChunkWriter.emitChunk c w) =
      ChunkWriter.foldStack (ByteChunk.append c rhs) w := by
  induction w generalizing c rhs with
  | nil => rfl
  | cons hd rest ih =>
    cases hd with
    | none => rfl
    | some a =>
      simp only [ChunkWriter.emitChunk, ChunkWriter.foldStack]
      rw [ih (ByteChunk.append a c) rhs, ByteChunk.append_assoc]

public theorem ChunkWriter.toChunk_emitChunk (c : ByteChunk) (w : ChunkWriter) :
    (w.emitChunk c).toChunk = ByteChunk.append w.toChunk c := by
  unfold ChunkWriter.toChunk
  rw [foldStack_emitChunk, ByteChunk.append_empty, foldStack_append_rhs]
  rfl

public theorem foldl_append_eq (init : ByteChunk) (xs : List ByteChunk) :
    xs.foldl ByteChunk.append init =
      ByteChunk.append init (xs.foldl ByteChunk.append ByteChunk.empty) := by
  induction xs generalizing init with
  | nil => simp [ByteChunk.append_empty]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (ByteChunk.append init x), ih (ByteChunk.append ByteChunk.empty x),
      ByteChunk.empty_append, ByteChunk.append_assoc]

/-- Merge a list of `ByteChunk`s via balanced binary-carry folding (for PR-4 sharding). -/
@[expose] public def mergeChunkList (cs : List ByteChunk) (w : ChunkWriter) : ChunkWriter :=
  cs.foldl (fun acc c => acc.emitChunk c) w

public theorem toChunk_mergeChunkList (cs : List ByteChunk) (w : ChunkWriter) :
    (mergeChunkList cs w).toChunk =
      ByteChunk.append w.toChunk (cs.foldl ByteChunk.append ByteChunk.empty) := by
  induction cs generalizing w with
  | nil => simp [mergeChunkList, ByteChunk.append_empty]
  | cons c rest ih =>
    simp only [mergeChunkList, List.foldl_cons] at ih ⊢
    rw [ih (w.emitChunk c), ChunkWriter.toChunk_emitChunk, ByteChunk.append_assoc]
    rw [← foldl_append_eq c rest, ByteChunk.empty_append]

public theorem toChunk_emitRawByte {b : Nat} (hb : b < 256) (w : ChunkWriter) :
    (w.emitRawByte b).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes [UInt8.ofNat b]) := by
  unfold ChunkWriter.emitRawByte
  rw [ChunkWriter.toChunk_emitChunk]
  simp [ByteChunk.ofBytes, littleEndian, u8_toNat_ofNat_lt hb]

/-! ## 2. Compositional Forward Byte Parsing Contract (`Decodes`) -/

/-- Read one byte at `pos` from `ba`. -/
@[expose] public def readByte (ba : ByteArray) (pos : Nat) : Option (UInt8 × Nat) :=
  if h : pos < ba.size then some (ba[pos], pos + 1) else none

public theorem readByte_eq {ba : ByteArray} {pref suf : List UInt8} {b : UInt8}
    (hba : ba.data.toList = pref ++ [b] ++ suf) :
    readByte ba pref.length = some (b, pref.length + 1) := by
  have hlen := ba_size_of_eq hba
  have hlt : pref.length < ba.size := by simp [hlen]
  unfold readByte
  rw [codec_dite_true_of hlt]
  have hget : ba[pref.length] = b := by
    change ba.data[pref.length] = b
    have hlst : ba.data.toList[pref.length]'(by rw [Array.length_toList]; exact hlt) = b := by
      simp [hba]
    simpa using hlst
  rw [hget]

/-- Parser contract relative to byte specification `enc`. -/
@[expose] public def Decodes {α : Type} (p : ByteArray → Nat → Option (α × Nat))
    (enc : α → List UInt8) : Prop :=
  ∀ (x : α) (ba : ByteArray) (pref suf : List UInt8),
    ba.data.toList = pref ++ enc x ++ suf →
    p ba pref.length = some (x, pref.length + (enc x).length)

public theorem hba_shift {ba : ByteArray} {pref bs₁ bs₂ suf : List UInt8}
    (h : ba.data.toList = pref ++ (bs₁ ++ bs₂) ++ suf) :
    ba.data.toList = (pref ++ bs₁) ++ bs₂ ++ suf := by
  simpa [List.append_assoc] using h

public theorem decodes_seq {α β : Type}
    {p : ByteArray → Nat → Option (α × Nat)} {enc : α → List UInt8}
    (hp : Decodes p enc) (x : α) (bs₂ : List UInt8)
    (ba : ByteArray) (pref suf : List UInt8)
    (hba : ba.data.toList = pref ++ (enc x ++ bs₂) ++ suf)
    (k : α × Nat → Option β) :
    (p ba pref.length >>= k) =
      k (x, (pref ++ enc x).length) := by
  have h1 : ba.data.toList = pref ++ enc x ++ (bs₂ ++ suf) := by
    simpa [List.append_assoc] using hba
  rw [hp x ba pref (bs₂ ++ suf) h1]
  simp only [bind, Option.bind, List.length_append]

public theorem decodes_byte_seq {β : Type} (b : Nat) (bs₂ : List UInt8)
    (ba : ByteArray) (pref suf : List UInt8)
    (hba : ba.data.toList = pref ++ ([UInt8.ofNat b] ++ bs₂) ++ suf)
    (k : UInt8 × Nat → Option β) :
    (readByte ba pref.length >>= k) =
      k (UInt8.ofNat b, (pref ++ [UInt8.ofNat b]).length) := by
  have h1 : ba.data.toList = pref ++ [UInt8.ofNat b] ++ (bs₂ ++ suf) := by
    simpa [List.append_assoc] using hba
  rw [readByte_eq h1]
  simp only [bind, Option.bind, List.length_append, List.length_singleton]

public theorem decodes_tail {α : Type}
    {p : ByteArray → Nat → Option (α × Nat)} {enc : α → List UInt8}
    (hp : Decodes p enc) (x : α) (ba : ByteArray) (pref suf : List UInt8)
    (hba : ba.data.toList = pref ++ enc x ++ suf) :
    p ba pref.length = some (x, pref.length + (enc x).length) :=
  hp x ba pref suf hba

/-! ## 3. Base-128 `Nat`, UTF-8 `Sym`, and Bit-Packed Immediate Codecs -/

/-- Structural LEB128 variable-length `Nat` specification byte list. -/
public def varNatBytesAux : Nat → Nat → List UInt8
  | 0, n => [UInt8.ofNat (n &&& 127)]
  | fuel + 1, n =>
    if n < 128 then
      [UInt8.ofNat n]
    else
      UInt8.ofNat ((n &&& 127) + 128) :: varNatBytesAux fuel (n >>> 7)

public def varNatBytes (n : Nat) : List UInt8 :=
  varNatBytesAux (n.log2 / 7 + 1) n

/-- Emit base-128 `Nat` using explicit fuel (zero `WellFounded.fix`, fast path for `< 16384`). -/
@[expose] public def emitVarNatAux : Nat → Nat → ChunkWriter → ChunkWriter
  | 0, n, w => w.emitRawByte (n &&& 127)
  | fuel + 1, n, w =>
    if n < 128 then
      w.emitRawByte n
    else
      emitVarNatAux fuel (n >>> 7) (w.emitRawByte ((n &&& 127) + 128))

/-- Emit a `Nat` as unsigned LEB128 without `WellFounded` overhead in `Kernel.whnf`. -/
@[expose] public def emitVarNat (n : Nat) (w : ChunkWriter) : ChunkWriter :=
  if n < 128 then
    w.emitRawByte n
  else if n < 16384 then
    let w1 := w.emitRawByte ((n &&& 127) + 128)
    w1.emitRawByte (n >>> 7)
  else
    emitVarNatAux (n.log2 / 7 + 1) n w

private theorem nat_lt_pow_div7 (n : Nat) : n < 2 ^ (7 * (n.log2 / 7 + 1)) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hhi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have hexp : n.log2 + 1 ≤ 7 * (n.log2 / 7 + 1) := by omega
    exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hexp)

private theorem land127_eq_mod128 (n : Nat) : n &&& 127 = n % 128 := by
  rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem varNatBytesAux_eq_of_lt {fuel n : Nat} (hn : n < 2 ^ (7 * fuel)) :
    ∀ {fuel' : Nat}, n < 2 ^ (7 * fuel') → varNatBytesAux fuel n = varNatBytesAux fuel' n := by
  induction fuel generalizing n with
  | zero =>
    intro fuel' hn'
    have h0 : n = 0 := by simp at hn; omega
    subst h0
    cases fuel' <;> simp [varNatBytesAux]
  | succ fuel ih =>
    intro fuel' hn'
    cases fuel' with
    | zero =>
      have h0 : n = 0 := by simp at hn'; omega
      subst h0; simp [varNatBytesAux]
    | succ fuel' =>
      by_cases h128 : n < 128
      · simp [varNatBytesAux, h128]
      · simp only [varNatBytesAux, h128, ↓reduceIte]
        have hshr : n >>> 7 < 2 ^ (7 * fuel) := by
          rw [Nat.shiftRight_eq_div_pow]
          have : 2 ^ (7 * (fuel + 1)) = 2 ^ 7 * 2 ^ (7 * fuel) := by
            rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
          omega
        have hshr' : n >>> 7 < 2 ^ (7 * fuel') := by
          rw [Nat.shiftRight_eq_div_pow]
          have : 2 ^ (7 * (fuel' + 1)) = 2 ^ 7 * 2 ^ (7 * fuel') := by
            rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
          omega
        rw [ih hshr hshr']

private theorem emitVarNatAux_spec (fuel n : Nat) (hn : n < 2 ^ (7 * fuel)) (w : ChunkWriter) :
    (emitVarNatAux fuel n w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (varNatBytesAux fuel n)) := by
  induction fuel generalizing n w with
  | zero =>
    have h0 : n = 0 := by simp at hn; omega
    subst h0
    simp only [emitVarNatAux, varNatBytesAux]
    exact toChunk_emitRawByte (by decide) w
  | succ fuel ih =>
    simp only [emitVarNatAux, varNatBytesAux]
    by_cases h128 : n < 128
    · simp only [h128, ↓reduceIte]
      exact toChunk_emitRawByte (by omega) w
    · simp only [h128, ↓reduceIte]
      have hhd : ((n &&& 127) + 128) < 256 := by
        rw [land127_eq_mod128]; have := Nat.mod_lt n (by decide : 0 < 128); omega
      have hshr : n >>> 7 < 2 ^ (7 * fuel) := by
        rw [Nat.shiftRight_eq_div_pow]
        have : 2 ^ (7 * (fuel + 1)) = 2 ^ 7 * 2 ^ (7 * fuel) := by
          rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
        omega
      rw [ih (n >>> 7) hshr _, toChunk_emitRawByte hhd w, ByteChunk.append_assoc,
        ByteChunk.ofBytes_append, List.singleton_append]

private theorem varNatBytes_lt128 {n : Nat} (h : n < 128) :
    varNatBytes n = [UInt8.ofNat n] := by
  unfold varNatBytes
  rw [varNatBytesAux_eq_of_lt (nat_lt_pow_div7 n) (fuel' := 1) (by omega)]
  simp [varNatBytesAux, h]

private theorem varNatBytes_ge128 {n : Nat} (h : 128 ≤ n) :
    varNatBytes n = UInt8.ofNat ((n &&& 127) + 128) :: varNatBytes (n >>> 7) := by
  have hnot : ¬ n < 128 := by omega
  unfold varNatBytes
  let f := max (n.log2 / 7) ((n >>> 7).log2 / 7 + 1)
  have hf1 : n < 2 ^ (7 * (f + 1)) :=
    Nat.lt_of_lt_of_le (nat_lt_pow_div7 n) (Nat.pow_le_pow_right (by decide) (by omega))
  have hf2 : n >>> 7 < 2 ^ (7 * f) :=
    Nat.lt_of_lt_of_le (nat_lt_pow_div7 _) (Nat.pow_le_pow_right (by decide) (by omega))
  have hlhs : varNatBytesAux (n.log2 / 7 + 1) n = varNatBytesAux (f + 1) n :=
    varNatBytesAux_eq_of_lt (nat_lt_pow_div7 n) hf1
  have hrhs : varNatBytesAux ((n >>> 7).log2 / 7 + 1) (n >>> 7) = varNatBytesAux f (n >>> 7) :=
    varNatBytesAux_eq_of_lt (nat_lt_pow_div7 _) hf2
  rw [hlhs, hrhs]
  simp [varNatBytesAux, hnot]

public theorem toChunk_emitVarNat (n : Nat) (w : ChunkWriter) :
    (emitVarNat n w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (varNatBytes n)) := by
  unfold emitVarNat
  by_cases h128 : n < 128
  · simp only [h128, ↓reduceIte, varNatBytes_lt128 h128]
    exact toChunk_emitRawByte (by omega) w
  · simp only [h128, ↓reduceIte]
    by_cases h16k : n < 16384
    · simp only [h16k, ↓reduceIte]
      have hge : 128 ≤ n := by omega
      have hlt2 : n >>> 7 < 128 := by rw [Nat.shiftRight_eq_div_pow]; omega
      rw [varNatBytes_ge128 hge, varNatBytes_lt128 hlt2]
      have hhd : ((n &&& 127) + 128) < 256 := by
        rw [land127_eq_mod128]; have := Nat.mod_lt n (by decide : 0 < 128); omega
      rw [toChunk_emitRawByte (by omega), toChunk_emitRawByte hhd w, ByteChunk.append_assoc,
        ByteChunk.ofBytes_append, List.singleton_append]
    · simp only [h16k, ↓reduceIte]
      exact emitVarNatAux_spec (n.log2 / 7 + 1) n (nat_lt_pow_div7 n) w

/-- Bounded forward LEB128 decoder. -/
@[expose] public def decodeVarNatAux : Nat → ByteArray → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, ba, pos, acc, shift =>
    match readByte ba pos with
    | none => none
    | some (b, pos1) =>
      let lo := (b.toNat &&& 127) <<< shift
      if b.toNat < 128 then
        some (acc + lo, pos1)
      else
        decodeVarNatAux fuel ba pos1 (acc + lo) (shift + 7)

/-- Read an unsigned LEB128 `Nat`. -/
@[expose] public def decodeVarNat (ba : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  decodeVarNatAux (ba.size - pos + 1) ba pos 0 0

private theorem varNatBytes_length_pos (n : Nat) : 0 < (varNatBytes n).length := by
  by_cases h128 : n < 128
  · simp [varNatBytes_lt128 h128]
  · rw [varNatBytes_ge128 (by omega)]; simp

private theorem decodeVarNatAux_spec :
    ∀ (fuel n acc shift : Nat) (ba : ByteArray) (pref suf : List UInt8),
      (varNatBytes n).length ≤ fuel →
      ba.data.toList = pref ++ varNatBytes n ++ suf →
      decodeVarNatAux fuel ba pref.length acc shift =
        some (acc + (n <<< shift), pref.length + (varNatBytes n).length)
  | 0, n, _, _, _, _, _, hle, _ => by
    have := varNatBytes_length_pos n; omega
  | fuel + 1, n, acc, shift, ba, pref, suf, hle, hba => by
    unfold decodeVarNatAux
    by_cases h128 : n < 128
    · rw [varNatBytes_lt128 h128] at hba ⊢
      rw [readByte_eq hba]
      have hbt : (UInt8.ofNat n).toNat = n := u8_toNat_ofNat_lt (by omega)
      have hand : n &&& 127 = n := by
        rw [land127_eq_mod128, Nat.mod_eq_of_lt h128]
      dsimp only
      rw [hbt, codec_ite_true_of h128, hand]
      rfl
    · have hge : 128 ≤ n := by omega
      have hge' : varNatBytes n =
          UInt8.ofNat ((n &&& 127) + 128) :: varNatBytes (n >>> 7) := varNatBytes_ge128 hge
      rw [hge'] at hba hle ⊢
      have hba' : ba.data.toList =
          pref ++ [UInt8.ofNat ((n &&& 127) + 128)] ++ (varNatBytes (n >>> 7) ++ suf) := by
        simpa [List.append_assoc] using hba
      rw [readByte_eq hba']
      have hmod : n % 128 < 128 := Nat.mod_lt n (by decide)
      have hhd_nat : (n &&& 127) + 128 = n % 128 + 128 := by rw [land127_eq_mod128]
      have hbt : (UInt8.ofNat ((n &&& 127) + 128)).toNat = n % 128 + 128 := by
        rw [hhd_nat, u8_toNat_ofNat_lt (by omega)]
      have hnot_lt : ¬ (n % 128 + 128) < 128 := by omega
      have hlow : (n % 128 + 128) &&& 127 = n % 128 := by
        rw [land127_eq_mod128, Nat.add_mod_right, Nat.mod_eq_of_lt hmod]
      have hlen_tail : (varNatBytes (n >>> 7)).length ≤ fuel := by
        simp only [List.length_cons] at hle; omega
      have hba_tail : ba.data.toList =
          (pref ++ [UInt8.ofNat ((n &&& 127) + 128)]) ++ varNatBytes (n >>> 7) ++ suf := by
        simpa [List.append_assoc] using hba
      dsimp only
      rw [hbt, codec_ite_false_of hnot_lt, hlow]
      have hrec := decodeVarNatAux_spec fuel (n >>> 7) (acc + ((n % 128) <<< shift)) (shift + 7)
        ba (pref ++ [UInt8.ofNat ((n &&& 127) + 128)]) suf hlen_tail hba_tail
      rw [List.length_append, List.length_singleton] at hrec
      rw [hrec]
      congr 2
      · simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        have hp : 2 ^ (shift + 7) = 128 * 2 ^ shift := by rw [Nat.pow_add, Nat.mul_comm]
        have hdm : n / 128 * 128 + n % 128 = n := by
          have := Nat.div_add_mod n 128
          omega
        calc
          (acc + n % 128 * 2 ^ shift) + (n / 128) * 2 ^ (shift + 7)
              = acc + (n % 128 * 2 ^ shift + n / 128 * (128 * 2 ^ shift)) := by
                  rw [hp, Nat.add_assoc]
          _ = acc + (n / 128 * 128 + n % 128) * 2 ^ shift := by
                  rw [Nat.add_comm (n % 128 * _), ← Nat.mul_assoc, ← Nat.add_mul]
          _ = acc + n * 2 ^ shift := by rw [hdm]
      · simp only [List.length_cons]
        omega

public theorem decodeVarNat_decodes : Decodes decodeVarNat varNatBytes := by
  intro n ba pref suf hba
  have hlen := ba_size_of_eq hba
  simp only [List.length_append] at hlen
  unfold decodeVarNat
  have h := decodeVarNatAux_spec (ba.size - pref.length + 1) n 0 0 ba pref suf (by omega) hba
  simpa using h

/-- Emit a literal `List UInt8` as a single `ByteChunk`. -/
@[expose] public def emitRawBytes (bs : List UInt8) (w : ChunkWriter) : ChunkWriter :=
  w.emitChunk (ByteChunk.ofBytes bs)

public theorem toChunk_emitRawBytes (bs : List UInt8) (w : ChunkWriter) :
    (emitRawBytes bs w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes bs) :=
  ChunkWriter.toChunk_emitChunk (ByteChunk.ofBytes bs) w

/-- Specification byte encoding of `String` (`varNat (utf8.length) ++ utf8`). -/
public def symBytes (s : Sym) : List UInt8 :=
  let bs := s.toByteArray.data.toList
  varNatBytes bs.length ++ bs

/-- Emit a symbol string via UTF-8 `ByteArray` (`0.09 ms` in kernel). -/
@[expose] public def emitSym (s : Sym) (w : ChunkWriter) : ChunkWriter :=
  let bs := s.toByteArray.data.toList
  let w1 := emitVarNat bs.length w
  emitRawBytes bs w1

public theorem toChunk_emitSym (s : Sym) (w : ChunkWriter) :
    (emitSym s w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (symBytes s)) := by
  unfold emitSym symBytes
  dsimp only
  rw [toChunk_emitRawBytes, toChunk_emitVarNat, ByteChunk.append_assoc, ByteChunk.ofBytes_append]

/-- Decode a length-prefixed UTF-8 symbol string. -/
@[expose] public def decodeSym (ba : ByteArray) (pos : Nat) : Option (Sym × Nat) := do
  let (len, pos1) ← decodeVarNat ba pos
  if pos1 + len ≤ ba.size then
    match String.fromUTF8? (ba.extract pos1 (pos1 + len)) with
    | some s => some (s, pos1 + len)
    | none => none
  else
    none

private theorem byteArray_extract_slice {ba : ByteArray} {pref bs suf : List UInt8}
    (hba : ba.data.toList = pref ++ bs ++ suf) :
    (ba.extract pref.length (pref.length + bs.length)).data.toList = bs := by
  simp only [ByteArray.extract, ByteArray.copySlice]
  simp only [ByteArray.empty, Array.toList_append, Array.toList_extract]
  rw [hba]
  simp [List.extract_eq_take_drop]

private theorem fromUTF8?_toByteArray (s : String) :
    String.fromUTF8? s.toByteArray = some s := by
  cases s
  simp [String.fromUTF8?, *]

public theorem decodeSym_decodes : Decodes decodeSym symBytes := by
  intro s ba pref suf hba
  unfold symBytes at hba ⊢; dsimp only at hba ⊢; unfold decodeSym
  rw [decodes_seq decodeVarNat_decodes s.toByteArray.data.toList.length _ ba pref suf hba]
  dsimp only
  have hlen := ba_size_of_eq hba
  simp only [List.length_append] at hlen
  have hle : (pref ++ varNatBytes s.toByteArray.data.toList.length).length +
      s.toByteArray.data.toList.length ≤ ba.size := by
    rw [List.length_append]; omega
  rw [codec_ite_true_of hle]
  have hba2 := hba_shift hba
  have hslice := byteArray_extract_slice hba2
  have hextr : ba.extract (pref ++ varNatBytes s.toByteArray.data.toList.length).length
      ((pref ++ varNatBytes s.toByteArray.data.toList.length).length +
        s.toByteArray.data.toList.length) = s.toByteArray := by
    cases he : ba.extract (pref ++ varNatBytes s.toByteArray.data.toList.length).length
        ((pref ++ varNatBytes s.toByteArray.data.toList.length).length +
          s.toByteArray.data.toList.length)
    cases htb : s.toByteArray
    rw [he, htb] at hslice
    congr 1; exact Array.ext' hslice
  rw [hextr, fromUTF8?_toByteArray]
  simp only [List.length_append, Nat.add_assoc]

/-- Specification byte encoding of fixed-width bit-packed immediate `Val t`. -/
public def immBytes (t : Ty) (v : Val t) : List UInt8 :=
  decodeBytesAux (toBits t v).toNat t.bytes

/-- Emit immediate `v : Val t` as a single fixed-length `ByteChunk` (`t.bytes` LE bytes). -/
@[expose] public def emitImm (t : Ty) (v : Val t) (w : ChunkWriter) : ChunkWriter :=
  w.emitChunk ⟨t.bytes, (toBits t v).toNat⟩

private theorem toNat_toBits_lt_pow_bytes (t : Ty) (v : Val t) :
    (toBits t v).toNat < 2 ^ (8 * t.bytes) :=
  Nat.lt_of_lt_of_le (toBits t v).isLt (Nat.pow_le_pow_right (by decide) (Ty.size_le_eight_bytes t))

private theorem ByteChunk_ofBytes_immBytes (t : Ty) (v : Val t) :
    ByteChunk.ofBytes (immBytes t v) = ⟨t.bytes, (toBits t v).toNat⟩ := by
  simp only [ByteChunk.ofBytes, immBytes, decodeBytesAux_length, littleEndian_decodeBytesAux_eq]
  congr 1; exact Nat.mod_eq_of_lt (toNat_toBits_lt_pow_bytes t v)

public theorem toChunk_emitImm (t : Ty) (v : Val t) (w : ChunkWriter) :
    (emitImm t v w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (immBytes t v)) := by
  unfold emitImm; rw [ByteChunk_ofBytes_immBytes]; exact ChunkWriter.toChunk_emitChunk _ w

/-- Read `len` little-endian bytes from `ba` at `pos`. -/
@[expose] public def readLENatAux : Nat → ByteArray → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, pos, acc, _ => some (acc, pos)
  | len + 1, ba, pos, acc, shift =>
    match readByte ba pos with
    | none => none
    | some (b, pos1) => readLENatAux len ba pos1 (acc + (b.toNat <<< shift)) (shift + 8)

private theorem readLENatAux_spec :
    ∀ (len x acc shift : Nat) (ba : ByteArray) (pref suf : List UInt8),
      ba.data.toList = pref ++ decodeBytesAux x len ++ suf →
      readLENatAux len ba pref.length acc shift =
        some (acc + ((x % 2 ^ (8 * len)) <<< shift), pref.length + len)
  | 0, x, acc, shift, ba, pref, suf, _ => by
    simp [readLENatAux, Nat.mod_one]
  | len + 1, x, acc, shift, ba, pref, suf, hba => by
    unfold readLENatAux
    unfold decodeBytesAux at hba
    have hba' : ba.data.toList =
        pref ++ [UInt8.ofNat (x % 256)] ++ (decodeBytesAux (x / 256) len ++ suf) := by
      simpa [List.append_assoc] using hba
    rw [readByte_eq hba']
    have hbt : (UInt8.ofNat (x % 256)).toNat = x % 256 :=
      u8_toNat_ofNat_lt (Nat.mod_lt x (by decide))
    have hba_tail : ba.data.toList =
        (pref ++ [UInt8.ofNat (x % 256)]) ++ decodeBytesAux (x / 256) len ++ suf := by
      simpa [List.append_assoc] using hba
    have hrec := readLENatAux_spec len (x / 256) (acc + ((x % 256) <<< shift)) (shift + 8)
      ba (pref ++ [UInt8.ofNat (x % 256)]) suf hba_tail
    rw [List.length_append, List.length_singleton] at hrec
    dsimp only; rw [hbt, hrec]
    congr 2
    · simp only [Nat.shiftLeft_eq]
      have hp : 2 ^ (shift + 8) = 256 * 2 ^ shift := by rw [Nat.pow_add, Nat.mul_comm]
      have hpow : 2 ^ (8 * (len + 1)) = 256 * 2 ^ (8 * len) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      have hrem : (x / 256) % 2 ^ (8 * len) = (x % (256 * 2 ^ (8 * len))) / 256 := by
        rw [Nat.mul_comm 256, Nat.mod_mul_left_div_self]
      have hm : (x % (256 * 2 ^ (8 * len))) % 256 = x % 256 :=
        Nat.mod_mod_of_dvd x ⟨2 ^ (8 * len), rfl⟩
      have hdm : (x % (256 * 2 ^ (8 * len))) / 256 * 256 + x % 256 =
          x % (256 * 2 ^ (8 * len)) := by
        have h := Nat.div_add_mod (x % (256 * 2 ^ (8 * len))) 256
        rw [hm] at h
        omega
      calc
        acc + x % 256 * 2 ^ shift + ((x / 256) % 2 ^ (8 * len)) * 2 ^ (shift + 8)
            = acc + (x % 256 * 2 ^ shift +
                ((x % (256 * 2 ^ (8 * len))) / 256) * (256 * 2 ^ shift)) := by
                rw [hrem, hp, Nat.add_assoc]
        _ = acc + ((x % (256 * 2 ^ (8 * len))) / 256 * 256 + x % 256) * 2 ^ shift := by
                rw [Nat.add_comm (x % 256 * _), ← Nat.mul_assoc, ← Nat.add_mul]
        _ = acc + (x % 2 ^ (8 * (len + 1))) * 2 ^ shift := by rw [hdm, hpow]
    · omega

/-- Decode a fixed-length bit-packed immediate `Val t`. -/
@[expose] public def decodeImm (t : Ty) (ba : ByteArray) (pos : Nat) : Option (Val t × Nat) := do
  let (n, pos1) ← readLENatAux t.bytes ba pos 0 0
  some (ofBits t (BitVec.ofNat t.size n), pos1)

public theorem decodeImm_decodes (t : Ty) : Decodes (decodeImm t) (immBytes t) := by
  intro v ba pref suf hba
  unfold decodeImm; unfold immBytes at hba ⊢
  rw [readLENatAux_spec t.bytes (toBits t v).toNat 0 0 ba pref suf hba]
  dsimp only [bind, Option.bind]
  rw [Nat.zero_add, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (toNat_toBits_lt_pow_bytes t v),
    BitVec.ofNat_toNat, BitVec.setWidth_eq, ofBits_toBits, decodeBytesAux_length]

/-! ## 4. `Fmt`, `Ty`, `List Ty`, `CmpOp`, `FCmpOp`, `Arg`, and `Tup (Arg K)` Codecs -/

@[expose] public def fmtToNat : Fmt → Nat
  | .h => 0 | .s => 1 | .d => 2 | .q => 3

public def fmtBytes (f : Fmt) : List UInt8 := [UInt8.ofNat (fmtToNat f)]

@[expose] public def emitFmt (f : Fmt) (w : ChunkWriter) : ChunkWriter :=
  w.emitRawByte (fmtToNat f)

public theorem toChunk_emitFmt (f : Fmt) (w : ChunkWriter) :
    (emitFmt f w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (fmtBytes f)) := by
  cases f <;> exact toChunk_emitRawByte (by decide) w

@[expose] public def decodeFmt (ba : ByteArray) (pos : Nat) : Option (Fmt × Nat) := do
  let (b, pos1) ← readByte ba pos
  match b.toNat with
  | 0 => some (.h, pos1)
  | 1 => some (.s, pos1)
  | 2 => some (.d, pos1)
  | 3 => some (.q, pos1)
  | _ => none

public theorem decodeFmt_decodes : Decodes decodeFmt fmtBytes := by
  intro f ba pref suf hba
  cases f <;> (unfold fmtBytes fmtToNat at hba ⊢; unfold decodeFmt; rw [readByte_eq hba]; rfl)

public def tyBytes : Ty → List UInt8
  | .bool => [UInt8.ofNat 0]
  | .bits n => [UInt8.ofNat 1] ++ varNatBytes n
  | .float f => [UInt8.ofNat 2] ++ fmtBytes f
  | .pair a b => [UInt8.ofNat 3] ++ tyBytes a ++ tyBytes b

@[expose] public def emitTy (t : Ty) (w : ChunkWriter) : ChunkWriter :=
  match t with
  | .bool => w.emitRawByte 0
  | .bits n => emitVarNat n (w.emitRawByte 1)
  | .float f => emitFmt f (w.emitRawByte 2)
  | .pair a b => emitTy b (emitTy a (w.emitRawByte 3))

public theorem toChunk_emitTy (t : Ty) (w : ChunkWriter) :
    (emitTy t w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (tyBytes t)) := by
  induction t generalizing w with
  | bool => exact toChunk_emitRawByte (by decide) w
  | bits n =>
    simp only [emitTy, tyBytes]
    rw [toChunk_emitVarNat, toChunk_emitRawByte (by decide) w, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
  | float f =>
    simp only [emitTy, tyBytes]
    rw [toChunk_emitFmt, toChunk_emitRawByte (by decide) w, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
  | pair a b iha ihb =>
    simp only [emitTy, tyBytes]
    rw [ihb, iha, toChunk_emitRawByte (by decide) w, ByteChunk.append_assoc,
      ByteChunk.append_assoc, ByteChunk.ofBytes_append, ByteChunk.ofBytes_append,
      List.append_assoc]

@[expose] public def decodeTyFuel : Nat → ByteArray → Nat → Option (Ty × Nat)
  | 0, _, _ => none
  | fuel + 1, ba, pos => do
    let (b, pos1) ← readByte ba pos
    match b.toNat with
    | 0 => some (.bool, pos1)
    | 1 =>
      let (n, pos2) ← decodeVarNat ba pos1
      some (.bits n, pos2)
    | 2 =>
      let (f, pos2) ← decodeFmt ba pos1
      some (.float f, pos2)
    | 3 =>
      let (a, pos2) ← decodeTyFuel fuel ba pos1
      let (b', pos3) ← decodeTyFuel fuel ba pos2
      some (.pair a b', pos3)
    | _ => none

/-- Decode a serialized `Ty`. -/
@[expose] public def decodeTy (ba : ByteArray) (pos : Nat) : Option (Ty × Nat) :=
  decodeTyFuel (ba.size - pos + 1) ba pos

private theorem decodeTyFuel_spec_ind (fuel : Nat) :
    ∀ (t : Ty) (ba : ByteArray) (pref suf : List UInt8),
      (tyBytes t).length ≤ fuel →
      ba.data.toList = pref ++ tyBytes t ++ suf →
      decodeTyFuel fuel ba pref.length = some (t, pref.length + (tyBytes t).length) := by
  induction fuel with
  | zero =>
    intro t _ _ _ hle _
    have : 0 < (tyBytes t).length := by cases t <;> simp [tyBytes]
    omega
  | succ fuel ih =>
    intro t ba pref suf hle hba
    unfold decodeTyFuel
    cases t with
    | bool => unfold tyBytes at hba ⊢; rw [readByte_eq hba]; rfl
    | bits n =>
      unfold tyBytes at hba ⊢
      rw [decodes_byte_seq 1 _ ba pref suf hba]; dsimp only
      rw [u8_toNat_ofNat_lt (by decide)]; simp only
      rw [decodes_tail decodeVarNat_decodes n ba (pref ++ [UInt8.ofNat 1]) suf (hba_shift hba)]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | float f =>
      unfold tyBytes at hba ⊢
      rw [decodes_byte_seq 2 _ ba pref suf hba]; dsimp only
      rw [u8_toNat_ofNat_lt (by decide)]; simp only
      rw [decodes_tail decodeFmt_decodes f ba (pref ++ [UInt8.ofNat 2]) suf (hba_shift hba)]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | pair a b =>
      unfold tyBytes at hba hle ⊢
      have hba' : ba.data.toList =
          pref ++ ([UInt8.ofNat 3] ++ (tyBytes a ++ tyBytes b)) ++ suf := by
        simpa [List.append_assoc] using hba
      rw [decodes_byte_seq 3 _ ba pref suf hba']; dsimp only
      rw [u8_toNat_ofNat_lt (by decide)]; simp only
      simp only [List.length_append, List.length_singleton] at hle
      have hba1 := hba_shift hba'
      have hpa : ba.data.toList =
          (pref ++ [UInt8.ofNat 3]) ++ tyBytes a ++ (tyBytes b ++ suf) := by
        simpa [List.append_assoc] using hba1
      rw [ih a ba (pref ++ [UInt8.ofNat 3]) (tyBytes b ++ suf) (by omega) hpa]
      dsimp only [bind, Option.bind]
      have hpb : ba.data.toList =
          ((pref ++ [UInt8.ofNat 3]) ++ tyBytes a) ++ tyBytes b ++ suf := by
        simpa [List.append_assoc] using hba1
      have hb_eq := ih b ba ((pref ++ [UInt8.ofNat 3]) ++ tyBytes a) suf (by omega) hpb
      rw [List.length_append] at hb_eq
      rw [hb_eq]
      simp only [List.length_append, List.length_singleton, Nat.add_assoc]

public theorem decodeTy_decodes : Decodes decodeTy tyBytes := by
  intro t ba pref suf hba
  have hlen := ba_size_of_eq hba
  simp only [List.length_append] at hlen
  exact decodeTyFuel_spec_ind (ba.size - pref.length + 1) t ba pref suf (by omega) hba

public def tyListBytes (ts : List Ty) : List UInt8 :=
  varNatBytes ts.length ++ (ts.map tyBytes).flatten

@[expose] public def emitTyListElems : List Ty → ChunkWriter → ChunkWriter
  | [], w => w
  | t :: rest, w => emitTyListElems rest (emitTy t w)

@[expose] public def emitTyList (ts : List Ty) (w : ChunkWriter) : ChunkWriter :=
  emitTyListElems ts (emitVarNat ts.length w)

private theorem toChunk_emitTyListElems (ts : List Ty) (w : ChunkWriter) :
    (emitTyListElems ts w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (ts.map tyBytes).flatten) := by
  induction ts generalizing w with
  | nil =>
    simp only [emitTyListElems, List.map_nil, List.flatten_nil, ByteChunk.ofBytes_nil]
    exact (ByteChunk.append_empty w.toChunk).symm
  | cons t rest ih =>
    simp only [emitTyListElems, List.map_cons, List.flatten_cons]
    rw [ih (emitTy t w), toChunk_emitTy, ByteChunk.append_assoc, ByteChunk.ofBytes_append]

public theorem toChunk_emitTyList (ts : List Ty) (w : ChunkWriter) :
    (emitTyList ts w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (tyListBytes ts)) := by
  unfold emitTyList tyListBytes
  rw [toChunk_emitTyListElems, toChunk_emitVarNat, ByteChunk.append_assoc, ByteChunk.ofBytes_append]

@[expose] public def decodeTyListAux : Nat → ByteArray → Nat → List Ty → Option (List Ty × Nat)
  | 0, _, pos, acc => some (acc.reverse, pos)
  | k + 1, ba, pos, acc => do
    let (t, pos1) ← decodeTy ba pos
    decodeTyListAux k ba pos1 (t :: acc)

/-- Decode a length-prefixed `List Ty`. -/
@[expose] public def decodeTyList (ba : ByteArray) (pos : Nat) : Option (List Ty × Nat) := do
  let (len, pos1) ← decodeVarNat ba pos
  decodeTyListAux len ba pos1 []

private theorem decodeTyListAux_spec :
    ∀ (ts acc : List Ty) (ba : ByteArray) (pref suf : List UInt8),
      ba.data.toList = pref ++ (ts.map tyBytes).flatten ++ suf →
      decodeTyListAux ts.length ba pref.length acc =
        some (acc.reverse ++ ts, pref.length + (ts.map tyBytes).flatten.length)
  | [], acc, ba, pref, suf, _ => by simp [decodeTyListAux]
  | t :: rest, acc, ba, pref, suf, hba => by
    simp only [List.length_cons, List.map_cons, List.flatten_cons] at hba ⊢
    unfold decodeTyListAux
    rw [decodes_seq decodeTy_decodes t _ ba pref suf hba]; dsimp only
    have hrec := decodeTyListAux_spec rest (t :: acc) ba (pref ++ tyBytes t) suf (hba_shift hba)
    rw [hrec]
    simp only [List.length_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_assoc]

public theorem decodeTyList_decodes : Decodes decodeTyList tyListBytes := by
  intro ts ba pref suf hba
  unfold tyListBytes at hba ⊢; unfold decodeTyList
  rw [decodes_seq decodeVarNat_decodes ts.length _ ba pref suf hba]; dsimp only
  have hrec := decodeTyListAux_spec ts [] ba (pref ++ varNatBytes ts.length) suf (hba_shift hba)
  rw [hrec]
  simp only [List.reverse_nil, List.nil_append, List.length_append, Nat.add_assoc]

@[expose] public def cmpOpToNat : CmpOp → Nat
  | .eq => 0 | .ne => 1 | .ult => 2 | .ule => 3 | .ugt => 4
  | .uge => 5 | .slt => 6 | .sle => 7 | .sgt => 8 | .sge => 9

@[expose] public def fcmpOpToNat : FCmpOp → Nat
  | .eq => 0 | .ne => 1 | .lt => 2 | .le => 3
  | .gt => 4 | .ge => 5 | .ord => 6 | .uno => 7

@[expose] public def decodeCmpOp : Nat → Option CmpOp
  | 0 => some .eq | 1 => some .ne | 2 => some .ult | 3 => some .ule | 4 => some .ugt
  | 5 => some .uge | 6 => some .slt | 7 => some .sle | 8 => some .sgt | 9 => some .sge
  | _ => none

@[expose] public def decodeFCmpOp : Nat → Option FCmpOp
  | 0 => some .eq | 1 => some .ne | 2 => some .lt | 3 => some .le
  | 4 => some .gt | 5 => some .ge | 6 => some .ord | 7 => some .uno
  | _ => none

public def argBytes {t : Ty} : Arg K t → List UInt8
  | .var i => [UInt8.ofNat 0] ++ varNatBytes i
  | .imm c => [UInt8.ofNat 1] ++ immBytes t c

@[expose] public def emitArg {t : Ty} : Arg K t → ChunkWriter → ChunkWriter
  | .var i, w => emitVarNat i (w.emitRawByte 0)
  | .imm c, w => emitImm t c (w.emitRawByte 1)

public theorem toChunk_emitArg {t : Ty} (a : Arg K t) (w : ChunkWriter) :
    (emitArg a w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (argBytes a)) := by
  cases a with
  | var i =>
    simp only [emitArg, argBytes]
    rw [toChunk_emitVarNat, toChunk_emitRawByte (by decide) w, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
  | imm c =>
    simp only [emitArg, argBytes]
    rw [toChunk_emitImm, toChunk_emitRawByte (by decide) w, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]

@[expose] public def decodeArg (t : Ty) (ba : ByteArray) (pos : Nat) : Option (Arg K t × Nat) := do
  let (tag, pos1) ← readByte ba pos
  match tag.toNat with
  | 0 =>
    let (i, pos2) ← decodeVarNat ba pos1
    some (.var i, pos2)
  | 1 =>
    let (c, pos2) ← decodeImm t ba pos1
    some (.imm c, pos2)
  | _ => none

public theorem decodeArg_decodes (t : Ty) : Decodes (decodeArg t) (@argBytes t) := by
  intro a ba pref suf hba
  cases a with
  | var i =>
    unfold argBytes at hba ⊢; dsimp only at hba ⊢; unfold decodeArg
    rw [decodes_byte_seq 0 _ ba pref suf hba]; dsimp only
    rw [u8_toNat_ofNat_lt (by decide)]; simp only
    rw [decodes_tail decodeVarNat_decodes i ba (pref ++ [UInt8.ofNat 0]) suf (hba_shift hba)]
    simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
  | imm c =>
    unfold argBytes at hba ⊢; dsimp only at hba ⊢; unfold decodeArg
    rw [decodes_byte_seq 1 _ ba pref suf hba]; dsimp only
    rw [u8_toNat_ofNat_lt (by decide)]; simp only
    rw [decodes_tail (decodeImm_decodes t) c ba (pref ++ [UInt8.ofNat 1]) suf (hba_shift hba)]
    simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]

public def argsBytes : {ts : List Ty} → Tup (Arg K) ts → List UInt8
  | [], () => []
  | _ :: _, (a, as) => argBytes a ++ argsBytes as

@[expose] public def emitArgs : {ts : List Ty} → Tup (Arg K) ts → ChunkWriter → ChunkWriter
  | [], (), w => w
  | _ :: _, (a, as), w => emitArgs as (emitArg a w)

public theorem toChunk_emitArgs :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (w : ChunkWriter) →
    (emitArgs args w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (argsBytes args))
  | [], (), w => by
    simp only [emitArgs, argsBytes, ByteChunk.ofBytes_nil]
    exact (ByteChunk.append_empty w.toChunk).symm
  | _ :: _, (a, as), w => by
    simp only [emitArgs, argsBytes]
    rw [toChunk_emitArgs as (emitArg a w), toChunk_emitArg, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]

@[expose] public def decodeArgs :
    (ts : List Ty) → ByteArray → Nat → Option (Tup (Arg K) ts × Nat)
  | [], _, pos => some ((), pos)
  | t :: rest, ba, pos => do
    let (a, pos1) ← decodeArg t ba pos
    let (as, pos2) ← decodeArgs rest ba pos1
    some ((a, as), pos2)

public theorem decodeArgs_decodes : (ts : List Ty) → Decodes (decodeArgs ts) (@argsBytes ts)
  | [], (), _, _, _, _ => by simp [decodeArgs, argsBytes]
  | t :: rest, (a, as), ba, pref, suf, hba => by
    unfold argsBytes at hba ⊢; unfold decodeArgs
    rw [decodes_seq (decodeArg_decodes t) a _ ba pref suf hba]; dsimp only
    rw [decodes_tail (decodeArgs_decodes rest) as ba (pref ++ argBytes a) suf (hba_shift hba)]
    simp only [bind, Option.bind, List.length_append, Nat.add_assoc]

end LeanQbe.T.Native
