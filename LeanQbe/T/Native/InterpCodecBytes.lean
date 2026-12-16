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
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Native

open LeanQbe.T

public theorem codec_ite_true_of {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a :=
  ite_eq_left h

public theorem codec_ite_false_of {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b :=
  ite_eq_right h

public theorem codec_dite_true_of {α : Type} {c : Prop} [Decidable c]
    {f : c → α} {g : ¬c → α} (h : c) : (if h' : c then f h' else g h') = f h :=
  dite_eq_left h

public theorem codec_dite_false_of {α : Type} {c : Prop} [Decidable c]
    {f : c → α} {g : ¬c → α} (h : ¬c) : (if h' : c then f h' else g h') = g h :=
  dite_eq_right h

public theorem u8_toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 :=
  BitVec.toNat_ofNat n 8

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

@[inline] private def decEqByteField {γ α : Type} [DecidableEq α] (p : γ → α) {a b : γ}
    (k : p a = p b → Decidable (a = b)) : Decidable (a = b) :=
  if h : p a = p b then k h else isFalse fun hab => h (congrArg p hab)

public instance : Inhabited ByteChunk := ⟨⟨0, 0⟩⟩

public def ByteChunk.beq (a b : ByteChunk) : Bool :=
  a.len == b.len && a.val == b.val

public instance : BEq ByteChunk := ⟨ByteChunk.beq⟩

public def ByteChunk.decEq (a b : ByteChunk) : Decidable (a = b) :=
  ByteChunk.casesOn a fun a1 a2 => ByteChunk.casesOn b fun b1 b2 =>
    decEqByteField ByteChunk.len fun (h1 : a1 = b1) =>
    decEqByteField ByteChunk.val fun (h2 : a2 = b2) => isTrue (h1 ▸ h2 ▸ rfl)

public instance : DecidableEq ByteChunk := ByteChunk.decEq

public def ByteChunk.reprPrec (c : ByteChunk) (_ : Nat) : Std.Format :=
  .text ("ByteChunk(len=" ++ toString c.len ++ ",val=" ++ toString c.val ++ ")")

public instance : Repr ByteChunk := ⟨ByteChunk.reprPrec⟩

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
  cases c with
  | mk l v =>
    dsimp only [ByteChunk.append, ByteChunk.empty]
    rw [Nat.zero_add, Nat.mul_zero, Nat.shiftLeft_zero, Nat.zero_add]

public theorem ByteChunk.append_empty (c : ByteChunk) :
    ByteChunk.append c ByteChunk.empty = c := by
  cases c with
  | mk l v =>
    dsimp only [ByteChunk.append, ByteChunk.empty]
    rw [Nat.add_zero, Nat.zero_shiftLeft, Nat.add_zero]

public theorem ByteChunk.append_assoc (a b c : ByteChunk) :
    ByteChunk.append (ByteChunk.append a b) c = ByteChunk.append a (ByteChunk.append b c) := by
  dsimp only [ByteChunk.append]
  have h1 : a.len + b.len + c.len = a.len + (b.len + c.len) := Nat.add_assoc _ _ _
  have h2 : a.val + (b.val <<< (8 * a.len)) + (c.val <<< (8 * (a.len + b.len))) =
      a.val + ((b.val + (c.val <<< (8 * b.len))) <<< (8 * a.len)) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.mul_add, Nat.pow_add, Nat.add_mul, Nat.add_assoc, Nat.mul_assoc,
      Nat.mul_comm (2 ^ (8 * a.len)) (2 ^ (8 * b.len))]
  exact congr (congrArg ByteChunk.mk h1) h2

public theorem ByteChunk.ofBytes_append (xs ys : List UInt8) :
    ByteChunk.append (ByteChunk.ofBytes xs) (ByteChunk.ofBytes ys) =
      ByteChunk.ofBytes (xs ++ ys) := by
  dsimp only [ByteChunk.append, ByteChunk.ofBytes]
  rw [List.length_append, littleEndian_append, Nat.shiftLeft_eq, Nat.mul_comm]

public theorem ByteChunk.finish_ofBytes (bs : List UInt8) :
    (ByteChunk.ofBytes bs).finish = encodeBytes bs := by
  dsimp only [ByteChunk.finish, ByteChunk.ofBytes, encodeBytes]
  rw [Nat.shiftLeft_eq, Nat.one_mul]

/-- Binary-carry balanced chunk accumulator (`O(N log N)` total shift work in kernel & runtime). -/
public abbrev ChunkWriter := List (Option ByteChunk)

/-- Empty chunk writer. -/
@[expose] public def ChunkWriter.empty : ChunkWriter := []

/-- Push one `ByteChunk` onto the balanced binary-carry tree on the right. -/
@[expose] public def ChunkWriter.emitChunk (c : ByteChunk) (w : ChunkWriter) : ChunkWriter :=
  List.casesOn w [some c] fun hd rest =>
    Option.casesOn hd (some c :: rest) fun a => none :: emitChunk (ByteChunk.append a c) rest

/-- Fold the carry stack into a single `ByteChunk`. -/
@[expose] public def ChunkWriter.foldStack (acc : ByteChunk) (w : ChunkWriter) : ByteChunk :=
  w.foldl (fun acc opt => Option.casesOn opt acc fun a => ByteChunk.append a acc) acc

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
public def ChunkWriter.emitU8 (b : UInt8) (w : ChunkWriter) : ChunkWriter :=
  w.emitChunk ⟨1, b.toNat⟩

private theorem foldStack_append_rhs (w : ChunkWriter) (rhs : ByteChunk) :
    ChunkWriter.foldStack rhs w = ByteChunk.append (ChunkWriter.toChunk w) rhs := by
  dsimp only [ChunkWriter.toChunk]
  induction w generalizing rhs with
  | nil => exact (ByteChunk.empty_append rhs).symm
  | cons hd rest ih =>
    cases hd with
    | none => exact ih rhs
    | some a =>
      change ChunkWriter.foldStack (ByteChunk.append a rhs) rest =
        ByteChunk.append (ChunkWriter.foldStack (ByteChunk.append a ByteChunk.empty) rest) rhs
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
      change ChunkWriter.foldStack rhs (ChunkWriter.emitChunk (ByteChunk.append a c) rest) =
        ChunkWriter.foldStack (ByteChunk.append a (ByteChunk.append c rhs)) rest
      rw [ih (ByteChunk.append a c) rhs, ByteChunk.append_assoc]

public theorem ChunkWriter.toChunk_emitChunk (c : ByteChunk) (w : ChunkWriter) :
    (w.emitChunk c).toChunk = ByteChunk.append w.toChunk c := by
  dsimp only [ChunkWriter.toChunk]
  rw [foldStack_emitChunk, ByteChunk.append_empty, foldStack_append_rhs]
  rfl

public theorem foldl_append_eq (init : ByteChunk) (xs : List ByteChunk) :
    xs.foldl ByteChunk.append init =
      ByteChunk.append init (xs.foldl ByteChunk.append ByteChunk.empty) := by
  induction xs generalizing init with
  | nil => exact (ByteChunk.append_empty init).symm
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (ByteChunk.append init x),
      ih (ByteChunk.append ByteChunk.empty x), ByteChunk.empty_append, ByteChunk.append_assoc]

/-- Merge a list of `ByteChunk`s via balanced binary-carry folding (for PR-4 sharding). -/
@[expose] public def mergeChunkList (cs : List ByteChunk) (w : ChunkWriter) : ChunkWriter :=
  cs.foldl (fun acc c => acc.emitChunk c) w

public theorem toChunk_mergeChunkList (cs : List ByteChunk) (w : ChunkWriter) :
    (mergeChunkList cs w).toChunk =
      ByteChunk.append w.toChunk (cs.foldl ByteChunk.append ByteChunk.empty) := by
  induction cs generalizing w with
  | nil => exact (ByteChunk.append_empty w.toChunk).symm
  | cons c rest ih =>
    dsimp only [mergeChunkList, List.foldl_cons] at ih ⊢
    rw [ih (w.emitChunk c), ChunkWriter.toChunk_emitChunk, ByteChunk.append_assoc,
      ← foldl_append_eq c rest, ByteChunk.empty_append]

public theorem toChunk_emitRawByte {b : Nat} (hb : b < 256) (w : ChunkWriter) :
    (w.emitRawByte b).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes [UInt8.ofNat b]) := by
  dsimp only [ChunkWriter.emitRawByte]
  rw [ChunkWriter.toChunk_emitChunk]
  dsimp only [ByteChunk.ofBytes, littleEndian]
  rw [Nat.mul_zero, Nat.add_zero, u8_toNat_ofNat_lt hb]
  rfl

/-! ## 2. Compositional Forward Byte Parsing Contract (`Decodes`) -/

/-- Read one byte at `pos` from `ba`. -/
@[expose] public def readByte (ba : ByteArray) (pos : Nat) : Option (UInt8 × Nat) :=
  if h : pos < ba.size then some (ba[pos], pos + 1) else none

public theorem readByte_eq {ba : ByteArray} {pref suf : List UInt8} {b : UInt8}
    (hba : ba.data.toList = pref ++ [b] ++ suf) :
    readByte ba pref.length = some (b, pref.length + 1) := by
  have hlen := ba_size_of_eq hba
  have hlt : pref.length < ba.size := by
    rw [hlen, List.length_append, List.length_append, List.length_singleton]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  dsimp only [readByte]
  rw [codec_dite_true_of hlt]
  have hget : ba[pref.length] = b := by
    change ba.data[pref.length] = b
    have hlt' : pref.length < ba.data.toList.length := Array.length_toList.symm ▸ hlt
    have hlst : ba.data.toList[pref.length]'hlt' = b := by
      have hba' : ba.data.toList = pref ++ (b :: suf) := by
        rw [hba, List.append_assoc, List.singleton_append]
      have hlt2 : pref.length < (pref ++ (b :: suf)).length := hba' ▸ hlt'
      have hidx : (pref ++ (b :: suf))[pref.length]'hlt2 = b := by
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
      exact (List.getElem_of_eq hba' hlt').trans hidx
    exact (Array.getElem_toList hlt').symm.trans hlst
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
  rw [List.append_assoc pref bs₁ bs₂]
  exact h

public theorem decodes_seq {α β : Type}
    {p : ByteArray → Nat → Option (α × Nat)} {enc : α → List UInt8}
    (hp : Decodes p enc) (x : α) (bs₂ : List UInt8)
    (ba : ByteArray) (pref suf : List UInt8)
    (hba : ba.data.toList = pref ++ (enc x ++ bs₂) ++ suf)
    (k : α × Nat → Option β) :
    (p ba pref.length >>= k) =
      k (x, (pref ++ enc x).length) := by
  have h1 : ba.data.toList = pref ++ enc x ++ (bs₂ ++ suf) := by
    rw [hba, List.append_assoc, List.append_assoc, List.append_assoc]
  rw [hp x ba pref (bs₂ ++ suf) h1]
  dsimp only [bind, Option.bind]
  rw [List.length_append]

public theorem decodes_byte_seq {β : Type} (b : Nat) (bs₂ : List UInt8)
    (ba : ByteArray) (pref suf : List UInt8)
    (hba : ba.data.toList = pref ++ ([UInt8.ofNat b] ++ bs₂) ++ suf)
    (k : UInt8 × Nat → Option β) :
    (readByte ba pref.length >>= k) =
      k (UInt8.ofNat b, (pref ++ [UInt8.ofNat b]).length) := by
  have h1 : ba.data.toList = pref ++ [UInt8.ofNat b] ++ (bs₂ ++ suf) := by
    rw [hba, List.append_assoc, List.append_assoc, List.append_assoc]
  rw [readByte_eq h1]
  dsimp only [bind, Option.bind]
  rw [List.length_append, List.length_singleton]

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
@[expose] public def emitVarNatAux (fuel n : Nat) (w : ChunkWriter) : ChunkWriter :=
  Nat.casesOn fuel (w.emitRawByte (n &&& 127)) fun f =>
    if n < 128 then w.emitRawByte n
    else emitVarNatAux f (n >>> 7) (w.emitRawByte ((n &&& 127) + 128))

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
  · subst hn; exact Nat.pos_of_ne_zero (by decide)
  · have hhi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have hmod : n.log2 % 7 < 7 := Nat.mod_lt n.log2 (by decide)
    have hdm : 7 * (n.log2 / 7) + n.log2 % 7 = n.log2 := Nat.div_add_mod n.log2 7
    have hexp : n.log2 + 1 ≤ 7 * (n.log2 / 7 + 1) := by
      have h1 : 7 * (n.log2 / 7) + (n.log2 % 7 + 1) ≤ 7 * (n.log2 / 7) + 7 :=
        Nat.add_le_add_left hmod _
      rw [← Nat.add_assoc, hdm] at h1
      rw [Nat.mul_add, Nat.mul_one]
      exact h1
    exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hexp)

private theorem land127_eq_mod128 (n : Nat) : n &&& 127 = n % 128 := by
  rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem shr7_lt_pow {n fuel : Nat} (hn : n < 2 ^ (7 * (fuel + 1))) :
    n >>> 7 < 2 ^ (7 * fuel) := by
  rw [Nat.shiftRight_eq_div_pow]
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm] at hn
  exact Nat.div_lt_of_lt_mul hn

private theorem varNatBytesAux_eq_of_lt {fuel n : Nat} (hn : n < 2 ^ (7 * fuel)) :
    ∀ {fuel' : Nat}, n < 2 ^ (7 * fuel') → varNatBytesAux fuel n = varNatBytesAux fuel' n := by
  induction fuel generalizing n with
  | zero =>
    intro fuel' _
    rw [Nat.mul_zero, Nat.pow_zero] at hn
    cases Nat.lt_one_iff.mp hn
    cases fuel' <;> rfl
  | succ fuel ih =>
    intro fuel' hn'
    cases fuel' with
    | zero =>
      rw [Nat.mul_zero, Nat.pow_zero] at hn'
      cases Nat.lt_one_iff.mp hn'
      rfl
    | succ fuel' =>
      by_cases h128 : n < 128
      · dsimp only [varNatBytesAux]; rw [ite_eq_left h128, ite_eq_left h128]
      · dsimp only [varNatBytesAux]; rw [ite_eq_right h128, ite_eq_right h128]
        exact congrArg (_ :: ·) (ih (shr7_lt_pow hn) (shr7_lt_pow hn'))

private theorem emitVarNatAux_spec (fuel n : Nat) (hn : n < 2 ^ (7 * fuel)) (w : ChunkWriter) :
    (emitVarNatAux fuel n w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (varNatBytesAux fuel n)) := by
  induction fuel generalizing n w with
  | zero =>
    rw [Nat.mul_zero, Nat.pow_zero] at hn
    cases Nat.lt_one_iff.mp hn
    exact toChunk_emitRawByte (by decide) w
  | succ fuel ih =>
    dsimp only [emitVarNatAux, varNatBytesAux]
    by_cases h128 : n < 128
    · rw [ite_eq_left h128, ite_eq_left h128]
      exact toChunk_emitRawByte (Nat.lt_of_lt_of_le h128 (by decide)) w
    · rw [ite_eq_right h128, ite_eq_right h128]
      have hhd : ((n &&& 127) + 128) < 256 := by
        rw [land127_eq_mod128]
        exact Nat.add_lt_add_right (Nat.mod_lt n (by decide)) 128
      rw [ih (n >>> 7) (shr7_lt_pow hn) _, toChunk_emitRawByte hhd w, ByteChunk.append_assoc,
        ByteChunk.ofBytes_append, List.singleton_append]

private theorem varNatBytes_lt128 {n : Nat} (h : n < 128) :
    varNatBytes n = [UInt8.ofNat n] := by
  dsimp only [varNatBytes]
  rw [varNatBytesAux_eq_of_lt (nat_lt_pow_div7 n) (fuel' := 1) h]
  dsimp only [varNatBytesAux]
  exact ite_eq_left h

private theorem varNatBytes_ge128 {n : Nat} (h : 128 ≤ n) :
    varNatBytes n = UInt8.ofNat ((n &&& 127) + 128) :: varNatBytes (n >>> 7) := by
  have hnot : ¬ n < 128 := Nat.not_lt.mpr h
  dsimp only [varNatBytes]
  let f := max (n.log2 / 7) ((n >>> 7).log2 / 7 + 1)
  have hf1 : n < 2 ^ (7 * (f + 1)) :=
    Nat.lt_of_lt_of_le (nat_lt_pow_div7 n)
      (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 7 (Nat.succ_le_succ (Nat.le_max_left _ _))))
  have hf2 : n >>> 7 < 2 ^ (7 * f) :=
    Nat.lt_of_lt_of_le (nat_lt_pow_div7 _)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 7 (Nat.le_max_right _ _)))
  rw [varNatBytesAux_eq_of_lt (nat_lt_pow_div7 n) hf1,
    varNatBytesAux_eq_of_lt (nat_lt_pow_div7 _) hf2]
  dsimp only [varNatBytesAux]
  exact ite_eq_right hnot

public theorem toChunk_emitVarNat (n : Nat) (w : ChunkWriter) :
    (emitVarNat n w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (varNatBytes n)) := by
  dsimp only [emitVarNat]
  by_cases h128 : n < 128
  · rw [ite_eq_left h128, varNatBytes_lt128 h128]
    exact toChunk_emitRawByte (Nat.lt_of_lt_of_le h128 (by decide)) w
  · rw [ite_eq_right h128]
    by_cases h16k : n < 16384
    · rw [ite_eq_left h16k]
      have hge : 128 ≤ n := Nat.le_of_not_lt h128
      have hlt2 : n >>> 7 < 128 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul h16k
      rw [varNatBytes_ge128 hge, varNatBytes_lt128 hlt2]
      have hhd : ((n &&& 127) + 128) < 256 := by
        rw [land127_eq_mod128]
        exact Nat.add_lt_add_right (Nat.mod_lt n (by decide)) 128
      rw [toChunk_emitRawByte (Nat.lt_of_lt_of_le hlt2 (by decide)), toChunk_emitRawByte hhd w,
        ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.singleton_append]
    · rw [ite_eq_right h16k]
      exact emitVarNatAux_spec (n.log2 / 7 + 1) n (nat_lt_pow_div7 n) w

/-- Bounded forward LEB128 decoder. -/
@[expose] public def decodeVarNatAux (fuel : Nat) (ba : ByteArray) (pos acc shift : Nat) :
    Option (Nat × Nat) :=
  Nat.casesOn fuel none fun f =>
    Option.casesOn (readByte ba pos) none fun bp =>
      let lo := (bp.1.toNat &&& 127) <<< shift
      if bp.1.toNat < 128 then some (acc + lo, bp.2)
      else decodeVarNatAux f ba bp.2 (acc + lo) (shift + 7)

/-- Read an unsigned LEB128 `Nat`. -/
@[expose] public def decodeVarNat (ba : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  decodeVarNatAux (ba.size - pos + 1) ba pos 0 0

private theorem varNatBytes_length_pos (n : Nat) : 0 < (varNatBytes n).length := by
  by_cases h128 : n < 128
  · rw [varNatBytes_lt128 h128]; exact Nat.zero_lt_one
  · rw [varNatBytes_ge128 (Nat.le_of_not_lt h128)]; exact Nat.zero_lt_succ _

private theorem decodeVarNatAux_spec :
    ∀ (fuel n acc shift : Nat) (ba : ByteArray) (pref suf : List UInt8),
      (varNatBytes n).length ≤ fuel →
      ba.data.toList = pref ++ varNatBytes n ++ suf →
      decodeVarNatAux fuel ba pref.length acc shift =
        some (acc + (n <<< shift), pref.length + (varNatBytes n).length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n _ _ _ _ _ hle _
    exact absurd (Nat.lt_of_lt_of_le (varNatBytes_length_pos n) hle) (Nat.lt_irrefl 0)
  | succ fuel ih =>
    intro n acc shift ba pref suf hle hba
    dsimp only [decodeVarNatAux]
    by_cases h128 : n < 128
    · rw [varNatBytes_lt128 h128] at hba ⊢
      rw [readByte_eq hba]
      have hbt : (UInt8.ofNat n).toNat = n :=
        u8_toNat_ofNat_lt (Nat.lt_of_lt_of_le h128 (by decide))
      have hand : n &&& 127 = n := by rw [land127_eq_mod128, Nat.mod_eq_of_lt h128]
      dsimp only
      rw [hbt, codec_ite_true_of h128, hand]
      rfl
    · have hge' : varNatBytes n =
          UInt8.ofNat ((n &&& 127) + 128) :: varNatBytes (n >>> 7) :=
        varNatBytes_ge128 (Nat.le_of_not_lt h128)
      rw [hge'] at hba hle ⊢
      have hba' : ba.data.toList =
          pref ++ [UInt8.ofNat ((n &&& 127) + 128)] ++ (varNatBytes (n >>> 7) ++ suf) := by
        rw [hba, List.append_assoc, List.append_assoc, List.singleton_append, List.cons_append]
      rw [readByte_eq hba']
      have hmod : n % 128 < 128 := Nat.mod_lt n (by decide)
      have hhd_nat : (n &&& 127) + 128 = n % 128 + 128 := by rw [land127_eq_mod128]
      have hbt : (UInt8.ofNat ((n &&& 127) + 128)).toNat = n % 128 + 128 := by
        rw [hhd_nat, u8_toNat_ofNat_lt (Nat.add_lt_add_right hmod 128)]
      have hnot_lt : ¬ (n % 128 + 128) < 128 := Nat.not_lt.mpr (Nat.le_add_left 128 _)
      have hlow : (n % 128 + 128) &&& 127 = n % 128 := by
        rw [land127_eq_mod128, Nat.add_mod_right, Nat.mod_eq_of_lt hmod]
      have hlen_tail : (varNatBytes (n >>> 7)).length ≤ fuel := by
        rw [List.length_cons] at hle
        exact Nat.le_of_succ_le_succ hle
      have hba_tail : ba.data.toList =
          (pref ++ [UInt8.ofNat ((n &&& 127) + 128)]) ++ varNatBytes (n >>> 7) ++ suf := by
        rw [List.append_assoc pref [UInt8.ofNat _], List.singleton_append]
        exact hba
      dsimp only
      rw [hbt, codec_ite_false_of hnot_lt, hlow]
      have hrec := ih (n >>> 7) (acc + ((n % 128) <<< shift)) (shift + 7)
        ba (pref ++ [UInt8.ofNat ((n &&& 127) + 128)]) suf hlen_tail hba_tail
      rw [List.length_append, List.length_singleton] at hrec
      rw [hrec]
      congr 2
      · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        have hp : 2 ^ (shift + 7) = 128 * 2 ^ shift := by rw [Nat.pow_add, Nat.mul_comm]
        have hdm : n / 128 * 128 + n % 128 = n := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod n 128
        calc
          (acc + n % 128 * 2 ^ shift) + (n / 128) * 2 ^ (shift + 7)
              = acc + (n % 128 * 2 ^ shift + n / 128 * (128 * 2 ^ shift)) := by
                  rw [hp, Nat.add_assoc]
          _ = acc + (n / 128 * 128 + n % 128) * 2 ^ shift := by
                  rw [Nat.add_comm (n % 128 * _), ← Nat.mul_assoc, ← Nat.add_mul]
          _ = acc + n * 2 ^ shift := by rw [hdm]
      · rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]

public theorem decodeVarNat_decodes : Decodes decodeVarNat varNatBytes := by
  intro n ba pref suf hba
  have hlen := ba_size_of_eq hba
  rw [List.length_append, List.length_append] at hlen
  have hle : (varNatBytes n).length ≤ ba.size - pref.length + 1 := by
    rw [hlen, Nat.add_assoc, Nat.add_sub_cancel_left]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  dsimp only [decodeVarNat]
  have h := decodeVarNatAux_spec (ba.size - pref.length + 1) n 0 0 ba pref suf hle hba
  rw [Nat.zero_add, Nat.shiftLeft_zero] at h
  exact h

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
  dsimp only [emitSym, symBytes]
  rw [toChunk_emitRawBytes, toChunk_emitVarNat, ByteChunk.append_assoc, ByteChunk.ofBytes_append]

/-- Decode a length-prefixed UTF-8 symbol string. -/
@[expose] public def decodeSym (ba : ByteArray) (pos : Nat) : Option (Sym × Nat) :=
  decodeVarNat ba pos >>= fun lp =>
    if lp.2 + lp.1 ≤ ba.size then
      Option.casesOn (String.fromUTF8? (ba.extract lp.2 (lp.2 + lp.1))) none fun s =>
        some (s, lp.2 + lp.1)
    else none

private theorem byteArray_extract_slice {ba : ByteArray} {pref bs suf : List UInt8}
    (hba : ba.data.toList = pref ++ bs ++ suf) :
    (ba.extract pref.length (pref.length + bs.length)).data.toList = bs := by
  simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty,
    Array.toList_append, Array.toList_extract]
  rw [hba]
  simp [List.extract_eq_take_drop]

private theorem fromUTF8?_toByteArray (s : String) :
    String.fromUTF8? s.toByteArray = some s := by
  cases s
  simp [String.fromUTF8?, *]

public theorem decodeSym_decodes : Decodes decodeSym symBytes := by
  intro s ba pref suf hba
  dsimp only [symBytes] at hba ⊢
  dsimp only [decodeSym]
  rw [decodes_seq decodeVarNat_decodes s.toByteArray.data.toList.length _ ba pref suf hba]
  dsimp only
  have hlen := ba_size_of_eq hba
  rw [List.length_append, List.length_append, List.length_append] at hlen
  have hle : (pref ++ varNatBytes s.toByteArray.data.toList.length).length +
      s.toByteArray.data.toList.length ≤ ba.size := by
    rw [List.length_append, hlen, ← Nat.add_assoc]
    exact Nat.le_add_right _ _
  rw [codec_ite_true_of hle]
  have hslice := byteArray_extract_slice (hba_shift hba)
  have hextr : ba.extract (pref ++ varNatBytes s.toByteArray.data.toList.length).length
      ((pref ++ varNatBytes s.toByteArray.data.toList.length).length +
        s.toByteArray.data.toList.length) = s.toByteArray := by
    cases he : ba.extract (pref ++ varNatBytes s.toByteArray.data.toList.length).length
        ((pref ++ varNatBytes s.toByteArray.data.toList.length).length +
          s.toByteArray.data.toList.length)
    cases htb : s.toByteArray
    rw [he, htb] at hslice
    exact congrArg ByteArray.mk (Array.ext' hslice)
  rw [hextr, fromUTF8?_toByteArray]
  dsimp only
  rw [List.length_append, List.length_append, Nat.add_assoc]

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
  dsimp only [ByteChunk.ofBytes, immBytes]
  rw [decodeBytesAux_length, littleEndian_decodeBytesAux_eq,
    Nat.mod_eq_of_lt (toNat_toBits_lt_pow_bytes t v)]

public theorem toChunk_emitImm (t : Ty) (v : Val t) (w : ChunkWriter) :
    (emitImm t v w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (immBytes t v)) := by
  dsimp only [emitImm]
  rw [ByteChunk_ofBytes_immBytes]
  exact ChunkWriter.toChunk_emitChunk _ w

/-- Read `len` little-endian bytes from `ba` at `pos`. -/
@[expose] public def readLENatAux (len : Nat) (ba : ByteArray) (pos acc shift : Nat) :
    Option (Nat × Nat) :=
  Nat.casesOn len (some (acc, pos)) fun k =>
    Option.casesOn (readByte ba pos) none fun bp =>
      readLENatAux k ba bp.2 (acc + (bp.1.toNat <<< shift)) (shift + 8)

private theorem readLENatAux_spec :
    ∀ (len x acc shift : Nat) (ba : ByteArray) (pref suf : List UInt8),
      ba.data.toList = pref ++ decodeBytesAux x len ++ suf →
      readLENatAux len ba pref.length acc shift =
        some (acc + ((x % 2 ^ (8 * len)) <<< shift), pref.length + len) := by
  intro len
  induction len with
  | zero =>
    intro x acc shift _ pref _ _
    change some (acc, pref.length) = some (acc + ((x % 2 ^ (8 * 0)) <<< shift), pref.length + 0)
    rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_shiftLeft, Nat.add_zero, Nat.add_zero]
  | succ len ih =>
    intro x acc shift ba pref suf hba
    dsimp only [readLENatAux]
    dsimp only [decodeBytesAux] at hba
    have hba' : ba.data.toList =
        pref ++ [UInt8.ofNat (x % 256)] ++ (decodeBytesAux (x / 256) len ++ suf) := by
      rw [hba, List.append_assoc, List.append_assoc, List.singleton_append, List.cons_append]
    rw [readByte_eq hba']
    have hbt : (UInt8.ofNat (x % 256)).toNat = x % 256 :=
      u8_toNat_ofNat_lt (Nat.mod_lt x (by decide))
    have hba_tail : ba.data.toList =
        (pref ++ [UInt8.ofNat (x % 256)]) ++ decodeBytesAux (x / 256) len ++ suf := by
      rw [List.append_assoc pref [UInt8.ofNat _], List.singleton_append]
      exact hba
    have hrec := ih (x / 256) (acc + ((x % 256) <<< shift)) (shift + 8)
      ba (pref ++ [UInt8.ofNat (x % 256)]) suf hba_tail
    rw [List.length_append, List.length_singleton] at hrec
    dsimp only
    rw [hbt, hrec]
    congr 2
    · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      have hp : 2 ^ (shift + 8) = 256 * 2 ^ shift := by rw [Nat.pow_add, Nat.mul_comm]
      have hpow : 2 ^ (8 * (len + 1)) = 256 * 2 ^ (8 * len) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      have hrem : (x / 256) % 2 ^ (8 * len) = (x % (256 * 2 ^ (8 * len))) / 256 := by
        rw [Nat.mul_comm 256, Nat.mod_mul_left_div_self]
      have hm : (x % (256 * 2 ^ (8 * len))) % 256 = x % 256 :=
        Nat.mod_mod_of_dvd x ⟨2 ^ (8 * len), rfl⟩
      have hdm : (x % (256 * 2 ^ (8 * len))) / 256 * 256 + x % 256 =
          x % (256 * 2 ^ (8 * len)) := by
        rw [Nat.mul_comm, ← hm]
        exact Nat.div_add_mod (x % (256 * 2 ^ (8 * len))) 256
      calc
        acc + x % 256 * 2 ^ shift + ((x / 256) % 2 ^ (8 * len)) * 2 ^ (shift + 8)
            = acc + (x % 256 * 2 ^ shift +
                ((x % (256 * 2 ^ (8 * len))) / 256) * (256 * 2 ^ shift)) := by
                rw [hrem, hp, Nat.add_assoc]
        _ = acc + ((x % (256 * 2 ^ (8 * len))) / 256 * 256 + x % 256) * 2 ^ shift := by
                rw [Nat.add_comm (x % 256 * _), ← Nat.mul_assoc, ← Nat.add_mul]
        _ = acc + (x % 2 ^ (8 * (len + 1))) * 2 ^ shift := by rw [hdm, hpow]
    · rw [Nat.add_assoc, Nat.add_comm 1]

/-- Decode a fixed-length bit-packed immediate `Val t`. -/
@[expose] public def decodeImm (t : Ty) (ba : ByteArray) (pos : Nat) : Option (Val t × Nat) :=
  readLENatAux t.bytes ba pos 0 0 >>= fun np =>
    some (ofBits t (BitVec.ofNat t.size np.1), np.2)

public theorem decodeImm_decodes (t : Ty) : Decodes (decodeImm t) (immBytes t) := by
  intro v ba pref suf hba
  dsimp only [decodeImm]
  dsimp only [immBytes] at hba ⊢
  rw [readLENatAux_spec t.bytes (toBits t v).toNat 0 0 ba pref suf hba]
  dsimp only [bind, Option.bind]
  rw [Nat.zero_add, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (toNat_toBits_lt_pow_bytes t v),
    BitVec.ofNat_toNat, BitVec.setWidth_eq, ofBits_toBits, decodeBytesAux_length]

/-! ## 4. `Fmt`, `Ty`, `List Ty`, `CmpOp`, `FCmpOp`, `Arg`, and `Tup (Arg K)` Codecs -/

@[expose] public def fmtToNat (f : Fmt) : Nat :=
  Fmt.casesOn f 0 1 2 3

public def fmtBytes (f : Fmt) : List UInt8 := [UInt8.ofNat (fmtToNat f)]

@[expose] public def emitFmt (f : Fmt) (w : ChunkWriter) : ChunkWriter :=
  w.emitRawByte (fmtToNat f)

public theorem toChunk_emitFmt (f : Fmt) (w : ChunkWriter) :
    (emitFmt f w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (fmtBytes f)) := by
  cases f <;> exact toChunk_emitRawByte (by decide) w

@[expose] public def decodeFmt (ba : ByteArray) (pos : Nat) : Option (Fmt × Nat) :=
  readByte ba pos >>= fun bp =>
    #[Fmt.h, .s, .d, .q][bp.1.toNat]?.map fun f => (f, bp.2)

public theorem decodeFmt_decodes : Decodes decodeFmt fmtBytes := by
  intro f ba pref suf hba
  cases f <;>
    (dsimp only [fmtBytes, fmtToNat] at hba ⊢; dsimp only [decodeFmt]; rw [readByte_eq hba]; rfl)

public def tyBytes : Ty → List UInt8
  | .bool => [UInt8.ofNat 0]
  | .bits n => [UInt8.ofNat 1] ++ varNatBytes n
  | .float f => [UInt8.ofNat 2] ++ fmtBytes f
  | .pair a b => [UInt8.ofNat 3] ++ tyBytes a ++ tyBytes b

@[expose] public def emitTy (t : Ty) (w : ChunkWriter) : ChunkWriter :=
  Ty.casesOn t
    (w.emitRawByte 0)
    (fun n => emitVarNat n (w.emitRawByte 1))
    (fun f => emitFmt f (w.emitRawByte 2))
    (fun a b => emitTy b (emitTy a (w.emitRawByte 3)))

public theorem toChunk_emitTy (t : Ty) (w : ChunkWriter) :
    (emitTy t w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (tyBytes t)) := by
  induction t generalizing w with
  | bool => exact toChunk_emitRawByte (by decide) w
  | bits n =>
    dsimp only [emitTy, tyBytes]
    rw [toChunk_emitVarNat, toChunk_emitRawByte (by decide) w, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
  | float f =>
    dsimp only [emitTy, tyBytes]
    rw [toChunk_emitFmt, toChunk_emitRawByte (by decide) w, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
  | pair a b iha ihb =>
    dsimp only [emitTy, tyBytes]
    rw [ihb, iha, toChunk_emitRawByte (by decide) w, ByteChunk.append_assoc,
      ByteChunk.append_assoc, ByteChunk.ofBytes_append, ByteChunk.ofBytes_append,
      List.append_assoc]

@[expose] public def decodeTyFuel (fuel : Nat) (ba : ByteArray) (pos : Nat) : Option (Ty × Nat) :=
  Nat.casesOn fuel none fun f =>
    readByte ba pos >>= fun bp =>
      let k := bp.1.toNat
      if k == 0 then some (.bool, bp.2)
      else if k == 1 then
        decodeVarNat ba bp.2 >>= fun np => some (.bits np.1, np.2)
      else if k == 2 then
        decodeFmt ba bp.2 >>= fun fp => some (.float fp.1, fp.2)
      else if k == 3 then
        decodeTyFuel f ba bp.2 >>= fun ap =>
          decodeTyFuel f ba ap.2 >>= fun bp' => some (.pair ap.1 bp'.1, bp'.2)
      else none

/-- Decode a serialized `Ty`. -/
@[expose] public def decodeTy (ba : ByteArray) (pos : Nat) : Option (Ty × Nat) :=
  decodeTyFuel (ba.size - pos + 1) ba pos

private theorem tyBytes_length_pos (t : Ty) : 0 < (tyBytes t).length := by
  cases t with
  | bool => exact Nat.zero_lt_one
  | bits _ | float _ | pair _ _ => exact Nat.zero_lt_succ _

private theorem decodeTyFuel_spec_ind (fuel : Nat) :
    ∀ (t : Ty) (ba : ByteArray) (pref suf : List UInt8),
      (tyBytes t).length ≤ fuel →
      ba.data.toList = pref ++ tyBytes t ++ suf →
      decodeTyFuel fuel ba pref.length = some (t, pref.length + (tyBytes t).length) := by
  induction fuel with
  | zero =>
    intro t _ _ _ hle _
    exact absurd (Nat.lt_of_lt_of_le (tyBytes_length_pos t) hle) (Nat.lt_irrefl 0)
  | succ fuel ih =>
    intro t ba pref suf hle hba
    dsimp only [decodeTyFuel]
    cases t with
    | bool => dsimp only [tyBytes] at hba ⊢; rw [readByte_eq hba]; rfl
    | bits n =>
      dsimp only [tyBytes] at hba ⊢
      rw [decodes_byte_seq 1 _ ba pref suf hba]; dsimp only
      rw [u8_toNat_ofNat_lt (by decide)]
      change (decodeVarNat ba _ >>= _) = _
      rw [decodes_tail decodeVarNat_decodes n ba (pref ++ [UInt8.ofNat 1]) suf (hba_shift hba)]
      dsimp only [bind, Option.bind]
      rw [List.length_append, List.length_append, List.length_singleton, Nat.add_assoc]
    | float f =>
      dsimp only [tyBytes] at hba ⊢
      rw [decodes_byte_seq 2 _ ba pref suf hba]; dsimp only
      rw [u8_toNat_ofNat_lt (by decide)]
      change (decodeFmt ba _ >>= _) = _
      rw [decodes_tail decodeFmt_decodes f ba (pref ++ [UInt8.ofNat 2]) suf (hba_shift hba)]
      dsimp only [bind, Option.bind]
      rw [List.length_append, List.length_append, List.length_singleton, Nat.add_assoc]
    | pair a b =>
      dsimp only [tyBytes] at hba hle ⊢
      have hba' : ba.data.toList =
          pref ++ ([UInt8.ofNat 3] ++ (tyBytes a ++ tyBytes b)) ++ suf := by
        rw [hba, List.append_assoc [UInt8.ofNat 3]]
      rw [decodes_byte_seq 3 _ ba pref suf hba']; dsimp only
      rw [u8_toNat_ofNat_lt (by decide)]
      change (decodeTyFuel fuel ba _ >>= _) = _
      rw [List.length_append, List.length_append, List.length_singleton,
        Nat.add_comm 1, Nat.add_assoc] at hle
      have hle' : (tyBytes a).length + (tyBytes b).length ≤ fuel := by
        rw [Nat.add_comm 1] at hle
        exact Nat.le_of_succ_le_succ hle
      have hba1 := hba_shift hba'
      have hpa : ba.data.toList =
          (pref ++ [UInt8.ofNat 3]) ++ tyBytes a ++ (tyBytes b ++ suf) := by
        rw [hba1, List.append_assoc (pref ++ [UInt8.ofNat 3]), List.append_assoc (tyBytes a),
          ← List.append_assoc (pref ++ [UInt8.ofNat 3])]
      rw [ih a ba (pref ++ [UInt8.ofNat 3]) (tyBytes b ++ suf)
        (Nat.le_trans (Nat.le_add_right _ _) hle') hpa]
      dsimp only [bind, Option.bind]
      have hpb : ba.data.toList =
          ((pref ++ [UInt8.ofNat 3]) ++ tyBytes a) ++ tyBytes b ++ suf := by
        rw [List.append_assoc (pref ++ [UInt8.ofNat 3])]
        exact hba1
      have hb_eq := ih b ba ((pref ++ [UInt8.ofNat 3]) ++ tyBytes a) suf
        (Nat.le_trans (Nat.le_add_left _ _) hle') hpb
      rw [List.length_append] at hb_eq
      rw [hb_eq]
      dsimp only [bind, Option.bind]
      rw [List.length_append, List.length_append, List.length_append, List.length_singleton,
        Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

public theorem decodeTy_decodes : Decodes decodeTy tyBytes := by
  intro t ba pref suf hba
  have hlen := ba_size_of_eq hba
  rw [List.length_append, List.length_append] at hlen
  have hle : (tyBytes t).length ≤ ba.size - pref.length + 1 := by
    rw [hlen, Nat.add_assoc, Nat.add_sub_cancel_left]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  exact decodeTyFuel_spec_ind (ba.size - pref.length + 1) t ba pref suf hle hba

public def tyListBytes (ts : List Ty) : List UInt8 :=
  varNatBytes ts.length ++ (ts.map tyBytes).flatten

@[expose] public def emitTyListElems (ts : List Ty) (w : ChunkWriter) : ChunkWriter :=
  ts.foldl (fun w t => emitTy t w) w

@[expose] public def emitTyList (ts : List Ty) (w : ChunkWriter) : ChunkWriter :=
  emitTyListElems ts (emitVarNat ts.length w)

private theorem toChunk_emitTyListElems (ts : List Ty) (w : ChunkWriter) :
    (emitTyListElems ts w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (ts.map tyBytes).flatten) := by
  induction ts generalizing w with
  | nil => exact (ByteChunk.append_empty w.toChunk).symm
  | cons t rest ih =>
    dsimp only [emitTyListElems, List.foldl_cons] at ih ⊢
    rw [List.map_cons, List.flatten_cons, ih (emitTy t w), toChunk_emitTy,
      ByteChunk.append_assoc, ByteChunk.ofBytes_append]

public theorem toChunk_emitTyList (ts : List Ty) (w : ChunkWriter) :
    (emitTyList ts w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (tyListBytes ts)) := by
  dsimp only [emitTyList, tyListBytes]
  rw [toChunk_emitTyListElems, toChunk_emitVarNat, ByteChunk.append_assoc, ByteChunk.ofBytes_append]

@[expose] public def decodeTyListAux (k : Nat) (ba : ByteArray) (pos : Nat) (acc : List Ty) :
    Option (List Ty × Nat) :=
  Nat.casesOn k (some (acc.reverse, pos)) fun k' =>
    decodeTy ba pos >>= fun tp => decodeTyListAux k' ba tp.2 (tp.1 :: acc)

/-- Decode a length-prefixed `List Ty`. -/
@[expose] public def decodeTyList (ba : ByteArray) (pos : Nat) : Option (List Ty × Nat) :=
  decodeVarNat ba pos >>= fun lp => decodeTyListAux lp.1 ba lp.2 []

private theorem decodeTyListAux_spec :
    ∀ (ts acc : List Ty) (ba : ByteArray) (pref suf : List UInt8),
      ba.data.toList = pref ++ (ts.map tyBytes).flatten ++ suf →
      decodeTyListAux ts.length ba pref.length acc =
        some (acc.reverse ++ ts, pref.length + (ts.map tyBytes).flatten.length) := by
  intro ts
  induction ts with
  | nil =>
    intro acc _ pref _ _
    change some (acc.reverse, pref.length) = some (acc.reverse ++ [], pref.length + 0)
    rw [List.append_nil, Nat.add_zero]
  | cons t rest ih =>
    intro acc ba pref suf hba
    rw [List.map_cons, List.flatten_cons] at hba ⊢
    dsimp only [List.length_cons, decodeTyListAux]
    rw [decodes_seq decodeTy_decodes t _ ba pref suf hba]; dsimp only
    rw [ih (t :: acc) ba (pref ++ tyBytes t) suf (hba_shift hba)]
    rw [List.length_append, List.length_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.add_assoc]

public theorem decodeTyList_decodes : Decodes decodeTyList tyListBytes := by
  intro ts ba pref suf hba
  dsimp only [tyListBytes] at hba ⊢
  dsimp only [decodeTyList]
  rw [decodes_seq decodeVarNat_decodes ts.length _ ba pref suf hba]; dsimp only
  rw [decodeTyListAux_spec ts [] ba (pref ++ varNatBytes ts.length) suf (hba_shift hba)]
  rw [List.reverse_nil, List.nil_append, List.length_append, List.length_append, Nat.add_assoc]

@[expose] public def cmpOpToNat (o : CmpOp) : Nat :=
  CmpOp.casesOn o 0 1 2 3 4 5 6 7 8 9

@[expose] public def fcmpOpToNat (o : FCmpOp) : Nat :=
  FCmpOp.casesOn o 0 1 2 3 4 5 6 7

@[expose] public def decodeCmpOp (k : Nat) : Option CmpOp :=
  #[CmpOp.eq, .ne, .ult, .ule, .ugt, .uge, .slt, .sle, .sgt, .sge][k]?

@[expose] public def decodeFCmpOp (k : Nat) : Option FCmpOp :=
  #[FCmpOp.eq, .ne, .lt, .le, .gt, .ge, .ord, .uno][k]?

public def argBytes {t : Ty} : Arg K t → List UInt8
  | .var i => [UInt8.ofNat 0] ++ varNatBytes i
  | .imm c => [UInt8.ofNat 1] ++ immBytes t c

@[expose] public def emitArg {t : Ty} (a : Arg K t) (w : ChunkWriter) : ChunkWriter :=
  Arg.casesOn a (fun i => emitVarNat i (w.emitRawByte 0)) (fun c => emitImm t c (w.emitRawByte 1))

public theorem toChunk_emitArg {t : Ty} (a : Arg K t) (w : ChunkWriter) :
    (emitArg a w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (argBytes a)) := by
  cases a with
  | var i =>
    dsimp only [emitArg, argBytes]
    rw [toChunk_emitVarNat, toChunk_emitRawByte (by decide) w, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
  | imm c =>
    dsimp only [emitArg, argBytes]
    rw [toChunk_emitImm, toChunk_emitRawByte (by decide) w, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]

@[expose] public def decodeArg (t : Ty) (ba : ByteArray) (pos : Nat) : Option (Arg K t × Nat) :=
  readByte ba pos >>= fun tp =>
    let k := tp.1.toNat
    if k == 0 then
      decodeVarNat ba tp.2 >>= fun ip => some (.var ip.1, ip.2)
    else if k == 1 then
      decodeImm t ba tp.2 >>= fun cp => some (.imm cp.1, cp.2)
    else none

public theorem decodeArg_decodes (t : Ty) : Decodes (decodeArg t) (@argBytes t) := by
  intro a ba pref suf hba
  cases a with
  | var i =>
    dsimp only [argBytes] at hba ⊢; dsimp only [decodeArg]
    rw [decodes_byte_seq 0 _ ba pref suf hba]; dsimp only
    rw [u8_toNat_ofNat_lt (by decide)]
    change (decodeVarNat ba _ >>= _) = _
    rw [decodes_tail decodeVarNat_decodes i ba (pref ++ [UInt8.ofNat 0]) suf (hba_shift hba)]
    dsimp only [bind, Option.bind]
    rw [List.length_append, List.length_append, List.length_singleton, Nat.add_assoc]
  | imm c =>
    dsimp only [argBytes] at hba ⊢; dsimp only [decodeArg]
    rw [decodes_byte_seq 1 _ ba pref suf hba]; dsimp only
    rw [u8_toNat_ofNat_lt (by decide)]
    change (decodeImm t ba _ >>= _) = _
    rw [decodes_tail (decodeImm_decodes t) c ba (pref ++ [UInt8.ofNat 1]) suf (hba_shift hba)]
    dsimp only [bind, Option.bind]
    rw [List.length_append, List.length_append, List.length_singleton, Nat.add_assoc]

public def argsBytes : {ts : List Ty} → Tup (Arg K) ts → List UInt8
  | [], () => []
  | _ :: _, (a, as) => argBytes a ++ argsBytes as

@[expose] public def emitArgs {ts : List Ty} (args : Tup (Arg K) ts) (w : ChunkWriter) :
    ChunkWriter :=
  List.casesOn (motive := fun ts => Tup (Arg K) ts → ChunkWriter) ts
    (fun _ => w) (fun _ _ as => emitArgs as.2 (emitArg as.1 w)) args

public theorem toChunk_emitArgs :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (w : ChunkWriter) →
    (emitArgs args w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (argsBytes args)) := by
  intro ts
  induction ts with
  | nil =>
    intro args w
    cases args
    exact (ByteChunk.append_empty w.toChunk).symm
  | cons t rest ih =>
    rintro ⟨a, as⟩ w
    dsimp only [emitArgs, argsBytes]
    rw [ih as (emitArg a w), toChunk_emitArg, ByteChunk.append_assoc, ByteChunk.ofBytes_append]

@[expose] public def decodeArgs (ts : List Ty) (ba : ByteArray) (pos : Nat) :
    Option (Tup (Arg K) ts × Nat) :=
  List.casesOn (motive := fun ts => Option (Tup (Arg K) ts × Nat)) ts
    (some ((), pos))
    (fun t rest =>
      decodeArg t ba pos >>= fun ap =>
        decodeArgs rest ba ap.2 >>= fun asp => some ((ap.1, asp.1), asp.2))

public theorem decodeArgs_decodes : (ts : List Ty) → Decodes (decodeArgs ts) (@argsBytes ts) := by
  intro ts
  induction ts with
  | nil =>
    intro args ba pref suf _
    cases args
    change some ((), pref.length) = some ((), pref.length + 0)
    rw [Nat.add_zero]
  | cons t rest ih =>
    rintro ⟨a, as⟩ ba pref suf hba
    dsimp only [argsBytes] at hba ⊢
    dsimp only [decodeArgs]
    rw [decodes_seq (decodeArg_decodes t) a _ ba pref suf hba]; dsimp only
    rw [decodes_tail ih as ba (pref ++ argBytes a) suf (hba_shift hba)]
    dsimp only [bind, Option.bind]
    rw [List.length_append, List.length_append, Nat.add_assoc]

end LeanQbe.T.Native
