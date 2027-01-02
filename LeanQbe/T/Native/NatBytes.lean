module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.NatBytesCore

/-!
# Length-Sentineled `Nat` Byte Encoding (`LeanQbe.T.Native.NatBytes`)

Arch-free, pure Lean (`0` `@[extern]`, `0` custom axioms, `<= std3`) encoding of arbitrary byte
blobs as single `Nat` literals (`Expr.lit (.natVal n)` in the Lean 4 kernel, contiguous little-
endian limbs in BOTH GMP x86-64 AND non-GMP `mpn` AArch64/macOS Lean runtimes):

- `encodeBytes bs := littleEndian bs + 2 ^ (8 * bs.length)`
  establishes an exact bijection between `List UInt8` and `{ n : Nat // IsEncodedBytes n }`
  where `IsEncodedBytes n := 0 < n ∧ n.log2 % 8 = 0`.
- Kernel-fast length + sentinel certificate (`isEncodedBytes_and_byteLen_iff_shiftRight`):
  `(IsEncodedBytes n ∧ byteLen n = L) ↔ n >>> (8 * L) = 1`, checking both length and sentinel in
  one native kernel `Nat.shiftRight` (`~0.19 ms`, `128` heartbeats on `400 KiB`), avoiding
  `Nat.log2` kernel unfolding entirely.
- Portable `O(N log N)` pure-Lean divide-and-conquer `encodeByteArray` / `decodeByteArray` with
  64-bit word leaves (zero GMP assumptions, works identically on x86-64 and AArch64), proved
  extensionally equal to `encodeBytes` / `decodeBytes`.
- Kernel-fast slices (`natSlice`, `slice_decodeBytesAux`, `decodeBytesAux_eq_iff`): a byte range
  of the literal equals `bs` iff one native shift + modulus equals `littleEndian bs`.
- `SizedBytes` (`⟨len, n⟩`, valid iff `n >>> (8 * len) = 1`): the wire format of native input
  and output buffers, with total decoders (`toList` always has exactly `len` bytes) and roundtrip
  bridges to the list and `ByteArray` codecs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

/-! ## 1. Length-Sentineled `Nat` Byte Encoding & Bijection Proofs -/

/-- Little-endian natural number value of a byte list (`b₀ + 256 * b₁ + ...`). -/
@[expose] public def littleEndian : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * littleEndian bs

/-- Length-sentineled `Nat` encoding: `littleEndian bs + 2 ^ (8 * bs.length)`.
Represented in the Lean 4 kernel as a single `Expr.lit (.natVal n)` node. -/
@[expose] public def encodeBytes (bs : List UInt8) : Nat :=
  littleEndian bs + 2 ^ (8 * bs.length)

/-- Exact domain predicate characterizing valid length-sentineled byte encodings:
strictly positive with a bit-length (`Nat.log2`) that is a multiple of 8. -/
@[expose] public def IsEncodedBytes (n : Nat) : Prop :=
  0 < n ∧ n.log2 % 8 = 0

/-- Decidable check for `IsEncodedBytes`. -/
@[expose] public def isEncodedBytes (n : Nat) : Bool :=
  decide (0 < n ∧ n.log2 % 8 = 0)

/-- Logical byte length of a length-sentineled `Nat` encoding. -/
@[expose] public def byteLen (n : Nat) : Nat :=
  n.log2 / 8

/-- Raw little-endian byte extraction at byte index `i` (kernel-reduced via `Nat.shiftRight`). -/
@[expose] public def getByteRaw (n i : Nat) : UInt8 :=
  UInt8.ofNat ((n >>> (8 * i)) % 256)

/-- Bounds-checked byte lookup returning `0` past `byteLen n`. -/
@[expose] public def getByte (n i : Nat) : UInt8 :=
  if i < byteLen n then getByteRaw n i else 0

/-- Decode the lowest `k` little-endian bytes of `n`. -/
@[expose] public def decodeBytesAux (n : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => UInt8.ofNat (n % 256) :: decodeBytesAux (n / 256) k

/-- Exact inverse of `encodeBytes` on `{ n // IsEncodedBytes n }`. -/
@[expose] public def decodeBytes (n : Nat) : List UInt8 :=
  decodeBytesAux n (byteLen n)

private theorem pow2_8_succ (k : Nat) : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]

public theorem littleEndian_lt (bs : List UInt8) :
    littleEndian bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [littleEndian]
  | cons b rest ih =>
    simp only [littleEndian, List.length_cons, pow2_8_succ]
    have hb : b.toNat < 256 := b.toFin.isLt
    omega

public theorem littleEndian_append (xs ys : List UInt8) :
    littleEndian (xs ++ ys) = littleEndian xs + 2 ^ (8 * xs.length) * littleEndian ys := by
  induction xs with
  | nil => simp [littleEndian]
  | cons b rest ih =>
    simp only [List.cons_append, littleEndian, List.length_cons, pow2_8_succ, ih]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

public theorem encodeBytes_pos (bs : List UInt8) : 0 < encodeBytes bs := by
  unfold encodeBytes
  have hpow : 0 < 2 ^ (8 * bs.length) := Nat.two_pow_pos _
  omega

public theorem encodeBytes_bounds (bs : List UInt8) :
    2 ^ (8 * bs.length) ≤ encodeBytes bs ∧ encodeBytes bs < 2 ^ (8 * bs.length + 1) := by
  unfold encodeBytes
  have hlt := littleEndian_lt bs
  have hpow : 2 ^ (8 * bs.length + 1) = 2 ^ (8 * bs.length) + 2 ^ (8 * bs.length) := by
    rw [Nat.pow_succ, Nat.mul_two]
  omega

public theorem log2_encodeBytes (bs : List UInt8) :
    (encodeBytes bs).log2 = 8 * bs.length := by
  have hne : encodeBytes bs ≠ 0 := Nat.ne_of_gt (encodeBytes_pos bs)
  have ⟨hlo, hhi⟩ := encodeBytes_bounds bs
  exact (Nat.log2_eq_iff hne).mpr ⟨hlo, hhi⟩

public theorem isEncodedBytes_encodeBytes (bs : List UInt8) :
    IsEncodedBytes (encodeBytes bs) := by
  refine ⟨encodeBytes_pos bs, ?_⟩
  rw [log2_encodeBytes]
  exact Nat.mul_mod_right 8 bs.length

public theorem byteLen_encodeBytes (bs : List UInt8) :
    byteLen (encodeBytes bs) = bs.length := by
  unfold byteLen
  rw [log2_encodeBytes]
  exact Nat.mul_div_right bs.length (by decide)

private theorem shiftRight_eq_one_bounds {n L : Nat} :
    n >>> (8 * L) = 1 ↔ 2 ^ (8 * L) ≤ n ∧ n < 2 ^ (8 * L + 1) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_two]
  have hp := Nat.two_pow_pos (8 * L)
  constructor
  · intro h
    have hlo := (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_eq h.symm)
    have hhi := (Nat.div_lt_iff_lt_mul hp).mp (show n / 2 ^ (8 * L) < 2 by omega)
    omega
  · rintro ⟨hlo, hhi⟩; exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Kernel-fast equivalence: verifying `(n >>> (8 * L)) = 1` proves BOTH `IsEncodedBytes n`
and `byteLen n = L` in a single native `Nat.shiftRight` without unfolding `Nat.log2`. -/
public theorem isEncodedBytes_and_byteLen_iff_shiftRight {n L : Nat} :
    (IsEncodedBytes n ∧ byteLen n = L) ↔ n >>> (8 * L) = 1 := by
  rw [shiftRight_eq_one_bounds]
  constructor
  · rintro ⟨⟨hpos, hmod⟩, hlen⟩
    exact (Nat.log2_eq_iff (Nat.ne_of_gt hpos)).mp (by unfold byteLen at hlen; omega)
  · rintro ⟨hlo, hhi⟩
    have hpos : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hlo
    have hlog : n.log2 = 8 * L := (Nat.log2_eq_iff (Nat.ne_of_gt hpos)).mpr ⟨hlo, hhi⟩
    exact ⟨⟨hpos, by rw [hlog]; exact Nat.mul_mod_right 8 L⟩,
      by unfold byteLen; rw [hlog]; exact Nat.mul_div_right L (by decide)⟩

public theorem isEncodedBytes_of_shiftRight_eq_one {n L : Nat}
    (h : n >>> (8 * L) = 1) : IsEncodedBytes n :=
  (isEncodedBytes_and_byteLen_iff_shiftRight.mpr h).1

public theorem byteLen_of_shiftRight_eq_one {n L : Nat}
    (h : n >>> (8 * L) = 1) : byteLen n = L :=
  (isEncodedBytes_and_byteLen_iff_shiftRight.mpr h).2

public theorem decodeBytesAux_length (n k : Nat) :
    (decodeBytesAux n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [decodeBytesAux, ih]

public theorem decodeBytes_length (n : Nat) :
    (decodeBytes n).length = byteLen n :=
  decodeBytesAux_length n (byteLen n)

private theorem decodeBytesAux_add_pow (m c : Nat) (k : Nat) :
    decodeBytesAux (m + 2 ^ (8 * k) * c) k = decodeBytesAux m k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [decodeBytesAux, pow2_8_succ]
    have hmod : (m + 256 * 2 ^ (8 * k) * c) % 256 = m % 256 := by
      rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hdiv : (m + 256 * 2 ^ (8 * k) * c) / 256 = m / 256 + 2 ^ (8 * k) * c := by
      rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
    rw [hmod, hdiv, ih]

private theorem decodeBytesAux_littleEndian (bs : List UInt8) :
    decodeBytesAux (littleEndian bs) bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, littleEndian, decodeBytesAux]
    have hb : b.toNat < 256 := b.toFin.isLt
    have hmod : (b.toNat + 256 * littleEndian rest) % 256 = b.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdiv : (b.toNat + 256 * littleEndian rest) / 256 = littleEndian rest := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [hmod, hdiv, ih]
    simp

public theorem decodeBytes_encodeBytes (bs : List UInt8) :
    decodeBytes (encodeBytes bs) = bs := by
  unfold decodeBytes
  rw [byteLen_encodeBytes]
  unfold encodeBytes
  have hmul : littleEndian bs + 2 ^ (8 * bs.length) =
      littleEndian bs + 2 ^ (8 * bs.length) * 1 := by omega
  rw [hmul, decodeBytesAux_add_pow, decodeBytesAux_littleEndian]

private theorem u8_ofNat_mod256_toNat (n : Nat) :
    (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  change (n % 256) % 256 = n % 256
  exact Nat.mod_mod n 256

private theorem littleEndian_decodeBytesAux (n k : Nat) :
    littleEndian (decodeBytesAux n k) = n % 2 ^ (8 * k) := by
  induction k generalizing n with
  | zero => simp [decodeBytesAux, littleEndian, Nat.mod_one]
  | succ k ih =>
    simp only [decodeBytesAux, littleEndian, pow2_8_succ, ih, u8_ofNat_mod256_toNat]
    have h1 : (n / 256) % 2 ^ (8 * k) = (n % (256 * 2 ^ (8 * k))) / 256 := by
      rw [Nat.mul_comm 256, Nat.mod_mul_left_div_self]
    rw [h1]
    have hdm := Nat.div_add_mod (n % (256 * 2 ^ (8 * k))) 256
    have hmm : (n % (256 * 2 ^ (8 * k))) % 256 = n % 256 :=
      Nat.mod_mod_of_dvd n ⟨2 ^ (8 * k), rfl⟩
    omega

public theorem encodeBytes_decodeBytes {n : Nat} (hn : IsEncodedBytes n) :
    encodeBytes (decodeBytes n) = n := by
  have ⟨hlo, hhi⟩ := shiftRight_eq_one_bounds.mp
    (isEncodedBytes_and_byteLen_iff_shiftRight.mp ⟨hn, rfl⟩)
  rw [Nat.pow_succ, Nat.mul_two] at hhi
  unfold encodeBytes decodeBytes
  rw [decodeBytesAux_length, littleEndian_decodeBytesAux]
  have hdm := Nat.div_add_mod n (2 ^ (8 * byteLen n))
  have hq : n / 2 ^ (8 * byteLen n) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hq, Nat.mul_one] at hdm
  omega

public theorem encodeBytes_injective {a b : List UInt8}
    (h : encodeBytes a = encodeBytes b) : a = b := by
  have := congrArg decodeBytes h
  simpa [decodeBytes_encodeBytes] using this

public theorem getByte_eq_getByteRaw {n i : Nat} (hi : i < byteLen n) :
    getByte n i = getByteRaw n i := by
  simp [getByte, hi]

public theorem getByte_ge_byteLen (n i : Nat) (hi : byteLen n ≤ i) :
    getByte n i = 0 := by
  have hnot : ¬ i < byteLen n := Nat.not_lt.mpr hi
  simp [getByte, hnot]

private theorem getElem_decodeBytesAux (n k i : Nat) (hi : i < k) :
    (decodeBytesAux n k)[i]'(by rw [decodeBytesAux_length]; exact hi) =
      UInt8.ofNat ((n / 2 ^ (8 * i)) % 256) := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [decodeBytesAux]
    | succ i =>
      simp only [decodeBytesAux, List.getElem_cons_succ]
      rw [ih (n / 256) i (by omega), Nat.div_div_eq_div_mul, pow2_8_succ]

public theorem getByte_decodeBytes (n i : Nat) (hi : i < byteLen n) :
    (decodeBytes n)[i]'(by rw [decodeBytes_length]; exact hi) = getByte n i := by
  unfold decodeBytes getByte getByteRaw
  simp only [hi, ↓reduceIte, Nat.shiftRight_eq_div_pow]
  exact getElem_decodeBytesAux n (byteLen n) i hi

public theorem getByte_encodeBytes (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    getByte (encodeBytes bs) i = bs[i] := by
  have hlen : i < byteLen (encodeBytes bs) := by
    rw [byteLen_encodeBytes]; exact hi
  have h := getByte_decodeBytes (encodeBytes bs) i hlen
  have heq : decodeBytes (encodeBytes bs) = bs := decodeBytes_encodeBytes bs
  rw [← h]
  grind

/-! ## 2. Portable `O(N log N)` Pure-Lean `ByteArray` <-> `Nat` Extraction (Verified) -/

/-- Read `k` little-endian bytes from `ba` at `off` into a 64-bit word (`k ≤ 8`),
accumulating into `acc`. -/
@[expose] public def readSmallWord (ba : ByteArray) (off : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc => readSmallWord ba off k ((acc <<< 8) ||| (ba.get! (off + k)).toUInt64)

/-- Divide-and-conquer little-endian `ByteArray` slice encoder with 64-bit word leaves
(portable across x86-64/AArch64). -/
@[expose] public def littleEndianRange (ba : ByteArray) (off len : Nat) : Nat :=
  if len = 0 then
    0
  else if len ≤ 8 then
    (readSmallWord ba off len 0).toNat
  else
    let mid := len / 2
    let lo := littleEndianRange ba off mid
    let hi := littleEndianRange ba (off + mid) (len - mid)
    lo + (hi <<< (8 * mid))
termination_by len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by decide)
  · omega

/-- Fast portable `O(N log N)` pure-Lean `ByteArray` -> length-sentineled `Nat` encoder. -/
@[expose] public def encodeByteArray (ba : ByteArray) : Nat :=
  littleEndianRange ba 0 ba.size + (1 <<< (8 * ba.size))

/-- Push `k` little-endian bytes from a 64-bit word `v` into `out`. -/
@[expose] public def pushSmallWord : Nat → UInt64 → ByteArray → ByteArray
  | 0, _, out => out
  | k + 1, v, out => pushSmallWord k (v >>> 8) (out.push v.toUInt8)

/-- Divide-and-conquer `Nat` -> `ByteArray` decoder with 64-bit word leaves. -/
@[expose] public def decodeIntoBytes (n len : Nat) (acc : ByteArray) : ByteArray :=
  if len = 0 then
    acc
  else if len ≤ 8 then
    pushSmallWord len n.toUInt64 acc
  else
    let mid := len / 2
    let hi := n >>> (8 * mid)
    let lo := n - (hi <<< (8 * mid))
    let acc1 := decodeIntoBytes lo mid acc
    decodeIntoBytes hi (len - mid) acc1
termination_by len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by decide)
  · omega

/-- Fast portable `O(N log N)` pure-Lean length-sentineled `Nat` -> `ByteArray` decoder. -/
@[expose] public def decodeByteArray (n : Nat) : ByteArray :=
  let len := byteLen n
  decodeIntoBytes n len (ByteArray.emptyWithCapacity len)

private theorem u64_shiftLeft8_lor_u8 (acc : UInt64) (b : UInt8)
    (h : acc.toNat < 2 ^ 56) :
    ((acc <<< 8) ||| b.toUInt64).toNat = acc.toNat * 256 + b.toNat := by
  have hb : b.toNat < 256 := b.toFin.isLt
  have hsh : (acc <<< 8).toNat = acc.toNat <<< 8 := by
    rw [UInt64.toNat_shiftLeft]
    change (acc.toNat <<< 8) % 2 ^ 64 = acc.toNat <<< 8
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_or, hsh, UInt8.toNat_toUInt64]
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

private theorem readSmallWord_toNat (ba : ByteArray) (off k : Nat) (acc : UInt64)
    (hk : k ≤ 8) (hle : off + k ≤ ba.size) (hacc : acc.toNat < 2 ^ (8 * (8 - k))) :
    (readSmallWord ba off k acc).toNat =
      littleEndian ((ba.data.toList.drop off).take k) + 2 ^ (8 * k) * acc.toNat := by
  induction k generalizing acc with
  | zero =>
    simp [readSmallWord, littleEndian]
  | succ k ih =>
    simp only [readSmallWord]
    have hacc56 : acc.toNat < 2 ^ 56 := by
      have hpow : 2 ^ (8 * (8 - (k + 1))) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let b := ba.get! (off + k)
    have hacc' : ((acc <<< 8) ||| b.toUInt64).toNat = acc.toNat * 256 + b.toNat :=
      u64_shiftLeft8_lor_u8 acc b hacc56
    have hacc'_lt : ((acc <<< 8) ||| b.toUInt64).toNat < 2 ^ (8 * (8 - k)) := by
      rw [hacc']
      have hb : b.toNat < 256 := b.toFin.isLt
      have hexp : 8 * (8 - k) = 8 * (8 - (k + 1)) + 8 := by omega
      rw [hexp, Nat.pow_add]
      omega
    rw [ih ((acc <<< 8) ||| b.toUInt64) (by omega) (by omega) hacc'_lt, hacc']
    have hlt : off + k < ba.size := by omega
    have hlen : off + k < ba.data.toList.length := hlt
    have hget : b = ba.data.toList[off + k]'hlen := by
      change ba.data[off + k]! = _
      rw [getElem!_pos ba.data (off + k) hlt]
      rfl
    have htake : (ba.data.toList.drop off).take (k + 1) =
        (ba.data.toList.drop off).take k ++ [b] := by
      calc (ba.data.toList.drop off).take (k + 1)
          = (ba.data.toList.drop off).take k ++
              ((ba.data.toList.drop off).drop k).take 1 := List.take_add
        _ = (ba.data.toList.drop off).take k ++
              (ba.data.toList.drop (off + k)).take 1 := by
            rw [List.drop_drop, Nat.add_comm off k]
        _ = (ba.data.toList.drop off).take k ++ [b] := by
            rw [List.drop_eq_getElem_cons hlen, hget]; simp
    have hlen_lo : ((ba.data.toList.drop off).take k).length = k := by
      rw [List.length_take, List.length_drop]
      have : ba.data.toList.length = ba.size := rfl
      omega
    rw [htake, littleEndian_append, hlen_lo, pow2_8_succ]
    simp only [littleEndian, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_add, Nat.mul_comm acc.toNat 256, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (8 * k)) 256]
    omega

private theorem littleEndianRange_eq (ba : ByteArray) (len off : Nat)
    (hle : off + len ≤ ba.size) :
    littleEndianRange ba off len =
      littleEndian ((ba.data.toList.drop off).take len) := by
  unfold littleEndianRange
  by_cases h0 : len = 0
  · subst h0; simp [littleEndian]
  · simp only [h0, ↓reduceIte]
    by_cases h8 : len ≤ 8
    · simp only [h8, ↓reduceIte]
      have h0lt : (0 : UInt64).toNat < 2 ^ (8 * (8 - len)) := by
        simpa using Nat.two_pow_pos (8 * (8 - len))
      simpa using readSmallWord_toNat ba off len 0 h8 hle h0lt
    · simp only [h8, ↓reduceIte]
      let mid := len / 2
      have hlo := littleEndianRange_eq ba mid off (by omega)
      have hhi := littleEndianRange_eq ba (len - mid) (off + mid) (by omega)
      rw [hlo, hhi, Nat.shiftLeft_eq, Nat.mul_comm]
      have hsplit : (ba.data.toList.drop off).take len =
          (ba.data.toList.drop off).take mid ++
            (ba.data.toList.drop (off + mid)).take (len - mid) := by
        have h1' : mid + (len - mid) = len := by omega
        calc (ba.data.toList.drop off).take len
            = (ba.data.toList.drop off).take (mid + (len - mid)) := by rw [h1']
          _ = (ba.data.toList.drop off).take mid ++
                ((ba.data.toList.drop off).drop mid).take (len - mid) := List.take_add
          _ = (ba.data.toList.drop off).take mid ++
                (ba.data.toList.drop (off + mid)).take (len - mid) := by
              rw [List.drop_drop, Nat.add_comm off mid]
      have hlen_lo : ((ba.data.toList.drop off).take mid).length = mid := by
        rw [List.length_take, List.length_drop]
        have : ba.data.toList.length = ba.size := rfl
        omega
      rw [hsplit, littleEndian_append, hlen_lo]
termination_by len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by decide)
  · omega

public theorem encodeByteArray_eq_encodeBytes (ba : ByteArray) :
    encodeByteArray ba = encodeBytes ba.data.toList := by
  unfold encodeByteArray encodeBytes
  have hrange := littleEndianRange_eq ba ba.size 0 (by omega)
  have hlen : ba.data.toList.length = ba.size := rfl
  have htake : (ba.data.toList.drop 0).take ba.size = ba.data.toList := by
    rw [List.drop_zero, ← hlen, List.take_length]
  rw [hrange, htake, Nat.shiftLeft_eq, Nat.one_mul, hlen]

private theorem ba_push_data_toList (ba : ByteArray) (b : UInt8) :
    (ba.push b).data.toList = ba.data.toList ++ [b] := by
  cases ba; dsimp only [ByteArray.push]; exact Array.toList_push

private theorem decodeBytesAux_add (n a b : Nat) :
    decodeBytesAux n (a + b) =
      decodeBytesAux (n % 2 ^ (8 * a)) a ++ decodeBytesAux (n / 2 ^ (8 * a)) b := by
  induction a generalizing n with
  | zero => simp [decodeBytesAux]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [decodeBytesAux, pow2_8_succ, List.cons_append]
    have hmod : (n % (256 * 2 ^ (8 * a))) % 256 = n % 256 :=
      Nat.mod_mod_of_dvd n ⟨2 ^ (8 * a), rfl⟩
    have hdiv : (n % (256 * 2 ^ (8 * a))) / 256 = (n / 256) % 2 ^ (8 * a) := by
      rw [Nat.mul_comm 256, Nat.mod_mul_left_div_self]
    rw [hmod, hdiv, ← Nat.div_div_eq_div_mul, ih (n / 256)]

private theorem pushSmallWord_toList (k : Nat) :
    ∀ (v : UInt64) (m : Nat) (acc : ByteArray),
      k ≤ 8 →
      v.toNat % 2 ^ (8 * k) = m % 2 ^ (8 * k) →
      (pushSmallWord k v acc).data.toList = acc.data.toList ++ decodeBytesAux m k := by
  induction k with
  | zero =>
    intro v m acc _ _
    simp [pushSmallWord, decodeBytesAux]
  | succ k ih =>
    intro v m acc hk hmodEq
    simp only [pushSmallWord, decodeBytesAux]
    have hbyte : v.toUInt8 = UInt8.ofNat (m % 256) := by
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      have h1 : v.toNat % 256 = m % 256 := by
        have hdvd : 256 ∣ 2 ^ (8 * (k + 1)) := by
          rw [pow2_8_succ]; exact ⟨2 ^ (8 * k), rfl⟩
        calc v.toNat % 256
            = (v.toNat % 2 ^ (8 * (k + 1))) % 256 := (Nat.mod_mod_of_dvd _ hdvd).symm
          _ = (m % 2 ^ (8 * (k + 1))) % 256 := by rw [hmodEq]
          _ = m % 256 := Nat.mod_mod_of_dvd _ hdvd
      change v.toNat % 256 = (m % 256) % 256
      rw [h1, Nat.mod_mod]
    have hshVal : (v >>> 8).toNat = v.toNat / 256 := by
      change v.toNat >>> (8 % 64) = v.toNat / 256
      rw [Nat.shiftRight_eq_div_pow]
    have hmodNext : (v >>> 8).toNat % 2 ^ (8 * k) = (m / 256) % 2 ^ (8 * k) := by
      rw [hshVal]
      have h1 : (v.toNat / 256) % 2 ^ (8 * k) = (v.toNat % (256 * 2 ^ (8 * k))) / 256 := by
        rw [Nat.mul_comm 256, Nat.mod_mul_left_div_self]
      have h2 : (m / 256) % 2 ^ (8 * k) = (m % (256 * 2 ^ (8 * k))) / 256 := by
        rw [Nat.mul_comm 256, Nat.mod_mul_left_div_self]
      rw [h1, h2, ← pow2_8_succ, hmodEq]
    rw [ih (v >>> 8) (m / 256) (acc.push v.toUInt8) (by omega) hmodNext,
      ba_push_data_toList, hbyte, List.append_assoc, List.singleton_append]

private theorem decodeIntoBytes_toList (len n : Nat) (acc : ByteArray) :
    (decodeIntoBytes n len acc).data.toList = acc.data.toList ++ decodeBytesAux n len := by
  unfold decodeIntoBytes
  by_cases h0 : len = 0
  · subst h0; simp [decodeBytesAux]
  · simp only [h0, ↓reduceIte]
    by_cases h8 : len ≤ 8
    · simp only [h8, ↓reduceIte]
      apply pushSmallWord_toList len n.toUInt64 n acc h8
      have hdvd : 2 ^ (8 * len) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      change (n % 2 ^ 64) % 2 ^ (8 * len) = n % 2 ^ (8 * len)
      exact Nat.mod_mod_of_dvd n hdvd
    · simp only [h8, ↓reduceIte]
      let mid := len / 2
      have hhi_eq : n >>> (8 * mid) = n / 2 ^ (8 * mid) := Nat.shiftRight_eq_div_pow n (8 * mid)
      have hlo_eq : n - ((n >>> (8 * mid)) <<< (8 * mid)) = n % 2 ^ (8 * mid) := by
        rw [hhi_eq, Nat.shiftLeft_eq]
        have hdm := Nat.div_add_mod n (2 ^ (8 * mid))
        rw [Nat.mul_comm] at hdm
        omega
      have h1 := decodeIntoBytes_toList mid (n - ((n >>> (8 * mid)) <<< (8 * mid))) acc
      have h2 := decodeIntoBytes_toList (len - mid) (n >>> (8 * mid))
        (decodeIntoBytes (n - ((n >>> (8 * mid)) <<< (8 * mid))) mid acc)
      rw [h2, h1, List.append_assoc, hlo_eq, hhi_eq]
      have hsum : len = mid + (len - mid) := by omega
      calc acc.data.toList ++
            (decodeBytesAux (n % 2 ^ (8 * mid)) mid ++
              decodeBytesAux (n / 2 ^ (8 * mid)) (len - mid))
          = acc.data.toList ++ decodeBytesAux n (mid + (len - mid)) := by
            rw [decodeBytesAux_add]
        _ = acc.data.toList ++ decodeBytesAux n len := by rw [← hsum]
termination_by len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by decide)
  · omega

public theorem decodeByteArray_data_toList (n : Nat) :
    (decodeByteArray n).data.toList = decodeBytes n := by
  unfold decodeByteArray decodeBytes
  dsimp only
  rw [decodeIntoBytes_toList]
  rfl

public theorem decodeByteArray_size (n : Nat) :
    (decodeByteArray n).size = byteLen n := by
  have hlen : (decodeByteArray n).data.toList.length = (decodeBytes n).length :=
    congrArg List.length (decodeByteArray_data_toList n)
  rw [decodeBytes_length] at hlen
  exact hlen

public theorem decodeByteArray_encodeByteArray (ba : ByteArray) :
    decodeByteArray (encodeByteArray ba) = ba := by
  have hlist : (decodeByteArray (encodeByteArray ba)).data.toList = ba.data.toList := by
    rw [decodeByteArray_data_toList, encodeByteArray_eq_encodeBytes, decodeBytes_encodeBytes]
  cases h1 : decodeByteArray (encodeByteArray ba)
  cases ba
  rw [h1] at hlist
  congr 1
  exact Array.ext' hlist

/-! ## 3. Kernel-Fast Byte Slices of a `Nat` Literal -/

/-- Little-endian value of bytes `[off, off + len)` of `n`: one native shift and one modulus. -/
@[expose] public def natSlice (n off len : Nat) : Nat :=
  (n >>> (8 * off)) % 2 ^ (8 * len)

public theorem littleEndian_decodeBytesAux_eq (n k : Nat) :
    littleEndian (decodeBytesAux n k) = n % 2 ^ (8 * k) :=
  littleEndian_decodeBytesAux n k

public theorem decodeBytesAux_mod (n k : Nat) :
    decodeBytesAux (n % 2 ^ (8 * k)) k = decodeBytesAux n k := by
  have h := decodeBytesAux_add n k 0
  simpa [decodeBytesAux] using h.symm

/-- Decoding `bs.length` bytes of `n` yields `bs` iff the low `8 * bs.length` bits of `n` are
`littleEndian bs`. -/
public theorem decodeBytesAux_eq_iff (n : Nat) (bs : List UInt8) :
    decodeBytesAux n bs.length = bs ↔ n % 2 ^ (8 * bs.length) = littleEndian bs := by
  constructor
  · intro h
    rw [← littleEndian_decodeBytesAux_eq, h]
  · intro h
    rw [← decodeBytesAux_mod, h, decodeBytesAux_littleEndian]

public theorem drop_decodeBytesAux (n k off : Nat) :
    (decodeBytesAux n k).drop off = decodeBytesAux (n >>> (8 * off)) (k - off) := by
  induction off generalizing n k with
  | zero => simp
  | succ off ih =>
    cases k with
    | zero => simp [decodeBytesAux]
    | succ k =>
      simp only [decodeBytesAux, List.drop_succ_cons, ih, Nat.add_sub_add_right]
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        pow2_8_succ]

public theorem take_decodeBytesAux (n : Nat) {k len : Nat} (h : len ≤ k) :
    (decodeBytesAux n k).take len = decodeBytesAux n len := by
  induction len generalizing n k with
  | zero => simp [decodeBytesAux]
  | succ len ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [decodeBytesAux, List.take_succ_cons]
      rw [ih (n / 256) (k := k) (by omega)]

/-- Bytes `[off, off + len)` of the low `k` bytes of `n` are the low `len` bytes of
`n >>> (8 * off)`. -/
public theorem slice_decodeBytesAux (n : Nat) {k off len : Nat} (h : off + len ≤ k) :
    ((decodeBytesAux n k).drop off).take len = decodeBytesAux (n >>> (8 * off)) len := by
  rw [drop_decodeBytesAux, take_decodeBytesAux _ (by omega)]

/-- Kernel-fast slice comparison: bytes `[off, off + bs.length)` of the low `k` bytes of `n`
equal `bs` iff `natSlice n off bs.length = littleEndian bs`. -/
public theorem slice_decodeBytesAux_eq_iff (n : Nat) {k off : Nat} (bs : List UInt8)
    (h : off + bs.length ≤ k) :
    ((decodeBytesAux n k).drop off).take bs.length = bs ↔
      natSlice n off bs.length = littleEndian bs := by
  rw [slice_decodeBytesAux n h, decodeBytesAux_eq_iff, natSlice]

public theorem getElem_decodeBytesAux_eq (n k i : Nat) (hi : i < k) :
    (decodeBytesAux n k)[i]'(by rw [decodeBytesAux_length]; exact hi) = getByteRaw n i := by
  rw [getElem_decodeBytesAux n k i hi, getByteRaw, Nat.shiftRight_eq_div_pow]

/-! ## 4. `SizedBytes`: Length-Tagged Byte Literals (Native Buffer Wire Format) -/

/-- A byte string as two kernel `Nat` literals: its byte length `len` and its length-sentineled
little-endian encoding `n` (`encodeBytes`). Wire format of every native input/output buffer. -/
public structure SizedBytes where
  len : Nat
  n : Nat
  deriving Repr, BEq, DecidableEq

/-- `b` is well formed: bit `8 * b.len` is the top set bit (the sentinel) of `b.n`. -/
@[expose] public def SizedBytes.Valid (b : SizedBytes) : Prop :=
  b.n >>> (8 * b.len) = 1

/-- Kernel-fast decision of `SizedBytes.Valid`: one native `Nat.shiftRight`. -/
@[expose] public def SizedBytes.valid (b : SizedBytes) : Bool :=
  decide (b.n >>> (8 * b.len) = 1)

/-- The bytes denoted by `b`: always exactly `b.len` bytes, valid or not. -/
@[expose] public def SizedBytes.toList (b : SizedBytes) : List UInt8 :=
  decodeBytesAux b.n b.len

/-- Runtime bytes of `b` via the portable `O(N log N)` decoder. -/
@[expose] public def SizedBytes.toByteArray (b : SizedBytes) : ByteArray :=
  decodeIntoBytes b.n b.len (ByteArray.emptyWithCapacity b.len)

/-- Encode a byte list. -/
@[expose] public def SizedBytes.ofList (bs : List UInt8) : SizedBytes :=
  ⟨bs.length, encodeBytes bs⟩

/-- Encode runtime bytes via the portable `O(N log N)` encoder. -/
@[expose] public def SizedBytes.ofByteArray (ba : ByteArray) : SizedBytes :=
  ⟨ba.size, encodeByteArray ba⟩

/-- Encode `x mod 2 ^ (8 * len)` as `len` little-endian bytes (e.g. `len = 8 * k` for `k` limbs). -/
@[expose] public def SizedBytes.ofNat (len x : Nat) : SizedBytes :=
  ⟨len, x % 2 ^ (8 * len) + 2 ^ (8 * len)⟩

/-- The little-endian `Nat` value of the bytes of `b` (`b.n` without its sentinel). -/
@[expose] public def SizedBytes.toNat (b : SizedBytes) : Nat :=
  b.n % 2 ^ (8 * b.len)

public theorem SizedBytes.valid_iff (b : SizedBytes) : b.valid = true ↔ b.Valid := by
  simp [SizedBytes.valid, SizedBytes.Valid]

/-- **Kernel-fast validity**: the single shift `b.n >>> (8 * b.len) = 1` certifies both that
`b.n` is a length-sentineled encoding and that it encodes exactly `b.len` bytes. -/
public theorem SizedBytes.valid_iff_isEncodedBytes (b : SizedBytes) :
    b.valid = true ↔ IsEncodedBytes b.n ∧ byteLen b.n = b.len := by
  rw [SizedBytes.valid_iff]
  exact isEncodedBytes_and_byteLen_iff_shiftRight.symm

public theorem SizedBytes.toList_length (b : SizedBytes) : b.toList.length = b.len :=
  decodeBytesAux_length b.n b.len

public theorem SizedBytes.toList_eq_decodeBytes {b : SizedBytes} (h : b.Valid) :
    b.toList = decodeBytes b.n := by
  rw [SizedBytes.toList, decodeBytes, byteLen_of_shiftRight_eq_one h]

public theorem SizedBytes.getElem_toList (b : SizedBytes) (i : Nat) (hi : i < b.len) :
    b.toList[i]'(by rw [SizedBytes.toList_length]; exact hi) = getByteRaw b.n i :=
  getElem_decodeBytesAux_eq b.n b.len i hi

public theorem SizedBytes.littleEndian_toList (b : SizedBytes) :
    littleEndian b.toList = b.toNat :=
  littleEndian_decodeBytesAux_eq b.n b.len

public theorem SizedBytes.ofList_valid (bs : List UInt8) : (SizedBytes.ofList bs).Valid :=
  isEncodedBytes_and_byteLen_iff_shiftRight.mp
    ⟨isEncodedBytes_encodeBytes bs, byteLen_encodeBytes bs⟩

public theorem SizedBytes.toList_ofList (bs : List UInt8) :
    (SizedBytes.ofList bs).toList = bs := by
  have h := decodeBytes_encodeBytes bs
  rwa [decodeBytes, byteLen_encodeBytes] at h

/-- The encoding is canonical: a valid `b` is the encoding of its own bytes. -/
public theorem SizedBytes.ofList_toList {b : SizedBytes} (h : b.Valid) :
    SizedBytes.ofList b.toList = b := by
  have henc := encodeBytes_decodeBytes (isEncodedBytes_of_shiftRight_eq_one h)
  rw [← SizedBytes.toList_eq_decodeBytes h] at henc
  cases b
  simp only [SizedBytes.ofList, SizedBytes.mk.injEq]
  exact ⟨SizedBytes.toList_length _, henc⟩

/-- Valid `SizedBytes` are determined by the bytes they denote. -/
public theorem SizedBytes.eq_of_toList_eq {a b : SizedBytes} (ha : a.Valid) (hb : b.Valid)
    (h : a.toList = b.toList) : a = b := by
  rw [← SizedBytes.ofList_toList ha, ← SizedBytes.ofList_toList hb, h]

/-- A valid `b` is its little-endian value plus the sentinel `2 ^ (8 * b.len)`. -/
public theorem SizedBytes.n_eq_toNat_add {b : SizedBytes} (h : b.Valid) :
    b.n = b.toNat + 2 ^ (8 * b.len) := by
  have henc := congrArg SizedBytes.n (SizedBytes.ofList_toList h)
  simp only [SizedBytes.ofList, encodeBytes, SizedBytes.littleEndian_toList,
    SizedBytes.toList_length] at henc
  exact henc.symm

public theorem SizedBytes.ofByteArray_eq_ofList (ba : ByteArray) :
    SizedBytes.ofByteArray ba = SizedBytes.ofList ba.data.toList := by
  simp only [SizedBytes.ofByteArray, SizedBytes.ofList, encodeByteArray_eq_encodeBytes]
  rfl

public theorem SizedBytes.ofByteArray_valid (ba : ByteArray) :
    (SizedBytes.ofByteArray ba).Valid := by
  rw [SizedBytes.ofByteArray_eq_ofList]
  exact SizedBytes.ofList_valid _

/-- Runtime-to-kernel bridge: the literal built from `ba` denotes exactly the bytes of `ba`. -/
public theorem SizedBytes.toList_ofByteArray (ba : ByteArray) :
    (SizedBytes.ofByteArray ba).toList = ba.data.toList := by
  rw [SizedBytes.ofByteArray_eq_ofList, SizedBytes.toList_ofList]

/-- Kernel-to-runtime bridge: the runtime decoder yields exactly the denoted bytes. -/
public theorem SizedBytes.toByteArray_data_toList (b : SizedBytes) :
    b.toByteArray.data.toList = b.toList := by
  rw [SizedBytes.toByteArray, decodeIntoBytes_toList]
  rfl

private theorem byteArray_eq_of_toList_eq {a b : ByteArray}
    (h : a.data.toList = b.data.toList) : a = b := by
  cases a
  cases b
  congr 1
  exact Array.ext' h

public theorem SizedBytes.toByteArray_ofByteArray (ba : ByteArray) :
    (SizedBytes.ofByteArray ba).toByteArray = ba :=
  byteArray_eq_of_toList_eq
    ((SizedBytes.toByteArray_data_toList _).trans (SizedBytes.toList_ofByteArray ba))

public theorem SizedBytes.ofByteArray_toByteArray {b : SizedBytes} (h : b.Valid) :
    SizedBytes.ofByteArray b.toByteArray = b := by
  rw [SizedBytes.ofByteArray_eq_ofList, SizedBytes.toByteArray_data_toList,
    SizedBytes.ofList_toList h]

/-- On valid literals `toByteArray` is the existing `decodeByteArray` codec. -/
public theorem SizedBytes.toByteArray_eq_decodeByteArray {b : SizedBytes} (h : b.Valid) :
    b.toByteArray = decodeByteArray b.n :=
  byteArray_eq_of_toList_eq (by
    rw [SizedBytes.toByteArray_data_toList, decodeByteArray_data_toList,
      SizedBytes.toList_eq_decodeBytes h])

public theorem SizedBytes.ofNat_valid (len x : Nat) : (SizedBytes.ofNat len x).Valid := by
  have hlt : x % 2 ^ (8 * len) < 2 ^ (8 * len) := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [SizedBytes.Valid, SizedBytes.ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt]

public theorem SizedBytes.toNat_ofNat (len x : Nat) :
    (SizedBytes.ofNat len x).toNat = x % 2 ^ (8 * len) := by
  simp only [SizedBytes.toNat, SizedBytes.ofNat, Nat.add_mod_right, Nat.mod_mod]

end LeanQbe.T.Native

/-! ## 5. Canonical Byte/Word Helpers & `NatBytesCore` Bridge Theorems -/

namespace LeanQbe.T.Native.NatBytes

export LeanQbe.T.NatBytesCore (
  u64Mod u32Mod sizedBytesLenAux sizedBytesLen? decodeBytesNatAux decodeBytesNat?
  littleEndianNat encodeBytesNat readWord64 littleEndianWords
)

/-- Convert a `List UInt8` byte buffer to its pure `List Nat` representation (`0..255`). -/
@[expose] public def bytesToNats (bs : List UInt8) : List Nat :=
  bs.map UInt8.toNat

/-- Encode a `List UInt8` byte buffer as a length-sentineled `SizedBytes` `Nat`. -/
@[expose] public def encodeBytesU8 (bs : List UInt8) : Nat :=
  encodeBytesNat (bytesToNats bs)

/-- Encode a natural number modulo `2^64` as 8 little-endian bytes. -/
@[expose] public def encodeU64LE (v : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((v >>> (8 * i)) &&& 0xFF)

/-- Decode a little-endian unsigned `Nat` from a byte list. -/
@[expose] public def decodeU64LE (bs : List UInt8) : Nat :=
  littleEndianNat (bs.map UInt8.toNat)

/-- Canonical byte projection of a `List Nat` linear memory (`x mod 256`). -/
@[expose] public def memToBytes (mem : List Nat) : List UInt8 :=
  mem.map fun x => UInt8.ofNat (x % 256)

end LeanQbe.T.Native.NatBytes

namespace LeanQbe.T.Native

open LeanQbe.T.NatBytesCore

public protected abbrev bytesToNats := NatBytes.bytesToNats
public protected abbrev encodeBytesU8 := NatBytes.encodeBytesU8
public protected abbrev encodeU64LE := NatBytes.encodeU64LE
public protected abbrev decodeU64LE := NatBytes.decodeU64LE
public protected abbrev memToBytes := NatBytes.memToBytes

private theorem natShiftRight_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

private theorem natShiftLeft_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b :=
  Nat.shiftLeft_eq a b

private theorem sizedBytesLenAux_lt (n acc k : Nat) :
    sizedBytesLenAux n acc k < acc + 2 ^ k := by
  induction k generalizing acc with
  | zero => simp [sizedBytesLenAux]
  | succ k ih =>
    cases n with
    | zero =>
      simp only [sizedBytesLenAux]
      have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
      omega
    | succ m =>
      simp only [sizedBytesLenAux]
      have hstep : Nat.shiftLeft 1 k = 2 ^ k := by rw [natShiftLeft_eq, Nat.one_mul]
      rw [hstep, Nat.pow_succ, Nat.mul_two]
      cases Nat.ble 1 (Nat.shiftRight (m + 1) (8 * (acc + 2 ^ k))) with
      | true => simp only [↓reduceIte]; have := ih (acc + 2 ^ k); omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; have := ih acc; omega

private theorem shiftRight_ge_one_iff {n L : Nat}
    (hval : Nat.shiftRight n (8 * L) = 1) (m : Nat) :
    1 ≤ Nat.shiftRight n (8 * m) ↔ m ≤ L := by
  have ⟨hlo, hhi⟩ := shiftRight_eq_one_bounds.mp hval
  rw [natShiftRight_eq, Nat.le_div_iff_mul_le (Nat.two_pow_pos _), Nat.one_mul]
  constructor
  · intro hge
    by_cases hle : m ≤ L
    · exact hle
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 * L + 1 ≤ 8 * m by omega)
      omega
  · intro hle
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hlo

private theorem sizedBytesLenAux_eq (n L k acc : Nat)
    (hval : Nat.shiftRight n (8 * L) = 1) (hlo : acc ≤ L) (hhi : L < acc + 2 ^ k) :
    sizedBytesLenAux n acc k = L := by
  have hnpos : 0 < n := by
    rw [natShiftRight_eq] at hval
    cases n with
    | zero => simp at hval
    | succ _ => exact Nat.zero_lt_succ _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
  induction k generalizing acc with
  | zero => simp only [sizedBytesLenAux]; omega
  | succ k ih =>
    simp only [sizedBytesLenAux]
    have hstep : Nat.shiftLeft 1 k = 2 ^ k := by rw [natShiftLeft_eq, Nat.one_mul]
    rw [hstep]
    rw [Nat.pow_succ, Nat.mul_two] at hhi
    by_cases hcmp : acc + 2 ^ k ≤ L
    · have hble : Nat.ble 1 (Nat.shiftRight (m + 1) (8 * (acc + 2 ^ k))) = true :=
        Nat.ble_eq.mpr ((shiftRight_ge_one_iff hval _).mpr hcmp)
      rw [hble]; exact ih (acc + 2 ^ k) hcmp (by omega)
    · have hble : Nat.ble 1 (Nat.shiftRight (m + 1) (8 * (acc + 2 ^ k))) = false := by
        cases hc : Nat.ble 1 (Nat.shiftRight (m + 1) (8 * (acc + 2 ^ k))) with
        | false => rfl
        | true => exact absurd ((shiftRight_ge_one_iff hval _).mp (Nat.ble_eq.mp hc)) hcmp
      rw [hble]; exact ih acc hlo (by omega)

/-- Exact characterization of `sizedBytesLen?`: length `L < 2^28` with sentinel at bit `8 * L`. -/
public theorem sizedBytesLen?_eq_some_iff {n L : Nat} :
    sizedBytesLen? n = some L ↔ L < 2 ^ 28 ∧ Nat.shiftRight n (8 * L) = 1 := by
  unfold sizedBytesLen?
  dsimp only
  constructor
  · intro h
    cases hc : Nat.beq (Nat.shiftRight n (8 * sizedBytesLenAux n 0 28)) 1 with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h; cases h
      have hlt := sizedBytesLenAux_lt n 0 28
      rw [Nat.zero_add] at hlt
      exact ⟨hlt, Nat.beq_eq.mp hc⟩
  · rintro ⟨hlt, hval⟩
    rw [sizedBytesLenAux_eq n L 28 0 hval (Nat.zero_le L) (by omega), hval]; rfl

/-- Exact bridge between pure-`Nat` `sizedBytesLen?` and `LeanQbe.T.Native.NatBytes`. -/
public theorem sizedBytesLen?_iff_native {n L : Nat} :
    sizedBytesLen? n = some L ↔
      L < 2 ^ 28 ∧ IsEncodedBytes n ∧ byteLen n = L := by
  rw [sizedBytesLen?_eq_some_iff, isEncodedBytes_and_byteLen_iff_shiftRight]; rfl

private theorem littleEndian_memToBytes (bs : List Nat) :
    littleEndian (NatBytes.memToBytes bs) = littleEndianNat bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    change (UInt8.ofNat (b % 256)).toNat + 256 * littleEndian (NatBytes.memToBytes rest) =
      (b % 256) + 256 * littleEndianNat rest
    rw [u8_ofNat_mod256_toNat, ih]

private theorem encodeBytesNat_eq_encodeBytes_memToBytes (bs : List Nat) :
    encodeBytesNat bs = encodeBytes (NatBytes.memToBytes bs) := by
  unfold encodeBytesNat encodeBytes
  rw [littleEndian_memToBytes, NatBytes.memToBytes, List.length_map, natShiftLeft_eq, Nat.one_mul]

private theorem memToBytes_map_toNat (bs : List UInt8) :
    NatBytes.memToBytes (bs.map UInt8.toNat) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    change UInt8.ofNat (b.toNat % 256) :: NatBytes.memToBytes (rest.map UInt8.toNat) = b :: rest
    rw [Nat.mod_eq_of_lt b.toNat_lt, UInt8.ofNat_toNat, ih]

/-- Exact bit-for-bit equality between `encodeBytesNat` and `LeanQbe.T.Native.encodeBytes`. -/
public theorem encodeBytesNat_eq_native (bs : List UInt8) :
    encodeBytesNat (bs.map UInt8.toNat) = encodeBytes bs := by
  rw [encodeBytesNat_eq_encodeBytes_memToBytes, memToBytes_map_toNat]

public theorem sizedBytesLen?_encodeBytesNat {bs : List Nat} (hlen : bs.length < 2 ^ 28) :
    sizedBytesLen? (encodeBytesNat bs) = some bs.length := by
  rw [encodeBytesNat_eq_encodeBytes_memToBytes, sizedBytesLen?_iff_native]
  exact ⟨hlen, isEncodedBytes_encodeBytes _, by simp [byteLen_encodeBytes, NatBytes.memToBytes]⟩

private theorem decodeBytesNatAux_eq_map_native (n k : Nat) :
    decodeBytesNatAux n k = (decodeBytesAux n k).map UInt8.toNat := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [decodeBytesNatAux, decodeBytesAux, List.map_cons, u8_ofNat_mod256_toNat, ih]

/-- Exact bit-for-bit equality between `decodeBytesNat?` and `LeanQbe.T.Native.decodeBytes`. -/
public theorem decodeBytesNat?_eq_native {n L : Nat} (h : sizedBytesLen? n = some L) :
    decodeBytesNat? n = some ((decodeBytes n).map UInt8.toNat) := by
  have hnat := (sizedBytesLen?_iff_native.mp h).2.2
  simp [decodeBytesNat?, decodeBytes, h, hnat, decodeBytesNatAux_eq_map_native]

private theorem map_toNat_memToBytes {bs : List Nat} (h : ∀ b ∈ bs, b < 256) :
    (NatBytes.memToBytes bs).map UInt8.toNat = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    change (UInt8.ofNat (b % 256)).toNat :: (NatBytes.memToBytes rest).map UInt8.toNat = b :: rest
    rw [u8_ofNat_mod256_toNat, Nat.mod_eq_of_lt (h b List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

public theorem decodeBytesNat?_encodeBytesNat {bs : List Nat}
    (hbytes : ∀ b ∈ bs, b < 256) (hlen : bs.length < 2 ^ 28) :
    decodeBytesNat? (encodeBytesNat bs) = some bs := by
  rw [decodeBytesNat?_eq_native (sizedBytesLen?_encodeBytesNat hlen),
    encodeBytesNat_eq_encodeBytes_memToBytes, decodeBytes_encodeBytes,
    map_toNat_memToBytes hbytes]

end LeanQbe.T.Native

namespace LeanQbe.T.Native.NatBytes

export LeanQbe.T.Native (
  sizedBytesLen?_eq_some_iff sizedBytesLen?_iff_native
  sizedBytesLen?_encodeBytesNat decodeBytesNat?_encodeBytesNat
  encodeBytesNat_eq_native decodeBytesNat?_eq_native
)

end LeanQbe.T.Native.NatBytes
