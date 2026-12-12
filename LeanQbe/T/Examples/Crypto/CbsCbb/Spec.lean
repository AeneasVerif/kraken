/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Mathematical Specification: BoringSSL `CBS` / `CBB` (`bytestring.h`)

Zero compiler, IR, or architecture imports (`Init`-only, `<= std3`):
- Big-endian `u16` / `u24` / `u32` wire encoders and decoders (`encodeU16BE`, `encodeU24BE`,
  `encodeU32BE`, `decodeU16BE`, `decodeU24BE`, `decodeU32BE`).
- Functional `CBS` cursor readers (`cbsGetU8`, `cbsGetU16`, `cbsGetU24`, `cbsGetU32`,
  `cbsGetBytes`, `cbsGetU8LenPrefixed`, `cbsGetU16LenPrefixed`).
- Bounded-capacity `CBB` builders (`cbbAddU8`, `cbbAddU16`, `cbbAddU24`, `cbbAddBytes`,
  `cbbAddU8LenPrefixed`, `cbbAddU16LenPrefixed`).
- RFC 8446 §7.1 TLS 1.3 `HkdfLabel` serialization and parsing (`asciiBytes`, `encodeHkdfLabel`,
  `decodeHkdfLabel`).
- Pure round-trip soundness theorems and kernel-verified (`decide`) concrete BoringSSL `CBS` /
  `CBB` wire test vectors (`"derived"`, `"c hs traffic"`, `"key"`, `"iv"`, and `TLSCiphertext`
  5-byte record headers).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.CbsCbb

@[expose] public section

/-! ## 1. Big-Endian Wire Encoders & Decoders -/

/-- Big-endian 2-byte (`uint16_t`) wire encoding. -/
def encodeU16BE (v : Nat) : List UInt8 :=
  [UInt8.ofNat ((v / 256) % 256), UInt8.ofNat (v % 256)]

/-- Big-endian 3-byte (`uint24`) wire encoding. -/
def encodeU24BE (v : Nat) : List UInt8 :=
  [UInt8.ofNat ((v / 65536) % 256), UInt8.ofNat ((v / 256) % 256), UInt8.ofNat (v % 256)]

/-- Big-endian 4-byte (`uint32_t`) wire encoding. -/
def encodeU32BE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat ((v / 16777216) % 256), UInt8.ofNat ((v / 65536) % 256),
    UInt8.ofNat ((v / 256) % 256), UInt8.ofNat (v % 256) ]

/-- Big-endian 2-byte (`uint16_t`) wire decoding. -/
def decodeU16BE (b0 b1 : UInt8) : Nat :=
  b0.toNat * 256 + b1.toNat

/-- Big-endian 3-byte (`uint24`) wire decoding. -/
def decodeU24BE (b0 b1 b2 : UInt8) : Nat :=
  b0.toNat * 65536 + b1.toNat * 256 + b2.toNat

/-- Big-endian 4-byte (`uint32_t`) wire decoding. -/
def decodeU32BE (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat

/-! ## 2. BoringSSL `CBS` Functional Reader Specification -/

/-- Read one byte from `bs`, returning `(byte, rest)` on success. -/
def cbsGetU8 : List UInt8 → Option (UInt8 × List UInt8)
  | b0 :: rest => some (b0, rest)
  | [] => none

/-- Read a big-endian `u16` from `bs`, returning `(val, rest)` on success. -/
def cbsGetU16 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: rest => some (decodeU16BE b0 b1, rest)
  | _ => none

/-- Read a big-endian `u24` from `bs`, returning `(val, rest)` on success. -/
def cbsGetU24 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: rest => some (decodeU24BE b0 b1 b2, rest)
  | _ => none

/-- Read a big-endian `u32` from `bs`, returning `(val, rest)` on success. -/
def cbsGetU32 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest => some (decodeU32BE b0 b1 b2 b3, rest)
  | _ => none

/-- Read `n` bytes from `bs`, returning `(prefix, rest)` if `n ≤ bs.length`. -/
def cbsGetBytes (bs : List UInt8) (n : Nat) : Option (List UInt8 × List UInt8) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

/-- Read a `u8`-length-prefixed byte slice from `bs`. -/
def cbsGetU8LenPrefixed (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match cbsGetU8 bs with
  | none => none
  | some (n, rest) => cbsGetBytes rest n.toNat

/-- Read a big-endian `u16`-length-prefixed byte slice from `bs`. -/
def cbsGetU16LenPrefixed (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match cbsGetU16 bs with
  | none => none
  | some (n, rest) => cbsGetBytes rest n

/-! ## 3. BoringSSL `CBB` Bounded-Buffer Builder Specification -/

/-- Append `v : UInt8` to `buf` within fixed capacity `cap`. -/
def cbbAddU8 (buf : List UInt8) (cap : Nat) (v : UInt8) : Option (List UInt8) :=
  if buf.length + 1 ≤ cap then some (buf ++ [v]) else none

/-- Append big-endian `v < 2^16` to `buf` within fixed capacity `cap`. -/
def cbbAddU16 (buf : List UInt8) (cap : Nat) (v : Nat) : Option (List UInt8) :=
  if v < 2 ^ 16 ∧ buf.length + 2 ≤ cap then some (buf ++ encodeU16BE v) else none

/-- Append big-endian `v < 2^24` to `buf` within fixed capacity `cap`. -/
def cbbAddU24 (buf : List UInt8) (cap : Nat) (v : Nat) : Option (List UInt8) :=
  if v < 2 ^ 24 ∧ buf.length + 3 ≤ cap then some (buf ++ encodeU24BE v) else none

/-- Append `data` bytes to `buf` within fixed capacity `cap`. -/
def cbbAddBytes (buf : List UInt8) (cap : Nat) (data : List UInt8) : Option (List UInt8) :=
  if buf.length + data.length ≤ cap then some (buf ++ data) else none

/-- Append `u8`-length-prefixed `data` (`data.length < 256`) within fixed capacity `cap`. -/
def cbbAddU8LenPrefixed (buf : List UInt8) (cap : Nat) (data : List UInt8) :
    Option (List UInt8) :=
  if data.length < 256 ∧ buf.length + 1 + data.length ≤ cap then
    some (buf ++ [UInt8.ofNat data.length] ++ data)
  else none

/-- Append big-endian `u16`-length-prefixed `data` (`data.length < 65536`) within `cap`. -/
def cbbAddU16LenPrefixed (buf : List UInt8) (cap : Nat) (data : List UInt8) :
    Option (List UInt8) :=
  if data.length < 65536 ∧ buf.length + 2 + data.length ≤ cap then
    some (buf ++ encodeU16BE data.length ++ data)
  else none

/-! ## 4. RFC 8446 §7.1 TLS 1.3 `HkdfLabel` Wire Format -/

/-- Convert an ASCII string to its byte sequence. -/
def asciiBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- Encode RFC 8446 §7.1 `HkdfLabel`: `u16(outLen) || u8(6 + |label|) || "tls13 " || label ||
u8(|ctx|) || ctx`. -/
def encodeHkdfLabel (outLen : Nat) (label ctx : List UInt8) : List UInt8 :=
  encodeU16BE outLen ++ [UInt8.ofNat (6 + label.length)] ++ asciiBytes "tls13 " ++
    label ++ [UInt8.ofNat ctx.length] ++ ctx

/-- Parse RFC 8446 §7.1 `HkdfLabel` using `CBS` primitives, verifying the `"tls13 "` prefix and
consuming the entire input buffer. -/
def decodeHkdfLabel (bs : List UInt8) : Option (Nat × List UInt8 × List UInt8) :=
  match cbsGetU16 bs with
  | none => none
  | some (outLen, r1) =>
    match cbsGetU8LenPrefixed r1 with
    | none => none
    | some (fullLabel, r2) =>
      match cbsGetBytes fullLabel 6 with
      | none => none
      | some (pfx, label) =>
        if pfx == asciiBytes "tls13 " then
          match cbsGetU8LenPrefixed r2 with
          | none => none
          | some (ctx, r3) =>
            if r3.isEmpty then some (outLen, label, ctx) else none
        else
          none

/-! ## 5. Pure Round-Trip Theorems -/

private theorem take_append_exact : ∀ (xs ys : List UInt8), (xs ++ ys).take xs.length = xs
  | [], _ => rfl
  | x :: xs, ys => congrArg (x :: ·) (take_append_exact xs ys)

private theorem drop_append_exact : ∀ (xs ys : List UInt8), (xs ++ ys).drop xs.length = ys
  | [], _ => rfl
  | _ :: xs, ys => drop_append_exact xs ys

theorem cbsGetU16_encodeU16BE {v : Nat} {tail : List UInt8} (hv : v < 2 ^ 16) :
    cbsGetU16 (encodeU16BE v ++ tail) = some (v, tail) := by
  have hv' : v < 65536 := hv
  simp only [encodeU16BE, List.cons_append, List.nil_append, cbsGetU16, decodeU16BE,
    UInt8.toNat_ofNat', Nat.mod_mod]
  exact congrArg (fun x => some (x, tail)) (by omega)

theorem cbsGetU24_encodeU24BE {v : Nat} {tail : List UInt8} (hv : v < 2 ^ 24) :
    cbsGetU24 (encodeU24BE v ++ tail) = some (v, tail) := by
  have hv' : v < 16777216 := hv
  have hde : ((v / 65536) % 256) * 65536 + ((v / 256) % 256) * 256 + v % 256 = v := by
    have hq1 : v / 256 = (v / 256) % 256 + (v / 65536) * 256 := by omega
    have hq2 : v / 65536 < 256 := by omega
    have hm2 : (v / 65536) % 256 = v / 65536 := Nat.mod_eq_of_lt hq2
    omega
  simp only [encodeU24BE, List.cons_append, List.nil_append, cbsGetU24, decodeU24BE,
    UInt8.toNat_ofNat', Nat.mod_mod]
  exact congrArg (fun x => some (x, tail)) hde

theorem cbsGetU32_encodeU32BE {v : Nat} {tail : List UInt8} (hv : v < 2 ^ 32) :
    cbsGetU32 (encodeU32BE v ++ tail) = some (v, tail) := by
  have hv' : v < 4294967296 := hv
  have hde : ((v / 16777216) % 256) * 16777216 + ((v / 65536) % 256) * 65536 +
      ((v / 256) % 256) * 256 + v % 256 = v := by
    have hq1 : v / 256 = (v / 256) % 256 + (v / 65536) * 256 := by omega
    have hq2 : v / 65536 = (v / 65536) % 256 + (v / 16777216) * 256 := by omega
    have hq3 : v / 16777216 < 256 := by omega
    have hm3 : (v / 16777216) % 256 = v / 16777216 := Nat.mod_eq_of_lt hq3
    omega
  simp only [encodeU32BE, List.cons_append, List.nil_append, cbsGetU32, decodeU32BE,
    UInt8.toNat_ofNat', Nat.mod_mod]
  exact congrArg (fun x => some (x, tail)) hde

theorem cbsGetU8_cbbAddU8_drop {buf out tail : List UInt8} {cap : Nat} {v : UInt8}
    (h : cbbAddU8 buf cap v = some out) :
    cbsGetU8 (out.drop buf.length ++ tail) = some (v, tail) := by
  simp only [cbbAddU8] at h
  split at h
  · cases h
    rw [drop_append_exact]
    simp [cbsGetU8]
  · cases h

theorem cbsGetU8_cbbAddU8 {cap : Nat} {v : UInt8} {out tail : List UInt8}
    (h : cbbAddU8 [] cap v = some out) :
    cbsGetU8 (out ++ tail) = some (v, tail) := by
  simpa using cbsGetU8_cbbAddU8_drop (tail := tail) h

theorem cbsGetU16_cbbAddU16_drop {buf out tail : List UInt8} {cap v : Nat}
    (h : cbbAddU16 buf cap v = some out) :
    cbsGetU16 (out.drop buf.length ++ tail) = some (v, tail) := by
  simp only [cbbAddU16] at h
  split at h
  · rename_i hcond
    cases h
    rw [drop_append_exact]
    exact cbsGetU16_encodeU16BE hcond.1
  · cases h

theorem cbsGetU16_cbbAddU16 {cap v : Nat} {out tail : List UInt8}
    (h : cbbAddU16 [] cap v = some out) :
    cbsGetU16 (out ++ tail) = some (v, tail) := by
  simpa using cbsGetU16_cbbAddU16_drop (tail := tail) h

theorem cbsGetU24_cbbAddU24_drop {buf out tail : List UInt8} {cap v : Nat}
    (h : cbbAddU24 buf cap v = some out) :
    cbsGetU24 (out.drop buf.length ++ tail) = some (v, tail) := by
  simp only [cbbAddU24] at h
  split at h
  · rename_i hcond
    cases h
    rw [drop_append_exact]
    exact cbsGetU24_encodeU24BE hcond.1
  · cases h

theorem cbsGetU24_cbbAddU24 {cap v : Nat} {out tail : List UInt8}
    (h : cbbAddU24 [] cap v = some out) :
    cbsGetU24 (out ++ tail) = some (v, tail) := by
  simpa using cbsGetU24_cbbAddU24_drop (tail := tail) h

theorem cbsGetBytes_cbbAddBytes_drop {buf data out tail : List UInt8} {cap : Nat}
    (h : cbbAddBytes buf cap data = some out) :
    cbsGetBytes (out.drop buf.length ++ tail) data.length = some (data, tail) := by
  simp only [cbbAddBytes] at h
  split at h
  · cases h
    rw [drop_append_exact]
    simp only [cbsGetBytes, List.length_append]
    rw [ite_eq_left (Nat.le_add_right _ _), take_append_exact, drop_append_exact]
  · cases h

theorem cbsGetBytes_cbbAddBytes {cap : Nat} {data out tail : List UInt8}
    (h : cbbAddBytes [] cap data = some out) :
    cbsGetBytes (out ++ tail) data.length = some (data, tail) := by
  simpa using cbsGetBytes_cbbAddBytes_drop (tail := tail) h

private theorem cbsGetU8LenPrefixed_cons {xs tail : List UInt8} (hxs : xs.length < 256) :
    cbsGetU8LenPrefixed (UInt8.ofNat xs.length :: (xs ++ tail)) = some (xs, tail) := by
  simp only [cbsGetU8LenPrefixed, cbsGetU8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hxs,
    cbsGetBytes, List.length_append]
  rw [ite_eq_left (Nat.le_add_right _ _), take_append_exact, drop_append_exact]

theorem cbsGetU8LenPrefixed_cbbAddU8LenPrefixed_drop {buf data out tail : List UInt8} {cap : Nat}
    (h : cbbAddU8LenPrefixed buf cap data = some out) :
    cbsGetU8LenPrefixed (out.drop buf.length ++ tail) = some (data, tail) := by
  simp only [cbbAddU8LenPrefixed] at h
  split at h
  · rename_i hcond
    cases h
    rw [List.append_assoc, drop_append_exact, List.cons_append, List.nil_append]
    exact cbsGetU8LenPrefixed_cons hcond.1
  · cases h

theorem cbsGetU8LenPrefixed_cbbAddU8LenPrefixed {cap : Nat} {data out tail : List UInt8}
    (h : cbbAddU8LenPrefixed [] cap data = some out) :
    cbsGetU8LenPrefixed (out ++ tail) = some (data, tail) := by
  simpa using cbsGetU8LenPrefixed_cbbAddU8LenPrefixed_drop (tail := tail) h

theorem cbsGetU16LenPrefixed_cbbAddU16LenPrefixed_drop {buf data out tail : List UInt8} {cap : Nat}
    (h : cbbAddU16LenPrefixed buf cap data = some out) :
    cbsGetU16LenPrefixed (out.drop buf.length ++ tail) = some (data, tail) := by
  simp only [cbbAddU16LenPrefixed] at h
  split at h
  · rename_i hcond
    cases h
    rw [List.append_assoc, drop_append_exact, List.append_assoc]
    simp only [cbsGetU16LenPrefixed, cbsGetU16_encodeU16BE hcond.1,
      cbsGetBytes, List.length_append]
    rw [ite_eq_left (Nat.le_add_right _ _), take_append_exact, drop_append_exact]
  · cases h

theorem cbsGetU16LenPrefixed_cbbAddU16LenPrefixed {cap : Nat} {data out tail : List UInt8}
    (h : cbbAddU16LenPrefixed [] cap data = some out) :
    cbsGetU16LenPrefixed (out ++ tail) = some (data, tail) := by
  simpa using cbsGetU16LenPrefixed_cbbAddU16LenPrefixed_drop (tail := tail) h

theorem decodeHkdfLabel_encodeHkdfLabel {outLen : Nat} {label ctx : List UInt8}
    (hout : outLen < 65536) (hlab : 6 + label.length < 256) (hctx : ctx.length < 256) :
    decodeHkdfLabel (encodeHkdfLabel outLen label ctx) = some (outLen, label, ctx) := by
  have hpfxLen : (asciiBytes "tls13 ").length = 6 := by decide
  have hfullLen : (asciiBytes "tls13 " ++ label).length < 256 := by
    rw [List.length_append, hpfxLen]; exact hlab
  have hlenEq : 6 + label.length = (asciiBytes "tls13 " ++ label).length := by
    rw [List.length_append, hpfxLen]
  have henc : encodeHkdfLabel outLen label ctx =
      encodeU16BE outLen ++
        (UInt8.ofNat (asciiBytes "tls13 " ++ label).length ::
          ((asciiBytes "tls13 " ++ label) ++
            (UInt8.ofNat ctx.length :: (ctx ++ [])))) := by
    simp only [encodeHkdfLabel, hlenEq, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil]
  rw [henc]
  simp only [decodeHkdfLabel, cbsGetU16_encodeU16BE hout, cbsGetU8LenPrefixed_cons hfullLen]
  simp only [cbsGetBytes, List.length_append, hpfxLen]
  rw [ite_eq_left (Nat.le_add_right 6 label.length)]
  have htk : (asciiBytes "tls13 " ++ label).take 6 = asciiBytes "tls13 " := by
    simp [hpfxLen]
  have hdp : (asciiBytes "tls13 " ++ label).drop 6 = label := by
    simp [hpfxLen]
  rw [htk, hdp]
  simp only [beq_self_eq_true, ↓reduceIte, cbsGetU8LenPrefixed_cons hctx, List.isEmpty_nil]

/-! ## 6. Concrete BoringSSL `CBS` / `CBB` Wire Test Vectors (`decide`) -/

/-- RFC 8446 §7.1 TLS 1.3 `"derived"` `HkdfLabel` (`outLen = 32`, empty context). -/
theorem test_hkdfLabel_derived :
    encodeHkdfLabel 32 (asciiBytes "derived") [] =
      [ 0x00, 0x20, 0x0d,
        0x74, 0x6c, 0x73, 0x31, 0x33, 0x20,
        0x64, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64,
        0x00 ] ∧
    decodeHkdfLabel (encodeHkdfLabel 32 (asciiBytes "derived") []) =
      some (32, asciiBytes "derived", []) := by
  decide

/-- RFC 8446 §7.1 TLS 1.3 `"c hs traffic"` `HkdfLabel` (`outLen = 32`, 4-byte transcript hash
prefix). -/
theorem test_hkdfLabel_c_hs_traffic :
    encodeHkdfLabel 32 (asciiBytes "c hs traffic") [0xaa, 0xbb, 0xcc, 0xdd] =
      [ 0x00, 0x20, 0x12,
        0x74, 0x6c, 0x73, 0x31, 0x33, 0x20,
        0x63, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63,
        0x04, 0xaa, 0xbb, 0xcc, 0xdd ] ∧
    decodeHkdfLabel (encodeHkdfLabel 32 (asciiBytes "c hs traffic") [0xaa, 0xbb, 0xcc, 0xdd]) =
      some (32, asciiBytes "c hs traffic", [0xaa, 0xbb, 0xcc, 0xdd]) := by
  decide

/-- RFC 8446 §7.3 TLS 1.3 `"key"` `HkdfLabel` (`outLen = 16`, empty context). -/
theorem test_hkdfLabel_key :
    encodeHkdfLabel 16 (asciiBytes "key") [] =
      [ 0x00, 0x10, 0x09,
        0x74, 0x6c, 0x73, 0x31, 0x33, 0x20,
        0x6b, 0x65, 0x79,
        0x00 ] ∧
    decodeHkdfLabel (encodeHkdfLabel 16 (asciiBytes "key") []) =
      some (16, asciiBytes "key", []) := by
  decide

/-- RFC 8446 §7.3 TLS 1.3 `"iv"` `HkdfLabel` (`outLen = 12`, empty context). -/
theorem test_hkdfLabel_iv :
    encodeHkdfLabel 12 (asciiBytes "iv") [] =
      [ 0x00, 0x0c, 0x08,
        0x74, 0x6c, 0x73, 0x31, 0x33, 0x20,
        0x69, 0x76,
        0x00 ] ∧
    decodeHkdfLabel (encodeHkdfLabel 12 (asciiBytes "iv") []) =
      some (12, asciiBytes "iv", []) := by
  decide

/-- RFC 8446 §5.2 `TLSCiphertext` 5-byte record header `[0x17, 0x03, 0x03, hi, lo]` + payload
framing via `CBB` and `CBS`. -/
theorem test_tls_ciphertext_record_header :
    (do
      let b0 ← cbbAddU8 [] 16 0x17
      let b1 ← cbbAddU16 b0 16 0x0303
      cbbAddU16LenPrefixed b1 16 [0xde, 0xad, 0xbe, 0xef]) =
        some [0x17, 0x03, 0x03, 0x00, 0x04, 0xde, 0xad, 0xbe, 0xef] ∧
    (do
      let (ct, r1) ← cbsGetU8 [0x17, 0x03, 0x03, 0x00, 0x04, 0xde, 0xad, 0xbe, 0xef]
      let (ver, r2) ← cbsGetU16 r1
      let (pay, r3) ← cbsGetU16LenPrefixed r2
      some (ct, ver, pay, r3)) =
        some (0x17, 0x0303, [0xde, 0xad, 0xbe, 0xef], []) := by
  decide

/-- Handshake `u24` length and `u32` big-endian round-trip test vectors. -/
theorem test_u24_u32_wire_vectors :
    cbbAddU24 [] 8 0x010203 = some [0x01, 0x02, 0x03] ∧
    cbsGetU24 [0x01, 0x02, 0x03, 0xff] = some (0x010203, [0xff]) ∧
    encodeU32BE 0x12345678 = [0x12, 0x34, 0x56, 0x78] ∧
    cbsGetU32 [0x12, 0x34, 0x56, 0x78] = some (0x12345678, []) := by
  decide

/-! ## 7. Extended Big-Endian Wire Encoders/Decoders (`u64`, Generic `encodeBE`) -/

/-- Big-endian `k`-byte wire encoding of `v` (least-significant `k` bytes). -/
def encodeBE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, v => encodeBE k (v / 256) ++ [UInt8.ofNat (v % 256)]

theorem encodeBE_length (k v : Nat) : (encodeBE k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [encodeBE, ih]

theorem encodeBE_cons_step (k v : Nat) :
    UInt8.ofNat ((v / 256 ^ k) % 256) :: encodeBE k v = encodeBE (k + 1) v := by
  induction k generalizing v with
  | zero => simp [encodeBE]
  | succ k ih =>
    simp only [encodeBE]
    rw [← List.cons_append, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256,
      ← Nat.div_div_eq_div_mul, ih (v / 256)]
    rfl

theorem encodeBE_1 (v : Nat) : encodeBE 1 v = [UInt8.ofNat (v % 256)] := rfl

theorem encodeBE_2 (v : Nat) : encodeBE 2 v = encodeU16BE v := rfl

theorem encodeBE_3 (v : Nat) : encodeBE 3 v = encodeU24BE v := by
  simp only [encodeBE, encodeU24BE, List.nil_append, List.cons_append,
    Nat.div_div_eq_div_mul]

/-- Big-endian 8-byte (`uint64_t`) wire encoding. -/
def encodeU64BE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat ((v / 72057594037927936) % 256),
    UInt8.ofNat ((v / 281474976710656) % 256),
    UInt8.ofNat ((v / 1099511627776) % 256),
    UInt8.ofNat ((v / 4294967296) % 256),
    UInt8.ofNat ((v / 16777216) % 256),
    UInt8.ofNat ((v / 65536) % 256),
    UInt8.ofNat ((v / 256) % 256),
    UInt8.ofNat (v % 256) ]

/-- Big-endian 8-byte (`uint64_t`) wire decoding. -/
def decodeU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Nat :=
  b0.toNat * 72057594037927936 + b1.toNat * 281474976710656 +
  b2.toNat * 1099511627776 + b3.toNat * 4294967296 +
  b4.toNat * 16777216 + b5.toNat * 65536 + b6.toNat * 256 + b7.toNat

/-! ## 8. Extended `CBS` / `CBB` Functional Specifications -/

/-- Read a big-endian `u64` from `bs`, returning `(val, rest)` on success. -/
def cbsGetU64 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      some (decodeU64BE b0 b1 b2 b3 b4 b5 b6 b7, rest)
  | _ => none

/-- Advance `bs` by `n` bytes if `n ≤ bs.length`. -/
def cbsSkip (bs : List UInt8) (n : Nat) : Option (List UInt8) :=
  if n ≤ bs.length then some (bs.drop n) else none

/-- Copy `n` bytes from `bs`, returning `(copied, rest)` if `n ≤ bs.length`. -/
def cbsCopyBytes (bs : List UInt8) (n : Nat) : Option (List UInt8 × List UInt8) :=
  cbsGetBytes bs n

/-- Read a big-endian `u24`-length-prefixed byte slice from `bs`. -/
def cbsGetU24LenPrefixed (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match cbsGetU24 bs with
  | none => none
  | some (n, rest) => cbsGetBytes rest n

/-- Constant-time-equivalent byte-slice equality check (`CBS_mem_equal`). -/
def cbsMemEqual (bs expected : List UInt8) : Bool :=
  bs == expected

/-- Append big-endian `v < 2^32` to `buf` within fixed capacity `cap`. -/
def cbbAddU32 (buf : List UInt8) (cap v : Nat) : Option (List UInt8) :=
  if v < 2 ^ 32 ∧ buf.length + 4 ≤ cap then some (buf ++ encodeU32BE v) else none

/-- Append big-endian `v < 2^64` to `buf` within fixed capacity `cap`. -/
def cbbAddU64 (buf : List UInt8) (cap v : Nat) : Option (List UInt8) :=
  if v < 2 ^ 64 ∧ buf.length + 8 ≤ cap then some (buf ++ encodeU64BE v) else none

/-- Append big-endian `u24`-length-prefixed `data` (`data.length < 2^24`) within `cap`. -/
def cbbAddU24LenPrefixed (buf : List UInt8) (cap : Nat) (data : List UInt8) :
    Option (List UInt8) :=
  if data.length < 2 ^ 24 ∧ buf.length + 3 + data.length ≤ cap then
    some (buf ++ encodeU24BE data.length ++ data)
  else none

/-- Checked RFC 8446 §7.1 `HkdfLabel` encoder validating all wire-format length bounds. -/
def encodeHkdfLabelChecked (outLen : Nat) (label ctx : List UInt8) : Option (List UInt8) :=
  if outLen < 65536 ∧ 6 + label.length < 256 ∧ ctx.length < 256 then
    some (encodeHkdfLabel outLen label ctx)
  else none

/-! ## 9. Pure Stateful `CBB` Model (`CbbState`: Poison Latching & Child Stack) -/

/-- Pure mathematical model of BoringSSL's `CBB` state:
- `buf`: bytes written so far;
- `cap`: current buffer capacity;
- `canResize`: whether `buf` may dynamically grow (`CBB_init` vs `CBB_init_fixed`);
- `error`: sticky poison flag latched on any write/flush failure (`cbb.cc:183`);
- `children`: stack of active pending length-prefixed children `(offset, pendingLenLen)`,
  innermost child at head. -/
structure CbbState where
  buf : List UInt8
  cap : Nat
  canResize : Bool
  error : Bool
  children : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Initialize a fixed-capacity `CbbState` (`CBB_init_fixed`). -/
def CbbState.initFixed (cap : Nat) : CbbState :=
  { buf := [], cap, canResize := false, error := false, children := [] }

/-- Initialize a dynamically resizable `CbbState` (`CBB_init`). -/
def CbbState.initDyn (cap : Nat) : CbbState :=
  { buf := [], cap, canResize := true, error := false, children := [] }

/-- Latch the sticky `error` poison bit and detach all children (`cbb_on_error`). -/
def CbbState.poison (st : CbbState) : CbbState :=
  { st with error := true, children := [] }

/-- Flush the innermost pending child `(offset, pendLen)` into `st.buf`. -/
def CbbState.flushOne (st : CbbState) : CbbState × Bool :=
  if st.error then (st, false)
  else match st.children with
    | [] => (st, true)
    | (off, pend) :: rest =>
      let childStart := off + pend
      if childStart ≤ st.buf.length then
        let payloadLen := st.buf.length - childStart
        if payloadLen < 256 ^ pend then
          let buf' := st.buf.take off ++ encodeBE pend payloadLen ++ st.buf.drop childStart
          ({ st with buf := buf', children := rest }, true)
        else (st.poison, false)
      else (st.poison, false)

/-- Iteratively flush all pending children bottom-up (`CBB_flush`). -/
def CbbState.flush (st : CbbState) : CbbState × Bool :=
  if st.error then (st, false)
  else go st.children.length st
where
  go : Nat → CbbState → CbbState × Bool
    | 0, s => (s, s.children.isEmpty && !s.error)
    | k + 1, s =>
      if s.children.isEmpty then (s, true)
      else
        let (s', ok) := s.flushOne
        if ok then go k s' else (s', false)

/-- Discard the active child and roll back `st.buf` to its start offset (`CBB_discard_child`). -/
def CbbState.discardChild (st : CbbState) : CbbState :=
  match st.children with
  | [] => st
  | (off, _) :: rest => { st with buf := st.buf.take off, children := rest }

/-- Reserve `n` bytes on the active `CbbState` (doubling capacity if `canResize`, poisoning on
overflow). -/
def CbbState.reserve (st : CbbState) (n : Nat) : CbbState × Bool :=
  if st.error then (st, false)
  else
    let newLen := st.buf.length + n
    if newLen ≤ st.cap then (st, true)
    else if st.canResize then
      let newCap := max (st.cap * 2) newLen
      ({ st with cap := newCap }, true)
    else (st.poison, false)

/-- Commit `data` written into previously reserved space (`CBB_did_write`). -/
def CbbState.didWrite (st : CbbState) (data : List UInt8) : CbbState × Bool :=
  if st.error || st.buf.length + data.length > st.cap then
    (st, false)
  else
    ({ st with buf := st.buf ++ data }, true)

/-- Reserve and append `data` to the active `CbbState` (`CBB_add_bytes`). -/
def CbbState.addBytes (st : CbbState) (data : List UInt8) : CbbState × Bool :=
  let (s1, ok) := st.reserve data.length
  if !ok then (s1, false)
  else ({ s1 with buf := s1.buf ++ data }, true)

/-- Open a new `lenLen`-byte length-prefixed child (`CBB_add_u{8,16,24}_length_prefixed`). -/
def CbbState.addLenPrefixed (st : CbbState) (lenLen : Nat) : CbbState × Bool :=
  let (s1, ok) := st.reserve lenLen
  if !ok then (s1, false)
  else
    let off := s1.buf.length
    ({ s1 with
        buf := s1.buf ++ List.replicate lenLen 0
        children := (off, lenLen) :: s1.children }, true)

/-- Flush and finalize a top-level `CbbState` (`CBB_finish`). -/
def CbbState.finish (st : CbbState) : CbbState × Option (List UInt8) :=
  let (s1, ok) := st.flush
  if ok then (s1, some s1.buf) else (s1, none)

/-! ## 10. Extended Round-Trip & `CbbState` Invariant Theorems -/

private theorem nat_div_add_mod_comm (n d : Nat) : (n / d) * d + n % d = n := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod n d

theorem cbsGetU64_encodeU64BE {v : Nat} {tail : List UInt8} (hv : v < 2 ^ 64) :
    cbsGetU64 (encodeU64BE v ++ tail) = some (v, tail) := by
  have hstep : ∀ (x k : Nat), (x / (k * 256)) * (k * 256) + ((x / k) % 256) * k =
      (x / k) * k := by
    intro x k
    have h := nat_div_add_mod_comm (x / k) 256
    rw [Nat.div_div_eq_div_mul] at h
    have hm := congrArg (· * k) h
    simp only [Nat.add_mul, Nat.mul_assoc] at hm
    rwa [Nat.mul_comm 256 k] at hm
  have htopLt : v / 72057594037927936 < 256 := by
    apply Nat.div_lt_of_lt_mul
    exact hv
  have htop : (v / 72057594037927936) % 256 = v / 72057594037927936 :=
    Nat.mod_eq_of_lt htopLt
  have hde :
      ((v / 72057594037927936) % 256) * 72057594037927936 +
      ((v / 281474976710656) % 256) * 281474976710656 +
      ((v / 1099511627776) % 256) * 1099511627776 +
      ((v / 4294967296) % 256) * 4294967296 +
      ((v / 16777216) % 256) * 16777216 +
      ((v / 65536) % 256) * 65536 +
      ((v / 256) % 256) * 256 + v % 256 = v := by
    rw [htop,
      hstep v 281474976710656, hstep v 1099511627776, hstep v 4294967296,
      hstep v 16777216, hstep v 65536, hstep v 256, nat_div_add_mod_comm v 256]
  simp only [encodeU64BE, List.cons_append, List.nil_append, cbsGetU64, decodeU64BE,
    UInt8.toNat_ofNat', Nat.mod_mod]
  exact congrArg (fun x => some (x, tail)) hde

theorem cbsGetU32_cbbAddU32_drop {buf out tail : List UInt8} {cap v : Nat}
    (h : cbbAddU32 buf cap v = some out) :
    cbsGetU32 (out.drop buf.length ++ tail) = some (v, tail) := by
  simp only [cbbAddU32] at h
  split at h
  · rename_i hcond
    cases h
    rw [drop_append_exact]
    exact cbsGetU32_encodeU32BE hcond.1
  · cases h

theorem cbsGetU64_cbbAddU64_drop {buf out tail : List UInt8} {cap v : Nat}
    (h : cbbAddU64 buf cap v = some out) :
    cbsGetU64 (out.drop buf.length ++ tail) = some (v, tail) := by
  simp only [cbbAddU64] at h
  split at h
  · rename_i hcond
    cases h
    rw [drop_append_exact]
    exact cbsGetU64_encodeU64BE hcond.1
  · cases h

theorem cbsGetU24LenPrefixed_cbbAddU24LenPrefixed_drop {buf data out tail : List UInt8} {cap : Nat}
    (h : cbbAddU24LenPrefixed buf cap data = some out) :
    cbsGetU24LenPrefixed (out.drop buf.length ++ tail) = some (data, tail) := by
  simp only [cbbAddU24LenPrefixed] at h
  split at h
  · rename_i hcond
    cases h
    rw [List.append_assoc, drop_append_exact, List.append_assoc]
    simp only [cbsGetU24LenPrefixed, cbsGetU24_encodeU24BE hcond.1,
      cbsGetBytes, List.length_append]
    rw [ite_eq_left (Nat.le_add_right _ _), take_append_exact, drop_append_exact]
  · cases h

theorem cbsSkip_append (pfx rest : List UInt8) :
    cbsSkip (pfx ++ rest) pfx.length = some rest := by
  simp only [cbsSkip, List.length_append]
  rw [ite_eq_left (Nat.le_add_right _ _), drop_append_exact]

theorem cbsMemEqual_iff (a b : List UInt8) : cbsMemEqual a b = true ↔ a = b := by
  simp [cbsMemEqual]

theorem decodeHkdfLabel_encodeHkdfLabelChecked {outLen : Nat} {label ctx out : List UInt8}
    (h : encodeHkdfLabelChecked outLen label ctx = some out) :
    decodeHkdfLabel out = some (outLen, label, ctx) := by
  simp only [encodeHkdfLabelChecked] at h
  split at h
  · rename_i hc
    cases h
    exact decodeHkdfLabel_encodeHkdfLabel hc.1 hc.2.1 hc.2.2
  · cases h

theorem CbbState.flush_poisoned (st : CbbState) (he : st.error = true) :
    st.flush = (st, false) := by
  simp [CbbState.flush, he]

theorem CbbState.reserve_poisoned (st : CbbState) (n : Nat) (he : st.error = true) :
    st.reserve n = (st, false) := by
  simp [CbbState.reserve, he]

theorem CbbState.addBytes_poisoned (st : CbbState) (data : List UInt8) (he : st.error = true) :
    st.addBytes data = (st, false) := by
  simp [CbbState.addBytes, CbbState.reserve_poisoned st data.length he]

theorem CbbState.finish_poisoned (st : CbbState) (he : st.error = true) :
    st.finish = (st, none) := by
  simp [CbbState.finish, CbbState.flush_poisoned st he]

private theorem CbbState.reserve_ok_preserves {st s1 : CbbState} {n : Nat}
    (h : st.reserve n = (s1, true)) :
    s1.buf = st.buf ∧ s1.children = st.children ∧ s1.error = false := by
  dsimp only [CbbState.reserve] at h
  by_cases herr : st.error = true
  · simp [herr] at h
  · have hf : st.error = false := by cases he : st.error <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hle : st.buf.length + n ≤ st.cap
    · simp only [hle, ↓reduceIte, Prod.mk.injEq, and_true] at h
      subst h; exact ⟨rfl, rfl, hf⟩
    · simp only [hle, ↓reduceIte] at h
      by_cases hcr : st.canResize = true
      · simp only [hcr, ↓reduceIte, Prod.mk.injEq, and_true] at h
        subst h; exact ⟨rfl, rfl, rfl⟩
      · simp [hcr] at h

theorem CbbState.discardChild_after_addBytes {st s1 s2 : CbbState} {lenLen : Nat}
    {data : List UInt8} (h1 : st.addLenPrefixed lenLen = (s1, true))
    (h2 : s1.addBytes data = (s2, true)) :
    s2.discardChild.buf = st.buf ∧ s2.discardChild.children = st.children := by
  unfold CbbState.addLenPrefixed at h1
  rcases hr1 : st.reserve lenLen with ⟨r1, ok1⟩
  rw [hr1] at h1
  cases ok1 with
  | false => cases h1
  | true =>
    have ⟨hr1Buf, hr1Ch, _⟩ := CbbState.reserve_ok_preserves hr1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true] at h1
    subst h1
    unfold CbbState.addBytes at h2
    rcases hr2 : ({
        r1 with
        buf := r1.buf ++ List.replicate lenLen 0,
        children := (r1.buf.length, lenLen) :: r1.children
      } : CbbState).reserve data.length
      with ⟨r2, ok2⟩
    rw [hr2] at h2
    cases ok2 with
    | false => cases h2
    | true =>
      have ⟨hr2Buf, hr2Ch, _⟩ := CbbState.reserve_ok_preserves hr2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true] at h2
      subst h2
      simp only [CbbState.discardChild, hr2Ch, hr2Buf, hr1Buf, hr1Ch, List.append_assoc]
      exact ⟨take_append_exact st.buf _, trivial⟩

/-- Concrete vectors covering `u64`, `u24` length-prefix, `CbbState` poison latching,
`discardChild`, and nested child `flush`. -/
theorem test_extended_cbs_cbb_vectors :
    cbbAddU64 [] 8 0x0102030405060708 = some [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08] ∧
    cbsGetU64 [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x99] =
      some (0x0102030405060708, [0x99]) ∧
    cbbAddU24LenPrefixed [] 8 [0xaa, 0xbb, 0xcc] = some [0x00, 0x00, 0x03, 0xaa, 0xbb, 0xcc] ∧
    cbsGetU24LenPrefixed [0x00, 0x00, 0x03, 0xaa, 0xbb, 0xcc] = some ([0xaa, 0xbb, 0xcc], []) ∧
    (let (s1, ok1) := (CbbState.initFixed 2).addBytes [1, 2, 3]
     let (s2, ok2) := s1.addBytes [4]
     !ok1 && s1.error && !ok2 && s2.error) = true ∧
    (let (s1, _) := (CbbState.initFixed 16).addLenPrefixed 2
     let (s2, _) := s1.addBytes [0xde, 0xad]
     let (s3, out) := s2.finish
     !s3.error && out == some [0x00, 0x02, 0xde, 0xad]) = true ∧
    (let (s1, _) := (CbbState.initFixed 16).addLenPrefixed 1
     let (s2, _) := s1.addBytes [0x11, 0x22]
     s2.discardChild.buf == [] && s2.discardChild.children == []) = true := by
  decide

end

end LeanQbe.T.Examples.Crypto.CbsCbb
