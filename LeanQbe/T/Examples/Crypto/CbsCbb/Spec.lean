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

end

end LeanQbe.T.Examples.Crypto.CbsCbb
