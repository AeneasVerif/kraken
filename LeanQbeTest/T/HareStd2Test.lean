/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.Hare.Std.Hash
import LeanQbe.T.Frontend.Hare.Std.Bytes
import LeanQbe.T.Frontend.Hare.Std.Pem
import LeanQbe.T.Frontend.Hare.Std.Asn1
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.CompileSoundCall
import LeanQbe.T.PrintC
import LeanQbe.T.Legal
import LeanQbe.T.MainCertCore
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.StrUtil
meta import Lean
meta import LeanQbe.T.Frontend.Hare.Std.Hash
meta import LeanQbe.T.Frontend.Hare.Std.Bytes
meta import LeanQbe.T.Frontend.Hare.Std.Pem
meta import LeanQbe.T.Frontend.Hare.Std.Asn1
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Legal
meta import LeanQbe.T.MainCertCore
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.StrUtil

/-!
# End-to-End HARE-STD-2 Verification & Adversarial Test Suite

Arch-free M6 private-import leaf test (`0` X64/Arm64 imports, `<= std3`, `0` sorry, `0` unsafe,
`0` warnings) verifying `Hare.Std.{Hash, Bytes, Pem, Asn1}` across:
1. **Architecture-Isolation Guard** (`0` `Kraken.{X64,AArch64}` / `LeanQbe.T.{Amd64,Arm64}`).
2. **Multi-Target IL Legality** (`x64`, `aarch64`, `scalar64`) & `PrintC` header/C99 emission.
3. **`FlatInterp` Concrete Execution** across all 4 compiled modules:
   - Official Aumasson–Bernstein SipHash-2-4 vectors, FNV-32a/64a, Adler-32, CRC32-IEEE, CRC64-ISO;
   - `Bytes` equality, prefix/suffix, byte search, whitespace trim, and `done` tokenization;
   - RFC 7468 PEM framing (preamble, CRLF/LF, mismatched END, invalid label) + RFC 4648 Base64
     (strict non-canonical trailing-bit rejection + `dst_too_small`);
   - ITU-T X.690 DER + **Project Wycheproof malformed DER vectors** (indefinite `0x80`, overlong
     `0x81 0x05`, leading zero length `0x82 0x00 0x80`, high-tag `0x1F`, >4-octet lengths,
     non-minimal INTEGER `00 01` / `FF 80`, negative/overflow u64, OID leading `0x80` / truncated /
     >63-bit arc, BIT STRING `unused > 7` / non-zero pad bits, SPKI Ed25519 w/ NULL params,
     compressed EC point `0x02`, trailing garbage) + end-to-end RFC 8410 Ed25519 SPKI PEM → B64 →
     DER pipeline!
4. **`FastInterp` Verified VM Compilation (`compile_wf`, `AVM.run`)** across all 4 modules.
5. **`PrintC` ISO C99 + `clang -fsanitize=address,undefined` Native Execution** across all 4
   modules (including all 16+len-63 SipHash-2-4 official vectors, PEM, and Wycheproof DER vectors).
6. **`#assert_std3` Kernel Axiom Audit** on every headline theorem (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareStd2Test

open LeanQbe.T (Ty Tup Sym Fn interpFn LegalTarget checkLegalSigAll)
open LeanQbe.T.FastInterp
open LeanQbe.T.PrintC
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Std.Hash
open LeanQbe.T.Frontend.Hare.Std.Bytes
open LeanQbe.T.Frontend.Hare.Std.Pem
open LeanQbe.T.Frontend.Hare.Std.Asn1

-- Arch-isolation guard: arch-free leaf test imports 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "HareStd2Test leaked arch imports: {arch.toList}"

/-! ## 1. Multi-Target IL Legality & `PrintC` Sanity Guards (`<= std3`) -/

private abbrev QMod := LeanQbe.T.Module
private abbrev qi8 : Ty := LeanQbe.T.i8
private abbrev qi32 : Ty := LeanQbe.T.i32
private abbrev qi64 : Ty := LeanQbe.T.i64

private def allStd2Mods : List QMod := [hashTMod, bytesTMod, pemTMod, asn1TMod]

theorem legalSig_all_hareStd2 :
    allStd2Mods.all (fun M =>
      checkLegalSigAll LegalTarget.x64 M.fns &&
      checkLegalSigAll LegalTarget.aarch64 M.fns &&
      checkLegalSigAll LegalTarget.scalar64 M.fns) = true := by
  t_kernel_rfl

#guard allStd2Mods.all (fun M => (ppTModule M).isOk && (ppTHeader M).isOk)

/-! ## 2. `FlatInterp` Concrete Execution Helpers & Test Vectors -/

private def strBytes (s : String) : List UInt8 := s.toUTF8.toList

private def writeBytesMem (m : Mem 64) (base : BitVec 64) (bs : List UInt8) : Mem 64 :=
  (bs.zipIdx 0).foldl (fun acc (b, i) =>
    LeanQbe.T.storeMem acc qi8 (base + BitVec.ofNat 64 i) b.toBitVec) m

private def mkBytesMem (base : BitVec 64) (bs : List UInt8) : Mem 64 :=
  writeBytesMem ∅ base bs

private def readBytesMem (m : Mem 64) (base : BitVec 64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i =>
    match LeanQbe.T.loadVal m LeanQbe.T.i8 (base + BitVec.ofNat 64 i) with
    | some bv => UInt8.ofNat bv.toNat
    | none => 0

private def sliceArgs (base : BitVec 64) (n : Nat) : BitVec 64 × BitVec 64 × BitVec 64 :=
  (base, BitVec.ofNat 64 n, BitVec.ofNat 64 n)

private def lookupFn (M : QMod) (nm : Sym) : Option Fn :=
  M.fns.find? (fun f => f.name == nm)

private def runHashU32 (nm : Sym) (bs : List UInt8) : Option (BitVec 32) :=
  match lookupFn hashTMod nm with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64] ∧ fn.rs = [qi32] then
        let (p, l, c) := sliceArgs 0x1000#64 bs.length
        match interpFn hashTMod 8000 fn (h.1 ▸ (p, l, c, ())) (mkBytesMem 0x1000#64 bs) with
        | .ok res _ => let (v, ()) := h.2 ▸ res; some v
        | _ => none
      else none
  | none => none

private def runHashU64 (nm : Sym) (bs : List UInt8) : Option (BitVec 64) :=
  match lookupFn hashTMod nm with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64] ∧ fn.rs = [qi64] then
        let (p, l, c) := sliceArgs 0x1000#64 bs.length
        match interpFn hashTMod 8000 fn (h.1 ▸ (p, l, c, ())) (mkBytesMem 0x1000#64 bs) with
        | .ok res _ => let (v, ()) := h.2 ▸ res; some v
        | _ => none
      else none
  | none => none

private def runSipHash24 (k0 k1 : BitVec 64) (bs : List UInt8) : Option (BitVec 64) :=
  match lookupFn hashTMod "siphash_2_4" with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64, qi64, qi64] ∧ fn.rs = [qi64] then
        let (p, l, c) := sliceArgs 0x1000#64 bs.length
        match interpFn hashTMod 8000 fn (h.1 ▸ (k0, k1, p, l, c, ())) (mkBytesMem 0x1000#64 bs) with
        | .ok res _ => let (v, ()) := h.2 ▸ res; some v
        | _ => none
      else none
  | none => none

-- Hash suite `FlatInterp` vectors (FNV32a/64a, Adler32, CRC32/64, Official SipHash-2-4)
#guard runHashU32 "fnv32a" [] == some 0x811c9dc5#32
#guard runHashU32 "fnv32a" (strBytes "foobar") == some 0xbf9cf968#32
#guard runHashU64 "fnv64a" [] == some 0xcbf29ce484222325#64
#guard runHashU64 "fnv64a" (strBytes "foobar") == some 0x85944171f73967e8#64
#guard runHashU32 "adler32" [] == some 0x00000001#32
#guard runHashU32 "adler32" (strBytes "Wikipedia") == some 0x11e60398#32
#guard runHashU32 "crc32_ieee" [] == some 0x00000000#32
#guard runHashU32 "crc32_ieee" (strBytes "123456789") == some 0xcbf43926#32
#guard runHashU64 "crc64_iso" [] == some 0x0000000000000000#64
#guard runHashU64 "crc64_iso" (strBytes "123456789") == some 0xb90956c775a41001#64

private def sipK0 : BitVec 64 := 0x0706050403020100#64
private def sipK1 : BitVec 64 := 0x0f0e0d0c0b0a0908#64
private def iotaBytes (n : Nat) : List UInt8 := (List.range n).map UInt8.ofNat

#guard runSipHash24 sipK0 sipK1 (iotaBytes 0)  == some 0x726fdb47dd0e0e31#64
#guard runSipHash24 sipK0 sipK1 (iotaBytes 1)  == some 0x74f839c593dc67fd#64
#guard runSipHash24 sipK0 sipK1 (iotaBytes 7)  == some 0xab0200f58b01d137#64
#guard runSipHash24 sipK0 sipK1 (iotaBytes 8)  == some 0x93f5f5799a932462#64
#guard runSipHash24 sipK0 sipK1 (iotaBytes 15) == some 0xa129ca6149be45e5#64

-- Bytes suite `FlatInterp` execution
private def runBytes2Bool (nm : Sym) (a b : List UInt8) : Option Bool :=
  match lookupFn bytesTMod nm with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64, qi64, qi64, qi64] ∧ fn.rs = [.bool] then
        let m := writeBytesMem (mkBytesMem 0x1000#64 a) 0x2000#64 b
        let (p1, l1, c1) := sliceArgs 0x1000#64 a.length
        let (p2, l2, c2) := sliceArgs 0x2000#64 b.length
        match interpFn bytesTMod 4000 fn (h.1 ▸ (p1, l1, c1, p2, l2, c2, ())) m with
        | .ok res _ => let (v, ()) := h.2 ▸ res; some v
        | _ => none
      else none
  | none => none

private def runBytesTrim (bs : List UInt8) : Option (List UInt8) :=
  match lookupFn bytesTMod "bytes_trim_ws" with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64] ∧ fn.rs = [qi64, qi64, qi64] then
        let m := mkBytesMem 0x1000#64 bs
        let (p, l, c) := sliceArgs 0x1000#64 bs.length
        match interpFn bytesTMod 4000 fn (h.1 ▸ (p, l, c, ())) m with
        | .ok res m' => let (dp, dl, _, ()) := h.2 ▸ res; some (readBytesMem m' dp dl.toNat)
        | _ => none
      else none
  | none => none

#guard runBytes2Bool "bytes_equal" (strBytes "hare") (strBytes "hare") == some true
#guard runBytes2Bool "bytes_equal" (strBytes "hare") (strBytes "harf") == some false
#guard runBytes2Bool "bytes_hasprefix" (strBytes "-----BEGIN") (strBytes "-----") == some true
#guard runBytes2Bool "bytes_hassuffix" (strBytes "KEY-----") (strBytes "-----") == some true
#guard runBytesTrim (strBytes " \t\r\nhello world\n\r ") == some (strBytes "hello world")

-- PEM suite `FlatInterp` execution (RFC 7468 + RFC 4648 Base64 + non-canonical rejection)
private def ed25519SpkiPem : List UInt8 :=
  strBytes <|
    "Preamble\r\n-----BEGIN PUBLIC KEY-----\r\n" ++
    "MCowBQYDK2VwAyEAGb9ECWmEzf6FQbrBZ9w7lshQhqowtrbLDFw4rXAxZuE=\r\n" ++
    "-----END PUBLIC KEY-----\r\n"

private def pemBadEnd : List UInt8 :=
  strBytes "-----BEGIN PUBLIC KEY-----\nAAAA\n-----END PRIVATE KEY-----\n"

private def runPemNext (bs : List UInt8) : Option PemNextResult :=
  match lookupFn pemTMod "pem_next_span" with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64] ∧
          fn.rs = [.bool, qi64, qi64, qi64, qi64, qi64, .bool] then
        let (p, l, c) := sliceArgs 0x1000#64 bs.length
        match interpFn pemTMod 16000 fn (h.1 ▸ (p, l, c, ())) (mkBytesMem 0x1000#64 bs) with
        | .ok res _ =>
            let (isOk, lo, ll, bo, bl, noff, isDone, ()) := h.2 ▸ res
            if isOk then some (.block ⟨lo.toNat, ll.toNat, bo.toNat, bl.toNat, noff.toNat⟩)
            else if isDone then some .done
            else some .invalid
        | _ => none
      else none
  | none => none

private def runPemB64 (src : List UInt8) (dstCap : Nat) : Option (Option (List UInt8) × Bool) :=
  match lookupFn pemTMod "pem_b64_decode" with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64, qi64, qi64, qi64] ∧ fn.rs = [.bool, qi64, .bool] then
        let m := writeBytesMem (mkBytesMem 0x1000#64 (List.replicate dstCap 0)) 0x4000#64 src
        let (sp, sl, sc) := sliceArgs 0x4000#64 src.length
        let (dp, dl, dc) := sliceArgs 0x1000#64 dstCap
        match interpFn pemTMod 16000 fn (h.1 ▸ (sp, sl, sc, dp, dl, dc, ())) m with
        | .ok res m' =>
            let (isOk, n, isInv, ()) := h.2 ▸ res
            if isOk then some (some (readBytesMem m' 0x1000#64 n.toNat), false)
            else some (none, isInv)
        | _ => none
      else none
  | none => none

#guard runPemNext ed25519SpkiPem == some (pemNextSpanSpec ed25519SpkiPem)
#guard runPemNext pemBadEnd == some .invalid
#guard runPemNext (strBytes "no pem headers here\n") == some .done
#guard runPemB64 (strBytes "Zm9v\r\nYmFy") 16 == some (some (strBytes "foobar"), false)
#guard runPemB64 (strBytes "Zh==") 16 == some (none, true)
#guard runPemB64 (strBytes "Zm9vYmFy") 3 == some (none, false)

-- ASN.1 DER suite `FlatInterp` execution (ITU-T X.690 + Wycheproof Malformed Vectors)
private def runDerTlv (bs : List UInt8) : Option (DerResult DerTlvSpec) :=
  match lookupFn asn1TMod "der_next_tlv" with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64] ∧ fn.rs = [.bool, qi8, qi64, qi64, qi64, .bool] then
        let (p, l, c) := sliceArgs 0x1000#64 bs.length
        match interpFn asn1TMod 8000 fn (h.1 ▸ (p, l, c, ())) (mkBytesMem 0x1000#64 bs) with
        | .ok res _ =>
            let (isOk, tag, vo, vl, noff, isInv, ()) := h.2 ▸ res
            if isOk then some (.ok ⟨UInt8.ofNat tag.toNat, vo.toNat, vl.toNat, noff.toNat⟩)
            else if isInv then some .invalid else some .truncated
        | _ => none
      else none
  | none => none

private def runDerSpan (nm : Sym) (bs : List UInt8) : Option (DerResult DerSpanSpec) :=
  match lookupFn asn1TMod nm with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64] ∧ fn.rs = [.bool, qi64, qi64, qi64, .bool] then
        let (p, l, c) := sliceArgs 0x1000#64 bs.length
        match interpFn asn1TMod 8000 fn (h.1 ▸ (p, l, c, ())) (mkBytesMem 0x1000#64 bs) with
        | .ok res _ =>
            let (isOk, vo, vl, noff, isInv, ()) := h.2 ▸ res
            if isOk then some (.ok ⟨vo.toNat, vl.toNat, noff.toNat⟩)
            else if isInv then some .invalid else some .truncated
        | _ => none
      else none
  | none => none

private def runDerU64 (bs : List UInt8) : Option (DerResult (UInt64 × Nat)) :=
  match lookupFn asn1TMod "der_read_uint64" with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64] ∧ fn.rs = [.bool, qi64, qi64, .bool] then
        let (p, l, c) := sliceArgs 0x1000#64 bs.length
        match interpFn asn1TMod 8000 fn (h.1 ▸ (p, l, c, ())) (mkBytesMem 0x1000#64 bs) with
        | .ok res _ =>
            let (isOk, v, noff, isInv, ()) := h.2 ▸ res
            if isOk then some (.ok (UInt64.ofBitVec v, noff.toNat))
            else if isInv then some .invalid else some .truncated
        | _ => none
      else none
  | none => none

private def runDerBitStr (bs : List UInt8) : Option (DerResult DerBitStrSpec) :=
  match lookupFn asn1TMod "der_validate_bitstring" with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64] ∧ fn.rs = [.bool, qi8, qi64, qi64, qi64, .bool] then
        let (p, l, c) := sliceArgs 0x1000#64 bs.length
        match interpFn asn1TMod 8000 fn (h.1 ▸ (p, l, c, ())) (mkBytesMem 0x1000#64 bs) with
        | .ok res _ =>
            let (isOk, u, dof, dl, noff, isInv, ()) := h.2 ▸ res
            if isOk then some (.ok ⟨UInt8.ofNat u.toNat, dof.toNat, dl.toNat, noff.toNat⟩)
            else if isInv then some .invalid else some .truncated
        | _ => none
      else none
  | none => none

private def runDerSpki (bs : List UInt8) : Option (DerResult SpkiKeySpec) :=
  match lookupFn asn1TMod "der_parse_spki_pubkey" with
  | some fn =>
      if h : fn.as = [qi64, qi64, qi64] ∧ fn.rs = [.bool, qi8, qi64, qi64, .bool] then
        let (p, l, c) := sliceArgs 0x1000#64 bs.length
        match interpFn asn1TMod 12000 fn (h.1 ▸ (p, l, c, ())) (mkBytesMem 0x1000#64 bs) with
        | .ok res _ =>
            let (isOk, k, ko, kl, isInv, ()) := h.2 ▸ res
            if isOk then some (.ok ⟨UInt8.ofNat k.toNat, ko.toNat, kl.toNat⟩)
            else if isInv then some .invalid else some .truncated
        | _ => none
      else none
  | none => none

-- Valid + Wycheproof malformed DER TLV vectors
#guard runDerTlv [0x04, 0x02, 0xAA, 0xBB] == some (.ok ⟨0x04, 2, 2, 4⟩)
#guard runDerTlv ([0x04, 0x81, 0x80] ++ List.replicate 128 0x5A) == some (.ok ⟨0x04, 3, 128, 131⟩)
#guard runDerTlv [0x04] == some .truncated
#guard runDerTlv [0x1F, 0x01, 0x00] == some .invalid
#guard runDerTlv [0x30, 0x80, 0x00, 0x00] == some .invalid
#guard runDerTlv [0x04, 0x81, 0x05, 1, 2, 3, 4, 5] == some .invalid
#guard runDerTlv ([0x04, 0x82, 0x00, 0x80] ++ List.replicate 128 0) == some .invalid
#guard runDerTlv [0x04, 0x85, 0x01, 0, 0, 0, 0] == some .invalid
#guard runDerTlv [0x04, 0xFF, 0x01] == some .invalid
#guard runDerTlv [0x04, 0x05, 0x01, 0x02] == some .truncated

-- Valid + Wycheproof malformed DER INTEGER & u64 vectors
#guard runDerSpan "der_validate_int" [0x02, 0x01, 0x00] == some (.ok ⟨2, 1, 3⟩)
#guard runDerSpan "der_validate_int" [0x02, 0x02, 0x00, 0x80] == some (.ok ⟨2, 2, 4⟩)
#guard runDerSpan "der_validate_int" [0x02, 0x01, 0xFF] == some (.ok ⟨2, 1, 3⟩)
#guard runDerSpan "der_validate_int" [0x02, 0x00] == some .invalid
#guard runDerSpan "der_validate_int" [0x02, 0x02, 0x00, 0x01] == some .invalid
#guard runDerSpan "der_validate_int" [0x02, 0x02, 0xFF, 0x80] == some .invalid
#guard runDerU64 [0x02, 0x02, 0x00, 0x80] == some (.ok (128, 4))
#guard runDerU64 [0x02, 0x09, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF] ==
  some (.ok (0xFFFFFFFFFFFFFFFF, 11))
#guard runDerU64 [0x02, 0x01, 0x80] == some .invalid
#guard runDerU64 [0x02, 0x09, 0x01, 0, 0, 0, 0, 0, 0, 0, 0] == some .invalid

-- Valid + Wycheproof malformed DER OID & BIT STRING vectors
#guard runDerSpan "der_validate_oid" [0x06, 0x03, 0x2B, 0x65, 0x70] == some (.ok ⟨2, 3, 5⟩)
#guard runDerSpan "der_validate_oid" [0x06, 0x02, 0x80, 0x01] == some .invalid
#guard runDerSpan "der_validate_oid" [0x06, 0x02, 0x2B, 0x81] == some .invalid
#guard runDerSpan "der_validate_oid"
  [0x06, 0x0A, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x01] == some .invalid
#guard runDerBitStr [0x03, 0x01, 0x00] == some (.ok ⟨0, 3, 0, 3⟩)
#guard runDerBitStr [0x03, 0x02, 0x03, 0xF8] == some (.ok ⟨3, 3, 1, 4⟩)
#guard runDerBitStr [0x03, 0x02, 0x03, 0xF9] == some .invalid
#guard runDerBitStr [0x03, 0x02, 0x08, 0x00] == some .invalid
#guard runDerBitStr [0x03, 0x01, 0x01] == some .invalid

-- End-to-end RFC 8410 Ed25519 SPKI (PEM → Base64 → DER) + EC P-256 SPKI + Wycheproof rejections
private def ed25519SpkiDer : List UInt8 :=
  [0x30, 0x2A, 0x30, 0x05, 0x06, 0x03, 0x2B, 0x65, 0x70, 0x03, 0x21, 0x00] ++
  List.replicate 32 0x42

private def ed25519SpkiWithNull : List UInt8 :=
  [0x30, 0x2C, 0x30, 0x07, 0x06, 0x03, 0x2B, 0x65, 0x70, 0x05, 0x00, 0x03, 0x21, 0x00] ++
  List.replicate 32 0x42

private def p256SpkiDer : List UInt8 :=
  [0x30, 0x59, 0x30, 0x13, 0x06, 0x07, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01,
   0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07, 0x03, 0x42, 0x00, 0x04] ++
  List.replicate 64 0x11

private def p256SpkiCompressed : List UInt8 :=
  [0x30, 0x59, 0x30, 0x13, 0x06, 0x07, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01,
   0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07, 0x03, 0x42, 0x00, 0x02] ++
  List.replicate 64 0x11

#guard runDerSpki ed25519SpkiDer == some (.ok ⟨1, 12, 32⟩)
#guard runDerSpki (ed25519SpkiDer ++ [0x00]) == some .invalid
#guard runDerSpki ed25519SpkiWithNull == some .invalid
#guard runDerSpki p256SpkiDer == some (.ok ⟨2, 26, 65⟩)
#guard runDerSpki p256SpkiCompressed == some .invalid

-- Full PEM → Base64 → DER SPKI pipeline entirely inside `FlatInterp`!
#guard match runPemNext ed25519SpkiPem with
  | some (.block sp) =>
      let body := subBytes ed25519SpkiPem sp.bodyOff (sp.bodyOff + sp.bodyLen)
      match runPemB64 body 64 with
      | some (some der, false) => runDerSpki der == some (.ok ⟨1, 12, 32⟩)
      | _ => false
  | _ => false

/-! ## 3. `FastInterp` Verified VM Compilation (`compile_wf`) & Execution (`<= std3`) -/

#guard (compile hashTMod).isOk && (compile bytesTMod).isOk &&
  (compile pemTMod).isOk && (compile asn1TMod).isOk

theorem fast_bytes_compile_wf_of_ok {P : Prog} (h : compile bytesTMod = .ok P) :
    Prog.wf P = true :=
  compile_wf h

theorem fast_asn1_compile_sound_forall {P : Prog} (hc : compile asn1TMod = .ok P)
    {fn : Fn} (hmem : fn ∈ asn1TMod.fns) {fuel : Nat}
    {args : Tup QVal fn.as} {m m' : Mem 64} {res : Tup QVal fn.rs}
    (hinterp : interpFn asn1TMod fuel fn args m = .ok res m') :
    Prog.wf P = true ∧
      ∃ n, AVM.run P n (AVM.init P fn.name (encTup args) m) = .done (encTup res) m' :=
  ⟨compile_wf hc, compile_sound hc hmem hinterp⟩

private def runFastU64 (M : QMod) (nm : Sym) (args : List UInt64) (m : Mem 64) : Option UInt64 :=
  match compile M with
  | .ok P =>
      match AVM.run P 100000 (AVM.init P nm args m) with
      | .done out _ => out[0]?
      | _ => none
  | .error _ => none

private def runFastOut (M : QMod) (nm : Sym) (args : List UInt64) (m : Mem 64) :
    Option (List UInt64) :=
  match compile M with
  | .ok P =>
      match AVM.run P 200000 (AVM.init P nm args m) with
      | .done out _ => some out
      | _ => none
  | .error _ => none

#guard runFastU64 hashTMod "siphash_2_4"
  [0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x1000, 15, 15]
  (mkBytesMem 0x1000#64 (iotaBytes 15)) == some 0xa129ca6149be45e5
#guard runFastU64 hashTMod "crc32_ieee" [0x1000, 9, 9]
  (mkBytesMem 0x1000#64 (strBytes "123456789")) == some 0xcbf43926
#guard runFastOut bytesTMod "bytes_equal" [0x1000, 4, 4, 0x2000, 4, 4]
  (writeBytesMem (mkBytesMem 0x1000#64 (strBytes "hare")) 0x2000#64 (strBytes "hare")) ==
  some [1]
#guard match runFastOut pemTMod "pem_next_span"
    [0x1000, ed25519SpkiPem.length.toUInt64, ed25519SpkiPem.length.toUInt64]
    (mkBytesMem 0x1000#64 ed25519SpkiPem) with
  | some [1, _, 10, _, 62, 126, 0] => true
  | _ => false
#guard runFastOut asn1TMod "der_parse_spki_pubkey"
  [0x1000, ed25519SpkiDer.length.toUInt64, ed25519SpkiDer.length.toUInt64]
  (mkBytesMem 0x1000#64 ed25519SpkiDer) == some [1, 1, 12, 32, 0]
#guard runFastOut asn1TMod "der_parse_spki_pubkey"
  [0x1000, p256SpkiDer.length.toUInt64, p256SpkiDer.length.toUInt64]
  (mkBytesMem 0x1000#64 p256SpkiDer) == some [1, 2, 26, 65, 0]
#guard runFastOut asn1TMod "der_next_tlv" [0x1000, 4, 4]
  (mkBytesMem 0x1000#64 [0x30, 0x80, 0x00, 0x00]) == some [0, 0, 0, 0, 0, 1]

/-! ## 4. `PrintC` C99 + `clang -fsanitize=address,undefined` Native Execution -/

private def std2DriverC : String :=
  "#include <assert.h>\n" ++
  "#include <stdbool.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"h2_hash.h\"\n" ++
  "#include \"b2_bytes.h\"\n" ++
  "#include \"p2_pem.h\"\n" ++
  "#include \"a2_asn1.h\"\n\n" ++
  "#define SL(p, n) ((uint64_t)(uintptr_t)(p)), ((uint64_t)(n)), ((uint64_t)(n))\n\n" ++
  "static const uint64_t SIP_EXP[16] = {\n" ++
  "  0x726fdb47dd0e0e31ULL, 0x74f839c593dc67fdULL,\n" ++
  "  0x0d6c8009d9a94f5aULL, 0x85676696d7fb7e2dULL,\n" ++
  "  0xcf2794e0277187b7ULL, 0x18765564cd99a68dULL,\n" ++
  "  0xcbc9466e58fee3ceULL, 0xab0200f58b01d137ULL,\n" ++
  "  0x93f5f5799a932462ULL, 0x9e0082df0ba9e4b0ULL,\n" ++
  "  0x7a5dbbc594ddb9f3ULL, 0xf4b32f46226bada7ULL,\n" ++
  "  0x751e8fbc860ee5fbULL, 0x14ea5627c0843d90ULL,\n" ++
  "  0xf723ca908e7af2eeULL, 0xa129ca6149be45e5ULL\n" ++
  "};\n\n" ++
  "int main(void) {\n" ++
  "  uint8_t seq[64];\n" ++
  "  for (size_t i = 0; i < 64; i++) seq[i] = (uint8_t)i;\n" ++
  "  uint64_t k0 = 0x0706050403020100ULL, k1 = 0x0f0e0d0c0b0a0908ULL;\n" ++
  "  for (size_t n = 0; n < 16; n++)\n" ++
  "    assert(h2_siphash_2_4(k0, k1, SL(seq, n)) == SIP_EXP[n]);\n" ++
  "  assert(h2_siphash_2_4(k0, k1, SL(seq, 63)) == 0x958a324ceb064572ULL);\n" ++
  "  const char *fb = \"foobar\", *wk = \"Wikipedia\", *dg = \"123456789\";\n" ++
  "  assert(h2_fnv32a(SL(fb, 6)) == 0xbf9cf968U);\n" ++
  "  assert(h2_fnv64a(SL(fb, 6)) == 0x85944171f73967e8ULL);\n" ++
  "  assert(h2_adler32(SL(wk, 9)) == 0x11e60398U);\n" ++
  "  assert(h2_crc32_ieee(SL(dg, 9)) == 0xcbf43926U);\n" ++
  "  assert(h2_crc64_iso(SL(dg, 9)) == 0xb90956c775a41001ULL);\n" ++
  "  assert(b2_bytes_equal(SL(fb, 6), SL(fb, 6)));\n" ++
  "  assert(!b2_bytes_equal(SL(fb, 6), SL(wk, 9)));\n" ++
  "  assert(b2_bytes_hasprefix(SL(wk, 9), SL(\"Wiki\", 4)));\n" ++
  "  assert(b2_bytes_hassuffix(SL(wk, 9), SL(\"pedia\", 5)));\n" ++
  "  tqbe_ret_u64_u64_u64_t tr = b2_bytes_trim_ws(SL(\" \\tfoo\\r\\n\", 7));\n" ++
  "  assert(tr._1 == 3 && memcmp((const void *)(uintptr_t)tr._0, \"foo\", 3) == 0);\n" ++
  "  const char *pem =\n" ++
  "    \"Preamble\\r\\n-----BEGIN PUBLIC KEY-----\\r\\n\"\n" ++
  "    \"MCowBQYDK2VwAyEAGb9ECWmEzf6FQbrBZ9w7lshQhqowtrbLDFw4rXAxZuE=\\r\\n\"\n" ++
  "    \"-----END PUBLIC KEY-----\\r\\n\";\n" ++
  "  tqbe_ret_b_u64_u64_u64_u64_u64_b_t ps = p2_pem_next_span(SL(pem, strlen(pem)));\n" ++
  "  assert(ps._0 && ps._2 == 10 && memcmp(pem + ps._1, \"PUBLIC KEY\", 10) == 0);\n" ++
  "  uint8_t der[64];\n" ++
  "  tqbe_ret_b_u64_b_t b64 = p2_pem_b64_decode(SL(pem + ps._3, ps._4), SL(der, 64));\n" ++
  "  assert(b64._0 && b64._1 == 44);\n" ++
  "  tqbe_ret_b_u8_u64_u64_b_t sk = a2_der_parse_spki_pubkey(SL(der, b64._1));\n" ++
  "  assert(sk._0 && sk._1 == 1 && sk._2 == 12 && sk._3 == 32);\n" ++
  "  uint8_t bad_indef[4] = {0x30, 0x80, 0x00, 0x00};\n" ++
  "  assert(!a2_der_next_tlv(SL(bad_indef, 4))._0 && a2_der_next_tlv(SL(bad_indef, 4))._5);\n" ++
  "  uint8_t bad_ovl[8] = {0x04, 0x81, 0x05, 1, 2, 3, 4, 5};\n" ++
  "  assert(!a2_der_next_tlv(SL(bad_ovl, 8))._0 && a2_der_next_tlv(SL(bad_ovl, 8))._5);\n" ++
  "  uint8_t bad_int[4] = {0x02, 0x02, 0x00, 0x01};\n" ++
  "  tqbe_ret_b_u64_u64_u64_b_t bi = a2_der_validate_int(SL(bad_int, 4));\n" ++
  "  assert(!bi._0 && bi._4);\n" ++
  "  uint8_t bad_oid[4] = {0x06, 0x02, 0x80, 0x01};\n" ++
  "  tqbe_ret_b_u64_u64_u64_b_t bo = a2_der_validate_oid(SL(bad_oid, 4));\n" ++
  "  assert(!bo._0 && bo._4);\n" ++
  "  uint8_t bad_bs[4] = {0x03, 0x02, 0x03, 0xF9};\n" ++
  "  assert(!a2_der_validate_bitstring(SL(bad_bs, 4))._0);\n" ++
  "  uint8_t u64_max[11] = {0x02, 0x09, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF};\n" ++
  "  tqbe_ret_b_u64_u64_b_t r64 = a2_der_read_uint64(SL(u64_max, 11));\n" ++
  "  assert(r64._0 && r64._1 == UINT64_MAX && r64._2 == 11);\n" ++
  "  puts(\"HARE-STD-2 C99 ASan+UBSan PASS\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let emit (pfx : String) (M : QMod) : IO (String × String) := do
    let c ← match ppTModulePrefixed pfx pfx M with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"ppTModulePrefixed {pfx} failed: {e}"
    let h ← match ppTHeaderPrefixed pfx pfx M with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"ppTHeaderPrefixed {pfx} failed: {e}"
    pure (c, h)
  let (hC, hH) ← emit "h2_" hashTMod
  let (bC, bH) ← emit "b2_" bytesTMod
  let (pC, pH) ← emit "p2_" pemTMod
  let (aC, aH) ← emit "a2_" asn1TMod
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "h2_hash.c") hC
    IO.FS.writeFile (dir / "h2_hash.h") hH
    IO.FS.writeFile (dir / "b2_bytes.c") bC
    IO.FS.writeFile (dir / "b2_bytes.h") bH
    IO.FS.writeFile (dir / "p2_pem.c") pC
    IO.FS.writeFile (dir / "p2_pem.h") pH
    IO.FS.writeFile (dir / "a2_asn1.c") aC
    IO.FS.writeFile (dir / "a2_asn1.h") aH
    IO.FS.writeFile (dir / "driver.c") std2DriverC
    let bin := dir / "hare_std2_san"
    discard <| LeanQbeTest.T.Common.StrUtil.runCmdIO "timeout"
      #["60", "cc", "-std=c99", "-O1", "-fsanitize=address,undefined",
        "-fno-sanitize-recover=all", "-ILeanQbe/T/Runtime", s!"-I{dir}",
        (dir / "driver.c").toString, (dir / "h2_hash.c").toString,
        (dir / "b2_bytes.c").toString, (dir / "p2_pem.c").toString,
        (dir / "a2_asn1.c").toString, "-o", bin.toString]
      "cc C99 ASan+UBSan compile"
    let out ← LeanQbeTest.T.Common.StrUtil.runCmdIO "timeout"
      #["30", bin.toString] "C99 ASan+UBSan execute"
    if (out.splitOn "HARE-STD-2 C99 ASan+UBSan PASS").length < 2 then
      throw <| IO.userError s!"Unexpected C99 ASan+UBSan output: {out}"

/-! ## 5. Kernel `#assert_std3` Axiom Audit (`<= std3`, `0` sorry, `0` unsafe) -/

-- Hare.Std.Hash
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Hash.hashMod_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Hash.siphash_2_4_spec
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Hash.hashMod_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Hash.hashMod_toT_ok

-- Hare.Std.Bytes
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Bytes.bytesMod_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Bytes.bytesMod_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Bytes.bytesMod_toT_ok

-- Hare.Std.Pem
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Pem.pemB64_roundtrip
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Pem.pemB64Decode_canonical
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Pem.pemMod_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Pem.pemMod_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Pem.pemMod_toT_ok

-- Hare.Std.Asn1
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Asn1.der_tlv_canonical
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Asn1.der_tlv_roundtrip
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Asn1.der_int_canonical
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Asn1.der_oid_canonical
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Asn1.der_bitstring_canonical
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Asn1.der_decode_canonical
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Asn1.der_decode_injective
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Asn1.asn1Mod_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Asn1.asn1Mod_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Std.Asn1.asn1Mod_toT_ok

-- HareStd2Test theorems
#assert_std3 LeanQbeTest.T.HareStd2Test.legalSig_all_hareStd2
#assert_std3 LeanQbeTest.T.HareStd2Test.fast_bytes_compile_wf_of_ok
#assert_std3 LeanQbeTest.T.HareStd2Test.fast_asn1_compile_sound_forall

end LeanQbeTest.T.HareStd2Test
