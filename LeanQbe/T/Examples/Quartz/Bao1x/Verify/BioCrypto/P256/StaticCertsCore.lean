/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.StaticCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256

/-!
# NIST P-256 `BLEP-001` Errata Validator Core (`BioCrypto.P256.StaticCertsCore`)

Pure raw-encoding `BLEP-001` silicon errata validator and soundness theorems shared across
the parallel P-256 binary static-certificate shards (`StaticCertsMulti`, `StaticCertsSingle`,
`StaticCertsEcdh`, `StaticCertsVerify`, aggregated in `StaticCerts`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## Pure Raw-Encoding `BLEP-001` Silicon Errata Validator -/

/-- Fast kernel-reducible `BLEP-001` check on raw 32-bit instruction encoding `v`. -/
noncomputable def blep001Word32Nat (v : Nat) : Bool :=
  let op := v % 128
  let rd := (v / 128) % 32
  let f3 := (v / 4096) % 8
  let rs1 := (v / 32768) % 32
  let rs2 := (v / 1048576) % 32
  let f7 := (v / 33554432) % 128
  let isFifo (r : Nat) : Bool := r == 16 || r == 17 || r == 18 || r == 19
  let isUj : Bool := op == 0x17 || op == 0x37 || op == 0x6F
  let isBug2 : Bool :=
    op == 0x03 || op == 0x0F || op == 0x13 || op == 0x17 ||
    op == 0x37 || op == 0x67 || op == 0x6F || op == 0x73
  let isIType : Bool := op == 0x03 || op == 0x13 || op == 0x67
  let noFence := op != 0x0F
  let noUjExt := !isUj || (!isFifo rs1 && rs1 != 20 && rs1 != 30)
  let noBug2 := !isBug2 || rs2 != 20
  let noPhantomX30 :=
    if isBug2 && rs2 == 30 then false
    else if !isUj && (rs1 == 30 || rs2 == 30) then
      op == 0x13 && f3 == 0 && rs1 == 30 && (v / 1048576) == 0
    else true
  let noMulFifo := !(op == 0x33 && f7 == 0x01 && (isFifo rs1 || isFifo rs2))
  let noFifoAlias := !(isIType && isFifo rs1 && rs2 == rs1)
  let hasRdX20 := (op != 0x23 && op != 0x63 && op != 0x0F) && rd == 20
  let hasRs1X20 := !isUj && rs1 == 20
  let hasRs2X20 := (op == 0x23 || op == 0x33 || op == 0x63) && rs2 == 20
  let noX20 := !(hasRdX20 || hasRs1X20 || hasRs2X20)
  noFence && noUjExt && noBug2 && noPhantomX30 && noMulFifo && noFifoAlias && noX20

/-- Strict `BLEP-001` check for a 32-bit RV32IM instruction word (`lo[1:0] == 3`):
forbids `FENCE`/`FENCE.I`, `BUG1`/`EXT-rs1`, `BUG2`, `PHANTOM-X30`, `BUG3`, and direct `x20`. -/
noncomputable def blep001Word32Ok (w : BitVec 32) : Bool :=
  blep001Word32Nat w.toNat

/-- Strict `BLEP-001` check for a 16-bit RV32C instruction halfword (`hw[1:0] ≠ 3`):
forbids `C-BUG2` (`c.srli`/`c.srai`/`c.slli` with `shamt ∈ {20, 30}` and compressed
unintended `x20`/`x30` reads) and direct compressed `x20` writes. -/
noncomputable def blep001Half16Ok (hw : BitVec 16) : Bool :=
  let v := hw.toNat
  let q := v % 4
  let f3 := (v / 8192) % 8
  let cRd := (v / 128) % 32
  let cRs2 := (v / 4) % 32
  let bit12 := (v / 4096) % 2
  let shamt := bit12 * 32 + cRs2
  let noCShift :=
    !(q == 1 && f3 == 4 && ((v / 2048) % 2) == 0 && (shamt == 20 || shamt == 30)) &&
    !(q == 2 && f3 == 0 && (shamt == 20 || shamt == 30))
  let noQ2F4 :=
    if q == 2 && f3 == 4 then
      if cRs2 == 0 then cRd != 20 && cRd != 30
      else if bit12 == 0 then cRs2 != 20 && cRd != 20
      else cRs2 != 20 && cRs2 != 30 && cRd != 20 && cRd != 30
    else true
  let noSwsp := !(q == 2 && f3 == 6 && (cRs2 == 20 || cRs2 == 30))
  let noAddiSlli := !((q == 1 || q == 2) && f3 == 0 && (cRd == 20 || cRd == 30))
  let noWrX20 :=
    !(q == 1 && (f3 == 2 || f3 == 3) && cRd == 20) &&
    !(q == 2 && f3 == 2 && cRd == 20)
  noCShift && noQ2F4 && noSwsp && noAddiSlli && noWrX20

/-- Pure halfword-stream `BLEP-001` validator (zero Kraken TCB types in signature). -/
noncomputable def checkBlep001RawHalfwords : List (BitVec 16) → Bool
  | [] => true
  | [lo] =>
    if lo.toNat % 4 == 3 then false else blep001Half16Ok lo
  | lo :: hi :: rest =>
    if lo.toNat % 4 == 3 then
      blep001Word32Nat (hi.toNat * 65536 + lo.toNat) && checkBlep001RawHalfwords rest
    else
      blep001Half16Ok lo && checkBlep001RawHalfwords (hi :: rest)

/-- Combined `BioIsa.checkBioHalfwords` + strict `BLEP-001` validator on a halfword stream. -/
noncomputable def checkP256Blep001Halfwords (hws : List (BitVec 16)) : Bool :=
  checkBioHalfwords hws && checkBlep001RawHalfwords hws

theorem checkBlep001RawHalfwords_append :
    ∀ (a b : List (BitVec 16)),
      checkBlep001RawHalfwords a = true →
      checkBlep001RawHalfwords b = true →
      checkBlep001RawHalfwords (a ++ b) = true
  | [], _, _, hb => hb
  | [lo], [], ha, _ => by simpa using ha
  | [lo], hi :: rest, ha, hb => by
    unfold checkBlep001RawHalfwords at ha
    cases h3 : (lo.toNat % 4 == 3)
    · simp_all [checkBlep001RawHalfwords]
    · simp [h3] at ha
  | lo :: hi :: rest, b, ha, hb => by
    unfold checkBlep001RawHalfwords at ha
    cases h3 : (lo.toNat % 4 == 3)
    · simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ha
      simp only [List.cons_append, checkBlep001RawHalfwords, h3, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true]
      exact ⟨ha.1, checkBlep001RawHalfwords_append (hi :: rest) b ha.2 hb⟩
    · simp only [h3, ↓reduceIte, Bool.and_eq_true] at ha
      simp only [List.cons_append, checkBlep001RawHalfwords, h3, ↓reduceIte, Bool.and_eq_true]
      exact ⟨ha.1, checkBlep001RawHalfwords_append rest b ha.2 hb⟩

theorem checkBlep001RawHalfwords_flatten :
    ∀ (cs : List (List (BitVec 16))),
      cs.all checkBlep001RawHalfwords = true →
      checkBlep001RawHalfwords cs.flatten = true
  | [], _ => rfl
  | c :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact checkBlep001RawHalfwords_append c rest.flatten h.1
      (checkBlep001RawHalfwords_flatten rest h.2)

/-- Static validator for a single P-256 `.text` region:
- `.exec chunks`: every chunk passes both `checkBioHalfwords` and `checkBlep001RawHalfwords`,
- `.haltTrap n`: `n > 0` halfwords of intentional `0x0000#16` (`c.unimp`) BIO halt trap,
- `.inlinePool _`: rejected (P-256 zero-overlay binaries contain zero inline pools in `.text`). -/
noncomputable def checkP256TextRegion : BioTextRegion → Bool
  | .exec chunks => chunks.all checkP256Blep001Halfwords
  | .haltTrap n => n > 0
  | .inlinePool _ => false

/-- Combined kernel-decidable `BLEP-001` static certificate check for one P-256 BIO binary. -/
noncomputable def checkP256CryptoImage (img : BioCryptoImage) : Bool :=
  img.textRegions.all checkP256TextRegion &&
  (regionsHwLen img.textRegions * 2 == img.textBytes) &&
  ((img.rodataChunks.map List.length).sum * 4 == ((img.rodataBytes + 3) / 4) * 4) &&
  (img.imageBytes + img.peakStackBytes <= 4096) &&
  (img.rodataBase % 4 == 0) &&
  (img.imageBytes % 4 == 0) &&
  ((img.rodataBytes == 0 && img.rodataBase == 0) ||
    (img.rodataBytes > 0 && img.rodataBase == img.textBytes + img.padBytes))

private theorem regionsExecChunks_all_p256 (rs : List BioTextRegion)
    (h : rs.all checkP256TextRegion = true) :
    (regionsExecChunks rs).all checkBioHalfwords = true ∧
    (regionsExecChunks rs).all checkBlep001RawHalfwords = true := by
  induction rs with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ⟨ih1, ih2⟩ := ih h.2
    cases r with
    | exec chunks =>
      have hall := List.all_eq_true.mp h.1
      have h1 : chunks.all checkBioHalfwords = true :=
        List.all_eq_true.mpr fun c hc => (Bool.and_eq_true _ _ |>.mp (hall c hc)).1
      have h2 : chunks.all checkBlep001RawHalfwords = true :=
        List.all_eq_true.mpr fun c hc => (Bool.and_eq_true _ _ |>.mp (hall c hc)).2
      simp only [regionsExecChunks, List.map_cons, List.flatten_cons, List.all_append,
        Bool.and_eq_true]
      exact ⟨⟨h1, ih1⟩, ⟨h2, ih2⟩⟩
    | haltTrap _ | inlinePool _ =>
      simp only [regionsExecChunks, List.map_cons, List.flatten_cons, List.nil_append]
      exact ⟨ih1, ih2⟩

/-- Soundness of `checkP256CryptoImage`: extracts both `BioIsa.checkBioHalfwords` and strict
`BLEP-001` errata freedom, region validity, section lengths, 4 KiB SRAM fit, and 4B alignment. -/
theorem checkP256CryptoImage_sound (img : BioCryptoImage) (h : checkP256CryptoImage img = true) :
    checkBioHalfwords img.execHalfwords = true ∧
    checkBlep001RawHalfwords img.execHalfwords = true ∧
    img.textRegions.all checkP256TextRegion = true ∧
    img.textHalfwords.length * 2 = img.textBytes ∧
    img.rodataWords.length * 4 = ((img.rodataBytes + 3) / 4) * 4 ∧
    img.imageBytes + img.peakStackBytes ≤ 4096 ∧
    img.rodataBase % 4 = 0 ∧
    img.imageBytes % 4 = 0 := by
  simp only [checkP256CryptoImage, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hreg, htxt⟩, hro⟩, hsram⟩, hro4⟩, himg4⟩, _⟩ := h
  have ⟨hbio, hblep⟩ := regionsExecChunks_all_p256 img.textRegions hreg
  have htxt' : img.textHalfwords.length * 2 = img.textBytes := by
    rw [BioCryptoImage.textHalfwords, regionsToHalfwords_length]
    exact htxt
  have hro' : img.rodataWords.length * 4 = ((img.rodataBytes + 3) / 4) * 4 := by
    rw [BioCryptoImage.rodataWords, List.length_flatten]
    exact hro
  exact ⟨checkBioHalfwords_flatten _ hbio, checkBlep001RawHalfwords_flatten _ hblep, hreg,
    htxt', hro', hsram, hro4, himg4⟩

/-- For pure-executable trap-free worker binaries (`textRegions = [.exec cs]`), both
`checkBioHalfwords` and `checkBlep001RawHalfwords` hold directly on `img.textHalfwords`. -/
theorem checkP256_textHalfwords_of_pureExec (img : BioCryptoImage)
    (cs : List (List (BitVec 16))) (hpure : img.textRegions = [.exec cs])
    (h : checkP256CryptoImage img = true) :
    checkBioHalfwords img.textHalfwords = true ∧
    checkBlep001RawHalfwords img.textHalfwords = true := by
  have hs := checkP256CryptoImage_sound img h
  have heq : img.textHalfwords = img.execHalfwords := by
    simp [BioCryptoImage.textHalfwords, BioCryptoImage.execHalfwords, BioCryptoImage.execChunks,
      regionsToHalfwords, regionsExecChunks, BioTextRegion.toHalfwords, hpure]
  rw [heq]
  exact ⟨hs.1, hs.2.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
