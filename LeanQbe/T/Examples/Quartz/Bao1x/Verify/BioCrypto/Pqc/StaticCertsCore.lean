/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsCore

/-!
# PQC Static `BLEP-001`, KyberSlash (`0 DIV/REM`), `x19` Isolation & SRAM Core
(`BioCrypto.Pqc.StaticCertsCore`)

Pure raw-encoding static validators and soundness theorems shared across all Baochip-1x BIO
ML-KEM (FIPS 203) and ML-DSA (FIPS 204) certificate shards (`StaticCertsMlKem*`,
`StaticCertsMlDsa*`, aggregated in `StaticCertsPqc`).

Reuses `P256.checkBlep001RawHalfwords` (forbidding `BUG1`/`EXT-rs1`, `BUG2`, `PHANTOM-X30`,
`C-BUG2`, `BUG3`, `FENCE`/`FENCE.I`, and direct `x20`) and adds parametric raw-encoding
validators for KyberSlash immunity (`0 DIV/DIVU/REM/REMU`) and `MLKEM-17-H01` FIFO3 (`x19`)
isolation. Zero Kraken TCB types appear in any public theorem signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Parametric Raw-Encoding Halfword-Stream Validator -/

/-- Parametric pure halfword-stream validator applying `wPred` to every 32-bit instruction word
(`lo[1:0] == 3`) and `hPred` to every 16-bit RV32C halfword (`lo[1:0] ≠ 3`). -/
noncomputable def checkRawHalfwordsWith (wPred : Nat → Bool) (hPred : BitVec 16 → Bool) :
    List (BitVec 16) → Bool
  | [] => true
  | [lo] => if lo.toNat % 4 == 3 then false else hPred lo
  | lo :: hi :: rest =>
    if lo.toNat % 4 == 3 then
      wPred (hi.toNat * 65536 + lo.toNat) && checkRawHalfwordsWith wPred hPred rest
    else
      hPred lo && checkRawHalfwordsWith wPred hPred (hi :: rest)

theorem checkRawHalfwordsWith_append {wPred : Nat → Bool} {hPred : BitVec 16 → Bool} :
    ∀ (a b : List (BitVec 16)),
      checkRawHalfwordsWith wPred hPred a = true →
      checkRawHalfwordsWith wPred hPred b = true →
      checkRawHalfwordsWith wPred hPred (a ++ b) = true
  | [], _, _, hb => hb
  | [lo], [], ha, _ => by simpa using ha
  | [lo], hi :: rest, ha, hb => by
    unfold checkRawHalfwordsWith at ha
    cases h3 : (lo.toNat % 4 == 3) <;> simp_all [checkRawHalfwordsWith]
  | lo :: hi :: rest, b, ha, hb => by
    unfold checkRawHalfwordsWith at ha
    cases h3 : (lo.toNat % 4 == 3)
    · simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ha
      simp only [List.cons_append, checkRawHalfwordsWith, h3, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true]
      exact ⟨ha.1, checkRawHalfwordsWith_append (hi :: rest) b ha.2 hb⟩
    · simp only [h3, ↓reduceIte, Bool.and_eq_true] at ha
      simp only [List.cons_append, checkRawHalfwordsWith, h3, ↓reduceIte, Bool.and_eq_true]
      exact ⟨ha.1, checkRawHalfwordsWith_append rest b ha.2 hb⟩

theorem checkRawHalfwordsWith_flatten {wPred : Nat → Bool} {hPred : BitVec 16 → Bool} :
    ∀ (cs : List (List (BitVec 16))),
      cs.all (checkRawHalfwordsWith wPred hPred) = true →
      checkRawHalfwordsWith wPred hPred cs.flatten = true
  | [], _ => rfl
  | c :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact checkRawHalfwordsWith_append c rest.flatten h.1 (checkRawHalfwordsWith_flatten rest h.2)

/-! ## 2. KyberSlash (`0 DIV/DIVU/REM/REMU`) & `MLKEM-17-H01` (`0 x19`) Predicates -/

/-- Fast kernel-reducible KyberSlash check on raw 32-bit instruction encoding `v`:
forbids all RV32M divide/remainder opcodes (`DIV`, `DIVU`, `REM`, `REMU`:
`op = 0x33`, `funct7 = 0x01`, `funct3 ≥ 4`). -/
noncomputable def noDivRemWord32Nat (v : Nat) : Bool :=
  let op := v % 128
  let f3 := (v / 4096) % 8
  let f7 := (v / 33554432) % 128
  !(op == 0x33 && f7 == 0x01 && f3 >= 4)

/-- Pure halfword-stream KyberSlash (`0 DIV/DIVU/REM/REMU`) validator. -/
noncomputable def checkNoDivRemRawHalfwords : List (BitVec 16) → Bool :=
  checkRawHalfwordsWith noDivRemWord32Nat (fun _ => true)

theorem checkNoDivRemRawHalfwords_flatten (cs : List (List (BitVec 16)))
    (h : cs.all checkNoDivRemRawHalfwords = true) :
    checkNoDivRemRawHalfwords cs.flatten = true :=
  checkRawHalfwordsWith_flatten cs h

/-- Raw 32-bit `x19` (FIFO3) isolation check: rejects any RV32IM instruction reading or writing
`x19` (`rd`, `rs1`, or `rs2` = 19, including phantom U/J `rs1` fields). -/
noncomputable def noX19Word32Nat (v : Nat) : Bool :=
  let op := v % 128
  let rd := (v / 128) % 32
  let rs1 := (v / 32768) % 32
  let rs2 := (v / 1048576) % 32
  let hasRd :=
    op == 0x37 || op == 0x17 || op == 0x6F || op == 0x67 ||
    op == 0x03 || op == 0x13 || op == 0x33
  let hasRs1 :=
    op == 0x67 || op == 0x63 || op == 0x03 || op == 0x23 || op == 0x13 || op == 0x33
  let hasRs2 := op == 0x63 || op == 0x23 || op == 0x33
  let isUj := op == 0x17 || op == 0x37 || op == 0x6F
  !((hasRd && rd == 19) || ((hasRs1 || isUj) && rs1 == 19) || (hasRs2 && rs2 == 19))

/-- Raw 16-bit RV32C `x19` (FIFO3) isolation check (`c.slli`/`c.lwsp`/`c.jr`/`c.mv`/`c.jalr`/
`c.add`/`c.swsp`/`c.addi`/`c.li`/`c.lui` cannot reference `x19`). -/
noncomputable def noX19Half16Ok (hw : BitVec 16) : Bool :=
  let v := hw.toNat
  let q := v % 4
  let f3 := (v / 8192) % 8
  let rd5 := (v / 128) % 32
  let rs25 := (v / 4) % 32
  let badQ2 :=
    q == 2 &&
    ((f3 == 0 || f3 == 2) && rd5 == 19 ||
      f3 == 4 && (rd5 == 19 || rs25 == 19) ||
      f3 == 6 && rs25 == 19)
  let badQ1 := q == 1 && (f3 == 0 || f3 == 2 || f3 == 3) && rd5 == 19
  !(badQ2 || badQ1)

/-- Pure halfword-stream `x19` (FIFO3) isolation validator (`MLKEM-17-H01`). -/
noncomputable def checkNoX19RawHalfwords : List (BitVec 16) → Bool :=
  checkRawHalfwordsWith noX19Word32Nat noX19Half16Ok

theorem checkNoX19RawHalfwords_flatten (cs : List (List (BitVec 16)))
    (h : cs.all checkNoX19RawHalfwords = true) :
    checkNoX19RawHalfwords cs.flatten = true :=
  checkRawHalfwordsWith_flatten cs h

/-! ## 3. Combined PQC Image Static Certificate Validators & Soundness -/

/-- Combined `BioIsa.checkBioHalfwords` + strict `BLEP-001` (`0 FENCE`/`FENCE.I`) + KyberSlash
(`0 DIV/DIVU/REM/REMU`) validator on an executable halfword chunk. -/
noncomputable def checkPqcHalfwords (hws : List (BitVec 16)) : Bool :=
  checkBioHalfwords hws && checkBlep001RawHalfwords hws && checkNoDivRemRawHalfwords hws

/-- Static validator for a single PQC `.text` region:
- `.exec chunks`: every chunk passes `checkBioHalfwords`, `checkBlep001RawHalfwords`, and
  `checkNoDivRemRawHalfwords`,
- `.haltTrap n`: `n > 0` halfwords of intentional `0x0000#16` BIO halt traps / `.org` zero-gaps,
- `.inlinePool _`: rejected (all PQC constant tables live in 4-byte-aligned `.rodata`). -/
noncomputable def checkPqcTextRegion : BioTextRegion → Bool
  | .exec chunks => chunks.all checkPqcHalfwords
  | .haltTrap n => n > 0
  | .inlinePool _ => false

/-- Combined kernel-decidable static certificate check for one Baochip-1x BIO PQC binary. -/
noncomputable def checkPqcCryptoImage (img : BioCryptoImage) : Bool :=
  img.textRegions.all checkPqcTextRegion &&
  (regionsHwLen img.textRegions * 2 == img.textBytes) &&
  ((img.rodataChunks.map List.length).sum * 4 == img.rodataBytes) &&
  (img.imageBytes + img.peakStackBytes <= 4096) &&
  (img.rodataBase % 4 == 0) &&
  (img.imageBytes % 4 == 0) &&
  (img.binSha256.length == 64) &&
  ((img.rodataBytes == 0 && img.rodataBase == 0) ||
    (img.rodataBytes > 0 && img.rodataBase == img.textBytes + img.padBytes))

/-- Region-level `x19` isolation check for hardened 3-Bio BaoWeb ML-KEM-768 binaries. -/
noncomputable def checkPqcNoX19Image (img : BioCryptoImage) : Bool :=
  img.textRegions.all fun
    | .exec chunks => chunks.all checkNoX19RawHalfwords
    | .haltTrap _ => true
    | .inlinePool _ => false

private theorem regionsExecChunks_all_of (p : List (BitVec 16) → Bool)
    (rPred : BioTextRegion → Bool)
    (hr : ∀ cs, rPred (.exec cs) = true → cs.all p = true)
    (rs : List BioTextRegion) (h : rs.all rPred = true) :
    (regionsExecChunks rs).all p = true := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases r with
    | exec cs =>
      simp only [regionsExecChunks, List.map_cons, List.flatten_cons, List.all_append,
        Bool.and_eq_true]
      exact ⟨hr cs h.1, ih h.2⟩
    | haltTrap _ | inlinePool _ => simpa [regionsExecChunks] using ih h.2

/-- Canonical PQC static-certificate specification predicate (zero Kraken TCB types). -/
def PqcImageStaticOk (img : BioCryptoImage) : Prop :=
  checkBioHalfwords img.execHalfwords = true ∧
  checkBlep001RawHalfwords img.execHalfwords = true ∧
  checkNoDivRemRawHalfwords img.execHalfwords = true ∧
  img.textRegions.all checkPqcTextRegion = true ∧
  img.textHalfwords.length * 2 = img.textBytes ∧
  img.rodataWords.length * 4 = img.rodataBytes ∧
  img.imageBytes + img.peakStackBytes ≤ 4096 ∧
  img.rodataBase % 4 = 0 ∧
  img.imageBytes % 4 = 0 ∧
  img.binSha256.length = 64

/-- Soundness of `checkPqcCryptoImage`: extracts `BioIsa.checkBioHalfwords`, strict `BLEP-001`
(`0 FENCE`/`FENCE.I`), KyberSlash (`0 DIV/DIVU/REM/REMU`), region validity, exact `.text`/`.rodata`
lengths, 4 KiB SRAM fit, 4-byte alignment, and 64-char SHA-256 digest metadata. -/
theorem checkPqcCryptoImage_sound (img : BioCryptoImage) (h : checkPqcCryptoImage img = true) :
    PqcImageStaticOk img := by
  simp only [checkPqcCryptoImage, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hreg, htxt⟩, hro⟩, hsram⟩, hro4⟩, himg4⟩, hsha⟩, _⟩ := h
  have lift (p : List (BitVec 16) → Bool)
      (hp : ∀ c, checkPqcHalfwords c = true → p c = true) :
      (regionsExecChunks img.textRegions).all p = true :=
    regionsExecChunks_all_of p checkPqcTextRegion
      (fun _ hcs => List.all_eq_true.mpr fun c hc => hp c (List.all_eq_true.mp hcs c hc))
      img.textRegions hreg
  refine ⟨checkBioHalfwords_flatten _ (lift _ fun _ hc => by simp_all [checkPqcHalfwords]),
    checkBlep001RawHalfwords_flatten _ (lift _ fun _ hc => by simp_all [checkPqcHalfwords]),
    checkNoDivRemRawHalfwords_flatten _ (lift _ fun _ hc => by simp_all [checkPqcHalfwords]),
    hreg, ?_, ?_, hsram, hro4, himg4, hsha⟩
  · rw [BioCryptoImage.textHalfwords, regionsToHalfwords_length]
    exact htxt
  · rw [BioCryptoImage.rodataWords, List.length_flatten]
    exact hro

/-- For pure-executable trap-free PQC binaries (`textRegions = [.exec cs]`), `checkBioHalfwords`,
`checkBlep001RawHalfwords`, and `checkNoDivRemRawHalfwords` hold directly on `img.textHalfwords`. -/
theorem checkPqc_textHalfwords_of_pureExec (img : BioCryptoImage)
    (cs : List (List (BitVec 16))) (hpure : img.textRegions = [.exec cs])
    (h : checkPqcCryptoImage img = true) :
    checkBioHalfwords img.textHalfwords = true ∧
    checkBlep001RawHalfwords img.textHalfwords = true ∧
    checkNoDivRemRawHalfwords img.textHalfwords = true := by
  have hs := checkPqcCryptoImage_sound img h
  have heq : img.textHalfwords = img.execHalfwords := by
    simp [BioCryptoImage.textHalfwords, BioCryptoImage.execHalfwords, BioCryptoImage.execChunks,
      regionsToHalfwords, regionsExecChunks, BioTextRegion.toHalfwords, hpure]
  rw [heq]
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- Soundness of `checkPqcNoX19Image`: extracts strictly zero `x19` (FIFO3) references across
all executable instructions in `img.execHalfwords`. -/
theorem checkPqcNoX19Image_sound (img : BioCryptoImage) (h : checkPqcNoX19Image img = true) :
    checkNoX19RawHalfwords img.execHalfwords = true :=
  checkNoX19RawHalfwords_flatten _
    (regionsExecChunks_all_of checkNoX19RawHalfwords _ (fun _ hcs => hcs) img.textRegions h)

/-- Helper combining two certified binary lists without unfolding their elements. -/
theorem list_all_append_true {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  simp [ha, hb]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
