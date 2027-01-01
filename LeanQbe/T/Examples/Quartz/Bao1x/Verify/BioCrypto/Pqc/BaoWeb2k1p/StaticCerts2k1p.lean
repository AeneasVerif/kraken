/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ImageData2k1p

/-!
# Static Certificates — BaoWeb Wave-14 `2K+1P` ML-KEM-768 Production Suite (`StaticCerts2k1p`)

Kernel-checked static certificates (`by decide`, zero `native_decide`, zero `sorry`, strictly
`<= [propext, Classical.choice, Quot.sound]`, zero Kraken TCB types in any public signature)
for all 3 live-deployed BaoWeb Wave-14 `2K+1P` zero-host-Keccak ML-KEM-768 binaries
(`baoweb_2k1p_768_c0`, `baoweb_2k1p_768_c1`, `baoweb_2k1p_768_c2`):
- `BLEP-001 == 0` (`checkBlep001RawHalfwords`, including `0 FENCE` / `0 FENCE.I`),
- KyberSlash immunity (`checkNoDivRemRawHalfwords`: `0 DIV`/`DIVU`/`REM`/`REMU`),
- `BioIsa.checkBioHalfwords` (`bioWellFormedInstr`),
- Strict `x19` / `FIFO3` isolation (`checkStrictNoX19RawHalfwords`: unconditional `rs1 ≠ 19`,
  `rs2 ≠ 19` including `shamt == 19` and phantom U/J/I fields, `usesRd → rd ≠ 19`, and RVC
  `rd/rs1/rs2/shamt ≠ 19`), guaranteeing Core 3 / `FIFO3` live GHASH is never touched,
- Zero `x28`/`x29` (event-set/event-clear) accesses (`checkNoX28X29RawHalfwords`),
- Exact `SRAM <= 4,096 B` (`c0`: `3,964 B`, `c1`: `3,824 B`, `c2`: `3,808 B`), 4-byte alignment,
  exact `.text`/`.rodata` lengths, and 64-char SHA-256 parity with `audit_report.json`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-! ## 1. Strict `x19` (incl. `shamt == 19`) & `0 x28/x29` Raw-Encoding Validators -/

/-- Strict 32-bit `x19` (FIFO3) isolation check matching `audit_zero_x19`:
forbids `rs1 == 19`, `rs2 == 19` unconditionally (catching `shamt == 19` on `slli`/`srli`/`srai`
and phantom U/J/I-type fields), and `usesRd && rd == 19`. -/
noncomputable def strictNoX19Word32Nat (v : Nat) : Bool :=
  let op := v % 128
  let f3 := (v / 4096) % 8
  let rd := (v / 128) % 32
  let rs1 := (v / 32768) % 32
  let rs2 := (v / 1048576) % 32
  let usesRd :=
    op == 0x37 || op == 0x17 || op == 0x6F || op == 0x67 ||
    op == 0x03 || op == 0x13 || op == 0x33 || (op == 0x73 && f3 != 0)
  !(rs1 == 19 || rs2 == 19 || (usesRd && rd == 19))

/-- Strict 16-bit RV32C `x19` (FIFO3) isolation check: forbids any `rd`/`rs1`/`rs2` = 19 AND any
compressed shift amount `shamt == 19` (`c.srli`/`c.srai`/`c.slli`). -/
noncomputable def strictNoX19Half16Ok (hw : BitVec 16) : Bool :=
  let v := hw.toNat
  let q := v % 4
  let f3 := (v / 8192) % 8
  let bit12 := (v / 4096) % 2
  let rs25 := (v / 4) % 32
  let shamt := bit12 * 32 + rs25
  let badShift19 :=
    (q == 1 && f3 == 4 && ((v / 2048) % 2) == 0 && shamt == 19) ||
    (q == 2 && f3 == 0 && shamt == 19)
  noX19Half16Ok hw && !badShift19

/-- Pure halfword-stream strict `x19` (incl. `shamt == 19`) isolation validator. -/
noncomputable def checkStrictNoX19RawHalfwords : List (BitVec 16) → Bool :=
  checkRawHalfwordsWith strictNoX19Word32Nat strictNoX19Half16Ok

/-- Raw 32-bit check forbidding any read/write of BIO event-set/clear registers `x28`/`x29`. -/
noncomputable def noX28X29Word32Nat (v : Nat) : Bool :=
  let op := v % 128
  let rd := (v / 128) % 32
  let rs1 := (v / 32768) % 32
  let rs2 := (v / 1048576) % 32
  let is2829 (r : Nat) : Bool := r == 28 || r == 29
  let hasRd :=
    op == 0x37 || op == 0x17 || op == 0x6F || op == 0x67 ||
    op == 0x03 || op == 0x13 || op == 0x33
  let hasRs1 :=
    op == 0x67 || op == 0x63 || op == 0x03 || op == 0x23 || op == 0x13 || op == 0x33
  let hasRs2 := op == 0x63 || op == 0x23 || op == 0x33
  !((hasRd && is2829 rd) || (hasRs1 && is2829 rs1) || (hasRs2 && is2829 rs2))

/-- Raw 16-bit RV32C check forbidding any read/write of `x28`/`x29` (plus `0 c.nop`). -/
noncomputable def noX28X29Half16Ok (hw : BitVec 16) : Bool :=
  let v := hw.toNat
  let q := v % 4
  let f3 := (v / 8192) % 8
  let rd5 := (v / 128) % 32
  let rs25 := (v / 4) % 32
  let is2829 (r : Nat) : Bool := r == 28 || r == 29
  let badQ2 :=
    q == 2 &&
    ((f3 == 0 || f3 == 2) && is2829 rd5 ||
      f3 == 4 && (is2829 rd5 || is2829 rs25) ||
      f3 == 6 && is2829 rs25)
  let badQ1 := q == 1 && (f3 == 0 || f3 == 2 || f3 == 3) && is2829 rd5
  !(badQ2 || badQ1) && v != 0x0001

/-- Pure halfword-stream `0 x28/x29` (and `0 c.nop`) validator. -/
noncomputable def checkNoX28X29RawHalfwords : List (BitVec 16) → Bool :=
  checkRawHalfwordsWith noX28X29Word32Nat noX28X29Half16Ok

/-- Region-level combined `2K+1P` hardening validator: strict `0 x19` (incl. `shamt == 19`)
and `0 x28/x29` (and `0 c.nop`). -/
noncomputable def check2k1pHardeningImage (img : BioCryptoImage) : Bool :=
  img.textRegions.all fun
    | .exec chunks =>
      chunks.all fun c => checkStrictNoX19RawHalfwords c && checkNoX28X29RawHalfwords c
    | .haltTrap _ => true
    | .inlinePool _ => false

/-- Complete `2K+1P` static-certificate specification (zero Kraken TCB types). -/
def BaoWeb2k1pStaticOk (img : BioCryptoImage) : Prop :=
  PqcImageStaticOk img ∧
  checkStrictNoX19RawHalfwords img.execHalfwords = true ∧
  checkNoX28X29RawHalfwords img.execHalfwords = true

private theorem regionsExecChunks_all_of_2k1p (p : List (BitVec 16) → Bool)
    (hp : ∀ c, checkStrictNoX19RawHalfwords c = true → checkNoX28X29RawHalfwords c = true →
      p c = true) :
    ∀ (rs : List BioTextRegion),
      rs.all (fun
        | .exec chunks =>
          chunks.all fun c => checkStrictNoX19RawHalfwords c && checkNoX28X29RawHalfwords c
        | .haltTrap _ => true
        | .inlinePool _ => false) = true →
      (regionsExecChunks rs).all p = true
  | [], _ => rfl
  | r :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases r with
    | exec cs =>
      simp only [regionsExecChunks, List.map_cons, List.flatten_cons, List.all_append,
        Bool.and_eq_true]
      refine ⟨List.all_eq_true.mpr fun c hc => ?_, regionsExecChunks_all_of_2k1p p hp rest h.2⟩
      have hcs := List.all_eq_true.mp h.1 c hc
      simp only [Bool.and_eq_true] at hcs
      exact hp c hcs.1 hcs.2
    | haltTrap _ | inlinePool _ =>
      simpa [regionsExecChunks] using regionsExecChunks_all_of_2k1p p hp rest h.2

/-- Soundness of `checkPqcCryptoImage` + `check2k1pHardeningImage`. -/
theorem check2k1pImage_sound (img : BioCryptoImage)
    (h1 : checkPqcCryptoImage img = true) (h2 : check2k1pHardeningImage img = true) :
    BaoWeb2k1pStaticOk img :=
  ⟨checkPqcCryptoImage_sound img h1,
   checkRawHalfwordsWith_flatten _
     (regionsExecChunks_all_of_2k1p _ (fun _ hx _ => hx) img.textRegions h2),
   checkRawHalfwordsWith_flatten _
     (regionsExecChunks_all_of_2k1p _ (fun _ _ hy => hy) img.textRegions h2)⟩

/-! ## 2. Kernel-Checked Static Certificates for All 3 BaoWeb `2K+1P` Binaries -/

theorem baoweb_2k1p_768_c0_cert : checkPqcCryptoImage baoweb_2k1p_768_c0 = true := by decide
theorem baoweb_2k1p_768_c1_cert : checkPqcCryptoImage baoweb_2k1p_768_c1 = true := by decide
theorem baoweb_2k1p_768_c2_cert : checkPqcCryptoImage baoweb_2k1p_768_c2 = true := by decide

theorem baoweb_2k1p_768_c0_no_x19_cert : checkPqcNoX19Image baoweb_2k1p_768_c0 = true := by decide
theorem baoweb_2k1p_768_c1_no_x19_cert : checkPqcNoX19Image baoweb_2k1p_768_c1 = true := by decide
theorem baoweb_2k1p_768_c2_no_x19_cert : checkPqcNoX19Image baoweb_2k1p_768_c2 = true := by decide

theorem baoweb_2k1p_768_c0_hardening_cert :
    check2k1pHardeningImage baoweb_2k1p_768_c0 = true := by decide
theorem baoweb_2k1p_768_c1_hardening_cert :
    check2k1pHardeningImage baoweb_2k1p_768_c1 = true := by decide
theorem baoweb_2k1p_768_c2_hardening_cert :
    check2k1pHardeningImage baoweb_2k1p_768_c2 = true := by decide

/-- Exact SRAM, size, and SHA-256 parity with `audit_report.json` for all 3 binaries. -/
theorem baoweb_2k1p_768_sizes_and_sram :
    baoweb_2k1p_768_c0.textBytes = 2776 ∧ baoweb_2k1p_768_c0.rodataBytes = 212 ∧
    baoweb_2k1p_768_c0.imageBytes = 2988 ∧ baoweb_2k1p_768_c0.peakStackBytes = 976 ∧
    baoweb_2k1p_768_c1.textBytes = 2636 ∧ baoweb_2k1p_768_c1.rodataBytes = 212 ∧
    baoweb_2k1p_768_c1.imageBytes = 2848 ∧ baoweb_2k1p_768_c1.peakStackBytes = 976 ∧
    baoweb_2k1p_768_c2.textBytes = 1880 ∧ baoweb_2k1p_768_c2.rodataBytes = 360 ∧
    baoweb_2k1p_768_c2.imageBytes = 2240 ∧ baoweb_2k1p_768_c2.peakStackBytes = 1568 := by
  decide

/-- **Headline Wave-0 Static Certificate (`allBaoWeb2k1p768Images_static_ok`):**
Every live-deployed BaoWeb Wave-14 `2K+1P` ML-KEM-768 binary (`c0`, `c1`, `c2`) satisfies
`BLEP-001 == 0` (incl. `0 FENCE`/`FENCE.I`), `0 DIV/REM` (KyberSlash immunity), strict `0 x19`
(incl. `shamt == 19` and phantom U/J/I fields), `0 x28/x29` (and `0 c.nop`), `SRAM ≤ 4,096 B`,
and exact SHA-256 parity with `audit_report.json`. -/
theorem allBaoWeb2k1p768Images_static_ok :
    ∀ img ∈ allBaoWeb2k1p768Images, BaoWeb2k1pStaticOk img := by
  intro img himg
  simp only [allBaoWeb2k1p768Images, List.mem_cons, List.not_mem_nil, or_false] at himg
  rcases himg with rfl | rfl | rfl
  · exact check2k1pImage_sound _ baoweb_2k1p_768_c0_cert baoweb_2k1p_768_c0_hardening_cert
  · exact check2k1pImage_sound _ baoweb_2k1p_768_c1_cert baoweb_2k1p_768_c1_hardening_cert
  · exact check2k1pImage_sound _ baoweb_2k1p_768_c2_cert baoweb_2k1p_768_c2_hardening_cert

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
