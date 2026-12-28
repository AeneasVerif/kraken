/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlDsaOther
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlDsaOther
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlDsaFieldNttMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlDsaRoundingMath

/-!
# Baochip-1x 3-BIO ML-DSA Converged Suite (`w5_3bio_converged`) Protocol & FIPS 204 Spec
(`Pqc.MlDsa3Bio.SuiteSpec`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Parameterization Across ALL 15 `w5_3bio_converged` Binaries -/

/-- The 3 active BIO core lanes (`0, 1, 2`) used by 3-BIO ML-DSA (leaving Core `3` free). -/
abbrev Lane3 := Fin 3

/-- Embed a 3-BIO lane `c : Fin 3` into hardware `CoreId = Fin 4` (`c ≠ 3`). -/
def laneCoreId (c : Lane3) : CoreId := ⟨c.val, by omega⟩

theorem lane3_three_cases (c : Lane3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  match c with
  | ⟨0, _⟩ => exact .inl rfl
  | ⟨1, _⟩ => exact .inr (.inl rfl)
  | ⟨2, _⟩ => exact .inr (.inr rfl)

theorem laneCoreId_ne_three (c : Lane3) : laneCoreId c ≠ 3 := by
  rcases lane3_three_cases c with rfl | rfl | rfl <;> decide

theorem coreId_four_cases (c : CoreId) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  match c with
  | ⟨0, _⟩ => exact .inl rfl
  | ⟨1, _⟩ => exact .inr (.inl rfl)
  | ⟨2, _⟩ => exact .inr (.inr (.inl rfl))
  | ⟨3, _⟩ => exact .inr (.inr (.inr rfl))

/-- Danger-zone 3-BIO firmware variant (`w5_dz3_4487` for ML-DSA-44/87, `w5_dz3_65` for 65). -/
inductive Dz3Variant where
  | v4487
  | v65
  deriving DecidableEq, Repr

/-- Fused Kronecker PWM+INTT firmware variant (`w5_fnt257_fused`, `w5_ntt769_fused`). -/
inductive FusedKronVariant where
  | fnt257
  | ntt769
  deriving DecidableEq, Repr

/-- Exact SHA-256-pinned `BioCryptoImage` for `lane3_v5_c{0,1,2}`. -/
def lane3Img : Lane3 → BioCryptoImage
  | ⟨0, _⟩ => lane3_v5_c0
  | ⟨1, _⟩ => lane3_v5_c1
  | ⟨2, _⟩ => lane3_v5_c2

/-- Exact SHA-256-pinned `BioCryptoImage` for `w5_dz3_{4487,65}_c{0,1,2}`. -/
def dz3Img : Dz3Variant → Lane3 → BioCryptoImage
  | .v4487, ⟨0, _⟩ => w5_dz3_4487_c0
  | .v4487, ⟨1, _⟩ => w5_dz3_4487_c1
  | .v4487, ⟨2, _⟩ => w5_dz3_4487_c2
  | .v65,   ⟨0, _⟩ => w5_dz3_65_c0
  | .v65,   ⟨1, _⟩ => w5_dz3_65_c1
  | .v65,   ⟨2, _⟩ => w5_dz3_65_c2

/-- Exact SHA-256-pinned `BioCryptoImage` for `w5_ovl3_c{0,1,2}`. -/
def ovl3Img : Lane3 → BioCryptoImage
  | ⟨0, _⟩ => w5_ovl3_c0
  | ⟨1, _⟩ => w5_ovl3_c1
  | ⟨2, _⟩ => w5_ovl3_c2

/-- Exact SHA-256-pinned `BioCryptoImage` for `w5_{fnt257,ntt769}_fused`. -/
def fusedKronImg : FusedKronVariant → BioCryptoImage
  | .fnt257 => w5_fnt257_fused
  | .ntt769 => w5_ntt769_fused

/-- Complete 15-binary enumeration in canonical suite order, identical to
`allMlDsaW53BioConvergedImages`. -/
def allMlDsa3BioImages : List BioCryptoImage :=
  [lane3Img 0, lane3Img 1, lane3Img 2,
   dz3Img .v4487 0, dz3Img .v4487 1, dz3Img .v4487 2,
   dz3Img .v65 0, dz3Img .v65 1, dz3Img .v65 2,
   fusedKronImg .fnt257, fusedKronImg .ntt769,
   ovl3Img 0, ovl3Img 1, ovl3Img 2, w5_ovl3_probe]

theorem allMlDsa3BioImages_eq : allMlDsa3BioImages = allMlDsaW53BioConvergedImages := rfl

theorem allMlDsa3BioImages_length : allMlDsa3BioImages.length = 15 := rfl

/-- Total binary image byte length computed directly from `textRegions` and `rodataChunks`. -/
def bioImgByteLen (img : BioCryptoImage) : Nat :=
  let regLen : BioTextRegion → Nat
    | .exec cs      => cs.foldl (fun acc c => acc + 2 * c.length) 0
    | .haltTrap n   => 2 * n
    | .inlinePool ws => 4 * ws.length
  let textLen := img.textRegions.foldl (fun acc r => acc + regLen r) 0
  let roLen := img.rodataChunks.foldl (fun acc c => acc + 4 * c.length) 0
  textLen + roLen

/-- Extract all `.rodata` 32-bit words directly from `img.rodataChunks.flatten`. -/
def bioRodataWords (img : BioCryptoImage) : List (BitVec 32) :=
  img.rodataChunks.flatten

/-! ## 2. Exact Address, Stack, & `.rodata` Layouts Across ALL 15 Binaries -/

/-- Exact byte layout of `lane3_v5_c{0,1,2}`. -/
structure Lane3Layout where
  imgBytes     : Nat
  textBytes    : Nat
  rodataBytes  : Nat
  stackBytes   : Nat
  spBase       : BitVec 32
  cmdLoopPc    : BitVec 32
  haltPc       : BitVec 32
  r4Ct3Pc      : BitVec 32
  r4Gs3Pc      : BitVec 32
  barrierPc    : BitVec 32
  montRedOnePc : BitVec 32
  deriving DecidableEq, Repr

/-- Exact layout table for `lane3_v5_c{0,1,2}`. -/
def lane3Layout : Lane3 → Lane3Layout
  | ⟨0, _⟩ =>
    { imgBytes := 2976, textBytes := 0x098c, rodataBytes := 532, stackBytes := 1080,
      spBase := 0x0bc8#32, cmdLoopPc := 0x01d4#32, haltPc := 0x0238#32,
      r4Ct3Pc := 0x035c#32, r4Gs3Pc := 0x03e4#32, barrierPc := 0x05bc#32,
      montRedOnePc := 0x0980#32 }
  | ⟨1, _⟩ =>
    { imgBytes := 2956, textBytes := 0x0978, rodataBytes := 532, stackBytes := 1080,
      spBase := 0x0bc8#32, cmdLoopPc := 0x01d4#32, haltPc := 0x0220#32,
      r4Ct3Pc := 0x0344#32, r4Gs3Pc := 0x03cc#32, barrierPc := 0x05a4#32,
      montRedOnePc := 0x096c#32 }
  | ⟨2, _⟩ =>
    { imgBytes := 2952, textBytes := 0x0974, rodataBytes := 532, stackBytes := 1080,
      spBase := 0x0bc8#32, cmdLoopPc := 0x01d4#32, haltPc := 0x0220#32,
      r4Ct3Pc := 0x0344#32, r4Gs3Pc := 0x03cc#32, barrierPc := 0x05a8#32,
      montRedOnePc := 0x0968#32 }

/-- Exact byte layout of `w5_dz3_{4487,65}_c{0,1,2}`. -/
structure Dz3Layout where
  imgBytes   : Nat
  stackBytes : Nat
  spBase     : BitVec 32
  cmdLoopPc  : BitVec 32
  haltPc     : BitVec 32
  barrierPc  : BitVec 32
  chkTailPc  : BitVec 32
  chkTailLen : Nat
  deriving DecidableEq, Repr

/-- Exact layout table for all 6 `w5_dz3_{4487,65}_c{0,1,2}` binaries. -/
def dz3Layout : Dz3Variant → Lane3 → Dz3Layout
  | .v4487, ⟨0, _⟩ =>
    { imgBytes := 1044, stackBytes := 2336, spBase := 0x06e0#32,
      cmdLoopPc := 0x000c#32, haltPc := 0x0040#32, barrierPc := 0x0130#32,
      chkTailPc := 0x024c#32, chkTailLen := 86 }
  | .v4487, ⟨1, _⟩ =>
    { imgBytes := 1020, stackBytes := 2336, spBase := 0x06e0#32,
      cmdLoopPc := 0x000c#32, haltPc := 0x0040#32, barrierPc := 0x0120#32,
      chkTailPc := 0x0234#32, chkTailLen := 86 }
  | .v4487, ⟨2, _⟩ =>
    { imgBytes := 1028, stackBytes := 2336, spBase := 0x06e0#32,
      cmdLoopPc := 0x000c#32, haltPc := 0x0040#32, barrierPc := 0x011c#32,
      chkTailPc := 0x023c#32, chkTailLen := 86 }
  | .v65, ⟨0, _⟩ =>
    { imgBytes := 744, stackBytes := 3296, spBase := 0x0320#32,
      cmdLoopPc := 0x000c#32, haltPc := 0x0040#32, barrierPc := 0x0110#32,
      chkTailPc := 0x01f4#32, chkTailLen := 74 }
  | .v65, ⟨1, _⟩ =>
    { imgBytes := 720, stackBytes := 3296, spBase := 0x0320#32,
      cmdLoopPc := 0x000c#32, haltPc := 0x0040#32, barrierPc := 0x0100#32,
      chkTailPc := 0x01dc#32, chkTailLen := 74 }
  | .v65, ⟨2, _⟩ =>
    { imgBytes := 728, stackBytes := 3296, spBase := 0x0320#32,
      cmdLoopPc := 0x000c#32, haltPc := 0x0040#32, barrierPc := 0x00fc#32,
      chkTailPc := 0x01e4#32, chkTailLen := 74 }

/-- Exact byte layout of `w5_ovl3_c{0,1,2}`. -/
structure Ovl3Layout where
  imgBytes  : Nat
  loaderPc  : BitVec 32
  loopPc    : BitVec 32
  jump0Pc   : BitVec 32
  haltPc    : BitVec 32
  deriving DecidableEq, Repr

/-- Exact layout table for `w5_ovl3_c{0,1,2}`. -/
def ovl3Layout : Lane3 → Ovl3Layout
  | ⟨0, _⟩ =>
    { imgBytes := 4088, loaderPc := 0x0fc0#32, loopPc := 0x0fcc#32,
      jump0Pc := 0x0ff0#32, haltPc := 0x0ff4#32 }
  | ⟨1, _⟩ =>
    { imgBytes := 4084, loaderPc := 0x0fc0#32, loopPc := 0x0fcc#32,
      jump0Pc := 0x0fec#32, haltPc := 0x0ff0#32 }
  | ⟨2, _⟩ =>
    { imgBytes := 4072, loaderPc := 0x0fc0#32, loopPc := 0x0fc8#32,
      jump0Pc := 0x0fe0#32, haltPc := 0x0fe4#32 }

/-- Exact byte layout of `w5_fnt257_fused` and `w5_ntt769_fused`. -/
structure FusedKronLayout where
  imgBytes       : Nat
  textBytes      : Nat
  rodataBytes    : Nat
  stackBytes     : Nat
  spBase         : BitVec 32
  haltSpinPc     : BitVec 32
  kmulL6Pc       : BitVec 32
  fusedPwmInttPc : BitVec 32
  modulus        : Nat
  shiftBits      : Nat
  deriving DecidableEq, Repr

/-- Exact layout table for `w5_fnt257_fused` and `w5_ntt769_fused`. -/
def fusedKronLayout : FusedKronVariant → FusedKronLayout
  | .fnt257 =>
    { imgBytes := 1820, textBytes := 0x052c, rodataBytes := 496, stackBytes := 2128,
      spBase := 0x07e0#32, haltSpinPc := 0x0040#32, kmulL6Pc := 0x0044#32,
      fusedPwmInttPc := 0x00e4#32, modulus := 257, shiftBits := 18 }
  | .ntt769 =>
    { imgBytes := 1908, textBytes := 0x0574, rodataBytes := 512, stackBytes := 2128,
      spBase := 0x07e0#32, haltSpinPc := 0x0040#32, kmulL6Pc := 0x0044#32,
      fusedPwmInttPc := 0x00e4#32, modulus := 769, shiftBits := 21 }

/-- Exact 4-word `w5_ovl3_probe` payload (`lui x11,1; addi x11,x11,-2048; sw x10,0(x11); 0`). -/
def w5Ovl3ProbeWords : List (BitVec 32) :=
  [0x000015b7#32, 0x80058593#32, 0x00a5a023#32, 0x00000000#32]

theorem w5Ovl3ProbeWords_eq_imem :
    imemWordsOfImage w5_ovl3_probe = w5Ovl3ProbeWords := by decide

/-- Exact `.Ldc_tbl` 4-word `Decompose` table at the tail of `lane3_v5_c{0,1,2}` `.rodata`. -/
def lane3DcTblExpected : List (BitVec 32) :=
  [0x000173ff#32, 0x16058161#32, 0x0003feff#32, 0x10040101#32]

theorem lane3DcTbl_matches_fips204 :
    (lane3DcTblExpected.getD 0 0#32).toNat = mldsa44.gamma2 - 1 ∧
    (lane3DcTblExpected.getD 2 0#32).toNat = mldsa65.gamma2 - 1 ∧
    ((lane3DcTblExpected.getD 3 0#32) >>> 24).toNat = mldsa65.w1Div ∧
    2 * ((lane3DcTblExpected.getD 1 0#32) >>> 24).toNat = mldsa44.w1Div := by decide

/-! ## 3. Exact FIFO Command Protocols (`Lane3Cmd`, `Dz3Cmd`, `Ovl3Cmd`) -/

/-- Command word `(flags <<< 8) ||| op` for `lane3_v5_c{0,1,2}` and `w5_dz3_{4487,65}_c{0,1,2}`. -/
def packCmdWord (op : BitVec 8) (flags : BitVec 24) : BitVec 32 :=
  flags ++ op

theorem packCmdWord_low8 (op : BitVec 8) (flags : BitVec 24) :
    packCmdWord op flags &&& 255#32 = op.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h255 : (255#32 : BitVec 32).getLsbD i = decide (i < 8) :=
    (by decide : ∀ k : Fin 32, (255#32 : BitVec 32).getLsbD k.val = decide (k.val < 8)) ⟨i, hi⟩
  simp only [packCmdWord, BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, h255]
  by_cases h8 : i < 8
  · simp [h8, hi]
  · simp [h8, BitVec.getLsbD_of_ge op i (by omega)]

theorem packCmdWord_srli8 (op : BitVec 8) (flags : BitVec 24) :
    packCmdWord op flags >>> 8 = flags.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [packCmdWord, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth, show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega,
    ↓reduceIte, hi]
  by_cases h24 : i < 24
  · simp [h24]
  · simp [BitVec.getLsbD_of_ge flags i (by omega)]

/-- `lane3_v5` halt command word (`op = 255`, arbitrary 24-bit `flags`). -/
def lane3HaltWord (flags : BitVec 24) : BitVec 32 := packCmdWord 255#8 flags

/-- `w5_dz3` halt command word (`op ≥ 4`, canonical `op = 4`, arbitrary 24-bit `arg`). -/
def dz3HaltWord (arg : BitVec 24) : BitVec 32 := packCmdWord 4#8 arg

/-- Host FIFO 0 broadcast packet loading `w5_ovl3_probe` (`[16, w0, w1, w2, w3]`). -/
def ovl3ProbePacket : List (BitVec 32) :=
  16#32 :: w5Ovl3ProbeWords

/-- Host FIFO 0 broadcast packet loading any arbitrary 4-word (16-byte) overlay payload. -/
def ovl3PayloadPacket (w0 w1 w2 w3 : BitVec 32) : List (BitVec 32) :=
  [16#32, w0, w1, w2, w3]

/-! ## 4. Static Binary, Stack-Disjointness, & `.rodata` Certificates (ALL 15 Binaries) -/

theorem all_lane3_static_cert (c : Lane3) :
    checkPqcCryptoImage (lane3Img c) = true ∧
    bioImgByteLen (lane3Img c) = (lane3Layout c).imgBytes ∧
    (lane3Layout c).imgBytes < (lane3Layout c).spBase.toNat ∧
    (lane3Layout c).imgBytes + (lane3Layout c).stackBytes ≤ 4096 ∧
    (bioRodataWords (lane3Img c)).length = 133 ∧
    (bioRodataWords (lane3Img c)).drop 129 = lane3DcTblExpected ∧
    bioRodataWords (lane3Img c) = bioRodataWords lane3_v5_c0 := by
  rcases lane3_three_cases c with rfl | rfl | rfl <;>
    refine ⟨?_, by decide, by decide, by decide, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact lane3_v5_c0_cert
  · exact lane3_v5_c1_cert
  · exact lane3_v5_c2_cert

theorem all_dz3_static_cert (v : Dz3Variant) (c : Lane3) :
    checkPqcCryptoImage (dz3Img v c) = true ∧
    bioImgByteLen (dz3Img v c) = (dz3Layout v c).imgBytes ∧
    (dz3Layout v c).imgBytes < (dz3Layout v c).spBase.toNat ∧
    (dz3Layout v c).imgBytes + (dz3Layout v c).stackBytes ≤ 4096 := by
  cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;>
    refine ⟨?_, by decide, by decide, by decide⟩
  · exact w5_dz3_4487_c0_cert
  · exact w5_dz3_4487_c1_cert
  · exact w5_dz3_4487_c2_cert
  · exact w5_dz3_65_c0_cert
  · exact w5_dz3_65_c1_cert
  · exact w5_dz3_65_c2_cert

theorem all_ovl3_static_cert (c : Lane3) :
    checkPqcCryptoImage (ovl3Img c) = true ∧
    checkPqcCryptoImage w5_ovl3_probe = true ∧
    bioImgByteLen (ovl3Img c) = (ovl3Layout c).imgBytes ∧
    (ovl3Layout c).imgBytes ≤ 4096 ∧
    bioImgByteLen w5_ovl3_probe = 16 := by
  rcases lane3_three_cases c with rfl | rfl | rfl <;>
    refine ⟨?_, w5_ovl3_probe_cert, by decide, by decide, by decide⟩
  · exact w5_ovl3_c0_cert
  · exact w5_ovl3_c1_cert
  · exact w5_ovl3_c2_cert

theorem all_fusedKron_static_cert (v : FusedKronVariant) :
    checkPqcCryptoImage (fusedKronImg v) = true ∧
    checkBioHalfwords (fusedKronImg v).textHalfwords = true ∧
    checkBlep001RawHalfwords (fusedKronImg v).textHalfwords = true ∧
    checkNoDivRemRawHalfwords (fusedKronImg v).textHalfwords = true ∧
    bioImgByteLen (fusedKronImg v) = (fusedKronLayout v).imgBytes ∧
    (fusedKronLayout v).imgBytes < (fusedKronLayout v).spBase.toNat ∧
    (fusedKronLayout v).imgBytes + (fusedKronLayout v).stackBytes ≤ 4096 ∧
    (bioRodataWords (fusedKronImg v)).length =
      (fusedKronLayout v).rodataBytes / 4 := by
  cases v
  · obtain ⟨h1, h2, h3⟩ := w5_fnt257_fused_blep001_free
    exact ⟨w5_fnt257_fused_cert, h1, h2, h3, by decide, by decide, by decide, by decide +kernel⟩
  · obtain ⟨h1, h2, h3⟩ := w5_ntt769_fused_blep001_free
    exact ⟨w5_ntt769_fused_cert, h1, h2, h3, by decide, by decide, by decide, by decide +kernel⟩

/-! ## 5. Architectural `BioSystem` State Predicates & Constructive IMEM Loader -/

/-- Architectural post-reset readiness of a single BIO core at `pc = 0#32`. -/
def MlDsa3BioCoreResetReady (c : BioCoreState) : Prop :=
  c.pc = 0#32 ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.gpioMask = bioGpioMaskReset ∧ c.eventMask = 0#32

/-- 3-BIO cluster (`Cores 0..2`) post-reset readiness for arbitrary core images `img012`. -/
def Cluster012ResetReady (img012 : Lane3 → BioCryptoImage) (bio : BioSystem) : Prop :=
  (∀ c : Lane3, bio.coreEnabled.get (laneCoreId c) = true) ∧
  (∀ c : Lane3, MlDsa3BioCoreResetReady (bio.cores.get (laneCoreId c))) ∧
  (∀ c : Lane3, (bio.shared.fifos.get (laneCoreId c)).entries = []) ∧
  bio.shared.eventBits = 0#24 ∧
  (∀ c : Lane3, ImemMatchesImage (bio.shared.imems.get (laneCoreId c)) (img012 c))

/-- Push a list of 32-bit words into FIFO `fid` in order. -/
def pushFifoList (f : BioFifo) : List (BitVec 32) → BioFifo
  | [] => f
  | w :: ws => pushFifoList (f.push w) ws

/-- Feed `ws` into FIFO `0` of `bio` (host broadcast entry for `w5_ovl3` and `w5_dz3`). -/
def feedFifo0 (ws : List (BitVec 32)) (bio : BioSystem) : BioSystem :=
  let fs := bio.shared.fifos
  let fs' : Vec4 BioFifo := ⟨pushFifoList (fs.get 0) ws, fs.get 1, fs.get 2, fs.get 3⟩
  { bio with shared := { bio.shared with fifos := fs' } }

/-- Feed per-lane halt commands `flags : Lane3 → BitVec 24` into FIFOs `0..2` and assert `ev[6]`. -/
def feedLane3Halt (flags : Lane3 → BitVec 24) (bio : BioSystem) : BioSystem :=
  let fs := bio.shared.fifos
  let fs' : Vec4 BioFifo :=
    ⟨(fs.get 0).push (lane3HaltWord (flags 0)),
     (fs.get 1).push (lane3HaltWord (flags 1)),
     (fs.get 2).push (lane3HaltWord (flags 2)),
     fs.get 3⟩
  { bio with
    shared := { bio.shared with fifos := fs', eventBits := bio.shared.eventBits ||| 64#24 } }

/-- Completion postcondition for 3-core `w5_ovl3_c{0,1,2}` + `w5_ovl3_probe`. -/
def Ovl3ProbeDone (bio : BioSystem) : Prop :=
  (∀ c : Lane3,
    (bio.cores.get (laneCoreId c)).trapped = true ∧
    (bio.cores.get (laneCoreId c)).pc = 0x000c#32 ∧
    (bio.shared.fifos.get (laneCoreId c)).entries = [] ∧
    ImemMatchesImage (bio.shared.imems.get (laneCoreId c)) w5_ovl3_probe)

/-- Completion postcondition for 3-core `lane3_v5_c{0,1,2}` synchronized halt. -/
def Lane3HaltDone (bio : BioSystem) : Prop :=
  ∀ c : Lane3,
    (bio.cores.get (laneCoreId c)).trapped = true ∧
    (bio.cores.get (laneCoreId c)).pc = (lane3Layout c).haltPc ∧
    (bio.shared.fifos.get (laneCoreId c)).entries = [] ∧
    ImemMatchesImage (bio.shared.imems.get (laneCoreId c)) (lane3Img c)

/-- Completion postcondition for 3-core `w5_dz3_{4487,65}_c{0,1,2}` broadcast + barrier halt. -/
def Dz3HaltDone (v : Dz3Variant) (bio : BioSystem) : Prop :=
  ∀ c : Lane3,
    (bio.cores.get (laneCoreId c)).trapped = true ∧
    (bio.cores.get (laneCoreId c)).pc = (dz3Layout v c).haltPc ∧
    (bio.shared.fifos.get (laneCoreId c)).entries = [] ∧
    ImemMatchesImage (bio.shared.imems.get (laneCoreId c)) (dz3Img v c)

/-- Constructive `Imem` image loader populating word addresses `0..ws.length-1` from `ws`. -/
def imemOfWords (ws : List (BitVec 32)) : Imem :=
  let rec go (k : Nat) : List (BitVec 32) → List (BitVec 10 × BitVec 32)
    | [] => []
    | w :: rest => (BitVec.ofNat 10 k, w) :: go (k + 1) rest
  ⟨go 0 ws⟩

private theorem lookup_imemOfWords_go (ws : List (BitVec 32)) (k i : Nat)
    (hbound : k + ws.length ≤ 1024) (hi : i < ws.length) :
    List.lookup (BitVec.ofNat 10 (k + i)) (imemOfWords.go k ws) = some ws[i] := by
  induction ws generalizing k i with
  | nil => cases hi
  | cons w rest ih =>
    simp only [imemOfWords.go, List.lookup]
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.length_cons] at hbound hi
      have hne : (BitVec.ofNat 10 (k + (j + 1)) == BitVec.ofNat 10 k) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have hv := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at hv
        omega
      rw [hne, show k + (j + 1) = (k + 1) + j by omega]
      exact ih (k + 1) j (by omega) (by omega)

theorem imemMatchesImage_imemOfWords (img : BioCryptoImage)
    (hfit : (imemWordsOfImage img).length ≤ 1024) :
    ImemMatchesImage (imemOfWords (imemWordsOfImage img)) img := fun i hi => by
  have hlk := lookup_imemOfWords_go (imemWordsOfImage img) 0 i (by omega) hi
  simp only [Nat.zero_add] at hlk
  unfold WordMem.readWord imemOfWords
  rw [hlk]

theorem allMlDsa3BioImages_words_le_1024 :
    ∀ img ∈ allMlDsa3BioImages, (imemWordsOfImage img).length ≤ 1024 := fun img hmem =>
  decide_eq_true_eq.mp (List.all_eq_true.mp (by decide +kernel :
    allMlDsa3BioImages.all (fun i => decide ((imemWordsOfImage i).length ≤ 1024)) = true) img hmem)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
