/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsMulti
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256CurveMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2Phases12
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2Phase2E8
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2Phase3

/-!
# End-to-End Zero-Kraken-TCB Verification of Core 2 (`p256_4core_c2`) (`Ecdsa4Bio.Core2Driver`)

Top-level **ZERO-Kraken-TCB** verification contract for the shipped Baochip-1x 4-BIO NIST P-256
ECDSA signing Core 2 firmware binary **`p256_4core_c2`**:
1. **`p256_4core_c2_blep001_cert`**: strict `BLEP-001` errata freedom & 4 KiB SRAM fit.
2. **`c2_ecdsa_s_spec`**: pure FIPS 186-5 ECDSA algebraic corollary proving
   `(s * k) % n256 = (z + r * d) % n256` directly from Core 2's Phase 3 Montgomery mod-`N` formula.
3. **Full Kahn-Resumable Wave Contracts (`c2_wave0_bootPopZ` .. `c2_wave14_park`)**:
   every instruction from `_start` (`0x0000`) through Boot (`z ← x18`, `ev0`, `ev4`), Phase 1
   (`w0, w1 ← x18`, `COMB_RUN_4C` → Montgomery XYZZ `Q2`, `ev5`, `ev2`), Phase 2 L1 (depth-8-safe
   32w `Q3 ← x18`, `bc_xyzz_add` → `Q23 = Q2 + Q3`, `ev1`, 16w `(ZZ1, ZZZ1) ← x19`), Phase 2 L2
   (E8 Parallel Root Merge B: 16w `(ZZ2, ZZZ2) → x16`, `U2 → x16`, `S1, H^2 ← x19`,
   `(R^2, ZZ_final) → x16`, `bc_dbl_xzz(Q23)` + `ev5`, 16w `(dblX, dblZZ) → x16`), Phase 3
   (depth-8-safe 25w `(k_inv, sign, R2_n, d) ← x18`, pure CT mod-`N` precomp, `ev2`, `x ← x19`,
   `r = csubN(x) → x16`, `s = k⁻¹(z + r·d) mod N → x18`, `ev4`), to `.Lc2_done` park (`0x09fc`)
   — stated purely over `BioIsa`/`CoreIoExec`, `ImemMatchesImage`, `P256CurveMath.XyzzPt`, and
   `P256FieldMath`.
4. **External Interleaving Frame Transport (`*_frame`)**: arbitrary updates to `fifos`, `eventBits`,
   `fifoEvents`, `extMem`, `gpio`, `irqCfg`, and other cores' IMEMs preserve every Core 2 wave
   state whenever `sh₂.imems.get 2 = sh₁.imems.get 2`.
5. **Secret-Independent Constant-Time PC Traces**: every wave's PC trace is a fixed public
   `List (BitVec 32)` independent of all secret inputs `(z, w0, w1, Q2, Q3, d, k_inv, x, r, s)`.

**Zero `Kraken.*` types appear anywhere in any public signature** (`Core2Phases12`,
`Core2Phase2E8`, `Core2Phase3` are imported strictly privately).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit (BioIoOp CoreIoExec)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

/-! ## 1. Headline 1 & Pure FIPS 186-5 ECDSA Mod-`N` Corollary (ZERO Kraken TCB) -/

@[expose] public section

/-- **Core 2 Headline 1 (`p256_4core_c2_blep001_cert`, ZERO Kraken TCB):**
`p256_4core_c2` passes Tier-2 `checkBioHalfwords`, strict `BLEP-001` raw errata validation
(`checkBlep001RawHalfwords`), exact `.text`/`.rodata` lengths, alignment, and 4 KiB SRAM fit. -/
theorem p256_4core_c2_blep001_cert :
    checkBioHalfwords p256_4core_c2.execHalfwords = true ∧
    checkBlep001RawHalfwords p256_4core_c2.execHalfwords = true ∧
    p256_4core_c2.textRegions.all checkP256TextRegion = true ∧
    p256_4core_c2.textHalfwords.length * 2 = p256_4core_c2.textBytes ∧
    p256_4core_c2.rodataWords.length * 4 =
      ((p256_4core_c2.rodataBytes + 3) / 4) * 4 ∧
    p256_4core_c2.imageBytes + p256_4core_c2.peakStackBytes ≤ 4096 ∧
    p256_4core_c2.rodataBase % 4 = 0 ∧
    p256_4core_c2.imageBytes % 4 = 0 :=
  checkP256CryptoImage_sound p256_4core_c2 p256_4core_c2_cert

/-- Little-endian radix-`2^32` natural number decoded from a 32-bit word list (zero-Kraken alias).
-/
noncomputable def c2WordsVal : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * c2WordsVal ws

/-- Pure conditional subtraction mod `n256` (zero-Kraken alias of `csubN`). -/
noncomputable def c2CsubN (x : Nat) : Nat := if n256 ≤ x then x - n256 else x

/-- **FIPS 186-5 ECDSA Signing Equation Corollary (ZERO Kraken TCB):**
When `r2n = (2^256 * 2^256) % n256` and `kInvM * k ≡ 2^256 (mod n256)` (Montgomery-domain modular
inverse produced by SafeGCD), Core 2's Phase 3 formula computes the exact canonical ECDSA
signature scalar `s ≡ k⁻¹ · (z + r · d) (mod n256)`. -/
theorem c2_ecdsa_s_spec {z d r r2n kInvM k : Nat}
    (hr2 : r2n = (2 ^ 256 * 2 ^ 256) % n256)
    (hinv : (kInvM * k) % n256 = (2 ^ 256) % n256) :
    let dM := ordMontMul d r2n
    let dkM := ordMontMul dM kInvM
    let zk := ordMontMul (c2CsubN z) kInvM
    let s := (zk + ordMontMul r dkM) % n256
    (s * k) % n256 = (z + r * d) % n256 ∧ s < n256 := by
  intro dM dkM zk s
  have hRn : (n256RInv * 2 ^ 256) % n256 = 1 := by unfold n256RInv n256; decide
  have hzMod : c2CsubN z % n256 = z % n256 := by
    unfold c2CsubN
    by_cases h : n256 ≤ z
    · simp only [h, ↓reduceIte]
      have h1 : z - n256 + n256 = z := by omega
      rw [← Nat.add_mod_right (z - n256) n256, h1]
    · simp only [h, ↓reduceIte]
  have hR2 : (r2n * n256RInv) % n256 = (2 ^ 256) % n256 := by
    rw [hr2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod,
        Nat.mul_comm (2 ^ 256) n256RInv, hRn, Nat.mul_one, Nat.mod_mod]
  have hdM : dM % n256 = (d * 2 ^ 256) % n256 := by
    dsimp only [dM, ordMontMul]
    rw [Nat.mod_mod, Nat.mul_assoc, Nat.mul_mod, hR2, ← Nat.mul_mod]
  have hdkM : dkM % n256 = (d * kInvM) % n256 := by
    dsimp only [dkM, ordMontMul]
    have hre : d * 2 ^ 256 * kInvM * n256RInv = d * kInvM * (n256RInv * 2 ^ 256) := by
      rw [Nat.mul_assoc d (2 ^ 256) kInvM, Nat.mul_comm (2 ^ 256) kInvM, ← Nat.mul_assoc d kInvM,
          Nat.mul_assoc (d * kInvM), Nat.mul_comm (2 ^ 256) n256RInv]
    calc ((dM * kInvM * n256RInv) % n256) % n256
        = ((dM % n256 * (kInvM % n256)) % n256 * (n256RInv % n256)) % n256 := by
            simp only [Nat.mod_mod, Nat.mul_mod]
      _ = (((d * 2 ^ 256) % n256 * (kInvM % n256)) % n256 * (n256RInv % n256)) % n256 := by rw [hdM]
      _ = (d * 2 ^ 256 * kInvM * n256RInv) % n256 := by simp only [Nat.mul_mod, Nat.mod_mod]
      _ = (d * kInvM * (n256RInv * 2 ^ 256)) % n256 := by rw [hre]
      _ = (d * kInvM) % n256 := by rw [Nat.mul_mod, hRn, Nat.mul_one, Nat.mod_mod]
  have hRdk : ordMontMul r dkM % n256 = (r * d * kInvM * n256RInv) % n256 := by
    dsimp only [ordMontMul]
    calc ((r * dkM * n256RInv) % n256) % n256
        = ((r % n256 * (dkM % n256)) % n256 * (n256RInv % n256)) % n256 := by
            simp only [Nat.mod_mod, Nat.mul_mod]
      _ = ((r % n256 * ((d * kInvM) % n256)) % n256 * (n256RInv % n256)) % n256 := by rw [hdkM]
      _ = (r * (d * kInvM) * n256RInv) % n256 := by simp only [Nat.mul_mod, Nat.mod_mod]
      _ = (r * d * kInvM * n256RInv) % n256 := by rw [Nat.mul_assoc r d kInvM]
  have hsEq : (s * k) % n256 = (z + r * d) % n256 := by
    have hDist : (c2CsubN z * kInvM * n256RInv + r * d * kInvM * n256RInv) * k =
        (c2CsubN z + r * d) * (kInvM * k) * n256RInv := by
      rw [← Nat.add_mul (c2CsubN z * kInvM) (r * d * kInvM) n256RInv,
          ← Nat.add_mul (c2CsubN z) (r * d) kInvM,
          Nat.mul_assoc ((c2CsubN z + r * d) * kInvM) n256RInv k, Nat.mul_comm n256RInv k,
          ← Nat.mul_assoc ((c2CsubN z + r * d) * kInvM) k n256RInv,
          Nat.mul_assoc (c2CsubN z + r * d) kInvM k]
    calc (s * k) % n256
        = (((zk % n256 + ordMontMul r dkM % n256) % n256) * (k % n256)) % n256 := by
            dsimp only [s]; simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
      _ = ((((c2CsubN z * kInvM * n256RInv) % n256 + (r * d * kInvM * n256RInv) % n256) % n256) *
            (k % n256)) % n256 := by
            rw [hRdk]; dsimp only [zk, ordMontMul]; rw [Nat.mod_mod]
      _ = ((c2CsubN z * kInvM * n256RInv + r * d * kInvM * n256RInv) * k) % n256 := by
            simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
      _ = ((c2CsubN z + r * d) * (kInvM * k) * n256RInv) % n256 := by rw [hDist]
      _ = (((c2CsubN z +
        r * d) % n256 * ((kInvM * k) % n256)) % n256 * (n256RInv % n256)) % n256 := by
            simp only [Nat.mul_mod, Nat.mod_mod]
      _ = (((c2CsubN z + r * d) % n256 * ((2 ^ 256) % n256)) % n256 * (n256RInv % n256)) % n256 :=
        by
            rw [hinv]
      _ = ((c2CsubN z + r * d) * (n256RInv * 2 ^ 256)) % n256 := by
            have h1 : (c2CsubN z + r * d) * 2 ^ 256 * n256RInv =
                (c2CsubN z + r * d) * (n256RInv * 2 ^ 256) := by
              rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 256) n256RInv]
            rw [← h1]; simp only [Nat.mul_mod, Nat.mod_mod]
      _ = (c2CsubN z + r * d) % n256 := by rw [Nat.mul_mod, hRn, Nat.mul_one, Nat.mod_mod]
      _ = (z + r * d) % n256 := by rw [Nat.add_mod, hzMod, ← Nat.add_mod]
  exact ⟨hsEq, Nat.mod_lt _ (by unfold n256; decide)⟩

end

/-! ## 2. Zero-Kraken-TCB Public Functional Specs & Secret-Independent PC Traces -/

/-- Exact Montgomery XYZZ point computed by Core 2 Phase 1 `COMB_RUN_4C` on `(w0, w1)`. -/
public noncomputable def c2CombOutPt (w0 w1 : BitVec 32) : XyzzPt := comb4cRunPt 2 w0 w1

public noncomputable def c2Wave0Trace : List (BitVec 32) := c2Wave0Pcs
public noncomputable def c2Wave1Trace : List (BitVec 32) := c2Wave1Pcs
public noncomputable def c2Wave2Trace : List (BitVec 32) := c2Wave2Pcs
public noncomputable def c2Wave3Trace : List (BitVec 32) := c2Wave3Pcs
public noncomputable def c2Pop18ChunkTrace (rem k : Nat) : List (BitVec 32) :=
  fifoLoopPcs 1076 k ++ (if rem == k then [BitVec.ofNat 32 (2 * 1081)] else [])
public noncomputable def c2Wave5Trace : List (BitVec 32) := c2Wave5Pcs
public noncomputable def c2Pop19ChunkTrace (rem k : Nat) : List (BitVec 32) :=
  fifoLoopPcs 1083 k ++ (if rem == k then [BitVec.ofNat 32 (2 * 1088)] else [])
public noncomputable def c2Wave6Trace : List (BitVec 32) := c2Wave6Pcs
public noncomputable def c2Push16ChunkTrace (rem k : Nat) : List (BitVec 32) :=
  fifoLoopPcs 1069 k ++ (if rem == k then [BitVec.ofNat 32 (2 * 1074)] else [])
public noncomputable def c2Wave7aTrace : List (BitVec 32) := c2Wave7aPcs
public noncomputable def c2Wave7bTrace : List (BitVec 32) := c2Wave7bPcs
public noncomputable def c2Wave8Trace : List (BitVec 32) := c2Wave8Pcs
public noncomputable def c2Wave9aTrace : List (BitVec 32) := c2Wave9aPcs
public noncomputable def c2Wave9bTrace : List (BitVec 32) := c2Wave9bPcs
public noncomputable def c2Wave10Trace : List (BitVec 32) := c2Wave10Pcs
public noncomputable def c2Wave11aTrace : List (BitVec 32) := c2Wave11aPcs
public noncomputable def c2Wave11bTrace : List (BitVec 32) := c2Wave11bPcs
public noncomputable def c2Wave11cTrace : List (BitVec 32) := c2Wave11cPcs
public noncomputable def c2Wave11dTrace : List (BitVec 32) := c2Wave11dPcs
public noncomputable def c2Wave12Trace : List (BitVec 32) := c2Wave12Pcs
public noncomputable def c2Wave13aTrace : List (BitVec 32) := c2Wave13aPcs
public noncomputable def c2Wave13bTrace : List (BitVec 32) := c2Wave13bPcs
public noncomputable def c2Wave14Trace (n : Nat) : List (BitVec 32) :=
  List.replicate n (BitVec.ofNat 32 (2 * 1278))

/-! ## 3. Private External-Kahn Transport & Memory-Layout Helpers -/

open Kraken Kraken.RISCV LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit in
private theorem bioKrakenRelScratch_same_imem2 {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh₁ ks)
    (hloc : BioLocalSramDom ks.data.dmem)
    (him : sh₂.imems.get 2 = sh₁.imems.get 2) :
    BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh₂ ks := by
  have hbyte : ∀ a : BitVec 32, a.toNat < 0x1000 →
      bioReadByte 2 sh₂ a = bioReadByte 2 sh₁ a := by
    intro a ha
    have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
      have haLt : (a &&& ~~~3#32).toNat < 0x1000 := by
        rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left ha
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    simp only [bioReadByte, bioReadWord32, routeAddr, htop, beq_self_eq_true, ↓reduceIte, him]
  have hmemEq : bioMemAgrees 2 sh₂ ks.data.dmem := by
    intro a b hg
    have haMem : a ∈ ks.data.dmem :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
        (by rw [← Std.ExtHashMap.get?_eq_getElem?, hg]; rfl)
    rw [hbyte a (hloc a haMem)]; exact hrel.memEq a b hg
  have hcode : bioCodeMatchesImage 2 sh₂ (c23TextBytes 2) 0#32 := by
    have hsz : (c23TextBytes 2).size = 4 * 640 := by
      rw [c23TextBytes, wordsToByteArray_size, c23TextWords_length]; decide
    have hlt : ∀ off, off < (c23TextBytes 2).size → (0#32 + BitVec.ofNat 32 off).toNat < 0x1000 :=
      by
      intro off hoff; rw [BitVec.zero_add, BitVec.toNat_ofNat]; omega
    refine ⟨hrel.codeEq.1, fun off hoff => Or.inl (hlt off hoff), fun off hoff => ?_⟩
    rw [hbyte _ (hlt off hoff)]; exact hrel.codeEq.2.2 off hoff
  exact ⟨⟨hrel.notTrapped, hrel.noPending, hrel.pcEven, hrel.pcEq, hrel.regsEq,
    hmemEq, bioLocalSramDom_implies_noAliasDom hloc, hcode, hrel.codeDisj⟩, hrel.x26Eq, hrel.x27Eq⟩

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit in
private theorem c2WordsVal_eq_evalWords32 (ws : List (BitVec 32)) :
    c2WordsVal ws = evalWords32 ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => rw [c2WordsVal, evalWords32_cons, ih]

private theorem c2CsubN_eq_csubN (x : Nat) : c2CsubN x = csubN x := rfl

private theorem c2_rodata_imem {c : BioCoreState} {sh : BioSharedState}
    {ks : Kraken.RISCV.MachineState 32} {R : Mem 32 → Prop}
    (hR : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh ks)
    (hdm : ks.data.dmem =⋆ Core2Rodata ⋆ R) :
    ImemMatchesImage (sh.imems.get 2) p256_4core_c2 :=
  imemMatchesImage_of_rel_rodata (cid := 2) (Or.inl rfl) hR (by simpa only [↓reduceIte] using hdm)

private theorem c2_rodata_focus_constN :
    Core2Rodata = WordsAt 0x0a90#32 constNWords ⋆
      (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆ HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
       HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
         HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
       HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆
       CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆ CombTableAt 0x0cb0#32 (c23TblHi 2)) := by
  unfold Core2Rodata; ac_rfl

/-- Compact private Phase 1–2 memory layout predicate (`Core2Rodata` + 84w `c2Sp` stack). -/
private def C2P12Mem (ks : Kraken.RISCV.MachineState 32)
    (s : Fin 8 → List (BitVec 32)) (z : List (BitVec 32)) : Prop :=
  ∃ (pad3 : List (BitVec 32)) (m0 m1 m2 r0 r1 w0 w1 j top : BitVec 32),
    pad3.length = 3 ∧ (∀ i : Fin 8, (s i).length = 8) ∧ z.length = 8 ∧
    (ks.data.dmem =⋆ Core2Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
      Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s ⋆ WordsAt (c2Sp + 256#32) z ⋆
      Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆ Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))

/-- Compact private Phase 3 memory layout predicate (`Core2Rodata` + `c2Sp3` mod-`N` frame). -/
private def C2P3Mem (ks : Kraken.RISCV.MachineState 32)
    (kInv dkM zk xBuf sBuf dM z : List (BitVec 32)) (signVal : BitVec 32) : Prop :=
  ∃ (stk12 s7Rest : List (BitVec 32)) (Rrest : Mem 32 → Prop),
    stk12.length = 12 ∧ s7Rest.length = 7 ∧
    kInv.length = 8 ∧ dkM.length = 8 ∧ zk.length = 8 ∧ xBuf.length = 8 ∧
    sBuf.length = 8 ∧ dM.length = 8 ∧ z.length = 8 ∧
    (ks.data.dmem =⋆ Core2Rodata ⋆ WordsAt (c2Sp3 - 48#32) stk12 ⋆
      WordsAt c2Sp3 kInv ⋆ WordsAt (c2Sp3 + 32#32) dkM ⋆ WordsAt (c2Sp3 + 64#32) zk ⋆
      WordsAt (c2Sp3 + 96#32) xBuf ⋆ WordsAt (c2Sp3 + 128#32) sBuf ⋆
      WordsAt (c2Sp3 + 160#32) dM ⋆ Eq ((UInt32.ofBitVec signVal).At (c2Sp3 + 192#32)) ⋆
      WordsAt (c2Sp3 + 196#32) s7Rest ⋆ WordsAt (c2Sp3 + 224#32) z ⋆ Rrest)

private theorem c2P12Mem_imem {c : BioCoreState} {sh : BioSharedState}
    {ks : Kraken.RISCV.MachineState 32} {s z}
    (hR : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh ks) (hM : C2P12Mem ks s z) :
    ImemMatchesImage (sh.imems.get 2) p256_4core_c2 := by
  rcases hM with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hdm⟩
  exact c2_rodata_imem hR (by simpa only [Std.ExtHashMap.sep_assoc] using hdm)

private theorem c2P3Mem_imem {c : BioCoreState} {sh : BioSharedState}
    {ks : Kraken.RISCV.MachineState 32} {kInv dkM zk xBuf sBuf dM z signVal}
    (hR : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh ks)
    (hM : C2P3Mem ks kInv dkM zk xBuf sBuf dM z signVal) :
    ImemMatchesImage (sh.imems.get 2) p256_4core_c2 := by
  rcases hM with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdm⟩
  exact c2_rodata_imem hR (by simpa only [Std.ExtHashMap.sep_assoc] using hdm)

private def slots8_qMatch (s : Fin 8 → List (BitVec 32)) (Q : XyzzPt) : Prop :=
  c2WordsVal (s 0) % p256 = Q.X ∧ c2WordsVal (s 1) % p256 = Q.Y ∧
  c2WordsVal (s 2) % p256 = Q.ZZ ∧ c2WordsVal (s 3) % p256 = Q.ZZZ

/-! ## 4. Zero-Kraken-TCB Opaque Core 2 Wave Invariants (Kahn-Composable!) -/

/-- Core 2 at a Phase 1–2 PC with exact `z` and optional XYZZ `Q` in `s 0..3`. -/
public def C2AtP12 (c : BioCoreState) (sh : BioSharedState) (hPc : Nat)
    (z : List (BitVec 32)) (qOpt : Option XyzzPt) : Prop :=
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32)),
    BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pcAt 0#32 (2 * hPc) ∧ ks.data.regs.get .sp = c2Sp ∧
    C2P12Mem ks s z ∧ (∀ Q, qOpt = some Q → slots8_qMatch s Q)

/-- Core 2 popping 32w `Q3 ← x18` into `s 4..7` (`popped.length ≤ 32`). -/
public def C2AtPopQ3 (c : BioCoreState) (sh : BioSharedState)
    (z : List (BitVec 32)) (Q2 : XyzzPt) (popped : List (BitVec 32)) : Prop :=
  popped.length ≤ 32 ∧
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32)),
    BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pcAt 0#32 (if popped.length == 32 then 2 * 1179 else 2 * 1076) ∧
    ks.data.regs.get .sp = c2Sp ∧
    ks.data.regs.get .a0 = c2Sp + 128#32 + BitVec.ofNat 32 (4 * popped.length) ∧
    ks.data.regs.get .a2 = BitVec.ofNat 32 (32 - popped.length) ∧
    ks.data.regs.get .ra = BitVec.ofNat 32 (2 * 1179) ∧
    C2P12Mem ks s z ∧ slots8_qMatch s Q2 ∧
    (s 4 ++ s 5 ++ s 6 ++ s 7).take popped.length = popped

/-- Core 2 popping 16w `(ZZ1, ZZZ1) ← x19` into `s 4..5` (`popped.length ≤ 16`). -/
public def C2AtPopZ1 (c : BioCoreState) (sh : BioSharedState)
    (z : List (BitVec 32)) (Q23 : XyzzPt) (popped : List (BitVec 32)) : Prop :=
  popped.length ≤ 16 ∧
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32)),
    BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pcAt 0#32 (if popped.length == 16 then 2 * 1186 else 2 * 1083) ∧
    ks.data.regs.get .sp = c2Sp ∧
    ks.data.regs.get .a0 = c2Sp + 128#32 + BitVec.ofNat 32 (4 * popped.length) ∧
    ks.data.regs.get .a2 = BitVec.ofNat 32 (16 - popped.length) ∧
    ks.data.regs.get .ra = BitVec.ofNat 32 (2 * 1186) ∧
    C2P12Mem ks s z ∧ slots8_qMatch s Q23 ∧
    (s 4 ++ s 5).take popped.length = popped

/-- Core 2 inside E8 Phase 2 L2 (tracks exact `Q23`, `(ZZ1, ZZZ1)`, and active E8 outputs). -/
public def C2AtE8 (c : BioCoreState) (sh : BioSharedState) (hPc : Nat)
    (z : List (BitVec 32)) (Q23 : XyzzPt) (s4Mod s5Mod s6Mod s7Mod : Nat) : Prop :=
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32)),
    BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pcAt 0#32 (2 * hPc) ∧ ks.data.regs.get .sp = c2Sp ∧
    C2P12Mem ks s z ∧ slots8_qMatch s Q23 ∧
    c2WordsVal (s 4) % p256 = s4Mod ∧ c2WordsVal (s 5) % p256 = s5Mod ∧
    c2WordsVal (s 6) % p256 = s6Mod ∧ c2WordsVal (s 7) % p256 = s7Mod

/-- Core 2 streaming a 16-word pair (`baseSlot = 0, 2, or 6`) → `x16` (`sent ≤ 16`), returning to
`retPc`. -/
public def C2AtPush16 (c : BioCoreState) (sh : BioSharedState)
    (z : List (BitVec 32)) (baseOff retPc : Nat) (ws : List (BitVec 32)) (sent : Nat)
    (Q23 : XyzzPt) (s4Mod s5Mod s6Mod s7Mod : Nat) : Prop :=
  ws.length = 16 ∧ sent ≤ 16 ∧
  (baseOff = 0 ∨ baseOff = 64 ∨ baseOff = 192) ∧
  ∃ (ks : Kraken.RISCV.MachineState 32) (s : Fin 8 → List (BitVec 32)),
    BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pcAt 0#32 (if sent == 16 then 2 * retPc else 2 * 1069) ∧
    ks.data.regs.get .sp = c2Sp ∧
    ks.data.regs.get .a0 = c2Sp + BitVec.ofNat 32 baseOff + BitVec.ofNat 32 (4 * sent) ∧
    ks.data.regs.get .a2 = BitVec.ofNat 32 (16 - sent) ∧
    ks.data.regs.get .ra = BitVec.ofNat 32 (2 * retPc) ∧
    C2P12Mem ks s z ∧
    (baseOff = 0 → ws = s 0 ++ s 1 ∧ c2WordsVal (s 0) % p256 = (xyzzDblMont Q23).X ∧
      c2WordsVal (s 1) % p256 = (xyzzDblMont Q23).ZZ) ∧
    (baseOff = 64 → ws = s 2 ++ s 3 ∧ slots8_qMatch s Q23 ∧
      c2WordsVal (s 4) % p256 = s4Mod ∧ c2WordsVal (s 5) % p256 = s5Mod ∧
      c2WordsVal (s 6) % p256 = s6Mod ∧ c2WordsVal (s 7) % p256 = s7Mod) ∧
    (baseOff = 192 → ws = s 6 ++ s 7 ∧ slots8_qMatch s Q23 ∧
      c2WordsVal (s 4) % p256 = s4Mod ∧ c2WordsVal (s 5) % p256 = s5Mod ∧
      c2WordsVal (s 6) % p256 = s6Mod ∧ c2WordsVal (s 7) % p256 = s7Mod)

/-- Core 2 inside Phase 3 (`c2Sp3 = 0x0ef0`, `hPc ∈ {1227, 1228, 1230, 1232, 1251, 1255}`). -/
public def C2AtPhase3 (c : BioCoreState) (sh : BioSharedState) (hPc : Nat)
    (kInv dkM zk dM z : List (BitVec 32)) (signVal : BitVec 32) : Prop :=
  ∃ (ks : Kraken.RISCV.MachineState 32) (xBuf sBuf : List (BitVec 32)),
    BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pcAt 0#32 (2 * hPc) ∧ ks.data.regs.get .sp = c2Sp3 ∧
    C2P3Mem ks kInv dkM zk xBuf sBuf dM z signVal

/-- Core 2 parked at `.Lc2_done` (`pc = 0x09fc`). -/
public def C2AtPark (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ∃ (ks : Kraken.RISCV.MachineState 32) (Rrest : Mem 32 → Prop),
    BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 c sh ks ∧
    KrakenKit.BioLocalSramDom ks.data.dmem ∧
    ks.pc = pcAt 0#32 (2 * 1278) ∧
    (ks.data.dmem =⋆ Core2Rodata ⋆ Rrest)

/-! ## 5. External Interleaving Frame Transport Theorems (ZERO Kraken TCB) -/

public theorem c2AtP12_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState} {hPc z qOpt}
    (h : C2AtP12 c sh₁ hPc z qOpt) (him : sh₂.imems.get 2 = sh₁.imems.get 2) :
    C2AtP12 c sh₂ hPc z qOpt := by
  rcases h with ⟨ks, s, hR, hloc, rest⟩
  exact ⟨ks, s, bioKrakenRelScratch_same_imem2 hR hloc him, hloc, rest⟩

public theorem c2AtPopQ3_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState} {z Q2 popped}
    (h : C2AtPopQ3 c sh₁ z Q2 popped) (him : sh₂.imems.get 2 = sh₁.imems.get 2) :
    C2AtPopQ3 c sh₂ z Q2 popped := by
  rcases h with ⟨hL, ks, s, hR, hloc, rest⟩
  exact ⟨hL, ks, s, bioKrakenRelScratch_same_imem2 hR hloc him, hloc, rest⟩

public theorem c2AtPopZ1_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState} {z Q23 popped}
    (h : C2AtPopZ1 c sh₁ z Q23 popped) (him : sh₂.imems.get 2 = sh₁.imems.get 2) :
    C2AtPopZ1 c sh₂ z Q23 popped := by
  rcases h with ⟨hL, ks, s, hR, hloc, rest⟩
  exact ⟨hL, ks, s, bioKrakenRelScratch_same_imem2 hR hloc him, hloc, rest⟩

public theorem c2AtE8_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {hPc z Q23 s4 s5 s6 s7}
    (h : C2AtE8 c sh₁ hPc z Q23 s4 s5 s6 s7) (him : sh₂.imems.get 2 = sh₁.imems.get 2) :
    C2AtE8 c sh₂ hPc z Q23 s4 s5 s6 s7 := by
  rcases h with ⟨ks, s, hR, hloc, rest⟩
  exact ⟨ks, s, bioKrakenRelScratch_same_imem2 hR hloc him, hloc, rest⟩

public theorem c2AtPush16_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {z baseOff retPc ws sent Q23 s4 s5 s6 s7}
    (h : C2AtPush16 c sh₁ z baseOff retPc ws sent Q23 s4 s5 s6 s7)
    (him : sh₂.imems.get 2 = sh₁.imems.get 2) :
    C2AtPush16 c sh₂ z baseOff retPc ws sent Q23 s4 s5 s6 s7 := by
  rcases h with ⟨hL, hsL, hB, ks, s, hR, hloc, rest⟩
  exact ⟨hL, hsL, hB, ks, s, bioKrakenRelScratch_same_imem2 hR hloc him, hloc, rest⟩

public theorem c2AtPhase3_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {hPc kInv dkM zk dM z signVal}
    (h : C2AtPhase3 c sh₁ hPc kInv dkM zk dM z signVal)
    (him : sh₂.imems.get 2 = sh₁.imems.get 2) :
    C2AtPhase3 c sh₂ hPc kInv dkM zk dM z signVal := by
  rcases h with ⟨ks, xBuf, sBuf, hR, hloc, rest⟩
  exact ⟨ks, xBuf, sBuf, bioKrakenRelScratch_same_imem2 hR hloc him, hloc, rest⟩

public theorem c2AtPark_frame {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    (h : C2AtPark c sh₁) (him : sh₂.imems.get 2 = sh₁.imems.get 2) : C2AtPark c sh₂ := by
  rcases h with ⟨ks, Rrest, hR, hloc, rest⟩
  exact ⟨ks, Rrest, bioKrakenRelScratch_same_imem2 hR hloc him, hloc, rest⟩

/-! ## 6. Full End-to-End Zero-Kraken-TCB Wave Contracts (`Wave 0` .. `Wave 14`) -/

/-- **Wave 0 (`0x0000 .. 0x08a2`, Boot):** from reset `pc = 0` + `ImemMatchesImage`, pops 8w
message hash `z ← FIFO2` (`x18`) into `256(sp)` and reaches `ev0` wait (`h=1105`). -/
public theorem c2_wave0_bootPopZ {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z rest2 : List (BitVec 32)}
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him : ImemMatchesImage (shared₀.imems.get 2) p256_4core_c2)
    (hzL : z.length = 8) (hf2 : (shared₀.fifos.get 2).entries = z ++ rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c2Wave0Trace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (z.map (.fifoPop 2)) c2Wave0Trace) ∧
      C2AtP12 core' shared' 1105 z none ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  obtain ⟨c', sh', ks', pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s,
      hE, hR, hloc, hpc', hsp', hp3L, hsL, hdm', hf2', hfo', hev', _, hIm'⟩ :=
    c2Wave0_bootPopZ_io hnt hnp hpc him hzL hf2
  exact ⟨c', sh', hE,
    ⟨ks', s, hR, hloc, hpc', hsp', ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm'⟩,
      fun _ h => by cases h⟩, hf2', hfo', hev', hIm'⟩

/-- **Wave 1 (`0x08a2 .. 0x08ae`):** waits & clears `ev0`, sets `ev4` (`16#32`), lands at `h=1111`.
-/
public theorem c2_wave1_waitEv0SetEv4 {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z : List (BitVec 32)}
    (hst : C2AtP12 core₀ shared₀ 1105 z none)
    (hready : (1#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c2Wave1Trace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 1#32 shared₀.aggregatedEvents, .evClr ((1#32).extractLsb' 0 24),
           .evSet ((16#32).extractLsb' 0 24)] c2Wave1Trace) ∧
      C2AtP12 core' shared' 1111 z none ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits =
        (shared₀.eventBits &&& ~~~((1#32).extractLsb' 0 24)) ||| ((16#32).extractLsb' 0 24) ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, hM₀, _⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', hf', hev', _, _⟩ :=
    c2Wave1_waitEv0SetEv4_io hR₀ hloc₀ hpc₀ hsp₀ hready
  have hloc' : KrakenKit.BioLocalSramDom ks'.data.dmem := bioLocalSramDom_of_iff hloc₀
    (by intro a; rw [hdm'])
  have hM' : C2P12Mem ks' s z := by
    rcases hM₀ with ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, rest⟩
    exact ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, by rw [hdm']; exact rest⟩
  exact ⟨c', sh', hE, ⟨ks', s, hR, hloc', hpc', hsp', hM', fun _ h => by cases h⟩,
    hf', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 2 (`0x08ae .. 0x0920`, Phase 1 Comb):** pops `(w0, w1) ← FIFO2` and computes exact
Montgomery XYZZ `Q2 = c2CombOutPt w0 w1` in `s 0..3`, leaving `FIFO2` empty. -/
public theorem c2_wave2_popW01Comb {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z : List (BitVec 32)} {w0 w1 : BitVec 32}
    (hst : C2AtP12 core₀ shared₀ 1111 z none)
    (hf2 : (shared₀.fifos.get 2).entries = [w0, w1]) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave2Trace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.fifoPop 2 w0, .fifoPop 2 w1, .fifoPush 2 uPriv, .fifoPop 2 uPriv] c2Wave2Trace) ∧
      C2AtP12 core' shared' 1168 z (some (c2CombOutPt w0 w1)) ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨ks₀, s, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨pad3, m0, m1, m2, r0, r1, w0Old, w1Old, jOld, top, hp3L, hsL, hzL, hdm₀⟩, _⟩
  obtain ⟨c', sh', ks', s', r0', r1', m0', m1', m2', uPriv,
      hE, hR, hpc', hs'L, hx, hy, hzz, hzzz, hsp', hdm', hf2', hfo', hev', _, hdom', _⟩ :=
    c2Wave2_popW01Comb_io (w0Old := w0Old) (w1Old := w1Old) (jOld := jOld)
      (r0Old := r0) (r1Old := r1) (m0 := m0) (m1 := m1) (m2 := m2) (w0 := w0) (w1 := w1) (s := s)
      (R := WordsAt 0x0eb0#32 pad3 ⋆ WordsAt (c2Sp + 256#32) z ⋆
        Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))
      hR₀ hloc₀ hpc₀ hsp₀ hsL ((congrFun (by ac_rfl) _).mp hdm₀) hf2
  have hM' : C2P12Mem ks' s' z :=
    ⟨pad3, m0', m1', m2', r0', r1', w0, w1, 0xffffffff#32, top, hp3L, hs'L, hzL,
      (congrFun (by ac_rfl) _).mp hdm'⟩
  have hQ : slots8_qMatch s' (c2CombOutPt w0 w1) := by
    simp only [slots8_qMatch, c2WordsVal_eq_evalWords32, c2CombOutPt]; exact ⟨hx, hy, hzz, hzzz⟩
  exact ⟨c', sh', uPriv, hE,
    ⟨ks', s', hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hM',
      fun Q h => by rw [← Option.some.inj h]; exact hQ⟩,
    hf2', hfo', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 3 (`0x0920 .. 0x0934 → 0x0868`):** waits & clears `ev5`, sets `ev2`, enters `c2_pop18_n`
to pop 32w `Q3 ← FIFO2` (`x18`) into `s 4..7`. -/
public theorem c2_wave3_waitEv5SetEv2 {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z : List (BitVec 32)} {Q2 : XyzzPt}
    (hst : C2AtP12 core₀ shared₀ 1168 z (some Q2))
    (hready : (32#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c2Wave3Trace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 32#32 shared₀.aggregatedEvents, .evClr ((32#32).extractLsb' 0 24),
           .evSet ((4#32).extractLsb' 0 24)] c2Wave3Trace) ∧
      C2AtPopQ3 core' shared' z Q2 [] ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits =
        (shared₀.eventBits &&& ~~~((32#32).extractLsb' 0 24)) ||| ((4#32).extractLsb' 0 24) ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, hM₀, hQ₀⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', ha0', ha2', hra', hf', hev', _, _⟩ :=
    c2Wave3_waitEv5SetEv2SetupQ3_io hR₀ hloc₀ hpc₀ hsp₀ hready
  have hloc' : KrakenKit.BioLocalSramDom ks'.data.dmem := bioLocalSramDom_of_iff hloc₀
    (by intro a; rw [hdm'])
  have hM' : C2P12Mem ks' s z := by
    rcases hM₀ with ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, rest⟩
    exact ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, by rw [hdm']; exact rest⟩
  exact ⟨c', sh', hE,
    ⟨by decide, ks', s, hR, hloc', hpc', hsp', by simpa using ha0', ha2', hra', hM', hQ₀ Q2 rfl,
                                                   rfl⟩,
    hf', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 4 (`0x0868`, resumable `1 ≤ k ≤ 32 - popped.length`, depth-8 FIFO safe!):**
pops `k` words of `Q3 ← x18` (`FIFO2`) into `s 4..7`. Call 4× with `k = 8`. -/
public theorem c2_wave4_popQ3Chunk {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z popped vs rest2 : List (BitVec 32)} {Q2 : XyzzPt}
    (hst : C2AtPopQ3 core₀ shared₀ z Q2 popped)
    (hne : vs ≠ []) (hle : popped.length + vs.length ≤ 32)
    (hf2 : (shared₀.fifos.get 2).entries = vs ++ rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30),
        clks.length = (c2Pop18ChunkTrace (32 - popped.length) vs.length).length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 2))
          (c2Pop18ChunkTrace (32 - popped.length) vs.length)) ∧
      C2AtPopQ3 core' shared' z Q2 (popped ++ vs) ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨hpL, ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, ha0₀, ha2₀, hra₀,
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm₀⟩, hQ2, hTake⟩
  have hvsPos : 0 < vs.length := by cases vs with | nil => exact absurd rfl hne | cons _ _ => simp
  have hne32 : ((popped.length == 32) : Bool) = false := beq_false_of_ne (by omega)
  rw [hne32, ite_eq_right Bool.false_ne_true] at hpc₀
  let s47 := s 4 ++ s 5 ++ s 6 ++ s 7
  have hs47L : s47.length = 32 := by simp [s47, hsL 4, hsL 5, hsL 6, hsL 7]
  let ptr := c2Sp + 128#32 + BitVec.ofNat 32 (4 * popped.length)
  have hAl : Kraken.RISCV.isAligned .W32 ptr = true :=
    isAligned_w32_add (isAligned_w32_add c2Sp_aligned 128 (by decide)) (4 * popped.length)
      (by omega)
  have hSplit47 : Slots8 c2Sp s =
      WordsAt c2Sp (s 0 ++ s 1 ++ s 2 ++ s 3) ⋆ WordsAt (c2Sp + 128#32) popped ⋆
      WordsAt ptr ((s47.drop popped.length).take vs.length) ⋆
      WordsAt (ptr + BitVec.ofNat 32 (4 * vs.length)) (s47.drop (popped.length + vs.length)) := by
    rw [wordsAt_slots8_c2 c2Sp s hsL,
        wordsAt_split_c2 (c2Sp + 128#32) popped.length s47 (by omega) (by omega), hTake,
        wordsAt_split_c2 ptr vs.length (s47.drop popped.length) (by simp [hs47L]; omega)
          (by simp [hs47L]; omega),
        List.drop_drop]
    ac_rfl
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hra', hf2', hfo', hev', _, hdom',
    _⟩ :=
    c2Pop18Chunk_io (rem := 32 - popped.length) (ptr := ptr) (sp := c2Sp)
      (ra := BitVec.ofNat 32 (2 * 1179)) (olds := (s47.drop popped.length).take vs.length) (vs :=
        vs)
      (R := Core2Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ WordsAt c2Sp (s 0 ++ s 1 ++ s 2 ++ s 3) ⋆
        WordsAt (c2Sp + 128#32) popped ⋆
        WordsAt (ptr + BitVec.ofNat 32 (4 * vs.length)) (s47.drop (popped.length + vs.length)) ⋆
        WordsAt (c2Sp + 256#32) z ⋆ Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆ Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))
      hR₀ hloc₀ hpc₀ hAl (by decide) hne (by simp [hs47L]; omega) (by omega) (by omega)
      ha0₀ ha2₀ hsp₀ hra₀ (by rw [hSplit47] at hdm₀; exact (congrFun (by ac_rfl) _).mp hdm₀) hf2
  let s47' := popped ++ vs ++ s47.drop (popped.length + vs.length)
  have hs47'L : s47'.length = 32 := by simp [s47', hs47L]; omega
  let s' : Fin 8 → List (BitVec 32) := fun i =>
    if i.val < 4 then s i else (s47'.drop (8 * (i.val - 4))).take 8
  have hs'L : ∀ i : Fin 8, (s' i).length = 8 := fun i => by
    dsimp only [s']; by_cases h : i.val < 4
    · simp only [h, ↓reduceIte]; exact hsL i
    · simp only [h, ↓reduceIte]; have :=
        i.isLt; simp only [List.length_take, List.length_drop, hs47'L]; omega
  have hS47'Eq : s' 4 ++ s' 5 ++ s' 6 ++ s' 7 = s47' := by
    have hsl : ∀ k m, (s47'.drop k).take (8 + m) = (s47'.drop k).take 8 ++
      (s47'.drop (k + 8)).take m :=
      fun k m => by rw [List.take_add, List.drop_drop]
    have h0 : s47' = (s47'.drop 0).take 32 := by
      rw [List.drop_zero, List.take_of_length_le
      (by omega)]
    have h1 : s47' = (s47'.drop 0).take 8 ++ ((s47'.drop 8).take 8 ++ ((s47'.drop 16).take 8 ++
      (s47'.drop 24).take 8)) := by
      calc s47' = (s47'.drop 0).take 32 := h0
        _ = (s47'.drop 0).take 8 ++ (s47'.drop 8).take 24 := hsl 0 24
        _ = (s47'.drop 0).take 8 ++ ((s47'.drop 8).take 8 ++ (s47'.drop 16).take 16) := by
          rw [hsl 8 16]
        _ = (s47'.drop 0).take 8 ++ ((s47'.drop 8).take 8 ++ ((s47'.drop 16).take 8 ++
          (s47'.drop 24).take 8)) := by rw [hsl 16 8]
    have h2 : s' 4 ++ s' 5 ++ s' 6 ++ s' 7 =
        (s47'.drop 0).take 8 ++ (s47'.drop 8).take 8 ++ (s47'.drop 16).take 8 ++
          (s47'.drop 24).take 8 := rfl
    rw [h2]; exact (h1.trans (by simp only [List.append_assoc])).symm
  have hPtr' : ptr + BitVec.ofNat 32 (4 * vs.length) =
      c2Sp + 128#32 + BitVec.ofNat 32 (4 * (popped ++ vs).length) := by
    dsimp only [ptr]; rw [BitVec.add_assoc, List.length_append, Nat.mul_add, BitVec.ofNat_add]
  have hRejoin : Slots8 c2Sp s' =
      WordsAt c2Sp (s 0 ++ s 1 ++ s 2 ++ s 3) ⋆ WordsAt (c2Sp + 128#32) popped ⋆
      WordsAt ptr vs ⋆
        WordsAt (ptr + BitVec.ofNat 32 (4 * vs.length)) (s47.drop (popped.length + vs.length)) := by
    have h03 : s' 0 ++ s' 1 ++ s' 2 ++ s' 3 = s 0 ++ s 1 ++ s 2 ++ s 3 := rfl
    rw [wordsAt_slots8_c2 c2Sp s' hs'L, h03, hS47'Eq]
    have hA1 :=
      wordsAt_append (c2Sp + 128#32) (popped ++ vs) (s47.drop (popped.length + vs.length))
      (by simp [hs47L]; omega)
    have hA2 := wordsAt_append (c2Sp + 128#32) popped vs (by omega)
    dsimp only [s47']; rw [hA1, hA2, ← hPtr']; dsimp only [ptr]; ac_rfl
  have hM' : C2P12Mem ks' s' z :=
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hs'L, hzL,
      by rw [hRejoin]; exact (congrFun (by ac_rfl) _).mp hdm'⟩
  have hpcEq : ks'.pc = pcAt 0#32 (if ((popped ++
    vs).length == 32) = true then 2 * 1179 else 2 * 1076) := by
    rw [hpc', List.length_append]
    by_cases h32 : popped.length + vs.length = 32
    · rw [beq_iff_eq.mpr (by omega), beq_iff_eq.mpr h32]; simp only [↓reduceIte]; decide
    · rw [beq_false_of_ne
        (by omega), beq_false_of_ne h32]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨c', sh', hE,
    ⟨by simp; omega, ks', s', hR, bioLocalSramDom_of_iff hloc₀ hdom', hpcEq, hsp',
      by rw [ha0', hPtr'], by rw [ha2', List.length_append]; congr 1; omega, hra', hM', hQ2,
      by rw [hS47'Eq]; dsimp only [s47']; exact List.take_left' rfl⟩,
    hf2', hfo', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 5 (`0x0936 .. 0x0942 → 0x0876`, Phase 2 L1 `Q23 = Q2 + Q3` + `ev1`):**
computes exact `Q23 = xyzzAddMont Q2 Q3`, waits & clears `ev1`, and enters `c2_pop19_n` to pop 16w
`(ZZ1, ZZZ1) ← x19`. -/
public theorem c2_wave5_xyzzAddWaitEv1 {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z q3 : List (BitVec 32)} {Q2 : XyzzPt}
    (hst : C2AtPopQ3 core₀ shared₀ z Q2 q3) (hq3L : q3.length = 32)
    (hf2 : (shared₀.fifos.get 2).entries = [])
    (hready : (2#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    let Q3 : XyzzPt := ⟨c2WordsVal (q3.take 8) % p256, c2WordsVal ((q3.drop 8).take 8) % p256,
      c2WordsVal ((q3.drop 16).take 8) % p256, c2WordsVal (q3.drop 24) % p256⟩
    let Q23 := xyzzAddMont Q2 Q3
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave5Trace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.fifoPush 2 uPriv, .fifoPop 2 uPriv, .evWait 2#32 shared₀.aggregatedEvents, .evClr 2#24]
          c2Wave5Trace) ∧
      C2AtPopZ1 core' shared' z Q23 [] ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~2#24 ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  intro Q3 Q23
  rcases hst with ⟨_, ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, _, _, _,
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm₀⟩, hQ2, hTake⟩
  rw [hq3L] at hpc₀ hTake
  simp only [beq_self_eq_true, ↓reduceIte] at hpc₀
  have hs47L : (s 4 ++ s 5 ++ s 6 ++ s 7).length = 32 := by simp [hsL 4, hsL 5, hsL 6, hsL 7]
  rw [List.take_of_length_le (by omega)] at hTake
  have hQ3Eq : (⟨KrakenKit.evalWords32 (s 4) % p256, KrakenKit.evalWords32 (s 5) % p256,
      KrakenKit.evalWords32 (s 6) % p256, KrakenKit.evalWords32 (s 7) % p256⟩ : XyzzPt) = Q3 := by
    have h4 : q3.take 8 = s 4 := by
      rw [← hTake, List.append_assoc, List.append_assoc,
      List.take_left' (hsL 4)]
    have h5 : (q3.drop 8).take 8 = s 5 := by
      rw [← hTake, List.append_assoc, List.append_assoc, List.drop_left' (hsL 4),
        List.take_left' (hsL 5)]
    have h6 : (q3.drop 16).take 8 = s 6 := by
      rw [← hTake, show s 4 ++ s 5 ++ s 6 ++ s 7 = (s 4 ++ s 5) ++ (s 6 ++
        s 7) by simp [List.append_assoc],
          List.drop_left' (by simp [hsL 4, hsL 5]), List.take_left' (hsL 6)]
    have h7 : q3.drop 24 = s 7 := by
      rw [← hTake, List.drop_left' (by simp [hsL 4, hsL 5, hsL 6])]
    dsimp only [Q3]; rw [h4, h5, h6, h7]; simp only [c2WordsVal_eq_evalWords32]
  have hQ2Eq : (⟨KrakenKit.evalWords32 (s 0) % p256, KrakenKit.evalWords32 (s 1) % p256,
      KrakenKit.evalWords32 (s 2) % p256, KrakenKit.evalWords32 (s 3) % p256⟩ : XyzzPt) = Q2 := by
    rcases hQ2 with ⟨h0, h1, h2, h3⟩
    simp only [c2WordsVal_eq_evalWords32] at h0 h1 h2 h3
    cases Q2; dsimp only at h0 h1 h2 h3; rw [h0, h1, h2, h3]
  obtain ⟨c', sh', ks', s', r0', r1', m0', m1', m2', uPriv,
      hE, hR, hpc', hs'L, hx, hy, hzz, hzzz, hsp', ha0', ha2', hra', hdm', hf2', hfo', hev', _,
        hdom', _⟩ :=
    c2Wave5_xyzzAddWaitEv1_io (r0Old := r0) (r1Old := r1) (m0 := m0) (m1 := m1) (m2 := m2) (s := s)
      (R := WordsAt 0x0eb0#32 pad3 ⋆ WordsAt (c2Sp + 256#32) z ⋆
        Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆ Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))
      hR₀ hloc₀ hpc₀ hsp₀ hsL ((congrFun (by ac_rfl) _).mp hdm₀) hf2 hready
  have hM' : C2P12Mem ks' s' z :=
    ⟨pad3, m0', m1', m2', r0', r1', w0, w1, j, top, hp3L, hs'L, hzL, (congrFun
      (by ac_rfl) _).mp hdm'⟩
  have hQ23 : slots8_qMatch s' Q23 := by
    dsimp only [slots8_qMatch, Q23]; simp only [c2WordsVal_eq_evalWords32]
    rw [← hQ2Eq, ← hQ3Eq]; exact ⟨hx, hy, hzz, hzzz⟩
  exact ⟨c', sh', uPriv, hE,
    ⟨by decide, ks', s', hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp',
      by rw [ha0']; decide, ha2', hra', hM', hQ23, rfl⟩,
    hf2', hfo', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 5b (`0x0876`, resumable `1 ≤ k ≤ 16 - popped.length`, depth-8 FIFO safe!):**
pops `k` words of `(ZZ1, ZZZ1) ← x19` (`FIFO3`) into `s 4..5`. Call 2× with `k = 8`. -/
public theorem c2_wave5b_popZ1Chunk {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z popped vs rest3 : List (BitVec 32)} {Q23 : XyzzPt}
    (hst : C2AtPopZ1 core₀ shared₀ z Q23 popped)
    (hne : vs ≠ []) (hle : popped.length + vs.length ≤ 16)
    (hf3 : (shared₀.fifos.get 3).entries = vs ++ rest3) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30),
        clks.length = (c2Pop19ChunkTrace (16 - popped.length) vs.length).length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 3))
          (c2Pop19ChunkTrace (16 - popped.length) vs.length)) ∧
      C2AtPopZ1 core' shared' z Q23 (popped ++ vs) ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨hpL, ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, ha0₀, ha2₀, hra₀,
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm₀⟩, hQ23, hTake⟩
  have hvsPos : 0 < vs.length := by cases vs with | nil => exact absurd rfl hne | cons _ _ => simp
  have hne16 : ((popped.length == 16) : Bool) = false := beq_false_of_ne (by omega)
  rw [hne16, ite_eq_right Bool.false_ne_true] at hpc₀
  let s45 := s 4 ++ s 5
  have hs45L : s45.length = 16 := by simp [s45, hsL 4, hsL 5]
  let ptr := c2Sp + 128#32 + BitVec.ofNat 32 (4 * popped.length)
  have hAl : Kraken.RISCV.isAligned .W32 ptr = true :=
    isAligned_w32_add (isAligned_w32_add c2Sp_aligned 128 (by decide)) (4 * popped.length)
      (by omega)
  have hSplit45 : Slots8 c2Sp s =
      WordsAt c2Sp (s 0 ++ s 1 ++ s 2 ++ s 3) ⋆ WordsAt (c2Sp + 128#32) popped ⋆
      WordsAt ptr ((s45.drop popped.length).take vs.length) ⋆
      WordsAt (ptr + BitVec.ofNat 32 (4 * vs.length)) (s45.drop (popped.length + vs.length)) ⋆
      WordsAt (c2Sp + 192#32) (s 6) ⋆ WordsAt (c2Sp + 224#32) (s 7) := by
    have h47 : WordsAt (c2Sp + 128#32) (s 4 ++ s 5 ++ s 6 ++ s 7) =
        WordsAt (c2Sp + 128#32) s45 ⋆ WordsAt (c2Sp + 192#32) (s 6) ⋆
          WordsAt (c2Sp + 224#32) (s 7) := by
      rw [wordsAt_append (c2Sp + 128#32) (s 4 ++ s 5 ++ s 6) (s 7)
        (by simp [hsL 4, hsL 5, hsL 6, hsL 7]),
          wordsAt_append (c2Sp + 128#32) s45 (s 6) (by simp [s45, hsL 4, hsL 5, hsL 6])]
      simp only [s45, List.length_append, hsL 4, hsL 5, hsL 6]
      rw [show c2Sp + 128#32 + BitVec.ofNat 32 (4 * (8 + 8)) = c2Sp + 192#32 by decide,
          show c2Sp + 128#32 + BitVec.ofNat 32 (4 * (8 + 8 + 8)) = c2Sp + 224#32 by decide]
    rw [wordsAt_slots8_c2 c2Sp s hsL, h47,
        wordsAt_split_c2 (c2Sp + 128#32) popped.length s45 (by omega) (by omega), hTake,
        wordsAt_split_c2 ptr vs.length (s45.drop popped.length) (by simp [hs45L]; omega)
          (by simp [hs45L]; omega),
        List.drop_drop]
    ac_rfl
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hra', hf3', hfo', hev', _, hdom',
    _⟩ :=
    c2Pop19Chunk_io (rem := 16 - popped.length) (ptr := ptr) (sp := c2Sp)
      (ra := BitVec.ofNat 32 (2 * 1186)) (olds := (s45.drop popped.length).take vs.length) (vs :=
        vs)
      (R := Core2Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ WordsAt c2Sp (s 0 ++ s 1 ++ s 2 ++ s 3) ⋆
        WordsAt (c2Sp + 128#32) popped ⋆
        WordsAt (ptr + BitVec.ofNat 32 (4 * vs.length)) (s45.drop (popped.length + vs.length)) ⋆
        WordsAt (c2Sp + 192#32) (s 6) ⋆ WordsAt (c2Sp + 224#32) (s 7) ⋆
        WordsAt (c2Sp + 256#32) z ⋆ Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆ Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))
      hR₀ hloc₀ hpc₀ hAl (by decide) hne (by simp [hs45L]; omega) (by omega) (by omega)
      ha0₀ ha2₀ hsp₀ hra₀ (by rw [hSplit45] at hdm₀; exact (congrFun (by ac_rfl) _).mp hdm₀) hf3
  let s45' := popped ++ vs ++ s45.drop (popped.length + vs.length)
  have hs45'L : s45'.length = 16 := by simp [s45', hs45L]; omega
  let s' : Fin 8 → List (BitVec 32) := fun i =>
    if i = 4 then s45'.take 8 else if i = 5 then s45'.drop 8 else s i
  have hs'L : ∀ i : Fin 8, (s' i).length = 8 := fun i => by
    dsimp only [s']; by_cases h4 : i = 4
    · simp [h4, hs45'L]
    · by_cases h5 : i = 5 <;> simp [h4, h5, hs45'L, hsL i]
  have hS45'Eq : s' 4 ++ s' 5 = s45' := List.take_append_drop 8 s45'
  have hPtr' : ptr + BitVec.ofNat 32 (4 * vs.length) =
      c2Sp + 128#32 + BitVec.ofNat 32 (4 * (popped ++ vs).length) := by
    dsimp only [ptr]; rw [BitVec.add_assoc, List.length_append, Nat.mul_add, BitVec.ofNat_add]
  have hRejoin : Slots8 c2Sp s' =
      WordsAt c2Sp (s 0 ++ s 1 ++ s 2 ++ s 3) ⋆ WordsAt (c2Sp + 128#32) popped ⋆
      WordsAt ptr vs ⋆
        WordsAt (ptr + BitVec.ofNat 32 (4 * vs.length)) (s45.drop (popped.length + vs.length)) ⋆
      WordsAt (c2Sp + 192#32) (s 6) ⋆ WordsAt (c2Sp + 224#32) (s 7) := by
    have h47' : WordsAt (c2Sp + 128#32) (s' 4 ++ s' 5 ++ s' 6 ++ s' 7) =
        WordsAt (c2Sp + 128#32) s45' ⋆ WordsAt (c2Sp + 192#32) (s 6) ⋆
          WordsAt (c2Sp + 224#32) (s 7) := by
      rw [wordsAt_append (c2Sp + 128#32) (s' 4 ++ s' 5 ++ s' 6) (s' 7)
        (by simp [hs'L 4, hs'L 5, hs'L 6, hs'L 7]),
          wordsAt_append (c2Sp + 128#32) (s' 4 ++ s' 5) (s' 6)
            (by simp [hs'L 4, hs'L 5, hs'L 6]), hS45'Eq]
      simp only [List.length_append, hs45'L, hsL 6, s', Fin.reduceEq, ↓reduceIte]
      rw [show c2Sp + 128#32 + BitVec.ofNat 32 (4 * 16) = c2Sp + 192#32 by decide,
          show c2Sp + 128#32 + BitVec.ofNat 32 (4 * (16 + 8)) = c2Sp + 224#32 by decide]
    have h03 : s' 0 ++ s' 1 ++ s' 2 ++ s' 3 = s 0 ++ s 1 ++ s 2 ++ s 3 := rfl
    rw [wordsAt_slots8_c2 c2Sp s' hs'L, h03, h47']
    have hA1 :=
      wordsAt_append (c2Sp + 128#32) (popped ++ vs) (s45.drop (popped.length + vs.length))
      (by simp [hs45L]; omega)
    have hA2 := wordsAt_append (c2Sp + 128#32) popped vs (by omega)
    dsimp only [s45']; rw [hA1, hA2, ← hPtr']; dsimp only [ptr]; ac_rfl
  have hM' : C2P12Mem ks' s' z :=
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hs'L, hzL,
      by rw [hRejoin]; exact (congrFun (by ac_rfl) _).mp hdm'⟩
  have hpcEq : ks'.pc = pcAt 0#32 (if ((popped ++
    vs).length == 16) = true then 2 * 1186 else 2 * 1083) := by
    rw [hpc', List.length_append]
    by_cases h16 : popped.length + vs.length = 16
    · rw [beq_iff_eq.mpr (by omega), beq_iff_eq.mpr h16]; simp only [↓reduceIte]; decide
    · rw [beq_false_of_ne
        (by omega), beq_false_of_ne h16]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨c', sh', hE,
    ⟨by simp; omega, ks', s', hR, bioLocalSramDom_of_iff hloc₀ hdom', hpcEq, hsp',
      by rw [ha0', hPtr'], by rw [ha2', List.length_append]; congr 1; omega, hra', hM', hQ23,
      by rw [hS45'Eq]; dsimp only [s45']; exact List.take_left' rfl⟩,
    hf3', hfo', hev', c2P12Mem_imem hR hM'⟩

/-- **Generic Resumable `c2_push16_n` Chunk (`1 ≤ k ≤ 16 - sent`, depth-8 FIFO safe!):**
handles ALL three 16-word E8 pushes (`ZZ2/ZZZ2`, `R^2/ZZ_final`, `dblX/dblZZ`) → `x16` (`FIFO0`). -/
public theorem c2_wave_push16Chunk {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z ws es0 : List (BitVec 32)} {baseOff retPc sent k s4M s5M s6M s7M : Nat} {Q23 : XyzzPt}
    (hst : C2AtPush16 core₀ shared₀ z baseOff retPc ws sent Q23 s4M s5M s6M s7M)
    (hk1 : 1 ≤ k) (hkle : sent + k ≤ 16)
    (hf0 : (shared₀.fifos.get 0).entries = es0) (hcap : es0.length + k ≤ 8) :
    let chunk := (ws.drop sent).take k
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (c2Push16ChunkTrace (16 - sent) k).length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (chunk.map (.fifoPush 0))
          (c2Push16ChunkTrace (16 - sent) k)) ∧
      C2AtPush16 core' shared' z baseOff retPc ws (sent + k) Q23 s4M s5M s6M s7M ∧
      (shared'.fifos.get 0).entries = es0 ++ chunk ∧
      (∀ f : FifoId, f ≠ 0 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  intro chunk
  rcases hst with ⟨hwsL, hsentLe, hBase, ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, ha0₀, ha2₀, hra₀,
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm₀⟩, hB0, hB64, hB192⟩
  have hne16 : ((sent == 16) : Bool) = false := beq_false_of_ne (by omega)
  rw [hne16, ite_eq_right Bool.false_ne_true] at hpc₀
  have hchL : chunk.length = k := by
    simp only [chunk, List.length_take, List.length_drop,
    hwsL]; omega
  let ptr := c2Sp + BitVec.ofNat 32 baseOff + BitVec.ofNat 32 (4 * sent)
  have hBaseAl : Kraken.RISCV.isAligned .W32 (c2Sp + BitVec.ofNat 32 baseOff) = true := by
    rcases hBase with rfl | rfl | rfl <;> decide
  have hAl : Kraken.RISCV.isAligned .W32 ptr = true := isAligned_w32_add hBaseAl (4 * sent)
    (by omega)
  have hFocusWs : ∃ Rw, ks₀.data.dmem =⋆ WordsAt (c2Sp + BitVec.ofNat 32 baseOff) ws ⋆ Rw := by
    let Rbase := Core2Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
      Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ WordsAt (c2Sp + 256#32) z ⋆
      Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆ Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32))
    rcases hBase with rfl | rfl | rfl
    · have h01 := (hB0 rfl).1
      have hW : WordsAt c2Sp (s 0 ++ s 1) = WordsAt c2Sp (s 0) ⋆ WordsAt (c2Sp + 32#32) (s 1) := by
        rw [wordsAt_append c2Sp (s 0) (s 1) (by simp [hsL 0, hsL 1]), hsL 0]
      refine ⟨WordsAt (c2Sp + 64#32) (s 2) ⋆ WordsAt (c2Sp + 96#32) (s 3) ⋆
        WordsAt (c2Sp + 128#32) (s 4) ⋆ WordsAt (c2Sp + 160#32) (s 5) ⋆
        WordsAt (c2Sp + 192#32) (s 6) ⋆ WordsAt (c2Sp + 224#32) (s 7) ⋆ Rbase, ?_⟩
      rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero, h01, hW]
      dsimp only [Rbase]; unfold Slots8 at hdm₀; exact (congrFun (by ac_rfl) _).mp hdm₀
    · have h23 := (hB64 rfl).1
      have hW : WordsAt (c2Sp + 64#32) (s 2 ++ s 3) = WordsAt (c2Sp + 64#32) (s 2) ⋆
        WordsAt (c2Sp + 96#32) (s 3) := by
        rw [wordsAt_append (c2Sp + 64#32) (s 2) (s 3) (by simp [hsL 2, hsL 3]), hsL 2,
            show c2Sp + 64#32 + BitVec.ofNat 32 (4 * 8) = c2Sp + 96#32 by decide]
      refine ⟨WordsAt c2Sp (s 0) ⋆ WordsAt (c2Sp + 32#32) (s 1) ⋆
        WordsAt (c2Sp + 128#32) (s 4) ⋆ WordsAt (c2Sp + 160#32) (s 5) ⋆
        WordsAt (c2Sp + 192#32) (s 6) ⋆ WordsAt (c2Sp + 224#32) (s 7) ⋆ Rbase, ?_⟩
      rw [show BitVec.ofNat 32 64 = 64#32 from rfl, h23, hW]
      dsimp only [Rbase]; unfold Slots8 at hdm₀; exact (congrFun (by ac_rfl) _).mp hdm₀
    · have h67 := (hB192 rfl).1
      have hW : WordsAt (c2Sp + 192#32) (s 6 ++ s 7) = WordsAt (c2Sp + 192#32) (s 6) ⋆
        WordsAt (c2Sp + 224#32) (s 7) := by
        rw [wordsAt_append (c2Sp + 192#32) (s 6) (s 7) (by simp [hsL 6, hsL 7]), hsL 6,
            show c2Sp + 192#32 + BitVec.ofNat 32 (4 * 8) = c2Sp + 224#32 by decide]
      refine ⟨WordsAt c2Sp (s 0) ⋆ WordsAt (c2Sp + 32#32) (s 1) ⋆
        WordsAt (c2Sp + 64#32) (s 2) ⋆ WordsAt (c2Sp + 96#32) (s 3) ⋆
        WordsAt (c2Sp + 128#32) (s 4) ⋆ WordsAt (c2Sp + 160#32) (s 5) ⋆ Rbase, ?_⟩
      rw [show BitVec.ofNat 32 192 = 192#32 from rfl, h67, hW]
      dsimp only [Rbase]; unfold Slots8 at hdm₀; exact (congrFun (by ac_rfl) _).mp hdm₀
  rcases hFocusWs with ⟨Rw, hdmW⟩
  have hSplitWs : WordsAt (c2Sp + BitVec.ofNat 32 baseOff) ws =
      WordsAt (c2Sp + BitVec.ofNat 32 baseOff) (ws.take sent) ⋆ WordsAt ptr chunk ⋆
      WordsAt (ptr + BitVec.ofNat 32 (4 * k)) (ws.drop (sent + k)) := by
    rw [wordsAt_split_c2 (c2Sp + BitVec.ofNat 32 baseOff) sent ws (by omega) (by omega),
        wordsAt_split_c2 ptr k (ws.drop sent) (by simp [hwsL]; omega) (by simp [hwsL]; omega),
        List.drop_drop]
    ac_rfl
  have hraEv : (BitVec.ofNat 32 (2 * retPc)).getLsbD 0 = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero, decide_eq_false_iff_not]
    have h2 : 2 * retPc % 2 ^ 32 % 2 = 0 := by omega
    omega
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hra', hf0', hfo', hev', _, _⟩ :=
    c2Push16Chunk_io (rem := 16 - sent) (ptr := ptr) (sp := c2Sp) (ra :=
      BitVec.ofNat 32 (2 * retPc))
      (ws := chunk) (es0 := es0)
      (R := WordsAt (c2Sp + BitVec.ofNat 32 baseOff) (ws.take sent) ⋆
        WordsAt (ptr + BitVec.ofNat 32 (4 * k)) (ws.drop (sent + k)) ⋆ Rw)
      hR₀ hloc₀ hpc₀ hAl hraEv (by intro h; rw [h] at hchL; simp at hchL; omega)
      (by omega) (by omega) (by omega) ha0₀ ha2₀ hsp₀ hra₀
      (by rw [hSplitWs] at hdmW; exact (congrFun (by ac_rfl) _).mp hdmW) hf0
  have hloc' : KrakenKit.BioLocalSramDom ks'.data.dmem := bioLocalSramDom_of_iff hloc₀
    (by intro a; rw [hdm'])
  have hM' : C2P12Mem ks' s z :=
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, by rw [hdm']; exact hdm₀⟩
  have hpcEq : ks'.pc = pcAt 0#32 (if (sent + k == 16) = true then 2 * retPc else 2 * 1069) := by
    rw [hpc', hchL]
    by_cases h16 : sent + k = 16
    · rw [beq_iff_eq.mpr (by omega), beq_iff_eq.mpr h16]; simp [pcAt]
    · rw [beq_false_of_ne
        (by omega), beq_false_of_ne h16]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hPtr' : ptr + BitVec.ofNat 32 (4 * chunk.length) =
      c2Sp + BitVec.ofNat 32 baseOff + BitVec.ofNat 32 (4 * (sent + k)) := by
    dsimp only [ptr]; rw [hchL, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  exact ⟨c', sh', by rw [hchL] at hE; exact hE,
    ⟨hwsL, hkle, hBase, ks', s, hR, hloc', hpcEq, hsp', by rw [ha0', hPtr'],
      by rw [ha2', hchL]; congr 1; omega, hra', hM', hB0, hB64, hB192⟩,
    hf0', hfo', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 6 (`0x0944 .. 0x0948 → 0x085a`):** transitions from completed `PopZ1(16w)` into
`C2AtPush16` for streaming `(ZZ2, ZZZ2) → x16` (returns to `h=1189`). -/
public theorem c2_wave6_setupPushZ2 {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z z1Words : List (BitVec 32)} {Q23 : XyzzPt}
    (hst : C2AtPopZ1 core₀ shared₀ z Q23 z1Words) (hz1L : z1Words.length = 16) :
    let zz1M := c2WordsVal (z1Words.take 8) % p256
    let zzz1M := c2WordsVal (z1Words.drop 8) % p256
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (z2Words : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = c2Wave6Trace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] c2Wave6Trace) ∧
      z2Words.length = 16 ∧
      c2WordsVal (z2Words.take 8) % p256 = Q23.ZZ ∧
      c2WordsVal (z2Words.drop 8) % p256 = Q23.ZZZ ∧
      (∃ s6M s7M, C2AtPush16 core' shared' z 64 1189 z2Words 0 Q23 zz1M zzz1M s6M s7M) ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  intro zz1M zzz1M
  rcases hst with ⟨_, ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, _, _, _, hM₀, hQ23, hTake⟩
  rw [hz1L] at hpc₀ hTake; simp only [beq_self_eq_true, ↓reduceIte] at hpc₀
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', ha0', ha2', hra', hf', hev', _, _⟩ :=
    c2Wave6_setupPush16_io hR₀ hloc₀ hpc₀ hsp₀
  have hloc' : KrakenKit.BioLocalSramDom ks'.data.dmem := bioLocalSramDom_of_iff hloc₀
    (by intro a; rw [hdm'])
  have hM' : C2P12Mem ks' s z := by
    rcases hM₀ with ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, rest⟩
    exact ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, by rw [hdm']; exact rest⟩
  rcases hM₀ with ⟨_, _, _, _, _, _, _, _, _, _, _, hsL, _, _⟩
  rw [List.take_of_length_le (by simp [hsL 4, hsL 5])] at hTake
  have h4Eq : c2WordsVal (s 4) % p256 = zz1M := by
    dsimp only [zz1M]; rw [← hTake, List.take_left' (hsL 4)]
  have h5Eq : c2WordsVal (s 5) % p256 = zzz1M := by
    dsimp only [zzz1M]; rw [← hTake, List.drop_left' (hsL 4)]
  refine ⟨c', sh', s 2 ++ s 3, hE, by simp [hsL 2, hsL 3],
    by rw [List.take_left' (hsL 2)]; exact hQ23.2.2.1,
    by rw [List.drop_left' (hsL 2)]; exact hQ23.2.2.2,
    ⟨c2WordsVal (s 6) % p256, c2WordsVal (s 7) % p256,
      by simp [hsL 2, hsL 3], by decide, Or.inr (Or.inl rfl), ks', s, hR, hloc', hpc', hsp',
      by rw [ha0']; decide, ha2', hra', hM', fun h => absurd h (by decide),
      fun _ => ⟨rfl, hQ23, h4Eq, h5Eq, rfl, rfl⟩, fun h => absurd h (by decide)⟩,
    hf', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 7a (`0x094a .. 0x0952`):** computes `U2 = montMul Q23.X ZZ1` into `s 6`. -/
public theorem c2_wave7a_e8MulU2 {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z z2Words : List (BitVec 32)} {Q23 : XyzzPt} {zz1M zzz1M s6M s7M : Nat}
    (hst : C2AtPush16 core₀ shared₀ z 64 1189 z2Words 16 Q23 zz1M zzz1M s6M s7M)
    (hf2 : (shared₀.fifos.get 2).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave7aTrace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.fifoPush 2 uPriv, .fifoPop 2 uPriv] c2Wave7aTrace) ∧
      C2AtE8 core' shared' 1193 z Q23 zz1M zzz1M (montMul Q23.X zz1M) s7M ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨_, _, _, ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, _, _, _,
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm₀⟩, _, hB64, _⟩
  simp only [beq_self_eq_true, ↓reduceIte] at hpc₀
  rcases hB64 rfl with ⟨_, hQ23, h4M, h5M, _, h7M⟩
  obtain ⟨c', sh', ks', u2, uPriv, hE, hR, hpc', hu2L, hu2Mod, hdm', hsp', hf2', hfo', hev', _,
    hdom', _⟩ :=
    c2Wave7a_e8MulU2_io (m2 := m2) (r0 := r0) (r1 := r1) (s := s)
      (R := Core2Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        WordsAt (c2Sp + 256#32) z ⋆ Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆ Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))
      hR₀ hloc₀ hpc₀ hsp₀ hsL ((congrFun (by ac_rfl) _).mp hdm₀) hf2
  let s' : Fin 8 → List (BitVec 32) := fun i => if i = 6 then u2 else s i
  have hs'L : ∀ i : Fin 8, (s' i).length = 8 := fun i => by
    dsimp only [s']; by_cases h : i = 6 <;> simp [h, hu2L, hsL i]
  have hM' : C2P12Mem ks' s' z :=
    ⟨pad3, m0, m1, BitVec.ofNat 32 (2 * 1193), c2Sp + 192#32, 0#32, w0, w1, j, top, hp3L, hs'L, hzL,
      (congrFun (by ac_rfl) _).mp hdm'⟩
  have hU2 : c2WordsVal u2 % p256 = montMul Q23.X zz1M := by
    rw [c2WordsVal_eq_evalWords32, hu2Mod, ← hQ23.1, ← h4M]
    simp only [c2WordsVal_eq_evalWords32]
    change (KrakenKit.evalWords32 (s 0) * KrakenKit.evalWords32 (s 4) * p256RInv) % p256 =
      ((KrakenKit.evalWords32 (s 0) % p256) * (KrakenKit.evalWords32 (s 4) % p256) *
        p256RInv) % p256
    simp only [Nat.mul_mod, Nat.mod_mod]
  exact ⟨c', sh', uPriv, hE,
    ⟨ks', s', hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hM', hQ23, h4M, h5M, hU2, h7M⟩,
    hf2', hfo', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 7b (`0x0952 .. 0x0960`):** waits & clears `ev1`, pushes 8w `U2 → FIFO0` (`x16`), and
computes `S2 = montMul Q23.Y ZZZ1` into `s 6`. -/
public theorem c2_wave7b_e8WaitPushU2MulS2 {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z es0 : List (BitVec 32)} {Q23 : XyzzPt} {zz1M zzz1M u2M s7M : Nat}
    (hst : C2AtE8 core₀ shared₀ 1193 z Q23 zz1M zzz1M u2M s7M)
    (hready : (2#32 &&& shared₀.aggregatedEvents) ≠ 0#32)
    (hf0 : (shared₀.fifos.get 0).entries = es0) (hcap0 : es0.length = 0)
    (hf2 : (shared₀.fifos.get 2).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (u2Ws : List (BitVec 32))
      (uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave7bTrace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          ([.evWait 2#32 shared₀.aggregatedEvents, .evClr 2#24] ++
            u2Ws.map (.fifoPush 0) ++ [.fifoPush 2 uPriv, .fifoPop 2 uPriv]) c2Wave7bTrace) ∧
      u2Ws.length = 8 ∧ c2WordsVal u2Ws % p256 = u2M ∧
      C2AtE8 core' shared' 1200 z Q23 zz1M zzz1M (montMul Q23.Y zzz1M) s7M ∧
      (shared'.fifos.get 0).entries = u2Ws ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 0 → f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~2#24 ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨ks₀, s, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm₀⟩, hQ23, h4M, h5M, h6M, h7M⟩
  obtain ⟨c', sh', ks', s2, uPriv, hE, hR, hpc', hs2L, hs2Mod, hdm', hsp', hf0', hf2', hfo', hev',
    _, hdom', _⟩ :=
    c2Wave7b_e8WaitPushU2MulS2_io (m2 := m2) (r0 := r0) (r1 := r1) (s := s) (es0 := es0)
      (R := Core2Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        WordsAt (c2Sp + 256#32) z ⋆ Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆ Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))
      hR₀ hloc₀ hpc₀ hsp₀ hsL ((congrFun (by ac_rfl) _).mp hdm₀) hready hf0 hcap0 hf2
  let s' : Fin 8 → List (BitVec 32) := fun i => if i = 6 then s2 else s i
  have hs'L : ∀ i : Fin 8, (s' i).length = 8 := fun i => by
    dsimp only [s']; by_cases h : i = 6 <;> simp [h, hs2L, hsL i]
  have hM' : C2P12Mem ks' s' z :=
    ⟨pad3, m0, m1, BitVec.ofNat 32 (2 * 1200), c2Sp + 192#32, 0#32, w0, w1, j, top, hp3L, hs'L, hzL,
      (congrFun (by ac_rfl) _).mp hdm'⟩
  have hS2 : c2WordsVal s2 % p256 = montMul Q23.Y zzz1M := by
    rw [c2WordsVal_eq_evalWords32, hs2Mod, ← hQ23.2.1, ← h5M]
    simp only [c2WordsVal_eq_evalWords32]
    change (KrakenKit.evalWords32 (s 1) * KrakenKit.evalWords32 (s 5) * p256RInv) % p256 =
      ((KrakenKit.evalWords32 (s 1) % p256) * (KrakenKit.evalWords32 (s 5) % p256) *
        p256RInv) % p256
    simp only [Nat.mul_mod, Nat.mod_mod]
  exact ⟨c', sh', s 6, uPriv, hE, hsL 6, h6M,
    ⟨ks', s', hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hM', hQ23, h4M, h5M, hS2, h7M⟩,
    hf0', hf2', hfo', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 8 (`0x0960 .. 0x096a`):** pops 8w `S1 ← x19` (`FIFO3`) and runs `bc_e8_c2_r` computing
`ZZ1 * ZZ2` (`s 4`) and `R^2 = (S2 - S1)^2` (`s 6`) while preserving `Q23` in `s 0..3`. -/
public theorem c2_wave8_e8PopS1BcR {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z s1Ws rest3 : List (BitVec 32)} {Q23 : XyzzPt} {zz1M zzz1M s2M s7M : Nat}
    (hst : C2AtE8 core₀ shared₀ 1200 z Q23 zz1M zzz1M s2M s7M)
    (hs1L : s1Ws.length = 8)
    (hf2 : (shared₀.fifos.get 2).entries = [])
    (hf3 : (shared₀.fifos.get 3).entries = s1Ws ++ rest3) :
    let zz12M := montMul zz1M Q23.ZZ
    let r2M := montSqr (fpSub s2M (c2WordsVal s1Ws % p256))
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave8Trace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          (s1Ws.map (.fifoPop 3) ++ [.fifoPush 2 uPriv, .fifoPop 2 uPriv]) c2Wave8Trace) ∧
      (∃ s5' s7', C2AtE8 core' shared' 1205 z Q23 zz12M s5' r2M s7') ∧
      (shared'.fifos.get 2).entries = [] ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 2 → f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  intro zz12M r2M
  rcases hst with ⟨ks₀, s, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm₀⟩, hQ23, h4M, _, h6M, _⟩
  obtain ⟨c', sh', ks', s', r0', r1', m0', m1', m2', uPriv,
      hE, hR, hpc', hs'L, h0, h1, h2, h3, h4, h6, hsp', hdm', hf2', hf3', hfo', hev', _, hdom',
        _⟩ :=
    c2Wave8_e8PopS1BcR_io (m0 := m0) (m1 := m1) (m2 := m2) (r0 := r0) (r1 := r1) (s := s)
      (s1Ws := s1Ws) (rest3 := rest3)
      (R := WordsAt 0x0eb0#32 pad3 ⋆ WordsAt (c2Sp + 256#32) z ⋆
        Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆ Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))
      hR₀ hloc₀ hpc₀ hsp₀ hsL hs1L ((congrFun (by ac_rfl) _).mp hdm₀) hf2 hf3
  have hM' : C2P12Mem ks' s' z :=
    ⟨pad3, m0', m1', m2', r0', r1', w0, w1, j, top, hp3L, hs'L, hzL, (congrFun
      (by ac_rfl) _).mp hdm'⟩
  have hQ23' : slots8_qMatch s' Q23 := by
    rcases hQ23 with ⟨hq0, hq1, hq2, hq3⟩
    simp only [c2WordsVal_eq_evalWords32] at hq0 hq1 hq2 hq3
    simp only [slots8_qMatch, c2WordsVal_eq_evalWords32]
    exact ⟨h0.trans hq0, h1.trans hq1, h2.trans hq2, h3.trans hq3⟩
  have h4' : c2WordsVal (s' 4) % p256 = zz12M := by
    rw [c2WordsVal_eq_evalWords32, h4]; dsimp only [zz12M]; rw [← h4M, ← hQ23.2.2.1]
    simp only [c2WordsVal_eq_evalWords32]
    change (KrakenKit.evalWords32 (s 4) * KrakenKit.evalWords32 (s 2) * p256RInv) % p256 =
      ((KrakenKit.evalWords32 (s 4) % p256) * (KrakenKit.evalWords32 (s 2) % p256) *
        p256RInv) % p256
    simp only [Nat.mul_mod, Nat.mod_mod]
  have h6' : c2WordsVal (s' 6) % p256 = r2M := by
    rw [c2WordsVal_eq_evalWords32, h6]; dsimp only [r2M]; rw [← h6M]
    simp only [c2WordsVal_eq_evalWords32]
    have hsub : fpSub (KrakenKit.evalWords32 (s 6)) (KrakenKit.evalWords32 s1Ws) =
        fpSub (KrakenKit.evalWords32 (s 6) % p256) (KrakenKit.evalWords32 s1Ws % p256) := by
      unfold fpSub; rw [Nat.mod_mod, Nat.mod_mod]
    rw [hsub]
  exact ⟨c', sh', uPriv, hE,
    ⟨c2WordsVal (s' 5) % p256, c2WordsVal (s' 7) % p256,
      ks', s', hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hM', hQ23', h4', rfl, h6', rfl⟩,
    hf2', hf3', hfo', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 9a (`0x096a .. 0x0976`):** pops 8w `H^2 ← x19` (`FIFO3`) and computes
`ZZ_final = montMul (ZZ1 * ZZ2) H^2` into `s 7`. -/
public theorem c2_wave9a_e8PopH2MulZZ {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z h2Ws rest3 : List (BitVec 32)} {Q23 : XyzzPt} {zz12M s5M r2M s7M : Nat}
    (hst : C2AtE8 core₀ shared₀ 1205 z Q23 zz12M s5M r2M s7M)
    (hh2L : h2Ws.length = 8)
    (hf2 : (shared₀.fifos.get 2).entries = [])
    (hf3 : (shared₀.fifos.get 3).entries = h2Ws ++ rest3) :
    let zzFinM := montMul zz12M (c2WordsVal h2Ws % p256)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave9aTrace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          (h2Ws.map (.fifoPop 3) ++ [.fifoPush 2 uPriv, .fifoPop 2 uPriv]) c2Wave9aTrace) ∧
      C2AtE8 core' shared' 1211 z Q23 zz12M s5M r2M zzFinM ∧
      (shared'.fifos.get 2).entries = [] ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 2 → f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  intro zzFinM
  rcases hst with ⟨ks₀, s, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm₀⟩, hQ23, h4M, h5M, h6M, _⟩
  obtain ⟨c', sh', ks', zzFin, uPriv, hE, hR, hpc', hzzL, hzzMod, hdm', hsp', hf2', hf3', hfo',
    hev', _, hdom', _⟩ :=
    c2Wave9a_e8PopH2MulZZ_io (m2 := m2) (r0 := r0) (r1 := r1) (s := s) (h2Ws := h2Ws) (rest3 :=
      rest3)
      (R := Core2Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        WordsAt (c2Sp + 256#32) z ⋆ Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆ Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))
      hR₀ hloc₀ hpc₀ hsp₀ hsL hh2L ((congrFun (by ac_rfl) _).mp hdm₀) hf2 hf3
  let s' : Fin 8 → List (BitVec 32) := fun i => if i = 7 then zzFin else s i
  have hs'L : ∀ i : Fin 8, (s' i).length = 8 := fun i => by
    dsimp only [s']; by_cases h : i = 7 <;> simp [h, hzzL, hsL i]
  have hM' : C2P12Mem ks' s' z :=
    ⟨pad3, m0, m1, BitVec.ofNat 32 (2 * 1211), c2Sp + 224#32, 0#32, w0, w1, j, top, hp3L, hs'L, hzL,
      (congrFun (by ac_rfl) _).mp hdm'⟩
  have h7' : c2WordsVal zzFin % p256 = zzFinM := by
    rw [c2WordsVal_eq_evalWords32, hzzMod]; dsimp only [zzFinM]; rw [← h4M]
    simp only [c2WordsVal_eq_evalWords32]
    change (KrakenKit.evalWords32 (s 4) * KrakenKit.evalWords32 h2Ws * p256RInv) % p256 =
      ((KrakenKit.evalWords32 (s 4) % p256) * (KrakenKit.evalWords32 h2Ws % p256) * p256RInv) % p256
    simp only [Nat.mul_mod, Nat.mod_mod]
  exact ⟨c', sh', uPriv, hE,
    ⟨ks', s', hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hM', hQ23, h4M, h5M, h6M, h7'⟩,
    hf2', hf3', hfo', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 9b (`0x0976 .. 0x097c → 0x085a`):** waits & clears `ev1`, enters `C2AtPush16` for
streaming 16w `(R^2, ZZ_final) → x16` (returns to `h=1215`). -/
public theorem c2_wave9b_e8WaitSetupPushR2ZZ {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z : List (BitVec 32)} {Q23 : XyzzPt} {zz12M s5M r2M zzFinM : Nat}
    (hst : C2AtE8 core₀ shared₀ 1211 z Q23 zz12M s5M r2M zzFinM)
    (hready : (2#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (r2zzWords : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = c2Wave9bTrace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 2#32 shared₀.aggregatedEvents, .evClr 2#24] c2Wave9bTrace) ∧
      r2zzWords.length = 16 ∧
      c2WordsVal (r2zzWords.take 8) % p256 = r2M ∧
      c2WordsVal (r2zzWords.drop 8) % p256 = zzFinM ∧
      C2AtPush16 core' shared' z 192 1215 r2zzWords 0 Q23 zz12M s5M r2M zzFinM ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~2#24 ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, hM₀, hQ23, h4M, h5M, h6M, h7M⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', ha0', ha2', hra', hf', hev', _, _⟩ :=
    c2Wave9b_e8WaitEv1SetupPush16_io hR₀ hloc₀ hpc₀ hsp₀ hready
  have hloc' : KrakenKit.BioLocalSramDom ks'.data.dmem := bioLocalSramDom_of_iff hloc₀
    (by intro a; rw [hdm'])
  have hM' : C2P12Mem ks' s z := by
    rcases hM₀ with ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, rest⟩
    exact ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, by rw [hdm']; exact rest⟩
  rcases hM₀ with ⟨_, _, _, _, _, _, _, _, _, _, _, hsL, _, _⟩
  exact ⟨c', sh', s 6 ++ s 7, hE, by simp [hsL 6, hsL 7],
    by rw [List.take_left' (hsL 6)]; exact h6M, by rw [List.drop_left' (hsL 6)]; exact h7M,
    ⟨by simp [hsL 6, hsL 7], by decide, Or.inr (Or.inr rfl), ks', s, hR, hloc', hpc', hsp',
      by rw [ha0']; decide, ha2', hra', hM', fun h => absurd h (by decide), fun h =>
          absurd h (by decide),
      fun _ => ⟨rfl, hQ23, h4M, h5M, h6M, h7M⟩⟩,
    hf', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 10 (`0x097e .. 0x098e → 0x085a`):** runs `bc_dbl_xzz(Q23)`, sets `ev5`, and enters
`C2AtPush16` for streaming 16w `(dblX, dblZZ) → x16` (returns to Phase 3 at `h=1224`). -/
public theorem c2_wave10_dblXzzEv5SetupPush {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z r2zzWords : List (BitVec 32)} {Q23 : XyzzPt} {zz12M s5M r2M zzFinM : Nat}
    (hst : C2AtPush16 core₀ shared₀ z 192 1215 r2zzWords 16 Q23 zz12M s5M r2M zzFinM)
    (hf2 : (shared₀.fifos.get 2).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (dblWords : List (BitVec 32))
      (uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave10Trace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.fifoPush 2 uPriv, .fifoPop 2 uPriv, .evSet ((32#32).extractLsb' 0 24)] c2Wave10Trace) ∧
      dblWords.length = 16 ∧
      c2WordsVal (dblWords.take 8) % p256 = (xyzzDblMont Q23).X ∧
      c2WordsVal (dblWords.drop 8) % p256 = (xyzzDblMont Q23).ZZ ∧
      (∃ a b c d, C2AtPush16 core' shared' z 0 1224 dblWords 0 Q23 a b c d) ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ||| ((32#32).extractLsb' 0 24) ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨_, _, _, ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, _, _, _,
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm₀⟩, _, _, hB192⟩
  simp only [beq_self_eq_true, ↓reduceIte] at hpc₀
  have hQ23 := (hB192 rfl).2.1
  have hQ23Eq : (⟨KrakenKit.evalWords32 (s 0) % p256, KrakenKit.evalWords32 (s 1) % p256,
      KrakenKit.evalWords32 (s 2) % p256, KrakenKit.evalWords32 (s 3) % p256⟩ : XyzzPt) = Q23 := by
    rcases hQ23 with ⟨h0, h1, h2, h3⟩
    simp only [c2WordsVal_eq_evalWords32] at h0 h1 h2 h3
    cases Q23; dsimp only at h0 h1 h2 h3; rw [h0, h1, h2, h3]
  obtain ⟨c', sh', ks', s', r0', r1', m0', m1', m2', uPriv,
      hE, hR, hpc', hs'L, hX, hZZ, hsp', ha0', ha2', hra', hdm', hf2', hfo', hev', _, hdom', _⟩ :=
    c2Wave10_dblXzzEv5SetupPush16_io (m0 := m0) (m1 := m1) (m2 := m2) (r0 := r0) (r1 := r1) (s := s)
      (R := WordsAt 0x0eb0#32 pad3 ⋆ WordsAt (c2Sp + 256#32) z ⋆
        Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆ Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))
      hR₀ hloc₀ hpc₀ hsp₀ hsL ((congrFun (by ac_rfl) _).mp hdm₀) hf2
  rw [hQ23Eq] at hX hZZ
  have hM' : C2P12Mem ks' s' z :=
    ⟨pad3, m0', m1', m2', r0', r1', w0, w1, j, top, hp3L, hs'L, hzL, (congrFun
      (by ac_rfl) _).mp hdm'⟩
  have hX' : c2WordsVal (s' 0) % p256 = (xyzzDblMont Q23).X := by
    rw [c2WordsVal_eq_evalWords32]
    exact hX
  have hZZ' : c2WordsVal (s' 1) % p256 = (xyzzDblMont Q23).ZZ := by
    rw [c2WordsVal_eq_evalWords32]
    exact hZZ
  exact ⟨c', sh', s' 0 ++ s' 1, uPriv, hE, by simp [hs'L 0, hs'L 1],
    by rw [List.take_left' (hs'L 0)]; exact hX', by rw [List.drop_left' (hs'L 0)]; exact hZZ',
    ⟨0, 0, 0, 0, by simp [hs'L 0, hs'L 1], by decide, Or.inl rfl, ks', s', hR,
      bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', by rw [ha0']; decide, ha2', hra', hM',
      fun _ => ⟨rfl, hX', hZZ'⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
    hf2', hfo', hev', c2P12Mem_imem hR hM'⟩

/-- **Wave 11a (`0x0990 .. 0x0996`, Phase 3 entry):** shrinks `sp += 32` to `c2Sp3 = 0x0ef0` and
pops 8w `k_inv ← x18` (`FIFO2`). -/
public theorem c2_wave11a_p3PopKinv {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {z dblWords kInv rest2 : List (BitVec 32)} {Q23 : XyzzPt} {a b c d : Nat}
    (hst : C2AtPush16 core₀ shared₀ z 0 1224 dblWords 16 Q23 a b c d)
    (hkL : kInv.length = 8) (hf2 : (shared₀.fifos.get 2).entries = kInv ++ rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (dk0 zk0 d0 : List (BitVec 32))
      (sign0 : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave11aTrace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (kInv.map (.fifoPop 2)) c2Wave11aTrace) ∧
      C2AtPhase3 core' shared' 1227 kInv dk0 zk0 d0 z sign0 ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨_, _, _, ks₀, s, hR₀, hloc₀, hpc₀, hsp₀, _, _, _,
    ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, hp3L, hsL, hzL, hdm₀⟩, _, _, _⟩
  simp only [beq_self_eq_true, ↓reduceIte] at hpc₀
  obtain ⟨stk12, sign0, s7Rest, hstkL, hs7L, hRep⟩ := c2_slots8_to_phase3 m1 m2 r0 r1 s z hsL
  have hdmP3 : ks₀.data.dmem =⋆ WordsAt c2Sp3 (s 1) ⋆
      (Core2Rodata ⋆ WordsAt (c2Sp3 - 48#32) stk12 ⋆
        WordsAt (c2Sp3 + 32#32) (s 2) ⋆ WordsAt (c2Sp3 + 64#32) (s 3) ⋆
        WordsAt (c2Sp3 + 96#32) (s 4) ⋆ WordsAt (c2Sp3 + 128#32) (s 5) ⋆
        WordsAt (c2Sp3 + 160#32) (s 6) ⋆ Eq ((UInt32.ofBitVec sign0).At (c2Sp3 + 192#32)) ⋆
        WordsAt (c2Sp3 + 196#32) s7Rest ⋆ WordsAt (c2Sp3 + 224#32) z ⋆
        (WordsAt 0x0eb0#32 pad3 ⋆ Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆
         Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
           Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
         Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
           Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))) := by
    have h0 : ks₀.data.dmem =⋆
        (Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆
         Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆
         Slots8 c2Sp s ⋆ WordsAt (c2Sp + 256#32) z) ⋆
        (Core2Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆ Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆
         Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
           Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
         Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
           Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32))) :=
      (congrFun (by ac_rfl) _).mp hdm₀
    rw [hRep] at h0; exact (congrFun (by ac_rfl) _).mp h0
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', hf2', hfo', hev', _, hdom', _⟩ :=
    c2Wave11a_p3PopKinv_io (oldK := s 1) (kInv := kInv) (rest2 := rest2)
      hR₀ hloc₀ hpc₀ hsp₀ (hsL 1) hkL hdmP3 hf2
  have hM' : C2P3Mem ks' kInv (s 2) (s 3) (s 4) (s 5) (s 6) z sign0 :=
    ⟨stk12, s7Rest,
      WordsAt 0x0eb0#32 pad3 ⋆ Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆ Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)),
      hstkL, hs7L, hkL, hsL 2, hsL 3, hsL 4, hsL 5, hsL 6, hzL,
      (congrFun (by ac_rfl) _).mp hdm'⟩
  exact ⟨c', sh', s 2, s 3, s 6, sign0, hE,
    ⟨ks', s 4, s 5, hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hM'⟩,
    hf2', hfo', hev', c2P3Mem_imem hR hM'⟩

/-- **Wave 11b (`0x0996 .. 0x0998`):** pops 1w `sign ← x18` (`FIFO2`) into `192(sp')`. -/
public theorem c2_wave11b_p3PopSign {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {kInv dk0 zk0 d0 z rest2 : List (BitVec 32)} {sign0 signVal : BitVec 32}
    (hst : C2AtPhase3 core₀ shared₀ 1227 kInv dk0 zk0 d0 z sign0)
    (hf2 : (shared₀.fifos.get 2).entries = signVal :: rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c2Wave11bTrace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [.fifoPop 2 signVal] c2Wave11bTrace) ∧
      C2AtPhase3 core' shared' 1228 kInv dk0 zk0 d0 z signVal ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨ks₀, xBuf, sBuf, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨stk12, s7Rest, Rrest, hstkL, hs7L, hkL, hdkL, hzkL, hxL, hsL, hdL, hzL, hdm₀⟩⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', hf2', hfo', hev', _, hdom', _⟩ :=
    c2Wave11b_p3PopSign_io (signOld := sign0) (signVal := signVal) (rest2 := rest2)
      (R := Core2Rodata ⋆ WordsAt (c2Sp3 - 48#32) stk12 ⋆ WordsAt c2Sp3 kInv ⋆
        WordsAt (c2Sp3 + 32#32) dk0 ⋆ WordsAt (c2Sp3 + 64#32) zk0 ⋆ WordsAt (c2Sp3 + 96#32) xBuf ⋆
        WordsAt (c2Sp3 + 128#32) sBuf ⋆ WordsAt (c2Sp3 + 160#32) d0 ⋆
        WordsAt (c2Sp3 + 196#32) s7Rest ⋆ WordsAt (c2Sp3 + 224#32) z ⋆ Rrest)
      hR₀ hloc₀ hpc₀ hsp₀ ((congrFun (by ac_rfl) _).mp hdm₀) hf2
  have hM' : C2P3Mem ks' kInv dk0 zk0 xBuf sBuf d0 z signVal :=
    ⟨stk12, s7Rest, Rrest, hstkL, hs7L, hkL, hdkL, hzkL, hxL, hsL, hdL, hzL,
      (congrFun (by ac_rfl) _).mp hdm'⟩
  exact ⟨c', sh', hE, ⟨ks', xBuf, sBuf, hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hM'⟩,
    hf2', hfo', hev', c2P3Mem_imem hR hM'⟩

/-- **Wave 11c (`0x0998 .. 0x099c`):** pops 8w `R2_n ← x18` (`FIFO2`) into `64(sp')`. -/
public theorem c2_wave11c_p3PopR2n {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {kInv dk0 zk0 d0 z r2n rest2 : List (BitVec 32)} {signVal : BitVec 32}
    (hst : C2AtPhase3 core₀ shared₀ 1228 kInv dk0 zk0 d0 z signVal)
    (hr2L : r2n.length = 8) (hf2 : (shared₀.fifos.get 2).entries = r2n ++ rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c2Wave11cTrace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (r2n.map (.fifoPop 2)) c2Wave11cTrace) ∧
      C2AtPhase3 core' shared' 1230 kInv dk0 r2n d0 z signVal ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨ks₀, xBuf, sBuf, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨stk12, s7Rest, Rrest, hstkL, hs7L, hkL, hdkL, hzkL, hxL, hsL, hdL, hzL, hdm₀⟩⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', hf2', hfo', hev', _, hdom', _⟩ :=
    c2Wave11c_p3PopR2n_io (oldR2 := zk0) (r2n := r2n) (rest2 := rest2)
      (R := Core2Rodata ⋆ WordsAt (c2Sp3 - 48#32) stk12 ⋆ WordsAt c2Sp3 kInv ⋆
        WordsAt (c2Sp3 + 32#32) dk0 ⋆ WordsAt (c2Sp3 + 96#32) xBuf ⋆
        WordsAt (c2Sp3 + 128#32) sBuf ⋆ WordsAt (c2Sp3 + 160#32) d0 ⋆
        Eq ((UInt32.ofBitVec signVal).At (c2Sp3 + 192#32)) ⋆
        WordsAt (c2Sp3 + 196#32) s7Rest ⋆ WordsAt (c2Sp3 + 224#32) z ⋆ Rrest)
      hR₀ hloc₀ hpc₀ hsp₀ hzkL hr2L ((congrFun (by ac_rfl) _).mp hdm₀) hf2
  have hM' : C2P3Mem ks' kInv dk0 r2n xBuf sBuf d0 z signVal :=
    ⟨stk12, s7Rest, Rrest, hstkL, hs7L, hkL, hdkL, hr2L, hxL, hsL, hdL, hzL,
      (congrFun (by ac_rfl) _).mp hdm'⟩
  exact ⟨c', sh', hE, ⟨ks', xBuf, sBuf, hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hM'⟩,
    hf2', hfo', hev', c2P3Mem_imem hR hM'⟩

/-- **Wave 11d (`0x099c .. 0x09a0`):** pops 8w `d ← x18` (`FIFO2`) into `160(sp')`. -/
public theorem c2_wave11d_p3PopD {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {kInv dk0 r2n d0 z d rest2 : List (BitVec 32)} {signVal : BitVec 32}
    (hst : C2AtPhase3 core₀ shared₀ 1230 kInv dk0 r2n d0 z signVal)
    (hdL : d.length = 8) (hf2 : (shared₀.fifos.get 2).entries = d ++ rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c2Wave11dTrace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (d.map (.fifoPop 2)) c2Wave11dTrace) ∧
      C2AtPhase3 core' shared' 1232 kInv dk0 r2n d z signVal ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨ks₀, xBuf, sBuf, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨stk12, s7Rest, Rrest, hstkL, hs7L, hkL, hdkL, hr2L, hxL, hsL, hd0L, hzL, hdm₀⟩⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', hf2', hfo', hev', _, hdom', _⟩ :=
    c2Wave11d_p3PopD_io (oldD := d0) (d := d) (rest2 := rest2)
      (R := Core2Rodata ⋆ WordsAt (c2Sp3 - 48#32) stk12 ⋆ WordsAt c2Sp3 kInv ⋆
        WordsAt (c2Sp3 + 32#32) dk0 ⋆ WordsAt (c2Sp3 + 64#32) r2n ⋆ WordsAt (c2Sp3 + 96#32) xBuf ⋆
        WordsAt (c2Sp3 + 128#32) sBuf ⋆ Eq ((UInt32.ofBitVec signVal).At (c2Sp3 + 192#32)) ⋆
        WordsAt (c2Sp3 + 196#32) s7Rest ⋆ WordsAt (c2Sp3 + 224#32) z ⋆ Rrest)
      hR₀ hloc₀ hpc₀ hsp₀ hd0L hdL ((congrFun (by ac_rfl) _).mp hdm₀) hf2
  have hM' : C2P3Mem ks' kInv dk0 r2n xBuf sBuf d z signVal :=
    ⟨stk12, s7Rest, Rrest, hstkL, hs7L, hkL, hdkL, hr2L, hxL, hsL, hdL, hzL,
      (congrFun (by ac_rfl) _).mp hdm'⟩
  exact ⟨c', sh', hE, ⟨ks', xBuf, sBuf, hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hM'⟩,
    hf2', hfo', hev', c2P3Mem_imem hR hM'⟩

/-- **Wave 12 (`0x09a0 .. 0x09c6`, Pure CT Mod-`N` Precomputation):**
computes exact `dk_m = ordMontMul (ordMontMul d R2_n) k_inv'` and `zk = ordMontMul (csubN z)
k_inv'`. -/
public theorem c2_wave12_p3Precomp {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {kInv dk0 r2n d z : List (BitVec 32)} {signNeg : Bool}
    (hst : C2AtPhase3 core₀ shared₀ 1232 kInv dk0 r2n d z
      (if signNeg then BitVec.allOnes 32 else 0#32))
    (hkPos : signNeg = true → 0 < c2CsubN (c2WordsVal kInv))
    (hdLt : c2WordsVal d < n256) (hr2Lt : c2WordsVal r2n < n256) :
    let kVal := if signNeg then n256 - c2CsubN (c2WordsVal kInv) else c2CsubN (c2WordsVal kInv)
    let dmVal := ordMontMul (c2WordsVal d) (c2WordsVal r2n)
    let dkmVal := ordMontMul dmVal kVal
    let zkVal := ordMontMul (c2CsubN (c2WordsVal z)) kVal
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (kInv' dkM zk dM z' : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = c2Wave12Trace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] c2Wave12Trace) ∧
      c2WordsVal dkM = dkmVal ∧ c2WordsVal dkM < n256 ∧
      c2WordsVal zk = zkVal ∧ c2WordsVal zk < n256 ∧
      C2AtPhase3 core' shared' 1251 kInv' dkM zk dM z'
        (if signNeg then BitVec.allOnes 32 else 0#32) ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  intro kVal dmVal dkmVal zkVal
  rcases hst with ⟨ks₀, xBuf, sBuf, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨stk12, s7Rest, Rrest, hstkL, hs7L, hkL, hdkL, hr2L, hxL, hsL, hdL, hzL, hdm₀⟩⟩
  rw [c2_rodata_focus_constN] at hdm₀
  obtain ⟨c', sh', ks', stk', kInv', dkM, zk, dM, z',
      hE, hR, hpc', hstk'L, hk'L, hdkmL, hzkL, hdmL, hz'L, hdkmV, hdkmLt, hzkV, hzkLt, hsp',
      hdm', hf', hev', _, hdom', _⟩ :=
    c2Wave12_p3Precomp_io (stk12 := stk12) (kInv := kInv) (oldDk := dk0) (r2n := r2n) (d :=
      d) (z := z)
      (signNeg := signNeg)
      (R := (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆
        HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
          HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
            HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
          HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆ CombTableAt 0x0cb0#32 (c23TblHi 2)) ⋆
        WordsAt (c2Sp3 + 96#32) xBuf ⋆ WordsAt (c2Sp3 + 128#32) sBuf ⋆
        WordsAt (c2Sp3 + 196#32) s7Rest ⋆ Rrest)
      hR₀ hloc₀ hpc₀ hsp₀ hstkL hkL hdkL hr2L hdL hzL
      (by simpa only [c2WordsVal_eq_evalWords32, c2CsubN_eq_csubN] using hkPos)
      (by simpa only [c2WordsVal_eq_evalWords32] using hdLt)
      (by simpa only [c2WordsVal_eq_evalWords32] using hr2Lt)
      ((congrFun (by ac_rfl) _).mp hdm₀)
  have hM' : C2P3Mem ks' kInv' dkM zk xBuf sBuf dM z'
    (if signNeg then BitVec.allOnes 32 else 0#32) :=
    ⟨stk', s7Rest, Rrest, hstk'L, hs7L, hk'L, hdkmL, hzkL, hxL, hsL, hdmL, hz'L,
      by rw [c2_rodata_focus_constN]; exact (congrFun (by ac_rfl) _).mp hdm'⟩
  exact ⟨c', sh', kInv', dkM, zk, dM, z', hE,
    by simp only [c2WordsVal_eq_evalWords32, dkmVal, dmVal, kVal, c2CsubN_eq_csubN]; exact hdkmV,
    by rw [c2WordsVal_eq_evalWords32]; exact hdkmLt,
    by simp only [c2WordsVal_eq_evalWords32, zkVal, kVal, c2CsubN_eq_csubN]; exact hzkV,
    by rw [c2WordsVal_eq_evalWords32]; exact hzkLt,
    ⟨ks', xBuf, sBuf, hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hsp', hM'⟩,
    hf', hev', c2P3Mem_imem hR hM'⟩

/-- **Wave 13a (`0x09c6 .. 0x09ce`):** waits & clears `ev2` (`mask = 4#32`), ready for final `(r,
s)`. -/
public theorem c2_wave13a_p3WaitEv2 {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {kInv dkM zk dM z : List (BitVec 32)} {signVal : BitVec 32}
    (hst : C2AtPhase3 core₀ shared₀ 1251 kInv dkM zk dM z signVal)
    (hready : (4#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c2Wave13aTrace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 4#32 shared₀.aggregatedEvents,
            .evClr ((4#32).extractLsb' 0 24)] c2Wave13aTrace) ∧
      C2AtPhase3 core' shared' 1255 kInv dkM zk dM z signVal ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((4#32).extractLsb' 0 24) ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨ks₀, xBuf, sBuf, hR₀, hloc₀, hpc₀, hsp₀, hM₀⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', hsp', hf', hev', _, _⟩ :=
    c2Wave13a_p3WaitEv2_io hR₀ hloc₀ hpc₀ hsp₀ hready
  have hloc' : KrakenKit.BioLocalSramDom ks'.data.dmem := bioLocalSramDom_of_iff hloc₀
    (by intro a; rw [hdm'])
  have hM' : C2P3Mem ks' kInv dkM zk xBuf sBuf dM z signVal := by
    rcases hM₀ with ⟨stk12, s7Rest, Rrest, rest⟩
    exact ⟨stk12, s7Rest, Rrest, by rw [hdm']; exact rest⟩
  exact ⟨c', sh', hE, ⟨ks', xBuf, sBuf, hR, hloc', hpc', hsp', hM'⟩, hf', hev', c2P3Mem_imem hR hM'⟩

/-- **Wave 13b (`0x09ce .. 0x09fc`, Final ECDSA `(r, s)` Output + `ev4`):**
pops 8w `x ← x19` (`FIFO3`), computes `r = csubN(x)` and `s = (zk + ordMontMul r dk_m) % n256`,
pushes 8w `r → FIFO0` (`x16`) and 8w `s → FIFO2` (`x18`), sets `ev4` (`16#32`), and parks at
`0x09fc`. -/
public theorem c2_wave13b_p3FinalRs {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {kInv dkM zk dM z x rest3 es0 es2 : List (BitVec 32)} {signVal : BitVec 32}
    (hst : C2AtPhase3 core₀ shared₀ 1255 kInv dkM zk dM z signVal)
    (hxL : x.length = 8) (hdkLt : c2WordsVal dkM < n256) (hzkLt : c2WordsVal zk < n256)
    (hf0 : (shared₀.fifos.get 0).entries = es0) (hcap0 : es0.length = 0)
    (hf2 : (shared₀.fifos.get 2).entries = es2) (hcap2 : es2.length = 0)
    (hf3 : (shared₀.fifos.get 3).entries = x ++ rest3) :
    let rVal := c2CsubN (c2WordsVal x)
    let sVal := (c2WordsVal zk + ordMontMul rVal (c2WordsVal dkM)) % n256
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (rWs sWs : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = c2Wave13bTrace.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          (x.map (.fifoPop 3) ++ rWs.map (.fifoPush 0) ++ sWs.map (.fifoPush 2) ++
            [.evSet ((16#32).extractLsb' 0 24)]) c2Wave13bTrace) ∧
      rWs.length = 8 ∧ sWs.length = 8 ∧
      c2WordsVal rWs = rVal ∧ c2WordsVal rWs < n256 ∧
      c2WordsVal sWs = sVal ∧ c2WordsVal sWs < n256 ∧
      C2AtPark core' shared' ∧
      (shared'.fifos.get 0).entries = rWs ∧
      shared'.fifos.get 1 = shared₀.fifos.get 1 ∧
      (shared'.fifos.get 2).entries = sWs ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      shared'.eventBits = shared₀.eventBits ||| ((16#32).extractLsb' 0 24) ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  intro rVal sVal
  rcases hst with ⟨ks₀, xBuf, sBuf, hR₀, hloc₀, hpc₀, hsp₀,
    ⟨stk12, s7Rest, Rrest, hstkL, hs7L, hkL, hdkL, hzkL, hx0L, hs0L, hdL, hzL, hdm₀⟩⟩
  rw [c2_rodata_focus_constN] at hdm₀
  obtain ⟨c', sh', ks', stk', rWs, sWs, hE, hR, hpc', hstk'L, hrL, hsL, hrV, hrLt, hsV, hsLt,
      _, hdm', hf0', hf1', hf2', hf3', hev', _, hdom', _⟩ :=
    c2Wave13b_p3FinalRsPush_io (stk12 := stk12) (dkM := dkM) (zk := zk) (oldX := xBuf) (oldS :=
      sBuf)
      (x := x) (rest3 := rest3) (es0 := es0) (es2 := es2)
      (R := (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆
        HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
          HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
            HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
          HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆ CombTableAt 0x0cb0#32 (c23TblHi 2)) ⋆
        WordsAt c2Sp3 kInv ⋆ WordsAt (c2Sp3 + 160#32) dM ⋆
        Eq ((UInt32.ofBitVec signVal).At (c2Sp3 + 192#32)) ⋆
        WordsAt (c2Sp3 + 196#32) s7Rest ⋆ WordsAt (c2Sp3 + 224#32) z ⋆ Rrest)
      hR₀ hloc₀ hpc₀ hsp₀ hstkL hdkL hzkL hx0L hs0L hxL
      (by simpa only [c2WordsVal_eq_evalWords32] using hdkLt)
      (by simpa only [c2WordsVal_eq_evalWords32] using hzkLt)
      ((congrFun (by ac_rfl) _).mp hdm₀) hf0 hcap0 hf2 hcap2 hf3
  have hdmP : ks'.data.dmem =⋆ Core2Rodata ⋆
      (WordsAt (c2Sp3 - 48#32) stk' ⋆ WordsAt c2Sp3 kInv ⋆ WordsAt (c2Sp3 + 32#32) dkM ⋆
       WordsAt (c2Sp3 + 64#32) zk ⋆ WordsAt (c2Sp3 + 96#32) rWs ⋆ WordsAt (c2Sp3 + 128#32) sWs ⋆
       WordsAt (c2Sp3 + 160#32) dM ⋆ Eq ((UInt32.ofBitVec signVal).At (c2Sp3 + 192#32)) ⋆
       WordsAt (c2Sp3 + 196#32) s7Rest ⋆ WordsAt (c2Sp3 + 224#32) z ⋆ Rrest) := by
    rw [c2_rodata_focus_constN]; exact (congrFun (by ac_rfl) _).mp hdm'
  exact ⟨c', sh', rWs, sWs, hE, hrL, hsL,
    by simp only [c2WordsVal_eq_evalWords32, rVal, c2CsubN_eq_csubN]; exact hrV,
    by rw [c2WordsVal_eq_evalWords32]; exact hrLt,
    by simp only [c2WordsVal_eq_evalWords32, sVal, rVal, c2CsubN_eq_csubN]; exact hsV,
    by rw [c2WordsVal_eq_evalWords32]; exact hsLt,
    ⟨ks', _, hR, bioLocalSramDom_of_iff hloc₀ hdom', hpc', hdmP⟩,
    hf0', hf1', hf2', hf3', hev', c2_rodata_imem hR hdmP⟩

/-- **Wave 14 (`0x09fc`, `.Lc2_done` park):** parks idempotently for any `n` cycles. -/
public theorem c2_wave14_park {core₀ : BioCoreState} {shared₀ : BioSharedState}
    (hst : C2AtPark core₀ shared₀) (n : Nat) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (c2Wave14Trace n).length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] (c2Wave14Trace n)) ∧
      C2AtPark core' shared' ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  rcases hst with ⟨ks₀, Rrest, hR₀, hloc₀, hpc₀, hdm₀⟩
  obtain ⟨c', sh', ks', hE, hR, hpc', _, hdm', hf', hev', _⟩ :=
    c2Wave14_park_io hR₀ hloc₀ hpc₀ n
  have hloc' : KrakenKit.BioLocalSramDom ks'.data.dmem := bioLocalSramDom_of_iff hloc₀
    (by intro a; rw [hdm'])
  have hdmP : ks'.data.dmem =⋆ Core2Rodata ⋆ Rrest := by rw [hdm']; exact hdm₀
  exact ⟨c', sh', fun clks hlen => hE clks (by simpa [c2Wave14Trace] using hlen),
    ⟨ks', Rrest, hR, hloc', hpc', hdmP⟩, hf', hev', c2_rodata_imem hR hdmP⟩

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
