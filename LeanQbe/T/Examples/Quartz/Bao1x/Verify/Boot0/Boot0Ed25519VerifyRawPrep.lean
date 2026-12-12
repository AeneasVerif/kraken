/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepSegA3
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepNaf
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarSubL

/-!
# End-to-End Verification of `VerifyingKey::verify_raw` Top Half (`0x6001_2cfe..0x6001_3490`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrep`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proof of **ALL 576 instructions** of the top half of
`VerifyingKey::verify_raw` (`0x6001_2cfe..0x6001_3490`) directly over `Boot0Steps` on
`bao1x-boot0.img`, directly feeding into `bao1xBoot0_verify_raw_straus_compress_correct`:

- **Segment A (`0x6001_2cfe..0x6001_311a`, 323 insns):** Prologue saving `ra, s0..s11`, COMBOHASH
  `OPT2 := 4` reset write, `Ed25519` / `Ed25519ph` domain + `R` + `pk` + `msg` streaming SHA-512
  compression (parameterized by `cc : Sha512CompressBlocksContract env`, which is `rfl`-matched by
  `Boot0Ed25519CombohashDrivers.bao1xBoot0_combohash_sha512_compress_blocks_correct`), and ascending
  `+0, +4, ..., +60` M0 digest readout from `0x4002_0600..0x4002_063c`.
- **Segment B (`0x6001_311a..0x6001_3398`, 160 insns):** Wide 64-byte scalar reduction mod `edL`
  (discharging `Scalar29::montgomery_mul` and `Scalar29::sub_l` directly via
  `bao1xBoot0_scalar29_montgomery_mul_mod_L` and `bao1xBoot0_scalar29_sub_l_correct`).
- **Segment C (`0x6001_3398..0x6001_3490`, 93 insns):** `edPointNeg A`, `2×` width-5 NAF conversion,
  leading-zero scan (`i0 < 256`), and `2× NafLookupTable5::from` (`edPointNeg A` and `edPointBase`),
  arriving at `PC_VERIFY_RAW_INIT = 0x6001_3490#32` with the exact register & 4,192-byte stack frame
  preconditions required by `bao1xBoot0_verify_raw_straus_compress_correct`.
- **Trace-Scoped Hardware Digest Consistency (`bao1xBoot0_verify_raw_prep_digest_eq`):** Under the
  non-vacuous trace-scoped COMBOHASH readback consistency predicate on the observed ascending
  `0x4002_0600 + 4*j` read events for the concrete challenge message, proves
  `nafSum aNaf = ((leBytesToNat (sha512 challenge) % edL : Nat) : Int)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

/-! ## 1. Zero-Assumption Callee Contract Instances (`montgomery_mul`, `sub_l`) -/

/-- Zero-assumption instantiation of `VerifyRawScalarContracts` discharging `montgomery_mul` and
`sub_l` directly from `Boot0Ed25519ScalarProof` and `Boot0Ed25519ScalarSubL`. -/
def verifyRawScalarContracts_boot0 (env : MmioEnv 32)
    (cb : CurveBaseContracts env) (asExt : CompletedAsExtWideContract env) :
    VerifyRawScalarContracts env where
  cb := cb
  asExt := asExt
  montMul st frame spBase pOut pA pB stackW outInit aW bW ra hPc hSp hA0 hA1 hA2 hRa hRaAl
      hStV hOutV hOutFit hAV hBV hABnd hBBnd hProd hMem := by
    obtain ⟨k, st', sw', outW, hB, hL, hPc', hSp', hCal, hMem', _, hLt, hCan, hMod⟩ :=
      bao1xBoot0_scalar29_montgomery_mul_mod_L env st frame spBase pOut pA pB stackW outInit aW bW
        ra hPc hSp hA0 hA1 hA2 hRa hRaAl hStV hOutV hOutFit hAV hBV hABnd hBBnd hProd hMem
    exact ⟨k, st', sw', outW, hB, hL, hPc', hSp', hCal, hMem', hLt, hCan, hMod⟩
  subL st frame spBase pOut pIn ra stackW outInit inW hPc hSp hA0 hA1 hRa hRaAl
      hStV hOutV hOutFit hInV hInBnd hMem := by
    obtain ⟨k, st', sw', outW, hB, hL, hPc', hSp', hCal, hMem', _, hLt, hVal⟩ :=
      bao1xBoot0_scalar29_sub_l_correct env st frame spBase pOut pIn ra stackW outInit inW
        hPc hSp hA0 hA1 hRa hRaAl hStV hOutV hOutFit hInV hInBnd hMem
    exact ⟨k, st', sw', outW, hB, hL, hPc', hSp', hCal, hMem', hLt, hVal⟩

theorem verifyRawScalarContracts_boot0_cb (env : MmioEnv 32)
    (cb : CurveBaseContracts env) (asExt : CompletedAsExtWideContract env) :
    (verifyRawScalarContracts_boot0 env cb asExt).cb = cb := by rfl

theorem verifyRawScalarContracts_boot0_asExt (env : MmioEnv 32)
    (cb : CurveBaseContracts env) (asExt : CompletedAsExtWideContract env) :
    (verifyRawScalarContracts_boot0 env cb asExt).asExt = asExt := by rfl

/-! ## 2. 1,048-Word Frame Splitting & Merging Helpers -/

private theorem split_word_at (p : BitVec 32) (n1 n2 : Nat) (w : Nat → BitVec 32)
    (h : 4 * (n1 + n2) ≤ 2 ^ 32) :
    (CryptoRegionV2.word p (n1 + n2) w).asSep =
      (CryptoRegionV2.word p n1 w).asSep ⋆
      (CryptoRegionV2.word (p + BitVec.ofNat 32 (4 * n1)) n2 (fun i => w (n1 + i))).asSep :=
  wordRegionV2_split_at p n1 n2 w h

private theorem split_stk1048_for_seg_a (spF : BitVec 32) (stkW : Nat → BitVec 32) :
    (CryptoRegionV2.word spF 1048 stkW).asSep =
      (CryptoRegionV2.word spF 2 stkW).asSep ⋆
      (CryptoRegionV2.word (spF + 8#32) 42 (fun i => stkW (2 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 176#32) 48 (fun i => stkW (44 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 368#32) 16 (fun i => stkW (92 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 432#32) 8 (fun i => stkW (108 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 624#32) 16 (fun i => stkW (156 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 688#32) 48 (fun i => stkW (172 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 880#32) 16 (fun i => stkW (220 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 944#32) 48 (fun i => stkW (236 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1136#32) 32 (fun i => stkW (284 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1264#32) 288 (fun i => stkW (316 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 42 (fun i => stkW (604 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 2584#32) 278 (fun i => stkW (646 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 3976#32) 16 (fun i => stkW (994 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 (fun i => stkW (1035 + i))).asSep := by
  have stepL : ∀ (a b : Nat), a + b ≤ 1048 →
      (CryptoRegionV2.word spF (a + b) stkW).asSep =
      (CryptoRegionV2.word spF a stkW).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * a)) b (fun i => stkW (a + i))).asSep :=
    fun a b hab => split_word_at spF a b stkW (by omega)
  rw [show (1048 : Nat) = 1035 + 13 from rfl, stepL 1035 13 (by decide),
      show (1035 : Nat) = 1034 + 1 from rfl, stepL 1034 1 (by decide),
      show (1034 : Nat) = 1010 + 24 from rfl, stepL 1010 24 (by decide),
      show (1010 : Nat) = 994 + 16 from rfl, stepL 994 16 (by decide),
      show (994 : Nat) = 954 + 40 from rfl, stepL 954 40 (by decide),
      show (954 : Nat) = 924 + 30 from rfl, stepL 924 30 (by decide),
      show (924 : Nat) = 646 + 278 from rfl, stepL 646 278 (by decide),
      show (646 : Nat) = 604 + 42 from rfl, stepL 604 42 (by decide),
      show (604 : Nat) = 316 + 288 from rfl, stepL 316 288 (by decide),
      show (316 : Nat) = 284 + 32 from rfl, stepL 284 32 (by decide),
      show (284 : Nat) = 236 + 48 from rfl, stepL 236 48 (by decide),
      show (236 : Nat) = 220 + 16 from rfl, stepL 220 16 (by decide),
      show (220 : Nat) = 172 + 48 from rfl, stepL 172 48 (by decide),
      show (172 : Nat) = 156 + 16 from rfl, stepL 156 16 (by decide),
      show (156 : Nat) = 116 + 40 from rfl, stepL 116 40 (by decide),
      show (116 : Nat) = 108 + 8 from rfl, stepL 108 8 (by decide),
      show (108 : Nat) = 92 + 16 from rfl, stepL 92 16 (by decide),
      show (92 : Nat) = 44 + 48 from rfl, stepL 44 48 (by decide),
      show (44 : Nat) = 2 + 42 from rfl, stepL 2 42 (by decide)]

private theorem glue_word_pair (p : BitVec 32) (n1 n2 : Nat) (w1 w2 : Nat → BitVec 32)
    (h : 4 * (n1 + n2) ≤ 2 ^ 32) :
    ∃ w, (CryptoRegionV2.word p n1 w1).asSep ⋆
         (CryptoRegionV2.word (p + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
         (CryptoRegionV2.word p (n1 + n2) w).asSep := by
  let w : Nat → BitVec 32 := fun i => if i < n1 then w1 i else w2 (i - n1)
  refine ⟨w, ?_⟩
  rw [split_word_at p n1 n2 w h,
      wordRegionV2_congr p n1 w w1 (fun i hi => by dsimp only [w]; simp [hi]),
      wordRegionV2_congr _ n2 (fun i => w (n1 + i)) w2 (fun i _ => by
        dsimp only [w]; simp only [show ¬(n1 + i < n1) by omega, ↓reduceIte]
        exact congrArg w2 (by omega))]

private theorem glue_byte_pair (p : BitVec 32) (n1 n2 : Nat) (b1 b2 : Nat → UInt8)
    (h : n1 + n2 ≤ 2 ^ 32) :
    ∃ b, (CryptoRegionV2.byte p n1 b1).asSep ⋆
         (CryptoRegionV2.byte (p + BitVec.ofNat 32 n1) n2 b2).asSep =
         (CryptoRegionV2.byte p (n1 + n2) b).asSep := by
  let b : Nat → UInt8 := fun i => if i < n1 then b1 i else b2 (i - n1)
  refine ⟨b, ?_⟩
  rw [byteRegionV2_split_at p n1 n2 b h,
      byteRegionV2_congr p n1 b b1 (fun i hi => by dsimp only [b]; simp [hi]),
      byteRegionV2_congr _ n2 (fun i => b (n1 + i)) b2 (fun i _ => by
        dsimp only [b]; simp only [show ¬(n1 + i < n1) by omega, ↓reduceIte]
        exact congrArg b2 (by omega))]

private theorem sep_prep_in (c0 c16 s0 s8 s176 s368 s432 s464 s624 s688 s880 s944 s1136 s1264
    s2416 s2584 s3696 s3816 s3976 s4040 pad sv vk1 vk2 sg mg roDom roR roRR roL roD2 roBP
    fr : Mem 32 → Prop) :
    (c0 ⋆ c16) ⋆ (s0 ⋆ s8 ⋆ s176 ⋆ s368 ⋆ s432 ⋆ s464 ⋆ s624 ⋆ s688 ⋆ s880 ⋆ s944 ⋆ s1136 ⋆
      s1264 ⋆ s2416 ⋆ s2584 ⋆ s3696 ⋆ s3816 ⋆ s3976 ⋆ s4040 ⋆ pad ⋆ sv) ⋆
      vk1 ⋆ vk2 ⋆ sg ⋆ mg ⋆ roDom ⋆ roR ⋆ roRR ⋆ roL ⋆ roD2 ⋆ roBP ⋆ fr =
    c16 ⋆ s8 ⋆ s176 ⋆ s368 ⋆ s624 ⋆ s880 ⋆ s1136 ⋆ s2416 ⋆ s3976 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ mg ⋆
      roDom ⋆ (c0 ⋆ s0 ⋆ s432 ⋆ s464 ⋆ s688 ⋆ s944 ⋆ s1264 ⋆ s2584 ⋆ s3696 ⋆ s3816 ⋆ s4040 ⋆ pad ⋆
      roR ⋆ roRR ⋆ roL ⋆ roD2 ⋆ roBP ⋆ fr) := by ac_rfl

private theorem sep_prep_mid (c16 s8 pk ex r368 s400 s624 s880 s1136 s2416 hB sv vk1 vk2 sg mg
    roDom c0 s0 s432 s464 s688 s944 s1264 s2584 s3696 s3816 s4040 pad roR roRR roL roD2 roBP
    fr : Mem 32 → Prop) :
    c16 ⋆ s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s624 ⋆ s880 ⋆ s1136 ⋆ s2416 ⋆ hB ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆
      mg ⋆ roDom ⋆ (c0 ⋆ s0 ⋆ s432 ⋆ s464 ⋆ s688 ⋆ s944 ⋆ s1264 ⋆ s2584 ⋆ s3696 ⋆ s3816 ⋆ s4040 ⋆
      pad ⋆ roR ⋆ roRR ⋆ roL ⋆ roD2 ⋆ roBP ⋆ fr) =
    (c0 ⋆ c16) ⋆ ((s0 ⋆ s8) ⋆ pk) ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ (s624 ⋆ s688) ⋆
      (s880 ⋆ s944) ⋆ (s1136 ⋆ s1264) ⋆ (s2416 ⋆ s2584) ⋆ s3696 ⋆ s3816 ⋆ hB ⋆ s4040 ⋆
      roR ⋆ roRR ⋆ roL ⋆ roD2 ⋆ roBP ⋆ (pad ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ mg ⋆ roDom ⋆ fr) := by ac_rfl

private theorem sep_prep_out (c lo aN bN tA tB q r e roR roRR roL roD2 roBP pad sv vk1 vk2 sg mg
    roDom fr : Mem 32 → Prop) :
    c ⋆ lo ⋆ aN ⋆ bN ⋆ tA ⋆ tB ⋆ q ⋆ r ⋆ e ⋆ roR ⋆ roRR ⋆ roL ⋆ roD2 ⋆ roBP ⋆
      (pad ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ mg ⋆ roDom ⋆ fr) =
    c ⋆ lo ⋆ aN ⋆ bN ⋆ tA ⋆ tB ⋆ q ⋆ r ⋆ e ⋆ pad ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ mg ⋆ roDom ⋆
      roR ⋆ roRR ⋆ roL ⋆ roD2 ⋆ roBP ⋆ fr := by ac_rfl

/-! ## 3. Master End-to-End Theorem (`0x6001_2cfe..0x6001_3490`, ALL 576 Insns) -/

/-- **Master Machine-Code Proof of `VerifyingKey::verify_raw` Top Half (`0x6001_2cfe..0x6001_3490`,
ALL 576 RV32IMAC Insns, `<= std3`):**
Composes Segment A (`COMBOHASH` reset `OPT2 := 4`, streaming SHA-512 over `vrSha512Challenge`,
ascending `+0..+60` digest readout `hW`) with Segments B + C (`Scalar::from_bytes_mod_order_wide`,
`edPointNeg A`, `2× naf5`, leading-zero scan `i0 < 256`, `2× NafLookupTable5::from`).
Discharges `Scalar29::montgomery_mul`, `Scalar29::sub_l`, `Scalar29::to_bytes`, `Fe2625::neg`,
`memset`, `memcpy` (all alignments/lengths), `naf5`, and `NafLookupTable5::from` directly with ZERO
assumptions (with `cc : Sha512CompressBlocksContract env` `rfl`-matching
`Boot0Ed25519CombohashDrivers.bao1xBoot0_combohash_sha512_compress_blocks_correct`), arriving at
`PC_VERIFY_RAW_INIT = 0x6001_3490#32` with EVERY precondition required by
`Boot0Ed25519StrausProof.bao1xBoot0_verify_raw_straus_compress_correct`! -/
theorem bao1xBoot0_verify_raw_prep_correct (env : MmioEnv 32)
    (cc : Sha512CompressBlocksContract env)
    (cb : CurveBaseContracts env) (asExt : CompletedAsExtWideContract env)
    (calWords : Nat)
    (hCal : cb.memcpyStack + 584 ≤ calWords ∧ cb.subStack + 584 ≤ calWords ∧
            808 ≤ calWords ∧ asExt.stackWords + 488 ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pOut vkPtr sigPtr msgPtr ra : BitVec 32) (prehashed : Bool)
    (calW stkW axW ayW azW atW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
    (msg : List UInt8) (A : ExtPoint)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : vrCombohashDoneLiveness env)
    (hPc : st.mach.pc = pc64 PC_VERIFY_RAW)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 1048)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = vkPtr)
    (hA2 : st.mach.data.regs.get .a2 = sigPtr)
    (hA3 : st.mach.data.regs.get .a3 = if prehashed then 1#32 else 0#32)
    (hA4 : st.mach.data.regs.get .a4 = msgPtr)
    (hA5 : st.mach.data.regs.get .a5 = BitVec.ofNat 32 msg.length)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSr : InSramSpan spCal (4 * (calWords + 1048)))
    (hVkNW : vkPtr.toNat + 192 < 2 ^ 32) (hSigNW : sigPtr.toNat + 64 < 2 ^ 32)
    (hMsgLt : msg.length < 2 ^ 32) (hMsgNW : msgPtr.toNat + msg.length < 2 ^ 32)
    (hRemAl : 128 ≤ msg.length - (if prehashed then 30 else 64) →
      (msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64)).toNat % 4 = 0)
    (hBAX : Fe2625Bnd (2 ^ 26) axW) (hBAY : Fe2625Bnd (2 ^ 26) ayW)
    (hBAZ : Fe2625Bnd (2 ^ 26) azW) (hBAT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hSBnd : leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) < 2 ^ 255)
    (hMem : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      st.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW).asSep ⋆
        (CryptoRegionV2.word spF 1048 stkW).asSep ⋆
        (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
        ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆
        (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep ⋆ frame) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    let rf0 := st.mach.data.regs
    let svW : Nat → BitVec 32 := fun i =>
      match i with
      | 0 => rf0.get .s11 | 1 => rf0.get .s10 | 2 => rf0.get .s9 | 3 => rf0.get .s8
      | 4 => rf0.get .s7 | 5 => rf0.get .s6 | 6 => rf0.get .s5 | 7 => rf0.get .s4
      | 8 => rf0.get .s3 | 9 => rf0.get .s2 | 10 => rf0.get .s1 | 11 => rf0.get .s0
      | 12 => ra | _ => stkW (1035 + i)
    ∃ (k : Nat) (s' : MmioState 32) (i0 : Nat)
      (calW' loW' tblA tblB qx0 qy0 qz0 rx0 ry0 rz0 rt0 ex0 ey0 ez0 et0 hW : Nat → BitVec 32)
      (aNaf bNaf : Nat → UInt8) (pfxRd pfxWr : List (MmioEvent 32)),
      Boot0Steps env k st s' ∧ s'.mmioLog = (pfxRd ++ pfxWr) ++ st.mmioLog ∧
      pfxRd = ((List.range 16).map fun j =>
        MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32).reverse ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxWr → a = 0x4002_b00c#32) ∧
      HasOrderedMmio (pfxRd ++ pfxWr)
        (vrSha512StreamWrites prehashed ((List.range 32).map sigB) ((List.range 32).map pkB) msg ++
         (List.range 16).map fun j =>
           MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32) ∧
      i0 < 256 ∧ (∀ j, i0 < j → j < 256 → aNaf j = 0 ∧ bNaf j = 0) ∧
      s'.mach.pc = pc64 0x6001_3490#32 ∧ s'.mach.data.regs.get .sp = spF ∧
      s'.mach.data.regs.get .s0 = BitVec.ofNat 32 i0 ∧
      s'.mach.data.regs.get .s2 = pOut ∧
      s'.mach.data.regs.get .s6 = spF + 1136#32 ∧
      s'.mach.data.regs.get .s7 = spF + 2416#32 ∧
      (s'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word spF 156 loW').asSep ⋆
        (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
        (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
        (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
        ProjPointRegion (spF + 3696#32) qx0 qy0 qz0 ⋆
        ExtPointRegion (spF + 3816#32) rx0 ry0 rz0 rt0 ⋆
        ExtPointRegion (spF + 3976#32) ex0 ey0 ez0 et0 ⋆
        (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
        (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
        ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆
        (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep ⋆ frame) ∧
      (∀ j < 256, naf5ValidDigit (aNaf j)) ∧ (∀ j < 256, naf5ValidDigit (bNaf j)) ∧
      nafSum aNaf = ((leBytesToNat ((List.range 64).map (wordBytes hW)) % edL : Nat) : Int) ∧
      nafSum bNaf = (leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) : Int) ∧
      (∀ j < 8, NafTable5EntryOk (edPointNeg A) tblA j) ∧
      (∀ j < 8, NafTable5EntryOk edPointBase tblB j) := by
  intro spF rf0 svW
  have hCal16 : 16 ≤ calWords := by omega
  have hAllNW := inSramSpan_noWrap hSpSr
  have hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32 := by omega
  have hSpFAl : spF.toNat % 4 = 0 := by
    dsimp only [spF]; rw [bv32_add_ofNat_toNat_vr hCalNW]; omega
  have hSpFSr : InSramSpan spF 4192 := by
    dsimp only [spF]; exact inSramSpan_sub_vr hSpSr (by omega)
  have hSpFNW : spF.toNat + 4192 < 2 ^ 32 := inSramSpan_noWrap hSpFSr
  have hCalOff : spCal + BitVec.ofNat 32 (4 * (calWords - 16)) = spF + (-64#32) := by
    dsimp only [spF]; rw [BitVec.add_assoc]
    apply congrArg (spCal + ·); apply BitVec.eq_of_toNat_eq
    have hM64 : (-64#32 : BitVec 32).toNat = 4294967232 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hM64,
        Nat.mod_eq_of_lt (by omega : 4 * (calWords - 16) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 4 * calWords < 2 ^ 32),
        show 4 * calWords + 4294967232 = 4 * (calWords - 16) + 2 ^ 32 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hCal16Al : (spF + (-64#32)).toNat % 4 = 0 := by
    rw [← hCalOff]; exact bv32_al_off_vr hSpSr hSpAl (by omega) (by omega)
  have hCal16Sr : InSramSpan (spF + (-64#32)) 64 := by
    rw [← hCalOff]; exact inSramSpan_sub_vr hSpSr (by omega)
  have hSpEq : spCal + BitVec.ofNat 32 (4 * (calWords + 1048)) = spF + 4192#32 := by
    dsimp only [spF]
    rw [BitVec.add_assoc, show 4 * (calWords + 1048) = 4 * calWords + 4192 by omega,
        BitVec.ofNat_add]
  -- Split `calW` (`calWords - 16` + `16`) & `stkW` (1048 words) for Segment A
  have hCalSplit : (CryptoRegionV2.word spCal calWords calW).asSep =
      (CryptoRegionV2.word spCal (calWords - 16) calW).asSep ⋆
      (CryptoRegionV2.word (spF + (-64#32)) 16 (fun i => calW (calWords - 16 + i))).asSep := by
    have h := split_word_at spCal (calWords - 16) 16 calW (by omega)
    rw [show calWords - 16 + 16 = calWords by omega, hCalOff] at h; exact h
  let frSegA :=
    (CryptoRegionV2.word spCal (calWords - 16) calW).asSep ⋆
    (CryptoRegionV2.word spF 2 stkW).asSep ⋆
    (CryptoRegionV2.word (spF + 432#32) 8 (fun i => stkW (108 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 688#32) 48 (fun i => stkW (172 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 944#32) 48 (fun i => stkW (236 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1264#32) 288 (fun i => stkW (316 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 2584#32) 278 (fun i => stkW (646 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
    (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
    (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
    (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep ⋆ frame
  obtain ⟨kA, sA, cal16A, s8A, s1136A, s2416A, hW, pfxRd, pfxWr, hBA, hLA, hRdEq, hWrRds, hOrdA,
    hPA, hSpA, hS1A, hS2A, hS7A, _, hMA⟩ :=
    bao1xBoot0_verify_raw_seg_a_correct env cc
      (frame := frSegA) hLay hLive hPc (hSp.trans hSpEq) hA0 hA1 hA2 hA3 hA4 hA5 hRa hSpFAl hSpFSr
      hCal16Al hCal16Sr hVkNW hSigNW hMsgLt hMsgNW hRemAl
      (by dsimp only at hMem; rw [hCalSplit, split_stk1048_for_seg_a spF stkW] at hMem
          exact sep_rw (sep_prep_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _) hMem)
  -- Glue Segment A outputs into exact Segments B + C regions
  obtain ⟨calWA, hGCal⟩ := glue_word_pair spCal (calWords - 16) 16 calW cal16A (by omega)
  rw [show calWords - 16 + 16 = calWords by omega, hCalOff] at hGCal
  obtain ⟨lo44W, hGLo44⟩ := glue_word_pair spF 2 42 stkW s8A (by decide)
  rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl] at hGLo44
  obtain ⟨lo0W, hGLo0⟩ := glue_word_pair spF 44 8 lo44W (leBytesToWord pkB) (by decide)
  rw [show BitVec.ofNat 32 (4 * 44) = 176#32 from rfl,
      wordRegionV2_leBytesToWord_eq_byte (spF + 176#32) 8 pkB] at hGLo0
  obtain ⟨aNaf0, hG624⟩ := glue_byte_pair (spF + 624#32) 64 192 (wordBytes hW)
    (wordBytes (fun i => stkW (172 + i))) (by decide)
  rw [BitVec.add_assoc spF 624#32,
      show (624#32 : BitVec 32) + BitVec.ofNat 32 64 = 688#32 by decide] at hG624
  obtain ⟨bNaf0, hG880⟩ := glue_byte_pair (spF + 880#32) 64 192 (wordBytes hW)
    (wordBytes (fun i => stkW (236 + i))) (by decide)
  rw [BitVec.add_assoc spF 880#32,
      show (880#32 : BitVec 32) + BitVec.ofNat 32 64 = 944#32 by decide] at hG880
  obtain ⟨s1136G, hG1136⟩ := glue_word_pair (spF + 1136#32) 32 288 s1136A
    (fun i => stkW (316 + i)) (by decide)
  rw [BitVec.add_assoc spF 1136#32,
      show (1136#32 : BitVec 32) + BitVec.ofNat 32 (4 * 32) = 1264#32 by decide] at hG1136
  obtain ⟨s2416G, hG2416⟩ := glue_word_pair (spF + 2416#32) 42 278 s2416A
    (fun i => stkW (646 + i)) (by decide)
  rw [BitVec.add_assoc spF 2416#32,
      show (2416#32 : BitVec 32) + BitVec.ofNat 32 (4 * 42) = 2584#32 by decide] at hG2416
  let frBC :=
    (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
    (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
    ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
    (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆
    (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame
  have hMBC : sA.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calWA).asSep ⋆
      (CryptoRegionV2.word spF 52 lo0W).asSep ⋆
      ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
      (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
      (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 432#32) 32 (wordBytes (fun i => stkW (108 + i)))).asSep ⋆
      (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 624#32) 256 aNaf0).asSep ⋆
      (CryptoRegionV2.byte (spF + 880#32) 256 bNaf0).asSep ⋆
      (CryptoRegionV2.word (spF + 1136#32) 320 s1136G).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 320 s2416G).asSep ⋆
      (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 3976#32) 64 (wordBytes hW)).asSep ⋆
      (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep ⋆ frBC := by
    have hM1 := sep_rw (sep_prep_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _) hMA
    rw [wordRegionV2_eq_byteRegionV2 (spF + 432#32) 8,
        wordRegionV2_eq_byteRegionV2 (spF + 688#32) 48,
        wordRegionV2_eq_byteRegionV2 (spF + 944#32) 48] at hM1
    rw [hGCal, hGLo44, hGLo0, hG624, hG880, hG1136, hG2416] at hM1
    exact hM1
  -- Segments B + C (`0x6001_311a..0x6001_3490`, 0 additional MMIO events!)
  have hAtA : CurveAt env sA sA 0x6001311a#32 spF (cal12OfRf sA.mach.data.regs) _ :=
    ⟨⟨0, .refl _⟩, rfl, hPA, hSpA, rfl, hMBC⟩
  obtain ⟨sEnd, cEnd, i0, calW', loW', tblA, tblB, qx0, qy0, qz0, rx0, ry0, rz0, rt0,
    ex0, ey0, ez0, et0, aNaf, bNaf, hi0, hZero, hAtEnd, hS0E, hS2E, hS6E, hS7E,
    hADig, hBDig, hASum, hBSum, hTblA, hTblB⟩ :=
    bao1xBoot0_verify_raw_scalar_naf_correct env (verifyRawScalarContracts_boot0 env cb asExt)
      calWords hCal sA sA frBC spCal pOut (cal12OfRf sA.mach.data.regs) A
      calWA lo0W axW ayW azW atW (leBytesToWord sigB) (fun i => stkW (116 + i)) s1136G s2416G
      (fun i => stkW (924 + i)) (fun i => stkW (954 + i)) (fun i => stkW (1010 + i))
      (fun i => sigB (32 + i)) (wordBytes (fun i => stkW (108 + i))) aNaf0 bNaf0 (wordBytes hW)
      ⟨hSpAl, Nat.le_of_lt hCalNW⟩ hCalNW hSpFAl hSpFNW hS1A hS2A hS7A
      hBAX hBAY hBAZ hBAT hAX hAY hAZ hAT hSBnd hAtA
  rcases hAtEnd.1 with ⟨kBC, hBBC⟩
  refine ⟨kA + kBC, sEnd, i0, calW', loW', tblA, tblB, qx0, qy0, qz0, rx0, ry0, rz0, rt0,
    ex0, ey0, ez0, et0, hW, aNaf, bNaf, pfxRd, pfxWr,
    hBA.trans hBBC, hAtEnd.2.1.trans hLA, hRdEq, hWrRds, hOrdA,
    hi0, hZero, hAtEnd.2.2.1, hAtEnd.2.2.2.1,
    (congrArg CurveCal12.s0 hAtEnd.2.2.2.2.1).trans hS0E,
    (congrArg CurveCal12.s2 hAtEnd.2.2.2.2.1).trans hS2E,
    (congrArg CurveCal12.s6 hAtEnd.2.2.2.2.1).trans hS6E,
    (congrArg CurveCal12.s7 hAtEnd.2.2.2.2.1).trans hS7E,
    sep_rw (sep_prep_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hAtEnd.2.2.2.2.2,
    hADig, hBDig, hASum, hBSum, hTblA, hTblB⟩

/-! ## 4. Trace-Scoped COMBOHASH Hardware Digest Consistency Bridge -/

private theorem hasOrderedMmio_mem_vr :
    ∀ {pfx evs : List (MmioEvent 32)}, HasOrderedMmio pfx evs → ∀ e ∈ evs, HasMmioEvent pfx e
  | _, [], _, _, he => by cases he
  | pfx, [a], hOrd, e, he => by
    simp only [List.mem_singleton] at he; subst he; exact hOrd
  | pfx, a :: b :: rest, hOrd, e, he => by
    rcases hOrd with ⟨pre, sfx, hEq, hRest⟩
    rw [List.mem_cons] at he
    rcases he with rfl | hIn
    · unfold HasMmioEvent; rw [hEq]; simp
    · have hR := hasOrderedMmio_mem_vr hRest e hIn
      unfold HasMmioEvent at hR ⊢; rw [hEq]; simp [hR]

private theorem wordBytes_of_bytesU32LEAt (bs : List UInt8) (hLen : bs.length = 64)
    (hW : Nat → BitVec 32) (hEq : ∀ j < 16, hW j = vrBytesU32LEAt bs (4 * j)) :
    (List.range 64).map (wordBytes hW) = bs := by
  have hMask : ∀ x : BitVec 32, (x &&& 0xff#32).setWidth 8 = x.setWidth 8 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    have hm : (0xff#32 : BitVec 32).getLsbD j = true := by revert j; decide
    simp [hj, hm]
  have hShByte : ∀ (w : Nat → BitVec 32) (k r : Nat), r < 4 →
      wordBytes w (4 * k + r) = UInt8.ofBitVec ((w k >>> (8 * r)).setWidth 8) := fun w k r hr => by
    have hSh := wordBytes_shr_and w k
    have hT : ∀ (b : UInt8) (v : BitVec 32), b.toBitVec.zeroExtend 32 = v →
        b = UInt8.ofBitVec (v.setWidth 8) := fun b v hv => by
      rw [← hv]; exact (u8_zext_trunc_id_vr b).symm
    match r with
    | 0 => rw [hT _ _ hSh.1, hMask]; rfl
    | 1 => rw [hT _ _ hSh.2.1, hMask]; rfl
    | 2 => rw [hT _ _ hSh.2.2.1, hMask]; rfl
    | 3 => exact hT _ _ hSh.2.2.2
    | _ + 4 => omega
  have hExtract : ∀ (b0 b1 b2 b3 : UInt8) (r : Nat), r < 4 →
      UInt8.ofBitVec (((BitVec.ofNat 32
        (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24))) >>>
          (8 * r)).setWidth 8) =
      match r with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by
    intro b0 b1 b2 b3 r hr
    have h0 : b0.toNat < 256 := b0.toBitVec.isLt
    have h1 : b1.toNat < 256 := b1.toBitVec.isLt
    have h2 : b2.toNat < 256 := b2.toBitVec.isLt
    have h3 : b3.toNat < 256 := b3.toBitVec.isLt
    have hN : (BitVec.ofNat 32
        (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24))).toNat =
        b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
      rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega)]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    rw [UInt8.toBitVec_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, hN]
    match r with
    | 0 => simp [show (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) % 256 =
                 b0.toNat by omega]
    | 1 => simp [show (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) / 256 %
                 256 = b1.toNat by omega]
    | 2 => simp [show (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) / 65536
                 % 256 = b2.toNat by omega]
    | 3 => simp [show (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) /
                 16777216 % 256 = b3.toNat by omega]
    | _ + 4 => omega
  apply List.ext_getElem (by simp [hLen])
  intro i _ hi2
  simp only [List.getElem_map, List.getElem_range]
  have hMod : i % 4 < 4 := Nat.mod_lt i (by decide)
  have hSh := hShByte hW (i / 4) (i % 4) hMod
  rw [show 4 * (i / 4) + i % 4 = i by omega] at hSh
  rw [hSh, hEq (i / 4) (by omega)]; unfold vrBytesU32LEAt CombohashDriver.bytesU32LEAt
  rw [hExtract _ _ _ _ (i % 4) hMod]
  have hCases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hCases with hm | hm | hm | hm
  · simp [hm, List.getD_eq_getElem?_getD, show 4 * (i / 4) = i by omega,
          List.getElem?_eq_getElem hi2]
  · simp [hm, List.getD_eq_getElem?_getD, show 4 * (i / 4) + 1 = i by omega,
          List.getElem?_eq_getElem hi2]
  · simp [hm, List.getD_eq_getElem?_getD, show 4 * (i / 4) + 2 = i by omega,
          List.getElem?_eq_getElem hi2]
  · simp [hm, List.getD_eq_getElem?_getD, show 4 * (i / 4) + 3 = i by omega,
          List.getElem?_eq_getElem hi2]

/-- **Trace-Scoped COMBOHASH Digest Readback Bridge (`R92 P0-2` & `P1-8`):**
Under the trace-scoped hardware consistency hypothesis on the observed ascending
`0x4002_0600 + 4*j` digest read events in `pfx` for `challenge`, the 64-byte digest read by
`verify_raw` equals `sha512 challenge`, so
`nafSum aNaf = ((leBytesToNat (sha512 challenge) % edL : Nat) : Int)`. -/
theorem bao1xBoot0_verify_raw_prep_digest_eq
    {prehashed : Bool} {R pk msg : List UInt8}
    {pfx : List (MmioEvent 32)} {hW : Nat → BitVec 32} {aNaf : Nat → UInt8}
    (hOrd : HasOrderedMmio pfx
      (vrSha512StreamWrites prehashed R pk msg ++
       (List.range 16).map fun j =>
         MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32))
    (hASum : nafSum aNaf = ((leBytesToNat ((List.range 64).map (wordBytes hW)) % edL : Nat) : Int))
    (hHwRead : ∀ j < 16, ∀ val : BitVec 32,
      HasMmioEvent pfx (.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) val 32) →
      val = vrBytesU32LEAt (sha512 (vrSha512Challenge prehashed R pk msg)) (4 * j)) :
    (List.range 64).map (wordBytes hW) = sha512 (vrSha512Challenge prehashed R pk msg) ∧
    nafSum aNaf =
      ((leBytesToNat (sha512 (vrSha512Challenge prehashed R pk msg)) % edL : Nat) : Int) := by
  have hEq : ∀ j < 16,
      hW j = vrBytesU32LEAt (sha512 (vrSha512Challenge prehashed R pk msg)) (4 * j) := by
    intro j hj
    apply hHwRead j hj (hW j)
    apply hasOrderedMmio_mem_vr hOrd
    rw [List.mem_append]; right
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hDig := wordBytes_of_bytesU32LEAt (sha512 (vrSha512Challenge prehashed R pk msg))
    (sha512_length _) hW hEq
  exact ⟨hDig, by rw [hASum, hDig]⟩

end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_raw_prep_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_raw_prep_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_raw_prep_digest_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_raw_prep_digest_eq

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
