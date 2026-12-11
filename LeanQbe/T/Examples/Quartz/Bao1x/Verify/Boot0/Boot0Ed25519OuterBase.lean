/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519StrausProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Unaligned64

/-!
# Outer-Wrapper Specs, Callee Contracts, & Separation Bridges
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519OuterBase`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` shared public specifications and bridges for `VerifyingKey::verify_prehashed`
(`0x6000_6c72..0x6000_6d02`) and `VerifyingKey::verify_strict` (`0x6001_3816..0x6001_38cc`):
1. `VerifyingKeyRegion` (192-byte `VerifyingKey` layout = 32 B compressed key + 160 B `ExtPoint`).
2. `FirstReturnSteps` & `firstReturnSteps_unique` (deterministic return matching
   `Boot0ValidateSound.NormalReturnSteps`).
3. `VerifyRawRCalcSpec` (exact RFC 8032 / Straus dual-scalar spec matching `StrausProof`).
4. Clean callee contracts (`SigTryFromContract`, `Sha512FinalizeContract`, `VerifyRawContract`,
   `OuterWrapperContracts`), aligned 1-to-1 with `SigTryFromProof`, `CombohashProof`, and
   `StrausProof`.
5. Zero-assumption `stepMemcmp32_v2` (V2 wrapper for `bao1xBoot0_memcmp_correct`), `extPack40`,
   `byteRegionV2_split_at`, and `LayoutPreservingFrame`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

/-! ## 1. Public Specifications & Determinism Helpers -/

/-- Exact 192-byte layout of `ed25519_dalek::VerifyingKey`:
32-byte compressed public key `pkB` at `vkPtr`, followed by the 160-byte `EdwardsPoint`
(`ExtPointRegion`) `(axW, ayW, azW, atW)` at `vkPtr + 32`. -/
@[expose] def VerifyingKeyRegion (vkPtr : BitVec 32) (pkB : Nat → UInt8)
    (axW ayW azW atW : Nat → BitVec 32) : Mem 32 → Prop :=
  (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆ ExtPointRegion (vkPtr + 32#32) axW ayW azW atW

/-- `FirstReturnSteps env n retPc stCall stRet`: `stRet` is the FIRST state along `stCall`'s
deterministic `Boot0Steps` trace with `pc = pc64 retPc`. Directly implied by
`Boot0ValidateSound.NormalReturnSteps`. -/
@[expose] def FirstReturnSteps (env : MmioEnv 32) (n : Nat) (retPc : BitVec 32)
    (stCall stRet : MmioState 32) : Prop :=
  Boot0Steps env n stCall stRet ∧
  stRet.mach.pc = pc64 retPc ∧
  ∀ j < n, ∀ sj, Boot0Steps env j stCall sj → sj.mach.pc ≠ pc64 retPc

theorem firstReturnSteps_unique {env : MmioEnv 32} {n1 n2 : Nat} {retPc : BitVec 32}
    {stCall st1 st2 : MmioState 32}
    (h1 : FirstReturnSteps env n1 retPc stCall st1)
    (h2 : FirstReturnSteps env n2 retPc stCall st2) :
    n1 = n2 ∧ st1 = st2 := by
  by_cases hLt : n1 < n2
  · exact absurd h1.2.1 (h2.2.2 n1 hLt st1 h1.1)
  · by_cases hGt : n2 < n1
    · exact absurd h2.2.1 (h1.2.2 n2 hGt st2 h2.1)
    · have hEq : n1 = n2 := by omega
      subst hEq
      exact ⟨rfl, MmioByteSteps.deterministic h1.1 h2.1⟩

/-- Pure functional RFC 8032 / Straus specification of the 32-byte compressed point `rCalc`
written by `VerifyingKey::verify_raw(outPtr, vkPtr, sigPtr, prehashed, msgPtr, msgLen)`:
there exist valid width-5 NAF representations `hNaf` of the challenge scalar
`h = leBytesToNat (sha512 (domPrefix ++ rBytes ++ pkBytes ++ msg)) % edL` and `sNaf` of
`s = leBytesToNat sBytes`, and start index `i0 < 256` (skipping leading zero digit pairs),
such that `rCalc = edPointEncode (projAsExt (strausLoopSpec hNaf sNaf (-A) B i0 neutral))`. -/
@[expose] def VerifyRawRCalcSpec (prehashed : Bool)
    (pkBytes rBytes sBytes msg : List UInt8) (A : ExtPoint) (rCalc : List UInt8) : Prop :=
  let domPrefix : List UInt8 := if prehashed then ed25519phDom2 1 [] else []
  let h : Nat := leBytesToNat (sha512 (domPrefix ++ rBytes ++ pkBytes ++ msg)) % edL
  let s : Nat := leBytesToNat sBytes
  ∃ (hNaf sNaf : Nat → UInt8) (i0 : Nat),
    i0 < 256 ∧
    (∀ j < 256, naf5ValidDigit (hNaf j)) ∧ nafSum hNaf = (h : Int) ∧
    (∀ j < 256, naf5ValidDigit (sNaf j)) ∧ nafSum sNaf = (s : Int) ∧
    (∀ j, i0 < j → j < 256 → hNaf j = 0 ∧ sNaf j = 0) ∧
    rCalc = edPointEncode
      (projAsExt (strausLoopSpec hNaf sNaf (edPointNeg A) edPointBase i0 edPointNeutral))

/-- Complement memory predicate `F` preserves `Bao1xMmioMemLayout` across arbitrary updates of
the SRAM stack `[spCal, spCal + 4 * totalWords)`. Automatically satisfied whenever `F` holds the
unchanged ROM + non-stack memory of a valid `Bao1xMmioMemLayout` state. -/
@[expose] def LayoutPreservingFrame (spCal : BitVec 32) (totalWords : Nat)
    (F : Mem 32 → Prop) : Prop :=
  ∀ (w : Nat → BitVec 32) (d : Mem 32),
    ((CryptoRegionV2.word spCal totalWords w).asSep ⋆ F) d → Bao1xMmioMemLayout d

theorem edIsSmallOrder_mod_congr {P Q : ExtPoint}
    (hX : P.X % p25519 = Q.X % p25519) (hY : P.Y % p25519 = Q.Y % p25519)
    (hZ : P.Z % p25519 = Q.Z % p25519) : edIsSmallOrder P ↔ edIsSmallOrder Q := by
  unfold edIsSmallOrder edPointMul8
  rw [edPointDouble_mod_congr P Q hX hY hZ]

theorem fe2625Bnd26_of_tight {w : Nat → BitVec 32}
    (h : Fe2625TightBound (fun i : Fin 10 => w i.val)) : Fe2625Bnd (2 ^ 26) w := by
  intro i hi
  have hT := h ⟨i, hi⟩
  dsimp only [Fe2625TightBound] at hT
  split at hT <;> omega

/-! ## 2. Clean Callee Contracts (`try_from`, `Sha512::finalize`, `verify_raw`) -/

/-- Contract for `InternalSignature::try_from` (`0x6001_1c42`, aligned 1-to-1 with
`Boot0Ed25519SigTryFromProof.bao1xBoot0_internalSignature_tryFrom_correct`). -/
structure SigTryFromContract (env : MmioEnv 32) where
  stackWords : Nat
  hStackPos  : 0 < stackWords
  run : ∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase sret pSig ra : BitVec 32)
      (stackW : Nat → BitVec 32) (sretInit sigB : Nat → UInt8),
    st.mach.pc = pc64 PC_SIG_TRY_FROM →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) →
    st.mach.data.regs.get .a0 = sret → st.mach.data.regs.get .a1 = pSig →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    (CryptoRegionV2.word spBase stackWords stackW).Valid →
    spBase.toNat + 4 * stackWords < 2 ^ 32 →
    sret.toNat % 4 = 0 → sret.toNat + 65 < 2 ^ 32 →
    pSig.toNat % 4 = 0 → pSig.toNat + 64 < 2 ^ 32 →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase stackWords stackW).asSep ⋆
      (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆
      (CryptoRegionV2.byte pSig 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) →
    let sList : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (sretOut : Nat → UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase stackWords stackW').asSep ⋆
        (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
        (CryptoRegionV2.byte pSig 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) ∧
      sretOut 0 = (if leBytesToNat sList < edL then 0 else 1) ∧
      (leBytesToNat sList < edL → ∀ i < 64, sretOut (i + 1) = sigB i)

/-- Contract for `Sha512::finalize` (`0x6000_6d02`, aligned with
`Boot0Ed25519CombohashProof.bao1xBoot0_sha512_finalize_correct`). Does NOT force
`st'.mmioLog = st.mmioLog` because `COMBOHASH` MMIO events are emitted. -/
structure Sha512FinalizeContract (env : MmioEnv 32) where
  stackWords  : Nat
  hStackPos   : 0 < stackWords
  hasherValid : (Nat → BitVec 32) → List UInt8 → Prop
  run : ∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase hasherPtr outPtr ra : BitVec 32)
      (stackW hasherW outW : Nat → BitVec 32) (payload : List UInt8),
    Bao1xMmioMemLayout st.mach.data.dmem →
    hasherValid hasherW payload →
    st.mach.pc = pc64 0x6000_6d02#32 →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) →
    st.mach.data.regs.get .a0 = outPtr → st.mach.data.regs.get .a1 = hasherPtr →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    spBase.toNat % 4 = 0 → InSramSpan spBase (4 * stackWords) →
    hasherPtr.toNat % 4 = 0 → InSramSpan hasherPtr 168 →
    outPtr.toNat % 4 = 0 → InSramSpan outPtr 64 →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase stackWords stackW).asSep ⋆
      (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
      (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' hasherW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase stackWords stackW').asSep ⋆
        (CryptoRegionV2.word hasherPtr 42 hasherW').asSep ⋆
        (CryptoRegionV2.byte outPtr 64 (fun i => (sha512 payload).getD i 0)).asSep ⋆ frame)

/-- Contract for `VerifyingKey::verify_raw` (`0x6001_2cfe`, composing top-half SHA-512/Scalar/NAF
prep with `Boot0Ed25519StrausProof.bao1xBoot0_verify_raw_straus_compress_correct`). Emits
`COMBOHASH` MMIO events, so `st'.mmioLog` is unconstrained. -/
structure VerifyRawContract (env : MmioEnv 32) where
  stackWords : Nat
  hStackPos  : 0 < stackWords
  run : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut vkPtr sigPtr msgPtr ra : BitVec 32) (prehashed : Bool)
      (stackW outInit axW ayW azW atW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
      (msg : List UInt8) (A : ExtPoint),
    Bao1xMmioMemLayout st.mach.data.dmem →
    st.mach.pc = pc64 PC_VERIFY_RAW →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) →
    st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = vkPtr →
    st.mach.data.regs.get .a2 = sigPtr →
    st.mach.data.regs.get .a3 = (if prehashed then 1#32 else 0#32) →
    st.mach.data.regs.get .a4 = msgPtr →
    st.mach.data.regs.get .a5 = BitVec.ofNat 32 msg.length →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    spBase.toNat % 4 = 0 → InSramSpan spBase (4 * stackWords) →
    pOut.toNat % 4 = 0 → InSramSpan pOut 32 →
    vkPtr.toNat % 4 = 0 → vkPtr.toNat + 192 < 2 ^ 32 →
    sigPtr.toNat % 4 = 0 → InSramSpan sigPtr 64 →
    msg.length < 2 ^ 32 → msgPtr.toNat + msg.length < 2 ^ 32 →
    Fe2625Bnd (2 ^ 26) axW → Fe2625Bnd (2 ^ 26) ayW →
    Fe2625Bnd (2 ^ 26) azW → Fe2625Bnd (2 ^ 26) atW →
    feVal axW % p25519 = A.X % p25519 → feVal ayW % p25519 = A.Y % p25519 →
    feVal azW % p25519 = A.Z % p25519 → feVal atW % p25519 = A.T % p25519 →
    let sList : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    leBytesToNat sList < edL →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase stackWords stackW).asSep ⋆
      (CryptoRegionV2.word pOut 8 outInit).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (rCalcB : Nat → UInt8),
      Boot0Steps env k st st' ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase stackWords stackW').asSep ⋆
        (CryptoRegionV2.byte pOut 32 rCalcB).asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame) ∧
      VerifyRawRCalcSpec prehashed ((List.range 32).map pkB) ((List.range 32).map sigB)
        sList msg A ((List.range 32).map rCalcB)

/-- Bundled contracts for `VerifyingKey::verify_prehashed` and `VerifyingKey::verify_strict`.
All other callees (`memcpy` aligned & unaligned 64 B, `memcmp` 32 B, `decompress`, and
`bao1xBoot0_ed_is_small_order_zeroAssump`) are discharged with ZERO assumptions directly via
verified `Boot0Steps` theorems! -/
structure OuterWrapperContracts (env : MmioEnv 32) where
  tryFrom   : SigTryFromContract env
  finalize  : Sha512FinalizeContract env
  verifyRaw : VerifyRawContract env

/-! ## 3. Separation, Address, & `memcmp` Bridges -/

theorem bv32_add_ofNat_toNat_ow {a : BitVec 32} {i : Nat} (hNW : a.toNat + i < 2 ^ 32) :
    (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),
      Nat.mod_eq_of_lt hNW]

/-- Pack four 10-word field-element limb arrays into one 40-word array matching `ExtPointRegion`. -/
@[expose] def extPack40 (xW yW zW tW : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  if i < 10 then xW i else if i < 20 then yW (i - 10)
  else if i < 30 then zW (i - 20) else tW (i - 30)

theorem extPointRegion_eq_pack40 (base : BitVec 32) (xW yW zW tW : Nat → BitVec 32) :
    ExtPointRegion base xW yW zW tW =
      (CryptoRegionV2.word base 40 (extPack40 xW yW zW tW)).asSep := by
  unfold ExtPointRegion
  rw [wordRegionV2_split_at base 10 30 _ (by decide),
      wordRegionV2_split_at (base + BitVec.ofNat 32 (4 * 10)) 10 20 _ (by decide),
      wordRegionV2_split_at
        ((base + BitVec.ofNat 32 (4 * 10)) + BitVec.ofNat 32 (4 * 10)) 10 10 _ (by decide)]
  have h1 : base + BitVec.ofNat 32 (4 * 10) = base + 40#32 := rfl
  have h2 : (base + 40#32) + BitVec.ofNat 32 (4 * 10) = base + 80#32 := by
    rw [BitVec.add_assoc]; rfl
  have h3 : (base + 80#32) + BitVec.ofNat 32 (4 * 10) = base + 120#32 := by
    rw [BitVec.add_assoc]; rfl
  rw [h1, h2, h3,
      wordRegionV2_congr base 10 (extPack40 xW yW zW tW) xW
        (fun i hi => by simp [extPack40, hi]),
      wordRegionV2_congr (base + 40#32) 10 (fun i => extPack40 xW yW zW tW (10 + i)) yW
        (fun i hi => by
          dsimp only [extPack40]
          simp [show ¬(10 + i < 10) by omega, show 10 + i < 20 by omega]),
      wordRegionV2_congr (base + 80#32) 10 (fun i => extPack40 xW yW zW tW (10 + (10 + i))) zW
        (fun i hi => by
          dsimp only [extPack40]
          simp [show ¬(10 + (10 + i) < 10) by omega, show ¬(10 + (10 + i) < 20) by omega,
                show 10 + (10 + i) < 30 by omega]; congr 1; omega),
      wordRegionV2_congr (base + 120#32) 10
        (fun i => extPack40 xW yW zW tW (10 + (10 + (10 + i)))) tW
        (fun i hi => by
          dsimp only [extPack40]
          simp [show ¬(10 + (10 + (10 + i)) < 10) by omega,
                show ¬(10 + (10 + (10 + i)) < 20) by omega,
                show ¬(10 + (10 + (10 + i)) < 30) by omega]; congr 1; omega)]
  ac_rfl

theorem list_range_map_eq_iff {α : Type} {n : Nat} {f g : Nat → α} :
    (List.range n).map f = (List.range n).map g ↔ ∀ i < n, f i = g i := by
  constructor
  · intro h i hi
    have hL := congrArg (fun l => l[i]?) h
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at hL
    exact hL
  · intro h; apply List.map_congr_left; intro i hi; exact h i (List.mem_range.mp hi)

theorem bv32_zero_ult_false_iff (x : BitVec 32) :
    ((0#32 : BitVec 32).ult x = false) ↔ x = 0#32 := by
  rw [BitVec.ult, show (0#32 : BitVec 32).toNat = 0 from rfl]
  constructor
  · intro h
    cases Nat.eq_zero_or_pos x.toNat with
    | inl h0 => exact BitVec.eq_of_toNat_eq h0
    | inr hPos => rw [decide_eq_true hPos] at h; cases h
  · intro h; subst h; rfl

theorem bv32_sltu_zero_cases (x : BitVec 32) :
    (if (0#32 : BitVec 32).ult x then 1#32 else 0#32) = 0#32 ∨
    (if (0#32 : BitVec 32).ult x then 1#32 else 0#32) = 1#32 := by
  cases (0#32 : BitVec 32).ult x <;> simp

theorem bv32_sltu_zero_eq_zero_iff (x : BitVec 32) :
    ((if (0#32 : BitVec 32).ult x then 1#32 else 0#32) = 0#32) ↔ x = 0#32 := by
  cases h : (0#32 : BitVec 32).ult x with
  | false => simp [(bv32_zero_ult_false_iff x).mp h]
  | true =>
    simp only [↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide, false_iff]
    intro hx; subst hx; exact Bool.noConfusion h

/-- Zero-assumption V2 wrapper for `Boot0Ed25519CodeProof.bao1xBoot0_memcmp_correct` (`n = 32`). -/
theorem stepMemcmp32_v2 (env : MmioEnv 32) (st : MmioState 32) (frame : Mem 32 → Prop)
    (p1 p2 ra : BitVec 32) (b1 b2 : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_MEMCMP)
    (hA0 : st.mach.data.regs.get .a0 = p1) (hA1 : st.mach.data.regs.get .a1 = p2)
    (hA2 : st.mach.data.regs.get .a2 = 32#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hP1W : p1.toNat + 32 ≤ 2 ^ 32) (hP2W : p2.toNat + 32 ≤ 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.byte p1 32 b1).asSep ⋆ (CryptoRegionV2.byte p2 32 b2).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.byte p1 32 b1).asSep ⋆ (CryptoRegionV2.byte p2 32 b2).asSep ⋆ frame) ∧
      (st'.mach.data.regs.get .a0 = 0#32 ↔ ∀ i < 32, b1 i = b2 i) := by
  let d0 : CryptoRegion := .byte p1 0 (fun _ => 0)
  have hD0Sep : d0.asSep ⋆ (CryptoRegion.byte p1 32 b1).asSep =
      (CryptoRegionV2.byte p1 32 b1).asSep := by
    have hSep := Mem.At_append_sep ([] : List UInt8) ((List.range 32).map b1) p1 (by simp)
    simp only [List.nil_append, List.length_nil, BitVec.add_zero] at hSep
    exact hSep.symm
  have hM1 : (CryptoMem.mk d0 (.byte p1 32 b1) (.byte p2 32 b2)).Matches frame
      st.mach.data.dmem := by
    refine ⟨by dsimp only [d0, CryptoRegion.Valid]; omega, hP1W, hP2W, ?_⟩
    change st.mach.data.dmem =⋆
      d0.asSep ⋆ (CryptoRegion.byte p1 32 b1).asSep ⋆ (CryptoRegion.byte p2 32 b2).asSep ⋆ frame
    rw [hD0Sep]; exact hMem
  obtain ⟨k, st', hB, hL, hPc', hSp', hM', hIff⟩ :=
    bao1xBoot0_memcmp_correct env st frame d0 p1 p2 32 b1 b2 ra (by decide)
      hPc hA0 hA1 hA2 hRa hRaAl hM1
  refine ⟨k, st', hB, hL, hPc', hSp', ?_, hIff⟩
  have hm := hM'.2.2.2
  change st'.mach.data.dmem =⋆
    d0.asSep ⋆ (CryptoRegion.byte p1 32 b1).asSep ⋆ (CryptoRegion.byte p2 32 b2).asSep ⋆ frame at hm
  rw [hD0Sep] at hm; exact hm

theorem inSramSpan_sub {p : BitVec 32} {n off len : Nat} (h : InSramSpan p n)
    (hFit : off + len ≤ n) : InSramSpan (p + BitVec.ofNat 32 off) len := by
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hTo : (p + BitVec.ofNat 32 off).toNat = p.toNat + off :=
    bv32_add_ofNat_toNat_ow (by have := h.2; omega)
  exact ⟨by have := h.1; omega, by have := h.2; omega⟩

theorem word_valid_of_sram {p : BitVec 32} {n : Nat} {w : Nat → BitVec 32}
    (hAl : p.toNat % 4 = 0) (hSram : InSramSpan p (4 * n)) :
    (CryptoRegionV2.word p n w).Valid := by
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  exact ⟨hAl, by have := hSram.2; omega⟩

theorem add_mod4_of_mod4 {p : BitVec 32} {off : Nat} (hAl : p.toNat % 4 = 0)
    (hOff4 : off % 4 = 0) (hNW : p.toNat + off < 2 ^ 32) :
    (p + BitVec.ofNat 32 off).toNat % 4 = 0 := by
  rw [bv32_add_ofNat_toNat_ow hNW]; omega

theorem sram_top_lt_pow32_ow : SRAM_TOP.toNat < 2 ^ 32 := by decide

theorem wordRegionV2_glue2 (base : BitVec 32) (n1 n2 : Nat) (w1 w2 : Nat → BitVec 32)
    (hWrap : 4 * (n1 + n2) ≤ 2 ^ 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word base n1 w1).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
      (CryptoRegionV2.word base (n1 + n2) w).asSep := by
  let w : Nat → BitVec 32 := fun i => if i < n1 then w1 i else w2 (i - n1)
  refine ⟨w, ?_⟩
  rw [wordRegionV2_split_at base n1 n2 w hWrap,
      wordRegionV2_congr base n1 w1 w (fun i hi => by simp [w, hi]),
      wordRegionV2_congr (base + BitVec.ofNat 32 (4 * n1)) n2 w2 (fun i => w (n1 + i))
        (fun i _ => by simp [w, show ¬(n1 + i < n1) by omega])]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
