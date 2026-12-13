/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Cert
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Mode-V Zero-SFI `Wp`-Driven JIT Certificate & `SoundInterp` (`Accel/JitWp/Cert`)

Architecture-free (`0` `Amd64`/`Arm64` imports, `<= std3`) generic certificate layer for zero-SFI,
zero-fuel `Wp`-driven JIT backends (`JitWpX64`, `JitWpA64`):
1. `jitWpDom_of_modCallSpec`: every `ModCallSpec m (encodeBytesU8 inBs) scrLen Q` automatically
   satisfies `jitWpDom m inBs scrLen #[inBs] = true` (zero extra side-conditions!).
2. `JitWpBackend`: minimal arch-parametric interface (`arch`, `sem`, `fits`, `compileMod`,
   `compile_ok`, `compile_arch_entry`, `spec_wp`).
3. `JitWpBackend.Dom`: `∃ m, decodeMod0 prog = some m ∧ B.fits m` — **zero fuel cap** (handles
   arbitrarily long halting computations, even `> 2^64` steps!).
4. `JitWpBackend.returns_eq_evalFuelFree`, `JitWpBackend.toSoundInterp : Det.SoundInterp`,
   `JitWpBackend.interp_eq_evalFuelFree`, and two-stage C0 composition
   `JitWpBackend.emitC0_wp_returns_eq_evalFuelFree`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWp

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon

/-! ## 1. Automatic Domain Satisfaction from `ModCallSpec` / `initState` -/

public theorem headerOk_bounds {m : FlatMod0} (hh : headerOk m = true) :
    m.outLen ≤ maxBufLen ∧ m.maxDepth ≤ maxAllowedDepth ∧
    ∃ fn0 rest, m.fns = fn0 :: rest ∧ fn0.numArgs = abiNumArgs ∧
      abiNumArgs ≤ fn0.numRegs ∧ fnsRegsOk m.fns = true := by
  unfold headerOk at hh
  cases hfs : m.fns with
  | nil => rw [hfs] at hh; cases hh
  | cons fn0 rest =>
    rw [hfs] at hh
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hh
    exact ⟨hh.1.1.1.1, hh.1.1.1.2, fn0, rest, rfl, hh.1.1.2, hh.1.2, hh.2⟩

public theorem initState_bounds {m : FlatMod0} {inBuf scrLen : Nat} {st0 : ExecState} {inLen : Nat}
    (hinit : initState m inBuf scrLen = some (st0, inLen)) :
    headerOk m = true ∧
    sizedBytesLen? inBuf = some inLen ∧
    inLen ≤ maxBufLen ∧
    inLen + m.outLen + scrLen ≤ maxArenaLen := by
  unfold initState at hinit
  cases hh : headerOk m with
  | false => rw [hh] at hinit; cases hinit
  | true =>
    rw [hh] at hinit; dsimp only at hinit
    cases hfs : m.fns with
    | nil => rw [hfs] at hinit; cases hinit
    | cons fn0 rest =>
      rw [hfs] at hinit
      cases hsz : sizedBytesLen? inBuf with
      | none => rw [hsz] at hinit; cases hinit
      | some iL =>
        rw [hsz] at hinit; dsimp only at hinit
        cases hc : (Nat.ble iL maxBufLen && Nat.ble (iL + m.outLen + scrLen) maxArenaLen) with
        | false => rw [hc] at hinit; cases hinit
        | true =>
          rw [hc] at hinit; cases hinit
          simp only [Bool.and_eq_true, Nat.ble_eq] at hc
          exact ⟨rfl, rfl, hc.1, hc.2⟩

public theorem jitWpDom_of_bounds {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    (_hinLe : inBs.length ≤ maxBufLen)
    (harenaLe : inBs.length + m.outLen + scrLen ≤ maxArenaLen)
    (hmdLe : m.maxDepth ≤ maxAllowedDepth) :
    jitWpDom m inBs scrLen #[inBs] = true := by
  simp only [jitWpDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · unfold NativeAbi.wellFormed NativeAbi.outsWellFormed jitWpAbi NativeAbi.ofArgs
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simp, by simp, ?_⟩
    simp
  · simp only [jitWpAbi, NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    unfold jitWpFrameBufBytes jitWpFrameBufWords
    dsimp only [jitWpFrameWords, jitFrameWords, maxBufLen, maxArenaLen, maxAllowedDepth,
      maxNativeArenaBytes] at harenaLe hmdLe ⊢
    omega

public theorem jitWpDom_of_modCallSpec {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {Q : Nat × Nat → Prop} (hwp : ModCallSpec m (encodeBytesU8 inBs) scrLen Q) :
    headerOk m = true ∧ jitWpDom m inBs scrLen #[inBs] = true := by
  obtain ⟨st0, inLen, hinit, _⟩ := hwp
  obtain ⟨hh, hsz, hiLe, harenaLe⟩ := initState_bounds hinit
  have hlenEq : inBs.length = inLen := by
    have h1 : sizedBytesLen? (encodeBytesU8 inBs) = some inBs.length := by
      rw [encodeBytesU8_eq_native]
      exact (sizedBytesLen?_iff_native.mpr ⟨by
        have hi := (sizedBytesLen?_iff_native.mp hsz).2.2
        have hlen := (sizedBytesLen?_iff_native.mp hsz).1
        have h2 := LeanQbe.T.Native.decodeBytes_encodeBytes inBs
        have h3 : (LeanQbe.T.Native.decodeBytes (encodeBytesU8 inBs)).length = inLen := by
          rw [LeanQbe.T.Native.decodeBytes_length, hi]
        rw [encodeBytesU8_eq_native, h2] at h3
        omega,
        LeanQbe.T.Native.isEncodedBytes_encodeBytes inBs,
        by
          have h2 := LeanQbe.T.Native.decodeBytes_encodeBytes inBs
          have := LeanQbe.T.Native.decodeBytes_length (LeanQbe.T.Native.encodeBytes inBs)
          rw [h2] at this; exact this.symm⟩)
    exact Option.some.inj (h1.symm.trans hsz)
  have hmdLe := (headerOk_bounds hh).2.1
  exact ⟨hh, jitWpDom_of_bounds (hlenEq ▸ hiLe) (hlenEq ▸ harenaLe) hmdLe⟩

/-! ## 2. Arch-Parametric Zero-SFI `Wp`-Driven Backend Interface (`JitWpBackend`) -/

/-- Arch-parametric zero-SFI, zero-fuel `Wp`-driven `LQB0` JIT backend interface (instantiated
once by `JitWpX64` and once by `JitWpA64`). -/
public structure JitWpBackend where
  arch : NativeArch
  sem : NativeSem
  fits : FlatMod0 → Prop
  compileMod : FlatMod0 → Except String CodeImage
  compile_ok : ∀ {m : FlatMod0}, headerOk m = true → fits m → ∃ img, compileMod m = .ok img
  compile_arch_entry : ∀ {m : FlatMod0} {img : CodeImage},
    compileMod m = .ok img → img.arch = arch ∧ img.entries = [(jitWpEntrySym, 0)]
  spec_wp : ∀ {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {Q : Nat × Nat → Prop} {img : CodeImage},
    compileMod m = .ok img →
    ModCallSpec m (encodeBytesU8 inBs) scrLen Q →
    img.Spec sem (jitWpDom m inBs scrLen) jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth)
      (fun _ obs => JitWpPost m inBs scrLen Q obs)

/-- Reconstruct a `CodeImage` from raw emitted bytes under backend `B.arch`. -/
@[expose] public def JitWpBackend.mkCodeImage (B : JitWpBackend) (bs : List UInt8) : CodeImage where
  arch := B.arch
  text := ByteArray.mk ⟨bs⟩
  entries := [(jitWpEntrySym, 0)]

/-- Supported domain of a Mode-V `Wp`-driven JIT backend `B`: EVERY decodable `LQB0` module whose
zero-SFI lowering fits within the branch window `B.fits m` — with **ZERO fuel cap**! -/
@[expose] public def JitWpBackend.Dom (B : JitWpBackend) (prog _inBuf _scrLen : Nat) : Prop :=
  ∃ m, decodeMod0 prog = some m ∧ B.fits m

public theorem JitWpBackend.compileMod_shape (B : JitWpBackend) {m : FlatMod0} {img : CodeImage}
    (h : B.compileMod m = .ok img) :
    img = B.mkCodeImage img.text.toList := by
  obtain ⟨ha, he⟩ := B.compile_arch_entry h
  cases img with
  | mk arch text entries =>
    cases text with
    | mk data =>
      dsimp only [JitWpBackend.mkCodeImage] at ha he ⊢
      rw [ha, he, byteArray_toList_eq_data_toList]

public theorem JitWpBackend.returns_sound (B : JitWpBackend)
    {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat} {Q : Nat × Nat → Prop}
    {img : CodeImage} {obs : NativeObs}
    (hcomp : B.compileMod m = .ok img)
    (hwp : ModCallSpec m (encodeBytesU8 inBs) scrLen Q)
    (hret : img.Returns B.sem jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth) #[inBs] obs) :
    JitWpPost m inBs scrLen Q obs :=
  CodeImage.post_of_returns (B.spec_wp hcomp hwp) (jitWpDom_of_modCallSpec hwp).2 hret

public theorem JitWpBackend.exists_returns (B : JitWpBackend)
    {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat} {Q : Nat × Nat → Prop}
    {img : CodeImage}
    (hcomp : B.compileMod m = .ok img)
    (hwp : ModCallSpec m (encodeBytesU8 inBs) scrLen Q) :
    ∃ obs,
      img.Returns B.sem jitWpEntrySym
        (jitWpAbi inBs.length m.outLen scrLen m.maxDepth) #[inBs] obs ∧
      JitWpPost m inBs scrLen Q obs :=
  CodeImage.exists_returns_of_spec (B.spec_wp hcomp hwp) (jitWpDom_of_modCallSpec hwp).2

/-- **Direct Mode-V `evalFuelFree` Agreement (`<= std3`, zero SFI, zero fuel):**
Whenever `CallSafe prog (encodeBytesU8 inBs) scrLen` holds and `B.compileMod m = .ok img`, EVERY
conforming native `byteSem` run of the zero-SFI image returns `evalFuelFree` bit-for-bit! -/
public theorem JitWpBackend.returns_eq_evalFuelFree (B : JitWpBackend)
    {prog : Nat} {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {img : CodeImage} {obs : NativeObs}
    (hdec : decodeMod0 prog = some m)
    (hcomp : B.compileMod m = .ok img)
    (hsafe : CallSafe prog (encodeBytesU8 inBs) scrLen)
    (hret : img.Returns B.sem jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth) #[inBs] obs) :
    decodeJitWpOk inBs.length m.outLen obs =
      evalFuelFree prog (encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok prog (encodeBytesU8 inBs) scrLen).mp hsafe) := by
  let hpow := (callSafe_iff_exists_pow2_ok prog (encodeBytesU8 inBs) scrLen).mp hsafe
  have hspec : CallSpec prog (encodeBytesU8 inBs) scrLen
      (Eq (evalFuelFree prog (encodeBytesU8 inBs) scrLen hpow)) := by
    obtain ⟨e, he⟩ := evalFuelFree_ok_witness prog (encodeBytesU8 inBs) scrLen hpow
    exact runSafeLqb0_complete he
  obtain ⟨m', hdec', hmodSpec⟩ := hspec
  have hmEq : m' = m := Option.some.inj (hdec'.symm.trans hdec)
  subst hmEq
  have hpost := B.returns_sound hcomp hmodSpec hret
  exact hpost.2.2.symm

/-! ## 3. Direct Fuel-Free `Det.SoundInterp` Plug-In (Zero Fuel Cap!) -/

public theorem callSafe_inBuf_encoded {prog inBuf scrLen : Nat}
    (hsafe : CallSafe prog inBuf scrLen) :
    ∃ m, decodeMod0 prog = some m ∧
      headerOk m = true ∧
      encodeBytesU8 (LeanQbe.T.Native.decodeBytes inBuf) = inBuf ∧
      ModCallSpec m (encodeBytesU8 (LeanQbe.T.Native.decodeBytes inBuf)) scrLen
        (fun _ => True) := by
  obtain ⟨m, hdec, st0, inLen, hinit, hwp⟩ := hsafe
  obtain ⟨hh, hsz, _, _⟩ := initState_bounds hinit
  have henc := encodeBytesU8_decodeBytes (sizedBytesLen?_iff_native.mp hsz).2.1
  refine ⟨m, hdec, hh, henc, ?_⟩
  rw [henc]
  exact ⟨st0, inLen, hinit, hwp⟩

/-- Package any zero-SFI, zero-fuel `JitWpBackend` directly as a fuel-free `LK-S0` `SoundInterp`
(with ZERO `< 2^63` fuel cap!). -/
@[expose] public noncomputable def JitWpBackend.toSoundInterp (B : JitWpBackend) : SoundInterp where
  Dom := B.Dom
  run prog inBuf scrLen hsafe hdom :=
    let hinfo := callSafe_inBuf_encoded hsafe
    let m := Classical.choose hinfo
    let hm := Classical.choose_spec hinfo
    let inBs := LeanQbe.T.Native.decodeBytes inBuf
    let hfit : B.fits m := by
      obtain ⟨m', hdec', hfit'⟩ := hdom
      have heq : m' = m := Option.some.inj (hdec'.symm.trans hm.1)
      exact heq ▸ hfit'
    let himgEx := B.compile_ok hm.2.1 hfit
    let img := Classical.choose himgEx
    let hcomp := Classical.choose_spec himgEx
    let hretEx := B.exists_returns hcomp hm.2.2.2
    let obs := Classical.choose hretEx
    decodeJitWpOk inBs.length m.outLen obs
  sound prog inBuf scrLen hsafe hdom Q hspec := by
    dsimp only
    let hinfo := callSafe_inBuf_encoded hsafe
    let m := Classical.choose hinfo
    have hm := Classical.choose_spec hinfo
    let inBs := LeanQbe.T.Native.decodeBytes inBuf
    have hfit : B.fits m := by
      obtain ⟨m', hdec', hfit'⟩ := hdom
      have heq : m' = m := Option.some.inj (hdec'.symm.trans hm.1)
      exact heq ▸ hfit'
    let himgEx := B.compile_ok hm.2.1 hfit
    let img := Classical.choose himgEx
    have hcomp := Classical.choose_spec himgEx
    let hretEx := B.exists_returns hcomp hm.2.2.2
    let obs := Classical.choose hretEx
    have hobs := Classical.choose_spec hretEx
    obtain ⟨m', hdec', hmodQ⟩ := hspec
    have hmEq : m' = m := Option.some.inj (hdec'.symm.trans hm.1)
    subst hmEq
    have hmodQ' : ModCallSpec m (encodeBytesU8 inBs) scrLen Q := by
      rw [hm.2.2.1]; exact hmodQ
    exact (B.returns_sound hcomp hmodQ' hobs.1).2.2

/-- Every Mode-V zero-SFI `JitWpBackend` agrees identically with `evalFuelFree` on `B.Dom`! -/
public theorem JitWpBackend.interp_eq_evalFuelFree (B : JitWpBackend)
    (prog inBuf scrLen : Nat) (hsafe : CallSafe prog inBuf scrLen)
    (hdom : B.Dom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      B.toSoundInterp.run prog inBuf scrLen hsafe hdom :=
  refInterp_eq_soundInterp B.toSoundInterp prog inBuf scrLen hsafe hdom

/-! ## 4. Two-Stage Zero-SFI C0 Emitter Composition -/

/-- Two-stage Stage-T2 zero-SFI execution soundness: whenever a verified zero-SFI C0 emitter
returns `rc = emitStatusOk` on `progBs` and `CallSafe` holds, running the emitted bytes directly
under `(meta_.effOutLen, meta_.effMaxDepth)` agrees bit-for-bit with `evalFuelFree`! -/
public theorem JitWpBackend.emitC0_wp_returns_eq_evalFuelFree (B : JitWpBackend)
    {progBs outBs' inBs : List UInt8} {cap rc scrLen : Nat}
    {meta_ : JitEmitMeta} {obs : NativeObs}
    (hrel : JitWpEmitMetaRelOf B.compileMod progBs cap rc meta_ outBs')
    (hrc : rc = emitStatusOk)
    (hsafe : CallSafe (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen)
    (hret : (B.mkCodeImage (outBs'.take meta_.totalBytes)).Returns B.sem jitWpEntrySym
      (jitWpAbi inBs.length meta_.effOutLen scrLen meta_.effMaxDepth) #[inBs] obs) :
    decodeJitWpOk inBs.length meta_.effOutLen obs =
      evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok _ _ _).mp hsafe) := by
  obtain ⟨m, hdec, hmod⟩ := hsafe
  have hh := (jitWpDom_of_modCallSpec hmod).1
  unfold JitWpEmitMetaRelOf at hrel
  rw [hdec] at hrel
  simp only [hh, ↓reduceIte] at hrel
  obtain ⟨hout, hdep, _, hmatch⟩ := hrel
  cases hcomp : B.compileMod m with
  | error e =>
    rw [hcomp, hrc] at hmatch
    simp [emitStatusOk, emitStatusCodeTooLarge] at hmatch
  | ok img =>
    rw [hcomp] at hmatch
    obtain ⟨htot, hif⟩ := hmatch
    by_cases hle : img.text.size ≤ cap
    · simp only [hle, ↓reduceIte] at hif
      obtain ⟨_, htake⟩ := hif
      have hImgEq : B.mkCodeImage (outBs'.take meta_.totalBytes) = img := by
        rw [htot, htake]
        exact (B.compileMod_shape hcomp).symm
      rw [hImgEq, hout, hdep] at hret
      rw [hout]
      exact B.returns_eq_evalFuelFree hdec hcomp ⟨m, hdec, hmod⟩ hret
    · simp only [hle, ↓reduceIte] at hif
      rw [hrc] at hif
      simp [emitStatusOk, emitStatusOutTooSmall] at hif

/-! ## 5. `<= std3` Axiom Hygiene Audit -/

private theorem jitWp_std3_bundle : True := by
  let _ := @headerOk_bounds
  let _ := @initState_bounds
  let _ := @jitWpDom_of_bounds
  let _ := @jitWpDom_of_modCallSpec
  let _ := @JitWpBackend.compileMod_shape
  let _ := @JitWpBackend.returns_sound
  let _ := @JitWpBackend.exists_returns
  let _ := @JitWpBackend.returns_eq_evalFuelFree
  let _ := @JitWpBackend.toSoundInterp
  let _ := @JitWpBackend.interp_eq_evalFuelFree
  let _ := @JitWpBackend.emitC0_wp_returns_eq_evalFuelFree
  trivial

#assert_std3 jitWp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Accel.JitWp
