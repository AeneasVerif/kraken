/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsRun
public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Option J-A AArch64 Direct JIT Certificate & `SoundInterp` Plug-In (`JitA64.Cert`)

Assembles the closed LeanKernel JIT Milestone 2 (Option J-A: Direct Verified AArch64
`LQB0 -> sfiWrap -> MachineBytes` JIT, zero `ImageCheck`, zero QBE IR) certificate bundle:
1. `jitCompileLqb0_ok` & `jitCompileLqb0_spec_fuel`: direct wire-encoded `SizedBytes` `LQB0`
   compilation and `Arm64.Native.byteSem` specification (referencing `Lqb0.lqb0Magic` symbolically
   via `decodeMod0`).
2. `JitA64Dom` & `jitA64Interp : Det.SoundInterp`: fuel-free `LK-S0` `SoundInterp` plug-in backed
   directly by `Arm64.Native.byteSem` (`jitCompileMod_ok`, `jitCompileMod_exists_returns`,
   `jitCompileMod_returns_sound`), proved equal to `evalFuelFree` via
   `Det.refInterp_eq_soundInterp`.
3. Closed `JitA64Cert` bundle, witness `jitA64Cert`, and `#assert_std3` kernel axiom audits.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel

/-! ## 1. `SizedBytes` & `sfiWrap` Header Preservation Helpers -/

public theorem encodeBytesU8_eq_native (bs : List UInt8) :
    encodeBytesU8 bs = LeanQbe.T.Native.encodeBytes bs :=
  encodeBytesNat_eq_native bs

public theorem encodeBytesU8_decodeBytes {n : Nat} (h : LeanQbe.T.Native.IsEncodedBytes n) :
    encodeBytesU8 (LeanQbe.T.Native.decodeBytes n) = n := by
  rw [encodeBytesU8_eq_native, LeanQbe.T.Native.encodeBytes_decodeBytes h]

private theorem sfiWrap_header_eq {p : FlatMod0} (hh : headerOk p = true) :
    (sfiWrap p).outLen = p.outLen ∧ (sfiWrap p).maxDepth = p.maxDepth := by
  unfold sfiWrap
  by_cases hm : moduleOkBool p = true
  · simp [hm]
  · simp [hm, hh, wrapMod0]

private theorem jitDomBase_of_fit {inBs : List UInt8} {outLen scrLen maxDepth : Nat}
    (hfit : inBs.length + (inBs.length + outLen + scrLen) + jitFrameBufBytes maxDepth ≤
      maxNativeArenaBytes) :
    jitDomBase inBs.length outLen scrLen maxDepth #[inBs] = true := by
  simp only [jitDomBase, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · unfold NativeAbi.wellFormed NativeAbi.outsWellFormed jitAbi NativeAbi.ofArgs
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simp, ?_, ?_⟩
    · simp
    · have h8 : 8 ≤ jitFrameBufBytes maxDepth := by
        unfold jitFrameBufBytes jitFrameBufWords
        dsimp only [jitFrameHdrWords, jitFrameWords]; omega
      simp [h8]
  · simp only [jitAbi, NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

public theorem jitA64_call_params_of_ok {prog inBuf scrLen fuel : Nat} {out : Nat × Nat}
    (hrun : runSafeLqb0 prog inBuf scrLen fuel = .ok out) :
    ∃ p : FlatMod0,
      let inBs := LeanQbe.T.Native.decodeBytes inBuf
      decodeMod0 prog = some p ∧
      encodeBytesU8 inBs = inBuf ∧
      runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
      jitFuelDom p inBs.length scrLen (2 * fuel) #[inBs] = true := by
  unfold runSafeLqb0 at hrun
  cases hdec : decodeMod0 prog with
  | none => rw [hdec] at hrun; cases hrun
  | some p =>
    rw [hdec] at hrun; dsimp only at hrun
    have hrunP : runSafeMod0 p inBuf scrLen fuel = .ok out := hrun
    unfold runSafeMod0 at hrun
    cases hinit : initState p inBuf scrLen with
    | none => rw [hinit] at hrun; cases hrun
    | some pair =>
      rcases pair with ⟨st0, inLen⟩
      have hhok : headerOk p = true := by
        unfold initState at hinit
        cases hh : headerOk p with
        | false => rw [hh] at hinit; cases hinit
        | true => rfl
      have hinInfo : sizedBytesLen? inBuf = some inLen ∧
          inLen ≤ maxBufLen ∧ inLen + p.outLen + scrLen ≤ maxArenaLen := by
        unfold initState at hinit
        rw [hhok] at hinit; dsimp only at hinit
        cases hfl : p.fns with
        | nil => rw [hfl] at hinit; cases hinit
        | cons fn0 rest =>
          rw [hfl] at hinit
          cases hs : sizedBytesLen? inBuf with
          | none => rw [hs] at hinit; cases hinit
          | some iL =>
            rw [hs] at hinit; dsimp only at hinit
            cases hc : (Nat.ble iL maxBufLen && Nat.ble (iL + p.outLen + scrLen) maxArenaLen) with
            | false => rw [hc] at hinit; cases hinit
            | true =>
              rw [hc] at hinit; cases hinit
              simp only [Bool.and_eq_true, Nat.ble_eq] at hc
              exact ⟨rfl, hc.1, hc.2⟩
      obtain ⟨hiSz, hiLe, harenaLe⟩ := hinInfo
      obtain ⟨_, hiEnc, hiLen⟩ := sizedBytesLen?_iff_native.mp hiSz
      have hmdLe : p.maxDepth ≤ maxAllowedDepth := by
        unfold headerOk at hhok
        cases hfl : p.fns with
        | nil => rw [hfl] at hhok; cases hhok
        | cons fn0 rest =>
          rw [hfl] at hhok
          simp only [Bool.and_eq_true, Nat.ble_eq] at hhok
          exact hhok.1.1.1.2
      have hwrapHdr := sfiWrap_header_eq hhok
      let inBs := LeanQbe.T.Native.decodeBytes inBuf
      have hinBsEnc : encodeBytesU8 inBs = inBuf := encodeBytesU8_decodeBytes hiEnc
      have hinBsLen : inBs.length = inLen := by
        rw [LeanQbe.T.Native.decodeBytes_length, hiLen]
      have hrunBs : runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok out := by
        rw [hinBsEnc]; exact hrunP
      have hwrapOk : runSafeMod0 (sfiWrap p) (encodeBytesU8 inBs) scrLen (2 * fuel) = .ok out :=
        sfiWrap_preserves_ok p (encodeBytesU8 inBs) scrLen fuel out hrunBs
      have hfit :
          inBs.length + (inBs.length + (sfiWrap p).outLen + scrLen) +
            jitFrameBufBytes (sfiWrap p).maxDepth ≤ maxNativeArenaBytes := by
        rw [hinBsLen, hwrapHdr.1, hwrapHdr.2]
        unfold jitFrameBufBytes jitFrameBufWords
        dsimp only [jitFrameHdrWords, jitFrameWords, maxBufLen, maxArenaLen, maxAllowedDepth,
          maxNativeArenaBytes] at hiLe harenaLe hmdLe ⊢
        omega
      refine ⟨p, rfl, hinBsEnc, hrunBs, ?_⟩
      unfold jitFuelDom
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨jitDomBase_of_fit hfit, by rw [hinBsLen]; exact hiLe⟩,
        by rw [hinBsLen, hwrapHdr.1]; exact harenaLe⟩, ?_⟩
      change (match runSafeMod0 (sfiWrap p) (encodeBytesU8 inBs) scrLen (2 * fuel) with
        | .outOfFuel => false | _ => true) = true
      rw [hwrapOk]

/-! ## 2. Wire-Encoded `SizedBytes` `LQB0` Compilation Corollaries -/

public theorem jitCompileLqb0_ok {prog : Nat} {p : FlatMod0}
    (hdec : decodeMod0 prog = some p)
    (hlen : totalArmInstrs (sfiWrap p) < jitMaxInstrs) :
    ∃ img, jitCompileLqb0 prog = .ok img := by
  unfold jitCompileLqb0
  rw [hdec]
  obtain ⟨img, hcomp, _⟩ := jitCompileMod_ok p hlen
  exact ⟨img, hcomp⟩

public theorem jitCompileLqb0_spec_fuel {prog : Nat} {p : FlatMod0}
    (inLen scrLen fuel : Nat) {img : CodeImage}
    (hdec : decodeMod0 prog = some p)
    (hcomp : jitCompileLqb0 prog = .ok img) :
    img.Spec byteSem (jitFuelDom p inLen scrLen fuel) jitEntrySym
      (jitAbi inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth)
      (jitFuelPost p scrLen fuel) := by
  unfold jitCompileLqb0 at hcomp
  rw [hdec] at hcomp
  exact jitCompileMod_spec_fuel p inLen scrLen fuel hcomp

/-! ## 3. `LK-S0` `SoundInterp` Plug-In (`jitA64Interp`) & `evalFuelFree` Agreement -/

/-- Supported domain of Option J-A AArch64 direct JIT as an `LK-S0` `SoundInterp`: every
decodable `LQB0` module whose `sfiWrap`-guarded AArch64 lowering fits within the 26-bit
PC-relative branch window (`totalArmInstrs (sfiWrap p) < 2^25`, i.e. `< 128 MB` machine code).
No fuel cap is required! -/
@[expose] public def JitA64Dom (prog _inBuf _scrLen : Nat) : Prop :=
  ∃ p, decodeMod0 prog = some p ∧ totalArmInstrs (sfiWrap p) < jitMaxInstrs

/-- Package the verified Option J-A AArch64 direct JIT (`jitCompileMod` + `Arm64.Native.byteSem`)
directly as an `LK-S0` `SoundInterp`, automatically plugging into `Det.refInterp_eq_soundInterp`! -/
@[expose] public noncomputable def jitA64Interp : SoundInterp where
  Dom := JitA64Dom
  run prog inBuf scrLen hsafe hdom :=
    let hexPow := (callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe
    let e := Classical.choose hexPow
    let heOk := Classical.choose_spec hexPow
    let hrun := Res.eq_ok_getOk _ heOk
    let hparamsEx := jitA64_call_params_of_ok hrun
    let p := Classical.choose hparamsEx
    let hparams := Classical.choose_spec hparamsEx
    let inBs := LeanQbe.T.Native.decodeBytes inBuf
    let hlen : totalArmInstrs (sfiWrap p) < jitMaxInstrs := by
      obtain ⟨p', hdec', hlt'⟩ := hdom
      have hpeq : p' = p := Option.some.inj (hdec'.symm.trans hparams.1)
      exact hpeq ▸ hlt'
    let himgEx := jitCompileMod_ok p hlen
    let img := Classical.choose himgEx
    let hcomp := (Classical.choose_spec himgEx).1
    let hretEx := jitCompileMod_exists_returns hcomp hparams.2.2.2
    let obs := Classical.choose hretEx
    (obs.rc.toNat, encodeBytesU8 ((obs.outs[0]!.drop inBs.length).take (sfiWrap p).outLen))
  sound prog inBuf scrLen hsafe hdom Q hspec := by
    dsimp only
    let hexPow := (callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe
    let e := Classical.choose hexPow
    have heOk := Classical.choose_spec hexPow
    have hrun := Res.eq_ok_getOk _ heOk
    let hparamsEx := jitA64_call_params_of_ok hrun
    let p := Classical.choose hparamsEx
    have hparams := Classical.choose_spec hparamsEx
    let inBs := LeanQbe.T.Native.decodeBytes inBuf
    have hlen : totalArmInstrs (sfiWrap p) < jitMaxInstrs := by
      obtain ⟨p', hdec', hlt'⟩ := hdom
      have hpeq : p' = p := Option.some.inj (hdec'.symm.trans hparams.1)
      exact hpeq ▸ hlt'
    let himgEx := jitCompileMod_ok p hlen
    let img := Classical.choose himgEx
    have hcomp := (Classical.choose_spec himgEx).1
    let hretEx := jitCompileMod_exists_returns hcomp hparams.2.2.2
    let obs := Classical.choose hretEx
    have hobs := Classical.choose_spec hretEx
    have hwrapOk :=
      sfiWrap_preserves_ok p (encodeBytesU8 inBs) scrLen (2 ^ e) _ hparams.2.2.1
    have hmatch := hobs.2.2.2.2
    rw [hwrapOk] at hmatch
    obtain ⟨_, hrc, hout⟩ := hmatch
    have hpair :
        (obs.rc.toNat, encodeBytesU8 ((obs.outs[0]!.drop inBs.length).take (sfiWrap p).outLen)) =
          (runSafeLqb0 prog inBuf scrLen (2 ^ e)).getOk heOk :=
      Prod.ext hrc hout
    change Q (obs.rc.toNat,
      encodeBytesU8 ((obs.outs[0]!.drop inBs.length).take (sfiWrap p).outLen))
    rw [hpair]
    exact runSafeLqb0_sound hspec hrun

/-- The verified Option J-A AArch64 direct JIT (`jitA64Interp`) agrees identically with `LK-S0`'s
`evalFuelFree` on every safe call in `JitA64Dom`! -/
public theorem jitA64Interp_eq_evalFuelFree
    (prog inBuf scrLen : Nat) (hsafe : CallSafe prog inBuf scrLen)
    (hdom : JitA64Dom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      jitA64Interp.run prog inBuf scrLen hsafe hdom :=
  refInterp_eq_soundInterp jitA64Interp prog inBuf scrLen hsafe hdom

/-! ## 4. Closed `JitA64Cert` Bundle, Witness, & `<= std3` Axiom Audit -/

/-- Closed certificate bundle for LeanKernel JIT Milestone 2 (Option J-A: Direct Verified AArch64
`LQB0 -> sfiWrap -> MachineBytes` JIT, zero `ImageCheck`, zero QBE IR, `<= std3`). -/
public structure JitA64Cert : Prop where
  compile_ok : ∀ {p : FlatMod0},
    totalArmInstrs (sfiWrap p) < jitMaxInstrs → ∃ img, jitCompileMod p = .ok img
  compile_codeOk : ∀ {p : FlatMod0} {img : CodeImage},
    jitCompileMod p = .ok img → JitCodeOk (sfiWrap p) img
  compile_lqb0_ok : ∀ {prog : Nat} {p : FlatMod0},
    decodeMod0 prog = some p → totalArmInstrs (sfiWrap p) < jitMaxInstrs →
    ∃ img, jitCompileLqb0 prog = .ok img
  spec_fuel : ∀ (p : FlatMod0) (inLen scrLen fuel : Nat) {img : CodeImage},
    jitCompileMod p = .ok img →
    img.Spec byteSem (jitFuelDom p inLen scrLen fuel) jitEntrySym
      (jitAbi inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth)
      (jitFuelPost p scrLen fuel)
  returns_sound : ∀ {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat}
    {img : CodeImage} {obs : NativeObs},
    jitCompileMod p = .ok img →
    jitFuelDom p inBs.length scrLen fuel #[inBs] = true →
    img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth) #[inBs] obs →
    JitExecRel (sfiWrap p) inBs scrLen fuel obs
  exists_returns : ∀ {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat} {img : CodeImage},
    jitCompileMod p = .ok img →
    jitFuelDom p inBs.length scrLen fuel #[inBs] = true →
    ∃ obs,
      img.Returns byteSem jitEntrySym
        (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth) #[inBs] obs ∧
      JitExecRel (sfiWrap p) inBs scrLen fuel obs
  returns_ok_eq_evalFuelFree : ∀ {prog : Nat} {p : FlatMod0} {inBs : List UInt8}
    {scrLen fuel : Nat} {img : CodeImage} {obs : NativeObs} {res : Nat × Nat},
    decodeMod0 prog = some p →
    jitCompileMod p = .ok img →
    runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok res →
    jitFuelDom p inBs.length scrLen (2 * fuel) #[inBs] = true →
    img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth) #[inBs] obs →
    ∀ (h : ∃ e, (runSafeLqb0 prog (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk),
      decodeJitOk inBs.length (sfiWrap p).outLen obs =
        some (evalFuelFree prog (encodeBytesU8 inBs) scrLen h)
  interp_eq_evalFuelFree : ∀ (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen) (hdom : JitA64Dom prog inBuf scrLen),
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      jitA64Interp.run prog inBuf scrLen hsafe hdom

public theorem jitA64Cert : JitA64Cert where
  compile_ok := fun {p} h =>
    let ⟨img, hcomp, _⟩ := jitCompileMod_ok p h
    ⟨img, hcomp⟩
  compile_codeOk := jitCompileMod_codeOk
  compile_lqb0_ok := jitCompileLqb0_ok
  spec_fuel := jitCompileMod_spec_fuel
  returns_sound := jitCompileMod_returns_sound
  exists_returns := jitCompileMod_exists_returns
  returns_ok_eq_evalFuelFree := jitCompileMod_returns_ok_eq_evalFuelFree
  interp_eq_evalFuelFree := jitA64Interp_eq_evalFuelFree

#assert_std3 jitCompileMod_ok
#assert_std3 jitCompileMod_codeOk
#assert_std3 jitCompileLqb0_ok
#assert_std3 jitCompileLqb0_spec_fuel
#assert_std3 jitCompileMod_spec_fuel
#assert_std3 jitCompileMod_returns_sound
#assert_std3 jitCompileMod_exists_returns
#assert_std3 jitCompileMod_returns_ok_eq_evalFuelFree
#assert_std3 jitA64_call_params_of_ok
#assert_std3 jitA64Interp
#assert_std3 jitA64Interp_eq_evalFuelFree
#assert_std3 jitA64Cert

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
