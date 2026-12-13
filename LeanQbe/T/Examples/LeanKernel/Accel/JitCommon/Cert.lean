/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Parametric JIT Certificate, Unconditional `reflect`, & Two-Stage `EmitC0` Soundness
(`Accel/JitCommon/Cert`)

Architecture-free (`0` `Amd64`/`Arm64` imports, `<= std3`) generic JIT certificate layer shared by
both `JitA64` and `JitX64`, closing Wave 1 P0-2 (unconditional reflection + `SoundFuelInterp`
without `.outOfFuel` assumptions), `soundCallInterp_det` decoupling, and Wave 3 P0-1 (two-stage
C0-emitted byte execution soundness):
1. `JitBackend`: minimal interface supplied by each architecture (`sem`, `fits`, `compileMod`,
   `compile_ok`, `compile_trap_ok`, `spec_fuel_total`).
2. `JitBackend.compileLqb0` & `compileLqb0_spec_fuel_total`: total compilation handling both
   valid modules (`sfiWrap p`) and malformed streams (`trapMod0`).
3. `JitBackend.returns_ok_reflect`: unconditional `status = 0` reflection directly into
   `InterpSpec.runSafeLqb0 = .ok out`, `Det.CallSpec`, and `Det.evalFuelFree` (zero `.outOfFuel`
   loophole because `JitExecRel3` forces `status = 2` on `.outOfFuel` and `status = 1` on
   `.stuck`).
4. `JitBackend.toSoundFuelInterp` (with `fuelEff := min fuel (u64Mod - 1)` clamping so `total`
   holds for ALL `fuel ≥ fuel0`, even `≥ 2^64`) and `JitBackend.toSoundInterp` +
   `interp_eq_evalFuelFree`.
5. `JitBackend.emitC0_exec_sound` & `emitC0_returns_ok_reflect`: two-stage composition lifting
   any verified C0 emitter satisfying `JitEmitRelOf B.compileLqb0` directly to `CodeImage.Spec`
   and `CallSpec` for the C0-emitted bytes!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitCommon

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel

/-! ## 1. `SizedBytes` & `jitFuelDomTotal` Helpers -/

public theorem encodeBytesU8_eq_native (bs : List UInt8) :
    encodeBytesU8 bs = LeanQbe.T.Native.encodeBytes bs :=
  encodeBytesNat_eq_native bs

public theorem encodeBytesU8_decodeBytes {n : Nat} (h : LeanQbe.T.Native.IsEncodedBytes n) :
    encodeBytesU8 (LeanQbe.T.Native.decodeBytes n) = n := by
  rw [encodeBytesU8_eq_native, LeanQbe.T.Native.encodeBytes_decodeBytes h]

public theorem sfiWrap_header_eq {p : FlatMod0} (hh : headerOk p = true) :
    (sfiWrap p).outLen = p.outLen ∧ (sfiWrap p).maxDepth = p.maxDepth := by
  unfold sfiWrap
  by_cases hm : moduleOkBool p = true
  · simp [hm]
  · simp [hm, hh, wrapMod0]

public theorem jitDomBaseFuel_of_fit {inBs : List UInt8} {outLen scrLen maxDepth fuel : Nat}
    (hfit : inBs.length + (inBs.length + outLen + scrLen) + jitFrameBufBytes maxDepth ≤
      maxNativeArenaBytes) :
    jitDomBaseFuel inBs.length outLen scrLen maxDepth fuel #[inBs] = true := by
  simp only [jitDomBaseFuel, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · unfold NativeAbi.wellFormed NativeAbi.outsWellFormed jitAbiFuel NativeAbi.ofArgs
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simp, ?_, ?_⟩
    · simp
    · have h8 : 8 ≤ jitFrameBufBytes maxDepth :=
        Nat.le_trans (by decide) (jitFrameBufBytes_ge_16 maxDepth)
      simp [h8]
  · simp only [jitAbiFuel, NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

/-- Any `runSafeLqb0` `.ok` witness implies all structural bounds required by `jitFuelDomTotal`
(for ANY `fuel' < 2^64`). -/
public theorem jit_call_params_of_ok {prog inBuf scrLen fuel : Nat} {out : Nat × Nat}
    (hrun : runSafeLqb0 prog inBuf scrLen fuel = .ok out) :
    ∃ p : FlatMod0,
      let inBs := LeanQbe.T.Native.decodeBytes inBuf
      decodeMod0 prog = some p ∧
      encodeBytesU8 inBs = inBuf ∧
      runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
      (∀ fuel', fuel' < u64Mod → jitFuelDomTotal p inBs.length scrLen fuel' #[inBs] = true) := by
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
      have hfit :
          inBs.length + (inBs.length + (sfiWrap p).outLen + scrLen) +
            jitFrameBufBytes (sfiWrap p).maxDepth ≤ maxNativeArenaBytes := by
        rw [hinBsLen, hwrapHdr.1, hwrapHdr.2]
        unfold jitFrameBufBytes jitFrameBufWords
        dsimp only [jitFrameHdrWords, jitFrameWords, maxBufLen, maxArenaLen, maxAllowedDepth,
          maxNativeArenaBytes] at hiLe harenaLe hmdLe ⊢
        omega
      refine ⟨p, rfl, hinBsEnc, hrunBs, fun fuel' hfuel' => ?_⟩
      unfold jitFuelDomTotal
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨jitDomBaseFuel_of_fit hfit, by rw [hinBsLen]; exact hiLe⟩,
        by rw [hinBsLen, hwrapHdr.1]; exact harenaLe⟩, hfuel'⟩

/-! ## 2. Arch-Parametric `JitBackend` & Unconditional Reflection / Determinism -/

/-- Arch-parametric direct `LQB0` JIT backend interface (instantiated once by `JitA64` and once
by `JitX64` in ~15 lines each). -/
public structure JitBackend where
  arch : NativeArch
  sem : NativeSem
  fits : FlatMod0 → Prop
  compileMod : FlatMod0 → Except String CodeImage
  compile_ok : ∀ {p : FlatMod0}, fits (sfiWrap p) → ∃ img, compileMod p = .ok img
  compile_trap_ok : fits (sfiWrap trapMod0)
  compile_arch_entry : ∀ {p : FlatMod0} {img : CodeImage},
    compileMod p = .ok img → img.arch = arch ∧ img.entries = [(jitEntrySym, 0)]
  spec_fuel_total : ∀ (p : FlatMod0) (inLen scrLen fuel : Nat) {img : CodeImage},
    compileMod p = .ok img →
    img.Spec sem (jitFuelDomTotal p inLen scrLen fuel) jitEntrySym
      (jitAbiFuel inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel)
      (jitFuelPostTotal p scrLen fuel)

/-- Total wire-encoded `LQB0` compilation: malformed wire inputs fail closed to `trapMod0`. -/
@[expose] public def JitBackend.compileLqb0 (B : JitBackend) (prog : Nat) :
    Except String CodeImage :=
  match decodeMod0 prog with
  | none => B.compileMod trapMod0
  | some p => B.compileMod p

/-- Reconstruct a `CodeImage` from raw emitted bytes under backend `B.arch`. -/
@[expose] public def JitBackend.mkCodeImage (B : JitBackend) (bs : List UInt8) : CodeImage where
  arch := B.arch
  text := ByteArray.mk ⟨bs⟩
  entries := [(jitEntrySym, 0)]

/-- Supported domain of a 64-bit-fuel direct JIT backend `B`: every decodable `LQB0` module
whose `sfiWrap` lowering satisfies `B.fits` and whose reference execution completes within
`< 2^63` steps (so the wrapped `sfiWrap` run fits within the 64-bit hardware fuel counter
`2 * f < 2^64`). Note that `returns_ok_reflect` and `SoundFuelInterp.reflect` do NOT require
this domain assumption — they hold unconditionally for ALL inputs and ALL `fuel < 2^64`! -/
@[expose] public def JitBackend.Dom (B : JitBackend) (prog inBuf scrLen : Nat) : Prop :=
  ∃ p, decodeMod0 prog = some p ∧ B.fits (sfiWrap p) ∧
    ∃ f, f < u64Mod / 2 ∧ (runSafeLqb0 prog inBuf scrLen f).isOk

private theorem byteArray_len_data (bs : ByteArray) : bs.data.toList.length = bs.size := by
  rw [Array.length_toList]; rfl

private theorem byteArray_toList_loop (bs : ByteArray) :
    ∀ (n i : Nat) (r : List UInt8), bs.size - i = n →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r h
    rw [ByteArray.toList.loop]
    have : ¬ i < bs.size := by omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by rw [byteArray_len_data]; omega), List.append_nil]
  | succ n ih =>
    intro i r h
    rw [ByteArray.toList.loop]
    have hi : i < bs.size := by omega
    simp only [hi, ↓reduceIte]
    rw [ih (i + 1) _ (by omega)]
    have hi' : i < bs.data.toList.length := by rw [byteArray_len_data]; exact hi
    have hg : bs.get! i = bs.data.toList[i] := by
      simp [ByteArray.get!, getElem!_pos bs.data i hi]
    rw [List.drop_eq_getElem_cons hi', hg]
    simp

public theorem byteArray_toList_eq_data_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop bs _ 0 [] rfl]
  simp

public theorem JitBackend.compileMod_shape (B : JitBackend) {p : FlatMod0} {img : CodeImage}
    (h : B.compileMod p = .ok img) :
    img = B.mkCodeImage img.text.toList := by
  obtain ⟨ha, he⟩ := B.compile_arch_entry h
  cases img with
  | mk arch text entries =>
    cases text with
    | mk data =>
      dsimp only [JitBackend.mkCodeImage] at ha he ⊢
      rw [ha, he, byteArray_toList_eq_data_toList]

public theorem JitBackend.compileLqb0_shape (B : JitBackend) {prog : Nat} {img : CodeImage}
    (h : B.compileLqb0 prog = .ok img) :
    img = B.mkCodeImage img.text.toList := by
  unfold JitBackend.compileLqb0 at h
  cases hdec : decodeMod0 prog with
  | none => rw [hdec] at h; exact B.compileMod_shape h
  | some p => rw [hdec] at h; exact B.compileMod_shape h

public theorem JitBackend.compileLqb0_ok_total (B : JitBackend) (prog : Nat)
    (hfit : ∀ p, decodeMod0 prog = some p → B.fits (sfiWrap p)) :
    ∃ img, B.compileLqb0 prog = .ok img := by
  unfold JitBackend.compileLqb0
  cases hdec : decodeMod0 prog with
  | none => exact B.compile_ok B.compile_trap_ok
  | some p => exact B.compile_ok (hfit p hdec)

public theorem JitBackend.compileLqb0_spec_fuel_total (B : JitBackend)
    {prog : Nat} {p : FlatMod0} (inLen scrLen fuel : Nat) {img : CodeImage}
    (hdec : decodeMod0 prog = some p) (hcomp : B.compileLqb0 prog = .ok img) :
    img.Spec B.sem (jitFuelDomTotal p inLen scrLen fuel) jitEntrySym
      (jitAbiFuel inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel)
      (jitFuelPostTotal p scrLen fuel) := by
  unfold JitBackend.compileLqb0 at hcomp
  rw [hdec] at hcomp
  exact B.spec_fuel_total p inLen scrLen fuel hcomp

public theorem JitBackend.returns_sound (B : JitBackend)
    {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat} {img : CodeImage} {obs : NativeObs}
    (hcomp : B.compileMod p = .ok img)
    (hdom : jitFuelDomTotal p inBs.length scrLen fuel #[inBs] = true)
    (hret : img.Returns B.sem jitEntrySym
      (jitAbiFuel inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel) #[inBs] obs) :
    JitExecRel3 (sfiWrap p) inBs scrLen fuel obs :=
  CodeImage.post_of_returns (B.spec_fuel_total p inBs.length scrLen fuel hcomp) hdom hret

public theorem JitBackend.exists_returns (B : JitBackend)
    {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat} {img : CodeImage}
    (hcomp : B.compileMod p = .ok img)
    (hdom : jitFuelDomTotal p inBs.length scrLen fuel #[inBs] = true) :
    ∃ obs,
      img.Returns B.sem jitEntrySym
        (jitAbiFuel inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel) #[inBs] obs ∧
      JitExecRel3 (sfiWrap p) inBs scrLen fuel obs :=
  CodeImage.exists_returns_of_spec (B.spec_fuel_total p inBs.length scrLen fuel hcomp) hdom

/-- **Unconditional Reflection Theorem (Wave 1 P0-2 / `Kernel_accel ⊆ Kernel_0`):**
On ANY structurally valid input (`jitFuelDomTotal`, with ZERO hypothesis that `runSafeMod0`
terminates), if the JIT-compiled image returns `status = 0` with decoded `(rc, outBuf)`, then
`runSafeMod0`, `runSafeLqb0`, `Det.CallSpec`, and `Det.evalFuelFree` ALL agree unconditionally
with `(rc, outBuf)`. -/
public theorem JitBackend.returns_ok_reflect (B : JitBackend)
    {prog : Nat} {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat}
    {img : CodeImage} {obs : NativeObs} {out : Nat × Nat}
    (hdec : decodeMod0 prog = some p)
    (hcomp : B.compileLqb0 prog = .ok img)
    (hdom : jitFuelDomTotal p inBs.length scrLen fuel #[inBs] = true)
    (hret : img.Returns B.sem jitEntrySym
      (jitAbiFuel inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel) #[inBs] obs)
    (hok : decodeJitOk inBs.length (sfiWrap p).outLen obs = some out) :
    runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
    runSafeLqb0 prog (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
    CallSpec prog (encodeBytesU8 inBs) scrLen (Eq out) ∧
    (∀ h : ∃ e, (runSafeLqb0 prog (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk,
      evalFuelFree prog (encodeBytesU8 inBs) scrLen h = out) := by
  unfold JitBackend.compileLqb0 at hcomp
  rw [hdec] at hcomp
  have hrel := B.returns_sound hcomp hdom hret
  unfold decodeJitOk at hok
  split at hok
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨_, hst0⟩
    cases hok
    have hmatch := hrel.2.2.2
    cases hwrap : runSafeMod0 (sfiWrap p) (encodeBytesU8 inBs) scrLen fuel with
    | ok pair =>
      rw [hwrap] at hmatch
      obtain ⟨_, hrc, hout⟩ := hmatch
      have hpair : (obs.rc.toNat,
          encodeBytesU8 ((obs.outs[0]!.drop inBs.length).take (sfiWrap p).outLen)) = pair :=
        Prod.ext hrc hout
      rw [hpair]
      have hrunP : runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok pair :=
        sfiWrap_reflects_ok p (encodeBytesU8 inBs) scrLen fuel pair hwrap
      have hrunL : runSafeLqb0 prog (encodeBytesU8 inBs) scrLen fuel = .ok pair := by
        unfold runSafeLqb0; rw [hdec]; exact hrunP
      have hcs : CallSpec prog (encodeBytesU8 inBs) scrLen (Eq pair) :=
        runSafeLqb0_complete hrunL
      refine ⟨hrunP, hrunL, hcs, fun h => ?_⟩
      have ⟨e, he⟩ := h
      have heOk := Res.eq_ok_getOk _ he
      have hcs2 := runSafeLqb0_complete heOk
      have heq := CallSpec.singleton_unique hcs hcs2
      rw [evalFuelFree_eq_of_runSafe heOk h, ← heq]
    | stuck =>
      rw [hwrap] at hmatch
      omega
    | outOfFuel =>
      rw [hwrap] at hmatch
      omega
  · cases hok

/-- Malformed wire streams (`decodeMod0 = none`) compile to `trapMod0` and ALWAYS trap
(`status = 1`, `decodeJitOk = none`) — never returning `.ok`! -/
public theorem JitBackend.malformed_never_ok (B : JitBackend)
    {prog : Nat} {inBs : List UInt8} {scrLen fuel : Nat} {img : CodeImage} {obs : NativeObs}
    (hdec : decodeMod0 prog = none)
    (hcomp : B.compileLqb0 prog = .ok img)
    (hdom : jitFuelDomTotal trapMod0 inBs.length scrLen fuel #[inBs] = true)
    (hret : img.Returns B.sem jitEntrySym
      (jitAbiFuel inBs.length (sfiWrap trapMod0).outLen scrLen (sfiWrap trapMod0).maxDepth fuel)
      #[inBs] obs) :
    decodeJitOk inBs.length (sfiWrap trapMod0).outLen obs = none := by
  unfold JitBackend.compileLqb0 at hcomp
  rw [hdec] at hcomp
  have hrel := B.returns_sound hcomp hdom hret
  have hmatch := hrel.2.2.2
  have hnotOk :
      ∀ res, runSafeMod0 (sfiWrap trapMod0) (encodeBytesU8 inBs) scrLen fuel ≠ .ok res := by
    intro res hok
    have htrap := sfiWrap_reflects_ok trapMod0 (encodeBytesU8 inBs) scrLen fuel res hok
    unfold runSafeMod0 at htrap
    cases hinit : initState trapMod0 (encodeBytesU8 inBs) scrLen with
    | none => rw [hinit] at htrap; cases htrap
    | some pair =>
      rcases pair with ⟨st0, inLen⟩
      rw [hinit] at htrap
      unfold initState at hinit
      have hhok : headerOk trapMod0 = true := by decide
      simp only [hhok, ↓reduceIte] at hinit
      cases hs : sizedBytesLen? (encodeBytesU8 inBs) with
      | none =>
        rw [hs] at hinit; dsimp only [trapMod0] at hinit; cases hinit
      | some iL =>
        rw [hs] at hinit
        dsimp only [trapMod0] at hinit
        simp at hinit
        obtain ⟨_, hst, _⟩ := hinit
        dsimp only at htrap
        rw [← hst] at htrap
        cases fuel with
        | zero => cases htrap
        | succ k =>
          have hkop : opKind mkTrap.op = .trap := rfl
          simp [runSteps, stepMod0, stepInstr, trapMod0, getFn?, getInstr?, hkop] at htrap
  unfold decodeJitOk
  cases hrun : runSafeMod0 (sfiWrap trapMod0) (encodeBytesU8 inBs) scrLen fuel with
  | ok res => exact absurd hrun (hnotOk res)
  | stuck =>
    rw [hrun] at hmatch
    simp [hmatch.1]
  | outOfFuel =>
    rw [hrun] at hmatch
    simp [hmatch.1]

/-! ## 3. `SoundFuelInterp` & `SoundInterp` Plug-Ins (`Det.soundFuelInterp_det`) -/

/-- Package any `JitBackend` as an `LK-S0` fuel-indexed `SoundFuelInterp` (clamping `fuel` to
`u64Mod - 1` so `total` holds for all `fuel ≥ fuel0`, including `fuel ≥ 2^64`). -/
@[expose] public noncomputable def JitBackend.toSoundFuelInterp (B : JitBackend) :
    SoundFuelInterp :=
  open Classical in
  { Dom := B.Dom
    run := fun prog inBuf scrLen fuel =>
      let fuelEff := min fuel (u64Mod - 1)
      if h : ∃ (p : FlatMod0) (img : CodeImage),
          decodeMod0 prog = some p ∧
          B.compileMod p = .ok img ∧
          LeanQbe.T.Native.IsEncodedBytes inBuf ∧
          jitFuelDomTotal p (LeanQbe.T.Native.decodeBytes inBuf).length scrLen fuelEff
            #[LeanQbe.T.Native.decodeBytes inBuf] = true then
        let p := Classical.choose h
        let h1 := Classical.choose_spec h
        let img := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let inBs := LeanQbe.T.Native.decodeBytes inBuf
        let hretEx := B.exists_returns h2.2.1 h2.2.2.2
        let obs := Classical.choose hretEx
        match decodeJitOk inBs.length (sfiWrap p).outLen obs with
        | some out => .ok out
        | none =>
          match decodeU64LE obs.outs[1]! == 2 with
          | true => .outOfFuel
          | false => .stuck
      else
        .stuck
    reflect := fun prog inBuf scrLen fuel out hrun => by
      dsimp only at hrun
      split at hrun
      · rename_i hex
        let p := Classical.choose hex
        have h1 := Classical.choose_spec hex
        let img := Classical.choose h1
        have h2 := Classical.choose_spec h1
        let inBs := LeanQbe.T.Native.decodeBytes inBuf
        let fuelEff := min fuel (u64Mod - 1)
        let hretEx := B.exists_returns h2.2.1 h2.2.2.2
        let obs := Classical.choose hretEx
        have hobs := Classical.choose_spec hretEx
        cases hdecOk : decodeJitOk inBs.length (sfiWrap p).outLen obs with
        | none =>
          rw [hdecOk] at hrun
          have hne : ∀ b : Bool,
              (match b with | true => Res.outOfFuel | false => Res.stuck) ≠ Res.ok out :=
            fun b => by cases b <;> intro h <;> cases h
          exact absurd hrun (hne _)
        | some out' =>
          rw [hdecOk] at hrun
          cases hrun
          have hcompL : B.compileLqb0 prog = .ok img := by
            unfold JitBackend.compileLqb0; rw [h2.1]; exact h2.2.1
          have hrefl := B.returns_ok_reflect h2.1 hcompL h2.2.2.2 hobs.1 hdecOk
          have hEnc : encodeBytesU8 inBs = inBuf := encodeBytesU8_decodeBytes h2.2.2.1
          rw [hEnc] at hrefl
          exact hrefl.2.2.1
      · cases hrun
    total := fun prog inBuf scrLen _hsafe hdom => by
      obtain ⟨p0, hdec0, hfit0, f, hfLt, hfOk⟩ := hdom
      have hrun := Res.eq_ok_getOk _ hfOk
      obtain ⟨p, hdec, hEnc, hrunP, hdomAll⟩ := jit_call_params_of_ok hrun
      have hpEq : p0 = p := Option.some.inj (hdec0.symm.trans hdec)
      have hfit : B.fits (sfiWrap p) := hpEq ▸ hfit0
      obtain ⟨img, hcomp⟩ := B.compile_ok hfit
      have hEncIn : LeanQbe.T.Native.IsEncodedBytes inBuf := by
        rw [← hEnc, encodeBytesU8_eq_native]
        exact LeanQbe.T.Native.isEncodedBytes_encodeBytes _
      have hwrapOk := sfiWrap_preserves_ok p (encodeBytesU8 (LeanQbe.T.Native.decodeBytes inBuf))
        scrLen f _ hrunP
      have h2fLt : 2 * f < u64Mod := by dsimp only [u64Mod] at hfLt ⊢; omega
      refine ⟨2 * f, fun fuel hge => ?_⟩
      let fuelEff := min fuel (u64Mod - 1)
      have hfuelEffGe : 2 * f ≤ fuelEff := by dsimp only [fuelEff]; omega
      have hfuelEffLt : fuelEff < u64Mod := by dsimp only [fuelEff, u64Mod]; omega
      have hex : ∃ (p1 : FlatMod0) (img1 : CodeImage),
          decodeMod0 prog = some p1 ∧
          B.compileMod p1 = .ok img1 ∧
          LeanQbe.T.Native.IsEncodedBytes inBuf ∧
          jitFuelDomTotal p1 (LeanQbe.T.Native.decodeBytes inBuf).length scrLen
            (min fuel (u64Mod - 1)) #[LeanQbe.T.Native.decodeBytes inBuf] = true :=
        ⟨p, img, hdec, hcomp, hEncIn, hdomAll fuelEff hfuelEffLt⟩
      dsimp only
      simp only [hex, ↓reduceDIte]
      let p1 := Classical.choose hex
      have h1 := Classical.choose_spec hex
      let img1 := Classical.choose h1
      have h2 := Classical.choose_spec h1
      have hp1 : p1 = p := Option.some.inj (h2.1.symm.trans hdec)
      let inBs := LeanQbe.T.Native.decodeBytes inBuf
      let hretEx := B.exists_returns h2.2.1 h2.2.2.2
      let obs := Classical.choose hretEx
      have hobs := Classical.choose_spec hretEx
      have hwrapMono :
          runSafeMod0 (sfiWrap p1) (encodeBytesU8 inBs) scrLen fuelEff =
            .ok ((runSafeLqb0 prog inBuf scrLen f).getOk hfOk) := by
        rw [hp1]
        have hle :=
          runSafeMod0_mono (sfiWrap p) (encodeBytesU8 inBs) scrLen hfuelEffGe
        rw [hwrapOk] at hle
        exact hle.eq_ok
      have hmatch := hobs.2.2.2.2
      rw [hwrapMono] at hmatch
      obtain ⟨hst0, hrc, hout⟩ := hmatch
      have hdecOk : decodeJitOk inBs.length (sfiWrap p1).outLen obs =
          some ((runSafeLqb0 prog inBuf scrLen f).getOk hfOk) := by
        unfold decodeJitOk
        dsimp only [obs]
        simp only [hobs.2.1, hst0, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact congrArg some (Prod.ext hrc hout)
      rw [hdecOk]
      rfl }

/-- Package any `JitBackend` as an `LK-S0` fuel-free `SoundInterp` via `toSoundFuelInterp`. -/
@[expose] public noncomputable def JitBackend.toSoundInterp (B : JitBackend) : SoundInterp :=
  B.toSoundFuelInterp.toInterp

/-- Every `JitBackend` agrees identically with `LK-S0`'s `evalFuelFree` on `B.Dom`! -/
public theorem JitBackend.interp_eq_evalFuelFree (B : JitBackend)
    (prog inBuf scrLen : Nat) (hsafe : CallSafe prog inBuf scrLen)
    (hdom : B.Dom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      B.toSoundInterp.run prog inBuf scrLen hsafe hdom :=
  refInterp_eq_soundInterp B.toSoundInterp prog inBuf scrLen hsafe hdom

/-! ## 4. Two-Stage `EmitC0` Execution Composition (Wave 3 P0-1) -/

/-- **Two-stage C0-emitted byte execution soundness (Wave 3 P0-1):**
Whenever a verified C0 emitter satisfies `JitEmitRelOf B.compileLqb0 progBs cap r outBs'` with
`r ≠ 0`, the emitted byte slice `outBs'.take r` wrapped as `B.mkCodeImage` equals the verified
`CodeImage` of `B.compileLqb0` and inherits `B.spec_fuel_total` (for any decodable `p`) or
fail-closed `trapMod0` soundness (for malformed wire bytes). -/
public theorem JitBackend.emitC0_exec_sound (B : JitBackend)
    {progBs outBs' : List UInt8} {cap r : Nat}
    (hrel : JitEmitRelOf B.compileLqb0 progBs cap r outBs')
    (hr : r ≠ 0) :
    ∃ img,
      B.compileLqb0 (encodeBytesU8 progBs) = .ok img ∧
      B.mkCodeImage (outBs'.take r) = img ∧
      (∀ (p : FlatMod0) (inLen scrLen fuel : Nat),
        decodeMod0 (encodeBytesU8 progBs) = some p →
        (B.mkCodeImage (outBs'.take r)).Spec B.sem
          (jitFuelDomTotal p inLen scrLen fuel) jitEntrySym
          (jitAbiFuel inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel)
          (jitFuelPostTotal p scrLen fuel)) ∧
      (decodeMod0 (encodeBytesU8 progBs) = none →
        ∀ (inLen scrLen fuel : Nat),
          (B.mkCodeImage (outBs'.take r)).Spec B.sem
            (jitFuelDomTotal trapMod0 inLen scrLen fuel) jitEntrySym
            (jitAbiFuel inLen (sfiWrap trapMod0).outLen scrLen (sfiWrap trapMod0).maxDepth fuel)
            (jitFuelPostTotal trapMod0 scrLen fuel)) := by
  unfold JitEmitRelOf at hrel
  cases hcomp : B.compileLqb0 (encodeBytesU8 progBs) with
  | error e => rw [hcomp] at hrel; exact absurd hrel hr
  | ok img =>
    rw [hcomp] at hrel
    by_cases hle : img.text.size ≤ cap
    · simp only [hle, ↓reduceIte] at hrel
      obtain ⟨hrEq, htake⟩ := hrel
      have hImgEq : B.mkCodeImage (outBs'.take r) = img := by
        rw [htake]
        exact (B.compileLqb0_shape hcomp).symm
      refine ⟨img, rfl, hImgEq, fun p inLen scrLen fuel hdec => ?_,
        fun hnone inLen scrLen fuel => ?_⟩
      · rw [hImgEq]
        exact B.compileLqb0_spec_fuel_total inLen scrLen fuel hdec hcomp
      · rw [hImgEq]
        unfold JitBackend.compileLqb0 at hcomp
        rw [hnone] at hcomp
        exact B.spec_fuel_total trapMod0 inLen scrLen fuel hcomp
    · simp only [hle, ↓reduceIte] at hrel
      exact absurd hrel hr

/-- **Two-stage C0-emitted unconditional `reflect`:**
If a verified C0 emitter emits `outBs'.take r` (`r ≠ 0`) for a decodable module `p`, and
executing `B.mkCodeImage (outBs'.take r)` returns `status = 0` with decoded `out`, then
`runSafeLqb0`, `CallSpec`, and `evalFuelFree` unconditionally agree with `out`. -/
public theorem JitBackend.emitC0_returns_ok_reflect (B : JitBackend)
    {progBs outBs' inBs : List UInt8} {cap r scrLen fuel : Nat}
    {p : FlatMod0} {obs : NativeObs} {out : Nat × Nat}
    (hdec : decodeMod0 (encodeBytesU8 progBs) = some p)
    (hrel : JitEmitRelOf B.compileLqb0 progBs cap r outBs')
    (hr : r ≠ 0)
    (hdom : jitFuelDomTotal p inBs.length scrLen fuel #[inBs] = true)
    (hret : (B.mkCodeImage (outBs'.take r)).Returns B.sem jitEntrySym
      (jitAbiFuel inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel) #[inBs] obs)
    (hok : decodeJitOk inBs.length (sfiWrap p).outLen obs = some out) :
    runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
    runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
    CallSpec (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (Eq out) ∧
    (∀ h : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk,
      evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen h = out) := by
  obtain ⟨img, hcomp, hImgEq, _, _⟩ := B.emitC0_exec_sound hrel hr
  rw [hImgEq] at hret
  exact B.returns_ok_reflect hdec hcomp hdom hret hok

/-- **Two-stage Stage-T2 metadata `EmitC0` execution soundness (Wave 6 P0-1):**
Given a verified C0 emitter satisfying `JitEmitMetaRelOf` with `rc = emitStatusOk`, the Stage T2
host allocates `(meta_.effOutLen, meta_.effMaxDepth)` directly from `work_ptr[1..2]` without ever
parsing untrusted `progBs`, and `B.mkCodeImage (outBs'.take meta_.totalBytes)` satisfies the exact
3-way `Spec` for `emitMod progBs` (valid `sfiWrap p` OR safe `trapMod0` fallback). -/
public theorem JitBackend.emitC0_meta_exec_sound (B : JitBackend)
    {progBs outBs' : List UInt8} {cap rc : Nat} {meta_ : JitEmitMeta}
    (hrel : JitEmitMetaRelOf B.compileLqb0 progBs cap rc meta_ outBs')
    (hrc : rc = emitStatusOk) :
    ∃ img,
      B.compileLqb0 (encodeBytesU8 progBs) = .ok img ∧
      meta_.totalBytes = img.text.size ∧
      B.mkCodeImage (outBs'.take meta_.totalBytes) = img ∧
      ∀ (inLen scrLen fuel : Nat),
        (B.mkCodeImage (outBs'.take meta_.totalBytes)).Spec B.sem
          (jitFuelDomTotal
            (match decodeMod0 (encodeBytesU8 progBs) with | none => trapMod0 | some p => p)
            inLen scrLen fuel)
          jitEntrySym
          (jitAbiFuel inLen meta_.effOutLen scrLen meta_.effMaxDepth fuel)
          (jitFuelPostTotal
            (match decodeMod0 (encodeBytesU8 progBs) with | none => trapMod0 | some p => p)
            scrLen fuel) := by
  obtain ⟨hout, hdep, _, hmatch⟩ := hrel
  cases hcomp : B.compileLqb0 (encodeBytesU8 progBs) with
  | error e =>
    rw [hcomp] at hmatch
    rw [hrc] at hmatch
    simp [emitStatusOk, emitStatusCodeTooLarge] at hmatch
  | ok img =>
    rw [hcomp] at hmatch
    obtain ⟨htot, hif⟩ := hmatch
    by_cases hle : img.text.size ≤ cap
    · simp only [hle, ↓reduceIte] at hif
      obtain ⟨_, htake⟩ := hif
      have hImgEq : B.mkCodeImage (outBs'.take meta_.totalBytes) = img := by
        rw [htot, htake]
        exact (B.compileLqb0_shape hcomp).symm
      refine ⟨img, rfl, htot, hImgEq, fun inLen scrLen fuel => ?_⟩
      rw [hImgEq]
      cases hdec : decodeMod0 (encodeBytesU8 progBs) with
      | none =>
        have hout' : meta_.effOutLen = (sfiWrap trapMod0).outLen := by
          rw [hout, emitMod, hdec, (sfiWrap_header_eq (p := trapMod0) (by decide)).1]
        have hdep' : meta_.effMaxDepth = (sfiWrap trapMod0).maxDepth := by
          rw [hdep, emitMod, hdec, (sfiWrap_header_eq (p := trapMod0) (by decide)).2]
        rw [hout', hdep']
        unfold JitBackend.compileLqb0 at hcomp
        rw [hdec] at hcomp
        exact B.spec_fuel_total trapMod0 inLen scrLen fuel hcomp
      | some p =>
        have hout' : meta_.effOutLen = (sfiWrap p).outLen := by
          rw [hout]; simp [emitMod, hdec]
        have hdep' : meta_.effMaxDepth = (sfiWrap p).maxDepth := by
          rw [hdep]; simp [emitMod, hdec]
        rw [hout', hdep']
        exact B.compileLqb0_spec_fuel_total inLen scrLen fuel hdec hcomp
    · simp only [hle, ↓reduceIte] at hif
      rw [hrc] at hif
      simp [emitStatusOk, emitStatusOutTooSmall] at hif

/-- **Hypothesis-free Stage T2 `EmitC0` reflection (Wave 6 P0-1 + P0-2):**
Without assuming `decodeMod0 (encodeBytesU8 progBs) = some p` up front, if `EmitC0` returns
`rc = emitStatusOk` and running `outBs'.take meta_.totalBytes` under `(meta_.effOutLen,
meta_.effMaxDepth)` returns `status = 0` with decoded `out`, then `progBs` MUST be a valid decodable
module (`meta_.validHeader = true`) and `runSafeLqb0`, `CallSpec`, and `evalFuelFree` all agree
unconditionally with `out`. -/
public theorem JitBackend.emitC0_meta_returns_ok_reflect (B : JitBackend)
    {progBs outBs' inBs : List UInt8} {cap rc scrLen fuel : Nat}
    {meta_ : JitEmitMeta} {obs : NativeObs} {out : Nat × Nat}
    (hrel : JitEmitMetaRelOf B.compileLqb0 progBs cap rc meta_ outBs')
    (hrc : rc = emitStatusOk)
    (hdom : jitFuelDomTotal
      (match decodeMod0 (encodeBytesU8 progBs) with | none => trapMod0 | some p => p)
      inBs.length scrLen fuel #[inBs] = true)
    (hret : (B.mkCodeImage (outBs'.take meta_.totalBytes)).Returns B.sem jitEntrySym
      (jitAbiFuel inBs.length meta_.effOutLen scrLen meta_.effMaxDepth fuel) #[inBs] obs)
    (hok : decodeJitOk inBs.length meta_.effOutLen obs = some out) :
    meta_.validHeader = true ∧
    runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
    CallSpec (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (Eq out) ∧
    (∀ h : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk,
      evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen h = out) := by
  have ⟨hout, hdep, hval, _⟩ := hrel
  obtain ⟨img, hcomp, _, hImgEq, _⟩ := B.emitC0_meta_exec_sound hrel hrc
  rw [hImgEq] at hret
  cases hdec : decodeMod0 (encodeBytesU8 progBs) with
  | none =>
    simp only [hdec] at hdom
    have hout' : meta_.effOutLen = (sfiWrap trapMod0).outLen := by
      rw [hout, emitMod, hdec, (sfiWrap_header_eq (p := trapMod0) (by decide)).1]
    have hdep' : meta_.effMaxDepth = (sfiWrap trapMod0).maxDepth := by
      rw [hdep, emitMod, hdec, (sfiWrap_header_eq (p := trapMod0) (by decide)).2]
    rw [hout', hdep'] at hret
    rw [hout'] at hok
    have hnone := B.malformed_never_ok hdec hcomp hdom hret
    rw [hnone] at hok
    cases hok
  | some p =>
    simp only [hdec] at hdom
    have hout' : meta_.effOutLen = (sfiWrap p).outLen := by
      rw [hout]; simp [emitMod, hdec]
    have hdep' : meta_.effMaxDepth = (sfiWrap p).maxDepth := by
      rw [hdep]; simp [emitMod, hdec]
    rw [hout', hdep'] at hret
    rw [hout'] at hok
    have ⟨hrunP, hlqb, hcs, hff⟩ := B.returns_ok_reflect hdec hcomp hdom hret hok
    refine ⟨?_, hlqb, hcs, hff⟩
    have hhok : headerOk p = true := by
      unfold runSafeMod0 initState at hrunP
      cases hh : headerOk p with
      | true => rfl
      | false => simp [hh] at hrunP
    rw [hval]
    simp [wireHeaderOk, hdec, hhok]

/-! ## 5. `<= std3` Axiom Hygiene Guards -/

#assert_std3 encodeBytesU8_eq_native
#assert_std3 encodeBytesU8_decodeBytes
#assert_std3 sfiWrap_header_eq
#assert_std3 jitDomBaseFuel_of_fit
#assert_std3 jit_call_params_of_ok
#assert_std3 JitBackend.compileLqb0_ok_total
#assert_std3 JitBackend.compileLqb0_spec_fuel_total
#assert_std3 JitBackend.returns_sound
#assert_std3 JitBackend.exists_returns
#assert_std3 JitBackend.returns_ok_reflect
#assert_std3 JitBackend.malformed_never_ok
#assert_std3 JitBackend.toSoundFuelInterp
#assert_std3 JitBackend.toSoundInterp
#assert_std3 JitBackend.interp_eq_evalFuelFree
#assert_std3 JitBackend.emitC0_exec_sound
#assert_std3 JitBackend.emitC0_returns_ok_reflect
#assert_std3 JitBackend.emitC0_meta_exec_sound
#assert_std3 JitBackend.emitC0_meta_returns_ok_reflect

end LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
