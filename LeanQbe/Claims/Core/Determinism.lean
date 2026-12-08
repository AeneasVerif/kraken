/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.ClaimTypes
public import LeanQbe.T.Det.RelocCheck
public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.Examples.Kissat.DetReloc.SolverSpec
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.DetReloc.Check12
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Bitblast.Src.Header
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.DetReloc.Overlay
public import LeanQbe.T.Examples.Vibesat.DetReloc.Target
import LeanQbe.T.Examples.Kissat.DetReloc.Target
import LeanQbe.T.Examples.Bitblast.DetReloc.Target
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Arch-Free Buffer-Address-Independent Output Determinism (`Claims/Core/Determinism.lean`)

**Assurance Level:** **QBE** (100% arch-free QBE-IR `detOutcome` / `CalleeRelocChecked`; zero x86-64
or Arm64 imports, `0` `ModuleOk` hypotheses, `<= std3`).

## Plain-English Claim
All three multi-hundred-function SAT/BV/Wasm solvers prove **Theorem B** at QBE IR level:
1. `kissat_reloc_checked_420`: `447` Kissat phase functions + `6` `.hdr`-only entry wrappers pass
   decidable 3-region `CalleeRelocChecked kissatRelocCfg kissatPhaseTbl.lookup kissatModule`.
2. `kissat_solve_bytes_det_ir`: Exists pure buffer-address-free `F(cnfBytes, workInit, fuel)`
   predicting `detOutcome kissatModule fnSolveBytes` return code, SAT model, and scalar bytes
   across ALL `DetBuffersOk` placements `(inPtr, workPtr)`.
3. `bv_solve_bytes_det_ir`: Same `∃ F` buffer-address-free IR determinism over `518`-fn
   `kbLinkedMod` (`Bitblast + Kissat` `[0, 2304)` overlay).
4. `vibesat_reloc_extendRegions`: Reuses all Kissat leaf checks across Vibesat's 5-region config
   with ZERO re-checking via `CalleeRelocChecked.extendRegions`.
5. `vibesat_solve_bytes_det_ir`: Guest-parametric QBE-IR determinism (`∃ F`) for any validated
   acyclic reloc-checked Wasm `XorGauss` guest linked with `472`-fn Vibesat host.

## Trusted Definitions (TCB)
* `DetBuffersOk`, `readU64LE`, `extractSolverModel`, `isKissatScalarOff`, `kissatScalarBytesEq`,
  `isVibesatScalarOff`, `vibesatScalarBytesEq`, `detOutcome`, `FnRelocLockstep`.
* Source modules `kissatModule`, `kbLinkedMod`, `vibesatHostInlMod`, `decodeNormalizeAndLowerWasm`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.Determinism

public section

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.DetReloc
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.DetReloc

section KeyDefinitions

/-- Placement admissibility for two disjoint buffers `(inPtr, workPtr)`. -/
public theorem DetBuffersOk_def (inPtr workPtr : BitVec 64) (inLen workLen : Nat) :
    DetBuffersOk inPtr workPtr inLen workLen ↔
      inPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧ workPtr.toNat % 64 = 0 ∧
      inPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
      workPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
      inLen + workLen < 2 ^ 56 := DetBuffersOk.iff _ _ _ _

/-- Little-endian 64-bit integer read from byte offset `off` (zero-padded). -/
public theorem readU64LE_def (bs : List UInt8) (off : Nat) :
    readU64LE bs off =
      let b := fun k => (bs[off + k]?.getD 0).toNat
      BitVec.ofNat 64
        (b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
         (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)) := rfl

/-- SAT model bytes `[valsOff, valsOff + 2 * mv)` extracted from a solver work buffer. -/
public theorem extractSolverModel_def (workPtr : BitVec 64) (workOut : List UInt8) :
    extractSolverModel workPtr workOut =
      let mv := (readU64LE workOut 2304).toNat
      let valsPtr := readU64LE workOut 2368
      let valsOff := (valsPtr - workPtr).toNat
      workOut.extract valsOff (valsOff + 2 * mv) := rfl

/-- True outside the `42` `FullHdr` absolute pointer slots inside `[2304, 3456)`. -/
public theorem isKissatScalarOff_def (off : Nat) :
    isKissatScalarOff off =
      if 2304 ≤ off && off < 3456 then !kissatHdrPtrSlots.contains ((off - 2304) / 8)
      else true := rfl

/-- Scalar-byte equality between two Kissat/Vibesat work buffers (`[2304, 3456)` pointers
masked). -/
public theorem kissatScalarBytesEq_def (w1 w2 : List UInt8) :
    kissatScalarBytesEq w1 w2 ↔
      w1.length = w2.length ∧
      ∀ off < w1.length, isKissatScalarOff off = true → w1[off]? = w2[off]? :=
  Iff.rfl

/-- Scalar-offset predicate for Vibesat work buffers (excludes Kissat `FullHdr` slots and, when
`1048576 ≤ wlen`, the 8-byte `WasmVmCtx.mem_base` slot at `vibesatVmBaseOff wlen`). -/
public theorem isVibesatScalarOff_def (wlen off : Nat) :
    isVibesatScalarOff wlen off =
      (isKissatScalarOff off &&
       !(1048576 ≤ wlen && vibesatVmBaseOff wlen ≤ off && off < vibesatVmBaseOff wlen + 8)) := rfl

/-- Scalar-byte equality between two Vibesat work buffers. -/
public theorem vibesatScalarBytesEq_def (w1 w2 : List UInt8) :
    vibesatScalarBytesEq w1 w2 ↔
      w1.length = w2.length ∧
      ∀ off < w1.length, isVibesatScalarOff w1.length off = true → w1[off]? = w2[off]? := Iff.rfl

/-- Canonical QBE-IR deterministic `(result, postMemory)` outcome function `detOutcome`. -/
public theorem detOutcome_def (M : Module) (fn : Fn) (args : Tup Val fn.as) (m : Mem 64) :
    detOutcome M fn args m =
      @dite _ (∃ fuel res m', interpFn M fuel fn args m = .ok res m') (Classical.propDecidable _)
        (fun h =>
          let h1 := Classical.choose_spec h
          (Classical.choose h1, Classical.choose (Classical.choose_spec h1)))
        (fun _ => (defaultTup fn.rs, m)) := rfl

/-- Same-fuel lock-step relocation simulation invariant across any `GoodPair`. -/
public theorem FnRelocLockstep_def (cfg : RelocCfg) (M : Module) (fn : Fn) (sig : RelocSig) :
    FnRelocLockstep cfg M fn sig ↔
      ∀ (ρ₁ ρ₂ : Placement), GoodPair cfg ρ₁ ρ₂ →
        ∀ (fuel : Nat) (args₁ args₂ : Tup Val fn.as) (m₁ m₂ : Mem 64)
          (r₁ : Tup Val fn.rs) (m₁' : Mem 64),
          TupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂ →
          MemRel cfg ρ₁ ρ₂ m₁ m₂ →
          interpFn M fuel fn args₁ m₁ = .ok r₁ m₁' →
          interpFn M fuel fn args₂ m₂ ≠ .ub →
          ∃ r₂ m₂', interpFn M fuel fn args₂ m₂ = .ok r₂ m₂' ∧
            TupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
            MemRel cfg ρ₁ ρ₂ m₁' m₂' := Iff.rfl

end KeyDefinitions

/-- All `447` phase functions of `kissatModule` pass decidable `CalleeRelocChecked`. -/
public theorem kissat_reloc_checked_420 :
    CalleeRelocChecked kissatRelocCfg kissatPhaseTbl.lookup kissatModule :=
  kissat_calleeRelocChecked

/-- QBE-IR buffer-address-independent output determinism (`∃ F`) for `kissat_solve_bytes`. -/
public theorem kissat_solve_bytes_det_ir :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
        DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
        (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
        let obs := F cnfBytes workInit fuel
        let res := detOutcome kissatModule fnSolveBytes
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
            fuel, ()) m
        res.1 = (obs.1, ()) ∧
        ∃ workOut : List UInt8, workOut.length = workInit.length ∧
          (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
          kissatScalarBytesEq workOut obs.2.2 ∧
          (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1) := by
  obtain ⟨F0, hF0⟩ := LeanQbe.T.Examples.Kissat.DetReloc.kissat_solve_bytes_pure_det
  let F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8 :=
    fun cb wi fl =>
      if h : cb.length + wi.length < 2 ^ 56 then
        let res := F0 ⟨(cb, maskKissatScalars wi, fl),
          by rw [maskKissatScalars_length]; exact h⟩
        (res.1, res.2.2, res.2.1)
      else (0#64, [], [])
  refine ⟨F, fun inPtr workPtr fuel cnfBytes workInit m hbuf hm => ?_⟩
  have hm_emp : (bytes inPtr cnfBytes ⋆ bytes workPtr workInit ⋆ emp) m := by
    rw [sep_emp]; exact hm
  have hdj := disjointBytes_of_bytes_sep hbuf.in_fit hbuf.work_fit hm_emp
  have hm_eq : m = (cnfBytes.At inPtr).union (workInit.At workPtr) := by
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    change cnfBytes.At inPtr = m1 at h1; change workInit.At workPtr = m2 at h2
    subst h1; subst h2; exact hu.symm
  subst hm_eq
  have hfit : cnfBytes.length + workInit.length < 2 ^ 56 := hbuf.total_lt
  have hobs := hF0 cnfBytes workInit fuel inPtr workPtr hfit hbuf hdj
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length, fuel, ())
  let m₀ := (cnfBytes.At inPtr).union (workInit.At workPtr)
  have hm_sep : Solver.solveBytesMem inPtr workPtr cnfBytes workInit.length m₀ :=
    sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj, rfl,
      ⟨workInit, rfl, rfl⟩⟩
  have hQ : fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] args m₀
      (fun _ m' => (bytes inPtr cnfBytes ⋆ region workPtr workInit.length) m')
      (fun _ _ _ _ => False) :=
    fullEnv_solve_bytes_dual_of ⟨(cnfBytes, workInit.length), emp,
      ⟨rfl, rfl, hbuf.in_fit, hbuf.work_fit⟩, by rw [sep_emp]; exact hm_sep,
      fun _ _ m' _ hm' => by rw [sep_emp] at hm'; exact hm'⟩
  obtain ⟨hq, _, _⟩ := detOutcome_spec full_moduleOk rfl fullSolveBytesFn_mem hQ
  have hrev : (region workPtr workInit.length ⋆ bytes inPtr cnfBytes)
      (detOutcome kissatModule fnSolveBytes args m₀).2 := by
    rw [sep_comm]; exact hq
  obtain ⟨workOut, hwl, hm_wo⟩ := region_sep_elim hrev
  have hm_out : (bytes inPtr cnfBytes ⋆ bytes workPtr workOut)
      (detOutcome kissatModule fnSolveBytes args m₀).2 := by
    rw [sep_comm]; exact hm_wo
  have hload : (Mem.loadBytes
      (detOutcome kissatModule fnSolveBytes args m₀).2 workPtr workInit.length).getD [] =
      workOut := by
    have hl := loadBytes_sep_At (by rw [hwl]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_out)
    rw [← hwl, hl]; rfl
  have hr1 : (detOutcome kissatModule fnSolveBytes args m₀).1.1 =
      (F cnfBytes workInit fuel).1 := by
    have h1 := congrArg Prod.fst hobs
    dsimp only [F, kissatSolveObs] at h1 ⊢
    simp only [hfit, ↓reduceDIte]
    exact h1
  refine ⟨Prod.ext hr1 rfl, workOut, hwl, hm_out, ?_, fun h10 => ?_⟩
  · have h21 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.1) hobs
    dsimp only [kissatSolveObs, F] at h21 ⊢
    rw [hload] at h21
    simp only [hfit, ↓reduceDIte]
    rw [← h21]; exact kissatScalarBytesEq_mask_self workOut
  · have h10_res : (detOutcome kissatModule fnSolveBytes args m₀).1.1 = 10#64 :=
      hr1.trans h10
    have hbeq : ((detOutcome kissatModule fnSolveBytes args m₀).1.1 == 10#64) = true :=
      beq_iff_eq.mpr h10_res
    have h22 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.2) hobs
    dsimp only [kissatSolveObs, F] at h22 ⊢
    simp only [hfit, ↓reduceDIte]
    rw [hload, hbeq] at h22
    simpa only [↓reduceIte] using h22

/-- QBE-IR buffer-address-independent output determinism (`∃ F`) for `kbLinkedMod`
(`bv_solve_bytes`). -/
public theorem bv_solve_bytes_det_ir :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ (progPtr workPtr fuel : BitVec 64) (progBytes workInit : List UInt8) (m : Mem 64),
        DetBuffersOk progPtr workPtr progBytes.length workInit.length →
        (bytes progPtr progBytes ⋆ bytes workPtr workInit) m →
        let obs := F progBytes workInit fuel
        let res := detOutcome kbLinkedMod bvSolveBytesFn
          (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
            fuel, ()) m
        res.1 = (obs.1, ()) ∧
        ∃ workOut : List UInt8, workOut.length = workInit.length ∧
          (bytes progPtr progBytes ⋆ bytes workPtr workOut) res.2 ∧
          (obs.1 = 10#64 →
            readU64LE workOut 0 = obs.2.1 ∧
            (readU64LE workOut 0 ≠ bvTrivialSatMagic →
              extractSolverModel workPtr workOut = obs.2.2)) :=
  LeanQbe.T.Examples.Bitblast.DetReloc.bv_solve_bytes_ir_det

/-- Zero-recheck 5-region reuse of all Kissat phase checks across Vibesat (`extendRegions`). -/
public theorem vibesat_reloc_extendRegions :
    CalleeRelocChecked vibesatRelocCfg kissatPhaseTbl.lookup kissatModule :=
  kissat_calleeRelocChecked_extendRegions vibesatExtraRegions

/-- Guest-parametric QBE-IR determinism (`∃ F`) for Vibesat linked with any acyclic
reloc-checked Wasm `XorGauss` guest. -/
public theorem vibesat_solve_bytes_det_ir {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
        DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
        (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
        let obs := F cnfBytes workInit fuel
        let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
            fuel, ()) m
        res.1 = (obs.1, ()) ∧
        ∃ workOut : List UInt8, workOut.length = workInit.length ∧
          (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
          vibesatScalarBytesEq workOut obs.2.2 ∧
          (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1) :=
  LeanQbe.T.Examples.Vibesat.DetReloc.vibesat_solve_bytes_ir_det hdec haux hsub hacyc hext
    hexits hwf hnm hmem hty hfEntry hdisj hGuestEntrySig hGuestReloc

end

/-- info: 'LeanQbe.Claims.Core.Determinism.DetBuffersOk_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DetBuffersOk_def
/--
info: 'LeanQbe.Claims.Core.Determinism.readU64LE_def' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in #print axioms readU64LE_def
/--
info: 'LeanQbe.Claims.Core.Determinism.extractSolverModel_def'
depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in #print axioms extractSolverModel_def
/-- info: 'LeanQbe.Claims.Core.Determinism.isKissatScalarOff_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms isKissatScalarOff_def
/--
info: 'LeanQbe.Claims.Core.Determinism.kissatScalarBytesEq_def'
depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in #print axioms kissatScalarBytesEq_def
/--
info: 'LeanQbe.Claims.Core.Determinism.isVibesatScalarOff_def' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in #print axioms isVibesatScalarOff_def
/--
info: 'LeanQbe.Claims.Core.Determinism.vibesatScalarBytesEq_def'
depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in #print axioms vibesatScalarBytesEq_def
/--
info: 'LeanQbe.Claims.Core.Determinism.detOutcome_def'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms detOutcome_def
/--
info: 'LeanQbe.Claims.Core.Determinism.FnRelocLockstep_def'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FnRelocLockstep_def
/--
info: 'LeanQbe.Claims.Core.Determinism.kissat_reloc_checked_420'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kissat_reloc_checked_420
/--
info: 'LeanQbe.Claims.Core.Determinism.kissat_solve_bytes_det_ir'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kissat_solve_bytes_det_ir
/--
info: 'LeanQbe.Claims.Core.Determinism.bv_solve_bytes_det_ir'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bv_solve_bytes_det_ir
/--
info: 'LeanQbe.Claims.Core.Determinism.vibesat_reloc_extendRegions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms vibesat_reloc_extendRegions
/--
info: 'LeanQbe.Claims.Core.Determinism.vibesat_solve_bytes_det_ir'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms vibesat_solve_bytes_det_ir

end LeanQbe.Claims.Core.Determinism
