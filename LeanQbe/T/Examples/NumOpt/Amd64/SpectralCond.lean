/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCondImg
public import LeanQbe.T.Examples.NumOpt.Proc.SpectralCond
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenSpectralCondUnit` (`40` fns, `2` exports)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenSpectralCondReal : Realization byteSem bwenSpectralCondUnit`
  (`@[native_realization]`, auto-discovered by `LeanQbe.Attest.runExec`).
- `bwenSpectralApplyX64_spec` & `bwenSpectralCondX64_spec`: closed host-free x86-64
  `CodeImage.Spec` under `byteSem` for BOTH exports (`bwen_spectral_apply_banded_bytes` &
  `bwen_spectral_cond_apply_bytes`).
- `bwenSpectralApplyX64_wp` & `bwenSpectralCondX64_wp`: unfolded universal SysV ABI
  `Eventually (byteStep1 bwenSpectralCondImg baseAddr)` total-correctness `Wp` under
  `X64ConformingCall ... maxNativeStack`.
- Closed x86-64 `byteSem` end-to-end compositional chaining theorems over EVERY
  `[ArchimedeanField R]`:
  - `bwenSpectralApplyX64_dual_shard_e2e_archimedean`
  - `bwenSpectralCondX64_dual_shard_e2e_archimedean`
  - `bwenSpectralApplyX64_l0c1_rashomon_e2e_archimedean`
  - `bwenSpectralCondX64_l0c1_rashomon_e2e_archimedean`
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open Kraken.X64
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Compositional
open LeanQbe.T.Examples.NumOpt.Amd64.DualShard
open LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
open LeanQbe.T.Examples.GrindCheckers.Common

public section

public abbrev spectralCondExports : List Sym :=
  ["bwen_spectral_apply_banded_bytes", "bwen_spectral_cond_apply_bytes"]

public theorem bwenSpectralCondImg_ok :
    ImageOk bwenSpectralCondImg spectralCondExports :=
  ImageOk.of_checkValidNat bwenSpectralCondImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenSpectralCondUnit` (`40` fns, `2`
exports, `abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenSpectralCondReal :
    Realization byteSem bwenSpectralCondUnit :=
  realizeLinked_inlinePlan bwenSpectralCondUnit spectralCondInlPlan
    bwenSpectralCondCert (by decide)
    bwenSpectralCondImg spectralCondExports
    bwenSpectralCondImg_ok
    bwenSpectralCondImg.hostOf bwenSpectralCondImg.loaded
    bwenSpectralCond_abiClean bwenSpectralCond_noBareRelLabel

/-! ## 1. Closed Host-Free x86-64 `CodeImage.Spec byteSem` (Both Exports) -/

/-- Closed x86-64 `CodeImage.Spec byteSem` for EXPORT 1 (`bwen_spectral_apply_banded_bytes`). -/
public theorem bwenSpectralApplyX64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenSpectralCondImg.Spec byteSem (bwenSpectralCondDom workLen outLen)
      "bwen_spectral_apply_banded_bytes"
      (bwenSpectralCondAbi workLen outLen) (bwenSpectralApplyPost outLen) :=
  bwenSpectralCondReal.lift List.mem_cons_self
    (bwenSpectralApply_callSpec workLen outLen hout)

/-- Closed x86-64 `CodeImage.Spec byteSem` for EXPORT 2 (`bwen_spectral_cond_apply_bytes`). -/
public theorem bwenSpectralCondX64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenSpectralCondImg.Spec byteSem (bwenSpectralCondDom workLen outLen)
      "bwen_spectral_cond_apply_bytes"
      (bwenSpectralCondAbi workLen outLen) (bwenSpectralCondPost outLen) :=
  bwenSpectralCondReal.lift (List.mem_cons_of_mem _ List.mem_cons_self)
    (bwenSpectralCond_callSpec workLen outLen hout)

/-! ## 2. Unfolded Universal SysV ABI `Eventually (byteStep1 ...)` Total `Wp` -/

private theorem sc_wp_eventually_of_spec {img : CodeImage} {dom : NativeDom} {fn : Sym}
    {abi : NativeAbi} {post : NativePost}
    (hspec : img.Spec byteSem dom fn abi post)
    {ins : NativeInputs} (hdom : dom ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (off : Nat) (hent : img.entry? fn = some off) (hoff : off < img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 img baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
          post ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, hro, _⟩ => ⟨hpc, hcal, hsp, hro⟩)
    (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB)

/-- **Unfolded Universal SysV ABI `Eventually byteStep1` Total `Wp` — EXPORT 1
(`bwen_spectral_apply_banded_bytes`, `<= std3`):** -/
public theorem bwenSpectralApplyX64_wp (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenSpectralCondDom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenSpectralCondImg.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenSpectralCondImg.entry? "bwen_spectral_apply_banded_bytes" = some off)
    (hoff : off < bwenSpectralCondImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenSpectralCondImg baseAddr
      (bwenSpectralCondAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenSpectralCondImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs (bwenSpectralCondAbi workLen outLen).outs outs ∧
          bwenSpectralApplyPost outLen ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  sc_wp_eventually_of_spec (bwenSpectralApplyX64_spec workLen outLen hout)
    hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf

/-- **Unfolded Universal SysV ABI `Eventually byteStep1` Total `Wp` — EXPORT 2
(`bwen_spectral_cond_apply_bytes`, `<= std3`):** -/
public theorem bwenSpectralCondX64_wp (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenSpectralCondDom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenSpectralCondImg.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenSpectralCondImg.entry? "bwen_spectral_cond_apply_bytes" = some off)
    (hoff : off < bwenSpectralCondImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenSpectralCondImg baseAddr
      (bwenSpectralCondAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenSpectralCondImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs (bwenSpectralCondAbi workLen outLen).outs outs ∧
          bwenSpectralCondPost outLen ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  sc_wp_eventually_of_spec (bwenSpectralCondX64_spec workLen outLen hout)
    hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf

/-! ## 3. Closed x86-64 `byteSem` Direct Soundness & End-to-End Chaining (`<= std3`) -/

/-- Closed x86-64 `byteSem` soundness for EXPORT 1 (`bwen_spectral_apply_banded_bytes`). -/
public theorem bwenSpectralApplyX64_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs} (hi : 1 < ins.size)
    (houtFit : spcOutHdrBytes + ins[0].length ≤ outLen)
    (hdom : bwenSpectralCondDom workLen outLen ins = true)
    (hret : bwenSpectralCondImg.Returns byteSem "bwen_spectral_apply_banded_bytes"
      (bwenSpectralCondAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ outBs : List UInt8, obs.outs = #[outBs] ∧
      BwenSpectralApplyWitness ins[0] ins[1] outBs :=
  bwen_spectral_apply_sound workLen outLen hout hi houtFit
    (bwenSpectralCondReal.returns (P := bwenSpectralApplyProc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- Closed x86-64 `byteSem` soundness for EXPORT 2 (`bwen_spectral_cond_apply_bytes`). -/
public theorem bwenSpectralCondX64_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs} (hi : 1 < ins.size)
    (houtFit : spcOutHdrBytes + ins[0].length ≤ outLen)
    (hdom : bwenSpectralCondDom workLen outLen ins = true)
    (hret : bwenSpectralCondImg.Returns byteSem "bwen_spectral_cond_apply_bytes"
      (bwenSpectralCondAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    let outBytes := spcOutHdrBytes + ins[0].length
    ∃ (outBs wb' : List UInt8) (lenWord : BitVec 64) (spc1Bs : List UInt8),
      obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
      outBytes + 8 + lenWord.toNat ≤ wb'.length ∧
      bytes64 [lenWord] = (wb'.drop outBytes).take 8 ∧
      spc1Bs = (wb'.drop (outBytes + 8)).take lenWord.toNat ∧
      BwenSpectralApplyWitness ins[0] spc1Bs (outBs.take outBytes) :=
  bwen_spectral_cond_sound workLen outLen hout hi houtFit
    (bwenSpectralCondReal.returns (P := bwenSpectralCondProc workLen outLen hout)
      (List.mem_cons_of_mem _ List.mem_cons_self) hdom hret) hrc

/-- **Closed x86-64 `byteSem` End-to-End Chaining (`bwenSpectralCondImg` EXPORT 1 →
`bwenDualShardImg`, `[ArchimedeanField R]`, `<= std3`):** -/
public theorem bwenSpectralApplyX64_dual_shard_e2e_archimedean {R : Type u} [ArchimedeanField R]
    {workSc outSc workDs outDs : Nat}
    {houtSc : outSc ≤ workSc} {houtDs : outDs ≤ workDs}
    {insSc insDs : NativeInputs} {obsSc obsDs : NativeObs}
    (hiSc : 1 < insSc.size) (hiDs : 1 < insDs.size)
    (houtFitSc : spcOutHdrBytes + insSc[0].length ≤ outSc)
    {pws cws dsCws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = insSc[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = insSc[1]) (hdsBytes : bytes64 dsCws = insDs[1])
    (hdomSc : bwenSpectralCondDom workSc outSc insSc = true)
    (hretSc : bwenSpectralCondImg.Returns byteSem "bwen_spectral_apply_banded_bytes"
      (bwenSpectralCondAbi workSc outSc) insSc obsSc)
    (hrcSc : obsSc.rc = 1#64)
    (hdomDs : bwenDualShardDom workDs outDs insDs = true)
    (hretDs : bwenDualShardImg.Returns byteSem "bwen_dual_shard_check_single_bytes"
      (bwenDualShardAbi workDs outDs) insDs obsDs)
    (hrcDs : obsDs.rc = 1#64)
    (hPipe : ∀ outBsSc, obsSc.outs = #[outBsSc] →
      insDs[0] = (outBsSc.drop spcOutHdrBytes).take insSc[0].length)
    (S : SpectralStack P.n)
    (hHasM : spcHasNormalM (cws.getD 4 0#64) = true)
    (hNoW : spcHasWeights (cws.getD 4 0#64) = false)
    (hM :
      let b := (cws.getD 3 0#64).toNat
      let offM := 8 + (b + 1) * P.n
      decodeSymBandMat P.n b ((cws.drop offM).take ((b + 1) * P.n)) = S.normalMat)
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hBounds :
      let b := (cws.getD 3 0#64).toNat
      let L := decodeLowerBand P.n b ((cws.drop 8).take ((b + 1) * P.n))
      ∀ β : Fin P.p → R, P.BoxFeasR β →
        normSqR β ≤ sqR Rβ ∧ normSqR (P.resR β) ≤ sqR Rr ∧
        normSqR (L.applyLTR (P.resR β)) ≤ sqR RL) :
    ∃ (outBsSc : List UInt8) (ows : List (BitVec 64)) (sHatR : Fin P.effNg → R),
      obsSc.outs = #[outBsSc] ∧
      bytes64 ows = outBsSc.take spcOutHdrBytes ∧ ows.length = 8 ∧
      let εChol : Rat := f64ValRat (ows.getD 1 0#64)
      let εX : Rat := f64ValRat (ows.getD 2 0#64)
      let εY : Rat := f64ValRat (ows.getD 3 0#64)
      let tol : Rat := f64ValRat (dsCws.getD 0 0#64)
      let βHatR : Fin P.p → R :=
        fun j => ofRat (f64ValRat (((dsCws.drop 2).take P.p).getD j.val 0#64))
      let δApp : R := ofRat εY + ofRat εX * Rβ
      let δHalf : R :=
        δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr)
      P.BoxFeasR βHatR ∧ P.NormBoundsR βHatR sHatR ∧
      ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
        unifiedMultiSpectralObjR P S βHatR sHatR - unifiedMultiSpectralObjR P S β' s' ≤
          ofRat tol + ofRat 2 * δHalf :=
  bwen_spectral_apply_dual_shard_e2e_archimedean (R := R) hiSc hiDs houtFitSc hpBytes hdecP
    hcBytes hdsBytes
    (bwenSpectralCondReal.returns (P := bwenSpectralApplyProc workSc outSc houtSc)
      List.mem_cons_self hdomSc hretSc) hrcSc
    (bwenDualShardReal.returns (P := bwenDualShardSingleProc workDs outDs houtDs)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdomDs hretDs) hrcDs
    hPipe S hHasM hNoW hM hRr hRL hRβ hBounds

/-- **Closed x86-64 `byteSem` End-to-End Chaining (`bwenSpectralCondImg` EXPORT 2 →
`bwenDualShardImg`, `[ArchimedeanField R]`, `<= std3`):** -/
public theorem bwenSpectralCondX64_dual_shard_e2e_archimedean {R : Type u} [ArchimedeanField R]
    {workSc outSc workDs outDs : Nat}
    {houtSc : outSc ≤ workSc} {houtDs : outDs ≤ workDs}
    {insSc insDs : NativeInputs} {obsSc obsDs : NativeObs}
    (hiSc : 1 < insSc.size) (hiDs : 1 < insDs.size)
    (houtFitSc : spcOutHdrBytes + insSc[0].length ≤ outSc)
    {pws dsCws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = insSc[0]) (hdecP : decodeProbWords pws = some P)
    (hdsBytes : bytes64 dsCws = insDs[1])
    (hdomSc : bwenSpectralCondDom workSc outSc insSc = true)
    (hretSc : bwenSpectralCondImg.Returns byteSem "bwen_spectral_cond_apply_bytes"
      (bwenSpectralCondAbi workSc outSc) insSc obsSc)
    (hrcSc : obsSc.rc = 1#64)
    (hdomDs : bwenDualShardDom workDs outDs insDs = true)
    (hretDs : bwenDualShardImg.Returns byteSem "bwen_dual_shard_check_single_bytes"
      (bwenDualShardAbi workDs outDs) insDs obsDs)
    (hrcDs : obsDs.rc = 1#64)
    (hPipe : ∀ outBsSc, obsSc.outs = #[outBsSc] →
      insDs[0] = (outBsSc.drop spcOutHdrBytes).take insSc[0].length)
    (S : SpectralStack P.n)
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hEmitted : ∀ (cws : List (BitVec 64)) (wbSc : List UInt8) (lenWord : BitVec 64),
      obsSc.outs = #[wbSc.take outSc] →
      bytes64 [lenWord] = (wbSc.drop (spcOutHdrBytes + insSc[0].length)).take 8 →
      bytes64 cws = (wbSc.drop (spcOutHdrBytes + insSc[0].length + 8)).take lenWord.toNat →
      spcHasNormalM (cws.getD 4 0#64) = true ∧
      spcHasWeights (cws.getD 4 0#64) = false ∧
      (let b := (cws.getD 3 0#64).toNat
       let offM := 8 + (b + 1) * P.n
       decodeSymBandMat P.n b ((cws.drop offM).take ((b + 1) * P.n)) = S.normalMat) ∧
      (let b := (cws.getD 3 0#64).toNat
       let L := decodeLowerBand P.n b ((cws.drop 8).take ((b + 1) * P.n))
       ∀ β : Fin P.p → R, P.BoxFeasR β →
         normSqR β ≤ sqR Rβ ∧ normSqR (P.resR β) ≤ sqR Rr ∧
         normSqR (L.applyLTR (P.resR β)) ≤ sqR RL)) :
    ∃ (outBsSc : List UInt8) (ows : List (BitVec 64)) (sHatR : Fin P.effNg → R),
      obsSc.outs = #[outBsSc] ∧
      bytes64 ows = outBsSc.take spcOutHdrBytes ∧ ows.length = 8 ∧
      let εChol : Rat := f64ValRat (ows.getD 1 0#64)
      let εX : Rat := f64ValRat (ows.getD 2 0#64)
      let εY : Rat := f64ValRat (ows.getD 3 0#64)
      let tol : Rat := f64ValRat (dsCws.getD 0 0#64)
      let βHatR : Fin P.p → R :=
        fun j => ofRat (f64ValRat (((dsCws.drop 2).take P.p).getD j.val 0#64))
      let δApp : R := ofRat εY + ofRat εX * Rβ
      let δHalf : R :=
        δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr)
      P.BoxFeasR βHatR ∧ P.NormBoundsR βHatR sHatR ∧
      ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
        unifiedMultiSpectralObjR P S βHatR sHatR - unifiedMultiSpectralObjR P S β' s' ≤
          ofRat tol + ofRat 2 * δHalf :=
  bwen_spectral_cond_dual_shard_e2e_archimedean (R := R) hiSc hiDs houtFitSc hpBytes hdecP
    hdsBytes
    (bwenSpectralCondReal.returns (P := bwenSpectralCondProc workSc outSc houtSc)
      (List.mem_cons_of_mem _ List.mem_cons_self) hdomSc hretSc) hrcSc
    (bwenDualShardReal.returns (P := bwenDualShardSingleProc workDs outDs houtDs)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdomDs hretDs) hrcDs
    hPipe S hRr hRL hRβ hEmitted

/-- **Closed x86-64 `byteSem` End-to-End Chaining (`bwenSpectralCondImg` EXPORT 1 →
`bwenL0CardCheckerImg`, Top-`M` Rashomon, `[ArchimedeanField R]`, `<= std3`):** -/
public theorem bwenSpectralApplyX64_l0c1_rashomon_e2e_archimedean
    {R : Type u} [ArchimedeanField R]
    {workSc outSc workL0 outL0 : Nat}
    {houtSc : outSc ≤ workSc} {houtL0 : outL0 ≤ workL0}
    {insSc insL0 : NativeInputs} {obsSc obsL0 : NativeObs}
    (hiSc : 1 < insSc.size) (hiL0 : 1 < insL0.size)
    (houtFitSc : spcOutHdrBytes + insSc[0].length ≤ outSc)
    {pws cws l0Cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = insSc[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = insSc[1]) (hl0Bytes : bytes64 l0Cws = insL0[1])
    (hpoolM : poolM = l0c1PoolM (l0Cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (l0Cws.getD 3 0#64) = false)
    (houtFitL0 : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outL0)
    (hdomSc : bwenSpectralCondDom workSc outSc insSc = true)
    (hretSc : bwenSpectralCondImg.Returns byteSem "bwen_spectral_apply_banded_bytes"
      (bwenSpectralCondAbi workSc outSc) insSc obsSc)
    (hrcSc : obsSc.rc = 1#64)
    (hdomL0 : bwenL0CardCheckerDom workL0 outL0 insL0 = true)
    (hretL0 : bwenL0CardCheckerImg.Returns byteSem "bwen_l0_card_check_bytes"
      (bwenL0CardCheckerAbi workL0 outL0) insL0 obsL0)
    (hrcL0 : obsL0.rc = 1#64)
    (hPipe : ∀ outBsSc, obsSc.outs = #[outBsSc] →
      insL0[0] = (outBsSc.drop spcOutHdrBytes).take insSc[0].length)
    (S : SpectralStack P.n)
    (hHasM : spcHasNormalM (cws.getD 4 0#64) = true)
    (hNoW : spcHasWeights (cws.getD 4 0#64) = false)
    (hM :
      let b := (cws.getD 3 0#64).toNat
      let offM := 8 + (b + 1) * P.n
      decodeSymBandMat P.n b ((cws.drop offM).take ((b + 1) * P.n)) = S.normalMat)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurvPt : ∀ (outPws : List (BitVec 64)) (Ptilde : UnifiedProb),
      bytes64 outPws = insL0[0] → decodeProbWords outPws = some Ptilde →
      ∀ j : Fin Ptilde.p, 0 < finSum (fun i => ratSq (Ptilde.X i j)) + Ptilde.rho j)
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hBounds :
      let b := (cws.getD 3 0#64).toNat
      let L := decodeLowerBand P.n b ((cws.drop 8).take ((b + 1) * P.n))
      let flagsBit := l0Cws.getD 3 0#64
      let kBit := l0Cws.getD 4 0#64
      let dminBit := l0Cws.getD 5 0#64
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (l0Cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      ∀ β : Fin P.p → R, ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        normSqR β ≤ sqR Rβ ∧ normSqR (P.resR β) ≤ sqR Rr ∧
        normSqR (L.applyLTR (P.resR β)) ≤ sqR RL) :
    ∃ (outBsSc outBsL0 : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      obsSc.outs = #[outBsSc] ∧ obsL0.outs = #[outBsL0] ∧
      bytes64 ows = outBsSc.take spcOutHdrBytes ∧ ows.length = 8 ∧
      bytes64 pHiWs = (outBsL0.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBsL0.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let εChol : Rat := f64ValRat (ows.getD 1 0#64)
      let εX : Rat := f64ValRat (ows.getD 2 0#64)
      let εY : Rat := f64ValRat (ows.getD 3 0#64)
      let tol : Rat := f64ValRat (l0Cws.getD 2 0#64)
      let flagsBit := l0Cws.getD 3 0#64
      let kBit := l0Cws.getD 4 0#64
      let dminBit := l0Cws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (l0Cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (l0Cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      let poolBetaR : Nat → Fin P.p → R := fun a j => ofRat (pool.beta a j)
      let δApp : R := ofRat εY + ofRat εX * Rβ
      let δHalf : R :=
        δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr)
      (∀ a : Nat, a < poolLen →
        ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId (poolBetaR a)) ∧
      (∀ β' : Fin P.p → R,
        ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
        (∀ a : Nat, a < poolLen → ¬ suppEqR β' (poolBetaR a)) →
        poolLen = poolM ∧ 0 < poolM ∧
          unifiedL0MultiObjR P lam0 S (poolBetaR (poolM - 1)) -
            unifiedL0MultiObjR P lam0 S β' ≤ ofRat tol + ofRat 2 * δHalf) ∧
      (∀ a : Nat, a < poolLen →
        ∀ β' : Fin P.p → R,
          ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
          suppEqR β' (poolBetaR a) →
          unifiedL0MultiObjR P lam0 S (poolBetaR a) -
            unifiedL0MultiObjR P lam0 S β' ≤ ofRat tol + ofRat 2 * δHalf) :=
  bwen_spectral_apply_l0c1_rashomon_e2e_archimedean (R := R) hiSc hiL0 houtFitSc hpBytes hdecP
    hcBytes hl0Bytes hpoolM hNoShard houtFitL0
    (bwenSpectralCondReal.returns (P := bwenSpectralApplyProc workSc outSc houtSc)
      List.mem_cons_self hdomSc hretSc) hrcSc
    (bwenL0CardCheckerReal.returns (P := bwenL0CardCheckerProc workL0 outL0 houtL0)
      List.mem_cons_self hdomL0 hretL0) hrcL0
    hPipe S hHasM hNoW hM loVal hiVal hlo hhi hcurvPt hRr hRL hRβ hBounds

/-- **Closed x86-64 `byteSem` End-to-End Chaining (`bwenSpectralCondImg` EXPORT 2 →
`bwenL0CardCheckerImg`, Top-`M` Rashomon, `[ArchimedeanField R]`, `<= std3`):** -/
public theorem bwenSpectralCondX64_l0c1_rashomon_e2e_archimedean
    {R : Type u} [ArchimedeanField R]
    {workSc outSc workL0 outL0 : Nat}
    {houtSc : outSc ≤ workSc} {houtL0 : outL0 ≤ workL0}
    {insSc insL0 : NativeInputs} {obsSc obsL0 : NativeObs}
    (hiSc : 1 < insSc.size) (hiL0 : 1 < insL0.size)
    (houtFitSc : spcOutHdrBytes + insSc[0].length ≤ outSc)
    {pws l0Cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = insSc[0]) (hdecP : decodeProbWords pws = some P)
    (hl0Bytes : bytes64 l0Cws = insL0[1])
    (hpoolM : poolM = l0c1PoolM (l0Cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (l0Cws.getD 3 0#64) = false)
    (houtFitL0 : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outL0)
    (hdomSc : bwenSpectralCondDom workSc outSc insSc = true)
    (hretSc : bwenSpectralCondImg.Returns byteSem "bwen_spectral_cond_apply_bytes"
      (bwenSpectralCondAbi workSc outSc) insSc obsSc)
    (hrcSc : obsSc.rc = 1#64)
    (hdomL0 : bwenL0CardCheckerDom workL0 outL0 insL0 = true)
    (hretL0 : bwenL0CardCheckerImg.Returns byteSem "bwen_l0_card_check_bytes"
      (bwenL0CardCheckerAbi workL0 outL0) insL0 obsL0)
    (hrcL0 : obsL0.rc = 1#64)
    (hPipe : ∀ outBsSc, obsSc.outs = #[outBsSc] →
      insL0[0] = (outBsSc.drop spcOutHdrBytes).take insSc[0].length)
    (S : SpectralStack P.n)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurvPt : ∀ (outPws : List (BitVec 64)) (Ptilde : UnifiedProb),
      bytes64 outPws = insL0[0] → decodeProbWords outPws = some Ptilde →
      ∀ j : Fin Ptilde.p, 0 < finSum (fun i => ratSq (Ptilde.X i j)) + Ptilde.rho j)
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hEmitted : ∀ (cws : List (BitVec 64)) (wbSc : List UInt8) (lenWord : BitVec 64),
      obsSc.outs = #[wbSc.take outSc] →
      bytes64 [lenWord] = (wbSc.drop (spcOutHdrBytes + insSc[0].length)).take 8 →
      bytes64 cws = (wbSc.drop (spcOutHdrBytes + insSc[0].length + 8)).take lenWord.toNat →
      spcHasNormalM (cws.getD 4 0#64) = true ∧
      spcHasWeights (cws.getD 4 0#64) = false ∧
      (let b := (cws.getD 3 0#64).toNat
       let offM := 8 + (b + 1) * P.n
       decodeSymBandMat P.n b ((cws.drop offM).take ((b + 1) * P.n)) = S.normalMat) ∧
      (let b := (cws.getD 3 0#64).toNat
       let L := decodeLowerBand P.n b ((cws.drop 8).take ((b + 1) * P.n))
       let flagsBit := l0Cws.getD 3 0#64
       let kBit := l0Cws.getD 4 0#64
       let dminBit := l0Cws.getD 5 0#64
       let compId : Fin P.p → Nat := fun j =>
         if l0c1HasCompDist flagsBit then (l0Cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
         else 0
       ∀ β : Fin P.p → R, ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
         normSqR β ≤ sqR Rβ ∧ normSqR (P.resR β) ≤ sqR Rr ∧
         normSqR (L.applyLTR (P.resR β)) ≤ sqR RL)) :
    ∃ (outBsSc outBsL0 : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      obsSc.outs = #[outBsSc] ∧ obsL0.outs = #[outBsL0] ∧
      bytes64 ows = outBsSc.take spcOutHdrBytes ∧ ows.length = 8 ∧
      bytes64 pHiWs = (outBsL0.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBsL0.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let εChol : Rat := f64ValRat (ows.getD 1 0#64)
      let εX : Rat := f64ValRat (ows.getD 2 0#64)
      let εY : Rat := f64ValRat (ows.getD 3 0#64)
      let tol : Rat := f64ValRat (l0Cws.getD 2 0#64)
      let flagsBit := l0Cws.getD 3 0#64
      let kBit := l0Cws.getD 4 0#64
      let dminBit := l0Cws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (l0Cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (l0Cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      let poolBetaR : Nat → Fin P.p → R := fun a j => ofRat (pool.beta a j)
      let δApp : R := ofRat εY + ofRat εX * Rβ
      let δHalf : R :=
        δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr)
      (∀ a : Nat, a < poolLen →
        ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId (poolBetaR a)) ∧
      (∀ β' : Fin P.p → R,
        ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
        (∀ a : Nat, a < poolLen → ¬ suppEqR β' (poolBetaR a)) →
        poolLen = poolM ∧ 0 < poolM ∧
          unifiedL0MultiObjR P lam0 S (poolBetaR (poolM - 1)) -
            unifiedL0MultiObjR P lam0 S β' ≤ ofRat tol + ofRat 2 * δHalf) ∧
      (∀ a : Nat, a < poolLen →
        ∀ β' : Fin P.p → R,
          ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
          suppEqR β' (poolBetaR a) →
          unifiedL0MultiObjR P lam0 S (poolBetaR a) -
            unifiedL0MultiObjR P lam0 S β' ≤ ofRat tol + ofRat 2 * δHalf) :=
  bwen_spectral_cond_l0c1_rashomon_e2e_archimedean (R := R) hiSc hiL0 houtFitSc hpBytes hdecP
    hl0Bytes hpoolM hNoShard houtFitL0
    (bwenSpectralCondReal.returns (P := bwenSpectralCondProc workSc outSc houtSc)
      (List.mem_cons_of_mem _ List.mem_cons_self) hdomSc hretSc) hrcSc
    (bwenL0CardCheckerReal.returns (P := bwenL0CardCheckerProc workL0 outL0 houtL0)
      List.mem_cons_self hdomL0 hretL0) hrcL0
    hPipe S loVal hiVal hlo hhi hcurvPt hRr hRL hRβ hEmitted

#assert_std3 bwenSpectralCondImg_ok
#assert_std3 bwenSpectralCondReal
#assert_std3 bwenSpectralApplyX64_spec
#assert_std3 bwenSpectralCondX64_spec
#assert_std3 bwenSpectralApplyX64_wp
#assert_std3 bwenSpectralCondX64_wp
#assert_std3 bwenSpectralApplyX64_sound
#assert_std3 bwenSpectralCondX64_sound
#assert_std3 bwenSpectralApplyX64_dual_shard_e2e_archimedean
#assert_std3 bwenSpectralCondX64_dual_shard_e2e_archimedean
#assert_std3 bwenSpectralApplyX64_l0c1_rashomon_e2e_archimedean
#assert_std3 bwenSpectralCondX64_l0c1_rashomon_e2e_archimedean

end

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
