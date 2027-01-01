/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUqImg
public import LeanQbe.T.Examples.NumOpt.Proc.RashomonUq
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenRuqUnit` (`24` fns, `1` export)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenRuqReal : Realization byteSem bwenRuqUnit` (`@[native_realization]`, auto-discovered by
  `LeanQbe.Attest.runExec`).
- `bwenRuqX64_spec`: closed host-free x86-64 `CodeImage.Spec` under `byteSem` for
  `"bwen_ruq_check_bytes"`.
- `bwenRuqX64_certified_R`: closed x86-64 `RUQ1` soundness (deduplication, `EBIC_γ` optimality,
  Boltzmann simplex weights, marginal Compound PIPs & `∑ pip = E[K]`, global tail-mass bound)
  over EVERY `[OrderedExpLogField R]`.
- `bwenRuqX64_l0c1_tail_mass_R`: closed x86-64 `L0C1` pool dominance → global unseen-Rashomon
  Boltzmann tail mass bound over EVERY `[OrderedExpLogField R]`.
- `bwenRuqX64_wp_certified_R`: unfolded machine-level omnisemantic `Eventually (byteStep1
  bwenRashomonUqImg baseAddr)` SysV ABI `Wp` theorem under uniform `X64ConformingCall ...
  maxNativeStack`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open Kraken.X64
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem bwenRashomonUqImg_ok :
    ImageOk bwenRashomonUqImg ["bwen_ruq_check_bytes"] :=
  ImageOk.of_checkValidNat bwenRashomonUqImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenRuqUnit` (`24` fns, `abiClean`,
`<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenRuqReal :
    Realization byteSem bwenRuqUnit :=
  realizeLinked_inlinePlan bwenRuqUnit ruqInlPlan
    bwenRashomonUqCert (by decide)
    bwenRashomonUqImg ["bwen_ruq_check_bytes"]
    bwenRashomonUqImg_ok
    bwenRashomonUqImg.hostOf bwenRashomonUqImg.loaded
    bwenRashomonUq_abiClean bwenRashomonUq_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_ruq_check_bytes`. -/
public theorem bwenRuqX64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenRashomonUqImg.Spec byteSem (bwenRuqDom workLen outLen)
      "bwen_ruq_check_bytes"
      (bwenRuqAbi workLen outLen) (bwenRuqPost outLen) :=
  bwenRuqReal.lift List.mem_cons_self (bwenRuq_callSpec workLen outLen hout)

/-- **Closed x86-64 Theorem 1 — Verified `RUQ1` (`EBIC_γ`, Boltzmann Simplex, Compound PIPs,
& Global Unseen-Rashomon Tail Mass over EVERY `[OrderedExpLogField R]`, `<= std3`).** -/
public theorem bwenRuqX64_certified_R (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    (hdom : bwenRuqDom workLen outLen ins = true)
    (hret : bwenRashomonUqImg.Returns byteSem "bwen_ruq_check_bytes"
      (bwenRuqAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs wb' : List UInt8) (pws cws ows : List (BitVec 64))
      (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
      obs.outs = #[outBs] ∧
      outBs = wb'.take outLen ∧
      bytes64 pws = ins[0] ∧
      decodeRuqPoolWords pws = some P ∧
      bytes64 cws = ins[1] ∧
      decodeRuqCertWords P cws = some C ∧
      ruqWorkBytesSize C.mDedup P.nComps ≤ wb'.length ∧
      bytes64 ows = wb'.take ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8) ∧
      ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8 ≤ outLen →
        bytes64 ows = outBs.take ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8)) ∧
      decodeRuqOutWords P C ows = some O ∧
      ∀ {R : Type u} [OrderedExpLogField R],
        ((∀ a : Fin P.nPool, ∃ m : Fin C.mDedup,
            csetOf P.nComps P.compId (P.supp a) = C.cset m ∧ C.rss m ≤ P.rss a) ∧
         (∀ m : Fin C.mDedup, ∃ a : Fin P.nPool,
            csetOf P.nComps P.compId (P.supp a) = C.cset m ∧ C.rss m = P.rss a) ∧
         (∀ m1 m2 : Fin C.mDedup, m1 ≠ m2 → C.cset m1 ≠ C.cset m2)) ∧
        (∀ m : Fin C.mDedup,
          ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma
            (C.rss C.bestIdx) (C.cset C.bestIdx).length ≤
          ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length +
            ArchimedeanField.ofRat C.tieTol) ∧
        (let w := boltzmannWeightsR (R := R) P C
         finSumR w = ArchimedeanField.ofRat 1 ∧
         ∀ m : Fin C.mDedup,
           0 ≤ w m ∧ ArchimedeanField.ofRat (O.wLo m) ≤ w m ∧
           w m ≤ ArchimedeanField.ofRat (O.wHi m) ∧ w m ≤ ArchimedeanField.ofRat 1) ∧
        (let pip := compoundPipR (R := R) P C
         (∀ c : Fin P.nComps,
           0 ≤ pip c ∧ ArchimedeanField.ofRat (O.pipLo c) ≤ pip c ∧
           pip c ≤ ArchimedeanField.ofRat (O.pipHi c) ∧ pip c ≤ ArchimedeanField.ofRat 1) ∧
         finSumR pip = finSumR (fun m : Fin C.mDedup =>
           boltzmannWeightsR P C m * ArchimedeanField.ofRat ((C.cset m).length : Rat))) ∧
        ((P.flags &&& 1#64) != 0#64 →
          ∀ {nU : Nat} (uRss : Fin nU → Rat) (uCard : Fin nU → Nat),
            (∀ u : Fin nU, P.kMinUnseen ≤ uCard u ∧ uCard u ≤ P.kCap) →
            (∀ u : Fin nU, P.unseenRssLo ≤ uRss u) →
            (∀ k : Nat, P.kMinUnseen ≤ k → k ≤ P.kCap →
              ((List.finRange nU).filter (fun u => uCard u == k)).length ≤
                Spec.Spectral.RashomonUq.natChoose P.nComps k) →
            let zPool : R := boltzmannZR (R := R) P C (0 : R)
            let zUnseen : R := finSumR fun u : Fin nU =>
              OrderedExpLogField.expR
                (-(ArchimedeanField.ofRat (1 / 2) *
                  ebicR P.nRaw P.nEff P.nComps P.gamma (uRss u) (uCard u)))
            0 ≤ zUnseen / (zPool + zUnseen) ∧
            zUnseen / (zPool + zUnseen) ≤ ArchimedeanField.ofRat O.tailHi ∧
            ArchimedeanField.ofRat (R := R) O.tailHi ≤ ArchimedeanField.ofRat 1) :=
  bwen_ruq_proc_certified_R.{u} workLen outLen hout hi
    ((bwenRuqReal.returns (P := bwenRuqProc workLen outLen hout) List.mem_cons_self hdom hret).2 _
      (bwenRuq_callSpec workLen outLen hout)) hrc

/-- **Closed x86-64 Theorem 2 — `L0C1` Top-`M` Pool Dominance → Global Unseen-Rashomon
Boltzmann Tail Mass (`<= std3`, Universal `[OrderedExpLogField R]`).** -/
public theorem bwenRuqX64_l0c1_tail_mass_R (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    (hdom : bwenRuqDom workLen outLen ins = true)
    (hret : bwenRashomonUqImg.Returns byteSem "bwen_ruq_check_bytes"
      (bwenRuqAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs wb' : List UInt8) (pws cws ows : List (BitVec 64))
      (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
      obs.outs = #[outBs] ∧
      outBs = wb'.take outLen ∧
      bytes64 pws = ins[0] ∧ decodeRuqPoolWords pws = some P ∧
      bytes64 cws = ins[1] ∧ decodeRuqCertWords P cws = some C ∧
      bytes64 ows = wb'.take ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8) ∧
      decodeRuqOutWords P C ows = some O ∧
      ∀ {R : Type u} [OrderedExpLogField R],
        (P.flags &&& 1#64) != 0#64 →
        ∀ {pLast tol : Rat}, P.unseenRssLo ≤ 2 * (pLast - tol) →
        ∀ {nU : Nat} (uObj : Fin nU → Rat) (uCard : Fin nU → Nat),
          (∀ u : Fin nU, P.kMinUnseen ≤ uCard u ∧ uCard u ≤ P.kCap) →
          (∀ u : Fin nU, pLast - uObj u ≤ tol) →
          (∀ k : Nat, P.kMinUnseen ≤ k → k ≤ P.kCap →
            ((List.finRange nU).filter (fun u => uCard u == k)).length ≤
              Spec.Spectral.RashomonUq.natChoose P.nComps k) →
          let zPool : R := boltzmannZR (R := R) P C (0 : R)
          let zUnseen : R := finSumR fun u : Fin nU =>
            OrderedExpLogField.expR
              (-(ArchimedeanField.ofRat (1 / 2) *
                ebicR P.nRaw P.nEff P.nComps P.gamma (2 * uObj u) (uCard u)))
          0 ≤ zUnseen / (zPool + zUnseen) ∧
          zUnseen / (zPool + zUnseen) ≤ ArchimedeanField.ofRat O.tailHi ∧
          ArchimedeanField.ofRat (R := R) O.tailHi ≤ ArchimedeanField.ofRat 1 :=
  bwen_ruq_proc_l0c1_tail_mass_R.{u} workLen outLen hout hi
    ((bwenRuqReal.returns (P := bwenRuqProc workLen outLen hout) List.mem_cons_self hdom hret).2 _
      (bwenRuq_callSpec workLen outLen hout)) hrc

/-- **Unfolded Machine-Level Omnisemantic `Wp` (`Eventually (byteStep1 bwenRashomonUqImg)`):**
For EVERY SysV-conforming initial x86-64 machine state `s` and EVERY execution trace of the linked
24-function x86-64 bytes `bwenRashomonUqImg` at `"bwen_ruq_check_bytes"`, execution halts cleanly
at `st.pc = ra`, restores callee-saved registers & `rsp`, returns `rax ∈ {0, 1}`, and whenever
`rax = 1`, standalone decoded `(P, C, O)` bound to raw bytes certify deduplication, `EBIC_γ`
optimality, Boltzmann simplex weights, marginal Compound PIPs (`∑ pip = E[K]`), and the global
unseen-Rashomon tail-mass bound over **EVERY `[OrderedExpLogField R]`** (`<= std3`)! -/
public theorem bwenRuqX64_wp_certified_R (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    (hdom : bwenRuqDom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenRashomonUqImg.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenRashomonUqImg.entry? "bwen_ruq_check_bytes" = some off)
    (hoff : off < bwenRashomonUqImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenRashomonUqImg baseAddr
      (bwenRuqAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenRashomonUqImg baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          ∃ (outBs wb' : List UInt8) (pws cws ows : List (BitVec 64))
            (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
            ArenaReadsOuts st.data.dmem scrBufs
              (bwenRuqAbi workLen outLen).outs #[outBs] ∧
            outBs = wb'.take outLen ∧
            bytes64 pws = ins[0] ∧
            decodeRuqPoolWords pws = some P ∧
            bytes64 cws = ins[1] ∧
            decodeRuqCertWords P cws = some C ∧
            ruqWorkBytesSize C.mDedup P.nComps ≤ wb'.length ∧
            bytes64 ows = wb'.take ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8) ∧
            ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8 ≤ outLen →
              bytes64 ows = outBs.take ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8)) ∧
            decodeRuqOutWords P C ows = some O ∧
            ∀ {R : Type u} [OrderedExpLogField R],
              ((∀ a : Fin P.nPool, ∃ m : Fin C.mDedup,
                  csetOf P.nComps P.compId (P.supp a) = C.cset m ∧ C.rss m ≤ P.rss a) ∧
               (∀ m : Fin C.mDedup, ∃ a : Fin P.nPool,
                  csetOf P.nComps P.compId (P.supp a) = C.cset m ∧ C.rss m = P.rss a) ∧
               (∀ m1 m2 : Fin C.mDedup, m1 ≠ m2 → C.cset m1 ≠ C.cset m2)) ∧
              (∀ m : Fin C.mDedup,
                ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma
                  (C.rss C.bestIdx) (C.cset C.bestIdx).length ≤
                ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length +
                  ArchimedeanField.ofRat C.tieTol) ∧
              (let w := boltzmannWeightsR (R := R) P C
               finSumR w = ArchimedeanField.ofRat 1 ∧
               ∀ m : Fin C.mDedup,
                 0 ≤ w m ∧ ArchimedeanField.ofRat (O.wLo m) ≤ w m ∧
                 w m ≤ ArchimedeanField.ofRat (O.wHi m) ∧ w m ≤ ArchimedeanField.ofRat 1) ∧
              (let pip := compoundPipR (R := R) P C
               (∀ c : Fin P.nComps,
                 0 ≤ pip c ∧ ArchimedeanField.ofRat (O.pipLo c) ≤ pip c ∧
                 pip c ≤ ArchimedeanField.ofRat (O.pipHi c) ∧ pip c ≤ ArchimedeanField.ofRat 1) ∧
               finSumR pip = finSumR (fun m : Fin C.mDedup =>
                 boltzmannWeightsR P C m * ArchimedeanField.ofRat ((C.cset m).length : Rat))) ∧
              ((P.flags &&& 1#64) != 0#64 →
                ∀ {nU : Nat} (uRss : Fin nU → Rat) (uCard : Fin nU → Nat),
                  (∀ u : Fin nU, P.kMinUnseen ≤ uCard u ∧ uCard u ≤ P.kCap) →
                  (∀ u : Fin nU, P.unseenRssLo ≤ uRss u) →
                  (∀ k : Nat, P.kMinUnseen ≤ k → k ≤ P.kCap →
                    ((List.finRange nU).filter (fun u => uCard u == k)).length ≤
                      Spec.Spectral.RashomonUq.natChoose P.nComps k) →
                  let zPool : R := boltzmannZR (R := R) P C (0 : R)
                  let zUnseen : R := finSumR fun u : Fin nU =>
                    OrderedExpLogField.expR
                      (-(ArchimedeanField.ofRat (1 / 2) *
                        ebicR P.nRaw P.nEff P.nComps P.gamma (uRss u) (uCard u)))
                  0 ≤ zUnseen / (zPool + zUnseen) ∧
                  zUnseen / (zPool + zUnseen) ≤ ArchimedeanField.ofRat O.tailHi ∧
                  ArchimedeanField.ofRat (R := R) O.tailHi ≤ ArchimedeanField.ofRat 1)))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hspec := bwenRuqX64_spec workLen outLen hout
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hq⟩, _⟩ =>
      ⟨hpc, hcal, hsp, hq.1, fun hrc => by
        obtain ⟨outBs, wb', pws, cws, ows, P, C, O, hO, houtEq, hpB, hdecP, hcB, hdecC, hfitW,
          hoB, hoOut, hdecO, hAll⟩ :=
          bwen_ruq_proc_certified_R.{u} workLen outLen hout hi hq hrc
        dsimp only at hO; rw [hO] at houts
        exact ⟨outBs, wb', pws, cws, ows, P, C, O, houts, houtEq, hpB, hdecP, hcB, hdecC, hfitW,
          hoB, hoOut, hdecO, hAll⟩⟩)
    hev

#assert_std3 bwenRuqReal
#assert_std3 bwenRuqX64_spec
#assert_std3 bwenRuqX64_certified_R
#assert_std3 bwenRuqX64_l0c1_tail_mass_R
#assert_std3 bwenRuqX64_wp_certified_R

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq
