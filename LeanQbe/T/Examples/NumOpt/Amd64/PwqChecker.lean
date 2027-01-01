/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Examples.NumOpt.Amd64.PwqCheckerImg
public import LeanQbe.T.Examples.NumOpt.Proc.PwqChecker
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenPwqL0CheckerUnit` (`36` fns, `1` export)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenPwqL0CheckerReal : Realization byteSem bwenPwqL0CheckerUnit`
  (`@[native_realization]`, auto-discovered by `LeanQbe.Attest.runExec`).
- `bwenPwqL0CheckerX64_spec`: closed host-free x86-64 `CodeImage.Spec` under `byteSem` for
  `"bwen_pwq_l0_check_bytes"`.
- `bwenPwqL0CheckerX64_rashomon_sound`: closed x86-64 Best-`M` Rashomon global optimality +
  per-support optimality + completeness (supporting asymmetric expectile, rail-clipped Tobit,
  and Huber-capped losses with `EXACT_K`, `COMP_DISTINCT`, `MIN_EFFECT`, and `PWQ_OBBT`).
- `bwenPwqL0CheckerX64_global_opt_sound`: closed x86-64 cardinality-capped/exact global optimality
  (`M = 1`, including `lam0 = 0` pure BSS and `PWQ_OBBT`).
- `bwenPwqL0CheckerX64_min_effect_rashomon_sound`: closed x86-64 min-effect non-degenerate
  Rashomon optimality (`|β_j| ≥ δ_min`, pairwise separation `‖β_a - β_b‖_∞ ≥ δ_min`).
- `bwenPwqL0CheckerX64_spec_rashomon_archimedean`: closed x86-64 `CodeImage.Spec byteSem` under
  `PwqCheckerArchPost` over **EVERY `[ArchimedeanField R]`** (ZERO `hlo`/`hhi`/`hcurv`).
- `bwenPwqL0CheckerX64_wp_rashomon_arch_post`: unfolded `Eventually (byteStep1 ...)` directly
  exposing full `PwqCheckerArchPost` (matching `Claims.l0c1_checker_wp_rashomon_archimedean`).
- `bwenPwqL0CheckerX64_wp_rashomon_archimedean`: unfolded `Eventually (byteStep1 ...)` Best-`M`
  Rashomon global optimality over **EVERY `[ArchimedeanField R]`** (`<= std3`).
- `bwenPwqL0CheckerX64_wp_global_opt_archimedean`: unfolded `Eventually (byteStep1 ...)` `M = 1`
  global optimality over **EVERY `[ArchimedeanField R]`** (`<= std3`).
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open Kraken.X64
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ArchimedeanLift
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem bwenPwqL0CheckerImg_ok :
    ImageOk bwenPwqL0CheckerImg ["bwen_pwq_l0_check_bytes"] :=
  ImageOk.of_checkValidNat bwenPwqL0CheckerImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenPwqL0CheckerUnit` (`36` fns,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenPwqL0CheckerReal :
    Realization byteSem bwenPwqL0CheckerUnit :=
  realizeLinked_inlinePlan bwenPwqL0CheckerUnit pwqInlPlan
    bwenPwqL0CheckerCert (by decide)
    bwenPwqL0CheckerImg ["bwen_pwq_l0_check_bytes"]
    bwenPwqL0CheckerImg_ok
    bwenPwqL0CheckerImg.hostOf bwenPwqL0CheckerImg.loaded
    bwenPwqL0Checker_abiClean bwenPwqL0Checker_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_pwq_l0_check_bytes`. -/
public theorem bwenPwqL0CheckerX64_spec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    bwenPwqL0CheckerImg.Spec byteSem (bwenPwqL0CheckerDom workLen outLen)
      "bwen_pwq_l0_check_bytes"
      (bwenPwqL0CheckerAbi workLen outLen) (bwenPwqL0CheckerPost outLen) :=
  bwenPwqL0CheckerReal.lift List.mem_cons_self
    (bwenPwqL0Checker_callSpec workLen outLen hout)

/-- **Closed x86-64 Theorem 1 — Verified `PWC1` Proof-Tree Best-`M` Rashomon Global Optimality &
Completeness (`<= std3`).** -/
public theorem bwenPwqL0CheckerX64_rashomon_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = pwq1PoolM (cws.getD 3 0#64))
    (houtFit : pwq1OutHdrBytes + 8 * poolM + 8 * (poolM * D.prob.p) ≤ outLen)
    (hdom : bwenPwqL0CheckerDom workLen outLen ins = true)
    (hret : bwenPwqL0CheckerImg.Returns byteSem "bwen_pwq_l0_check_bytes"
      (bwenPwqL0CheckerAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
      (poolLen maxD : Nat),
      let P := D.prob
      let ch := D.ch
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take pwq1OutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.length ≥ pwc1HdrWords ∧
      cws.getD 0 0#64 = pwc1Magic ∧ cws.getD 1 0#64 = pwq1Version ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 0xFFFFFFFF000000F0#64) = 0#64 ∧
      poolM = pwq1PoolM flagsBit ∧ 1 ≤ poolM ∧ poolM ≤ pwq1MaxM ∧
      maxD = pwq1MaxDepth flagsBit ∧ 1 ≤ maxD ∧ maxD ≤ P.p + 2 ∧ kBit.toNat ≤ P.p ∧
      (if pwq1HasMinEff flagsBit then f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit
       else dminBit = 0#64) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 4 0#64 = pwq1ErrOk ∧ 0 < (ows.getD 5 0#64).toNat ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if pwq1HasCompDist flagsBit then (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
      (∀ j : Fin P.p, f64IsFinite (cws.getD (pwc1HdrWords + j.val) 0#64) = true) ∧
      PwqPoolValid P ch lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
      (∀ β : RVec P.p, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit ∧
          pwqL0Obj P ch lam0 (pool.beta (poolM - 1)) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len →
        ∀ β : RVec P.p, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
          suppEq β (pool.beta a) →
          pool.pHi a - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit ∧
            pwqL0Obj P ch lam0 (pool.beta a) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) ∧
      (pwq1HasCompDist flagsBit = false → pwq1HasMinEff flagsBit = false →
        PwqTopMPoolValid P ch lam0 (pwq1CardMode flagsBit kBit.toNat) poolM pool) :=
  pwq_l0_checker_rashomon_sound workLen outLen hout hi hpBytes hdecP hcBytes hpoolM houtFit
    (bwenPwqL0CheckerReal.returns (P := bwenPwqL0CheckerProc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Closed x86-64 Theorem 2 — Verified `PWC1` Proof-Tree Global Optimality (`M = 1`,
`<= std3`).** -/
public theorem bwenPwqL0CheckerX64_global_opt_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : pwq1PoolM (cws.getD 3 0#64) = 1)
    (houtFit : pwq1OutHdrBytes + 8 + 8 * D.prob.p ≤ outLen)
    (hdom : bwenPwqL0CheckerDom workLen outLen ins = true)
    (hret : bwenPwqL0CheckerImg.Returns byteSem "bwen_pwq_l0_check_bytes"
      (bwenPwqL0CheckerAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64),
      let P := D.prob
      let ch := D.ch
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take pwq1OutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8)).take (8 * P.p) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      kBit.toNat ≤ P.p ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if pwq1HasCompDist flagsBit then (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs 1
      PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
      PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId (pool.beta 0) ∧
      pwqL0Obj P ch lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId γ →
        pool.pHi 0 - pwqL0Obj P ch lam0 γ ≤ f64ValRat tolBit ∧
        pwqL0Obj P ch lam0 (pool.beta 0) - pwqL0Obj P ch lam0 γ ≤ f64ValRat tolBit :=
  pwq_l0_checker_global_opt_sound workLen outLen hout hi hpBytes hdecP hcBytes hpoolM1 houtFit
    (bwenPwqL0CheckerReal.returns (P := bwenPwqL0CheckerProc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Closed x86-64 Theorem 3 — Verified `PWC1` Proof-Tree Min-Effect Non-Degenerate Rashomon
Optimality (`|β_j| ≥ δ_min`, `‖β_a - β_b‖_∞ ≥ δ_min`, `<= std3`).** -/
public theorem bwenPwqL0CheckerX64_min_effect_rashomon_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = pwq1PoolM (cws.getD 3 0#64))
    (hMinEff : pwq1HasMinEff (cws.getD 3 0#64) = true)
    (houtFit : pwq1OutHdrBytes + 8 * poolM + 8 * (poolM * D.prob.p) ≤ outLen)
    (hdom : bwenPwqL0CheckerDom workLen outLen ins = true)
    (hret : bwenPwqL0CheckerImg.Returns byteSem "bwen_pwq_l0_check_bytes"
      (bwenPwqL0CheckerAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64) (poolLen : Nat),
      let P := D.prob
      let ch := D.ch
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take pwq1OutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if pwq1HasCompDist flagsBit then (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      PwqPoolValid P ch lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
      (∀ a : Nat, a < pool.len → MinEffectFeas (f64ValRat dminBit) (pool.beta a)) ∧
      (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b →
        ∃ j : Fin P.p, f64ValRat dminBit ≤ (pool.beta a j - pool.beta b j).abs) ∧
      (∀ a : Nat, a < pool.len →
        (supportCount (pool.beta a) : Rat) * f64ValRat dminBit ≤ l1Norm (pool.beta a) ∧
        (supportCount (pool.beta a) : Rat) * ratSq (f64ValRat dminBit) ≤ normSq (pool.beta a)) ∧
      (∀ β : RVec P.p, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit ∧
          pwqL0Obj P ch lam0 (pool.beta (poolM - 1)) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len →
        ∀ β : RVec P.p, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
          suppEq β (pool.beta a) →
          pool.pHi a - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit ∧
            pwqL0Obj P ch lam0 (pool.beta a) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) ∧
      (pwq1HasCompDist flagsBit = false →
        PwqTopMMinEffectPoolValid P ch lam0 (pwq1CardMode flagsBit kBit.toNat)
          (f64ValRat dminBit) poolM pool) :=
  pwq_l0_checker_min_effect_rashomon_sound workLen outLen hout hi hpBytes hdecP hcBytes hpoolM
    hMinEff houtFit
    (bwenPwqL0CheckerReal.returns (P := bwenPwqL0CheckerProc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Closed x86-64 Universal `CodeImage.Spec byteSem` (`PwqCheckerArchPost`, `<= std3`):**
Lifts `bwenPwqL0CheckerImg` directly to universal `[ArchimedeanField R]` Best-`M` Rashomon
optimality over `PwqProbData` with ZERO `hlo`/`hhi`/`hcurv` restrictions. -/
public theorem bwenPwqL0CheckerX64_spec_rashomon_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenPwqL0CheckerImg.Spec byteSem (bwenPwqL0CheckerDom workLen outLen)
      "bwen_pwq_l0_check_bytes"
      (bwenPwqL0CheckerAbi workLen outLen) (PwqCheckerArchPost.{u} outLen) :=
  CodeImage.Spec.mono (fun _ _ _ hp => bwenPwqL0CheckerPost_to_arch.{u} hp)
    (bwenPwqL0CheckerX64_spec workLen outLen hout)

/-- **Unfolded Machine-Level Omnisemantic `Wp` (`Eventually (byteStep1 bwenPwqL0CheckerImg)`):**
Directly exposes the full `PwqCheckerArchPost.{u}` (all header/pool wire bindings, `PwqPoolValid`,
and universal `[ArchimedeanField R]` Best-`M` Rashomon optimality with ZERO `hlo`/`hhi`/`hcurv`,
matching `Claims.l0c1_checker_wp_rashomon_archimedean`, `<= std3`). -/
public theorem bwenPwqL0CheckerX64_wp_rashomon_arch_post (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenPwqL0CheckerDom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenPwqL0CheckerImg.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenPwqL0CheckerImg.entry? "bwen_pwq_l0_check_bytes" = some off)
    (hoff : off < bwenPwqL0CheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenPwqL0CheckerImg baseAddr
      (bwenPwqL0CheckerAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenPwqL0CheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs (bwenPwqL0CheckerAbi workLen outLen).outs outs ∧
          PwqCheckerArchPost.{u} outLen ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hspec := bwenPwqL0CheckerX64_spec_rashomon_archimedean.{u} workLen outLen hout
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hcal, hsp, houts, _⟩ => ⟨hpc, hcal, hsp, houts⟩) hev

/-- **Unfolded Machine-Level Omnisemantic `Wp` (`Eventually (byteStep1 bwenPwqL0CheckerImg)`):**
For EVERY SysV-conforming initial x86-64 machine state `s` and EVERY execution trace of the linked
36-function x86-64 bytes `bwenPwqL0CheckerImg` at `"bwen_pwq_l0_check_bytes"`, execution halts
cleanly at `st.pc = ra`, restores callee-saved registers & `rsp`, returns `rax ∈ {0, 1}`, and
whenever `rax = 1`, the output bytes certify Best-`M` Rashomon global optimality directly on
`PwqProbData` over **EVERY `[ArchimedeanField R]`** (arbitrary `Option Rat` boxes including
`[0, +∞)^p`, ZERO `hlo`/`hhi`/`hcurv` restrictions, `<= std3`)! -/
public theorem bwenPwqL0CheckerX64_wp_rashomon_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = pwq1PoolM (cws.getD 3 0#64))
    (houtFit : pwq1OutHdrBytes + 8 * poolM + 8 * (poolM * D.prob.p) ≤ outLen)
    (hdom : bwenPwqL0CheckerDom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenPwqL0CheckerImg.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenPwqL0CheckerImg.entry? "bwen_pwq_l0_check_bytes" = some off)
    (hoff : off < bwenPwqL0CheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenPwqL0CheckerImg baseAddr
      (bwenPwqL0CheckerAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenPwqL0CheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
            (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
            (poolLen : Nat),
            let P := D.prob
            let ch := D.ch
            ArenaReadsOuts st.data.dmem scrBufs
              (bwenPwqL0CheckerAbi workLen outLen).outs #[outBs] ∧
            bytes64 ows = outBs.take pwq1OutHdrBytes ∧
            bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take (8 * poolM) ∧
            bytes64 pBetaWs =
              (outBs.drop (pwq1OutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
            cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
            cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
            cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
            ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
            ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
            pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
            1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
            let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
            let compId : Fin P.p → Nat := fun j =>
              if pwq1HasCompDist flagsBit then
                (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat
              else 0
            let pool := decodePool P.p pHiWs pBetaWs poolLen
            PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
            ∀ {R : Type u} [ArchimedeanField R],
              (∀ a : Nat, a < pool.len →
                PwqFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
                  (fun j => ofRat (pool.beta a j)) ∧
                pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (pool.beta a j)) ≤
                  ofRat (pool.pHi a)) ∧
              (∀ β' : Fin P.p → R,
                PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
                (∀ a : Nat, a < pool.len →
                  ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
                pool.len = poolM ∧ 0 < poolM ∧
                  ofRat (R := R) (pool.pHi (poolM - 1)) - pwqL0ObjR P ch lam0 β' ≤
                    ofRat (f64ValRat tolBit) ∧
                  pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta (poolM - 1) j)) -
                    pwqL0ObjR P ch lam0 β' ≤ ofRat (f64ValRat tolBit)) ∧
              (∀ a : Nat, a < pool.len →
                ∀ β' : Fin P.p → R,
                  PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
                  suppEqR β' (fun j => ofRat (pool.beta a j)) →
                  ofRat (R := R) (pool.pHi a) - pwqL0ObjR P ch lam0 β' ≤
                    ofRat (f64ValRat tolBit) ∧
                  pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta a j)) -
                    pwqL0ObjR P ch lam0 β' ≤ ofRat (f64ValRat tolBit))))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hspec := bwenPwqL0CheckerX64_spec workLen outLen hout
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hq⟩, _⟩ =>
      ⟨hpc, hcal, hsp, hq.1, fun hrc => by
        obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          poolLen, hO, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
          howL, how0, how4, how6, how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hVal, hArch⟩ :=
          pwq_l0_checker_rashomon_archimedean_of_post.{u} outLen hi hpBytes hdecP hcBytes
            hpoolM houtFit hq hrc
        dsimp only at hO; rw [hO] at houts
        exact ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          poolLen, houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
          howL, how0, how4, how6, how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hVal, hArch⟩⟩)
    hev

/-- **Unfolded Machine-Level Omnisemantic `Wp` (`Eventually (byteStep1 bwenPwqL0CheckerImg)`):**
`M = 1` Global Optimality directly on `PwqProbData` over **EVERY `[ArchimedeanField R]`**
(arbitrary `Option Rat` boxes including `[0, +∞)^p`, ZERO `hlo`/`hhi`/`hcurv`, `<= std3`)! -/
public theorem bwenPwqL0CheckerX64_wp_global_opt_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : pwq1PoolM (cws.getD 3 0#64) = 1)
    (houtFit : pwq1OutHdrBytes + 8 + 8 * D.prob.p ≤ outLen)
    (hdom : bwenPwqL0CheckerDom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenPwqL0CheckerImg.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenPwqL0CheckerImg.entry? "bwen_pwq_l0_check_bytes" = some off)
    (hoff : off < bwenPwqL0CheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenPwqL0CheckerImg baseAddr
      (bwenPwqL0CheckerAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenPwqL0CheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
            (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64),
            let P := D.prob
            let ch := D.ch
            ArenaReadsOuts st.data.dmem scrBufs
              (bwenPwqL0CheckerAbi workLen outLen).outs #[outBs] ∧
            bytes64 ows = outBs.take pwq1OutHdrBytes ∧
            bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take 8 ∧
            bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8)).take (8 * P.p) ∧
            cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
            cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
            cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
            let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
            let compId : Fin P.p → Nat := fun j =>
              if pwq1HasCompDist flagsBit then
                (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat
              else 0
            let pool := decodePool P.p pHiWs pBetaWs 1
            PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
            ∀ {R : Type u} [ArchimedeanField R],
              PwqFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
                (fun j => ofRat (pool.beta 0 j)) ∧
              pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (pool.beta 0 j)) ≤
                ofRat (pool.pHi 0) ∧
              ∀ β' : Fin P.p → R,
                PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
                ofRat (R := R) (pool.pHi 0) - pwqL0ObjR P ch lam0 β' ≤
                  ofRat (f64ValRat tolBit) ∧
                pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta 0 j)) - pwqL0ObjR P ch lam0 β' ≤
                  ofRat (f64ValRat tolBit)))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hspec := bwenPwqL0CheckerX64_spec workLen outLen hout
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hq⟩, _⟩ =>
      ⟨hpc, hcal, hsp, hq.1, fun hrc => by
        obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          hO, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, hVal, hArch⟩ :=
          pwq_l0_checker_global_opt_archimedean_of_post.{u} outLen hi hpBytes hdecP hcBytes
            hpoolM1 houtFit hq hrc
        dsimp only at hO; rw [hO] at houts
        exact ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, hVal, hArch⟩⟩)
    hev

#assert_std3 bwenPwqL0CheckerImg_ok
#assert_std3 bwenPwqL0CheckerReal
#assert_std3 bwenPwqL0CheckerX64_spec
#assert_std3 bwenPwqL0CheckerX64_rashomon_sound
#assert_std3 bwenPwqL0CheckerX64_global_opt_sound
#assert_std3 bwenPwqL0CheckerX64_min_effect_rashomon_sound
#assert_std3 bwenPwqL0CheckerX64_spec_rashomon_archimedean
#assert_std3 bwenPwqL0CheckerX64_wp_rashomon_arch_post
#assert_std3 bwenPwqL0CheckerX64_wp_rashomon_archimedean
#assert_std3 bwenPwqL0CheckerX64_wp_global_opt_archimedean

end LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker
