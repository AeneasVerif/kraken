/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512Img
public import LeanQbe.T.Examples.NumOpt.Proc.L0CardCheckerAvx512
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free EVEX-512 x86-64 `byteSem` Realization of `bwenL0CardCheckerAvx512Unit`

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenL0CardCheckerAvx512Real : Realization byteSem bwenL0CardCheckerAvx512Unit`
  (`@[native_realization]`, auto-discovered by `LeanQbe.Attest.runExec`).
- `bwenL0CardCheckerAvx512X64_spec`: closed host-free EVEX-512 `CodeImage.Spec` under `byteSem`
  for `"bwen_l0_card_check_v8_bytes"`.
- `bwenL0CardCheckerAvx512X64_rashomon_sound`: closed EVEX-512 Best-`M` Rashomon global
  optimality + per-support optimality + completeness.
- `bwenL0CardCheckerAvx512X64_global_opt_sound`: closed EVEX-512 global optimality (`M = 1`).
- `bwenL0CardCheckerAvx512X64_min_effect_rashomon_sound`: closed EVEX-512 min-effect
  non-degenerate Rashomon optimality.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open Kraken.X64
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ArchimedeanLift
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ParBridge
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem bwenL0CardCheckerAvx512Img_ok :
    ImageOk bwenL0CardCheckerAvx512Img ["bwen_l0_card_check_v8_bytes"] :=
  ImageOk.of_checkValidNat bwenL0CardCheckerAvx512Img.valid

@[expose] public noncomputable def realizeL0c1Avx512InlinePinned (U : QbeUnit) (plan : InlPlan)
    {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64Avx512LegalTarget x64LabelClean
      (U.mod.inlinePlan plan) [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization (pinnedSem hostOf) U where
  image := img
  exports := exports
  lift hfn hspec :=
    x64Avx512_hostNativeSem_eq hostOf ▸
      (NativeMachine.realizeLinked_inlinePlan (M := x64Avx512Machine)
        (hLoaded := x64Avx512LoadedOk XedKrakenDecodeRel)
        U plan cert hmax img exports himg hostOf hhost).lift hfn hspec

/-- Closed host-free EVEX-512 x86-64 `byteSem` realization of `bwenL0CardCheckerAvx512Unit`
(`59` fns, `abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenL0CardCheckerAvx512Real :
    Realization byteSem bwenL0CardCheckerAvx512Unit :=
  realize_byteSem
    (realizeL0c1Avx512InlinePinned bwenL0CardCheckerAvx512Unit l0c1Avx512InlPlan
      bwenL0CardCheckerAvx512Cert (by decide)
      bwenL0CardCheckerAvx512Img ["bwen_l0_card_check_v8_bytes"]
      bwenL0CardCheckerAvx512Img_ok
      bwenL0CardCheckerAvx512Img.hostOf bwenL0CardCheckerAvx512Img.loaded)
    bwenL0CardCheckerAvx512Img_ok.size_lt bwenL0CardCheckerAvx512_noBareRelLabel

/-- Closed host-free EVEX-512 `CodeImage.Spec` (`byteSem`) for `bwen_l0_card_check_v8_bytes`. -/
public theorem bwenL0CardCheckerAvx512X64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0CardCheckerAvx512Img.Spec byteSem (bwenL0CardCheckerAvx512Dom workLen outLen)
      "bwen_l0_card_check_v8_bytes"
      (bwenL0CardCheckerAvx512Abi workLen outLen) (bwenL0CardCheckerAvx512Post outLen) :=
  bwenL0CardCheckerAvx512Real.lift List.mem_cons_self
    (bwenL0CardCheckerAvx512_callSpec workLen outLen hout)

/-- **Closed EVEX-512 x86-64 Theorem 1 — Best-`M` Rashomon Global Optimality (`<= std3`).** -/
public theorem bwenL0CardCheckerAvx512X64_rashomon_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true)
    (hret : bwenL0CardCheckerAvx512Img.Returns byteSem "bwen_l0_card_check_v8_bytes"
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
      (poolLen maxD : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.length ≥ l0c1HdrWords ∧
      cws.getD 0 0#64 = l0c1Magic ∧ cws.getD 1 0#64 = l0c1Version ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 0xFFFFFFFF000000B0#64) = 0#64 ∧
      poolM = l0c1PoolM flagsBit ∧ 1 ≤ poolM ∧ poolM ≤ l0c1MaxM ∧
      maxD = l0c1MaxDepth flagsBit ∧ 1 ≤ maxD ∧ maxD ≤ P.p + 2 ∧ kBit.toNat ≤ P.p ∧
      (if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit
       else dminBit = 0#64) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 4 0#64 = 0#64 ∧ 0 < (ows.getD 5 0#64).toNat ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
      (∀ j : Fin P.p, f64IsFinite (cws.getD (l0c1HdrWords + j.val) 0#64) = true) ∧
      L0C1PoolValid P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
      (∀ β : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta (poolM - 1)) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len →
        ∀ β : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
          suppEq β (pool.beta a) →
          pool.pHi a - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
            unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) :=
  l0_card_checker_avx512_rashomon_sound workLen outLen hout hi hpBytes hdecP hcBytes hpoolM
    hNoShard houtFit (bwenL0CardCheckerAvx512Real.returns
      (P := bwenL0CardCheckerAvx512Proc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Closed EVEX-512 x86-64 Theorem 2 — Global Optimality (`M = 1`, `<= std3`).** -/
public theorem bwenL0CardCheckerAvx512X64_global_opt_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : l0c1PoolM (cws.getD 3 0#64) = 1)
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true)
    (hret : bwenL0CardCheckerAvx512Img.Returns byteSem "bwen_l0_card_check_v8_bytes"
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      kBit.toNat ≤ P.p ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs 1
      L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
      L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId (pool.beta 0) ∧
      unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId γ →
        pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit :=
  l0_card_checker_avx512_global_opt_sound workLen outLen hout hi hpBytes hdecP hcBytes hpoolM1
    hNoShard houtFit (bwenL0CardCheckerAvx512Real.returns
      (P := bwenL0CardCheckerAvx512Proc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Closed EVEX-512 x86-64 Theorem 3 — Min-Effect Non-Degenerate Rashomon Optimality
(`<= std3`).** -/
public theorem bwenL0CardCheckerAvx512X64_min_effect_rashomon_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hMinEff : l0c1HasMinEff (cws.getD 3 0#64) = true)
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true)
    (hret : bwenL0CardCheckerAvx512Img.Returns byteSem "bwen_l0_card_check_v8_bytes"
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64) (poolLen : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      L0C1PoolValid P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
      (∀ a : Nat, a < pool.len → MinEffectFeas (f64ValRat dminBit) (pool.beta a)) ∧
      (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b →
        ∃ j : Fin P.p, f64ValRat dminBit ≤ (pool.beta a j - pool.beta b j).abs) ∧
      (∀ a : Nat, a < pool.len →
        (supportCount (pool.beta a) : Rat) * f64ValRat dminBit ≤ l1Norm (pool.beta a) ∧
        (supportCount (pool.beta a) : Rat) * ratSq (f64ValRat dminBit) ≤ normSq (pool.beta a)) ∧
      (∀ β : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta (poolM - 1)) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len →
        ∀ β : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
          suppEq β (pool.beta a) →
          pool.pHi a - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
            unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) :=
  l0_card_checker_avx512_min_effect_rashomon_sound workLen outLen hout hi hpBytes hdecP hcBytes
    hpoolM hMinEff hNoShard houtFit (bwenL0CardCheckerAvx512Real.returns
      (P := bwenL0CardCheckerAvx512Proc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Unfolded Machine-Level EVEX-512 Omnisemantic `Wp`
(`Eventually (byteStep1 bwenL0CardCheckerAvx512Img)`):**
For EVERY SysV-conforming initial x86-64 machine state `s` and EVERY execution trace of the linked
59-function EVEX-512 bytes `bwenL0CardCheckerAvx512Img` at `"bwen_l0_card_check_v8_bytes"`,
execution halts cleanly at `st.pc = ra`, restores callee-saved registers & `rsp`, returns
`rax ∈ {0, 1}`, and whenever `rax = 1`, the output bytes certify Best-`M` Rashomon global
optimality over **EVERY `[ArchimedeanField R]`** (`ℝ^p`, `<= std3`)! -/
public theorem bwenL0CardCheckerAvx512X64_wp_rashomon_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerAvx512Img.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenL0CardCheckerAvx512Img.entry? "bwen_l0_card_check_v8_bytes" = some off)
    (hoff : off < bwenL0CardCheckerAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerAvx512Img baseAddr
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
            (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
            (poolLen : Nat)
            (hVal : L0C1ValidProb P (fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64))
              flagsBit nCompsBit.toNat
              (fun j => if l0c1HasCompDist flagsBit then
                (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0)),
            ArenaReadsOuts st.data.dmem scrBufs
              (bwenL0CardCheckerAvx512Abi workLen outLen).outs #[outBs] ∧
            bytes64 ows = outBs.take bwenOutHdrBytes ∧
            bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
            bytes64 pBetaWs =
              (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
            cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
            cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
            cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
            1 ≤ poolLen ∧ poolLen ≤ poolM ∧
            ∀ {R : Type u} [ArchimedeanField R],
              let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
              let pool := decodePool P.p pHiWs pBetaWs poolLen
              let L := toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv
              (∀ a : Nat, a < pool.len →
                L0C1FeasR (R := R) hVal loVal hiVal hlo hhi hcurv kBit.toNat (f64ValRat dminBit)
                  (fun j => ArchimedeanField.ofRat (pool.beta a j)) ∧
                L.objR (R := R) (fun j => ArchimedeanField.ofRat (pool.beta a j)) ≤
                  ArchimedeanField.ofRat (R := R) (pool.pHi a)) ∧
              (∀ β' : Fin P.p → R,
                L0C1FeasR hVal loVal hiVal hlo hhi hcurv kBit.toNat (f64ValRat dminBit) β' →
                (∀ a : Nat, a < pool.len →
                  ¬ suppEqR β' (fun j => ArchimedeanField.ofRat (pool.beta a j))) →
                pool.len = poolM ∧ 0 < poolM ∧
                  ArchimedeanField.ofRat (R := R) (pool.pHi (poolM - 1)) - L.objR β' ≤
                    ArchimedeanField.ofRat (f64ValRat tolBit) ∧
                  L.objR (fun j => ArchimedeanField.ofRat (pool.beta (poolM - 1) j)) - L.objR β' ≤
                    ArchimedeanField.ofRat (f64ValRat tolBit)) ∧
              (∀ a : Nat, a < pool.len →
                ∀ β' : Fin P.p → R,
                  L0C1FeasR hVal loVal hiVal hlo hhi hcurv kBit.toNat (f64ValRat dminBit) β' →
                  suppEqR β' (fun j => ArchimedeanField.ofRat (pool.beta a j)) →
                  ArchimedeanField.ofRat (R := R) (pool.pHi a) - L.objR β' ≤
                    ArchimedeanField.ofRat (f64ValRat tolBit) ∧
                  L.objR (fun j => ArchimedeanField.ofRat (pool.beta a j)) - L.objR β' ≤
                    ArchimedeanField.ofRat (f64ValRat tolBit))))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hspec := bwenL0CardCheckerAvx512X64_spec workLen outLen hout
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hq⟩, _⟩ =>
      ⟨hpc, hcal, hsp, hq.1, fun hrc => by
        obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          poolLen, hVal, hO, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
          hpl1, hplM, hArch⟩ :=
          l0_card_checker_avx512_rashomon_archimedean_of_post.{u} outLen hi hpBytes hdecP hlo hhi
            hcurv hcBytes hpoolM hNoShard houtFit hq hrc
        dsimp only at hO; rw [hO] at houts
        exact ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          poolLen, hVal, houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
          hpl1, hplM, hArch⟩⟩)
    hev

/-- **Unfolded Machine-Level EVEX-512 Omnisemantic `Wp`
(`Eventually (byteStep1 bwenL0CardCheckerAvx512Img)`):**
`M = 1` Global Optimality over **EVERY `[ArchimedeanField R]`** (`ℝ^p`, `<= std3`)! -/
public theorem bwenL0CardCheckerAvx512X64_wp_global_opt_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : l0c1PoolM (cws.getD 3 0#64) = 1)
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerAvx512Img.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenL0CardCheckerAvx512Img.entry? "bwen_l0_card_check_v8_bytes" = some off)
    (hoff : off < bwenL0CardCheckerAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerAvx512Img baseAddr
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
            (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
            (hVal : L0C1ValidProb P (fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64))
              flagsBit nCompsBit.toNat
              (fun j => if l0c1HasCompDist flagsBit then
                (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0)),
            ArenaReadsOuts st.data.dmem scrBufs
              (bwenL0CardCheckerAvx512Abi workLen outLen).outs #[outBs] ∧
            bytes64 ows = outBs.take bwenOutHdrBytes ∧
            bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
            bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
            cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
            cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
            cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
            ∀ {R : Type u} [ArchimedeanField R],
              let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
              let pool := decodePool P.p pHiWs pBetaWs 1
              let L := toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv
              L0C1FeasR (R := R) hVal loVal hiVal hlo hhi hcurv kBit.toNat (f64ValRat dminBit)
                (fun j => ArchimedeanField.ofRat (pool.beta 0 j)) ∧
              L.objR (R := R) (fun j => ArchimedeanField.ofRat (pool.beta 0 j)) ≤
                ArchimedeanField.ofRat (R := R) (pool.pHi 0) ∧
              ∀ β' : Fin P.p → R,
                L0C1FeasR hVal loVal hiVal hlo hhi hcurv kBit.toNat (f64ValRat dminBit) β' →
                ArchimedeanField.ofRat (R := R) (pool.pHi 0) - L.objR β' ≤
                  ArchimedeanField.ofRat (f64ValRat tolBit) ∧
                L.objR (fun j => ArchimedeanField.ofRat (pool.beta 0 j)) - L.objR β' ≤
                  ArchimedeanField.ofRat (f64ValRat tolBit)))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hspec := bwenL0CardCheckerAvx512X64_spec workLen outLen hout
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hq⟩, _⟩ =>
      ⟨hpc, hcal, hsp, hq.1, fun hrc => by
        obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          hVal, hO, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, hArch⟩ :=
          l0_card_checker_avx512_global_opt_archimedean_of_post.{u} outLen hi hpBytes hdecP hlo hhi
            hcurv hcBytes hpoolM1 hNoShard houtFit hq hrc
        dsimp only at hO; rw [hO] at houts
        exact ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          hVal, houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, hArch⟩⟩)
    hev

/-- **Unbounded-Box Machine-Level EVEX-512 Omnisemantic `Wp`
(`Eventually (byteStep1 bwenL0CardCheckerAvx512Img)`):**
Arbitrary `Option Rat` bounds (incl. `[0, +∞)^p` where OBBT derives finite bounds dynamically) and
zero-curvature columns (ZERO `hlo`/`hhi`/`hcurv`) — Best-`M` Rashomon global optimality over
**EVERY `[ArchimedeanField R]`** (`ℝ^p`, `EXACT_K`, `COMP_DISTINCT`, `MIN_EFFECT`, `<= std3`)! -/
public theorem bwenL0CardCheckerAvx512X64_wp_rashomon_unbounded_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerAvx512Img.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenL0CardCheckerAvx512Img.entry? "bwen_l0_card_check_v8_bytes" = some off)
    (hoff : off < bwenL0CardCheckerAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerAvx512Img baseAddr
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
            (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
            (poolLen : Nat),
            ArenaReadsOuts st.data.dmem scrBufs
              (bwenL0CardCheckerAvx512Abi workLen outLen).outs #[outBs] ∧
            bytes64 ows = outBs.take bwenOutHdrBytes ∧
            bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
            bytes64 pBetaWs =
              (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
            cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
            cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
            cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
            ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
            ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
            pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
            1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
            let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
            let compId : Fin P.p → Nat := fun j =>
              if l0c1HasCompDist flagsBit then
                (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
              else 0
            L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
            ∀ {R : Type u} [ArchimedeanField R],
              let pool := decodePool P.p pHiWs pBetaWs poolLen
              (∀ a : Nat, a < pool.len →
                L0C1UnboundedFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
                  (fun j => ArchimedeanField.ofRat (pool.beta a j)) ∧
                P.l0ObjR lam0 (fun j => ArchimedeanField.ofRat (R := R) (pool.beta a j)) ≤
                  ArchimedeanField.ofRat (R := R) (pool.pHi a)) ∧
              (∀ β' : Fin P.p → R,
                L0C1UnboundedFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
                (∀ a : Nat, a < pool.len →
                  ¬ suppEqR β' (fun j => ArchimedeanField.ofRat (pool.beta a j))) →
                pool.len = poolM ∧ 0 < poolM ∧
                  ArchimedeanField.ofRat (R := R) (pool.pHi (poolM - 1)) - P.l0ObjR lam0 β' ≤
                    ArchimedeanField.ofRat (f64ValRat tolBit) ∧
                  P.l0ObjR lam0 (fun j => ArchimedeanField.ofRat (pool.beta (poolM - 1) j)) -
                    P.l0ObjR lam0 β' ≤ ArchimedeanField.ofRat (f64ValRat tolBit)) ∧
              (∀ a : Nat, a < pool.len →
                ∀ β' : Fin P.p → R,
                  L0C1UnboundedFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
                  suppEqR β' (fun j => ArchimedeanField.ofRat (pool.beta a j)) →
                  ArchimedeanField.ofRat (R := R) (pool.pHi a) - P.l0ObjR lam0 β' ≤
                    ArchimedeanField.ofRat (f64ValRat tolBit) ∧
                  P.l0ObjR lam0 (fun j => ArchimedeanField.ofRat (pool.beta a j)) -
                    P.l0ObjR lam0 β' ≤ ArchimedeanField.ofRat (f64ValRat tolBit))))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hspec := bwenL0CardCheckerAvx512X64_spec workLen outLen hout
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hq⟩, _⟩ =>
      ⟨hpc, hcal, hsp, hq.1, fun hrc => by
        obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          poolLen, hO, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
          howL, how0, how4, how6, how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hVal, hArch⟩ :=
          l0_card_checker_avx512_rashomon_unbounded_archimedean_of_post.{u} outLen hi hpBytes hdecP
            hcBytes hpoolM hNoShard houtFit hq hrc
        dsimp only at hO; rw [hO] at houts
        exact ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          poolLen, houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
          howL, how0, how4, how6, how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hVal, hArch⟩⟩)
    hev

/-- **Unbounded-Box Machine-Level EVEX-512 Omnisemantic `Wp`
(`Eventually (byteStep1 bwenL0CardCheckerAvx512Img)`):**
Arbitrary `Option Rat` bounds (ZERO `hlo`/`hhi`/`hcurv`) — `M = 1` Global Optimality over
**EVERY `[ArchimedeanField R]`** (`ℝ^p`, `<= std3`)! -/
public theorem bwenL0CardCheckerAvx512X64_wp_global_opt_unbounded_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : l0c1PoolM (cws.getD 3 0#64) = 1)
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerAvx512Img.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenL0CardCheckerAvx512Img.entry? "bwen_l0_card_check_v8_bytes" = some off)
    (hoff : off < bwenL0CardCheckerAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerAvx512Img baseAddr
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
            (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64),
            ArenaReadsOuts st.data.dmem scrBufs
              (bwenL0CardCheckerAvx512Abi workLen outLen).outs #[outBs] ∧
            bytes64 ows = outBs.take bwenOutHdrBytes ∧
            bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
            bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
            cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
            cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
            cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
            let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
            let compId : Fin P.p → Nat := fun j =>
              if l0c1HasCompDist flagsBit then
                (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
              else 0
            L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
            ∀ {R : Type u} [ArchimedeanField R],
              let pool := decodePool P.p pHiWs pBetaWs 1
              L0C1UnboundedFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
                (fun j => ArchimedeanField.ofRat (pool.beta 0 j)) ∧
              P.l0ObjR lam0 (fun j => ArchimedeanField.ofRat (R := R) (pool.beta 0 j)) ≤
                ArchimedeanField.ofRat (R := R) (pool.pHi 0) ∧
              ∀ β' : Fin P.p → R,
                L0C1UnboundedFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
                ArchimedeanField.ofRat (R := R) (pool.pHi 0) - P.l0ObjR lam0 β' ≤
                  ArchimedeanField.ofRat (f64ValRat tolBit) ∧
                P.l0ObjR lam0 (fun j => ArchimedeanField.ofRat (pool.beta 0 j)) -
                  P.l0ObjR lam0 β' ≤ ArchimedeanField.ofRat (f64ValRat tolBit)))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hspec := bwenL0CardCheckerAvx512X64_spec workLen outLen hout
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hq⟩, _⟩ =>
      ⟨hpc, hcal, hsp, hq.1, fun hrc => by
        obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          hO, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, hVal, hArch⟩ :=
          l0_card_checker_avx512_global_opt_unbounded_archimedean_of_post.{u} outLen hi hpBytes
            hdecP hcBytes hpoolM1 hNoShard houtFit hq hrc
        dsimp only at hO; rw [hO] at houts
        exact ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, hVal, hArch⟩⟩)
    hev

/-- **Closed EVEX-512 x86-64 Parallel Frontier-Forest Soundness (`Returns`, `ℚ^p` and EVERY
`[ArchimedeanField R]`, ZERO Concurrency Axioms, `<= std3`):** -/
public theorem bwenL0CardCheckerAvx512X64_frontier_forest_sound
    {rootWorkLen rootOutLen : Nat} (hRootOut : rootOutLen ≤ rootWorkLen := by omega)
    {rootIns : Array (List UInt8)} {rootObs : NativeObs} (hiR : 1 < rootIns.size)
    {pws rootCws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = rootIns[0]) (hdecP : decodeProbWords pws = some P)
    (hRootB : bytes64 rootCws = rootIns[1])
    (hpoolM : poolM = l0c1PoolM (rootCws.getD 3 0#64))
    (hRootNoInit : l0c1HasShardInit (rootCws.getD 3 0#64) = false)
    (hRootDef : l0c1HasShardDefer (rootCws.getD 3 0#64) = true)
    (hRootFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ rootOutLen)
    (hRootDom : bwenL0CardCheckerAvx512Dom rootWorkLen rootOutLen rootIns = true)
    (hRootRet : bwenL0CardCheckerAvx512Img.Returns byteSem "bwen_l0_card_check_v8_bytes"
      (bwenL0CardCheckerAvx512Abi rootWorkLen rootOutLen) rootIns rootObs)
    (hRootRc : rootObs.rc = 1#64)
    {S : Nat} (hSLen : S = (l0c1DeferredNodes P.n P.p rootCws).length)
    (wWorkLen wOutLen : Fin S → Nat) (hwOut : ∀ s, wOutLen s ≤ wWorkLen s)
    (wIns : Fin S → Array (List UInt8)) (wObs : Fin S → NativeObs)
    (shardCws : Fin S → List (BitVec 64))
    (hiW : ∀ s, 1 < (wIns s).size)
    (hSameProb : ∀ s, (wIns s)[0]'(by have := hiW s; omega) = rootIns[0])
    (hShB : ∀ s, bytes64 (shardCws s) = (wIns s)[1]'(hiW s))
    (hShInit : ∀ s, l0c1HasShardInit ((shardCws s).getD 3 0#64) = true)
    (hShNoDef : ∀ s, l0c1HasShardDefer ((shardCws s).getD 3 0#64) = false)
    (hShNode : ∀ s : Fin S, l0c1InitNode P.p ((shardCws s).getD 3 0#64) (shardCws s) =
      (l0c1DeferredNodes P.n P.p rootCws)[s.val]'(by omega))
    (hShFit : ∀ s, bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ wOutLen s)
    (hShDom : ∀ s, bwenL0CardCheckerAvx512Dom (wWorkLen s) (wOutLen s) (wIns s) = true)
    (hShRet : ∀ s, bwenL0CardCheckerAvx512Img.Returns byteSem "bwen_l0_card_check_v8_bytes"
      (bwenL0CardCheckerAvx512Abi (wWorkLen s) (wOutLen s)) (wIns s) (wObs s))
    (hShRc : ∀ s, (wObs s).rc = 1#64)
    (hShMatch : ∀ s rootOutBs wOutBs, rootObs.outs = #[rootOutBs] → (wObs s).outs = #[wOutBs] →
      L0C1ShardMatchesRoot P.p poolM rootCws (shardCws s) rootOutBs wOutBs) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      rootObs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let tolBit := rootCws.getD 2 0#64
      let flagsBit := rootCws.getD 3 0#64
      let kBit := rootCws.getD 4 0#64
      let dminBit := rootCws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      ParTopMRashomonOpt P cfg poolM pool (f64ValRat tolBit) ∧
      (∀ {R : Type u} [ArchimedeanField R],
        ParTopMRashomonOptR (R := R) P cfg poolM pool (f64ValRat tolBit)) :=
  l0_card_checker_avx512_frontier_forest_sound.{u} hiR hpBytes hdecP hRootB hpoolM hRootNoInit
    hRootDef hRootFit (bwenL0CardCheckerAvx512Real.returns
      (P := bwenL0CardCheckerAvx512Proc rootWorkLen rootOutLen hRootOut)
      List.mem_cons_self hRootDom hRootRet) hRootRc hSLen wWorkLen wOutLen hwOut wIns wObs shardCws
    hiW hSameProb hShB hShInit hShNoDef hShNode hShFit
    (fun s => bwenL0CardCheckerAvx512Real.returns
      (P := bwenL0CardCheckerAvx512Proc (wWorkLen s) (wOutLen s) (hwOut s))
      List.mem_cons_self (hShDom s) (hShRet s)) hShRc hShMatch

/-- **Closed EVEX-512 x86-64 Recursive Straggler Re-Split DAG Soundness (`Returns`, `ℚ^p` and
EVERY `[ArchimedeanField R]`, ZERO Concurrency Axioms, `<= std3`):** -/
public theorem bwenL0CardCheckerAvx512X64_resplit_dag_sound
    {rootWorkLen rootOutLen N : Nat} (hRootOut : rootOutLen ≤ rootWorkLen := by omega)
    {rootIns : Array (List UInt8)} {rootObs : NativeObs} (hiR : 1 < rootIns.size)
    {pws rootCws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = rootIns[0]) (hdecP : decodeProbWords pws = some P)
    (hRootB : bytes64 rootCws = rootIns[1])
    (hpoolM : poolM = l0c1PoolM (rootCws.getD 3 0#64))
    (hRootNoInit : l0c1HasShardInit (rootCws.getD 3 0#64) = false)
    (hRootDef : l0c1HasShardDefer (rootCws.getD 3 0#64) = true)
    (hRootFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ rootOutLen)
    (hRootDom : bwenL0CardCheckerAvx512Dom rootWorkLen rootOutLen rootIns = true)
    (hRootRet : bwenL0CardCheckerAvx512Img.Returns byteSem "bwen_l0_card_check_v8_bytes"
      (bwenL0CardCheckerAvx512Abi rootWorkLen rootOutLen) rootIns rootObs)
    (hRootRc : rootObs.rc = 1#64)
    (wWorkLen wOutLen : Fin N → Nat) (hwOut : ∀ i, wOutLen i ≤ wWorkLen i)
    (wIns : Fin N → Array (List UInt8)) (wObs : Fin N → NativeObs)
    (shardCws : Fin N → List (BitVec 64)) (rank : Fin N → Nat)
    (hiW : ∀ i, 1 < (wIns i).size)
    (hSameProb : ∀ i, (wIns i)[0]'(by have := hiW i; omega) = rootIns[0])
    (hShB : ∀ i, bytes64 (shardCws i) = (wIns i)[1]'(hiW i))
    (hShInit : ∀ i, l0c1HasShardInit ((shardCws i).getD 3 0#64) = true)
    (hShFit : ∀ i, bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ wOutLen i)
    (hShDom : ∀ i, bwenL0CardCheckerAvx512Dom (wWorkLen i) (wOutLen i) (wIns i) = true)
    (hShRet : ∀ i, bwenL0CardCheckerAvx512Img.Returns byteSem "bwen_l0_card_check_v8_bytes"
      (bwenL0CardCheckerAvx512Abi (wWorkLen i) (wOutLen i)) (wIns i) (wObs i))
    (hShRc : ∀ i, (wObs i).rc = 1#64)
    (hShMatch : ∀ i rootOutBs wOutBs, rootObs.outs = #[rootOutBs] → (wObs i).outs = #[wOutBs] →
      L0C1ShardMatchesRoot P.p poolM rootCws (shardCws i) rootOutBs wOutBs)
    (hRootCov : ∀ nd ∈ l0c1DeferredNodes P.n P.p rootCws,
      ∃ i : Fin N, l0c1InitNode P.p ((shardCws i).getD 3 0#64) (shardCws i) = nd)
    (hDagEdges : ∀ i : Fin N, l0c1HasShardDefer ((shardCws i).getD 3 0#64) = true →
      ∀ nd ∈ l0c1DeferredNodes P.n P.p (shardCws i),
        ∃ j : Fin N, rank j < rank i ∧
          l0c1InitNode P.p ((shardCws j).getD 3 0#64) (shardCws j) = nd) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      rootObs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let tolBit := rootCws.getD 2 0#64
      let flagsBit := rootCws.getD 3 0#64
      let kBit := rootCws.getD 4 0#64
      let dminBit := rootCws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      ParTopMRashomonOpt P cfg poolM pool (f64ValRat tolBit) ∧
      (∀ {R : Type u} [ArchimedeanField R],
        ParTopMRashomonOptR (R := R) P cfg poolM pool (f64ValRat tolBit)) :=
  l0_card_checker_avx512_resplit_dag_sound.{u} hiR hpBytes hdecP hRootB hpoolM hRootNoInit
    hRootDef hRootFit (bwenL0CardCheckerAvx512Real.returns
      (P := bwenL0CardCheckerAvx512Proc rootWorkLen rootOutLen hRootOut)
      List.mem_cons_self hRootDom hRootRet) hRootRc wWorkLen wOutLen hwOut wIns wObs shardCws rank
    hiW hSameProb hShB hShInit hShFit
    (fun i => bwenL0CardCheckerAvx512Real.returns
      (P := bwenL0CardCheckerAvx512Proc (wWorkLen i) (wOutLen i) (hwOut i))
      List.mem_cons_self (hShDom i) (hShRet i)) hShRc hShMatch hRootCov hDagEdges

/-- **Closed EVEX-512 x86-64 Unfolded Machine-Level Omnisemantic Parallel Frontier-Forest `Wp`
(`Eventually (byteStep1 bwenL0CardCheckerAvx512Img)` + `ByteSteps` → `Spec.L0ParallelBnb`, ZERO
Concurrency Axioms, ZERO `hRun`, `<= std3`):** -/
public theorem bwenL0CardCheckerAvx512X64_frontier_forest_wp_archimedean
    {rootWorkLen rootOutLen : Nat} (hRootOut : rootOutLen ≤ rootWorkLen := by omega)
    (rootCall : ParShardCall x64Machine)
    (hRootImg : rootCall.img = bwenL0CardCheckerAvx512Img)
    (hRootEnt : rootCall.entry = "bwen_l0_card_check_v8_bytes")
    (hRootAbi : rootCall.abi = bwenL0CardCheckerAvx512Abi rootWorkLen rootOutLen)
    (hRootDom : bwenL0CardCheckerAvx512Dom rootWorkLen rootOutLen rootCall.ins = true)
    (hiR : 1 < rootCall.ins.size)
    {pws rootCws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = rootCall.ins[0]) (hdecP : decodeProbWords pws = some P)
    (hRootB : bytes64 rootCws = rootCall.ins[1])
    (hpoolM : poolM = l0c1PoolM (rootCws.getD 3 0#64))
    (hRootNoInit : l0c1HasShardInit (rootCws.getD 3 0#64) = false)
    (hRootDef : l0c1HasShardDefer (rootCws.getD 3 0#64) = true)
    (hRootFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ rootOutLen)
    {S : Nat} (hSLen : S = (l0c1DeferredNodes P.n P.p rootCws).length)
    (wWorkLen wOutLen : Fin S → Nat) (hwOut : ∀ s, wOutLen s ≤ wWorkLen s)
    (workerCall : Fin S → ParShardCall x64Machine)
    (hWImg : ∀ s, (workerCall s).img = bwenL0CardCheckerAvx512Img)
    (hWEnt : ∀ s, (workerCall s).entry = "bwen_l0_card_check_v8_bytes")
    (hWAbi : ∀ s, (workerCall s).abi = bwenL0CardCheckerAvx512Abi (wWorkLen s) (wOutLen s))
    (hWDom : ∀ s, bwenL0CardCheckerAvx512Dom (wWorkLen s) (wOutLen s) (workerCall s).ins = true)
    (shardCws : Fin S → List (BitVec 64))
    (hiW : ∀ s, 1 < (workerCall s).ins.size)
    (hSameProb : ∀ s, (workerCall s).ins[0]'(by have := hiW s; omega) = rootCall.ins[0])
    (hShB : ∀ s, bytes64 (shardCws s) = (workerCall s).ins[1]'(hiW s))
    (hShInit : ∀ s, l0c1HasShardInit ((shardCws s).getD 3 0#64) = true)
    (hShNoDef : ∀ s, l0c1HasShardDefer ((shardCws s).getD 3 0#64) = false)
    (hShNode : ∀ s : Fin S, l0c1InitNode P.p ((shardCws s).getD 3 0#64) (shardCws s) =
      (l0c1DeferredNodes P.n P.p rootCws)[s.val]'(by omega))
    (hShFit : ∀ s, bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ wOutLen s) :
    Eventually (byteStep1 bwenL0CardCheckerAvx512Img rootCall.baseAddr)
      (fun st =>
        st.pc = rootCall.ra ∧
        x64Machine.abi.calleeSavedOk rootCall.s st.data ∧
        x64Machine.abi.spRestored rootCall.s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64))
      rootCall.initState ∧
    (∀ s : Fin S,
      Eventually (byteStep1 bwenL0CardCheckerAvx512Img (workerCall s).baseAddr)
        (fun st =>
          st.pc = (workerCall s).ra ∧
          x64Machine.abi.calleeSavedOk (workerCall s).s st.data ∧
          x64Machine.abi.spRestored (workerCall s).s st.data ∧
          (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64))
        (workerCall s).initState) ∧
    ∃ (rootSt' : MachineState) (rootOuts : NativeOutputs)
      (wSt' : Fin S → MachineState) (wOuts : Fin S → NativeOutputs),
      ByteSteps bwenL0CardCheckerAvx512Img rootCall.baseAddr rootCall.initState rootSt' ∧
      rootSt'.pc = rootCall.ra ∧
      x64Machine.abi.calleeSavedOk rootCall.s rootSt'.data ∧
      x64Machine.abi.spRestored rootCall.s rootSt'.data ∧
      ArenaReadsOuts rootSt'.data.dmem rootCall.scrBufs
        (bwenL0CardCheckerAvx512Abi rootWorkLen rootOutLen).outs rootOuts ∧
      (∀ s : Fin S,
        ByteSteps bwenL0CardCheckerAvx512Img (workerCall s).baseAddr
          (workerCall s).initState (wSt' s) ∧
        (wSt' s).pc = (workerCall s).ra ∧
        x64Machine.abi.calleeSavedOk (workerCall s).s (wSt' s).data ∧
        x64Machine.abi.spRestored (workerCall s).s (wSt' s).data ∧
        ArenaReadsOuts (wSt' s).data.dmem (workerCall s).scrBufs
          (bwenL0CardCheckerAvx512Abi (wWorkLen s) (wOutLen s)).outs (wOuts s)) ∧
      (rootSt'.data.regs.get64 .rax = 1#64 →
        (∀ s : Fin S, (wSt' s).data.regs.get64 .rax = 1#64) →
        (∀ s rootOutBs wOutBs, rootOuts = #[rootOutBs] → wOuts s = #[wOutBs] →
          L0C1ShardMatchesRoot P.p poolM rootCws (shardCws s) rootOutBs wOutBs) →
        ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
          rootOuts = #[outBs] ∧
          bytes64 ows = outBs.take bwenOutHdrBytes ∧
          bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
          bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
          ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
          ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
          pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
          1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
          let tolBit := rootCws.getD 2 0#64
          let flagsBit := rootCws.getD 3 0#64
          let kBit := rootCws.getD 4 0#64
          let dminBit := rootCws.getD 5 0#64
          let lam0 : RVec P.p := fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64)
          let compId : Fin P.p → Nat := fun j =>
            if l0c1HasCompDist flagsBit then (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
            else 0
          let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
          let pool := decodePool P.p pHiWs pBetaWs poolLen
          ParTopMRashomonOpt P cfg poolM pool (f64ValRat tolBit) ∧
          (∀ {R : Type u} [ArchimedeanField R],
            ParTopMRashomonOptR (R := R) P cfg poolM pool (f64ValRat tolBit))) := by
  have callEv : ∀ (wL oL : Nat) (ho : oL ≤ wL) (c : ParShardCall x64Machine),
      c.img = bwenL0CardCheckerAvx512Img → c.entry = "bwen_l0_card_check_v8_bytes" →
      c.abi = bwenL0CardCheckerAvx512Abi wL oL → bwenL0CardCheckerAvx512Dom wL oL c.ins = true →
      Eventually (byteStep1 bwenL0CardCheckerAvx512Img c.baseAddr)
        (fun st =>
          st.pc = c.ra ∧
          x64Machine.abi.calleeSavedOk c.s st.data ∧
          x64Machine.abi.spRestored c.s st.data ∧
          ∃ outs : NativeOutputs,
            ArenaReadsOuts st.data.dmem c.scrBufs (bwenL0CardCheckerAvx512Abi wL oL).outs outs ∧
            bwenL0CardCheckerAvx512Post oL c.ins ⟨st.data.regs.get64 .rax, outs⟩)
        c.initState := by
    intro wL oL ho c hImg hEnt hAbi hDom
    rcases (bwenL0CardCheckerAvx512X64_spec wL oL ho).2.2 with ⟨_, bound, hle, hM, _, hcall⟩
    have hconf : X64ConformingCall bwenL0CardCheckerAvx512Img c.baseAddr
        (bwenL0CardCheckerAvx512Abi wL oL) c.ins c.inBufs c.scrBufs c.s c.ra maxNativeStack
        c.Rframe := by
      have hc := c.hconf; rwa [hImg, hAbi] at hc
    obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
    have hev := hcall c.baseAddr (hImg ▸ c.hfit) c.off (hImg ▸ hEnt ▸ c.hent) (hImg ▸ c.hoff)
      c.ins hDom c.inBufs c.scrBufs c.s c.ra R' hconfB
    exact eventually_weaken _ _ _ _ (fun _ ⟨hpc, hcal, hsp, hro, _⟩ => ⟨hpc, hcal, hsp, hro⟩) hev
  have hRootEv :=
    callEv rootWorkLen rootOutLen hRootOut rootCall hRootImg hRootEnt hRootAbi hRootDom
  have hWEv := fun s => callEv (wWorkLen s) (wOutLen s) (hwOut s) (workerCall s)
    (hWImg s) (hWEnt s) (hWAbi s) (hWDom s)
  obtain ⟨rootSt', hRootSteps, hRpc, hRcal, hRsp, rootOuts, hRro, hRpost⟩ :=
    byte_eventually_exists_steps hRootEv
  have hwEx := fun s => byte_eventually_exists_steps (hWEv s)
  let wSt' : Fin S → MachineState := fun s => (hwEx s).choose
  let wOuts : Fin S → NativeOutputs := fun s => (hwEx s).choose_spec.2.2.2.2.choose
  have hwP := fun s => (hwEx s).choose_spec
  have hwO := fun s => (hwEx s).choose_spec.2.2.2.2.choose_spec
  refine ⟨eventually_weaken _ _ _ _
      (fun _ ⟨hpc, hcal, hsp, _, _, hp⟩ => ⟨hpc, hcal, hsp, hp.1⟩) hRootEv,
    fun s => eventually_weaken _ _ _ _
      (fun _ ⟨hpc, hcal, hsp, _, _, hp⟩ => ⟨hpc, hcal, hsp, hp.1⟩) (hWEv s),
    rootSt', rootOuts, wSt', wOuts, hRootSteps, hRpc, hRcal, hRsp, hRro,
    fun s => ⟨(hwP s).1, (hwP s).2.1, (hwP s).2.2.1, (hwP s).2.2.2.1, (hwO s).1⟩,
    fun hRrc hWrc hMatch =>
      l0_card_checker_avx512_frontier_forest_of_posts.{u} (rootObs := ⟨rootSt'.data.regs.get64 .rax,
          rootOuts⟩)
        hiR hpBytes hdecP hRootB hpoolM hRootNoInit hRootDef hRootFit hRpost hRrc hSLen wOutLen
        (fun s => (workerCall s).ins) (fun s => ⟨(wSt' s).data.regs.get64 .rax, wOuts s⟩)
        shardCws hiW hSameProb hShB hShInit hShNoDef hShNode hShFit
        (fun s => (hwO s).2) hWrc hMatch⟩

#assert_std3 bwenL0CardCheckerAvx512Img_ok
#assert_std3 bwenL0CardCheckerAvx512Real
#assert_std3 bwenL0CardCheckerAvx512X64_spec
#assert_std3 bwenL0CardCheckerAvx512X64_rashomon_sound
#assert_std3 bwenL0CardCheckerAvx512X64_global_opt_sound
#assert_std3 bwenL0CardCheckerAvx512X64_min_effect_rashomon_sound
#assert_std3 bwenL0CardCheckerAvx512X64_wp_rashomon_archimedean
#assert_std3 bwenL0CardCheckerAvx512X64_wp_global_opt_archimedean
#assert_std3 bwenL0CardCheckerAvx512X64_wp_rashomon_unbounded_archimedean
#assert_std3 bwenL0CardCheckerAvx512X64_wp_global_opt_unbounded_archimedean
#assert_std3 bwenL0CardCheckerAvx512X64_frontier_forest_sound
#assert_std3 bwenL0CardCheckerAvx512X64_resplit_dag_sound
#assert_std3 bwenL0CardCheckerAvx512X64_frontier_forest_wp_archimedean

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
