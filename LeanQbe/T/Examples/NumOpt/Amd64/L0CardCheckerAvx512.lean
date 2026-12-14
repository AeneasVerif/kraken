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

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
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
(`39` fns, `abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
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
      (flagsBit &&& 0xFFFFFFFF000000F8#64) = 0#64 ∧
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
  l0_card_checker_avx512_rashomon_sound workLen outLen hout hi hpBytes hdecP hcBytes hpoolM houtFit
    (bwenL0CardCheckerAvx512Real.returns (P := bwenL0CardCheckerAvx512Proc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Closed EVEX-512 x86-64 Theorem 2 — Global Optimality (`M = 1`, `<= std3`).** -/
public theorem bwenL0CardCheckerAvx512X64_global_opt_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : l0c1PoolM (cws.getD 3 0#64) = 1)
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
    houtFit (bwenL0CardCheckerAvx512Real.returns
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
    hpoolM hMinEff houtFit (bwenL0CardCheckerAvx512Real.returns
      (P := bwenL0CardCheckerAvx512Proc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

#assert_std3 bwenL0CardCheckerAvx512Real
#assert_std3 bwenL0CardCheckerAvx512X64_spec
#assert_std3 bwenL0CardCheckerAvx512X64_rashomon_sound
#assert_std3 bwenL0CardCheckerAvx512X64_global_opt_sound
#assert_std3 bwenL0CardCheckerAvx512X64_min_effect_rashomon_sound

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
