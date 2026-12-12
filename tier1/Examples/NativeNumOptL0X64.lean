/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tier1.Host.NumOptL0X64
public import LeanQbe.T.Examples.NumOpt.L0Proc
public import LeanQbe.T.Examples.GrindCheckers.Common.Wire64
public import LeanQbeAttest
public import Tier1.PostKit
public import Bench.NumOpt.Cases
public meta import Lean
public meta import LeanQbeAttest
public meta import Tier1.Host.NumOptL0X64
public meta import LeanQbe.T.Examples.NumOpt.L0Proc
public meta import Tier1.PostKit
public meta import Bench.NumOpt.Cases

/-!
# Native x86-64 W^X JIT Direct Verified `ℓ₀` BnB Showcase (`Examples.NativeNumOptL0X64`)

Executes `bwenL0VerifiedSolverImg` (`53` fns, closed host-free x86-64 `byteSem` `CodeImage`)
natively on x86-64 via W^X `mmap` (`LeanQbe.Attest.runExec`) on non-trivial exact
`ℓ₀`-`ℓ₁`-`ℓ₂`-Box regression instances, verifying `rc = 1` at elaboration time and proving
concrete global exact `ℓ₀`-optimality theorems (`<= std3 + 1 _native_obs`):
- `l0_bnb_demo_global_opt`: correlated `16×10` exact `ℓ₀`-`ℓ₁`-`ℓ₂`-Box regression (`asym`,
  ridge `ρ = 0.25`, box `[-2, 2]`, simultaneous node screening enabled).
- `l0_bnb_nonneg_global_opt`: correlated `16×10` non-negative exact `ℓ₀`-`ℓ₂`-Box regression
  (`lo = 0`, `hi = 3`, ridge `ρ = 0.25`).
- `l0_bnb_hostile_bad_cfg_rejected` / `l0_bnb_hostile_corrupt_magic_rejected`: negative rejection
  tests (`<= std3`, `0` obs axioms).
-/

set_option autoImplicit false

namespace Examples.NativeNumOptL0X64

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open Bench.NumOpt

/-! ## 1. Semantic Global `ℓ₀`-Optimality Predicate & `O(1)` Postcondition Bridge (`<= std3`) -/

@[expose] public section

/-- Certified global exact `ℓ₀`-optimality for a `BWN1` wire problem `probSb`, `L0` config
`cfgSb`, and concrete attested output `outSb`: `probSb` decodes to `P`, `cfgSb` decodes to `cws`
of length `3 + P.p` binding `tolBit = cws[0]` and `lam0 j = cws[3 + j]` (all finite and
non-negative), `outSb` directly decodes to certified header `ows` (`ows.length = 8`,
`ows[0] = 1#64`, `pHiBit = ows[2]`) and finite solution `betaWs`, and `β_best : RVec P.p` is
box-feasible and globally `tolBit`-optimal over EVERY `β ∈ [lo, hi]^p`. -/
def BwenL0GlobalOptCertified (probSb cfgSb outSb : SizedBytes) : Prop :=
  ∃ (pws cws ows betaWs : List (BitVec 64)) (P : UnifiedProb)
    (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
    bytes64 pws = probSb.toList ∧
    bytes64 cws = cfgSb.toList ∧
    bytes64 ows = outSb.toList.take bwenOutHdrBytes ∧
    bytes64 betaWs = (outSb.toList.drop bwenOutHdrBytes).take (8 * P.p) ∧
    decodeProbWords pws = some P ∧
    L0ValidProb P lam0 ∧
    cws.length = 3 + P.p ∧
    cws.getD 0 0#64 = tolBit ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (∀ j : Fin P.p,
      f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
    ows.length = 8 ∧
    ows.getD 0 0#64 = 1#64 ∧
    ows.getD 2 0#64 = pHiBit ∧
    f64IsFinite pHiBit = true ∧
    betaWs.length = P.p ∧
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    let β_best : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    P.BoxFeas β_best ∧
    unifiedL0Obj P lam0 β_best ≤ f64ValRat pHiBit ∧
    ∀ β : RVec P.p, P.BoxFeas β →
      unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit

end

public theorem bwenL0GlobalOptCertified_of_post_eq {outLen : Nat}
    {in0 in1 out0 probSb cfgSb outSb : SizedBytes}
    (h0 : in0 = probSb) (h1 : in1 = cfgSb) (ho : out0 = outSb)
    (houtFit : bwenOutHdrBytes + (cfgSb.len - 24) ≤ outLen)
    (hpost : bwenL0VerifiedSolverPost outLen
      (sizedInputs #[in0, in1]) ⟨1#64, sizedOutputs #[out0]⟩) :
    BwenL0GlobalOptCertified probSb cfgSb outSb := by
  subst in0; subst in1; subst out0
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws, cws, ows, betaWs, P, lam0, tolBit, pHiBit,
    hpws, hcws, hows, hbeta, hdec, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩ :=
    hwit rfl (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at hpws hcws
  have houtEq : outBs = outSb.toList := by
    have h1 : #[outBs] = #[outSb.toList] := by simpa [sizedOutputs] using houts.symm
    have h2 : [outBs] = [outSb.toList] := congrArg Array.toList h1
    exact (List.cons.inj h2).1
  have hcfgLen : cfgSb.len = 24 + 8 * P.p := by
    have hl := congrArg List.length hcws
    rw [bytes64_length_eq, SizedBytes.toList_length] at hl
    omega
  have hFit : bwenOutHdrBytes + 8 * P.p ≤ outLen := by omega
  have htakeHdr : outSb.toList.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [← houtEq, htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outSb.toList.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [← houtEq, htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact ⟨pws, cws, ows, betaWs, P, lam0, tolBit, pHiBit,
    hpws, hcws, htakeHdr ▸ hows, htakeBeta ▸ hbeta, hdec, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩

/-! ## 2. Wire Codecs, Deterministic Exact `ℓ₀` Fixtures & Attested Runner (`public meta`) -/

public meta section

/-- Exact scratch size in bytes for `bwen_l0_vsolv_solve_and_check_bytes`, matching
`bwen_l0_vsolv_work_bytes` in `bwen_l0_verified_solver.h`. -/
def bwenL0VsolvWorkBytes (n p : Nat) : Nat :=
  let stride := Cases.align8 p
  328 + 16 * p + 32 * n + (p + 3) * stride

/-- Encode the `24 + 8*p`-byte `L0` solver configuration payload `(tol, maxNodes, flags, lam0)`. -/
def encodeBwenL0CfgBytes (tol : Float) (maxNodes flags : UInt64) (lam0 : Array Float) :
    ByteArray :=
  let ba := ByteArray.emptyWithCapacity (24 + 8 * lam0.size)
  let ba := Cases.pushF64LE ba tol
  let ba := Cases.pushU64LE ba maxNodes
  let ba := Cases.pushU64LE ba flags
  Cases.pushF64ArrayLE ba lam0

/-- Correlated `16×10` exact `ℓ₀`-`ℓ₁`-`ℓ₂`-Box regression (`asym`, `ρ = 0.25`, `[-2, 2]`). -/
def demoL0BoxEnetData : Cases.BwenProbData :=
  let base := Cases.BwenProbData.build 16 10 505 0.45 3
  let lmax := base.maxXty
  { base with
    lamPos := Array.replicate 10 (0.04 * lmax)
    lamNeg := Array.replicate 10 (0.06 * lmax)
    rho := Array.replicate 10 0.25
    lo := Array.replicate 10 (-2.0)
    hi := Array.replicate 10 2.0 }

def demoL0BoxEnetProbBA : ByteArray :=
  Cases.encodeBwenProbBytes demoL0BoxEnetData

def demoL0BoxEnetCfgBA : ByteArray :=
  let lmax := demoL0BoxEnetData.maxXty
  encodeBwenL0CfgBytes 1e-8 65536 1 (Array.replicate 10 (0.12 * lmax))

/-- Correlated `16×10` non-negative exact `ℓ₀`-`ℓ₂`-Box regression (`lo = 0`, `hi = 3`). -/
def demoL0NonnegData : Cases.BwenProbData :=
  let base := Cases.BwenProbData.build 16 10 606 0.4 3
  { base with
    lamPos := Array.replicate 10 0.0
    lamNeg := Array.replicate 10 0.0
    rho := Array.replicate 10 0.25
    lo := Array.replicate 10 0.0
    hi := Array.replicate 10 3.0 }

def demoL0NonnegProbBA : ByteArray :=
  Cases.encodeBwenProbBytes demoL0NonnegData

def demoL0NonnegCfgBA : ByteArray :=
  let lmax := demoL0NonnegData.maxXty
  encodeBwenL0CfgBytes 1e-8 65536 1 (Array.replicate 10 (0.15 * lmax))

/-- Hostile config #1: negative `lam0[0] = -1.0` (must be rejected with `rc = 0`). -/
def demoL0HostileNegLam0CfgBA : ByteArray :=
  encodeBwenL0CfgBytes 1e-8 65536 1 ((Array.replicate 10 0.5).set! 0 (-1.0))

/-- Hostile config #2: `NaN` tolerance (must be rejected with `rc = 0` and is provably
unsatisfiable under `BwenL0GlobalOptCertified`). -/
def demoL0HostileNanTolCfgBA : ByteArray :=
  encodeBwenL0CfgBytes Cases.f64QNaN 65536 1 (Array.replicate 10 0.5)

/-- Hostile problem #3: corrupted `BWN1` magic header byte (must be rejected with `rc = 0`). -/
def demoL0HostileCorruptMagicProbBA : ByteArray :=
  demoL0BoxEnetProbBA.set! 0 0x00

private def natLitOfExpr? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | _ => none

private def evalSizedBytes (e : Expr) : MetaM (SizedBytes × ByteArray) := do
  let w ← whnf e
  let (``SizedBytes.mk, #[lenE, nE]) := w.consumeMData.getAppFnArgs
    | throwError "expected SizedBytes.mk literal, got {w}"
  let some len := natLitOfExpr? (← whnf lenE)
    | throwError "expected Nat literal for SizedBytes.len, got {lenE}"
  let some n := natLitOfExpr? (← whnf nE)
    | throwError "expected Nat literal for SizedBytes.n, got {nE}"
  let sb : SizedBytes := ⟨len, n⟩
  let ba := sb.toByteArray
  unless ba.size == len && encodeByteArray ba == n do
    throwError "invalid non-canonical SizedBytes (len={len})"
  return (sb, ba)

private def parseProbDims (probBA : ByteArray) : Nat × Nat :=
  if probBA.size < Cases.bwenWireHdrBytes then (1, 1)
  else
    let n := (Cases.readU64LE probBA 16).toNat
    let p := (Cases.readU64LE probBA 24).toNat
    if n == 0 || p == 0 || n > Cases.bwenMaxDim || p > 4096 then (1, 1)
    else (n, p)

private def mkL0VsolvProcExpr (workLen outLen : Nat) : MetaM Expr := do
  let hout ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit outLen, mkNatLit workLen])
  return mkApp3 (mkConst ``bwenL0VerifiedSolverProc) (mkNatLit workLen) (mkNatLit outLen) hout

private def probeL0OutBA (probBA cfgBA : ByteArray) : MetaM ByteArray := do
  let (n, p) := parseProbDims probBA
  let workLen := max 368 (bwenL0VsolvWorkBytes n p)
  let outLen := Cases.bwenOutHdrBytes + 8 * p
  let procE ← mkL0VsolvProcExpr workLen outLen
  let r ← withCurrHeartbeats <|
    LeanQbe.Attest.probeExec procE #[probBA, cfgBA] #[(0, 0, outLen)]
  unless r.rc == 1 && r.outputs.size == 1 do
    throwError "probeL0OutBA: L0 BnB solver failed to certify (rc={r.rc})"
  return r.outputs[0]!

def closeL0VsolvGoal (probSbE cfgSbE : Expr) (outSbE? : Option Expr := none) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let (_, cfgBA) ← evalSizedBytes cfgSbE
  let (n, p) := parseProbDims probBA
  let workLen := max 368 (bwenL0VsolvWorkBytes n p)
  let outLen := Cases.bwenOutHdrBytes + 8 * p
  let procE ← mkL0VsolvProcExpr workLen outLen
  let (res, hPost) ← withCurrHeartbeats <| LeanQbe.Attest.runExec procE #[probBA, cfgBA]
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "native_bwen_l0_vsolv: L0 BnB solver failed to certify (rc={res.rc})"
  withCurrHeartbeats do
    let parts ← Tier1.PostKit.destructNativePost hPost 2 (some 1)
    let some outSbs := parts.outSbs?
      | throwError "native_bwen_l0_vsolv: missing output SizedBytes"
    let out0E := outSbs[0]!
    let h0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[0]! probSbE
    let h1 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[1]! cfgSbE
    let fitTy ← mkAppM ``LE.le
      #[← mkAppM ``HAdd.hAdd #[mkConst ``bwenOutHdrBytes,
          ← mkAppM ``HSub.hSub #[← mkAppM ``SizedBytes.len #[cfgSbE], mkNatLit 24]],
        mkNatLit outLen]
    let houtFit ← mkDecideProof fitTy
    match outSbE? with
    | some outSbE =>
      let ho := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) out0E outSbE
      mkAppM ``bwenL0GlobalOptCertified_of_post_eq #[h0, h1, ho, houtFit, hPost]
    | none =>
      let ho ← mkEqRefl out0E
      let body ← mkAppM ``bwenL0GlobalOptCertified_of_post_eq #[h0, h1, ho, houtFit, hPost]
      mkAppM ``Exists.intro #[out0E, body]

end

/-! ## 3. Native x86-64 Attested Tactic & Materialized `SizedBytes` Fixtures -/

public section

/-- Close `BwenL0GlobalOptCertified probSb cfgSb outSb` (or `∃ outSb, ...`) natively via
`bwenL0VerifiedSolverProc`. -/
syntax "native_bwen_l0_vsolv" : tactic

end

public meta section

elab_rules : tactic
  | `(tactic| native_bwen_l0_vsolv) => withMainContext do
    let gTy ← instantiateMVars (← getMainTarget)
    match gTy with
    | .app (.app (.app (.const ``BwenL0GlobalOptCertified _) probSbE) cfgSbE) outSbE =>
      let pf ← closeL0VsolvGoal probSbE cfgSbE (some outSbE)
      withCurrHeartbeats <| closeMainGoal `native_bwen_l0_vsolv pf
    | .app (.app (.const ``Exists _) _) (.lam _ _
        (.app (.app (.app (.const ``BwenL0GlobalOptCertified _) probSbE) cfgSbE) (.bvar 0)) _) =>
      let pf ← closeL0VsolvGoal probSbE cfgSbE none
      withCurrHeartbeats <| closeMainGoal `native_bwen_l0_vsolv pf
    | _ =>
      throwError
        "native_bwen_l0_vsolv: expected `BwenL0GlobalOptCertified probSb cfgSb outSb`, got {gTy}"

end

elab "demo_l0_box_enet_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0BoxEnetProbBA
elab "demo_l0_box_enet_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0BoxEnetCfgBA
elab "demo_l0_box_enet_out_sb%" : term => do
  return Tier1.PostKit.mkSbLit (← probeL0OutBA demoL0BoxEnetProbBA demoL0BoxEnetCfgBA)
elab "demo_l0_nonneg_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0NonnegProbBA
elab "demo_l0_nonneg_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0NonnegCfgBA
elab "demo_l0_nonneg_out_sb%" : term => do
  return Tier1.PostKit.mkSbLit (← probeL0OutBA demoL0NonnegProbBA demoL0NonnegCfgBA)
elab "demo_l0_hostile_neg_lam0_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0HostileNegLam0CfgBA
elab "demo_l0_hostile_nan_tol_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0HostileNanTolCfgBA
elab "demo_l0_hostile_corrupt_magic_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0HostileCorruptMagicProbBA

run_meta do
  let workLen := max 368 (bwenL0VsolvWorkBytes 16 10)
  let outLen := Cases.bwenOutHdrBytes + 8 * 10
  let procE ← mkL0VsolvProcExpr workLen outLen
  discard <| LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfTypeIn
    default procE (mkConst ``NativeProc)

run_meta do
  let realTy ← mkAppM ``Realization
    #[mkConst ``LeanQbe.T.Amd64.Native.byteSem, mkConst ``bwenL0VerifiedSolverUnit]
  discard <| LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfTypeIn default
    (mkConst ``LeanQbe.T.Amd64.Examples.NativeNumOptL0Solver.bwenL0VerifiedSolverReal) realTy

@[expose] public section

def demoL0BoxEnetProbSb : SizedBytes := demo_l0_box_enet_prob_sb%
def demoL0BoxEnetCfgSb : SizedBytes := demo_l0_box_enet_cfg_sb%
set_option maxHeartbeats 600000 in
def demoL0BoxEnetOutSb : SizedBytes := demo_l0_box_enet_out_sb%
def demoL0NonnegProbSb : SizedBytes := demo_l0_nonneg_prob_sb%
def demoL0NonnegCfgSb : SizedBytes := demo_l0_nonneg_cfg_sb%
def demoL0NonnegOutSb : SizedBytes := demo_l0_nonneg_out_sb%
def demoL0HostileNegLam0CfgSb : SizedBytes := demo_l0_hostile_neg_lam0_cfg_sb%
def demoL0HostileNanTolCfgSb : SizedBytes := demo_l0_hostile_nan_tol_cfg_sb%
def demoL0HostileCorruptMagicProbSb : SizedBytes := demo_l0_hostile_corrupt_magic_prob_sb%

end

/-! ## 4. Certified Native x86-64 Global Exact `ℓ₀`-Optimality Theorems -/

public section

set_option maxHeartbeats 600000 in
/-- Correlated `16×10` exact `ℓ₀`-`ℓ₁`-`ℓ₂`-Box regression solved and globally certified natively
via x86-64 W^X JIT execution of `bwenL0VerifiedSolverImg` (`<= std3 + 1 _native_obs`), certifying
the concrete attested output bytes `demoL0BoxEnetOutSb`! -/
public theorem l0_bnb_demo_global_opt :
    BwenL0GlobalOptCertified demoL0BoxEnetProbSb demoL0BoxEnetCfgSb demoL0BoxEnetOutSb := by
  native_bwen_l0_vsolv

/-- Correlated `16×10` non-negative exact `ℓ₀`-`ℓ₂`-Box regression solved and globally certified
natively via x86-64 W^X JIT execution of `bwenL0VerifiedSolverImg` (`<= std3 + 1 _native_obs`),
certifying the concrete attested output bytes `demoL0NonnegOutSb`! -/
public theorem l0_bnb_nonneg_global_opt :
    BwenL0GlobalOptCertified demoL0NonnegProbSb demoL0NonnegCfgSb demoL0NonnegOutSb := by
  native_bwen_l0_vsolv

/-- Negative test #1 (`0` obs axioms, `<= std3`): negative `lam0` rejected (`rc = 0`). -/
public theorem l0_bnb_hostile_bad_cfg_rejected : True := by
  fail_if_success
    have : ∃ outSb, BwenL0GlobalOptCertified demoL0BoxEnetProbSb demoL0HostileNegLam0CfgSb outSb :=
      by native_bwen_l0_vsolv
  trivial

/-- Negative test #2 (`0` obs axioms, `<= std3`): corrupted `BWN1` magic rejected (`rc = 0`). -/
public theorem l0_bnb_hostile_corrupt_magic_rejected : True := by
  fail_if_success
    have : ∃ outSb,
        BwenL0GlobalOptCertified demoL0HostileCorruptMagicProbSb demoL0BoxEnetCfgSb outSb := by
      native_bwen_l0_vsolv
  trivial

private theorem cfg_word_eq_of_bytes64 {cfgSb : SizedBytes} {cws : List (BitVec 64)}
    (hcws : bytes64 cws = cfgSb.toList) {k : Nat} (hk : k < cws.length) :
    cws.getD k 0#64 =
      BitVec.ofNat 64 (Nat.land (Nat.shiftRight cfgSb.n (64 * k)) mask64) := by
  have hmod := sizedBytes_mod_limbsVal hcws
  rw [limbsVal_eq_streamOf] at hmod
  have hget := streamOf_getD_eq cws k hk
  rw [← hmod] at hget
  have hdrop := shiftRight_mod_pow_land cfgSb.n (64 * cws.length) (64 * k) 64 (by omega)
  change Nat.land (Nat.shiftRight (cfgSb.n % 2 ^ (64 * cws.length)) (64 * k)) mask64 =
    Nat.land (Nat.shiftRight cfgSb.n (64 * k)) mask64 at hdrop
  rw [hdrop] at hget
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [land_mask64]; exact Nat.mod_lt _ (by decide))]
  exact hget.symm

/-- Non-vacuity / wire-binding soundness (`0` obs axioms, `<= std3`): empty `cfgSb` is provably
unsatisfiable under `BwenL0GlobalOptCertified` for EVERY `probSb` and `outSb`. -/
public theorem l0_bnb_empty_cfg_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0GlobalOptCertified probSb ⟨0, 0⟩ outSb := by
  intro h
  obtain ⟨_, cws, _, _, P, _, _, _, _, hcws, _, _, _, _, hcwsLen, _⟩ := h
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  change 8 * cws.length = 0 at hlen
  omega

/-- Non-vacuity / output-binding soundness (`0` obs axioms, `<= std3`): empty `outSb` is provably
unsatisfiable under `BwenL0GlobalOptCertified` for EVERY `probSb` and `cfgSb`. -/
public theorem l0_bnb_empty_out_impossible (probSb cfgSb : SizedBytes) :
    ¬ BwenL0GlobalOptCertified probSb cfgSb ⟨0, 0⟩ := by
  intro h
  obtain ⟨_, _, ows, _, _, _, _, _, _, _, hows, _, _, _, _, _, _, _, _, howsLen, _⟩ := h
  have hlen := congrArg List.length hows
  rw [bytes64_length_eq, List.length_take, SizedBytes.toList_length] at hlen
  change 8 * ows.length = min bwenOutHdrBytes 0 at hlen
  omega

/-- Non-vacuity / wire-binding soundness (`0` obs axioms, `<= std3`): negative `lam0[0] = -1.0`
(`demoL0HostileNegLam0CfgSb`) is provably unsatisfiable under `BwenL0GlobalOptCertified` for EVERY
`probSb` and `outSb`. -/
public theorem l0_bnb_hostile_neg_lam0_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0GlobalOptCertified probSb demoL0HostileNegLam0CfgSb outSb := by
  intro h
  obtain ⟨_, cws, _, _, P, lam0, _, _, _, hcws, _, _, _, hl0val, hcwsLen, _, _, _, hlam0Eq,
    _⟩ := h
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  have hclen : cws.length = 13 := by
    have h104 : demoL0HostileNegLam0CfgSb.len = 104 := rfl
    omega
  have hp : P.p = 10 := by omega
  have hw3 : cws.getD 3 0#64 = 0xbff0000000000000#64 := by
    rw [cfg_word_eq_of_bytes64 hcws (by omega)]
    rfl
  have h0 : (0 : Nat) < P.p := by omega
  have hlam0 := (hlam0Eq ⟨0, h0⟩).2
  have hnn := (hl0val.2.2.2 ⟨0, h0⟩).2.2
  rw [show 3 + (⟨0, h0⟩ : Fin P.p).val = 3 from rfl, hw3] at hlam0
  rw [← hlam0] at hnn
  have hpos : (0 : Rat) < f64MagRat 0xbff0000000000000#64 := by
    unfold f64MagRat
    have he : f64Exp 0xbff0000000000000#64 = 1023 := rfl
    rw [he]; dsimp only
    exact Rat.mul_pos (by decide) (pow2Z_pos _)
  have hval : f64ValRat 0xbff0000000000000#64 = -f64MagRat 0xbff0000000000000#64 := by
    unfold f64ValRat
    have hs : f64Sign 0xbff0000000000000#64 = true := rfl
    rw [hs]; rfl
  rw [hval] at hnn
  have hlt : -f64MagRat 0xbff0000000000000#64 < 0 := by
    have hsum := (Rat.add_lt_add_left (c := -f64MagRat 0xbff0000000000000#64)).mpr hpos
    simpa [Rat.add_zero, Rat.neg_add_cancel] using hsum
  exact (Rat.not_le.mpr hlt) hnn

/-- Non-vacuity / wire-binding soundness (`0` obs axioms, `<= std3`): `NaN` tolerance
(`demoL0HostileNanTolCfgSb`) is provably unsatisfiable under `BwenL0GlobalOptCertified` for EVERY
`probSb` and `outSb`. -/
public theorem l0_bnb_hostile_nan_tol_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0GlobalOptCertified probSb demoL0HostileNanTolCfgSb outSb := by
  intro h
  obtain ⟨_, cws, _, _, P, _, tolBit, _, _, hcws, _, _, _, _, hcwsLen, htolEq, htolF, _⟩ := h
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  have hclen : cws.length = 13 := by
    have h104 : demoL0HostileNanTolCfgSb.len = 104 := rfl
    omega
  have hw0 : cws.getD 0 0#64 = 0x7ff8000000000000#64 := by
    rw [cfg_word_eq_of_bytes64 hcws (by omega)]
    rfl
  rw [← htolEq, hw0] at htolF
  have hnan : f64IsFinite 0x7ff8000000000000#64 = false := rfl
  rw [hnan] at htolF
  cases htolF

end

/-! ## 5. Elaboration-Time Mechanism, Non-Trivial Search Tree & Strict Axiom Audit -/

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool :=
    (n.toString.splitOn "_interp_obs").length > 1

  let workLen := bwenL0VsolvWorkBytes 16 10
  let outLen := Cases.bwenOutHdrBytes + 8 * 10
  let procE ← mkL0VsolvProcExpr workLen outLen
  let rDemo ← LeanQbe.Attest.probeExec procE #[demoL0BoxEnetProbBA, demoL0BoxEnetCfgBA]
    #[(0, 0, outLen)]
  unless rDemo.rc == 1 && rDemo.outputs.size == 1 do
    throwError "NativeNumOptL0X64 audit: demo probe failed (rc={rDemo.rc})"
  let outBA := rDemo.outputs[0]!
  let nodes := Cases.readU64LE outBA 40
  let minDLo := Cases.readF64LE outBA 8
  let bestPHi := Cases.readF64LE outBA 16
  let maxGap := Cases.readF64LE outBA 24
  unless nodes > 1 do
    throwError "NativeNumOptL0X64 audit: expected non-trivial BnB tree (nodes > 1), got {nodes}"
  if LeanQbe.Native.hostArch? == some .x86_64 then
    unless rDemo.mechanism == .native .x86_64 do
      throwError "expected .native .x86_64 on x86-64 host, got {repr rDemo.mechanism}"
    let imgs ← LeanQbe.Attest.loadedImages
    unless imgs == 1 do
      throwError "expected 1 shared W^X image (bwenL0VerifiedSolverImg), got {imgs}"

  let posThms := [``l0_bnb_demo_global_opt, ``l0_bnb_nonneg_global_opt]
  for thm in posThms do
    let axs ← collectAxioms thm
    let natObs := axs.filter isNatObs
    unless natObs.size == 1 && !axs.any isIntObs do
      throwError "{thm}: expected exactly 1 _native_obs axiom, got {axs}"
    for ax in axs do
      unless isNatObs ax || allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  let rejThms := [``l0_bnb_hostile_bad_cfg_rejected, ``l0_bnb_hostile_corrupt_magic_rejected,
    ``l0_bnb_empty_cfg_impossible, ``l0_bnb_empty_out_impossible,
    ``l0_bnb_hostile_neg_lam0_impossible, ``l0_bnb_hostile_nan_tol_impossible]
  for thm in rejThms do
    let axs ← collectAxioms thm
    for ax in axs do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"

  IO.println ("NativeNumOptL0X64 (mechanism=" ++ s!"{repr rDemo.mechanism}" ++
    s!", nodes={nodes}, min_D_lo={minDLo}, best_P_hi={bestPHi}, max_gap={maxGap}) -> PASS")

#print axioms l0_bnb_demo_global_opt
#print axioms l0_bnb_nonneg_global_opt
#print axioms l0_bnb_hostile_bad_cfg_rejected
#print axioms l0_bnb_hostile_corrupt_magic_rejected

end Examples.NativeNumOptL0X64
