/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.GrindCheckers.CC.Proc
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.GrindCheckers.CC.Proc
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 Realization, `std3` Audits, & Regression Suite for `GrindCheckers.CC`

Pure direct verified C0 multi-sorted congruence-closure solver (`cc_solve_bytes`, empty `certBA`):
1. **`ccCert` / `ccImg` / `ccReal`**: closed host-free x86-64 realization
   (`Realization byteSem ccUnit`) exporting `["cc_solve_bytes"]` (`0` Arm64 imports, `<= std3`).
2. **`cc_x64_eq_sound` & `cc_x64_diseq_sound`**: top-level machine-level soundness bridging
   `Realization byteSem ccUnit` directly to kernel denotations `denoteGoalLhsK` / `denoteGoalRhsK`.
3. **`assert_std3` audits** across `ccModule_ok`, `cc_callSpec`, `cc_spec6At`, `cc_eq_sound`,
   `cc_diseq_sound`, `ccVerified6`, `cc_fastinterp_eq_sound`, `cc_x64_eq_sound`, and `ccReal`.
4. **End-to-end `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`) functional tests**:
   - Ground EUF transitivity chains (SAT & UNSAT reject)
   - Multi-sorted `APP1`/`APP2` congruence (SAT & mismatched symbol/arg reject)
   - Deep binary congruence ladders (`n = 50, 100`, plus missing-leaf reject)
   - Diamond congruence graphs & disequality refutation (`n_diseqs > 0`, UNSAT accept & SAT reject)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.GrindDirectCCTest

universe u

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.GrindCheckers.CC
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed x86-64 Realization (`ccReal : Realization byteSem ccUnit`) -/

open scoped LeanQbe.T in
linked_seg_cert! ccCert
  x64Target x64Layout x64LegalTarget x64LabelClean ccUnit.mod (hints := live) (chunkSize := 3)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image ccImg := ccCert.code exports ["cc_solve_bytes"]

private theorem cc_abiClean : abiClean ccCert.code = true := by
  t_kernel_rfl

private theorem cc_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + ccImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (ccImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck ccImg.check base).prog = true
  rw [(checkImage_loaded ccImg.check base hfit).1]
  t_kernel_rfl

private noncomputable def ccRealRaw : Realization byteSem ccUnit :=
  realizeLinked ccUnit ccCert (by decide)
    ccImg ["cc_solve_bytes"] (ImageOk.of_checkValidNat ccImg.valid)
    ccImg.hostOf ccImg.loaded cc_abiClean cc_noBareRelLabel

private theorem ccReal_lift :
    ∀ {fn abi dom post}, fn ∈ (["cc_solve_bytes"] : List Sym) →
      QbeCallSpec ccUnit fn abi dom post → ccImg.Spec byteSem dom fn abi post :=
  ccRealRaw.lift

/-- Closed host-free x86-64 realization of `ccUnit` (`0` build hypotheses, `<= std3`). -/
@[native_realization] noncomputable def ccReal : Realization byteSem ccUnit :=
  Realization.mk ccImg ["cc_solve_bytes"] ccReal_lift

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `cc_solve_bytes`. -/
theorem cc_x64_spec (workLen : Nat := 4096) :
    ccImg.Spec byteSem (ccDom workLen) "cc_solve_bytes" (ccAbi workLen) ccPost :=
  ccReal.lift List.mem_cons_self (cc_callSpec workLen)

/-- **Top-level x86-64 Realization Soundness (`cc_x64_eq_sound`, `<= std3`)**:
every machine-level `byteSem` execution of `ccReal` returning `obs.rc = 1` on
`sizedInputs #[prob, cert]` with `probNDiseqsK prob.n = 0` and `hypsHoldK ctx prob.n` certifies
`denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n` in any universe `u`. -/
theorem cc_x64_eq_sound {Sorts : Nat → Type u} {workLen : Nat} {prob cert : SizedBytes}
    {obs : NativeObs}
    (hdom : ccDom workLen (sizedInputs #[prob, cert]) = true)
    (hret : ccReal.image.Returns byteSem "cc_solve_bytes" (ccAbi workLen)
      (sizedInputs #[prob, cert]) obs)
    (hrc : obs.rc = 1#64)
    (ctx : Context Sorts)
    (hnd : probNDiseqsK prob.n = 0)
    (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n := by
  have hp := NativeProc.post_of_returns
    (ccReal.returns (P := ccProc workLen) List.mem_cons_self hdom hret)
  exact cc_eq_sound (workLen := workLen) ⟨Or.inr rfl, fun _ => hp.2 hrc⟩ ctx hnd hhyps

/-- **Top-level x86-64 Realization Disequality Refutation (`cc_x64_diseq_sound`, `<= std3`)**. -/
theorem cc_x64_diseq_sound {Sorts : Nat → Type u} {workLen : Nat} {prob cert : SizedBytes}
    {obs : NativeObs}
    (hdom : ccDom workLen (sizedInputs #[prob, cert]) = true)
    (hret : ccReal.image.Returns byteSem "cc_solve_bytes" (ccAbi workLen)
      (sizedInputs #[prob, cert]) obs)
    (hrc : obs.rc = 1#64)
    (ctx : Context Sorts)
    (hnd : 0 < probNDiseqsK prob.n)
    (hhyps : hypsHoldK ctx prob.n)
    (hdiseqs : diseqsHoldK ctx prob.n) : False := by
  have hp := NativeProc.post_of_returns
    (ccReal.returns (P := ccProc workLen) List.mem_cons_self hdom hret)
  exact cc_diseq_sound (workLen := workLen) ⟨Or.inr rfl, fun _ => hp.2 hrc⟩ ctx hnd hhyps hdiseqs

/-- Consistency: no contract of `cc_solve_bytes` is vacuous. -/
theorem cc_x64_consistent {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec ccUnit "cc_solve_bytes" (ccAbi workLen) (ccDom workLen) (fun _ _ => False) :=
  ccReal.consistent (P := ccProc workLen) (ins := #[ [], [] ]) List.mem_cons_self (ccDom_empty hw)

/-- Totality: every valid `workLen` has an x86-64 `byteSem` run satisfying `ccPost`. -/
theorem cc_x64_exists_returns {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ∃ obs, ccImg.Returns byteSem "cc_solve_bytes" (ccAbi workLen) #[ [], [] ] obs ∧
      (ccProc workLen).Returns #[ [], [] ] obs ∧ ccPost #[ [], [] ] obs :=
  ccReal.exists_returns (P := ccProc workLen) List.mem_cons_self (ccDom_empty hw)

/-! ## 2. `std3` Axiom & Hygiene Guard -/

assert_std3 ccModule_ok
assert_std3 cc_callSpec
assert_std3 cc_spec6At
assert_std3 cc_eq_sound
assert_std3 cc_eq_typed_sound
assert_std3 cc_diseq_sound
assert_std3 ccReal
assert_std3 cc_x64_spec
assert_std3 cc_x64_eq_sound
assert_std3 cc_x64_diseq_sound
assert_std3 cc_x64_consistent
assert_std3 cc_x64_exists_returns

run_meta do
  for thm in [``ccVerified6, ``cc_fastinterp_eq_sound,
      ``cc_fastinterp_eq_typed_sound, ``cc_fastinterp_diseq_unsat_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

/-! ## 3. End-to-End `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`) Functional Tests -/

meta section

private def runCcFi (probBA : ByteArray) (workLen : Nat := 8192)
    (certBA : ByteArray := ByteArray.empty) : Lean.MetaM UInt64 := do
  match hC : FastInterp.compile cc_module with
  | .error e => throwError "FastInterp.compile cc_module failed: {repr e}"
  | .ok _ =>
    let V := ccVerified6 hC
    let pp := V.pack64
    if hPre : probBA.data.toList.length < 2 ^ 60 ∧ certBA.data.toList.length < 2 ^ 60 ∧
        workLen < 2 ^ 60 then
      if hFit : probBA.size + certBA.size + workLen < USize.size then
        return runFastInterpPackedRc V pp probBA certBA workLen hPre hFit
      else
        throwError "buffer size exceeds USize.size"
    else
      throwError "CcFiPre violated"

private def assertRc (label : String) (got expected : UInt64) : Lean.MetaM Unit := do
  unless got == expected do
    throwError "CC test '{label}' failed: got rc={got}, expected rc={expected}"

/-- Build a ground EUF equality chain `x_0 = x_1, ..., x_{len-2} = x_{len-1}`
proving `x_0 = x_{len-1}`. -/
private def mkChainProb (len : Nat) (okGoal : Bool) : ByteArray := Id.run do
  let mut nodes : Array CcNode := #[]
  for i in [0:len] do
    nodes := nodes.push (CcNode.atom (UInt32.ofNat i))
  let mut eqs : Array (UInt32 × UInt32) := #[]
  for i in [0:len - 1] do
    eqs := eqs.push (UInt32.ofNat i, UInt32.ofNat (i + 1))
  let rhs := if okGoal then UInt32.ofNat (len - 1) else UInt32.ofNat (len - 2)
  let eqs' := if okGoal then eqs else eqs.pop
  encodeCcEqProbBA nodes eqs' 0 (if okGoal then UInt32.ofNat (len - 1) else rhs + 1)

/-- Build a binary congruence ladder of height `h`:
`x0 = y0`, deduce `f^h(x0, b) = f^h(y0, b)`. -/
private def mkBinLadderProb (h : Nat) (okLeaf : Bool) : Nat × ByteArray := Id.run do
  -- Nodes: 0=x0, 1=y0, 2=b, then pairs (lhs_i, rhs_i) = (3 + 2*i, 4 + 2*i) for i = 0..h-1
  let mut nodes : Array CcNode := #[CcNode.atom 0, CcNode.atom 1, CcNode.atom 2]
  let mut l : UInt32 := 0
  let mut r : UInt32 := 1
  for _ in [0:h] do
    let l' := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 0 l 2)
    let r' := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 0 r 2)
    l := l'
    r := r'
  let eqs := if okLeaf then #[(0, 1)] else #[]
  (nodes.size, encodeCcEqProbBA nodes eqs l r)

/-- Build a diamond congruence graph requiring worklist propagation across unary + binary ops. -/
private def mkDiamondProb (includeSecondEq : Bool) : Nat × ByteArray := Id.run do
  -- 0=a, 1=b, 2=c, 3=d
  -- 4=h(a), 5=h(b)
  -- 6=f(h(a), c), 7=f(h(b), d)
  -- 8=g(f(h(a),c), a), 9=g(f(h(b),d), b)
  let nodes : Array CcNode := #[
    CcNode.atom 0, CcNode.atom 1, CcNode.atom 2, CcNode.atom 3,
    CcNode.app1 0 0, CcNode.app1 0 1,
    CcNode.app2 1 4 2, CcNode.app2 1 5 3,
    CcNode.app2 2 6 0, CcNode.app2 2 7 1
  ]
  let eqs := if includeSecondEq then #[(0, 1), (2, 3)] else #[(0, 1)]
  (nodes.size, encodeCcEqProbBA nodes eqs 8 9)

run_meta do
  -- 1. Malformed / non-empty cert fail-closed checks
  assertRc "bad magic rejected" (← runCcFi ByteArray.empty) 0
  let pChain4 := mkChainProb 4 true
  assertRc "non-empty cert rejected" (← runCcFi pChain4 4096 (ByteArray.mk #[1, 2, 3, 4])) 0

  -- 2. Ground EUF chain positive and negative tests
  assertRc "EUF chain 20 ok" (← runCcFi (mkChainProb 20 true) (ccMinWorkBytes 20)) 1
  assertRc "EUF chain 20 broken rejected"
    (← runCcFi (mkChainProb 20 false) (ccMinWorkBytes 20)) 0

  -- 3. Multi-sorted unary & binary diamond congruence closure
  let (nDia, pDiaOk) := mkDiamondProb true
  assertRc "Diamond congruence ok" (← runCcFi pDiaOk (ccMinWorkBytes nDia)) 1
  let (_, pDiaBad) := mkDiamondProb false
  assertRc "Diamond missing hyp rejected" (← runCcFi pDiaBad (ccMinWorkBytes nDia)) 0

  -- 4. Symbol-mismatch negative test: f0(a) vs f1(a) must NOT merge
  let symMismatch := encodeCcEqProbBA
    #[CcNode.atom 0, CcNode.app1 0 0, CcNode.app1 1 0] #[] 1 2
  assertRc "Symbol mismatch rejected" (← runCcFi symMismatch (ccMinWorkBytes 3)) 0

  -- 5. Deep binary congruence ladders (n = 50, n = 100)
  for h in [50, 100] do
    let (nLad, pLadOk) := mkBinLadderProb h true
    assertRc s!"Binary ladder {h} ok" (← runCcFi pLadOk (ccMinWorkBytes nLad)) 1
    let (_, pLadBad) := mkBinLadderProb h false
    assertRc s!"Binary ladder {h} missing leaf rejected"
      (← runCcFi pLadBad (ccMinWorkBytes nLad)) 0

  -- 6. Disequality refutation (n_diseqs > 0): UNSAT accepted, SAT rejected
  let diseqUnsat := encodeCcDiseqProbBA
    #[CcNode.atom 0, CcNode.atom 1, CcNode.app1 0 0, CcNode.app1 0 1]
    #[(0, 1)] #[(2, 3)]
  assertRc "Diseq congruence UNSAT ok" (← runCcFi diseqUnsat (ccMinWorkBytes 4)) 1
  let diseqSat := encodeCcDiseqProbBA
    #[CcNode.atom 0, CcNode.atom 1, CcNode.app1 0 0, CcNode.app1 0 1]
    #[] #[(2, 3)]
  assertRc "Diseq consistent SAT rejected" (← runCcFi diseqSat (ccMinWorkBytes 4)) 0

end

end LeanQbeTest.T.GrindDirectCCTest
