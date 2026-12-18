/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.CecFrontDoorProc
public import LeanQbe.T.Examples.Native.BvDecideUnitsDet
public import LeanQbeAttest
public import Tier1.PostKit
import LeanQbe.T.Det.OpDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Qbe3WpElab
public meta import Lean
public meta import LeanQbeAttest
public meta import LeanQbe.T.Examples.Native.CecFrontDoorProc
public meta import LeanQbe.T.Examples.Native.BvDecideUnitsDet
public meta import Tier1.PostKit
meta import LeanQbe.T.Native.Qbe3WpElab

/-!
# End-to-End 541-Fn Native `CecFrontDoor` Demo (`NativeCecFdDemo`)

Live `nativeOnly` showcase over `cecFdProc` (`541` fns via `CecFdHost` & `LeanQbe.Attest.runExec`):
1. `L = 0` combinational `evalComb` equivalence (`2:1` mux + `FullNv` `combGoldBs`/`combImplBs`).
2. `L = 1` & `L = 2/3` sequential `TraceEquiv` (`FullNv` `seq*` + `RMAP1` `INV`/`CONST1`/`FREE`).
3. Counterexample `MiterNonEquiv` & `FdStepSat` (`FullNv` `neImplBs`/`neCexHintsBs`) + rejection.
-/

set_option autoImplicit false

namespace NativeCecFdDemo

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.T.Examples.Native.CecFrontDoorProc

/-! ## 1. Pure Binary AIGER / `RMAP1` Fixtures & `SizedBytes` Bridge Helpers -/

@[qbe_ops_det] public theorem cecFdUnit_opsDet : cecFdUnit.mod.opsDet = true := by
  have hPlan : LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod.opsDet = true :=
    LeanQbe.T.Examples.Native.BvDecideUnitsDet.cecUnit_opsDet
  have hPair : LeanQbe.T.Examples.Cec.FrontDoor.Src.Module.cecFrontDoorPairModule.opsDet = true :=
    LeanQbe.T.Module.opsDet_of_exprOpsDet
      (fun fn hfn =>
        LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full.cecFrontDoorPair_moduleOk.wf_mem hfn)
      (by t_kernel_rfl)
  have hWrap : cecFdWrapMod.opsDet = true :=
    LeanQbe.T.Module.opsDet_of_exprOpsDet (fun fn hfn => cecFdWrap_moduleOk.wf_mem hfn)
      (by t_kernel_rfl)
  simp only [cecFdUnit, cecFdMod, LeanQbe.T.Examples.Cec.FrontDoor.Link.cecFrontDoorLinkedMod,
    LeanQbe.T.Module.link, LeanQbe.T.Module.opsDet, List.all_append, Bool.and_eq_true]
  exact ⟨⟨hPlan, hPair⟩, hWrap⟩

public section

@[expose] def ascii (cs : List Char) : List UInt8 := cs.map fun c => UInt8.ofNat c.toNat

/-- `2:1` mux binary AIGER (`I = 3, L = 0, O = 1, A = 3`): `(sel & d1) | (~sel & d0)`. -/
@[expose] def muxGoldAigBs : List UInt8 :=
  ascii ['a','i','g',' ','6',' ','3',' ','0',' ','1',' ','3','\n','1','3','\n']
    ++ [2, 4, 6, 1, 1, 2]
/-- `2:1` mux XOR binary AIGER (`I = 3, L = 0, O = 1, A = 7`): `d0 ^ (sel & (d0 ^ d1))`. -/
@[expose] def muxImplAigBs : List UInt8 :=
  ascii ['a','i','g',' ','1','0',' ','3',' ','0',' ','1',' ','7','\n','2','0','\n'] ++
    [2, 2, 3, 2, 1, 2, 2, 10, 2, 10, 3, 10, 1, 2]
@[expose] def muxGoldSeq : AigerSeq :=
  { I := 3, L := 0, O := 1, A := 3, latchNext := #[], latchReset := #[],
    outs := #[13], ands := #[(2, 6), (3, 4), (9, 11)] }
@[expose] def muxImplSeq : AigerSeq :=
  { I := 3, L := 0, O := 1, A := 7, latchNext := #[], latchReset := #[], outs := #[20],
    ands := #[(4, 6), (5, 7), (9, 11), (2, 12), (4, 14), (5, 15), (17, 19)] }

/-- Sequential gold (`I = 2, L = 2, O = 1, A = 1`) and `3`-latch impl with `RMAP1`. -/
@[expose] def latGoldBs : List UInt8 :=
  ascii ['a','i','g',' ','5',' ','2',' ','2',' ','1',' ','1','\n',
         '1','0',' ','0','\n','7',' ','1','\n','1','0','\n'] ++ [4, 2]
@[expose] def latImplBs : List UInt8 :=
  ascii ['a','i','g',' ','5',' ','2',' ','3',' ','1',' ','0','\n',
         '6',' ','1','\n','1',' ','1','\n','1','1',' ','1','0','\n','7','\n']
@[expose] def latRmapBs : List UInt8 :=
  [ 0x52, 0x4D, 0x50, 0x31, 1, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0,
    1, 0, 0, 0, 0xFD, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 1, 0, 0, 0, 1, 0, 0, 0 ]
@[expose] def latGoldSeq : AigerSeq :=
  { I := 2, L := 2, O := 1, A := 1, latchNext := #[10, 7], latchReset := #[.zero, .one],
    outs := #[10], ands := #[(4, 6)] }
@[expose] def latImplSeq : AigerSeq :=
  { I := 2, L := 3, O := 1, A := 0, latchNext := #[6, 1, 11],
    latchReset := #[.one, .one, .undef], outs := #[7], ands := #[] }
@[expose] def latRmap : RMap :=
  { entries := #[.goldBit 0 true, .constVal true, .free], piConsts := [(1, true)] }
@[expose] def combNeMiterProb : CecProb :=
  { orig := { A := 2, nodes := #[(2, 4)] }, outs := [(6, 2)] }

theorem muxGold_parse : parseAigerSeq muxGoldAigBs = some muxGoldSeq := by t_kernel_rfl
theorem muxImpl_parse : parseAigerSeq muxImplAigBs = some muxImplSeq := by t_kernel_rfl
theorem latGold_parse : parseAigerSeq latGoldBs = some latGoldSeq := by t_kernel_rfl
theorem latImpl_parse : parseAigerSeq latImplBs = some latImplSeq := by t_kernel_rfl
theorem latRmap_parse : parseRMap latRmapBs 2 2 3 = some latRmap := by t_kernel_rfl
theorem combNeProb_eq :
    buildStepMiterProb combGoldSeq neImplSeq emptyRmap = some combNeMiterProb := by t_kernel_rfl

/-- Combinational `L = 0` `evalComb` equivalence helper from `SizedBytes` `cecFdPost`. -/
theorem cecFdProveCombEvalOfSized {aig0Bs aig1Bs : List UInt8} {g0 g1 : AigerSeq}
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64)
    (hP0 : parseAigerSeq aig0Bs = some g0) (hP1 : parseAigerSeq aig1Bs = some g1)
    (hL0 : g0.L = 0) (hL1 : g1.L = 0)
    (hsb0 : sb0.toList = encodeFdPairPack aig0Bs aig1Bs [])
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, outs⟩) :
    ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv :=
  (cecFdProveCombEquivOfSized h0 h1 hP0 hP1 hL0 hL1 hsb0 hpost).2.2

/-- Direct `TraceEquiv` helper from `SizedBytes` `cecFdPost`. -/
theorem cecFdProveTraceEquivOfSized {aig0Bs aig1Bs rmapBs : List UInt8}
    {g0 g1 : AigerSeq} {rm : RMap} {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hP0 : parseAigerSeq aig0Bs = some g0) (hP1 : parseAigerSeq aig1Bs = some g1)
    (hRm : parseRMap rmapBs g0.I g0.L g1.L = some rm)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O)
    (hsb0 : sb0.toList = encodeFdPairPack aig0Bs aig1Bs rmapBs)
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, outs⟩) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L (parseRMap_wf hRm)).Rel := by
  rcases cecFdProveSeqEquivOfSized h0 h1 h2 hP0 hP1 hRm hsb0 hpost with ⟨_, _, _, _, hTe⟩
  exact hTe

/-- `FdStepSat` counterexample helper from `SizedBytes` `cecFdPost` (`10#64`). -/
theorem cecFdProveNonEquivOfSized {aig0Bs aig1Bs rmapBs : List UInt8}
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hsb0 : sb0.toList = encodeFdPairPack aig0Bs aig1Bs rmapBs)
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdSat64, outs⟩) :
    FdStepSat aig0Bs aig1Bs rmapBs :=
  miterNonEquiv_of_cecFdPost h0 h1 h2 (by simpa [sizedInputs, hsb0] using hpost)

/-- Direct `MiterNonEquiv` counterexample helper from `SizedBytes` `cecFdPost` (`10#64`). -/
theorem cecFdProveMiterNonEquivOfSized {aig0Bs aig1Bs rmapBs : List UInt8}
    {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb} {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (h0 : aig0Bs.length < 2 ^ 64) (h1 : aig1Bs.length < 2 ^ 64) (h2 : rmapBs.length < 2 ^ 64)
    (hP0 : parseAigerSeq aig0Bs = some g0) (hP1 : parseAigerSeq aig1Bs = some g1)
    (hRm : parseRMap rmapBs g0.I g0.L g1.L = some rm)
    (hProb : buildStepMiterProb g0 g1 rm = some p)
    (hsb0 : sb0.toList = encodeFdPairPack aig0Bs aig1Bs rmapBs)
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdSat64, outs⟩) :
    MiterNonEquiv p.toMiter := by
  obtain ⟨g0', g1', rm', p', hP0', hP1', hRm', hProb', hne⟩ :=
    cecFdProveNonEquivOfSized h0 h1 h2 hsb0 hpost
  rw [hP0, Option.some.injEq] at hP0'; subst hP0'
  rw [hP1, Option.some.injEq] at hP1'; subst hP1'
  rw [hRm, Option.some.injEq] at hRm'; subst hRm'
  rw [hProb, Option.some.injEq] at hProb'; subst hProb'
  exact hne

end

/-! ## 2. Native `CecFrontDoor` Tactics over `LeanQbe.Attest.runExec` -/

public meta section
private def kWhnfNat (e : Expr) : MetaM Nat := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok w =>
    let some n := w.consumeMData.rawNatLit?
      | throwError "native_cecfd: expected Nat literal, got{indentExpr w}"
    return n
  | .error _ => throwError "native_cecfd: kernel reduction failed on{indentExpr e}"
private def evalByteArrayK (e : Expr) : MetaM ByteArray := do
  decodeByteArray <$>
    kWhnfNat (mkApp (mkConst ``SizedBytes.n) (mkApp (mkConst ``SizedBytes.ofList) e))
private def parseWorkCap? (stx? : Option Syntax) (defaultCap : Nat) : TacticM Nat :=
  match stx? with
  | some stx => do kWhnfNat (← Elab.Term.elabTerm stx (some (mkConst ``Nat)))
  | none => return defaultCap
private def elabU8List (stx : Syntax) : TacticM Expr :=
  Elab.Term.elabTerm stx (some (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)))

private def elabSomePrf (stx : Syntax) : TacticM (Expr × Expr) := do
  let prf ← Elab.Term.elabTerm stx none
  let ty ← whnfR (← inferType prf)
  let_expr Eq _ _ rhs := ty.consumeMData | throwError "native_cecfd: expected equality"
  let_expr Option.some _ val := rhs.consumeMData | throwError "native_cecfd: expected `some`"
  return (prf, val)

private def mkLenLt64 (bsE : Expr) : MetaM Expr := do
  mkDecideProof (← mkLt (← mkAppM ``List.length #[bsE])
    (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]))

def runExecCecFd (wantRc : UInt64) (workCap : Nat) (a0E a1E rmE hE : Expr) :
    MetaM (Expr × Expr × Expr × Expr × Expr × Expr × Expr) := do
  let packE := mkApp3 (mkConst ``encodeFdPairPack) a0E a1E rmE
  let (res, hPost) ← LeanQbe.Attest.runExec (mkApp (mkConst ``cecFdProc) (mkNatLit workCap))
    #[← evalByteArrayK packE, ← evalByteArrayK hE]
  unless res.rc == wantRc do throwError "native_cecfd: expected rc={wantRc}, got {res.rc}"
  let parts ← Tier1.PostKit.destructNativePost hPost 2
  let (sb0, sb1, outsE) := (parts.inSbs[0]!, parts.inSbs[1]!, parts.outsE)
  let hsb0 := Tier1.PostKit.mkSbToListEqOfList sb0 packE
  return (sb0, sb1, outsE, ← mkLenLt64 a0E, ← mkLenLt64 a1E, hsb0, hPost)

open LeanQbe.T.Native.Std3Guard in
def auditCecFdDemo (posThms : List Name) : MetaM Unit := do
  let env ← getEnv
  let procSmoke := mkApp (mkConst ``cecFdProc) (mkNatLit cecFdWorkCapSmoke)
  let mut mech := ExecMechanism.interp
  for (lbl, a0, a1, rm, hints, want) in [
      ("comb", combGoldBs, combImplBs, ([] : List UInt8), ([] : List UInt8), (20 : UInt64)),
      ("seq", seqGoldBs, seqImplBs, seqRmapBs, [], 20),
      ("cex", combGoldBs, neImplBs, [], neCexHintsBs, 10)] do
    let (r, _) ← LeanQbe.Attest.runExec procSmoke
      #[ByteArray.mk (encodeFdPairPack a0 a1 rm).toArray, ByteArray.mk hints.toArray]
    unless r.rc == want do throwError "{lbl}: expected rc={want}, got {r.rc}"
    unless r.mechanism matches .native _ do
      throwError "{lbl}: expected native, got {repr r.mechanism}"
    if System.Platform.target.startsWith "x86_64" then
      unless r.mechanism == .native .x86_64 do
        throwError "{lbl}: expected .native .x86_64, got {repr r.mechanism}"
    mech := r.mechanism
  let (rej, _) ← LeanQbe.Attest.runExec procSmoke #[ByteArray.mk #[0, 1, 2, 3], ByteArray.empty]
  unless rej.rc == 0 && rej.mechanism == mech do
    throwError "malformed FDP1: expected rc=0 & {repr mech}, got rc={rej.rc}"
  let vk ← LeanQbe.Attest.isVerifiedKernelMode
  let imgs ← LeanQbe.Attest.loadedImages
  let wantImgs : Nat := if vk then 0 else 1
  unless imgs == wantImgs do throwError "expected loadedImages={wantImgs}, got {imgs}"
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
  let isObs (n : Name) : Bool := isNatObs n || isIntObs n
  for thm in posThms do
    let some ci := env.find? thm | throwError "missing theorem {thm}"
    if ci.isUnsafe then throwError "{thm}: unexpectedly unsafe"
    let axs ← collectAxioms thm
    if vk then
      unless (axs.filter isObs).isEmpty do
        throwError "{thm}: expected 0 obs axioms (<= std3), got {axs}"
      for ax in axs do
        unless allowedStd3Axioms.contains ax do
          throwError "{thm}: unexpected axiom {ax}"
    else
      unless (axs.filter isNatObs).size == 1 && !axs.any isIntObs do
        throwError "{thm}: expected single _native_obs axiom, got {axs}"
      for ax in axs do
        unless isNatObs ax || allowedStd3Axioms.contains ax do
          throwError "{thm}: unexpected axiom {ax}"
  IO.println "NativeCecFdDemo OK: native=true, axioms_ok=true"

end

public section
syntax "native_cecfd_comb" ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic
syntax "native_cecfd_seq" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic
syntax "native_cecfd_nonequiv" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic
end

public meta section
elab_rules : tactic
  | `(tactic| native_cecfd_comb $a0S $a1S $hP0S $hP1S $[$wS?]?) => withMainContext do
    let (a0E, a1E) ← (do pure (← elabU8List a0S, ← elabU8List a1S))
    let ((hP0, g0E), (hP1, g1E)) ← (do pure (← elabSomePrf hP0S, ← elabSomePrf hP1S))
    let workCap ← parseWorkCap? wS? cecFdWorkCapKitten
    let emptyU8 := mkApp (mkConst ``List.nil [.zero]) (mkConst ``UInt8)
    let (sb0, sb1, outsE, h0, h1, hsb0, hPost) ← runExecCecFd 20 workCap a0E a1E emptyU8 emptyU8
    let hZ := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit 0)
    (← getMainGoal).assign <| mkAppN (mkConst ``cecFdProveCombEvalOfSized)
      #[a0E, a1E, g0E, g1E, sb0, sb1, outsE, h0, h1, hP0, hP1, hZ, hZ, hsb0, hPost]
  | `(tactic| native_cecfd_seq $a0S $a1S $rmS $hP0S $hP1S $hRmS $[$wS?]?) => withMainContext do
    let (a0E, a1E, rmE) ← (do pure (← elabU8List a0S, ← elabU8List a1S, ← elabU8List rmS))
    let ((hP0, g0E), (hP1, g1E), (hRm, rmapE)) ←
      (do pure (← elabSomePrf hP0S, ← elabSomePrf hP1S, ← elabSomePrf hRmS))
    let target ← instantiateMVars (← getMainTarget)
    let_expr TraceEquiv _ _ hInE hOutE _ := target.consumeMData
      | throwError "native_cecfd_seq: expected TraceEquiv goal, got {target}"
    let workCap ← parseWorkCap? wS? cecFdWorkCapDefault
    let emptyU8 := mkApp (mkConst ``List.nil [.zero]) (mkConst ``UInt8)
    let (sb0, sb1, outsE, h0, h1, hsb0, hPost) ← runExecCecFd 20 workCap a0E a1E rmE emptyU8
    (← getMainGoal).assign <| mkAppN (mkConst ``cecFdProveTraceEquivOfSized)
      #[a0E, a1E, rmE, g0E, g1E, rmapE, sb0, sb1, outsE, h0, h1,
        ← mkLenLt64 rmE, hP0, hP1, hRm, hInE, hOutE, hsb0, hPost]
  | `(tactic| native_cecfd_nonequiv $a0S $a1S $rmS $hS $hP0S $hP1S $hRmS $hPrS $[$wS?]?) =>
      withMainContext do
    let (a0E, a1E, rmE) ← (do pure (← elabU8List a0S, ← elabU8List a1S, ← elabU8List rmS))
    let hintsE ← elabU8List hS
    let ((hP0, g0E), (hP1, g1E)) ← (do pure (← elabSomePrf hP0S, ← elabSomePrf hP1S))
    let ((hRm, rmapE), (hPr, pE)) ← (do pure (← elabSomePrf hRmS, ← elabSomePrf hPrS))
    let workCap ← parseWorkCap? wS? cecFdWorkCapSmoke
    let (sb0, sb1, outsE, h0, h1, hsb0, hPost) ← runExecCecFd 10 workCap a0E a1E rmE hintsE
    (← getMainGoal).assign <| mkAppN (mkConst ``cecFdProveMiterNonEquivOfSized)
      #[a0E, a1E, rmE, g0E, g1E, rmapE, pE, sb0, sb1, outsE, h0, h1,
        ← mkLenLt64 rmE, hP0, hP1, hRm, hPr, hsb0, hPost]
end

/-- info: 'NativeCecFdDemo.cecFdProveTraceEquivOfSized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFdProveTraceEquivOfSized
/-- info: 'NativeCecFdDemo.cecFdProveMiterNonEquivOfSized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFdProveMiterNonEquivOfSized

end NativeCecFdDemo
