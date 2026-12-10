/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore
public import Tier1.PostKit
public import LeanQbeAttest
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore
meta import LeanQbe.T.Examples.Native.CecFrontDoorProc
meta import LeanQbe.T.Examples.Cec.Seq.StepMiter
meta import LeanQbe.T.Examples.Cec.ShardCover
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
meta import LeanQbe.T.Examples.Cec.Netlist.SeqBridge

/-!
# Tier-1 JIT-Attested CEC Meta Combinators & Tactics (`JitCecCore`)

Thin Tier-1 `LeanQbe.Attest.runExec` / `runExecBatch` meta combinators and tactics (`jit_cecfd_*`)
over the pure `<= std3` Tier-0 theorem core
[`LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore`](../../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CecCore.lean).
-/

set_option autoImplicit false

namespace JitCecCore

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCover
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open CecCore

public section

export CecCore (
  encodeFdPairPackSized encodeFdPairPackAigerSized encodeFdPairPackCombAigerSized
  chunkLeftAiger chunkRightAiger checkChunksCover checkChunkBounds
  elabNetStep aigerNetStep RMapMatchesPerm idPermRMap trimProbCoi
  encodeFdPairPackSized_valid toList_encodeFdPairPackSized
  toList_encodeFdPairPackAigerSized toList_encodeFdPairPackCombAigerSized
  encodeAigerSeq_len_eq chunkLeftAiger_wf chunkRightAiger_wf
  miterEquiv_of_chunkEvalComb miterEquiv_of_chunkCecFdPost
  checkChunkBounds_sound checkChunksCover_sound
  miterEquiv_of_chunks_checked miterEquiv_of_coi_shards
  evalComb_eq_of_aigerCecFdPost seqTraceEquiv_of_aigerCecFdPost
  miterNonEquiv_of_aigerCecFdPost quartzComb_eq_elabNetlist_of_cecFdPost
  quartzSeq_traceEquiv_elabNetlist_of_miterEquiv
  quartzSeq_traceEquiv_elabNetlist_unmasked_of_miterEquiv
  quartzSeq_traceEquiv_elabNetlist_of_cecFdPost
  singleStepEquiv_aiger_of_miterEquiv
  quartzSeq_bvTraceEquiv_aiger_of_miterEquiv
  quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv
  idPermRMap_matches miterEquiv_of_combStepMiter_evalComb
  AttestedCombShardPack attestedCombShardPack_of_cecFdPost
  SiliconFrontEndLoweringWitness silicon_traceEquiv_of_attested_shards
  quartzSeq_bvTraceEquiv_elabNetlist_of_trim_cover
)

end

/-! ## 5. Reusable `runExec` / `runExecBatch` Meta Combinators & Tactics -/

meta section

/-- Evaluate a `SizedBytes`-typed Lean expression to a `ByteArray` in the kernel. -/
public def evalSizedBytesK (sbE : Lean.Expr) : MetaM ByteArray := do
  let nExpr := mkApp (mkConst ``SizedBytes.n) sbE
  match Kernel.whnf (← getEnv) {} nExpr with
  | .ok w =>
    let some n := w.consumeMData.rawNatLit?
      | throwError "bao1x_jit_cec: expected Nat literal from SizedBytes.n, got{indentExpr w}"
    return decodeByteArray n
  | .error _ => throwError "bao1x_jit_cec: kernel reduction failed on{indentExpr sbE}"

/-- Evaluate a `Nat`-typed Lean expression in the kernel. -/
public def evalNatK (e : Lean.Expr) : MetaM Nat := do
  if let some n := e.consumeMData.rawNatLit? then return n
  match Kernel.whnf (← getEnv) {} e with
  | .ok w =>
    let some n := w.consumeMData.rawNatLit?
      | throwError "bao1x_jit_cec: expected Nat literal, got{indentExpr w}"
    return n
  | .error _ => throwError "bao1x_jit_cec: kernel reduction failed on{indentExpr e}"

/-- Build an `O(N)` `ByteArray` `FDP1` pack directly from in-memory `(g0, g1, rm)` (for fast
live-silicon `runExecBatch` dispatch without kernel `List UInt8` encoding). -/
public def fastEncodeFdPairPackBA (g0 g1 : AigerSeq) (rm : RMap) : ByteArray :=
  let a0 := fastEncodeAigerSeqBA g0
  let a1 := fastEncodeAigerSeqBA g1
  let rmBA := if rm.entries.isEmpty && rm.piConsts.isEmpty then ByteArray.empty
              else fastEncodeRMapBA rm
  SeqBridge.fastEncodeFdPairPackBA a0 a1 rmBA

/-- Extract `(sb0, sb1, outsE)` from a `cecFdPost (sizedInputs #[sb0, sb1]) ⟨rc, outsE⟩` proof. -/
public def destructCecFdPost (hPost : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let parts ← Tier1.PostKit.destructNativePost hPost 2
  return (parts.inSbs[0]!, parts.inSbs[1]!, parts.outsE)

/-- Run a parallel batch of `(FDP1 pack, hints)` checks through `LeanQbe.Attest.runExecBatch`
over `cecFdProc workCap`, asserting every call achieves `expectedRcs[i]` via native execution. -/
public def runExecBatchCecFd (workCap : Nat) (batch : Array (ByteArray × ByteArray))
    (expectedRcs : Array UInt64) (cfg : ExecConfig := {}) :
    MetaM (Array (ExecResult × Lean.Expr)) := do
  let procE := mkApp (mkConst ``cecFdProc) (mkNatLit workCap)
  let rawBatch := batch.map fun (pack, hints) => #[pack, hints]
  let outs ← LeanQbe.Attest.runExecBatch procE rawBatch cfg
  for i in [0:outs.size] do
    let (res, _) := outs[i]!
    let want := expectedRcs.getD i 20
    unless res.rc == want do
      throwError "bao1x_jit_cec: batch shard #{i} returned rc={res.rc}, expected rc={want}"
  return outs

/-- Run a single `(FDP1 pack, hints)` check through `LeanQbe.Attest.runExec` over `cecFdProc`. -/
public def runExecCecFdSingle (workCap : Nat) (packBA hintsBA : ByteArray)
    (wantRc : UInt64 := 20) (cfg : ExecConfig := {}) : MetaM (ExecResult × Lean.Expr) := do
  let res ← runExecBatchCecFd workCap #[(packBA, hintsBA)] #[wantRc] cfg
  return res[0]!

private def mkBoolTrueRefl (e : Lean.Expr) : Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) e (mkConst ``Bool.true)

private def mkNatLtDecide (lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  mkDecideProof (← mkLt lhs rhs)

private def mkNatLeDecide (lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  mkDecideProof (← mkLe lhs rhs)

private def parseOptWorkCap (stx? : Option Syntax) (defaultCap : Nat) : TacticM Nat := do
  match stx? with
  | some stx => evalNatK (← Elab.Term.elabTerm stx (some (mkConst ``Nat)))
  | none => return defaultCap

/-- Unpack a concrete `List α` expression into an `Array Lean.Expr` of its elements. -/
private partial def unpackListExpr (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let w ← whnf e
  match w.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return #[]
  | (``List.cons, #[_, hd, tl]) => return #[hd] ++ (← unpackListExpr tl)
  | _ => throwError "bao1x_jit_cec: expected concrete list, got{indentExpr w}"

/-- Audit a list of theorem names in the current environment, verifying each is safe and uses
strictly `<= std3` + at least `minObs` pinned execution-observation axioms (`_native_obs` when
native x86-64/arm64 realization is loaded, or `_interp_obs` under `LEANQBE_NATIVE_HOST=none`;
`0` unpinned/custom axioms). -/
public def auditStd3PlusNativeObs (thms : List Name) (minObs : Nat := 1) : MetaM Unit := do
  let env ← getEnv
  let imgs ← LeanQbe.Attest.loadedImages
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
  let isExpectedObs (n : Name) : Bool := if imgs > 0 then isNatObs n else isIntObs n
  for thm in thms do
    let some ci := env.find? thm | throwError "auditStd3PlusNativeObs: missing theorem {thm}"
    if ci.isUnsafe then throwError "auditStd3PlusNativeObs: {thm} is unsafe"
    let axs ← collectAxioms thm
    let nObs := (axs.filter isExpectedObs).size
    unless nObs ≥ minObs do
      throwError
        "auditStd3PlusNativeObs: {thm} expected ≥{minObs} obs axioms (imgs={imgs}), got {axs}"
    for ax in axs do
      unless isExpectedObs ax || LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "auditStd3PlusNativeObs: {thm} has unexpected axiom {ax}"

end

/-! ## 6. Tactic Surface (`jit_cecfd_comb`, `jit_cecfd_seq`, `jit_cecfd_shard`,
    `jit_cecfd_shards`, `jit_cecfd_trim_shards`, `jit_cecfd_nonequiv`) -/

public section

/-- Prove `∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv` (for well-formed `L = 0` `AigerSeq`s)
via `LeanQbe.Attest.runExec (cecFdProc workCap)`. -/
syntax "jit_cecfd_comb" ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic

/-- Prove `Cec.Seq.TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts) ...`
via `LeanQbe.Attest.runExec (cecFdProc workCap)`. -/
syntax "jit_cecfd_seq" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic

/-- Prove `MiterEquiv ⟨g, chunk⟩` via `LeanQbe.Attest.runExec (cecFdProc workCap)`. -/
syntax "jit_cecfd_shard" ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic

/-- Prove `MiterEquiv ⟨g, outs⟩` by dispatching all chunks in `chunks` in parallel via
`LeanQbe.Attest.runExecBatch (cecFdProc workCap)` and stitching via
`StepMiter.shard_equiv_of_chunks`. -/
syntax "jit_cecfd_shards" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max (ppSpace term:max)? : tactic

/-- Prove `MiterEquiv p.toMiter` by dispatching COI-trimmed shards `(sub, origIdx, outIdxs)`
in parallel via `LeanQbe.Attest.runExecBatch (cecFdProc workCap)`, checking `checkMaskCover` +
`checkTrimWitness` in the kernel, and stitching via `ShardCover.MiterEquiv.of_trim_cover`. -/
syntax "jit_cecfd_trim_shards" ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic

/-- Prove `MiterNonEquiv p.toMiter` (`rc = 10#64`) via `LeanQbe.Attest.runExec cecFdProc`. -/
syntax "jit_cecfd_nonequiv" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic

end

elab_rules : tactic
  | `(tactic| jit_cecfd_comb $g0S $g1S $hWf0S $hWf1S $[$wS?]?) => withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let hWf0 ← Elab.Term.elabTerm hWf0S none
    let hWf1 ← Elab.Term.elabTerm hWf1S none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) g0E g1E
    let packBA ← evalSizedBytesK packSbE
    let (_, hPost) ← runExecCecFdSingle workCap packBA ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let hL0 := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit 0)
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g0E)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g1E)) p64
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    let full := mkAppN (mkConst ``evalComb_eq_of_aigerCecFdPost)
      #[g0E, g1E, sb0, sb1, outsE, hWf0, hWf1, hL0, hL0, hO0, hO1, h0, h1, hsb0, hPost]
    let prf ← mkAppM ``And.right #[← mkAppM ``And.right #[full]]
    (← getMainGoal).assign prf

  | `(tactic| jit_cecfd_seq $g0S $g1S $rmS $hWf0S $hWf1S $hRmS $[$wS?]?) => withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let rmE ← Elab.Term.elabTerm rmS (some (mkConst ``RMap))
    let hWf0 ← Elab.Term.elabTerm hWf0S none
    let hWf1 ← Elab.Term.elabTerm hWf1S none
    let hRm ← Elab.Term.elabTerm hRmS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp3 (mkConst ``encodeFdPairPackAigerSized) g0E g1E rmE
    let packBA ← evalSizedBytesK packSbE
    let (_, hPost) ← runExecCecFdSingle workCap packBA ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let hNP ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``RMap.piConsts) rmE]) p32
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g0E)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g1E)) p64
    let h2 ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``encodeRMapFull) rmE]) p64
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    let fdRes := mkAppN (mkConst ``seqTraceEquiv_of_aigerCecFdPost)
      #[g0E, g1E, rmE, sb0, sb1, outsE, hWf0, hWf1, hRm, hO0, hO1, hNP, h0, h1, h2, hsb0, hPost]
    let target ← instantiateMVars (← getMainTarget)
    let exIn ← mkAppM ``And.right #[← mkAppM ``And.right #[fdRes]]
    let hInTy ← mkEq (mkApp (mkConst ``AigerSeq.I) g1E) (mkApp (mkConst ``AigerSeq.I) g0E)
    let hOutTy ← mkEq (mkApp (mkConst ``AigerSeq.O) g1E) (mkApp (mkConst ``AigerSeq.O) g0E)
    let body ← withLocalDeclD `hIn hInTy fun hInF => do
      let exOutTy ← mkAppM ``Exists #[← withLocalDeclD `hOut hOutTy fun hOutF => do
        mkLambdaFVars #[hOutF] target]
      withLocalDeclD `hex exOutTy fun hexF => do
        let inner ← withLocalDeclD `hOut hOutTy fun hOutF =>
          withLocalDeclD `hTe target fun hTeF =>
            mkLambdaFVars #[hOutF, hTeF] hTeF
        let e2 ← mkAppM ``Exists.elim #[hexF, inner]
        mkLambdaFVars #[hInF, hexF] e2
    (← getMainGoal).assign (← mkAppM ``Exists.elim #[exIn, body])

  | `(tactic| jit_cecfd_shard $gS $chunkS $hWfS $[$wS?]?) => withMainContext do
    let gE ← Elab.Term.elabTerm gS (some (mkConst ``Aig))
    let pairTy ← mkAppM ``Prod #[mkConst ``UInt32, mkConst ``UInt32]
    let chunkE ← Elab.Term.elabTerm chunkS (some (mkApp (mkConst ``List [.zero]) pairTy))
    let hWf ← Elab.Term.elabTerm hWfS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let leftE := mkApp2 (mkConst ``chunkLeftAiger) gE chunkE
    let rightE := mkApp2 (mkConst ``chunkRightAiger) gE chunkE
    let packSbE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) leftE rightE
    let packBA ← evalSizedBytesK packSbE
    let (_, hPost) ← runExecCecFdSingle workCap packBA ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hM ← mkNatLeDecide (← mkAdd (mkApp (mkConst ``Aig.A) gE)
      (← mkAppM ``Array.size #[mkApp (mkConst ``Aig.nodes) gE])) (mkConst ``aigerMaxM)
    let hO ← mkNatLtDecide (← mkAppM ``List.length #[chunkE]) p32
    let hbd := mkApp3 (mkConst ``checkChunkBounds_sound) gE chunkE
      (mkBoolTrueRefl (mkApp2 (mkConst ``checkChunkBounds) gE chunkE))
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) leftE)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) rightE)) p64
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    (← getMainGoal).assign <| mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
      #[gE, chunkE, sb0, sb1, outsE, hWf, hM, hO, hbd, h0, h1, hsb0, hPost]

  | `(tactic| jit_cecfd_shards $gS $outsS $chunksS $hWfS $[$wS?]?) => withMainContext do
    let gE ← Elab.Term.elabTerm gS (some (mkConst ``Aig))
    let pairTy ← mkAppM ``Prod #[mkConst ``UInt32, mkConst ``UInt32]
    let listPairTy := mkApp (mkConst ``List [.zero]) pairTy
    let outsE ← Elab.Term.elabTerm outsS (some listPairTy)
    let chunksE ← Elab.Term.elabTerm chunksS (some (mkApp (mkConst ``List [.zero]) listPairTy))
    let hWf ← Elab.Term.elabTerm hWfS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let chunkExprs ← unpackListExpr chunksE
    if chunkExprs.isEmpty then throwError "jit_cecfd_shards: empty chunk list"
    let mut packExprs : Array (Lean.Expr × Lean.Expr × Lean.Expr) := Array.mkEmpty chunkExprs.size
    let mut batchBytes : Array (ByteArray × ByteArray) := Array.mkEmpty chunkExprs.size
    for cE in chunkExprs do
      let lE := mkApp2 (mkConst ``chunkLeftAiger) gE cE
      let rE := mkApp2 (mkConst ``chunkRightAiger) gE cE
      let pE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) lE rE
      let ba ← evalSizedBytesK pE
      packExprs := packExprs.push (lE, rE, pE)
      batchBytes := batchBytes.push (ba, ByteArray.empty)
    let results ← runExecBatchCecFd workCap batchBytes (Array.replicate chunkExprs.size 20)
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hM ← mkNatLeDecide (← mkAdd (mkApp (mkConst ``Aig.A) gE)
      (← mkAppM ``Array.size #[mkApp (mkConst ``Aig.nodes) gE])) (mkConst ``aigerMaxM)
    let mut shardPrfs : Array Lean.Expr := Array.mkEmpty chunkExprs.size
    for i in [0:chunkExprs.size] do
      let cE := chunkExprs[i]!
      let (lE, rE, pE) := packExprs[i]!
      let (_, hPost) := results[i]!
      let (sb0, sb1, oE) ← destructCecFdPost hPost
      let hO ← mkNatLtDecide (← mkAppM ``List.length #[cE]) p32
      let hbd := mkApp3 (mkConst ``checkChunkBounds_sound) gE cE
        (mkBoolTrueRefl (mkApp2 (mkConst ``checkChunkBounds) gE cE))
      let h0 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) lE)) p64
      let h1 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) rE)) p64
      let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 pE
      let prf := mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
        #[gE, cE, sb0, sb1, oE, hWf, hM, hO, hbd, h0, h1, hsb0, hPost]
      shardPrfs := shardPrfs.push prf
    let hAllShards ← Tier1.PostKit.buildListForallMem listPairTy chunkExprs shardPrfs
      (fun xF => pure (mkApp (mkConst ``MiterEquiv) (mkApp2 (mkConst ``CecMiter.mk) gE xF)))
      chunksE
    let hCov := mkBoolTrueRefl (mkApp2 (mkConst ``checkChunksCover) outsE chunksE)
    (← getMainGoal).assign <| mkAppN (mkConst ``miterEquiv_of_chunks_checked)
      #[gE, outsE, chunksE, hCov, hAllShards]

  | `(tactic| jit_cecfd_nonequiv $g0S $g1S $rmS $hintsS $hWf0S $hWf1S $hRmS $hProbS $[$wS?]?) =>
      withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let rmE ← Elab.Term.elabTerm rmS (some (mkConst ``RMap))
    let hintsE ← Elab.Term.elabTerm hintsS (some (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)))
    let hWf0 ← Elab.Term.elabTerm hWf0S none
    let hWf1 ← Elab.Term.elabTerm hWf1S none
    let hRm ← Elab.Term.elabTerm hRmS none
    let hProb ← Elab.Term.elabTerm hProbS none
    let hProbTy ← whnfR (← inferType hProb)
    let_expr Eq _ _ rhs := hProbTy.consumeMData
      | throwError "jit_cecfd_nonequiv: expected buildStepMiterProb equality"
    let_expr Option.some _ pE := rhs.consumeMData
      | throwError "jit_cecfd_nonequiv: expected `some p`"
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp3 (mkConst ``encodeFdPairPackAigerSized) g0E g1E rmE
    let packBA ← evalSizedBytesK packSbE
    let hintsBA ← evalSizedBytesK (mkApp (mkConst ``SizedBytes.ofList) hintsE)
    let (_, hPost) ← runExecCecFdSingle workCap packBA hintsBA 10
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let hNP ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``RMap.piConsts) rmE]) p32
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g0E)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g1E)) p64
    let h2 ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``encodeRMapFull) rmE]) p64
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    (← getMainGoal).assign <| mkAppN (mkConst ``miterNonEquiv_of_aigerCecFdPost)
      #[g0E, g1E, rmE, pE, sb0, sb1, outsE, hWf0, hWf1, hRm, hProb, hO0, hO1, hNP, h0, h1, h2,
        hsb0, hPost]

elab_rules : tactic
  | `(tactic| jit_cecfd_trim_shards $pS $shardsS $hOrigWfS $[$wS?]?) => withMainContext do
    let pE ← Elab.Term.elabTerm pS (some (mkConst ``CecProb))
    let natListTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    let shardElemTy ← mkAppM ``Prod #[mkConst ``CecProb, ← mkAppM ``Prod #[natListTy, natListTy]]
    let shardsE ← Elab.Term.elabTerm shardsS (some (mkApp (mkConst ``List [.zero]) shardElemTy))
    let hOrigWf ← Elab.Term.elabTerm hOrigWfS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let shardExprs ← unpackListExpr shardsE
    if shardExprs.isEmpty then throwError "jit_cecfd_trim_shards: empty shard list"
    let mut subInfo : Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) :=
      Array.mkEmpty shardExprs.size
    let mut batchBytes : Array (ByteArray × ByteArray) := Array.mkEmpty shardExprs.size
    for sE in shardExprs do
      let subProbE ← mkAppM ``Prod.fst #[sE]
      let gSubE := mkApp (mkConst ``CecProb.orig) subProbE
      let oSubE := mkApp (mkConst ``CecProb.outs) subProbE
      let lE := mkApp2 (mkConst ``chunkLeftAiger) gSubE oSubE
      let rE := mkApp2 (mkConst ``chunkRightAiger) gSubE oSubE
      let packE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) lE rE
      let ba ← evalSizedBytesK packE
      subInfo := subInfo.push (gSubE, oSubE, lE, rE, packE)
      batchBytes := batchBytes.push (ba, ByteArray.empty)
    let results ← runExecBatchCecFd workCap batchBytes (Array.replicate shardExprs.size 20)
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let mut shardPrfs : Array Lean.Expr := Array.mkEmpty shardExprs.size
    let mut trimPrfs : Array Lean.Expr := Array.mkEmpty shardExprs.size
    let pOrigE := mkApp (mkConst ``CecProb.orig) pE
    let pOutsE := mkApp (mkConst ``CecProb.outs) pE
    for i in [0:shardExprs.size] do
      let sE := shardExprs[i]!
      let (gSubE, oSubE, lE, rE, packE) := subInfo[i]!
      let (_, hPost) := results[i]!
      let (sb0, sb1, oE) ← destructCecFdPost hPost
      let hSubWf := mkApp2 (mkConst ``aigWf_of_checkAigWf) gSubE
        (mkBoolTrueRefl (mkApp (mkConst ``checkAigWf) gSubE))
      let hM ← mkNatLeDecide (← mkAdd (mkApp (mkConst ``Aig.A) gSubE)
        (← mkAppM ``Array.size #[mkApp (mkConst ``Aig.nodes) gSubE])) (mkConst ``aigerMaxM)
      let hO ← mkNatLtDecide (← mkAppM ``List.length #[oSubE]) p32
      let hbd := mkApp3 (mkConst ``checkChunkBounds_sound) gSubE oSubE
        (mkBoolTrueRefl (mkApp2 (mkConst ``checkChunkBounds) gSubE oSubE))
      let h0 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) lE)) p64
      let h1 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) rE)) p64
      let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packE
      let mPrf := mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
        #[gSubE, oSubE, sb0, sb1, oE, hSubWf, hM, hO, hbd, h0, h1, hsb0, hPost]
      shardPrfs := shardPrfs.push mPrf
      let subProbE ← mkAppM ``Prod.fst #[sE]
      let sndE ← mkAppM ``Prod.snd #[sE]
      let origIdxE ← mkAppM ``Prod.fst #[sndE]
      let outIdxsE ← mkAppM ``Prod.snd #[sndE]
      let tChk := mkAppN (mkConst ``checkTrimWitness)
        #[pOrigE, pOutsE, subProbE, origIdxE, outIdxsE]
      trimPrfs := trimPrfs.push (mkBoolTrueRefl tChk)
    let hTrimAll ← Tier1.PostKit.buildListForallMem shardElemTy shardExprs trimPrfs (fun sF => do
      let subProbE ← mkAppM ``Prod.fst #[sF]
      let sndE ← mkAppM ``Prod.snd #[sF]
      let origIdxE ← mkAppM ``Prod.fst #[sndE]
      let outIdxsE ← mkAppM ``Prod.snd #[sndE]
      mkEq (mkAppN (mkConst ``checkTrimWitness) #[pOrigE, pOutsE, subProbE, origIdxE, outIdxsE])
        (mkConst ``Bool.true)) shardsE
    let hMiterAll ← Tier1.PostKit.buildListForallMem shardElemTy shardExprs shardPrfs (fun sF => do
      let subProbE ← mkAppM ``Prod.fst #[sF]
      pure (mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) subProbE))) shardsE
    let outIdxsLam ← withLocalDeclD `s shardElemTy fun sF => do
      let sndE ← mkAppM ``Prod.snd #[sF]
      mkLambdaFVars #[sF] (← mkAppM ``Prod.snd #[sndE])
    let mappedIdxs ← mkAppM ``List.map #[outIdxsLam, shardsE]
    let mE := mkApp (mkConst ``CecProb.toMiter) pE
    let covChk := mkApp2 (mkConst ``checkMaskCover)
      (← mkAppM ``List.length #[mkApp (mkConst ``CecMiter.outs) mE]) mappedIdxs
    let hCov := mkBoolTrueRefl covChk
    (← getMainGoal).assign <| mkAppN (mkConst ``MiterEquiv.of_trim_cover)
      #[mE, hOrigWf, shardsE, hCov, hTrimAll, hMiterAll]


end JitCecCore
