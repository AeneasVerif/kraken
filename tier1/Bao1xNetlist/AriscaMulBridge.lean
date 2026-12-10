/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.AriscaBridge
public import LeanQbe.T.Native.ExecConfig
public import Tier1.PostKit
public import LeanQbeAttest
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.AriscaBridge
meta import LeanQbe.T.Examples.Native.AriscaWasm
meta import LeanQbe.T.Examples.Cec.Seq.Aiger

/-!
# Tier-1 `shippedAriscaProc` `runExec` / `runExecBatch` Combinators & Tactics (`AriscaMulBridge`)

Thin Tier-1 `MetaM` runners and tactics (`jit_arisca_aig_pair`, `jit_arisca_aig_pairs`) over the
pure `<= std3` Tier-0 theorem core
[`LeanQbe.T.Examples.Quartz.Bao1x.Netlist.AriscaBridge`](../../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/AriscaBridge.lean).
-/

set_option autoImplicit false

namespace AriscaMulBridge

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Native.AriscaWasm
open AriscaBridge

public section

export AriscaBridge (
  shippedAriscaProc shippedAriscaProcTier0 shippedAriscaProcTier1 shippedAriscaProcTier2
  rightLitNode emitVarTableAux emitPiNodesAux emitGateNodesAux emitOutChainAux
  encodeAigPairToBvp1 bvp1WordsSized AttestedBvp1PairPack assignOfBoolEnv
  evalComb_eq_of_encodeAigPairToBvp1_unsat aigPair_evalComb_eq_of_ariscaWasmPost
  attestedBvp1PairPack_of_ariscaWasmPost
  mulStage1_uncond_equiv_of_lanes_and_shell mulStage1_evalComb_congr_of_lanes_and_shell
)

end

/-! ## 5. Reusable `runExec` / `runExecBatch` Meta Combinators & Tactics -/

meta section

/-- Fast `O(N)` `ByteArray` encoder matching `BVProgInit.wordsToBytesLE` byte-for-byte (for
`LeanQbe.Attest.runExec` / `runExecBatch` dispatch in `MetaM`). -/
public def wordsToByteArrayLE (ws : List Nat) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity (4 * ws.length)
  for w in ws do
    ba := ba.push (UInt8.ofNat (w &&& 0xFF))
    ba := ba.push (UInt8.ofNat ((w >>> 8) &&& 0xFF))
    ba := ba.push (UInt8.ofNat ((w >>> 16) &&& 0xFF))
    ba := ba.push (UInt8.ofNat ((w >>> 24) &&& 0xFF))
  return ba

/-- Extract `(sb, outsE)` from an `ariscaWasmPost (sizedInputs #[sb]) ⟨rc, outsE⟩` proof. -/
public def destructAriscaWasmPost (hPost : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let parts ← Tier1.PostKit.destructNativePost hPost 1
  return (parts.inSbs[0]!, parts.outsE)

/-- Run a parallel batch of `BVP1` ByteArrays through `LeanQbe.Attest.runExecBatch` on
`shippedAriscaProc wmemCap workCap`, asserting every call achieves `expectedRcs[i]` (default `20`).
-/
public def runExecBatchArisca (wmemCap workCap : Nat) (batch : Array ByteArray)
    (expectedRcs : Array UInt64 := Array.replicate batch.size 20)
    (cfg : ExecConfig := {}) : MetaM (Array (ExecResult × Lean.Expr)) := do
  let procE := mkApp2 (mkConst ``shippedAriscaProc) (mkNatLit wmemCap) (mkNatLit workCap)
  let rawBatch := batch.map fun bvp => #[bvp]
  let outs ← LeanQbe.Attest.runExecBatch procE rawBatch cfg
  for i in [0:outs.size] do
    let (res, _) := outs[i]!
    let want := expectedRcs.getD i 20
    unless res.rc == want do
      throwError "bao1x_arisca: batch lane #{i} returned rc={res.rc}, expected rc={want}"
  return outs

/-- Run a single `BVP1` ByteArray through `LeanQbe.Attest.runExec` on `shippedAriscaProc`. -/
public def runExecAriscaSingle (wmemCap workCap : Nat) (bvpBA : ByteArray)
    (wantRc : UInt64 := 20) (cfg : ExecConfig := {}) : MetaM (ExecResult × Lean.Expr) := do
  let res ← runExecBatchArisca wmemCap workCap #[bvpBA] #[wantRc] cfg
  return res[0]!

private def evalOptNatK (stx? : Option Syntax) (defaultVal : Nat) : TacticM Nat := do
  match stx? with
  | none => return defaultVal
  | some stx =>
    let e ← Elab.Term.elabTerm stx (some (mkConst ``Nat))
    if let some n := e.consumeMData.rawNatLit? then return n
    match Kernel.whnf (← getEnv) {} e with
    | .ok w =>
      let some n := w.consumeMData.rawNatLit?
        | throwError "bao1x_arisca: expected Nat literal, got{indentExpr w}"
      return n
    | .error _ => throwError "bao1x_arisca: kernel reduction failed on{indentExpr e}"

private partial def evalWordListK (e : Lean.Expr) : MetaM (List Nat) := do
  let w ← whnf e
  match w.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, hd, tl]) =>
    let some n := (← whnf hd).consumeMData.rawNatLit?
      | throwError "bao1x_arisca: expected Nat literal word, got{indentExpr hd}"
    return n :: (← evalWordListK tl)
  | _ => throwError "bao1x_arisca: expected concrete `List Nat`, got{indentExpr w}"

private partial def unpackPairListExpr (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let w ← whnf e
  match w.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return #[]
  | (``List.cons, #[_, hd, tl]) => return #[hd] ++ (← unpackPairListExpr tl)
  | _ => throwError "bao1x_arisca: expected concrete list of pairs, got{indentExpr w}"

private def mkAriscaPairProof (gAE gBE hWfA hWfB wsE hPost : Lean.Expr) : MetaM Lean.Expr := do
  let (sbE, outsE) ← destructAriscaWasmPost hPost
  let_expr SizedBytes.mk _ nE := sbE.consumeMData
    | throwError "bao1x_arisca: expected SizedBytes.mk, got{indentExpr sbE}"
  let listNatTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let optListTy := mkApp (mkConst ``Option [.zero]) listNatTy
  let someWs := mkApp2 (mkConst ``Option.some [.zero]) listNatTy wsE
  let hEnc := mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) optListTy
      (mkApp2 (mkConst ``encodeAigPairToBvp1) gAE gBE) someWs)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) optListTy someWs)
  let hNat := mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat)
      (mkApp (mkConst ``bvWordsEncodeSplit) wsE) nE)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) nE)
  return mkAppN (mkConst ``aigPair_evalComb_eq_of_ariscaWasmPost)
    #[gAE, gBE, hWfA, hWfB, wsE, nE, outsE, hEnc, hNat, hPost]

private partial def mkListMemAt (elemTy hd : Lean.Expr) (k : Nat) (lst : Lean.Expr) :
    MetaM Lean.Expr := do
  let lw ← whnf lst
  match lw.consumeMData.getAppFnArgs with
  | (``List.cons, #[_, h0, t0]) =>
    if k == 0 then mkAppOptM ``List.mem_cons_self #[some elemTy, some h0, some t0]
    else
      let sub ← mkListMemAt elemTy hd (k - 1) t0
      mkAppOptM ``List.mem_cons_of_mem #[some elemTy, some h0, some hd, some t0, some sub]
  | _ => throwError "jit_arisca_aig_pairs: internal list mismatch"

end

public section

/-- Prove `∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv` for well-formed combinational
(`L = 0`) AIGs `(gA, gB)` via `LeanQbe.Attest.runExec (shippedAriscaProc wmemCap workCap)`. -/
syntax "jit_arisca_aig_pair" ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max (ppSpace term:max ppSpace term:max)? : tactic

/-- Prove `∀ p ∈ pairs, ∀ iv : Nat → Bool, p.1.evalComb iv = p.2.evalComb iv` by dispatching all
combinational AIG pairs concurrently in one `LeanQbe.Attest.runExecBatch` call over
`shippedAriscaProc wmemCap workCap`. -/
syntax "jit_arisca_aig_pairs" ppSpace term:max ppSpace term:max
  (ppSpace term:max ppSpace term:max)? : tactic

end

elab_rules : tactic
  | `(tactic| jit_arisca_aig_pair $gAS $gBS $hWfAS $hWfBS $[$wmS? $wkS?]?) => withMainContext do
    let gAE ← Elab.Term.elabTerm gAS (some (mkConst ``AigerSeq))
    let gBE ← Elab.Term.elabTerm gBS (some (mkConst ``AigerSeq))
    let hWfA ← Elab.Term.elabTerm hWfAS none
    let hWfB ← Elab.Term.elabTerm hWfBS none
    let wmemCap ← evalOptNatK wmS? tier1WmemCap
    let workCap ← evalOptNatK wkS? tier1WorkCap
    let encE := mkApp2 (mkConst ``encodeAigPairToBvp1) gAE gBE
    let encW ← whnf encE
    let_expr Option.some _ wsE := encW.consumeMData
      | throwError "jit_arisca_aig_pair: `encodeAigPairToBvp1` returned `none`"
    let ws ← evalWordListK wsE
    let bvpBA := wordsToByteArrayLE ws
    let (_, hPost) ← runExecAriscaSingle wmemCap workCap bvpBA 20
    let prf ← mkAriscaPairProof gAE gBE hWfA hWfB wsE hPost
    (← getMainGoal).assign prf

  | `(tactic| jit_arisca_aig_pairs $pairsS $hWfsS $[$wmS? $wkS?]?) => withMainContext do
    let pairTy ← mkAppM ``Prod #[mkConst ``AigerSeq, mkConst ``AigerSeq]
    let pairsE ← Elab.Term.elabTerm pairsS (some (mkApp (mkConst ``List [.zero]) pairTy))
    let hWfs ← Elab.Term.elabTerm hWfsS none
    let wmemCap ← evalOptNatK wmS? tier1WmemCap
    let workCap ← evalOptNatK wkS? tier1WorkCap
    let elemExprs ← unpackPairListExpr pairsE
    if elemExprs.isEmpty then throwError "jit_arisca_aig_pairs: empty pair list"
    let mut info : Array (Lean.Expr × Lean.Expr × Lean.Expr) := Array.mkEmpty elemExprs.size
    let mut batch : Array ByteArray := Array.mkEmpty elemExprs.size
    for pE in elemExprs do
      let gAE ← mkAppM ``Prod.fst #[pE]
      let gBE ← mkAppM ``Prod.snd #[pE]
      let encW ← whnf (mkApp2 (mkConst ``encodeAigPairToBvp1) gAE gBE)
      let_expr Option.some _ wsE := encW.consumeMData
        | throwError "jit_arisca_aig_pairs: `encodeAigPairToBvp1` returned `none`"
      let ws ← evalWordListK wsE
      info := info.push (gAE, gBE, wsE)
      batch := batch.push (wordsToByteArrayLE ws)
    let results ← runExecBatchArisca wmemCap workCap batch (Array.replicate elemExprs.size 20)
    let mut prfs : Array Lean.Expr := Array.mkEmpty elemExprs.size
    for idx in [0:elemExprs.size] do
      let hd := elemExprs[idx]!
      let (gAE, gBE, wsE) := info[idx]!
      let (_, hPost) := results[idx]!
      let hMem ← mkListMemAt pairTy hd idx pairsE
      let wfAt ← mkAppM ``And.left #[mkApp2 hWfs hd hMem]
      let wfBt ← mkAppM ``And.right #[mkApp2 hWfs hd hMem]
      prfs := prfs.push (← mkAriscaPairProof gAE gBE wfAt wfBt wsE hPost)
    let allPrf ← Tier1.PostKit.buildListForallMem pairTy elemExprs prfs (fun qF => do
      let q1 ← mkAppM ``Prod.fst #[qF]
      let q2 ← mkAppM ``Prod.snd #[qF]
      let ivTy ← mkArrow (mkConst ``Nat) (mkConst ``Bool)
      withLocalDeclD `iv ivTy fun ivF => do
        mkForallFVars #[ivF] (← mkEq (mkApp2 (mkConst ``AigerSeq.evalComb) q1 ivF)
          (mkApp2 (mkConst ``AigerSeq.evalComb) q2 ivF))) pairsE
    (← getMainGoal).assign allPrf


end AriscaMulBridge
