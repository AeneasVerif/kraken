/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.EncodeSound
public import LeanQbe.T.Examples.Sundance.Tactic.DatatypeSound
public import LeanQbe.T.Examples.Sundance.Tactic.Extends
public import LeanQbe.T.Examples.Sundance.Tactic.ExtendsDecode
public import LeanQbe.T.Examples.Sundance.Tactic.RefuteWireBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Unified `CheckCoreExt` Refutation Bridge for `by sundance` (`RefuteCheckCoreExt.lean`)

Connects `by sundance`'s reified DAG encoder (`encode g`, `encode_sound`), wire bridge
(`RefuteWireBridge.lean`), and prefix-extension check (`probExtends`, `decodeProbNat?`,
`checkProbPrefixNat`) to the unified `CheckCoreExt` SMT proof checker
(`checkCoreExtSundanceProc`, `checkCoreExtSundancePost`, `Prob.UnsatDt`):

1. **`encode_tacticWf` & semantic bridge**: every model `M` of `evalProb p` (`encode g = some p`)
   is a model of `q.toProb` in `Cpc.CheckCore.Proofs.DagBridges` whenever `probExtends p q = true`
   and `q.lemmas = #[]`, so `q.toProb.UnsatDt → SundanceUnsat p`.
2. **`checkCoreExt_refute`, `checkCoreExt_refute_sized`, & `checkCoreExt_refute_prefix_sized`**
   (`<= std3`, `#assert_std3` audited): kernel-fast `SizedBytes` refutation soundness over
   `checkCoreExtSundanceProc` (`O(|p| log |p|)` prefix-only via `checkProbPrefixExtNat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- Kernel check for the unified `CheckCoreExt` Sundance checker: `bytes` decodes to a lemma-free
problem extending `encode g`. -/
def checkProbExt (g : Goal) (bytes : List UInt8) : Bool :=
  match encode g, decodeProbBytes? bytes with
  | some p, some q => probExtends p q && q.lemmas.toList.isEmpty
  | _, _ => false

/-- `checkProbExt g (SizedBytes.toList ⟨len, n⟩)`, decoding from `n` via `decodeProbNat?`. -/
def checkProbExtNat (g : Goal) (len n : Nat) : Bool :=
  match encode g, decodeProbNat? len n with
  | some p, some q => probExtends p q && q.lemmas.toList.isEmpty
  | _, _ => false

/-- `O(|p| log |p|)` prefix-only kernel check for `checkCoreExtSundanceProc`: encodes `g` to `p`
and verifies `p`'s prefix, header, and lemma emptiness directly from `(len, n)` without
decoding solver-appended `q` sections. -/
def checkProbPrefixExtNat (g : Goal) (len n : Nat) : Bool :=
  match encode g with
  | some p => checkProbPrefixNat p len n
  | none => false

end -- @[expose] public section

public section

theorem checkProbExtNat_eq (g : Goal) (len n : Nat) :
    checkProbExtNat g len n = checkProbExt g (SizedBytes.toList ⟨len, n⟩) := by
  simp only [checkProbExtNat, checkProbExt, decodeProbNat?_eq]

/-- Exact wire agreement between `Cpc.Wire.splitIn0` and `Sundance.Ref.decodeProbBytes?`:
when both succeed on `bs`, `rom = []` and `p = q.toProb`. -/
theorem splitIn0_eq_decodeProbBytes? {bs : List UInt8} {p : Prob} {rom : List UInt8}
    {q : SundanceProb}
    (hsp : splitIn0 bs = some (p, rom)) (hdec : decodeProbBytes? bs = some q) :
    p = q.toProb ∧ rom = [] := by
  obtain ⟨_, _, hoT, hcat, _, hHdrDec, hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec,
    hAssertsDec, hLemmasDec, hDtDec⟩ := splitIn0_decode_sections hsp
  subst hcat
  unfold decodeProbBytes? at hdec
  simp only [bind, Option.bind, hHdrDec, ProbHeader.ofWords?_toWords] at hdec
  split at hdec
  · cases hdec
  · split at hdec
    · cases hdec
    · split at hdec
      · cases hdec
      · rename_i hLenEq
        simp only [bne_iff_ne, ne_eq, Classical.not_not, List.length_append, ← hoT] at hLenEq
        have hrom : rom = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec, hAssertsDec,
          hLemmasDec, hDtDec] at hdec
        cases hdt : decodeDtTable? p.dt with
        | none => rw [hdt] at hdec; cases hdec
        | some dts =>
          rw [hdt] at hdec
          simp only [Option.some.injEq] at hdec
          subst hdec
          exact ⟨rfl, hrom⟩

/-! ## 1. Semantic Transfer from `Prob.UnsatDt` to `SundanceUnsat` on Encoded Goals -/

/-- Unary `NodeOp`s emitted by `encode g` (`ArityCode.inline1`). -/
@[expose] def isTacticUnaryOp : NodeOp → Bool
  | .not | .intNegOp | .bvnot | .bvneg => true
  | _ => false

/-- Binary non-indexed `NodeOp`s emitted by `encode g` (`ArityCode.inline2`). -/
@[expose] def isTacticBinaryOp : NodeOp → Bool
  | .and | .or | .implies | .eq
  | .intAdd | .intSub | .intMul | .intLe | .intLt
  | .bvand | .bvor | .bvxor | .bvadd | .bvsub | .bvmul
  | .bvudiv | .bvurem | .bvsdiv | .bvsrem | .bvsmod
  | .bvshl | .bvlshr | .bvashr | .bvconcat
  | .bvult | .bvule | .bvslt | .bvsle => true
  | _ => false

/-- Literal `NodeOp`s emitted by `encode g` (`ArityCode.literal`). -/
@[expose] def isTacticLitOp : NodeOp → Bool
  | .intPos | .intNeg | .bvLit => true
  | _ => false

/-- Pooled `NodeOp`s emitted by `encode g` (`ArityCode.pooled`). -/
@[expose] def isTacticPooledOp : NodeOp → Bool
  | .ite => true
  | _ => false

/-- Node-level structural invariant for every node emitted by `encode g`. -/
@[expose] def TacticNodeOk (r : NodeRec) : Prop :=
  (r.ar = .pooled → ∃ op, NodeOp.ofUInt16? r.op = some op ∧ isTacticPooledOp op = true) ∧
  (r.ar = .symApp → NodeOp.ofUInt16? r.op = some .symApp ∧ 2 ≤ r.a1.toNat) ∧
  (r.ar = .inline1 → ∃ op, NodeOp.ofUInt16? r.op = some op ∧ isTacticUnaryOp op = true) ∧
  (r.ar = .inline2 → ∃ op, NodeOp.ofUInt16? r.op = some op ∧ isTacticBinaryOp op = true) ∧
  (r.ar = .literal → ∃ op, NodeOp.ofUInt16? r.op = some op ∧ isTacticLitOp op = true)

private theorem tacticBinaryOp_not_dt_or_idx {op : NodeOp} (h : isTacticBinaryOp op = true) :
    (op == .dtTester) = false ∧ isIndexedInline2Op op = false := by
  cases op <;> first | contradiction | decide

/-- The `forall` node `r` at index `j` of `p` (children `[x₁, …, xₙ, body]`) has earlier children
and is asserted. -/
@[expose] def TacticForallAt (p : SundanceProb) (j : Nat) (r : NodeRec) : Prop :=
  2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ p.pool.size ∧
    (∀ t < r.a1.toNat, ((p.pool[r.a0.toNat + t]?).getD 0).toNat < j) ∧
    ∃ a ∈ p.asserts.toList, a.toNat = j

/-- Structural invariants satisfied by every `SundanceProb` produced by `encode g`. -/
structure TacticProbWf (nU : Nat) (bvs ds : List Nat) (p : SundanceProb) : Prop where
  tab : BvTabOk nU bvs
  sorts : p.sorts = mkSorts nU bvs ds
  nodesOk : ∀ r ∈ p.nodes.toList,
    TacticNodeOk r ∨ (r.ar = .pooled ∧ NodeOp.ofUInt16? r.op = some .forallOp)
  forallOk : ∀ j r, p.nodes[j]? = some r → r.ar = .pooled →
    NodeOp.ofUInt16? r.op = some .forallOp → TacticForallAt p j r

private def EncStateWf (st : EncState) : Prop :=
  (∀ e ∈ st.symsR, e.symRec.kind = .funSym) ∧
  (∀ r ∈ st.nodesR, TacticNodeOk r)

private theorem tacticNodeOk_inline0 (op : NodeOp) (s : Srt) (nU : Nat := 0)
    (bvs : List Nat := []) :
    TacticNodeOk (mkNodeRec op .inline0 0 0 s nU bvs) := by
  simp [TacticNodeOk, mkNodeRec]

private theorem tacticNodeOk_symRef (a0 : Nat) (s : Srt) (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec .symRef .symRef a0 0 s nU bvs) := by
  simp [TacticNodeOk, mkNodeRec]

private theorem tacticNodeOk_symApp (a0 n : Nat) (hn : 2 ≤ n) (h32 : n < 2 ^ 32) (s : Srt)
    (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec .symApp .symApp a0 n s nU bvs) := by
  refine ⟨by simp [mkNodeRec], ?_, by simp [mkNodeRec], by simp [mkNodeRec], by simp [mkNodeRec]⟩
  intro _
  simp only [mkNodeRec, NodeOp.ofUInt16?_toUInt16, UInt32.toNat_ofNat_of_lt' h32]
  exact ⟨trivial, hn⟩

private theorem tacticNodeOk_lit {op : NodeOp} (hop : isTacticLitOp op = true)
    (a0 a1 : Nat) (s : Srt) (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec op .literal a0 a1 s nU bvs) := by
  refine ⟨by simp [mkNodeRec], by simp [mkNodeRec], by simp [mkNodeRec], by simp [mkNodeRec], ?_⟩
  intro _
  exact ⟨op, by simp [mkNodeRec, NodeOp.ofUInt16?_toUInt16], hop⟩

private theorem tacticNodeOk_inline1 {op : NodeOp} (hop : isTacticUnaryOp op = true)
    (a0 : Nat) (s : Srt) (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec op .inline1 a0 0 s nU bvs) := by
  refine ⟨by simp [mkNodeRec], by simp [mkNodeRec], ?_, by simp [mkNodeRec], by simp [mkNodeRec]⟩
  intro _
  exact ⟨op, by simp [mkNodeRec, NodeOp.ofUInt16?_toUInt16], hop⟩

private theorem tacticNodeOk_inline2 {op : NodeOp} (hop : isTacticBinaryOp op = true)
    (a0 a1 : Nat) (s : Srt) (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec op .inline2 a0 a1 s nU bvs) := by
  refine ⟨by simp [mkNodeRec], by simp [mkNodeRec], by simp [mkNodeRec], ?_, by simp [mkNodeRec]⟩
  intro _
  exact ⟨op, by simp [mkNodeRec, NodeOp.ofUInt16?_toUInt16], hop⟩

private theorem tacticNodeOk_ite (a0 : Nat) (s : Srt) (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec .ite .pooled a0 3 s nU bvs) := by
  refine ⟨fun _ => ⟨.ite, ?_, rfl⟩, by simp [mkNodeRec], by simp [mkNodeRec],
    by simp [mkNodeRec], by simp [mkNodeRec]⟩
  simp [mkNodeRec, NodeOp.ofUInt16?_toUInt16]

private theorem encState_push_wf {st st' : EncState} {r : NodeRec}
    (h : st.push r = some st') (hwf : EncStateWf st) (hr : TacticNodeOk r) :
    EncStateWf st' := by
  cases st; simp only [EncState.push, withNat_eq] at h
  split at h
  · cases h
    refine ⟨hwf.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr
    · exact hwf.2 x hx
  · cases h

private theorem encState_addSym_wf {st st' : EncState} {src : SymSrc} {sig : FnSig}
    (hwf : EncStateWf st) (h : st.addSym src sig = some st') :
    EncStateWf st' := by
  cases st; simp only [EncState.addSym, withNat_eq] at h
  split at h
  · cases h
    refine ⟨fun e he => ?_, hwf.2⟩
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact hwf.1 e he
  · cases h

private theorem encState_pushLit_wf {st st' : EncState} {z : Int}
    (hwf : EncStateWf st) (h : st.pushLit z = some st') :
    EncStateWf st' := by
  cases st; simp only [EncState.pushLit] at h
  split at h
  · simp only [withNat_eq] at h
    split at h
    · exact encState_push_wf h hwf
        (tacticNodeOk_lit (by split <;> rfl) _ _ .int _ _)
    · cases h
  · cases h

private theorem encState_pushBvLit_wf {st st' : EncState} {w val : Nat}
    (hwf : EncStateWf st) (h : st.pushBvLit w val = some st') :
    EncStateWf st' := by
  cases st; simp only [EncState.pushBvLit] at h
  split at h
  · simp only [withNat_eq] at h
    split at h
    · exact encState_push_wf h hwf (tacticNodeOk_lit rfl _ _ (.bv w) _ _)
    · cases h
  · cases h

private theorem encState_pushApp_wf {st st' : EncState} {m : Nat} {ids : List Nat} {s : Srt}
    (hwf : EncStateWf st) (hne : 1 ≤ ids.length) (h : st.pushApp m ids s = some st') :
    EncStateWf st' := by
  cases st; simp only [EncState.pushApp, withNat_eq] at h
  split at h
  · rename_i hlt
    have h32 : ids.length + 1 < 2 ^ 32 := by unfold sizeBound at hlt; omega
    exact encState_push_wf h hwf (tacticNodeOk_symApp _ (ids.length + 1) (by omega) h32 s _ _)
  · cases h

private theorem encState_pushPooled_ite_wf {st st' : EncState} {ids : List Nat} {s : Srt}
    (hwf : EncStateWf st) (h3 : ids.length = 3) (h : st.pushPooled .ite ids s = some st') :
    EncStateWf st' := by
  cases st; simp only [EncState.pushPooled, withNat_eq] at h
  split at h
  · rw [h3] at h; exact encState_push_wf h hwf (tacticNodeOk_ite _ s _ _)
  · cases h

private theorem encState_addFuns_wf :
    ∀ {funs : List FnSig} {st st' : EncState} {f : Nat},
      EncStateWf st → st.addFuns f funs = some st' → EncStateWf st'
  | [], _, _, _, hwf, h => by cases h; exact hwf
  | _ :: _, _, _, _, hwf, h => by
    simp only [EncState.addFuns] at h
    split at h
    · exact encState_addFuns_wf (encState_addSym_wf hwf (by assumption)) h
    · cases h

private theorem encState_addLits_wf :
    ∀ {zs : List Int} {st st' : EncState},
      EncStateWf st → st.addLits zs = some st' → EncStateWf st'
  | [], _, _, hwf, h => by cases h; exact hwf
  | _ :: _, _, _, hwf, h => by
    simp only [EncState.addLits] at h
    split at h
    · exact encState_addLits_wf (encState_pushLit_wf hwf (by assumption)) h
    · cases h

private theorem encBvUn_wf {g : Goal} {L k w a : Nat} {st st' : EncState} {op : NodeOp}
    (hop : isTacticUnaryOp op = true) (hwf : EncStateWf st)
    (h : encBvUn g L st k op w a = some st') : EncStateWf st' := by
  simp only [encBvUn, EncState.push1] at h
  split at h
  · exact encState_push_wf h hwf (tacticNodeOk_inline1 hop _ _ _ _)
  · cases h

private theorem encBvBin_wf {g : Goal} {L k w a b : Nat} {st st' : EncState} {op : NodeOp}
    (hop : isTacticBinaryOp op = true) (hwf : EncStateWf st)
    (h : encBvBin g L st k op w a b = some st') : EncStateWf st' := by
  simp only [encBvBin, EncState.push2] at h
  split at h
  · exact encState_push_wf h hwf (tacticNodeOk_inline2 hop _ _ _ _ _)
  · cases h

private theorem encBvCmp_wf {g : Goal} {L k w a b : Nat} {st st' : EncState} {op : NodeOp}
    (hop : isTacticBinaryOp op = true) (hwf : EncStateWf st)
    (h : encBvCmp g L st k op w a b = some st') : EncStateWf st' := by
  simp only [encBvCmp, EncState.push2] at h
  split at h
  · exact encState_push_wf h hwf (tacticNodeOk_inline2 hop _ _ _ _ _)
  · cases h

private theorem encNode_wf {g : Goal} {L k : Nat} {st st' : EncState} {nd : Node}
    (hwf : EncStateWf st) (h : encNode g L st k nd = some st') :
    EncStateWf st' := by
  cases nd with
  | atom s =>
    simp only [encNode] at h
    split at h
    · split at h
      · exact encState_push_wf h (encState_addSym_wf hwf (by assumption))
          (tacticNodeOk_symRef _ s _ _)
      · cases h
    · cases h
  | app f args =>
    simp only [encNode] at h
    split at h
    · split at h
      · cases args with
        | nil => exact encState_push_wf h hwf (tacticNodeOk_symRef _ _ _ _)
        | cons _ _ => exact encState_pushApp_wf hwf (by simp) h
      · cases h
    · cases h
  | tt | ff => cases h
  | not _ | neg _ =>
    simp only [encNode, EncState.push1] at h
    split at h
    · exact encState_push_wf h hwf (tacticNodeOk_inline1 rfl _ _ _ _)
    · cases h
  | and _ _ | or _ _ | imp _ _ | iff _ _ | eq _ _ _
  | add _ _ | sub _ _ | le _ _ | lt _ _ | bvconcat _ _ _ _ =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_push_wf h hwf (tacticNodeOk_inline2 rfl _ _ _ _ _)
    · cases h
  | intLit _ =>
    simp only [encNode] at h
    split at h
    · exact encState_pushLit_wf hwf h
    · cases h
  | mulLit _ _ =>
    simp only [encNode] at h
    split at h
    · split at h
      · simp only [withNat_eq, EncState.push2] at h
        exact encState_push_wf h hwf (tacticNodeOk_inline2 rfl _ _ _ _ _)
      · cases h
    · cases h
  | bvLit _ _ =>
    simp only [encNode] at h
    split at h
    · exact encState_pushBvLit_wf hwf h
    · cases h
  | bvnot _ _ | bvneg _ _ => exact encBvUn_wf rfl hwf h
  | bvand _ _ _ | bvor _ _ _ | bvxor _ _ _ | bvadd _ _ _ | bvsub _ _ _ | bvmul _ _ _
  | bvudiv _ _ _ | bvurem _ _ _ | bvsdiv _ _ _ | bvsrem _ _ _ | bvsmod _ _ _
  | bvshl _ _ _ | bvlshr _ _ _ | bvashr _ _ _ => exact encBvBin_wf rfl hwf h
  | bvult _ _ _ | bvule _ _ _ | bvslt _ _ _ | bvsle _ _ _ => exact encBvCmp_wf rfl hwf h
  | ite _ _ _ _ =>
    simp only [encNode] at h
    split at h
    · exact encState_pushPooled_ite_wf hwf rfl h
    · cases h
  | qall _ _ _ _ | qex _ _ _ _ =>
    simp only [encNode] at h
    split at h
    · split at h
      · exact encState_push_wf h (encState_addSym_wf hwf (by assumption))
          (tacticNodeOk_symRef _ .bool _ _)
      · cases h
    · cases h

private theorem encNodes_wf :
    ∀ {g : Goal} {L k n : Nat} {ns : List Node} {st st' : EncState},
      EncStateWf st → encNodes g L st k ns = some (st', n) → EncStateWf st'
  | _, _, _, _, [], _, _, hwf, h => by cases h; exact hwf
  | _, _, _, _, _ :: _, _, _, hwf, h => by
    simp only [encNodes] at h
    split at h
    · exact encNodes_wf (encNode_wf hwf (by assumption)) h
    · cases h

private theorem encState_cfg_push {st st' : EncState} {r : NodeRec}
    (h : st.push r = some st') : st'.nU = st.nU ∧ st'.bvs = st.bvs := by
  cases st; simp only [EncState.push, withNat_eq] at h
  split at h <;> cases h; exact ⟨rfl, rfl⟩

private theorem encState_cfg_addSym {st st' : EncState} {src : SymSrc} {sig : FnSig}
    (h : st.addSym src sig = some st') : st'.nU = st.nU ∧ st'.bvs = st.bvs := by
  cases st; simp only [EncState.addSym, withNat_eq] at h
  split at h <;> cases h; exact ⟨rfl, rfl⟩

private theorem encState_cfg_pushLit {st st' : EncState} {z : Int}
    (h : st.pushLit z = some st') : st'.nU = st.nU ∧ st'.bvs = st.bvs := by
  cases st; simp only [EncState.pushLit] at h
  split at h
  · simp only [withNat_eq] at h
    split at h
    · simpa using encState_cfg_push h
    · cases h
  · cases h

private theorem encState_cfg_pushBvLit {st st' : EncState} {w val : Nat}
    (h : st.pushBvLit w val = some st') : st'.nU = st.nU ∧ st'.bvs = st.bvs := by
  cases st; simp only [EncState.pushBvLit] at h
  split at h
  · simp only [withNat_eq] at h
    split at h
    · simpa using encState_cfg_push h
    · cases h
  · cases h

private theorem encState_cfg_pushApp {st st' : EncState} {m : Nat} {ids : List Nat}
    {s : Srt} (h : st.pushApp m ids s = some st') : st'.nU = st.nU ∧ st'.bvs = st.bvs := by
  cases st; simp only [EncState.pushApp, withNat_eq] at h
  split at h
  · simpa using encState_cfg_push h
  · cases h

private theorem encState_cfg_pushPooled {st st' : EncState} {op : NodeOp} {ids : List Nat}
    {s : Srt} (h : st.pushPooled op ids s = some st') : st'.nU = st.nU ∧ st'.bvs = st.bvs := by
  cases st; simp only [EncState.pushPooled, withNat_eq] at h
  split at h
  · simpa using encState_cfg_push h
  · cases h

private theorem encState_cfg_addFuns :
    ∀ {funs : List FnSig} {st st' : EncState} {f : Nat},
      st.addFuns f funs = some st' → st'.nU = st.nU ∧ st'.bvs = st.bvs
  | [], _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | _ :: _, _, _, _, h => by
    simp only [EncState.addFuns] at h
    split at h
    · obtain ⟨h1a, h1b⟩ := encState_cfg_addSym (by assumption)
      obtain ⟨h2a, h2b⟩ := encState_cfg_addFuns h
      exact ⟨h2a.trans h1a, h2b.trans h1b⟩
    · cases h

private theorem encState_cfg_addLits :
    ∀ {zs : List Int} {st st' : EncState},
      st.addLits zs = some st' → st'.nU = st.nU ∧ st'.bvs = st.bvs
  | [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | _ :: _, _, _, h => by
    simp only [EncState.addLits] at h
    split at h
    · obtain ⟨h1a, h1b⟩ := encState_cfg_pushLit (by assumption)
      obtain ⟨h2a, h2b⟩ := encState_cfg_addLits h
      exact ⟨h2a.trans h1a, h2b.trans h1b⟩
    · cases h

private theorem encNode_cfg {g : Goal} {L k : Nat} {st st' : EncState} {nd : Node}
    (h : encNode g L st k nd = some st') : st'.nU = st.nU ∧ st'.bvs = st.bvs := by
  cases nd with
  | atom s =>
    simp only [encNode] at h
    split at h
    · split at h
      · obtain ⟨h1a, h1b⟩ := encState_cfg_addSym (by assumption)
        obtain ⟨h2a, h2b⟩ := encState_cfg_push h
        exact ⟨h2a.trans h1a, h2b.trans h1b⟩
      · cases h
    · cases h
  | app f args =>
    simp only [encNode] at h
    split at h
    · split at h
      · cases args with
        | nil => exact encState_cfg_push h
        | cons _ _ => exact encState_cfg_pushApp h
      · cases h
    · cases h
  | tt | ff => cases h
  | not _ | neg _ =>
    simp only [encNode, EncState.push1] at h
    split at h
    · exact encState_cfg_push h
    · cases h
  | and _ _ | or _ _ | imp _ _ | iff _ _ | eq _ _ _
  | add _ _ | sub _ _ | le _ _ | lt _ _ | bvconcat _ _ _ _ =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_cfg_push h
    · cases h
  | intLit _ =>
    simp only [encNode] at h
    split at h
    · exact encState_cfg_pushLit h
    · cases h
  | mulLit _ _ =>
    simp only [encNode] at h
    split at h
    · split at h
      · simp only [withNat_eq, EncState.push2] at h
        simpa using encState_cfg_push h
      · cases h
    · cases h
  | bvLit _ _ =>
    simp only [encNode] at h
    split at h
    · exact encState_cfg_pushBvLit h
    · cases h
  | bvnot _ _ | bvneg _ _ =>
    simp only [encNode, encBvUn, EncState.push1] at h
    split at h
    · exact encState_cfg_push h
    · cases h
  | bvand _ _ _ | bvor _ _ _ | bvxor _ _ _ | bvadd _ _ _ | bvsub _ _ _ | bvmul _ _ _
  | bvudiv _ _ _ | bvurem _ _ _ | bvsdiv _ _ _ | bvsrem _ _ _ | bvsmod _ _ _
  | bvshl _ _ _ | bvlshr _ _ _ | bvashr _ _ _ =>
    simp only [encNode, encBvBin, EncState.push2] at h
    split at h
    · exact encState_cfg_push h
    · cases h
  | bvult _ _ _ | bvule _ _ _ | bvslt _ _ _ | bvsle _ _ _ =>
    simp only [encNode, encBvCmp, EncState.push2] at h
    split at h
    · exact encState_cfg_push h
    · cases h
  | ite _ _ _ _ =>
    simp only [encNode] at h
    split at h
    · exact encState_cfg_pushPooled h
    · cases h
  | qall _ _ _ _ | qex _ _ _ _ =>
    simp only [encNode] at h
    split at h
    · split at h
      · obtain ⟨h1a, h1b⟩ := encState_cfg_addSym (by assumption)
        obtain ⟨h2a, h2b⟩ := encState_cfg_push h
        exact ⟨h2a.trans h1a, h2b.trans h1b⟩
      · cases h
    · cases h

private theorem encNodes_cfg :
    ∀ {g : Goal} {L k n : Nat} {ns : List Node} {st st' : EncState},
      encNodes g L st k ns = some (st', n) → st'.nU = st.nU ∧ st'.bvs = st.bvs
  | _, _, _, _, [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | _, _, _, _, _ :: _, _, _, h => by
    simp only [encNodes] at h
    split at h
    · obtain ⟨h1a, h1b⟩ := encNode_cfg (by assumption)
      obtain ⟨h2a, h2b⟩ := encNodes_cfg h
      exact ⟨h2a.trans h1a, h2b.trans h1b⟩
    · cases h

/-- The `PROB.DT` table of `encode g` lists the datatypes of `g`. -/
theorem encode_dts {g : Goal} {p : SundanceProb} (h : encode g = some p) :
    p.dts = (g.dts.map DtSpec.toWire).toArray := by
  unfold encode at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · split at h
        · split at h
          · cases h
            simp only [mkSundanceProb]
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem encode_dts_nil {g : Goal} {p : SundanceProb} (h : encode g = some p) (hp : p.dts = #[]) :
    g.dts = [] := by
  rw [encode_dts h] at hp
  simpa using hp

/-! ### Sort-table & signature agreement (`q.toProb.sigExt = probToSig p`) -/

private theorem resolveSortsTotalMode_append :
    ∀ (xs ys : List SortRec) (acc : Array SmtSort),
      resolveSortsTotalMode .fullDtQuant (xs ++ ys) acc =
        resolveSortsTotalMode .fullDtQuant ys
          (resolveSortsTotalMode .fullDtQuant xs acc)
  | [], _, _ => rfl
  | _ :: xs, ys, _ => resolveSortsTotalMode_append xs ys _

/-- The sort of slot `j`: a datatype if `j ∈ ds`, an uninterpreted sort otherwise. -/
private def slotSort (ds : List Nat) (j : Nat) : SmtSort :=
  if ds.contains j then .dt j else .usort j

private theorem slotRec_eq (ds : List Nat) {k : Nat} {acc : Array SmtSort}
    (hsz : acc.size = k + 3) (h32 : k + 3 < 2 ^ 32) :
    resolveSortRecMode? .fullDtQuant acc
      ⟨UInt32.ofNat (k + 3), slotKind ds k, UInt32.ofNat k, 0⟩ = some (slotSort ds k) := by
  have h32k0 : k < 2 ^ 32 := by omega
  unfold slotKind slotSort
  split <;>
  simp only [resolveSortRecMode?, resolveSortRec?, hsz,
    UInt32.toNat_ofNat_of_lt' h32, UInt32.toNat_ofNat_of_lt' h32k0,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

private theorem bvRec_eq {base w : Nat} {acc : Array SmtSort} (hsz : acc.size = base)
    (hbase32 : base < 2 ^ 32) (hwPos : 0 < w) (hwMax : w < maxBvWidth) :
    resolveSortRecMode? .fullDtQuant acc ⟨UInt32.ofNat base, .bv, UInt32.ofNat w, 0⟩ =
      some (.bv w) := by
  have hw32 : w < 2 ^ 32 := by unfold maxBvWidth at hwMax; omega
  simp only [resolveSortRecMode?, resolveSortRec?, hsz,
    UInt32.toNat_ofNat_of_lt' hbase32, UInt32.toNat_ofNat_of_lt' hw32,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    show 1 ≤ w by omega, hwMax, decide_true, Bool.and_self]

private theorem resolveSortsTotalMode_usorts (nU : Nat) (ds : List Nat) (hnU : nU < sizeBound) :
    ∀ (k : Nat), k ≤ nU →
      resolveSortsTotalMode .fullDtQuant
        ((List.range k).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec))
        #[.bool, .int, .real] =
      #[.bool, .int, .real] ++ ((List.range k).map (slotSort ds)).toArray := by
  intro k hk
  induction k with
  | zero => simp [resolveSortsTotalMode]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, resolveSortsTotalMode_append,
      ih (by omega)]
    have hsz : (#[SmtSort.bool, .int, .real] ++
        ((List.range k).map (slotSort ds)).toArray).size = k + 3 := by
      simp only [Array.size_append, List.size_toArray, List.length_map, List.length_range]
      show 3 + k = k + 3; omega
    have h32k : k + 3 < 2 ^ 32 := by unfold sizeBound at hnU; omega
    have hrec := slotRec_eq ds hsz h32k
    simp only [resolveSortsTotalMode, hrec, Option.getD_some]
    apply Array.toList_inj.mp
    simp

private theorem resolveSortsTotalMode_bvs :
    ∀ (bvs : List Nat) (base : Nat) (acc : Array SmtSort),
      acc.size = base →
      base + bvs.length < sizeBound →
      (∀ w ∈ bvs, 0 < w ∧ w < maxBvWidth) →
      resolveSortsTotalMode .fullDtQuant (mkBvSorts base bvs) acc =
        acc ++ (bvs.map SmtSort.bv).toArray
  | [], _, acc, _, _, _ => by simp [mkBvSorts, resolveSortsTotalMode]
  | w :: ws, base, acc, hsz, hlt, hwOk => by
    obtain ⟨hwPos, hwMax⟩ := hwOk w List.mem_cons_self
    have hbase32 : base < 2 ^ 32 := by
      simp only [List.length_cons] at hlt; unfold sizeBound at hlt; omega
    have hrec := bvRec_eq hsz hbase32 hwPos hwMax
    simp only [mkBvSorts, resolveSortsTotalMode, hrec, Option.getD_some]
    rw [resolveSortsTotalMode_bvs ws (base + 1) (acc.push (.bv w))
      (by simp [hsz]) (by simp only [List.length_cons] at hlt; omega)
      (fun w' hw' => hwOk w' (List.mem_cons_of_mem _ hw'))]
    apply Array.toList_inj.mp
    simp

private theorem resolvedSortsExt_mkSorts {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs) :
    resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[] =
      #[.bool, .int, .real] ++ ((List.range nU).map (slotSort ds)).toArray ++
        (bvs.map SmtSort.bv).toArray := by
  have hnU : nU < sizeBound := by have := ht.1; omega
  have hlist : (mkSorts nU bvs ds).toList =
      (⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
        (List.range nU).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)) ++
      mkBvSorts (nU + 3) bvs := by
    simp [mkSorts]
  rw [hlist, resolveSortsTotalMode_append]
  have hus : resolveSortsTotalMode .fullDtQuant
      (⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
        (List.range nU).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)) #[] =
      #[.bool, .int, .real] ++ ((List.range nU).map (slotSort ds)).toArray :=
    resolveSortsTotalMode_usorts nU ds hnU nU (Nat.le_refl _)
  rw [hus]
  exact resolveSortsTotalMode_bvs bvs (nU + 3) _
    (by simp only [Array.size_append, List.size_toArray, List.length_map, List.length_range];
        show 3 + nU = nU + 3; omega)
    ht.1 ht.2

private theorem resolvedSortsExt_mkSorts_getElem? {nU : Nat} {bvs ds : List Nat}
    (ht : BvTabOk nU bvs) (sid : Nat) :
    (resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[])[sid]? =
      resolveSort (mkSorts nU bvs ds) sid := by
  rw [resolvedSortsExt_mkSorts ht]
  match sid with
  | 0 =>
    unfold resolveSort
    rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
      mkSorts, Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp)]
    simp
  | 1 =>
    unfold resolveSort
    rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
      mkSorts, Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp)]
    simp
  | 2 =>
    unfold resolveSort
    rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
      mkSorts, Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp)]
    simp
  | j + 3 =>
    by_cases hj : j < nU
    · have h32 : j < 2 ^ 32 := by have := ht.1; unfold sizeBound at this; omega
      have h1 : ((#[SmtSort.bool, .int, .real] ++
          ((List.range nU).map (slotSort ds)).toArray) ++
          (bvs.map SmtSort.bv).toArray)[j + 3]? = some (slotSort ds j) := by
        rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp)]
        simp [List.getElem?_range hj]
      have h2 : (mkSorts nU bvs ds)[j + 3]? =
          some ⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ := by
        rw [mkSorts, Array.getElem?_append_left (by simp; omega),
          Array.getElem?_append_right (by simp)]
        simp [List.getElem?_range hj]
      rw [h1]; unfold resolveSort; simp only [h2]
      unfold slotKind slotSort
      split <;> simp [UInt32.toNat_ofNat_of_lt' h32]
    · by_cases hjbv : j - nU < bvs.length
      · let i := j - nU
        have hjEq : j + 3 = nU + 3 + i := by dsimp [i]; omega
        have hiLt : i < bvs.length := hjbv
        let w := bvs[i]
        have hbi : bvs[i]? = some w := List.getElem?_eq_getElem hiLt
        obtain ⟨hwPos, hwMax⟩ := ht.2 w (List.getElem_mem hiLt)
        have hw32 : w < 2 ^ 32 := by unfold maxBvWidth at hwMax; omega
        have h1 : ((#[SmtSort.bool, .int, .real] ++
            ((List.range nU).map (slotSort ds)).toArray) ++
            (bvs.map SmtSort.bv).toArray)[j + 3]? = some (.bv w) := by
          let pre1 : Array SmtSort :=
            #[SmtSort.bool, .int, .real] ++ ((List.range nU).map (slotSort ds)).toArray
          have hpre1 : pre1.size = 3 + nU := by
            simp only [pre1, Array.size_append, List.size_toArray, List.length_map,
              List.length_range]
            rfl
          change (pre1 ++ (bvs.map SmtSort.bv).toArray)[j + 3]? = _
          rw [hjEq, Array.getElem?_append_right (by rw [hpre1]; omega)]
          simp [hpre1, show nU + 3 + i - (3 + nU) = i by omega, hbi]
        have h2 : (mkSorts nU bvs ds)[j + 3]? =
            some ⟨UInt32.ofNat (nU + 3 + i), .bv, UInt32.ofNat w, 0⟩ := by
          let pre2 : Array SortRec :=
            #[⟨0, .bool, 0, 0⟩, ⟨1, .int, 0, 0⟩, ⟨2, .real, 0, 0⟩] ++
              ((List.range nU).map fun j =>
                (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)).toArray
          have hpre2 : pre2.size = 3 + nU := by
            simp only [pre2, Array.size_append, List.size_toArray, List.length_map,
              List.length_range]
            rfl
          change (pre2 ++ (mkBvSorts (nU + 3) bvs).toArray)[j + 3]? = _
          rw [hjEq, Array.getElem?_append_right (by rw [hpre2]; omega)]
          simp [hpre2, show nU + 3 + i - (3 + nU) = i by omega, mkBvSorts_getElem?, hbi]
        rw [h1]; unfold resolveSort
        simp [h2, UInt32.toNat_ofNat_of_lt' hw32, hwPos]
      · have h1 : ((#[SmtSort.bool, .int, .real] ++
            ((List.range nU).map (slotSort ds)).toArray) ++
            (bvs.map SmtSort.bv).toArray)[j + 3]? = none :=
          Array.getElem?_eq_none (by simp; omega)
        have h2 : (mkSorts nU bvs ds)[j + 3]? = none :=
          Array.getElem?_eq_none (by simp [mkSorts, mkBvSorts_length]; omega)
        rw [h1]; unfold resolveSort; simp [h2]

private theorem tableMode_append : ∀ (xs ys : List SortRec) (acc : Array SmtSort),
    resolveSortTableMode? .fullDtQuant (xs ++ ys) acc =
      (resolveSortTableMode? .fullDtQuant xs acc).bind
        (fun a => resolveSortTableMode? .fullDtQuant ys a)
  | [], _, _ => rfl
  | r :: xs, ys, acc => by
    simp only [List.cons_append, resolveSortTableMode?]
    cases resolveSortRecMode? .fullDtQuant acc r with
    | none => rfl
    | some _ => exact tableMode_append xs ys _

private theorem tableMode_slots (nU : Nat) (ds : List Nat) (hnU : nU < sizeBound) :
    ∀ (k : Nat), k ≤ nU →
      resolveSortTableMode? .fullDtQuant
        ((List.range k).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec))
        #[.bool, .int, .real] =
      some (#[.bool, .int, .real] ++ ((List.range k).map (slotSort ds)).toArray) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, tableMode_append, ih (by omega)]
    have hsz : (#[SmtSort.bool, .int, .real] ++
        ((List.range k).map (slotSort ds)).toArray).size = k + 3 := by
      simp only [Array.size_append, List.size_toArray, List.length_map, List.length_range]
      show 3 + k = k + 3; omega
    have h32k : k + 3 < 2 ^ 32 := by unfold sizeBound at hnU; omega
    simp only [Option.bind_some, resolveSortTableMode?, slotRec_eq ds hsz h32k]
    congr 1
    apply Array.toList_inj.mp
    simp

private theorem tableMode_bvs :
    ∀ (bvs : List Nat) (base : Nat) (acc : Array SmtSort),
      acc.size = base →
      base + bvs.length < sizeBound →
      (∀ w ∈ bvs, 0 < w ∧ w < maxBvWidth) →
      resolveSortTableMode? .fullDtQuant (mkBvSorts base bvs) acc =
        some (acc ++ (bvs.map SmtSort.bv).toArray)
  | [], _, acc, _, _, _ => by simp [mkBvSorts, resolveSortTableMode?]
  | w :: ws, base, acc, hsz, hlt, hwOk => by
    obtain ⟨hwPos, hwMax⟩ := hwOk w List.mem_cons_self
    have hbase32 : base < 2 ^ 32 := by
      simp only [List.length_cons] at hlt; unfold sizeBound at hlt; omega
    simp only [mkBvSorts, resolveSortTableMode?, bvRec_eq hsz hbase32 hwPos hwMax]
    rw [tableMode_bvs ws (base + 1) (acc.push (.bv w))
      (by simp [hsz]) (by simp only [List.length_cons] at hlt; omega)
      (fun w' hw' => hwOk w' (List.mem_cons_of_mem _ hw'))]
    congr 1
    apply Array.toList_inj.mp
    simp

/-- The sort table of `mkSorts nU bvs ds` validates under `.fullDtQuant`. -/
private theorem tableMode_mkSorts {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs) :
    resolveSortTableMode? .fullDtQuant (mkSorts nU bvs ds).toList #[] =
      some (resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[]) := by
  have hnU : nU < sizeBound := by have := ht.1; omega
  rw [resolvedSortsExt_mkSorts ht]
  have hlist : (mkSorts nU bvs ds).toList =
      (⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
        (List.range nU).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)) ++
      mkBvSorts (nU + 3) bvs := by
    simp [mkSorts]
  rw [hlist, tableMode_append]
  have hus : resolveSortTableMode? .fullDtQuant
      (⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
        (List.range nU).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)) #[] =
      some (#[.bool, .int, .real] ++ ((List.range nU).map (slotSort ds)).toArray) :=
    tableMode_slots nU ds hnU nU (Nat.le_refl _)
  rw [hus, Option.bind_some]
  exact tableMode_bvs bvs (nU + 3) _
    (by simp only [Array.size_append, List.size_toArray, List.length_map, List.length_range];
        show 3 + nU = nU + 3; omega)
    ht.1 ht.2

private theorem foldl_sortBound_bvs (f : SmtSort → Nat) (hf : ∀ w, f (.bv w) = 0) :
    ∀ (bvs : List Nat) (acc : Nat),
      (bvs.map SmtSort.bv).foldl (fun a s => max a (f s)) acc = acc
  | [], acc => rfl
  | w :: ws, acc => by
    simp [List.foldl_cons, hf w, foldl_sortBound_bvs f hf ws acc]

private theorem foldl_sortKind_mkBvSorts (k : SortKind) (hk : (SortKind.bv == k) = false) :
    ∀ (bvs : List Nat) (base acc : Nat),
      (mkBvSorts base bvs).foldl
        (fun a r => if r.kind == k then Nat.max a (r.a.toNat + 1) else a) acc = acc
  | [], _, acc => rfl
  | _ :: ws, base, acc => by
    simp [mkBvSorts, List.foldl_cons, hk, foldl_sortKind_mkBvSorts k hk ws (base + 1) acc]

private theorem foldl_slots {nU : Nat} {ds : List Nat} (hnU : nU < 2 ^ 32) (f : SmtSort → Nat)
    (kk : SortKind) (hf : ∀ j, f (slotSort ds j) = if slotKind ds j == kk then j + 1 else 0) :
    ∀ k ≤ nU, ((List.range k).map (slotSort ds)).foldl (fun acc s => max acc (f s)) 0 =
      ((List.range k).map fun j =>
        (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)).foldl
        (fun acc r => if r.kind == kk then Nat.max acc (r.a.toNat + 1) else acc) 0 := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have h32 : k < 2 ^ 32 := by omega
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton,
      List.map_singleton, List.foldl_append, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, hf, UInt32.toNat_ofNat_of_lt' h32]
    split
    · rfl
    · exact Nat.max_zero _

private theorem maxUsortBound_mkSorts {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs) :
    maxUsortBound (resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[]).toList =
      countSortKindMax (mkSorts nU bvs ds) .usort := by
  have h32 : nU < 2 ^ 32 := by have := ht.1; unfold sizeBound at this; omega
  rw [resolvedSortsExt_mkSorts ht, countSortKindMax, ← Array.foldl_toList]
  simp only [maxUsortBound, mkSorts, Array.toList_append, List.foldl_append]
  change (bvs.map SmtSort.bv).foldl _ (((List.range nU).map (slotSort ds)).foldl _ 0) =
    (mkBvSorts (nU + 3) bvs).foldl _ (((List.range nU).map fun j =>
      (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)).foldl _ 0)
  rw [foldl_sortBound_bvs sortUsortBound (fun _ => rfl), foldl_sortKind_mkBvSorts .usort rfl]
  exact foldl_slots h32 sortUsortBound .usort
    (fun j => by unfold slotSort slotKind; split <;> rfl) nU (Nat.le_refl _)

private theorem maxDtBound_mkSorts {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs) :
    maxDtBound (resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[]).toList =
      countSortKindMax (mkSorts nU bvs ds) .dt := by
  have h32 : nU < 2 ^ 32 := by have := ht.1; unfold sizeBound at this; omega
  rw [resolvedSortsExt_mkSorts ht, countSortKindMax, ← Array.foldl_toList]
  simp only [maxDtBound, mkSorts, Array.toList_append, List.foldl_append]
  change (bvs.map SmtSort.bv).foldl _ (((List.range nU).map (slotSort ds)).foldl _ 0) =
    (mkBvSorts (nU + 3) bvs).foldl _ (((List.range nU).map fun j =>
      (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)).foldl _ 0)
  rw [foldl_sortBound_bvs sortDtBound (fun _ => rfl), foldl_sortKind_mkBvSorts .dt rfl]
  exact foldl_slots h32 sortDtBound .dt
    (fun j => by unfold slotSort slotKind; split <;> rfl) nU (Nat.le_refl _)

private theorem resolveSortList_isSome {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs)
    {pool : Array UInt32} :
    ∀ {off k : Nat}, off + k ≤ pool.size →
      (∀ j < k, ((pool[off + j]?).getD 0).toNat < nU + 3 + bvs.length) →
      ∃ rs, resolveSortList (mkSorts nU bvs ds) pool off k = some rs
  | _, 0, _, _ => ⟨[], rfl⟩
  | off, k + 1, hle, hlt => by
    have h0 : off < pool.size := by omega
    have hsid : pool[off].toNat < nU + 3 + bvs.length := by
      have := hlt 0 (by omega); simpa [h0] using this
    have hres : ∃ s, resolveSort (mkSorts nU bvs ds) pool[off].toNat = some s := by
      rw [← resolvedSortsExt_mkSorts_getElem? ht, resolvedSortsExt_mkSorts ht]
      exact ⟨_, Array.getElem?_eq_getElem (by simp; omega)⟩
    obtain ⟨s, hs⟩ := hres
    obtain ⟨rs, hrs⟩ := resolveSortList_isSome (ds := ds) ht (pool := pool) (off := off + 1)
      (k := k) (by omega) (fun j hj => by
        have := hlt (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    exact ⟨s :: rs, by simp [resolveSortList, h0, hs, hrs]⟩

private theorem resolveSortList_eq_map_range {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs)
    {pool : Array UInt32} :
    ∀ {off k : Nat}, off + k ≤ pool.size →
      (∀ j < k, ((pool[off + j]?).getD 0).toNat < nU + 3 + bvs.length) →
      (resolveSortList (mkSorts nU bvs ds) pool off k).getD [] =
        let rs := resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[]
        (List.range k).map fun j => (rs[((pool[off + j]?).getD 0).toNat]?).getD .bool := by
  intro off k
  induction k generalizing off with
  | zero => intro _ _; simp [resolveSortList]
  | succ k ih =>
    intro hle hlt
    have h0 : off < pool.size := by omega
    have hsid : pool[off].toNat < nU + 3 + bvs.length := by
      have := hlt 0 (by omega)
      simpa [h0] using this
    have hres : ∃ s, resolveSort (mkSorts nU bvs ds) pool[off].toNat = some s := by
      rw [← resolvedSortsExt_mkSorts_getElem? ht, resolvedSortsExt_mkSorts ht]
      exact ⟨_, Array.getElem?_eq_getElem (by simp; omega)⟩
    obtain ⟨s, hs⟩ := hres
    have hltRest : ∀ j < k, ((pool[off + 1 + j]?).getD 0).toNat < nU + 3 + bvs.length :=
      fun j hj => by
        have := hlt (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this
    have hih := ih (off := off + 1) (by omega) hltRest
    obtain ⟨rs, hrs⟩ := resolveSortList_isSome (ds := ds) ht (off := off + 1) (k := k) (by omega)
      hltRest
    rw [hrs] at hih
    simp only [Option.getD_some] at hih
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      rw [List.range_succ_eq_map]
    dsimp only at hih ⊢
    rw [hrange, List.map_cons, List.map_map]
    simp only [resolveSortList, Array.getElem?_eq_getElem h0, hs, hrs, bind, Option.bind,
      Option.getD_some, Nat.add_zero, resolvedSortsExt_mkSorts_getElem? ht]
    congr 1
    rw [hih]
    apply List.map_congr_left
    intro j _
    rw [resolvedSortsExt_mkSorts_getElem? ht, show off + 1 + j = off + (j + 1) by omega]
    rfl

/-! ### Helper: `encode g = some p` has all symbol arg sort ids `< g.nU + 3 + g.bvWidths.length` -/

private def PoolSymInv (st : EncState) : Prop :=
  st.nPool = st.pool.size ∧
  ∀ e ∈ st.symsR,
    e.symRec.argPoolOff.toNat + e.symRec.arity.toNat ≤ st.pool.size ∧
    ∀ j < e.symRec.arity.toNat,
      ((st.pool[e.symRec.argPoolOff.toNat + j]?).getD 0).toNat < st.nU + 3 + st.bvs.length

private theorem poolSymInv_mono {st st' : EncState} (hp : PoolSymInv st)
    (hsrEq : st.symsR = st'.symsR) (hnEq : st.nU = st'.nU) (hbvEq : st.bvs = st'.bvs)
    (hpfx : st.pool.toList <+: st'.pool.toList) (hnp' : st'.nPool = st'.pool.size) :
    PoolSymInv st' := by
  refine ⟨hnp', fun e he => ?_⟩
  rw [← hsrEq] at he
  obtain ⟨hb, hj⟩ := hp.2 e he
  obtain ⟨t, ht⟩ := hpfx
  have hsz : st.pool.size ≤ st'.pool.size := by
    have := congrArg List.length ht; simp at this; omega
  refine ⟨by omega, fun j' hj' => ?_⟩
  have hlt : e.symRec.argPoolOff.toNat + j' < st.pool.size := by omega
  have hget : st'.pool[e.symRec.argPoolOff.toNat + j']? =
      st.pool[e.symRec.argPoolOff.toNat + j']? := by
    rw [← Array.getElem?_toList, ← Array.getElem?_toList, ← ht,
      List.getElem?_append_left (by simpa using hlt)]
  rw [hget, ← hnEq, ← hbvEq]
  exact hj j' hj'

private theorem poolSymInv_push {st st' : EncState} {r : NodeRec}
    (hpu : st.push r = some st') (hp : PoolSymInv st) : PoolSymInv st' := by
  cases st; simp only [EncState.push, withNat_eq] at hpu
  split at hpu <;> cases hpu
  exact hp

private theorem poolSymInv_pushLit {st st' : EncState} {z : Int}
    (hp : PoolSymInv st) (hpl : st.pushLit z = some st') : PoolSymInv st' := by
  cases st; simp only [EncState.pushLit] at hpl
  split at hpl
  · simp only [withNat_eq] at hpl
    split at hpl
    · exact poolSymInv_push hpl hp
    · cases hpl
  · cases hpl

private theorem poolSymInv_pushBvLit {st st' : EncState} {w val : Nat}
    (hp : PoolSymInv st) (hpl : st.pushBvLit w val = some st') : PoolSymInv st' := by
  cases st; simp only [EncState.pushBvLit] at hpl
  split at hpl
  · simp only [withNat_eq] at hpl
    split at hpl
    · exact poolSymInv_push hpl hp
    · cases hpl
  · cases hpl

private theorem poolSymInv_pushApp {st st' : EncState} {m : Nat} {ids : List Nat} {s : Srt}
    (hp : PoolSymInv st) (hpa : st.pushApp m ids s = some st') : PoolSymInv st' := by
  cases st with | mk sy nsy ns nn po np li nl nU bvs mls mi =>
  simp only [EncState.pushApp, withNat_eq] at hpa
  split at hpa
  · let po' := ids.foldl (fun po i => UInt32.ofNat i :: po) (UInt32.ofNat m :: po)
    have hrev : po'.reverse = po.reverse ++ UInt32.ofNat m :: ids.map UInt32.ofNat := by
      dsimp only [po']; rw [foldl_cons_reverse]; simp
    have hpfx : (EncState.mk sy nsy ns nn po np li nl nU bvs mls mi).pool.toList <+:
        (EncState.mk sy nsy ns nn po' (np + (ids.length + 1)) li nl nU bvs mls mi).pool.toList := by
      simp only [EncState.pool, List.toList_toArray, hrev]
      exact List.prefix_append _ _
    have hnp' : np + (ids.length + 1) =
        (EncState.mk sy nsy ns nn po' (np + (ids.length + 1)) li nl nU bvs mls mi).pool.size := by
      have hnp0 := hp.1
      simp only [EncState.pool, List.size_toArray] at hnp0 ⊢
      rw [hrev, List.length_append, List.length_cons, List.length_map, ← hnp0]
    have hst' := poolSymInv_mono
      (st' := EncState.mk sy nsy ns nn po' (np + (ids.length + 1)) li nl nU bvs mls mi)
      hp rfl rfl rfl hpfx hnp'
    exact poolSymInv_push hpa hst'
  · cases hpa

private theorem poolSymInv_pushPooled {st st' : EncState} {op : NodeOp} {ids : List Nat}
    {s : Srt} (hp : PoolSymInv st) (hpa : st.pushPooled op ids s = some st') :
    PoolSymInv st' := by
  cases st with | mk sy nsy ns nn po np li nl nU bvs mls mi =>
  simp only [EncState.pushPooled, withNat_eq] at hpa
  split at hpa
  · let po' := ids.foldl (fun po i => UInt32.ofNat i :: po) po
    have hrev : po'.reverse = po.reverse ++ ids.map UInt32.ofNat := by
      dsimp only [po']; rw [foldl_cons_reverse]
    have hpfx : (EncState.mk sy nsy ns nn po np li nl nU bvs mls mi).pool.toList <+:
        (EncState.mk sy nsy ns nn po' (np + ids.length) li nl nU bvs mls mi).pool.toList := by
      simp only [EncState.pool, List.toList_toArray, hrev]
      exact List.prefix_append _ _
    have hnp' : np + ids.length =
        (EncState.mk sy nsy ns nn po' (np + ids.length) li nl nU bvs mls mi).pool.size := by
      have hnp0 := hp.1
      simp only [EncState.pool, List.size_toArray] at hnp0 ⊢
      rw [hrev, List.length_append, List.length_map, ← hnp0]
    have hst' := poolSymInv_mono
      (st' := EncState.mk sy nsy ns nn po' (np + ids.length) li nl nU bvs mls mi)
      hp rfl rfl rfl hpfx hnp'
    exact poolSymInv_push hpa hst'
  · cases hpa

private theorem poolSymInv_addSym {st st' : EncState} {src : SymSrc} {sig : FnSig}
    (hp : PoolSymInv st) (hdecl : FnSig.DeclOk st.nU st.bvs sig) (ht : BvTabOk st.nU st.bvs)
    (ha : st.addSym src sig = some st') : PoolSymInv st' := by
  cases st with | mk sy nsy ns nn po np li nl nU bvs mls mi =>
  simp only [EncState.addSym, withNat_eq] at ha
  split at ha
  · rename_i hlt
    cases ha
    have hnp0 := hp.1
    simp only [EncState.pool, List.size_toArray, List.length_reverse] at hnp0
    let po' := sig.args.foldl (fun po s => UInt32.ofNat (s.sid nU bvs) :: po) po
    have hrev : po'.reverse = po.reverse ++ sig.args.map (fun s => UInt32.ofNat (s.sid nU bvs)) :=
      foldl_cons_reverse _ _ _
    have hsz' : po'.reverse.toArray.size = np + sig.args.length := by
      simp [hrev, hnp0]
    refine ⟨by simpa [EncState.pool, po'] using hsz'.symm, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · have h32np : np < 2 ^ 32 := by unfold sizeBound at hlt; omega
      have h32ar : sig.args.length < 2 ^ 32 := by unfold sizeBound at hlt; omega
      simp only [UInt32.toNat_ofNat_of_lt' h32np, UInt32.toNat_ofNat_of_lt' h32ar, EncState.pool]
      refine ⟨?_, fun j hj => ?_⟩
      · change np + sig.args.length ≤ po'.reverse.toArray.size
        rw [hsz']; exact Nat.le_refl _
      · have hget : po'.reverse.toArray[np + j]? =
            some (UInt32.ofNat ((sig.args[j]'hj).sid nU bvs)) := by
          rw [← Array.getElem?_toList, List.toList_toArray, hrev,
            List.getElem?_append_right
              (by rw [List.length_reverse, hnp0]; exact Nat.le_add_right _ _)]
          rw [List.length_reverse, hnp0, Nat.add_sub_cancel_left]
          simp [hj]
        change ((po'.reverse.toArray[np + j]?).getD 0).toNat < nU + 3 + bvs.length
        rw [hget]
        have hsDecl : Srt.DeclOk nU bvs (sig.args[j]'hj) :=
          FnSig.declOk_arg hdecl (List.getElem_mem hj)
        have hsid32 : (sig.args[j]'hj).sid nU bvs < 2 ^ 32 := Srt.sid_lt hsDecl ht
        rw [Option.getD_some, UInt32.toNat_ofNat_of_lt' hsid32]
        exact Srt.sid_lt_size hsDecl
    · obtain ⟨hb, hj⟩ := hp.2 e he
      refine ⟨?_, fun j hj' => ?_⟩
      · simp only [EncState.pool] at hb ⊢
        change e.symRec.argPoolOff.toNat + e.symRec.arity.toNat ≤ po'.reverse.toArray.size
        rw [hsz']
        simp only [List.size_toArray, List.length_reverse] at hb; omega
      · have hlt' : e.symRec.argPoolOff.toNat + j < po.reverse.length := by
          simp only [EncState.pool, List.size_toArray] at hb; omega
        have hget : po'.reverse.toArray[e.symRec.argPoolOff.toNat + j]? =
            po.reverse.toArray[e.symRec.argPoolOff.toNat + j]? := by
          rw [← Array.getElem?_toList, ← Array.getElem?_toList, List.toList_toArray,
            List.toList_toArray, hrev, List.getElem?_append_left hlt']
        change
          ((po'.reverse.toArray[e.symRec.argPoolOff.toNat + j]?).getD 0).toNat < nU + 3 + bvs.length
        rw [hget]
        exact hj j hj'
  · cases ha

private theorem poolSymInv_addFuns :
    ∀ {fs : List FnSig} {st st' : EncState} {f : Nat},
      PoolSymInv st → (∀ sig ∈ fs, FnSig.DeclOk st.nU st.bvs sig) → BvTabOk st.nU st.bvs →
      st.addFuns f fs = some st' → PoolSymInv st'
  | [], _, _, _, hp, _, _, ha => by cases ha; exact hp
  | sig :: _, _, _, _, hp, hall, ht, ha => by
    simp only [EncState.addFuns] at ha
    split at ha
    · rename_i st1 h1
      obtain ⟨hn1, hbv1⟩ := encState_cfg_addSym h1
      exact poolSymInv_addFuns (poolSymInv_addSym hp (hall sig List.mem_cons_self) ht h1)
        (fun s hs => by rw [hn1, hbv1]; exact hall s (List.mem_cons_of_mem _ hs))
        (by rw [hn1, hbv1]; exact ht) ha
    · cases ha

private theorem poolSymInv_addLits :
    ∀ {zs : List Int} {st st' : EncState},
      PoolSymInv st → st.addLits zs = some st' → PoolSymInv st'
  | [], _, _, hp, ha => by cases ha; exact hp
  | _ :: _, _, _, hp, ha => by
    simp only [EncState.addLits] at ha
    split at ha
    · rename_i st1 h1
      exact poolSymInv_addLits (poolSymInv_pushLit hp h1) ha
    · cases ha

private theorem poolSymInv_encNode {g : Goal} {L k : Nat} {st st' : EncState} {nd : Node}
    (hp : PoolSymInv st) (hnEq : st.nU = g.nU) (hbvEq : st.bvs = g.bvWidths)
    (hbvSrt : srtsBvOk g.bvWidths g.srts = true) (ht : BvTabOk g.nU g.bvWidths)
    (he : encNode g L st k nd = some st') : PoolSymInv st' := by
  cases nd with
  | atom s =>
    simp only [encNode] at he
    split at he
    · rename_i hsEq
      split at he
      · rename_i st1 h1
        have hsDecl : FnSig.DeclOk st.nU st.bvs ⟨[], s⟩ := by
          refine ⟨by rw [hnEq, ← hsEq]; exact g.need_srt k, ?_⟩
          simp only [FnSig.bvOk, List.all_nil, Bool.and_true]
          rw [hbvEq, ← hsEq]; exact srtsBvOk_get hbvSrt k
        exact poolSymInv_push he
          (poolSymInv_addSym hp hsDecl (by rw [hnEq, hbvEq]; exact ht) h1)
      · cases he
    · cases he
  | app f args =>
    simp only [encNode] at he
    split at he
    · split at he
      · cases args with
        | nil => exact poolSymInv_push he hp
        | cons _ _ => exact poolSymInv_pushApp hp he
      · cases he
    · cases he
  | tt | ff => cases he
  | not _ | neg _ =>
    simp only [encNode, EncState.push1] at he
    split at he
    · exact poolSymInv_push he hp
    · cases he
  | and _ _ | or _ _ | imp _ _ | iff _ _ | eq _ _ _
  | add _ _ | sub _ _ | le _ _ | lt _ _ | bvconcat _ _ _ _ =>
    simp only [encNode, EncState.push2] at he
    split at he
    · exact poolSymInv_push he hp
    · cases he
  | intLit _ =>
    simp only [encNode] at he
    split at he
    · exact poolSymInv_pushLit hp he
    · cases he
  | mulLit _ _ =>
    simp only [encNode] at he
    split at he
    · split at he
      · simp only [withNat_eq, EncState.push2] at he
        exact poolSymInv_push he hp
      · cases he
    · cases he
  | bvLit _ _ =>
    simp only [encNode] at he
    split at he
    · exact poolSymInv_pushBvLit hp he
    · cases he
  | bvnot _ _ | bvneg _ _ =>
    simp only [encNode, encBvUn, EncState.push1] at he
    split at he
    · exact poolSymInv_push he hp
    · cases he
  | bvand _ _ _ | bvor _ _ _ | bvxor _ _ _ | bvadd _ _ _ | bvsub _ _ _ | bvmul _ _ _
  | bvudiv _ _ _ | bvurem _ _ _ | bvsdiv _ _ _ | bvsrem _ _ _ | bvsmod _ _ _
  | bvshl _ _ _ | bvlshr _ _ _ | bvashr _ _ _ =>
    simp only [encNode, encBvBin, EncState.push2] at he
    split at he
    · exact poolSymInv_push he hp
    · cases he
  | bvult _ _ _ | bvule _ _ _ | bvslt _ _ _ | bvsle _ _ _ =>
    simp only [encNode, encBvCmp, EncState.push2] at he
    split at he
    · exact poolSymInv_push he hp
    · cases he
  | ite _ _ _ _ =>
    simp only [encNode] at he
    split at he
    · exact poolSymInv_pushPooled hp he
    · cases he
  | qall _ _ _ _ | qex _ _ _ _ =>
    simp only [encNode] at he
    split at he
    · rename_i hsEq
      split at he
      · rename_i st1 h1
        have hsDecl : FnSig.DeclOk st.nU st.bvs ⟨[], .bool⟩ := by
          refine ⟨by rw [hnEq, ← hsEq]; exact g.need_srt k, ?_⟩
          simp only [FnSig.bvOk, List.all_nil, Bool.and_true]
          rw [hbvEq, ← hsEq]; exact srtsBvOk_get hbvSrt k
        exact poolSymInv_push he
          (poolSymInv_addSym hp hsDecl (by rw [hnEq, hbvEq]; exact ht) h1)
      · cases he
    · cases he

private theorem poolSymInv_encNodes {g : Goal} :
    ∀ {L k n' : Nat} {ns : List Node} {st st' : EncState},
      PoolSymInv st → st.nU = g.nU → st.bvs = g.bvWidths →
      srtsBvOk g.bvWidths g.srts = true → BvTabOk g.nU g.bvWidths →
      encNodes g L st k ns = some (st', n') → PoolSymInv st'
  | _, _, _, [], _, _, hp, _, _, _, _, he => by cases he; exact hp
  | _, _, _, _ :: _, _, _, hp, hnEq, hbvEq, hbvSrt, ht, he => by
    simp only [encNodes] at he
    split at he
    · rename_i st1 h1
      obtain ⟨hn1, hbv1⟩ := encState_cfg_encNode_aux h1
      exact poolSymInv_encNodes (poolSymInv_encNode hp hnEq hbvEq hbvSrt ht h1)
        (hn1.trans hnEq) (hbv1.trans hbvEq) hbvSrt ht he
    · cases he
where
  encState_cfg_encNode_aux {L k : Nat} {nd : Node} {st st' : EncState}
      (h : encNode g L st k nd = some st') : st'.nU = st.nU ∧ st'.bvs = st.bvs :=
    encNode_cfg h

/-! ### Structure of the quantifier pass -/

private theorem declOk_atom {g : Goal} {st : EncState} {k : Nat} {s : Srt}
    (hnEq : st.nU = g.nU) (hbvEq : st.bvs = g.bvWidths)
    (hbvSrt : srtsBvOk g.bvWidths g.srts = true) (hsEq : g.srts.get k = s) :
    FnSig.DeclOk st.nU st.bvs ⟨[], s⟩ := by
  refine ⟨by rw [hnEq, ← hsEq]; exact g.need_srt k, ?_⟩
  simp only [FnSig.bvOk, List.all_nil, Bool.and_true]
  rw [hbvEq, ← hsEq]; exact srtsBvOk_get hbvSrt k

private theorem encNode_inv {g : Goal} {L k : Nat} {st st' : EncState} {nd : Node}
    (hi : st.Inv) (hnEq : st.nU = g.nU) (hbvEq : st.bvs = g.bvWidths)
    (hbvSrt : srtsBvOk g.bvWidths g.srts = true)
    (h : encNode g L st k nd = some st') : st'.Inv := by
  cases nd with
  | atom s =>
    simp only [encNode] at h
    split at h
    · rename_i hsEq
      split at h
      · rename_i st1 h1
        exact (push_spec (addSym_spec hi (declOk_atom hnEq hbvEq hbvSrt hsEq) h1).1 h).1
      · cases h
    · cases h
  | qall _ _ _ _ | qex _ _ _ _ =>
    simp only [encNode] at h
    split at h
    · rename_i hsEq
      split at h
      · rename_i st1 h1
        exact (push_spec (addSym_spec hi (declOk_atom hnEq hbvEq hbvSrt hsEq) h1).1 h).1
      · cases h
    · cases h
  | app f args =>
    simp only [encNode] at h
    split at h
    · split at h
      · cases args with
        | nil => exact (push_spec hi h).1
        | cons _ _ => exact (pushApp_spec hi h).1
      · cases h
    · cases h
  | tt | ff => cases h
  | not _ | neg _ =>
    simp only [encNode, EncState.push1] at h
    split at h
    · exact (push_spec hi h).1
    · cases h
  | and _ _ | or _ _ | imp _ _ | iff _ _ | eq _ _ _
  | add _ _ | sub _ _ | le _ _ | lt _ _ | bvconcat _ _ _ _ =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact (push_spec hi h).1
    · cases h
  | intLit _ =>
    simp only [encNode] at h
    split at h
    · exact (pushLit_spec (dts := []) hi h).1
    · cases h
  | mulLit _ _ =>
    rcases st with ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, _ | ⟨z', mls⟩, mi⟩
    · simp [encNode] at h
    · simp only [encNode] at h
      split at h
      · simp only [withNat_eq, EncState.push2] at h
        refine (push_spec ?_ h).1
        exact ⟨hi.1, hi.2, hi.3, hi.4, hi.5, hi.6, hi.7, hi.8, hi.9, hi.10⟩
      · cases h
  | bvLit _ _ =>
    simp only [encNode] at h
    split at h
    · rename_i hsEq
      exact (pushBvLit_spec (dts := []) hi
        ⟨by rw [hnEq, ← hsEq]; exact g.need_srt k, by rw [hbvEq, ← hsEq]; exact srtsBvOk_get hbvSrt k⟩
        h).1
    · cases h
  | bvnot _ _ | bvneg _ _ =>
    simp only [encNode, encBvUn, EncState.push1] at h
    split at h
    · exact (push_spec hi h).1
    · cases h
  | bvand _ _ _ | bvor _ _ _ | bvxor _ _ _ | bvadd _ _ _ | bvsub _ _ _ | bvmul _ _ _
  | bvudiv _ _ _ | bvurem _ _ _ | bvsdiv _ _ _ | bvsrem _ _ _ | bvsmod _ _ _
  | bvshl _ _ _ | bvlshr _ _ _ | bvashr _ _ _ =>
    simp only [encNode, encBvBin, EncState.push2] at h
    split at h
    · exact (push_spec hi h).1
    · cases h
  | bvult _ _ _ | bvule _ _ _ | bvslt _ _ _ | bvsle _ _ _ =>
    simp only [encNode, encBvCmp, EncState.push2] at h
    split at h
    · exact (push_spec hi h).1
    · cases h
  | ite _ _ _ _ =>
    simp only [encNode] at h
    split at h
    · exact (pushPooled_spec hi h).1
    · cases h

private theorem encNodes_inv {g : Goal} :
    ∀ {L k n' : Nat} {ns : List Node} {st st' : EncState},
      st.Inv → st.nU = g.nU → st.bvs = g.bvWidths → srtsBvOk g.bvWidths g.srts = true →
      encNodes g L st k ns = some (st', n') → st'.Inv
  | _, _, _, [], _, _, hi, _, _, _, he => by cases he; exact hi
  | _, _, _, _ :: _, _, _, hi, hnEq, hbvEq, hbvSrt, he => by
    simp only [encNodes] at he
    split at he
    · rename_i st1 h1
      obtain ⟨hn1, hbv1⟩ := encNode_cfg h1
      exact encNodes_inv (encNode_inv hi hnEq hbvEq hbvSrt h1) (hn1.trans hnEq)
        (hbv1.trans hbvEq) hbvSrt he
    · cases he

/-- A `forall` node record. -/
private def IsForallRec (r : NodeRec) : Prop :=
  r.ar = .pooled ∧ NodeOp.ofUInt16? r.op = some .forallOp

private theorem TacticNodeOk.not_forall {r : NodeRec} (h : TacticNodeOk r) (hfa : IsForallRec r) :
    False := by
  obtain ⟨op, hop, hp⟩ := h.1 hfa.1
  rw [hfa.2] at hop; cases hop; cases hp

/-- The `forall` node `r` at index `j` of `st` has at least two children, all earlier nodes. -/
private def ForallSt (st : EncState) (j : Nat) (r : NodeRec) : Prop :=
  2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ st.pool.size ∧
    ∀ t < r.a1.toNat, ((st.pool[r.a0.toNat + t]?).getD 0).toNat < j

/-- Invariant of the quantifier pass: every node is a `TacticNodeOk` node or a `forall` node
whose index is in the assertion list. -/
private structure QWf (σ : QSt) : Prop where
  inv : σ.1.Inv
  nodes : ∀ (j : Nat) (r : NodeRec), σ.1.nodes[j]? = some r → TacticNodeOk r ∨ IsForallRec r
  fa : ∀ (j : Nat) (r : NodeRec), σ.1.nodes[j]? = some r → IsForallRec r →
    ForallSt σ.1 j r ∧ j ∈ σ.2
  pool : PoolSymInv σ.1
  tab : BvTabOk σ.1.nU σ.1.bvs

private theorem ForallSt.mono {st st' : EncState} {j : Nat} {r : NodeRec}
    (h : ForallSt st j r) (hp : st.pool.toList <+: st'.pool.toList) : ForallSt st' j r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, Nat.le_trans h2 (size_le hp), fun t ht => ?_⟩
  have hlt : r.a0.toNat + t < st.pool.size := by omega
  have h0 := h3 t ht
  rw [Array.getElem?_eq_getElem hlt] at h0
  rw [getElem?_of_prefix hp (Array.getElem?_eq_getElem hlt)]
  exact h0

private theorem qwf_ext {σ : QSt} {st' : EncState} {qs' : List Nat} (h : QWf σ) (hi : st'.Inv)
    (hl : σ.1.Le st') (hp : PoolSymInv st') (hqs : ∀ x ∈ σ.2, x ∈ qs')
    (hnew : ∀ j r, σ.1.nodes.size ≤ j → st'.nodes[j]? = some r →
      TacticNodeOk r ∨ (IsForallRec r ∧ ForallSt st' j r ∧ j ∈ qs')) :
    QWf (st', qs') := by
  have hold : ∀ j r, st'.nodes[j]? = some r → j < σ.1.nodes.size → σ.1.nodes[j]? = some r := by
    intro j r hj hlt
    have h0 := getElem?_of_prefix hl.nodes (Array.getElem?_eq_getElem hlt)
    rw [hj] at h0
    rw [Array.getElem?_eq_getElem hlt, Option.some.inj h0]
  refine ⟨hi, fun j r hj => ?_, fun j r hj hfa => ?_, hp, by rw [← hl.nU, ← hl.bvs]; exact h.tab⟩
  · by_cases hlt : j < σ.1.nodes.size
    · exact h.nodes j r (hold j r hj hlt)
    · rcases hnew j r (by omega) hj with h1 | h1
      · exact .inl h1
      · exact .inr h1.1
  · by_cases hlt : j < σ.1.nodes.size
    · obtain ⟨h1, h2⟩ := h.fa j r (hold j r hj hlt) hfa
      exact ⟨h1.mono hl.pool, hqs _ h2⟩
    · rcases hnew j r (by omega) hj with h1 | h1
      · exact (h1.not_forall hfa).elim
      · exact h1.2

private theorem qwf_cons {σ : QSt} (h : QWf σ) (a : Nat) : QWf (σ.1, a :: σ.2) :=
  qwf_ext h h.inv (.refl _) h.pool (fun _ hx => List.mem_cons_of_mem _ hx) fun _ _ hj hr =>
    absurd (lt_of_getElem? hr) (by omega)

private theorem qwf_push {σ : QSt} {st' : EncState} {r : NodeRec} (h : QWf σ)
    (hp : σ.1.push r = some st') (hr : TacticNodeOk r) : QWf (st', σ.2) ∧ σ.1.Le st' := by
  obtain ⟨i1, l1, -, hnode, hsz, -⟩ := push_spec h.inv hp
  refine ⟨qwf_ext h i1 l1 (poolSymInv_push hp h.pool) (fun _ hx => hx) fun j r' hj hr' => .inl ?_, l1⟩
  have hjlt := lt_of_getElem? hr'
  have : j = σ.1.nodes.size := by omega
  subst this; rw [hnode] at hr'; cases hr'; exact hr

private theorem qwf_addSym {σ : QSt} {st' : EncState} {src : SymSrc} {sig : FnSig} (h : QWf σ)
    (hd : FnSig.DeclOk σ.1.nU σ.1.bvs sig) (ha : σ.1.addSym src sig = some st') :
    QWf (st', σ.2) ∧ σ.1.Le st' := by
  obtain ⟨i1, l1, hn, -⟩ := addSym_spec h.inv hd ha
  refine ⟨qwf_ext h i1 l1 (poolSymInv_addSym h.pool hd h.tab ha) (fun _ hx => hx) fun j r hj hr => ?_, l1⟩
  rw [hn] at hr; have := lt_of_getElem? hr; omega

private theorem qwf_pushApp {σ : QSt} {st' : EncState} {m : Nat} {ids : List Nat} {s : Srt}
    (h : QWf σ) (hne : 1 ≤ ids.length) (hp : σ.1.pushApp m ids s = some st') :
    QWf (st', σ.2) ∧ σ.1.Le st' := by
  obtain ⟨i1, l1, -, hnode, hseg, hsz, -⟩ := pushApp_spec h.inv hp
  have h32 : (UInt32.ofNat m :: ids.map UInt32.ofNat).length < 2 ^ 32 :=
    hseg.len_lt (by rw [EncState.size_pool, ← i1.nPool]; exact i1.poolB)
  simp only [List.length_cons, List.length_map] at h32
  refine ⟨qwf_ext h i1 l1 (poolSymInv_pushApp h.pool hp) (fun _ hx => hx) fun j r' hj hr' => .inl ?_, l1⟩
  have hjlt := lt_of_getElem? hr'
  have : j = σ.1.nodes.size := by omega
  subst this; rw [hnode] at hr'; cases hr'
  exact tacticNodeOk_symApp _ _ (by omega) h32 _ _ _

private theorem pushLit_rec {st st' : EncState} {z : Int} (h : st.pushLit z = some st') :
    ∃ r, TacticNodeOk r ∧ st'.nodesR = r :: st.nodesR := by
  cases st; simp only [EncState.pushLit] at h
  split at h
  · simp only [withNat_eq] at h
    split at h
    · simp only [EncState.push, withNat_eq] at h
      split at h
      · cases h; exact ⟨_, tacticNodeOk_lit (by split <;> rfl) _ _ .int _ _, rfl⟩
      · cases h
    · cases h
  · cases h

private theorem qwf_pushLit {σ : QSt} {st' : EncState} {z : Int} (h : QWf σ)
    (hp : σ.1.pushLit z = some st') : QWf (st', σ.2) ∧ σ.1.Le st' := by
  obtain ⟨i1, l1, -, hsz, -⟩ := pushLit_spec (dts := []) h.inv hp
  obtain ⟨r, hr, hn⟩ := pushLit_rec hp
  refine ⟨qwf_ext h i1 l1 (poolSymInv_pushLit h.pool hp) (fun _ hx => hx) fun j r' hj hr' => .inl ?_, l1⟩
  have hjlt := lt_of_getElem? hr'
  have : j = σ.1.nodes.size := by omega
  subst this
  have hnode : st'.nodes[σ.1.nodes.size]? = some r := by
    simp [EncState.nodes, hn]
  rw [hnode] at hr'; cases hr'; exact hr

private theorem qwf_push1 {σ : QSt} {st' : EncState} {op : NodeOp} {a : Nat} {s : Srt}
    (hop : isTacticUnaryOp op = true) (h : QWf σ) (hp : σ.1.push1 op a s = some st') :
    QWf (st', σ.2) ∧ σ.1.Le st' :=
  qwf_push h hp (tacticNodeOk_inline1 hop _ _ _ _)

private theorem qwf_push2 {σ : QSt} {st' : EncState} {op : NodeOp} {a b : Nat} {s : Srt}
    (hop : isTacticBinaryOp op = true) (h : QWf σ) (hp : σ.1.push2 op a b s = some st') :
    QWf (st', σ.2) ∧ σ.1.Le st' :=
  qwf_push h hp (tacticNodeOk_inline2 hop _ _ _ _ _)

private theorem qwf_pushSymApp {σ : QSt} {st' : EncState} {m : Nat} {ids : List Nat} {s : Srt}
    (h : QWf σ) (hp : σ.1.pushSymApp m ids s = some st') : QWf (st', σ.2) ∧ σ.1.Le st' := by
  cases ids with
  | nil =>
    simp only [EncState.pushSymApp] at hp
    exact qwf_push h hp (tacticNodeOk_symRef _ _ _ _)
  | cons _ _ =>
    simp only [EncState.pushSymApp] at hp
    exact qwf_pushApp h (by simp) hp

private theorem seg_getElem? {α : Type} {pool : Array α} :
    ∀ {off : Nat} {seg : List α}, Seg pool off seg →
      ∀ (t : Nat) (ht : t < seg.length), pool[off + t]? = some seg[t]
  | _, [], _, t, ht => absurd ht (by simp)
  | _, _ :: _, ⟨h1, _⟩, 0, _ => by simpa using h1
  | off, _ :: _, ⟨_, h2⟩, t + 1, ht => by
    have := seg_getElem? h2 t (by simpa using ht)
    rw [show off + (t + 1) = off + 1 + t by omega]; simpa using this

private theorem qwf_forallOver {σ : QSt} {xs : List Nat} {b : Nat} {st' : EncState} {a : Nat}
    (hq : QWf σ) (h : σ.1.forallOver xs b = some (st', a)) :
    QWf (st', a :: σ.2) ∧ σ.1.Le st' := by
  cases xs with
  | nil =>
    simp only [EncState.forallOver, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨qwf_cons hq _, .refl _⟩
  | cons y ys =>
    simp only [EncState.forallOver] at h
    split at h
    · rename_i hall
      obtain ⟨st₁, h₁, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨i1, l1, -, hnode, hseg, hsz, -⟩ := pushPooled_spec hq.inv h₁
      have hnn : σ.1.nNodes = σ.1.nodes.size := by rw [hq.inv.nNodes, ← EncState.size_nodes]
      have h32 : ((y :: ys ++ [b]).map UInt32.ofNat).length < 2 ^ 32 :=
        hseg.len_lt (by rw [EncState.size_pool, ← i1.nPool]; exact i1.poolB)
      have hp32 : σ.1.pool.size < 2 ^ 32 := by
        have := hq.inv.poolB; rw [hq.inv.nPool, ← EncState.size_pool] at this
        unfold sizeBound at this; omega
      have hn32 : σ.1.nodes.size < 2 ^ 31 := by
        have := hq.inv.nodesB; rw [hnn] at this; unfold sizeBound at this; exact this
      simp only [List.length_map] at h32
      simp only [List.all_eq_true, decide_eq_true_eq] at hall
      refine ⟨qwf_ext hq i1 l1 (poolSymInv_pushPooled hq.pool h₁)
        (fun x hx => List.mem_cons_of_mem _ hx) fun j r hj hr => .inr ?_,
        l1⟩
      have hjlt := lt_of_getElem? hr
      have : j = σ.1.nodes.size := by omega
      subst this
      rw [hnode] at hr; cases hr
      refine ⟨⟨rfl, by simp [mkNodeRec, NodeOp.ofUInt16?_toUInt16]⟩, ?_, by rw [hnn]; exact .head _⟩
      refine ⟨?_, ?_, fun t ht => ?_⟩
      · show 2 ≤ (UInt32.ofNat (y :: ys ++ [b]).length).toNat
        rw [UInt32.toNat_ofNat_of_lt' h32]; simp
      · show (UInt32.ofNat σ.1.pool.size).toNat + (UInt32.ofNat (y :: ys ++ [b]).length).toNat ≤
          st₁.pool.size
        rw [UInt32.toNat_ofNat_of_lt' h32, UInt32.toNat_ofNat_of_lt' hp32]
        rcases hseg.bound with h0 | h0
        · simp at h0
        · simpa using h0
      · change t < (UInt32.ofNat (y :: ys ++ [b]).length).toNat at ht
        show ((st₁.pool[(UInt32.ofNat σ.1.pool.size).toNat + t]?).getD 0).toNat < σ.1.nodes.size
        rw [UInt32.toNat_ofNat_of_lt' h32] at ht
        rw [UInt32.toNat_ofNat_of_lt' hp32]
        have hg := seg_getElem? hseg t (by simpa using ht)
        rw [hg, Option.getD_some, List.getElem_map]
        have hmem := hall _ (List.getElem_mem ht)
        rw [hnn] at hmem
        rw [UInt32.toNat_ofNat_of_lt' (by have hU : UInt32.size = 4294967296 := rfl; omega)]
        exact hmem
    · cases h

/-- The bound-variable sorts of `env` are declared in `st`. -/
private def EnvOk (st : EncState) (env : List (Nat × Srt)) : Prop :=
  ∀ p ∈ env, Srt.DeclOk st.nU st.bvs p.2

private theorem EnvOk.mono {st st' : EncState} {env : List (Nat × Srt)} (h : EnvOk st env)
    (hl : st.Le st') : EnvOk st' env := fun p hp => by
  rw [← hl.nU, ← hl.bvs]; exact h p hp

private theorem qwf_addVars : ∀ (ss : List Srt) (σ : QSt) (st' : EncState) (vs : List (Nat × Srt)),
    QWf σ → (∀ s ∈ ss, Srt.DeclOk σ.1.nU σ.1.bvs s) → σ.1.addVars ss = some (st', vs) →
    QWf (st', σ.2) ∧ σ.1.Le st' ∧ vs.map (·.2) = ss
  | [], σ, st', vs, h, _, ha => by
    simp only [EncState.addVars, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact ⟨h, .refl _, rfl⟩
  | s :: ss, σ, st', vs, h, hd, ha => by
    simp only [EncState.addVars] at ha
    split at ha
    · rename_i st₁ h₁
      split at ha
      · rename_i st₂ h₂
        split at ha
        · rename_i st₃ vs₃ h₃
          simp only [Option.some.injEq, Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl⟩ := ha
          obtain ⟨q1, l1⟩ := qwf_addSym (σ := σ) h
            (FnSig.declOk_of (by simp) (hd s List.mem_cons_self)) h₁
          obtain ⟨q2, l2⟩ := qwf_push (σ := (st₁, σ.2)) q1 h₂ (tacticNodeOk_symRef _ _ _ _)
          obtain ⟨q3, l3, hm⟩ := qwf_addVars ss (st₂, σ.2) st₃ vs₃ q2
            (fun t ht => by
              rw [← (l1.trans l2).nU, ← (l1.trans l2).bvs]; exact hd t (List.mem_cons_of_mem _ ht))
            h₃
          exact ⟨q3, l1.trans (l2.trans l3), by simp [hm]⟩
        · cases ha
      · cases ha
    · cases ha

private theorem qwf_addSkolems (funs : List FnSig) (all : Bool) (ss : List Srt) (b : QTerm)
    (ts : List Srt) (xs : List Nat) :
    ∀ (rs : List Srt) (i : Nat) (σ : QSt) (st' : EncState) (sks : List (Nat × Srt)), QWf σ →
      (∀ t ∈ ts, Srt.DeclOk σ.1.nU σ.1.bvs t) → (∀ s ∈ rs, Srt.DeclOk σ.1.nU σ.1.bvs s) →
      σ.1.addSkolems funs all ss b ts xs i rs = some (st', sks) →
      QWf (st', σ.2) ∧ σ.1.Le st' ∧ sks.map (·.2) = rs
  | [], _, σ, st', sks, h, _, _, ha => by
    simp only [EncState.addSkolems, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact ⟨h, .refl _, rfl⟩
  | s :: rs, i, σ, st', sks, h, ht, hd, ha => by
    simp only [EncState.addSkolems] at ha
    split at ha
    · rename_i st₁ h₁
      split at ha
      · rename_i st₂ h₂
        split at ha
        · rename_i st₃ sks₃ h₃
          simp only [Option.some.injEq, Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl⟩ := ha
          obtain ⟨q1, l1⟩ := qwf_addSym (σ := σ) h
            (FnSig.declOk_of ht (hd s List.mem_cons_self)) h₁
          obtain ⟨q2, l2⟩ := qwf_pushSymApp (σ := (st₁, σ.2)) q1 h₂
          have l12 := l1.trans l2
          obtain ⟨q3, l3, hm⟩ := qwf_addSkolems funs all ss b ts xs rs (i + 1) (st₂, σ.2) st₃
            sks₃ q2 (fun t ht' => by rw [← l12.nU, ← l12.bvs]; exact ht t ht')
            (fun t ht' => by
              rw [← l12.nU, ← l12.bvs]; exact hd t (List.mem_cons_of_mem _ ht')) h₃
          exact ⟨q3, l12.trans l3, by simp [hm]⟩
        · cases ha
      · cases ha
    · cases ha

/-- `e` encodes terms with bound variables `env` preserving `QWf`. -/
private def QSpec (env : List (Nat × Srt)) (e : QSt → Option (QSt × Nat × Srt)) : Prop :=
  ∀ σ σ' a s, QWf σ → EnvOk σ.1 env → e σ = some (σ', a, s) → QWf σ' ∧ σ.1.Le σ'.1

private theorem qwf_encQBin {env : List (Nat × Srt)} {op : NodeOp} {sa s : Srt}
    {ea eb : QSt → Option (QSt × Nat × Srt)} (hop : isTacticBinaryOp op = true)
    (ha : QSpec env ea) (hb : QSpec env eb) : QSpec env fun σ => encQBin σ op sa s ea eb := by
  intro σ σ' x s' hq he h
  simp only [encQBin] at h
  split at h
  · rename_i σ₁ a' sa' h₁
    obtain ⟨q1, l1⟩ := ha σ σ₁ a' sa' hq he h₁
    split at h
    · split at h
      · rename_i σ₂ b' sb' h₂
        obtain ⟨q2, l2⟩ := hb σ₁ σ₂ b' sb' q1 (he.mono l1) h₂
        split at h
        · obtain ⟨st₃, h₃, he'⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he'
          obtain ⟨rfl, -, -⟩ := he'
          obtain ⟨q3, l3⟩ := qwf_push2 hop q2 h₃
          exact ⟨q3, l1.trans (l2.trans l3)⟩
        · cases h
      · cases h
    · cases h
  · cases h

private theorem qwf_encQA1 {all : Bool} {ss : List Srt} {xs : List (Nat × Srt)} {h : Nat}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)}
    (heb : ∀ pos neg env, QSpec env (eb pos neg env)) {σ σ' : QSt} (hq : QWf σ)
    (hx : EnvOk σ.1 xs) (hss : ∀ s ∈ ss, Srt.DeclOk σ.1.nU σ.1.bvs s)
    (he : encQA1 all ss xs h eb σ = some σ') : QWf σ' ∧ σ.1.Le σ'.1 := by
  unfold encQA1 at he
  split at he
  · rename_i st₁ ys h₁
    obtain ⟨q1, l1, hm⟩ := qwf_addVars ss σ st₁ ys hq hss h₁
    split at he
    · rename_i st₂ as₂ φ h₂
      have hxy : EnvOk st₁ (xs ++ ys) := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hx.mono l1 p hp
        · have : p.2 ∈ ss := by rw [← hm]; exact List.mem_map_of_mem hp
          rw [← l1.nU, ← l1.bvs]; exact hss _ this
      obtain ⟨q2, l2⟩ := heb all (!all) (xs ++ ys) (st₁, σ.2) (st₂, as₂) φ .bool q1 hxy h₂
      split at he
      · rename_i st₃ c₁ h₃
        obtain ⟨q3, l3⟩ : QWf (st₃, as₂) ∧ st₂.Le st₃ := by
          cases all with
          | true =>
            obtain ⟨st₃', h₃', he₃⟩ := Option.map_eq_some_iff.mp h₃
            simp only [Prod.mk.injEq] at he₃
            obtain ⟨rfl, -⟩ := he₃
            exact qwf_push2 (σ := (st₂, as₂)) rfl q2 h₃'
          | false =>
            obtain ⟨st₃a, h₃a, h₃b⟩ := Option.bind_eq_some_iff.mp h₃
            obtain ⟨st₃', h₃', he₃⟩ := Option.map_eq_some_iff.mp h₃b
            simp only [Prod.mk.injEq] at he₃
            obtain ⟨rfl, -⟩ := he₃
            obtain ⟨qa, la⟩ := qwf_push1 (σ := (st₂, as₂)) rfl q2 h₃a
            obtain ⟨qb, lb⟩ := qwf_push2 (σ := (st₃a, as₂)) rfl qa h₃'
            exact ⟨qb, la.trans lb⟩
        obtain ⟨⟨st₄, a₁⟩, h₄, rfl⟩ := Option.map_eq_some_iff.mp he
        obtain ⟨q4, l4⟩ := qwf_forallOver (σ := (st₃, as₂)) q3 h₄
        exact ⟨q4, l1.trans (l2.trans (l3.trans l4))⟩
      · cases he
    · cases he
  · cases he

private theorem qwf_encQA2 {funs : List FnSig} {all : Bool} {ss : List Srt} {b : QTerm}
    {xs : List (Nat × Srt)} {h : Nat}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)}
    (heb : ∀ pos neg env, QSpec env (eb pos neg env)) {σ σ' : QSt} (hq : QWf σ)
    (hx : EnvOk σ.1 xs) (hss : ∀ s ∈ ss, Srt.DeclOk σ.1.nU σ.1.bvs s)
    (he : encQA2 funs all ss b xs h eb σ = some σ') : QWf σ' ∧ σ.1.Le σ'.1 := by
  unfold encQA2 at he
  split at he
  · rename_i st₁ sks h₁
    obtain ⟨q1, l1, hm⟩ := qwf_addSkolems funs all ss b (xs.map (·.2)) (xs.map (·.1)) ss 0 σ
      st₁ sks hq (fun t ht => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht; exact hx p hp) hss h₁
    split at he
    · rename_i st₂ as₂ φ h₂
      have hxy : EnvOk st₁ (xs ++ sks) := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hx.mono l1 p hp
        · have : p.2 ∈ ss := by rw [← hm]; exact List.mem_map_of_mem hp
          rw [← l1.nU, ← l1.bvs]; exact hss _ this
      obtain ⟨q2, l2⟩ := heb (!all) all (xs ++ sks) (st₁, σ.2) (st₂, as₂) φ .bool q1 hxy h₂
      split at he
      · rename_i st₃ h₃
        obtain ⟨q3, l3⟩ : QWf (st₃, as₂) ∧ st₂.Le st₃ := by
          cases all with
          | true => exact qwf_push2 (σ := (st₂, as₂)) rfl q2 h₃
          | false => exact qwf_push2 (σ := (st₂, as₂)) rfl q2 h₃
        obtain ⟨⟨st₄, a₂⟩, h₄, rfl⟩ := Option.map_eq_some_iff.mp he
        obtain ⟨q4, l4⟩ := qwf_forallOver (σ := (st₃, as₂)) q3 h₄
        exact ⟨q4, l1.trans (l2.trans (l3.trans l4))⟩
      · cases he
    · cases he
  · cases he

private theorem qwf_encQJob {funs : List FnSig} {all pos neg : Bool} {ss : List Srt} {b : QTerm}
    {xs : List (Nat × Srt)} {h : Nat}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)}
    (heb : ∀ pos neg env, QSpec env (eb pos neg env)) {σ σ' : QSt} (hq : QWf σ)
    (hx : EnvOk σ.1 xs) (he : encQJob funs all pos neg ss b xs h eb σ = some σ') :
    QWf σ' ∧ σ.1.Le σ'.1 := by
  unfold encQJob at he
  split at he
  · cases he
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
      List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hss : ∀ s ∈ ss, Srt.DeclOk σ.1.nU σ.1.bvs s := fun s hs => hc.2 s hs
    split at he
    · rename_i σ₁ h₁
      obtain ⟨q1, l1⟩ : QWf σ₁ ∧ σ.1.Le σ₁.1 := by
        generalize (if all then pos else neg) = e₁ at h₁
        cases e₁
        · cases h₁; exact ⟨hq, .refl _⟩
        · exact qwf_encQA1 heb hq hx hss h₁
      generalize (if all then neg else pos) = e₂ at he
      cases e₂
      · cases he; exact ⟨q1, l1⟩
      · obtain ⟨q2, l2⟩ := qwf_encQA2 heb q1 (hx.mono l1)
          (fun s hs => by rw [← l1.nU, ← l1.bvs]; exact hss s hs) he
        exact ⟨q2, l1.trans l2⟩
    · cases he

private theorem qwf_encQNest {funs : List FnSig} {pos neg all : Bool} {ss : List Srt} {b : QTerm}
    {env : List (Nat × Srt)}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)}
    (heb : ∀ pos neg env, QSpec env (eb pos neg env)) :
    QSpec env (encQNest funs pos neg env all ss b eb) := by
  intro σ σ' x s hq hv he
  unfold encQNest at he
  split at he
  · rename_i st₁ h₁
    have hdecl : FnSig.DeclOk σ.1.nU σ.1.bvs ⟨env.map (·.2), .bool⟩ :=
      FnSig.declOk_of (fun t ht => by
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ht; exact hv p hp') (declOk_bool _ _)
    obtain ⟨q1, l1⟩ := qwf_addSym hq hdecl h₁
    split at he
    · rename_i st₂ h₂
      obtain ⟨q2, l2⟩ := qwf_pushSymApp (σ := (st₁, σ.2)) q1 h₂
      split at he
      · rename_i st₃ zs h₃
        have l12 := l1.trans l2
        obtain ⟨q3, l3, hzs⟩ := qwf_addVars (env.map (·.2)) (st₂, σ.2) st₃ zs q2
          (fun t ht => by
            obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ht
            rw [← l12.nU, ← l12.bvs]; exact hv p hp') h₃
        split at he
        · rename_i st₄ h₄
          obtain ⟨q4, l4⟩ := qwf_pushSymApp (σ := (st₃, σ.2)) q3 h₄
          obtain ⟨σ'', h₅, he'⟩ := Option.map_eq_some_iff.mp he
          simp only [Prod.mk.injEq] at he'
          obtain ⟨rfl, -, -⟩ := he'
          have hz : EnvOk st₄ zs := by
            intro p hp'
            have : p.2 ∈ env.map (·.2) := by rw [← hzs]; exact List.mem_map_of_mem hp'
            obtain ⟨q, hq', he⟩ := List.mem_map.mp this
            have l14 := l12.trans (l3.trans l4)
            rw [← he, ← l14.nU, ← l14.bvs]; exact hv q hq'
          obtain ⟨q5, l5⟩ := qwf_encQJob (σ := (st₄, σ.2)) heb q4 hz h₅
          exact ⟨q5, l12.trans (l3.trans (l4.trans l5))⟩
        · cases he
      · cases he
    · cases he
  · cases he

mutual

private theorem qwf_encQ {g : Goal} {L n : Nat} :
    ∀ (t : QTerm) (pos neg : Bool) (env : List (Nat × Srt)),
      QSpec env (fun σ => encQ g L n pos neg env σ t)
  | .gnd k, pos, neg, env => by
    intro σ σ' x s hq _ h
    simp only [encQ] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨hq, .refl _⟩
    · cases h
  | .bvar i, pos, neg, env => by
    intro σ σ' x s hq _ h
    simp only [encQ] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨hq, .refl _⟩
    · cases h
  | .app f args, pos, neg, env => by
    intro σ σ' x s hq hv h
    simp only [encQ] at h
    split at h
    · rename_i sig hf
      split at h
      · rename_i σ₁ ids h₁
        obtain ⟨q1, l1⟩ := qwf_encQArgs args (pos || neg) (pos || neg) env sig.args σ σ₁ ids hq hv h₁
        obtain ⟨st₂, h₂, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -, -⟩ := he
        obtain ⟨q2, l2⟩ := qwf_pushSymApp q1 h₂
        exact ⟨q2, l1.trans l2⟩
      · cases h
    · cases h
  | .not a, pos, neg, env => by
    intro σ σ' x s hq hv h
    simp only [encQ] at h
    split at h
    · rename_i σ₁ a' h₁
      obtain ⟨q1, l1⟩ := qwf_encQ a neg pos env σ σ₁ a' .bool hq hv h₁
      obtain ⟨st₂, h₂, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      obtain ⟨q2, l2⟩ := qwf_push1 rfl q1 h₂
      exact ⟨q2, l1.trans l2⟩
    · cases h
  | .neg a, pos, neg, env => by
    intro σ σ' x s hq hv h
    simp only [encQ] at h
    split at h
    · rename_i σ₁ a' h₁
      obtain ⟨q1, l1⟩ := qwf_encQ a pos neg env σ σ₁ a' .int hq hv h₁
      obtain ⟨st₂, h₂, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      obtain ⟨q2, l2⟩ := qwf_push1 rfl q1 h₂
      exact ⟨q2, l1.trans l2⟩
    · cases h
  | .mulLit z a, pos, neg, env => by
    intro σ σ' x s hq hv h
    simp only [encQ] at h
    split at h
    · rename_i σ₁ a' h₁
      obtain ⟨q1, l1⟩ := qwf_encQ a pos neg env σ σ₁ a' .int hq hv h₁
      split at h
      · rename_i st₂ h₂
        obtain ⟨q2, l2⟩ := qwf_pushLit q1 h₂
        obtain ⟨st₃, h₃, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -, -⟩ := he
        obtain ⟨q3, l3⟩ := qwf_push2 (σ := (st₂, σ₁.2)) rfl q2 h₃
        exact ⟨q3, l1.trans (l2.trans l3)⟩
      · cases h
    · cases h
  | .and a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a pos neg env) (qwf_encQ b pos neg env)
  | .or a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a pos neg env) (qwf_encQ b pos neg env)
  | .imp a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a neg pos env) (qwf_encQ b pos neg env)
  | .iff a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a (pos || neg) (pos || neg) env)
      (qwf_encQ b (pos || neg) (pos || neg) env)
  | .eq _ a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a (pos || neg) (pos || neg) env)
      (qwf_encQ b (pos || neg) (pos || neg) env)
  | .add a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a pos neg env) (qwf_encQ b pos neg env)
  | .sub a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a pos neg env) (qwf_encQ b pos neg env)
  | .le a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a pos neg env) (qwf_encQ b pos neg env)
  | .lt a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a pos neg env) (qwf_encQ b pos neg env)
  | .qall _ b, pos, neg, env => qwf_encQNest fun pos neg env => qwf_encQ b pos neg env
  | .qex _ b, pos, neg, env => qwf_encQNest fun pos neg env => qwf_encQ b pos neg env
  termination_by structural t => t

private theorem qwf_encQArgs {g : Goal} {L n : Nat} :
    ∀ (as : QArgs) (pos neg : Bool) (env : List (Nat × Srt)) (ss : List Srt) (σ σ' : QSt)
      (ids : List Nat), QWf σ → EnvOk σ.1 env →
      encQArgs g L n pos neg env σ ss as = some (σ', ids) → QWf σ' ∧ σ.1.Le σ'.1
  | .nil, _, _, _, [], σ, σ', ids, hq, _, h => by
    simp only [encQArgs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨hq, .refl _⟩
  | .cons a as, pos, neg, env, s :: ss, σ, σ', ids, hq, hv, h => by
    simp only [encQArgs] at h
    split at h
    · rename_i σ₁ a' sa h₁
      obtain ⟨q1, l1⟩ := qwf_encQ a pos neg env σ σ₁ a' sa hq hv h₁
      split at h
      · split at h
        · rename_i σ₂ ids₂ h₂
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          obtain ⟨q2, l2⟩ := qwf_encQArgs as pos neg env ss σ₁ σ₂ ids₂ q1 (hv.mono l1) h₂
          exact ⟨q2, l1.trans l2⟩
        · cases h
      · cases h
    · cases h
  | .nil, _, _, _, _ :: _, _, _, _, _, _, h => by simp [encQArgs] at h
  | .cons _ _, _, _, _, [], _, _, _, _, _, h => by simp [encQArgs] at h
  termination_by structural as => as

end

private theorem qwf_encQuants {g : Goal} {L n : Nat} :
    ∀ (qs : List QItem) (σ σ' : QSt), QWf σ → encQuants g L n σ qs = some σ' →
      QWf σ' ∧ σ.1.Le σ'.1
  | [], σ, σ', hq, h => by cases h; exact ⟨hq, .refl _⟩
  | q :: qs, σ, σ', hq, h => by
    simp only [encQuants] at h
    split at h
    · split at h
      · rename_i σ₁ h₁
        obtain ⟨q1, l1⟩ := qwf_encQJob (fun pos neg env => qwf_encQ q.b pos neg env) hq
          (fun _ hp => absurd hp List.not_mem_nil) h₁
        obtain ⟨q2, l2⟩ := qwf_encQuants qs σ₁ σ' q1 h
        exact ⟨q2, l1.trans l2⟩
      · cases h
    · cases h

/-- The final state of `encode g` satisfies `QWf`. -/
private theorem encode_qwf {g : Goal} {p : SundanceProb} (h : encode g = some p) :
    ∃ (st : EncState) (qas : List Nat) (L : Nat), QWf (st, qas) ∧ st.nU = g.nU ∧
      st.bvs = g.bvWidths ∧
      p = mkSundanceProb (mkSorts st.nU st.bvs g.ds) (st.symsR.reverse.map (·.wireRec g.dts)).toArray
        st.nodes st.pool st.lits
        ((g.roots.map fun r => UInt32.ofNat (Goal.nid L r)) ++ qas.reverse.map UInt32.ofNat).toArray
        #[] (g.dts.map DtSpec.toWire).toArray := by
  unfold encode at h
  split at h
  · rename_i rest _
    split at h
    · rename_i st0 hstart
      dsimp only at h
      split at h
      · rename_i F n hF
        split at h
        · rename_i st qas hQ
          split at h
          · rename_i hok
            cases h
            rw [Bool.and_eq_true, Bool.and_eq_true] at hok
            obtain ⟨⟨hok, hdts⟩, -⟩ := hok
            simp only [Goal.dtsOk, Bool.and_eq_true, List.all_eq_true] at hdts
            obtain ⟨⟨⟨⟨⟨hdtSrt, hdtFun⟩, -⟩, -⟩, -⟩, -⟩ := hdts
            simp only [Goal.finalOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
            obtain ⟨⟨⟨⟨_, hbvW⟩, hbvSrt⟩, hbvFun⟩, hsz⟩ := hok
            have ht : BvTabOk g.nU g.bvWidths := ⟨hsz, hbvW⟩
            have hinitWf : EncStateWf ⟨[], 0, initNodes.reverse, 2, [], 0, [], 0,
                g.nU, g.bvWidths, mulLits rest, 2⟩ := by
              refine ⟨by simp, fun r hr => ?_⟩
              simp only [initNodes, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.mem_append, List.mem_singleton] at hr
              rcases hr with rfl | rfl
              · exact tacticNodeOk_inline0 .boolFalse .bool
              · exact tacticNodeOk_inline0 .boolTrue .bool
            have hst0Wf : EncStateWf st0 := by
              unfold EncState.start at hstart
              split at hstart
              · rename_i st1 h1
                exact encState_addLits_wf (encState_addFuns_wf hinitWf h1) hstart
              · cases hstart
            have hst0Cfg : st0.nU = g.nU ∧ st0.bvs = g.bvWidths := by
              unfold EncState.start at hstart
              split at hstart
              · rename_i st1 h1
                obtain ⟨h1a, h1b⟩ := encState_cfg_addFuns h1
                obtain ⟨h2a, h2b⟩ := encState_cfg_addLits hstart
                exact ⟨h2a.trans h1a, h2b.trans h1b⟩
              · cases hstart
            have hst0P : PoolSymInv st0 := by
              unfold EncState.start at hstart
              split at hstart
              · rename_i st1 h1
                exact poolSymInv_addLits
                  (poolSymInv_addFuns ⟨rfl, by simp⟩
                    (fun sig hs => ⟨g.need_fun hs, hbvFun sig hs⟩) ht h1) hstart
              · cases hstart
            have hst0Inv : st0.Inv :=
              (start_spec (⟨[], [], .leaf ⟨.bool, True⟩⟩ : Ctx) hbvSrt hbvFun hdtSrt hdtFun hstart).1.inv
            have hFWf := encNodes_wf hst0Wf hF
            obtain ⟨hFnU, hFbvs⟩ := encNodes_cfg hF
            have hFnU' : F.nU = g.nU := hFnU.trans hst0Cfg.1
            have hFbvs' : F.bvs = g.bvWidths := hFbvs.trans hst0Cfg.2
            have hFInv := encNodes_inv hst0Inv hst0Cfg.1 hst0Cfg.2 hbvSrt hF
            have hFP := poolSymInv_encNodes hst0P hst0Cfg.1 hst0Cfg.2 hbvSrt ht hF
            have hok0 : ∀ j r, F.nodes[j]? = some r → TacticNodeOk r := fun j r hj =>
              hFWf.2 r (by
                have := List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hj)
                simpa [EncState.nodes] using this)
            have hq0 : QWf (F, []) :=
              ⟨hFInv, fun j r hj => .inl (hok0 j r hj),
                fun j r hj hfa => ((hok0 j r hj).not_forall hfa).elim, hFP,
                by rw [hFnU', hFbvs']; exact ht⟩
            obtain ⟨hq, hl⟩ := qwf_encQuants _ (F, []) (st, qas) hq0 hQ
            exact ⟨st, qas, _, hq, hl.nU.symm.trans hFnU', hl.bvs.symm.trans hFbvs', rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Every problem returned by `encode g` satisfies `TacticProbWf g.nU g.bvWidths`. -/
theorem encode_tacticWf {g : Goal} {p : SundanceProb} (h : encode g = some p) :
    TacticProbWf g.nU g.bvWidths g.ds p := by
  obtain ⟨st, qas, L, hq, hnU, hbvs, rfl⟩ := encode_qwf h
  have hn32 : st.nodes.size < 2 ^ 32 := by
    have h1 : st.nNodes < sizeBound := hq.inv.nodesB
    have h2 : st.nNodes = st.nodesR.length := hq.inv.nNodes
    rw [EncState.size_nodes]; unfold sizeBound at h1; omega
  refine ⟨by rw [← hnU, ← hbvs]; exact hq.tab, by simp [mkSundanceProb, hnU, hbvs], ?_, ?_⟩
  · intro r hr
    simp only [mkSundanceProb] at hr
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
    rw [Array.getElem?_toList] at hj
    exact hq.nodes j r hj
  · intro j r hj har hop
    simp only [mkSundanceProb] at hj ⊢
    obtain ⟨⟨h1, h2, h3⟩, hmem⟩ := hq.fa j r hj ⟨har, hop⟩
    have hjlt : j < 2 ^ 32 := by have := lt_of_getElem? hj; omega
    refine ⟨h1, h2, h3, UInt32.ofNat j, ?_, UInt32.toNat_ofNat_of_lt' hjlt⟩
    simp only [List.mem_append, List.mem_map, List.mem_reverse]
    exact .inr ⟨j, hmem, rfl⟩

private theorem encode_syms_argSorts_lt {g : Goal} {p : SundanceProb} (h : encode g = some p) :
    ∀ sr ∈ p.syms.toList, ∀ j < sr.arity.toNat,
      ((p.pool[sr.argPoolOff.toNat + j]?).getD 0).toNat < g.nU + 3 + g.bvWidths.length := by
  obtain ⟨st, qas, L, hq, hnU, hbvs, rfl⟩ := encode_qwf h
  intro sr hsr j hj
  simp only [mkSundanceProb, List.toList_toArray, List.mem_map, List.mem_reverse] at hsr
  obtain ⟨e, he, rfl⟩ := hsr
  simpa [mkSundanceProb, hnU, hbvs, SymEntry.wireRec] using (hq.pool.2 e he).2 j hj

private theorem sigExt_eq_probToSig {nU : Nat} {bvs ds : List Nat} {p q : SundanceProb}
    (hwf : TacticProbWf nU bvs ds p) (hf : ProbExtendsFacts p q)
    (hargLt : ∀ sr ∈ p.syms.toList, ∀ j < sr.arity.toNat,
      ((p.pool[sr.argPoolOff.toNat + j]?).getD 0).toNat < nU + 3 + bvs.length) :
    q.toProb.sigExt = probToSig p := by
  obtain ⟨xp, hxp⟩ := hf.pool
  have hqs : q.toProb.sorts = mkSorts nU bvs ds := by
    simp [SundanceProb.toProb, hf.sorts, hwf.sorts]
  have hresEq : q.toProb.resolvedSortsExt =
      resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[] := by
    simp [Prob.resolvedSortsExt, hqs]
  unfold Prob.sigExt probToSig dagToSig probToDag
  dsimp only
  rw [hresEq, maxUsortBound_mkSorts hwf.tab, maxDtBound_mkSorts hwf.tab, hwf.sorts]
  congr 1
  simp only [SundanceProb.toProb, hf.syms]
  apply List.map_congr_left
  intro sr hsr
  have hbo := hf.symsOk sr hsr
  unfold Prob.symFunSigExt decodeSymFunSig
  dsimp only
  simp only [Prob.resolvedSortsExt, hf.sorts, hwf.sorts]
  congr 1
  · rw [resolveSortList_eq_map_range hwf.tab (pool := p.pool) hbo (hargLt sr hsr)]
    dsimp only
    apply List.map_congr_left
    intro j hj
    have hj' : j < sr.arity.toNat := List.mem_range.mp hj
    rw [hxp, Array.getElem?_append_left (by omega)]
  · rw [resolvedSortsExt_mkSorts_getElem? hwf.tab]

/-! ### Limb, symbol-application, and node evaluation agreement -/

private theorem extractLitLimbs?_decodeLimbsNat (lits : Array UInt64) :
    ∀ (off count : Nat), off + count ≤ lits.size →
      ∃ limbs, extractLitLimbs? lits off count = some limbs ∧
        limbsToNat limbs = decodeLimbsNat lits off count
  | _, 0, _ => ⟨[], rfl, rfl⟩
  | off, count + 1, hle => by
    have hlt : off < lits.size := by omega
    obtain ⟨rest, hrest, hnat⟩ := extractLitLimbs?_decodeLimbsNat lits (off + 1) count (by omega)
    refine ⟨lits[off] :: rest, ?_, ?_⟩
    · simp [extractLitLimbs?, hlt, hrest]
    · simp only [limbsToNat, decodeLimbsNat, Array.getD, hlt, ↓reduceDIte, hnat, Nat.mul_comm]
      rfl

private theorem decodeLimbsNat_append_left (lits xl : Array UInt64) :
    ∀ (off k : Nat), off + k ≤ lits.size →
      decodeLimbsNat (lits ++ xl) off k = decodeLimbsNat lits off k
  | _, 0, _ => rfl
  | off, k + 1, hle => by
    have hltP : off < lits.size := by omega
    have hltA : off < (lits ++ xl).size := by rw [Array.size_append]; omega
    unfold decodeLimbsNat
    rw [Array.getD, Array.getD]
    simp only [hltA, hltP, ↓reduceDIte]
    rw [decodeLimbsNat_append_left lits xl (off + 1) k (by omega)]
    exact congrArg
      (fun u : UInt64 => u.toNat + 2 ^ 64 * decodeLimbsNat lits (off + 1) k)
      (Array.getElem_append_left hltP)

private theorem castDynArgs?_of_buildArgsVal? {sig : Sig} {M : Model sig} :
    ∀ {dom : List SmtSort} {dvs : List (DynVal M.R M.U M.D)} {args : M.Args dom},
      buildArgsVal? dom (dvs.map Option.some) = some args →
      castDynArgs? dom dvs = some args
  | [], [], _, h => by cases h; rfl
  | σ :: σs, dv :: dvs, _, h => by
    rcases dv with ⟨σ', v⟩
    simp only [List.map_cons, buildArgsVal?, castVal?, bind, Option.bind] at h
    by_cases heq : σ' = σ
    · subst heq
      simp only [↓reduceDIte] at h
      cases hrest : buildArgsVal? σs (dvs.map Option.some) with
      | none => rw [hrest] at h; cases h
      | some rest =>
        rw [hrest] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [castDynArgs?, castDynVal?, ↓reduceDIte, bind, Option.bind,
          castDynArgs?_of_buildArgsVal? hrest]
    · simp only [heq, ↓reduceDIte] at h; cases h
  | [], _ :: _, _, h => by simp [buildArgsVal?] at h
  | _ :: _, [], _, h => by simp [buildArgsVal?] at h

private theorem buildArgsVal?_all_isSome {sig : Sig} {M : Model sig} :
    ∀ {dom : List SmtSort} {xs : List (Option (DynVal M.R M.U M.D))} {av : M.Args dom},
      buildArgsVal? dom xs = some av → ∀ x ∈ xs, x.isSome = true
  | [], xs, _, hba, _, hx => by cases xs <;> simp [buildArgsVal?] at hba; cases hx
  | σ :: σs, [], _, hba, _, _ => by simp [buildArgsVal?] at hba
  | σ :: σs, y :: ys, _, hba, x, hx => by
    simp only [buildArgsVal?, bind, Option.bind] at hba
    cases hy : castVal? σ y with
    | none => rw [hy] at hba; cases hba
    | some _ =>
      rw [hy] at hba
      cases hys : buildArgsVal? σs ys with
      | none => rw [hys] at hba; cases hba
      | some _ =>
        rcases List.mem_cons.mp hx with rfl | hx
        · cases x <;> simp [castVal?] at hy; rfl
        · exact buildArgsVal?_all_isSome hys x hx

private noncomputable def transportModel {s1 s2 : Sig} (h : s1 = s2) (M : Model s1) : Model s2 where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := by cases h; exact M.sym
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

private theorem evalUnaryOp_imp_evalDagPureOp? {sig1 sig2 : Sig} (d : DagView)
    (M1 : Model sig1) (M2 : Model sig2)
    (hR : M1.R = M2.R) (hU : M1.U = M2.U) (hD : M1.D = M2.D)
    (op : NodeOp) (declSort : SmtSort) (a1 : UInt32) (c0 : Nat)
    (v0 dv : DynVal M1.R M1.U M1.D)
    (hop : isTacticUnaryOp op = true)
    (hev : evalUnaryOp M1 op declSort a1 v0 = some dv) :
    evalDagPureOp? d M2 op declSort [c0] [hR ▸ hU ▸ hD ▸ v0] = some (hR ▸ hU ▸ hD ▸ dv) := by
  cases M1 with | mk R1 rf1 U1 u1 D1 d1 sym1 dz1 mz1 dr1 =>
  cases M2 with | mk R2 rf2 U2 u2 D2 d2 sym2 dz2 mz2 dr2 =>
  dsimp only at hR hU hD; subst hR; subst hU; subst hD
  rcases v0 with ⟨σ0, x0⟩
  cases op <;> try (simp [isTacticUnaryOp] at hop; done)
  · cases σ0 <;> (try (unfold evalUnaryOp at hev; cases hev; done))
    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  · cases σ0 <;> (try (unfold evalUnaryOp at hev; cases hev; done))
    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  · cases σ0 <;> (try (unfold evalUnaryOp at hev; cases hev; done))
    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel; rfl
  · cases σ0 <;> (try (unfold evalUnaryOp at hev; cases hev; done))
    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel; rfl

private theorem evalBvDite_eq_some {R : Type} {U D : Nat → Type} {τ : SmtSort}
    (f : ∀ {w : Nat}, BitVec w → BitVec w → Value R U D τ)
    {w₀ w₁ : Nat} {x₀ : BitVec w₀} {x₁ : BitVec w₁} {dv : DynVal R U D}
    (hev : (if h : w₀ = w₁ then some (⟨τ, f (h ▸ x₀) x₁⟩ : DynVal R U D) else none) = some dv) :
    ∃ h : w₀ = w₁, dv = ⟨τ, f (h ▸ x₀) x₁⟩ := by
  by_cases h : w₀ = w₁
  · subst h
    simp only [↓reduceDIte, Option.some.injEq] at hev
    exact ⟨rfl, hev.symm⟩
  · simp [h] at hev

private theorem evalBvDite_same_eq_some {R : Type} {U D : Nat → Type}
    (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w)
    {w₀ w₁ : Nat} {x₀ : BitVec w₀} {x₁ : BitVec w₁} {dv : DynVal R U D}
    (hev : (if h : w₀ = w₁ then some (⟨.bv w₁, f (h ▸ x₀) x₁⟩ : DynVal R U D) else none) =
      some dv) :
    ∃ h : w₀ = w₁, dv = ⟨.bv w₁, f (h ▸ x₀) x₁⟩ := by
  by_cases h : w₀ = w₁
  · subst h
    simp only [↓reduceDIte, Option.some.injEq] at hev
    exact ⟨rfl, hev.symm⟩
  · simp [h] at hev

private theorem evalBinaryOp_imp_evalDagPureOp? {sig1 sig2 : Sig} (d : DagView)
    (M1 : Model sig1) (M2 : Model sig2)
    (hR : M1.R = M2.R) (hU : M1.U = M2.U) (hD : M1.D = M2.D)
    (op : NodeOp) (declSort : SmtSort) (c0 c1 : Nat)
    (v0 v1 dv : DynVal M1.R M1.U M1.D)
    (hop : isTacticBinaryOp op = true)
    (hev : evalBinaryOp M1 op v0 v1 = some dv) :
    evalDagPureOp? d M2 op declSort [c0, c1]
      [hR ▸ hU ▸ hD ▸ v0, hR ▸ hU ▸ hD ▸ v1] = some (hR ▸ hU ▸ hD ▸ dv) := by
  cases M1 with | mk R1 rf1 U1 u1 D1 d1 sym1 dz1 mz1 dr1 =>
  cases M2 with | mk R2 rf2 U2 u2 D2 d2 sym2 dz2 mz2 dr2 =>
  dsimp only at hR hU hD; subst hR; subst hU; subst hD
  rcases v0 with ⟨σ0, x0⟩; rcases v1 with ⟨σ1, x1⟩
  cases op <;> try (simp [isTacticBinaryOp] at hop; done)
  case and | or =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  case implies =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  case eq =>
    by_cases hσEq : σ0 = σ1
    · subst hσEq
      rw [evalBinaryOp_eq] at hev
      injection hev with hev; rw [← hev]
      unfold evalDagPureOp? evalTheoryOp? toTheoryModel
      dsimp only [castDynList?, castDynVal?, bind, Option.bind]
      simp only [↓reduceDIte]
    · unfold evalBinaryOp at hev; simp [hσEq] at hev
  case intAdd | intMul =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  case intSub | intLe | intLt =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  case bvand | bvor | bvxor | bvadd | bvmul =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev
    obtain ⟨hEq, rfl⟩ := evalBvDite_same_eq_some _ hev; subst hEq
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  case bvsub | bvudiv | bvurem | bvsdiv | bvsrem | bvsmod | bvshl | bvlshr | bvashr =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev
    obtain ⟨hEq, rfl⟩ := evalBvDite_same_eq_some _ hev; subst hEq
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  case bvconcat =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    rfl
  case bvult | bvule | bvslt | bvsle =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev
    obtain ⟨hEq, rfl⟩ := evalBvDite_eq_some (τ := .bool) _ hev; subst hEq
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]

private theorem evalPooledOp_ite_some {sig : Sig} {dag : DagTable} {M : Model sig}
    {rs : SmtSort} {ids : List Nat} {vals : List (Option (DynVal M.R M.U M.D))}
    {dv : DynVal M.R M.U M.D} (h : evalPooledOp dag M .ite rs ids vals = some dv) :
    ∃ (c : Prop) (σ : SmtSort) (t e : Value M.R M.U M.D σ),
      vals = [some ⟨.bool, c⟩, some ⟨σ, t⟩, some ⟨σ, e⟩] ∧ dv = ⟨σ, Ops.Core.smtIte c t e⟩ := by
  rcases vals with _ | ⟨_ | ⟨σc, c⟩, _ | ⟨_ | ⟨σ₁, t⟩, _ | ⟨_ | ⟨σ₂, e⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
    try (simp [evalPooledOp] at h; done)
  cases σc <;> try (simp [evalPooledOp] at h; done)
  by_cases hσ : σ₁ = σ₂
  · subst hσ
    simp only [evalPooledOp, ↓reduceDIte, Option.some.injEq] at h
    exact ⟨c, σ₁, t, e, rfl, h.symm⟩
  · simp [evalPooledOp, hσ] at h

private theorem evalDagPureOp?_ite {sig : Sig} (d : DagView) (M : Model sig) (declSort : SmtSort)
    (children : List Nat) (c : Prop) (σ : SmtSort) (t e : Value M.R M.U M.D σ) :
    evalDagPureOp? d M .ite declSort children [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] =
      some ⟨σ, Ops.Core.smtIte c t e⟩ := by
  unfold evalDagPureOp? evalTheoryOp? toTheoryModel
  simp [castDynVal?, bind, Option.bind]

/-- The pooled children of a node evaluate in the checker as in `evalDagNode`, when every child
evaluates in `evalDagNode` (`f`) and the checker (`g`) agrees with it below `i`. -/
private theorem poolChildren_bridge {R : Type} {U D : Nat → Type} {i : Nat}
    (pp qp xp : Array UInt32) (hxp : qp = pp ++ xp)
    (f g : Nat → Option (DynVal R U D))
    (hfg : ∀ m < i, ∀ v, f m = some v → g m = some v) :
    ∀ (off cnt : Nat), off + cnt ≤ pp.size →
      (∀ x ∈ ((pp.extract off (off + cnt)).toList.map fun cid =>
          if _ : cid.toNat < i then f cid.toNat else none), x.isSome = true) →
      ∃ (bArgs : List { c : Nat // c < i }) (dvs : List (DynVal R U D)),
        extractBoundedPoolChildren? qp i off cnt = some bArgs ∧
        evalBoundedList? (fun y _ => g y) bArgs = some dvs ∧
        ((pp.extract off (off + cnt)).toList.map fun cid =>
          if _ : cid.toNat < i then f cid.toNat else none) = dvs.map Option.some := by
  intro off cnt
  induction cnt generalizing off with
  | zero =>
    intro _ _
    exact ⟨[], [], rfl, rfl, by
      have he : pp.extract off (off + 0) = #[] := Array.extract_eq_empty_iff.mpr (by omega)
      rw [he]; rfl⟩
  | succ cnt ihc =>
    intro hle hall
    have hOffLt : off < pp.size := by omega
    have hOffLtQ : off < qp.size := by rw [hxp, Array.size_append]; omega
    have hExtSplit : (pp.extract off (off + (cnt + 1))).toList =
        pp[off] :: (pp.extract (off + 1) (off + 1 + cnt)).toList := by
      rw [Array.toList_extract, Array.toList_extract]
      simp only [List.extract_eq_take_drop, show off + (cnt + 1) - off = cnt + 1 by omega,
        show off + 1 + cnt - (off + 1) = cnt by omega]
      rw [List.drop_eq_getElem_cons (by simpa using hOffLt), List.take_succ_cons]
      rfl
    rw [hExtSplit, List.map_cons] at hall ⊢
    have hhead := hall _ List.mem_cons_self
    have hcidLt : pp[off].toNat < i := by
      by_cases hlt : pp[off].toNat < i
      · exact hlt
      · simp [hlt] at hhead
    simp only [hcidLt, ↓reduceDIte] at hhead ⊢
    cases hv0 : f pp[off].toNat with
    | none => rw [hv0] at hhead; cases hhead
    | some v0 =>
      have hih0 := hfg pp[off].toNat hcidLt v0 hv0
      obtain ⟨bRest, dvsRest, hExtR, hEvR, hMapR⟩ :=
        ihc (off + 1) (by omega) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hqGet : qp[off] = pp[off] := by
        simp [hxp, Array.getElem_append_left hOffLt]
      refine ⟨⟨qp[off].toNat, hqGet ▸ hcidLt⟩ :: bRest, v0 :: dvsRest, ?_, ?_, ?_⟩
      · simp [extractBoundedPoolChildren?, hOffLtQ, hqGet, hcidLt, hExtR]
      · simp only [evalBoundedList?, hqGet, hih0, hEvR, bind, Option.bind]
      · exact congrArg (List.cons (some v0)) hMapR

/-! ### Environments, `forall` nodes and environment-independence of evaluation -/

/-- `env` (checker) and `ρ` (Spec) assign the same values, `env` defaulting to `defaultVal`. -/
private def VarRel {sig : Sig} (M : Model sig) (ρ : Spec.VarEnv M)
    (env : Cpc.Wire.VarEnv M.R M.U M.D) : Prop :=
  ∀ v σ, (env v σ).getD (M.defaultVal σ) = ρ v σ

private theorem VarRel.empty {sig : Sig} (M : Model sig) :
    VarRel M (defaultVarEnv M) Cpc.Wire.VarEnv.empty := fun _ _ => rfl

private theorem VarRel.ofEnv {sig : Sig} (M : Model sig) (env : Cpc.Wire.VarEnv M.R M.U M.D) :
    VarRel M (fun v σ => (env v σ).getD (M.defaultVal σ)) env := fun _ _ => rfl

private theorem VarRel.bind {sig : Sig} {M : Model sig} {ρ : Spec.VarEnv M}
    {env : Cpc.Wire.VarEnv M.R M.U M.D} (h : VarRel M ρ env) (v : Nat) (σ : SmtSort)
    (x : M.Val σ) : VarRel M (ρ.update v σ x) (env.bind v σ x) := by
  intro v' σ'
  simp only [Spec.VarEnv.update, Cpc.Wire.VarEnv.bind]
  by_cases hv : v' = v
  · subst hv
    by_cases hσ : σ = σ'
    · subst hσ; simp
    · have hσ' : ¬ σ' = σ := fun h => hσ h.symm
      simp [hσ, hσ', h v' σ']
  · simp [hv, h v' σ']

private theorem evalForall_iff_vars {sig : Sig} {M : Model sig} :
    ∀ (vs : List (Nat × SmtSort)) (A : Spec.VarEnv M → Prop)
      (B : Cpc.Wire.VarEnv M.R M.U M.D → Prop) (ρ : Spec.VarEnv M)
      (env : Cpc.Wire.VarEnv M.R M.U M.D), VarRel M ρ env →
      (∀ ρ' env', VarRel M ρ' env' → (A ρ' ↔ B env')) →
      (evalForall M vs A ρ ↔ evalForallVars vs B env)
  | [], A, B, ρ, env, h, hAB => by
    simp only [evalForall, evalForallVars]
    constructor
    · intro hA; exact (hAB ρ env h).1 (hA .nil)
    · intro hB args; cases args; exact (hAB ρ env h).2 hB
  | (v, σ) :: vs, A, B, ρ, env, h, hAB => by
    simp only [evalForallVars]
    have ih := fun x => evalForall_iff_vars vs A B (ρ.update v σ x) (env.bind v σ x) (h.bind v σ x) hAB
    constructor
    · intro hA x
      exact (ih x).1 fun args => hA (.cons x args)
    · intro hB args
      cases args with
      | cons x xs => exact (ih x).2 (hB x) xs

/-- Default argument tuple. -/
private noncomputable def defaultArgs {sig : Sig} (M : Model sig) : (dom : List SmtSort) → M.Args dom
  | [] => .nil
  | σ :: σs => .cons (M.defaultVal σ) (defaultArgs M σs)

private theorem sig_shape {sig : Sig} {M : Model sig} {σ τ : SmtSort} {a : M.Val σ} {w : M.Val τ}
    (h : (some ⟨σ, a⟩ : Option (Σ σ, M.Val σ)) = some ⟨τ, w⟩) (b : M.Val σ) :
    ∃ w' : M.Val τ, (some ⟨σ, b⟩ : Option (Σ σ, M.Val σ)) = some ⟨τ, w'⟩ := by
  injection h with h; injection h with h1 _; subst h1; exact ⟨b, rfl⟩


private theorem evalUnaryOp_shape {sig : Sig} (M : Model sig) {op : NodeOp}
    (hop : isTacticUnaryOp op = true)
    (rs : SmtSort) (a1 : UInt32) {σ τ : SmtSort} (a a' : M.Val σ) (w : M.Val τ)
    (h : evalUnaryOp M op rs a1 ⟨σ, a⟩ = some ⟨τ, w⟩) :
    ∃ w', evalUnaryOp M op rs a1 ⟨σ, a'⟩ = some ⟨τ, w'⟩ := by
  cases op <;> simp only [isTacticUnaryOp, Bool.false_eq_true] at hop <;> cases σ <;> simp only [evalUnaryOp] at h ⊢ <;>
    first | exact sig_shape h _ | cases h

private theorem evalBinaryOp_shape_and {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .and ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .and ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_or {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .or ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .or ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_implies {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .implies ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .implies ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_eq {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .eq ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .eq ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  unfold evalBinaryOp at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
  · cases h

private theorem evalBinaryOp_shape_intAdd {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .intAdd ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .intAdd ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_intSub {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .intSub ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .intSub ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_intMul {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .intMul ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .intMul ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_intLe {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .intLe ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .intLe ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_intLt {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .intLt ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .intLt ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvand {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvand ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvand ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvor {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvor ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvor ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvxor {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvxor ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvxor ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvadd {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvadd ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvadd ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvsub {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvsub ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvsub ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvmul {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvmul ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvmul ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvudiv {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvudiv ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvudiv ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvurem {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvurem ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvurem ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvsdiv {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvsdiv ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvsdiv ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvsrem {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvsrem ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvsrem ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvsmod {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvsmod ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvsmod ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvshl {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvshl ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvshl ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvlshr {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvlshr ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvlshr ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvashr {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvashr ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvashr ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvconcat {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvconcat ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvconcat ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvult {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvult ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvult ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvule {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvule ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvule ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvslt {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvslt ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvslt ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvsle {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvsle ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvsle ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape {sig : Sig} (M : Model sig) {op : NodeOp}
    (hop : isTacticBinaryOp op = true) {σ₁ σ₂ τ : SmtSort} (a a' : M.Val σ₁) (b b' : M.Val σ₂)
    (w : M.Val τ) (h : evalBinaryOp M op ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M op ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases op <;> simp only [isTacticBinaryOp, Bool.false_eq_true] at hop
  case and => exact evalBinaryOp_shape_and M a a' b b' w h
  case or => exact evalBinaryOp_shape_or M a a' b b' w h
  case implies => exact evalBinaryOp_shape_implies M a a' b b' w h
  case eq => exact evalBinaryOp_shape_eq M a a' b b' w h
  case intAdd => exact evalBinaryOp_shape_intAdd M a a' b b' w h
  case intSub => exact evalBinaryOp_shape_intSub M a a' b b' w h
  case intMul => exact evalBinaryOp_shape_intMul M a a' b b' w h
  case intLe => exact evalBinaryOp_shape_intLe M a a' b b' w h
  case intLt => exact evalBinaryOp_shape_intLt M a a' b b' w h
  case bvand => exact evalBinaryOp_shape_bvand M a a' b b' w h
  case bvor => exact evalBinaryOp_shape_bvor M a a' b b' w h
  case bvxor => exact evalBinaryOp_shape_bvxor M a a' b b' w h
  case bvadd => exact evalBinaryOp_shape_bvadd M a a' b b' w h
  case bvsub => exact evalBinaryOp_shape_bvsub M a a' b b' w h
  case bvmul => exact evalBinaryOp_shape_bvmul M a a' b b' w h
  case bvudiv => exact evalBinaryOp_shape_bvudiv M a a' b b' w h
  case bvurem => exact evalBinaryOp_shape_bvurem M a a' b b' w h
  case bvsdiv => exact evalBinaryOp_shape_bvsdiv M a a' b b' w h
  case bvsrem => exact evalBinaryOp_shape_bvsrem M a a' b b' w h
  case bvsmod => exact evalBinaryOp_shape_bvsmod M a a' b b' w h
  case bvshl => exact evalBinaryOp_shape_bvshl M a a' b b' w h
  case bvlshr => exact evalBinaryOp_shape_bvlshr M a a' b b' w h
  case bvashr => exact evalBinaryOp_shape_bvashr M a a' b b' w h
  case bvconcat => exact evalBinaryOp_shape_bvconcat M a a' b b' w h
  case bvult => exact evalBinaryOp_shape_bvult M a a' b b' w h
  case bvule => exact evalBinaryOp_shape_bvule M a a' b b' w h
  case bvslt => exact evalBinaryOp_shape_bvslt M a a' b b' w h
  case bvsle => exact evalBinaryOp_shape_bvsle M a a' b b' w h

private theorem castVal?_shape {sig : Sig} {M : Model sig} {σ τ : SmtSort} {x : M.Val τ}
    {y : M.Val σ} (h : castVal? σ (some ⟨τ, x⟩) = some y) (x' : M.Val τ) :
    ∃ y', castVal? σ (some ⟨τ, x'⟩) = some y' := by
  simp only [castVal?] at h ⊢
  split at h
  · rename_i hτ; subst hτ; exact ⟨x', by simp⟩
  · cases h

private theorem buildArgsVal?_shape {sig : Sig} {M : Model sig} {α : Type}
    (f f' : α → Option (Σ σ, M.Val σ)) :
    ∀ (dom : List SmtSort) (ids : List α) (X : M.Args dom),
      (∀ c ∈ ids, ∀ σ x, f c = some ⟨σ, x⟩ → ∃ x', f' c = some ⟨σ, x'⟩) →
      buildArgsVal? dom (ids.map f) = some X → ∃ X', buildArgsVal? dom (ids.map f') = some X'
  | [], [], _, _, _ => ⟨.nil, rfl⟩
  | σ :: σs, c :: cs, X, hf, h => by
    simp only [List.map_cons, buildArgsVal?] at h ⊢
    cases hc : f c with
    | none => rw [hc] at h; simp [castVal?] at h
    | some v =>
      obtain ⟨τ, x⟩ := v
      obtain ⟨x', hx'⟩ := hf c List.mem_cons_self τ x hc
      rw [hc] at h; rw [hx']
      cases hcast : castVal? σ (some ⟨τ, x⟩) with
      | none => rw [hcast] at h; simp at h
      | some y =>
        rw [hcast] at h
        cases hb : buildArgsVal? σs (cs.map f) with
        | none => rw [hb] at h; simp at h
        | some Xs =>
          obtain ⟨Xs', hXs'⟩ := buildArgsVal?_shape f f' σs cs Xs
            (fun c hc => hf c (List.mem_cons_of_mem _ hc)) hb
          obtain ⟨y', hy'⟩ := castVal?_shape hcast x'
          rw [hy', hXs']; exact ⟨_, rfl⟩
  | [], _ :: _, _, _, h => by simp [buildArgsVal?] at h
  | _ :: _, [], _, _, h => by simp [buildArgsVal?] at h

private theorem evalSymApply_shape {sig : Sig} (M : Model sig) (symId : Nat) {α : Type}
    (f f' : α → Option (Σ σ, M.Val σ)) (ids : List α)
    (hf : ∀ c ∈ ids, ∀ σ x, f c = some ⟨σ, x⟩ → ∃ x', f' c = some ⟨σ, x'⟩) {τ : SmtSort}
    {w : M.Val τ} (h : evalSymApply M symId (ids.map f) = some ⟨τ, w⟩) :
    ∃ w', evalSymApply M symId (ids.map f') = some ⟨τ, w'⟩ := by
  unfold evalSymApply at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceDIte]
    dsimp only at h
    split at h
    · rename_i X hX
      obtain ⟨X', hX'⟩ := buildArgsVal?_shape f f' _ ids X hf hX
      rw [hX']
      exact sig_shape h _
    · cases h
  · cases h

/-- A `forall` node evaluates (at every environment, if at one) to the `evalForall` of its body. -/
private theorem evalDagNode_forall {sig : Sig} {dag : DagTable} {M : Model sig}
    {ρ : Spec.VarEnv M} {j : Nat} {r : NodeRec} {dv : Σ σ, M.Val σ}
    (hr : dag.nodes[j]? = some r) (har : r.ar = .pooled)
    (hop : NodeOp.ofUInt16? r.op = some .forallOp) (h : evalDagNode dag M ρ j = some dv) :
    ∃ vs, 2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ dag.pool.size ∧
      ((dag.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) < j ∧
      decodeBinderVars dag r.a0.toNat (r.a1.toNat - 1) = some vs ∧
      resolveSort dag.sorts r.sortId.toNat = some .bool ∧
      ∀ ρ' : Spec.VarEnv M, evalDagNode dag M ρ' j = some ⟨.bool, evalForall M vs (fun ρ'' =>
          match evalDagNode dag M ρ'' ((dag.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) with
          | some ⟨.bool, p⟩ => p
          | _ => False) ρ'⟩ := by
  have hgen : ∀ ρ' : Spec.VarEnv M, evalDagNode dag M ρ' j =
      match resolveSort dag.sorts r.sortId.toNat with
      | none => none
      | some resSort =>
        if r.a0.toNat + r.a1.toNat ≤ dag.pool.size then
          if 2 ≤ r.a1.toNat then
            if _ : (dag.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat < j then
              match decodeBinderVars dag r.a0.toNat (r.a1.toNat - 1) with
              | some vs =>
                if resSort == .bool then
                  some ⟨.bool, evalForall M vs (fun ρ'' =>
                    match evalDagNode dag M ρ''
                      ((dag.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) with
                    | some ⟨.bool, p⟩ => p
                    | _ => False) ρ'⟩
                else none
              | none => none
            else none
          else none
        else none := by
    intro ρ'
    conv => lhs; unfold evalDagNode
    rw [hr]; dsimp only; rw [hop]
    cases resolveSort dag.sorts r.sortId.toNat with
    | none => rfl
    | some rs => dsimp only; rw [har]; dsimp only; rfl
  rw [hgen ρ] at h
  cases hs : resolveSort dag.sorts r.sortId.toNat with
  | none => rw [hs] at h; cases h
  | some rs =>
    rw [hs] at h; dsimp only at h
    split at h
    · rename_i hpb
      split at h
      · rename_i h2
        split at h
        · rename_i hb
          split at h
          · rename_i vs hvs
            split at h
            · rename_i hrs
              have hrs' : rs = .bool := by simpa using hrs
              subst hrs'
              refine ⟨vs, h2, hpb, hb, hvs, rfl, fun ρ' => ?_⟩
              rw [hgen ρ', hs]
              simp only [hpb, h2, hb, hvs, ↓reduceIte, ↓reduceDIte, beq_self_eq_true]
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

private theorem map_children_shape {sig : Sig} {M : Model sig} {i : Nat}
    (f f' : Nat → Option (DynVal M.R M.U M.D))
    (hff : ∀ m < i, ∀ σ v, f m = some ⟨σ, v⟩ → ∃ v', f' m = some ⟨σ, v'⟩) :
    ∀ (l : List UInt32) (ws : List (DynVal M.R M.U M.D)),
      l.map (fun cid => if _ : cid.toNat < i then f cid.toNat else none) = ws.map some →
      ∃ ws' : List (DynVal M.R M.U M.D),
        l.map (fun cid => if _ : cid.toNat < i then f' cid.toNat else none) = ws'.map some ∧
          ws'.map (·.1) = ws.map (·.1)
  | [], ws, h => by
    cases ws with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons => simp at h
  | c :: l, ws, h => by
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨ws', h', hs'⟩ := map_children_shape f f' hff l ws h2
      by_cases hc : c.toNat < i
      · simp only [hc, ↓reduceDIte] at h1
        obtain ⟨σ, v⟩ := w
        obtain ⟨v', hv'⟩ := hff _ hc σ v h1
        exact ⟨⟨σ, v'⟩ :: ws', by simp only [List.map_cons, hc, ↓reduceDIte, hv', h'], by simp [hs']⟩
      · simp [hc] at h1

/-- Whether evaluation of a node succeeds, and at which sort, does not depend on the environment. -/
private theorem evalDagNode_shape {nU : Nat} {bvs ds : List Nat} {p : SundanceProb}
    (hwf : TacticProbWf nU bvs ds p) (M : Model (probToSig p)) :
    ∀ (i : Nat) (ρ ρ' : Spec.VarEnv M) (σ : SmtSort) (v : M.Val σ),
      evalDagNode (probToDag p) M ρ i = some ⟨σ, v⟩ →
      ∃ v', evalDagNode (probToDag p) M ρ' i = some ⟨σ, v'⟩ := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro ρ ρ' σ v hev
    have hndDag : ∀ k : Nat, (probToDag p).nodes[k]? = p.nodes[k]? := fun _ => rfl
    cases hnd : p.nodes[i]? with
    | none => rw [evalDagNode.eq_def, hndDag, hnd] at hev; cases hev
    | some r =>
      have hrMem : r ∈ p.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hnd)
      rcases hwf.nodesOk r hrMem with hrOk | ⟨hpool, hfop⟩
      · rw [evalDagNode.eq_def, hndDag, hnd] at hev ⊢
        dsimp only at hev ⊢
        cases hop : NodeOp.ofUInt16? r.op with
        | none => rw [hop] at hev; cases hev
        | some op =>
          rw [hop] at hev
          cases hsort : resolveSort (probToDag p).sorts r.sortId.toNat with
          | none => rw [hsort] at hev; cases hev
          | some resSort =>
            rw [hsort] at hev
            dsimp only at hev ⊢
            cases har : r.ar with
            | pooled =>
              obtain ⟨op', hop', hPooled⟩ := hrOk.1 har
              rw [hop] at hop'; cases hop'
              rw [har] at hev; dsimp only at hev ⊢
              cases op with
              | ite =>
                split at hev
                · rename_i hPoolOk
                  simp only [hPoolOk, ↓reduceIte]
                  obtain ⟨c, σ', t, e, hvals, hdv⟩ := evalPooledOp_ite_some hev
                  obtain ⟨ws', hws', hsrt⟩ := map_children_shape
                    (fun m => evalDagNode (probToDag p) M ρ m)
                    (fun m => evalDagNode (probToDag p) M ρ' m)
                    (fun m hm σ v hv => ih m hm ρ ρ' σ v hv) _ [⟨.bool, c⟩, ⟨σ', t⟩, ⟨σ', e⟩]
                    (by rw [hvals]; rfl)
                  rcases ws' with _ | ⟨⟨s0, c'⟩, _ | ⟨⟨s1, t'⟩, _ | ⟨⟨s2, e'⟩, _ | _⟩⟩⟩ <;>
                    simp at hsrt
                  obtain ⟨rfl, rfl, rfl⟩ := hsrt
                  injection hdv with h1 _
                  subst h1
                  rw [hws']
                  exact ⟨Ops.Core.smtIte c' t' e', by simp [evalPooledOp]⟩
                · cases hev
              | _ => simp [isTacticPooledOp] at hPooled
            | inline0 => rw [har] at hev; exact ⟨v, hev⟩
            | literal => rw [har] at hev; exact ⟨v, hev⟩
            | symRef =>
              rw [har] at hev; dsimp only at hev ⊢
              split at hev
              · cases hev
              · rename_i hc
                simp only [hc, ↓reduceIte, Bool.false_eq_true]
                cases hs : (probToDag p).syms[r.a0.toNat]? with
                | none => rw [hs] at hev; cases hev
                | some sr =>
                  rw [hs] at hev; dsimp only at hev ⊢
                  split at hev
                  · cases hev
                  · rename_i hc2
                    simp only [hc2, ↓reduceIte, Bool.false_eq_true]
                    split at hev
                    · rename_i hv
                      simp only [hv, ↓reduceIte]
                      exact sig_shape hev _
                    · rename_i hv
                      simp only [hv, ↓reduceIte, Bool.false_eq_true]
                      exact ⟨v, hev⟩
            | inline1 =>
              rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨op', hop', hun⟩ := hrOk.2.2.1 har
              rw [hop] at hop'; cases hop'
              split at hev
              · rename_i hc
                simp only [hc, ↓reduceDIte]
                cases h0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
                | none => rw [h0] at hev; cases hev
                | some v0 =>
                  obtain ⟨σ0, x0⟩ := v0
                  rw [h0] at hev
                  obtain ⟨x0', h0'⟩ := ih _ hc ρ ρ' σ0 x0 h0
                  rw [h0']
                  exact evalUnaryOp_shape M hun _ _ x0 x0' v hev
              · cases hev
            | inline2 =>
              rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨op', hop', hbin⟩ := hrOk.2.2.2.1 har
              rw [hop] at hop'; cases hop'
              have hidx := (tacticBinaryOp_not_dt_or_idx hbin).2
              split at hev
              · rename_i hc0
                split at hev
                · rename_i hc1
                  simp only [hc0, hc1, ↓reduceDIte, hidx, Bool.false_eq_true, ↓reduceIte] at hev ⊢
                  cases h0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
                  | none => rw [h0] at hev; cases hev
                  | some v0 =>
                    cases h1 : evalDagNode (probToDag p) M ρ r.a1.toNat with
                    | none => rw [h0, h1] at hev; cases hev
                    | some v1 =>
                      obtain ⟨σ0, x0⟩ := v0
                      obtain ⟨σ1, x1⟩ := v1
                      rw [h0, h1] at hev
                      obtain ⟨x0', h0'⟩ := ih _ hc0 ρ ρ' σ0 x0 h0
                      obtain ⟨x1', h1'⟩ := ih _ hc1 ρ ρ' σ1 x1 h1
                      rw [h0', h1']
                      exact evalBinaryOp_shape M hbin x0 x0' x1 x1' v hev
                · cases hev
              · cases hev
            | symApp =>
              rw [har] at hev; dsimp only at hev ⊢
              split at hev
              · rename_i hc
                simp only [hc, ↓reduceIte]
                refine evalSymApply_shape M _ _ _ _ (fun c _ τ x hx => ?_) hev
                split at hx
                · rename_i hci
                  simp only [hci, ↓reduceDIte]
                  exact ih _ hci ρ ρ' τ x hx
                · cases hx
              · cases hev
      · obtain ⟨vs, -, -, -, -, -, hall⟩ := evalDagNode_forall hnd hpool hfop hev
        have h1 := hall ρ
        rw [hev] at h1
        injection h1 with h1
        injection h1 with h1 _
        subst h1
        exact ⟨_, hall ρ'⟩

private theorem extractBounded_succ_inv {pool : Array UInt32} {b off k : Nat}
    {bs : List { c : Nat // c < b }}
    (h : extractBoundedPoolChildren? pool b off (k + 1) = some bs) :
    ∃ (hoff : off < pool.size) (hc : pool[off].toNat < b) (rest : List { c : Nat // c < b }),
      extractBoundedPoolChildren? pool b (off + 1) k = some rest ∧ bs = ⟨_, hc⟩ :: rest := by
  rw [extractBoundedPoolChildren?.eq_def] at h
  by_cases hoff : off < pool.size
  · by_cases hc : pool[off].toNat < b
    · cases hr : extractBoundedPoolChildren? pool b (off + 1) k with
      | none => simp [hoff, hc, hr] at h
      | some rest =>
        simp only [hoff, hc, hr, ↓reduceDIte, Option.some.injEq] at h
        exact ⟨hoff, hc, rest, rfl, h.symm⟩
    · simp [hoff, hc] at h
  · simp [hoff] at h

private theorem extractBounded_succ {pool : Array UInt32} {b off k : Nat}
    (hoff : off < pool.size) (hc : pool[off].toNat < b) {rest : List { c : Nat // c < b }}
    (h : extractBoundedPoolChildren? pool b (off + 1) k = some rest) :
    extractBoundedPoolChildren? pool b off (k + 1) = some (⟨_, hc⟩ :: rest) := by
  rw [extractBoundedPoolChildren?.eq_def]
  simp only [hoff, hc, h, ↓reduceDIte]

private theorem extractBounded_exists (pool : Array UInt32) (b : Nat) :
    ∀ (k off : Nat), off + k ≤ pool.size → (∀ t < k, ((pool[off + t]?).getD 0).toNat < b) →
      ∃ bs, extractBoundedPoolChildren? pool b off k = some bs
  | 0, _, _, _ => ⟨[], rfl⟩
  | k + 1, off, hle, hlt => by
    have hoff : off < pool.size := by omega
    have h0 := hlt 0 (by omega)
    simp only [Nat.add_zero, Array.getElem?_eq_getElem hoff, Option.getD_some] at h0
    obtain ⟨bs, hbs⟩ := extractBounded_exists pool b k (off + 1) (by omega) (fun t ht => by
      have := hlt (t + 1) (by omega)
      rwa [show off + (t + 1) = off + 1 + t by omega] at this)
    exact ⟨_, extractBounded_succ hoff h0 hbs⟩

private theorem extractBounded_split (pool : Array UInt32) (b : Nat) :
    ∀ (k off : Nat) (bs : List { c : Nat // c < b }),
      extractBoundedPoolChildren? pool b off (k + 1) = some bs →
      ∃ init last, splitBoundedInitLast? bs = some (init, last) ∧
        extractBoundedPoolChildren? pool b off k = some init ∧
        last.val = ((pool[off + k]?).getD 0).toNat
  | 0, off, bs, h => by
    obtain ⟨hoff, hc, rest, hrest, rfl⟩ := extractBounded_succ_inv h
    have : rest = [] := by simpa [extractBoundedPoolChildren?] using hrest.symm
    subst this
    exact ⟨[], _, rfl, rfl, by simp [Array.getElem?_eq_getElem hoff]⟩
  | k + 1, off, bs, h => by
    obtain ⟨hoff, hc, rest, hrest, rfl⟩ := extractBounded_succ_inv h
    obtain ⟨init, last, hsp, hext, hlast⟩ := extractBounded_split pool b k (off + 1) rest hrest
    obtain ⟨_, _, y, zs, hrest2, rfl⟩ := extractBounded_succ_inv hrest
    refine ⟨_ :: init, last, ?_, extractBounded_succ hoff hc hext, ?_⟩
    · simp only [splitBoundedInitLast?, hsp]
    · rw [hlast, show off + 1 + k = off + (k + 1) by omega]

private theorem nodeOp_symRef_of_ofUInt16? {u : UInt16}
    (h : NodeOp.ofUInt16? u = some .symRef) : u = NodeOp.symRef.toUInt16 := by
  unfold NodeOp.ofUInt16? at h
  split at h <;> cases h <;> rfl

private theorem lawfulBEq_arityCode : LawfulBEq ArityCode where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private theorem lawfulBEq_symKind : LawfulBEq SymKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private theorem lawfulBEq_nodeOp : LawfulBEq NodeOp where
  eq_of_beq {a b} h :=
    have hidx : a.ctorIdx = b.ctorIdx := _root_.of_decide_eq_true h
    (NodeOp.ofNat_ctorIdx a).symm.trans
      ((congrArg NodeOp.ofNat hidx).trans (NodeOp.ofNat_ctorIdx b))
  rfl {a} := by change decide (a.ctorIdx = a.ctorIdx) = true; simp

private theorem resolveBinders_of_decode {p q : SundanceProb} (d : DagView)
    (hd_node : ∀ j < p.nodes.size, d.nodeRec? j = p.nodes[j]?)
    (hd_sym : ∀ j, d.symRec? j = p.syms[j]?)
    (hdSort : ∀ sid σ, resolveSort p.sorts sid = some σ → d.sortOfExt sid = σ)
    (hpool : ∀ t < p.pool.size, q.pool[t]? = p.pool[t]?) {b : Nat} (hb : b ≤ p.nodes.size) :
    ∀ (k off : Nat) (bs : List { c : Nat // c < b }) (vs : List (Nat × SmtSort)),
      extractBoundedPoolChildren? q.pool b off k = some bs →
      decodeBinderVars (probToDag p) off k = some vs → off + k ≤ p.pool.size →
      d.resolveBinderVarsExt? (bs.map Subtype.val) = some vs
  | 0, _, bs, vs, hbs, hvs, _ => by
    simp only [extractBoundedPoolChildren?, Option.some.injEq] at hbs
    simp only [decodeBinderVars, Option.some.injEq] at hvs
    subst hbs hvs; rfl
  | k + 1, off, bs, vs, hbs, hvs, hle => by
    haveI := lawfulBEq_arityCode
    haveI := lawfulBEq_symKind
    haveI := lawfulBEq_nodeOp
    have hoffP : off < p.pool.size := by omega
    have hq := hpool off hoffP
    obtain ⟨hoffQ, hc, rest, hrest, rfl⟩ := extractBounded_succ_inv hbs
    have hqv : q.pool[off] = p.pool[off] := by
      have := hq; rw [Array.getElem?_eq_getElem hoffQ, Array.getElem?_eq_getElem hoffP] at this
      exact Option.some.inj this
    unfold decodeBinderVars at hvs
    have hpoolDag : (probToDag p).pool = p.pool := rfl
    have hnodesDag : (probToDag p).nodes = p.nodes := rfl
    have hsymsDag : (probToDag p).syms = p.syms := rfl
    have hsortsDag : (probToDag p).sorts = p.sorts := rfl
    rw [hpoolDag, Array.getElem?_eq_getElem hoffP] at hvs
    simp only [Option.bind_eq_bind, Option.bind_some, hnodesDag] at hvs
    rw [hqv] at hc
    cases hvn : p.nodes[p.pool[off].toNat]? with
    | none => rw [hvn] at hvs; cases hvs
    | some vn =>
      rw [hvn] at hvs
      simp only [Option.bind_some] at hvs
      split at hvs
      · cases hvs
      · rename_i hchk
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hchk
        obtain ⟨⟨har, hop⟩, ha1⟩ := hchk
        rw [hsymsDag] at hvs
        cases hsr : p.syms[vn.a0.toNat]? with
        | none => rw [hsr] at hvs; cases hvs
        | some sr =>
          rw [hsr] at hvs
          simp only [Option.bind_some] at hvs
          split at hvs
          · cases hvs
          · rename_i hchk2
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or,
              Classical.not_not] at hchk2
            obtain ⟨⟨hk, har0⟩, hret⟩ := hchk2
            rw [hsortsDag] at hvs
            cases hσ : resolveSort p.sorts sr.retSort.toNat with
            | none => rw [hσ] at hvs; cases hvs
            | some σ =>
              rw [hσ] at hvs
              simp only [Option.bind_some] at hvs
              cases hrv : decodeBinderVars (probToDag p) (off + 1) k with
              | none => rw [hrv] at hvs; cases hvs
              | some rvs =>
                rw [hrv] at hvs
                simp only [Option.bind_some, Option.some.injEq] at hvs
                subst hvs
                have ihr := resolveBinders_of_decode d hd_node hd_sym hdSort hpool hb k
                  (off + 1) rest rvs hrest hrv (by omega)
                have hnode : d.nodeRec? (p.pool[off].toNat) = some vn :=
                  (hd_node _ (by omega)).trans hvn
                have hopEq := nodeOp_symRef_of_ofUInt16? hop
                have hsortEq : d.sortOfExt vn.sortId.toNat = σ := by
                  rw [← hret]; exact hdSort _ _ hσ
                simp only [List.map_cons, DagView.resolveBinderVarsExt?,
                  DagView.varBinderAtExt?, hqv, hnode, har, hopEq, ha1, hd_sym, hsr,
                  hk, har0, hret, hsortEq, ihr, bne_self_eq_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self,
                  Option.bind_eq_bind, Option.bind_some]

private theorem evalDagNode_imp_evalNodeExt?_aux {nU : Nat} {bvs ds : List Nat}
    {p q : SundanceProb} (hwf : TacticProbWf nU bvs ds p) (hf : ProbExtendsFacts p q)
    (hSig : q.toProb.sigExt = probToSig p) (M : Model (probToSig p))
    (hBody : ∀ (j : Nat) (r : NodeRec), p.nodes[j]? = some r → r.ar = .pooled →
      NodeOp.ofUInt16? r.op = some .forallOp → ∀ ρ : Spec.VarEnv M, ∃ P,
        evalDagNode (probToDag p) M ρ ((p.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) =
          some ⟨.bool, P⟩) :
    let Mq : Model q.toProb.sigExt := transportModel hSig.symm M
    let d : DagView := DagView.ofProb q.toProb
    ∀ i < p.nodes.size, ∀ (ρ : Spec.VarEnv M) (env : Cpc.Wire.VarEnv M.R M.U M.D),
      VarRel M ρ env → ∀ (dv : DynVal M.R M.U M.D),
      evalDagNode (probToDag p) M ρ i = some dv →
      d.evalNodeExt? (d.liftModelExt Mq) i env = some dv := by
  intro Mq d
  obtain ⟨xn, hxn⟩ := hf.nodes
  obtain ⟨xp, hxp⟩ := hf.pool
  obtain ⟨xl, hxl⟩ := hf.lits
  have hd_nSyms : d.nSyms = p.syms.size := by
    simp [d, DagView.ofProb, DagView.nSyms, SundanceProb.toProb, hf.syms, emptyCert]
  have hd_node : ∀ j < p.nodes.size, d.nodeRec? j = p.nodes[j]? := by
    intro j hj
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.nodeRec?, SundanceProb.toProb, hxn, hlt, ↓reduceDIte,
      Array.getElem?_eq_getElem hj, Array.getElem_append_left hj]
  have hd_sym : ∀ j, d.symRec? j = p.syms[j]? := by
    intro j
    simp only [d, DagView.ofProb, DagView.symRec?, SundanceProb.toProb, hf.syms, emptyCert]
    by_cases hj : j < p.syms.size <;> simp [hj]
  have hpoolEq : ∀ t < p.pool.size, q.pool[t]? = p.pool[t]? := by
    intro t ht; rw [hxp]; exact Array.getElem?_append_left ht
  have hdSort : ∀ sid σ, resolveSort p.sorts sid = some σ → d.sortOfExt sid = σ := by
    intro sid σ hs
    unfold DagView.sortOfExt DagView.resolvedSortsExt
    dsimp only [d, DagView.ofProb, SundanceProb.toProb, emptyCert,
      List.toList_toArray, List.append_nil, resolveSortsTotalMode]
    rw [hf.sorts, hwf.sorts, resolvedSortsExt_mkSorts_getElem? hwf.tab]
    rw [hwf.sorts] at hs; simp [hs]
  have hd_pool : ∀ j < p.nodes.size, d.poolForNode j = q.pool := by
    intro j hj
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.poolForNode, SundanceProb.toProb, hxn, hlt, ↓reduceIte]
  have hd_lits : ∀ j < p.nodes.size, d.litsForNode j = q.lits := by
    intro j hj
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.litsForNode, SundanceProb.toProb, hxn, hlt, ↓reduceIte]
  have hqFunsLen : q.toProb.sigExt.funs.length = p.syms.size := by
    simp [Prob.sigExt, SundanceProb.toProb, hf.syms]
  have hLiftApply : ∀ (symId : Nat) (hSym : symId < d.nSyms)
      (dvs : List (DynVal M.R M.U M.D)),
      let fIdx : Fin d.sigExt.funs.length :=
        ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩
      let fIdx0 : Fin q.toProb.sigExt.funs.length :=
        ⟨symId, by rw [hqFunsLen, ← hd_nSyms]; exact hSym⟩
      (do
        let argsVal ← castDynArgs? (d.sigExt.funs.get fIdx).args dvs
        some (⟨(d.sigExt.funs.get fIdx).ret,
          (d.liftModelExt Mq).symApply fIdx argsVal⟩ : DynVal M.R M.U M.D)) =
      (do
        let argsVal ← castDynArgs? (q.toProb.sigExt.funs.get fIdx0).args dvs
        some (⟨(q.toProb.sigExt.funs.get fIdx0).ret,
          Mq.symApply fIdx0 argsVal⟩ : DynVal M.R M.U M.D)) := by
    intro symId hSym dvs fIdx fIdx0
    have hlt0 : symId < q.toProb.sigExt.funs.length := fIdx0.2
    have hfunEq : q.toProb.sigExt.funs.get fIdx0 = d.sigExt.funs.get fIdx :=
      (funs_get_eq_of_take d.sigExt_funs_take hlt0).symm
    have hsymEq : (d.liftModelExt Mq).sym fIdx = hfunEq ▸ Mq.sym fIdx0 := by
      simp only [DagView.liftModelExt, Cpc.Wire.liftModel, d, DagView.ofProb, hlt0,
        ↓reduceDIte, fIdx, fIdx0]
    have hHelper : ∀ {fs0 fs1 : FunSig} (hfEq : fs0 = fs1)
        (g0 : FunVal M.R M.U M.D fs0.args fs0.ret)
        (g1 : FunVal M.R M.U M.D fs1.args fs1.ret),
        g1 = hfEq ▸ g0 →
        (do let av ← castDynArgs? fs1.args dvs; some (⟨fs1.ret, FunVal.apply g1 av⟩ :
          DynVal M.R M.U M.D)) =
        (do let av ← castDynArgs? fs0.args dvs; some (⟨fs0.ret, FunVal.apply g0 av⟩ :
          DynVal M.R M.U M.D)) := by
      intro fs0 fs1 hfEq g0 g1 hgEq; subst hfEq; subst hgEq; rfl
    exact hHelper hfunEq (Mq.sym fIdx0) ((d.liftModelExt Mq).sym fIdx) hsymEq
  have hTransApply : ∀ (symId : Nat) (hltQ : symId < q.toProb.sigExt.funs.length)
      (hltP : symId < (probToSig p).funs.length)
      (dvs : List (DynVal M.R M.U M.D)),
      (do
        let argsVal ← castDynArgs? (q.toProb.sigExt.funs.get ⟨symId, hltQ⟩).args dvs
        some (⟨(q.toProb.sigExt.funs.get ⟨symId, hltQ⟩).ret,
          Mq.symApply ⟨symId, hltQ⟩ argsVal⟩ : DynVal M.R M.U M.D)) =
      (do
        let argsVal ← castDynArgs? ((probToSig p).funs.get ⟨symId, hltP⟩).args dvs
        some (⟨((probToSig p).funs.get ⟨symId, hltP⟩).ret,
          M.symApply ⟨symId, hltP⟩ argsVal⟩ : DynVal M.R M.U M.D)) := by
    intro symId hltQ hltP dvs
    have hGen : ∀ (s1 s2 : Sig) (hE : s1 = s2) (M1 : Model s1)
        (h1 : symId < s1.funs.length) (h2 : symId < s2.funs.length)
        (dvs' : List (DynVal M1.R M1.U M1.D)),
        (do
          let av ← castDynArgs? (s2.funs.get ⟨symId, h2⟩).args dvs'
          some (⟨(s2.funs.get ⟨symId, h2⟩).ret,
            (transportModel hE M1).symApply ⟨symId, h2⟩ av⟩ : DynVal M1.R M1.U M1.D)) =
        (do
          let av ← castDynArgs? (s1.funs.get ⟨symId, h1⟩).args dvs'
          some (⟨(s1.funs.get ⟨symId, h1⟩).ret,
            M1.symApply ⟨symId, h1⟩ av⟩ : DynVal M1.R M1.U M1.D)) := by
      intro s1 s2 hE M1 h1 h2 dvs'; subst hE; rfl
    exact hGen (probToSig p) q.toProb.sigExt hSig.symm M hltP hltQ dvs
  have hEvalSym : ∀ (symId : Nat) (dvs : List (DynVal M.R M.U M.D)) (dv : DynVal M.R M.U M.D),
      evalSymApply M symId (dvs.map Option.some) = some dv →
      ∃ hSym : symId < d.nSyms,
        (do
          let argsVal ← castDynArgs?
            (d.sigExt.funs.get ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩).args dvs
          some (⟨(d.sigExt.funs.get ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩).ret,
            (d.liftModelExt Mq).symApply
              ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩ argsVal⟩ :
            DynVal M.R M.U M.D)) = some dv := by
    intro symId dvs dv hevS
    unfold evalSymApply at hevS
    split at hevS
    · rename_i hltP
      have hSym : symId < d.nSyms := by
        rw [hd_nSyms]; simpa [probToSig, dagToSig, probToDag] using hltP
      have hltQ : symId < q.toProb.sigExt.funs.length := by
        rw [hqFunsLen, ← hd_nSyms]; exact hSym
      refine ⟨hSym, ?_⟩
      rw [hLiftApply symId hSym dvs, hTransApply symId hltQ hltP dvs]
      dsimp only at hevS
      cases hba : buildArgsVal? ((probToSig p).funs.get ⟨symId, hltP⟩).args
          (dvs.map Option.some) with
      | none => rw [hba] at hevS; cases hevS
      | some av =>
        rw [hba] at hevS
        simp only [Option.some.injEq] at hevS
        rw [castDynArgs?_of_buildArgsVal? hba]
        simpa [Option.bind_some] using hevS
    · cases hevS
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi ρ env hrel dv hev
    have hev0 := hev
    rw [evalNodeExt?_eq d (d.liftModelExt Mq) i env]
    unfold evalDagStepExt?
    cases hndSome : p.nodes[i]? with
    | none => exact absurd hndSome (by rw [Array.getElem?_eq_getElem hi]; simp)
    | some r =>
      have hnd : d.nodeRec? i = some r := (hd_node i hi).trans hndSome
      have hrMem : r ∈ p.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hndSome)
      have hrWf' := hwf.nodesOk r hrMem
      conv at hev => lhs; unfold evalDagNode
      have hndDag : (probToDag p).nodes[i]? = some r := hndSome
      rw [hndDag] at hev
      dsimp only at hev
      cases hop : NodeOp.ofUInt16? r.op with
      | none => rw [hop] at hev; cases hev
      | some op =>
        rw [hop] at hev
        cases hsort : resolveSort p.sorts r.sortId.toNat with
        | none =>
          have hsortDag : resolveSort (probToDag p).sorts r.sortId.toNat = none := hsort
          rw [hsortDag] at hev; cases hev
        | some resSort =>
          have hsortDag : resolveSort (probToDag p).sorts r.sortId.toNat = some resSort := hsort
          rw [hsortDag] at hev
          dsimp only at hev
          have hdeclSort : d.nodeSortExt i = resSort := by
            unfold DagView.nodeSortExt DagView.sortOfExt DagView.resolvedSortsExt
            rw [hnd]
            dsimp only [d, DagView.ofProb, SundanceProb.toProb, emptyCert,
              List.toList_toArray, List.append_nil, resolveSortsTotalMode]
            rw [hf.sorts, hwf.sorts, resolvedSortsExt_mkSorts_getElem? hwf.tab]
            rw [hwf.sorts] at hsort; simp [hsort]
          simp only [bind, Option.bind, hnd, hop, hdeclSort, hd_pool i hi, hd_lits i hi]
          cases har : r.ar with
          | pooled =>
            rcases hrWf' with hrWf | ⟨_, hfop⟩
            · rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨op', hop', hPooled⟩ := hrWf.1 har
              rw [hop] at hop'; cases hop'
              have hpoolDag : (probToDag p).pool = p.pool := rfl
              rw [hpoolDag] at hev
              cases op with
              | ite =>
                split at hev
                · rename_i hPoolOk
                  dsimp only at hev
                  obtain ⟨c, σ, t, e, hvals, rfl⟩ := evalPooledOp_ite_some hev
                  obtain ⟨bArgs, dvs, hExtB, hEvB, hMapB⟩ :=
                    poolChildren_bridge p.pool q.pool xp hxp
                      (fun m => evalDagNode (probToDag p) M ρ m)
                      (fun m => d.evalNodeExt? (d.liftModelExt Mq) m env)
                      (fun m hm v hv => ih m hm (by omega) ρ env hrel v hv) r.a0.toNat r.a1.toNat hPoolOk
                      (by rw [hvals]; simp)
                  rw [hvals] at hMapB
                  have hdvs : dvs = [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] := by
                    rcases dvs with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at hMapB
                    obtain ⟨rfl, rfl, rfl⟩ := hMapB; rfl
                  subst hdvs
                  have hne1 : (NodeOp.ite == NodeOp.dtUpdater) = false := by decide
                  have hne2 :
                      (NodeOp.ite == NodeOp.forallOp || NodeOp.ite == NodeOp.existsOp) = false := by
                    decide
                  simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, hExtB]
                  have hEvB' : evalBoundedList?
                      (fun y _ => d.evalNodeExt? (d.liftModelExt Mq) y env) bArgs =
                      some [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] := hEvB
                  rw [hEvB']
                  exact evalDagPureOp?_ite d (d.liftModelExt Mq) resSort (bArgs.map Subtype.val)
                    c σ t e
                · cases hev
              | _ => simp [isTacticPooledOp] at hPooled
            · have hopF : op = .forallOp := Option.some.inj (hop.symm.trans hfop)
              subst hopF
              obtain ⟨vs, ha1, hleP, hbodyLt, hdec, _, hall⟩ :=
                evalDagNode_forall (dag := probToDag p) hndSome har hfop hev0
              obtain ⟨_, _, hch, _⟩ := hwf.forallOk i r hndSome har hfop
              rw [hall ρ] at hev0
              cases hev0
              have hleQ : r.a0.toNat + r.a1.toNat ≤ q.pool.size := by
                rw [hxp, Array.size_append]; omega
              obtain ⟨bs, hbs⟩ := extractBounded_exists q.pool i r.a1.toNat r.a0.toNat hleQ
                (fun t ht => by rw [hpoolEq _ (by omega)]; exact hch t ht)
              have hk1 : r.a1.toNat - 1 + 1 = r.a1.toNat := by omega
              obtain ⟨init, last, hsp, hextI, hlast⟩ :=
                extractBounded_split q.pool i (r.a1.toNat - 1) r.a0.toNat bs (by rw [hk1]; exact hbs)
              have hres := resolveBinders_of_decode d hd_node hd_sym hdSort hpoolEq
                (Nat.le_of_lt hi) _ _ init vs hextI hdec (by omega)
              have hlastEq : last.val = (p.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat := by
                rw [hlast, hpoolEq _ (by omega)]
              have hTot : ∀ env' : Cpc.Wire.VarEnv Mq.R Mq.U Mq.D, ∃ P : Prop,
                  d.evalNodeExt? (d.liftModelExt Mq) last.1 env' = some ⟨.bool, P⟩ := by
                intro env'
                obtain ⟨P, hP⟩ := hBody i r hndSome har hfop (fun v σ => (env' v σ).getD (M.defaultVal σ))
                exact ⟨P, ih last.1 last.2 (by omega) _ env' (VarRel.ofEnv M env') _
                  (by rw [hlastEq]; exact hP)⟩
              have hnu : (NodeOp.forallOp == NodeOp.dtUpdater) = false := rfl
              have hfa : (NodeOp.forallOp == NodeOp.forallOp) = true := rfl
              simp only [hnu, hfa, Bool.false_eq_true, Bool.true_or, ↓reduceIte, hbs, hsp, hres]
              simp only [eq_true hTot, ↓reduceIte]
              refine congrArg (fun P : Prop => (some ⟨.bool, P⟩ : Option (DynVal M.R M.U M.D)))
                (propext ?_)
              refine (evalForall_iff_vars vs _ _ ρ env hrel (fun ρ' env' hr' => ?_)).symm
              obtain ⟨P, hP⟩ := hBody i r hndSome har hfop ρ'
              have hc := ih last.1 last.2 (by omega) ρ' env' hr' _ (by rw [hlastEq]; exact hP)
              have hP' : evalDagNode (probToDag p) M ρ'
                  (((probToDag p).pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) =
                    some ⟨.bool, P⟩ := hP
              rw [hP', hc]
              exact Iff.rfl
          | inline0 =>
            rw [har] at hev; dsimp only at hev
            cases op with
            | boolTrue =>
              cases resSort with
              | bool =>
                dsimp only at hev; split at hev
                · injection hev with hev; rw [← hev]
                  unfold evalDagPureOp? evalTheoryOp? toTheoryModel; rfl
                · cases hev
              | _ => cases hev
            | boolFalse =>
              cases resSort with
              | bool =>
                dsimp only at hev; split at hev
                · injection hev with hev; rw [← hev]
                  unfold evalDagPureOp? evalTheoryOp? toTheoryModel; rfl
                · cases hev
              | _ => cases hev
            | _ => cases hev
          | symRef =>
            rw [har] at hev; dsimp only at hev
            split at hev
            · cases hev
            · rename_i hnotBad
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hnotBad
              have hsymsDag : (probToDag p).syms = p.syms := rfl
              rw [hsymsDag] at hev
              cases hsrec : p.syms[r.a0.toNat]? with
              | none => rw [hsrec] at hev; cases hev
              | some sr =>
                rw [hsrec] at hev; dsimp only at hev
                split at hev
                · cases hev
                · rename_i hArRet
                  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or,
                    Classical.not_not] at hArRet
                  have hSymLt : r.a0.toNat < d.nSyms := by
                    rw [hd_nSyms]
                    obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp hsrec
                    exact hlt
                  by_cases hsrVar : sr.kind = .varSym
                  · have hisVar : (sr.kind == .varSym) = true := by rw [hsrVar]; rfl
                    simp only [hisVar, ↓reduceIte] at hev
                    simp only [hnotBad.1, hnotBad.2, bne_self_eq_false, Bool.or_self,
                      Bool.false_eq_true, ↓reduceIte, hSymLt, ↓reduceDIte, hd_sym, hsrec,
                      hArRet.1, hisVar]
                    rw [hdeclSort, ← hev]
                    exact congrArg (fun x => (some ⟨resSort, x⟩ : Option (DynVal M.R M.U M.D)))
                      (hrel r.a0.toNat resSort)
                  have hnotVar : (sr.kind == .varSym) = false := by
                    cases hk : sr.kind <;> first | exact absurd hk hsrVar | decide
                  simp only [hnotVar, Bool.false_eq_true, ↓reduceIte] at hev
                  obtain ⟨hSym, hAppEq⟩ := hEvalSym r.a0.toNat [] dv hev
                  simp only [hnotBad.1, hnotBad.2, bne_self_eq_false, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte, hSym, ↓reduceDIte, hd_sym, hsrec,
                    hArRet.1, hnotVar]
                  exact hAppEq
          | literal =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev
            have hlitsDag : (probToDag p).lits = p.lits := rfl
            rw [hlitsDag] at hev
            split at hev
            · rename_i hLitLe
              have hLitLeQ : r.a0.toNat + r.a1.toNat ≤ q.lits.size := by
                rw [hxl, Array.size_append]; omega
              obtain ⟨limbs, hExt, hNat⟩ :=
                extractLitLimbs?_decodeLimbsNat q.lits r.a0.toNat r.a1.toNat hLitLeQ
              have hDecEq : decodeLimbsNat q.lits r.a0.toNat r.a1.toNat =
                  decodeLimbsNat p.lits r.a0.toNat r.a1.toNat := by
                rw [hxl]; exact decodeLimbsNat_append_left p.lits xl _ _ hLitLe
              dsimp only
              rw [hExt]
              obtain ⟨op', hop', hlitOk⟩ := hrWf.2.2.2.2 har
              rw [hop] at hop'; cases hop'
              cases op <;> try (simp [isTacticLitOp] at hlitOk; done)
              · cases resSort with
                | int =>
                  dsimp only at hev ⊢; injection hev with hev
                  rw [← hev, hNat, hDecEq]; rfl
                | _ => cases hev
              · cases resSort with
                | int =>
                  dsimp only at hev ⊢; split at hev
                  · injection hev with hev
                    rw [← hev, hNat, hDecEq]; rfl
                  · cases hev
                | _ => cases hev
              · cases resSort with
                | bv w =>
                  dsimp only at hev ⊢; injection hev with hev
                  rw [← hev, hNat, hDecEq]; rfl
                | _ => cases hev
            · cases hev
          | inline1 =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev ⊢
            obtain ⟨op', hop', hOpUn⟩ := hrWf.2.2.1 har
            rw [hop] at hop'; cases hop'
            split at hev
            · rename_i hc0
              cases hev0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
              | none => rw [hev0] at hev; cases hev
              | some v0 =>
                rw [hev0] at hev; dsimp only at hev
                have hih0 := ih r.a0.toNat hc0 (by omega) ρ env hrel v0 hev0
                simp only [hc0, ↓reduceDIte, hih0]
                exact evalUnaryOp_imp_evalDagPureOp? d M (d.liftModelExt Mq) rfl rfl rfl
                  op resSort r.a1 r.a0.toNat v0 dv hOpUn hev
            · cases hev
          | inline2 =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev ⊢
            obtain ⟨op', hop', hOpBin⟩ := hrWf.2.2.2.1 har
            rw [hop] at hop'; cases hop'
            obtain ⟨hnotDt, hnotIdx⟩ := tacticBinaryOp_not_dt_or_idx hOpBin
            simp only [hnotDt, Bool.false_eq_true, ↓reduceIte]
            split at hev
            · rename_i hc0
              split at hev
              · rename_i hc1
                simp only [hnotIdx, Bool.false_eq_true, ↓reduceIte] at hev
                cases hev0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
                | none => rw [hev0] at hev; cases hev
                | some v0 =>
                  cases hev1 : evalDagNode (probToDag p) M ρ r.a1.toNat with
                  | none => rw [hev0, hev1] at hev; cases hev
                  | some v1 =>
                    rw [hev0, hev1] at hev; dsimp only at hev
                    have hih0 := ih r.a0.toNat hc0 (by omega) ρ env hrel v0 hev0
                    have hih1 := ih r.a1.toNat hc1 (by omega) ρ env hrel v1 hev1
                    simp only [hc0, hc1, ↓reduceDIte, hih0, hih1]
                    exact evalBinaryOp_imp_evalDagPureOp? d M (d.liftModelExt Mq) rfl rfl rfl
                      op resSort r.a0.toNat r.a1.toNat v0 v1 dv hOpBin hev
              · cases hev
            · cases hev
          | symApp =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev ⊢
            have hpoolDag : (probToDag p).pool = p.pool := rfl
            rw [hpoolDag] at hev
            obtain ⟨hopSymRec, ha1Ge2⟩ := hrWf.2.1 har
            have hopSym : op = .symApp := by rw [hop] at hopSymRec; cases hopSymRec; rfl
            split at hev
            · rename_i hPoolOk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hPoolOk
              have hPoolLeQ : r.a0.toNat + r.a1.toNat ≤ q.pool.size := by
                rw [hxp, Array.size_append]; omega
              have hOffQ : r.a0.toNat < q.pool.size := by omega
              have hOffP : r.a0.toNat < p.pool.size := by omega
              have hArgsSome : ∀ (off cnt : Nat), off + cnt ≤ p.pool.size →
                  (∀ x ∈ ((p.pool.extract off (off + cnt)).toList.map fun cid =>
                    if _ : cid.toNat < i then
                      evalDagNode (probToDag p) M ρ cid.toNat
                    else none), x.isSome = true) →
                  ∃ (bArgs : List { c : Nat // c < i }) (dvs : List (DynVal M.R M.U M.D)),
                    extractBoundedPoolChildren? q.pool i off cnt = some bArgs ∧
                    evalBoundedList?
                      (fun y _ => d.evalNodeExt? (d.liftModelExt Mq) y env) bArgs =
                      some dvs ∧
                    ((p.pool.extract off (off + cnt)).toList.map fun cid =>
                      if _ : cid.toNat < i then
                        evalDagNode (probToDag p) M ρ cid.toNat
                      else none) = dvs.map Option.some := by
                intro off cnt
                induction cnt generalizing off with
                | zero =>
                  intro _ _
                  exact ⟨[], [], rfl, rfl, by
                    have he : p.pool.extract off (off + 0) = #[] :=
                      Array.extract_eq_empty_iff.mpr (by omega)
                    rw [he]; rfl⟩
                | succ cnt ihc =>
                  intro hle hall
                  have hOffLt : off < p.pool.size := by omega
                  have hOffLtQ : off < q.pool.size := by rw [hxp, Array.size_append]; omega
                  have hExtSplit : (p.pool.extract off (off + (cnt + 1))).toList =
                      p.pool[off] :: (p.pool.extract (off + 1) (off + 1 + cnt)).toList := by
                    rw [Array.toList_extract, Array.toList_extract]
                    simp only [List.extract_eq_take_drop,
                      show off + (cnt + 1) - off = cnt + 1 by omega,
                      show off + 1 + cnt - (off + 1) = cnt by omega]
                    rw [List.drop_eq_getElem_cons (by simpa using hOffLt), List.take_succ_cons]
                    rfl
                  rw [hExtSplit, List.map_cons] at hall ⊢
                  have hhead := hall _ List.mem_cons_self
                  have hcidLt : p.pool[off].toNat < i := by
                    by_cases hlt : p.pool[off].toNat < i
                    · exact hlt
                    · simp [hlt] at hhead
                  simp only [hcidLt, ↓reduceDIte] at hhead ⊢
                  cases hv0 : evalDagNode (probToDag p) M ρ p.pool[off].toNat with
                  | none => rw [hv0] at hhead; cases hhead
                  | some v0 =>
                    have hih0 := ih p.pool[off].toNat hcidLt (by omega) ρ env hrel v0 hv0
                    obtain ⟨bRest, dvsRest, hExtR, hEvR, hMapR⟩ :=
                      ihc (off + 1) (by omega) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                    have hqGet : q.pool[off] = p.pool[off] := by
                      simp [hxp, Array.getElem_append_left hOffLt]
                    refine ⟨⟨q.pool[off].toNat, hqGet ▸ hcidLt⟩ :: bRest, v0 :: dvsRest,
                      ?_, ?_, ?_⟩
                    · simp [extractBoundedPoolChildren?, hOffLtQ, hqGet, hcidLt, hExtR]
                    · simp only [evalBoundedList?, hqGet, hih0, hEvR, bind, Option.bind]; rfl
                    · exact congrArg (List.cons (some v0)) hMapR
              have hallSome : ∀ x ∈ ((p.pool.extract (r.a0.toNat + 1)
                  (r.a0.toNat + r.a1.toNat)).toList.map fun cid =>
                    if _ : cid.toNat < i then
                      evalDagNode (probToDag p) M ρ cid.toNat
                    else none), x.isSome = true := by
                unfold evalSymApply at hev
                by_cases hltSym : (p.pool.getD r.a0.toNat 0).toNat < (probToSig p).funs.length
                · simp only [hltSym, ↓reduceDIte] at hev
                  cases hba : buildArgsVal? ((probToSig p).funs.get ⟨_, hltSym⟩).args _ with
                  | none => rw [hba] at hev; cases hev
                  | some _ => exact buildArgsVal?_all_isSome hba
                · simp only [hltSym, ↓reduceDIte] at hev; cases hev
              have hArith : r.a0.toNat + 1 + (r.a1.toNat - 1) = r.a0.toNat + r.a1.toNat := by omega
              obtain ⟨bArgs, dvs, hExtB, hEvB, hMapB⟩ :=
                hArgsSome (r.a0.toNat + 1) (r.a1.toNat - 1) (by omega) (by rwa [hArith])
              rw [← hArith, hMapB] at hev
              obtain ⟨hSym, hAppEq⟩ := hEvalSym (p.pool.getD r.a0.toNat 0).toNat dvs dv hev
              have hnotBad :
                  (op != .symApp || decide (r.a1.toNat < 2) ||
                    decide (r.a0.toNat + r.a1.toNat > q.pool.size)) = false := by
                have h1 : (op != .symApp) = false := by rw [hopSym]; rfl
                have h2 : decide (r.a1.toNat < 2) = false := decide_eq_false (by omega)
                have h3 : decide (r.a0.toNat + r.a1.toNat > q.pool.size) = false :=
                  decide_eq_false (by omega)
                rw [h1, h2, h3]; rfl
              have hqSym : q.pool[r.a0.toNat].toNat = (p.pool.getD r.a0.toNat 0).toNat := by
                simp [hxp, Array.getD, hOffP, Array.getElem_append_left hOffP]
              have hSymQ : q.pool[r.a0.toNat].toNat < d.nSyms := hqSym ▸ hSym
              simp only [hnotBad, Bool.false_eq_true, ↓reduceIte, hOffQ, ↓reduceDIte, hSymQ,
                hExtB, hEvB]
              have hFinEq : ∀ (k1 k2 : Nat)
                  (h1 : k1 < d.sigExt.funs.length) (h2 : k2 < d.sigExt.funs.length), k1 = k2 →
                  (do let argsVal ← castDynArgs? (d.sigExt.funs.get ⟨k1, h1⟩).args dvs
                      some (⟨(d.sigExt.funs.get ⟨k1, h1⟩).ret,
                        (d.liftModelExt Mq).symApply ⟨k1, h1⟩ argsVal⟩ :
                        DynVal M.R M.U M.D)) =
                  (do let argsVal ← castDynArgs? (d.sigExt.funs.get ⟨k2, h2⟩).args dvs
                      some (⟨(d.sigExt.funs.get ⟨k2, h2⟩).ret,
                        (d.liftModelExt Mq).symApply ⟨k2, h2⟩ argsVal⟩ :
                        DynVal M.R M.U M.D)) := by
                intro k1 k2 h1 h2 hk; subst hk; rfl
              have hIdxEq : ∀ (pp : Array UInt32) (hOffPP : r.a0.toNat < pp.size),
                  pp = q.pool → pp[r.a0.toNat].toNat = (p.pool.getD r.a0.toNat 0).toNat := by
                intro pp hOffPP hpp; subst hpp; exact hqSym
              exact (hFinEq _ _ _ _ (hIdxEq (d.poolForNode i) _ (hd_pool i hi))).trans hAppEq
            · cases hev

/-- The checker's datatype declarations of `q` are the raw declarations of `p`. -/
private theorem wireProbToDtDecls_eq {nU : Nat} {bvs ds : List Nat} {p q : SundanceProb}
    (hwf : TacticProbWf nU bvs ds p) (hf : ProbExtendsFacts p q)
    (hdts : decodeDtTable? q.dtRaw = some q.dts) :
    Cpc.Wire.probToDtDecls q.toProb = probToDtDeclsRaw p := by
  unfold Cpc.Wire.probToDtDecls probToDtDeclsRaw
  simp only [SundanceProb.toProb, hf.sorts, hwf.sorts, tableMode_mkSorts hwf.tab, hdts, hf.dts,
    resolvedSortsExt_mkSorts_getElem? hwf.tab]
  rfl

private theorem dtModelAxioms_transport {s1 s2 : Sig} (h : s1 = s2) {dts : List DtDecl}
    {M : Model s1} (hM : DtModelAxioms s1 dts M) : DtModelAxioms s2 dts (transportModel h M) := by
  cases h; exact hM

/-- Semantic transfer against the raw datatype declarations: a model of `p`'s asserts satisfying
the datatype axioms of `probToDtDeclsRaw p` contradicts `q.toProb.UnsatDt`. -/
theorem probExtends_unsatDt_raw {g : Goal} {p q : SundanceProb}
    (he : encode g = some p) (hext : probExtends p q = true)
    (hlems : q.lemmas = #[]) (hdts : decodeDtTable? q.dtRaw = some q.dts)
    (hunsat : q.toProb.UnsatDt) (M : Model (probToSig p))
    (hMdt : DtModelAxioms (probToSig p) (probToDtDeclsRaw p) M)
    (hMas : ∀ tid ∈ p.asserts.toList, evalBoolNode (probToDag p) M (defaultVarEnv M) tid) :
    False := by
  have hf := probExtends_facts hext
  have hwf := encode_tacticWf he
  have hargLt := encode_syms_argSorts_lt he
  have hSig := sigExt_eq_probToSig hwf hf hargLt
  have hBody : ∀ (j : Nat) (r : NodeRec), p.nodes[j]? = some r → r.ar = .pooled →
      NodeOp.ofUInt16? r.op = some .forallOp → ∀ ρ : Spec.VarEnv M, ∃ P,
        evalDagNode (probToDag p) M ρ ((p.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) =
          some ⟨.bool, P⟩ := by
    intro j r hr har hfop ρ
    obtain ⟨_, _, _, a, ha, haj⟩ := hwf.forallOk j r hr har hfop
    have hb := hMas a ha
    unfold evalBoolNode at hb
    rw [haj] at hb
    cases hev : evalDagNode (probToDag p) M (defaultVarEnv M) j with
    | none => rw [hev] at hb; cases hb
    | some dv =>
      obtain ⟨vs, -, -, -, -, -, hall⟩ := evalDagNode_forall (dag := probToDag p) hr har hfop hev
      rw [hall] at hb
      have hX := hb (defaultArgs M _)
      dsimp only at hX
      cases hb1 : evalDagNode (probToDag p) M ((defaultVarEnv M).updateList vs (defaultArgs M _))
          (((probToDag p).pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) with
      | none => rw [hb1] at hX; exact hX.elim
      | some dv1 =>
        rcases dv1 with ⟨σ, v⟩
        cases σ with
        | bool =>
          obtain ⟨v', hv'⟩ := evalDagNode_shape hwf M _ _ ρ .bool v hb1
          exact ⟨v', hv'⟩
        | _ => rw [hb1] at hX; exact hX.elim
  let Mq : Model q.toProb.sigExt := transportModel hSig.symm M
  refine hunsat Mq ?_ ⟨?_, ?_⟩
  · rw [wireProbToDtDecls_eq hwf hf hdts]
    exact dtModelAxioms_transport hSig.symm hMdt
  · intro tid htid
    have htidP : tid ∈ p.asserts.toList := by
      simpa [SundanceProb.toProb, hf.asserts] using htid
    have hltP : tid.toNat < p.nodes.size := hf.assertsOk tid htidP
    obtain ⟨xn, hxn⟩ := hf.nodes
    have hltQ : tid.toNat < q.toProb.nodes.size := by
      simp [SundanceProb.toProb, hxn]; omega
    refine ⟨hltQ, ?_⟩
    have hbool := hMas tid htidP
    unfold evalBoolNode at hbool
    cases hev : evalDagNode (probToDag p) M (defaultVarEnv M) tid.toNat with
    | none => rw [hev] at hbool; cases hbool
    | some dv =>
      rw [hev] at hbool
      rcases dv with ⟨σ, v⟩
      cases σ with
      | bool =>
        have hevQ : (DagView.ofProb q.toProb).evalNodeExt?
            ((DagView.ofProb q.toProb).liftModelExt Mq) tid.toNat VarEnv.empty = some ⟨.bool, v⟩ :=
          evalDagNode_imp_evalNodeExt?_aux hwf hf hSig M hBody tid.toNat hltP
            (defaultVarEnv M) Cpc.Wire.VarEnv.empty (VarRel.empty M) ⟨.bool, v⟩ hev
        unfold Prob.holdsTermExt DagView.holdsTermExt DagView.holdsNodeExt
        rw [hevQ]
        exact hbool
      | int | real | bv _ | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
        cases hbool
  · intro tid htid
    simp [SundanceProb.toProb, hlems] at htid

private theorem wireProbToDtDecls_nil {q : SundanceProb}
    (hdts : decodeDtTable? q.dtRaw = some #[]) :
    Cpc.Wire.probToDtDecls q.toProb = [] := by
  unfold Cpc.Wire.probToDtDecls
  simp only [SundanceProb.toProb, hdts]
  cases resolveSortTableMode? .fullDtQuant q.sorts.toList #[] <;> simp

/-- Semantic transfer from the unified `CheckCoreExt` postcondition (`q.toProb.UnsatDt`)
to `SundanceUnsat p` for any encoded goal `p` without datatypes extended by a lemma-free `q`. -/
theorem probExtends_unsatDt {g : Goal} {p q : SundanceProb}
    (he : encode g = some p) (hext : probExtends p q = true)
    (hlems : q.lemmas = #[]) (hpd : p.dts = #[]) (hdts : decodeDtTable? q.dtRaw = some #[])
    (hunsat : q.toProb.UnsatDt) : SundanceUnsat p := by
  intro M hM
  have hqd : q.dts = #[] := by rw [(probExtends_facts hext).dts, hpd]
  refine probExtends_unsatDt_raw he hext hlems (by rw [hqd]; exact hdts) hunsat M ?_ hM.2
  have hnil : probToDtDeclsRaw p = [] := by simp [probToDtDeclsRaw, hpd]
  rw [hnil]
  exact dtModelAxioms_nil _ _

/-! ## 2. Unified `CheckCoreExt` Refutation Soundness (`<= std3`) -/

/-- **Unified `CheckCoreExt` refutation soundness for `by sundance` (`<= std3`)**:
a verified run of the `checkCoreExtSundanceProc` checker returning `rc = 1#64` refutes
`g.Holds c` whenever `checkProbExt g ins[0] = true`. -/
theorem checkCoreExt_refute (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : checkCoreExtSundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (hchk : checkProbExt g ins[0] = true) (c : Ctx) (hc : g.Holds c)
    (hdt : g.DtOk c) : False := by
  obtain ⟨_, _, pCpc, rom, _, hsp, _, _, hunsat⟩ := hpost.2 hrc
  cases he : encode g with
  | none => simp [checkProbExt, he] at hchk
  | some p =>
    cases hdec : decodeProbBytes? ins[0] with
    | none => simp [checkProbExt, he, hdec] at hchk
    | some q =>
      simp only [checkProbExt, he, hdec, Bool.and_eq_true, List.isEmpty_iff] at hchk
      obtain ⟨hext, hlemsL⟩ := hchk
      have hlems : q.lemmas = #[] := Array.toList_inj.mp (by simpa using hlemsL)
      obtain ⟨hpEq, _⟩ := splitIn0_eq_decodeProbBytes? hsp hdec
      subst hpEq
      obtain ⟨M, hMdt, hMas⟩ := encode_model he c hc hdt.encDtOk
      exact probExtends_unsatDt_raw he hext hlems (decodeProbBytes?_dtRaw hdec) hunsat M hMdt hMas

/-- `checkCoreExt_refute` with the kernel-fast `checkProbExtNat` check for a `SizedBytes` input
`ins[0] = ⟨len, n⟩` (`<= std3`). -/
theorem checkCoreExt_refute_sized (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : checkCoreExtSundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (len n : Nat) (hins : ins[0] = SizedBytes.toList ⟨len, n⟩)
    (hchk : checkProbExtNat g len n = true) (c : Ctx) (hc : g.Holds c)
    (hdt : g.DtOk c) : False :=
  checkCoreExt_refute g ins obs hpost hrc h0
    (by rw [hins, ← checkProbExtNat_eq]; exact hchk) c hc hdt

/-- `checkCoreExt_refute` with the `O(|p| log |p|)` prefix-only `checkProbPrefixExtNat` check for
a `SizedBytes` input `ins[0] = ⟨len, n⟩` (`<= std3`). -/
theorem checkCoreExt_refute_prefix_sized (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : checkCoreExtSundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (len n : Nat) (hins : ins[0] = SizedBytes.toList ⟨len, n⟩)
    (hchk : checkProbPrefixExtNat g len n = true) (c : Ctx) (hc : g.Holds c)
    (hdt : g.DtOk c) : False := by
  obtain ⟨_, _, pCpc, rom, _, hsp, _, _, hunsat⟩ := hpost.2 hrc
  cases he : encode g with
  | none => simp [checkProbPrefixExtNat, he] at hchk
  | some p =>
    simp only [checkProbPrefixExtNat, he] at hchk
    rw [hins] at hsp
    obtain ⟨q, hdec, hqEq, _⟩ := decodeProbBytes?_of_splitIn0_prefix hsp hchk
    obtain ⟨hext, hlems⟩ := checkProbPrefixNat_of_decodeProbBytes? hdec hchk
    rw [← hqEq] at hunsat
    obtain ⟨M, hMdt, hMas⟩ := encode_model he c hc hdt.encDtOk
    exact probExtends_unsatDt_raw he hext hlems (decodeProbBytes?_dtRaw hdec) hunsat M hMdt hMas

#assert_std3 splitIn0_eq_decodeProbBytes?
#assert_std3 encode_tacticWf
#assert_std3 probExtends_unsatDt_raw
#assert_std3 probExtends_unsatDt
#assert_std3 checkCoreExt_refute
#assert_std3 checkCoreExt_refute_sized
#assert_std3 checkCoreExt_refute_prefix_sized

end -- public section

end LeanQbe.T.Examples.Sundance.Tactic
