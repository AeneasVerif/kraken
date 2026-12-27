/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Native.Std3Guard

/-!
# Shared `CRP1` Backwards RPN Matcher & DAG Typing Helpers (`Sub.CrpMatch`)

FrameCalc WP soundness proof (`<= std3`, `set_option framecalc.check true`) for `cpc_crp_match_rpn`
in `Cpc.CheckCore.Src.SubAcCrpLia`, plus shared `CRP1` byte-slice, scratch-stack, and DAG
operator-typing helpers re-exported via `Sub.AcCrp`.
-/
set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap Lean.Grind LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.GrindCheckers.AC LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. Shared `CRP1` Word-Slice, Scratch-Stack, & DAG Operator Typing Helpers -/

namespace CrpMatch

private theorem crp_pushInt_word_props {arg : BitVec 64} (harg : arg.toNat < 2 ^ 56) :
    ((arg <<< 8) ||| 1#64).toNat = arg.toNat * 256 + 1 ∧
    Nat.land ((arg <<< 8) ||| 1#64).toNat 255 = 1 ∧
    Nat.shiftRight ((arg <<< 8) ||| 1#64).toNat 8 = arg.toNat := by
  have hsh : (arg <<< 8).toNat = arg.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right harg (by decide : 0 < 256))]
  have hand : ((arg <<< 8) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hj : j = 0
    · subst hj; rw [BitVec.getLsbD_shiftLeft]; rfl
    · have hf : (1#64 : BitVec 64).getLsbD j = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (show (1 : Nat) < 2 ^ 1 by decide)
            (Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hj)))
      rw [hf, Bool.and_false]
  have hor : (arg <<< 8) ||| 1#64 = (arg <<< 8) + 1#64 :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm
  have hsumLt : arg.toNat * 256 + 1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 256) _)
      (Nat.succ_mul arg.toNat 256 ▸ Nat.mul_le_mul_right 256 harg)
  have htot : ((arg <<< 8) ||| 1#64).toNat = arg.toNat * 256 + 1 := by
    rw [hor, BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hsumLt]
  refine ⟨htot, ?_, ?_⟩
  · rw [htot]; change (arg.toNat * 256 + 1) &&& (2 ^ 8 - 1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm, Nat.add_mul_mod_self_right]
  · rw [htot]; change (arg.toNat * 256 + 1) >>> 8 = arg.toNat
    rw [Nat.shiftRight_eq_div_pow, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by decide : 0 < 256),
      Nat.div_eq_of_lt (by decide : 1 < 256), Nat.zero_add]

public theorem denoteExprK_pushInt_single {α : Type} [Ring α]
    (ctx : CommRing.Context α) {arg : BitVec 64} (harg : arg.toNat < 2 ^ 56) (extra : Nat) :
    let w := (arg <<< 8) ||| 1#64
    CommRing.denoteExprK ctx 1 (CommRing.wordStream [w] + 2 ^ 64 * extra) =
      @IntCast.intCast α Ring.intCast (CommRing.coef56K arg.toNat) := by
  intro w
  rcases crp_pushInt_word_props harg with ⟨htot, hland, hshr⟩
  have hwLt : w.toNat < 2 ^ 64 := w.isLt
  have hstream : CommRing.wordStream [w] = w.toNat := by
    dsimp only [CommRing.wordStream, streamOf]; rw [Nat.mul_zero, Nat.add_zero]
  have hlow : low64 (CommRing.wordStream [w] + 2 ^ 64 * extra) = w.toNat := by
    rw [hstream, low64_eq_mod, Nat.mul_comm (2 ^ 64), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hwLt]
  dsimp only [CommRing.denoteExprK, CommRing.rpnLoopK]
  change List.rec (motive := fun _ => α) (OfNat.ofNat 0) (fun x _ _ => x)
    (CommRing.rpnStepK ctx (low64 (CommRing.wordStream [w] + 2 ^ 64 * extra)) []) = _
  rw [hlow]; dsimp only [CommRing.rpnStepK]; rw [hland, hshr]
  change CommRing.denoteInt56K (α := α) arg.toNat = _
  exact CommRing.denoteInt56K_eq_intCast arg.toNat harg

public theorem nodeRec?_some_of_lt {p : Prob} {c : Cert} {nid : Nat}
    (_hp : p.nodes.size = p.header.nNodes.toNat) (_hc : c.nodesX.size = c.header.nNodesX.toNat)
    (h : nid < (⟨p, c⟩ : DagView).nNodes) :
    ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr :=
  dagView_nodeRec?_of_lt h

public theorem wp_load_u32_arr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_array32 hm ha hi hk

end CrpMatch

open CrpMatch

/-! ## 2. Small Arithmetic, Option/Bool, & DAG Operator-Typing Helpers -/

private theorem prof_cases {p : Nat} (h : p ≤ 2) : p = 0 ∨ p = 1 ∨ p = 2 := by
  cases p with
  | zero => exact Or.inl rfl
  | succ n => cases n with
    | zero => exact Or.inr (Or.inl rfl)
    | succ m => cases m with
      | zero => exact Or.inr (Or.inr rfl)
      | succ k =>
        exact absurd h (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ k))))

private theorem eq_some_of_ite_none {α : Type} {c : Bool} {e : Option α} {x : α}
    (h : (if c = true then none else e) = some x) : c = false ∧ e = some x := by
  cases hc : c
  · exact ⟨rfl, by rw [hc] at h; exact h⟩
  · rw [hc] at h; cases h

private theorem eq_some_of_ite_else_none {α : Type} {c : Bool} {e : Option α} {x : α}
    (h : (if c = true then e else none) = some x) : c = true ∧ e = some x := by
  cases hc : c
  · rw [hc] at h; cases h
  · exact ⟨rfl, by rw [hc] at h; exact h⟩

private theorem bv64_shr8_lt56 (w : BitVec 64) : (w >>> (8 : Nat)).toNat < 2 ^ 56 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le w.isLt (by decide : 2 ^ 64 ≤ 2 ^ 8 * 2 ^ 56))

private theorem rpn_off8_bounds {certPtr : BitVec 64} {cert : List UInt8}
    {rpnOff n k : Nat} (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hrpnBnd : rpnOff + 8 * n ≤ cert.length) (hk : k < n) :
    8 * k < 2 ^ 64 ∧ rpnOff + 8 * k + 8 ≤ cert.length := by
  have hmul : 8 * k + 8 ≤ 8 * n := Nat.mul_succ 8 k ▸ Nat.mul_le_mul_left 8 hk
  have h1 : rpnOff + 8 * k + 8 ≤ cert.length :=
    Nat.add_assoc rpnOff (8 * k) 8 ▸ Nat.le_trans (Nat.add_le_add_left hmul rpnOff) hrpnBnd
  have h2 : 8 * k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ rpnOff)
      (Nat.le_trans (Nat.le_add_right _ 8) h1))
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  exact ⟨h2, h1⟩

private theorem vmap_off4_bounds {vmapOff nVars arg clen : Nat}
    (hnVarsLe : nVars ≤ 0x04000000) (hvmapBnd : vmapOff + 4 * (1 + nVars) ≤ clen)
    (hargLt : arg < nVars) :
    4 * (1 + arg) < 2 ^ 64 ∧ vmapOff + 4 * (1 + arg) + 4 ≤ clen := by
  have h1 : 1 + arg + 1 ≤ 1 + nVars := Nat.add_le_add_left hargLt 1
  have hmul : 4 * (1 + arg) + 4 ≤ 4 * (1 + nVars) :=
    Nat.mul_succ 4 (1 + arg) ▸ Nat.mul_le_mul_left 4 h1
  have h4 : 4 * (1 + arg) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hargLt hnVarsLe) 1) (by decide)) (by decide)
  exact ⟨h4, Nat.add_assoc vmapOff (4 * (1 + arg)) 4 ▸
    Nat.le_trans (Nat.add_le_add_left hmul vmapOff) hvmapBnd⟩

private theorem cpcWorkRestFrame_cert {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {remScr cnt : Nat} {ws : CpcWork}
    {F : Mem 64 → Prop} {stk : List (BitVec 32)} {m : Mem 64}
    (hm : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m) :
    ∃ Rcert, (bytes certPtr cert ⋆ Rcert) m := by
  rcases cpcWorkRestFrame_dag hm with ⟨Rdag, hmDag⟩
  exact ⟨bytes in0Ptr in0 ⋆ Rdag, by fperm hmDag⟩

private theorem nodeOp_beq_false_of_ne {a b : NodeOp} (h : a ≠ b) : (a == b) = false :=
  Bool.eq_false_iff.mpr fun hb =>
    have hidx : a.ctorIdx = b.ctorIdx := _root_.of_decide_eq_true hb
    h ((NodeOp.ofNat_ctorIdx a).symm.trans
      ((congrArg NodeOp.ofNat hidx).trans (NodeOp.ofNat_ctorIdx b)))

private def NodeOpTypingProps (d : DagView) (nid : Nat) (nr : NodeRec) (guardT : Bool) : Prop :=
  (nr.ar = .inline1 → ∃ op, NodeOp.ofUInt16? nr.op = some op ∧
    ∃ pref, pref.size = nid ∧ (∀ j (hj : j < pref.size), (pref[j]'hj).sort = d.nodeSortExt j) ∧
      checkOpTypingB pref op [nr.a0.toNat] (d.nodeSortExt nid) = true) ∧
  (nr.ar = .inline2 → (guardT = false ∨ nr.op ≠ NodeOp.dtTester.toUInt16) →
    ∃ op, NodeOp.ofUInt16? nr.op = some op ∧
      ∃ pref, pref.size = nid ∧ (∀ j (hj : j < pref.size), (pref[j]'hj).sort = d.nodeSortExt j) ∧
        checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt nid) = true) ∧
  (nr.ar = .pooled → nr.op ≠ NodeOp.forallOp.toUInt16 → nr.op ≠ NodeOp.existsOp.toUInt16 →
    nr.op ≠ NodeOp.lambdaOp.toUInt16 → 3 ≤ nr.a1.toNat)

private theorem validateNodeRec?_opTyping {d : DagView} {nid : Nat} {nr : NodeRec}
    {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {info : ValidNodeInfo}
    (hpsz : pref.size = nid)
    (hpS : ∀ j (hj : j < pref.size), (pref[j]'hj).sort = d.nodeSortExt j)
    (hinfoS : info.sort = d.nodeSortExt nid)
    (hv0 : validateNodeRec? pool lits sorts syms pref nr = some info) :
    NodeOpTypingProps d nid nr false := by
  dsimp only [validateNodeRec?, Bind.bind, Option.bind] at hv0
  by_cases hs : nr.sortId.toNat < sorts.size
  · rw [dite_eq_left hs] at hv0
    cases hop : NodeOp.ofUInt16? nr.op with
    | none => rw [hop] at hv0; cases hv0
    | some op =>
      have hopCode := NodeOp.toUInt16_of_ofUInt16? hop
      rw [hop] at hv0; dsimp only at hv0
      refine ⟨fun har => ?_, fun har _ => ?_, fun har hnf hne hnl => ?_⟩
      · rw [har] at hv0; dsimp only at hv0
        rcases eq_some_of_ite_else_none (eq_some_of_ite_none hv0).2 with ⟨hchk, hEq⟩
        cases Option.some.inj hEq; rw [← hinfoS]
        exact ⟨op, hop, pref, hpsz, hpS, hchk⟩
      · rw [har] at hv0; dsimp only at hv0
        rcases eq_some_of_ite_else_none (eq_some_of_ite_none hv0).2 with ⟨hchk, hEq⟩
        cases Option.some.inj hEq; rw [← hinfoS]
        exact ⟨op, hop, pref, hpsz, hpS, hchk⟩
      · rw [har] at hv0; dsimp only at hv0
        have hnb : isBinderNodeOp op = false := Bool.eq_false_iff.mpr fun h => by
          rcases (Wire.isBinderNodeOp_eq_true_iff op).mp h with rfl | rfl | rfl
          · exact hnf hopCode.symm
          · exact hne hopCode.symm
          · exact hnl hopCode.symm
        have hbad := (eq_some_of_ite_none hv0).1
        have hnot := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hbad).1).2
        have hdec : decide (if isBinderNodeOp op = true then nr.a1.toNat ≥ 2
            else nr.a1.toNat ≥ 3) = true := by
          cases hd : decide (if isBinderNodeOp op = true then nr.a1.toNat ≥ 2
              else nr.a1.toNat ≥ 3)
          · rw [hd] at hnot; cases hnot
          · rfl
        have hcnt := _root_.of_decide_eq_true hdec
        rw [hnb] at hcnt; exact hcnt
  · rw [dite_eq_right hs] at hv0; cases hv0

private theorem node_opTyping_of_rawDagCtx {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) : NodeOpTypingProps ⟨p, c⟩ nid nr true := by
  rcases dag_node_val hctx hnid hnr with ⟨sorts, syms, _syR, pref, info, hpsz, hpS, hinfoS, hvn⟩
  have hbase : validateNodeRec? ((⟨p, c⟩ : DagView).poolForNode nid)
      ((⟨p, c⟩ : DagView).litsForNode nid) sorts syms pref nr = some info →
      NodeOpTypingProps ⟨p, c⟩ nid nr false := validateNodeRec?_opTyping hpsz hpS hinfoS
  cases wfMode with
  | qfBasic =>
    have hb := hbase hvn
    exact ⟨hb.1, fun har _ => hb.2.1 har (Or.inl rfl), hb.2.2⟩
  | fullDtQuant =>
    dsimp only [validateNodeRecMode?, Bind.bind, Option.bind] at hvn
    by_cases hs : nr.sortId.toNat < sorts.size
    · rw [dite_eq_left hs] at hvn
      cases hop : NodeOp.ofUInt16? nr.op with
      | none => rw [hop] at hvn; cases hvn
      | some op =>
        have hopCode := NodeOp.toUInt16_of_ofUInt16? hop
        rw [hop] at hvn; dsimp only at hvn
        refine ⟨fun har => (hbase (by rw [har] at hvn; exact hvn)).1 har,
          fun har hnotT => ?_, fun har hnf hne hnl => ?_⟩
        · have hnotT' := hnotT.resolve_left Bool.noConfusion
          have hdtF : (op == .dtTester) = false :=
            nodeOp_beq_false_of_ne fun h => hnotT' (by rw [← hopCode, h])
          rw [har] at hvn; dsimp only at hvn; rw [hdtF] at hvn
          exact (hbase hvn).2.1 har (Or.inl rfl)
        · rw [har] at hvn; dsimp only at hvn
          cases hdtU : (op == .dtUpdater)
          · rw [hdtU] at hvn; exact (hbase hvn).2.2 har hnf hne hnl
          · rw [hdtU] at hvn
            have hne3 := (Bool.or_eq_false_iff.mp (eq_some_of_ite_none hvn).1).1
            exact Nat.le_of_eq (bne_eq_false_iff_eq.mp hne3).symm
    · rw [dite_eq_right hs] at hvn; cases hvn

/-! ## 3. `cpc_crp_match_rpn` Pure Algebra & Operator-Typing Soundness -/

private noncomputable def crpEvalList {α : Type} [Ring α]
    (ctx : CommRing.Context α) : List (BitVec 64) → List α → List α
  | [], stk => stk
  | w :: rest, stk => crpEvalList ctx rest (CommRing.rpnStepK ctx w.toNat stk)

private theorem rpnLoopK_eq_crpEvalList {α : Type} [Ring α] (ctx : CommRing.Context α) :
    ∀ (ws : List (BitVec 64)) (extra : Nat) (stk : List α), CommRing.rpnLoopK ctx ws.length
        (CommRing.wordStream ws + 2 ^ (64 * ws.length) * extra) stk = crpEvalList ctx ws stk
  | [], _, stk => rfl
  | w :: rest, extra, stk => by
    have hhead : CommRing.wordStream (w :: rest) + 2 ^ (64 * (w :: rest).length) * extra =
        w.toNat + 2 ^ 64 * (CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra) := by
      dsimp only [CommRing.wordStream, streamOf, List.length_cons]
      rw [Nat.mul_succ 64 rest.length, Nat.add_comm (64 * rest.length) 64, Nat.pow_add,
        Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have hwLt := w.isLt
    have hlow : low64 (w.toNat + 2 ^ 64 *
        (CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra)) = w.toNat := by
      rw [low64_eq_mod, Nat.mul_comm (2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwLt]
    have hnext : next64 (w.toNat + 2 ^ 64 *
        (CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra)) =
        CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra := by
      rw [next64_eq_div, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hwLt, Nat.zero_add]
    change CommRing.rpnLoopK ctx rest.length (next64 _) (CommRing.rpnStepK ctx (low64 _) stk) = _
    rw [hhead, hlow, hnext]
    exact rpnLoopK_eq_crpEvalList ctx rest extra (CommRing.rpnStepK ctx w.toNat stk)

private theorem denoteExprK_of_crpEvalList {α : Type} [Ring α]
    (ctx : CommRing.Context α) (ws : List (BitVec 64)) (extra : Nat) (goalVal : α)
    (heval : crpEvalList ctx ws [] = [goalVal]) : CommRing.denoteExprK ctx ws.length
      (CommRing.wordStream ws + 2 ^ (64 * ws.length) * extra) = goalVal := by
  dsimp only [CommRing.denoteExprK]; rw [rpnLoopK_eq_crpEvalList ctx ws extra [], heval]

private def crpOpAdd (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x49#32 else if prof = 1 then 0x22#32 else 0x35#32
private def crpOpSub (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x4A#32 else if prof = 1 then 0x23#32 else 0x36#32
private def crpOpNeg (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x41#32 else if prof = 1 then 0x20#32 else 0x33#32
private def crpOpMul (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x4B#32 else if prof = 1 then 0x24#32 else 0x37#32

private def crpBinNodeOp (prof opCode : Nat) : NodeOp :=
  if prof = 0 then if opCode = 2 then .bvadd else if opCode = 3 then .bvsub else .bvmul
  else if prof = 1 then if opCode = 2 then .intAdd else if opCode = 3 then .intSub else .intMul
  else if opCode = 2 then .realAdd else if opCode = 3 then .realSub else .realMul

private theorem crpBinNodeOp_props {prof opCode : Nat} (hprof : prof ≤ 2)
    (hopC : opCode = 2 ∨ opCode = 3 ∨ opCode = 5) :
    let op := crpBinNodeOp prof opCode
    let wantW := if opCode = 2 then crpOpAdd prof
      else if opCode = 3 then crpOpSub prof else crpOpMul prof
    wantW.toNat = op.toUInt16.toNat ∧
    op.toUInt16 ≠ NodeOp.forallOp.toUInt16 ∧ op.toUInt16 ≠ NodeOp.existsOp.toUInt16 ∧
    op.toUInt16 ≠ NodeOp.lambdaOp.toUInt16 ∧ op.toUInt16 ≠ NodeOp.dtTester.toUInt16 ∧
    (((op = .bvadd ∨ op = .bvsub ∨ op = .bvmul) ∧
      (if prof = 0 then SmtSort.bv 64 else if prof = 1 then .int else .real) = .bv 64) ∨
     ((op = .intAdd ∨ op = .intSub ∨ op = .intMul) ∧
      (if prof = 0 then SmtSort.bv 64 else if prof = 1 then .int else .real) = .int) ∨
     ((op = .realAdd ∨ op = .realSub ∨ op = .realMul) ∧
      (if prof = 0 then SmtSort.bv 64 else if prof = 1 then .int else .real) = .real)) := by
  rcases prof_cases hprof with rfl | rfl | rfl <;> rcases hopC with rfl | rfl | rfl
  all_goals
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    dsimp only [crpBinNodeOp]
    first
    | exact Or.inl ⟨Or.inl rfl, rfl⟩ | exact Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩
    | exact Or.inl ⟨Or.inr (Or.inr rfl), rfl⟩ | exact Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)
    | exact Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩)
    | exact Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), rfl⟩)
    | exact Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩)
    | exact Or.inr (Or.inr ⟨Or.inr (Or.inr rfl), rfl⟩)

private theorem checkOpTypingB_neg_sort {pref : Array ValidNodeInfo} {a0 : Nat} {op : NodeOp}
    {s : SmtSort} (h0 : a0 < pref.size)
    (hcase : (op = .bvneg ∧ s = .bv 64) ∨ (op = .intNegOp ∧ s = .int) ∨
      (op = .realNegOp ∧ s = .real))
    (hchk : checkOpTypingB pref op [a0] s = true) : pref[a0].sort = s := by
  have hmap : ([a0].map fun c => if h : c < pref.size then pref[c].sort else .bool) =
      [pref[a0].sort] := by simp only [List.map_cons, List.map_nil, h0, ↓reduceDIte]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only [checkOpTypingB] at hchk; rw [hmap] at hchk
    cases hs : pref[a0].sort with
    | bv _ => rw [hs] at hchk; exact (beq_iff_eq.mp hchk).symm
    | _ => rw [hs] at hchk; cases hchk
  · dsimp only [checkOpTypingB] at hchk; rw [hmap] at hchk
    exact (List.cons.inj (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hchk).1)).1
  · dsimp only [checkOpTypingB] at hchk; rw [hmap] at hchk
    exact (List.cons.inj (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hchk).1)).1

private theorem checkOpTypingB_bin_sorts {pref : Array ValidNodeInfo} {a0 a1 : Nat} {op : NodeOp}
    {s : SmtSort} (h0 : a0 < pref.size) (h1 : a1 < pref.size)
    (hcase : ((op = .bvadd ∨ op = .bvsub ∨ op = .bvmul) ∧ s = .bv 64) ∨
      ((op = .intAdd ∨ op = .intSub ∨ op = .intMul) ∧ s = .int) ∨
      ((op = .realAdd ∨ op = .realSub ∨ op = .realMul) ∧ s = .real))
    (hchk : checkOpTypingB pref op [a0, a1] s = true) :
    pref[a0].sort = s ∧ pref[a1].sort = s := by
  have hmap : ([a0, a1].map fun c => if h : c < pref.size then pref[c].sort else .bool) =
      [pref[a0].sort, pref[a1].sort] := by
    simp only [List.map_cons, List.map_nil, h0, h1, ↓reduceDIte]
  have hpair : ∀ t : SmtSort, ([pref[a0].sort, pref[a1].sort] == [t, t]) = true →
      pref[a0].sort = t ∧ pref[a1].sort = t := fun _ h => by
    have h1 := List.cons.inj (beq_iff_eq.mp h)
    exact ⟨h1.1, (List.cons.inj h1.2).1⟩
  have hall : ∀ t : SmtSort, allEqSort t [pref[a0].sort, pref[a1].sort] = true →
      pref[a0].sort = t ∧ pref[a1].sort = t := fun _ h => by
    dsimp only [allEqSort] at h
    rcases Bool.and_eq_true _ _ |>.mp h with ⟨ha, hb⟩
    exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hb).1⟩
  have hbvNary : (match [pref[a0].sort, pref[a1].sort] with
      | .bv w :: s1 :: rest => allEqSort (.bv w) (s1 :: rest) && (.bv 64 : SmtSort) == .bv w
      | _ => false) = true → pref[a0].sort = .bv 64 ∧ pref[a1].sort = .bv 64 := fun h => by
    cases hs0 : pref[a0].sort with
    | bv _ =>
      rw [hs0] at h; rcases Bool.and_eq_true _ _ |>.mp h with ⟨ha, hw⟩
      obtain rfl := SmtSort.bv.inj (beq_iff_eq.mp hw).symm
      dsimp only [allEqSort] at ha
      exact ⟨rfl, beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp ha).1⟩
    | _ => rw [hs0] at h; cases h
  rcases hcase with ⟨rfl | rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩
  all_goals dsimp only [checkOpTypingB] at hchk; rw [hmap] at hchk
  · exact hbvNary hchk
  · cases hs0 : pref[a0].sort with
    | bv _ =>
      rw [hs0] at hchk
      cases hs1 : pref[a1].sort with
      | bv _ =>
        rw [hs1] at hchk; rcases Bool.and_eq_true _ _ |>.mp hchk with ⟨hw12, hw1⟩
        obtain rfl := SmtSort.bv.inj (beq_iff_eq.mp hw1).symm
        exact ⟨rfl, congrArg SmtSort.bv (beq_iff_eq.mp hw12).symm⟩
      | _ => rw [hs1] at hchk; cases hchk
    | _ => rw [hs0] at hchk; cases hchk
  · exact hbvNary hchk
  · exact hall .int (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hchk).1).2
  · exact hpair .int (Bool.and_eq_true _ _ |>.mp hchk).1
  · exact hall .int (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hchk).1).2
  · exact hall .real (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hchk).1).2
  · exact hpair .real (Bool.and_eq_true _ _ |>.mp hchk).1
  · exact hall .real (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hchk).1).2

private noncomputable def CrpEvalEq {α : Type} [Ring α] (val : Nat → α)
    (ctx : CommRing.Context α) (insts : List (BitVec 64)) (t1 : Nat) (t2? : Option Nat)
    (sp rpos : Nat) (stkWs : List (BitVec 32)) : Prop :=
  crpEvalList ctx (insts.drop rpos) (((stkWs.take sp).map fun w => val w.toNat).reverse) =
    [Option.casesOn t2? (val t1) (fun t2 => val t1 - val t2)]

private noncomputable def CrpStackSem (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 : Nat) (t2? : Option Nat)
    (sp rpos : Nat) (stkWs : List (BitVec 32)) : Prop :=
  if prof = 0 then
    ∀ val ctx, IsBvHom d 64 val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs
  else if prof = 1 then
    ∀ val ctx, IsIntHom d val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs
  else
    ∀ (R : Type) [RealField R] ival (rval : Nat → R) ctx, IsRealHom d ival rval →
      (∀ v < vmapTids.length, ctx.get v = rval (vmapTids.getD v 0).toNat) →
      CrpEvalEq rval ctx insts t1 t2? sp rpos stkWs

private theorem crp_neg_node_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {prof : Nat} {tid : BitVec 32}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hprof : prof ≤ 2) (htid : tid.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hsort : (⟨p, c⟩ : DagView).nodeSortExt tid.toNat =
      if prof = 0 then .bv 64 else if prof = 1 then .int else .real)
    (hopAr : (rawNodeRec in0 cert tid.toNat).op_ar = (crpOpNeg prof ||| (1#32 <<< 16))) :
    let d : DagView := ⟨p, c⟩; let c0 := (rawNodeRec in0 cert tid.toNat).a0
    c0.toNat < d.nNodes ∧
    d.nodeSortExt c0.toNat = (if prof = 0 then .bv 64 else if prof = 1 then .int else .real) ∧
    (prof = 0 → ∀ val, IsBvHom d 64 val → val tid.toNat = - val c0.toNat) ∧
    (prof = 1 → ∀ val, IsIntHom d val → val tid.toNat = - val c0.toNat) ∧
    (prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R),
      IsRealHom d ival rval → rval tid.toNat = - rval c0.toNat) := by
  dsimp only
  rcases dagView_nodeRec?_of_lt htid with ⟨wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx htid hwnr with
    ⟨_, _, _, _, ha0Eq, _, _, hopEq, harEq, _, _, hIn1, _⟩
  have hwnrAr : wnr.ar = .inline1 := cpc_arity_eq_of_bv32 (by
    rw [← harEq, hopAr]
    rcases prof_cases hprof with rfl | rfl | rfl <;> rfl)
  have hc0Lt : wnr.a0.toNat < (⟨p, c⟩ : DagView).nNodes := Nat.lt_trans (hIn1 hwnrAr).1 htid
  rw [show (rawNodeRec in0 cert tid.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec]]
  rcases (node_opTyping_of_rawDagCtx hctx htid hwnr).1 hwnrAr with
    ⟨opW, hopW, pref, hpsz, hprefS, hchk⟩
  have ha0Pref : wnr.a0.toNat < pref.size := hpsz ▸ (hIn1 hwnrAr).1
  rw [hsort] at hchk
  rcases prof_cases hprof with rfl | rfl | rfl
  · have hwnrOp : wnr.op = NodeOp.bvneg.toUInt16 := cpc_u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
    rw [hwnrOp] at hopW; obtain rfl : opW = .bvneg := Option.some.inj hopW.symm
    have hs0 := hprefS _ ha0Pref ▸ checkOpTypingB_neg_sort ha0Pref (Or.inl ⟨rfl, rfl⟩) hchk
    exact ⟨hc0Lt, hs0, fun _ val hhom => (hhom.2 _ htid wnr hwnr hsort).1 hwnrAr hwnrOp,
      (fun h => nomatch h), (fun h => nomatch h)⟩
  · have hwnrOp : wnr.op = NodeOp.intNegOp.toUInt16 :=
      cpc_u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
    rw [hwnrOp] at hopW; obtain rfl : opW = .intNegOp := Option.some.inj hopW.symm
    have hs0 := hprefS _ ha0Pref ▸
      checkOpTypingB_neg_sort ha0Pref (Or.inr (Or.inl ⟨rfl, rfl⟩)) hchk
    exact ⟨hc0Lt, hs0, (fun h => nomatch h),
      fun _ val hhom => (hhom.2 _ htid wnr hwnr).1 hwnrAr hwnrOp, (fun h => nomatch h)⟩
  · have hwnrOp : wnr.op = NodeOp.realNegOp.toUInt16 :=
      cpc_u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
    rw [hwnrOp] at hopW; obtain rfl : opW = .realNegOp := Option.some.inj hopW.symm
    have hs0 := hprefS _ ha0Pref ▸
      checkOpTypingB_neg_sort ha0Pref (Or.inr (Or.inr ⟨rfl, rfl⟩)) hchk
    exact ⟨hc0Lt, hs0, (fun h => nomatch h), (fun h => nomatch h),
      fun _ R _ ival rval hhom => (hhom.2.2 _ htid wnr hwnr).2.1 hwnrAr hwnrOp⟩

private theorem crp_bin_node_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {prof opCode : Nat} {tid : BitVec 32} {c0 c1 : UInt32}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hprof : prof ≤ 2) (hopC : opCode = 2 ∨ opCode = 3 ∨ opCode = 5)
    (htid : tid.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hsort : (⟨p, c⟩ : DagView).nodeSortExt tid.toNat =
      if prof = 0 then .bv 64 else if prof = 1 then .int else .real)
    (hbin : dagBinChildren? ⟨p, c⟩ tid.toNat (crpBinNodeOp prof opCode).toUInt16 =
      some (c0, c1)) :
    let d : DagView := ⟨p, c⟩
    let wantSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
    c0.toNat < d.nNodes ∧ c1.toNat < d.nNodes ∧
    d.nodeSortExt c0.toNat = wantSort ∧ d.nodeSortExt c1.toNat = wantSort ∧
    (prof = 0 → ∀ val, IsBvHom d 64 val → val tid.toNat =
      if opCode = 2 then val c0.toNat + val c1.toNat
      else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat) ∧
    (prof = 1 → ∀ val, IsIntHom d val → val tid.toNat =
      if opCode = 2 then val c0.toNat + val c1.toNat
      else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat) ∧
    (prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R), IsRealHom d ival rval →
      rval tid.toNat = if opCode = 2 then rval c0.toNat + rval c1.toNat
        else if opCode = 3 then rval c0.toNat - rval c1.toNat else rval c0.toNat * rval c1.toNat) :=
by
  dsimp only
  rcases crpBinNodeOp_props hprof hopC with ⟨_, hnf, hne, hnl, hnt, hcase⟩
  dsimp only [dagBinChildren?] at hbin
  cases hwnr : (⟨p, c⟩ : DagView).nodeRec? tid.toNat with
  | none => rw [hwnr] at hbin; cases hbin
  | some wnr =>
    rw [hwnr] at hbin; dsimp only at hbin
    rcases eq_some_of_ite_none hbin with ⟨hopF, hbin⟩
    have hwnrOp : wnr.op = (crpBinNodeOp prof opCode).toUInt16 := bne_eq_false_iff_eq.mp hopF
    have hopt := node_opTyping_of_rawDagCtx hctx htid hwnr
    have hwnrAr : wnr.ar = .inline2 ∧ wnr.a0 = c0 ∧ wnr.a1 = c1 := by
      cases har2 : (wnr.ar == .inline2)
      · rw [har2] at hbin
        cases hp2 : (wnr.ar == .pooled && wnr.a1 == 2)
        · rw [hp2] at hbin; cases hbin
        · exfalso; rcases Bool.and_eq_true _ _ |>.mp hp2 with ⟨hpa, ha1⟩
          have harP : wnr.ar = .pooled := by
            cases h : wnr.ar <;> first | rfl | (rw [h] at hpa; cases hpa)
          have hge3 := hopt.2.2 harP (hwnrOp ▸ hnf) (hwnrOp ▸ hne) (hwnrOp ▸ hnl)
          rw [beq_iff_eq.mp ha1] at hge3; exact absurd hge3 (by decide)
      · rw [har2] at hbin
        have hp := Prod.mk.inj (Option.some.inj hbin)
        exact ⟨by cases h : wnr.ar <;> first | rfl | (rw [h] at har2; cases har2), hp.1, hp.2⟩
    rcases hwnrAr with ⟨hAr, rfl, rfl⟩
    rcases (nodeRec_bounds_of_rawDagCtx hctx htid hwnr).2.2.2.2.2.2.2.2.2.2.2.2.1 hAr with
      ⟨hbad, _⟩ | ⟨_, ha0Lt, ha1Lt⟩
    · exact False.elim (hnt (hwnrOp.symm.trans hbad))
    rcases hopt.2.1 hAr (Or.inr (hwnrOp ▸ hnt)) with ⟨opW, hopW, pref, hpsz, hprefS, hchk⟩
    rw [hwnrOp, NodeOp.ofUInt16?_toUInt16] at hopW
    obtain rfl := Option.some.inj hopW.symm
    have ha0P : wnr.a0.toNat < pref.size := hpsz ▸ ha0Lt
    have ha1P : wnr.a1.toNat < pref.size := hpsz ▸ ha1Lt
    rcases checkOpTypingB_bin_sorts ha0P ha1P hcase (hsort ▸ hchk) with ⟨hs0, hs1⟩
    rw [hprefS _ ha0P] at hs0; rw [hprefS _ ha1P] at hs1
    refine ⟨Nat.lt_trans ha0Lt htid, Nat.lt_trans ha1Lt htid, hs0, hs1, ?_, ?_, ?_⟩
    · rintro rfl val hhom; rcases hopC with rfl | rfl | rfl
      · exact (hhom.2 _ htid wnr hwnr hsort).2.1 hAr hwnrOp
      · exact (hhom.2 _ htid wnr hwnr hsort).2.2.1 hAr hwnrOp
      · exact (hhom.2 _ htid wnr hwnr hsort).2.2.2.1 hAr hwnrOp
    · rintro rfl val hhom; rcases hopC with rfl | rfl | rfl
      · exact (hhom.2 _ htid wnr hwnr).2.1 hAr hwnrOp
      · exact (hhom.2 _ htid wnr hwnr).2.2.1 hAr hwnrOp
      · exact (hhom.2 _ htid wnr hwnr).2.2.2.1 hAr hwnrOp
    · rintro rfl R _ iv rv hhom; rcases hopC with rfl | rfl | rfl
      · exact (hhom.2.2 _ htid wnr hwnr).2.2.1 hAr hwnrOp
      · exact (hhom.2.2 _ htid wnr hwnr).2.2.2.1 hAr hwnrOp
      · exact (hhom.2.2 _ htid wnr hwnr).2.2.2.2.1 hAr hwnrOp

private theorem crpStackSem_of_ring {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)}
    (h : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? sp rpos stkWs := by
  dsimp only [CrpStackSem]
  by_cases h0 : prof = 0
  · rw [ite_eq_left h0]; exact fun val ctx _ hv => h val ctx hv
  · rw [ite_eq_right h0]; by_cases h1 : prof = 1
    · rw [ite_eq_left h1]; exact fun val ctx _ hv => h val ctx hv
    · rw [ite_eq_right h1]; exact fun R _ _ rval ctx _ hv => h rval ctx hv

private theorem crpStackSem_map {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp1 rpos1 sp2 rpos2 : Nat} {stk1 stk2 : List (BitVec 32)} (hprof : prof ≤ 2)
    (h0 : prof = 0 → ∀ val ctx, IsBvHom d 64 val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp1 rpos1 stk1 →
      CrpEvalEq val ctx insts t1 t2? sp2 rpos2 stk2) (h1 : prof = 1 → ∀ val ctx, IsIntHom d val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp1 rpos1 stk1 →
      CrpEvalEq val ctx insts t1 t2? sp2 rpos2 stk2)
    (h2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R) ctx, IsRealHom d ival rval →
      (∀ v < vmapTids.length, ctx.get v = rval (vmapTids.getD v 0).toNat) →
      CrpEvalEq rval ctx insts t1 t2? sp1 rpos1 stk1 →
      CrpEvalEq rval ctx insts t1 t2? sp2 rpos2 stk2)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? sp1 rpos1 stk1) :
    CrpStackSem d prof vmapTids insts t1 t2? sp2 rpos2 stk2 := by
  dsimp only [CrpStackSem] at hsem ⊢
  rcases prof_cases hprof with rfl | rfl | rfl
  · rw [ite_eq_left rfl] at hsem ⊢; exact fun v c hh hv => h0 rfl v c hh hv (hsem v c hh hv)
  · rw [ite_eq_right Nat.one_ne_zero, ite_eq_left rfl] at hsem ⊢
    exact fun v c hh hv => h1 rfl v c hh hv (hsem v c hh hv)
  · rw [ite_eq_right (by decide : 2 ≠ 0), ite_eq_right (by decide : 2 ≠ 1)] at hsem ⊢
    exact fun R _ iv rv c hh hv => h2 rfl R iv rv c hh hv (hsem R iv rv c hh hv)

private theorem crpStackSem_init_single (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 : BitVec 32) (stkWs : List (BitVec 32))
    (hcap : 1 ≤ stkWs.length) :
    CrpStackSem d prof vmapTids insts t1.toNat none 1 insts.length (stkWs.set 0 t1) :=
  crpStackSem_of_ring fun _ _ _ => by
    dsimp only [CrpEvalEq]
    have htk := cpc_list_take_set_self stkWs (sp := 0) t1 hcap
    rw [List.take_zero, List.nil_append] at htk
    rw [htk, List.drop_length]; rfl

private theorem crpStackSem_init_sub (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 t2 : BitVec 32) (stkWs : List (BitVec 32))
    (hcap : 2 ≤ stkWs.length) (hlen : 1 ≤ insts.length)
    (hlast : insts[insts.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = 3#64) :
    CrpStackSem d prof vmapTids insts t1.toNat (some t2.toNat)
      2 (insts.length - 1) ((stkWs.set 0 t1).set 1 t2) :=
  crpStackSem_of_ring fun _ _ _ => by
    dsimp only [CrpEvalEq]
    have htk := cpc_list_take_set_pair stkWs (sp := 0) t1 t2 hcap
    rw [List.take_zero, List.nil_append] at htk
    rw [htk, List.drop_eq_getElem_cons (Nat.sub_lt hlen Nat.zero_lt_one), hlast,
      Nat.sub_add_cancel hlen, List.drop_length]; rfl

private theorem crpStackSem_step_var {d : DagView} {prof : Nat} {cert : List UInt8}
    {vmapOff nVars : Nat} {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)}
    (hprof : prof ≤ 2) (hsp : sp < stkWs.length) (hrpos : rpos < insts.length)
    (hop0 : (insts[rpos] &&& 0xFF#64) = 0#64) (hargLt : (insts[rpos] >>> 8).toNat < nVars)
    (hvmapEq : auxRd32 cert (vmapOff + 4 * (1 + (insts[rpos] >>> 8).toNat)) =
      BitVec.setWidth 64 (stkWs[sp]))
    (hsem : CrpStackSem d prof (auxVmapTids (cert.drop vmapOff) 0 nVars)
      insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof (auxVmapTids (cert.drop vmapOff) 0 nVars) insts t1 t2? sp rpos stkWs := by
  have hland : Nat.land (insts[rpos]).toNat 255 = 0 := by
    simpa [BitVec.toNat_and] using congrArg BitVec.toNat hop0
  have hshr : Nat.shiftRight (insts[rpos]).toNat 8 = (insts[rpos] >>> 8).toNat := by
    rw [BitVec.toNat_ushiftRight]; rfl
  have hvmapAt : ((auxVmapTids (cert.drop vmapOff) 0 nVars).getD (insts[rpos] >>> 8).toNat 0).toNat
      = (stkWs[sp]).toNat := by
    dsimp only [auxVmapTids]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hargLt,
      Option.map_some, Option.getD_some, Nat.add_zero, auxRd32_drop, hvmapEq,
      BitVec.toNat_setWidth, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_trans (stkWs[sp]).isLt (by decide)),
      Nat.mod_eq_of_lt (stkWs[sp]).isLt]
  have hgen : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      (∀ v < (auxVmapTids (cert.drop vmapOff) 0 nVars).length,
        ctx.get v = val ((auxVmapTids (cert.drop vmapOff) 0 nVars).getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs := by
    intro α _ val ctx hctxV hE; dsimp only [CrpEvalEq] at hE ⊢
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList]
    have hstep : CommRing.rpnStepK ctx (insts[rpos]).toNat
        (((stkWs.take sp).map fun w => val w.toNat).reverse) =
        ctx.get (insts[rpos] >>> 8).toNat ::
          (((stkWs.take sp).map fun w => val w.toNat).reverse) := by
      dsimp only [CommRing.rpnStepK]; rw [hland, hshr]; rfl
    have hlenV : (auxVmapTids (cert.drop vmapOff) 0 nVars).length = nVars := by
      dsimp only [auxVmapTids]; rw [List.length_map, List.length_range]
    rw [hstep, hctxV _ (hlenV.symm ▸ hargLt), hvmapAt,
      ← cpc_stackVals_pop (fun u => val u.toNat) stkWs hsp]; exact hE
  exact crpStackSem_map hprof (fun _ v c _ => hgen v c) (fun _ v c _ => hgen v c)
    (fun _ _ _ _ rv c _ => hgen rv c) hsem

private theorem crpStackSem_step_const {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)}
    (hprof : prof ≤ 2) (hsp : sp < stkWs.length) (hrpos : rpos < insts.length)
    (hop1 : (insts[rpos] &&& 0xFF#64) = 1#64)
    (hcMatch : CrpRpnMatchesDag d prof [] [((insts[rpos] >>> 8) <<< 8) ||| 1#64]
      (stkWs[sp]).toNat none)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? sp rpos stkWs := by
  let w := insts[rpos]; let arg := w >>> 8
  have hland : Nat.land w.toNat 255 = 1 := by
    simpa [BitVec.toNat_and] using congrArg BitVec.toNat hop1
  have hshr : Nat.shiftRight w.toNat 8 = arg.toNat := by
    dsimp [arg]; rw [BitVec.toNat_ushiftRight]
  have harg56 : arg.toNat < 2 ^ 56 := bv64_shr8_lt56 w
  have hwEq : (arg <<< 8) ||| 1#64 = w := BitVec.eq_of_toNat_eq (by
    rw [(crp_pushInt_word_props harg56).1]
    have hlo : w.toNat % 256 = 1 := by
      have h1 := hland; change w.toNat &&& (2 ^ 8 - 1) = 1 at h1
      rwa [Nat.and_two_pow_sub_one_eq_mod] at h1
    have hhi : w.toNat / 256 = arg.toNat := by
      dsimp [arg]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hdm := Nat.div_add_mod w.toNat 256
    rw [hhi, hlo, Nat.mul_comm] at hdm; exact hdm)
  rw [hwEq] at hcMatch; rcases hcMatch with ⟨_, hcBody⟩
  have hfin : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      CommRing.denoteExprK ctx [w].length (CommRing.wordStream [w] + 2 ^ (64 * [w].length) * 0) =
        val (stkWs[sp]).toNat →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs := fun val ctx hv hE => by
    dsimp only [CrpEvalEq] at hE ⊢
    have hd := denoteExprK_pushInt_single (α := _) ctx harg56 0; rw [hwEq] at hd
    dsimp only [List.length_singleton] at hv
    have hst : ∀ rest : List _,
        CommRing.rpnStepK ctx w.toNat rest = val (stkWs[sp]).toNat :: rest := fun rest => by
      rw [← hv, Nat.mul_one, hd]; dsimp only [CommRing.rpnStepK]; rw [hland, hshr]
      exact congrArg (· :: rest) (CommRing.denoteInt56K_eq_intCast arg.toNat harg56)
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList, hst,
      ← cpc_stackVals_pop (fun u => val u.toNat) stkWs hsp]; exact hE
  refine crpStackSem_map hprof (fun hp0 val ctx hhom _ => ?_) (fun hp1 val ctx hhom _ => ?_)
    (fun hp2 R _ iv rv ctx hhom _ => ?_) hsem
  · rw [ite_eq_left hp0] at hcBody
    exact hfin val ctx (hcBody val ctx hhom (fun _ h => nomatch h) 0)
  · rw [ite_eq_right (hp1 ▸ Nat.one_ne_zero), ite_eq_left hp1] at hcBody
    exact hfin val ctx (hcBody val ctx hhom (fun _ h => nomatch h) 0)
  · rw [ite_eq_right (hp2 ▸ (by decide : 2 ≠ 0)),
        ite_eq_right (hp2 ▸ (by decide : 2 ≠ 1))] at hcBody
    exact hfin rv ctx (hcBody R iv rv ctx hhom (fun _ h => nomatch h) 0)

private theorem word_eq_of_op_arg0 {w : BitVec 64} {k : Nat} (hk : k < 256)
    (hop : (w &&& 0xFF#64) = BitVec.ofNat 64 k) (harg : (w >>> 8) = 0#64) : w.toNat = k := by
  have hlo : w.toNat % 256 = k := by
    have h1 := congrArg BitVec.toNat hop
    rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))] at h1; exact h1
  have hhi : w.toNat / 256 = 0 := by
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using congrArg BitVec.toNat harg
  have hdm := Nat.div_add_mod w.toNat 256
  rw [hhi, hlo, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm.symm

private theorem crpStackSem_step_neg {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)} {c0 : BitVec 32}
    (hprof : prof ≤ 2) (hsp : sp < stkWs.length) (hrpos : rpos < insts.length)
    (hw4 : (insts[rpos]).toNat = 4)
    (hneg0 : prof = 0 → ∀ val, IsBvHom d 64 val → val (stkWs[sp]).toNat = - val c0.toNat)
    (hneg1 : prof = 1 → ∀ val, IsIntHom d val → val (stkWs[sp]).toNat = - val c0.toNat)
    (hneg2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R),
      IsRealHom d ival rval → rval (stkWs[sp]).toNat = - rval c0.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) rpos (stkWs.set sp c0) := by
  have hgen : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      val (stkWs[sp]).toNat = - val c0.toNat →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) rpos (stkWs.set sp c0) := by
    intro α _ val ctx hneg hE; dsimp only [CrpEvalEq] at hE ⊢
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList, hw4, cpc_list_take_set_self stkWs c0 hsp,
      List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, show CommRing.rpnStepK ctx 4 (val c0.toNat :: _) =
        (- val c0.toNat) :: _ from rfl, ← hneg,
      ← cpc_stackVals_pop (fun u => val u.toNat) stkWs hsp]; exact hE
  exact crpStackSem_map hprof (fun hp0 v c hh _ => hgen v c (hneg0 hp0 v hh))
    (fun hp1 v c hh _ => hgen v c (hneg1 hp1 v hh))
    (fun hp2 R _ iv rv c hh _ => hgen rv c (hneg2 hp2 R iv rv hh)) hsem

private theorem crpStackSem_step_bin {d : DagView} {prof opCode : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)} {c0 c1 : UInt32}
    (hprof : prof ≤ 2) (hopC : opCode = 2 ∨ opCode = 3 ∨ opCode = 5)
    (hsp2 : sp + 1 < stkWs.length) (hrpos : rpos < insts.length)
    (hwOp : (insts[rpos]).toNat = opCode)
    (hbin0 : prof = 0 → ∀ val, IsBvHom d 64 val →
      val (stkWs[sp]'(Nat.lt_of_succ_lt hsp2)).toNat =
        if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin1 : prof = 1 → ∀ val, IsIntHom d val →
      val (stkWs[sp]'(Nat.lt_of_succ_lt hsp2)).toNat =
        if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R), IsRealHom d ival rval →
      rval (stkWs[sp]'(Nat.lt_of_succ_lt hsp2)).toNat =
        if opCode = 2 then rval c0.toNat + rval c1.toNat
        else if opCode = 3 then rval c0.toNat - rval c1.toNat else rval c0.toNat * rval c1.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? (sp + 2) rpos
      ((stkWs.set sp c0.toBitVec).set (sp + 1) c1.toBitVec) := by
  have hsp : sp < stkWs.length := Nat.lt_of_succ_lt hsp2
  have hgen : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      val (stkWs[sp]'hsp).toNat =
        (if opCode = 2 then val c0.toNat + val c1.toNat
         else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat) →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? (sp + 2) rpos
        ((stkWs.set sp c0.toBitVec).set (sp + 1) c1.toBitVec) := by
    intro α _ val ctx hbin hE; dsimp only [CrpEvalEq] at hE ⊢
    have hstep : ∀ (a b : α) (rest : List α), CommRing.rpnStepK ctx opCode (b :: a :: rest) =
        (if opCode = 2 then a + b else if opCode = 3 then a - b else a * b) :: rest := by
      intro a b rest; rcases hopC with rfl | rfl | rfl <;> rfl
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList, hwOp,
      cpc_list_take_set_pair stkWs c0.toBitVec c1.toBitVec hsp2, List.map_append]
    simp only [List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, UInt32.toNat_toBitVec]
    rw [hstep, ← hbin, ← cpc_stackVals_pop (fun u => val u.toNat) stkWs hsp]; exact hE
  exact crpStackSem_map hprof (fun hp0 v c hh _ => hgen v c (hbin0 hp0 v hh))
    (fun hp1 v c hh _ => hgen v c (hbin1 hp1 v hh))
    (fun hp2 R _ iv rv c hh _ => hgen rv c (hbin2 hp2 R iv rv hh)) hsem

private theorem crpRpnMatchesDag_of_sem_zero {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat} {stkWs : List (BitVec 32)}
    (hlen : 1 ≤ insts.length) (hsem : CrpStackSem d prof vmapTids insts t1 t2? 0 0 stkWs) :
    CrpRpnMatchesDag d prof vmapTids insts t1 t2? := by
  refine ⟨hlen, ?_⟩; dsimp only [CrpStackSem, CrpEvalEq] at hsem
  simp only [List.drop_zero, List.take_zero, List.map_nil, List.reverse_nil] at hsem
  have ht2 : ∀ {α : Type} [Ring α] (val : Nat → α),
      Option.casesOn t2? (val t1) (fun t2 => val t1 - val t2) =
        match t2? with | none => val t1 | some t2 => val t1 - val t2 := by
    cases t2? <;> intros <;> rfl
  by_cases hp0 : prof = 0
  · rw [ite_eq_left hp0] at hsem ⊢
    exact fun v c hh hv e =>
      denoteExprK_of_crpEvalList c insts e _ ((hsem v c hh hv).trans (congrArg (· :: []) (ht2 v)))
  · rw [ite_eq_right hp0] at hsem ⊢
    by_cases hp1 : prof = 1
    · rw [ite_eq_left hp1] at hsem ⊢
      exact fun v c hh hv e =>
        denoteExprK_of_crpEvalList c insts e _ ((hsem v c hh hv).trans (congrArg (· :: []) (ht2 v)))
    · rw [ite_eq_right hp1] at hsem ⊢
      exact fun R _ iv rv c hh hv e =>
        denoteExprK_of_crpEvalList c insts e _
          ((hsem R iv rv c hh hv).trans (congrArg (· :: []) (ht2 rv)))

/-! ## 4. Loop Invariant & WP Step Helpers -/

private theorem u32_stk_addr (base : BitVec 64) (idx : Val i64) (h : idx.toNat < 2 ^ 62) :
    base + idx * (4 : Val i64) = base + BitVec.ofNat 64 (4 * idx.toNat) :=
  congrArg (base + ·) (cpc_bv64_mul4_eq_ofNat
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)))

private theorem bv64_sub1_add_toNat {x : Val i64} (k : Nat)
    (hx : 0 < x.toNat) (hk : x.toNat - 1 + k < 2 ^ 64) :
    ((x - (1 : Val i64)) + BitVec.ofNat 64 k).toNat = x.toNat - 1 + k := by
  change ((x - 1#64) + BitVec.ofNat 64 k).toNat = x.toNat - 1 + k
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hx)),
    show (1#64 : BitVec 64).toNat = 1 from rfl,
    bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k _) hk), Nat.mod_eq_of_lt hk]

private theorem wp_ternary3_select {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {xBv : Val i64} (k0 k1 : Val i64) (c0 c1 c2 : BitVec 32)
    {bodies : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]]}
    (hbody : ∀ (J : Cont [i32]) (v : BitVec 32),
      v = (if xBv.toNat = k0.toNat then c0 else if xBv.toNat = k1.toNat then c1 else c2) →
      wp Γ Q X ((bodies (J, ())).get Member.here (v, ())) m) : wp Γ Q X (.group bodies fun Js =>
        .let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var xBv, Arg.imm k0, ())⟩ fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm c0, ())) (.group (sig := [[i32]])
            (fun _ => Blocks.cons (fun (p : Tup Val [i32]) => .jump Js.fst (Arg.var p.fst, ()))
              Blocks.nil) fun (Js1 : Tup Cont [[i32]]) =>
            .let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var xBv, Arg.imm k1, ())⟩ fun p =>
            .jnz (Arg.var p.fst) (.jump Js1.fst (Arg.imm c1, ()))
              (.jump Js1.fst (Arg.imm c2, ())))) m := by
  refine wp_join_same (ts := [i32])
    (fun xs =>
      xs.1 = if xBv.toNat = k0.toNat then c0 else if xBv.toNat = k1.toNat then c1 else c2)
    (fun J ⟨v, ⟨⟩⟩ hv => hbody J v hv) (fun _ hJ => ?_)
  fguard_split h0, hn0B => subst h0; exact hJ (c0, ()) (ite_eq_left rfl).symm
  have hn0 : xBv.toNat ≠ k0.toNat := fun h => hn0B (BitVec.eq_of_toNat_eq h)
  refine wp_join_same (ts := [i32]) (fun xs => xs.1 = if xBv.toNat = k1.toNat then c1 else c2)
    (fun _ ⟨v, ⟨⟩⟩ hv => by
      dsimp only [Blocks.get_here]; fsteps_straight
      exact hJ (v, ()) (by rw [ite_eq_right hn0, hv])) (fun _ hJ1 => ?_)
  fguard_split h1, hn1B => subst h1; exact hJ1 (c1, ()) (ite_eq_left rfl).symm
  fsteps_straight
  have hn1 : xBv.toNat ≠ k1.toNat := fun h => hn1B (BitVec.eq_of_toNat_eq h)
  exact hJ1 (c2, ()) (by rw [ite_eq_right hn1])

private noncomputable def CrpLoopInv (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 : Nat) (t2? : Option Nat) (cap : Nat)
    (stkBase : BitVec 64) (Rframe : Mem 64 → Prop) : Tup Val [i64, i64] → Mem 64 → Prop :=
  fun xs ml =>
    ∃ stkWs : List (BitVec 32),
      stkWs.length = cap ∧
      xs.1.toNat ≤ cap ∧
      xs.2.1.toNat ≤ insts.length ∧
      (∀ k (hk : k < stkWs.length), k < xs.1.toNat →
        (stkWs[k]'hk).toNat < d.nNodes ∧
        d.nodeSortExt (stkWs[k]'hk).toNat =
          (if prof = 0 then .bv 64 else if prof = 1 then .int else .real)) ∧
      CrpStackSem d prof vmapTids insts t1 t2? xs.1.toNat xs.2.1.toNat stkWs ∧
      (array (t := i32) stkBase stkWs ⋆ Rframe) ml

private theorem crpLoopInv_pop1 {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat} {cap : Nat}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {sp rpos : Val i64}
    {stkWs : List (BitVec 32)} {ml : Mem 64}
    (hstkLen : stkWs.length = cap) (hspLe : sp.toNat ≤ cap) (hrposLe : rpos.toNat ≤ insts.length)
    (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat → (stkWs[k]'hk).toNat < d.nNodes ∧
      d.nodeSortExt (stkWs[k]'hk).toNat =
        (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hsem' : CrpStackSem d prof vmapTids insts t1 t2?
      (sp - (1 : Val i64)).toNat (rpos - (1 : Val i64)).toNat stkWs)
    (hml : (array (t := i32) stkBase stkWs ⋆ Rframe) ml) :
    CrpLoopInv d prof vmapTids insts t1 t2? cap stkBase Rframe
      (sp - (1 : Val i64), rpos - (1 : Val i64), ()) ml := by
  have hsp' := cpc_bv64_sub1_toNat hspPos
  have hrpos' := cpc_bv64_sub1_toNat hrposPos
  exact ⟨stkWs, hstkLen, hsp' ▸ Nat.le_trans (Nat.sub_le _ _) hspLe,
    hrpos' ▸ Nat.le_trans (Nat.sub_le _ _) hrposLe,
    fun k hk hlt => hstkOk k hk (Nat.lt_trans hlt (hsp' ▸ Nat.sub_lt hspPos Nat.zero_lt_one)),
    hsem', hml⟩

private theorem crpLoopInv_step_neg {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat} {cap : Nat}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {sp rpos : Val i64}
    {stkWs : List (BitVec 32)} {c0 : BitVec 32} {m1 : Mem 64}
    (hprof : prof ≤ 2) (hstkLen : stkWs.length = cap) (hspLe : sp.toNat ≤ cap)
    (hrposLe : rpos.toNat ≤ insts.length) (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat → (stkWs[k]'hk).toNat < d.nNodes ∧
      d.nodeSortExt (stkWs[k]'hk).toNat =
        (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length)
    (hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length)
    (hw4 : (insts[(rpos - (1 : Val i64)).toNat]).toNat = 4) (hc0Lt : c0.toNat < d.nNodes)
    (hc0Sort : d.nodeSortExt c0.toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hneg0 : prof = 0 → ∀ val, IsBvHom d 64 val →
      val (stkWs[(sp - (1 : Val i64)).toNat]).toNat = - val c0.toNat)
    (hneg1 : prof = 1 → ∀ val, IsIntHom d val →
      val (stkWs[(sp - (1 : Val i64)).toNat]).toNat = - val c0.toNat)
    (hneg2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R),
      IsRealHom d ival rval → rval (stkWs[(sp - (1 : Val i64)).toNat]).toNat = - rval c0.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? sp.toNat rpos.toNat stkWs)
    (hm1 : (array (t := i32) stkBase (stkWs.set (sp - (1 : Val i64)).toNat c0) ⋆ Rframe) m1) :
    CrpLoopInv d prof vmapTids insts t1 t2? cap stkBase Rframe
      ((sp - (1 : Val i64)) + 1#64, rpos - (1 : Val i64), ()) m1 := by
  have hsp'Nat := cpc_bv64_sub1_toNat hspPos
  have hrpos'Nat := cpc_bv64_sub1_toNat hrposPos
  have hspSucc : sp.toNat - 1 + 1 = sp.toNat := Nat.sub_add_cancel hspPos
  have hrposSucc : rpos.toNat - 1 + 1 = rpos.toNat := Nat.sub_add_cancel hrposPos
  have hsp'1 := bv64_sub1_add_toNat 1 hspPos (hspSucc.symm ▸ sp.isLt)
  have hsp'1Eq : ((sp - (1 : Val i64)) + 1#64).toNat = sp.toNat := hsp'1.trans hspSucc
  refine ⟨stkWs.set (sp - (1 : Val i64)).toNat c0, by rw [List.length_set, hstkLen],
    hsp'1Eq.symm ▸ hspLe, hrpos'Nat ▸ Nat.le_trans (Nat.sub_le _ _) hrposLe,
    fun k hk hlt => ?_, ?_, hm1⟩
  · rw [hsp'1Eq] at hlt
    by_cases hkeq : k = (sp - (1 : Val i64)).toNat
    · subst hkeq; simp only [List.getElem_set_self]; exact ⟨hc0Lt, hc0Sort⟩
    · rw [List.getElem_set_ne (Ne.symm hkeq)]; exact hstkOk k (List.length_set ▸ hk) hlt
  · have hsp'S : (sp - (1 : Val i64)).toNat + 1 = sp.toNat := hsp'Nat ▸ hspSucc
    have hrpos'S : (rpos - (1 : Val i64)).toNat + 1 = rpos.toNat := hrpos'Nat ▸ hrposSucc
    rw [hsp'1Eq, ← hsp'S]; rw [← hsp'S, ← hrpos'S] at hsem
    exact crpStackSem_step_neg hprof hsp'Lt hrpos'Lt hw4 hneg0 hneg1 hneg2 hsem

private theorem crpLoopInv_step_bin {d : DagView} {prof opCode : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat} {cap : Nat}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {sp rpos : Val i64}
    {stkWs : List (BitVec 32)} {c0 c1 : UInt32} {m2 : Mem 64}
    (hprof : prof ≤ 2) (hopC : opCode = 2 ∨ opCode = 3 ∨ opCode = 5)
    (hstkLen : stkWs.length = cap) (hrposLe : rpos.toNat ≤ insts.length)
    (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hsp2Cap : (sp - (1 : Val i64)).toNat + 2 ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat → (stkWs[k]'hk).toNat < d.nNodes ∧
      d.nodeSortExt (stkWs[k]'hk).toNat =
        (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length)
    (hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length)
    (hwOp : (insts[(rpos - (1 : Val i64)).toNat]).toNat = opCode)
    (hc0Lt : c0.toNat < d.nNodes) (hc1Lt : c1.toNat < d.nNodes) (hc0Sort : d.nodeSortExt c0.toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hc1Sort : d.nodeSortExt c1.toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hbin0 : prof = 0 → ∀ val, IsBvHom d 64 val →
      val (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
        if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin1 : prof = 1 → ∀ val, IsIntHom d val →
      val (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
        if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R), IsRealHom d ival rval →
      rval (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
        if opCode = 2 then rval c0.toNat + rval c1.toNat
        else if opCode = 3 then rval c0.toNat - rval c1.toNat else rval c0.toNat * rval c1.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? sp.toNat rpos.toNat stkWs)
    (hm2 : (array (t := i32) stkBase ((stkWs.set (sp - (1 : Val i64)).toNat c0.toBitVec).set
        ((sp - (1 : Val i64)).toNat + 1) c1.toBitVec) ⋆ Rframe) m2) :
    CrpLoopInv d prof vmapTids insts t1 t2? cap stkBase Rframe
      ((sp - (1 : Val i64)) + 2#64, rpos - (1 : Val i64), ()) m2 := by
  have hsp'Nat := cpc_bv64_sub1_toNat hspPos
  have hrpos'Nat := cpc_bv64_sub1_toNat hrposPos
  have hsp'S : (sp - (1 : Val i64)).toNat + 1 = sp.toNat := hsp'Nat ▸ Nat.sub_add_cancel hspPos
  have hrpos'S : (rpos - (1 : Val i64)).toNat + 1 = rpos.toNat :=
    hrpos'Nat ▸ Nat.sub_add_cancel hrposPos
  have hsp'2Lt64 : sp.toNat - 1 + 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (hsp'Nat ▸ hsp2Cap) hcap64
  have hsp'2 := bv64_sub1_add_toNat 2 hspPos hsp'2Lt64
  have hsp'2Eq : ((sp - (1 : Val i64)) + 2#64).toNat = (sp - (1 : Val i64)).toNat + 2 :=
    hsp'2.trans (congrArg (· + 2) hsp'Nat.symm)
  refine ⟨(stkWs.set (sp - (1 : Val i64)).toNat c0.toBitVec).set
      ((sp - (1 : Val i64)).toNat + 1) c1.toBitVec,
    by simp only [List.length_set, hstkLen], hsp'2Eq ▸ hsp2Cap,
    hrpos'Nat ▸ Nat.le_trans (Nat.sub_le _ _) hrposLe, fun k hk hlt => ?_, ?_, hm2⟩
  · rw [hsp'2Eq] at hlt
    by_cases hk1 : k = (sp - (1 : Val i64)).toNat + 1
    · subst hk1; simp only [List.getElem_set_self, UInt32.toNat_toBitVec]; exact ⟨hc1Lt, hc1Sort⟩
    · rw [List.getElem_set_ne (Ne.symm hk1)]
      by_cases hk0 : k = (sp - (1 : Val i64)).toNat
      · subst hk0; simp only [List.getElem_set_self, UInt32.toNat_toBitVec]; exact ⟨hc0Lt, hc0Sort⟩
      · rw [List.getElem_set_ne (Ne.symm hk0)]
        have hk0' : k < stkWs.length := by rw [List.length_set, List.length_set] at hk; exact hk
        exact hstkOk k hk0' (hsp'S ▸ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hk1)
  · rw [hsp'2Eq]; rw [← hsp'S, ← hrpos'S] at hsem
    exact crpStackSem_step_bin hprof hopC (hstkLen.symm ▸ Nat.lt_of_succ_le hsp2Cap) hrpos'Lt hwOp
      hbin0 hbin1 hbin2 hsem

private theorem crpLoopInv_init_single {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {targetPair nInsts : BitVec 64} {stkWs0 : List (BitVec 32)}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {m1 : Mem 64}
    (hcap : 1 ≤ stkWs0.length) (hinstsLen : insts.length = nInsts.toNat)
    (ht2None : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = true)
    (ht1 : (BitVec.setWidth 32 targetPair).toNat < d.nNodes)
    (ht1Sort : d.nodeSortExt (BitVec.setWidth 32 targetPair).toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hm1 : (array (t := i32) stkBase (stkWs0.set 0 (BitVec.setWidth 32 targetPair)) ⋆ Rframe) m1) :
    CrpLoopInv d prof vmapTids insts (BitVec.setWidth 32 targetPair).toNat
      (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
       else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
      stkWs0.length stkBase Rframe (1#64, nInsts, ()) m1 := by
  refine ⟨stkWs0.set 0 (BitVec.setWidth 32 targetPair), List.length_set,
    hcap, Nat.le_of_eq hinstsLen.symm, fun k _ hlt => ?_, ?_, hm1⟩
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hlt
    simp only [List.getElem_set_self]; exact ⟨ht1, ht1Sort⟩
  · simp only [ht2None, ↓reduceIte]
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, ← hinstsLen]
    exact crpStackSem_init_single _ _ _ insts _ stkWs0 hcap

private theorem crpLoopInv_init_sub {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {targetPair nInsts : BitVec 64} {stkWs0 : List (BitVec 32)}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {m2 : Mem 64}
    (hcap : 2 ≤ stkWs0.length) (hnPos : 1 ≤ insts.length)
    (hnm1 : (nInsts - (1 : Val i64)).toNat = insts.length - 1)
    (ht2Some : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = false)
    (hlast3 : insts[insts.length - 1]'(Nat.sub_lt hnPos Nat.zero_lt_one) = 3#64)
    (ht1 : (BitVec.setWidth 32 targetPair).toNat < d.nNodes)
    (ht1Sort : d.nodeSortExt (BitVec.setWidth 32 targetPair).toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (ht2Lt : (BitVec.setWidth 32 (targetPair >>> 32)).toNat < d.nNodes)
    (ht2Sort : d.nodeSortExt (BitVec.setWidth 32 (targetPair >>> 32)).toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hm2 : (array (t := i32) stkBase ((stkWs0.set 0 (BitVec.setWidth 32 targetPair)).set 1
        (BitVec.setWidth 32 (targetPair >>> 32))) ⋆ Rframe) m2) :
    CrpLoopInv d prof vmapTids insts (BitVec.setWidth 32 targetPair).toNat
      (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
       else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
      stkWs0.length stkBase Rframe (2#64, nInsts - (1 : Val i64), ()) m2 := by
  refine ⟨(stkWs0.set 0 (BitVec.setWidth 32 targetPair)).set 1
      (BitVec.setWidth 32 (targetPair >>> 32)),
    by simp only [List.length_set], hcap, hnm1 ▸ Nat.sub_le insts.length 1,
    fun k _ hlt => ?_, ?_, hm2⟩
  · cases k with
    | zero => rw [List.getElem_set_ne (by decide), List.getElem_set_self]; exact ⟨ht1, ht1Sort⟩
    | succ k' =>
      obtain rfl : k' = 0 := Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hlt)
      simp only [List.getElem_set_self]; exact ⟨ht2Lt, ht2Sort⟩
  · simp only [ht2Some, Bool.false_eq_true, ↓reduceIte]
    rw [show (2#64 : BitVec 64).toNat = 2 from rfl, hnm1]
    exact crpStackSem_init_sub _ _ _ insts _ _ stkWs0 hcap hnPos hlast3

/-- WP helper for the RPN `op = 4` (negation) branch of `cpc_crp_match_rpn`. -/
private theorem wp_crp_match_rpn_neg {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {wfMode : WfMode} {in0Ptr certPtr workPtr workLen nvAndProf sp rpos : Val i64}
    {opNeg : Val i32}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {wl : WorkLayout}
    {remScr cap : Nat} {F : Mem 64 → Prop}
    {stkWs : List (BitVec 32)} {insts : List (BitVec 64)}
    {vmapTids : List UInt32} {t1 : Nat} {t2 : Option Nat}
    {Jnext2 : Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcapLt62 : cap < 2 ^ 62)
    (hprofLe : (nvAndProf >>> 32).toNat ≤ 2)
    (hstkLen : stkWs.length = cap)
    (hspLe : sp.toNat ≤ cap) (hrposLe : rpos.toNat ≤ insts.length)
    (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat →
      stkWs[k].toNat < (⟨p, c⟩ : DagView).nNodes ∧
        (⟨p, c⟩ : DagView).nodeSortExt stkWs[k].toNat =
          if (nvAndProf >>> 32).toNat = 0 then .bv 64
          else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length)
    (hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length)
    (htidLt : (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat < (⟨p, c⟩ : DagView).nNodes)
    (htidSort : (⟨p, c⟩ : DagView).nodeSortExt
      (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
      if (nvAndProf >>> 32).toNat = 0 then .bv 64
      else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (hop4 : (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64) = 4#64)
    (hopNeg : opNeg = crpOpNeg (nvAndProf >>> 32).toNat)
    (hret0 : Q (0#64, ()) ml)
    (hml : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cap ws F) ml)
    (hsem : CrpStackSem ⟨p, c⟩ (nvAndProf >>> 32).toNat vmapTids insts t1 t2
      sp.toNat rpos.toNat stkWs)
    (hJnext2 : ∀ xs mNext,
      CrpLoopInv ⟨p, c⟩ (nvAndProf >>> 32).toNat vmapTids insts t1 t2 cap
        (workPtr + BitVec.ofNat 64 wl.scratchOff)
        (cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cap ws F)
        (xs.1, rpos - (1 : Val i64), ()) mNext →
      Jnext2 xs mNext) :
    wp Γ Q X
      (.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
          (Arg.var (insts[(rpos - (1 : Val i64)).toNat] >>> OfNat.ofNat 8, ()).fst,
           Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
          (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr"
            (Arg.var in0Ptr, Arg.var certPtr,
             Arg.var (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt), ()) fun p =>
            .let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 8, ())⟩ fun p_1 =>
            .load i32 (Arg.var p_1.fst) fun ld =>
            .let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.imm 16, ())⟩ fun p_2 =>
            .let_ ⟨OpCode.or i32, (Arg.var opNeg, Arg.var p_2.fst, ())⟩ fun p_3 =>
            .let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                (Arg.var ld, Arg.var p_3.fst, ())⟩ fun p_4 =>
            .jnz (Arg.var p_4.fst) (.ret (Arg.imm 0, ()))
              (.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                  (Arg.var (sp - (1 : Val i64)),
                   Arg.var ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> OfNat.ofNat 2), ())⟩
                  fun p_5 =>
              .jnz (Arg.var p_5.fst) (.ret (Arg.imm 0, ()))
                (.let_ ⟨OpCode.mul i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 4, ())⟩ fun p_6 =>
                .let_ ⟨OpCode.add i64,
                    (Arg.var (workPtr + BitVec.ofNat 64 wl.scratchOff), Arg.var p_6.fst, ())⟩
                    fun p_7 =>
                .load i32 (Arg.var p.fst) fun ld =>
                .store (t := i32) (Arg.var ld) (Arg.var p_7.fst)
                  (.let_ ⟨OpCode.add i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 1, ())⟩
                      fun p =>
                  .jump (Jnext2, ()).fst (Arg.var p.fst, ())))))) ml := by
  fguard_ok hret0 => harg0
  have hw4 : (insts[(rpos - (1 : Val i64)).toNat]).toNat = 4 :=
    word_eq_of_op_arg0 (by decide) hop4 harg0
  rcases cpcWorkRestFrame_dag hml with ⟨Rdag, hmDag⟩
  refine wp_call_node_addr_ctx hAddr hctx hmDag rfl rfl htidLt rfl fun _ _ _ hmNode => ?_
  fsteps_straight; refine wp_ld_nr_opar hmNode (congrArg (_ + ·) rfl) ?_
  fguard_ok hret0 => hopArB
  have hopAr : (rawNodeRec in0 cert (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat).op_ar =
      (crpOpNeg (nvAndProf >>> 32).toNat ||| (1#32 <<< 16)) := by rwa [← hopNeg]
  fguard_ok hret0
  refine wp_ld_nr_a0 hmNode rfl ?_
  refine wp_store_array32 hml (by
      dsimp only [Arg.val]; exact u32_stk_addr _ _ (Nat.lt_trans (hstkLen ▸ hsp'Lt) hcapLt62))
    hsp'Lt fun m1 hm1 => ?_
  fsteps_straight
  rcases crp_neg_node_props hctx hprofLe htidLt htidSort hopAr with
    ⟨hc0Lt, hc0Sort, hneg0, hneg1, hneg2⟩
  exact hJnext2 ((sp - (1 : Val i64)) + 1#64, ()) m1
    (crpLoopInv_step_neg hprofLe hstkLen hspLe hrposLe hspPos hrposPos hstkOk
      hsp'Lt hrpos'Lt hw4 hc0Lt hc0Sort hneg0 hneg1 hneg2 hsem hm1)

/-- WP helper for the RPN binary opcode (`op ∈ {2, 3, 5}`) branch of `cpc_crp_match_rpn`. -/
private theorem wp_crp_match_rpn_bin {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {wfMode : WfMode}
    {in0Ptr certPtr workPtr workLen nvAndProf sp rpos : Val i64}
    {opAdd opSub opMul : Val i32}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {wl : WorkLayout}
    {remScr cap : Nat} {F : Mem 64 → Prop}
    {stkWs : List (BitVec 32)} {insts : List (BitVec 64)}
    {vmapTids : List UInt32} {t1 : Nat} {t2 : Option Nat}
    {Jnext2 : Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcapLt62 : cap < 2 ^ 62)
    (hprofLe : (nvAndProf >>> 32).toNat ≤ 2)
    (hcapBv : ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat = cap)
    (hstkLen : stkWs.length = cap)
    (hrposLe : rpos.toNat ≤ insts.length)
    (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat →
      stkWs[k].toNat < (⟨p, c⟩ : DagView).nNodes ∧
        (⟨p, c⟩ : DagView).nodeSortExt stkWs[k].toNat =
          if (nvAndProf >>> 32).toNat = 0 then .bv 64
          else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length)
    (hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length)
    (htidLt : (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat < (⟨p, c⟩ : DagView).nNodes)
    (htidSort : (⟨p, c⟩ : DagView).nodeSortExt
      (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
      if (nvAndProf >>> 32).toNat = 0 then .bv 64
      else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (hopAdd : opAdd = crpOpAdd (nvAndProf >>> 32).toNat)
    (hopSub : opSub = crpOpSub (nvAndProf >>> 32).toNat)
    (hopMul : opMul = crpOpMul (nvAndProf >>> 32).toNat)
    (hret0 : Q (0#64, ()) ml)
    (hml : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cap ws F) ml)
    (hsem : CrpStackSem ⟨p, c⟩ (nvAndProf >>> 32).toNat vmapTids insts t1 t2
      sp.toNat rpos.toNat stkWs)
    (hJnext2 : ∀ xs mNext,
      CrpLoopInv ⟨p, c⟩ (nvAndProf >>> 32).toNat vmapTids insts t1 t2 cap
        (workPtr + BitVec.ofNat 64 wl.scratchOff)
        (cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cap ws F)
        (xs.1, rpos - (1 : Val i64), ()) mNext →
      Jnext2 xs mNext) :
    wp Γ Q X
      (.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          .let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
              (Arg.var (insts[(rpos - (1 : Val i64)).toNat] >>> OfNat.ofNat 8, ()).fst,
               Arg.imm 0, ())⟩ fun p =>
          .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
            (.group (sig := [[i32]])
              (fun _ => Blocks.cons (fun p =>
                .call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_bin_children"
                  (Arg.var in0Ptr, Arg.var certPtr,
                   Arg.var (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt), Arg.var p.fst, ()) fun p =>
                .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                    (Arg.var p.fst, Arg.imm 18446744073709551615, ())⟩ fun p_1 =>
                .jnz (Arg.var p_1.fst) (.ret (Arg.imm 0, ()))
                  (.let_ ⟨OpCode.add i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 2, ())⟩ fun p_2 =>
                  .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
                      (Arg.var p_2.fst,
                       Arg.var ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> OfNat.ofNat 2), ())⟩
                      fun p_3 =>
                  .jnz (Arg.var p_3.fst) (.ret (Arg.imm 0, ()))
                    (.let_ ⟨OpCode.mul i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 4, ())⟩
                        fun p_4 =>
                    .let_ ⟨OpCode.add i64,
                        (Arg.var (workPtr + BitVec.ofNat 64 wl.scratchOff), Arg.var p_4.fst, ())⟩
                        fun p_5 =>
                    .let_ ⟨OpCode.trunc 64 32, (Arg.var p.fst, ())⟩ fun p_6 =>
                    .store (t := i32) (Arg.var p_6.fst) (Arg.var p_5.fst)
                      (.let_ ⟨OpCode.add i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 1, ())⟩
                          fun p_7 =>
                      .let_ ⟨OpCode.mul i64, (Arg.var p_7.fst, Arg.imm 4, ())⟩ fun p_8 =>
                      .let_ ⟨OpCode.add i64,
                          (Arg.var (workPtr + BitVec.ofNat 64 wl.scratchOff), Arg.var p_8.fst, ())⟩
                          fun p_9 =>
                      .let_ ⟨OpCode.lshr i64, (Arg.var p.fst, Arg.imm 32, ())⟩ fun p =>
                      .let_ ⟨OpCode.trunc 64 32, (Arg.var p.fst, ())⟩ fun p =>
                      .store (t := i32) (Arg.var p.fst) (Arg.var p_9.fst)
                        (.let_ ⟨OpCode.add i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 2, ())⟩
                            fun p =>
                        .jump (Jnext2, ()).fst (Arg.var p.fst, ()))))))
                Blocks.nil)
              fun Js =>
              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                  (Arg.var (insts[(rpos - (1 : Val i64)).toNat] &&& 255, ()).fst,
                   Arg.imm 2, ())⟩ fun p =>
              .jnz (Arg.var p.fst) (.jump Js.fst (Arg.var opAdd, ()))
                (.group (sig := [[i32]])
                  (fun _ => Blocks.cons (fun p => .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                  fun Js =>
                  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      (Arg.var (insts[(rpos - (1 : Val i64)).toNat] &&& 255, ()).fst,
                       Arg.imm 3, ())⟩ fun p =>
                  .jnz (Arg.var p.fst) (.jump Js.fst (Arg.var opSub, ()))
                    (.jump Js.fst (Arg.var opMul, ())))))
          Blocks.nil)
        fun Js =>
        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
            (Arg.var (insts[(rpos - (1 : Val i64)).toNat] &&& 255, ()).fst,
             Arg.imm 2, ())⟩ fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst ())
          (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              (Arg.var (insts[(rpos - (1 : Val i64)).toNat] &&& 255, ()).fst,
               Arg.imm 3, ())⟩ fun p =>
          .jnz (Arg.var p.fst) (.jump Js.fst ())
            (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                (Arg.var (insts[(rpos - (1 : Val i64)).toNat] &&& 255, ()).fst,
                 Arg.imm 5, ())⟩ fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst ()) (.ret (Arg.imm 0, ()))))) ml := by
  refine wp_join0_same
    ((insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat = 2 ∨
     (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat = 3 ∨
     (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat = 5)
    (fun _ hopC => ?_) (fun _ hJbin => ?_)
  · have hsp'Nat := cpc_bv64_sub1_toNat hspPos
    dsimp only [Blocks.get_here]
    fguard_ok hret0 => harg0
    have hwOp : (insts[(rpos - (1 : Val i64)).toNat]).toNat =
        (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat := by
      have hlt256 : (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat < 256 := by
        rcases hopC with h | h | h <;> rw [h] <;> decide
      exact word_eq_of_op_arg0 hlt256 (by rw [BitVec.ofNat_toNat]; rfl) harg0
    refine wp_ternary3_select 2 3 opAdd opSub opMul fun _ wantW hwant => ?_
    dsimp only [Blocks.get_here]; rw [hopAdd, hopSub, hopMul] at hwant
    change ((insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 2 ∨
            (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 3 ∨
            (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 5) at hopC
    change wantW =
      (if (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 2 then
         crpOpAdd (nvAndProf >>> 32).toNat
       else if (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 3 then
         crpOpSub (nvAndProf >>> 32).toNat
       else crpOpMul (nvAndProf >>> 32).toNat) at hwant
    rcases crpBinNodeOp_props hprofLe hopC with ⟨hwantOp, _, _, _, hnotDtT, _⟩
    rcases cpcWorkRestFrame_dag hml with ⟨Rdag, hmDag⟩
    refine wp_call_bin_children_ctx hBin hctx hmDag rfl rfl htidLt rfl
      (by dsimp only [Arg.val]; rw [hwant]; exact hwantOp) hnotDtT fun pq hpq => ?_
    fguard_ok hret0 => hpqNe
    rcases hpq hpqNe with ⟨c0, c1, hbinEq, habLo, habHi, _, _⟩
    rw [BitVec.ushiftRight_eq'] at habHi
    change BitVec.setWidth 32 (pq >>> (32 : Nat)) = c1.toBitVec at habHi
    fguard_ok hret0 => hsp2CapB
    have hsp'Lt62 : (sp - (1 : Val i64)).toNat < 2 ^ 62 := Nat.lt_trans (hstkLen ▸ hsp'Lt) hcapLt62
    have hsp'2Lt64 : sp.toNat - 1 + 2 < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add_right (hsp'Nat ▸ hsp'Lt62) 2) (by decide)
    have hsp'2 := bv64_sub1_add_toNat 2 hspPos hsp'2Lt64
    have hsp2Cap : (sp - (1 : Val i64)).toNat + 2 ≤ cap := by
      change ((sp - (1 : Val i64)) + 2#64).toNat ≤ _ at hsp2CapB
      rw [hcapBv, hsp'2, ← hsp'Nat] at hsp2CapB; exact hsp2CapB
    fsteps_straight; rw [habLo]
    refine wp_store_array32 hml (by dsimp only [Arg.val]; exact u32_stk_addr _ _ hsp'Lt62) hsp'Lt
      fun m1 hm1 => ?_
    fsteps_straight; rw [habHi]
    have hsp'1 := bv64_sub1_add_toNat 1 hspPos (Nat.lt_trans (Nat.lt_succ_self _) hsp'2Lt64)
    have hsp'1Eq : ((sp - (1 : Val i64)) + (1 : Val i64)).toNat = (sp - (1 : Val i64)).toNat + 1 :=
      hsp'1.trans (congrArg (· + 1) hsp'Nat.symm)
    have hsp'1LtCap : (sp - (1 : Val i64)).toNat + 1 < cap := Nat.lt_of_succ_le hsp2Cap
    refine wp_store_array32 hm1 (by
        dsimp only [Arg.val]
        rw [u32_stk_addr _ ((sp - (1 : Val i64)) + (1 : Val i64))
          (hsp'1Eq.symm ▸ Nat.lt_trans hsp'1LtCap hcapLt62), hsp'1Eq])
      (by rw [List.length_set, hstkLen]; exact hsp'1LtCap) fun m2 hm2 => ?_
    fsteps_straight
    rcases crp_bin_node_props hctx hprofLe hopC htidLt htidSort hbinEq with
      ⟨hc0Lt, hc1Lt, hc0Sort, hc1Sort, hbin0, hbin1, hbin2⟩
    exact hJnext2 ((sp - (1 : Val i64)) + 2#64, ()) m2
      (crpLoopInv_step_bin hprofLe hopC hstkLen hrposLe hspPos hrposPos hsp2Cap
        (Nat.lt_trans hcapLt62 (by decide)) hstkOk hsp'Lt hrpos'Lt hwOp hc0Lt hc1Lt hc0Sort hc1Sort
        hbin0 hbin1 hbin2 hsem hm2)
  · fguard_split h2 => exact hJbin (Or.inl (congrArg BitVec.toNat h2))
    fguard_split h3 => exact hJbin (Or.inr (Or.inl (congrArg BitVec.toNat h3)))
    fguard_split h5 => exact hJbin (Or.inr (Or.inr (congrArg BitVec.toNat h5)))
    fsteps_straight; exact hret0

/-- WP helper for initial stack setup (`target2` single vs pair) in `cpc_crp_match_rpn`. -/
private theorem wp_crp_match_rpn_init {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {in0Ptr certPtr rpnPtr workPtr nInsts nvAndProf targetPair : Val i64}
    {cert in0 : List UInt8} {p : Prob} {c : Cert}
    {ws : CpcWork} {wl : WorkLayout} {rpnOff remScr : Nat} {F : Mem 64 → Prop}
    {stkWs0 : List (BitVec 32)} {insts : List (Val i64)} {vmapTids : List UInt32}
    {Jinit : Cont [i64, i64]}
    (herr0 : Q (0#64, ()) m)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hrpnPtr : rpnPtr = certPtr + BitVec.ofNat 64 rpnOff)
    (hinstsLen : insts.length = nInsts.toNat)
    (hrpnBnd : rpnOff + 8 * insts.length ≤ cert.length)
    (hrpnBytes : bytesOf insts = (cert.drop rpnOff).take (8 * insts.length))
    (hcapGe4 : 4 ≤ stkWs0.length) (hnPos : 1 ≤ insts.length)
    (ht1 : (BitVec.setWidth 32 targetPair).toNat < (⟨p, c⟩ : DagView).nNodes)
    (ht1Sort : (⟨p, c⟩ : DagView).nodeSortExt (BitVec.setWidth 32 targetPair).toNat =
      if (nvAndProf >>> 32).toNat = 0 then .bv 64
      else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (ht2Opt : ∀ t2,
      (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
       else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat) = some t2 →
      t2 < (⟨p, c⟩ : DagView).nNodes ∧
        (⟨p, c⟩ : DagView).nodeSortExt t2 =
          if (nvAndProf >>> 32).toNat = 0 then .bv 64
          else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (hmArr0 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs0 ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr stkWs0.length ws F) m)
    (hJinit : ∀ xs mInit,
      CrpLoopInv ⟨p, c⟩ (nvAndProf >>> 32).toNat vmapTids insts
        (BitVec.setWidth 32 targetPair).toNat
        (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
         else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
        stkWs0.length (workPtr + BitVec.ofNat 64 wl.scratchOff)
        (cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr stkWs0.length ws F)
        (xs.1, xs.2.1, ()) mInit →
      Jinit xs mInit) :
    wp Γ Q X
      (.jnz (Arg.var (BitVec.setWidth 32 (targetPair >>> OfNat.ofNat 32) == 4294967295, ()).fst)
        (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p =>
          .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
          .let_ ⟨OpCode.add i64,
              (Arg.var (workPtr + BitVec.ofNat 64 wl.scratchOff, ()).fst, Arg.var p.fst, ())⟩
              fun p =>
          .store (t := i32) (Arg.var (BitVec.setWidth 32 targetPair, ()).fst) (Arg.var p.fst)
            (.jump (Jinit, ()).fst (Arg.imm 1, Arg.var nInsts, ())))
        (.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
            (Arg.var nInsts, Arg.imm 3, ())⟩ fun p =>
          .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
            (.let_ ⟨OpCode.sub i64, (Arg.var nInsts, Arg.imm 1, ())⟩ fun p =>
            .let_ ⟨OpCode.shl i64, (Arg.var p.fst, Arg.imm 3, ())⟩ fun p =>
            .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
                (Arg.var rpnPtr, Arg.var p.fst, ()) fun p =>
            .let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide), (Arg.var p.fst, Arg.imm 3, ())⟩
                fun p =>
            .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
              (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p =>
              .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
              .let_ ⟨OpCode.add i64,
                  (Arg.var (workPtr + BitVec.ofNat 64 wl.scratchOff, ()).fst, Arg.var p.fst, ())⟩
                  fun p =>
              .store (t := i32) (Arg.var (BitVec.setWidth 32 targetPair, ()).fst) (Arg.var p.fst)
                (.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
                .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                .let_ ⟨OpCode.add i64,
                    (Arg.var (workPtr + BitVec.ofNat 64 wl.scratchOff, ()).fst, Arg.var p.fst, ())⟩
                    fun p =>
                .store (t := i32)
                    (Arg.var (BitVec.setWidth 32 (targetPair >>> OfNat.ofNat 32), ()).fst)
                    (Arg.var p.fst)
                  (.let_ ⟨OpCode.sub i64, (Arg.var nInsts, Arg.imm 1, ())⟩ fun p =>
                  .jump (Jinit, ()).fst (Arg.imm 2, Arg.var p.fst, ()))))))) m := by
  have hcap0 : 0 < stkWs0.length := Nat.lt_of_lt_of_le (by decide) hcapGe4
  fguard_split ht2NoneB ht2SomeB
  · have ht2None : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = true :=
      beq_iff_eq.mpr ht2NoneB
    fsteps_straight
    refine wp_store_array32 hmArr0 (i := 0) (by dsimp only [Arg.val]; rfl) hcap0 fun m1 hm1 => ?_
    fsteps_straight
    exact hJinit (1#64, nInsts, ()) m1
      (crpLoopInv_init_single (Nat.le_trans (by decide) hcapGe4) hinstsLen ht2None ht1 ht1Sort hm1)
  · have ht2Some : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = false :=
      beq_eq_false_iff_ne.mpr ht2SomeB
    rcases ht2Opt (BitVec.setWidth 32 (targetPair >>> 32)).toNat (by rw [ht2Some]; rfl) with
      ⟨ht2Lt, ht2Sort⟩
    fguard_ok herr0
    fsteps_straight
    have hnm1 : (nInsts - (1 : Val i64)).toNat = insts.length - 1 := by
      rw [cpc_bv64_sub1_toNat (hinstsLen ▸ hnPos), hinstsLen]
    have hlastLt : insts.length - 1 < insts.length := Nat.sub_lt hnPos Nat.zero_lt_one
    rcases rpn_off8_bounds hcertFit hrpnBnd hlastLt with ⟨h8Lt64, hrpnLast⟩
    have hnm1Shl : ((nInsts - (1 : Val i64)) <<< (OfNat.ofNat 3 : Nat)).toNat =
        8 * (insts.length - 1) := by
      rw [cpc_bv64_shl3_nat_toNat (hnm1 ▸ h8Lt64), hnm1]
    rcases cpcWorkRestFrame_cert hmArr0 with ⟨Rcert, hmCert0⟩
    refine wp_call_aux_rd64_off hAux64 hrpnPtr hnm1Shl hcertFit hrpnLast hmCert0 ?_
    rw [auxRd64_slice_i64 hrpnBnd hrpnBytes hlastLt]
    fguard_ok herr0 => hlast3
    fsteps_straight
    refine wp_store_array32 hmArr0 (i := 0) (by dsimp only [Arg.val]; rfl) hcap0 fun m1 hm1 => ?_
    fsteps_straight
    refine wp_store_array32 hm1 (i := 1) (by dsimp only [Arg.val]; rfl)
      (by rw [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) hcapGe4) fun m2 hm2 => ?_
    fsteps_straight
    exact hJinit (2#64, nInsts - (1 : Val i64), ()) m2
      (crpLoopInv_init_sub (Nat.le_trans (by decide) hcapGe4) hnPos hnm1 ht2Some hlast3
        ht1 ht1Sort ht2Lt ht2Sort hm2)

/-- WP correctness theorem for `cpc_crp_match_rpn`. -/
public theorem cpc_crp_match_rpn_wp (Γ : Env) (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hConst : Γ.Has "cpc_crp_const_matches" cpcCrpConstMatchesSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) :
    ∀ xs m Q X, cpcCrpMatchRpnSpec xs m Q X → Func.wp Γ cpc_crp_match_rpn_body xs m Q X := by
  rintro ⟨workPtr, rpnPtr, nInsts, vmapPtr, nvAndProf, targetPair, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, rpnOff, vmapOff, insts, F,
     hctx, _, hwlLe, hstEq, hnVarsLe, hprofLe, ht1, ht1Sort, ht2Opt,
     hrpnPtr, hinstsLen, hrpnBnd, hrpnBytes, hvmapPtr, hvmapBnd, _, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hdagC := hctx.1.2.2; rw [ite_eq_left rfl] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  rcases cpc_workScratch_setup hctx hwlLe hstEq with
    ⟨_, hstIn0, hstCert, hstWLen, _, hstScr, _, _, hremLt, hcapBv0, _⟩
  generalize hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl
    at hwlLe hm hQ hstScr hremLt hcapBv0
  let remScr := workLen.toNat - wl.scratchOff
  have hremLe : remScr ≤ 2 ^ 64 := Nat.le_of_lt hremLt
  have h4div : 4 * (remScr / 4) ≤ remScr := Nat.mul_div_le remScr 4
  obtain ⟨stkWs0, hstk0Len, hmArr0⟩ := cpcWork_carve_scratch32 h4div hremLe hm
  rw [← hstk0Len] at hmArr0
  have hcapLt62 : stkWs0.length < 2 ^ 62 := hstk0Len.symm ▸
    Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_lt_of_le workLen.isLt (by decide : 2 ^ 64 ≤ 4 * 2 ^ 62)))
  have hcapBv : ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat =
      stkWs0.length := by
    rw [BitVec.ushiftRight_eq'] at hcapBv0; exact hcapBv0.trans hstk0Len.symm
  have hret0 : ∀ (stkWs' : List (BitVec 32)) (m' : Mem 64), stkWs'.length = stkWs0.length →
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs' ⋆
        cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr stkWs0.length ws F) m' →
      Q (0#64, ()) m' := fun stkWs' m' hlen' hm' =>
    hQ 0#64 m' (Or.inl rfl)
      (cpcWork_restore_scratch32 h4div hremLe (hlen'.trans hstk0Len) (hstk0Len ▸ hm'))
      (fun h => absurd h (by decide))
  rcases cpcWorkRestFrame_state hmArr0 with ⟨Rst, hmSt⟩
  dsimp only [Func.wp, cpc_crp_match_rpn_body]
  refine wp_load_state_0 hmSt rfl ?_; fsteps_straight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  fsteps_straight; rw [hstIn0, hstCert]; fguard_ok herr0 => hnNz
  have hnPos : 1 ≤ insts.length :=
    hinstsLen ▸ Nat.pos_of_ne_zero fun h => hnNz (BitVec.eq_of_toNat_eq h)
  fsteps_straight
  refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  fsteps_straight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  fsteps_straight; rw [hstWLen, hstScr]
  fguard_ok herr0 => hcapGe4B
  have hcapGe4 : 4 ≤ stkWs0.length := hcapBv ▸ hcapGe4B
  refine wp_ternary3_select 0 1 73#32 34#32 53#32 fun _ opAdd hopAdd => ?_
  dsimp only [Blocks.get_here]
  refine wp_ternary3_select 0 1 74#32 35#32 54#32 fun _ opSub hopSub => ?_
  dsimp only [Blocks.get_here]
  refine wp_ternary3_select 0 1 65#32 32#32 51#32 fun _ opNeg hopNeg => ?_
  dsimp only [Blocks.get_here]
  refine wp_ternary3_select 0 1 75#32 36#32 55#32 fun _ opMul hopMul => ?_
  dsimp only [Blocks.get_here]
  change opAdd = crpOpAdd (nvAndProf >>> 32).toNat at hopAdd
  change opSub = crpOpSub (nvAndProf >>> 32).toNat at hopSub
  change opNeg = crpOpNeg (nvAndProf >>> 32).toNat at hopNeg
  change opMul = crpOpMul (nvAndProf >>> 32).toNat at hopMul; fsteps_straight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  fsteps_straight; rw [hstScr]
  let LoopInv := CrpLoopInv ⟨p, c⟩ (nvAndProf >>> 32).toNat
    (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
    insts (BitVec.setWidth 32 targetPair).toNat
    (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
     else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
    stkWs0.length (workPtr + BitVec.ofNat 64 wl.scratchOff)
    (cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr stkWs0.length ws F)
  refine wp_join_group LoopInv (fun _ ⟨sp0, rpos0, ⟨⟩⟩ mInit hInit => ?_) (fun _ hJinit => ?_)
  · dsimp only [Blocks.get_here]
    refine wp_loop_inv (ts := [i64, i64]) LoopInv (fun xs _ => xs.2.1.toNat)
      (fun _ hJloop => by fsteps_straight; exact hJloop (sp0, rpos0, ()) mInit hInit)
      (fun _ ⟨sp, rpos, ⟨⟩⟩ ml hinvL ih => ?_)
    dsimp only [Blocks.get_here]
    rcases hinvL with ⟨stkWs, hstkLen, hspLe, hrposLe, hstkOk, hsem, hml⟩
    refine wp_join0_same (sp = 0#64 ∨ rpos = 0#64) (fun _ _ => ?_) (fun _ hJexit => ?_)
    · dsimp only [Blocks.get_here]
      fguard_split hsp0 =>
        fguard_split hrpos0 =>
          subst hsp0 hrpos0; change CrpStackSem _ _ _ _ _ _ 0 0 stkWs at hsem
          exact hQ 1#64 ml (Or.inr rfl)
            (cpcWork_restore_scratch32 h4div hremLe (hstkLen.trans hstk0Len) (hstk0Len ▸ hml))
            (fun _ => crpRpnMatchesDag_of_sem_zero hnPos hsem)
        fsteps_straight; exact hret0 stkWs ml hstkLen hml
      fsteps_straight; exact hret0 stkWs ml hstkLen hml
    · fguard_split hspPos hsp0B
      · fguard_split hrposPos hrpos0B
        · have hsp'Nat := cpc_bv64_sub1_toNat hspPos
          have hrpos'Nat := cpc_bv64_sub1_toNat hrposPos
          have hsp'LtSp : (sp - (1 : Val i64)).toNat < sp.toNat :=
            hsp'Nat ▸ Nat.sub_lt hspPos Nat.zero_lt_one
          have hrpos'LtR : (rpos - (1 : Val i64)).toNat < rpos.toNat :=
            hrpos'Nat ▸ Nat.sub_lt hrposPos Nat.zero_lt_one
          have hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length :=
            Nat.lt_of_lt_of_le hsp'LtSp (hstkLen.symm ▸ hspLe)
          have hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length :=
            Nat.lt_of_lt_of_le hrpos'LtR hrposLe
          fsteps_straight; refine wp_load_u32_arr _ (sp - (1 : Val i64)).toNat hsp'Lt hml
            (by dsimp only [Arg.val]
                exact u32_stk_addr _ _ (Nat.lt_trans (hstkLen ▸ hsp'Lt) hcapLt62)) ?_
          fsteps_straight
          rcases rpn_off8_bounds hcertFit hrpnBnd hrpos'Lt with ⟨h8Lt64, hrpnK⟩
          have hrposShl := cpc_bv64_shl3_nat_toNat h8Lt64
          rcases cpcWorkRestFrame_cert hml with ⟨Rcert, hmCertL⟩
          refine wp_call_aux_rd64_off hAux64 hrpnPtr hrposShl hcertFit hrpnK hmCertL ?_
          rw [auxRd64_slice_i64 hrpnBnd hrpnBytes hrpos'Lt]
          rcases hstkOk _ hsp'Lt hsp'LtSp with ⟨htidLt, htidSort⟩
          have hsp'Succ : (sp - (1 : Val i64)).toNat + 1 = sp.toNat :=
            hsp'Nat ▸ Nat.sub_add_cancel hspPos
          have hrpos'Succ : (rpos - (1 : Val i64)).toNat + 1 = rpos.toNat :=
            hrpos'Nat ▸ Nat.sub_add_cancel hrposPos
          fsteps_straight; refine wp_join_group
            (fun xs mNext => LoopInv (xs.1, rpos - (1 : Val i64), ()) mNext)
            (fun _ ⟨spNext, ⟨⟩⟩ mNext hNext => by
              dsimp only [Blocks.get_here]; fsteps_straight
              exact ih (spNext, rpos - (1 : Val i64), ()) mNext hrpos'LtR hNext)
            (fun _ hJnext => ?_)
          fguard_split hop0 _
          · fguard_ok (hret0 stkWs ml hstkLen hml) => hargLt
            change (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat <
              (nvAndProf &&& 0xFFFFFFFF#64).toNat at hargLt
            fsteps_straight
            rcases vmap_off4_bounds hnVarsLe hvmapBnd hargLt with ⟨hv4Lt64, hvmapK⟩
            have hvmapIdx := cpc_bv64_shl2_one_add hv4Lt64
            refine wp_call_aux_rd32_off hAux32 hvmapPtr hvmapIdx hcertFit hvmapK hmCertL ?_
            fguard_ok (hret0 stkWs ml hstkLen hml) => hvEq
            fsteps_straight
            refine hJnext (sp - (1 : Val i64), ()) ml
              (crpLoopInv_pop1 hstkLen hspLe hrposLe hspPos hrposPos hstkOk ?_ hml)
            rw [← hsp'Succ, ← hrpos'Succ] at hsem
            exact crpStackSem_step_var hprofLe hsp'Lt hrpos'Lt hop0 hargLt hvEq hsem
          · refine wp_join_group
              (fun xs mNext => LoopInv (xs.1, rpos - (1 : Val i64), ()) mNext)
              (fun _ ⟨spNext, ⟨⟩⟩ mNext hNext => by
                dsimp only [Blocks.get_here]; fsteps_straight
                exact hJnext (spNext, ()) mNext hNext) (fun _ hJnext1 => ?_)
            fguard_split hop1 _
            · c0_hcall hConst
              have harg56 :
                  (insts[(rpos - (1 : Val i64)).toNat] >>> (OfNat.ofNat 8 : Nat)).toNat < 2 ^ 56 :=
                bv64_shr8_lt56 _
              rcases cpcWorkRestFrame_dag hml with ⟨Rdag, hmIn0CertL⟩
              refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, Rdag,
                hctx, htidLt, harg56, hprofLe, htidSort, hmIn0CertL, fun rc hrc01 hrcOk => ?_⟩
              fguard_ok (hret0 stkWs ml hstkLen hml) => hrcNz
              fsteps_straight
              refine hJnext1 (sp - (1 : Val i64), ()) ml
                (crpLoopInv_pop1 hstkLen hspLe hrposLe hspPos hrposPos hstkOk ?_ hml)
              rw [← hsp'Succ, ← hrpos'Succ] at hsem
              exact crpStackSem_step_const hprofLe hsp'Lt hrpos'Lt hop1
                (hrcOk (hrc01.resolve_left hrcNz)) hsem
            · refine wp_join_group
                (fun xs mNext => LoopInv (xs.1, rpos - (1 : Val i64), ()) mNext)
                (fun _ ⟨spNext, ⟨⟩⟩ mNext hNext => by
                  dsimp only [Blocks.get_here]; fsteps_straight
                  exact hJnext1 (spNext, ()) mNext hNext) (fun _ hJnext2 => ?_)
              · fguard_split hop4 _
                · exact wp_crp_match_rpn_neg hAddr hctx hcapLt62 hprofLe hstkLen hspLe hrposLe
                    hspPos hrposPos hstkOk hsp'Lt hrpos'Lt htidLt htidSort hop4 hopNeg
                    (hret0 stkWs ml hstkLen hml) hml hsem hJnext2
                · exact wp_crp_match_rpn_bin hBin hctx hcapLt62 hprofLe hcapBv hstkLen hrposLe
                    hspPos hrposPos hstkOk hsp'Lt hrpos'Lt htidLt htidSort hopAdd hopSub hopMul
                    (hret0 stkWs ml hstkLen hml) hml hsem hJnext2
        · fsteps_straight
          exact hJexit (Or.inr (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hrpos0B)))
      · fsteps_straight
        exact hJexit (Or.inl (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hsp0B)))
  · exact wp_crp_match_rpn_init hAux64 herr0 hcertFit hrpnPtr hinstsLen hrpnBnd hrpnBytes
      hcapGe4 hnPos ht1 ht1Sort ht2Opt hmArr0 hJinit

#assert_std3 cpc_crp_match_rpn_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
