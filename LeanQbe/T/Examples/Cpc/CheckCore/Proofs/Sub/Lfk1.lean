/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
/-!
# Shared Linear Arithmetic (`LFK1` / `ORD1`) Sub-Checker WP Proofs, Part 1 (`Sub.Lfk1`)
FrameCalc `<= std3` WP proofs for `cpc_lin_read_const` and `cpc_lin_accum_expr`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.FC.RegionBytes
  LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.SmtLib2
  LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.GrindCheckers
  LeanQbe.T.Examples.GrindCheckers.Linarith LeanQbe.T.Examples.Cpc.CheckCore.Src
  LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
  LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk LeanQbe.T.Examples.Cpc.CheckCore.Spec
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
  LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. Pure BitVec & Signed Shift Helpers -/

private theorem two_mul_lt {a b : Nat} (h : a < b) : 2 * a < 2 * b :=
  Nat.mul_lt_mul_of_pos_left h (by decide)
private theorem two_mul_add1_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _)
    (Nat.mul_succ 2 a ▸ Nat.mul_le_mul_left 2 h)
private theorem two_mul_ne {a b : Nat} (h : a ≠ b) : 2 * a ≠ 2 * b :=
  fun heq => h (Nat.eq_of_mul_eq_mul_left (by decide) heq)
private theorem two_mul_ne_add1 (a b : Nat) : 2 * a ≠ 2 * b + 1 := fun h => by
  have h1 := congrArg (· % 2) h; simp [Nat.mul_mod_right] at h1
private theorem bv64_add1_toNat {x : BitVec 64} {n : Nat} (h : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + (1 : Val i64)).toNat = x.toNat + 1 := by
  change (x + 1#64).toNat = _
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h hn)]
private theorem bv64_add_toInt_exact52 {a b : BitVec 64}
    (ha1 : -0x10000000000000 < a.toInt) (ha2 : a.toInt < 0x10000000000000)
    (hb1 : -0x10000000000000 < b.toInt) (hb2 : b.toInt < 0x10000000000000) :
    (a + b).toInt = a.toInt + b.toInt :=
  bv64_add_toInt_exact
    (Int.le_trans (by decide) (Int.le_of_lt (Int.add_lt_add ha1 hb1)))
    (Int.lt_trans (Int.add_lt_add ha2 hb2) (by decide))
private theorem mul16_lt_pow64 {sB : BitVec 64} {rB k : Nat}
    (hfit : sB.toNat + rB < 2 ^ 64) (hk : k ≤ rB / 16) : 16 * k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 16 hk) (Nat.mul_div_le rB 16))
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
private theorem mul16_add8_lt_pow64 {sB : BitVec 64} {rB k : Nat}
    (hfit : sB.toNat + rB < 2 ^ 64) (hk : k < rB / 16) : 16 * k + 8 < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add_left (by decide : 8 < 16) (16 * k))
    (Nat.mul_succ 16 k ▸ mul16_lt_pow64 hfit hk)
private theorem ite_none_some {α : Type} {p : Prop} [Decidable p] {a : Option α} {x : α}
    (h : (if p then none else a) = some x) : ¬ p ∧ a = some x := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · cases h
  · exact ⟨hp, h⟩
private theorem dite_some {α : Type} {p : Prop} [Decidable p] {f : p → Option α} {x : α}
    (h : (if hp : p then f hp else none) = some x) : ∃ hp : p, f hp = some x := by
  by_cases hp : p <;> simp only [hp, ↓reduceDIte] at h
  · exact ⟨hp, h⟩
  · cases h
private theorem nodeOp_toUInt16_ne {a b : NodeOp} (h : a ≠ b) : a.toUInt16 ≠ b.toUInt16 := by
  intro heq; apply h; have h1 := congrArg NodeOp.ofUInt16? heq
  rw [NodeOp.ofUInt16?_toUInt16, NodeOp.ofUInt16?_toUInt16] at h1; exact Option.some.inj h1

private theorem ite_some_none {α : Type} {p : Prop} [Decidable p] {x y : α}
    (h : (if p then some x else none) = some y) : p ∧ x = y := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte, Option.some.injEq] at h
  · exact ⟨hp, h⟩
  · cases h

public theorem lfkDirtyCovers_set0 {accWs : List (BitVec 64)} {dirtyWs : List (BitVec 32)}
    {nDirty ovf : Nat} {nv : BitVec 64} (h : LfkDirtyCovers accWs dirtyWs nDirty ovf) :
    LfkDirtyCovers (accWs.set 0 nv) dirtyWs nDirty ovf := by
  intro hovf v hv1 hvLt hne; rw [List.length_set] at hvLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_lt hv1),
    ← List.getD_eq_getElem?_getD] at hne; exact h hovf v hv1 hvLt hne
public theorem lfkDirtyCovers_set_push {accWs : List (BitVec 64)} {dirtyWs : List (BitVec 32)}
    {nDirty ovf v : Nat} {nv : BitVec 64} (hnd : nDirty < dirtyWs.length) (hv32 : v < 2 ^ 32)
    (h : LfkDirtyCovers accWs dirtyWs nDirty ovf) :
    LfkDirtyCovers (accWs.set v nv) (dirtyWs.set nDirty (BitVec.ofNat 32 v)) (nDirty + 1) ovf := by
  intro hovf u hu1 huLt hne; rw [List.length_set] at huLt
  by_cases huv : u = v
  · subst huv; refine ⟨nDirty, Nat.lt_succ_self _, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hnd, Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm huv),
      ← List.getD_eq_getElem?_getD] at hne
    rcases h hovf u hu1 huLt hne with ⟨i, hiLt, hiEq⟩
    refine ⟨i, Nat.lt_trans hiLt (Nat.lt_succ_self _), ?_⟩
    rwa [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_gt hiLt),
      ← List.getD_eq_getElem?_getD]
public theorem lfkDirtyCovers_set_ovf {accWs : List (BitVec 64)} {dirtyWs : List (BitVec 32)}
    {nDirty v : Nat} {nv : BitVec 64} : LfkDirtyCovers (accWs.set v nv) dirtyWs nDirty 1 :=
  fun h => nomatch h
public theorem and1_ne0 {x : BitVec 64} (hne : (x &&& 1#64) ≠ 0#64) : (x &&& 1#64) = 1#64 := by
  have hm : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  apply BitVec.eq_of_toNat_eq; rw [hm]
  have hne0 : x.toNat % 2 ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq (by rw [hm, hz]; rfl))
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt x.toNat (by decide)))
    (Nat.pos_of_ne_zero hne0)
public theorem zext32_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
/-! ## 2. Call Wrappers, `RawDagCtx` Typing, & `cpc_lin_read_const_wp` -/

section DagHelpers
variable {wfMode : WfMode} {p0 pC : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List
  UInt8} {c : Cert} {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array
  ValidNodeInfo}
private theorem allEqSort_mem {s0 : SmtSort} :
    ∀ {ss : List SmtSort}, allEqSort s0 ss = true → ∀ s ∈ ss, s = s0
  | [], _, _, hm => nomatch hm
  | _ :: rest, h, _, hm => by
    simp only [allEqSort, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hm with rfl | htail
    · exact h.1
    · exact allEqSort_mem h.2 _ htail
public theorem dag_arith_typ
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) :
    let d : DagView := ⟨p, c⟩
    (nr.ar = .literal → ((nr.op = NodeOp.intPos.toUInt16 ∨ nr.op = NodeOp.intNeg.toUInt16) →
      d.nodeSortExt nid = .int) ∧ (nr.op = NodeOp.realLit.toUInt16 → d.nodeSortExt nid = .real)) ∧
    (nr.ar = .inline1 → (nr.op = NodeOp.toReal.toUInt16 → d.nodeSortExt nid = .real ∧ d.nodeSortExt
      nr.a0.toNat = .int) ∧ (nr.op = NodeOp.intNegOp.toUInt16 → d.nodeSortExt nr.a0.toNat = .int) ∧
      (nr.op = NodeOp.realNegOp.toUInt16 → d.nodeSortExt nr.a0.toNat = .real)) ∧
    (nr.ar = .inline2 → ((nr.op = NodeOp.intAdd.toUInt16 ∨ nr.op = NodeOp.intSub.toUInt16 ∨ nr.op =
      NodeOp.intMul.toUInt16) → d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat =
      .int) ∧ ((nr.op = NodeOp.realAdd.toUInt16 ∨ nr.op = NodeOp.realSub.toUInt16 ∨ nr.op =
      NodeOp.realMul.toUInt16) → d.nodeSortExt nr.a0.toNat = .real ∧ d.nodeSortExt nr.a1.toNat =
      .real)) ∧
    (nr.ar = .pooled →
      (nr.op = NodeOp.intAdd.toUInt16 → ∀ j < nr.a1.toNat, ∀ ck, (d.poolForNode nid)[nr.a0.toNat +
        j]? = some ck → d.nodeSortExt ck.toNat = .int) ∧
      (nr.op = NodeOp.realAdd.toUInt16 →
        ∀ j < nr.a1.toNat, ∀ ck, (d.poolForNode nid)[nr.a0.toNat + j]? = some ck →
          d.nodeSortExt ck.toNat = .real)) := by
  dsimp only
  rcases dag_node_val hctx hnid hnr with ⟨sorts, syms, syR, pref, info, hpsz, hpS, hiS, hvnM⟩
  have hb_nd : (nr.ar = .literal ∨ nr.ar = .inline1 ∨ (nr.ar = .inline2 ∧ nr.op ≠
    NodeOp.dtTester.toUInt16) ∨ (nr.ar = .pooled ∧ nr.op ≠ NodeOp.dtUpdater.toUInt16)) →
    validateNodeRec? ((⟨p, c⟩ : DagView).poolForNode nid) ((⟨p, c⟩ : DagView).litsForNode nid)
    sorts syms pref nr = some info := by
    intro hnd; cases wfMode with
    | qfBasic => exact hvnM
    | fullDtQuant =>
      unfold validateNodeRecMode? at hvnM; rcases dite_some hvnM with ⟨hS, hvnM⟩
      simp only [Bind.bind, Option.bind] at hvnM
      cases hop : NodeOp.ofUInt16? nr.op with
      | none => simp [hop] at hvnM
      | some op =>
        have hopC := toUInt16_of_nodeOpOfUInt16? hop; simp only [hop] at hvnM
        rcases hnd with har | har | ⟨har, hne⟩ | ⟨har, hne⟩
        · simpa only [har] using hvnM
        · simpa only [har] using hvnM
        · simp only [har] at hvnM; have hneB : (op == .dtTester) = false := by
            cases op <;> first | exact (hne hopC.symm).elim | rfl
          simpa only [hneB, Bool.false_eq_true, ↓reduceIte] using hvnM
        · simp only [har] at hvnM; have hneB : (op == .dtUpdater) = false := by
            cases op <;> first | exact (hne hopC.symm).elim | rfl
          simpa only [hneB, Bool.false_eq_true, ↓reduceIte] using hvnM
  refine ⟨fun har => ?_, fun har => ?_, fun har => ?_, fun har => ?_⟩
  · have hv := hb_nd (Or.inl har); unfold validateNodeRec? at hv; rcases dite_some hv with ⟨_, hv⟩
    simp only [Bind.bind, Option.bind, har] at hv
    have hlitS : ∀ {op : NodeOp} {s : SmtSort}, nr.op = op.toUInt16 →
        (match op with | .intPos | .intNeg => s = .int | .realLit => s = .real | _ => False) →
        (⟨p, c⟩ : DagView).nodeSortExt nid = s := by
      intro op s ho hs
      rw [ho, show NodeOp.ofUInt16? _ = _ from NodeOp.ofUInt16?_toUInt16 _] at hv
      dsimp only at hv; have hv := (ite_none_some hv).2
      cases hex : extractLitLimbs? ((⟨p, c⟩ : DagView).litsForNode nid)
            nr.a0.toNat nr.a1.toNat with
      | none => simp [hex] at hv
      | some _ =>
        simp only [hex] at hv
        cases op <;> simp at hs <;> subst hs <;> (
          dsimp only [NodeOp.casesOn] at hv; cases (ite_some_none hv).2; exact hiS.symm)
    exact ⟨fun ho => ho.elim (fun h => hlitS h rfl) (fun h => hlitS h rfl), fun h => hlitS h rfl⟩
  · have hv := hb_nd (Or.inr (Or.inl har))
    have ha0P : nr.a0.toNat < pref.size :=
      hpsz ▸ ((nodeRec_bounds_of_rawDagCtx hctx hnid hnr).2.2.2.2.2.2.2.2.2.2.2.1 har).1
    unfold validateNodeRec? at hv; rcases dite_some hv with ⟨_, hv⟩
    simp only [Bind.bind, Option.bind, har] at hv
    refine ⟨fun ho => ?_, fun ho => ?_, fun ho => ?_⟩ <;> (
      rw [ho, show NodeOp.ofUInt16? _ = _ from NodeOp.ofUInt16?_toUInt16 _] at hv
      dsimp only at hv; rcases ite_some_none (ite_none_some hv).2 with ⟨hchk, hEq⟩
      cases hEq; unfold checkOpTypingB at hchk
      simp only [List.map_cons, List.map_nil, ha0P, ↓reduceDIte, Bool.and_eq_true,
        beq_iff_eq, List.cons.injEq, and_true] at hchk
      rw [hpS nr.a0.toNat ha0P] at hchk
      first | exact ⟨by rw [← hiS, hchk.2], hchk.1⟩ | exact hchk.1)
  · have hchk2 : ∀ {op : NodeOp}, nr.op = op.toUInt16 → op ≠ .dtTester → nr.a0.toNat < nid ∧
      nr.a1.toNat < nid ∧ checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] info.sort = true := by
      intro op ho hneT; have hneU : nr.op ≠ NodeOp.dtTester.toUInt16 := ho ▸ nodeOp_toUInt16_ne hneT
      have hv := hb_nd (Or.inr (Or.inr (Or.inl ⟨har, hneU⟩)))
      rcases (nodeRec_bounds_of_rawDagCtx hctx hnid hnr).2.2.2.2.2.2.2.2.2.2.2.2.1 har with
        ⟨hbad, _⟩ | ⟨_, h1, h2⟩
      · exact absurd hbad hneU
      · unfold validateNodeRec? at hv; rcases dite_some hv with ⟨_, hv⟩
        simp only [Bind.bind, Option.bind, har, ho, NodeOp.ofUInt16?_toUInt16] at hv
        rcases ite_some_none (ite_none_some hv).2 with ⟨hchk, hEq⟩
        cases hEq; exact ⟨h1, h2, hchk⟩
    have hbinS : ∀ {op : NodeOp} {s : SmtSort}, nr.op = op.toUInt16 →
        (match op with
         | .intAdd | .intSub | .intMul => s = .int
         | .realAdd | .realSub | .realMul => s = .real
         | _ => False) →
        (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = s ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = s := by
      intro op s ho hs; rcases hchk2 ho (by rintro rfl; exact hs) with ⟨h0, h1, hchk⟩
      have h0P : nr.a0.toNat < pref.size := hpsz ▸ h0
      have h1P : nr.a1.toNat < pref.size := hpsz ▸ h1
      cases op <;> simp at hs <;> subst hs <;> (
        unfold checkOpTypingB at hchk
        simp only [List.map_cons, List.map_nil, h0P, h1P, ↓reduceDIte, allEqSort, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
        rw [hpS nr.a0.toNat h0P, hpS nr.a1.toNat h1P] at hchk
        first | exact ⟨hchk.1.2.1, hchk.1.2.2⟩ | exact ⟨hchk.1.1, hchk.1.2⟩)
    exact ⟨fun ho => ho.elim (fun h => hbinS h rfl) (fun h => h.elim (fun h => hbinS h rfl) (fun h
      => hbinS h rfl)), fun ho => ho.elim (fun h => hbinS h rfl) (fun h => h.elim (fun h => hbinS h
      rfl) (fun h => hbinS h rfl))⟩
  · have hexMem : ∀ (pool : Array UInt32) (cnt off : Nat) {cs : List Nat}, extractPoolChildren?
      pool pref.size off cnt = some cs → ∀ j < cnt, ∀ ck, pool[off + j]? = some ck → ck.toNat ∈ cs
      ∧ ck.toNat < nid := by
      intro pool cnt; induction cnt with
      | zero => intro _ _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
      | succ k ih =>
        intro off cs hex j hj ck hget; unfold extractPoolChildren? at hex
        rcases dite_some hex with ⟨hOff, hex⟩
        by_cases hBnd : pool[off].toNat < pref.size
        · simp only [hBnd, ↓reduceIte] at hex
          cases hrec : extractPoolChildren? pool pref.size (off + 1) k with
          | none => simp [hrec] at hex
          | some rest =>
            simp only [hrec, Option.some.injEq] at hex; subst hex
            cases j with
            | zero =>
              rw [Nat.add_zero, Array.getElem?_eq_getElem hOff, Option.some.injEq] at hget
              subst hget; exact ⟨List.mem_cons_self .., hpsz ▸ hBnd⟩
            | succ j' =>
              rw [(Nat.add_assoc off j' 1).symm.trans (Nat.add_right_comm off j' 1)] at hget
              rcases ih (off + 1) hrec j' (Nat.lt_of_succ_lt_succ hj) ck hget with ⟨hm, hlt⟩
              exact ⟨List.mem_cons_of_mem _ hm, hlt⟩
        · simp [hBnd] at hex
    have hpoolOp : ∀ (op : NodeOp) (sWant : SmtSort), nr.op = op.toUInt16 → op ≠ .dtUpdater → (op =
      .intAdd ∧ sWant = .int ∨ op = .realAdd ∧ sWant = .real) → ∀ j < nr.a1.toNat, ∀ ck, ((⟨p, c⟩ :
      DagView).poolForNode nid)[nr.a0.toNat + j]? = some ck → (⟨p, c⟩ : DagView).nodeSortExt
      ck.toNat = sWant := by
      intro op sWant ho hneU hkind j hj ck hget
      have hv := hb_nd (Or.inr (Or.inr (Or.inr ⟨har, ho ▸ nodeOp_toUInt16_ne hneU⟩)))
      unfold validateNodeRec? at hv; rcases dite_some hv with ⟨_, hv⟩
      simp only [Bind.bind, Option.bind, har, ho, NodeOp.ofUInt16?_toUInt16] at hv
      have hv := (ite_none_some hv).2
      cases hex : extractPoolChildren? ((⟨p, c⟩ : DagView).poolForNode nid)
          pref.size nr.a0.toNat nr.a1.toNat with
      | none => simp [hex] at hv
      | some cs =>
        simp only [hex] at hv; rcases ite_some_none hv with ⟨hchk, _⟩
        rcases hexMem _ _ _ hex j hj ck hget with ⟨hm, hltC⟩
        have hcP : ck.toNat < pref.size := hpsz ▸ hltC
        have hsMem : (if h : ck.toNat < pref.size then pref[ck.toNat].sort else .bool) ∈
            cs.map (fun c => if h : c < pref.size then pref[c].sort else .bool) :=
          List.mem_map.mpr ⟨ck.toNat, hm, rfl⟩
        rcases hkind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
          unfold checkOpTypingB at hchk; simp only [Bool.and_eq_true] at hchk
          have hsEq := allEqSort_mem hchk.1.2 _ hsMem
          simpa only [hcP, ↓reduceDIte, hpS ck.toNat hcP] using hsEq)
    exact ⟨fun ho => hpoolOp .intAdd .int ho (by decide) (Or.inl ⟨rfl, rfl⟩), fun ho => hpoolOp
      .realAdd .real ho (by decide) (Or.inr ⟨rfl, rfl⟩)⟩
public theorem rawDagCtx_bounds (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd) :
    (⟨p, c⟩ : DagView).nNodes < noneId.toNat ∧ pC.toNat + cert.length < 2 ^ 64 ∧ rawNodeBound true
    in0 cert = (⟨p, c⟩ : DagView).nNodes ∧ aNd.size = (⟨p, c⟩ : DagView).nNodes ∧ (∀ nid (_ : nid <
    aNd.size), (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧ aNd[nid].sort
    = (⟨p, c⟩ : DagView).nodeSortExt nid ∧ SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid)
    (rawNodeSpack in0 cert nid)) := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpH, hcH, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, haSz, _, hnp⟩
  have h1 := hctx.1.2.2; simp only [↓reduceIte] at h1
  refine ⟨by dsimp only [DagView.nNodes]; rw [hnP, hnC, hpH, hcH]; exact h1.2.2.2.2, h1.2.1,
    by unfold rawNodeBound; dsimp only [DagView.nNodes]
       simp only [↓reduceIte, ← hpH, ← hcH, hnP, hnC], haSz, hnp⟩
public theorem raw_opar_nat
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) :
    let raw := rawNodeRec in0 cert nid; raw.a0 = nr.a0.toBitVec ∧ raw.a1 = nr.a1.toBitVec ∧
    (raw.op_ar &&& 0xFFFF#32).toNat = nr.op.toNat ∧
    (raw.op_ar >>> 16).toNat = nr.ar.toUInt16.toNat := by
  have hb := nodeRec_bounds_of_rawDagCtx hctx hnid hnr
  refine ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, ?_, ?_⟩
  · rw [hb.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans nr.op.toNat_lt (by decide))
  · rw [hb.2.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans nr.ar.toUInt16.toNat_lt (by decide))

end DagHelpers
/-! ## 3. Linear Accumulator Algebra, Stack Helpers, & `cpc_lin_accum_expr_wp` -/

public theorem wp_pool_base {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) {aIn0 aCert : Arg Val i64} {aNid :
    Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs} {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hdag : RawDagFramed true aIn0.val in0 aCert.val cert) (hm : (bytes aIn0.val in0 ⋆ bytes
    aCert.val cert ⋆ R) m) (hk : wp Γ Q X (k (rawLocalPoolBase (decide ((probHdrAt
    in0).toWire.nNodes.toNat ≤ aNid.val.toNat)) aIn0.val aCert.val in0 cert, ())) m) : wp Γ Q X
    (Expr.call (as := [i64, i64, i32]) "cpc_node_pool_base" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; exact hPoolBase _ m _ X ⟨in0, cert, R, hdag, hm, hk⟩
private theorem wp_pool_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (hRd32
    : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode} {p0 pC : BitVec 64} {in0 cert : List
    UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {aSr : Array SmtSort} {aSy : Array (SymKind ×
    FunSig)} {aNd : Array ValidNodeInfo} {R : Mem 64 → Prop} {nid : Nat} {aBase aIdx : Arg Val i64}
    {k : Tup Val [i32] → Expr Val Cont rs} (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy
    aNd) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m) (hbase : aBase.val = rawLocalPoolBase (decide
    ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)) p0 pC in0 cert) (hidx : aIdx.val.toNat < ((⟨p, c⟩
    : DagView).poolForNode nid).size) (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid).getD
    aIdx.val.toNat 0).toBitVec, ())) m) : wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u32"
    (aBase, aIdx, ()) k) m := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _⟩
  apply wp_call_of_spec; dsimp only [vals]
  by_cases hlt : nid < p.nodes.size
  · have hge : ¬ (probHdrAt in0).toWire.nNodes.toNat ≤ nid := by
      rw [← hpHdr, ← hnP]; exact Nat.not_le.mpr hlt
    simp only [DagView.poolForNode, hlt, ↓reduceIte] at hidx hk
    rcases prob_pool_eq_u32AtBytes hctx.2.1 hidx with ⟨hmod, hbnd, hpEq⟩
    have h4 : 4 * (p.header.layout.poolOff / 4) = p.header.layout.poolOff :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    refine hRd32 _ m _ X ⟨p0, in0, p.header.layout.poolOff / 4, bytes pC cert ⋆ R,
      by rw [hbase]; unfold rawLocalPoolBase; rw [decide_eq_false hge, ← hpHdr, h4]; rfl,
      hctx.1.2.1, by rw [Nat.mul_add, h4]; exact hbnd, by fperm hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hpEq] at hk
  · have hge : (probHdrAt in0).toWire.nNodes.toNat ≤ nid := by
      rw [← hpHdr, ← hnP]; exact Nat.le_of_not_lt hlt
    simp only [DagView.poolForNode, hlt, ↓reduceIte] at hidx hk
    rcases cert_poolX_eq_u32AtBytes hctx.2.2.1 hidx with ⟨hmod, hbnd, hpEq⟩
    have h4 : 4 * (c.header.layout.poolXOff / 4) = c.header.layout.poolXOff :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    refine hRd32 _ m _ X ⟨pC, cert, c.header.layout.poolXOff / 4, bytes p0 in0 ⋆ R,
      by rw [hbase]; simp only [rawLocalPoolBase, hge, decide_true, ↓reduceIte, ← hcHdr, h4],
      (rawDagCtx_bounds hctx).2.1, by rw [Nat.mul_add, h4]; exact hbnd, by fperm hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hpEq] at hk
private theorem foldl_add_init {R α : Type} [RealField R] (f : α → R) :
    ∀ (xs : List α) (init d : R), xs.foldl (fun s x => s + f x) (init + d) = xs.foldl (fun s x => s
      + f x) init + d
  | [], _, _ => rfl
  | x :: xs, init, d => by
    simp only [List.foldl_cons]; rw [show init + d + f x = (init + f x) + d by
      rw [Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm d (f x), ←
        Lean.Grind.AddCommMonoid.add_assoc], foldl_add_init f xs (init + f x) d]
private theorem foldl_cgr {R : Type} [RealField R] {f g : Nat → R} :
    ∀ {n : Nat} (init : R), (∀ j < n, f j = g j) → (List.range n).foldl (fun s j => s + f j) init =
      (List.range n).foldl (fun s j => s + g j) init
  | 0, _, _ => rfl
  | m + 1, init, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, List.foldl_nil, foldl_cgr init (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h m (Nat.lt_succ_self m)]
private theorem laer_z {R : Type} [RealField R] (varVal : Nat → R) {acc : List Int} {d : Int} (h0 :
    0 < acc.length) : linAccEvalReal varVal (acc.set 0 (acc.getD 0 0 + d)) = linAccEvalReal varVal
    acc + RealField.ofInt d := by
  unfold linAccEvalReal; rw [List.length_set, cpc_list_getD_set_self _ _ 0 h0, RealField.ofInt_add]
  rw [foldl_cgr _ (fun k _ => by rw [cpc_list_getD_set_ne _ _ 0 (Nat.succ_ne_zero k).symm]),
    foldl_add_init]
private theorem foldl_add_at {R : Type} [RealField R] (g : Nat → R) :
    ∀ (n k0 : Nat) (init δ : R), k0 < n → (List.range n).foldl (fun s k => s + if k = k0 then g k +
      δ else g k) init = (List.range n).foldl (fun s k => s + g k) init + δ
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k0, init, δ, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hkm : k0 = m
    · subst hkm; rw [foldl_cgr (g := g) init (fun k hk' => by simp [Nat.ne_of_lt hk'])]
      simp only [↓reduceIte, Lean.Grind.AddCommMonoid.add_assoc]
    · rw [foldl_add_at g m k0 init δ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm)]
      simp only [Ne.symm hkm, ↓reduceIte]
      rw [Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm δ (g m), ←
        Lean.Grind.AddCommMonoid.add_assoc]
private theorem laer_v {R : Type} [RealField R] (varVal : Nat → R) {acc : List Int} {v : Nat} {d :
    Int} (hv1 : 1 ≤ v) (hvLt : v < acc.length) : linAccEvalReal varVal (acc.set v (acc.getD v 0 +
    d)) = linAccEvalReal varVal acc + RealField.ofInt d * varVal v := by
  unfold linAccEvalReal; rw [List.length_set, cpc_list_getD_set_ne _ _ 0 (Nat.ne_of_gt hv1)]
  let g : Nat → R := fun k => RealField.ofInt (acc.getD (k + 1) 0) * varVal (k + 1)
  rw [foldl_cgr (g := fun k => if k = v - 1 then g k + RealField.ofInt d * varVal v else g k)
    _ (fun m _ => by
      by_cases hmv : m = v - 1 <;> simp only [hmv, ↓reduceIte] <;> dsimp only [g]
      · rw [Nat.sub_add_cancel hv1, cpc_list_getD_set_self _ _ 0 hvLt, RealField.ofInt_add,
          Lean.Grind.Semiring.right_distrib]
      · rw [cpc_list_getD_set_ne _ _ 0 (fun heq => hmv (by rw [heq, Nat.add_sub_cancel]))]),
    foldl_add_at g (acc.length - 1) (v - 1) _ (RealField.ofInt d * varVal v)
      (Nat.sub_lt_sub_right hv1 hvLt)]
private theorem ofI_sum {R : Type} [RealField R] (g : Nat → Int) :
    ∀ n : Nat, RealField.ofInt (((List.range n).map g).sum) = (List.range n).foldl (fun s j => s +
      RealField.ofInt (g j)) (0 : R)
  | 0 => RealField.ofInt_zero
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
      List.foldl_cons, List.foldl_nil, RealField.ofInt_add, ofI_sum g n]
private theorem ofI_laei {R : Type} [RealField R] (varVal : Nat → Int) (acc : List Int) :
    RealField.ofInt (R := R) (linAccEvalInt varVal acc) = linAccEvalReal (fun v => RealField.ofInt
    (varVal v)) acc := by
  unfold linAccEvalInt linAccEvalReal
  rw [RealField.ofInt_add, Lean.Grind.AddCommMonoid.add_comm (RealField.ofInt (acc.getD 0 0)),
    ofI_sum, foldl_cgr
    (g := fun j => RealField.ofInt (acc.getD (j + 1) 0) * RealField.ofInt (varVal (j + 1))) _
    (fun _ _ => RealField.ofInt_mul _ _),
    ← foldl_add_init (fun j =>
      RealField.ofInt (acc.getD (j + 1) 0) * RealField.ofInt (varVal (j + 1))),
    Lean.Grind.AddCommMonoid.zero_add]
private theorem laei_z (varVal : Nat → Int) {acc : List Int} {d : Int}
    (h0 : 0 < acc.length) :
    linAccEvalInt varVal (acc.set 0 (acc.getD 0 0 + d)) = linAccEvalInt varVal acc + d :=
  (RealField.ofInt_inj (R := Rat)).mp (by rw [ofI_laei, laer_z _ h0, RealField.ofInt_add,
      ofI_laei])
private theorem laei_v (varVal : Nat → Int) {acc : List Int} {v : Nat} {d : Int}
    (hv1 : 1 ≤ v) (hvLt : v < acc.length) :
    linAccEvalInt varVal (acc.set v (acc.getD v 0 + d)) = linAccEvalInt varVal acc + d * varVal v
      :=
  (RealField.ofInt_inj (R := Rat)).mp (by rw [ofI_laei, laer_v _ hv1 hvLt, RealField.ofInt_add,
      RealField.ofInt_mul, ofI_laei])
@[expose] public def stkPairs (sW : List (BitVec 64)) (sp : Nat) : List (Nat × Int) :=
    (List.range sp).map fun i => ((sW.getD (2 * i) 0#64).toNat, (sW.getD (2 * i + 1) 0#64).toInt)
@[expose] public def stkEvalInt (ival : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (t, s) :: rest => s * ival t + stkEvalInt ival rest
@[expose] public def stkEvalReal {R : Type} [RealField R] (nval : Nat → R) : List (Nat × Int) → R
  | [] => 0
  | (t, s) :: rest => RealField.ofInt s * nval t + stkEvalReal nval rest
private theorem sei_app (ival : Nat → Int) (xs ys : List (Nat × Int)) : stkEvalInt ival (xs ++ ys)
    = stkEvalInt ival xs + stkEvalInt ival ys := by
  induction xs with
  | nil => simp [stkEvalInt]
  | cons p _ ih =>
    rcases p with ⟨t, s⟩; simp only [List.cons_append, stkEvalInt, ih, Int.add_assoc]
private theorem ser_app {R : Type} [RealField R] (nval : Nat → R) (xs ys : List (Nat × Int)) :
    stkEvalReal nval (xs ++ ys) = stkEvalReal nval xs + stkEvalReal nval ys := by
  induction xs with
  | nil => simp [stkEvalReal, Lean.Grind.AddCommMonoid.zero_add]
  | cons p _ ih =>
    rcases p with ⟨t, s⟩
    simp only [List.cons_append, stkEvalReal, ih, Lean.Grind.AddCommMonoid.add_assoc]
private theorem sp_succ (sW : List (BitVec 64)) (sp : Nat) : stkPairs sW (sp + 1) = stkPairs sW sp
    ++ [((sW.getD (2 * sp) 0#64).toNat, (sW.getD (2 * sp + 1) 0#64).toInt)] := by
  simp [stkPairs, List.range_succ]
private theorem sp_cgr {s1 s2 : List (BitVec 64)} {sp : Nat}
    (h : ∀ i < 2 * sp, s1.getD i 0#64 = s2.getD i 0#64) : stkPairs s1 sp = stkPairs s2 sp :=
  List.map_congr_left fun i hi => by
    have hlt := List.mem_range.mp hi; rw [h (2 * i) (two_mul_lt hlt), h _ (two_mul_add1_lt hlt)]
private theorem sp_p1 {sW : List (BitVec 64)} {sp sCp : Nat} {t0 s0 : BitVec 64} (hsp : sp < sCp)
    (hlen : sW.length = 2 * sCp) : stkPairs ((sW.set (2 * sp) t0).set (2 * sp + 1) s0) (sp + 1) =
    stkPairs sW sp ++ [(t0.toNat, s0.toInt)] := by
  rw [sp_succ]
  have hpre : stkPairs ((sW.set (2 * sp) t0).set (2 * sp + 1) s0) sp = stkPairs sW sp :=
    sp_cgr fun i hi => by
      rw [cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hi)),
        cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt hi)]
  rw [hpre, cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self _)),
    cpc_list_getD_set_self _ _ _ (hlen.symm ▸ two_mul_lt hsp),
    cpc_list_getD_set_self _ _ _ (by rw [List.length_set, hlen]; exact two_mul_add1_lt hsp)]
private theorem sp_p2 {sW : List (BitVec 64)} {sp sCp : Nat} {t0 s0 t1 s1 : BitVec 64} (hsp : sp +
    2 ≤ sCp) (hlen : sW.length = 2 * sCp) : stkPairs ((((sW.set (2 * sp) t0).set (2 * sp + 1)
    s0).set (2 * (sp + 1)) t1).set (2 * (sp + 1) + 1) s1) (sp + 2) = stkPairs sW sp ++ [(t0.toNat,
    s0.toInt), (t1.toNat, s1.toInt)] := by
  have h1 := sp_p1 (sW := (sW.set (2 * sp) t0).set (2 * sp + 1) s0) (sp := sp + 1) (sCp := sCp) (t0
    := t1) (s0 := s1) (Nat.lt_of_succ_le hsp) (by simp [hlen])
  have h0 := sp_p1 (sW := sW) (sp := sp) (sCp := sCp) (t0 := t0) (s0 := s0)
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hsp) hlen
  rw [show sp + 2 = (sp + 1) + 1 from rfl, h1, h0, List.append_assoc]; rfl
public theorem carve_stk {sB : BitVec 64} {rB : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : sB.toNat + rB < 2 ^ 64) (hm : (region sB rB ⋆ R) m) :
    let sCp := rB / 16; ∃ sW : List (BitVec 64), sW.length = 2 * sCp ∧
      (array (t := i64) sB sW ⋆
        region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ R) m := by
  have h8 : 8 * (2 * (rB / 16)) = 16 * (rB / 16) := (Nat.mul_assoc 8 2 _).symm
  have hle : 8 * (2 * (rB / 16)) ≤ rB := h8.symm ▸ Nat.mul_div_le rB 16
  obtain ⟨sW, hlen, hm1⟩ := region_carve_array64_frame (cnt := 2 * (rB / 16)) hle
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)) hm
  rw [h8, array64_eq_array] at hm1; exact ⟨sW, hlen, (by fperm hm1)⟩
public theorem uncarve_stk {sB : BitVec 64} {rB : Nat} {sW : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : sB.toNat + rB < 2 ^ 64) (hlen : sW.length = 2 * (rB / 16)) (hm : (array (t
    := i64) sB sW ⋆ region (sB + BitVec.ofNat 64 (16 * (rB / 16))) (rB - 16 * (rB / 16)) ⋆ R) m) :
    (region sB rB ⋆ R) m := by
  let cap16 := 16 * (rB / 16)
  have h8 : 8 * (2 * (rB / 16)) = cap16 := (Nat.mul_assoc 8 2 _).symm
  have hle : cap16 ≤ rB := Nat.mul_div_le rB 16
  have hrB64 : rB ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have hr2 : ((region sB cap16 ⋆
      region (sB + BitVec.ofNat 64 cap16) (rB - cap16)) ⋆ R) m := by
    have hreg : ∀ m', array (t := i64) sB sW m' → region sB cap16 m' := fun _ h => by
      rw [← array64_eq_array] at h
      have h1 := array64_to_region_len hlen (h8.symm ▸ Nat.le_trans hle hrB64) h
      rwa [h8] at h1
    sep_frame hm using [hreg]
  rwa [region_merge_of_sum rfl (Nat.add_sub_of_le hle) hrB64] at hr2
@[expose] public def dagNval {R : Type} [RealField R] (d : DagView)
    (ival : Nat → Int) (rval : Nat → R) (tid : Nat) : R :=
  if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
private theorem dagNval_int {R : Type} [RealField R] {d : DagView}
    {ival : Nat → Int} {rval : Nat → R} {tid : Nat} (h : d.nodeSortExt tid = .int) :
    dagNval d ival rval tid = RealField.ofInt (ival tid) := by simp [dagNval, h]
private theorem dagNval_real {R : Type} [RealField R] {d : DagView}
    {ival : Nat → Int} {rval : Nat → R} {tid : Nat} (h : d.nodeSortExt tid = .real) :
    dagNval d ival rval tid = rval tid := by simp [dagNval, h]
private theorem sei_rng (ival : Nat → Int) (f : Nat → Nat) (sc : Int) :
    ∀ n : Nat, stkEvalInt ival ((List.range n).map fun j => (f j, sc)) = sc * ((List.range n).map
      fun j => ival (f j)).sum
  | 0 => by simp [stkEvalInt]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, sei_app, List.sum_append, sei_rng ival f
      sc n]
    simp only [List.map_cons, List.map_nil, stkEvalInt, List.sum_cons, List.sum_nil, Int.add_zero]
    rw [Int.mul_add, Int.add_comm]
private theorem ser_rng {R : Type} [RealField R] (nval : Nat → R)
    (f : Nat → Nat) (sc : Int) :
    ∀ n : Nat, stkEvalReal nval ((List.range n).map fun j => (f j, sc)) = RealField.ofInt sc *
      (List.range n).foldl (fun s j => s + nval (f j)) (0 : R)
  | 0 => by simp [stkEvalReal, Lean.Grind.Semiring.mul_zero]
  | n + 1 => by
    rw [List.range_succ, List.map_append, ser_app, List.foldl_append, ser_rng nval f sc n]
    simp only [List.map_cons, List.map_nil, stkEvalReal, List.foldl_cons, List.foldl_nil,
      Lean.Grind.AddCommMonoid.add_zero, Lean.Grind.Semiring.left_distrib]
private theorem sei_pool {d : DagView} {ival : Nat → Int} (hih : IsIntHom d ival) {tid : Nat} {nr :
    NodeRec} (sc : Int) (htid : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har : nr.ar =
    .pooled) (hop : nr.op = NodeOp.intAdd.toUInt16) (ha1Ge : 2 ≤ nr.a1.toNat) (hpb : nr.a0.toNat +
    nr.a1.toNat ≤ (d.poolForNode tid).size) : stkEvalInt ival ((List.range nr.a1.toNat).map fun j
    => (((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat, sc)) = sc * ival tid := by
  rw [sei_rng, (hih.2 tid htid nr hnr).2.2.2.2.1 har hop ha1Ge]
  congr 1; congr 1; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hpb)]; rfl
private theorem ser_pool {R : Type} [RealField R] {d : DagView} {ival : Nat → Int} {rval : Nat → R}
    (hrh : IsRealHom d ival rval) {tid : Nat} {nr : NodeRec} (sc : Int) (htid : tid < d.nNodes)
    (hnr : d.nodeRec? tid = some nr) (har : nr.ar = .pooled) (ha1Ge : 2 ≤ nr.a1.toNat) (hpb :
    nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tid).size) (hcase : (d.nodeSortExt tid = .int ∧
    nr.op = NodeOp.intAdd.toUInt16 ∧ ∀ j < nr.a1.toNat, ∀ ck, (d.poolForNode tid)[nr.a0.toNat + j]?
    = some ck → d.nodeSortExt ck.toNat = .int) ∨ (d.nodeSortExt tid = .real ∧ nr.op =
    NodeOp.realAdd.toUInt16 ∧ ∀ j < nr.a1.toNat, ∀ ck, (d.poolForNode tid)[nr.a0.toNat + j]? = some
    ck → d.nodeSortExt ck.toNat = .real)) : stkEvalReal (dagNval d ival rval) ((List.range
    nr.a1.toNat).map fun j => (((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat, sc)) =
    RealField.ofInt sc * dagNval d ival rval tid := by
  rw [ser_rng]; congr 1
  rcases hcase with ⟨hsortI, hopI, hchI⟩ | ⟨hsortR, hopR, hchR⟩
  · have hival : ival tid = ((List.range nr.a1.toNat).map fun k => ival ((d.poolForNode tid).getD
      (nr.a0.toNat + k) 0).toNat).sum := by
      rw [(hrh.1.2 tid htid nr hnr).2.2.2.2.1 har hopI ha1Ge]; congr 1
      apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hpb)]; rfl
    rw [dagNval_int hsortI, hival, ofI_sum]; exact foldl_cgr _ fun m hm => by
      have hlt : nr.a0.toNat + m < (d.poolForNode tid).size :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm _) hpb
      have hget := Array.getElem?_eq_getElem (xs := d.poolForNode tid) hlt
      rw [Array.getD_eq_getD_getElem?, hget, Option.getD_some, dagNval_int (hchI m hm _ hget)]
  · rw [dagNval_real hsortR, (hrh.2.2 tid htid nr hnr).2.2.2.2.2.1 har hopR ha1Ge]
    have hc : ∀ (n : Nat) (init : R), n ≤ nr.a1.toNat →
        (List.range n).foldl (fun s j =>
          s + dagNval d ival rval ((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat) init =
        (List.range n).foldl (fun acc j =>
          match (d.poolForNode tid)[nr.a0.toNat + j]? with
          | some ck => acc + rval ck.toNat | none => acc) init := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro init hm
        have hmLt : m < nr.a1.toNat := Nat.lt_of_succ_le hm
        have hget := Array.getElem?_eq_getElem (xs := d.poolForNode tid) (i := nr.a0.toNat + m)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmLt _) hpb)
        rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
          List.foldl_nil, List.foldl_nil, ih init (Nat.le_of_succ_le hm),
          Array.getD_eq_getD_getElem?, hget, Option.getD_some, dagNval_real (hchR m hmLt _ hget)]
    exact hc _ _ (Nat.le_refl _)
public theorem wp_scale_const {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hScaleC : Γ.Has "cpc_lin_scale_const" cpcLinScaleConstSpec)
    {wfMode : WfMode} {p0 pC : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)}
    {aNd : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {aIn0 aCert : Arg Val i64} {aTid : Arg Val i32} {aSc aAs : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (haIn0 : aIn0.val = p0) (haCert : aCert.val = pC)
    (htid : aTid.val.toNat < (⟨p, c⟩ : DagView).nNodes) (has : aAs.val.toNat ≤ 1)
    (hk : ∀ r : Val i64,
      ((r &&& 1#64) = 1#64 →
        let d : DagView := ⟨p, c⟩; let pv : Int := ((r >>> 1).toNat : Int) - 0x10000000000000
        (-0x10000000000000 < pv) ∧ pv < 0x10000000000000 ∧ (r >>> 1).toNat < 0x20000000000000 ∧
        (if aAs.val = 0#64 then
          d.nodeSortExt aTid.val.toNat = .int ∧
            ∀ ival, IsIntHom d ival → aSc.val.toInt * ival aTid.val.toNat = pv
        else
          (d.nodeSortExt aTid.val.toNat = .int ∧
            ∀ ival, IsIntHom d ival → aSc.val.toInt * ival aTid.val.toNat = pv) ∨
          (d.nodeSortExt aTid.val.toNat = .real ∧
            ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
              IsRealHom d ival rval →
              RealField.ofInt aSc.val.toInt * rval aTid.val.toNat = RealField.ofInt pv))) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32, i64, i64]) "cpc_lin_scale_const"
      (aIn0, aCert, aTid, aSc, aAs, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  exact hScaleC _ m _ X ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htid, has, hm, hk⟩
public theorem wp_ld_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (base :
    BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val i64
    → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m) (ha : a.val =
    base + BitVec.ofNat 64 (8 * i)) (hk : wp Γ Q X (k (xs.getD i 0#64)) m) : wp Γ Q X (.load i64 a
    k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi)
    (by rw [ha]; exact loadVal_array (t := i64) (by decide) hi hm) ?_
  have hgd : xs.getD i 0#64 = xs[i]'hi := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rwa [← hgd]
public theorem wp_st_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (base :
    BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {v : Arg Val i64} {a : Arg Val
    i64} {cont : Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m) (ha
    : a.val = base + BitVec.ofNat 64 (8 * i)) (hcont : ∀ m', (array (t := i64) base (xs.set i
    v.val) ⋆ R) m' → wp Γ Q X cont m') : wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont
@[expose] public def LCons (d : DagView) (vmT : List UInt32)
    (rT : Nat) (scale : Int) (aS : Nat)
    (aW0 aW sW : List (BitVec 64)) (sp : Nat) : Prop :=
  if aS = 0 then ∀ ival, IsIntHom d ival → linAccEvalInt (fun v => ival (vmT.getD (v - 1) 0).toNat)
    (aW.map BitVec.toInt) + stkEvalInt ival (stkPairs sW sp) = linAccEvalInt (fun v => ival
    (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) + scale * ival rT
  else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
      let nval := dagNval d ival rval
      linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW.map BitVec.toInt) + stkEvalReal
        nval (stkPairs sW sp) = linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW0.map
        BitVec.toInt) + RealField.ofInt scale * nval rT
@[expose] public def LPop (d : DagView) (vmT : List UInt32)
    (rT : Nat) (scale : Int) (aS : Nat)
    (aW0 aW sW : List (BitVec 64)) (sp1 tid : Nat) (sc : Int) : Prop :=
  if aS = 0 then ∀ ival, IsIntHom d ival → linAccEvalInt (fun v => ival (vmT.getD (v - 1) 0).toNat)
    (aW.map BitVec.toInt) + stkEvalInt ival (stkPairs sW sp1) + sc * ival tid = linAccEvalInt (fun
    v => ival (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) + scale * ival rT
  else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
      let nval := dagNval d ival rval
      linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW.map BitVec.toInt) + stkEvalReal
        nval (stkPairs sW sp1) + RealField.ofInt sc * nval tid = linAccEvalReal (fun v => nval
        (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) + RealField.ofInt scale * nval rT
public abbrev LMem (p0 pC pW pS : BitVec 64)
    (in0 cert : List UInt8) (st : CpcState) (nVars rB : Nat)
    (aW sW : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  let sB := pS + BitVec.ofNat 64 (8 * nVars); let sCp := rB / 16
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆ array (t := i64) sB
    sW ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F
public abbrev LBnd (aW : List (BitVec 64)) (nVars : Nat) : Prop := ∀ v < nVars, -0x10000000000000
    < (aW.getD v 0#64).toInt ∧ (aW.getD v 0#64).toInt < 0x10000000000000
public abbrev LSort (d : DagView) (aS t : Nat) : Prop := t < d.nNodes ∧ (if aS = 0 then
    d.nodeSortExt t = .int else d.nodeSortExt t = .int ∨ d.nodeSortExt t = .real)
public abbrev LStk (d : DagView) (sW : List (BitVec 64)) (aS sp : Nat) : Prop :=
  ∀ i < sp, LSort d aS (sW.getD (2 * i) 0#64).toNat
@[expose] public def LFastF (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
    (aW : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  match fMode with
  | none => F
  | some (fscr, htCap, htWs) =>
    fun m => ∃ (nDirty ovf : Nat) (dirtyWs : List (BitVec 32)),
      nDirty ≤ 256 ∧ ovf ≤ 1 ∧ dirtyWs.length = 256 ∧
      LfkDirtyCovers aW dirtyWs nDirty ovf ∧
      (array (t := i64) fscr
        [BitVec.ofNat 64 nDirty, BitVec.ofNat 64 ovf,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirtyWs ⋆
       array (t := i32) (fscr + 1056#64) htWs ⋆ F) m

public theorem sep_lfast_elim {fscr : BitVec 64} {htCap : Nat} {htWs : List (BitVec 32)}
    {aW : List (BitVec 64)} {F R : Mem 64 → Prop} {m : Mem 64}
    (h : (LFastF (some (fscr, htCap, htWs)) aW F ⋆ R) m) :
    ∃ (nd ovf : Nat) (dirty : List (BitVec 32)),
      nd ≤ 256 ∧ ovf ≤ 1 ∧ dirty.length = 256 ∧ LfkDirtyCovers aW dirty nd ovf ∧
      (array (t := i64) fscr
        [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
       F ⋆ R) m := by
  rcases sep_iff.mp h with ⟨m1, m2, hu, hd, ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, hm1⟩, hm2⟩
  refine ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, ?_⟩
  have h1 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩; fperm h1

public theorem sep_lfast_intro {fscr : BitVec 64} {htCap nd ovf : Nat}
    {dirty htWs : List (BitVec 32)} {aW : List (BitVec 64)} {F R : Mem 64 → Prop} {m : Mem 64}
    (hnd : nd ≤ 256) (hovf : ovf ≤ 1) (hdL : dirty.length = 256)
    (hcov : LfkDirtyCovers aW dirty nd ovf)
    (h : (array (t := i64) fscr
        [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆ F ⋆ R) m) :
    (LFastF (some (fscr, htCap, htWs)) aW F ⋆ R) m := by
  sep_frame h
  exact fun _ hm1 => ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, by fperm hm1⟩

private theorem lfastF_set0 {fMode : Option (BitVec 64 × Nat × List (BitVec 32))}
    {aW : List (BitVec 64)} {nv : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : LFastF fMode aW F m) : LFastF fMode (aW.set 0 nv) F m := by
  cases fMode with
  | none => exact h
  | some p =>
    rcases p with ⟨fscr, htCap, htWs⟩
    rcases h with ⟨nd, ovf, dWs, hnd, hovf, hdL, hcov, hm⟩
    exact ⟨nd, ovf, dWs, hnd, hovf, hdL, lfkDirtyCovers_set0 hcov, hm⟩

@[expose] public def LState (d : DagView) (p0 pC pW pS : BitVec 64)
    (in0 cert : List UInt8) (st : CpcState) (vmT : List UInt32)
    (rT : Nat) (scale : Int) (nVars aS rB : Nat)
    (aW0 : List (BitVec 64)) (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
    (F : Mem 64 → Prop) (sp : Nat) (m : Mem 64) : Prop :=
  sp ≤ rB / 16 ∧ ∃ (aW sW : List (BitVec 64)), aW.length = nVars ∧ sW.length = 2 * (rB / 16) ∧
    LMem p0 pC pW pS in0 cert st nVars rB aW sW (LFastF fMode aW F) m ∧
    LBnd aW nVars ∧ LStk d sW aS sp ∧ LCons d vmT rT scale aS aW0 aW sW sp
public theorem wp_fwd_P1 {t : Ty} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (P : Val t → Mem 64 → Prop) {J : Cont [t]} (hJ : ∀ x m', P x m' → J (x, ()) m')
    {entry : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J' : Cont [t], (∀ x m', P x m' → J' (x, ()) m') → wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons (fun p => .jump J (Arg.var p.1, ())) .nil)
      entry) m :=
  wp_join_grp (fun x m' => P x.1 m') (fun ⟨x, ⟨⟩⟩ m' hp => hJ x m' hp)
    (fun J' hJ' => h J' fun x m' hp => hJ' (x, ()) m' hp)
private theorem stk_off_even {sp1 : Val i64} (h : 16 * sp1.toNat < 2 ^ 64) : (sp1 <<< (OfNat.ofNat
    1 : Val i64)) * (8 : Val i64) = BitVec.ofNat 64 (8 * (2 * sp1.toNat)) := by
  have h2 : 2 * sp1.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)) h
  rw [cpc_bv64_mul8_eq_ofNat (by rw [cpc_bv64_shl1_toNat h2, ← Nat.mul_assoc]; exact h),
    cpc_bv64_shl1_toNat h2]
private theorem stk_off_odd {sp1 : Val i64} (h : 16 * sp1.toNat + 8 < 2 ^ 64) : ((sp1 <<<
    (OfNat.ofNat 1 : Val i64)) + (1 : Val i64)) * (8 : Val i64) = BitVec.ofNat 64 (8 * (2 *
    sp1.toNat + 1)) := by
  have h2 : 2 * sp1.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)) (by decide : 1 ≤ 8)) h
  have h1 : ((sp1 <<< (OfNat.ofNat 1 : Val i64)) + (1 : Val i64)).toNat = 2 * sp1.toNat + 1 := by
    change ((sp1 <<< (OfNat.ofNat 1 : Val i64)) + 1#64).toNat = _
    rw [BitVec.toNat_add, cpc_bv64_shl1_toNat (Nat.lt_of_succ_lt h2),
      show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt h2]
  rw [cpc_bv64_mul8_eq_ofNat (by rw [h1, Nat.mul_add, ← Nat.mul_assoc]; exact h), h1]
public theorem stk_addr_even {rsP sB : BitVec 64} {idx : Val i64} (heq : rsP = sB) (h : 16 *
    idx.toNat < 2 ^ 64) : rsP + (idx <<< (OfNat.ofNat 1 : Val i64)) * (8 : Val i64) = sB +
    BitVec.ofNat 64 (8 * (2 * idx.toNat)) := by rw [heq]; exact congrArg (sB + ·) (stk_off_even h)
public theorem stk_addr_odd {rsP sB : BitVec 64} {idx : Val i64} (heq : rsP = sB) (h : 16 *
    idx.toNat + 8 < 2 ^ 64) : rsP + ((idx <<< (OfNat.ofNat 1 : Val i64)) + (1 : Val i64)) * (8 :
    Val i64) = sB + BitVec.ofNat 64 (8 * (2 * idx.toNat + 1)) := by
  rw [heq]; exact congrArg (sB + ·) (stk_off_odd h)
section LinAccStep
variable {d : DagView} {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState} {vmT :
  List UInt32} {rT : Nat} {scale : Int} {nVars aS rB sp1 tid : Nat} {aW0 aW sW : List (BitVec 64)}
  {fMode : Option (BitVec 64 × Nat × List (BitVec 32))} {F : Mem 64 → Prop} {m' : Mem 64}
private theorem lStk_push1 {t0 s0 : BitVec 64} (hsp1Lt : sp1 < rB / 16)
    (hsL : sW.length = 2 * (rB / 16)) (hstkK : LStk d sW aS sp1) (ht0K : LSort d aS t0.toNat) :
    LStk d ((sW.set (2 * sp1) t0).set (2 * sp1 + 1) s0) aS (sp1 + 1) := by
  intro i hi; by_cases hisp : i < sp1
  · rw [cpc_list_getD_set_ne _ _ _ (two_mul_ne_add1 i sp1).symm,
      cpc_list_getD_set_ne _ _ _ (two_mul_ne (Nat.ne_of_gt hisp))]
    exact hstkK i hisp
  · have hiEq : i = sp1 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hisp)
    subst hiEq; rw [cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self _)),
      cpc_list_getD_set_self _ _ _ (hsL.symm ▸ two_mul_lt hsp1Lt)]; exact ht0K
private theorem lstate_var {v : Nat} {sc nv : BitVec 64} (hsp1Le : sp1 ≤ rB / 16) (haL : aW.length
    = nVars) (hsL : sW.length = 2 * (rB / 16)) (hv1 : 1 ≤ v) (hvLt : v < nVars) (hvmAt : (vmT.getD
    (v - 1) 0).toNat = tid) (hnvEq : nv.toInt = (aW.getD v 0#64).toInt + sc.toInt) (hnvLo :
    -0x10000000000000 < nv.toInt) (hnvHi : nv.toInt < 0x10000000000000) (hm' : LMem p0 pC pW pS in0
    cert st nVars rB (aW.set v nv) sW (LFastF fMode (aW.set v nv) F) m') (haccB : LBnd aW nVars)
    (hstkK : LStk d sW aS sp1)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) : LState d p0 pC pW pS in0 cert st
    vmT rT scale nVars aS rB aW0 fMode F sp1 m' := by
  refine ⟨hsp1Le, aW.set v nv, sW, by rw [List.length_set, haL], hsL, hm', ?_, hstkK, ?_⟩
  · intro j hj; by_cases hjv : j = v
    · subst hjv; rw [cpc_list_getD_set_self _ _ _ (haL.symm ▸ hvLt)]; exact ⟨hnvLo, hnvHi⟩
    · rw [cpc_list_getD_set_ne _ _ _ (Ne.symm hjv)]; exact haccB j hj
  · have hms : (aW.set v nv).map BitVec.toInt = (aW.map BitVec.toInt).set v ((aW.map
      BitVec.toInt).getD v 0 + sc.toInt) := by
      rw [cpc_list_map_set, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl, cpc_list_getD_map,
        hnvEq]
    unfold LCons; unfold LPop at hpop
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop ⊢
    · intro ival hih
      rw [hms, laei_v _ hv1 (by rw [List.length_map, haL]; exact hvLt), hvmAt, Int.add_right_comm]
      exact hpop ival hih
    · intro R _ ival rval hrh
      rw [hms, laer_v _ hv1 (by rw [List.length_map, haL]; exact hvLt), hvmAt,
        Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm (RealField.ofInt
        sc.toInt * _), ← Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
private theorem lstate_zero {sc pv : Int} {nv : BitVec 64} (hnvPos : 0 < nVars) (hsp1Le : sp1 ≤ rB
    / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hnvEq : nv.toInt = (aW.getD
    0 0#64).toInt + pv) (hnvLo : -0x10000000000000 < nv.toInt) (hnvHi : nv.toInt <
    0x10000000000000) (hm' : LMem p0 pC pW pS in0 cert st nVars rB (aW.set 0 nv) sW
    (LFastF fMode aW F) m') (haccB : LBnd aW nVars) (hstkK : LStk d sW aS sp1)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc)
    (hpv : if aS = 0 then ∀ ival, IsIntHom d ival → sc * ival tid = pv else ∀ (R : Type) [RealField
    R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval → RealField.ofInt sc * dagNval d
    ival rval tid = RealField.ofInt pv) : LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB
    aW0 fMode F sp1 m' := by
  have hm'' : LMem p0 pC pW pS in0 cert st nVars rB (aW.set 0 nv) sW
      (LFastF fMode (aW.set 0 nv) F) m' := by
    have hf0 : ∀ m'', LFastF fMode aW F m'' → LFastF fMode (aW.set 0 nv) F m'' :=
      fun _ hf => lfastF_set0 (nv := nv) hf
    sep_frame hm' using [hf0]
  refine ⟨hsp1Le, aW.set 0 nv, sW, by rw [List.length_set, haL], hsL, hm'', ?_, hstkK, ?_⟩
  · intro j hj; by_cases hj0 : j = 0
    · subst hj0; rw [cpc_list_getD_set_self _ _ _ (haL.symm ▸ hnvPos)]; exact ⟨hnvLo, hnvHi⟩
    · rw [cpc_list_getD_set_ne _ _ _ (Ne.symm hj0)]; exact haccB j hj
  · have hms : (aW.set 0 nv).map BitVec.toInt = (aW.map BitVec.toInt).set 0 ((aW.map
      BitVec.toInt).getD 0 0 + pv) := by
      rw [cpc_list_map_set, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl, cpc_list_getD_map,
        hnvEq]
    unfold LCons; unfold LPop at hpop
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop hpv ⊢
    · intro ival hih
      rw [hms, laei_z _ (by rw [List.length_map, haL]; exact hnvPos), ← hpv ival hih,
        Int.add_right_comm]; exact hpop ival hih
    · intro R _ ival rval hrh
      rw [hms, laer_z _ (by rw [List.length_map, haL]; exact hnvPos), ← hpv R ival rval hrh,
        Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm
        (RealField.ofInt sc * _), ← Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
private theorem lstate_push1 {sc : Int} {t0 s0 : BitVec 64} (hsp1Lt : sp1 < rB / 16) (haL :
    aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm' : LMem p0 pC pW pS in0 cert st nVars
    rB aW ((sW.set (2 * sp1) t0).set (2 * sp1 + 1) s0) (LFastF fMode aW F) m')
    (haccB : LBnd aW nVars) (hstkK : LStk d sW aS sp1) (ht0K : LSort d aS t0.toNat)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc)
    (hrel : if aS = 0 then ∀ ival, IsIntHom d ival → s0.toInt * ival t0.toNat = sc * ival tid else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
    RealField.ofInt s0.toInt * dagNval d ival rval t0.toNat = RealField.ofInt sc * dagNval d ival
    rval tid) :
    LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F (sp1 + 1) m' := by
  refine ⟨hsp1Lt, aW, _, haL, by rw [List.length_set, List.length_set, hsL], hm', haccB,
    lStk_push1 hsp1Lt hsL hstkK ht0K, ?_⟩
  unfold LCons; unfold LPop at hpop; rw [sp_p1 hsp1Lt hsL]
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop hrel ⊢
  · intro ival hih; rw [sei_app]; simp only [stkEvalInt, Int.add_zero]
    rw [hrel ival hih, ← Int.add_assoc]; exact hpop ival hih
  · intro R _ ival rval hrh; rw [ser_app]
    simp only [stkEvalReal, Lean.Grind.AddCommMonoid.add_zero]
    rw [hrel R ival rval hrh, ← Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
private theorem lstate_push2 {sc : Int} {t0 s0 t1 s1 : BitVec 64} (hsp2Le : sp1 + 2 ≤ rB / 16) (haL
    : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm' : LMem p0 pC pW pS in0 cert st
    nVars rB aW ((((sW.set (2 * sp1) t0).set (2 * sp1 + 1) s0).set (2 * (sp1 + 1)) t1).set (2 *
    (sp1 + 1) + 1) s1) (LFastF fMode aW F) m') (haccB : LBnd aW nVars)
    (hstkK : LStk d sW aS sp1) (ht0K : LSort d aS t0.toNat) (ht1K : LSort d aS t1.toNat)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc)
    (hrel : if aS = 0 then ∀ ival, IsIntHom d ival → s0.toInt * ival t0.toNat + s1.toInt * ival
    t1.toNat = sc * ival tid else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
    IsRealHom d ival rval → RealField.ofInt s0.toInt * dagNval d ival rval t0.toNat +
    RealField.ofInt s1.toInt * dagNval d ival rval t1.toNat = RealField.ofInt sc * dagNval d ival
    rval tid) :
    LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F (sp1 + 2) m' := by
  have hsp1Lt : sp1 < rB / 16 :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hsp2Le
  have h1 := lStk_push1 (s0 := s0) hsp1Lt hsL hstkK ht0K
  have h2 := lStk_push1 (s0 := s1) (Nat.lt_of_succ_le hsp2Le)
    (by rw [List.length_set, List.length_set, hsL]) h1 ht1K
  refine ⟨hsp2Le, aW, _, haL, by simp only [List.length_set]; exact hsL, hm', haccB, h2, ?_⟩
  unfold LCons; unfold LPop at hpop; rw [sp_p2 hsp2Le hsL]
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop hrel ⊢
  · intro ival hih; rw [sei_app]; simp only [stkEvalInt, Int.add_zero]
    rw [hrel ival hih, ← Int.add_assoc]; exact hpop ival hih
  · intro R _ ival rval hrh; rw [ser_app]
    simp only [stkEvalReal, Lean.Grind.AddCommMonoid.add_zero]
    rw [hrel R ival rval hrh, ← Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
private theorem lstate_pool {nr : NodeRec} {sc : Int} {stkC : List (BitVec 64)} (htL : tid <
    d.nNodes) (hnr : d.nodeRec? tid = some nr) (harP : nr.ar = .pooled) (ha1Ge : 2 ≤ nr.a1.toNat)
    (hpb : nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tid).size) (hspP : sp1 + nr.a1.toNat ≤ rB /
    16) (haL : aW.length = nVars) (hsCL : stkC.length = 2 * (rB / 16)) (hm' : LMem p0 pC pW pS in0
    cert st nVars rB aW stkC (LFastF fMode aW F) m') (haccB : LBnd aW nVars)
    (hstkCK : LStk d stkC aS (sp1 + nr.a1.toNat))
    (hstkCPairs : stkPairs stkC (sp1 + nr.a1.toNat) = stkPairs sW sp1 ++ ((List.range
    nr.a1.toNat).map fun j => (((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat, sc))) (hpop :
    LPop d vmT rT scale aS aW0 aW sW sp1 tid sc) (hcase0 : aS = 0 → nr.op = NodeOp.intAdd.toUInt16)
    (hcase1 : aS ≠ 0 → (d.nodeSortExt tid = .int ∧ nr.op = NodeOp.intAdd.toUInt16 ∧ ∀ j <
    nr.a1.toNat, ∀ ck, (d.poolForNode tid)[nr.a0.toNat + j]? = some ck → d.nodeSortExt ck.toNat =
    .int) ∨ (d.nodeSortExt tid = .real ∧ nr.op = NodeOp.realAdd.toUInt16 ∧ ∀ j < nr.a1.toNat, ∀ ck,
    (d.poolForNode tid)[nr.a0.toNat + j]? = some ck → d.nodeSortExt ck.toNat = .real)) : LState d
    p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F (sp1 + nr.a1.toNat) m' := by
  refine ⟨hspP, aW, stkC, haL, hsCL, hm', haccB, hstkCK, ?_⟩
  unfold LCons; unfold LPop at hpop; rw [hstkCPairs]
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop ⊢
  · intro ival hih
    rw [sei_app, sei_pool hih sc htL hnr harP (hcase0 has0) ha1Ge hpb, ← Int.add_assoc]; exact hpop
      ival hih
  · intro R _ ival rval hrh; rw [ser_app, ser_pool hrh sc htL hnr harP ha1Ge hpb (hcase1 has0), ←
      Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
public theorem rot_views
    (h : LMem p0 pC pW pS in0 cert st nVars rB aW sW F m') :
    let sB := pS + BitVec.ofNat 64 (8 * nVars); let sCp := rB / 16
    (array (t := i64) sB sW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t :=
      i64) pS aW ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F)) m' ∧
    (array (t := i64) pS aW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t :=
      i64) sB sW ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F)) m' ∧
    (bytes pC cert ⋆ (bytes p0 in0 ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆ array (t :=
      i64) sB sW ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F)) m' ∧
    (bytes p0 in0 ⋆ bytes pC cert ⋆
      (bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆
        array (t := i64) sB sW ⋆
        region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F)) m' := by
  unfold LMem at h
  exact ⟨(by fperm h), (by fperm h),
    (by fperm h), (by fperm h)⟩
public theorem lstate_init {rootBv : BitVec 32} {scBv : BitVec 64} (hcap4 : 4 ≤ rB / 16) (haL :
    aW0.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm2 : (bytes pW st.toBytes ⋆ (bytes p0
    in0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW0 ⋆ array (t := i64) (pS + BitVec.ofNat 64 (8 *
    nVars)) ((sW.set 0 (BitVec.setWidth 64 rootBv)).set 1 scBv) ⋆ region (pS + BitVec.ofNat 64 (8 *
    nVars) + BitVec.ofNat 64 (16 * (rB / 16))) (rB - 16 * (rB / 16)) ⋆
    LFastF fMode aW0 F)) m') (haccB : ∀ w ∈ aW0,
    -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) (hrootK : LSort d aS rootBv.toNat) :
    LState d p0 pC pW pS in0 cert st vmT rootBv.toNat scBv.toInt nVars aS rB aW0 fMode F 1 m' := by
  have hrt : (BitVec.setWidth 64 rootBv).toNat = rootBv.toNat := zext32_toNat rootBv
  have hcap0 : 0 < rB / 16 := Nat.lt_of_lt_of_le (by decide) hcap4
  have hsp0 : stkPairs ((sW.set 0 (BitVec.setWidth 64 rootBv)).set 1 scBv) 1 =
      [(rootBv.toNat, scBv.toInt)] := by
    simpa [stkPairs, hrt] using sp_p1 (sW := sW) (sp := 0) (sCp := rB / 16)
      (t0 := BitVec.setWidth 64 rootBv) (s0 := scBv) hcap0 hsL
  refine ⟨hcap0, aW0, (sW.set 0 (BitVec.setWidth 64 rootBv)).set 1 scBv, haL, by simp [hsL],
    by fperm hm2, fun v hv => haccB _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (haL.symm ▸ hv)]
      exact List.getElem_mem _),
    lStk_push1 hcap0 hsL (fun _ hi => absurd hi (Nat.not_lt_zero _)) (hrt ▸ hrootK), ?_⟩
  unfold LCons; rw [hsp0]
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
  · intro _ _; simp [stkEvalInt]
  · intro _ _ _ _ _; simp [stkEvalReal, Lean.Grind.AddCommMonoid.add_zero]
public theorem lpop_of_cons {sp : Nat} (hspEq : sp = sp1 + 1) (htid32 : tid = (sW.getD (2 * sp1)
    0#64).toNat) (hcons : LCons d vmT rT scale aS aW0 aW sW sp) : LPop d vmT rT scale aS aW0 aW sW
    sp1 tid (sW.getD (2 * sp1 + 1) 0#64).toInt := by
  unfold LPop; unfold LCons at hcons; rw [hspEq, sp_succ] at hcons
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hcons ⊢
  · intro ival hih; have hc := hcons ival hih; rw [sei_app] at hc
    simp only [stkEvalInt, Int.add_zero] at hc; rw [← Int.add_assoc] at hc; rwa [htid32]
  · intro R _ ival rval hrh; have hc := hcons R ival rval hrh; rw [ser_app] at hc
    simp only [stkEvalReal, Lean.Grind.AddCommMonoid.add_zero] at hc
    rw [← Lean.Grind.AddCommMonoid.add_assoc] at hc; rwa [htid32]
public theorem lstate_exit {Q : Post [i64]} {sp : Val i64}
    (hfit : (pS + BitVec.ofNat 64 (8 * nVars)).toNat + rB < 2 ^ 64)
    (hS : LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F sp.toNat m')
    (hQ : ∀ (r : BitVec 64) (aW' : List (BitVec 64)) (m1 : Mem 64),
      (r = 0#64 ∨ r = 1#64) → aW'.length = nVars →
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW' ⋆ region (pS +
        BitVec.ofNat 64 (8 * nVars)) rB ⋆ LFastF fMode aW' F) m1 →
      (r = 1#64 →
        (∀ w ∈ aW', -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
        (if aS = 0 then ∀ ival, IsIntHom d ival → linAccEvalInt (fun v => ival (vmT.getD (v - 1)
          0).toNat) (aW'.map BitVec.toInt) = linAccEvalInt (fun v => ival (vmT.getD (v - 1)
          0).toNat) (aW0.map BitVec.toInt) + scale * ival rT
        else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
          let nval (t : Nat) : R := if d.nodeSortExt t == .int then RealField.ofInt (ival t) else
            rval t
          linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW'.map BitVec.toInt) =
            linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) +
            RealField.ofInt scale * nval rT)) →
      Q (r, ()) m1) :
    Q (if sp = 0#64 then 1#64 else 0#64, ()) m' := by
  rcases hS with ⟨_, accS, stkS, haL, hsL, hmL, haccB, _, hcons⟩
  unfold LMem at hmL
  have hr := uncarve_stk
    (R := bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS accS ⋆
      LFastF fMode accS F)
    (m := m') hfit hsL (by fperm hmL)
  by_cases hsp0 : sp = 0#64 <;> simp only [hsp0, ↓reduceIte]
  · refine hQ 1#64 accS m' (Or.inr rfl) haL (by fperm hr) fun _ => ⟨?_, ?_⟩
    · intro w hw; rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
      have hgd : accS.getD i 0#64 = accS[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [← hgd]; exact haccB i (haL ▸ hi)
    · unfold LCons at hcons; rw [hsp0, show (0#64 : BitVec 64).toNat = 0 from rfl] at hcons
      by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hcons ⊢
      · intro ival hih; have hc := hcons ival hih
        simp only [stkPairs, List.range_zero, List.map_nil, stkEvalInt, Int.add_zero] at hc
        exact hc
      · intro R _ ival rval hrh; have hc := hcons R ival rval hrh
        simp only [stkPairs, List.range_zero, List.map_nil, stkEvalReal,
          Lean.Grind.AddCommMonoid.add_zero] at hc; exact hc
  · exact hQ 0#64 accS m' (Or.inl rfl) haL (by fperm hr)
      (fun h => absurd h (by decide))

end LinAccStep
public theorem arity_of_op_ar {raw : CpcNodeRec} {nr : NodeRec} {k : Nat} (hf : (raw.op_ar >>>
    16).toNat = nr.ar.toUInt16.toNat) (hb : ((raw.op_ar >>> (OfNat.ofNat 16 : Val i32)) ==
    BitVec.ofNat 32 k) = true) (hk : k < 2 ^ 32) : (k = 1 → nr.ar = .inline1) ∧ (k = 2 → nr.ar =
    .inline2) ∧ (k = 3 → nr.ar = .pooled) := by
  have h1 := congrArg BitVec.toNat (of_decide_eq_true hb); change (raw.op_ar >>> 16).toNat =
    (BitVec.ofNat 32 k).toNat at h1; rw [hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h1
  have ha := arityCode_of_toUInt16_toNat h1; exact ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
public theorem l_cap {pW wlen pS nvS : Val i64} {rB : Nat}
    (hnvLe : (nvS &&& 0xFFFFFFFF#64).toNat ≤ 0x04000001)
    (hwFit : pW.toNat + wlen.toNat < 2 ^ 64)
    (hscrEnd : pS.toNat + 8 * (nvS &&& 0xFFFFFFFF#64).toNat + rB = pW.toNat + wlen.toNat) :
    let nVars := (nvS &&& 0xFFFFFFFF#64).toNat; let sB := pS + BitVec.ofNat 64 (8 * nVars)
    let rsP : Val i64 := pS + ((nvS &&& 4294967295) <<< OfNat.ofNat 3)
    rsP = sB ∧ sB.toNat + rB < 2 ^ 64 ∧
    (((pW + wlen) - rsP) >>> OfNat.ofNat 4).toNat = rB / 16 := by
  have _ := hnvLe; dsimp only
  have hshBv : ((nvS &&& 0xFFFFFFFF#64) <<< 3#64) =
      BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.shiftLeft_eq', show (3#64).toNat = 3 from rfl, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]
  have heq : (pS + ((nvS &&& 4294967295) <<< OfNat.ofNat 3) : Val i64) =
      pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat) :=
    congrArg (pS + ·) hshBv
  have hps8 : pS.toNat + 8 * (nvS &&& 0xFFFFFFFF#64).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ rB) (hscrEnd ▸ hwFit)
  have hsB : (pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat)).toNat = pS.toNat + 8 * (nvS
    &&& 0xFFFFFFFF#64).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hps8), Nat.mod_eq_of_lt hps8]
  have hwE : (pW + wlen).toNat = pW.toNat + wlen.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwFit]
  have hsub : ((pW + wlen) - (pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat))).toNat = rB
    := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [hsB, hwE, ← hscrEnd]; exact Nat.le_add_right _ _)),
      hwE, hsB, ← hscrEnd, Nat.add_sub_cancel_left]
  refine ⟨heq, by rw [hsB, hscrEnd]; exact hwFit, ?_⟩
  rw [heq]; change (((pW + wlen) - _) >>> 4#64).toNat = rB / 16
  rw [BitVec.ushiftRight_eq', show (4#64).toNat = 4 from rfl, BitVec.toNat_ushiftRight, hsub,
    Nat.shiftRight_eq_div_pow]
private theorem vmap_at {cert : List UInt8} {off nVars v : Nat} {tid : BitVec 32} (hv1 : 1 ≤ v)
    (hvLt : v < nVars) (hvtEq : (auxRd32 cert (off + 4 * (1 + v))).toNat = tid.toNat) :
    ((auxVmapTids (cert.drop off) 1 (nVars - 1)).getD (v - 1) 0).toNat = tid.toNat := by
  unfold auxVmapTids; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.sub_lt_sub_right hv1 hvLt), Option.map_some, Option.getD_some,
    auxRd32_drop, show 4 * (1 + 1 + (v - 1)) = 4 * (1 + v) from congrArg (4 * ·)
      (by rw [Nat.add_assoc, Nat.add_comm 1 (v - 1), Nat.sub_add_cancel hv1]),
    UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _), hvtEq]
private theorem lc_hom {d : DagView} {aS tid : Nat} {sc pv : Int} {asBv : Val i64} (hasEq :
    asBv.toNat = aS) (hpvVal : if asBv = 0#64 then d.nodeSortExt tid = .int ∧ ∀ ival, IsIntHom d
    ival → sc * ival tid = pv else (d.nodeSortExt tid = .int ∧ ∀ ival, IsIntHom d ival → sc * ival
    tid = pv) ∨ (d.nodeSortExt tid = .real ∧ ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval :
    Nat → R), IsRealHom d ival rval → RealField.ofInt sc * rval tid = RealField.ofInt pv)) : if aS
    = 0 then ∀ ival, IsIntHom d ival → sc * ival tid = pv else ∀ (R : Type) [RealField R] (ival :
    Nat → Int) (rval : Nat → R), IsRealHom d ival rval → RealField.ofInt sc * dagNval d ival rval
    tid = RealField.ofInt pv := by
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
  · have hb0 : asBv = 0#64 := BitVec.eq_of_toNat_eq (by rw [hasEq, has0]; rfl)
    simp only [hb0, ↓reduceIte] at hpvVal; exact hpvVal.2
  · have hbNe : asBv ≠ 0#64 := fun h => has0 (by rw [← hasEq, h]; rfl)
    simp only [hbNe, ↓reduceIte] at hpvVal; intro R _ ival rval hrh
    rcases hpvVal with ⟨hsI, hvI⟩ | ⟨hsR, hvR⟩
    · rw [dagNval_int hsI, ← RealField.ofInt_mul, hvI ival hrh.1]
    · rw [dagNval_real hsR, hvR R ival rval hrh]
private theorem lm_rel {d : DagView} {nr : NodeRec} {aS tid other : Nat} {sc pv : Int} {nsc :
    BitVec 64} (htL : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hnsc : nsc.toInt = pv) (hswap : (other = nr.a1.toNat ∧ (if aS = 0 then ∀ ival, IsIntHom d ival
    → sc * ival nr.a0.toNat = pv else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat →
    R), IsRealHom d ival rval → RealField.ofInt sc * dagNval d ival rval nr.a0.toNat =
    RealField.ofInt pv)) ∨ (other = nr.a0.toNat ∧ (if aS = 0 then ∀ ival, IsIntHom d ival → sc *
    ival nr.a1.toNat = pv else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
    IsRealHom d ival rval → RealField.ofInt sc * dagNval d ival rval nr.a1.toNat = RealField.ofInt
    pv))) (hop0 : aS = 0 → nr.op = NodeOp.intMul.toUInt16) (hop1 : aS ≠ 0 → (d.nodeSortExt tid =
    .int ∧ nr.op = NodeOp.intMul.toUInt16 ∧ d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt
    nr.a1.toNat = .int) ∨ (d.nodeSortExt tid = .real ∧ nr.op = NodeOp.realMul.toUInt16 ∧
    d.nodeSortExt nr.a0.toNat = .real ∧ d.nodeSortExt nr.a1.toNat = .real)) : if aS = 0 then ∀
    ival, IsIntHom d ival → nsc.toInt * ival other = sc * ival tid else ∀ (R : Type) [RealField R]
    (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval → RealField.ofInt nsc.toInt *
    dagNval d ival rval other = RealField.ofInt sc * dagNval d ival rval tid := by
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
  · intro ival hih; rw [hnsc, (hih.2 tid htL nr hnr).2.2.2.1 har2 (hop0 has0)]
    rcases hswap with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
    · simp only [has0, ↓reduceIte] at hc0; rw [← hc0 ival hih, Int.mul_assoc]
    · simp only [has0, ↓reduceIte] at hc1
      rw [← hc1 ival hih, Int.mul_comm (ival nr.a0.toNat), Int.mul_assoc]
  · intro R _ ival rval hrh; rw [hnsc]
    have hmulN : dagNval d ival rval tid = dagNval d ival rval nr.a0.toNat * dagNval d ival rval
      nr.a1.toNat := by
      rcases hop1 has0 with ⟨htI, hoI, h0I, h1I⟩ | ⟨htR, hoR, h0R, h1R⟩
      · rw [dagNval_int htI, dagNval_int h0I, dagNval_int h1I, (hrh.1.2 tid htL nr hnr).2.2.2.1
          har2 hoI, RealField.ofInt_mul]
      · rw [dagNval_real htR, dagNval_real h0R, dagNval_real h1R, (hrh.2.2 tid htL nr
          hnr).2.2.2.2.1 har2 hoR]
    rw [hmulN]
    rcases hswap with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
    · simp only [has0, ↓reduceIte] at hc0; rw [← hc0 R ival rval hrh, Lean.Grind.Semiring.mul_assoc]
    · simp only [has0, ↓reduceIte] at hc1
      rw [← hc1 R ival rval hrh, Lean.Grind.CommSemiring.mul_comm (dagNval d ival rval nr.a0.toNat),
        Lean.Grind.Semiring.mul_assoc]
private theorem wp_ld_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i)) (hk : wp Γ Q X (k (xs.getD i 0#32)) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hgd : xs.getD i 0#32 = xs[i]'hi := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact wp_load_array32 hm ha hi (hgd ▸ hk)
private theorem wp_st_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop} {v : Arg Val i32}
    {a : Arg Val i64} {cont : Expr Val Cont rs} (hi : i < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (4 * i))
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := wp_store_array32 hm ha hi hcont
private theorem mul4_ofNat {x : Val i64} (hx : 4 * x.toNat < 2 ^ 64) : x * (4 : Val i64) =
    BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq; change (x * 4#64).toNat = _
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, BitVec.toNat_ofNat, Nat.mul_comm,
    Nat.mod_eq_of_lt hx]
private theorem bv64_and_le_right (a b : BitVec 64) : (a &&& b).toNat ≤ b.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

private theorem vmap_off_bnd {pC : BitVec 64} {auxOff nVars len v : Nat}
    (hcertFit : pC.toNat + len < 2 ^ 64) (hvmBnd : auxOff + 4 * (1 + nVars) ≤ len)
    (hvLt : v < nVars) :
    4 * (1 + v) < 2 ^ 64 ∧ auxOff + 4 * (1 + v) + 4 ≤ len := by
  have h1 : 4 * (1 + v) + 4 ≤ 4 * (1 + nVars) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 (Nat.add_le_add_left hvLt 1)
  have h2 : auxOff + 4 * (1 + v) + 4 ≤ len :=
    Nat.add_assoc auxOff (4 * (1 + v)) 4 ▸ Nat.le_trans (Nat.add_le_add_left h1 auxOff) hvmBnd
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4)
    (Nat.le_trans (Nat.le_add_left _ auxOff) (Nat.le_trans h2 (Nat.le_add_left _ pC.toNat))))
    hcertFit, h2⟩

public theorem wp_vloop_slow {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {d : DagView} {p0 pC pW pS vmP nvMask sc : Val i64} {tid : Val i32}
    {in0 cert : List UInt8} {st : CpcState} {vmT : List UInt32} {rT : Nat} {scale : Int}
    {nVars aS rB auxVmapOff sp1 : Nat} {aW0 aW sW : List (BitVec 64)} {F : Mem 64 → Prop}
    {h1 h2 h3 : _} {Jm : Cont [i32]}
    (hnvPos : 0 < nVars) (hnvMask : nvMask.toNat = nVars) (haL : aW.length = nVars)
    (hsL : sW.length = 2 * (rB / 16)) (hsp1Le : sp1 ≤ rB / 16)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64) (hvmPtr : vmP = pC + BitVec.ofNat 64 auxVmapOff)
    (hvmBnd : auxVmapOff + 4 * (1 + nVars) ≤ cert.length)
    (hvmapDef : vmT = auxVmapTids (cert.drop auxVmapOff) 1 (nVars - 1))
    (hscrFit : pS.toNat + 8 * nVars < 2 ^ 64)
    (hscLo : -0x10000000000000 < sc.toInt) (hscHi : sc.toInt < 0x10000000000000)
    (hmL : LMem p0 pC pW pS in0 cert st nVars rB aW sW (LFastF none aW F) ml)
    (haccB : LBnd aW nVars) (hstkK1 : LStk d sW aS sp1)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid.toNat sc.toInt) (hret0 : Q (0#64, ()) ml)
    (hJm : ∀ (mv : Val i32) (mlV : Mem 64),
      ((mv = 0#32 ∧ ml = mlV) ∨
       (mv = 1#32 ∧ LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 none F sp1 mlV)) →
      Jm (mv, ()) mlV) :
    wp Γ Q X (.group (sig := [[i32, i64]]) (fun Jv => .cons (fun p => .let_ (Op.mk (.cmp .ult i64
    .bool h1) (Arg.var p.2.1, Arg.var nvMask, ())) fun cLt => .jnz (Arg.var cLt.1) (.group (sig :=
    [[i32, i64]]) (fun _ => .cons (fun q => .jump Jv.1 (Arg.var q.1, Arg.var q.2.1, ())) .nil) fun
    Jv1 => .let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var p.2.1, ())) fun vp1 => .let_ (Op.mk (.shl
    i64) (Arg.var vp1.1, Arg.imm 2, ())) fun voff => .call (as := [i64, i64]) (bs := [i64])
    "cpc_aux_rd32" (Arg.var vmP, Arg.var voff.1, ()) fun vt => .let_ (Op.mk (.zext 32 64) (Arg.var
    tid, ())) fun tidZ => .let_ (Op.mk (.cmp .eq i64 .bool h2) (Arg.var vt.1, Arg.var tidZ.1, ()))
    fun ceq => .jnz (Arg.var ceq.1) (.let_ (Op.mk (.mul i64) (Arg.var p.2.1, Arg.imm 8, ())) fun
    ao0 => .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var ao0.1, ())) fun ap0 => .load i64 (Arg.var
    ap0.1) fun av => .let_ (Op.mk (.add i64) (Arg.var av, Arg.var sc, ())) fun nv => .let_ (Op.mk
    (.add i64) (Arg.var nv.1, Arg.imm 0xFFFFFFFFFFFFF, ())) fun nvb => .let_ (Op.mk (.cmp .ugt i64
    .bool h3) (Arg.var nvb.1, Arg.imm 0x1FFFFFFFFFFFFE, ())) fun cbd => .jnz (Arg.var cbd.1)
    (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.mul i64) (Arg.var p.2.1, Arg.imm 8, ())) fun ao1 =>
    .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var ao1.1, ())) fun ap1 => .store (Arg.var nv.1)
    (Arg.var ap1.1) (.jump Jv1.1 (Arg.imm 1, Arg.var nvMask, ())))) (.let_ (Op.mk (.add i64)
    (Arg.var p.2.1, Arg.imm 1, ())) fun vnxt => .jump Jv1.1 (Arg.var p.1, Arg.var vnxt.1, ())))
    (.jump Jm (Arg.var p.1, ()))) .nil) (fun Jv => .jump Jv.1 (Arg.imm 0, Arg.imm 1, ()))) ml := by
  rcases rot_views hmL with ⟨_, hmAccL, hmCertL, _⟩
  refine wp_loop_inv (ts := [i32, i64]) (fun p mlV => (p.1 = 0#32 ∧ 1 ≤ p.2.1.toNat ∧
    p.2.1.toNat ≤ nVars ∧ ml = mlV) ∨ (p.1 = 1#32 ∧ p.2.1.toNat = nVars ∧ LState d p0 pC pW pS in0
    cert st vmT rT scale nVars aS rB aW0 none F sp1 mlV)) (fun p _ => nVars - p.2.1.toNat)
    (fun Jv hJv => by fsteps_straight; exact hJv _ ml (Or.inl ⟨rfl, by decide, hnvPos, rfl⟩))
    (fun Jv ⟨mv, v, ⟨⟩⟩ mlV hinvV ihV => ?_)
  try dsimp only [Blocks.get]; fguard => hvLtB _
  · have hvLt : v.toNat < nVars := by rwa [hnvMask] at hvLtB
    rcases hinvV with ⟨rfl, hv1, _, rfl⟩ | ⟨_, hvEq, _⟩
    · refine wp_join_grp (fun xs m' => Jv xs m') (fun _ _ h => h) fun _ hJv1 => ?_
      have ⟨hv4, hvBnd⟩ := vmap_off_bnd hcertFit hvmBnd hvLt
      have hoffEq := cpc_bv64_shl2_one_add (v := v) hv4
      have hv8 : 8 * v.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt hvLt)) (Nat.le_add_left _ pS.toNat))
        hscrFit
      fsteps_straight
      refine wp_call_aux_rd32_at hAux32 auxVmapOff hmCertL hvmPtr hcertFit
        (by dsimp only [Arg.val]; rw [hoffEq]; exact hvBnd) ?_
      fguard => hvtEqB _
      · fsteps_straight; refine wp_ld_u64 pS v.toNat (haL.symm ▸ hvLt) hmAccL
          (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat hv8]) ?_
        fguard_ok hret0 => hnvBdB
        have ⟨hnvLo, hnvHi⟩ := bv64_bounds52_of_ugt_false (x := aW.getD v.toNat 0#64 + sc)
          (by rw [BitVec.ult, decide_eq_false_iff_not]; exact Nat.not_lt.mpr hnvBdB)
        fsteps_straight; refine wp_st_u64 pS v.toNat (haL.symm ▸ hvLt) hmAccL
          (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat hv8]) fun mV' hmAcc' => ?_
        dsimp only [Arg.val] at hmAcc'; fsteps_straight
        apply hJv1; refine ihV _ mV'
          (by dsimp only; rw [hnvMask, Nat.sub_self]; exact Nat.sub_pos_of_lt hvLt)
          (Or.inr ⟨rfl, hnvMask, ?_⟩)
        have hvmAt : (vmT.getD (v.toNat - 1) 0).toNat = tid.toNat := by
          rw [hvmapDef]; apply vmap_at hv1 hvLt
          dsimp only [Arg.val] at hvtEqB
          rw [show ((1#64 + v) <<< 2).toNat = 4 * (1 + v.toNat) from hoffEq] at hvtEqB
          have h1 := congrArg BitVec.toNat hvtEqB; rwa [zext32_toNat] at h1
        have havB := haccB v.toNat hvLt
        exact lstate_var hsp1Le haL hsL hv1 hvLt hvmAt
          (bv64_add_toInt_exact52 havB.1 havB.2 hscLo hscHi)
          hnvLo hnvHi (by fperm [LFastF] hmAcc') haccB hstkK1 hpop
      · have hv1' := bv64_add1_toNat hvLt (hnvMask ▸ nvMask.isLt)
        fsteps_straight; exact hJv1 _ ml (ihV _ ml
          (by dsimp only; rw [hv1']; exact Nat.sub_lt_sub_left hvLt (Nat.lt_succ_self _))
          (Or.inl ⟨rfl, by rw [hv1']; exact Nat.succ_le_succ (Nat.zero_le _),
            by rw [hv1']; exact hvLt, rfl⟩))
    · exact absurd (hvEq ▸ hvLt) (Nat.lt_irrefl _)
  · fsteps_straight
    rcases hinvV with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, hS⟩
    · exact hJm 0#32 ml (Or.inl ⟨rfl, rfl⟩)
    · exact hJm 1#32 mlV (Or.inr ⟨rfl, hS⟩)

public theorem wp_vloop_fast {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {d : DagView} {p0 pC pW fscr pS vmP nvMask htMask sc : Val i64} {tid : Val i32}
    {in0 cert : List UInt8} {st : CpcState} {vmT : List UInt32} {rT : Nat} {scale : Int}
    {nVars aS rB auxVmapOff sp1 htCap : Nat} {htWs : List (BitVec 32)}
    {aW0 aW sW : List (BitVec 64)} {F : Mem 64 → Prop} {h1 h2 h3 h4 h5 h6 : _} {Jm : Cont [i32]}
    (_hnvPos : 0 < nVars) (hnvMask : nvMask.toNat = nVars) (hnvLe : nVars ≤ 0x04000001)
    (hhtLo : 16 ≤ htCap) (hhtHi : htCap ≤ 0x1000000) (hhtL : htWs.length = htCap)
    (hhtMask : htMask = BitVec.ofNat 64 (htCap - 1)) (haL : aW.length = nVars)
    (hsL : sW.length = 2 * (rB / 16)) (hsp1Le : sp1 ≤ rB / 16)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64) (hvmPtr : vmP = pC + BitVec.ofNat 64 auxVmapOff)
    (hvmBnd : auxVmapOff + 4 * (1 + nVars) ≤ cert.length)
    (hvmapDef : vmT = auxVmapTids (cert.drop auxVmapOff) 1 (nVars - 1))
    (_hscrFit : pS.toNat + 8 * nVars < 2 ^ 64) (hscLo : -0x10000000000000 < sc.toInt)
    (hscHi : sc.toInt < 0x10000000000000)
    (hmL : LMem p0 pC pW pS in0 cert st nVars rB aW sW (LFastF (some (fscr, htCap, htWs)) aW F) ml)
    (haccB : LBnd aW nVars) (hstkK1 : LStk d sW aS sp1)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid.toNat sc.toInt) (hret0 : Q (0#64, ()) ml)
    (hJm : ∀ (mv : Val i32) (mlV : Mem 64),
      ((mv = 0#32 ∧ ml = mlV) ∨ (mv = 1#32 ∧ LState d p0 pC pW pS in0 cert st vmT rT scale
        nVars aS rB aW0 (some (fscr, htCap, htWs)) F sp1 mlV)) → Jm (mv, ()) mlV) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var fscr, Arg.imm 1056, ())) fun pHt =>
      .let_ (Op.mk (.zext 32 64) (Arg.var tid, ())) fun tz =>
      .let_ (Op.mk (.mul i64) (Arg.var tz.1, Arg.imm 2654435761, ())) fun tm =>
      .let_ (Op.mk (.lshr i64) (Arg.var tm.1, Arg.imm 16, ())) fun ts =>
      .let_ (Op.mk (.and i64) (Arg.var ts.1, Arg.var htMask, ())) fun sl0 =>
      .group (sig := [[i32, i64, i64]]) (fun Jp => .cons (fun q =>
        .let_ (Op.mk (.cmp .ule i64 .bool h1) (Arg.var q.2.2.1, Arg.var htMask, ())) fun cle =>
        .jnz (Arg.var cle.1)
          (.let_ (Op.mk (.mul i64) (Arg.var q.2.1, Arg.imm 4, ())) fun so =>
           .let_ (Op.mk (.add i64) (Arg.var pHt.1, Arg.var so.1, ())) fun sp =>
           .load i32 (Arg.var sp.1) fun hv32 =>
           .let_ (Op.mk (.zext 32 64) (Arg.var hv32, ())) fun hv =>
           .group (sig := [[i32, i64, i64]]) (fun _ => .cons (fun r => .jump Jp.1 (Arg.var r.1,
             Arg.var r.2.1, Arg.var r.2.2.1, ())) .nil) fun Jp1 =>
           .let_ (Op.mk (.cmp .eq i64 .bool h2) (Arg.var hv.1, Arg.imm 0, ())) fun chz =>
           .jnz (Arg.var chz.1)
             (.let_ (Op.mk (.add i64) (Arg.var htMask, Arg.imm 1, ())) fun pEnd =>
              .jump Jp1.1 (Arg.var q.1, Arg.var q.2.1, Arg.var pEnd.1, ()))
             (.group (sig := [[i32, i64, i64]]) (fun _ => .cons (fun r => .jump Jp1.1 (Arg.var r.1,
               Arg.var r.2.1, Arg.var r.2.2.1, ())) .nil) fun Jp2 =>
              .group (sig := [[]]) (fun _ => .cons (fun _ =>
                .let_ (Op.mk (.add i64) (Arg.var q.2.1, Arg.imm 1, ())) fun sn =>
                .let_ (Op.mk (.and i64) (Arg.var sn.1, Arg.var htMask, ())) fun snm =>
                .let_ (Op.mk (.add i64) (Arg.var q.2.2.1, Arg.imm 1, ())) fun pn =>
                .jump Jp2.1 (Arg.var q.1, Arg.var snm.1, Arg.var pn.1, ())) .nil) fun Jelse =>
              .let_ (Op.mk (.cmp .ult i64 .bool h3) (Arg.var hv.1, Arg.var nvMask, ())) fun clt =>
              .jnz (Arg.var clt.1)
                (.let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var hv.1, ())) fun vp1 =>
                 .let_ (Op.mk (.shl i64) (Arg.var vp1.1, Arg.imm 2, ())) fun voff =>
                 .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
                   (Arg.var vmP, Arg.var voff.1, ()) fun vt =>
                 .let_ (Op.mk (.zext 32 64) (Arg.var tid, ())) fun tidZ =>
                 .let_ (Op.mk (.cmp .eq i64 .bool h4) (Arg.var vt.1, Arg.var tidZ.1, ())) fun ceq =>
                 .jnz (Arg.var ceq.1)
                   (.let_ (Op.mk (.mul i64) (Arg.var hv.1, Arg.imm 8, ())) fun ao0 =>
                    .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var ao0.1, ())) fun ap0 =>
                    .load i64 (Arg.var ap0.1) fun av =>
                    .let_ (Op.mk (.add i64) (Arg.var av, Arg.var sc, ())) fun nv =>
                    .let_ (Op.mk (.add i64) (Arg.var nv.1, Arg.imm 0xFFFFFFFFFFFFF, ())) fun nvb =>
                    .let_ (Op.mk (.cmp .ugt i64 .bool h5)
                      (Arg.var nvb.1, Arg.imm 0x1FFFFFFFFFFFFE, ())) fun cbd =>
                    .jnz (Arg.var cbd.1) (.ret (Arg.imm 0, ()))
                      (.let_ (Op.mk (.mul i64) (Arg.var hv.1, Arg.imm 8, ())) fun ao1 =>
                       .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var ao1.1, ())) fun ap1 =>
                       .store (Arg.var nv.1) (Arg.var ap1.1)
                         (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun z0 =>
                          .let_ (Op.mk (.mul i64) (Arg.var z0.1, Arg.imm 8, ())) fun o0 =>
                          .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o0.1, ())) fun p0a =>
                          .load i64 (Arg.var p0a.1) fun nd =>
                          .group (sig := [[]]) (fun _ => .cons (fun _ =>
                            .let_ (Op.mk (.add i64) (Arg.var htMask, Arg.imm 1, ())) fun pEnd =>
                            .jump Jp2.1 (Arg.imm 1, Arg.var q.2.1, Arg.var pEnd.1, ())) .nil)
                            fun Jdir =>
                          .let_ (Op.mk (.cmp .ult i64 .bool h6) (Arg.var nd, Arg.imm 256, ()))
                            fun cnd =>
                          .jnz (Arg.var cnd.1)
                            (.let_ (Op.mk (.add i64) (Arg.var fscr, Arg.imm 32, ())) fun pD =>
                             .let_ (Op.mk (.mul i64) (Arg.var nd, Arg.imm 4, ())) fun dOff =>
                             .let_ (Op.mk (.add i64) (Arg.var pD.1, Arg.var dOff.1, ())) fun dAd =>
                             .let_ (Op.mk (.trunc 64 32) (Arg.var hv.1, ())) fun hvT =>
                             .store (Arg.var hvT.1) (Arg.var dAd.1)
                               (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun z1 =>
                                .let_ (Op.mk (.mul i64) (Arg.var z1.1, Arg.imm 8, ())) fun o1 =>
                                .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o1.1, ())) fun p0b =>
                                .let_ (Op.mk (.add i64) (Arg.var nd, Arg.imm 1, ())) fun nd1 =>
                                .store (Arg.var nd1.1) (Arg.var p0b.1) (.jump Jdir.1 ())))
                            (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun z2 =>
                             .let_ (Op.mk (.mul i64) (Arg.var z2.1, Arg.imm 8, ())) fun o2 =>
                             .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o2.1, ())) fun pO =>
                             .store (Arg.imm (t := i64) 1) (Arg.var pO.1) (.jump Jdir.1 ())))))
                   (.jump Jelse.1 ())) (.jump Jelse.1 ())))
          (.jump Jm (Arg.var q.1, ()))) .nil)
        (fun Jp => .jump Jp.1 (Arg.imm 0, Arg.var sl0.1, Arg.imm 0, ()))) ml := by
  have hhtPos : 0 < htCap := Nat.lt_of_lt_of_le (by decide) hhtLo
  have hhtLt64 : htCap < 2 ^ 64 := Nat.lt_of_le_of_lt hhtHi (by decide)
  have hmaskN : htMask.toNat = htCap - 1 := by
    rw [hhtMask, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hhtLt64)]
  have hmaskLt : htMask.toNat < htCap := hmaskN ▸ Nat.sub_lt hhtPos Nat.zero_lt_one
  have hmaskP1 : (htMask + (1 : Val i64)).toNat = htCap := by
    rw [bv64_add1_toNat hmaskLt hhtLt64, hmaskN, Nat.sub_add_cancel hhtPos]
  let stkM : Mem 64 → Prop := array (t := i64) (pS + BitVec.ofNat 64 (8 * nVars)) sW ⋆
    region (pS + BitVec.ofNat 64 (8 * nVars) + BitVec.ofNat 64 (16 * (rB / 16)))
      (rB - 16 * (rB / 16))
  rcases sep_lfast_elim (by fperm hmL : (LFastF (some (fscr, htCap, htWs)) aW F ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆ stkM)) ml)
    with ⟨nd0, ovf0, dirty0, hnd0, hovf0, hd0L, hcov0, hmUnp⟩
  let hdr0 : List (BitVec 64) := [BitVec.ofNat 64 nd0, BitVec.ofNat 64 ovf0,
    BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)]
  let C0 : Mem 64 → Prop := bytes p0 in0 ⋆ bytes pW st.toBytes ⋆ stkM ⋆ F
  let F0 := array (t := i64) fscr hdr0; let D0 := array (t := i32) (fscr + 32#64) dirty0
  let H0 := array (t := i32) (fscr + 1056#64) htWs
  have hmAll : (F0 ⋆ D0 ⋆ H0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW ⋆ C0) ml := by fperm hmUnp
  have hmHt : (H0 ⋆ (F0 ⋆ D0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW ⋆ C0)) ml := by fperm hmAll
  have hmCert : (bytes pC cert ⋆ (F0 ⋆ D0 ⋆ H0 ⋆ array (t := i64) pS aW ⋆ C0)) ml := by fperm hmAll
  have hmAcc : (array (t := i64) pS aW ⋆ (F0 ⋆ D0 ⋆ H0 ⋆ bytes pC cert ⋆ C0)) ml := by fperm hmAll
  fsteps_straight
  refine wp_loop_inv (ts := [i32, i64, i64]) (fun p mlV =>
      (p.1 = 0#32 ∧ p.2.1.toNat < htCap ∧ p.2.2.1.toNat ≤ htCap ∧ ml = mlV) ∨
      (p.1 = 1#32 ∧ p.2.2.1.toNat = htCap ∧ LState d p0 pC pW pS in0 cert st vmT rT scale nVars
        aS rB aW0 (some (fscr, htCap, htWs)) F sp1 mlV)) (fun p _ => htCap - p.2.2.1.toNat)
    (fun Jp hJp => by
      fsteps_straight; refine hJp _ ml (Or.inl ⟨rfl, ?_, Nat.zero_le _, rfl⟩)
      exact Nat.lt_of_le_of_lt (bv64_and_le_right _ htMask) hmaskLt)
    (fun Jp ⟨mv, slot, pr, ⟨⟩⟩ mlV hinvP ihP => ?_)
  try dsimp only [Blocks.get]; fguard => hprLeB _
  · have hprLt : pr.toNat < htCap := Nat.lt_of_le_pred hhtPos (by rwa [hmaskN] at hprLeB)
    rcases hinvP with ⟨rfl, hslLt, _, rfl⟩ | ⟨_, hprEq, _⟩
    · have hsl4 : 4 * slot.toNat < 2 ^ 64 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hslLt hhtHi) (by decide))
          (by decide)
      fsteps_straight; refine wp_ld_u32 (fscr + 1056#64) slot.toNat (hhtL.symm ▸ hslLt) hmHt
        (by dsimp only [Arg.val]; rw [mul4_ofNat hsl4]; rfl) ?_
      fsteps_straight; refine wp_join_grp (fun xs m' => Jp xs m') (fun _ _ h => h) fun _ hJp1 => ?_
      fguard_split _, hhvNz =>
        exact hJp1 _ ml (ihP _ ml
          (by dsimp only; rw [hmaskP1, Nat.sub_self]; exact Nat.sub_pos_of_lt hprLt)
          (Or.inl ⟨rfl, hslLt, by rw [hmaskP1]; exact Nat.le_refl _, rfl⟩))
      have hhvPos : 1 ≤ (BitVec.setWidth 64 (htWs.getD slot.toNat 0#32)).toNat :=
        Nat.pos_of_ne_zero fun hz => hhvNz (BitVec.eq_of_toNat_eq hz)
      refine wp_join_grp (fun xs m' => Jp xs m') (fun xs m' h => hJp1 xs m' h) fun _ hJp2 => ?_
      refine wp_join_grp_mem (fun _ => True) (fun _ _ => by
          fsteps_straight
          have hsnLt : ((slot + (1 : Val i64)) &&& htMask).toNat < htCap :=
            Nat.lt_of_le_of_lt (bv64_and_le_right _ htMask) hmaskLt
          have hpr1 := bv64_add1_toNat hprLt hhtLt64
          exact hJp2 _ ml (ihP _ ml
            (by dsimp only; rw [hpr1]; exact Nat.sub_lt_sub_left hprLt (Nat.lt_succ_self _))
            (Or.inl ⟨rfl, hsnLt, by rw [hpr1]; exact hprLt, rfl⟩)))
        (fun _ hJelse => ?_)
      fguard => hhvLtB _; rotate_left; · fsteps_straight; exact hJelse () trivial
      let hvBv : BitVec 64 := BitVec.setWidth 64 (htWs.getD slot.toNat 0#32)
      have hhvLt : hvBv.toNat < nVars := by rwa [hnvMask] at hhvLtB
      have hhv8 : 8 * hvBv.toNat < 2 ^ 64 := Nat.lt_trans
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hhvLt hnvLe) (by decide)) (by decide)
      have ⟨hhv4, hhvBnd⟩ := vmap_off_bnd hcertFit hvmBnd hhvLt
      have hoffEq := cpc_bv64_shl2_one_add (v := hvBv) hhv4
      fsteps_straight; refine wp_call_aux_rd32_at hAux32 auxVmapOff hmCert hvmPtr hcertFit
        (by dsimp only [Arg.val]; rw [hoffEq]; exact hhvBnd) ?_
      fguard => hvtEqB _; rotate_left; · fsteps_straight; exact hJelse () trivial
      fsteps_straight; refine wp_ld_u64 pS hvBv.toNat (haL.symm ▸ hhvLt) hmAcc
        (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat hhv8]) ?_
      fguard_ok hret0 => hnvBdB
      have ⟨hnvLo, hnvHi⟩ := bv64_bounds52_of_ugt_false (x := aW.getD hvBv.toNat 0#64 + sc)
        (by rw [BitVec.ult, decide_eq_false_iff_not]; exact Nat.not_lt.mpr hnvBdB)
      fsteps_straight; refine wp_st_u64 pS hvBv.toNat (haL.symm ▸ hhvLt) hmAcc
        (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat hhv8]) fun mA hmA => ?_
      dsimp only [Arg.val] at hmA; let nvBv : BitVec 64 := aW.getD hvBv.toNat 0#64 + sc
      let A1 := array (t := i64) pS (aW.set hvBv.toNat nvBv) ⋆ bytes pC cert ⋆ C0
      have hmHdr : (F0 ⋆ (D0 ⋆ H0 ⋆ A1)) mA := by fperm hmA
      fsteps_straight
      refine wp_ld_u64 fscr 0 (by simp [hdr0]) hmHdr (by dsimp only [Arg.val]; simp) ?_
      rw [show hdr0.getD 0 0#64 = BitVec.ofNat 64 nd0 from rfl]
      refine wp_join_grp (fun _ mD => LMem p0 pC pW pS in0 cert st nVars rB
          (aW.set hvBv.toNat nvBv) sW
          (LFastF (some (fscr, htCap, htWs)) (aW.set hvBv.toNat nvBv) F) mD)
        (fun _ mD hmD => by
          fsteps_straight; apply hJp2
          refine ihP _ mD (by dsimp only; rw [hmaskP1, Nat.sub_self]; exact Nat.sub_pos_of_lt hprLt)
            (Or.inr ⟨rfl, hmaskP1, ?_⟩)
          have hvmAt : (vmT.getD (hvBv.toNat - 1) 0).toNat = tid.toNat := by
            rw [hvmapDef]; apply vmap_at hhvPos hhvLt; dsimp only [Arg.val] at hvtEqB
            change auxRd32 cert (auxVmapOff + ((1#64 + hvBv) <<< 2).toNat) = _ at hvtEqB
            rw [show ((1#64 + hvBv) <<< 2).toNat = 4 * (1 + hvBv.toNat) from hoffEq] at hvtEqB
            have h1 := congrArg BitVec.toNat hvtEqB; rwa [zext32_toNat] at h1
          have ⟨havLo, havHi⟩ := haccB hvBv.toNat hhvLt
          exact lstate_var hsp1Le haL hsL hhvPos hhvLt hvmAt
            (bv64_add_toInt_exact52 havLo havHi hscLo hscHi) hnvLo hnvHi hmD haccB hstkK1 hpop)
        (fun _ hJdir => ?_)
      let restA : Mem 64 → Prop := bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
        array (t := i64) pS (aW.set hvBv.toNat nvBv) ⋆ stkM
      fguard => hndLtB _
      · have hndN : (BitVec.ofNat 64 nd0).toNat = nd0 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnd0 (by decide))]
        have hndLt : nd0 < 256 := by rwa [hndN] at hndLtB
        have hnd4 : 4 * (BitVec.ofNat 64 nd0).toNat < 2 ^ 64 :=
          hndN.symm ▸ Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hnd0) (by decide)
        have hmDir : (D0 ⋆ (F0 ⋆ H0 ⋆ A1)) mA := by fperm hmA
        fsteps_straight; refine wp_st_u32 (fscr + 32#64) nd0 (hd0L.symm ▸ hndLt) hmDir
          (by dsimp only [Arg.val]; rw [mul4_ofNat hnd4, hndN]; rfl) fun mD1 hmD1 => ?_
        dsimp only [Arg.val] at hmD1
        have hmHdr1 : (F0 ⋆ (array (t := i32) (fscr + 32#64)
            (dirty0.set nd0 (BitVec.setWidth 32 hvBv)) ⋆ H0 ⋆ A1)) mD1 := by fperm hmD1
        fsteps_straight
        refine wp_st_u64 fscr 0 (by simp [hdr0]) hmHdr1 (by dsimp only [Arg.val]; simp)
          fun mD2 hmD2 => ?_
        dsimp only [Arg.val] at hmD2; fsteps_straight; apply hJdir () mD2
        have hset0 : hdr0.set 0 (BitVec.ofNat 64 nd0 + (1 : Val i64)) =
            [BitVec.ofNat 64 (nd0 + 1), BitVec.ofNat 64 ovf0, BitVec.ofNat 64 (htCap - 1),
             BitVec.ofNat 64 (1056 + 4 * htCap)] := by simp [hdr0, List.set, BitVec.ofNat_add]
        have hhvT : BitVec.setWidth 32 hvBv = BitVec.ofNat 32 hvBv.toNat := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [hset0, hhvT] at hmD2
        have hmF : (LFastF (some (fscr, htCap, htWs)) (aW.set hvBv.toNat nvBv) F ⋆ restA) mD2 :=
          sep_lfast_intro hndLt hovf0 (by simp [hd0L])
            (lfkDirtyCovers_set_push (hd0L.symm ▸ hndLt)
              (Nat.lt_of_lt_of_le hhvLt (Nat.le_trans hnvLe (by decide))) hcov0) (by fperm hmD2)
        fperm hmF
      · fsteps_straight
        refine wp_st_u64 fscr 1 (by simp [hdr0]) hmHdr (by dsimp only [Arg.val]; rfl)
          fun mO hmO => ?_
        dsimp only [Arg.val] at hmO; fsteps_straight; apply hJdir () mO
        have hset1 : hdr0.set 1 (1 : Val i64) = [BitVec.ofNat 64 nd0, BitVec.ofNat 64 1,
            BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] := rfl
        rw [hset1] at hmO
        have hmF : (LFastF (some (fscr, htCap, htWs)) (aW.set hvBv.toNat nvBv) F ⋆ restA) mO :=
          sep_lfast_intro hnd0 (by decide) hd0L lfkDirtyCovers_set_ovf (by fperm hmO)
        fperm hmF
    · exact absurd (hprEq ▸ hprLt) (Nat.lt_irrefl _)
  · fsteps_straight
    rcases hinvP with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, hS⟩
    · exact hJm 0#32 ml (Or.inl ⟨rfl, rfl⟩)
    · exact hJm 1#32 mlV (Or.inr ⟨rfl, hS⟩)
public theorem wp_st_a0 {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64} {p0 pC sB rsP nrAddr
    idx : Val i64} {in0 cert : List UInt8} {sW : List (BitVec 64)} {Rin0 Rstk : Mem 64 → Prop} {nid
    : Nat} {eSc : Tup Val [i64] → Expr Val Cont [i64]} (hdag : RawDagFramed true p0 in0 pC cert)
    (hnid : nid < rawNodeBound true in0 cert) (haddr : nrAddr = rawNodeAddr p0 pC in0 cert nid)
    (hsPE : rsP = sB) (hidxLt : 2 * idx.toNat + 1 < sW.length) (hoffOk : 16 * idx.toNat + 8 < 2 ^
    64) (hmIn0 : (bytes p0 in0 ⋆ bytes pC cert ⋆ Rin0) ml) (hmStk : (array (t := i64) sB sW ⋆ Rstk)
    ml) (hSc : ∀ (addr1 : Val i64) (m1 : Mem 64), addr1 = sB + BitVec.ofNat 64 (8 * (2 * idx.toNat
    + 1)) → (array (t := i64) sB (sW.set (2 * idx.toNat) (BitVec.setWidth 64 (rawNodeRec in0 cert
    nid).a0)) ⋆ Rstk) m1 → wp Γ Q X (eSc (addr1, ())) m1) : wp Γ Q X (.let_ (Op.mk (.shl i64)
    (Arg.var idx, Arg.imm 1, ())) fun p0 => .let_ (Op.mk (.mul i64) (Arg.var p0.1, Arg.imm 8, ()))
    fun p1 => .let_ (Op.mk (.add i64) (Arg.var rsP, Arg.var p1.1, ())) fun addr0 => .load i32
    (Arg.var nrAddr) fun ld => .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun z => .store
    (Arg.var z.1) (Arg.var addr0.1) (.let_ (Op.mk (.shl i64) (Arg.var idx, Arg.imm 1, ())) fun q0
    => .let_ (Op.mk (.add i64) (Arg.var q0.1, Arg.imm 1, ())) fun q1 => .let_ (Op.mk (.mul i64)
    (Arg.var q1.1, Arg.imm 8, ())) fun q2 => .let_ (Op.mk (.add i64) (Arg.var rsP, Arg.var q2.1,
    ())) fun addr1 => eSc addr1)) ml := by
  fsteps_straight; refine wp_load_nr_a0 hdag hmIn0 hnid haddr ?_; fsteps_straight
  refine wp_st_u64 sB (2 * idx.toNat) (Nat.lt_of_succ_lt hidxLt) hmStk
    (by dsimp only [Arg.val]; rw [hsPE]
        exact congrArg (sB + ·) (stk_off_even (Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) hoffOk)))
    fun m1 hm1 => ?_
  dsimp only [Arg.val] at hm1; fsteps_straight
  exact hSc _ m1 (by rw [hsPE]; exact congrArg (sB + ·) (stk_off_odd hoffOk)) hm1
section LinAccNodeHelpers
variable {wfMode : WfMode} {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List
  UInt8} {c : Cert} {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array
  ValidNodeInfo} {st : CpcState} {vmT : List UInt32} {rT nVars aS rB sp1 tid : Nat} {scale : Int}
  {aW0 aW sW : List (BitVec 64)} {fMode : Option (BitVec 64 × Nat × List (BitVec 32))}
  {F : Mem 64 → Prop}
@[expose] public def NormOpOk (d : DagView) (in0 cert : List UInt8) (aS tid : Nat)
    (nr : NodeRec) (normOp : BitVec 32) : Prop :=
  (d.nodeSortExt tid = .int ∧ normOp = (rawNodeRec in0 cert tid).op_ar &&& 0xFFFF#32) ∨
  (aS ≠ 0 ∧ d.nodeSortExt tid = .real ∧
    ((nr.op = NodeOp.realNegOp.toUInt16 ∧ normOp = 0x20#32) ∨
     (nr.op = NodeOp.realAdd.toUInt16 ∧ normOp = 0x22#32) ∨
     (nr.op = NodeOp.realSub.toUInt16 ∧ normOp = 0x23#32) ∨
     (nr.op = NodeOp.realMul.toUInt16 ∧ normOp = 0x24#32)))
public theorem norm_op_cases {d : DagView} {tid aS : Nat} {nr : NodeRec}
    {normOp : BitVec 32} {opI opR : NodeOp} {k : Nat}
    (hf : ((rawNodeRec in0 cert tid).op_ar &&& 0xFFFF#32).toNat = nr.op.toNat)
    (hnorm : NormOpOk d in0 cert aS tid nr normOp)
    (hmatch : (normOp == BitVec.ofNat 32 k) = true)
    (hkI : k = opI.toUInt16.toNat) (hkR : (opI = .intNegOp ∧ opR = .realNegOp ∧ k = 0x20) ∨
      (opI = .intAdd ∧ opR = .realAdd ∧ k = 0x22) ∨
      (opI = .intSub ∧ opR = .realSub ∧ k = 0x23) ∨
      (opI = .intMul ∧ opR = .realMul ∧ k = 0x24)) :
    (d.nodeSortExt tid = .int ∧ nr.op = opI.toUInt16) ∨
    (aS ≠ 0 ∧ d.nodeSortExt tid = .real ∧ nr.op = opR.toUInt16) := by
  have hm : normOp.toNat = k := by
    have h1 := congrArg BitVec.toNat (of_decide_eq_true hmatch)
    rcases hkR with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact h1
  rcases hnorm with ⟨htI, rfl⟩ | ⟨hasNe, htR, h4⟩
  · rw [hf, hkI] at hm; exact Or.inl ⟨htI, UInt16.toNat_inj.mp hm⟩
  · rcases h4 with ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, rfl⟩ <;>
      rcases hkR with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first | (exfalso; revert hm; decide) | exact Or.inr ⟨hasNe, htR, ho⟩
private theorem raw_a0a1_zext (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nr : NodeRec} (htL : tid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr) :
    (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a0).toNat = nr.a0.toNat ∧
    (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a1).toNat = nr.a1.toNat :=
  let h := raw_opar_nat hctx htL hnr
  ⟨by rw [h.1, zext32_toNat]; rfl, by rw [h.2.1, zext32_toNat]; rfl⟩
private theorem lsort_of_ir {d : DagView} {t : Nat} (hlt : t < d.nNodes)
    (h : d.nodeSortExt t = .int ∨ (aS ≠ 0 ∧ d.nodeSortExt t = .real)) : LSort d aS t :=
  ⟨hlt, h.elim (fun hI => by by_cases has0 : aS = 0 <;> simp [has0, hI])
    (fun ⟨hne, hR⟩ => by simp [hne, hR])⟩
public theorem lstate_const {mZ : Mem 64} {sc penc : Val i64} {asBv : Val i64} (hnvPos : 0 <
    nVars) (hsp1Le : sp1 ≤ rB / 16) (hasEq : asBv.toNat = aS) (haL : aW.length = nVars) (hsL :
    sW.length = 2 * (rB / 16)) (hpshLt : (penc >>> 1).toNat < 0x20000000000000) (hpLo :
    -0x10000000000000 < ((penc >>> (1 : Nat)).toNat : Int) - 0x10000000000000) (_hpHi : ((penc >>>
    (1 : Nat)).toNat : Int) - 0x10000000000000 < 0x10000000000000)
    (hnvLo : -0x10000000000000 < (aW.getD 0 0#64 +
      ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64))).toInt)
    (hnvHi : (aW.getD 0 0#64 +
      ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64))).toInt <
      0x10000000000000)
    (hmZ : LMem p0 pC pW pS in0 cert st nVars rB (aW.set 0 (aW.getD 0 0#64 +
      ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)))) sW
      (LFastF fMode aW F) mZ)
    (haccB : LBnd aW nVars) (hstkK1 : LStk ⟨p, c⟩ sW aS sp1)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) (hpvVal : let pv : Int :=
    ((penc >>> 1).toNat : Int) - 0x10000000000000; if asBv = 0#64 then (⟨p, c⟩ :
    DagView).nodeSortExt tid = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival → sc.toInt * ival tid = pv else
    ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival → sc.toInt * ival tid
    = pv) ∨ ((⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ ∀ (R : Type) [RealField R] (ival : Nat →
    Int) (rval : Nat → R), IsRealHom ⟨p, c⟩ ival rval → RealField.ofInt sc.toInt * rval tid =
    RealField.ofInt pv)) :
    LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F sp1 mZ := by
  let pv : Int := ((penc >>> 1).toNat : Int) - 0x10000000000000
  have hprodBv : ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)).toInt =
      pv := by
    change ((penc >>> (1 : Nat)) - 0x10000000000000#64).toInt = _
    exact bv64_sub_off52_toInt hpshLt
  have ha0B := haccB 0 hnvPos
  exact lstate_zero hnvPos hsp1Le haL hsL
    (by rw [bv64_add_toInt_exact52 ha0B.1 ha0B.2 (hprodBv ▸ hpLo) (hprodBv ▸ _hpHi), hprodBv])
    hnvLo hnvHi hmZ haccB hstkK1 hpop (lc_hom hasEq hpvVal)
public theorem lstate_bin {m4 : Mem 64} {nr : NodeRec} {sc sc1 : BitVec 64}
    (isSub : Bool) (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (htL : tid < (⟨p, c⟩ : DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr)
    (har2 : nr.ar = .inline2)
    (hopBin :
      ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧
        nr.op = (if isSub then NodeOp.intSub else NodeOp.intAdd).toUInt16) ∨
      (aS ≠ 0 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧
        nr.op = (if isSub then NodeOp.realSub else NodeOp.realAdd).toUInt16))
    (hsc1 : sc1.toInt = if isSub then -sc.toInt else sc.toInt)
    (hsp2Le : sp1 + 2 ≤ rB / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16))
    (hm4 : LMem p0 pC pW pS in0 cert st nVars rB aW ((((sW.set (2 * sp1) (BitVec.setWidth 64
      (rawNodeRec in0 cert tid).a0)).set (2 * sp1 + 1) sc).set (2 * (sp1 + 1)) (BitVec.setWidth 64
      (rawNodeRec in0 cert tid).a1)).set (2 * (sp1 + 1) + 1) sc1) (LFastF fMode aW F) m4)
    (haccB : LBnd aW nVars) (hstkK1 : LStk ⟨p, c⟩ sW aS sp1)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) :
    LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F (sp1 + 2) m4 := by
  have hbNr := nodeRec_bounds_of_rawDagCtx hctx htL hnr; have htNr := dag_arith_typ hctx htL hnr
  have ⟨ha0Z, ha1Z⟩ := raw_a0a1_zext hctx htL hnr
  have htyp2 : ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ nr.op = (if isSub then NodeOp.intSub
    else NodeOp.intAdd).toUInt16 ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .int ∧ (⟨p, c⟩ :
    DagView).nodeSortExt nr.a1.toNat = .int) ∨ (aS ≠ 0 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .real
    ∧ nr.op = (if isSub then NodeOp.realSub else NodeOp.realAdd).toUInt16 ∧ (⟨p, c⟩ :
    DagView).nodeSortExt nr.a0.toNat = .real ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .real)
    := by
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hopBin ⊢
    · exact hopBin.elim (fun ⟨htI, ho⟩ => Or.inl ⟨htI, ho, (htNr.2.2.1 har2).1 (Or.inl ho)⟩)
        (fun ⟨hn, htR, ho⟩ => Or.inr ⟨hn, htR, ho, (htNr.2.2.1 har2).2 (Or.inl ho)⟩)
    · exact hopBin.elim
        (fun ⟨htI, ho⟩ => Or.inl ⟨htI, ho, (htNr.2.2.1 har2).1 (Or.inr (Or.inl ho))⟩)
        (fun ⟨hn, htR, ho⟩ => Or.inr ⟨hn, htR, ho, (htNr.2.2.1 har2).2 (Or.inr (Or.inl ho))⟩)
  have hchLt : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧ nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes
    := by
    rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
    · rcases htyp2 with ⟨_, ho, _⟩ | ⟨_, _, ho, _⟩ <;>
        cases isSub <;> (rw [ho] at hbad; exact absurd hbad (by decide))
    · exact ⟨Nat.lt_trans h0 htL, Nat.lt_trans h1 htL⟩
  refine lstate_push2 hsp2Le haL hsL hm4 haccB hstkK1
    (ha0Z.symm ▸ lsort_of_ir hchLt.1 (htyp2.elim (fun h => Or.inl h.2.2.1)
      (fun h => Or.inr ⟨h.1, h.2.2.2.1⟩)))
    (ha1Z.symm ▸ lsort_of_ir hchLt.2 (htyp2.elim (fun h => Or.inl h.2.2.2)
      (fun h => Or.inr ⟨h.1, h.2.2.2.2⟩))) hpop ?_
  rw [ha0Z, ha1Z, hsc1]
  cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at htyp2 ⊢
  · by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
    · intro ival hih; rcases htyp2 with ⟨_, ho, _⟩ | ⟨hne, _⟩
      · rw [(hih.2 tid htL nr hnr).2.1 har2 ho, Int.mul_add]
      · exact absurd has0 hne
    · intro R _ ival rval hrh; rw [← Lean.Grind.Semiring.left_distrib]; congr 1
      rcases htyp2 with ⟨htI, ho, h0I, h1I⟩ | ⟨_, htR, ho, h0R, h1R⟩
      · rw [dagNval_int htI, dagNval_int h0I, dagNval_int h1I, (hrh.1.2 tid htL nr hnr).2.1 har2
          ho, RealField.ofInt_add]
      · rw [dagNval_real htR, dagNval_real h0R, dagNval_real h1R, (hrh.2.2 tid htL nr hnr).2.2.1
          har2 ho]
  · by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
    · intro ival hih; rcases htyp2 with ⟨_, ho, _⟩ | ⟨hne, _⟩
      · rw [(hih.2 tid htL nr hnr).2.2.1 har2 ho, Int.mul_sub, Int.neg_mul, Int.sub_eq_add_neg]
      · exact absurd has0 hne
    · intro R _ ival rval hrh
      rw [RealField.ofInt_neg, Lean.Grind.Ring.neg_mul, ← Lean.Grind.Ring.mul_neg, ←
        Lean.Grind.Semiring.left_distrib, ← Lean.Grind.AddCommGroup.sub_eq_add_neg]; congr 1
      rcases htyp2 with ⟨htI, ho, h0I, h1I⟩ | ⟨_, htR, ho, h0R, h1R⟩
      · rw [dagNval_int htI, dagNval_int h0I, dagNval_int h1I, (hrh.1.2 tid htL nr hnr).2.2.1 har2
          ho, RealField.ofInt_sub]
      · rw [dagNval_real htR, dagNval_real h0R, dagNval_real h1R, (hrh.2.2 tid htL nr hnr).2.2.2.1
          har2 ho]
public theorem lstate_unary {m2 : Mem 64} {nr : NodeRec} {sc sc0 : BitVec 64} (isToReal : Bool)
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd) (htL : tid < (⟨p, c⟩ :
    DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr) (har1 : nr.ar = .inline1)
    (hsp1Lt : sp1 < rB / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm2 :
    LMem p0 pC pW pS in0 cert st nVars rB aW ((sW.set (2 * sp1) (BitVec.setWidth 64 (rawNodeRec in0
    cert tid).a0)).set (2 * sp1 + 1) sc0) (LFastF fMode aW F) m2) (haccB : LBnd aW nVars)
    (hstkK1 : LStk ⟨p, c⟩ sW aS sp1)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) (hmode : if isToReal then
    aS ≠ 0 ∧ nr.op = NodeOp.toReal.toUInt16 ∧ sc0 = sc else sc0.toInt = -sc.toInt ∧ (((⟨p, c⟩ :
    DagView).nodeSortExt tid = .int ∧ nr.op = NodeOp.intNegOp.toUInt16) ∨ (aS ≠ 0 ∧ (⟨p, c⟩ :
    DagView).nodeSortExt tid = .real ∧ nr.op = NodeOp.realNegOp.toUInt16))) : LState ⟨p, c⟩ p0 pC
    pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F (sp1 + 1) m2 := by
  have hbNr := nodeRec_bounds_of_rawDagCtx hctx htL hnr; have htNr := dag_arith_typ hctx htL hnr
  have ⟨ha0Z, _⟩ := raw_a0a1_zext hctx htL hnr
  have ha0Lt : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes := Nat.lt_trans
    ((hbNr.2.2.2.2.2.2.2.2.2.2.2.1 har1).1) htL
  cases isToReal <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmode
  · rcases hmode with ⟨hsc0, hopNeg⟩
    refine lstate_push1 hsp1Lt haL hsL hm2 haccB hstkK1
      (ha0Z.symm ▸ lsort_of_ir ha0Lt (hopNeg.elim (fun h => Or.inl ((htNr.2.1 har1).2.1 h.2))
        (fun h => Or.inr ⟨h.1, (htNr.2.1 har1).2.2 h.2.2⟩))) hpop ?_
    rw [ha0Z, hsc0]
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
    · intro ival hih; rcases hopNeg with ⟨_, ho⟩ | ⟨hne, _⟩
      · rw [(hih.2 tid htL nr hnr).1 har1 ho, Int.neg_mul, Int.mul_neg]
      · exact absurd has0 hne
    · intro R _ ival rval hrh
      rw [RealField.ofInt_neg, Lean.Grind.Ring.neg_mul, ← Lean.Grind.Ring.mul_neg]; congr 1
      rcases hopNeg with ⟨htI, ho⟩ | ⟨_, htR, ho⟩
      · rw [dagNval_int htI, dagNval_int ((htNr.2.1 har1).2.1 ho), (hrh.1.2 tid htL nr hnr).1 har1
          ho, RealField.ofInt_neg]
      · rw [dagNval_real htR, dagNval_real ((htNr.2.1 har1).2.2 ho), (hrh.2.2 tid htL nr hnr).2.1
          har1 ho]
  · rcases hmode with ⟨hasNe, hopTR, rfl⟩
    have htrSort := (htNr.2.1 har1).1 hopTR; refine lstate_push1 hsp1Lt haL hsL hm2 haccB hstkK1
      (by rw [ha0Z]; exact ⟨ha0Lt, by simp only [hasNe, ↓reduceIte]; exact Or.inl htrSort.2⟩) hpop
      ?_
    rw [ha0Z]; simp only [hasNe, ↓reduceIte]; intro R _ ival rval hrh
    rw [dagNval_int htrSort.2, dagNval_real htrSort.1, (hrh.2.2 tid htL nr hnr).1 har1 hopTR]
public theorem lstate_mul {m2 : Mem 64} {nr : NodeRec}
    {sc nenc : Val i64} {asBv : Val i64} (isC1 : Bool)
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (htL : tid < (⟨p, c⟩ : DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr)
    (har2 : nr.ar = .inline2) (hasEq : asBv.toNat = aS)
    (hopMul : ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ nr.op = NodeOp.intMul.toUInt16) ∨
      (aS ≠ 0 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ nr.op = NodeOp.realMul.toUInt16))
    (hchLt : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧ nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hnSh : (nenc >>> 1).toNat < 0x20000000000000)
    (hnV : let ch := if isC1 then nr.a1.toNat else nr.a0.toNat
      let pv : Int := ((nenc >>> 1).toNat : Int) - 0x10000000000000
      if asBv = 0#64 then (⟨p, c⟩ : DagView).nodeSortExt ch = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival →
        sc.toInt * ival ch = pv
      else ((⟨p, c⟩ : DagView).nodeSortExt ch = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival →
        sc.toInt * ival ch = pv) ∨ ((⟨p, c⟩ : DagView).nodeSortExt ch = .real ∧ ∀ (R : Type)
        [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom ⟨p, c⟩ ival rval →
        RealField.ofInt sc.toInt * rval ch = RealField.ofInt pv))
    (hsp1Lt : sp1 < rB / 16) (haL : aW.length = nVars)
    (hsL : sW.length = 2 * (rB / 16))
    (hm2 : LMem p0 pC pW pS in0 cert st nVars rB aW ((sW.set (2 * sp1) (BitVec.setWidth 64 (if isC1
      then (rawNodeRec in0 cert tid).a0 else (rawNodeRec in0 cert tid).a1))).set (2 * sp1 + 1)
      ((nenc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64))) (LFastF fMode aW F) m2)
    (haccB : LBnd aW nVars) (hstkK1 : LStk ⟨p, c⟩ sW aS sp1)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) :
    LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT
      rT scale nVars aS rB aW0 fMode F (sp1 + 1) m2 := by
  have htNr := dag_arith_typ hctx htL hnr; have ⟨ha0Z, ha1Z⟩ := raw_a0a1_zext hctx htL hnr
  have hnscEq : ((nenc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)).toInt =
      ((nenc >>> 1).toNat : Int) - 0x10000000000000 :=
    bv64_sub_off52_toInt (r := nenc >>> (1 : Nat)) hnSh
  have hopMulFull : ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ nr.op = NodeOp.intMul.toUInt16 ∧
      (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .int ∧
      (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .int) ∨
      (aS ≠ 0 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ nr.op = NodeOp.realMul.toUInt16 ∧
      (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .real ∧
      (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .real) :=
    hopMul.elim (fun ⟨htI, ho⟩ => Or.inl ⟨htI, ho, (htNr.2.2.1 har2).1 (Or.inr (Or.inr ho))⟩)
      (fun ⟨hasNe, htR, ho⟩ => Or.inr ⟨hasNe, htR, ho, (htNr.2.2.1 har2).2 (Or.inr (Or.inr ho))⟩)
  have hop0 : aS = 0 → nr.op = NodeOp.intMul.toUInt16 := fun has0 =>
    hopMulFull.elim (fun h => h.2.1) (fun h => absurd has0 h.1)
  have hop1 : aS ≠ 0 → _ := fun _ => hopMulFull.elim Or.inl (fun h => Or.inr h.2)
  cases isC1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnV hm2
  · refine lstate_push1 hsp1Lt haL hsL hm2 haccB hstkK1
      (ha1Z.symm ▸ lsort_of_ir hchLt.2 (hopMulFull.elim (fun h => Or.inl h.2.2.2)
        (fun h => Or.inr ⟨h.1, h.2.2.2.2⟩))) hpop ?_
    rw [ha1Z]; exact lm_rel htL hnr har2 hnscEq (Or.inl ⟨rfl, lc_hom hasEq hnV⟩) hop0 hop1
  · refine lstate_push1 hsp1Lt haL hsL hm2 haccB hstkK1
      (ha0Z.symm ▸ lsort_of_ir hchLt.1 (hopMulFull.elim (fun h => Or.inl h.2.2.1)
        (fun h => Or.inr ⟨h.1, h.2.2.2.1⟩))) hpop ?_
    rw [ha0Z]; exact lm_rel htL hnr har2 hnscEq (Or.inr ⟨rfl, lc_hom hasEq hnV⟩) hop0 hop1
public theorem wp_ploop {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64} (hRd32 : Γ.Has
    "cpc_rd_u32" cpcRdU32Spec) {rsP nrAddr pbase sp1Bv sc : Val i64} {nr : NodeRec} {h1 : _} {Js3 :
    Cont [i64]} (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd) (htL : tid < (⟨p, c⟩ :
    DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr) (hnbEq : rawNodeBound true
    in0 cert = (⟨p, c⟩ : DagView).nNodes) (haddr : nrAddr = rawNodeAddr p0 pC in0 cert tid) (hpbase
    : pbase = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ tid)) p0 pC in0 cert)
    (hsPE : rsP = pS + BitVec.ofNat 64 (8 * nVars)) (hstkFit : (pS + BitVec.ofNat 64 (8 *
    nVars)).toNat + rB < 2 ^ 64) (harP : nr.ar = .pooled) (ha1Ge2 : 2 ≤ nr.a1.toNat) (hpb :
    nr.a0.toNat + nr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode tid).size) (hpoolChLt : ∀ j <
    nr.a1.toNat, ∀ (h : nr.a0.toNat + j < ((⟨p, c⟩ : DagView).poolForNode tid).size), (((⟨p, c⟩ :
    DagView).poolForNode tid)[nr.a0.toNat + j]'h).toNat < tid) (hspPLe : sp1Bv.toNat + nr.a1.toNat
    ≤ rB / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hmL : LMem p0 pC pW pS
    in0 cert st nVars rB aW sW (LFastF fMode aW F) ml) (haccB : LBnd aW nVars)
    (hstkK1 : LStk ⟨p, c⟩ sW aS sp1Bv.toNat)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1Bv.toNat tid sc.toInt) (hopCase :
    (aS = 0 → nr.op = NodeOp.intAdd.toUInt16) ∧ (aS ≠ 0 → ((⟨p, c⟩ : DagView).nodeSortExt tid =
    .int ∧ nr.op = NodeOp.intAdd.toUInt16) ∨ ((⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ nr.op =
    NodeOp.realAdd.toUInt16))) (hJs3 : ∀ x m', LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT rT scale
    nVars aS rB aW0 fMode F x.toNat m' → Js3 (x, ()) m') :
    wp Γ Q X (.group (sig := [[i64, i32]]) (fun Jk
    => .cons (fun q => .let_ (Op.mk (.add i64) (Arg.var nrAddr, Arg.imm 4, ())) fun pa1 => .load
    i32 (Arg.var pa1.1) fun a1V => .let_ (Op.mk (.cmp .ult i32 .bool h1) (Arg.var q.2.1, Arg.var
    a1V, ())) fun ck => .jnz (Arg.var ck.1) (.let_ (Op.mk (.shl i64) (Arg.var q.1, Arg.imm 1, ()))
    fun p0 => .let_ (Op.mk (.mul i64) (Arg.var p0.1, Arg.imm 8, ())) fun p1 => .let_ (Op.mk (.add
    i64) (Arg.var rsP, Arg.var p1.1, ())) fun addr0 => .load i32 (Arg.var nrAddr) fun a0V => .let_
    (Op.mk (.zext 32 64) (Arg.var a0V, ())) fun a0Z => .let_ (Op.mk (.zext 32 64) (Arg.var q.2.1,
    ())) fun kZ => .let_ (Op.mk (.add i64) (Arg.var a0Z.1, Arg.var kZ.1, ())) fun idx => .call (as
    := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (Arg.var pbase, Arg.var idx.1, ()) fun ck32 => .let_
    (Op.mk (.zext 32 64) (Arg.var ck32.1, ())) fun ck64 => .store (Arg.var ck64.1) (Arg.var
    addr0.1) (.let_ (Op.mk (.shl i64) (Arg.var q.1, Arg.imm 1, ())) fun q0 => .let_ (Op.mk (.add
    i64) (Arg.var q0.1, Arg.imm 1, ())) fun q1 => .let_ (Op.mk (.mul i64) (Arg.var q1.1, Arg.imm 8,
    ())) fun q2 => .let_ (Op.mk (.add i64) (Arg.var rsP, Arg.var q2.1, ())) fun addr1 => .store
    (Arg.var sc) (Arg.var addr1.1) (.let_ (Op.mk (.add i64) (Arg.var q.1, Arg.imm 1, ())) fun spN
    => .let_ (Op.mk (.add i32) (Arg.var q.2.1, Arg.imm 1, ())) fun kN => .jump Jk.1 (Arg.var spN.1,
    Arg.var kN.1, ())))) (.jump Js3 (Arg.var q.1, ()))) .nil) (fun Jk => .jump Jk.1 (Arg.var sp1Bv,
    Arg.imm 0, ()))) ml := by
  let d : DagView := ⟨p, c⟩; let sB := pS + BitVec.ofNat 64 (8 * nVars)
  have hfNr := raw_opar_nat hctx htL hnr; have htNr := dag_arith_typ hctx htL hnr
  refine wp_loop_inv (ts := [i64, i32])
    (fun p mlK => p.2.1.toNat ≤ nr.a1.toNat ∧ p.1.toNat = sp1Bv.toNat + p.2.1.toNat ∧ ∃ stkC
      : List (BitVec 64), stkC.length = 2 * (rB / 16) ∧ LMem p0 pC pW pS in0 cert st nVars rB aW
      stkC (LFastF fMode aW F) mlK ∧ LStk d stkC aS p.1.toNat ∧
      stkPairs stkC p.1.toNat = stkPairs sW sp1Bv.toNat ++
      ((List.range p.2.1.toNat).map fun j => (((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat,
      sc.toInt)))
    (fun p _ => nr.a1.toNat - p.2.1.toNat)
    (fun Jk hJk => by
      fsteps_straight; refine hJk _ ml ⟨Nat.zero_le _, rfl, sW, hsL, hmL, hstkK1, ?_⟩
      simp only [show (0 : Val i32).toNat = 0 from rfl, List.range_zero, List.map_nil,
        List.append_nil])
    (fun _ ⟨spC, kC, ⟨⟩⟩ mlK ⟨hkLe, hspCEq, stkC, hsCL, hmC, hstkCK, hstkCP⟩ ihK => ?_)
  try dsimp only [Blocks.get]
  rcases rot_views hmC with ⟨hmStkK, _, _, hmDK⟩
  fsteps_straight; refine wp_load_nr_a1 hctx.1 hmDK (nid := tid) (by rw [hnbEq]; exact htL)
    (by dsimp only [Arg.val]; rw [haddr]; rfl) ?_
  fguard_split hkLtB hkGeB
  · have hkLt : kC.toNat < nr.a1.toNat := by
      rw [hfNr.2.1, UInt32.toNat_toBitVec] at hkLtB; exact hkLtB
    have hspCLt : spC.toNat < rB / 16 :=
      Nat.lt_of_lt_of_le (hspCEq ▸ Nat.add_lt_add_left hkLt _) hspPLe
    have hltP : nr.a0.toNat + kC.toNat < ((⟨p, c⟩ : DagView).poolForNode tid).size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hpb
    fsteps_straight
    refine wp_load_nr_a0 hctx.1 hmDK (nid := tid) (by rw [hnbEq]; exact htL) haddr ?_
    have ha0kEq : (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a0 + BitVec.setWidth 64 kC).toNat =
      nr.a0.toNat + kC.toNat := by
      rw [hfNr.1, BitVec.toNat_add, zext32_toNat, zext32_toNat, UInt32.toNat_toBitVec,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add nr.a0.toNat_lt kC.isLt) (by decide))]
    fsteps_straight; refine wp_pool_u32 (nid := tid) hRd32 hctx hmDK hpbase
      (by dsimp only [Arg.val]; rw [ha0kEq]; exact hltP) ?_
    fsteps_straight; refine wp_st_u64 sB (2 * spC.toNat) (hsCL.symm ▸ two_mul_lt hspCLt) hmStkK
      (stk_addr_even hsPE (mul16_lt_pow64 hstkFit (Nat.le_of_lt hspCLt))) fun mK1 hmK1 => ?_
    dsimp only [Arg.val] at hmK1; fsteps_straight; refine wp_st_u64 sB (2 * spC.toNat + 1)
      (by rw [List.length_set, hsCL]; exact two_mul_add1_lt hspCLt) hmK1
      (stk_addr_odd hsPE (mul16_add8_lt_pow64 hstkFit hspCLt)) fun mK2 hmK2 => ?_
    dsimp only [Arg.val] at hmK2; rw [ha0kEq] at hmK2
    have hcapLt64 : rB / 16 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hstkFit)
    have hspCN := bv64_add1_toNat hspCLt hcapLt64
    have hkCN : (kC + (1 : Val i32)).toNat = kC.toNat + 1 := by
      change (kC + 1#32).toNat = _
      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hkLt nr.a1.toNat_lt)]
    let ck := (d.poolForNode tid).getD (nr.a0.toNat + kC.toNat) 0
    let stkC' := (stkC.set (2 * spC.toNat) (BitVec.setWidth 64 ck.toBitVec)).set
      (2 * spC.toNat + 1) sc
    have hgetP : (d.poolForNode tid)[nr.a0.toNat + kC.toNat]? = some ck := by
      dsimp only [ck]; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltP]; rfl
    have hckK : LSort d aS (BitVec.setWidth 64 ck.toBitVec).toNat := by
      unfold LSort; rw [zext32_toNat, UInt32.toNat_toBitVec]
      have h2 : (d.poolForNode tid)[nr.a0.toNat + kC.toNat] = ck :=
        Option.some.inj ((Array.getElem?_eq_getElem hltP).symm.trans hgetP)
      refine ⟨by change ck.toNat < d.nNodes; rw [← h2]
                 exact Nat.lt_trans (hpoolChLt kC.toNat hkLt hltP) htL, ?_⟩
      by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
      · exact (htNr.2.2.2 harP).1 (hopCase.1 has0) kC.toNat hkLt ck hgetP
      · rcases hopCase.2 has0 with ⟨_, ho⟩ | ⟨_, ho⟩
        · exact Or.inl ((htNr.2.2.2 harP).1 ho kC.toNat hkLt ck hgetP)
        · exact Or.inr ((htNr.2.2.2 harP).2 ho kC.toNat hkLt ck hgetP)
    fsteps_straight; refine ihK _ mK2
      (by dsimp only; rw [hkCN]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
      ⟨by rw [hkCN]; exact hkLt, by rw [hspCN, hkCN, hspCEq, Nat.add_assoc], stkC',
        by dsimp only [stkC']; rw [List.length_set, List.length_set, hsCL], by fperm hmK2,
        by rw [hspCN]; exact lStk_push1 hspCLt hsCL hstkCK hckK,
        by rw [hspCN, hkCN, sp_p1 hspCLt hsCL, hstkCP, List.range_succ, List.map_append,
             List.append_assoc]; simp only [List.map_cons, List.map_nil, zext32_toNat,
             UInt32.toNat_toBitVec]; rfl⟩
  · have hkEq : kC.toNat = nr.a1.toNat :=
      Nat.le_antisymm hkLe (by rwa [hfNr.2.1, UInt32.toNat_toBitVec] at hkGeB)
    have hspCF : spC.toNat = sp1Bv.toNat + nr.a1.toNat := by rw [hspCEq, hkEq]
    rw [hspCF] at hstkCK hstkCP; rw [hkEq] at hstkCP; fsteps_straight; apply hJs3; rw [hspCF]
    exact lstate_pool htL hnr harP ha1Ge2 hpb hspPLe haL hsCL hmC haccB
      hstkCK hstkCP hpop hopCase.1 fun hasNe => by
        rcases hopCase.2 hasNe with ⟨htI, ho⟩ | ⟨htR, ho⟩
        · exact Or.inl ⟨htI, ho, (htNr.2.2.2 harP).1 ho⟩
        · exact Or.inr ⟨htR, ho, (htNr.2.2.2 harP).2 ho⟩

end LinAccNodeHelpers
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
