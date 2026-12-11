/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPairLemmas
import LeanQbe.T.Arm64.Regs
meta import Lean.Elab.Tactic

/-!
# Multi-Directive Block Soundness (`IselPairLemmas2`)

Proves full omnisemantics equivalence and purity of `pairBlock?` (`pairBlock_effects_iff`,
`pairBlock_isPureDir`), covering bounded `k ≤ 6` commuting windows (`pairWindow?`), duplicate
indexed-address CSE + pairing (`pairDupAddIdx?`), and out-of-range struct-cluster anchoring
Modes 3A/3B/3C (`pairAnchorCluster?`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T

section OpInterpNoRealize

open Lean Meta Elab Tactic

private meta def opWhnf (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := true, proj := .yes })
    (whnfCore e)

private meta def opUnfoldConst? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  let env ← getEnv
  let some ci := env.find? nm | return none
  let some val := ci.value? | return none
  return some ((val.instantiateLevelParams ci.levelParams fn.constLevels!).betaRev e.getAppRevArgs)

private meta def opHasCtorArg (args : Array Lean.Expr) : MetaM Bool := do
  for a in args do
    if (← isConstructorApp (← opWhnf a)) then
      return true
  return false

private meta def opReduceStep (e : Lean.Expr) : MetaM Lean.TransformStep := do
  if !(e.isAppOf ``Operation.interp) then return .continue
  if !(← opHasCtorArg e.getAppArgs) then return .continue
  let base := (``Operation.interp).toString
  let mut cur := e
  for _ in [:8] do
    let some nm := cur.getAppFn.constName? | break
    let s := nm.toString
    if nm == ``Operation.interp || s == base ++ ".match_3" then
      let some u ← opUnfoldConst? cur | break
      cur ← opWhnf u
    else if s.contains "_sparseCasesOn_" then
      cur ← whnf cur
    else
      break
  return .visit cur

private meta def dsimpOpInterpTac : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let tgt' ← Meta.transform (m := MetaM) tgt (pre := opReduceStep)
    if tgt' != tgt then
      replaceMainGoal [← g.replaceTargetDefEq tgt']

end OpInterpNoRealize

local syntax "dsimp_op_interp" : tactic
local elab_rules : tactic
  | `(tactic| dsimp_op_interp) => dsimpOpInterpTac

private theorem opt_none_ne_some {α : Type} {P : Prop} {x : α} (h : (none : Option α) = some x) :
    P := nomatch h

private theorem bool_false_ne_true {P : Prop} (h : false = true) : P := nomatch h

private theorem ite_some_eq {α : Type} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ x = y :=
  if hp : P then ⟨hp, Option.some.inj (by rwa [ite_eq_left hp] at h)⟩
  else opt_none_ne_some (by rwa [ite_eq_right hp] at h)

private theorem ite_opt_eq_some {α : Type} {P : Prop} [Decidable P] {o : Option α} {y : α}
    (h : (if P then o else none) = some y) : P ∧ o = some y :=
  if hp : P then ⟨hp, by rwa [ite_eq_left hp] at h⟩
  else opt_none_ne_some (by rwa [ite_eq_right hp] at h)

private theorem ite_elim_eq {α : Type} {P : Prop} [Decidable P] {a b y : α}
    (h : (if P then a else b) = y) : (P ∧ a = y) ∨ (¬P ∧ b = y) :=
  if hp : P then .inl ⟨hp, by rwa [ite_eq_left hp] at h⟩
  else .inr ⟨hp, by rwa [ite_eq_right hp] at h⟩

/-! ## 1. Commuting Scan & `pairWindow?` Soundness -/

/-- Convert a `PairMemPair` back into its `LDP`/`STP` directive. -/
public abbrev PairMemPair.toDir : PairMemPair → Directive
  | .stp w s1 s2 b o => .instr ⟨w, .STP s1 s2 (mkUnindexedImm b o)⟩
  | .ldp w r1 r2 b o => .instr ⟨w, .LDP r1 r2 (mkUnindexedImm b o)⟩

private theorem ne_of_bne_xreg {a b : XReg} (h : (a != b) = true) : a ≠ b := fun e => by
  subst e; cases a <;> cases h

private theorem ne_of_bne_optXReg {a b : Option XReg} (h : (a != b) = true) : a ≠ b := fun e => by
  subst e; cases a with | none => cases h | some x => cases x <;> cases h

private theorem ne_of_bne_regOrSp {a b : RegOrSp .W64} (h : (a != b) = true) : a ≠ b := fun e => by
  subst e; rcases a with ⟨x, _⟩; cases x with | SP => cases h | reg r => cases r <;> cases h

private theorem eq_of_beq_xreg {a b : XReg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem eq_of_beq_memExt {a b : MemExtendAmount} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem beq_self_regOrSp (b : RegOrSp .W64) : (b == b) = true := by
  rcases b with ⟨x, _⟩; cases x with | SP => rfl | reg r => cases r <;> rfl

private theorem getRegOrSp64_setRegOrZr_of_not_in {w : RegWidth} (regs : Reg64s)
    (dst : RegOrZr w) (v : w.type) (rds : List XRegOrSp) (hnr : zrInReads dst rds = false) :
    ∀ r ∈ rds, (regs.setRegOrZr dst v).getRegOrSp64 r = regs.getRegOrSp64 r := by
  intro r hr
  rcases dst with ⟨bx, _⟩
  cases bx with
  | XZR => cases w <;> rfl
  | reg rx =>
    have hnot : XRegOrSp.reg rx ∉ rds :=
      not_mem_of_contains_xregOrSp_false hnr
    have hne : r ≠ .reg rx := fun he => hnot (he ▸ hr)
    cases w with
    | W64 => exact getRegOrSp64_setXReg_of_ne regs r rx v hne
    | W32 => exact getRegOrSp64_setXReg_of_ne regs r rx (v.zeroExtend 64) hne

private theorem cand_comm_alu_iff [Kraken.Labels] {c : PairCand} {d : Directive}
    {rds : List XRegOrSp} {wr? : Option XReg} (ha : aluRW? d = some (rds, wr?))
    (hcond : (match c with
      | .store _ src base _ =>
        !optXRegConflictsBase wr? base && !optXRegConflictsZr wr? src
      | .load _ dst base _ =>
        !optXRegConflictsBase wr? base && !optXRegConflictsZr wr? dst && !zrInReads dst rds) = true)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    (c.toDir.interp s p (fun s' => d.interp s' p next jmp) jmp).All post ↔
      (d.interp s p (fun s' => c.toDir.interp s' p next jmp) jmp).All post := by
  obtain ⟨sp⟩ := aluRW_step ha
  cases c with
  | store w src b o =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨hnb, hns⟩
    dsimp only [PairCand.toDir]
    rw [str_unindexed_all_iff, sp.interp_iff, sp.interp_iff, str_unindexed_all_iff]
    rw [sp.dmem_eq, sp.dmem_upd, sp.sp_eq,
      aluSpec_getRegOrSp sp s b hnb, aluSpec_getRegOrZr sp s src hns]
  | load w dst b o =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨hnb, hnd⟩, hnr⟩
    dsimp only [PairCand.toDir]
    rw [ldr_unindexed_all_iff, sp.interp_iff, ldr_unindexed_all_iff]
    have hcomm : ∀ v : w.type,
        sp.step { s with regs := s.regs.setRegOrZr dst v } =
          { sp.step s with regs := (sp.step s).regs.setRegOrZr dst v } :=
      fun v => aluSpec_comm_setRegOrZr sp s dst v hnr hnd
    simp only [sp.interp_iff, sp.dmem_eq, sp.sp_eq, aluSpec_getRegOrSp sp s b hnb, hcomm]

private theorem cand_comm_cand_iff [Kraken.Labels] {c1 c2 : PairCand}
    (hcond : (match c1, c2 with
      | .load _ r1 b1 _, .load _ r2 b2 _ =>
        !regOrZrConflictsBase r1 b2 && !regOrZrConflictsBase r2 b1 && !regOrZrConflictsReg r1 r2
      | .store w1 _ b1 o1, .store w2 _ b2 o2 =>
        decide (b1 = b2) && offDisjoint o1 w1 o2 w2
      | .store w1 s1 b1 o1, .load w2 r2 b2 o2 =>
        decide (b1 = b2) && offDisjoint o1 w1 o2 w2 &&
          !regOrZrConflictsBase r2 b1 && !regOrZrConflictsReg r2 s1
      | .load w1 r1 b1 o1, .store w2 s2 b2 o2 =>
        decide (b1 = b2) && offDisjoint o1 w1 o2 w2 &&
          !regOrZrConflictsBase r1 b2 && !regOrZrConflictsReg r1 s2) = true)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    (c1.toDir.interp s p (fun s' => c2.toDir.interp s' p next jmp) jmp).All post ↔
      (c2.toDir.interp s p (fun s' => c1.toDir.interp s' p next jmp) jmp).All post := by
  cases c1 with
  | load w1 r1 b1 o1 =>
    cases c2 with
    | load w2 r2 b2 o2 =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨h1, h2⟩, h12⟩
      dsimp only [PairCand.toDir]
      rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
      simp only [ldr_unindexed_all_iff, sp_setRegOrZr,
        getRegOrSp_setRegOrZr_of_noConflict _ _ _ _ h1,
        getRegOrSp_setRegOrZr_of_noConflict _ _ _ _ h2]
      have hcomm : ∀ v1 v2,
          (s.regs.setRegOrZr r1 v1).setRegOrZr r2 v2 =
            (s.regs.setRegOrZr r2 v2).setRegOrZr r1 v1 :=
        fun v1 v2 => setRegOrZr_comm_any s.regs r1 r2 v1 v2 h12
      constructor
      · rintro ⟨hsp1, i1, hi1, hsp2, i2, hi2, hp⟩
        exact ⟨hsp2, i2, hi2, hsp1, i1, hi1, by rwa [← hcomm]⟩
      · rintro ⟨hsp2, i2, hi2, hsp1, i1, hi1, hp⟩
        exact ⟨hsp1, i1, hi1, hsp2, i2, hi2, by rwa [hcomm]⟩
    | store w2 s2 b2 o2 =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨rfl, hoff⟩, hnb⟩, hns⟩
      have hdisj : ∀ i < (w1 : MemWidth).bytes, ∀ j < (w2 : MemWidth).bytes,
          BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o1.toInt) + BitVec.ofNat 64 i ≠
          BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o2.toInt) + BitVec.ofNat 64 j :=
        fun _ hi _ hj => offDisjoint_addr_ne hoff (s.regs.getRegOrSp b1) hi hj
      have hload := mem_loadInt_storeInt_disjoint s.dmem _ _
        (fun i hi j hj => (hdisj j hj i hi).symm) (s.regs.getRegOrZr s2).toInt
      dsimp only [PairCand.toDir]
      rw [ldr_unindexed_all_iff, str_unindexed_all_iff]
      simp only [str_unindexed_all_iff, ldr_unindexed_all_iff, sp_setRegOrZr,
        getRegOrSp_setRegOrZr_of_noConflict _ _ _ _ hnb,
        getRegOrZr_setRegOrZr_of_noConflict _ _ _ _ hns, hload]
      constructor
      · rintro ⟨hsp, i1, hi1, _, h2, hp⟩; exact ⟨hsp, h2, hsp, i1, hi1, hp⟩
      · rintro ⟨hsp, h2, _, i1, hi1, hp⟩; exact ⟨hsp, i1, hi1, hsp, h2, hp⟩
  | store w1 s1 b1 o1 =>
    cases c2 with
    | store w2 s2 b2 o2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨rfl, hoff⟩
      have hdisj : ∀ i < (w1 : MemWidth).bytes, ∀ j < (w2 : MemWidth).bytes,
          BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o1.toInt) + BitVec.ofNat 64 i ≠
          BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o2.toInt) + BitVec.ofNat 64 j :=
        fun _ hi _ hj => offDisjoint_addr_ne hoff (s.regs.getRegOrSp b1) hi hj
      have hl1 := mem_loadInt_storeInt_disjoint s.dmem _ _ hdisj (s.regs.getRegOrZr s1).toInt
      have hl2 := mem_loadInt_storeInt_disjoint s.dmem _ _
        (fun i hi j hj => (hdisj j hj i hi).symm) (s.regs.getRegOrZr s2).toInt
      have hmc := mem_storeInt_comm_disjoint s.dmem _ _ hdisj
        (s.regs.getRegOrZr s1).toInt (s.regs.getRegOrZr s2).toInt
      dsimp only [PairCand.toDir]
      rw [str_unindexed_all_iff, str_unindexed_all_iff]
      simp only [str_unindexed_all_iff, hl1, hl2, hmc]
      constructor
      · rintro ⟨hsp, h1, _, h2, hp⟩; exact ⟨hsp, h2, hsp, h1, hp⟩
      · rintro ⟨hsp, h2, _, h1, hp⟩; exact ⟨hsp, h1, hsp, h2, hp⟩
    | load w2 r2 b2 o2 =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨rfl, hoff⟩, hnb⟩, hns⟩
      have hdisj : ∀ i < (w1 : MemWidth).bytes, ∀ j < (w2 : MemWidth).bytes,
          BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o1.toInt) + BitVec.ofNat 64 i ≠
          BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o2.toInt) + BitVec.ofNat 64 j :=
        fun _ hi _ hj => offDisjoint_addr_ne hoff (s.regs.getRegOrSp b1) hi hj
      have hload := mem_loadInt_storeInt_disjoint s.dmem _ _ hdisj (s.regs.getRegOrZr s1).toInt
      dsimp only [PairCand.toDir]
      rw [str_unindexed_all_iff, ldr_unindexed_all_iff]
      simp only [ldr_unindexed_all_iff, str_unindexed_all_iff, sp_setRegOrZr,
        getRegOrSp_setRegOrZr_of_noConflict _ _ _ _ hnb,
        getRegOrZr_setRegOrZr_of_noConflict _ _ _ _ hns, hload]
      constructor
      · rintro ⟨hsp, h1, _, i2, hi2, hp⟩; exact ⟨hsp, i2, hi2, hsp, h1, hp⟩
      · rintro ⟨hsp, i2, hi2, _, h1, hp⟩; exact ⟨hsp, h1, hsp, i2, hi2, hp⟩

private theorem cand_comm_pairMem_iff [Kraken.Labels] {c : PairCand} {pm : PairMemPair}
    (hcond : (match c, pm with
      | .load _ r1 b1 _, .ldp _ t1 t2 b2 _ =>
        !regOrZrConflictsBase r1 b2 && !regOrZrConflictsBase t1 b1 &&
        !regOrZrConflictsBase t2 b1 && !regOrZrConflictsReg r1 t1 &&
        !regOrZrConflictsReg r1 t2
      | .store w1 _ b1 o1, .stp w2 _ _ b2 o2 =>
        decide (b1 = b2) &&
          offDisjointBytes o1 (regWidthScale w1).toNat o2 (2 * (regWidthScale w2).toNat)
      | .store w1 s1 b1 o1, .ldp w2 t1 t2 b2 o2 =>
        decide (b1 = b2) &&
          offDisjointBytes o1 (regWidthScale w1).toNat o2 (2 * (regWidthScale w2).toNat) &&
          !regOrZrConflictsBase t1 b1 && !regOrZrConflictsBase t2 b1 &&
          !regOrZrConflictsReg t1 s1 && !regOrZrConflictsReg t2 s1
      | .load w1 r1 b1 o1, .stp w2 s1 s2 b2 o2 =>
        decide (b1 = b2) &&
          offDisjointBytes o1 (regWidthScale w1).toNat o2 (2 * (regWidthScale w2).toNat) &&
          !regOrZrConflictsBase r1 b2 && !regOrZrConflictsReg r1 s1 &&
          !regOrZrConflictsReg r1 s2) = true)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    (c.toDir.interp s p (fun s' => pm.toDir.interp s' p next jmp) jmp).All post ↔
      (pm.toDir.interp s p (fun s' => c.toDir.interp s' p next jmp) jmp).All post := by
  cases c with
  | load w1 r1 b1 o1 =>
    cases pm with
    | ldp w2 t1 t2 b2 o2 =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨⟨hb2, ht1b⟩, ht2b⟩, hr1⟩, hr2⟩
      dsimp only [PairCand.toDir, PairMemPair.toDir]
      rw [ldr_unindexed_all_iff, ldp_unindexed_all_iff]
      simp only [ldp_unindexed_all_iff, ldr_unindexed_all_iff, sp_setRegOrZr,
        getRegOrSp_setRegOrZr_of_noConflict _ _ _ _ hb2,
        getRegOrSp_setRegOrZr_of_noConflict _ _ _ _ ht1b,
        getRegOrSp_setRegOrZr_of_noConflict _ _ _ _ ht2b]
      have hcomm : ∀ v1 vt1 vt2,
          ((s.regs.setRegOrZr r1 v1).setRegOrZr t1 vt1).setRegOrZr t2 vt2 =
            ((s.regs.setRegOrZr t1 vt1).setRegOrZr t2 vt2).setRegOrZr r1 v1 := by
        intro v1 vt1 vt2
        rw [setRegOrZr_comm_any s.regs r1 t1 v1 vt1 hr1,
          setRegOrZr_comm_any _ r1 t2 v1 vt2 hr2]
      constructor
      · rintro ⟨hsp1, i1, hi1, hsp2, j1, hj1, j2, hj2, hp⟩
        exact ⟨hsp2, j1, hj1, j2, hj2, hsp1, i1, hi1, by rwa [← hcomm]⟩
      · rintro ⟨hsp2, j1, hj1, j2, hj2, hsp1, i1, hi1, hp⟩
        exact ⟨hsp1, i1, hi1, hsp2, j1, hj1, j2, hj2, by rwa [hcomm]⟩
    | stp w2 s1 s2 b2 o2 =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨rfl, hoff⟩, hnb⟩, hs1⟩, hs2⟩
      obtain ⟨hd1, hd2⟩ := offDisjointBytes_pair_disj hoff (s.regs.getRegOrSp b1)
      have hl2 := mem_loadInt_storeInt_disjoint
        (Mem.storeInt s.dmem (BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o2.toInt))
          (w2 : MemWidth).bytes (s.regs.getRegOrZr s1).toInt)
        _ _ (fun i hi j hj => (hd2 j hj i hi).symm) (s.regs.getRegOrZr s2).toInt
      have hl1 := mem_loadInt_storeInt_disjoint s.dmem _ _
        (fun i hi j hj => (hd1 j hj i hi).symm) (s.regs.getRegOrZr s1).toInt
      dsimp only [PairCand.toDir, PairMemPair.toDir]
      rw [ldr_unindexed_all_iff, stp_unindexed_all_iff]
      simp only [stp_unindexed_all_iff, ldr_unindexed_all_iff, sp_setRegOrZr,
        getRegOrSp_setRegOrZr_of_noConflict _ _ _ _ hnb,
        getRegOrZr_setRegOrZr_of_noConflict _ _ _ _ hs1,
        getRegOrZr_setRegOrZr_of_noConflict _ _ _ _ hs2, hl2, hl1]
      constructor
      · rintro ⟨hsp, i1, hi1, _, ha1, ha2, hp⟩; exact ⟨hsp, ha1, ha2, hsp, i1, hi1, hp⟩
      · rintro ⟨hsp, ha1, ha2, _, i1, hi1, hp⟩; exact ⟨hsp, i1, hi1, hsp, ha1, ha2, hp⟩
  | store w1 s1 b1 o1 =>
    cases pm with
    | stp w2 t1 t2 b2 o2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨rfl, hoff⟩
      obtain ⟨hd1, hd2⟩ := offDisjointBytes_pair_disj hoff (s.regs.getRegOrSp b1)
      let a1 := BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o1.toInt)
      let a2 := BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o2.toInt)
      let v1 := (s.regs.getRegOrZr s1).toInt
      let vt1 := (s.regs.getRegOrZr t1).toInt
      let vt2 := (s.regs.getRegOrZr t2).toInt
      have hcomm1 : Mem.storeInt (Mem.storeInt s.dmem a1 (w1 : MemWidth).bytes v1)
          a2 (w2 : MemWidth).bytes vt1 =
        Mem.storeInt (Mem.storeInt s.dmem a2 (w2 : MemWidth).bytes vt1)
          a1 (w1 : MemWidth).bytes v1 :=
        mem_storeInt_comm_disjoint s.dmem a1 a2 hd1 v1 vt1
      have hcomm2 :
          Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem a2 (w2 : MemWidth).bytes vt1)
              a1 (w1 : MemWidth).bytes v1) (a2 + w2.bytesv) (w2 : MemWidth).bytes vt2 =
          Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem a2 (w2 : MemWidth).bytes vt1)
              (a2 + w2.bytesv) (w2 : MemWidth).bytes vt2) a1 (w1 : MemWidth).bytes v1 :=
        mem_storeInt_comm_disjoint _ a1 (a2 + w2.bytesv) hd2 v1 vt2
      have hla2 : Mem.loadInt (Mem.storeInt s.dmem a1 (w1 : MemWidth).bytes v1)
          a2 (w2 : MemWidth).bytes = Mem.loadInt s.dmem a2 (w2 : MemWidth).bytes :=
        mem_loadInt_storeInt_disjoint s.dmem a1 a2 hd1 v1
      have hlb2 : Mem.loadInt (Mem.storeInt (Mem.storeInt s.dmem a2 (w2 : MemWidth).bytes vt1)
            a1 (w1 : MemWidth).bytes v1) (a2 + w2.bytesv) (w2 : MemWidth).bytes =
          Mem.loadInt (Mem.storeInt s.dmem a2 (w2 : MemWidth).bytes vt1)
            (a2 + w2.bytesv) (w2 : MemWidth).bytes :=
        mem_loadInt_storeInt_disjoint _ a1 (a2 + w2.bytesv) hd2 v1
      have hlc1 : Mem.loadInt (Mem.storeInt (Mem.storeInt s.dmem a2 (w2 : MemWidth).bytes vt1)
            (a2 + w2.bytesv) (w2 : MemWidth).bytes vt2) a1 (w1 : MemWidth).bytes =
          Mem.loadInt s.dmem a1 (w1 : MemWidth).bytes := by
        rw [mem_loadInt_storeInt_disjoint _ _ a1 (fun i hi j hj => (hd2 j hj i hi).symm),
          mem_loadInt_storeInt_disjoint _ _ a1 (fun i hi j hj => (hd1 j hj i hi).symm)]
      dsimp only [PairCand.toDir, PairMemPair.toDir]
      rw [str_unindexed_all_iff, stp_unindexed_all_iff]
      simp only [stp_unindexed_all_iff, str_unindexed_all_iff]
      dsimp only [a1, a2, v1, vt1, vt2] at hcomm1 hcomm2 hla2 hlb2 hlc1
      rw [hcomm1, hcomm2, hla2, hlb2, hlc1]
      constructor
      · rintro ⟨hsp, h1, _, h2, h3, hp⟩; exact ⟨hsp, h2, h3, hsp, h1, hp⟩
      · rintro ⟨hsp, h2, h3, _, h1, hp⟩; exact ⟨hsp, h1, hsp, h2, h3, hp⟩
    | ldp w2 t1 t2 b2 o2 =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨rfl, hoff⟩, ht1b⟩, ht2b⟩, ht1s⟩, ht2s⟩
      obtain ⟨hd1, hd2⟩ := offDisjointBytes_pair_disj hoff (s.regs.getRegOrSp b1)
      have hl1 := mem_loadInt_storeInt_disjoint s.dmem _ _ hd1 (s.regs.getRegOrZr s1).toInt
      have hl2 := mem_loadInt_storeInt_disjoint s.dmem _ _ hd2 (s.regs.getRegOrZr s1).toInt
      dsimp only [PairCand.toDir, PairMemPair.toDir]
      rw [str_unindexed_all_iff, ldp_unindexed_all_iff]
      simp only [ldp_unindexed_all_iff, str_unindexed_all_iff, sp_setRegOrZr,
        getRegOrSp_setRegOrZr_of_noConflict _ _ _ _ ht1b,
        getRegOrSp_setRegOrZr_of_noConflict _ _ _ _ ht2b,
        getRegOrZr_setRegOrZr_of_noConflict _ _ _ _ ht1s,
        getRegOrZr_setRegOrZr_of_noConflict _ _ _ _ ht2s, hl1, hl2]
      constructor
      · rintro ⟨hsp, h1, _, i1, hi1, i2, hi2, hp⟩; exact ⟨hsp, i1, hi1, i2, hi2, hsp, h1, hp⟩
      · rintro ⟨hsp, i1, hi1, i2, hi2, _, h1, hp⟩; exact ⟨hsp, h1, hsp, i1, hi1, i2, hi2, hp⟩

private theorem cand_comm_otherLoad_iff [Kraken.Labels] {w : RegWidth} {r1 : RegOrZr w}
    {b1 : RegOrSp .W64} {o1 : Int64} {d : Directive} {rds : List XRegOrSp} {wr? : Option XReg}
    (ho : otherLoadRW? d = some (rds, wr?))
    (hnr : zrInReads r1 rds = false)
    (hnb : optXRegConflictsBase wr? b1 = false)
    (hnd : optXRegConflictsZr wr? r1 = false)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    ((PairCand.load w r1 b1 o1).toDir.interp s p (fun s' => d.interp s' p next jmp) jmp).All post ↔
      (d.interp s p (fun s' =>
        (PairCand.load w r1 b1 o1).toDir.interp s' p next jmp) jmp).All post := by
  obtain ⟨sp⟩ := otherLoadRW_step ho
  dsimp only [PairCand.toDir]
  rw [ldr_unindexed_all_iff, sp.interp_iff]
  simp only [sp.interp_iff, ldr_unindexed_all_iff]
  have hspL : ∀ v, sp.checkSp (s.regs.setRegOrZr r1 v) ↔ sp.checkSp s.regs :=
    fun v => sp.sp_dep _ _ (sp_setRegOrZr s.regs r1 v)
  have haddrL : ∀ v, sp.addrFn (s.regs.setRegOrZr r1 v) = sp.addrFn s.regs :=
    fun v => sp.addr_congr _ _ (getRegOrSp64_setRegOrZr_of_not_in s.regs r1 v rds hnr)
  cases wr? with
  | none =>
    simp only [hspL, haddrL]
    constructor
    · rintro ⟨hsp1, i1, hi1, hsp2, i2, hi2, hp⟩; exact ⟨hsp2, i2, hi2, hsp1, i1, hi1, hp⟩
    · rintro ⟨hsp2, i2, hi2, hsp1, i1, hi1, hp⟩; exact ⟨hsp1, i1, hi1, hsp2, i2, hi2, hp⟩
  | some rd =>
    have hneb : b1 ≠ .low (.reg rd) .W64 := by
      rcases b1 with ⟨by1, _⟩; cases by1 with
      | SP => exact fun he => nomatch he
      | reg ry =>
        exact fun he => of_decide_eq_false hnb (by cases he; rfl)
    have hncr : regOrZrConflictsBase r1 (.low (.reg rd) .W64) = false := by
      rcases r1 with ⟨rx, _⟩; cases rx with
      | XZR => rfl
      | reg x => exact decide_eq_false (Ne.symm (of_decide_eq_false hnd))
    simp only [hspL, haddrL, wr, Reg64s.SP_setXReg,
      getRegOrSp_setXReg_of_ne _ _ _ _ hneb]
    have hcomm : ∀ v1 v2,
        (s.regs.setRegOrZr r1 v1).setXReg rd v2 = (s.regs.setXReg rd v2).setRegOrZr r1 v1 :=
      fun v1 v2 => setXReg_setRegOrZr_comm s.regs r1 rd v1 v2 hncr
    constructor
    · rintro ⟨hsp1, i1, hi1, hsp2, i2, hi2, hp⟩
      exact ⟨hsp2, i2, hi2, hsp1, i1, hi1, by rwa [← hcomm]⟩
    · rintro ⟨hsp2, i2, hi2, hsp1, i1, hi1, hp⟩
      exact ⟨hsp1, i1, hi1, hsp2, i2, hi2, by rwa [hcomm]⟩

public theorem dirCommutesWithCand_effects_iff [Kraken.Labels] {c : PairCand} {d : Directive}
    (h : dirCommutesWithCand c d = true) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (c.toDir.interp s p (fun s' => d.interp s' p next jmp) jmp).All post ↔
      (d.interp s p (fun s' => c.toDir.interp s' p next jmp) jmp).All post := by
  delta dirCommutesWithCand at h
  cases ha : aluRW? d with
  | some p1 =>
    rcases p1 with ⟨rds, wr?⟩
    rw [ha] at h
    exact cand_comm_alu_iff ha h s p next jmp post
  | none =>
    rw [ha] at h
    cases hc2 : pairCand? d with
    | some c2 =>
      rw [hc2] at h
      rw [pairCand_toDir hc2]
      exact cand_comm_cand_iff h s p next jmp post
    | none =>
      rw [hc2] at h
      cases hp2 : pairMemPair? d with
      | some pm =>
        rw [hp2] at h
        rw [show d = pm.toDir from by rw [pairMemPair_toDir hp2]; cases pm <;> rfl]
        exact cand_comm_pairMem_iff h s p next jmp post
      | none =>
        rw [hp2] at h
        cases c with
        | store _ _ _ _ => exact bool_false_ne_true h
        | load w r1 b1 o1 =>
          cases ho : otherLoadRW? d with
          | none => rw [ho] at h; exact bool_false_ne_true h
          | some p3 =>
            rcases p3 with ⟨rds, wr?⟩
            rw [ho] at h; dsimp only at h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
            exact cand_comm_otherLoad_iff ho h.1.1 h.1.2 h.2 s p next jmp post

public theorem pairCand_comm_list_iff [Kraken.Labels] {c : PairCand} {mid : List Directive}
    (h : ∀ d ∈ mid, dirCommutesWithCand c d = true) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList (c.toDir :: mid) s p next jmp).All post ↔
      (interpList (mid ++ [c.toDir]) s p next jmp).All post := by
  induction mid generalizing s with
  | nil => rfl
  | cons d rest ih =>
    have hd := h d List.mem_cons_self
    have hrest : ∀ x ∈ rest, dirCommutesWithCand c x = true :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append]
    dsimp only [interpList]
    rw [dirCommutesWithCand_effects_iff hd s p _ jmp post]
    exact isPureDir_all_iff (dirCommutesWithCand_isPureDir hd) s p p _ _ jmp jmp post post
      fun s' => ih hrest s'

public theorem pairGapSplit_effects_iff [Kraken.Labels] {orig : List Directive} {sink : Bool}
    {dp : Directive} {mid : List Directive} (h : pairGapSplit? orig = some (sink, dp, mid))
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    (interpList orig s p next jmp).All post ↔
      (interpList (if sink then dp :: mid else mid ++ [dp]) s p next jmp).All post := by
  delta pairGapSplit? at h
  obtain ⟨_, h⟩ := ite_opt_eq_some h
  cases orig with
  | nil => exact opt_none_ne_some h
  | cons d1 tail =>
    dsimp only at h
    cases hrev : tail.reverse with
    | nil => rw [hrev] at h; exact opt_none_ne_some h
    | cons d2 midRev =>
      have htail : tail = midRev.reverse ++ [d2] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_cons] using this
      rw [hrev] at h; dsimp only at h
      cases hc1 : pairCand? d1 with
      | none => rw [hc1] at h; exact opt_none_ne_some h
      | some c1 =>
        rw [hc1] at h
        cases hc2 : pairCand? d2 with
        | none => rw [hc2] at h; exact opt_none_ne_some h
        | some c2 =>
          rw [hc2] at h
          cases hs : pairStep? d1 d2 with
          | none => rw [hs] at h; exact opt_none_ne_some h
          | some dp' =>
            rw [hs] at h; dsimp only at h
            have hd1 := pairCand_toDir hc1
            have hd2 := pairCand_toDir hc2
            rcases ite_elim_eq h with ⟨hall, h'⟩ | ⟨_, h'⟩
            · rcases Prod.mk.inj (Option.some.inj h') with ⟨hsink, h2⟩
              rcases Prod.mk.inj h2 with ⟨hdp, hmeq⟩
              subst hsink hdp hmeq
              rw [htail]; simp only [↓reduceIte]; dsimp only [interpList]
              have hmid : ∀ x ∈ midRev.reverse, dirCommutesWithCand c2 x = true :=
                fun x hx => List.all_eq_true.mp hall x hx
              rw [isPureDir_all_iff (pairCand_isPureDir hc1) s p p
                (fun s1 => interpList (midRev.reverse ++ [d2]) s1 p next jmp)
                (fun s1 => interpList (d2 :: midRev.reverse) s1 p next jmp)
                jmp jmp post post fun s1 => by
                  rw [hd2]
                  exact (pairCand_comm_list_iff hmid s1 p next jmp post).symm]
              dsimp only [interpList]
              exact pairStep_effects_iff hs p p p s _ jmp jmp jmp post
            · obtain ⟨hall, h''⟩ := ite_some_eq h'
              rcases Prod.mk.inj h'' with ⟨hsink, h2⟩
              rcases Prod.mk.inj h2 with ⟨hdp, hmeq⟩
              subst hsink hdp hmeq
              rw [htail]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hmid : ∀ x ∈ midRev.reverse, dirCommutesWithCand c1 x = true :=
                fun x hx => List.all_eq_true.mp hall x hx
              have hmp : ∀ x ∈ midRev.reverse, isPureDir x = true :=
                fun x hx => dirCommutesWithCand_isPureDir (hmid x hx)
              rw [show d1 :: (midRev.reverse ++ [d2]) = (d1 :: midRev.reverse) ++ [d2] from rfl]
              rw [interpList_append_all_iff (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hm
                · exact pairCand_isPureDir hc1
                · exact hmp x hm)]
              rw [hd1, pairCand_comm_list_iff hmid, ← hd1]
              rw [interpList_append_all_iff hmp, interpList_append_all_iff hmp]
              exact interpList_all_congr hmp s p p _ _ jmp jmp post post fun s1 => by
                dsimp only [interpList]
                exact pairStep_effects_iff hs p p p s1 next jmp jmp jmp post

public theorem pairLocalAux_effects_iff [Kraken.Labels] (fuel : Nat) (ds : List Directive)
    (hp : ∀ d ∈ ds, isPureDir d = true) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList ds s p next jmp).All post ↔
      (interpList (pairLocalAux fuel ds) s p next jmp).All post := by
  induction fuel generalizing ds s next with
  | zero => rfl
  | succ fuel ih =>
    match ds with
    | [] => rfl
    | [_] => rfl
    | d1 :: d2 :: rest =>
      dsimp only [pairLocalAux]
      cases hs : pairStep? d1 d2 with
      | some dp =>
        dsimp only [interpList]
        rw [pairStep_effects_iff hs p p p s _ jmp jmp jmp post]
        exact isPureDir_all_iff (pairStep_dp_isPureDir hs) s p p _ _ jmp jmp post post fun s' =>
          ih rest
            (fun x hx => hp x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
            s' next
      | none =>
        dsimp only
        have hrec : (interpList (d1 :: d2 :: rest) s p next jmp).All post ↔
            (interpList (d1 :: pairLocalAux fuel (d2 :: rest)) s p next jmp).All post :=
          isPureDir_all_iff (hp d1 List.mem_cons_self) s p p _ _ jmp jmp post post fun s' =>
            ih (d2 :: rest) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) s' next
        cases hfl : findGapLen? (d1 :: d2 :: rest) with
        | none => exact hrec
        | some len =>
          dsimp only
          by_cases hlen : 3 ≤ len ∧ len ≤ (d1 :: d2 :: rest).length
          · rw [ite_eq_left hlen]
            cases hg : pairGapSplit? ((d1 :: d2 :: rest).take len) with
            | none => exact hrec
            | some q =>
              rcases q with ⟨sink, dp, mid⟩
              have hgp := pairGapSplit_isPureDir hg
              have htake : ∀ x ∈ (d1 :: d2 :: rest).take len, isPureDir x = true :=
                fun x hx => hp x (List.mem_of_mem_take hx)
              have hdrop : ∀ x ∈ (d1 :: d2 :: rest).drop len, isPureDir x = true :=
                fun x hx => hp x (List.mem_of_mem_drop hx)
              cases sink <;> dsimp only
              · have hsplit : (interpList (d1 :: d2 :: rest) s p next jmp).All post ↔
                    (interpList ((d1 :: d2 :: rest).take len ++ (d1 :: d2 :: rest).drop len)
                      s p next jmp).All post := by rw [List.take_append_drop]
                rw [hsplit, interpList_append_all_iff htake]
                rw [pairGapSplit_effects_iff hg]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [interpList_append_all_iff hgp.2]
                rw [List.append_assoc,
                  interpList_append_all_iff (pairLocalAux_isPureDir fuel mid hgp.2)]
                rw [← ih mid hgp.2]
                exact interpList_all_congr hgp.2 s p p _ _ jmp jmp post post fun s1 => by
                  simp only [List.singleton_append]; dsimp only [interpList]
                  exact isPureDir_all_iff hgp.1 s1 p p _ _ jmp jmp post post fun s2 =>
                    ih _ hdrop s2 next
              · have hsplit : (interpList (d1 :: d2 :: rest) s p next jmp).All post ↔
                    (interpList ((d1 :: d2 :: rest).take len ++ (d1 :: d2 :: rest).drop len)
                      s p next jmp).All post := by rw [List.take_append_drop]
                rw [hsplit, interpList_append_all_iff htake]
                rw [pairGapSplit_effects_iff hg]
                simp only [↓reduceIte]; dsimp only [interpList]
                exact isPureDir_all_iff hgp.1 s p p _ _ jmp jmp post post fun s1 => by
                  rw [← interpList_append_all_iff hgp.2]
                  exact ih (mid ++ (d1 :: d2 :: rest).drop len)
                    (fun x hx => (List.mem_append.mp hx).elim (hgp.2 x) (hdrop x))
                    s1 next
          · rw [ite_eq_right hlen]; exact hrec

public theorem pairLocal_effects_iff [Kraken.Labels] (ds : List Directive)
    (hp : ∀ d ∈ ds, isPureDir d = true) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList ds s p next jmp).All post ↔
      (interpList (pairLocal ds) s p next jmp).All post :=
  pairLocalAux_effects_iff ds.length ds hp s p next jmp post

public theorem pairLocal2_effects_iff [Kraken.Labels] (ds : List Directive)
    (hp : ∀ d ∈ ds, isPureDir d = true) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList ds s p next jmp).All post ↔
      (interpList (pairLocal2 ds) s p next jmp).All post := by
  rw [pairLocal_effects_iff ds hp,
    pairLocal_effects_iff (pairLocal ds) (pairLocal_isPureDir ds hp)]
  rfl

public theorem pairWindow_effects_iff [Kraken.Labels] {orig out : List Directive}
    (h : pairWindow? orig = some out) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList orig s p next jmp).All post ↔ (interpList out s p next jmp).All post := by
  delta pairWindow? at h
  obtain ⟨_, h⟩ := ite_opt_eq_some h
  cases orig with
  | nil => exact opt_none_ne_some h
  | cons d0 tail =>
    cases hrev : (d0 :: tail).reverse with
    | nil => simp at hrev
    | cons dLast initRev =>
      rw [hrev] at h; dsimp only at h
      obtain ⟨hcond, h'⟩ := ite_opt_eq_some h
      obtain ⟨_, rfl⟩ := ite_some_eq h'
      simp only [Bool.and_eq_true] at hcond
      have hp : ∀ d ∈ (d0 :: tail), isPureDir d = true :=
        fun d hd => isPureMidElem_isPureDir (List.all_eq_true.mp hcond.2 d hd)
      exact pairLocal2_effects_iff _ hp s p next jmp post

/-! ## 2. Duplicate Indexed-Address CSE (`pairDupAddIdx?`) Soundness -/

public theorem addIdxExpr_all_iff [Kraken.Labels] {d : Directive} {rd rb ri : XReg} {zext : Bool}
    {amt : MemExtendAmount} (h : addIdxExpr? d = some (rd, rb, ri, zext, amt))
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    (d.interp s p next jmp).All post ↔
      (next (wr s rd (idxAddrVal s.regs rb ri zext amt))).All post := by
  have hsh : ∀ (k : Nat) (rbv riv : BitVec 64),
      rbv + (riv <<< k) = BitVec.ofInt 64 (rbv.signed + (riv.unsigned <<< k)) := by
    intro k rbv riv
    rw [BitVec.signed, BitVec.unsigned, BitVec.ofInt_add, BitVec.ofInt_toInt]; congr 1
  have hsh0 : ∀ (rbv riv : BitVec 64),
      rbv + riv = BitVec.ofInt 64 (rbv.signed + riv.unsigned) := fun rbv riv => by
    simpa [BitVec.shiftLeft_zero] using hsh 0 rbv riv
  have hext : ∀ (rbv : BitVec 64) (off : Int),
      rbv + BitVec.ofInt 64 off = BitVec.ofInt 64 (rbv.signed + off) := fun rbv off => by
    rw [BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt]
  cases d with
  | label _ | byteArray _ | word _ _ => exact opt_none_ne_some h
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | @ADD_s w dst rn sr =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨bd⟩; cases bd with | XZR => exact opt_none_ne_some h | reg rdx =>
      rcases rn with ⟨bn⟩; cases bn with | XZR => exact opt_none_ne_some h | reg rbx =>
      rcases sr with ⟨⟨bi⟩, sh, sht⟩
      cases bi with | XZR => exact opt_none_ne_some h | reg rix =>
      cases sht with | LSR | ASR | ROR => exact opt_none_ne_some h | LSL =>
      rcases Option.map_eq_some_iff.mp h with ⟨a, ha, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hcases : (sh = 0 ∧ a = .E0) ∨ (sh = 1 ∧ a = .E1) ∨
          (sh = 2 ∧ a = .E2) ∨ (sh = 3 ∧ a = .E3) := by
        dsimp only [int64ToMemExt?] at ha
        rcases ite_elim_eq ha with ⟨h0, ha⟩ | ⟨_, ha⟩
        · exact .inl ⟨by simpa using h0, (Option.some.inj ha).symm⟩
        · rcases ite_elim_eq ha with ⟨h1, ha⟩ | ⟨_, ha⟩
          · exact .inr (.inl ⟨by simpa using h1, (Option.some.inj ha).symm⟩)
          · rcases ite_elim_eq ha with ⟨h2, ha⟩ | ⟨_, ha⟩
            · exact .inr (.inr (.inl ⟨by simpa using h2, (Option.some.inj ha).symm⟩))
            · obtain ⟨h3, rfl⟩ := ite_some_eq ha
              exact .inr (.inr (.inr ⟨by simpa using h3, rfl⟩))
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        dsimp only [_root_.Directive.interp, Instr.interp]
        dsimp_op_interp
        dsimp only [ShiftRegExpr.interp, MachineData.setRegOrZr, idxAddrVal, wr]
        simp only [Reg64s.setRegOrZr_reg64, Reg64s.getRegOrZr_reg64,
          Kraken.Effects.All, Bool.false_eq_true, ↓reduceIte]
      · rw [show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, hsh0]
      · rw [show (Int64.toInt 1).toNat = 1 from rfl, hsh]
      · rw [show (Int64.toInt 2).toNat = 2 from rfl, hsh]
      · rw [show (Int64.toInt 3).toNat = 3 from rfl, hsh]
    | @ADD_e w dst rn rhs =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨bd⟩; cases bd with | SP => exact opt_none_ne_some h | reg rdx =>
      rcases rn with ⟨bn⟩; cases bn with | SP => exact opt_none_ne_some h | reg rbx =>
      cases rhs with
      | imm _ => exact opt_none_ne_some h
      | ext ex =>
        rcases ex with ⟨⟨wx, ⟨bi⟩⟩, ⟨ety, eamt⟩⟩
        cases wx with | W64 => exact opt_none_ne_some h | W32 =>
        cases bi with | XZR => exact opt_none_ne_some h | reg rix =>
        cases ety with
        | UXTB | SXTB | UXTH | SXTH | SXTW | UXTX | SXTX => exact opt_none_ne_some h
        | UXTW =>
          rcases Option.map_eq_some_iff.mp h with ⟨a, ha, heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
          cases eamt <;> try exact opt_none_ne_some ha
          all_goals
            cases Option.some.inj ha
            dsimp only [_root_.Directive.interp, Instr.interp]
            dsimp_op_interp
            dsimp only [ExtOrImmReg.interp, ExtRegExpr.interp, BitVec.apply_extend,
              MachineData.setRegOrSp, Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits,
              MemWidth.bits, idxAddrVal, wr]
            simp only [Reg64s.setRegOrSp_reg64, Reg64s.getRegOrSp_reg64,
              Kraken.Effects.All, ↓reduceIte, hext]
    | _ => first | exact opt_none_ne_some h | (cases ‹RegWidth› <;> exact opt_none_ne_some h)

public theorem mkMov64_all_iff [Kraken.Labels] (rd rs : XReg) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    ((mkMov64 rd rs).interp s p next jmp).All post ↔
      (next (wr s rd (s.regs.getXReg rs).toBitVec)).All post := by
  dsimp only [mkMov64, _root_.Directive.interp, Instr.interp]
  dsimp_op_interp
  dsimp only [ShiftRegExpr.interp, MachineData.setRegOrZr, wr]
  simp only [Reg64s.setRegOrZr_reg64, Reg64s.getRegOrZr_reg64, Kraken.Effects.All]
  have hxzr : s.regs.getRegOrZr (.low .XZR .W64) = 0#64 := rfl
  rw [hxzr, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, BitVec.zero_or]

public theorem dirNoWriteReg_interp_inv [Kraken.Labels] {d : Directive} {xs : List XReg}
    (h : ∀ x ∈ xs, dirNoWriteReg d x = true) (hne : xs ≠ [])
    (s : MachineData) (p : Std.Rco Int64)
    (next1 next2 : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop)
    (hnext : ∀ s', (∀ x ∈ xs, s'.regs.getXReg x = s.regs.getXReg x) →
      ((next1 s').All post ↔ (next2 s').All post)) :
    (d.interp s p next1 jmp).All post ↔ (d.interp s p next2 jmp).All post := by
  delta dirNoWriteReg at h
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil xs hne
  have h0 := h x0 hx0
  cases ha : aluRW? d with
  | some p1 =>
    rcases p1 with ⟨rds, wr?⟩
    obtain ⟨sp⟩ := aluRW_step ha
    rw [sp.interp_iff, sp.interp_iff]
    refine hnext (sp.step s) fun x hx => sp.other_reg s x ?_
    have hdx := h x hx; rw [ha] at hdx
    exact ne_of_bne_optXReg hdx
  | none =>
    cases hc : pairCand? d with
    | some c =>
      rw [pairCand_toDir hc]
      cases c with
      | store w src b o =>
        dsimp only [PairCand.toDir]
        rw [str_unindexed_all_iff, str_unindexed_all_iff]
        have heq := hnext { s with dmem := (Mem.storeInt s.dmem
          (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
          (w : MemWidth).bytes (s.regs.getRegOrZr src).toInt) } (fun _ _ => rfl)
        rw [heq]
      | load w dst b o =>
        dsimp only [PairCand.toDir]
        rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
        have hpres : ∀ v x, x ∈ xs → (s.regs.setRegOrZr dst v).getXReg x = s.regs.getXReg x := by
          intro v x hx
          have hdx := h x hx
          rw [ha, hc] at hdx; dsimp only at hdx
          exact getXReg_setRegOrZr_of_noConflict s.regs dst x v (Bool.not_eq_true' _ |>.mp hdx)
        constructor
        · rintro ⟨h1, i, hi, hp⟩; exact ⟨h1, i, hi, (hnext _ (hpres _)).mp hp⟩
        · rintro ⟨h1, i, hi, hp⟩; exact ⟨h1, i, hi, (hnext _ (hpres _)).mpr hp⟩
    | none =>
      cases hpm : pairMemPair? d with
      | some pm =>
        rw [pairMemPair_toDir hpm]
        cases pm with
        | stp w s1 s2 b o =>
          dsimp only
          rw [stp_unindexed_all_iff, stp_unindexed_all_iff]
          have heq := hnext { s with dmem := (Mem.storeInt (Mem.storeInt s.dmem
            (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
            (w : MemWidth).bytes (s.regs.getRegOrZr s1).toInt)
            (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt) + w.bytesv)
            (w : MemWidth).bytes (s.regs.getRegOrZr s2).toInt) } (fun _ _ => rfl)
          rw [heq]
        | ldp w r1 r2 b o =>
          dsimp only
          rw [ldp_unindexed_all_iff, ldp_unindexed_all_iff]
          have hpres : ∀ v1 v2 x, x ∈ xs →
              ((s.regs.setRegOrZr r1 v1).setRegOrZr r2 v2).getXReg x = s.regs.getXReg x := by
            intro v1 v2 x hx
            have hdx := h x hx
            rw [ha, hc, hpm] at hdx; dsimp only at hdx
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdx
            rw [getXReg_setRegOrZr_of_noConflict _ r2 x v2 hdx.2,
              getXReg_setRegOrZr_of_noConflict _ r1 x v1 hdx.1]
          constructor
          · rintro ⟨h1, i1, hi1, i2, hi2, hp⟩
            exact ⟨h1, i1, hi1, i2, hi2, (hnext _ (hpres _ _)).mp hp⟩
          · rintro ⟨h1, i1, hi1, i2, hi2, hp⟩
            exact ⟨h1, i1, hi1, i2, hi2, (hnext _ (hpres _ _)).mpr hp⟩
      | none =>
        cases ho : otherLoadRW? d with
        | none => rw [ha, hc, hpm, ho] at h0; exact bool_false_ne_true h0
        | some p2 =>
          rcases p2 with ⟨rds, wr?⟩
          obtain ⟨sp⟩ := otherLoadRW_step ho
          rw [sp.interp_iff, sp.interp_iff]
          have hpres : ∀ v x, x ∈ xs →
              (match wr? with | some rd => wr s rd v | none => s).regs.getXReg x =
                s.regs.getXReg x := by
            intro v x hx
            cases wr? with
            | none => rfl
            | some rd =>
              have hdx := h x hx
              rw [ha, hc, hpm, ho] at hdx
              have hne' := ne_of_bne_optXReg hdx
              exact Reg64s.getXReg_setXReg_of_ne s.regs rd x v (fun e => hne' (e ▸ rfl))
          constructor
          · rintro ⟨h1, i, hi, hp⟩; exact ⟨h1, i, hi, (hnext _ (hpres _)).mp hp⟩
          · rintro ⟨h1, i, hi, hp⟩; exact ⟨h1, i, hi, (hnext _ (hpres _)).mpr hp⟩

private theorem interpList_noWrite_inv [Kraken.Labels] {ds : List Directive} {xs : List XReg}
    (h : ∀ d ∈ ds, ∀ x ∈ xs, dirNoWriteReg d x = true) (hne : xs ≠ [])
    (s : MachineData) (p : Std.Rco Int64)
    (next1 next2 : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop)
    (hnext : ∀ s', (∀ x ∈ xs, s'.regs.getXReg x = s.regs.getXReg x) →
      ((next1 s').All post ↔ (next2 s').All post)) :
    (interpList ds s p next1 jmp).All post ↔ (interpList ds s p next2 jmp).All post := by
  induction ds generalizing s with
  | nil => exact hnext s (fun _ _ => rfl)
  | cons d rest ih =>
    dsimp only [interpList]
    refine dirNoWriteReg_interp_inv (h d List.mem_cons_self) hne s p _ _ jmp post fun s1 h1 => ?_
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) s1 fun s2 h2 =>
      hnext s2 fun x hx => (h2 x hx).trans (h1 x hx)

private theorem setRegOrZr_setXReg_same_of_conflict {w : RegWidth} (regs : Reg64s)
    (dst : RegOrZr w) (x : XReg) (v1 : BitVec 64) (v2 : w.type)
    (hc : regOrZrConflictsBase dst (.low (.reg x) .W64) = true) :
    (regs.setXReg x v1).setRegOrZr dst v2 = regs.setRegOrZr dst v2 := by
  rcases dst with ⟨bx, _⟩
  cases bx with
  | XZR => exact bool_false_ne_true hc
  | reg r =>
    have hrx : r = x := of_decide_eq_true hc
    subst hrx
    cases w with
    | W64 => exact Reg64s.setXReg_setXReg_same regs r v1 v2
    | W32 => exact Reg64s.setXReg_setXReg_same regs r v1 (v2.zeroExtend 64)

public theorem pairDupAddIdx_effects_iff [Kraken.Labels] {orig out : List Directive}
    (h : pairDupAddIdx? orig = some out) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList orig s p next jmp).All post ↔ (interpList out s p next jmp).All post := by
  dsimp only [pairDupAddIdx?] at h
  split at h
  · cases orig with
    | nil => simp at h
    | cons dAdd1 rest =>
      cases hrev : rest.reverse with
      | nil => simp [hrev] at h
      | cons dMem2 r1 =>
        cases r1 with
        | nil => simp [hrev] at h
        | cons dAdd2 r2 =>
          cases r2 with
          | nil => simp [hrev] at h
          | cons dMem1 preRev =>
            have hrest : rest = preRev.reverse ++ [dMem1, dAdd2, dMem2] := by
              have := congrArg List.reverse hrev
              simpa [List.reverse_cons, List.append_assoc] using this
            simp only [hrev] at h
            cases ha1 : addIdxExpr? dAdd1 with
            | none => simp [ha1] at h
            | some p1 =>
              rcases p1 with ⟨rd1, rb1, ri1, z1, a1⟩
              cases ha2 : addIdxExpr? dAdd2 with
              | none => simp [ha1, ha2] at h
              | some p2 =>
                rcases p2 with ⟨rd2, rb2, ri2, z2, a2⟩
                cases hc1 : pairCand? dMem1 with
                | none => simp [ha1, ha2, hc1] at h
                | some c1 =>
                  cases hc2 : pairCand? dMem2 with
                  | none => simp [ha1, ha2, hc1, hc2] at h
                  | some c2 =>
                    simp only [ha1, ha2, hc1, hc2] at h
                    split at h
                    · rename_i hcond
                      simp only [Bool.and_eq_true] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1b', h1i'⟩, h21'⟩, hrb'⟩, hri'⟩, hz'⟩, ha'⟩,
                        hpreAll⟩, hm1rd1⟩, hm1rb1⟩, hm1ri1⟩
                      have h1b := ne_of_bne_xreg h1b'
                      have h1i := ne_of_bne_xreg h1i'
                      have h21 := ne_of_bne_xreg h21'
                      have hrbEq := eq_of_beq_xreg hrb'; subst hrbEq
                      have hriEq := eq_of_beq_xreg hri'; subst hriEq
                      have hzEq : z1 = z2 := by simpa using hz'
                      subst hzEq
                      have haEq := eq_of_beq_memExt ha'; subst haEq
                      have hpreP : ∀ d ∈ preRev.reverse, isPureDir d = true := fun d hd => by
                        have := List.all_eq_true.mp hpreAll d hd
                        simp only [Bool.and_eq_true] at this
                        exact dirNoWriteReg_isPureDir this.1.1
                      have hpreNW : ∀ d ∈ preRev.reverse, ∀ x ∈ [rd1, rb1, ri1],
                          dirNoWriteReg d x = true := fun d hd x hx => by
                        have := List.all_eq_true.mp hpreAll d hd
                        simp only [Bool.and_eq_true] at this
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl | rfl
                        · exact this.1.1
                        · exact this.1.2
                        · exact this.2
                      have hm1NW : ∀ x ∈ [rd1, rb1, ri1], dirNoWriteReg dMem1 x = true := by
                        intro x hx
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl | rfl <;> assumption
                      have hStep : ∀ (tailOut : List Directive),
                          (∀ s1, (s1.regs.getXReg rd1).toBitVec = idxAddrVal s1.regs rb1 ri1 z1 a1 →
                            ((interpList [dMem1, dAdd2, dMem2] s1 p next jmp).All post ↔
                              (interpList tailOut s1 p next jmp).All post)) →
                          ((interpList (dAdd1 :: rest) s p next jmp).All post ↔
                            (interpList (dAdd1 :: (preRev.reverse ++ tailOut))
                              s p next jmp).All post) := by
                        intro tailOut htail
                        rw [hrest]; dsimp only [interpList]
                        rw [addIdxExpr_all_iff ha1, addIdxExpr_all_iff ha1]
                        rw [interpList_append_all_iff hpreP, interpList_append_all_iff hpreP]
                        refine interpList_noWrite_inv hpreNW (by simp) _ p _ _ jmp post
                          fun s1 hs1 => ?_
                        apply htail s1
                        have hEqRd := hs1 rd1 (by simp)
                        have hEqRb := hs1 rb1 (by simp)
                        have hEqRi := hs1 ri1 (by simp)
                        rw [hEqRd, wr, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec]
                        have hrb : s1.regs.getXReg rb1 = s.regs.getXReg rb1 := by
                          rw [hEqRb, wr, Reg64s.getXReg_setXReg_of_ne _ _ _ _ h1b]
                        have hri : s1.regs.getXReg ri1 = s.regs.getXReg ri1 := by
                          rw [hEqRi, wr, Reg64s.getXReg_setXReg_of_ne _ _ _ _ h1i]
                        exact (idxAddrVal_congr hrb hri).symm
                      let b1 : RegOrSp .W64 := .low (.reg rd1) .W64
                      let b2 : RegOrSp .W64 := .low (.reg rd2) .W64
                      cases c1 with
                      | store w1 sr1 cb1 o1 =>
                        cases c2 with
                        | load _ _ _ _ => simp at h
                        | store w2 sr2 cb2 o2 =>
                          dsimp only at h
                          split at h
                          · rename_i hcb
                            simp only [decide_eq_true_eq] at hcb
                            rcases hcb with ⟨rfl, rfl⟩
                            split at h
                            · rename_i dp hps
                              have hd1 := pairCand_toDir hc1
                              have hd2 := pairCand_toDir hc2
                              split at h
                              · rename_i hns2
                                simp only [Option.some.injEq] at h; subst h
                                refine hStep _ fun s1 hinv1 => ?_
                                have hmid :
                                    (interpList [dMem1, dAdd2, dMem2] s1 p next jmp).All post ↔
                                    (interpList [dMem1, rebaseCandDir b1 (.store w2 sr2 b2 o2),
                                      mkMov64 rd2 rd1] s1 p next jmp).All post := by
                                  dsimp only [interpList]
                                  refine dirNoWriteReg_interp_inv hm1NW (by simp) s1 p _ _ jmp post
                                    fun s2 hs2 => ?_
                                  have hinv2 : idxAddrVal s2.regs rb1 ri1 z1 a1 =
                                      (s2.regs.getXReg rd1).toBitVec := by
                                    have hr := hs2 rd1 (by simp)
                                    rw [hr, hinv1]
                                    exact idxAddrVal_congr (hs2 rb1 (by simp)) (hs2 ri1 (by simp))
                                  rw [addIdxExpr_all_iff ha2, hinv2, hd2]
                                  dsimp only [PairCand.toDir, rebaseCandDir, b1]
                                  rw [str_unindexed_all_iff, str_unindexed_all_iff]
                                  simp only [mkMov64_all_iff, wr, Reg64s.getRegOrSp_reg64,
                                    Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
                                    getRegOrZr_setXReg_of_noConflict _ _ _ _
                                      (by simpa [Bool.not_eq_true'] using hns2),
                                    RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
                                rw [hmid]; dsimp only [interpList]
                                exact pairStep_effects_iff hps p p p s1 _ jmp jmp jmp post
                              · split at h
                                · rename_i hns1
                                  simp only [Option.some.injEq] at h; subst h
                                  refine hStep _ fun s1 hinv1 => ?_
                                  have hmid :
                                      (interpList [dMem1, dAdd2, dMem2] s1 p next jmp).All post ↔
                                      (interpList [mkMov64 rd2 rd1, dMem1,
                                        rebaseCandDir b1 (.store w2 sr2 b2 o2)]
                                          s1 p next jmp).All post := by
                                    dsimp only [interpList]
                                    rw [mkMov64_all_iff, hd1, hd2]
                                    dsimp only [PairCand.toDir, rebaseCandDir, b1]
                                    rw [str_unindexed_all_iff, str_unindexed_all_iff]
                                    simp only [addIdxExpr_all_iff ha2, str_unindexed_all_iff, wr,
                                      Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_same,
                                      Reg64s.getXReg_setXReg_of_ne _ _ _ _ h21,
                                      UInt64.toBitVec_ofBitVec,
                                      getRegOrZr_setXReg_of_noConflict _ _ _ _
                                        (by simpa [Bool.not_eq_true'] using hns1),
                                      show idxAddrVal s1.regs rb1 ri1 z1 a1 =
                                        (s1.regs.getXReg rd1).toBitVec from hinv1.symm,
                                      RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
                                  rw [hmid]; dsimp only [interpList]
                                  rw [mkMov64_all_iff, mkMov64_all_iff]
                                  exact pairStep_effects_iff hps p p p _ next jmp jmp jmp post
                                · cases h
                            · cases h
                          · cases h
                      | load w1 dr1 cb1 o1 =>
                        cases c2 with
                        | store _ _ _ _ => simp at h
                        | load w2 dr2 cb2 o2 =>
                          dsimp only at h
                          split at h
                          · rename_i hcb
                            simp only [decide_eq_true_eq] at hcb
                            rcases hcb with ⟨rfl, rfl⟩
                            split at h
                            · rename_i dp hps
                              have hd1 := pairCand_toDir hc1
                              have hd2 := pairCand_toDir hc2
                              split at h
                              · rename_i hkill
                                simp only [Option.some.injEq] at h; subst h
                                refine hStep _ fun s1 hinv1 => ?_
                                have hmid :
                                    (interpList [dMem1, dAdd2, dMem2] s1 p next jmp).All post ↔
                                    (interpList [dMem1, rebaseCandDir b1 (.load w2 dr2 b2 o2)]
                                      s1 p next jmp).All post := by
                                  dsimp only [interpList]
                                  refine dirNoWriteReg_interp_inv hm1NW (by simp) s1 p _ _ jmp post
                                    fun s2 hs2 => ?_
                                  have hinv2 : idxAddrVal s2.regs rb1 ri1 z1 a1 =
                                      (s2.regs.getXReg rd1).toBitVec := by
                                    have hr := hs2 rd1 (by simp)
                                    rw [hr, hinv1]
                                    exact idxAddrVal_congr (hs2 rb1 (by simp)) (hs2 ri1 (by simp))
                                  rw [addIdxExpr_all_iff ha2, hinv2, hd2]
                                  dsimp only [PairCand.toDir, rebaseCandDir, b1]
                                  rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
                                  simp only [Reg64s.getRegOrSp_reg64,
                                    Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
                                    setRegOrZr_setXReg_same_of_conflict _ _ _ _ _ hkill,
                                    RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
                                rw [hmid]; dsimp only [interpList]
                                exact pairStep_effects_iff hps p p p s1 next jmp jmp jmp post
                              · rename_i hnkill
                                have hnkillF : regOrZrConflictsBase dr2 b2 = false :=
                                  Bool.eq_false_iff.mpr hnkill
                                split at h
                                · rename_i hnr12
                                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnr12
                                  simp only [Option.some.injEq] at h; subst h
                                  refine hStep _ fun s1 hinv1 => ?_
                                  have hmid :
                                      (interpList [dMem1, dAdd2, dMem2] s1 p next jmp).All post ↔
                                      (interpList [dMem1, rebaseCandDir b1 (.load w2 dr2 b2 o2),
                                        mkMov64 rd2 rd1] s1 p next jmp).All post := by
                                    dsimp only [interpList]
                                    refine dirNoWriteReg_interp_inv hm1NW (by simp) s1 p _ _ jmp
                                      post fun s2 hs2 => ?_
                                    have hinv2 : idxAddrVal s2.regs rb1 ri1 z1 a1 =
                                        (s2.regs.getXReg rd1).toBitVec := by
                                      have hr := hs2 rd1 (by simp)
                                      rw [hr, hinv1]
                                      exact idxAddrVal_congr (hs2 rb1 (by simp)) (hs2 ri1 (by simp))
                                    rw [addIdxExpr_all_iff ha2, hinv2, hd2]
                                    dsimp only [PairCand.toDir, rebaseCandDir, b1]
                                    rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
                                    simp only [mkMov64_all_iff, wr, Reg64s.getRegOrSp_reg64,
                                      Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
                                      getXReg_setRegOrZr_of_noConflict _ _ _ _ hnr12.2,
                                      setXReg_setRegOrZr_comm _ _ _ _ _ hnkillF,
                                      RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
                                  rw [hmid]; dsimp only [interpList]
                                  exact pairStep_effects_iff hps p p p s1 _ jmp jmp jmp post
                                · split at h
                                  · rename_i hnr1b2
                                    have hnr1b2F : regOrZrConflictsBase dr1 b2 = false := by
                                      simpa [Bool.not_eq_true'] using hnr1b2
                                    simp only [Option.some.injEq] at h; subst h
                                    refine hStep _ fun s1 hinv1 => ?_
                                    have hmid :
                                        (interpList [dMem1, dAdd2, dMem2] s1 p next jmp).All post ↔
                                        (interpList [mkMov64 rd2 rd1, dMem1,
                                          rebaseCandDir b1 (.load w2 dr2 b2 o2)]
                                            s1 p next jmp).All post := by
                                      dsimp only [interpList]
                                      rw [mkMov64_all_iff, hd1, hd2]
                                      dsimp only [PairCand.toDir, rebaseCandDir, b1]
                                      rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
                                      have hna1 : aluRW? dMem1 = none := by rw [hd1]; rfl
                                      have hnr1b1 : regOrZrConflictsBase dr1 b1 = false := by
                                        delta dirNoWriteReg at hm1rd1
                                        rw [hna1, hc1] at hm1rd1; dsimp only at hm1rd1
                                        exact Bool.not_eq_true' _ |>.mp hm1rd1
                                      have hnr1rb :
                                          regOrZrConflictsBase dr1 (.low (.reg rb1) .W64) =
                                            false := by
                                        delta dirNoWriteReg at hm1rb1
                                        rw [hna1, hc1] at hm1rb1; dsimp only at hm1rb1
                                        exact Bool.not_eq_true' _ |>.mp hm1rb1
                                      have hnr1ri :
                                          regOrZrConflictsBase dr1 (.low (.reg ri1) .W64) =
                                            false := by
                                        delta dirNoWriteReg at hm1ri1
                                        rw [hna1, hc1] at hm1ri1; dsimp only at hm1ri1
                                        exact Bool.not_eq_true' _ |>.mp hm1ri1
                                      have hval : ∀ v,
                                          idxAddrVal (s1.regs.setRegOrZr dr1 v) rb1 ri1 z1 a1 =
                                          (s1.regs.getXReg rd1).toBitVec := fun v => by
                                        rw [idxAddrVal_congr
                                          (getXReg_setRegOrZr_of_noConflict _ _ _ _ hnr1rb)
                                          (getXReg_setRegOrZr_of_noConflict _ _ _ _ hnr1ri), hinv1]
                                      simp only [addIdxExpr_all_iff ha2, ldr_unindexed_all_iff, wr,
                                        hval, Reg64s.getRegOrSp_reg64,
                                        getXReg_setRegOrZr_of_noConflict _ _ _ _ hnr1b1,
                                        getXReg_setRegOrZr_of_noConflict _ _ _ _ hnr1b2F,
                                        Reg64s.getXReg_setXReg_same,
                                        Reg64s.getXReg_setXReg_of_ne _ _ _ _ h21,
                                        UInt64.toBitVec_ofBitVec,
                                        setXReg_setRegOrZr_comm _ _ _ _ _ hnr1b2F,
                                        RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
                                    rw [hmid]; dsimp only [interpList]
                                    rw [mkMov64_all_iff, mkMov64_all_iff]
                                    exact pairStep_effects_iff hps p p p _ next jmp jmp jmp post
                                  · cases h
                            · cases h
                          · cases h
                    · cases h
  · cases h

/-! ## 3. Struct-Cluster Anchoring (`pairAnchorCluster?`) Soundness -/

private theorem shiftAnchor_addr_eq (xbv : BitVec 64) (o anchor : Int64) :
    BitVec.ofInt 64 ((xbv + BitVec.ofInt 64 anchor.toInt).signed + (o - anchor).toInt) =
      BitVec.ofInt 64 (xbv.signed + o.toInt) := by
  have h1 : ∀ (v : BitVec 64) (x : Int64),
      BitVec.ofInt 64 (v.signed + x.toInt) = v + x.toBitVec := fun v x => by
    rw [BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt, Int64.toInt, BitVec.ofInt_toInt]
  rw [h1, h1, show BitVec.ofInt 64 anchor.toInt = anchor.toBitVec from by
    rw [Int64.toInt, BitVec.ofInt_toInt], Int64.toBitVec_sub]
  bv_omega

private theorem wr_setXReg_self (s : MachineData) (x : XReg) :
    wr s x (s.regs.getXReg x).toBitVec = s := by
  rcases s with ⟨regs, vr, st, m⟩
  simp only [wr, MachineData.mk.injEq, and_true]
  exact Reg64s.setXReg_getXReg_self regs x

private theorem dirNoReadReg_eq_except [Kraken.Labels] {d : Directive} {ra : XReg}
    (h : dirNoReadReg d ra = true) (s : MachineData) (v : BitVec 64) (p : Std.Rco Int64)
    (next1 next2 : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop)
    (hnext : ∀ s' v', (next1 (wr s' ra v')).All post ↔ (next2 s').All post) :
    (d.interp (wr s ra v) p next1 jmp).All post ↔ (d.interp s p next2 jmp).All post := by
  delta dirNoReadReg at h
  cases ha : aluRW? d with
  | some p1 =>
    rcases p1 with ⟨rds, wr?⟩
    rw [ha] at h; dsimp only at h
    have h' := Bool.not_eq_true' _ |>.mp h
    obtain ⟨sp⟩ := aluRW_step ha
    rw [sp.interp_iff, sp.interp_iff]
    by_cases hw : wr? = some ra
    · rw [aluSpec_kill_setXReg sp s ra v h' hw]
      simpa only [wr_setXReg_self] using hnext (sp.step s) ((sp.step s).regs.getXReg ra).toBitVec
    · rw [aluSpec_comm_setXReg sp s ra v h' hw]
      exact hnext (sp.step s) v
  | none =>
    rw [ha] at h; dsimp only at h
    cases hc : pairCand? d with
    | some c =>
      rw [hc] at h
      rw [pairCand_toDir hc]
      cases c with
      | store w src b o =>
        dsimp only at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        dsimp only [PairCand.toDir]
        rw [str_unindexed_all_iff, str_unindexed_all_iff]
        simp only [Reg64s.SP_setXReg,
          getRegOrSp_setXReg_of_ne _ _ _ _ (ne_of_bne_regOrSp h.2),
          getRegOrZr_setXReg_of_noConflict _ _ _ _ h.1]
        have heq := hnext { s with dmem := (Mem.storeInt s.dmem
          (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
          (w : MemWidth).bytes (s.regs.getRegOrZr src).toInt) } v
        exact ⟨fun ⟨h1, h2, hp⟩ => ⟨h1, h2, heq.mp hp⟩, fun ⟨h1, h2, hp⟩ => ⟨h1, h2, heq.mpr hp⟩⟩
      | load w dst b o =>
        dsimp only at h
        dsimp only [PairCand.toDir]
        rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
        simp only [Reg64s.SP_setXReg, getRegOrSp_setXReg_of_ne _ _ _ _ (ne_of_bne_regOrSp h)]
        by_cases hcd : regOrZrConflictsBase dst (.low (.reg ra) .W64) = true
        · simp only [setRegOrZr_setXReg_same_of_conflict _ _ _ _ _ hcd]
          constructor
          · rintro ⟨h1, i, hi, hp⟩
            refine ⟨h1, i, hi, (hnext { s with regs := s.regs.setRegOrZr dst (.ofInt _ i) }
              ((s.regs.setRegOrZr dst (.ofInt _ i)).getXReg ra).toBitVec).mp ?_⟩
            rwa [wr_setXReg_self]
          · rintro ⟨h1, i, hi, hp⟩
            refine ⟨h1, i, hi, ?_⟩
            have := (hnext { s with regs := s.regs.setRegOrZr dst (.ofInt _ i) }
              ((s.regs.setRegOrZr dst (.ofInt _ i)).getXReg ra).toBitVec).mpr hp
            rwa [wr_setXReg_self] at this
        · have hnc := Bool.eq_false_iff.mpr hcd
          simp only [← setXReg_setRegOrZr_comm _ _ _ _ _ hnc]
          constructor
          · rintro ⟨h1, i, hi, hp⟩; exact ⟨h1, i, hi, (hnext _ v).mp hp⟩
          · rintro ⟨h1, i, hi, hp⟩; exact ⟨h1, i, hi, (hnext _ v).mpr hp⟩
    | none =>
      rw [hc] at h; dsimp only at h
      cases hpm : pairMemPair? d with
      | some pm =>
        rw [hpm] at h
        rw [pairMemPair_toDir hpm]
        cases pm with
        | stp w s1 s2 b o =>
          dsimp only at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          dsimp only
          rw [stp_unindexed_all_iff, stp_unindexed_all_iff]
          simp only [Reg64s.SP_setXReg,
            getRegOrSp_setXReg_of_ne _ _ _ _ (ne_of_bne_regOrSp h.2),
            getRegOrZr_setXReg_of_noConflict _ _ _ _ h.1.1,
            getRegOrZr_setXReg_of_noConflict _ _ _ _ h.1.2]
          have heq := hnext { s with dmem := (Mem.storeInt (Mem.storeInt s.dmem
            (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
            (w : MemWidth).bytes (s.regs.getRegOrZr s1).toInt)
            (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt) + w.bytesv)
            (w : MemWidth).bytes (s.regs.getRegOrZr s2).toInt) } v
          exact ⟨fun ⟨h1, h2, h3, hp⟩ => ⟨h1, h2, h3, heq.mp hp⟩,
            fun ⟨h1, h2, h3, hp⟩ => ⟨h1, h2, h3, heq.mpr hp⟩⟩
        | ldp w r1 r2 b o =>
          dsimp only at h ⊢
          rw [ldp_unindexed_all_iff, ldp_unindexed_all_iff]
          simp only [Reg64s.SP_setXReg, getRegOrSp_setXReg_of_ne _ _ _ _ (ne_of_bne_regOrSp h)]
          have hstep : ∀ v1 v2, ∃ v',
              { s with regs := ((s.regs.setXReg ra v).setRegOrZr r1 v1).setRegOrZr r2 v2 } =
                wr { s with regs := (s.regs.setRegOrZr r1 v1).setRegOrZr r2 v2 } ra v' := by
            intro v1 v2
            by_cases hc1 : regOrZrConflictsBase r1 (.low (.reg ra) .W64) = true
            · rw [setRegOrZr_setXReg_same_of_conflict _ _ _ _ _ hc1]
              exact ⟨_, (wr_setXReg_self _ ra).symm⟩
            · rw [← setXReg_setRegOrZr_comm _ _ _ _ _ (Bool.eq_false_iff.mpr hc1)]
              by_cases hc2 : regOrZrConflictsBase r2 (.low (.reg ra) .W64) = true
              · rw [setRegOrZr_setXReg_same_of_conflict _ _ _ _ _ hc2]
                exact ⟨_, (wr_setXReg_self _ ra).symm⟩
              · rw [← setXReg_setRegOrZr_comm _ _ _ _ _ (Bool.eq_false_iff.mpr hc2)]
                exact ⟨v, rfl⟩
          constructor
          · rintro ⟨h1, i1, hi1, i2, hi2, hp⟩
            obtain ⟨v', hv'⟩ := hstep (.ofInt _ i1) (.ofInt _ i2)
            rw [hv'] at hp; exact ⟨h1, i1, hi1, i2, hi2, (hnext _ v').mp hp⟩
          · rintro ⟨h1, i1, hi1, i2, hi2, hp⟩
            obtain ⟨v', hv'⟩ := hstep (.ofInt _ i1) (.ofInt _ i2)
            exact ⟨h1, i1, hi1, i2, hi2, by rw [hv']; exact (hnext _ v').mpr hp⟩
      | none =>
        rw [hpm] at h; dsimp only at h
        cases ho : otherLoadRW? d with
        | none => rw [ho] at h; exact bool_false_ne_true h
        | some p2 =>
          rcases p2 with ⟨rds, wr?⟩
          rw [ho] at h; dsimp only at h
          have h' := Bool.not_eq_true' _ |>.mp h
          obtain ⟨sp⟩ := otherLoadRW_step ho
          rw [sp.interp_iff, sp.interp_iff]
          have hsp : sp.checkSp (wr s ra v).regs ↔ sp.checkSp s.regs :=
            sp.sp_dep _ _ (Reg64s.SP_setXReg s.regs ra v)
          have haddr : sp.addrFn (wr s ra v).regs = sp.addrFn s.regs :=
            sp.addr_congr _ _ fun r hr =>
              getRegOrSp64_setXReg_of_ne s.regs r ra v
                (fun e => not_mem_of_contains_xregOrSp_false h' (e ▸ hr))
          rw [hsp, haddr]
          cases wr? with
          | none =>
            constructor
            · rintro ⟨h1, i, hi, hp⟩; exact ⟨h1, i, hi, (hnext s v).mp hp⟩
            · rintro ⟨h1, i, hi, hp⟩; exact ⟨h1, i, hi, (hnext s v).mpr hp⟩
          | some rd =>
            by_cases heq : rd = ra
            · subst heq
              simp only [wr, Reg64s.setXReg_setXReg_same]
              constructor
              · rintro ⟨h1, i, hi, hp⟩
                exact ⟨h1, i, hi, (hnext _ _).mp (by rwa [wr_setXReg_self])⟩
              · rintro ⟨h1, i, hi, hp⟩
                have := (hnext (wr s rd (sp.valFn (.ofInt sp.mw.bits i)))
                  ((wr s rd (sp.valFn (.ofInt sp.mw.bits i))).regs.getXReg rd).toBitVec).mpr hp
                exact ⟨h1, i, hi, by rwa [wr_setXReg_self] at this⟩
            · have hcomm : ∀ v', wr (wr s ra v) rd v' = wr (wr s rd v') ra v := fun v' => by
                simp only [wr, Reg64s.setXReg_setXReg_comm _ _ _ _ _ (Ne.symm heq)]
              simp only [hcomm]
              constructor
              · rintro ⟨h1, i, hi, hp⟩; exact ⟨h1, i, hi, (hnext _ v).mp hp⟩
              · rintro ⟨h1, i, hi, hp⟩; exact ⟨h1, i, hi, (hnext _ v).mpr hp⟩

private theorem interpList_noReadReg_eq_except [Kraken.Labels] {mid : List Directive} {ra : XReg}
    (h : ∀ d ∈ mid, dirNoReadReg d ra = true) (s : MachineData) (v : BitVec 64)
    (p : Std.Rco Int64) (next1 next2 : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop)
    (hnext : ∀ s' v', (next1 (wr s' ra v')).All post ↔ (next2 s').All post) :
    (interpList mid (wr s ra v) p next1 jmp).All post ↔
      (interpList mid s p next2 jmp).All post := by
  induction mid generalizing s v with
  | nil => exact hnext s v
  | cons d rest ih =>
    dsimp only [interpList]
    exact dirNoReadReg_eq_except (h d List.mem_cons_self) s v p _ _ jmp post fun s1 v1 =>
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) s1 v1

private theorem dirKillsReg_sim [Kraken.Labels] {d : Directive} {ra : XReg}
    (h : dirKillsReg d ra = true) (s : MachineData) (v : BitVec 64) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d.interp (wr s ra v) p next jmp).All post ↔ (d.interp s p next jmp).All post := by
  delta dirKillsReg at h
  cases ha : aluRW? d with
  | some p1 =>
    rcases p1 with ⟨rds, wr?⟩
    rw [ha] at h
    cases wr? with
    | none =>
      dsimp only at h
      cases hc : pairCand? d with
      | some c =>
        rw [pairCand_toDir hc] at ha
        cases c <;> exact opt_none_ne_some ha
      | none =>
        rw [hc] at h; dsimp only at h
        cases ho : otherLoadRW? d with
        | none => rw [ho] at h; exact bool_false_ne_true h
        | some _ =>
          cases d with
          | label _ | byteArray _ | word _ _ => exact opt_none_ne_some ho
          | instr ins =>
            rcases ins with ⟨_, op⟩
            induction op with
            | LDRB _ _ | LDRSB _ _ | LDRH _ _ | LDRSH _ _ => exact opt_none_ne_some ha
            | LDRSW _ src | LDR _ src =>
              cases src <;> first | exact opt_none_ne_some ha | exact opt_none_ne_some ho
            | _ => exact opt_none_ne_some ho
    | some rw_r =>
      dsimp only at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      rcases h with ⟨rfl, hnr⟩
      obtain ⟨sp⟩ := aluRW_step ha
      rw [sp.interp_iff, sp.interp_iff, aluSpec_kill_setXReg sp s rw_r v hnr rfl]
  | none =>
    rw [ha] at h; dsimp only at h
    cases hc : pairCand? d with
    | some c =>
      rw [hc] at h
      cases c with
      | store _ _ _ _ =>
        dsimp only at h
        cases ho : otherLoadRW? d with
        | none => rw [ho] at h; exact bool_false_ne_true h
        | some _ => rw [pairCand_toDir hc] at ho; exact opt_none_ne_some ho
      | load w dst b o =>
        dsimp only at h; simp only [Bool.and_eq_true] at h
        rw [pairCand_toDir hc]
        dsimp only [PairCand.toDir]
        rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
        simp only [Reg64s.SP_setXReg,
          getRegOrSp_setXReg_of_ne _ _ _ _ (ne_of_bne_regOrSp h.2),
          setRegOrZr_setXReg_same_of_conflict _ _ _ _ _ h.1]
    | none =>
      rw [hc] at h; dsimp only at h
      cases ho : otherLoadRW? d with
      | none => rw [ho] at h; exact bool_false_ne_true h
      | some p2 =>
        rcases p2 with ⟨rds, wr?⟩
        rw [ho] at h
        cases wr? with
        | none => exact bool_false_ne_true h
        | some rw_r =>
          dsimp only at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
          rcases h with ⟨rfl, hnr⟩
          obtain ⟨sp⟩ := otherLoadRW_step ho
          rw [sp.interp_iff, sp.interp_iff]
          have hsp : sp.checkSp (wr s rw_r v).regs ↔ sp.checkSp s.regs :=
            sp.sp_dep _ _ (Reg64s.SP_setXReg s.regs rw_r v)
          have haddr : sp.addrFn (wr s rw_r v).regs = sp.addrFn s.regs :=
            sp.addr_congr _ _ fun r hr =>
              getRegOrSp64_setXReg_of_ne s.regs r rw_r v
                (fun e => not_mem_of_contains_xregOrSp_false hnr (e ▸ hr))
          simp only [hsp, haddr, wr, Reg64s.setXReg_setXReg_same]

private theorem shiftAnchorDir_sim_other [Kraken.Labels] {ra xb : XReg} {anchor : Int64} {d :
  Directive}
    (_hne : ra ≠ xb) (hval : validAnchorElem xb anchor d = true) (hnt : dirNoTouchReg d ra = true)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    ((shiftAnchorDir ra xb anchor d).interp
      (wr s ra ((s.regs.getXReg xb).toBitVec + BitVec.ofInt 64 anchor.toInt)) p next jmp).All post ↔
      (d.interp s p (fun s' =>
        next (wr s' ra ((s'.regs.getXReg xb).toBitVec + BitVec.ofInt 64 anchor.toInt))) jmp).All
        post := by
  delta validAnchorElem at hval
  simp only [dirNoTouchReg, Bool.and_eq_true] at hnt
  rcases hnt with ⟨hnr, hnw⟩
  delta shiftAnchorDir
  cases hc : pairCand? d with
  | some c =>
    have hd := pairCand_toDir hc
    rw [hc] at hval
    cases c with
    | store w src b o =>
      dsimp only at hval ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      rcases hval with ⟨rfl, _⟩
      have hsrc : regOrZrConflictsBase src (.low (.reg ra) .W64) = false := by
        cases ha : aluRW? d with
        | some _ => rw [hd] at ha; exact opt_none_ne_some ha
        | none =>
          delta dirNoReadReg at hnr; rw [ha, hc] at hnr; dsimp only at hnr
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnr
          exact hnr.1
      rw [hd]; simp only [beq_self_regOrSp, ↓reduceIte]; dsimp only [PairCand.toDir]
      rw [str_unindexed_all_iff, str_unindexed_all_iff]
      simp only [wr, Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec, getRegOrZr_setXReg_of_noConflict _ _ _ _ hsrc,
        shiftAnchor_addr_eq, RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
    | load w dst b o =>
      dsimp only at hval ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hval
      rcases hval with ⟨⟨rfl, _⟩, hnb⟩
      have hdst : regOrZrConflictsBase dst (.low (.reg ra) .W64) = false := by
        cases ha : aluRW? d with
        | some _ => rw [hd] at ha; exact opt_none_ne_some ha
        | none =>
          delta dirNoWriteReg at hnw; rw [ha, hc] at hnw; dsimp only at hnw
          exact Bool.not_eq_true' _ |>.mp hnw
      rw [hd]; simp only [beq_self_regOrSp, ↓reduceIte]; dsimp only [PairCand.toDir]
      rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
      simp only [wr, Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec, shiftAnchor_addr_eq,
        getXReg_setRegOrZr_of_noConflict _ _ _ _ hnb,
        setXReg_setRegOrZr_comm _ _ _ _ _ hdst,
        RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
  | none =>
    rw [hc] at hval; dsimp only at hval ⊢
    cases ha : aluRW? d with
    | none => rw [ha] at hval; exact bool_false_ne_true hval
    | some p1 =>
      rcases p1 with ⟨rds, wr?⟩
      rw [ha] at hval; dsimp only at hval
      delta dirNoReadReg at hnr; delta dirNoWriteReg at hnw
      rw [ha] at hnr hnw; dsimp only at hnr hnw
      obtain ⟨sp⟩ := aluRW_step ha
      rw [sp.interp_iff, sp.interp_iff,
        aluSpec_comm_setXReg sp s ra _ (Bool.not_eq_true' _ |>.mp hnr) (ne_of_bne_optXReg hnw),
        sp.other_reg s xb (ne_of_bne_optXReg hval)]

private theorem shiftAnchorList_sim_other [Kraken.Labels] {ra xb : XReg} {anchor : Int64}
    {ds : List Directive} (hne : ra ≠ xb)
    (hval : ∀ d ∈ ds, validAnchorElem xb anchor d = true)
    (hnt : ∀ d ∈ ds, dirNoTouchReg d ra = true)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    (interpList (ds.map (shiftAnchorDir ra xb anchor))
      (wr s ra ((s.regs.getXReg xb).toBitVec + BitVec.ofInt 64 anchor.toInt)) p next jmp).All post ↔
    (interpList ds s p (fun s' =>
      next (wr s' ra ((s'.regs.getXReg xb).toBitVec + BitVec.ofInt 64 anchor.toInt))) jmp).All
      post := by
  induction ds generalizing s with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.map_cons]; dsimp only [interpList]
    rw [shiftAnchorDir_sim_other hne (hval d List.mem_cons_self) (hnt d List.mem_cons_self)]
    exact isPureDir_all_iff (validAnchorElem_isPureDir (hval d List.mem_cons_self))
      s p p _ _ jmp jmp post post fun s1 =>
        ih (fun x hx => hval x (List.mem_cons_of_mem _ hx))
          (fun x hx => hnt x (List.mem_cons_of_mem _ hx)) s1

private theorem validAnchorSelfElem_isPureDir {xb : XReg} {anchor : Int64} {d : Directive}
    (hok : validAnchorSelfElem xb anchor d = true) : isPureDir d = true := by
  delta validAnchorSelfElem at hok
  cases hc : pairCand? d with
  | some _ => exact pairCand_isPureDir hc
  | none =>
    rw [hc] at hok
    cases halu : aluRW? d with
    | some _ => exact aluRW_isPureDir halu
    | none => rw [halu] at hok; exact bool_false_ne_true hok

private theorem shiftAnchorDir_sim_self [Kraken.Labels] {xb : XReg} {anchor : Int64} {d : Directive}
    (hok : validAnchorSelfElem xb anchor d = true)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    ((shiftAnchorDir xb xb anchor d).interp
      (wr s xb ((s.regs.getXReg xb).toBitVec + BitVec.ofInt 64 anchor.toInt)) p next jmp).All post ↔
    (d.interp s p (fun s' =>
      next (wr s' xb ((s'.regs.getXReg xb).toBitVec + BitVec.ofInt 64 anchor.toInt))) jmp).All
      post := by
  delta validAnchorSelfElem at hok
  delta shiftAnchorDir
  cases hc : pairCand? d with
  | some c =>
    have hd := pairCand_toDir hc
    rw [hc] at hok
    cases c with
    | store w src b o =>
      dsimp only at hok ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      rcases hok with ⟨⟨rfl, _⟩, hsrc⟩
      rw [hd]; simp only [beq_self_regOrSp, ↓reduceIte]; dsimp only [PairCand.toDir]
      rw [str_unindexed_all_iff, str_unindexed_all_iff]
      simp only [wr, Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec, getRegOrZr_setXReg_of_noConflict _ _ _ _ hsrc,
        shiftAnchor_addr_eq, RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
    | load w dst b o =>
      dsimp only at hok ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      rcases hok with ⟨⟨rfl, _⟩, hdst⟩
      rw [hd]; simp only [beq_self_regOrSp, ↓reduceIte]; dsimp only [PairCand.toDir]
      rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
      simp only [wr, Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec, shiftAnchor_addr_eq,
        getXReg_setRegOrZr_of_noConflict _ _ _ _ hdst,
        setXReg_setRegOrZr_comm _ _ _ _ _ hdst,
        RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
  | none =>
    rw [hc] at hok; dsimp only at hok ⊢
    cases ha : aluRW? d with
    | none => rw [ha] at hok; exact bool_false_ne_true hok
    | some p1 =>
      rcases p1 with ⟨rds, wr?⟩
      rw [ha] at hok; dsimp only at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      have hne := ne_of_bne_optXReg hok.2
      obtain ⟨sp⟩ := aluRW_step ha
      rw [sp.interp_iff, sp.interp_iff,
        aluSpec_comm_setXReg sp s xb _ hok.1 hne, sp.other_reg s xb hne]

private theorem shiftAnchorList_sim_self [Kraken.Labels] {xb : XReg} {anchor : Int64}
    {ds : List Directive} (hds : ∀ d ∈ ds, validAnchorSelfElem xb anchor d = true)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    (interpList (ds.map (shiftAnchorDir xb xb anchor))
      (wr s xb ((s.regs.getXReg xb).toBitVec + BitVec.ofInt 64 anchor.toInt))
      p next jmp).All post ↔
    (interpList ds s p (fun s' =>
      next (wr s' xb ((s'.regs.getXReg xb).toBitVec + BitVec.ofInt 64 anchor.toInt))) jmp).All
      post := by
  induction ds generalizing s next with
  | nil => rfl
  | cons d rest ih =>
    have hd_ok := hds d List.mem_cons_self
    have hd_p := validAnchorSelfElem_isPureDir hd_ok
    simp only [List.map_cons]; dsimp only [interpList]
    rw [shiftAnchorDir_sim_self hd_ok]
    exact isPureDir_all_iff hd_p s p p _ _ jmp jmp post post fun s1 =>
      ih (fun x hx => hds x (List.mem_cons_of_mem _ hx)) s1 next

public theorem pairAnchorSelf_effects_iff [Kraken.Labels] {orig out : List Directive}
    (h : pairAnchorSelf? orig = some out) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList orig s p next jmp).All post ↔ (interpList out s p next jmp).All post := by
  dsimp only [pairAnchorSelf?] at h
  split at h
  · cases orig with
    | nil => simp at h
    | cons d0 tail =>
      cases hrev : (d0 :: tail).reverse with
      | nil => simp at hrev
      | cons dLast initRev =>
        have horig : d0 :: tail = initRev.reverse ++ [dLast] := by
          have := congrArg List.reverse hrev
          simpa [List.reverse_cons] using this
        simp only [hrev] at h
        cases hc0 : oobCandBaseOff? d0 with
        | none => simp [hc0] at h
        | some p0 =>
          rcases p0 with ⟨xb0, _⟩
          cases hcL : pairCand? dLast with
          | none => simp [hc0, hcL] at h
          | some cL =>
            cases cL with
            | store _ _ _ _ => simp [hc0, hcL] at h
            | load wLast dstLast bLast oLast =>
              rcases dstLast with ⟨rLast, _⟩; cases rLast with
              | XZR => simp [hc0, hcL] at h
              | reg ra =>
                rcases bLast with ⟨xb1, _⟩; cases xb1 with
                | SP => simp [hc0, hcL] at h
                | reg xb =>
                  simp only [hc0, hcL] at h
                  split at h
                  · cases ha : clusterAnchorOff? xb (d0 :: tail) with
                    | none => simp [ha] at h
                    | some anchor =>
                      simp only [ha] at h
                      split at h
                      · rename_i hok
                        simp only [Bool.and_eq_true] at hok
                        split at h
                        · simp only [Option.some.injEq] at h; subst h
                          have hdL := pairCand_toDir hcL
                          have hkill : regOrZrConflictsBase (.low (.reg ra) wLast)
                              (.low (.reg ra) .W64) = true := decide_eq_true rfl
                          by_cases heq : (ra == xb) = true
                          · have hra := eq_of_beq_xreg heq
                            subst hra
                            have hinitS : ∀ d ∈ initRev.reverse,
                                validAnchorSelfElem ra anchor d = true := by
                              have h2 := hok.2
                              dsimp only [pairAnchorSelfInitOk] at h2
                              rw [ite_eq_left heq] at h2
                              exact fun d hd => List.all_eq_true.mp h2 d hd
                            have hinitP : ∀ d ∈ initRev.reverse, isPureDir d = true :=
                              fun d hd => validAnchorSelfElem_isPureDir (hinitS d hd)
                            have hshP : ∀ d ∈ (d0 :: tail).map (shiftAnchorDir ra ra anchor),
                                isPureDir d = true := by
                              intro d hd
                              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
                              refine shiftAnchorDir_isPureDir ra ra anchor ?_
                              rw [horig] at hy
                              rcases List.mem_append.mp hy with hi | hl
                              · exact hinitP y hi
                              · simp only [List.mem_singleton] at hl; subst hl
                                exact pairCand_isPureDir hcL
                            have hrhs :
                                (interpList (mkAddImm64 ra ra anchor ::
                                  pairLocal2 ((d0 :: tail).map (shiftAnchorDir ra ra anchor)))
                                  s p next jmp).All post ↔
                                (interpList ((initRev.reverse ++ [dLast]).map
                                  (shiftAnchorDir ra ra anchor))
                                  (wr s ra ((s.regs.getXReg ra).toBitVec +
                                    BitVec.ofInt 64 anchor.toInt)) p next jmp).All post := by
                              dsimp only [interpList]
                              rw [mkAddImm64_all_iff, ← pairLocal2_effects_iff _ hshP, horig]
                            rw [hrhs, horig]
                            simp only [List.map_append, List.map_cons, List.map_nil]
                            rw [interpList_append_all_iff hinitP,
                              interpList_append_all_iff (fun d hd => by
                                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
                                exact shiftAnchorDir_isPureDir ra ra anchor (hinitP y hy))]
                            rw [shiftAnchorList_sim_self hinitS]
                            refine interpList_all_congr hinitP s p p _ _ jmp jmp post post
                              fun s1 => ?_
                            dsimp only [interpList]
                            delta shiftAnchorDir; rw [hcL]; dsimp only
                            simp only [beq_self_regOrSp, ↓reduceIte]
                            rw [hdL]; dsimp only [PairCand.toDir]
                            rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
                            simp only [Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_same,
                              UInt64.toBitVec_ofBitVec, shiftAnchor_addr_eq,
                              setRegOrZr_setXReg_same_of_conflict _ _ _ _ _ hkill,
                              RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
                          · have hne2 : ra ≠ xb := fun h => heq (by subst h; cases ra <;> rfl)
                            have h2 : initRev.reverse.all (fun d =>
                                validAnchorElem xb anchor d && dirNoTouchReg d ra) = true := by
                              have h2' := hok.2
                              dsimp only [pairAnchorSelfInitOk] at h2'
                              rwa [ite_eq_right heq] at h2'
                            have hinitV : ∀ d ∈ initRev.reverse,
                                validAnchorElem xb anchor d = true :=
                              fun d hd => (Bool.and_eq_true _ _ |>.mp
                                (List.all_eq_true.mp h2 d hd)).1
                            have hinitNT : ∀ d ∈ initRev.reverse, dirNoTouchReg d ra = true :=
                              fun d hd => (Bool.and_eq_true _ _ |>.mp
                                (List.all_eq_true.mp h2 d hd)).2
                            have hinitP : ∀ d ∈ initRev.reverse, isPureDir d = true :=
                              fun d hd => validAnchorElem_isPureDir (hinitV d hd)
                            have hshP : ∀ d ∈ (d0 :: tail).map (shiftAnchorDir ra xb anchor),
                                isPureDir d = true := by
                              intro d hd
                              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
                              refine shiftAnchorDir_isPureDir ra xb anchor ?_
                              rw [horig] at hy
                              rcases List.mem_append.mp hy with hi | hl
                              · exact hinitP y hi
                              · simp only [List.mem_singleton] at hl; subst hl
                                exact pairCand_isPureDir hcL
                            have hrhs :
                                (interpList (mkAddImm64 ra xb anchor ::
                                  pairLocal2 ((d0 :: tail).map (shiftAnchorDir ra xb anchor)))
                                  s p next jmp).All post ↔
                                (interpList ((initRev.reverse ++ [dLast]).map
                                  (shiftAnchorDir ra xb anchor))
                                  (wr s ra ((s.regs.getXReg xb).toBitVec +
                                    BitVec.ofInt 64 anchor.toInt)) p next jmp).All post := by
                              dsimp only [interpList]
                              rw [mkAddImm64_all_iff, ← pairLocal2_effects_iff _ hshP, horig]
                            rw [hrhs, horig]
                            simp only [List.map_append, List.map_cons, List.map_nil]
                            rw [interpList_append_all_iff hinitP,
                              interpList_append_all_iff (fun d hd => by
                                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
                                exact shiftAnchorDir_isPureDir ra xb anchor (hinitP y hy))]
                            rw [shiftAnchorList_sim_other hne2 hinitV hinitNT]
                            refine interpList_all_congr hinitP s p p _ _ jmp jmp post post
                              fun s1 => ?_
                            dsimp only [interpList]
                            delta shiftAnchorDir; rw [hcL]; dsimp only
                            simp only [beq_self_regOrSp, ↓reduceIte]
                            rw [hdL]; dsimp only [PairCand.toDir]
                            rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
                            simp only [Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_same,
                              UInt64.toBitVec_ofBitVec, shiftAnchor_addr_eq,
                              setRegOrZr_setXReg_same_of_conflict _ _ _ _ _ hkill,
                              RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
                        · cases h
                      · cases h
                  · cases h
  · cases h

private theorem pairAnchorKilledAux_effects_iff [Kraken.Labels] {pref : List Directive}
    {killDir : Directive} {tail out : List Directive}
    (h : pairAnchorKilledAux? pref killDir tail = some out)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    (interpList (pref ++ [killDir] ++ tail) s p next jmp).All post ↔
      (interpList out s p next jmp).All post := by
  dsimp only [pairAnchorKilledAux?] at h
  cases pref with
  | nil => simp at h
  | cons d0 rest =>
    cases hoob : oobCandBaseOff? d0 with
    | none => simp [hoob] at h
    | some p0 =>
      rcases p0 with ⟨xb, o0⟩
      simp only [hoob] at h
      split at h
      · cases h
      · rename_i anchor _
        have hsp := splitClusterMid_append xb anchor (d0 :: rest)
        generalize hcm : splitClusterMid xb anchor (d0 :: rest) = cm at h hsp
        rcases cm with ⟨cl, mid⟩
        rcases hsp with ⟨hcat, hclV⟩
        dsimp only at h
        split at h
        · split at h
          · cases h
          · rename_i ra hf
            have hpred := List.find?_some hf
            simp only [Bool.and_eq_true] at hpred
            rcases hpred with ⟨⟨⟨hne', hkill⟩, hclNT⟩, hmidNR⟩
            have hne := ne_of_bne_xreg hne'
            have hclNT' : ∀ d ∈ cl, dirNoTouchReg d ra = true :=
              fun d hd => List.all_eq_true.mp hclNT d hd
            have hmidNR' : ∀ d ∈ mid, dirNoReadReg d ra = true :=
              fun d hd => List.all_eq_true.mp hmidNR d hd
            have hclP : ∀ d ∈ cl, isPureDir d = true :=
              fun d hd => validAnchorElem_isPureDir (hclV d hd)
            have hmidP : ∀ d ∈ mid, isPureDir d = true :=
              fun d hd => dirNoReadReg_isPureDir (hmidNR' d hd)
            have hshP : ∀ d ∈ cl.map (shiftAnchorDir ra xb anchor), isPureDir d = true := by
              intro d hd; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
              exact shiftAnchorDir_isPureDir ra xb anchor (hclP y hy)
            split at h
            · simp only [Option.some.injEq] at h; subst h
              rw [← hcat]
              simp only [List.append_assoc]; dsimp only [interpList]
              rw [mkAddImm64_all_iff, interpList_append_all_iff hclP,
                interpList_append_all_iff (pairLocal2_isPureDir _ hshP),
                ← pairLocal2_effects_iff _ hshP,
                shiftAnchorList_sim_other hne hclV hclNT']
              refine interpList_all_congr hclP s p p _ _ jmp jmp post post fun s1 => ?_
              rw [interpList_append_all_iff hmidP, interpList_append_all_iff hmidP]
              refine (interpList_noReadReg_eq_except hmidNR' s1 _ p _ _ jmp post
                fun s2 v2 => ?_).symm
              simp only [List.singleton_append]; dsimp only [interpList]
              exact dirKillsReg_sim hkill s2 v2 p _ jmp post
            · cases h
        · cases h

public theorem pairAnchorKilled_effects_iff [Kraken.Labels] {orig out : List Directive}
    (h : pairAnchorKilled? orig = some out) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList orig s p next jmp).All post ↔ (interpList out s p next jmp).All post := by
  dsimp only [pairAnchorKilled?] at h
  split at h
  · cases hrev : orig.reverse with
    | nil => simp [hrev] at h
    | cons dLast pref1Rev =>
      have horig1 : orig = pref1Rev.reverse ++ [dLast] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_cons] using this
      simp only [hrev] at h
      split at h
      · split at h
        · rename_i out1 hprev
          simp only [Option.some.injEq] at h; subst h
          cases pref1Rev with
          | nil => simp at hprev
          | cons dKill pref2Rev =>
            have horig2 : orig = pref2Rev.reverse ++ [dKill] ++ [dLast] := by
              simpa [List.reverse_cons, List.append_assoc] using horig1
            dsimp only at hprev
            rw [horig2]; exact pairAnchorKilledAux_effects_iff hprev s p next jmp post
        · rw [horig1]
          simpa using pairAnchorKilledAux_effects_iff h s p next jmp post
      · cases h
  · cases h

public theorem pairAnchorRev_effects_iff [Kraken.Labels] {orig out : List Directive}
    (h : pairAnchorRev? orig = some out) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList orig s p next jmp).All post ↔ (interpList out s p next jmp).All post := by
  dsimp only [pairAnchorRev?] at h
  split at h
  · cases orig with
    | nil => simp at h
    | cons d0 tail =>
      cases hrev : (d0 :: tail).reverse with
      | nil => simp at hrev
      | cons dLast initRev =>
        simp only [hrev] at h
        cases hbi : oobCandBaseOff? d0 with
        | none => simp [hbi] at h
        | some p0 =>
          rcases p0 with ⟨xb, _⟩
          cases hcL : pairCand? dLast with
          | none => simp [hbi, hcL] at h
          | some cL =>
            simp only [hbi, hcL] at h
            cases ha : clusterAnchorOff? xb (d0 :: tail) with
            | none => simp [ha] at h
            | some anchor =>
              simp only [ha] at h
              split at h
              · rename_i hall
                split at h
                · simp only [Option.some.injEq] at h; subst h
                  have hS : ∀ d ∈ (d0 :: tail), validAnchorSelfElem xb anchor d = true :=
                    fun d hd => List.all_eq_true.mp hall d hd
                  have hP : ∀ d ∈ (d0 :: tail), isPureDir d = true :=
                    fun d hd => validAnchorSelfElem_isPureDir (hS d hd)
                  have hshP : ∀ d ∈ (d0 :: tail).map (shiftAnchorDir xb xb anchor),
                      isPureDir d = true := by
                    intro d hd; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
                    exact shiftAnchorDir_isPureDir xb xb anchor (hP y hy)
                  dsimp only [interpList]
                  rw [mkAddImm64_all_iff,
                    interpList_append_all_iff (pairLocal2_isPureDir _ hshP),
                    ← pairLocal2_effects_iff _ hshP,
                    shiftAnchorList_sim_self hS]
                  refine interpList_all_congr hP s p p _ _ jmp jmp post post fun s1 => ?_
                  dsimp only [interpList]
                  simp only [mkSubImm64_all_iff, wr, Reg64s.getXReg_setXReg_same,
                    UInt64.toBitVec_ofBitVec, Reg64s.setXReg_setXReg_same]
                  have hsub : ((s1.regs.getXReg xb).toBitVec + BitVec.ofInt 64 anchor.toInt) -
                      BitVec.ofInt 64 anchor.toInt = (s1.regs.getXReg xb).toBitVec := by bv_omega
                  rw [hsub, Reg64s.setXReg_getXReg_self]
                · cases h
              · cases h
  · cases h

private theorem getRegOrZr_reg (regs : Reg64s) (r : XReg) (w : RegWidth) :
    regs.getRegOrZr (.low (.reg r) w) = (regs.getXReg r).toBitVec.take w.bits := rfl

private theorem getRegOrSp_reg (regs : Reg64s) (r : XReg) (w : RegWidth) :
    regs.getRegOrSp (.low (.reg r) w) = (regs.getXReg r).toBitVec.take w.bits := rfl

private theorem ubfm_add_eq_add [Kraken.Labels] (w : RegWidth) (rd1 rn1 rd2 : XReg)
    (immr imms : Nat) (imv : Int64) (sh : ImmShift) (s : MachineData) (p : Std.Rco Int64)
    (heq : s.regs.getRegOrZr (.low (.reg rd1) w) =
      evalUBFM (w := w) (s.regs.getRegOrZr (.low (.reg rn1) w)) immr imms)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList
        [.instr ⟨w, .UBFM (.low (.reg rd2) w) (.low (.reg rn1) w) immr imms⟩,
         .instr ⟨w, .ADD_e (.low (.reg rd2) w) (.low (.reg rd2) w)
           (.imm { imm := .int64 imv, shift := sh })⟩]
        s p next jmp).All post ↔
      (interpList
        [.instr ⟨w, .ADD_e (.low (.reg rd2) w) (.low (.reg rd1) w)
           (.imm { imm := .int64 imv, shift := sh })⟩]
        s p next jmp).All post := by
  cases w
  · dsimp only [interpList, _root_.Directive.interp, Instr.interp]
    dsimp_op_interp
    dsimp only [ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrZr,
      MachineData.setRegOrSp, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setRegOrSp,
      Reg64s.setRegOrSp64, RegWidth.bits, MemWidth.bits] at heq ⊢
    simp only [getRegOrSp_reg, getRegOrZr_reg, Kraken.Effects.All,
      Reg64s.getXReg_setXReg_same, Reg64s.setXReg_setXReg_same, UInt64.toBitVec_ofBitVec] at heq ⊢
    have hlo : (BitVec.zeroExtend 64
        (evalUBFM (w := .W32) ((s.regs.getXReg rn1).toBitVec.take 32) immr imms)).take 32 =
        (s.regs.getXReg rd1).toBitVec.take 32 := by
      rw [← heq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.take, hi, show i < 64 by omega]
    rw [hlo]
  · dsimp only [interpList, _root_.Directive.interp, Instr.interp]
    dsimp_op_interp
    dsimp only [ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrZr,
      MachineData.setRegOrSp, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setRegOrSp,
      Reg64s.setRegOrSp64, RegWidth.bits, MemWidth.bits] at heq ⊢
    simp only [getRegOrSp_reg, getRegOrZr_reg, Kraken.Effects.All,
      Reg64s.getXReg_setXReg_same, Reg64s.setXReg_setXReg_same, UInt64.toBitVec_ofBitVec] at heq ⊢
    have hlo : (evalUBFM (w := .W64) ((s.regs.getXReg rn1).toBitVec.take 64) immr imms).take 64 =
        (s.regs.getXReg rd1).toBitVec.take 64 := by
      rw [← heq]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.take, hi]
    rw [hlo]

private theorem noConflict_of_conflict_ne {w : RegWidth} {dst : RegOrZr w} {x y : XReg}
    (hc : regOrZrConflictsBase dst (.low (.reg x) .W64) = true) (hne : y ≠ x) :
    regOrZrConflictsBase dst (.low (.reg y) .W64) = false := by
  rcases dst with ⟨bx, _⟩; cases bx with | XZR => exact bool_false_ne_true hc | reg r =>
  have hrx : r = x := of_decide_eq_true hc; subst hrx
  exact decide_eq_false hne.symm

private theorem setXReg_getXReg_eq (r : Reg64s) (x : XReg) :
    r.setXReg x (r.getXReg x).toBitVec = r := by
  cases r; cases x <;> rfl

private theorem pairDupAddIdxClob_effects_iff [Kraken.Labels] {orig out : List Directive}
    (h : pairDupAddIdxClob? orig = some out) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList orig s p next jmp).All post ↔ (interpList out s p next jmp).All post := by
  cases pairDupAddIdxClob_spec h with
  | mk dAdd1 dMem1 dAdd2 dMem2 dp rd1 rd2 rb ri z a w1 t1 o1 ha1 ha2 hc1 _ h1b h1i h21 hconf hps =>
  have hd1 := pairCand_toDir hc1; subst hd1
  have hnc2 := noConflict_of_conflict_ne hconf h21
  have hncb := noConflict_of_conflict_ne hconf h1b.symm
  have hnci := noConflict_of_conflict_ne hconf h1i.symm
  dsimp only [interpList, PairCand.toDir] at hps ⊢
  rw [addIdxExpr_all_iff ha1, addIdxExpr_all_iff ha2,
    ← pairStep_effects_iff hps p p p _ next jmp jmp jmp post,
    ldr_unindexed_all_iff, ldr_unindexed_all_iff]
  simp only [wr, Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
    addIdxExpr_all_iff ha2, RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
  cases w1 <;> (
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [setRegOrZr_setXReg_same_of_conflict _ _ _ _ _ hconf]
    have hrb := getXReg_setRegOrZr_of_noConflict s.regs t1 rb (.ofInt _ i) hncb
    have hri := getXReg_setRegOrZr_of_noConflict s.regs t1 ri (.ofInt _ i) hnci
    rw [idxAddrVal_congr hrb hri, setXReg_setRegOrZr_comm _ _ _ _ _ hnc2])

private theorem pairDupAddIdxClob_isPureDir {orig out : List Directive}
    (h : pairDupAddIdxClob? orig = some out) :
    (∀ d ∈ orig, isPureDir d = true) ∧ (∀ d ∈ out, isPureDir d = true) := by
  cases pairDupAddIdxClob_spec h with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha1 ha2 hc1 hc2 _ _ _ _ hps =>
  obtain ⟨_, hc2'⟩ := Option.isSome_iff_exists.mp hc2
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact addIdxExpr_isPureDir ha1 | exact pairCand_isPureDir hc1 |
        exact addIdxExpr_isPureDir ha2 | exact pairCand_isPureDir hc2'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact addIdxExpr_isPureDir ha2
    · exact pairStep_dp_isPureDir hps

private theorem dupAddIdxSame_drop_iff [Kraken.Labels] {dAdd1 dAdd2 dLast : Directive}
    {mid : List Directive} {rd rb ri : XReg} {z : Bool} {a : MemExtendAmount}
    (ha1 : addIdxExpr? dAdd1 = some (rd, rb, ri, z, a))
    (ha2 : addIdxExpr? dAdd2 = some (rd, rb, ri, z, a)) (h1b : rd ≠ rb) (h1i : rd ≠ ri)
    (hmid : ∀ d ∈ mid, dirNoWriteReg d rd = true ∧ dirNoWriteReg d rb = true ∧
      dirNoWriteReg d ri = true)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    (interpList (dAdd1 :: (mid ++ [dAdd2, dLast])) s p next jmp).All post ↔
      (interpList (dAdd1 :: (mid ++ [dLast])) s p next jmp).All post := by
  have hmidP : ∀ d ∈ mid, isPureDir d = true := fun d hd => dirNoWriteReg_isPureDir (hmid d hd).1
  have hmidNW : ∀ d ∈ mid, ∀ x ∈ [rd, rb, ri], dirNoWriteReg d x = true := fun d hd x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      first | exact (hmid d hd).1 | exact (hmid d hd).2.1 | exact (hmid d hd).2.2
  dsimp only [interpList]
  rw [addIdxExpr_all_iff ha1, addIdxExpr_all_iff ha1,
    interpList_append_all_iff hmidP, interpList_append_all_iff hmidP]
  refine interpList_noWrite_inv hmidNW (by simp) _ p _ _ jmp post fun s1 hs1 => ?_
  dsimp only [interpList]; rw [addIdxExpr_all_iff ha2]
  have hrb : s1.regs.getXReg rb = s.regs.getXReg rb := by
    rw [hs1 rb (by simp), wr, Reg64s.getXReg_setXReg_of_ne _ _ _ _ h1b]
  have hri : s1.regs.getXReg ri = s.regs.getXReg ri := by
    rw [hs1 ri (by simp), wr, Reg64s.getXReg_setXReg_of_ne _ _ _ _ h1i]
  have hsame : wr s1 rd (idxAddrVal s1.regs rb ri z a) = s1 := by
    rw [idxAddrVal_congr hrb hri]
    have hrd : (s1.regs.getXReg rd).toBitVec = idxAddrVal s.regs rb ri z a := by
      rw [hs1 rd (by simp), wr, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec]
    cases s1; dsimp only [wr] at hrd ⊢; rw [← hrd, setXReg_getXReg_eq]
  rw [hsame]

private theorem pairDupAddIdxSame_effects_iff [Kraken.Labels] {orig out : List Directive}
    (h : pairDupAddIdxSame? orig = some out) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList orig s p next jmp).All post ↔ (interpList out s p next jmp).All post := by
  cases pairDupAddIdxSame_spec h with
  | drop _ _ _ _ _ _ _ _ _ _ ha1 ha2 h1b h1i _ hmid =>
    exact dupAddIdxSame_drop_iff ha1 ha2 h1b h1i hmid s p next jmp post
  | pair dAdd1 dMem1 dAdd2 dLast dp pre rd _ _ _ _ ha1 ha2 h1b h1i _ hmid hps =>
    rw [dupAddIdxSame_drop_iff ha1 ha2 h1b h1i hmid s p next jmp post]
    have hpreP : ∀ d ∈ pre, isPureDir d = true := fun d hd =>
      dirNoWriteReg_isPureDir (hmid d (by simp [hd])).1
    have hpreNW : ∀ d ∈ pre, ∀ x ∈ [rd], dirNoWriteReg d x = true := fun d hd x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
      exact (hmid d (by simp [hd])).1
    dsimp only [interpList]
    rw [List.append_assoc, List.cons_append, List.nil_append, addIdxExpr_all_iff ha1,
      addIdxExpr_all_iff ha1, interpList_append_all_iff hpreP, interpList_append_all_iff hpreP]
    refine interpList_noWrite_inv hpreNW (by simp) _ p _ _ jmp post fun s1 _ => ?_
    dsimp only [interpList]; exact pairStep_effects_iff hps p p p s1 next jmp jmp jmp post

private theorem pairDupAddIdxSame_isPureDir {orig out : List Directive}
    (h : pairDupAddIdxSame? orig = some out) :
    (∀ d ∈ orig, isPureDir d = true) ∧ (∀ d ∈ out, isPureDir d = true) := by
  cases pairDupAddIdxSame_spec h with
  | drop _ _ _ _ _ _ _ _ _ _ ha1 ha2 _ _ hl hmid =>
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | hm | rfl | rfl
      · exact addIdxExpr_isPureDir ha1
      · exact dirNoWriteReg_isPureDir (hmid d hm).1
      · exact addIdxExpr_isPureDir ha2
      · exact isPurePairMem_isPureDir hl
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | hm | rfl
      · exact addIdxExpr_isPureDir ha1
      · exact dirNoWriteReg_isPureDir (hmid d hm).1
      · exact isPurePairMem_isPureDir hl
  | pair _ _ _ _ _ _ _ _ _ _ _ ha1 ha2 _ _ hl hmid hps =>
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | (hp | rfl) | rfl | rfl
      · exact addIdxExpr_isPureDir ha1
      · exact dirNoWriteReg_isPureDir (hmid d (by simp [hp])).1
      · exact dirNoWriteReg_isPureDir (hmid d (by simp)).1
      · exact addIdxExpr_isPureDir ha2
      · exact isPurePairMem_isPureDir hl
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | hp | rfl
      · exact addIdxExpr_isPureDir ha1
      · exact dirNoWriteReg_isPureDir (hmid d (by simp [hp])).1
      · exact pairStep_dp_isPureDir hps

private theorem pairDupUbfmAdd_effects_iff [Kraken.Labels] {orig out : List Directive}
    (h : pairDupUbfmAdd? orig = some out) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList orig s p next jmp).All post ↔ (interpList out s p next jmp).All post := by
  cases pairDupUbfmAdd_spec h with
  | mk w1 rd1 rn1 rd2 immr1 imms1 imv sh dMid d5 hne hmid1 hmid2 _ =>
  dsimp only [interpList]
  have hd1 : ∀ (k1 k2 : MachineData → Effects),
      (∀ s1, s1.regs.getRegOrZr (.low (.reg rd1) w1) =
          evalUBFM (w := w1) (s1.regs.getRegOrZr (.low (.reg rn1) w1)) immr1 imms1 →
        ((k1 s1).All post ↔ (k2 s1).All post)) →
      ((_root_.Directive.interp
          (.instr ⟨w1, .UBFM (.low (.reg rd1) w1) (.low (.reg rn1) w1) immr1 imms1⟩)
          s p k1 jmp).All post ↔
       (_root_.Directive.interp
          (.instr ⟨w1, .UBFM (.low (.reg rd1) w1) (.low (.reg rn1) w1) immr1 imms1⟩)
          s p k2 jmp).All post) := by
    intro k1 k2 hk
    cases w1
    · dsimp only [_root_.Directive.interp, Instr.interp]
      dsimp_op_interp
      dsimp only [MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64,
        RegWidth.bits, MemWidth.bits]
      simp only [getRegOrZr_reg, Kraken.Effects.All]
      refine hk _ ?_
      simp only [getRegOrZr_reg, RegWidth.bits, MemWidth.bits,
        Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne,
        UInt64.toBitVec_ofBitVec]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.take, hi, show i < 64 by omega]
    · dsimp only [_root_.Directive.interp, Instr.interp]
      dsimp_op_interp
      dsimp only [MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64,
        RegWidth.bits, MemWidth.bits]
      simp only [getRegOrZr_reg, Kraken.Effects.All]
      refine hk _ ?_
      simp only [getRegOrZr_reg, RegWidth.bits, MemWidth.bits,
        Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne,
        UInt64.toBitVec_ofBitVec]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.take, hi]
  refine hd1 _ _ fun s1 hs1 => ?_
  refine dirNoWriteReg_interp_inv (xs := [rd1, rn1])
    (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
    (by simp) s1 p _ _ jmp post fun s2 hpres => ?_
  have hs2 : s2.regs.getRegOrZr (.low (.reg rd1) w1) =
      evalUBFM (w := w1) (s2.regs.getRegOrZr (.low (.reg rn1) w1)) immr1 imms1 := by
    have hrd := hpres rd1 (by simp)
    have hrn := hpres rn1 (by simp)
    rw [getRegOrZr_reg, getRegOrZr_reg, hrd, hrn]; exact hs1
  exact ubfm_add_eq_add w1 rd1 rn1 rd2 immr1 imms1 imv sh s2 p hs2
    (fun s3 => d5.interp s3 p next jmp) jmp post

private theorem pairDupUbfmAdd_isPureDir {orig out : List Directive}
    (h : pairDupUbfmAdd? orig = some out) :
    (∀ d ∈ orig, isPureDir d = true) ∧ (∀ d ∈ out, isPureDir d = true) := by
  cases pairDupUbfmAdd_spec h with
  | mk _ _ _ _ _ _ _ _ dMid d5 _ hmid1 _ hd5p =>
  have hmid := dirNoWriteReg_isPureDir hmid1
  have hd5 := isPurePairMem_isPureDir hd5p
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact hmid | exact hd5
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> first | rfl | exact hmid | exact hd5

public theorem pairBlock_effects_iff [Kraken.Labels] {orig out : List Directive}
    (h : pairBlock? orig = some out) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (interpList orig s p next jmp).All post ↔ (interpList out s p next jmp).All post := by
  dsimp only [pairBlock?, pairAnchorCluster?] at h
  cases h1 : pairAnchorSelf? orig with
  | some q => simp only [h1, Option.some.injEq] at h; subst h
              exact pairAnchorSelf_effects_iff h1 s p next jmp post
  | none =>
    simp only [h1] at h
    cases h2 : pairAnchorKilled? orig with
    | some q => simp only [h2, Option.some.injEq] at h; subst h
                exact pairAnchorKilled_effects_iff h2 s p next jmp post
    | none =>
      simp only [h2] at h
      cases h3 : pairAnchorRev? orig with
      | some q => simp only [h3, Option.some.injEq] at h; subst h
                  exact pairAnchorRev_effects_iff h3 s p next jmp post
      | none =>
        simp only [h3] at h
        cases h4 : pairDupAddIdx? orig with
        | some q => simp only [h4, Option.some.injEq] at h; subst h
                    exact pairDupAddIdx_effects_iff h4 s p next jmp post
        | none =>
          simp only [h4] at h
          cases h5 : pairDupAddIdxClob? orig with
          | some q => simp only [h5, Option.some.injEq] at h; subst h
                      exact pairDupAddIdxClob_effects_iff h5 s p next jmp post
          | none =>
            simp only [h5] at h
            cases h6 : pairDupAddIdxSame? orig with
            | some q => simp only [h6, Option.some.injEq] at h; subst h
                        exact pairDupAddIdxSame_effects_iff h6 s p next jmp post
            | none =>
              simp only [h6] at h
              cases h7 : pairDupUbfmAdd? orig with
              | some q => simp only [h7, Option.some.injEq] at h; subst h
                          exact pairDupUbfmAdd_effects_iff h7 s p next jmp post
              | none =>
                simp only [h7] at h
                exact pairWindow_effects_iff h s p next jmp post

public theorem pairBlock_isPureDir {orig out : List Directive} (h : pairBlock? orig = some out) :
    (∀ d ∈ orig, isPureDir d = true) ∧ (∀ d ∈ out, isPureDir d = true) := by
  dsimp only [pairBlock?, pairAnchorCluster?] at h
  cases h1 : pairAnchorSelf? orig with
  | some q =>
    simp only [h1, Option.some.injEq] at h; subst h
    dsimp only [pairAnchorSelf?] at h1
    split at h1
    · cases orig with
      | nil => simp at h1
      | cons d0 tail =>
        cases hrev : (d0 :: tail).reverse with
        | nil => simp at hrev
        | cons dLast initRev =>
          have horig : d0 :: tail = initRev.reverse ++ [dLast] := by
            have := congrArg List.reverse hrev; simpa [List.reverse_cons] using this
          simp only [hrev] at h1
          cases hc0 : oobCandBaseOff? d0 with
          | none => simp [hc0] at h1
          | some p0 =>
            rcases p0 with ⟨xb0, _⟩
            cases hcL : pairCand? dLast with
            | none => simp [hc0, hcL] at h1
            | some cL =>
              cases cL with
              | store _ _ _ _ => simp [hc0, hcL] at h1
              | load wLast dstLast bLast oLast =>
                rcases dstLast with ⟨rLast, _⟩; cases rLast with
                | XZR => simp [hc0, hcL] at h1
                | reg ra =>
                  rcases bLast with ⟨xb1, _⟩; cases xb1 with
                  | SP => simp [hc0, hcL] at h1
                  | reg xb =>
                    simp only [hc0, hcL] at h1; split at h1
                    · cases ha : clusterAnchorOff? xb (d0 :: tail) with
                      | none => simp [ha] at h1
                      | some anchor =>
                        simp only [ha] at h1; split at h1
                        · rename_i hok; simp only [Bool.and_eq_true] at hok; split at h1
                          · simp only [Option.some.injEq] at h1; subst h1
                            have hpO : ∀ d ∈ (d0 :: tail), isPureDir d = true := fun d hd => by
                              rw [horig] at hd
                              rcases List.mem_append.mp hd with hi | hl
                              · have h2 := hok.2
                                dsimp only [pairAnchorSelfInitOk] at h2
                                by_cases heq2 : (ra == xb) = true
                                · rw [ite_eq_left heq2] at h2
                                  exact validAnchorSelfElem_isPureDir (List.all_eq_true.mp h2 d hi)
                                · rw [ite_eq_right heq2] at h2
                                  exact validAnchorElem_isPureDir
                                    (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h2 d hi)).1
                              · simp only [List.mem_singleton] at hl; subst hl
                                exact pairCand_isPureDir hcL
                            refine ⟨hpO, fun d hd => ?_⟩
                            rcases List.mem_cons.mp hd with rfl | hp
                            · rfl
                            · refine pairLocal2_isPureDir _ (fun x hx => ?_) d hp
                              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                              exact shiftAnchorDir_isPureDir ra xb anchor (hpO y hy)
                          · cases h1
                        · cases h1
                    · cases h1
    · cases h1
  | none =>
    simp only [h1] at h
    cases h2 : pairAnchorKilled? orig with
    | some q =>
      simp only [h2, Option.some.injEq] at h; subst h
      have haux : ∀ {pref : List Directive} {killDir : Directive} {tail out' : List Directive},
          pairAnchorKilledAux? pref killDir tail = some out' →
          (∀ d ∈ tail, isPureDir d = true) →
          (∀ d ∈ pref, isPureDir d = true) ∧ isPureDir killDir = true ∧
            (∀ d ∈ out', isPureDir d = true) := by
        intro pref killDir tail out' hka htP
        dsimp only [pairAnchorKilledAux?] at hka
        cases pref with
        | nil => simp at hka
        | cons d0 rest =>
          cases hoob : oobCandBaseOff? d0 with
          | none => simp [hoob] at hka
          | some p0 =>
            rcases p0 with ⟨xb, _⟩; simp only [hoob] at hka; split at hka
            · cases hka
            · rename_i anchor _
              have hsp := splitClusterMid_append xb anchor (d0 :: rest)
              generalize hcm : splitClusterMid xb anchor (d0 :: rest) = cm at hka hsp
              rcases cm with ⟨cl, mid⟩; rcases hsp with ⟨hcat, hclV⟩
              dsimp only at hka; split at hka
              · split at hka
                · cases hka
                · rename_i ra hf
                  have hpred := List.find?_some hf; simp only [Bool.and_eq_true] at hpred
                  have hclP : ∀ d ∈ cl, isPureDir d = true :=
                    fun d hd => validAnchorElem_isPureDir (hclV d hd)
                  have hmidP : ∀ d ∈ mid, isPureDir d = true :=
                    fun d hd => dirNoReadReg_isPureDir (List.all_eq_true.mp hpred.2 d hd)
                  have hkP : isPureDir killDir = true := dirKillsReg_isPureDir hpred.1.1.2
                  split at hka
                  · simp only [Option.some.injEq] at hka; subst hka
                    refine ⟨fun d hd => by
                      rw [← hcat] at hd; exact (List.mem_append.mp hd).elim (hclP d) (hmidP d),
                      hkP, fun d hd => ?_⟩
                    rcases List.mem_cons.mp hd with rfl | hr
                    · rfl
                    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with ((hp | hm) | rfl) | ht
                      · refine pairLocal2_isPureDir _ (fun x hx => ?_) d hp
                        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                        exact shiftAnchorDir_isPureDir ra xb anchor (hclP y hy)
                      · exact hmidP d hm
                      · exact hkP
                      · exact htP d ht
                  · cases hka
              · cases hka
      dsimp only [pairAnchorKilled?] at h2; split at h2
      · cases hrev : orig.reverse with
        | nil => simp [hrev] at h2
        | cons dLast pref1Rev =>
          have horig1 : orig = pref1Rev.reverse ++ [dLast] := by
            have := congrArg List.reverse hrev; simpa [List.reverse_cons] using this
          simp only [hrev] at h2; split at h2
          · rename_i hpc
            cases hcL : pairCand? dLast with
            | none => simp [hcL] at hpc
            | some _ =>
              have hdLP := pairCand_isPureDir hcL
              split at h2
              · rename_i out1 hprev; simp only [Option.some.injEq] at h2; subst h2
                cases pref1Rev with
                | nil => simp at hprev
                | cons dKill pref2Rev =>
                  have horig2 : orig = pref2Rev.reverse ++ [dKill, dLast] := by
                    simpa [List.reverse_cons, List.append_assoc] using horig1
                  dsimp only at hprev
                  obtain ⟨hpr, hk, hout⟩ := haux hprev
                    (fun d hd => by simp only [List.mem_singleton] at hd; exact hd ▸ hdLP)
                  refine ⟨fun d hd => ?_, hout⟩
                  rw [horig2] at hd
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
                  rcases hd with h3 | rfl | rfl
                  · exact hpr d h3
                  · exact hk
                  · exact hdLP
              · obtain ⟨hpr, hk, hout⟩ := haux h2 (fun _ hx => by simp at hx)
                refine ⟨fun d hd => ?_, hout⟩
                rw [horig1] at hd
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
                exact hd.elim (hpr d) (fun e => e ▸ hk)
          · cases h2
      · cases h2
    | none =>
      simp only [h2] at h
      cases h3 : pairAnchorRev? orig with
      | some q =>
        simp only [h3, Option.some.injEq] at h; subst h
        dsimp only [pairAnchorRev?] at h3; split at h3
        · cases orig with
          | nil => simp at h3
          | cons d0 tail =>
            cases hrev : (d0 :: tail).reverse with
            | nil => simp at hrev
            | cons dLast initRev =>
              simp only [hrev] at h3
              cases hbi : oobCandBaseOff? d0 with
              | none => simp [hbi] at h3
              | some p0 =>
                rcases p0 with ⟨xb, _⟩
                cases hcL : pairCand? dLast with
                | none => simp [hbi, hcL] at h3
                | some _ =>
                  simp only [hbi, hcL] at h3
                  cases ha : clusterAnchorOff? xb (d0 :: tail) with
                  | none => simp [ha] at h3
                  | some anchor =>
                    simp only [ha] at h3; split at h3
                    · rename_i hall; split at h3
                      · simp only [Option.some.injEq] at h3; subst h3
                        have hpO : ∀ d ∈ (d0 :: tail), isPureDir d = true :=
                          fun d hd => validAnchorSelfElem_isPureDir (List.all_eq_true.mp hall d hd)
                        refine ⟨hpO, fun d hd => ?_⟩
                        rcases List.mem_cons.mp hd with rfl | hr
                        · rfl
                        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
                            or_false] at hr
                          rcases hr with hp | rfl
                          · refine pairLocal2_isPureDir _ (fun x hx => ?_) d hp
                            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                            exact shiftAnchorDir_isPureDir xb xb anchor (hpO y hy)
                          · rfl
                      · cases h3
                    · cases h3
        · cases h3
      | none =>
        simp only [h3] at h
        cases h4 : pairDupAddIdx? orig with
        | some q =>
          simp only [h4, Option.some.injEq] at h; subst h
          dsimp only [pairDupAddIdx?] at h4; split at h4
          · cases orig with
            | nil => simp at h4
            | cons dAdd1 rest =>
              cases hrev : rest.reverse with
              | nil => simp [hrev] at h4
              | cons dMem2 r1 =>
                cases r1 with
                | nil => simp [hrev] at h4
                | cons dAdd2 r2 =>
                  cases r2 with
                  | nil => simp [hrev] at h4
                  | cons dMem1 preRev =>
                    have hrest : rest = preRev.reverse ++ [dMem1, dAdd2, dMem2] := by
                      have := congrArg List.reverse hrev
                      simpa [List.reverse_cons, List.append_assoc] using this
                    simp only [hrev] at h4
                    cases ha1 : addIdxExpr? dAdd1 with
                    | none => simp [ha1] at h4
                    | some p1 =>
                      rcases p1 with ⟨rd1, rb1, ri1, z1, a1⟩
                      cases ha2 : addIdxExpr? dAdd2 with
                      | none => simp [ha1, ha2] at h4
                      | some p2 =>
                        rcases p2 with ⟨rd2, rb2, ri2, z2, a2⟩
                        cases hc1 : pairCand? dMem1 with
                        | none => simp [ha1, ha2, hc1] at h4
                        | some c1 =>
                          cases hc2 : pairCand? dMem2 with
                          | none => simp [ha1, ha2, hc1, hc2] at h4
                          | some c2 =>
                            simp only [ha1, ha2, hc1, hc2] at h4; split at h4
                            · rename_i hcond
                              have hpreP : ∀ d ∈ preRev.reverse, isPureDir d = true := by
                                intro d hd
                                simp only [Bool.and_eq_true] at hcond
                                have := List.all_eq_true.mp hcond.1.1.1.2 d hd
                                simp only [Bool.and_eq_true] at this
                                exact dirNoWriteReg_isPureDir this.1.1
                              have hpO : ∀ d ∈ (dAdd1 :: rest), isPureDir d = true := fun d hd => by
                                rw [hrest] at hd
                                simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
                                  or_false] at hd
                                rcases hd with rfl | hp | rfl | rfl | rfl
                                · exact addIdxExpr_isPureDir ha1
                                · exact hpreP d hp
                                · exact pairCand_isPureDir hc1
                                · exact addIdxExpr_isPureDir ha2
                                · exact pairCand_isPureDir hc2
                              have fin : ∀ {ts : List Directive},
                                  (∀ x ∈ ts, isPureDir x = true) →
                                  q = dAdd1 :: (preRev.reverse ++ ts) →
                                  (∀ d ∈ dAdd1 :: rest, isPureDir d = true) ∧
                                    (∀ d ∈ q, isPureDir d = true) := fun hts ho => by
                                subst ho; refine ⟨hpO, fun d hd => ?_⟩
                                rcases List.mem_cons.mp hd with rfl | h1
                                · exact addIdxExpr_isPureDir ha1
                                · exact (List.mem_append.mp h1).elim (hpreP d) (hts d)
                              cases c1 <;> cases c2 <;> try (simp at h4; done)
                              · dsimp only at h4; obtain ⟨_, h4⟩ := ite_opt_eq_some h4
                                split at h4
                                · rename_i dp hps; have hdp := pairStep_dp_isPureDir hps
                                  rcases ite_elim_eq h4 with ⟨_, h4⟩ | ⟨_, h4⟩
                                  · exact fin (fun x hx => by
                                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                                      rcases hx with rfl | rfl; exact hdp; rfl)
                                      (Option.some.inj h4).symm
                                  · obtain ⟨_, h4⟩ := ite_some_eq h4
                                    exact fin (fun x hx => by
                                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                                      rcases hx with rfl | rfl; rfl; exact hdp) h4.symm
                                · cases h4
                              · dsimp only at h4; obtain ⟨_, h4⟩ := ite_opt_eq_some h4
                                split at h4
                                · rename_i dp hps; have hdp := pairStep_dp_isPureDir hps
                                  rcases ite_elim_eq h4 with ⟨_, h4⟩ | ⟨_, h4⟩
                                  · exact fin (fun x hx => by
                                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                                      subst hx; exact hdp) (Option.some.inj h4).symm
                                  · rcases ite_elim_eq h4 with ⟨_, h4⟩ | ⟨_, h4⟩
                                    · exact fin (fun x hx => by
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                                        rcases hx with rfl | rfl; exact hdp; rfl)
                                        (Option.some.inj h4).symm
                                    · obtain ⟨_, h4⟩ := ite_some_eq h4
                                      exact fin (fun x hx => by
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                                        rcases hx with rfl | rfl; rfl; exact hdp) h4.symm
                                · cases h4
                            · cases h4
          · cases h4
        | none =>
          simp only [h4] at h
          cases h5 : pairDupAddIdxClob? orig with
          | some _ => rw [h5] at h; cases Option.some.inj h; exact pairDupAddIdxClob_isPureDir h5
          | none =>
            rw [h5] at h; cases h6 : pairDupAddIdxSame? orig with
            | some _ => rw [h6] at h; cases Option.some.inj h; exact pairDupAddIdxSame_isPureDir h6
            | none =>
              rw [h6] at h; cases h7 : pairDupUbfmAdd? orig with
              | some _ => rw [h7] at h; cases Option.some.inj h; exact pairDupUbfmAdd_isPureDir h7
              | none =>
                rw [h7] at h; delta pairWindow? at h; obtain ⟨_, h⟩ := ite_opt_eq_some h
                cases orig with
                | nil => exact opt_none_ne_some h
                | cons d0 tail =>
                  cases hrev : (d0 :: tail).reverse with
                  | nil => simp at hrev
                  | cons dLast initRev =>
                    rw [hrev] at h; dsimp only at h
                    obtain ⟨hcond, h'⟩ := ite_opt_eq_some h; obtain ⟨_, rfl⟩ := ite_some_eq h'
                    simp only [Bool.and_eq_true] at hcond
                    have hpO : ∀ d ∈ (d0 :: tail), isPureDir d = true :=
                      fun d hd => isPureMidElem_isPureDir (List.all_eq_true.mp hcond.2 d hd)
                    exact ⟨hpO, pairLocal2_isPureDir _ hpO⟩

end LeanQbe.T.Arm64
