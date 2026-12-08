/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPure
public import LeanQbe.T.Arm64.Targ
import Kraken.AArch64.Regs

/-!
# AArch64 Pairing Label Preservation and Pure-Directive PC Independence (`IselPairLemmas6`)

Proves:
1. `pairDirs` preserves the label sequence and label uniqueness of its input
   (`pairDirs_filterMap_label`, `label_mem_pairDirs_iff`, `pairDirs_labelsUnique`).
2. Pure directives interpret identically under any `Labels` and program counter range
   (`isPureDir_all_iff_labels`, `isPureDir_all_iff`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. Label Preservation of `pairDirs` -/

/-- Extract the label name if a directive is `.label l`. -/
def dirLabelOf? : Directive → Option String
  | .label l => some l
  | _ => none

private theorem filterMap_dirLabel_nil_of_instrs {ds : List Directive}
    (h : ∀ d ∈ ds, ∃ i, d = .instr i) : ds.filterMap dirLabelOf? = [] := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨i, rfl⟩ := h d List.mem_cons_self
    dsimp only [List.filterMap_cons, dirLabelOf?]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem chunkList_filterMap_label (cs : List PairChunk) :
    (cs.flatMap PairChunk.out).filterMap dirLabelOf? =
      (cs.flatMap PairChunk.orig).filterMap dirLabelOf? := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.filterMap_append]
    cases c with
    | single d =>
      cases d <;> dsimp only [PairChunk.out, PairChunk.orig, List.filterMap_cons,
        List.filterMap_nil, dirLabelOf?] <;> simp [ih]
    | paired d1 d2 dp h =>
      obtain ⟨⟨i1, rfl⟩, ⟨i2, rfl⟩, ⟨ip, rfl⟩⟩ := pairStep_isInstr h
      dsimp only [PairChunk.out, PairChunk.orig, List.filterMap_cons, List.filterMap_nil,
        dirLabelOf?]
      simp only [List.nil_append, ih]
    | paired3 d1 d2 d3 dp1 dp2 h =>
      obtain ⟨⟨i1, rfl⟩, ⟨i2, rfl⟩, ⟨i3, rfl⟩, ⟨ip1, rfl⟩, ⟨ip2, rfl⟩⟩ := pairStep3_isInstr h
      dsimp only [PairChunk.out, PairChunk.orig, List.filterMap_cons, List.filterMap_nil,
        dirLabelOf?]
      simp only [List.nil_append, ih]
    | block orig out h =>
      obtain ⟨_, _, horig, hout, _⟩ := pairBlock_props h
      simp only [PairChunk.out, PairChunk.orig,
        filterMap_dirLabel_nil_of_instrs (fun d hd => (horig d hd).1),
        filterMap_dirLabel_nil_of_instrs hout, List.nil_append, ih]

theorem pairDirs_filterMap_label (ds : List Directive) :
    (pairDirs ds).filterMap dirLabelOf? = ds.filterMap dirLabelOf? := by
  rw [← pairChunks_paired ds]
  have h1 := chunkList_filterMap_label (pairChunks ds)
  rw [pairChunks_orig ds] at h1
  exact h1

theorem label_mem_pairDirs_iff (ds : List Directive) (l : String) :
    Kraken.Directive.label l ∈ pairDirs ds ↔ Kraken.Directive.label l ∈ ds := by
  have h1 : Kraken.Directive.label l ∈ pairDirs ds ↔
      l ∈ (pairDirs ds).filterMap dirLabelOf? := by
    rw [List.mem_filterMap]
    constructor
    · intro hl; exact ⟨.label l, hl, rfl⟩
    · rintro ⟨d, hd, hdl⟩
      cases d with
      | label s => cases hdl; exact hd
      | _ => cases hdl
  have h2 : Kraken.Directive.label l ∈ ds ↔ l ∈ ds.filterMap dirLabelOf? := by
    rw [List.mem_filterMap]
    constructor
    · intro hl; exact ⟨.label l, hl, rfl⟩
    · rintro ⟨d, hd, hdl⟩
      cases d with
      | label s => cases hdl; exact hd
      | _ => cases hdl
  rw [h1, h2, pairDirs_filterMap_label ds]

private theorem filterMap_dirLabel_pos {xs : List Directive} {l : String} :
    0 < (xs.filterMap dirLabelOf?).count l ↔
      ∃ (k : Nat), xs[k]? = some (Kraken.Directive.label l) := by
  rw [List.count_pos_iff, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, hdl⟩
    cases d with
    | label s =>
      dsimp only [dirLabelOf?] at hdl; simp only [Option.some.injEq] at hdl; subst hdl
      exact List.getElem?_of_mem hd
    | _ => cases hdl
  · rintro ⟨k, hk⟩; exact ⟨.label l, List.mem_of_getElem? hk, rfl⟩

private theorem filterMap_dirLabel_ge2 {xs : List Directive} {i j : Nat} {l : String}
    (hi : xs[i]? = some (Kraken.Directive.label l))
    (hj : xs[j]? = some (Kraken.Directive.label l)) (hne : i ≠ j) :
    2 ≤ (xs.filterMap dirLabelOf?).count l := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; rcases hi with rfl
        have hpos := filterMap_dirLabel_pos.mpr ⟨j', hj⟩
        dsimp only [List.filterMap_cons, dirLabelOf?]
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; rcases hj with rfl
        have hpos := filterMap_dirLabel_pos.mpr ⟨i', hi⟩
        dsimp only [List.filterMap_cons, dirLabelOf?]
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        have := ih hi hj (fun h => hne (congrArg Nat.succ h))
        cases d with
        | label _ =>
          dsimp only [List.filterMap_cons, dirLabelOf?]
          simp only [List.count_cons]; omega
        | _ => dsimp only [List.filterMap_cons, dirLabelOf?]; omega

private theorem filterMap_dirLabel_le1 {xs : List Directive} {l : String}
    (hu : ∀ (i j : Nat), xs[i]? = some (Kraken.Directive.label l) →
      xs[j]? = some (Kraken.Directive.label l) → i = j) :
    (xs.filterMap dirLabelOf?).count l ≤ 1 := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    cases d with
    | label s =>
      by_cases hs : s = l
      · subst hs
        by_cases hnz : (ds.filterMap dirLabelOf?).count s = 0
        · dsimp only [List.filterMap_cons, dirLabelOf?]
          simp [hnz]
        · rcases filterMap_dirLabel_pos.mp (Nat.pos_of_ne_zero hnz) with ⟨k, hk⟩
          exact absurd (hu 0 (k + 1) rfl hk) (Nat.zero_ne_add_one k)
      · have ih' := ih fun i j hi hj => Nat.succ.inj (hu (i + 1) (j + 1) hi hj)
        dsimp only [List.filterMap_cons, dirLabelOf?]
        simp [List.count_cons, beq_false_of_ne hs, ih']
    | _ =>
      dsimp only [List.filterMap_cons, dirLabelOf?]
      exact ih fun i j hi hj => Nat.succ.inj (hu (i + 1) (j + 1) hi hj)

theorem pairDirs_labelsUnique (ds : List Directive)
    (hu : ∀ (i j : Nat) (l : String), ds[i]? = some (Kraken.Directive.label l) →
      ds[j]? = some (Kraken.Directive.label l) → i = j) :
    ∀ (i j : Nat) (l : String), (pairDirs ds)[i]? = some (Kraken.Directive.label l) →
      (pairDirs ds)[j]? = some (Kraken.Directive.label l) → i = j := by
  intro i j l hi hj
  by_cases hne : i = j
  · exact hne
  · have hge := filterMap_dirLabel_ge2 hi hj hne
    have hle := filterMap_dirLabel_le1 (l := l) fun i' j' hi' hj' => hu i' j' l hi' hj'
    rw [pairDirs_filterMap_label ds] at hge
    omega

/-! ## 2. PC-Independent Pure Instructions (`isPureDir` / `isPureDir_all_iff`) -/

theorem isPureCE_interp_labels (L1 L2 : Labels) {e : ConstExpr} (h : isPureCE e = true)
    (p1 p2 : Std.Rco Int64) :
    (letI := L1; e.interp! p1) = (letI := L2; e.interp! p2) := by
  induction e with
  | int64 _ => rfl
  | add a b iha ihb =>
    dsimp only [isPureCE] at h
    simp only [Bool.and_eq_true] at h
    simp only [ConstExpr.interp!, iha h.1, ihb h.2]
  | sub a b iha ihb =>
    dsimp only [isPureCE] at h
    simp only [Bool.and_eq_true] at h
    simp only [ConstExpr.interp!, iha h.1, ihb h.2]
  | pg_hi21 a iha =>
    dsimp only [isPureCE] at h
    simp only [ConstExpr.interp!, iha h]
  | lo12 a iha =>
    dsimp only [isPureCE] at h
    simp only [ConstExpr.interp!, iha h]
  | label _ | before_current_instruction | after_current_instruction => cases h

theorem isPureCE_interp [L : Labels] {e : ConstExpr} (h : isPureCE e = true)
    (p1 p2 : Std.Rco Int64) : e.interp! p1 = e.interp! p2 :=
  isPureCE_interp_labels L L h p1 p2

theorem isPureExtOrImm_interp_labels (L1 L2 : Labels) {w : RegWidth} {e : ExtOrImmReg}
    (h : isPureExtOrImm e = true) (regs : Reg64s) (p1 p2 : Std.Rco Int64) :
    (letI := L1; e.interp (w := w) regs p1) = (letI := L2; e.interp (w := w) regs p2) := by
  cases e with
  | ext _ => rfl
  | imm i =>
    dsimp only [isPureExtOrImm] at h
    simp only [ExtOrImmReg.interp, isPureCE_interp_labels L1 L2 h p1 p2]

private theorem isPureAddrExpr_eval_labels (L1 L2 : Labels) {a : AddrExpr}
    (h : isPureAddrExpr a = true) (s : MachineData) (p1 p2 : Std.Rco Int64) :
    (letI := L1; a.eval s p1) = (letI := L2; a.eval s p2) := by
  rcases a with ⟨base, off⟩
  cases off with
  | reg _ => rfl
  | imm i =>
    dsimp only [isPureAddrExpr] at h
    simp only [AddrExpr.eval, isPureCE_interp_labels L1 L2 h p1 p2]

private theorem isPureUnscaledAddr_eval_labels (L1 L2 : Labels) {a : UnscaledAddrExpr}
    (h : isPureUnscaledAddr a = true) (s : MachineData) (p1 p2 : Std.Rco Int64) :
    (letI := L1; a.eval s p1) = (letI := L2; a.eval s p2) := by
  simp only [UnscaledAddrExpr.eval, isPureCE_interp_labels L1 L2 h p1 p2]

private theorem checkSP_congr (m : AddrExpr) (s : MachineData) {k1 k2 : Unit → Effects}
    {P1 P2 : MachineState → Prop} (hk : ∀ u, (k1 u).All P1 ↔ (k2 u).All P2) :
    (m.checkSPAlignment s k1).All P1 ↔ (m.checkSPAlignment s k2).All P2 := by
  rcases m with ⟨b, off⟩
  cases b with | low x =>
  cases x with
  | SP =>
    dsimp only [AddrExpr.checkSPAlignment]
    split
    · simp [Effects.All]
    · exact hk ()
  | reg _ => exact hk ()

private theorem unscaled_checkSP_congr (m : UnscaledAddrExpr) (s : MachineData)
    {k1 k2 : Unit → Effects} {P1 P2 : MachineState → Prop}
    (hk : ∀ u, (k1 u).All P1 ↔ (k2 u).All P2) :
    (m.checkSPAlignment s k1).All P1 ↔ (m.checkSPAlignment s k2).All P2 := by
  rcases m with ⟨b, imm⟩
  cases b with | low x =>
  cases x with
  | SP =>
    dsimp only [UnscaledAddrExpr.checkSPAlignment]
    split
    · simp [Effects.All]
    · exact hk ()
  | reg _ => exact hk ()

private theorem load_congr (s : MachineData) (addr : BitVec 64) (w : MemWidth)
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (s.load addr w r1).All P1 ↔ (s.load addr w r2).All P2 := by
  simp only [MachineData.load, Effects.All]
  cases Mem.loadInt s.dmem addr w.bytes <;> simp [Effects.All, hr]

private theorem store_congr (s : MachineData) (addr : BitVec 64) {w : MemWidth} (v : w.type)
    {r1 r2 : MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ s', (r1 s').All P1 ↔ (r2 s').All P2) :
    (s.store addr v r1).All P1 ↔ (s.store addr v r2).All P2 := by
  simp only [MachineData.store, Effects.All]
  cases Mem.loadInt s.dmem addr w.bytes <;> simp [Effects.All, hr]

private theorem addrExpr_interpLoad_congr_labels (L1 L2 : Labels) {m : AddrExpr}
    (hm : isPureAddrExpr m = true) (s : MachineData) (p1 p2 : Std.Rco Int64) {w : MemWidth}
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (letI := L1; m.interpLoad (w := w) s p1 r1).All P1 ↔
      (letI := L2; m.interpLoad (w := w) s p2 r2).All P2 := by
  simp only [AddrExpr.interpLoad]
  refine checkSP_congr m s fun _ => ?_
  rw [isPureAddrExpr_eval_labels L1 L2 hm s p1 p2]
  exact load_congr _ _ w hr

private theorem addrExpr_interpStore_congr_labels (L1 L2 : Labels) {m : AddrExpr}
    (hm : isPureAddrExpr m = true) (s : MachineData) (p1 p2 : Std.Rco Int64)
    {w : MemWidth} (val : w.type) {r1 r2 : MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ s', (r1 s').All P1 ↔ (r2 s').All P2) :
    (letI := L1; m.interpStore s p1 val r1).All P1 ↔
      (letI := L2; m.interpStore s p2 val r2).All P2 := by
  simp only [AddrExpr.interpStore]
  refine checkSP_congr m s fun _ => ?_
  rw [isPureAddrExpr_eval_labels L1 L2 hm s p1 p2]
  exact store_congr _ _ val hr

private theorem unscaled_interpLoad_congr_labels (L1 L2 : Labels) {m : UnscaledAddrExpr}
    (hm : isPureUnscaledAddr m = true) (s : MachineData) (p1 p2 : Std.Rco Int64) {w : MemWidth}
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (letI := L1; m.interpLoad (w := w) s p1 r1).All P1 ↔
      (letI := L2; m.interpLoad (w := w) s p2 r2).All P2 := by
  simp only [UnscaledAddrExpr.interpLoad]
  refine unscaled_checkSP_congr m s fun _ => ?_
  rw [isPureUnscaledAddr_eval_labels L1 L2 hm s p1 p2]
  exact load_congr _ _ w hr

private theorem unscaled_interpStore_congr_labels (L1 L2 : Labels) {m : UnscaledAddrExpr}
    (hm : isPureUnscaledAddr m = true) (s : MachineData) (p1 p2 : Std.Rco Int64)
    {w : MemWidth} (val : w.type) {r1 r2 : MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ s', (r1 s').All P1 ↔ (r2 s').All P2) :
    (letI := L1; m.interpStore s p1 val r1).All P1 ↔
      (letI := L2; m.interpStore s p2 val r2).All P2 := by
  simp only [UnscaledAddrExpr.interpStore]
  refine unscaled_checkSP_congr m s fun _ => ?_
  rw [isPureUnscaledAddr_eval_labels L1 L2 hm s p1 p2]
  exact store_congr _ _ val hr

private theorem literal_interpLoad_congr_labels (L1 L2 : Labels) {l : Literal}
    (hl : isPureLit l = true) (s : MachineData) (p1 p2 : Std.Rco Int64) {w : MemWidth}
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (letI := L1; l.interpLoad (w := w) s p1 r1).All P1 ↔
      (letI := L2; l.interpLoad (w := w) s p2 r2).All P2 := by
  cases l with
  | addr _ => cases hl
  | pool lp =>
    dsimp only [isPureLit] at hl
    simp only [Literal.interpLoad, isPureCE_interp_labels L1 L2 hl p1 p2]
    exact hr _ s

private theorem addrOrLit_interpLoad_congr_labels (L1 L2 : Labels) {e : AddrOrLit}
    (he : isPureAddrOrLit e = true) (s : MachineData) (p1 p2 : Std.Rco Int64) {w : MemWidth}
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (letI := L1; e.interpLoad (w := w) s p1 r1).All P1 ↔
      (letI := L2; e.interpLoad (w := w) s p2 r2).All P2 := by
  cases e with
  | addr a => exact addrExpr_interpLoad_congr_labels L1 L2 he s p1 p2 hr
  | lit l => exact literal_interpLoad_congr_labels L1 L2 he s p1 p2 hr

theorem isPureDir_all_iff_labels (L1 L2 : Labels) {d : Directive} (hd : isPureDir d = true)
    (s : MachineData) (p1 p2 : Std.Rco Int64)
    (next1 next2 : MachineData → Effects)
    (jmp1 jmp2 : Int64 → MachineData → Effects)
    (P1 P2 : MachineState → Prop)
    (hnext : ∀ s', (next1 s').All P1 ↔ (next2 s').All P2) :
    (letI := L1; d.interp s p1 next1 jmp1).All P1 ↔
      (letI := L2; d.interp s p2 next2 jmp2).All P2 := by
  cases d with
  | label _ | byteArray _ | word _ _ => cases hd
  | instr ins =>
    rcases ins with ⟨w, op⟩
    dsimp only [isPureDir, isPureInstr] at hd
    simp only [_root_.Directive.interp, Instr.interp, Effects.All]
    cases op with
    | LDR dst src =>
      exact addrOrLit_interpLoad_congr_labels L1 L2 hd s p1 p2 fun _ _ => hnext _
    | STR src dst =>
      exact addrExpr_interpStore_congr_labels L1 L2 hd s p1 p2 _ hnext
    | LDUR dst src =>
      exact unscaled_interpLoad_congr_labels L1 L2 hd s p1 p2 fun _ _ => hnext _
    | STUR src dst =>
      exact unscaled_interpStore_congr_labels L1 L2 hd s p1 p2 _ hnext
    | LDP dst1 dst2 src =>
      dsimp only [Operation.interp]
      refine checkSP_congr src s fun _ => ?_
      rw [isPureAddrExpr_eval_labels L1 L2 hd s p1 p2]
      exact load_congr _ _ _ fun _ _ => load_congr _ _ _ fun _ _ => hnext _
    | STP src1 src2 dst =>
      dsimp only [Operation.interp]
      refine checkSP_congr dst s fun _ => ?_
      rw [isPureAddrExpr_eval_labels L1 L2 hd s p1 p2]
      exact store_congr _ _ _ fun _ => store_congr _ _ _ hnext
    | LDRB dst src | LDRSB dst src | LDRH dst src | LDRSH dst src =>
      exact addrExpr_interpLoad_congr_labels L1 L2 hd s p1 p2 fun _ _ => hnext _
    | LDURB dst src | LDURSB dst src | LDURH dst src | LDURSH dst src | LDURSW dst src =>
      exact unscaled_interpLoad_congr_labels L1 L2 hd s p1 p2 fun _ _ => hnext _
    | STRB src dst | STRH src dst =>
      exact addrExpr_interpStore_congr_labels L1 L2 hd s p1 p2 _ hnext
    | STURB src dst | STURH src dst =>
      exact unscaled_interpStore_congr_labels L1 L2 hd s p1 p2 _ hnext
    | LDRSW dst src =>
      exact addrOrLit_interpLoad_congr_labels L1 L2 hd s p1 p2 fun _ _ => hnext _
    | LDPSW dst1 dst2 src =>
      dsimp only [Operation.interp]
      refine checkSP_congr src s fun _ => ?_
      rw [isPureAddrExpr_eval_labels L1 L2 hd s p1 p2]
      exact load_congr _ _ _ fun _ _ => load_congr _ _ _ fun _ _ => hnext _
    | ADD_e dst src1 src2 | ADDS_e dst src1 src2 | SUB_e dst src1 src2 | SUBS_e dst src1 src2 =>
      dsimp only [Operation.interp]
      rw [isPureExtOrImm_interp_labels L1 L2 hd s.regs p1 p2]
      exact hnext _
    | AND_i dst src1 imm | ANDS_i dst src1 imm | ORR_i dst src1 imm | EOR_i dst src1 imm
    | MOVZ dst imm shift | MOVK dst imm shift | MOVN dst imm shift =>
      dsimp only [Operation.interp]
      rw [isPureCE_interp_labels L1 L2 hd p1 p2]
      exact hnext _
    | ADR _ _ | ADRP _ _ | B _ | B_cond _ _ | BL _ | BLR _ | BR _ | RET _
    | CBZ _ _ | CBNZ _ _ | TBZ _ _ _ | TBNZ _ _ _ | NEON _ =>
      cases hd
    | _ =>
      exact hnext _

theorem isPureDir_all_iff [L : Labels] {d : Directive} (hd : isPureDir d = true)
    (s : MachineData) (p1 p2 : Std.Rco Int64)
    (next1 next2 : MachineData → Effects)
    (jmp1 jmp2 : Int64 → MachineData → Effects)
    (P1 P2 : MachineState → Prop)
    (hnext : ∀ s', (next1 s').All P1 ↔ (next2 s').All P2) :
    (d.interp s p1 next1 jmp1).All P1 ↔ (d.interp s p2 next2 jmp2).All P2 :=
  isPureDir_all_iff_labels L L hd s p1 p2 next1 next2 jmp1 jmp2 P1 P2 hnext

/-! ## 3. Redundant 32-Bit Self-`ORR` Elision (`selfOrrStep?`) -/

theorem selfOrrStep_isPureDir {d1 d2 dp : Directive} (h : selfOrrStep? d1 d2 = some dp) :
    isPureDir d1 = true ∧ isPureDir d2 = true := by
  cases d1 with
  | instr ins =>
    rcases ins with ⟨w, op⟩
    cases w with
    | W32 => cases h
    | W64 =>
      cases op with
      | AND_i dst rn ce =>
        rcases dst with ⟨rd, _⟩
        cases rd <;> cases ce <;> try (cases h; done)
        dsimp only [selfOrrStep?] at h
        split at h <;> try (cases h; done)
        rename_i hcond
        rw [(isSelfMov32Reg_props hcond.2.2).1]
        exact ⟨rfl, rfl⟩
      | UBFM dst rn immr imms =>
        rcases dst with ⟨rd, _⟩
        cases rd <;> try (cases h; done)
        dsimp only [selfOrrStep?] at h
        split at h <;> try (cases h; done)
        rename_i hcond
        rw [(isSelfMov32Reg_props hcond.2.2.2).1]
        exact ⟨rfl, rfl⟩
      | _ => cases h
  | _ => cases h

theorem selfOrrStep_dp_isPureDir {d1 d2 dp : Directive} (h : selfOrrStep? d1 d2 = some dp) :
    isPureDir dp = true := by
  rw [(selfOrrStep_props h).1]
  exact (selfOrrStep_isPureDir h).1

private theorem zeroExtend_narrow_w32_w64 {k : Nat} (hk : k ≤ 32) (u : BitVec k) :
    ((u.zeroExtend 64).setWidth 32).zeroExtend 64 = u.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, BitVec.getLsbD_of_ge u i (by omega)]

private theorem and64_imm_upper32_zero (v : BitVec 64) {imm : Int64}
    (h0 : 0 ≤ imm.toInt) (hlt : imm.toInt < 2 ^ 32) :
    ((v &&& BitVec.ofInt 64 imm.toInt).setWidth 32).zeroExtend 64 =
      v &&& BitVec.ofInt 64 imm.toInt := by
  have heq : BitVec.ofInt 64 imm.toInt = BitVec.ofNat 64 imm.toInt.toNat := by bv_omega
  have hle : (v &&& BitVec.ofNat 64 imm.toInt.toNat).toNat ≤
      (BitVec.ofNat 64 imm.toInt.toNat).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  rw [heq]
  bv_omega

private theorem ubfm64_extract_upper32_zero (v : BitVec 64) {immr imms : Nat}
    (hle : immr ≤ imms) (h63 : imms ≤ 63) (h32 : imms < immr + 32) :
    ((evalUBFM (w := .W64) v immr imms).setWidth 32).zeroExtend 64 =
      evalUBFM (w := .W64) v immr imms := by
  have hr : immr % 64 = immr := Nat.mod_eq_of_lt (by omega)
  have hs : imms % 64 = imms := Nat.mod_eq_of_lt (by omega)
  dsimp only [evalUBFM, RegWidth.bits, MemWidth.bits]
  rw [hr, hs]
  simp only [hle, ↓reduceIte]
  exact zeroExtend_narrow_w32_w64 (by omega) _

private theorem mkSelfMov32_after_upper32_zero [Labels] (d : XReg) (s : MachineData)
    (v : BitVec 64) (hv : (v.setWidth 32).zeroExtend 64 = v)
    (p2 : Std.Rco Int64) (next : MachineData → Effects) (jmp2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    ((mkSelfMov32 d).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v) }
      p2 next jmp2).All post ↔
      (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v) }).All post := by
  simp [mkSelfMov32, _root_.Directive.interp, Instr.interp, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Effects.All]
  rw [← BitVec.zeroExtend_eq_setWidth, hv]

theorem selfOrrStep_effects_iff {d1 d2 dp : Directive} (h : selfOrrStep? d1 d2 = some dp)
    [Labels] (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ => d2.interp s₁ p2 next jmp2) jmp1).All post ↔
    (dp.interp s p next jmp).All post := by
  cases d1 with
  | instr ins =>
    rcases ins with ⟨w, op⟩
    cases w with
    | W32 => cases h
    | W64 =>
      cases op with
      | AND_i dst rn ce =>
        rcases dst with ⟨rd, _⟩
        cases rd <;> cases ce <;> try (cases h; done)
        dsimp only [selfOrrStep?] at h
        split at h <;> try (cases h; done)
        rename_i d imm hcond
        rcases hcond with ⟨h0, hlt, hmov⟩
        cases h
        rw [(isSelfMov32Reg_props hmov).1]
        simp only [_root_.Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
          MachineData.setRegOrSp, Reg64s.setRegOrSp_reg64, RegWidth.bits, MemWidth.bits,
          Effects.All]
        exact mkSelfMov32_after_upper32_zero d s _ (and64_imm_upper32_zero _ h0 hlt)
          p2 next jmp2 post
      | UBFM dst rn immr imms =>
        rcases dst with ⟨rd, _⟩
        cases rd <;> try (cases h; done)
        dsimp only [selfOrrStep?] at h
        split at h <;> try (cases h; done)
        rename_i d hcond
        rcases hcond with ⟨hle, h63, h32, hmov⟩
        cases h
        rw [(isSelfMov32Reg_props hmov).1]
        simp only [_root_.Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
          Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Effects.All]
        exact mkSelfMov32_after_upper32_zero d s _ (ubfm64_extract_upper32_zero _ hle h63 h32)
          p2 next jmp2 post
      | _ => cases h
  | _ => cases h

end LeanQbe.T.Arm64
