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

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. Label Preservation of `pairDirs` -/

/-- Extract the label name if a directive is `.label l`. -/
@[expose] public def dirLabelOf? : Directive → Option String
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

public theorem pairDirs_filterMap_label (ds : List Directive) :
    (pairDirs ds).filterMap dirLabelOf? = ds.filterMap dirLabelOf? := by
  rw [← pairChunks_paired ds]
  have h1 := chunkList_filterMap_label (pairChunks ds)
  rw [pairChunks_orig ds] at h1
  exact h1

public theorem label_mem_pairDirs_iff (ds : List Directive) (l : String) :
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

public theorem pairDirs_labelsUnique (ds : List Directive)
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

public theorem isPureCE_interp_labels (L1 L2 : Labels) {e : ConstExpr} (h : isPureCE e = true)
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

public theorem isPureCE_interp [L : Labels] {e : ConstExpr} (h : isPureCE e = true)
    (p1 p2 : Std.Rco Int64) : e.interp! p1 = e.interp! p2 :=
  isPureCE_interp_labels L L h p1 p2

public theorem isPureExtOrImm_interp_labels (L1 L2 : Labels) {w : RegWidth} {e : ExtOrImmReg}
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

public theorem isPureDir_all_iff_labels (L1 L2 : Labels) {d : Directive} (hd : isPureDir d = true)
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

public theorem isPureDir_all_iff [L : Labels] {d : Directive} (hd : isPureDir d = true)
    (s : MachineData) (p1 p2 : Std.Rco Int64)
    (next1 next2 : MachineData → Effects)
    (jmp1 jmp2 : Int64 → MachineData → Effects)
    (P1 P2 : MachineState → Prop)
    (hnext : ∀ s', (next1 s').All P1 ↔ (next2 s').All P2) :
    (d.interp s p1 next1 jmp1).All P1 ↔ (d.interp s p2 next2 jmp2).All P2 :=
  isPureDir_all_iff_labels L L hd s p1 p2 next1 next2 jmp1 jmp2 P1 P2 hnext

/-! ## 3. Redundant 32-Bit Self-`ORR` & `UBFM` Elision / Narrowing (`selfOrrStep?`) -/

private theorem isPureUnindexedAddr_pure {a : AddrExpr} (h : isPureUnindexedAddr a = true) :
    isPureAddrExpr a = true := by
  rcases a with ⟨_, off⟩
  cases off with
  | reg _ => rfl
  | imm ia =>
    rcases ia with ⟨imm, idx⟩
    cases imm <;> cases idx <;> first | rfl | cases h

public theorem isPurePairMem_isPureDir {d : Directive} (h : isPurePairMem d = true) :
    isPureDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨w, op⟩
    cases w <;> cases op with
    | STR _ a => exact isPureUnindexedAddr_pure h
    | LDR _ src =>
      cases src with
      | lit _ => cases h
      | addr a => exact isPureUnindexedAddr_pure h
    | _ => cases h
  | _ => cases h

public theorem selfOrrStep_isPureDir {d1 d2 dp : Directive} (h : selfOrrStep? d1 d2 = some dp) :
    isPureDir d1 = true ∧ isPureDir d2 = true := by
  cases d1 with
  | instr ins =>
    rcases ins with ⟨w, op⟩
    cases w with
    | W32 =>
      cases op with
      | LDRB dst a | LDRH dst a =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i ha
        cases hu : selfUbfm64Imms? d d2 with
        | none => simp [hu] at h
        | some imms =>
          simp only [hu] at h; split at h <;> try (cases h; done)
          rw [(selfUbfm64Imms_props hu).1]
          exact ⟨isPureUnindexedAddr_pure ha, rfl⟩
      | _ => cases h
    | W64 =>
      cases op with
      | AND_i dst rn ce =>
        rcases dst with ⟨rd, _⟩; cases rd <;> cases ce <;> try (cases h; done)
        simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i hc; rw [(isSelfMov32Reg_props hc.2.2).1]; exact ⟨rfl, rfl⟩
      | UBFM dst rn immr imms =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        simp only [selfOrrStep?] at h
        split at h
        · rename_i hc; rw [(isSelfMov32Reg_props hc.2.2.2).1]; exact ⟨rfl, rfl⟩
        · split at h <;> try (cases h; done)
          rename_i hc; rw [(isSelfMov32Reg_props hc.2.2.2).1]; exact ⟨rfl, rfl⟩
      | CSINC dst rn rm cc =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        simp only [selfOrrStep?] at h
        split at h
        · rename_i hm; rw [(isSelfMov32Reg_props hm).1]; exact ⟨rfl, rfl⟩
        · split at h <;> try (cases h; done)
          rename_i hc
          obtain ⟨imms, hu⟩ := Option.isSome_iff_exists.mp hc.2.2
          rw [(selfUbfm64Imms_props hu).1]; exact ⟨rfl, rfl⟩
      | CSEL dst rn rm cc | CSINV dst rn rm cc | CSNEG dst rn rm cc =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i hm; rw [(isSelfMov32Reg_props hm).1]; exact ⟨rfl, rfl⟩
      | ORR_s dst rn sr =>
        rcases dst with ⟨rd, _⟩; rcases rn with ⟨rn0, _⟩; rcases sr with ⟨srR, amt, sh⟩
        cases rd <;> cases rn0 <;> cases sh <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        split at h
        · rename_i hm; rw [(isSelfMov32Reg_props hm).1]; exact ⟨rfl, rfl⟩
        · cases hu : selfUbfm64Imms? d d2 with
          | none => simp [hu] at h
          | some imms => rw [(selfUbfm64Imms_props hu).1]; exact ⟨rfl, rfl⟩
      | MOVZ dst ce sh =>
        rcases dst with ⟨rd, _⟩; cases rd <;> cases ce <;> cases sh <;> try (cases h; done)
        rename_i d _; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        split at h
        · rename_i hm; rw [(isSelfMov32Reg_props hm).1]; exact ⟨rfl, rfl⟩
        · cases hu : selfUbfm64Imms? d d2 with
          | none => simp [hu] at h
          | some imms =>
            simp only [hu] at h; split at h <;> try (cases h; done)
            rw [(selfUbfm64Imms_props hu).1]; exact ⟨rfl, rfl⟩
      | _ => cases h
  | _ => cases h

public theorem selfOrrStep_dp_isPureDir {d1 d2 dp : Directive} (h : selfOrrStep? d1 d2 = some dp) :
    isPureDir dp = true := by
  cases d1 with
  | instr ins =>
    rcases ins with ⟨w, op⟩
    cases w with
    | W32 =>
      cases op with
      | LDRB dst a | LDRH dst a =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i ha
        cases hu : selfUbfm64Imms? d d2 with
        | none => simp [hu] at h
        | some imms =>
          simp only [hu] at h; split at h <;> try (cases h; done)
          cases h; exact isPureUnindexedAddr_pure ha
      | _ => cases h
    | W64 =>
      cases op with
      | AND_i dst rn ce =>
        rcases dst with ⟨rd, _⟩; cases rd <;> cases ce <;> try (cases h; done)
        simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        cases h; rfl
      | UBFM dst rn immr imms =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        simp only [selfOrrStep?] at h
        split at h
        · cases h; rfl
        · split at h <;> try (cases h; done)
          cases h; rfl
      | CSINC dst rn rm cc =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        simp only [selfOrrStep?] at h
        split at h
        · cases h; rfl
        · split at h <;> try (cases h; done)
          cases h; rfl
      | CSEL dst rn rm cc | CSINV dst rn rm cc | CSNEG dst rn rm cc =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        cases h; rfl
      | ORR_s dst rn sr =>
        rcases dst with ⟨rd, _⟩; rcases rn with ⟨rn0, _⟩; rcases sr with ⟨srR, amt, sh⟩
        cases rd <;> cases rn0 <;> cases sh <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        split at h
        · cases h; rfl
        · cases hu : selfUbfm64Imms? d d2 with
          | none => simp [hu] at h
          | some imms => simp only [hu] at h; cases h; rfl
      | MOVZ dst ce sh =>
        rcases dst with ⟨rd, _⟩; cases rd <;> cases ce <;> cases sh <;> try (cases h; done)
        rename_i d _; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        split at h
        · cases h; rfl
        · cases hu : selfUbfm64Imms? d d2 with
          | none => simp [hu] at h
          | some imms =>
            simp only [hu] at h; split at h <;> try (cases h; done)
            cases h; rfl
      | _ => cases h
  | _ => cases h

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

private theorem getRegOrZr_regOrZr32 (regs : Reg64s) (r : RegOrZr .W64) :
    regs.getRegOrZr (regOrZr32 r) = (regs.getRegOrZr r).setWidth 32 := by
  rcases r with ⟨r0, _⟩
  cases r0 <;>
    (simp only [regOrZr32, Reg64s.getRegOrZr, BitVec.take, RegWidth.bits, MemWidth.bits];
     apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; rfl)

private theorem ubfm64_lsl_narrow (v : BitVec 64) {immr imms : Nat}
    (h33 : 33 ≤ immr) (h63 : immr ≤ 63) (h1 : imms + 1 = immr) :
    ((evalUBFM (w := .W64) v immr imms).setWidth 32).zeroExtend 64 =
      (evalUBFM (w := .W32) (v.setWidth 32) (immr - 32) (imms - 32)).zeroExtend 64 := by
  have hr64 : immr % 64 = immr := Nat.mod_eq_of_lt (by omega)
  have hs64 : imms % 64 = imms := Nat.mod_eq_of_lt (by omega)
  have hr32 : (immr - 32) % 32 = immr - 32 := Nat.mod_eq_of_lt (by omega)
  have hs32 : (imms - 32) % 32 = imms - 32 := Nat.mod_eq_of_lt (by omega)
  have hgt64 : ¬(immr ≤ imms) := by omega
  have hgt32 : ¬(immr - 32 ≤ imms - 32) := by omega
  dsimp only [evalUBFM, RegWidth.bits, MemWidth.bits]
  rw [hr64, hs64, hr32, hs32]
  simp only [hgt64, hgt32, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.take, BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    have hsh : 64 - immr = 32 - (immr - 32) := by omega
    rw [hsh]
    by_cases hlt : i < 32 - (immr - 32)
    · simp [hlt]
    · have hlt64 : i - (32 - (immr - 32)) < 64 := by omega
      have hlt32 : i - (32 - (immr - 32)) < 32 := by omega
      have hlt1 : i - (32 - (immr - 32)) < imms + 1 := by omega
      have hlt2 : i - (32 - (immr - 32)) < imms - 32 + 1 := by omega
      simp [hlt, hlt64, hlt32, hlt1, hlt2]
  · simp [h32]

private theorem evalUBFM_low_id (v : BitVec 64) {imms : Nat} (h63 : imms ≤ 63)
    (hhi : ∀ i, imms < i → i < 64 → v.getLsbD i = false) :
    evalUBFM (w := .W64) v 0 imms = v := by
  have hs : imms % 64 = imms := Nat.mod_eq_of_lt (by omega)
  dsimp only [evalUBFM, RegWidth.bits, MemWidth.bits]
  rw [Nat.zero_mod, hs]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, BitVec.ushiftRight_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.take, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases hle : i < imms + 1
  · simp [hle]
  · simp [hle, hhi i (by omega) hi]

private theorem evalUBFM_low_lt_pow2 (v : BitVec 64) {imms : Nat} (h63 : imms ≤ 63)
    (hlt : v.toNat < 2 ^ (imms + 1)) :
    evalUBFM (w := .W64) v 0 imms = v := by
  refine evalUBFM_low_id v h63 fun i hi _ => ?_
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (imms + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
  have hdiv : v.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
  simp [hdiv]

private theorem mkSelfMov32_after_set [Labels] (d : XReg) (s : MachineData) (v : BitVec 64)
    (p2 : Std.Rco Int64) (next : MachineData → Effects) (jmp2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    ((mkSelfMov32 d).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v) }
      p2 next jmp2).All post ↔
      (next { s with
        regs := s.regs.setXReg d (UInt64.ofBitVec ((v.setWidth 32).zeroExtend 64)) }).All post := by
  dsimp only [mkSelfMov32, _root_.Directive.interp, Instr.interp, Operation.interp,
    ShiftRegExpr.interp, MachineData.setRegOrZr]
  simp [Effects.All]

private theorem mkSelfMov32_after_upper32_zero [Labels] (d : XReg) (s : MachineData)
    (v : BitVec 64) (hv : (v.setWidth 32).zeroExtend 64 = v)
    (p2 : Std.Rco Int64) (next : MachineData → Effects) (jmp2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    ((mkSelfMov32 d).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v) }
      p2 next jmp2).All post ↔
      (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v) }).All post := by
  rw [mkSelfMov32_after_set, hv]

private theorem mkSelfUbfm64_after_set [Labels] (d : XReg) (imms : Nat) (s : MachineData)
    (v : BitVec 64) (p2 : Std.Rco Int64) (next : MachineData → Effects)
    (jmp2 : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    ((mkSelfUbfm64 d imms).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v) }
      p2 next jmp2).All post ↔
      (next { s with
        regs := s.regs.setXReg d (UInt64.ofBitVec (evalUBFM (w := .W64) v 0 imms)) }).All post := by
  dsimp only [mkSelfUbfm64, _root_.Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  simp [Effects.All]

private theorem mkSelfUbfm64_after_load [Labels] (d : XReg) (imms : Nat) (h63 : imms ≤ 63)
    {k : Nat} (hk : k ≤ imms + 1) (s : MachineData) (v : BitVec k)
    (p2 : Std.Rco Int64) (next : MachineData → Effects) (jmp2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    ((mkSelfUbfm64 d imms).interp
        { s with regs := s.regs.setXReg d (UInt64.ofBitVec (v.zeroExtend 64)) }
        p2 next jmp2).All post ↔
      (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec (v.zeroExtend 64)) }).All post := by
  rw [mkSelfUbfm64_after_set, evalUBFM_low_id _ h63 fun i hi hi64 => by
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi64, decide_true,
      Bool.true_and]
    exact BitVec.getLsbD_of_ge v i (by omega)]

private theorem addrExpr_eval_pureUnindexed [Labels] {a : AddrExpr}
    (ha : isPureUnindexedAddr a = true) (s : MachineData) (p1 p2 : Std.Rco Int64) :
    a.eval s p1 = a.eval s p2 := by
  rcases a with ⟨base, off⟩
  cases off with
  | reg r => rfl
  | imm ia =>
    rcases ia with ⟨imm, idx⟩
    cases imm <;> cases idx <;> try (cases ha; done)
    rfl

private theorem interpLoad_pure_all_iff [Labels] {w : MemWidth} {a : AddrExpr}
    (ha : isPureUnindexedAddr a = true) (s : MachineData) (p1 p2 : Std.Rco Int64)
    (k1 k2 : BitVec w.bits → MachineData → Effects) (post : MachineState → Prop)
    (hk : ∀ val s', (k1 val s').All post ↔ (k2 val s').All post) :
    (a.interpLoad s p1 k1).All post ↔ (a.interpLoad s p2 k2).All post := by
  dsimp only [AddrExpr.interpLoad]
  rw [addrExpr_eval_pureUnindexed ha s p1 p2]
  dsimp only [AddrExpr.checkSPAlignment, MachineData.load]
  split
  · split
    · rfl
    · simp only [Effects.All]
      cases (a.eval s p2).snd.dmem.loadInt (a.eval s p2).fst w.bytes with
      | none => rfl
      | some _ => exact hk _ _
  · simp only [Effects.All]
    cases (a.eval s p2).snd.dmem.loadInt (a.eval s p2).fst w.bytes with
    | none => rfl
    | some _ => exact hk _ _

private theorem selfOrrStep_ldrb_effects_iff [Labels] (d : XReg) (a : AddrExpr)
    (ha : isPureUnindexedAddr a = true) (imms : Nat)
    (h63 : imms ≤ 63) (h7 : 7 ≤ imms) (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W32, .LDRB (.low (.reg d) .W32) a⟩) s p1
        (fun s₁ => (mkSelfUbfm64 d imms).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp (.instr ⟨.W32, .LDRB (.low (.reg d) .W32) a⟩)
        s p next jmp).All post := by
  change (require_exec_access p1 fun _ => a.interpLoad (w := .W8) s p1 fun val s' =>
      let v64 := UInt64.ofBitVec ((val.zeroExtend 32).zeroExtend 64)
      (mkSelfUbfm64 d imms).interp { s' with regs := s'.regs.setXReg d v64 }
        p2 next jmp2).All post ↔
    (require_exec_access p fun _ => a.interpLoad (w := .W8) s p fun val s' =>
      let v64 := UInt64.ofBitVec ((val.zeroExtend 32).zeroExtend 64)
      next { s' with regs := s'.regs.setXReg d v64 }).All post
  simp only [Effects.All]
  refine interpLoad_pure_all_iff ha s p1 p _ _ post fun val s' => ?_
  have hze : (val.zeroExtend 32).zeroExtend 64 = val.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, BitVec.getLsbD_of_ge val i (by dsimp only [MemWidth.bits]; omega)]
  simpa only [hze] using mkSelfUbfm64_after_load d imms h63
    (by dsimp only [MemWidth.bits]; omega) s' val p2 next jmp2 post

private theorem selfOrrStep_ldrh_effects_iff [Labels] (d : XReg) (a : AddrExpr)
    (ha : isPureUnindexedAddr a = true) (imms : Nat)
    (h63 : imms ≤ 63) (h15 : 15 ≤ imms) (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W32, .LDRH (.low (.reg d) .W32) a⟩) s p1
        (fun s₁ => (mkSelfUbfm64 d imms).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp (.instr ⟨.W32, .LDRH (.low (.reg d) .W32) a⟩)
        s p next jmp).All post := by
  change (require_exec_access p1 fun _ => a.interpLoad (w := .W16) s p1 fun val s' =>
      let v64 := UInt64.ofBitVec ((val.zeroExtend 32).zeroExtend 64)
      (mkSelfUbfm64 d imms).interp { s' with regs := s'.regs.setXReg d v64 }
        p2 next jmp2).All post ↔
    (require_exec_access p fun _ => a.interpLoad (w := .W16) s p fun val s' =>
      let v64 := UInt64.ofBitVec ((val.zeroExtend 32).zeroExtend 64)
      next { s' with regs := s'.regs.setXReg d v64 }).All post
  simp only [Effects.All]
  refine interpLoad_pure_all_iff ha s p1 p _ _ post fun val s' => ?_
  have hze : (val.zeroExtend 32).zeroExtend 64 = val.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, BitVec.getLsbD_of_ge val i (by dsimp only [MemWidth.bits]; omega)]
  simpa only [hze] using mkSelfUbfm64_after_load d imms h63
    (by dsimp only [MemWidth.bits]; omega) s' val p2 next jmp2 post

private theorem selfOrrStep_ubfm_lsl_effects_iff [Labels] (d : XReg) (rn : RegOrZr .W64)
    (immr imms : Nat) (h33 : 33 ≤ immr) (h63 : immr ≤ 63) (h1 : imms + 1 = immr)
    (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr imms⟩) s p1
        (fun s₁ => (mkSelfMov32 d).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp
        (.instr ⟨.W32, .UBFM (.low (.reg d) .W32) (regOrZr32 rn) (immr - 32) (imms - 32)⟩)
        s p next jmp).All post := by
  let v1 := evalUBFM (w := .W64) (s.regs.getRegOrZr rn) immr imms
  let v2 :=
    (evalUBFM (w := .W32) (s.regs.getRegOrZr (regOrZr32 rn)) (immr - 32) (imms - 32)).zeroExtend 64
  change ((mkSelfMov32 d).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }
      p2 next jmp2).All post ↔
    (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v2) }).All post
  rw [mkSelfMov32_after_set]
  dsimp only [v1, v2]; rw [getRegOrZr_regOrZr32, ubfm64_lsl_narrow _ h33 h63 h1]

private theorem selfOrrStep_csel_effects_iff [Labels] (d : XReg) (rn rm : RegOrZr .W64)
    (cc : CondCode) (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W64, .CSEL (.low (.reg d) .W64) rn rm cc⟩) s p1
        (fun s₁ => (mkSelfMov32 d).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp
        (.instr ⟨.W32, .CSEL (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
        s p next jmp).All post := by
  let v1 := if cc.interp s.status then s.regs.getRegOrZr rn else s.regs.getRegOrZr rm
  let v2 := (if cc.interp s.status then s.regs.getRegOrZr (regOrZr32 rn)
    else s.regs.getRegOrZr (regOrZr32 rm)).zeroExtend 64
  change ((mkSelfMov32 d).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }
      p2 next jmp2).All post ↔
    (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v2) }).All post
  rw [mkSelfMov32_after_set]
  dsimp only [v1, v2]; rw [getRegOrZr_regOrZr32, getRegOrZr_regOrZr32]; split <;> rfl

private theorem selfOrrStep_csinc_mov32_effects_iff [Labels] (d : XReg) (rn rm : RegOrZr .W64)
    (cc : CondCode) (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W64, .CSINC (.low (.reg d) .W64) rn rm cc⟩) s p1
        (fun s₁ => (mkSelfMov32 d).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp
        (.instr ⟨.W32, .CSINC (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
        s p next jmp).All post := by
  let v1 := if cc.interp s.status then s.regs.getRegOrZr rn else s.regs.getRegOrZr rm + 1#64
  let v2 := (if cc.interp s.status then s.regs.getRegOrZr (regOrZr32 rn)
    else s.regs.getRegOrZr (regOrZr32 rm) + 1#32).zeroExtend 64
  change ((mkSelfMov32 d).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }
      p2 next jmp2).All post ↔
    (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v2) }).All post
  rw [mkSelfMov32_after_set]
  dsimp only [v1, v2]; rw [getRegOrZr_regOrZr32, getRegOrZr_regOrZr32]
  split
  · rfl
  · have hadd : ((s.regs.getRegOrZr rm + 1#64).setWidth 32) =
        (s.regs.getRegOrZr rm).setWidth 32 + 1#32 := by
      have : ∀ x : BitVec 64, (x + 1#64).setWidth 32 = x.setWidth 32 + 1#32 := fun x => by bv_omega
      exact this _
    rw [hadd]

private theorem selfOrrStep_csinv_mov32_effects_iff [Labels] (d : XReg) (rn rm : RegOrZr .W64)
    (cc : CondCode) (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W64, .CSINV (.low (.reg d) .W64) rn rm cc⟩) s p1
        (fun s₁ => (mkSelfMov32 d).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp
        (.instr ⟨.W32, .CSINV (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
        s p next jmp).All post := by
  let v1 := if cc.interp s.status then s.regs.getRegOrZr rn else ~~~(s.regs.getRegOrZr rm)
  let v2 := (if cc.interp s.status then s.regs.getRegOrZr (regOrZr32 rn)
    else ~~~(s.regs.getRegOrZr (regOrZr32 rm))).zeroExtend 64
  change ((mkSelfMov32 d).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }
      p2 next jmp2).All post ↔
    (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v2) }).All post
  rw [mkSelfMov32_after_set]
  dsimp only [v1, v2]; rw [getRegOrZr_regOrZr32, getRegOrZr_regOrZr32]
  split
  · rfl
  · have hinv : ((~~~(s.regs.getRegOrZr rm)).setWidth 32) =
        ~~~((s.regs.getRegOrZr rm).setWidth 32) := by
      have : ∀ x : BitVec 64, (~~~x).setWidth 32 = ~~~(x.setWidth 32) := fun x => by bv_omega
      exact this _
    rw [hinv]

private theorem selfOrrStep_csneg_mov32_effects_iff [Labels] (d : XReg) (rn rm : RegOrZr .W64)
    (cc : CondCode) (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W64, .CSNEG (.low (.reg d) .W64) rn rm cc⟩) s p1
        (fun s₁ => (mkSelfMov32 d).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp
        (.instr ⟨.W32, .CSNEG (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
        s p next jmp).All post := by
  let v1 := if cc.interp s.status then s.regs.getRegOrZr rn else -(s.regs.getRegOrZr rm)
  let v2 := (if cc.interp s.status then s.regs.getRegOrZr (regOrZr32 rn)
    else -(s.regs.getRegOrZr (regOrZr32 rm))).zeroExtend 64
  change ((mkSelfMov32 d).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }
      p2 next jmp2).All post ↔
    (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v2) }).All post
  rw [mkSelfMov32_after_set]
  dsimp only [v1, v2]; rw [getRegOrZr_regOrZr32, getRegOrZr_regOrZr32]
  split
  · rfl
  · have hneg : ((-(s.regs.getRegOrZr rm)).setWidth 32) =
        -((s.regs.getRegOrZr rm).setWidth 32) := by
      have : ∀ x : BitVec 64, (-x).setWidth 32 = -(x.setWidth 32) := fun x => by bv_omega
      exact this _
    rw [hneg]

private theorem selfOrrStep_cset_ubfm_effects_iff [Labels] (d : XReg) (cc : CondCode)
    (imms : Nat) (h63 : imms ≤ 63) (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
        (.instr ⟨.W64, .CSINC (.low (.reg d) .W64) (.low .XZR .W64) (.low .XZR .W64) cc⟩)
        s p1 (fun s₁ => (mkSelfUbfm64 d imms).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp
        (.instr ⟨.W64, .CSINC (.low (.reg d) .W64) (.low .XZR .W64) (.low .XZR .W64) cc⟩)
        s p next jmp).All post := by
  let v1 := if cc.interp s.status then 0#64 else 0#64 + 1#64
  change ((mkSelfUbfm64 d imms).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }
      p2 next jmp2).All post ↔
    (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }).All post
  rw [mkSelfUbfm64_after_set]
  dsimp only [v1]
  split
  · rw [evalUBFM_low_lt_pow2 0#64 h63 (by simp [Nat.two_pow_pos])]
  · rw [evalUBFM_low_lt_pow2 (0#64 + 1#64) h63 (by simp)]

private theorem selfOrrStep_orr_mov32_effects_iff [Labels] (d : XReg) (rn : RegOrZr .W64)
    (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W64, .ORR_s (.low (.reg d) .W64) (.low .XZR .W64)
        { reg := rn, amount := 0, shift := .LSL }⟩) s p1
        (fun s₁ => (mkSelfMov32 d).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp (.instr ⟨.W32, .ORR_s (.low (.reg d) .W32) (.low .XZR .W32)
        { reg := regOrZr32 rn, amount := 0, shift := .LSL }⟩) s p next jmp).All post := by
  let v1 := 0#64 ||| (s.regs.getRegOrZr rn <<< 0)
  let v2 := (0#32 ||| (s.regs.getRegOrZr (regOrZr32 rn) <<< 0)).zeroExtend 64
  change ((mkSelfMov32 d).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }
      p2 next jmp2).All post ↔
    (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v2) }).All post
  rw [mkSelfMov32_after_set]
  dsimp only [v1, v2]; rw [getRegOrZr_regOrZr32]; simp

private theorem selfOrrStep_orr_ubfm_effects_iff [Labels] (d : XReg) (rn : RegOrZr .W64)
    (imms : Nat) (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W64, .ORR_s (.low (.reg d) .W64) (.low .XZR .W64)
        { reg := rn, amount := 0, shift := .LSL }⟩) s p1
        (fun s₁ => (mkSelfUbfm64 d imms).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn 0 imms⟩)
        s p next jmp).All post := by
  let v1 := 0#64 ||| (s.regs.getRegOrZr rn <<< 0)
  let v2 := evalUBFM (w := .W64) (s.regs.getRegOrZr rn) 0 imms
  change ((mkSelfUbfm64 d imms).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }
      p2 next jmp2).All post ↔
    (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v2) }).All post
  rw [mkSelfUbfm64_after_set]
  dsimp only [v1, v2]; simp

private theorem selfOrrStep_movz_mov32_effects_iff [Labels] (d : XReg) (imm : Int64)
    (_h0 : 0 ≤ imm.toInt) (_h65k : imm.toInt < 65536) (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩) s p1
        (fun s₁ => (mkSelfMov32 d).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩)
        s p next jmp).All post := by
  let v1 := (BitVec.ofInt 64 imm.toInt &&& 65535#64) <<< 0
  change ((mkSelfMov32 d).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }
      p2 next jmp2).All post ↔
    (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }).All post
  refine mkSelfMov32_after_upper32_zero d s v1 ?_ p2 next jmp2 post
  dsimp only [v1]; simp only [BitVec.shiftLeft_zero]
  have hle : (BitVec.ofInt 64 imm.toInt &&& 65535#64).toNat ≤ 65535 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  bv_omega

private theorem selfOrrStep_movz_ubfm_effects_iff [Labels] (d : XReg) (imm : Int64) (imms : Nat)
    (h0 : 0 ≤ imm.toInt) (h65k : imm.toInt < 65536) (h63 : imms ≤ 63)
    (hlt : imm.toInt < 2 ^ (imms + 1))
    (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩) s p1
        (fun s₁ => (mkSelfUbfm64 d imms).interp s₁ p2 next jmp2) jmp1).All post ↔
      (_root_.Directive.interp (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩)
        s p next jmp).All post := by
  let v1 := (BitVec.ofInt 64 imm.toInt &&& 65535#64) <<< 0
  change ((mkSelfUbfm64 d imms).interp { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }
      p2 next jmp2).All post ↔
    (next { s with regs := s.regs.setXReg d (UInt64.ofBitVec v1) }).All post
  rw [mkSelfUbfm64_after_set, evalUBFM_low_lt_pow2 v1 h63]
  have hnat : (BitVec.ofInt 64 imm.toInt).toNat = imm.toInt.toNat := by bv_omega
  have hltN : imm.toInt.toNat < 2 ^ (imms + 1) := by
    have h1 : (imm.toInt.toNat : Int) < ((2 ^ (imms + 1) : Nat) : Int) := by
      rw [Int.toNat_of_nonneg h0]; simpa using hlt
    exact Int.ofNat_lt.mp h1
  dsimp only [v1]; simp only [BitVec.shiftLeft_zero, BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_left (hnat ▸ hltN)

public theorem selfOrrStep_effects_iff {d1 d2 dp : Directive} (h : selfOrrStep? d1 d2 = some dp)
    [Labels] (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ => d2.interp s₁ p2 next jmp2) jmp1).All post ↔
    (dp.interp s p next jmp).All post := by
  cases d1 with
  | instr ins =>
    rcases ins with ⟨w, op⟩
    cases w with
    | W32 =>
      cases op with
      | LDRB dst a =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i ha
        cases hu : selfUbfm64Imms? d d2 with
        | none => simp [hu] at h
        | some imms =>
          simp only [hu] at h; split at h <;> try (cases h; done)
          rename_i h7; cases h
          obtain ⟨hd2, h63, _, _⟩ := selfUbfm64Imms_props hu; rw [hd2]
          exact selfOrrStep_ldrb_effects_iff d a ha imms h63 h7 p1 p2 p s next jmp1 jmp2 jmp post
      | LDRH dst a =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i ha
        cases hu : selfUbfm64Imms? d d2 with
        | none => simp [hu] at h
        | some imms =>
          simp only [hu] at h; split at h <;> try (cases h; done)
          rename_i h15; cases h
          obtain ⟨hd2, h63, _, _⟩ := selfUbfm64Imms_props hu; rw [hd2]
          exact selfOrrStep_ldrh_effects_iff d a ha imms h63 h15 p1 p2 p s next jmp1 jmp2 jmp post
      | _ => cases h
    | W64 =>
      cases op with
      | AND_i dst rn ce =>
        rcases dst with ⟨rd, _⟩
        cases rd <;> cases ce <;> try (cases h; done)
        simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i d imm hcond; rcases hcond with ⟨h0, hlt, hmov⟩; cases h
        rw [(isSelfMov32Reg_props hmov).1]
        dsimp only [_root_.Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
          MachineData.setRegOrSp, Reg64s.setRegOrSp_reg64, RegWidth.bits, MemWidth.bits]
        simp only [Effects.All]
        exact mkSelfMov32_after_upper32_zero d s _ (and64_imm_upper32_zero _ h0 hlt)
          p2 next jmp2 post
      | UBFM dst rn immr imms =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h
        split at h
        · rename_i hcond; rcases hcond with ⟨hle, h63, h32, hmov⟩; cases h
          rw [(isSelfMov32Reg_props hmov).1]
          dsimp only [_root_.Directive.interp, Instr.interp, Operation.interp,
            MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
          simp only [Effects.All]
          exact mkSelfMov32_after_upper32_zero d s _ (ubfm64_extract_upper32_zero _ hle h63 h32)
            p2 next jmp2 post
        · split at h <;> try (cases h; done)
          rename_i hcond; rcases hcond with ⟨h33, h63, h1, hmov⟩; cases h
          rw [(isSelfMov32Reg_props hmov).1]
          exact selfOrrStep_ubfm_lsl_effects_iff d rn immr imms h33 h63 h1 p1 p2 p s next
            jmp1 jmp2 jmp post
      | CSINC dst rn rm cc =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h
        split at h
        · rename_i hmov; cases h; rw [(isSelfMov32Reg_props hmov).1]
          exact selfOrrStep_csinc_mov32_effects_iff d rn rm cc p1 p2 p s next jmp1 jmp2 jmp post
        · split at h <;> try (cases h; done)
          rename_i hc; rcases hc with ⟨rfl, rfl, hus⟩; cases h
          obtain ⟨imms, hu⟩ := Option.isSome_iff_exists.mp hus
          obtain ⟨hd2, h63, _, _⟩ := selfUbfm64Imms_props hu; rw [hd2]
          exact selfOrrStep_cset_ubfm_effects_iff d cc imms h63 p1 p2 p s next jmp1 jmp2 jmp post
      | CSEL dst rn rm cc =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i hmov; cases h; rw [(isSelfMov32Reg_props hmov).1]
        exact selfOrrStep_csel_effects_iff d rn rm cc p1 p2 p s next jmp1 jmp2 jmp post
      | CSINV dst rn rm cc =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i hmov; cases h; rw [(isSelfMov32Reg_props hmov).1]
        exact selfOrrStep_csinv_mov32_effects_iff d rn rm cc p1 p2 p s next jmp1 jmp2 jmp post
      | CSNEG dst rn rm cc =>
        rcases dst with ⟨rd, _⟩; cases rd <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i hmov; cases h; rw [(isSelfMov32Reg_props hmov).1]
        exact selfOrrStep_csneg_mov32_effects_iff d rn rm cc p1 p2 p s next jmp1 jmp2 jmp post
      | ORR_s dst rn sr =>
        rcases dst with ⟨rd, _⟩; rcases rn with ⟨rn0, _⟩; rcases sr with ⟨srR, amt, sh⟩
        cases rd <;> cases rn0 <;> cases sh <;> try (cases h; done)
        rename_i d; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i hamt; subst hamt
        split at h
        · rename_i hmov; cases h; rw [(isSelfMov32Reg_props hmov).1]
          exact selfOrrStep_orr_mov32_effects_iff d srR p1 p2 p s next jmp1 jmp2 jmp post
        · cases hu : selfUbfm64Imms? d d2 with
          | none => simp [hu] at h
          | some imms =>
            simp only [hu] at h; cases h
            obtain ⟨hd2, _, _, _⟩ := selfUbfm64Imms_props hu; rw [hd2]
            exact selfOrrStep_orr_ubfm_effects_iff d srR imms p1 p2 p s next jmp1 jmp2 jmp post
      | MOVZ dst ce sh =>
        rcases dst with ⟨rd, _⟩; cases rd <;> cases ce <;> cases sh <;> try (cases h; done)
        rename_i d imm; simp only [selfOrrStep?] at h; split at h <;> try (cases h; done)
        rename_i hrange; rcases hrange with ⟨h0, h65k⟩
        split at h
        · rename_i hmov; cases h; rw [(isSelfMov32Reg_props hmov).1]
          exact selfOrrStep_movz_mov32_effects_iff d imm h0 h65k p1 p2 p s next jmp1 jmp2 jmp post
        · cases hu : selfUbfm64Imms? d d2 with
          | none => simp [hu] at h
          | some imms =>
            simp only [hu] at h; split at h <;> try (cases h; done)
            rename_i hlt; cases h
            obtain ⟨hd2, h63, _, _⟩ := selfUbfm64Imms_props hu; rw [hd2]
            exact selfOrrStep_movz_ubfm_effects_iff d imm imms h0 h65k h63 hlt p1 p2 p s next
              jmp1 jmp2 jmp post
      | _ => cases h
  | _ => cases h

end LeanQbe.T.Arm64
